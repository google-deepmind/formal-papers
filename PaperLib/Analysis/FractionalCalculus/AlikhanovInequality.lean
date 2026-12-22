module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Alikhanov's Quadratic Caputo Inequality, Rational Mittag-Leffler Bounds, and Caputo Gronwall

Develops three foundational analytic pillars for left-sided Caputo fractional differential
equations of order $0 < \alpha < 1$ along absolutely continuous trajectories:

1. **Gamma monotonicity bounds and sharp rational Mittag-Leffler bounds**: strict bounds
   $\Gamma(\alpha) > 1$ on $(0, 1)$ and $\Gamma(\alpha) \le \sqrt{\pi}$ on $[1/2, 1]$, together
   with sharp two-sided rational algebraic bounds
   $$\frac{1}{1 + \Gamma(1 - \alpha)\,x} \le E_\alpha(-x)
     \le \frac{\Gamma(1 + \alpha)}{\Gamma(1 + \alpha) + x}$$
   for $0 < \alpha < 1$ and $x \ge 0$.
2. **Alikhanov's quadratic Caputo fractional derivative inequality**: power-singularity and
   almost-everywhere Caputo integrability criteria, together with
   $$\frac{1}{2}\,\bigl({}^C D_{a^+}^\alpha (f^2)\bigr)(t)
     \le f(t)\,\bigl({}^C D_{a^+}^\alpha f\bigr)(t)$$
   for scalar absolutely continuous trajectories and
   $$\frac{1}{2}\,\bigl({}^C D_{a^+}^\alpha \|f(\cdot)\|^2\bigr)(t)
     \le \bigl\langle f(t),\,({}^C D_{a^+}^\alpha f)(t) \bigr\rangle$$
   on finite-dimensional real inner product spaces.
3. **Mittag-Leffler variation of constants and linear Caputo comparison**: the exact resolvent
   identity for $x(t) - x(a) E_\alpha(-q(t - a)^\alpha)$, Caputo–Volterra inversion
   $(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha x))(t) = x(t) - x(a)$ for absolutely continuous curves in
   finite-dimensional normed spaces, and sharp Mittag-Leffler and rational Gronwall comparison
   bounds for linear Caputo differential inequalities $({}^C D_{a^+}^\alpha x)(\tau) \le p -
   q x(\tau)$.

## Main declarations

- `Real.one_lt_Gamma_of_mem_Ioo`, `Real.Gamma_le_sqrt_pi_of_mem_Icc`,
  `Real.mittagLefflerOne_neg_le_Gamma_add_one_div`,
  `Real.inv_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg`,
  `Real.one_div_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg`: Euler Gamma bounds on $(0, 1]$
  and sharp two-sided rational algebraic bounds for $E_\alpha(-x)$.
- `MeasureTheory.riemannLiouvilleIntegrable_norm_iff`,
  `MeasureTheory.riemannLiouvilleIntegrable_deriv_norm_iff`,
  `MeasureTheory.riemannLiouvilleIntegrable_deriv_of_rpow_bound`,
  `MeasureTheory.ae_riemannLiouvilleIntegrable_deriv`: norm characterization, power-singularity
  criterion, and almost-everywhere Caputo integrability for absolutely continuous curves.
- `MeasureTheory.absolutelyContinuousOnInterval_sq`,
  `MeasureTheory.riemannLiouvilleIntegrable_deriv_sq`,
  `MeasureTheory.caputoDeriv_sq_div_two_le`, `MeasureTheory.caputoDeriv_sq_le`,
  `MeasureTheory.absolutelyContinuousOnInterval_norm_sq`,
  `MeasureTheory.riemannLiouvilleIntegrable_deriv_norm_sq`,
  `MeasureTheory.caputoDeriv_norm_sq_div_two_le`, `MeasureTheory.caputoDeriv_norm_sq_le`:
  Alikhanov's quadratic Caputo fractional derivative inequalities on $\mathbb{R}$ and on
  finite-dimensional real inner product spaces.
- `MeasureTheory.integrableOn_mittagLeffler_mul_caputoDeriv_add`,
  `MeasureTheory.sub_mittagLefflerOne_eq_integral_caputoDeriv_add`,
  `MeasureTheory.riemannLiouvilleIntegrable_caputoDeriv_of_ac`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDeriv_of_ac`,
  `MeasureTheory.le_mittagLefflerOne_of_caputoDeriv_le`,
  `MeasureTheory.le_mittagLefflerOne_of_forall_caputoDeriv_le`,
  `MeasureTheory.caputo_gronwall_gamma_le`, `MeasureTheory.caputo_gronwall_rational_lt`:
  Mittag-Leffler variation of constants, Caputo–Volterra inversion on absolutely continuous curves,
  and sharp/rational linear Caputo comparison theorems.

## References

* Yuncheng You, *Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*,
  arXiv:2510.20949 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Part 1: Euler Gamma Bounds and Sharp Rational Mittag-Leffler Bounds -/

namespace Real

/-- Euler's Gamma function satisfies $1 < \Gamma(\alpha)$ for every $\alpha \in (0, 1)$. -/
theorem one_lt_Gamma_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 1) : 1 < Real.Gamma α := by
  simpa only [Real.Gamma_one] using
    Real.Gamma_strictAntiOn_Ioc ⟨hα.1, hα.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hα.2

/-- Euler's Gamma function satisfies $\Gamma(\alpha) \le \sqrt{\pi}$ for every
$\alpha \in [1/2, 1]$. -/
theorem Gamma_le_sqrt_pi_of_mem_Icc {α : ℝ} (hα : α ∈ Icc (1 / 2) 1) :
    Real.Gamma α ≤ Real.sqrt Real.pi := by
  simpa only [Real.Gamma_one_half_eq] using Real.Gamma_strictAntiOn_Ioc.antitoneOn
    ⟨by norm_num, by norm_num⟩ ⟨by linarith [hα.1], hα.2⟩ hα.1

private lemma betaShiftTerm_eq_on {α β δ x s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (1 - s) ^ (δ - 1) * s ^ (β - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + β)) =
      (x ^ n / Real.Gamma (α * n + β)) * (s ^ ((α * n + β) - 1) * (1 - s) ^ (δ - 1)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le]
  have hpow : s ^ (β - 1) * s ^ (α * (n : ℝ)) = s ^ ((α * (n : ℝ) + β) - 1) := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  linear_combination (x ^ n / Real.Gamma (α * n + β)) * (1 - s) ^ (δ - 1) * hpow

private lemma integrableOn_betaShiftTerm {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (x : ℝ) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (δ - 1) * s ^ (β - 1) *
      ((x * s ^ α) ^ n / Real.Gamma (α * n + β))) (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ ((α * n + β) - 1) * (1 - s) ^ (δ - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hδ⟩
  exact IntegrableOn.congr_fun (hbase.const_mul (x ^ n / Real.Gamma (α * n + β)))
    (fun s hs ↦ (betaShiftTerm_eq_on hs n).symm) measurableSet_Ioo

private lemma integral_betaShiftTerm {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (x : ℝ) (n : ℕ) :
    (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (δ - 1) * s ^ (β - 1) *
        ((x * s ^ α) ^ n / Real.Gamma (α * n + β))) =
      Real.Gamma δ * (x ^ n / Real.Gamma (α * n + (β + δ))) := by
  have ha : 0 < α * (n : ℝ) + β := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ betaShiftTerm_eq_on hs n,
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow ha hδ, ProbabilityTheory.beta,
    show α * (n : ℝ) + β + δ = α * (n : ℝ) + (β + δ) by ring]
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

private lemma integrableOn_betaShift_mittagLeffler {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (δ - 1) * s ^ (β - 1) *
      mittagLeffler α β (x * s ^ α)) (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (β - 1) * (1 - s) ^ (δ - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hβ, hδ⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ mittagLeffler α β (x * s ^ α)) (Icc 0 1) :=
    (contDiff_mittagLeffler hα β).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 - s) ^ (δ - 1) * s ^ (β - 1) *
      mittagLeffler α β (x * s ^ α)) (volume.restrict (Ioo 0 1)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
      (hcont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine (hbase.const_mul (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  calc (1 - s) ^ (δ - 1) * s ^ (β - 1) * ‖mittagLeffler α β (x * s ^ α)‖
      ≤ (1 - s) ^ (δ - 1) * s ^ (β - 1) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    _ = max M 0 * (s ^ (β - 1) * (1 - s) ^ (δ - 1)) := by ring

private lemma mittagLeffler_add_eq_integral_beta {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (x : ℝ) :
    mittagLeffler α (β + δ) x = (Real.Gamma δ)⁻¹ *
      ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (δ - 1) * s ^ (β - 1) * mittagLeffler α β (x * s ^ α) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (1 - s) ^ (δ - 1) * s ^ (β - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + β))
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, ‖F n s‖ := by
    refine ((hasSum_mittagLeffler hα (β + δ) |x|).summable.mul_left (Real.Gamma δ)).congr fun n ↦ ?_
    rw [← integral_betaShiftTerm hα hβ hδ |x| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ integrableOn_betaShiftTerm hα hβ hδ x n) hsum_norm
  have hint_eq : (∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ (δ - 1) * s ^ (β - 1) * mittagLeffler α β (x * s ^ α)) =
      ∫ s in Ioo (0 : ℝ) 1, ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [F]; rw [← (hasSum_mittagLeffler hα β (x * s ^ α)).tsum_eq, ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, F n s)
      (Real.Gamma δ * mittagLeffler α (β + δ) x) := by
    rw [funext (integral_betaShiftTerm hα hβ hδ x)]
    exact (hasSum_mittagLeffler hα (β + δ) x).mul_left (Real.Gamma δ)
  rw [hint_eq, htsum.unique hsum_val, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hδ).ne']

private lemma one_sub_mittagLefflerOne_neg_eq {α x : ℝ} (hα : 0 < α) :
    1 - mittagLefflerOne α (-x) = x * mittagLeffler α (α + 1) (-x) := by
  have h := mul_mittagLeffler_add_left hα 1 (-x)
  rw [Real.Gamma_one, inv_one, ← mittagLefflerOne_def] at h
  linarith

/-- Sharp rational upper bound for the damped one-parameter Mittag-Leffler function:
for $0 < \alpha < 1$ and $x \ge 0$,
$E_\alpha(-x) \le \Gamma(1 + \alpha) / (\Gamma(1 + \alpha) + x)$. -/
theorem mittagLefflerOne_neg_le_Gamma_add_one_div {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    mittagLefflerOne α (-x) ≤ Real.Gamma (1 + α) / (Real.Gamma (1 + α) + x) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hshift := mittagLeffler_add_eq_integral_beta hα0 zero_lt_one hα0 (-x)
  rw [add_comm 1 α] at hshift
  have hbase : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (α - 1) * s ^ ((1 : ℝ) - 1) *
      mittagLefflerOne α (-x)) (Ioo 0 1) := by
    refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hα0⟩).const_mul
      (mittagLefflerOne α (-x))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
    ring
  have hval : (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (α - 1) * s ^ ((1 : ℝ) - 1) *
        mittagLefflerOne α (-x)) = mittagLefflerOne α (-x) / α := by
    have hcongr : (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (α - 1) * s ^ ((1 : ℝ) - 1) *
          mittagLefflerOne α (-x)) =
        mittagLefflerOne α (-x) * ∫ s in Ioo (0 : ℝ) 1, s ^ ((1 : ℝ) - 1) * (1 - s) ^ (α - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      TauCeti.integral_rpow_mul_one_sub_rpow zero_lt_one hα0, ProbabilityTheory.beta,
      Real.Gamma_one, one_mul, add_comm 1 α, Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hGα.ne']
  have hmono : mittagLefflerOne α (-x) / Real.Gamma (1 + α) ≤ mittagLeffler α (α + 1) (-x) := by
    rw [hshift, add_comm 1 α, Real.Gamma_add_one hα0.ne']
    have hle_int : mittagLefflerOne α (-x) / α ≤
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (α - 1) * s ^ ((1 : ℝ) - 1) *
          mittagLeffler α 1 (-x * s ^ α) := by
      rw [← hval]
      refine setIntegral_mono_on hbase
        (integrableOn_betaShift_mittagLeffler hα0 zero_lt_one hα0 (-x))
        measurableSet_Ioo fun s hs ↦ ?_
      have hsα_le : s ^ α ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hα0.le
      have hanti := antitoneOn_mittagLeffler_neg hα0 hα1.le hα1.le
        (mem_Ici.mpr (mul_nonneg hx (Real.rpow_nonneg hs.1.le _))) (mem_Ici.mpr hx)
        (mul_le_of_le_one_right hx hsα_le)
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left hanti
        (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    calc mittagLefflerOne α (-x) / (α * Real.Gamma α)
        = (Real.Gamma α)⁻¹ * (mittagLefflerOne α (-x) / α) := by ring
      _ ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (α - 1) * s ^ ((1 : ℝ) - 1) *
            mittagLeffler α 1 (-x * s ^ α) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hGα.le)
  have hx_mul := mul_le_mul_of_nonneg_left hmono hx
  rw [← one_sub_mittagLefflerOne_neg_eq hα0] at hx_mul
  rw [le_div_iff₀ (by positivity)]
  have hclear := mul_le_mul_of_nonneg_left hx_mul hG1α.le
  have hlhs : Real.Gamma (1 + α) * (x * (mittagLefflerOne α (-x) / Real.Gamma (1 + α))) =
      x * mittagLefflerOne α (-x) := by field_simp [hG1α.ne']
  linarith

/-- Sharp rational lower bound for the damped one-parameter Mittag-Leffler function:
for $0 < \alpha < 1$ and $x \ge 0$, $(1 + \Gamma(1 - \alpha)\,x)^{-1} \le E_\alpha(-x)$. -/
theorem inv_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    (1 + Real.Gamma (1 - α) * x)⁻¹ ≤ mittagLefflerOne α (-x) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hb1 := mittagLeffler_eq_integral_beta hα0 hα1 (-x)
  have hb2 := mittagLeffler_eq_integral_beta hα0 (by linarith : α < α + 1) (-x)
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hb1 hb2
  rw [add_sub_cancel_left, Real.Gamma_one, inv_one, one_mul] at hb2
  have hle_int : mittagLeffler α (α + 1) (-x) ≤ Real.Gamma (1 - α) * mittagLefflerOne α (-x) := by
    have hm : (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ ((1 : ℝ) - 1) * s ^ (α - 1) *
          mittagLeffler α α (-x * s ^ α)) ≤
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (1 - α - 1) * s ^ (α - 1) *
          mittagLeffler α α (-x * s ^ α) := by
      refine setIntegral_mono_on
        (integrableOn_betaShift_mittagLeffler hα0 hα0 zero_lt_one (-x))
        (integrableOn_betaShift_mittagLeffler hα0 hα0 h1α (-x))
        measurableSet_Ioo fun s hs ↦ ?_
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h1_le : (1 - s) ^ ((1 : ℝ) - 1) ≤ (1 - s) ^ (1 - α - 1) := by
        rw [sub_self, Real.rpow_zero, show 1 - α - 1 = -α by ring, Real.rpow_neg h1s.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos h1s α)).mpr
          (Real.rpow_le_one h1s.le (by linarith [hs.1]) hα0.le)
      have hml_pos : 0 < mittagLeffler α α (-x * s ^ α) := by
        rw [neg_mul]
        exact mittagLeffler_neg_pos hα0 hα1.le le_rfl (mul_nonneg hx (Real.rpow_nonneg hs.1.le _))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hs.1.le _)) hml_pos.le
    rw [hb2, mittagLefflerOne_def, hb1, mul_inv_cancel_left₀ hG1α.ne']
    exact hm
  have hx_mul := mul_le_mul_of_nonneg_left hle_int hx
  rw [← one_sub_mittagLefflerOne_neg_eq hα0] at hx_mul
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  linarith

/-- Division-form rational lower bound for the damped one-parameter Mittag-Leffler function:
for $0 < \alpha < 1$ and $x \ge 0$, $1 / (1 + \Gamma(1 - \alpha)\,x) \le E_\alpha(-x)$. -/
theorem one_div_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    1 / (1 + Real.Gamma (1 - α) * x) ≤ mittagLefflerOne α (-x) := by
  rw [one_div]; exact inv_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg hα0 hα1 hx

/-- Concrete benchmark enclosure for $E_{1/2}(-1)$:
$1 / (1 + \sqrt{\pi}) \le E_{1/2}(-1) \le \sqrt{\pi} / (\sqrt{\pi} + 2)$. -/
theorem mittagLefflerOne_one_half_neg_one_mem_Icc :
    mittagLefflerOne (1 / 2) (-1) ∈
      Icc (1 / (1 + Real.sqrt Real.pi)) (Real.sqrt Real.pi / (Real.sqrt Real.pi + 2)) := by
  have hlow := one_div_one_add_Gamma_one_sub_mul_le_mittagLefflerOne_neg
    (α := 1 / 2) (x := 1) (by norm_num) (by norm_num) zero_le_one
  have hhigh := mittagLefflerOne_neg_le_Gamma_add_one_div
    (α := 1 / 2) (x := 1) (by norm_num) (by norm_num) zero_le_one
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, mul_one] at hlow
  have hG32 : Real.Gamma (1 + (1 / 2 : ℝ)) = Real.sqrt Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hG32] at hhigh
  refine ⟨hlow, hhigh.trans_eq ?_⟩
  have hden : Real.sqrt Real.pi / 2 + 1 ≠ 0 := by positivity
  have hden2 : Real.sqrt Real.pi + 2 ≠ 0 := by positivity
  field_simp [hden, hden2]

end Real

/-! ### Part 2: Caputo Integrability Criteria and Alikhanov's Quadratic Caputo Inequality -/

namespace MeasureTheory

section CaputoIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm characterization of `RiemannLiouvilleIntegrable` for $\gamma > 0$ on an
almost-everywhere strongly measurable integrand. -/
theorem riemannLiouvilleIntegrable_norm_iff {γ a x : ℝ} {g : ℝ → E} (hγ : 0 < γ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a x))) :
    RiemannLiouvilleIntegrable γ a (fun s ↦ ‖g s‖) x ↔ RiemannLiouvilleIntegrable γ a g x := by
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hfg : AEStronglyMeasurable
      (fun t : ℝ ↦ ((x - t) ^ (γ - 1) / Real.Gamma γ) • g t) (volume.restrict (Ioo a x)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
      _).aestronglyMeasurable measurableSet_Ioo).smul hg
  rw [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff, IntegrableOn, IntegrableOn,
    ← integrable_norm_iff hfg]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hxs : 0 < x - s := sub_pos.mpr hs.2
  rw [smul_eq_mul, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hxs.le _) hG.le)]

/-- On a real Banach space $E$, `RiemannLiouvilleIntegrable (1 - α) a (deriv f) t` is equivalent
to `RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t` for all $\alpha < 1$. -/
theorem riemannLiouvilleIntegrable_deriv_norm_iff [CompleteSpace E] {α a t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) :
    RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t ↔
      RiemannLiouvilleIntegrable (1 - α) a (deriv f) t :=
  riemannLiouvilleIntegrable_norm_iff (sub_pos.mpr hα1) (aestronglyMeasurable_deriv f _)

/-- Power-singularity integrability criterion for the Caputo derivative: on a real Banach space
$E$, if $\alpha < 1$, $\beta > 0$, and $\|f'(s)\| \le C (s - a)^{\beta - 1}$ almost everywhere on
$(a, t)$, then both $\|f'\|$ and $f'$ are Riemann–Liouville integrable of order $1 - \alpha$
anchored at $a$ at $t$. -/
theorem riemannLiouvilleIntegrable_deriv_of_rpow_bound [CompleteSpace E]
    {α β C a t : ℝ} {f : ℝ → E} (hα1 : α < 1) (hβ : 0 < β)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioo a t), ‖deriv f s‖ ≤ C * (s - a) ^ (β - 1)) :
    RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t ∧
      RiemannLiouvilleIntegrable (1 - α) a (deriv f) t := by
  suffices h : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t from
    ⟨h, (riemannLiouvilleIntegrable_deriv_norm_iff hα1).mp h⟩
  rcases le_or_gt t a with hle | hat
  · exact riemannLiouvilleIntegrable_of_le hle _
  · have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    have hbeta : IntegrableOn (fun s : ℝ ↦ |s - a| ^ (β - 1) * |s - t| ^ (-α)) (Ioo a t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
        (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := a) (q := t) (by linarith) (by linarith))
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • ‖deriv f s‖)
        (volume.restrict (Ioo a t)) :=
      (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
        _).aestronglyMeasurable measurableSet_Ioo).smul (aestronglyMeasurable_deriv f _).norm
    rw [riemannLiouvilleIntegrable_iff]
    refine (hbeta.const_mul (max C 0 / Real.Gamma (1 - α))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbound] with s hs hbs
    have hsa : 0 < s - a := sub_pos.mpr hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [smul_eq_mul, show 1 - α - 1 = -α by ring,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hG.le)
        (norm_nonneg _)),
      abs_of_pos hsa, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    calc (t - s) ^ (-α) / Real.Gamma (1 - α) * ‖deriv f s‖
        ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) * (max C 0 * (s - a) ^ (β - 1)) :=
          mul_le_mul_of_nonneg_left
            (hbs.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hsa.le _)))
            (by positivity)
      _ = max C 0 / Real.Gamma (1 - α) * ((s - a) ^ (β - 1) * (t - s) ^ (-α)) := by ring

/-- Almost-everywhere Caputo integrability for absolutely continuous curves: on a
finite-dimensional real normed space $E$, if $\alpha < 1$ and $f : \mathbb{R} \to E$ is absolutely
continuous on $[a, T]$, then for almost every $t \in (a, T)$ both $\|f'\|$ and $f'$ are
Riemann–Liouville integrable of order $1 - \alpha$ anchored at $a$ at $t$. -/
theorem ae_riemannLiouvilleIntegrable_deriv [FiniteDimensional ℝ E] {α a T : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : AbsolutelyContinuousOnInterval f a T) :
    ∀ᵐ t ∂volume.restrict (Ioo a T),
      RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t ∧
        RiemannLiouvilleIntegrable (1 - α) a (deriv f) t := by
  rcases le_or_gt T a with hle | haT
  · simp [Ioo_eq_empty_of_le hle]
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    let μ : Measure ℝ := volume.restrict (Ioo a T)
    have hderiv_int : Integrable (fun s ↦ ‖deriv f s‖) μ :=
      (hf.integrableOn_deriv_Ioc.mono_set Ioo_subset_Ioc_self).norm
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
    have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
      ((p.2 - p.1) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv f p.1‖
    have hK_meas : Measurable K := by
      refine Measurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (-α) / Real.Gamma (1 - α) :=
        ((measurable_snd.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ ‖deriv f p.1‖ :=
        (stronglyMeasurable_deriv f).norm.measurable.comp measurable_fst
      exact hm1.fun_mul hm2
    have hK_slice : ∀ s ∈ Ioo a T, ∀ t ∈ Ioo a T,
        K (s, t) = (Ioo s T).indicator
          (fun t ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv f s‖) t := by
      intro s hs t ht
      by_cases hst : s < t
      · have hmem : t ∈ Ioo s T := ⟨hst, ht.2⟩
        simp [K, S, hst, indicator_of_mem hmem]
      · simp [K, S, hst]
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.1.le
        have hpow : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (-α)) (Ioo s T) := by
          refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp
            (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
              (p := s) (q := T) (α := -α) (β := 0) (by linarith) neg_one_lt_zero)).congr_fun
            (fun t ht ↦ ?_) measurableSet_Ioo
          simp [abs_of_pos (sub_pos.mpr ht.1)]
        have hint : Integrable ((Ioo s T).indicator fun t ↦
            ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv f s‖) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact (hpow.div_const _).mul_const _
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (hK_slice s hs t ht).symm)
      · refine (hderiv_int.const_mul
            ((T - a) ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)))).mono'
          hK_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.1.le
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq : (∫ t, ‖K (s, t)‖ ∂μ) =
            ∫ t in Ioo s T, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv f s‖ := by
          calc ∫ t, ‖K (s, t)‖ ∂μ
              = ∫ t, (Ioo s T).indicator
                  (fun t ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ‖deriv f s‖) t ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                rw [hK_slice s hs t ht, norm_indicator_eq_indicator_norm]
                by_cases hst : t ∈ Ioo s T
                · simp [indicator_of_mem hst,
                    abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hst.1).le _), abs_of_pos hG]
                · simp [indicator_of_notMem hst]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        have hint_pow : (∫ t in Ioo s T, (t - s) ^ (-α)) = (T - s) ^ (1 - α) / (1 - α) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
            intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-α)) s, sub_self,
            integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
            Real.zero_rpow h1α.ne', sub_zero]
        rw [heq, integral_mul_const, integral_div, hint_pow]
        have hle_pow : (T - s) ^ (1 - α) ≤ (T - a) ^ (1 - α) :=
          Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) h1α.le
        calc (T - s) ^ (1 - α) / (1 - α) / Real.Gamma (1 - α) * ‖deriv f s‖
            = (T - s) ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) * ‖deriv f s‖ := by
                field_simp [h1α.ne', hG.ne']
          _ ≤ (T - a) ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) * ‖deriv f s‖ := by gcongr
    have hae_slice :=
      ((integrable_prod_iff (hK_meas.comp measurable_swap).aestronglyMeasurable).mp hK_int.swap).1
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_slice] with t ht htslice
    have hsub : Ioo a t ⊆ Ioo a T := Ioo_subset_Ioo_right ht.2.le
    have hnorm_rl : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t := by
      rw [riemannLiouvilleIntegrable_iff]
      have hind : Integrable ((Ioo a t).indicator fun s ↦
          ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • ‖deriv f s‖) μ := by
        refine htslice.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hst : s < t
        · have hmem : s ∈ Ioo a t := ⟨hs.1, hst⟩
          simp [K, S, hst, indicator_of_mem hmem, smul_eq_mul, show 1 - α - 1 = -α by ring]
        · simp [K, S, hst]
      rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub] at hind
    exact ⟨hnorm_rl, (riemannLiouvilleIntegrable_deriv_norm_iff hα1).mp hnorm_rl⟩

end CaputoIntegrability

section AlikhanovQuadratic

/-- The square of a real-valued function absolutely continuous on $[a, T]$ is absolutely
continuous on $[a, T]$. -/
theorem absolutelyContinuousOnInterval_sq {a T : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a T) :
    AbsolutelyContinuousOnInterval (fun s ↦ f s ^ 2) a T :=
  (hf.fun_mul hf).congr fun s _ ↦ (sq (f s)).symm

private lemma ae_deriv_sq_eq_on_Ioo {a T t : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a T) (ht : t ∈ Ioc a T) :
    ∀ᵐ s ∂volume.restrict (Ioo a t), deriv (fun u ↦ f u ^ 2) s = 2 * f s * deriv f s := by
  have haT : a ≤ T := (ht.1.trans_le ht.2).le
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hf.ae_differentiableAt] with s hs hdiff
  have hmem : s ∈ uIcc a T := by rw [uIcc_of_le haT]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩
  simpa [pow_one] using ((hdiff hmem).hasDerivAt.fun_pow 2).deriv

/-- If $f : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on $[a, T]$ and $f'$ is
Riemann–Liouville integrable of order $1 - \alpha$ ($\alpha < 1$) at $t \in (a, T]$, then
$(f^2)'$ is also Riemann–Liouville integrable of order $1 - \alpha$ at $t$. -/
theorem riemannLiouvilleIntegrable_deriv_sq {α a T t : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hf : AbsolutelyContinuousOnInterval f a T) (ht : t ∈ Ioc a T)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t) :
    RiemannLiouvilleIntegrable (1 - α) a (deriv fun s ↦ f s ^ 2) t := by
  have haT : a ≤ T := (ht.1.trans_le ht.2).le
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv (fun u ↦ f u ^ 2) s)
      (volume.restrict (Ioo a t)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
      _).aestronglyMeasurable measurableSet_Ioo).smul (aestronglyMeasurable_deriv _ _)
  rw [riemannLiouvilleIntegrable_iff]
  refine (hint.norm.const_mul (2 * M)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_deriv_sq_eq_on_Ioo hf ht] with s hs hdsq
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hfs : ‖f s‖ ≤ M := hM s (by rw [uIcc_of_le haT]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  rw [hdsq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG), abs_mul, abs_mul, abs_two,
    ← Real.norm_eq_abs (f s), ← Real.norm_eq_abs (deriv f s)]
  calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (2 * ‖f s‖ * ‖deriv f s‖)
      ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (2 * M * ‖deriv f s‖) := by gcongr
    _ = 2 * M * ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ‖deriv f s‖) := by ring

private lemma regularized_alikhanov_integral_nonneg {α a t ε : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hat : a < t) (hε : 0 < ε) (hf : AbsolutelyContinuousOnInterval f a t) :
    0 ≤ ∫ s in Ioo a t, (t - s + ε) ^ (-α) * deriv f s * (f t - f s) := by
  let K : ℝ → ℝ := fun s ↦ (t - s + ε) ^ (-α)
  let g : ℝ → ℝ := fun s ↦ -(1 / 2) * (f t - f s) ^ 2
  have hpos : ∀ s ∈ uIcc a t, 0 < t - s + ε := fun s hs ↦ by
    rw [uIcc_of_le hat.le] at hs; linarith [hs.2]
  have hK_deriv : ∀ s ∈ uIcc a t, HasDerivAt K (α * (t - s + ε) ^ (-α - 1)) s := fun s hs ↦ by
    have hd_in : HasDerivAt (fun u : ℝ ↦ t - u + ε) (-1) s :=
      ((hasDerivAt_id' s).const_sub t).add_const ε
    exact (hd_in.rpow_const (p := -α) (Or.inl (hpos s hs).ne')).congr_deriv (by ring)
  have hK_ac : AbsolutelyContinuousOnInterval K a t :=
    (((contDiffOn_const.sub contDiffOn_id).add contDiffOn_const).rpow_const_of_ne
      fun s hs ↦ (hpos s hs).ne').absolutelyContinuousOnInterval
  have hφ : ContDiff ℝ 1 (fun y : ℝ ↦ -(1 / 2 : ℝ) * (f t - y) ^ 2) := by fun_prop
  have hg_ac : AbsolutelyContinuousOnInterval g a t :=
    hf.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt
  have hibp := hK_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  have hlhs : (∫ s in a..t, K s * deriv g s) =
      ∫ s in Ioo a t, K s * deriv f s * (f t - f s) := by
    have hae : (∫ s in a..t, K s * deriv g s) =
        ∫ s in a..t, K s * (deriv f s * (f t - f s)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hf.ae_differentiableAt] with s hdiff hmem
      have hd_sub : HasDerivAt (fun u ↦ f t - f u) (-deriv f s) s :=
        (hdiff (uIoc_subset_uIcc hmem)).hasDerivAt.const_sub (f t)
      have hd_g : HasDerivAt g (-(1 / 2) * (2 * (f t - f s) ^ (2 - 1) * (-deriv f s))) s :=
        (hd_sub.pow 2).const_mul (-(1 / 2))
      rw [hd_g.deriv, pow_one]; ring
    rw [hae, intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hgt : g t = 0 := by simp [g]
  have hbnd : 0 ≤ -(K a * g a) := by
    dsimp only [K, g]
    have h1 : 0 ≤ (t - a + ε) ^ (-α) := Real.rpow_nonneg (by linarith) _
    nlinarith [sq_nonneg (f t - f a)]
  have hint_neg : 0 ≤ -∫ s in a..t, deriv K s * g s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hat.le fun s hs ↦ ?_
    have hmem : s ∈ uIcc a t := by rwa [uIcc_of_le hat.le]
    rw [(hK_deriv s hmem).deriv]
    dsimp only [g]
    have h1 : 0 ≤ (t - s + ε) ^ (-α - 1) := Real.rpow_nonneg (hpos s hmem).le _
    rw [show -(α * (t - s + ε) ^ (-α - 1) * (-(1 / 2) * (f t - f s) ^ 2)) =
      (α / 2) * ((t - s + ε) ^ (-α - 1) * (f t - f s) ^ 2) by ring]
    positivity
  rw [← hlhs, hibp, hgt, mul_zero]; linarith

/-- **Alikhanov's quadratic Caputo fractional derivative inequality (scalar form)**:
for $0 < \alpha < 1$, $f : \mathbb{R} \to \mathbb{R}$ absolutely continuous on $[a, T]$, and
$t \in (a, T]$ such that $f'$ is Riemann–Liouville integrable of order $1 - \alpha$ anchored at $a$
at $t$, $\frac{1}{2}\,({}^C D_{a^+}^\alpha (f^2))(t) \le f(t)\,({}^C D_{a^+}^\alpha f)(t)$. -/
theorem caputoDeriv_sq_div_two_le {α a T t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : AbsolutelyContinuousOnInterval f a T)
    (ht : t ∈ Ioc a T) (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t) :
    (1 / 2) * caputoDeriv α a (fun s ↦ f s ^ 2) t ≤ f t * caputoDeriv α a f t := by
  have hat : a < t := ht.1
  have haT : a ≤ T := (hat.trans_le ht.2).le
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hf_at : AbsolutelyContinuousOnInterval f a t :=
    hf.mono (by rw [uIcc_of_le hat.le, uIcc_of_le haT]; exact Icc_subset_Icc_right ht.2)
  have hint_sq := riemannLiouvilleIntegrable_deriv_sq hα1 hf ht hint
  have hdiff_eq : f t * caputoDeriv α a f t - (1 / 2) * caputoDeriv α a (fun s ↦ f s ^ 2) t =
      (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo a t, (t - s) ^ (-α) * deriv f s * (f t - f s) := by
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint.const_mul (f t)) (hint_sq.const_mul (1 / 2)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_deriv_sq_eq_on_Ioo hf ht] with s hdsq
    rw [hdsq, smul_eq_mul, smul_eq_mul, show 1 - α - 1 = -α by ring]; ring
  suffices hnn : 0 ≤ ∫ s in Ioo a t, (t - s) ^ (-α) * deriv f s * (f t - f s) by
    linarith [mul_nonneg (inv_nonneg.mpr hG.le) hnn]
  obtain ⟨M, hM⟩ := hf_at.exists_bound
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
  let F : ℕ → ℝ → ℝ := fun n s ↦ (t - s + ε n) ^ (-α) * deriv f s * (f t - f s)
  have hdom : IntegrableOn
      (fun s ↦ 2 * M * Real.Gamma (1 - α) *
        ‖((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv f s‖) (Ioo a t) :=
    hint.norm.const_mul (2 * M * Real.Gamma (1 - α))
  have htend : Tendsto (fun n ↦ ∫ s in Ioo a t, F n s) atTop
      (𝓝 (∫ s in Ioo a t, (t - s) ^ (-α) * deriv f s * (f t - f s))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · have hm1 : AEStronglyMeasurable (fun s ↦ (t - s + ε n) ^ (-α))
          (volume.restrict (Ioo a t)) :=
        (((measurable_const.sub measurable_id).add measurable_const).pow_const
          _).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s ↦ f t - f s) (volume.restrict (Ioo a t)) :=
        (continuousOn_const.sub (hf_at.continuousOn.mono
          (by rw [uIcc_of_le hat.le]; exact Ioo_subset_Icc_self))).aestronglyMeasurable
          measurableSet_Ioo
      exact (hm1.mul (aestronglyMeasurable_deriv f _)).mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have htsε : 0 < t - s + ε n := add_pos hts (hε_pos n)
      have hK_le : (t - s + ε n) ^ (-α) ≤ (t - s) ^ (-α) := by
        rw [Real.rpow_neg htsε.le, Real.rpow_neg hts.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hts α)
          (Real.rpow_le_rpow hts.le (by linarith [hε_pos n]) hα0.le)
      have hfs : ‖f t - f s‖ ≤ 2 * M := by
        calc ‖f t - f s‖ ≤ ‖f t‖ + ‖f s‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM t right_mem_uIcc)
              (hM s (by rw [uIcc_of_le hat.le]; exact Ioo_subset_Icc_self hs))
          _ = 2 * M := by ring
      dsimp only [F]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg htsε.le _), norm_smul,
        show 1 - α - 1 = -α by ring, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts.le _)
          hG.le)]
      calc (t - s + ε n) ^ (-α) * ‖deriv f s‖ * ‖f t - f s‖
          ≤ (t - s) ^ (-α) * ‖deriv f s‖ * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)) hfs
              (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hts.le _) (norm_nonneg _))
        _ = 2 * M * Real.Gamma (1 - α) * ((t - s) ^ (-α) / Real.Gamma (1 - α) * ‖deriv f s‖) := by
            field_simp [hG.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hin : Tendsto (fun n ↦ t - s + ε n) atTop (𝓝 (t - s)) := by
        simpa using tendsto_const_nhds.add hε_lim
      exact (((Real.continuousAt_rpow_const (t - s) (-α)
        (Or.inl hts.ne')).tendsto.comp hin).mul_const (deriv f s)).mul_const (f t - f s)
  exact ge_of_tendsto' htend fun n ↦ regularized_alikhanov_integral_nonneg hα0 hat (hε_pos n) hf_at

/-- Factor-$2$ scalar form of Alikhanov's Caputo fractional derivative inequality:
$({}^C D_{a^+}^\alpha (f^2))(t) \le 2 f(t)\,({}^C D_{a^+}^\alpha f)(t)$. -/
theorem caputoDeriv_sq_le {α a T t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : AbsolutelyContinuousOnInterval f a T)
    (ht : t ∈ Ioc a T) (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t) :
    caputoDeriv α a (fun s ↦ f s ^ 2) t ≤ 2 * f t * caputoDeriv α a f t := by
  linarith [caputoDeriv_sq_div_two_le hα0 hα1 hf ht hint]

/-- On any real inner product space $H$, if $f : \mathbb{R} \to H$ is absolutely continuous on
$[a, T]$, then $s \mapsto \|f(s)\|^2$ is absolutely continuous on $[a, T]$. -/
theorem absolutelyContinuousOnInterval_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a T : ℝ} {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a T) :
    AbsolutelyContinuousOnInterval (fun s ↦ ‖f s‖ ^ 2) a T :=
  hf.comp_of_contDiffAt fun _ _ ↦ (contDiff_norm_sq ℝ (E := H) (n := 1)).contDiffAt

/-- On a finite-dimensional real inner product space $H$, if $f : \mathbb{R} \to H$ is absolutely
continuous on $[a, T]$ and $\|f'\|$ is Riemann–Liouville integrable of order $1 - \alpha$
($\alpha < 1$) at $t \in (a, T]$, then $(\|f(\cdot)\|^2)'$ is Riemann–Liouville integrable of order
$1 - \alpha$ at $t$. -/
theorem riemannLiouvilleIntegrable_deriv_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {α a T t : ℝ} {f : ℝ → H} (hα1 : α < 1)
    (hf : AbsolutelyContinuousOnInterval f a T) (ht : t ∈ Ioc a T)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t) :
    RiemannLiouvilleIntegrable (1 - α) a (deriv fun s ↦ ‖f s‖ ^ 2) t := by
  have haT : a ≤ T := (ht.1.trans_le ht.2).le
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv (fun u ↦ ‖f u‖ ^ 2) s)
      (volume.restrict (Ioo a t)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const
      _).aestronglyMeasurable measurableSet_Ioo).smul (aestronglyMeasurable_deriv _ _)
  have hae_d : ∀ᵐ s ∂volume.restrict (Ioo a t),
      deriv (fun u ↦ ‖f u‖ ^ 2) s = 2 * ⟪f s, deriv f s⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hdiff
    have hmem : s ∈ uIcc a T := by rw [uIcc_of_le haT]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have heq : (fun u ↦ ‖f u‖ ^ 2) = fun u ↦ ⟪f u, f u⟫ :=
      funext fun u ↦ (real_inner_self_eq_norm_sq (f u)).symm
    rw [heq, deriv_inner_apply ℝ (hdiff hmem) (hdiff hmem), real_inner_comm (deriv f s) (f s)]
    ring
  rw [riemannLiouvilleIntegrable_iff]
  refine (hint.norm.const_mul (2 * M)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_d] with s hs hd
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hfs : ‖f s‖ ≤ M := hM s (by rw [uIcc_of_le haT]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  rw [hd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG), abs_of_nonneg (norm_nonneg _),
    abs_mul, abs_two]
  calc (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (2 * |⟪f s, deriv f s⟫|)
      ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (2 * (‖f s‖ * ‖deriv f s‖)) := by
        gcongr; exact abs_real_inner_le_norm (f s) (deriv f s)
    _ ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * (2 * (M * ‖deriv f s‖)) := by gcongr
    _ = 2 * M * ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) * ‖deriv f s‖) := by ring

/-- **Alikhanov's quadratic Caputo fractional derivative inequality (inner product space form)**:
on a finite-dimensional real inner product space $H$, for $0 < \alpha < 1$, $f : \mathbb{R} \to H$
absolutely continuous on $[a, T]$, and $t \in (a, T]$ such that $\|f'\|$ is Riemann–Liouville
integrable of order $1 - \alpha$ anchored at $a$ at $t$,
$\frac{1}{2}\,({}^C D_{a^+}^\alpha \|f(\cdot)\|^2)(t) \le \langle f(t),\,({}^C D_{a^+}^\alpha
f)(t)\rangle$. -/
theorem caputoDeriv_norm_sq_div_two_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {α a T t : ℝ} {f : ℝ → H} (hα0 : 0 < α) (hα1 : α < 1)
    (hf : AbsolutelyContinuousOnInterval f a T) (ht : t ∈ Ioc a T)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t) :
    (1 / 2) * caputoDeriv α a (fun s ↦ ‖f s‖ ^ 2) t ≤ ⟪f t, caputoDeriv α a f t⟫ := by
  have haT : a ≤ T := (ht.1.trans_le ht.2).le
  have hint_vec : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t :=
    (riemannLiouvilleIntegrable_deriv_norm_iff hα1).mp hint
  let b := stdOrthonormalBasis ℝ H
  let L : Fin (Module.finrank ℝ H) → H →L[ℝ] ℝ := fun i ↦ innerSL ℝ (b i)
  let c : Fin (Module.finrank ℝ H) → ℝ → ℝ := fun i s ↦ L i (f s)
  have hc_ac : ∀ i, AbsolutelyContinuousOnInterval (c i) a T := fun i ↦
    (L i).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hae_diff : ∀ᵐ s ∂volume.restrict (Ioo a t), DifferentiableAt ℝ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hdiff
    exact hdiff (by rw [uIcc_of_le haT]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hc_deriv : ∀ i, ∀ᵐ s ∂volume.restrict (Ioo a t), deriv (c i) s = L i (deriv f s) :=
    fun i ↦ by
      filter_upwards [hae_diff] with s hds
      exact ((L i).hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt).deriv
  have hc_int : ∀ i, RiemannLiouvilleIntegrable (1 - α) a (deriv (c i)) t := fun i ↦ by
    rw [riemannLiouvilleIntegrable_iff]
    refine ((L i).integrable_comp hint_vec).congr ?_
    filter_upwards [hc_deriv i] with s hds
    simp [hds]
  have hc_cap : ∀ i, caputoDeriv α a (c i) t = ⟪b i, caputoDeriv α a f t⟫ := fun i ↦ by
    change ∫ s in Ioo a t, ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv (c i) s =
      L i (∫ s in Ioo a t, ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv f s)
    rw [← (L i).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [hc_deriv i] with s hds; simp [hds]
  have hnorm_eq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ ∑ i, (c i s) ^ 2 :=
    funext fun s ↦ by simpa [c, L] using (b.sum_sq_inner_right (f s)).symm
  have hsum_deriv : ∀ᵐ s ∂volume.restrict (Ioo a t),
      deriv (fun u ↦ ∑ i, (c i u) ^ 2) s = (∑ i, deriv (fun u ↦ (c i u) ^ 2)) s := by
    filter_upwards [hae_diff] with s hds
    have hdi : ∀ i, HasDerivAt (fun u ↦ (c i u) ^ 2)
        (deriv (fun u ↦ (c i u) ^ 2) s) s := fun i ↦
      (((L i).differentiableAt.comp s hds).pow 2).hasDerivAt
    simpa [Finset.sum_apply] using (HasDerivAt.fun_sum fun i _ ↦ hdi i).deriv
  have hsq_int : ∀ i, RiemannLiouvilleIntegrable (1 - α) a (deriv fun u ↦ (c i u) ^ 2) t :=
    fun i ↦ riemannLiouvilleIntegrable_deriv_sq hα1 (hc_ac i) ht (hc_int i)
  have hcap_sum : caputoDeriv α a (fun s ↦ ‖f s‖ ^ 2) t =
      ∑ i, caputoDeriv α a (fun s ↦ (c i s) ^ 2) t := by
    rw [hnorm_eq, caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - α) a (deriv fun u ↦ ∑ i, (c i u) ^ 2) t =
        riemannLiouvilleIntegral (1 - α) a (∑ i, deriv fun u ↦ (c i u) ^ 2) t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [hsum_deriv] with s hds
      rw [hds]
    let sub := riemannLiouvilleIntegrableSubmodule (1 - α) a ℝ t
    let elem : Fin (Module.finrank ℝ H) → sub := fun i ↦ ⟨deriv fun u ↦ (c i u) ^ 2, hsq_int i⟩
    have hmap := map_sum (riemannLiouvilleLinearMap (1 - α) a (E := ℝ) t) elem Finset.univ
    rw [riemannLiouvilleLinearMap_apply, Submodule.coe_sum] at hmap
    rw [hcongr]
    exact hmap
  rw [hcap_sum, Finset.mul_sum, ← b.sum_inner_mul_inner (f t) (caputoDeriv α a f t)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc (1 / 2) * caputoDeriv α a (fun s ↦ (c i s) ^ 2) t
      ≤ c i t * caputoDeriv α a (c i) t :=
        caputoDeriv_sq_div_two_le hα0 hα1 (hc_ac i) ht (hc_int i)
    _ = ⟪f t, b i⟫ * ⟪b i, caputoDeriv α a f t⟫ := by
        rw [hc_cap i]; dsimp only [c, L]; rw [innerSL_apply_apply, real_inner_comm]

/-- Factor-$2$ inner-product form of Alikhanov's Caputo fractional derivative inequality:
$({}^C D_{a^+}^\alpha \|f(\cdot)\|^2)(t) \le 2 \langle f(t),\,({}^C D_{a^+}^\alpha f)(t)\rangle$. -/
theorem caputoDeriv_norm_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {α a T t : ℝ} {f : ℝ → H} (hα0 : 0 < α) (hα1 : α < 1)
    (hf : AbsolutelyContinuousOnInterval f a T) (ht : t ∈ Ioc a T)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖deriv f s‖) t) :
    caputoDeriv α a (fun s ↦ ‖f s‖ ^ 2) t ≤ 2 * ⟪f t, caputoDeriv α a f t⟫ := by
  linarith [caputoDeriv_norm_sq_div_two_le hα0 hα1 hf ht hint]

/-- Non-vacuity and strictness witness for Alikhanov's quadratic Caputo inequality: on $[0, 1]$ at
$\alpha = 1/2$ and $t = 1$, the linear trajectory $f(s) = s$ satisfies all hypotheses of
`caputoDeriv_sq_div_two_le` with strict inequality
$\frac{1}{2}\,({}^C D_{0^+}^{1/2} (s \mapsto s^2))(1) = \frac{4}{3\sqrt{\pi}} <
\frac{2}{\sqrt{\pi}} = 1 \cdot ({}^C D_{0^+}^{1/2} \mathrm{id})(1)$. -/
theorem caputoDeriv_sq_div_two_lt_id_witness :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) 0 1 ∧
      RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv fun s : ℝ ↦ s) 1 ∧
      (1 / 2) * caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s ^ 2) 1 <
        (1 : ℝ) * caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s) 1 := by
  have hac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) 0 1 :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have hint : RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv fun s : ℝ ↦ s) 1 := by
    rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id]
    exact ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const
  refine ⟨hac, hint, ?_⟩
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s) 1 = 2 / Real.sqrt Real.pi := by
    have hpow := caputoDeriv_sub_rpow (α := 1 / 2) (β := 1) (a := 0) (x := 1)
      (by norm_num) one_pos zero_lt_one
    rw [show (fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) = fun s : ℝ ↦ s from funext fun _ ↦ by simp,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
      show (2 : ℝ) - 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, sub_zero, Real.one_rpow, mul_one] at hpow
    rw [hpow]; field_simp [hsp.ne']
  have h2 : caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ s ^ 2) 1 = 8 / (3 * Real.sqrt Real.pi) := by
    have hpow := caputoDeriv_sub_rpow (α := 1 / 2) (β := 2) (a := 0) (x := 1)
      (by norm_num) two_pos zero_lt_one
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two, mul_one]
    have hG52 : Real.Gamma (2 + 1 - (1 / 2 : ℝ)) = (3 / 4) * Real.sqrt Real.pi := by
      rw [show (2 : ℝ) + 1 - 1 / 2 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [show (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) = fun s : ℝ ↦ s ^ 2 from funext fun _ ↦ by simp,
      sub_zero, Real.one_rpow, mul_one, hG52, show (2 : ℝ) + 1 = 3 by norm_num, hG3] at hpow
    rw [hpow]; field_simp [hsp.ne']; norm_num
  rw [h1, h2, one_mul, show (1 / 2 : ℝ) * (8 / (3 * Real.sqrt Real.pi)) =
    4 / (3 * Real.sqrt Real.pi) by ring, div_lt_div_iff₀ (by positivity) hsp]
  linarith

end AlikhanovQuadratic

/-! ### Part 3: Mittag-Leffler Variation of Constants and Linear Caputo Gronwall -/

section CaputoGronwall

private noncomputable def mlResolvent (α q u : ℝ) : ℝ :=
  u ^ (α - 1) * Real.mittagLeffler α α (-q * u ^ α)

private lemma measurable_mlResolvent {α : ℝ} (hα0 : 0 < α) (q : ℝ) :
    Measurable (mlResolvent α q) :=
  (measurable_id.pow_const _).fun_mul
    ((Real.contDiff_mittagLeffler hα0 α).continuous.measurable.comp
      (measurable_const.fun_mul (measurable_id.pow_const _)))

private lemma mlResolvent_pos_and_le {α q u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q) (hu : 0 < u) :
    0 < mlResolvent α q u ∧ mlResolvent α q u ≤ u ^ (α - 1) * (Real.Gamma α)⁻¹ := by
  have hqu : 0 ≤ q * u ^ α := mul_nonneg hq (Real.rpow_nonneg hu.le _)
  refine ⟨mul_pos (Real.rpow_pos_of_pos hu _) ?_,
    mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le _)⟩
  · rw [neg_mul]; exact Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hqu
  · rw [neg_mul]; exact Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl hqu

private lemma integrableOn_mlResolvent_sub {α q a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q) (hat : a < t) :
    IntegrableOn (fun τ ↦ mlResolvent α q (t - τ)) (Ioo a t) := by
  have hpow : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) (Ioo a t) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := a) (q := t) (α := 0) (β := α - 1) neg_one_lt_zero (by linarith))).congr_fun
      (fun τ hτ ↦ ?_) measurableSet_Ioo
    simp [abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
  refine (hpow.mul_const (Real.Gamma α)⁻¹).mono'
    ((measurable_mlResolvent hα0 q).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  obtain ⟨h0, hle⟩ := mlResolvent_pos_and_le hα0 hα1 hq (sub_pos.mpr hτ.2)
  rwa [Real.norm_of_nonneg h0.le]

private lemma simplex_mittagLeffler_integral {α q s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hst : s < t) :
    (Real.Gamma (1 - α))⁻¹ *
        (∫ τ in Ioo s t, mlResolvent α q (t - τ) * (τ - s) ^ (-α)) =
      Real.mittagLefflerOne α (-q * (t - s) ^ α) := by
  set L : ℝ := t - s
  have hL : 0 < L := sub_pos.mpr hst
  let φ : ℝ → ℝ := fun u ↦ mlResolvent α q u * (L - u) ^ (-α)
  have hshift : (∫ τ in Ioo s t, mlResolvent α q (t - τ) * (τ - s) ^ (-α)) =
      ∫ u in (0 : ℝ)..L, φ u := by
    have hcomp := intervalIntegral.integral_comp_sub_left φ t (a := s) (b := t)
    simp only [sub_self] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le, ← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [φ, L]; rw [show t - s - (t - τ) = τ - s by ring]
  have hscale : (∫ u in (0 : ℝ)..L, φ u) =
      ∫ σ in (0 : ℝ)..1, (1 - σ) ^ (1 - α - 1) * σ ^ (α - 1) *
        Real.mittagLeffler α α ((-q * L ^ α) * σ ^ α) := by
    have hmul := intervalIntegral.integral_comp_mul_left φ (a := (0 : ℝ)) (b := 1) hL.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    rw [show (∫ u in (0 : ℝ)..L, φ u) = L * ∫ σ in (0 : ℝ)..1, φ (L * σ) by
        rw [hmul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul],
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
    have hσ0 : 0 < σ := hσ.1
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ.2
    dsimp only [φ, mlResolvent]
    rw [show L - L * σ = L * (1 - σ) by ring,
      Real.mul_rpow hL.le hσ0.le, Real.mul_rpow hL.le hσ0.le, Real.mul_rpow hL.le h1σ.le,
      show 1 - α - 1 = -α by ring, show -q * (L ^ α * σ ^ α) = (-q * L ^ α) * σ ^ α by ring]
    have hLcancel : L * (L ^ (α - 1) * L ^ (-α)) = 1 := by
      rw [← Real.rpow_add hL, show α - 1 + -α = -1 by ring, Real.rpow_neg_one,
        mul_inv_cancel₀ hL.ne']
    linear_combination (1 - σ) ^ (-α) * σ ^ (α - 1) *
      Real.mittagLeffler α α ((-q * L ^ α) * σ ^ α) * hLcancel
  rw [hshift, hscale, ← Real.mittagLeffler_eq_integral_beta hα0 hα1 (-q * L ^ α),
    ← Real.mittagLefflerOne_def]

private lemma integrableOn_and_fubini_mittagLeffler_caputoDeriv {α q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q)
    (hx : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Icc a T) :
    IntegrableOn (fun τ ↦ mlResolvent α q (t - τ) * caputoDeriv α a x τ) (Ioo a t) ∧
      (∫ τ in Ioo a t, mlResolvent α q (t - τ) * caputoDeriv α a x τ) =
        ∫ s in Ioo a t, Real.mittagLefflerOne α (-q * (t - s) ^ α) * deriv x s := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [integrableOn_empty]
  · have haT : a ≤ T := hat.le.trans ht.2
    have hx_at : AbsolutelyContinuousOnInterval x a t :=
      hx.mono (by rw [uIcc_of_le hat.le, uIcc_of_le haT]; exact Icc_subset_Icc_right ht.2)
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
    let μ : Measure ℝ := volume.restrict (Ioo a t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
    have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
    let K' : ℝ × ℝ → ℝ := S.indicator fun p ↦
      mlResolvent α q (t - p.2) * (((p.2 - p.1) ^ (-α) / Real.Gamma (1 - α)) * deriv x p.1)
    have hK'_meas : Measurable K' := by
      refine Measurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ mlResolvent α q (t - p.2) :=
        (measurable_mlResolvent hα0 q).comp (measurable_const.sub measurable_snd)
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (-α) / Real.Gamma (1 - α) :=
        ((measurable_snd.sub measurable_fst).pow_const _).div_const _
      have hm3 : Measurable fun p : ℝ × ℝ ↦ deriv x p.1 :=
        (stronglyMeasurable_deriv x).measurable.comp measurable_fst
      exact hm1.fun_mul (hm2.fun_mul hm3)
    have hK'_slice : ∀ s ∈ Ioo a t, ∀ τ ∈ Ioo a t,
        K' (s, τ) = (Ioo s t).indicator
          (fun τ ↦ mlResolvent α q (t - τ) *
            (((τ - s) ^ (-α) / Real.Gamma (1 - α)) * deriv x s)) τ := by
      intro s hs τ hτ
      by_cases hsτ : s < τ
      · have hmem : τ ∈ Ioo s t := ⟨hsτ, hτ.2⟩
        simp [K', S, hsτ, indicator_of_mem hmem]
      · simp [K', S, hsτ]
    have hK'_int : Integrable K' (μ.prod μ) := by
      rw [integrable_prod_iff hK'_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        have hbeta : IntegrableOn (fun τ : ℝ ↦ |τ - s| ^ (-α) * |τ - t| ^ (α - 1)) (Ioo s t) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp
            (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
              (p := s) (q := t) (α := -α) (β := α - 1) (by linarith) (by linarith))
        have hslice_int : IntegrableOn
            (fun τ ↦ mlResolvent α q (t - τ) *
              (((τ - s) ^ (-α) / Real.Gamma (1 - α)) * deriv x s)) (Ioo s t) := by
          have hm : Measurable fun τ : ℝ ↦ mlResolvent α q (t - τ) *
              (((τ - s) ^ (-α) / Real.Gamma (1 - α)) * deriv x s) :=
            ((measurable_mlResolvent hα0 q).comp (measurable_const.sub measurable_id)).fun_mul
              ((((measurable_id.sub measurable_const).pow_const _).div_const _).fun_mul
                measurable_const)
          refine (hbeta.const_mul
            (|deriv x s| / (Real.Gamma α * Real.Gamma (1 - α)))).mono' hm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hτs : 0 < τ - s := sub_pos.mpr hτ.1
          have htτ : 0 < t - τ := sub_pos.mpr hτ.2
          obtain ⟨hR0, hRle⟩ := mlResolvent_pos_and_le hα0 hα1 hq htτ
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hR0.le,
            Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hτs.le _) hG1α.le),
            Real.norm_eq_abs, abs_of_pos hτs, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
          calc mlResolvent α q (t - τ) * ((τ - s) ^ (-α) / Real.Gamma (1 - α) * |deriv x s|)
              ≤ ((t - τ) ^ (α - 1) * (Real.Gamma α)⁻¹) *
                  ((τ - s) ^ (-α) / Real.Gamma (1 - α) * |deriv x s|) :=
                mul_le_mul_of_nonneg_right hRle (by positivity)
            _ = |deriv x s| / (Real.Gamma α * Real.Gamma (1 - α)) *
                  ((τ - s) ^ (-α) * (t - τ) ^ (α - 1)) := by field_simp [hGα.ne', hG1α.ne']
        have hind : Integrable ((Ioo s t).indicator fun τ ↦
            mlResolvent α q (t - τ) * (((τ - s) ^ (-α) / Real.Gamma (1 - α)) * deriv x s)) μ := by
          rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
        exact hind.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          exact (hK'_slice s hs τ hτ).symm)
      · have hdx : Integrable (fun s ↦ ‖deriv x s‖) μ :=
          (hx_at.integrableOn_deriv_Ioc.mono_set Ioo_subset_Ioc_self).norm
        refine hdx.mono' hK'_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq : (∫ τ, ‖K' (s, τ)‖ ∂μ) =
            ‖deriv x s‖ * ((Real.Gamma (1 - α))⁻¹ *
              ∫ τ in Ioo s t, mlResolvent α q (t - τ) * (τ - s) ^ (-α)) := by
          calc ∫ τ, ‖K' (s, τ)‖ ∂μ
              = ∫ τ, (Ioo s t).indicator (fun τ ↦
                  ‖deriv x s‖ * ((Real.Gamma (1 - α))⁻¹ *
                    (mlResolvent α q (t - τ) * (τ - s) ^ (-α)))) τ ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
                rw [hK'_slice s hs τ hτ, norm_indicator_eq_indicator_norm]
                by_cases hsτ : τ ∈ Ioo s t
                · rw [indicator_of_mem hsτ, indicator_of_mem hsτ, norm_mul, norm_mul,
                    Real.norm_of_nonneg
                      (mlResolvent_pos_and_le hα0 hα1 hq (sub_pos.mpr hsτ.2)).1.le,
                    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hsτ.1).le _)
                      hG1α.le)]
                  ring
                · simp [indicator_of_notMem hsτ]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
                integral_const_mul, integral_const_mul]
        rw [heq, simplex_mittagLeffler_integral hα0 hα1 hs.2]
        have hml_le : Real.mittagLefflerOne α (-q * (t - s) ^ α) ≤ 1 := by
          rw [Real.mittagLefflerOne_def, neg_mul]
          simpa only [Real.Gamma_one, inv_one] using
            Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le hα1.le
              (mul_nonneg hq (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
        exact mul_le_of_le_one_right (norm_nonneg _) hml_le
    let K : ℝ × ℝ → ℝ := fun p ↦ K' p.swap
    have hK_int : IntegrableOn K (Ioo a t ×ˢ Ioo a t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; exact hK'_int.swap
    have hslice_τ : ∀ τ ∈ Ioo a t,
        (∫ s in Ioo a t, K (τ, s)) = mlResolvent α q (t - τ) * caputoDeriv α a x τ := fun τ hτ ↦ by
      have hsub : Ioo a τ ⊆ Ioo a t := Ioo_subset_Ioo_right hτ.2.le
      have hcongr : (∫ s in Ioo a t, K (τ, s)) = ∫ s in Ioo a t, (Ioo a τ).indicator (fun s ↦
          mlResolvent α q (t - τ) * (((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s))
          s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hsτ : s < τ
        · have hmem : s ∈ Ioo a τ := ⟨hs.1, hsτ⟩
          simp [K, K', S, hsτ, indicator_of_mem hmem, smul_eq_mul, show 1 - α - 1 = -α by ring]
        · simp [K, K', S, hsτ]
      rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_const_mul, caputoDeriv_def, riemannLiouvilleIntegral_def]
    have hslice_s : ∀ s ∈ Ioo a t,
        (∫ τ in Ioo a t, K' (s, τ)) = Real.mittagLefflerOne α (-q * (t - s) ^ α) * deriv x s :=
      fun s hs ↦ by
        have hsub : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        have hcongr : (∫ τ in Ioo a t, K' (s, τ)) = ∫ τ in Ioo a t, (Ioo s t).indicator
            (fun τ ↦ deriv x s *
              ((Real.Gamma (1 - α))⁻¹ * (mlResolvent α q (t - τ) * (τ - s) ^ (-α)))) τ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          rw [hK'_slice s hs τ hτ]
          by_cases hsτ : τ ∈ Ioo s t
          · simp [indicator_of_mem hsτ]; ring
          · simp [indicator_of_notMem hsτ]
        rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_const_mul, integral_const_mul, simplex_mittagLeffler_integral hα0 hα1 hs.2,
          mul_comm]
    refine ⟨hK'_int.swap.integral_prod_left.congr ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact hslice_τ τ hτ
    · have hlhs : (∫ τ in Ioo a t, mlResolvent α q (t - τ) * caputoDeriv α a x τ) =
          ∫ τ in Ioo a t, ∫ s in Ioo a t, K (τ, s) :=
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ (hslice_τ τ hτ).symm
      have hrhs : (∫ s in Ioo a t, ∫ τ in Ioo a t, K' (s, τ)) =
          ∫ s in Ioo a t, Real.mittagLefflerOne α (-q * (t - s) ^ α) * deriv x s :=
        setIntegral_congr_fun measurableSet_Ioo hslice_s
      have hK'_prod : IntegrableOn K' (Ioo a t ×ˢ Ioo a t) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]; exact hK'_int
      rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
        show (fun z : ℝ × ℝ ↦ K z.swap) = K' from rfl, setIntegral_prod K' hK'_prod, hrhs]

/-- Integrability of the Mittag-Leffler resolvent integrand in the variation-of-constants formula
for a scalar function $x$ absolutely continuous on $[a, T]$. -/
theorem integrableOn_mittagLeffler_mul_caputoDeriv_add {α q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q)
    (hx : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Icc a T) :
    IntegrableOn (fun τ ↦ (t - τ) ^ (α - 1) *
      Real.mittagLeffler α α (-q * (t - τ) ^ α) * (caputoDeriv α a x τ + q * x τ)) (Ioo a t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [integrableOn_empty]
  · have haT : a ≤ T := hat.le.trans ht.2
    have hint1 := (integrableOn_and_fubini_mittagLeffler_caputoDeriv hα0 hα1 hq hx ht).1
    obtain ⟨M, hM⟩ := hx.exists_bound
    have hint2 : IntegrableOn (fun τ ↦ mlResolvent α q (t - τ) * (q * x τ)) (Ioo a t) := by
      have hm : AEStronglyMeasurable (fun τ ↦ mlResolvent α q (t - τ) * (q * x τ))
          (volume.restrict (Ioo a t)) :=
        (((measurable_mlResolvent hα0 q).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          ((continuousOn_const.mul (hx.continuousOn.mono
            (by rw [uIcc_of_le haT]; exact fun τ hτ ↦ ⟨(mem_Ioo.mp hτ).1.le,
              (mem_Ioo.mp hτ).2.le.trans ht.2⟩))).aestronglyMeasurable measurableSet_Ioo)
      refine ((integrableOn_mlResolvent_sub hα0 hα1 hq hat).mul_const (q * M)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have h0 := (mlResolvent_pos_and_le hα0 hα1 hq (sub_pos.mpr hτ.2)).1
      have hxτ : ‖x τ‖ ≤ M :=
        hM τ (by rw [uIcc_of_le haT]; exact ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxτ hq) h0.le
    refine (hint1.add hint2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
    simp [Pi.add_apply, mlResolvent, mul_add]

/-- **Exact Mittag-Leffler resolvent variation-of-constants identity**: for $0 < \alpha < 1$,
$q \ge 0$, $x : \mathbb{R} \to \mathbb{R}$ absolutely continuous on $[a, T]$, and $t \in [a, T]$,
$$x(t) - x(a)\,E_\alpha\bigl(-q(t - a)^\alpha\bigr)
  = \int_a^t (t - \tau)^{\alpha - 1}\,E_{\alpha, \alpha}\bigl(-q(t - \tau)^\alpha\bigr)\,
    \bigl(({}^C D_{a^+}^\alpha x)(\tau) + q x(\tau)\bigr)\,\mathrm{d}\tau.$$ -/
theorem sub_mittagLefflerOne_eq_integral_caputoDeriv_add {α q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 ≤ q)
    (hx : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Icc a T) :
    x t - x a * Real.mittagLefflerOne α (-q * (t - a) ^ α) =
      ∫ τ in Ioo a t, (t - τ) ^ (α - 1) *
        Real.mittagLeffler α α (-q * (t - τ) ^ α) * (caputoDeriv α a x τ + q * x τ) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [Real.zero_rpow hα0.ne']
  · have haT : a ≤ T := hat.le.trans ht.2
    have hx_at : AbsolutelyContinuousOnInterval x a t :=
      hx.mono (by rw [uIcc_of_le hat.le, uIcc_of_le haT]; exact Icc_subset_Icc_right ht.2)
    obtain ⟨hint1, hfub⟩ := integrableOn_and_fubini_mittagLeffler_caputoDeriv hα0 hα1 hq hx ht
    have hint_all := integrableOn_mittagLeffler_mul_caputoDeriv_add hα0 hα1 hq hx ht
    have hint2 : IntegrableOn (fun τ ↦ mlResolvent α q (t - τ) * (q * x τ)) (Ioo a t) := by
      refine (hint_all.sub hint1).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      simp [Pi.sub_apply, mlResolvent, mul_add]
    let k : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-q * (t - s) ^ α)
    let k' : ℝ → ℝ := fun s ↦ q * mlResolvent α q (t - s)
    have hk_cont : ContinuousOn k (uIcc a t) := by
      rw [uIcc_of_le hat.le]
      exact (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_const.sub continuousOn_id) fun _ _ ↦ Or.inr hα0.le))
    have hk_deriv : ∀ s ∈ Ioo a t, HasDerivAt k (k' s) s := fun s hs ↦ by
      have hd1 := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-q) (sub_pos.mpr hs.2)
      exact (hd1.comp s ((hasDerivAt_id' s).const_sub t)).congr_deriv
        (by dsimp only [k', mlResolvent]; ring)
    have hk'_int : IntervalIntegrable k' volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le]
      exact (integrableOn_mlResolvent_sub hα0 hα1 hq hat).const_mul q
    have hk_ac : AbsolutelyContinuousOnInterval k a t :=
      hk_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
        (fun s hs ↦ hk_deriv s (by simpa [min_eq_left hat.le, max_eq_right hat.le] using hs))
        hk'_int
    have hibp := hk_ac.integral_mul_deriv_eq_deriv_mul hx_at
    rw [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le hat.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    have hkt : k t = 1 := by simp [k, Real.zero_rpow hα0.ne']
    have hdk_eq : (∫ s in Ioo a t, deriv k s * x s) =
        ∫ τ in Ioo a t, mlResolvent α q (t - τ) * (q * x τ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [(hk_deriv s hs).deriv]; dsimp only [k']; ring
    have hsplit : (∫ τ in Ioo a t, (t - τ) ^ (α - 1) *
          Real.mittagLeffler α α (-q * (t - τ) ^ α) * (caputoDeriv α a x τ + q * x τ)) =
        (∫ τ in Ioo a t, mlResolvent α q (t - τ) * caputoDeriv α a x τ) +
          ∫ τ in Ioo a t, mlResolvent α q (t - τ) * (q * x τ) := by
      rw [← integral_add hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp only [mlResolvent]; ring
    rw [hsplit, hfub, hibp, hkt, one_mul, hdk_eq]
    dsimp only [k]; ring

private lemma ae_caputoDeriv_comp_clm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α a T t : ℝ} {x : ℝ → E} (hα1 : α < 1)
    (hx : AbsolutelyContinuousOnInterval x a T) (hat : a < t) (htT : t ≤ T) (L : E →L[ℝ] ℝ) :
    ∀ᵐ τ ∂volume.restrict (Ioo a t), caputoDeriv α a (L ∘ x) τ = L (caputoDeriv α a x τ) := by
  have haT : a ≤ T := hat.le.trans htT
  have hae_int : ∀ᵐ τ ∂volume.restrict (Ioo a t),
      RiemannLiouvilleIntegrable (1 - α) a (deriv x) τ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_riemannLiouvilleIntegrable_deriv hα1 hx)] with τ hτ hmem
    exact (hτ ⟨hmem.1, hmem.2.trans_le htT⟩).2
  have hae_diff_all : ∀ᵐ s : ℝ, s ∈ uIcc a T → DifferentiableAt ℝ x s :=
    hx.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_int] with τ hτ hτint
  change ∫ s in Ioo a τ, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv (L ∘ x) s =
    L (∫ s in Ioo a τ, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv x s)
  rw [← L.integral_comp_comm hτint]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_diff_all] with s hs hds
  have hmem : s ∈ uIcc a T := by
    rw [uIcc_of_le haT]; exact ⟨hs.1.le, (hs.2.trans hτ.2).le.trans htT⟩
  rw [(L.hasFDerivAt.comp_hasDerivAt s (hds hmem).hasDerivAt).deriv, map_smul]

/-- On a finite-dimensional real normed space $E$, for $0 < \alpha < 1$, $x : \mathbb{R} \to E$
absolutely continuous on $[a, T]$, and $t \in [a, T]$, the Caputo derivative
${}^C D_{a^+}^\alpha x$ is Riemann–Liouville integrable of order $\alpha$ anchored at $a$ at
$t$. -/
theorem riemannLiouvilleIntegrable_caputoDeriv_of_ac {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α a T t : ℝ} {x : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Icc a T) :
    RiemannLiouvilleIntegrable α a (caputoDeriv α a x) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact riemannLiouvilleIntegrable_of_le le_rfl _
  · let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
    rw [riemannLiouvilleIntegrable_iff, IntegrableOn, ← e.integrable_comp_iff, integrable_pi_iff]
    intro i
    let L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (e : E →L[ℝ] _)
    have hLx_ac : AbsolutelyContinuousOnInterval (L ∘ x) a T :=
      L.lipschitzWith.comp_absolutelyContinuousOnInterval hx
    have hscalar := integrableOn_mittagLeffler_mul_caputoDeriv_add hα0 hα1 le_rfl hLx_ac ht
    simp only [neg_zero, zero_mul, Real.mittagLeffler_zero, add_zero] at hscalar
    refine hscalar.congr ?_
    filter_upwards [ae_caputoDeriv_comp_clm hα1 hx hat ht.2 L] with τ hcap_L
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, L] at hcap_L ⊢
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hcap_L, div_eq_mul_inv]

/-- **Caputo–Volterra right-inverse theorem on absolutely continuous curves**: on a
finite-dimensional real normed space $E$, for $0 < \alpha < 1$, $x : \mathbb{R} \to E$ absolutely
continuous on $[a, T]$, and $t \in [a, T]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha x))(t) = x(t) - x(a)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_ac {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α a T t : ℝ} {x : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Icc a T) :
    riemannLiouvilleIntegral α a (caputoDeriv α a x) t = x t - x a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · have hint_cap := riemannLiouvilleIntegrable_caputoDeriv_of_ac hα0 hα1 hx ht
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
    have hLx_ac : AbsolutelyContinuousOnInterval (L ∘ x) a T :=
      L.lipschitzWith.comp_absolutelyContinuousOnInterval hx
    have hscalar := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hα0 hα1 le_rfl hLx_ac ht
    simp only [neg_zero, zero_mul, Real.mittagLefflerOne_zero, mul_one,
      Real.mittagLeffler_zero, add_zero, Function.comp_apply] at hscalar
    rw [map_sub, hscalar, riemannLiouvilleIntegral_def, ← L.integral_comp_comm hint_cap]
    refine integral_congr_ae ?_
    filter_upwards [ae_caputoDeriv_comp_clm hα1 hx hat ht.2 L] with τ hcap_L
    rw [map_smul, smul_eq_mul, hcap_L, div_eq_mul_inv]

/-- **Sharp Mittag-Leffler linear Caputo differential inequality comparison**:
if $0 < \alpha < 1$, $q > 0$, $x : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on $[a, T]$,
and $({}^C D_{a^+}^\alpha x)(\tau) \le p - q x(\tau)$ for almost every $\tau \in (a, T)$, then for
every $t \in [a, T]$,
$$x(t) \le x(a)\,E_\alpha\bigl(-q(t - a)^\alpha\bigr)
  + \frac{p}{q}\Bigl(1 - E_\alpha\bigl(-q(t - a)^\alpha\bigr)\Bigr).$$ -/
theorem le_mittagLefflerOne_of_caputoDeriv_le {α p q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (hx : AbsolutelyContinuousOnInterval x a T)
    (hcap : ∀ᵐ τ ∂volume.restrict (Ioo a T), caputoDeriv α a x τ ≤ p - q * x τ)
    (ht : t ∈ Icc a T) :
    x t ≤ x a * Real.mittagLefflerOne α (-q * (t - a) ^ α) +
      (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [Real.zero_rpow hα0.ne']
  · have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) a T :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hconst_id :=
      sub_mittagLefflerOne_eq_integral_caputoDeriv_add hα0 hα1 hq.le hconst_ac ht
    simp only [one_mul, caputoDeriv_const, zero_add, mul_one, integral_mul_const] at hconst_id
    have hkern_int : IntegrableOn (fun τ ↦ (t - τ) ^ (α - 1) *
        Real.mittagLeffler α α (-q * (t - τ) ^ α)) (Ioo a t) :=
      integrableOn_mlResolvent_sub hα0 hα1 hq.le hat
    have hkern_val : (∫ τ in Ioo a t, (t - τ) ^ (α - 1) *
        Real.mittagLeffler α α (-q * (t - τ) ^ α)) =
        (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) / q :=
      eq_div_of_mul_eq hq.ne' hconst_id.symm
    have hcap_at : ∀ᵐ τ ∂volume.restrict (Ioo a t), caputoDeriv α a x τ + q * x τ ≤ p := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hcap] with τ hτ hmem
      linarith [hτ ⟨hmem.1, hmem.2.trans_le ht.2⟩]
    have hmono : (∫ τ in Ioo a t, (t - τ) ^ (α - 1) *
          Real.mittagLeffler α α (-q * (t - τ) ^ α) * (caputoDeriv α a x τ + q * x τ)) ≤
        ∫ τ in Ioo a t, (t - τ) ^ (α - 1) *
          Real.mittagLeffler α α (-q * (t - τ) ^ α) * p := by
      refine integral_mono_ae
        (integrableOn_mittagLeffler_mul_caputoDeriv_add hα0 hα1 hq.le hx ht)
        (hkern_int.mul_const p) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hcap_at] with τ hτ hle
      exact mul_le_mul_of_nonneg_left hle
        (mlResolvent_pos_and_le hα0 hα1 hq.le (sub_pos.mpr hτ.2)).1.le
    rw [integral_mul_const, hkern_val] at hmono
    have hvoc := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hα0 hα1 hq.le hx ht
    have hrhs : (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) / q * p =
        (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by ring
    linarith

/-- Pointwise convenience wrapper for `le_mittagLefflerOne_of_caputoDeriv_le` when
$({}^C D_{a^+}^\alpha x)(\tau) \le p - q x(\tau)$ holds for every $\tau \in (a, T)$. -/
theorem le_mittagLefflerOne_of_forall_caputoDeriv_le {α p q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (hx : AbsolutelyContinuousOnInterval x a T)
    (hcap : ∀ τ ∈ Ioo a T, caputoDeriv α a x τ ≤ p - q * x τ)
    (ht : t ∈ Icc a T) :
    x t ≤ x a * Real.mittagLefflerOne α (-q * (t - a) ^ α) +
      (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) :=
  le_mittagLefflerOne_of_caputoDeriv_le hα0 hα1 hq hx
    (ae_restrict_of_forall_mem measurableSet_Ioo hcap) ht

/-- Gamma-amplified linear Caputo Gronwall bound: for $0 < \alpha < 1$, $q > 0$, $p \ge 0$,
$x : \mathbb{R} \to \mathbb{R}$ absolutely continuous on $[a, T]$ with
$({}^C D_{a^+}^\alpha x)(\tau) \le p - q x(\tau)$ almost everywhere on $(a, T)$, and
$t \in [a, T]$,
$x(t) \le x(a)\,E_\alpha(-q(t - a)^\alpha) + \frac{p}{q}\,\Gamma(\alpha)(1 - E_\alpha(-q(t -
a)^\alpha))$. -/
theorem caputo_gronwall_gamma_le {α p q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (hp : 0 ≤ p)
    (hx : AbsolutelyContinuousOnInterval x a T)
    (hcap : ∀ᵐ τ ∂volume.restrict (Ioo a T), caputoDeriv α a x τ ≤ p - q * x τ)
    (ht : t ∈ Icc a T) :
    x t ≤ x a * Real.mittagLefflerOne α (-q * (t - a) ^ α) +
      (p / q) * Real.Gamma α * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by
  have hbase := le_mittagLefflerOne_of_caputoDeriv_le hα0 hα1 hq hx hcap ht
  have hG : 1 < Real.Gamma α := Real.one_lt_Gamma_of_mem_Ioo ⟨hα0, hα1⟩
  have hml_le : Real.mittagLefflerOne α (-q * (t - a) ^ α) ≤ 1 := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    simpa only [Real.Gamma_one, inv_one] using
      Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le hα1.le
        (mul_nonneg hq.le (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _))
  have hstep : (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) ≤
      (p / q) * Real.Gamma α * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by
    calc (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α))
        = (p / q) * 1 * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by ring
      _ ≤ (p / q) * Real.Gamma α * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hG.le (div_nonneg hp hq.le)) (sub_nonneg.mpr hml_le)
  linarith

/-- **Rational algebraic linear Caputo Gronwall bound**: for $0 < \alpha < 1$, $q > 0$, $p > 0$,
$x : \mathbb{R} \to \mathbb{R}$ absolutely continuous on $[a, T]$ with $x(a) \ge 0$ and
$({}^C D_{a^+}^\alpha x)(\tau) \le p - q x(\tau)$ almost everywhere on $(a, T)$, and
$t \in [a, T]$,
$x(t) < x(a)\,\frac{\Gamma(1 + \alpha)}{\Gamma(1 + \alpha) + q(t - a)^\alpha} +
\frac{p}{q}\,\Gamma(\alpha)$. -/
theorem caputo_gronwall_rational_lt {α p q a T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (hp : 0 < p)
    (hx : AbsolutelyContinuousOnInterval x a T) (hx0 : 0 ≤ x a)
    (hcap : ∀ᵐ τ ∂volume.restrict (Ioo a T), caputoDeriv α a x τ ≤ p - q * x τ)
    (ht : t ∈ Icc a T) :
    x t < x a * (Real.Gamma (1 + α) / (Real.Gamma (1 + α) + q * (t - a) ^ α)) +
      (p / q) * Real.Gamma α := by
  have hgam := caputo_gronwall_gamma_le hα0 hα1 hq hp.le hx hcap ht
  have hξ : 0 ≤ q * (t - a) ^ α := mul_nonneg hq.le (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
  have hml_rat : Real.mittagLefflerOne α (-q * (t - a) ^ α) ≤
      Real.Gamma (1 + α) / (Real.Gamma (1 + α) + q * (t - a) ^ α) := by
    rw [neg_mul]; exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hα0 hα1 hξ
  have hml_pos : 0 < Real.mittagLefflerOne α (-q * (t - a) ^ α) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hα0 hα1.le hα1.le hξ
  have hterm1 : x a * Real.mittagLefflerOne α (-q * (t - a) ^ α) ≤
      x a * (Real.Gamma (1 + α) / (Real.Gamma (1 + α) + q * (t - a) ^ α)) :=
    mul_le_mul_of_nonneg_left hml_rat hx0
  have hterm2 : (p / q) * Real.Gamma α * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) <
      (p / q) * Real.Gamma α :=
    mul_lt_of_lt_one_right (mul_pos (div_pos hp hq) (Real.Gamma_pos_of_pos hα0)) (by linarith)
  linarith

/-- Sharpness witness for `le_mittagLefflerOne_of_caputoDeriv_le`: the constant equilibrium
trajectory $x(t) = p / q$ ($q > 0$) satisfies all hypotheses of
`le_mittagLefflerOne_of_caputoDeriv_le` on $[a, T]$ and achieves exact equality for every
$t \in [a, T]$. -/
theorem eq_mittagLefflerOne_const_equilibrium {α p q a T t : ℝ} (hq : 0 < q) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ p / q) a T ∧
      (∀ τ ∈ Ioo a T,
        caputoDeriv α a (fun _ : ℝ ↦ p / q) τ ≤ p - q * (fun _ : ℝ ↦ p / q) τ) ∧
      (fun _ : ℝ ↦ p / q) t =
        (fun _ : ℝ ↦ p / q) a * Real.mittagLefflerOne α (-q * (t - a) ^ α) +
          (p / q) * (1 - Real.mittagLefflerOne α (-q * (t - a) ^ α)) := by
  refine ⟨contDiffOn_const.absolutelyContinuousOnInterval, fun τ _ ↦ ?_, by ring⟩
  rw [caputoDeriv_const]
  linarith [mul_div_cancel₀ p hq.ne']

end CaputoGronwall

end MeasureTheory
