/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerHankel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Extended Laplace Transforms of Mittag-Leffler Functions

Establishes half-line integrability and the exact unilateral Laplace transform
$$\int_0^\infty \mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)\,\mathrm{d}t
  = \frac{1}{s^\alpha + c}$$
on the full half-line of convergence without the power-series restriction $c < s^\alpha$:
for all $s > 0$ when $0 < \alpha \le 2$, and for all $s > c^{1/\alpha} \cos(\pi / \alpha)$ when
$\alpha > 2$.

All proofs are carried out under standard Lean axioms by combining the growth estimates from
`PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay` and
`PaperLib.Analysis.SpecialFunctions.MittagLefflerHankel` with holomorphic continuation on a
right half-plane via the identity theorem.

## Main declarations

- `Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two`,
  `Real.integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two`: integrability and exact
  Laplace transform for $0 < \alpha \le 2$, $c > 0$, $s > 0$.
- `Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt`,
  `Real.integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt`: integrability and exact
  Laplace transform for $\alpha > 2$, $c > 0$, $s > c^{1/\alpha} \cos(\pi / \alpha)$.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Real Topology

namespace Real

/-! ### Exponential Growth Bounds and Analytic Continuation of the Laplace Integral -/

private lemma integrableOn_exp_neg_mul_rpow_Ioi {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * t) * t ^ (α - 1)) (Set.Ioi 0) := by
  have h := integrableOn_exp_neg_mul_rpow_mul_mittagLeffler (w := 0) hα hα hδ
    (by simpa using Real.rpow_pos_of_pos hδ α)
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hcongr : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma α)⁻¹ * (Real.exp (-δ * t) * t ^ (α - 1))) (Set.Ioi 0) := by
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [zero_mul, Real.mittagLeffler_zero]; ring
  have hmul : IntegrableOn
      (fun t : ℝ ↦ Real.Gamma α * ((Real.Gamma α)⁻¹ * (Real.exp (-δ * t) * t ^ (α - 1))))
      (Set.Ioi 0) :=
    hcongr.const_mul (Real.Gamma α)
  refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul]

private lemma exists_exp_bound_mittagLeffler_self_of_le_two {α c : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) :
    ∃ M > 0, ∀ t : ℝ, 0 < t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| ≤
        M * Real.exp (0 * t) * (1 + t ^ (α - 1)) := by
  by_cases hα1 : α ≤ 1
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hbd : |Real.mittagLeffler α α (-c * t ^ α)| ≤ 1 := by
      rw [show -c * t ^ α = -(c * t ^ α) by ring]
      exact abs_mittagLeffler_self_neg_le_one hα0 hα1
        (mul_nonneg hc.le (Real.rpow_pos_of_pos ht α).le)
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul]
    calc t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|
        ≤ t ^ (α - 1) * 1 := mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos ht _).le
      _ ≤ 1 + t ^ (α - 1) := by linarith
  · push Not at hα1
    by_cases hαlt : α < 2
    · obtain ⟨C, hC, hbd⟩ := exists_abs_mul_mittagLeffler_self_neg_le_uniform hα0 hαlt
      have hθ : 1 / α ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hα0).mpr hα1.le⟩
      refine ⟨C * c ^ (1 / α - 1), by positivity, fun t ht ↦ ?_⟩
      have hξ : 0 ≤ c * t ^ α := mul_nonneg hc.le (Real.rpow_pos_of_pos ht α).le
      have h1 := hbd (1 / α) hθ (c * t ^ α) hξ
      have hpow : (c * t ^ α) ^ (1 - 1 / α) = c ^ (1 - 1 / α) * t ^ (α - 1) := by
        rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos ht α).le, ← Real.rpow_mul ht.le,
          show α * (1 - 1 / α) = α - 1 by field_simp [hα0.ne']]
      rw [hpow, show -(c * t ^ α) = -c * t ^ α by ring] at h1
      have hleC :
          c ^ (1 - 1 / α) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|) ≤ C := by
        calc c ^ (1 - 1 / α) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
            = c ^ (1 - 1 / α) * t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| := by ring
          _ ≤ C / (1 + c * t ^ α) := h1
          _ ≤ C / 1 := div_le_div_of_nonneg_left hC.le zero_lt_one (by linarith)
          _ = C := div_one C
      have hinv : c ^ (1 / α - 1) * c ^ (1 - 1 / α) = 1 := by
        rw [← Real.rpow_add hc, show (1 / α - 1) + (1 - 1 / α) = 0 by ring, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_left hleC (Real.rpow_pos_of_pos hc (1 / α - 1)).le
      rw [← mul_assoc, hinv, one_mul] at h2
      simp only [zero_mul, Real.exp_zero, mul_one]
      have h3 : (1 : ℝ) ≤ 1 + t ^ (α - 1) := by linarith [Real.rpow_pos_of_pos ht (α - 1)]
      calc t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|
          ≤ C * c ^ (1 / α - 1) * 1 := by linarith
        _ ≤ C * c ^ (1 / α - 1) * (1 + t ^ (α - 1)) := by gcongr
    · have hαeq : α = 2 := le_antisymm hα2 (not_lt.mp hαlt)
      subst hαeq
      refine ⟨(Real.sqrt c)⁻¹, by positivity, fun t ht ↦ ?_⟩
      have hsin := mul_mittagLeffler_two_two_neg_sq (Real.sqrt c * t)
      have hsq : -(Real.sqrt c * t) ^ 2 = -c * t ^ (2 : ℝ) := by
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt hc.le]; ring
      rw [hsq] at hsin
      have habs : Real.sqrt c * (t * |Real.mittagLeffler 2 2 (-c * t ^ (2 : ℝ))|) =
          |Real.sin (Real.sqrt c * t)| := by
        rw [← hsin, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hc), abs_of_pos ht, mul_assoc]
      have hle1 : t ^ ((2 : ℝ) - 1) * |Real.mittagLeffler 2 2 (-c * t ^ (2 : ℝ))| ≤
          (Real.sqrt c)⁻¹ := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← one_div,
          le_div_iff₀' (Real.sqrt_pos.mpr hc), habs]
        exact Real.abs_sin_le_one (Real.sqrt c * t)
      simp only [zero_mul, Real.exp_zero, mul_one]
      have h3 : (1 : ℝ) ≤ 1 + t ^ ((2 : ℝ) - 1) := by
        linarith [Real.rpow_pos_of_pos ht ((2 : ℝ) - 1)]
      calc t ^ ((2 : ℝ) - 1) * |Real.mittagLeffler 2 2 (-c * t ^ (2 : ℝ))|
          ≤ (Real.sqrt c)⁻¹ * 1 := by linarith
        _ ≤ (Real.sqrt c)⁻¹ * (1 + t ^ ((2 : ℝ) - 1)) := by gcongr

private lemma exists_exp_bound_mittagLeffler_self_of_two_lt {α c : ℝ}
    (hα2 : 2 < α) (hc : 0 < c) :
    ∃ M > 0, ∀ t : ℝ, 0 < t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| ≤
        M * Real.exp ((c ^ (1 / α) * Real.cos (π / α)) * t) * (1 + t ^ (α - 1)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C, hC, hbd⟩ := exists_bound_exp_neg_cos_mul_rpow_mittagLeffler_self hα2
  let a : ℝ := c ^ (1 / α)
  have ha : 0 < a := Real.rpow_pos_of_pos hc (1 / α)
  refine ⟨C * a ^ (1 - α), by positivity, fun t ht ↦ ?_⟩
  have hspec := hbd (a * t) (mul_nonneg ha.le ht.le)
  have haα : a ^ α = c := by
    dsimp only [a]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hpow1 : (a * t) ^ α = c * t ^ α := by
    rw [Real.mul_rpow ha.le ht.le, haα]
  have hpow2 : (a * t) ^ (α - 1) = a ^ (α - 1) * t ^ (α - 1) :=
    Real.mul_rpow ha.le ht.le
  rw [hpow1, hpow2, show -(c * t ^ α) = -c * t ^ α by ring] at hspec
  have hle : a ^ (α - 1) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|) ≤
      C * Real.exp (a * t * Real.cos (π / α)) := by
    have h1 := mul_le_mul_of_nonneg_right hspec (Real.exp_pos (a * t * Real.cos (π / α))).le
    have hcancel : Real.exp (-(a * t * Real.cos (π / α))) *
        Real.exp (a * t * Real.cos (π / α)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc a ^ (α - 1) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
        = (Real.exp (-(a * t * Real.cos (π / α))) * Real.exp (a * t * Real.cos (π / α))) *
            (a ^ (α - 1) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)) := by
          rw [hcancel, one_mul]
      _ = Real.exp (-(a * t * Real.cos (π / α))) *
            (a ^ (α - 1) * t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|) *
            Real.exp (a * t * Real.cos (π / α)) := by ring
      _ ≤ C * Real.exp (a * t * Real.cos (π / α)) := h1
  have hinv : a ^ (1 - α) * a ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ha, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  have h2 := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ha (1 - α)).le
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc] at h2
  have hexp_eq : a * t * Real.cos (π / α) = a * Real.cos (π / α) * t := by ring
  rw [hexp_eq] at h2
  have h3 : (1 : ℝ) ≤ 1 + t ^ (α - 1) := by linarith [Real.rpow_pos_of_pos ht (α - 1)]
  calc t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|
      ≤ C * a ^ (1 - α) * Real.exp (a * Real.cos (π / α) * t) * 1 := by linarith
    _ ≤ C * a ^ (1 - α) * Real.exp (a * Real.cos (π / α) * t) * (1 + t ^ (α - 1)) := by
        gcongr

private lemma integrableOn_complex_laplace_mittagLeffler {α c σ : ℝ}
    (hα0 : 0 < α) {s : ℂ} (hs : σ < s.re)
    (hbd : ∃ M > 0, ∀ t : ℝ, 0 < t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| ≤
        M * Real.exp (σ * t) * (1 + t ^ (α - 1))) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  obtain ⟨M, _, hbd⟩ := hbd
  have hδ : 0 < s.re - σ := sub_pos.mpr hs
  have hdom : IntegrableOn
      (fun t : ℝ ↦ M * (Real.exp (-(s.re - σ) * t) +
        Real.exp (-(s.re - σ) * t) * t ^ (α - 1)))
      (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (a := -(s.re - σ)) (by linarith) 0).add
      (integrableOn_exp_neg_mul_rpow_Ioi hα0 hδ)).const_mul M
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
    exact (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
    calc Real.exp (-s.re * t) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
        ≤ Real.exp (-s.re * t) * (M * Real.exp (σ * t) * (1 + t ^ (α - 1))) :=
          mul_le_mul_of_nonneg_left (hbd t ht0) (Real.exp_pos _).le
      _ = M * (Real.exp (-(s.re - σ) * t) +
            Real.exp (-(s.re - σ) * t) * t ^ (α - 1)) := by
          have hexp : Real.exp (-s.re * t) * Real.exp (σ * t) =
              Real.exp (-(s.re - σ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-s.re * t) * (M * Real.exp (σ * t) * (1 + t ^ (α - 1)))
              = M * (Real.exp (-s.re * t) * Real.exp (σ * t)) * (1 + t ^ (α - 1)) := by ring
            _ = M * Real.exp (-(s.re - σ) * t) * (1 + t ^ (α - 1)) := by rw [hexp]
            _ = _ := by ring

private lemma differentiableOn_complex_laplace_mittagLeffler {α c σ : ℝ}
    (hα0 : 0 < α)
    (hbd : ∃ M > 0, ∀ t : ℝ, 0 < t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| ≤
        M * Real.exp (σ * t) * (1 + t ^ (α - 1))) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ))
      {s : ℂ | σ < s.re} := by
  obtain ⟨M, hM, hbd_M⟩ := hbd
  intro s₀ hs₀
  have hε : 0 < (s₀.re - σ) / 2 := half_pos (sub_pos.mpr hs₀)
  let ε : ℝ := (s₀.re - σ) / 2
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℂ → ℝ → ℂ := fun s t ↦ Complex.exp (-s * (t : ℂ)) *
    ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t ↦ -((t : ℂ) * Complex.exp (-s * (t : ℂ))) *
    ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t ↦
    M * (Real.exp (-ε * t) * t ^ ((2 : ℝ) - 1) +
      Real.exp (-ε * t) * t ^ ((α + 1) - 1))
  have hbound_int : Integrable bound μ :=
    ((integrableOn_exp_neg_mul_rpow_Ioi (α := 2) two_pos hε).add
      (integrableOn_exp_neg_mul_rpow_Ioi (α := α + 1) (by linarith) hε)).const_mul M
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    refine Filter.Eventually.of_forall fun s ↦
      ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
    exact (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  have hF_int : Integrable (F s₀) μ :=
    integrableOn_complex_laplace_mittagLeffler hα0 hs₀ ⟨M, hM, hbd_M⟩
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
    exact (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  have hderiv_le : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ ε, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hs_re : σ + ε ≤ s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_le.mp (h1.trans h2.le)).1
      dsimp only [ε] at h3 ⊢; linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), show (-s * (t : ℂ)).re = -s.re * t by simp]
    calc t * Real.exp (-s.re * t) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
        ≤ t * Real.exp (-s.re * t) * (M * Real.exp (σ * t) * (1 + t ^ (α - 1))) :=
          mul_le_mul_of_nonneg_left (hbd_M t ht0) (by positivity)
      _ = M * (Real.exp (-(s.re - σ) * t) * t +
            Real.exp (-(s.re - σ) * t) * (t * t ^ (α - 1))) := by
          have hexp : Real.exp (-s.re * t) * Real.exp (σ * t) =
              Real.exp (-(s.re - σ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc t * Real.exp (-s.re * t) * (M * Real.exp (σ * t) * (1 + t ^ (α - 1)))
              = M * (Real.exp (-s.re * t) * Real.exp (σ * t)) * (t + t * t ^ (α - 1)) := by ring
            _ = M * Real.exp (-(s.re - σ) * t) * (t + t * t ^ (α - 1)) := by rw [hexp]
            _ = _ := by ring
      _ ≤ M * (Real.exp (-ε * t) * t ^ ((2 : ℝ) - 1) +
            Real.exp (-ε * t) * t ^ ((α + 1) - 1)) := by
          have hexp_le : Real.exp (-(s.re - σ) * t) ≤ Real.exp (-ε * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have ht1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
          have htα : t ^ ((α + 1) - 1) = t * t ^ (α - 1) := by
            calc t ^ ((α + 1) - 1) = t ^ (1 + (α - 1)) := by congr 1; ring
              _ = t ^ (1 : ℝ) * t ^ (α - 1) := Real.rpow_add ht0 1 (α - 1)
              _ = t * t ^ (α - 1) := by rw [Real.rpow_one]
          rw [ht1, htα]
          gcongr
  have hhasDeriv :
      ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (fun z ↦ F z t) (F' s t) s := by
    refine Filter.Eventually.of_forall fun t s _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (t : ℂ)))
        (-((t : ℂ) * Complex.exp (-s * (t : ℂ)))) s := by
      simpa [mul_comm, neg_mul] using h1.cexp
    exact h2.mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    hF_meas hF_int hF'_meas hderiv_le hbound_int hhasDeriv).2
    |>.differentiableAt.differentiableWithinAt

private lemma cpow_add_pos_ne_zero {α c σ : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hσ0 : 0 ≤ σ)
    (hσ_ge : ∀ φ : ℝ, π / α ≤ |φ| → |φ| < π / 2 → c ^ (1 / α) * Real.cos φ ≤ σ)
    {s : ℂ} (hs : σ < s.re) :
    s ^ (α : ℂ) + (c : ℂ) ≠ 0 := by
  intro h0
  have hs_re : 0 < s.re := lt_of_le_of_lt hσ0 hs
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hneg : s ^ (α : ℂ) = -(c : ℂ) := eq_neg_of_add_eq_zero_left h0
  have harg_lt : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re)
  have hnorm_s : ‖s‖ = c ^ (1 / α) := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) hneg
    rw [Complex.norm_cpow_of_ne_zero hs_ne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
    calc ‖s‖ = (‖s‖ ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (norm_nonneg s), mul_one_div_cancel hα0.ne', Real.rpow_one]
      _ = c ^ (1 / α) := by rw [h1]
  have hexp : Complex.exp (((α * s.arg : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((π : ℂ) * Complex.I) := by
    have hlog : Complex.log s = (Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (Complex.log s), Complex.log_re, Complex.log_im]
    rw [Complex.cpow_def_of_ne_zero hs_ne, hlog, add_mul] at hneg
    have h1 : Complex.exp ((Real.log ‖s‖ : ℂ) * (α : ℂ) +
        (s.arg : ℂ) * Complex.I * (α : ℂ)) =
        (c : ℂ) * Complex.exp (((α * s.arg : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hs_ne), hnorm_s,
        ← Real.rpow_mul hc.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
      congr 2; push_cast; ring
    rw [h1] at hneg
    rw [Complex.exp_pi_mul_I]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') (by simpa using hneg)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_im : α * s.arg = (2 * (k : ℝ) + 1) * π := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have hpi_le : π / α ≤ |s.arg| := by
    rw [div_le_iff₀ hα0, mul_comm, ← abs_of_pos hα0, ← abs_mul, hk_im, abs_mul,
      abs_of_pos Real.pi_pos]
    have hodd : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      have hk1 : (1 : ℤ) ≤ |2 * k + 1| := by
        rcases le_or_gt 0 (2 * k + 1) with hpos | hneg'
        · rw [abs_of_nonneg hpos]; omega
        · rw [abs_of_neg hneg']; omega
      exact_mod_cast hk1
    nlinarith [Real.pi_pos]
  have hs_re_eq : s.re = c ^ (1 / α) * Real.cos s.arg := by
    have := Complex.norm_mul_cos_arg s
    rw [hnorm_s] at this
    linarith
  linarith [hσ_ge s.arg hpi_le harg_lt]

private lemma integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_bound {α c σ s : ℝ}
    (hα0 : 0 < α) (hc : 0 < c) (hσ0 : 0 ≤ σ) (hs : σ < s)
    (hσ_ge : ∀ φ : ℝ, π / α ≤ |φ| → |φ| < π / 2 → c ^ (1 / α) * Real.cos φ ≤ σ)
    (hbd : ∃ M > 0, ∀ t : ℝ, 0 < t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)| ≤
        M * Real.exp (σ * t) * (1 + t ^ (α - 1))) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) =
      1 / (s ^ α + c) := by
  let Ω : Set ℂ := {z : ℂ | σ < z.re}
  let L : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
    ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ)
  let R : ℂ → ℂ := fun z ↦ (z ^ (α : ℂ) + (c : ℂ))⁻¹
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_pre : IsPreconnected Ω := (convex_halfSpace_re_gt σ).isPreconnected
  have hL_an : AnalyticOnNhd ℂ L Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn hΩ_open).mpr
      (differentiableOn_complex_laplace_mittagLeffler hα0 hbd)
  have hR_an : AnalyticOnNhd ℂ R Ω := by
    rw [Complex.analyticOnNhd_iff_differentiableOn hΩ_open]
    intro z hz
    have hz_slit : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_le_of_lt hσ0 hz))
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (α : ℂ)) z :=
      differentiableAt_id.cpow_const hz_slit
    exact (hcpow.add (differentiableAt_const (c : ℂ))).inv
      (cpow_add_pos_ne_zero hα0 hc hσ0 hσ_ge hz) |>.differentiableWithinAt
  let s₁ : ℝ := max (σ + 1) (c ^ (1 / α) + 1)
  have hs₁_mem : (s₁ : ℂ) ∈ Ω := by
    change σ < ((s₁ : ℂ)).re
    rw [Complex.ofReal_re]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hreal_eq : ∀ r : ℝ, s₁ ≤ r → L (r : ℂ) = R (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < r := by
      have : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc (1 / α)
      linarith [le_max_right (σ + 1) (c ^ (1 / α) + 1)]
    have hc_lt : |-c| < r ^ α := by
      rw [abs_neg, abs_of_pos hc]
      have h1 : c ^ (1 / α) < r := by linarith [le_max_right (σ + 1) (c ^ (1 / α) + 1)]
      calc c = (c ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hc.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ < r ^ α := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hc _).le h1 hα0
    have hlap := integral_exp_neg_mul_rpow_mul_mittagLeffler (w := -c) hα0 hα0 hr_pos hc_lt
    simp only [sub_self, Real.rpow_zero, sub_neg_eq_add] at hlap
    have hL_cast : L (r : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-r * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) : ℝ) : ℂ) := by
      dsimp only [L]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (t : ℂ)) *
          ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ) =
          ∫ t in Set.Ioi (0 : ℝ),
            ((Real.exp (-r * t) *
              (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        push_cast
        congr 1
      rw [hcongr]
      exact integral_ofReal
    have hR_cast : R (r : ℂ) = ((1 / (r ^ α + c) : ℝ) : ℂ) := by
      dsimp only [R]
      rw [← Complex.ofReal_cpow hr_pos.le, one_div, Complex.ofReal_inv, Complex.ofReal_add]
    rw [hL_cast, hR_cast, hlap]
  have hfreq : ∃ᶠ z in 𝓝[≠] (s₁ : ℂ), L z = R z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r : ℝ := s₁ + δ / 2
    refine ⟨(r : ℂ), hsub ⟨?_, ?_⟩, hreal_eq r (by dsimp only [r]; linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show r - s₁ = δ / 2 by dsimp only [r]; ring,
        abs_of_pos (half_pos hδ)]
      linarith
    · intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, r] at this
      linarith
  have heq_s : L (s : ℂ) = R (s : ℂ) :=
    hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hΩ_pre hs₁_mem hfreq
      (by change σ < ((s : ℂ)).re; simpa using hs)
  have hs_pos : 0 < s := lt_of_le_of_lt hσ0 hs
  have hL_s : L (s : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) : ℝ) : ℂ) := by
    dsimp only [L]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((Real.exp (-s * t) *
            (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      push_cast
      congr 1
    rw [hcongr]
    exact integral_ofReal
  have hR_s : R (s : ℂ) = ((1 / (s ^ α + c) : ℝ) : ℂ) := by
    dsimp only [R]
    rw [← Complex.ofReal_cpow hs_pos.le, one_div, Complex.ofReal_inv, Complex.ofReal_add]
  rw [hL_s, hR_s] at heq_s
  exact Complex.ofReal_injective heq_s

/-! ### Extended Half-Line Integrability and Laplace Transform Theorems -/

/-- Half-line integrability of the damped Mittag-Leffler kernel
$\mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)$ for $0 < \alpha \le 2$,
$c > 0$, and every $s > 0$ (without any restriction $c < s^\alpha$). -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two {α c s : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0) := by
  have h := integrableOn_complex_laplace_mittagLeffler hα0 (s := (s : ℂ)) (σ := 0)
    (by simpa using hs) (exists_exp_bound_mittagLeffler_self_of_le_two hα0 hα2 hc)
  have hre : IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ)).re)
      (Set.Ioi 0) :=
    Complex.reCLM.integrable_comp h
  refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show -(s : ℂ) * (t : ℂ) = ((-s * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Extended unilateral Laplace transform of $t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)$ for
$0 < \alpha \le 2$, $c > 0$, and every $s > 0$:
$$\int_0^\infty \mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)\,\mathrm{d}t
  = \frac{1}{s^\alpha + c}.$$ -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two {α c s : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hc : 0 < c) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) =
      1 / (s ^ α + c) := by
  refine integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_bound hα0 hc le_rfl hs ?_
    (exists_exp_bound_mittagLeffler_self_of_le_two hα0 hα2 hc)
  intro φ hlo hhi
  have hpi : π / 2 ≤ π / α := div_le_div_of_nonneg_left Real.pi_pos.le hα0 hα2
  linarith

/-- Half-line integrability of the damped Mittag-Leffler kernel
$\mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)$ for $\alpha > 2$, $c > 0$,
and every $s > c^{1/\alpha} \cos(\pi / \alpha)$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt {α c s : ℝ}
    (hα2 : 2 < α) (hc : 0 < c) (hs : c ^ (1 / α) * Real.cos (Real.pi / α) < s) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0) := by
  have hα0 : 0 < α := by linarith
  have h := integrableOn_complex_laplace_mittagLeffler hα0 (s := (s : ℂ))
    (σ := c ^ (1 / α) * Real.cos (Real.pi / α)) (by simpa using hs)
    (exists_exp_bound_mittagLeffler_self_of_two_lt hα2 hc)
  have hre : IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) : ℝ) : ℂ)).re)
      (Set.Ioi 0) :=
    Complex.reCLM.integrable_comp h
  refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show -(s : ℂ) * (t : ℂ) = ((-s * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Extended unilateral Laplace transform of $t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)$ for
$\alpha > 2$, $c > 0$, and every $s > c^{1/\alpha} \cos(\pi / \alpha)$:
$$\int_0^\infty \mathrm{e}^{-st} t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)\,\mathrm{d}t
  = \frac{1}{s^\alpha + c}.$$ -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt {α c s : ℝ}
    (hα2 : 2 < α) (hc : 0 < c) (hs : c ^ (1 / α) * Real.cos (Real.pi / α) < s) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) =
      1 / (s ^ α + c) := by
  have hα0 : 0 < α := by linarith
  have hcos_pos : 0 < Real.cos (π / α) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos Real.pi_pos hα0, Real.pi_pos]
    · rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  refine integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_bound hα0 hc
    (mul_nonneg (Real.rpow_pos_of_pos hc _).le hcos_pos.le) hs ?_
    (exists_exp_bound_mittagLeffler_self_of_two_lt hα2 hc)
  intro φ hlo hhi
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hc _).le
  rw [← Real.cos_abs φ]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨div_nonneg Real.pi_pos.le hα0.le, (div_le_iff₀ hα0).mpr (by nlinarith [Real.pi_pos])⟩
    ⟨abs_nonneg φ, by linarith [Real.pi_pos]⟩ hlo

end Real
