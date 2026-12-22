/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.LSeries.ChebyshevPsi1

/-!
# Gaussian Smoothing Formula for Chebyshev's $\psi(x)$ under RH

This module derives the Gaussian-smoothed explicit formula relating the weighted integral
$\int_{-1}^{1} \frac{\psi(e^{u_0 + v}) - e^{u_0 + v}}{e^{(u_0 + v)/2}} g_H(v)\,dv$ to the
damped sine series over the positive ordinates of the non-trivial zeros of the Riemann zeta
function, under the Riemann Hypothesis, from Ingham's integrated explicit formula
`PaperLib.LSeries.chebyshev_psi1_explicit_formula`.

## Main declarations

- `PaperLib.LSeries.gaussianKernel`: the normalized Gaussian kernel
  $g_H(v) = \frac{H}{\sqrt{2\pi}} e^{-H^2 v^2 / 2}$.
- `PaperLib.LSeries.gaussian_weighted_psi_formula`: uniform $O(1)$ approximation of the
  Gaussian-weighted Chebyshev error on $[-1, 1]$ by the damped sine sum over zeta zeros under RH.

## References

- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter V, Theorem 34.
- H. L. Montgomery and R. C. Vaughan (2006), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Chapter 15,
  Section 15.1, DOI `10.1017/cbo9780511618314`.
-/

public section

open Complex Filter Finset MeasureTheory Metric Set Topology
open PaperLib.LSeries

namespace PaperLib.LSeries

/-! ### 2. The `RiemannHypothesis` Branch (Gaussian Smoothing & Dirichlet Approximation) -/

/-- The normalized Gaussian kernel $g_H(v) = \frac{H}{\sqrt{2\pi}} e^{-H^2 v^2 / 2}$. -/
noncomputable def gaussianKernel (H v : ℝ) : ℝ :=
  H / Real.sqrt (2 * Real.pi) * Real.exp (-(H ^ 2 * v ^ 2 / 2))

/-- Positivity of the normalized Gaussian kernel for `H > 0`. -/
lemma gaussianKernel_pos {H : ℝ} (hH : 0 < H) (v : ℝ) :
    0 < gaussianKernel H v := by
  unfold gaussianKernel
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (div_pos hH (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

/-- Continuity of the normalized Gaussian kernel. -/
lemma continuous_gaussianKernel (H : ℝ) : Continuous (gaussianKernel H) := by
  unfold gaussianKernel
  fun_prop

private lemma hasDerivAt_gaussianKernel (H v : ℝ) :
    HasDerivAt (gaussianKernel H) (-(H ^ 2 * v) * gaussianKernel H v) v := by
  unfold gaussianKernel
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(H ^ 2 * x ^ 2 / 2)))
      (Real.exp (-(H ^ 2 * v ^ 2 / 2)) * -(H ^ 2 * v)) v := by
    have hq : HasDerivAt (fun x : ℝ ↦ -(H ^ 2 * x ^ 2 / 2)) (-(H ^ 2 * v)) v := by
      have h1 := ((hasDerivAt_id' v).fun_pow 2).const_mul (H ^ 2)
      have h2 := (h1.div_const 2).neg
      convert h2 using 1
      ring
    exact hq.exp
  have hm := hexp.const_mul (H / Real.sqrt (2 * Real.pi))
  convert hm using 1
  ring

private lemma integrable_gaussianKernel {H : ℝ} (hH : 0 < H) :
    Integrable (gaussianKernel H) := by
  have hb : 0 < H ^ 2 / 2 := by positivity
  have h := (integrable_exp_neg_mul_sq hb).const_mul (H / Real.sqrt (2 * Real.pi))
  refine h.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  unfold gaussianKernel
  rw [show -(H ^ 2 / 2) * v ^ 2 = -(H ^ 2 * v ^ 2 / 2) by ring]

private lemma integrable_abs_mul_gaussianKernel {H : ℝ} (hH : 0 < H) :
    Integrable (fun v : ℝ ↦ |v| * gaussianKernel H v) := by
  have hb : 0 < H ^ 2 / 4 := by positivity
  have hdom : Integrable (fun v : ℝ ↦
      (2 / H * (H / Real.sqrt (2 * Real.pi))) * Real.exp (-(H ^ 2 / 4) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (continuous_abs.mul (by unfold gaussianKernel; fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun v ↦ ?_
    have hgk := (gaussianKernel_pos hH v).le
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg v) hgk)]
    unfold gaussianKernel
    have hsplit : Real.exp (-(H ^ 2 * v ^ 2 / 2)) =
        Real.exp (-(H ^ 2 / 4 * v ^ 2)) * Real.exp (-(H ^ 2 / 4) * v ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : |v| * Real.exp (-(H ^ 2 / 4 * v ^ 2)) ≤ 2 / H := by
      have hv_le : H / 2 * |v| ≤ Real.exp (H ^ 2 / 4 * v ^ 2) := by
        have h1 : H ^ 2 / 4 * v ^ 2 + 1 ≤ Real.exp (H ^ 2 / 4 * v ^ 2) := by
          linarith [Real.add_one_le_exp (H ^ 2 / 4 * v ^ 2)]
        have h2 : H / 2 * |v| ≤ (H / 2 * |v|) ^ 2 + 1 := by
          have : 0 ≤ (H / 2 * |v| - 1 / 2) ^ 2 := sq_nonneg _
          nlinarith
        have hsq : (H / 2 * |v|) ^ 2 = H ^ 2 / 4 * v ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hH]
      nlinarith
    rw [hsplit]
    have h1 : |v| * (H / Real.sqrt (2 * Real.pi) *
        (Real.exp (-(H ^ 2 / 4 * v ^ 2)) * Real.exp (-(H ^ 2 / 4) * v ^ 2))) =
        (H / Real.sqrt (2 * Real.pi)) * (|v| * Real.exp (-(H ^ 2 / 4 * v ^ 2))) *
          Real.exp (-(H ^ 2 / 4) * v ^ 2) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hexp_le
      (show 0 ≤ H / Real.sqrt (2 * Real.pi) by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(H ^ 2 / 4) * v ^ 2)).le
    calc (H / Real.sqrt (2 * Real.pi)) * (|v| * Real.exp (-(H ^ 2 / 4 * v ^ 2))) *
          Real.exp (-(H ^ 2 / 4) * v ^ 2)
        ≤ (H / Real.sqrt (2 * Real.pi)) * (2 / H) * Real.exp (-(H ^ 2 / 4) * v ^ 2) := h3
      _ = 2 / H * (H / Real.sqrt (2 * Real.pi)) * Real.exp (-(H ^ 2 / 4) * v ^ 2) := by ring

private lemma gaussian_integral_cexp_I {H : ℝ} (hH : 0 < H) (γ : ℝ) :
    ∫ v : ℝ, (gaussianKernel H v : ℂ) * Complex.exp (((γ * v : ℝ) : ℂ) * I) =
      (Real.exp (-(γ ^ 2 / (2 * H ^ 2))) : ℂ) := by
  have hb : (-(H ^ 2 / 2 : ℂ)).re < 0 := by
    have : (-(H ^ 2 / 2 : ℂ)).re = -(H ^ 2 / 2) := by
      norm_cast
    rw [this]; linarith [sq_pos_of_pos hH]
  have hq := _root_.integral_cexp_quadratic hb ((γ : ℂ) * I) 0
  have hcongr : (∫ v : ℝ, (gaussianKernel H v : ℂ) * Complex.exp (((γ * v : ℝ) : ℂ) * I)) =
      ((H / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ v : ℝ, Complex.exp (-(H ^ 2 / 2 : ℂ) * (v : ℂ) ^ 2 + ((γ : ℂ) * I) * (v : ℂ) + 0) := by
    rw [← integral_const_mul]
    congr 1; ext v
    unfold gaussianKernel
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hcongr, hq]
  have hsq : ((Real.pi : ℂ) / -(-(H ^ 2 / 2 : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) / H : ℝ) : ℂ) := by
    have hpos : 0 < 2 * Real.pi / H ^ 2 := by positivity
    have hdiv : (Real.pi : ℂ) / -(-(H ^ 2 / 2 : ℂ)) = ((2 * Real.pi / H ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hH.ne']
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hdiv, hhalf, ← Complex.ofReal_cpow hpos.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hH.le]
  have hexp : Complex.exp (0 - ((γ : ℂ) * I) ^ 2 / (4 * -(H ^ 2 / 2 : ℂ))) =
      (Real.exp (-(γ ^ 2 / (2 * H ^ 2))) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp [hH.ne']
    ring
  rw [hsq, hexp, ← mul_assoc]
  have hcancel : ((H / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi) / H : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have h1 : H / Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / H) = 1 := by
      have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hH.ne', hsq_ne]
    rw [h1, Complex.ofReal_one]
  rw [hcancel, one_mul]

private lemma gaussian_ibp_zeroTerm {H : ℝ} (hH : 0 < H) (u₀ : ℝ) {ρ : ℂ}
    (hρ_re : ρ.re = 1 / 2) :
    ∫ v : ℝ, (Complex.exp (((ρ.im * (u₀ + v) : ℝ) : ℂ) * I) / (ρ * (ρ + 1))) *
        (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ) =
      -(Complex.exp (((ρ.im * u₀ : ℝ) : ℂ) * I) / ρ) *
        (Real.exp (-(ρ.im ^ 2 / (2 * H ^ 2))) : ℂ) := by
  set γ : ℝ := ρ.im
  have hρ_eq : ρ = (1 / 2 : ℂ) + (γ : ℂ) * I := by
    apply Complex.ext <;> simp [hρ_re, γ]
  have hρ1_ne : ρ + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hρ_re] at this; linarith
  have hρ_ne : ρ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hρ_re] at this
  set u : ℝ → ℂ := fun v ↦ Complex.exp (((γ * v : ℝ) : ℂ) * I)
  set u' : ℝ → ℂ := fun v ↦ ((γ : ℂ) * I) * u v
  set g : ℝ → ℂ := fun v ↦ (gaussianKernel H v : ℂ)
  set g' : ℝ → ℂ := fun v ↦ ((-(H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ)
  have hu : ∀ v : ℝ, HasDerivAt u (u' v) v := fun v ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((γ * x : ℝ) : ℂ) * I) ((γ : ℂ) * I) v := by
      have hlin : HasDerivAt (fun x : ℝ ↦ γ * x) γ v := by
        simpa using (hasDerivAt_id' v).const_mul γ
      simpa using hlin.ofReal_comp.mul_const I
    simpa [u, u', mul_comm] using h1.cexp
  have hg : ∀ v : ℝ, HasDerivAt g (g' v) v := fun v ↦
    (hasDerivAt_gaussianKernel H v).ofReal_comp
  have hug : Integrable (u * g) := by
    refine (integrable_gaussianKernel hH).mono' ?_ ?_
    · exact ((by unfold u; fun_prop : Continuous u).mul
        (Complex.continuous_ofReal.comp (by unfold gaussianKernel; fun_prop))).aestronglyMeasurable
    · refine ae_of_all _ fun v ↦ ?_
      simp only [Pi.mul_apply, norm_mul, u, g, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (gaussianKernel_pos hH v).le]
      exact le_rfl
  have hu'g : Integrable (u' * g) := by
    have h := hug.const_mul ((γ : ℂ) * I)
    refine h.congr (ae_of_all _ fun v ↦ ?_)
    simp only [Pi.mul_apply, u']; ring
  have hug' : Integrable (u * g') := by
    refine ((integrable_abs_mul_gaussianKernel hH).const_mul (H ^ 2)).mono' ?_ ?_
    · exact ((by unfold u; fun_prop : Continuous u).mul
        (Complex.continuous_ofReal.comp
          (by unfold gaussianKernel; fun_prop))).aestronglyMeasurable
    · refine ae_of_all _ fun v ↦ ?_
      simp only [Pi.mul_apply, norm_mul, u, g', Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (gaussianKernel_pos hH v), abs_of_pos (sq_pos_of_pos hH)]
      exact le_of_eq (by ring)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun v _ ↦ hu v) (fun v _ ↦ hg v) hug' hu'g hug
  have hmain : ∫ v : ℝ, u v * (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ) =
      -(ρ + 1) * (Real.exp (-(γ ^ 2 / (2 * H ^ 2))) : ℂ) := by
    have hsplit : (∫ v : ℝ, u v * (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ)) =
        (-3 / 2 : ℂ) * (∫ v : ℝ, u v * g v) + ∫ v : ℝ, u v * g' v := by
      have h1 : (-3 / 2 : ℂ) * (∫ v : ℝ, u v * g v) + ∫ v : ℝ, u v * g' v =
          ∫ v : ℝ, ((-3 / 2 : ℂ) * (u v * g v) + u v * g' v) := by
        rw [← integral_const_mul]
        exact (integral_add (hug.const_mul _) hug').symm
      rw [h1]
      congr 1; ext v
      dsimp only [g, g']
      push_cast; ring
    have hu'g_int : ∫ v : ℝ, u' v * g v = ((γ : ℂ) * I) * ∫ v : ℝ, u v * g v := by
      rw [← integral_const_mul]
      congr 1; ext v; simp only [u']; ring
    have hbase : ∫ v : ℝ, u v * g v = (Real.exp (-(γ ^ 2 / (2 * H ^ 2))) : ℂ) := by
      rw [← gaussian_integral_cexp_I hH γ]
      congr 1; ext v; simp only [u, g, mul_comm]
    rw [hsplit, hibp, hu'g_int, hbase, hρ_eq]
    ring
  have hpull : (∫ v : ℝ, (Complex.exp (((γ * (u₀ + v) : ℝ) : ℂ) * I) / (ρ * (ρ + 1))) *
      (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ)) =
      (Complex.exp (((γ * u₀ : ℝ) : ℂ) * I) / (ρ * (ρ + 1))) *
        ∫ v : ℝ, u v * (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext v
    have hexp_add : Complex.exp (((γ * (u₀ + v) : ℝ) : ℂ) * I) =
        Complex.exp (((γ * u₀ : ℝ) : ℂ) * I) * u v := by
      dsimp only [u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]; ring
  rw [hpull, hmain]
  field_simp [hρ_ne, hρ1_ne]

private lemma gaussian_tail_bound {H : ℝ} (hH : 4 ≤ H) :
    ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v ≤
      4 * H * Real.exp (-(H ^ 2 / 2)) := by
  have hH_pos : 0 < H := by linarith
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; by_contra h2; push Not at h2; exact h h2
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun v h1 h2 ↦ by
      have : v < -1 := h1; have : 1 < v := h2; linarith
  have hint_all : Integrable (fun v : ℝ ↦ (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := by
    have h1 := (integrable_gaussianKernel hH_pos).const_mul (3 / 2 : ℝ)
    have h2 := (integrable_abs_mul_gaussianKernel hH_pos).const_mul (H ^ 2)
    refine (h1.add h2).congr (ae_of_all _ fun v ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hIoi : ∫ v in Set.Ioi (1 : ℝ), (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v ≤
      2 * H * Real.exp (-(H ^ 2 / 2)) := by
    have hderiv : ∀ v ∈ Set.Ici (1 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(H ^ 2 * x ^ 2 / 2)))
          (H ^ 2 * v * Real.exp (-(H ^ 2 * v ^ 2 / 2))) v := by
      intro v _
      have hq : HasDerivAt (fun x : ℝ ↦ -(H ^ 2 * x ^ 2 / 2)) (-(H ^ 2 * v)) v := by
        have h1 := ((hasDerivAt_id' v).fun_pow 2).const_mul (H ^ 2)
        convert (h1.div_const 2).neg using 1; ring
      convert hq.exp.neg using 1; ring
    have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(H ^ 2 * x ^ 2 / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -(H ^ 2 * x ^ 2 / 2)) atTop atBot := by
        have hx2 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hm := (hx2.const_mul_atTop (sq_pos_of_pos hH_pos)).atTop_div_const two_pos
        exact tendsto_neg_atTop_atBot.comp hm
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have hint_rhs := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun v hv ↦ mul_nonneg (mul_nonneg (sq_nonneg H) (by linarith [Set.mem_Ioi.mp hv]))
        (Real.exp_pos _).le) htend
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun v hv ↦ mul_nonneg (mul_nonneg (sq_pos_of_pos hH_pos).le
        (by linarith [Set.mem_Ioi.mp hv])) (Real.exp_pos _).le) htend
    have hle : ∫ v in Set.Ioi (1 : ℝ), (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v ≤
        ∫ v in Set.Ioi (1 : ℝ), (2 * H / Real.sqrt (2 * Real.pi)) *
          (H ^ 2 * v * Real.exp (-(H ^ 2 * v ^ 2 / 2))) := by
      refine setIntegral_mono_on hint_all.integrableOn (hint_rhs.const_mul _) measurableSet_Ioi
        fun v hv ↦ ?_
      have hv1 : 1 < v := hv
      have hgv : |v| = v := abs_of_pos (by linarith)
      unfold gaussianKernel
      rw [hgv]
      have h32 : 3 / 2 + H ^ 2 * v ≤ 2 * (H ^ 2 * v) := by nlinarith
      have hfac : 0 ≤ H / Real.sqrt (2 * Real.pi) * Real.exp (-(H ^ 2 * v ^ 2 / 2)) := by
        positivity
      calc (3 / 2 + H ^ 2 * v) * (H / Real.sqrt (2 * Real.pi) * Real.exp (-(H ^ 2 * v ^ 2 / 2)))
          ≤ (2 * (H ^ 2 * v)) * (H / Real.sqrt (2 * Real.pi) * Real.exp (-(H ^ 2 * v ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right h32 hfac
        _ = 2 * H / Real.sqrt (2 * Real.pi) * (H ^ 2 * v * Real.exp (-(H ^ 2 * v ^ 2 / 2))) := by
            ring
    rw [integral_const_mul, hval, zero_sub, neg_neg, one_pow, mul_one] at hle
    have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simpa using Real.sqrt_le_sqrt h1
    have hdiv : 2 * H / Real.sqrt (2 * Real.pi) ≤ 2 * H :=
      div_le_self (by positivity) hsq2pi
    exact hle.trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le)
  have hIio : ∫ v in Set.Iio (-1 : ℝ), (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v =
      ∫ v in Set.Ioi (1 : ℝ), (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v := by
    have hcomp := _root_.integral_comp_neg_Ioi (c := (1 : ℝ))
      (f := fun v : ℝ ↦ (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)
    rw [← integral_Iic_eq_integral_Iio, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    unfold gaussianKernel
    rw [abs_neg, neg_sq]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn,
    hIio]
  linarith

private lemma zetaZeroVal_zetaZeroConj_symm (i : Complex.ZetaZeroIdx) :
    Complex.zetaZeroVal (Complex.zetaZeroConj.symm i) =
      starRingEnd ℂ (Complex.zetaZeroVal i) := by
  have h := Complex.zetaZeroVal_zetaZeroConj (Complex.zetaZeroConj.symm i)
  rw [Equiv.apply_symm_apply] at h
  simpa using congrArg (starRingEnd ℂ) h.symm

private noncomputable def upperToLowerZetaEquiv :
    Complex.UpperHalfZetaZeroIdx ≃ {i : Complex.ZetaZeroIdx // ¬ 0 < (Complex.zetaZeroVal i).im}
    where
  toFun i := ⟨Complex.zetaZeroConj i.val, by
    rw [Complex.zetaZeroVal_zetaZeroConj, conj_im]; linarith [i.property]⟩
  invFun i := ⟨Complex.zetaZeroConj.symm i.val, by
    rw [zetaZeroVal_zetaZeroConj_symm, conj_im]
    have hne := (Complex.zetaZeroVal_mem_criticalStrip i.val).2.2
    have hlt : (Complex.zetaZeroVal i.val).im < 0 := lt_of_le_of_ne (not_lt.mp i.property) hne
    linarith⟩
  left_inv i := Subtype.ext (Complex.zetaZeroConj.symm_apply_apply i.val)
  right_inv i := Subtype.ext (Complex.zetaZeroConj.apply_symm_apply i.val)

private lemma re_tsum_psi1_zeroTerm_eq_tsum_nat (hRH : RiemannHypothesis) {u : ℝ} :
    (∑' i : Complex.ZetaZeroIdx,
        ((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re =
      Real.exp ((3 / 2 : ℝ) * u) *
        ∑' k : ℕ, 2 * (Complex.exp (((Complex.zetaZeroPosOrd k * u : ℝ) : ℂ) * I) /
          (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val *
            (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val + 1))).re := by
  have hx_pos : 0 < Real.exp u := Real.exp_pos u
  have hsumm := summable_psi1_zeroTerm hx_pos
  have hre_map := Complex.reCLM.map_tsum hsumm
  change (∑' i : Complex.ZetaZeroIdx,
      ((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re =
    ∑' i : Complex.ZetaZeroIdx,
      (((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re at hre_map
  rw [hre_map]
  set g : Complex.ZetaZeroIdx → ℝ := fun i ↦
    (((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
      (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re
  have hg_summ : Summable g := Complex.reCLM.summable hsumm
  set U : Set Complex.ZetaZeroIdx := {i | 0 < (Complex.zetaZeroVal i).im}
  have hsplit := Summable.tsum_add_tsum_compl (s := U)
    (hg_summ.subtype (· ∈ U)) (hg_summ.subtype (· ∈ Uᶜ))
  have hsym : (∑' i : (Uᶜ : Set Complex.ZetaZeroIdx), g i.val) =
      ∑' i : Complex.UpperHalfZetaZeroIdx, g i.val := by
    change (∑' i : {i : Complex.ZetaZeroIdx // ¬ 0 < (Complex.zetaZeroVal i).im}, g i.val) =
      ∑' i : Complex.UpperHalfZetaZeroIdx, g i.val
    rw [← upperToLowerZetaEquiv.tsum_eq]
    congr 1; ext i
    change g (Complex.zetaZeroConj i.val) = g i.val
    dsimp only [g]
    have hconj : ((Real.exp u : ℂ) ^ (Complex.zetaZeroVal (Complex.zetaZeroConj i.val) + 1)) /
        (Complex.zetaZeroVal (Complex.zetaZeroConj i.val) *
          (Complex.zetaZeroVal (Complex.zetaZeroConj i.val) + 1)) =
        starRingEnd ℂ (((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i.val + 1)) /
          (Complex.zetaZeroVal i.val * (Complex.zetaZeroVal i.val + 1))) := by
      have harg : Complex.arg (Real.exp u : ℂ) ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hx_pos.le]
        exact Real.pi_ne_zero.symm
      have hpow : (Real.exp u : ℂ) ^ (starRingEnd ℂ (Complex.zetaZeroVal i.val) + 1) =
          starRingEnd ℂ ((Real.exp u : ℂ) ^ (Complex.zetaZeroVal i.val + 1)) := by
        rw [← map_one (starRingEnd ℂ), ← map_add, ← Complex.conj_ofReal (Real.exp u),
          ← Complex.cpow_conj _ _ harg, Complex.conj_ofReal, map_one]
      rw [Complex.zetaZeroVal_zetaZeroConj, map_div₀, map_mul, map_add, map_one, hpow]
    rw [hconj, Complex.conj_re]
  rw [← hsplit, hsym]
  have hU_eq : (∑' i : U, g i.val) = ∑' i : Complex.UpperHalfZetaZeroIdx, g i.val := rfl
  rw [hU_eq, ← two_mul, ← Complex.upperHalfZetaZeroEquivNat.tsum_eq, ← tsum_mul_left,
    ← tsum_mul_left]
  congr 1; ext k
  set ρ := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val
  have hre_ρ : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH _
  have him_ρ : ρ.im = Complex.zetaZeroPosOrd k := rfl
  have hρ_eq : ρ + 1 = ((3 / 2 : ℝ) : ℂ) + (Complex.zetaZeroPosOrd k : ℂ) * I := by
    apply Complex.ext <;> simp [hre_ρ, him_ρ]; norm_num
  have hpow : (Real.exp u : ℂ) ^ (ρ + 1) =
      (Real.exp ((3 / 2 : ℝ) * u) : ℂ) *
        Complex.exp (((Complex.zetaZeroPosOrd k * u : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add,
      hρ_eq]
    congr 1; push_cast; ring
  dsimp only [g]
  rw [hpow, mul_div_assoc, Complex.re_ofReal_mul]
  ring

private noncomputable def psi1Remainder (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x ^ 2 / 2

private noncomputable def psi1TrivialErr (x : ℝ) : ℝ :=
  -(x * Real.log (2 * Real.pi)) + (logDeriv riemannZeta (-1)).re -
    (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2))

private noncomputable def psi1ZeroSum (u₀ v : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * (Complex.exp (((Complex.zetaZeroPosOrd k * (u₀ + v) : ℝ) : ℂ) * I) /
    (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val *
      (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val + 1))).re

private lemma mul_exp_neg_sq_div_two_le_one {H : ℝ} (hH : 4 ≤ H) :
    H * Real.exp (-(H ^ 2 / 2)) ≤ 1 := by
  have h1 : H ^ 2 / 2 + 1 ≤ Real.exp (H ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (H ^ 2 / 2)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith

private lemma gaussian_psi_ibp_bdy {C₁ H u₀ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ x : ℝ, 2 ≤ x → |(∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x ^ 2 / 2| ≤
      C₁ * x ^ ((3 : ℝ) / 2))
    (hH : 4 ≤ H) (hu₀ : 10 ≤ u₀) :
    |(∫ v in (-1 : ℝ)..1,
        ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
          Real.exp ((u₀ + v) / 2)) * gaussianKernel H v) +
      (∫ v in (-1 : ℝ)..1,
        psi1Remainder (Real.exp (u₀ + v)) *
          (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) *
            ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)))| ≤ 2 * C₁ := by
  have hH_pos : 0 < H := by linarith
  set U : ℝ → ℝ := fun v ↦ psi1Remainder (Real.exp (u₀ + v))
  set U' : ℝ → ℝ := fun v ↦ (Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) *
    Real.exp (u₀ + v)
  set W : ℝ → ℝ := fun v ↦ Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * gaussianKernel H v
  set W' : ℝ → ℝ := fun v ↦ Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) *
    ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)
  have hU_cont : ContinuousOn U (Set.uIcc (-1 : ℝ) 1) := by
    have hR₁_cont : Continuous psi1Remainder :=
      continuous_psi1.sub ((continuous_pow 2).div_const 2)
    exact (hR₁_cont.comp (Real.continuous_exp.comp
      (continuous_const.add continuous_id))).continuousOn
  have hW_deriv : ∀ v : ℝ, HasDerivAt W (W' v) v := fun v ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * (u₀ + x)))
        (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * (-(3 / 2 : ℝ))) v := by
      have hl : HasDerivAt (fun x : ℝ ↦ -(3 / 2 : ℝ) * (u₀ + x)) (-(3 / 2 : ℝ)) v := by
        simpa using ((hasDerivAt_const v u₀).add (hasDerivAt_id' v)).const_mul (-(3 / 2 : ℝ))
      exact hl.exp
    have hm := h1.mul (hasDerivAt_gaussianKernel H v)
    convert hm using 1
    dsimp only [W']; ring
  have hW_cont : ContinuousOn W (Set.uIcc (-1 : ℝ) 1) :=
    (fun v _ ↦ (hW_deriv v).continuousAt.continuousWithinAt)
  have hU_deriv_right : ∀ v ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivWithinAt U (U' v) (Set.Ioi v) v := fun v _ ↦ by
    have hexp_pos : 0 < Real.exp (u₀ + v) := Real.exp_pos _
    have hR₁_d : HasDerivWithinAt psi1Remainder
        (Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v))
        (Set.Ioi (Real.exp (u₀ + v))) (Real.exp (u₀ + v)) := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (Real.exp (u₀ + v)) (Real.exp (u₀ + v)) := by
        convert ((hasDerivAt_id' (Real.exp (u₀ + v))).fun_pow 2).div_const 2 using 1; ring
      exact (hasDerivWithinAt_psi1_Ioi hexp_pos.le).sub hsq.hasDerivWithinAt
    have hexp_d : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (u₀ + x))
        (Real.exp (u₀ + v)) (Set.Ioi v) v := by
      have h := ((hasDerivAt_const v u₀).add (hasDerivAt_id' v)).exp
      simpa using h.hasDerivWithinAt
    have hmaps : Set.MapsTo (fun x : ℝ ↦ Real.exp (u₀ + x)) (Set.Ioi v)
        (Set.Ioi (Real.exp (u₀ + v))) := fun x hx ↦
      Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
    exact hR₁_d.comp v hexp_d hmaps
  have hU'_int : IntervalIntegrable U' volume (-1 : ℝ) 1 := by
    have h1 : IntervalIntegrable (fun v : ℝ ↦ Chebyshev.psi (Real.exp (u₀ + v)))
        volume (-1 : ℝ) 1 :=
      (Chebyshev.psi_mono.comp (Real.exp_strictMono.monotone.comp
        (monotone_const.add monotone_id))).intervalIntegrable
    have h2 : IntervalIntegrable (fun v : ℝ ↦ Real.exp (u₀ + v)) volume (-1 : ℝ) 1 :=
      (Real.continuous_exp.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    exact (h1.sub h2).mul_continuousOn
      (Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn
  have hW'_int : IntervalIntegrable W' volume (-1 : ℝ) 1 :=
    (by unfold W' gaussianKernel; fun_prop : Continuous W').intervalIntegrable _ _
  have hibp_raw := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hU_cont hW_cont hU_deriv_right (fun v _ ↦ (hW_deriv v).hasDerivWithinAt) hU'_int hW'_int
  have hcongr : (∫ v in (-1 : ℝ)..1,
      ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
        Real.exp ((u₀ + v) / 2)) * gaussianKernel H v) =
      ∫ v in (-1 : ℝ)..1, U' v * W v := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [U', W]
    have hpow : Real.exp (u₀ + v) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) =
        (Real.exp ((u₀ + v) / 2))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv, ← hpow]; ring
  have hsum_eq : (∫ v in (-1 : ℝ)..1,
      ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
        Real.exp ((u₀ + v) / 2)) * gaussianKernel H v) +
      (∫ v in (-1 : ℝ)..1, U v * W' v) = U 1 * W 1 - U (-1) * W (-1) := by
    rw [hcongr]; linarith [hibp_raw]
  rw [hsum_eq]
  have hHexp_le1 := mul_exp_neg_sq_div_two_le_one hH
  have hpt : ∀ v ∈ ({(1 : ℝ), -1} : Set ℝ), |U v * W v| ≤ C₁ := by
    intro v hv
    have hu_ge2 : 2 ≤ Real.exp (u₀ + v) := by
      have h1 : (2 : ℝ) ≤ u₀ + v := by rcases hv with rfl | rfl <;> linarith
      exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr h1)
    have hU_le : |U v| ≤ C₁ * Real.exp ((3 / 2 : ℝ) * (u₀ + v)) := by
      have h := hC₁ (Real.exp (u₀ + v)) hu_ge2
      have hrpow : (Real.exp (u₀ + v)) ^ ((3 : ℝ) / 2) = Real.exp ((3 / 2 : ℝ) * (u₀ + v)) := by
        rw [← Real.exp_mul]; ring_nf
      simpa only [U, psi1Remainder, hrpow] using h
    have hgk_le : gaussianKernel H v ≤ H * Real.exp (-(H ^ 2 / 2)) := by
      unfold gaussianKernel
      have hv2 : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> norm_num
      rw [hv2, mul_one]
      have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
      exact mul_le_mul_of_nonneg_right (div_le_self hH_pos.le hsq2pi) (Real.exp_pos _).le
    rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (gaussianKernel_pos hH_pos v))]
    have hcancel : Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) = 1 := by
      rw [← Real.exp_add]; simp
    calc |U v| * (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * gaussianKernel H v)
        ≤ (C₁ * Real.exp ((3 / 2 : ℝ) * (u₀ + v))) *
            (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * (H * Real.exp (-(H ^ 2 / 2)))) :=
          mul_le_mul hU_le (mul_le_mul_of_nonneg_left hgk_le (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (gaussianKernel_pos hH_pos v).le) (by positivity)
      _ = C₁ * (Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
            (H * Real.exp (-(H ^ 2 / 2))) := by ring
      _ = C₁ * (H * Real.exp (-(H ^ 2 / 2))) := by rw [hcancel, mul_one]
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hHexp_le1 hC₁_pos.le
      _ = C₁ := mul_one C₁
  exact (abs_sub _ _).trans (by linarith [hpt 1 (Or.inl rfl), hpt (-1) (Or.inr rfl)])

private lemma gaussian_E0_integral_bound {H u₀ : ℝ} (hH : 4 ≤ H) (hu₀ : 6 * Real.log H + 10 ≤ u₀) :
    IntervalIntegrable (fun v : ℝ ↦
      (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
        ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) volume (-1 : ℝ) 1 ∧
    |∫ v in (-1 : ℝ)..1,
      (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
        ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)| ≤
      4 * (Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 2) := by
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hu₀_ge10 : 10 ≤ u₀ := by linarith
  set C₀ : ℝ := Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 2
  have hC₀_pos : 0 < C₀ := by
    have : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    positivity
  have hint : IntervalIntegrable (fun v : ℝ ↦
      (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
        ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) volume (-1 : ℝ) 1 := by
    have hcont : ContinuousOn (fun v : ℝ ↦
        (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
          ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) (Set.uIcc (-1 : ℝ) 1) := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hx1 : 1 < Real.exp (u₀ + v) := Real.one_lt_exp_iff.mpr (by linarith [hv.1])
      have hx0 : 0 < Real.exp (u₀ + v) := by linarith
      have h1 : ContinuousAt psi1TrivialErr (Real.exp (u₀ + v)) := by
        unfold psi1TrivialErr
        have hsub : Real.exp (u₀ + v) - 1 ≠ 0 := by linarith
        have hdiv : (Real.exp (u₀ + v) + 1) / (Real.exp (u₀ + v) - 1) ≠ 0 :=
          (div_pos (by linarith) (by linarith)).ne'
        have h1m : 1 - (Real.exp (u₀ + v))⁻¹ ^ 2 ≠ 0 := by
          have : (Real.exp (u₀ + v))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
          have : (Real.exp (u₀ + v))⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr hx0]
          linarith
        have hx_ne : Real.exp (u₀ + v) ≠ 0 := hx0.ne'
        have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
        fun_prop (disch := assumption)
      have h2 : ContinuousAt (fun y : ℝ ↦ psi1TrivialErr (Real.exp (u₀ + y))) v :=
        h1.comp (f := fun y : ℝ ↦ Real.exp (u₀ + y)) (by fun_prop)
      have h3 : ContinuousAt (fun y : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * (u₀ + y))) v := by fun_prop
      have h4 : ContinuousAt (fun y : ℝ ↦ (-3 / 2 - H ^ 2 * y) * gaussianKernel H y) v := by
        unfold gaussianKernel; fun_prop
      exact ((h2.mul h3).mul h4).continuousWithinAt
    exact hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hpt : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      |(psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
        ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)| ≤ 2 * C₀ := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    set x := Real.exp (u₀ + v)
    have hx_ge2 : 2 ≤ x := by
      have : (2 : ℝ) ≤ u₀ + v := by linarith [hv.1]
      exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr this)
    have hE₀_le : |psi1TrivialErr x| ≤ C₀ * x := by
      have htriv := abs_trivialZeroTerm_le hx_ge2
      have h2x : 2 / x ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hlog2pi_pos : 0 < Real.log (2 * Real.pi) :=
        Real.log_pos (by linarith [Real.pi_gt_three])
      have h1 : |-(x * Real.log (2 * Real.pi)) + (logDeriv riemannZeta (-1)).re| ≤
          x * Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| * x := by
        calc |-(x * Real.log (2 * Real.pi)) + (logDeriv riemannZeta (-1)).re|
            ≤ |-(x * Real.log (2 * Real.pi))| + |(logDeriv riemannZeta (-1)).re| := abs_add_le _ _
          _ = x * Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| := by
              rw [abs_neg, abs_of_pos (mul_pos (by linarith) hlog2pi_pos)]
          _ ≤ x * Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| * x := by
              nlinarith [abs_nonneg (logDeriv riemannZeta (-1)).re]
      unfold psi1TrivialErr
      exact (abs_sub _ _).trans (by linarith)
    have hexp_mul : x * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) = Real.exp (-((u₀ + v) / 2)) := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    have hdecay : Real.exp (-((u₀ + v) / 2)) * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) ≤
        2 := by
      have h32 : 3 / 2 + H ^ 2 * |v| ≤ 2 * H ^ 2 := by
        have hv1 : |v| ≤ 1 := abs_le.mpr hv
        nlinarith
      have hgk : gaussianKernel H v ≤ H := by
        unfold gaussianKernel
        have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
          simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
        exact (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
          (div_le_self hH_pos.le hsq2pi)
      have hH3 : H ^ 3 ≤ Real.exp ((u₀ + v) / 2) := by
        have h1 : 3 * Real.log H ≤ (u₀ + v) / 2 := by linarith [hv.1, hu₀]
        have h2 : H ^ 3 = Real.exp (3 * Real.log H) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hH_pos, ← Real.rpow_natCast]; norm_num
        rw [h2]; exact Real.exp_le_exp.mpr h1
      have hprod : Real.exp (-((u₀ + v) / 2)) * (2 * H ^ 3) ≤ 2 := by
        rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      calc Real.exp (-((u₀ + v) / 2)) * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)
          ≤ Real.exp (-((u₀ + v) / 2)) * ((2 * H ^ 2) * H) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h32 hgk (gaussianKernel_pos hH_pos v).le (by positivity))
              (Real.exp_pos _).le
        _ = Real.exp (-((u₀ + v) / 2)) * (2 * H ^ 3) := by ring
        _ ≤ 2 := hprod
    have habs_lin : |-3 / 2 - H ^ 2 * v| ≤ 3 / 2 + H ^ 2 * |v| := by
      have h1 := abs_sub (-3 / 2 : ℝ) (H ^ 2 * v)
      have h32 : |(-3 / 2 : ℝ)| = 3 / 2 := by norm_num
      rw [h32, abs_mul, abs_of_pos (sq_pos_of_pos hH_pos)] at h1
      exact h1
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (gaussianKernel_pos hH_pos v)]
    calc |psi1TrivialErr x| * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) *
          (|-3 / 2 - H ^ 2 * v| * gaussianKernel H v)
        ≤ (C₀ * x) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) *
            ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hE₀_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right habs_lin (gaussianKernel_pos hH_pos v).le)
            (mul_nonneg (abs_nonneg _) (gaussianKernel_pos hH_pos v).le) (by positivity)
      _ = C₀ * (Real.exp (-((u₀ + v) / 2)) * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)) := by
          rw [← hexp_mul]; ring
      _ ≤ C₀ * 2 := mul_le_mul_of_nonneg_left hdecay hC₀_pos.le
      _ = 2 * C₀ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := 2 * C₀) fun v hv ↦ by
      rw [Real.norm_eq_abs]; exact hpt v (Set.uIoc_subset_uIcc hv)
  rw [Real.norm_eq_abs] at hnorm
  have habs2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [habs2] at hnorm
  linarith

private lemma gaussian_Z_integral_bound (hRH : RiemannHypothesis) {H u₀ : ℝ} (hH : 4 ≤ H) :
    IntervalIntegrable (fun v : ℝ ↦
      -(psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v))) volume (-1 : ℝ) 1 ∧
    |(∫ v in (-1 : ℝ)..1, psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) -
      (-(∑' k : ℕ,
        (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
          (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))))| ≤
      5 * (∑' k : ℕ, 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) := by
  have hH_pos : 0 < H := by linarith
  set S₂ : ℝ := ∑' k : ℕ, 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)
  have hS₂_summ : Summable (fun k : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) :=
    (Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2).congr fun _ ↦ by ring
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  set F : ℕ → ℝ → ℂ := fun k v ↦
    (2 : ℂ) * (Complex.exp (((Complex.zetaZeroPosOrd k * (u₀ + v) : ℝ) : ℂ) * I) /
      (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val *
        (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val + 1))) *
      (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ)
  have hnorm_F : ∀ k v, ‖F k v‖ ≤
      (2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
        ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := by
    intro k v
    set ρ := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val
    have hre_ρ : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH _
    have him_ρ : ρ.im = Complex.zetaZeroPosOrd k := rfl
    have hρ_sq : 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre_ρ, him_ρ]; ring
    have hden_ge : 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
      rw [hρ_sq, norm_mul, sq]
      exact mul_le_mul_of_nonneg_left (norm_zetaZeroVal_le_norm_add_one _) (norm_nonneg _)
    have hden_pos : 0 < 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2 := by positivity
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_div, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos hH_pos v)]
    have habs_lin : |-3 / 2 - H ^ 2 * v| ≤ 3 / 2 + H ^ 2 * |v| := by
      have h1 : |-3 / 2 - H ^ 2 * v| ≤ |-3 / 2| + |H ^ 2 * v| := abs_sub _ _
      have h32 : |(-3 / 2 : ℝ)| = 3 / 2 := by norm_num
      rw [h32, abs_mul, abs_of_pos (sq_pos_of_pos hH_pos)] at h1
      exact h1
    have hinv_le : 1 / ‖ρ * (ρ + 1)‖ ≤ 1 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_ge
    calc 2 * (1 / ‖ρ * (ρ + 1)‖) * (|-3 / 2 - H ^ 2 * v| * gaussianKernel H v)
        ≤ 2 * (1 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
            ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
            (mul_le_mul_of_nonneg_right habs_lin (gaussianKernel_pos hH_pos v).le)
            (mul_nonneg (abs_nonneg _) (gaussianKernel_pos hH_pos v).le) (by positivity)
      _ = (2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
            ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := by ring
  have hint_weight : Integrable (fun v : ℝ ↦ (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := by
    refine (((integrable_gaussianKernel hH_pos).const_mul (3 / 2 : ℝ)).add
      ((integrable_abs_mul_gaussianKernel hH_pos).const_mul (H ^ 2))).congr
      (ae_of_all _ fun v ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hF_int : ∀ k, Integrable (F k) := fun k ↦ by
    refine (hint_weight.const_mul (2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2))).mono' ?_ ?_
    · exact (by unfold F gaussianKernel; fun_prop : Continuous (F k)).aestronglyMeasurable
    · exact ae_of_all _ (hnorm_F k)
  have hF_summ_int : Summable (fun k : ℕ ↦ ∫ v : ℝ, ‖F k v‖) := by
    set W_int : ℝ := ∫ v : ℝ, (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v
    refine (hS₂_summ.mul_right W_int).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [← integral_const_mul]
    exact integral_mono (hF_int k).norm (hint_weight.const_mul _) (hnorm_F k)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_summ_int
  have hZ_eq_re : ∀ v : ℝ, psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v) =
      (∑' k : ℕ, F k v).re := by
    intro v
    have hsF : Summable (fun k : ℕ ↦ F k v) :=
      (hS₂_summ.mul_right ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)).of_norm_bounded
        (fun k ↦ hnorm_F k v)
    have hre := Complex.reCLM.map_tsum hsF
    change (∑' k : ℕ, F k v).re = ∑' k : ℕ, (F k v).re at hre
    rw [hre]
    unfold psi1ZeroSum
    rw [← tsum_mul_right]
    congr 1; ext k
    dsimp only [F]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hF_eval : ∀ k : ℕ, (∫ v : ℝ, F k v).re =
      -((Real.cos (Complex.zetaZeroPosOrd k * u₀) +
          2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
        (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))) := by
    intro k
    set ρ := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat k).val
    have hre_ρ : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH _
    have him_ρ : ρ.im = Complex.zetaZeroPosOrd k := rfl
    have h1 : ∫ v : ℝ, F k v = (2 : ℂ) *
        ∫ v : ℝ, (Complex.exp (((ρ.im * (u₀ + v) : ℝ) : ℂ) * I) / (ρ * (ρ + 1))) *
          (((-3 / 2 - H ^ 2 * v) * gaussianKernel H v : ℝ) : ℂ) := by
      rw [← integral_const_mul]; congr 1; ext v; dsimp only [F]; rw [him_ρ]; ring
    rw [h1, gaussian_ibp_zeroTerm hH_pos u₀ hre_ρ]
    set t := Complex.zetaZeroPosOrd k
    have hρ_eq : ρ = (1 / 2 : ℂ) + (t : ℂ) * I := by apply Complex.ext <;> simp [hre_ρ, him_ρ, t]
    have hden_pos : 0 < 1 / 4 + t ^ 2 := by positivity
    have hinv_ρ : ρ⁻¹ = (((1 / 2 : ℝ) : ℂ) - (t : ℂ) * I) / ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hden_pos.ne'), inv_mul_eq_iff_eq_mul₀
        (by intro h0; have := congrArg Complex.re h0; simp [hre_ρ] at this)]
      rw [hρ_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp_re : ((2 : ℂ) *
        (-(Complex.exp (((t * u₀ : ℝ) : ℂ) * I) *
            (((1 / 2 : ℝ) : ℂ) - (t : ℂ) * I) / ((1 / 4 + t ^ 2 : ℝ) : ℂ)) *
          (Real.exp (-(t ^ 2 / (2 * H ^ 2))) : ℂ))).re =
        -((Real.cos (t * u₀) + 2 * t * Real.sin (t * u₀)) / (1 / 4 + t ^ 2) *
          Real.exp (-(t ^ 2 / (2 * H ^ 2)))) := by
      rw [Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.neg_re, Complex.div_ofReal_re, Complex.add_re,
        Complex.sub_re, Complex.mul_im, Complex.neg_im, Complex.div_ofReal_im, Complex.add_im,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him_ρ, div_eq_mul_inv, hinv_ρ]
    convert hexp_re using 2
    ring
  have hF_tsum_aesm : AEStronglyMeasurable (fun v : ℝ ↦ ∑' k : ℕ, F k v) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ (hF_int k).1)
      (ae_of_all _ fun v ↦ ?_)
    have hsF : Summable (fun k : ℕ ↦ F k v) :=
      (hS₂_summ.mul_right ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)).of_norm_bounded
        (fun k ↦ hnorm_F k v)
    exact hsF.hasSum.tendsto_sum_nat
  have hF_tsum_norm : ∀ v : ℝ, ‖∑' k : ℕ, F k v‖ ≤
      S₂ * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := fun v ↦ by
    have hsF : Summable (fun k : ℕ ↦ F k v) :=
      (hS₂_summ.mul_right ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v)).of_norm_bounded
        (fun k ↦ hnorm_F k v)
    calc ‖∑' k : ℕ, F k v‖
        ≤ ∑' k : ℕ, ‖F k v‖ := norm_tsum_le_tsum_norm hsF.norm
      _ ≤ ∑' k : ℕ, (2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
            ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) :=
          hsF.norm.tsum_le_tsum (fun k ↦ hnorm_F k v) (hS₂_summ.mul_right _)
      _ = S₂ * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := tsum_mul_right
  have hint_sum : Integrable (fun v : ℝ ↦ ∑' k : ℕ, F k v) :=
    (hint_weight.const_mul S₂).mono' hF_tsum_aesm (ae_of_all _ hF_tsum_norm)
  have hZ_int_all : Integrable (fun v : ℝ ↦ (∑' k : ℕ, F k v).re) :=
    Complex.reCLM.integrable_comp hint_sum
  have hInt_i1 : IntervalIntegrable (fun v : ℝ ↦
      -(psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v))) volume (-1 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (hZ_int_all.neg.integrableOn).congr_fun
      (fun v _ ↦ by rw [Pi.neg_apply, hZ_eq_re v]) measurableSet_Icc
  refine ⟨hInt_i1, ?_⟩
  have hZ_tail : |∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (∑' k : ℕ, F k v).re| ≤ 4 * S₂ := by
    have h1 := norm_integral_le_integral_norm
      (f := fun v : ℝ ↦ (∑' k : ℕ, F k v).re) (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)ᶜ)
    rw [Real.norm_eq_abs] at h1
    have h2 : ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, ‖(∑' k : ℕ, F k v).re‖ ≤
        ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, S₂ * ((3 / 2 + H ^ 2 * |v|) * gaussianKernel H v) := by
      refine setIntegral_mono_on hZ_int_all.norm.integrableOn
        (hint_weight.const_mul S₂).integrableOn measurableSet_Icc.compl fun v _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hF_tsum_norm v)
    rw [integral_const_mul] at h2
    calc |∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (∑' k : ℕ, F k v).re|
        ≤ S₂ * ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (3 / 2 + H ^ 2 * |v|) * gaussianKernel H v :=
          h1.trans h2
      _ ≤ S₂ * (4 * H * Real.exp (-(H ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left (gaussian_tail_bound hH) hS₂_nn
      _ = 4 * S₂ * (H * Real.exp (-(H ^ 2 / 2))) := by ring
      _ ≤ 4 * S₂ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_two_le_one hH) (by positivity)
      _ = 4 * S₂ := mul_one _
  have hZ_split : (∫ v in (-1 : ℝ)..1,
      psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) =
      (∫ v : ℝ, (∑' k : ℕ, F k v).re) -
        ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (∑' k : ℕ, F k v).re := by
    have h1 : (∫ v in (-1 : ℝ)..1,
        psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) =
        ∫ v in Set.Icc (-1 : ℝ) 1, (∑' k : ℕ, F k v).re := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun v _ ↦ hZ_eq_re v
    rw [h1]
    have htot := integral_add_compl (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc hZ_int_all
    linarith
  have hcos_summ : Summable (fun k : ℕ ↦
      (Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))) := by
    refine hS₂_summ.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
      (div_le_div_of_nonneg_right ((Real.abs_cos_le_one _).trans (by norm_num)) (by positivity))
  have hsin_summ : Summable (fun k : ℕ ↦
      (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
        (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))) := by
    refine (hS₂_summ.mul_right (2 * H ^ 2)).of_norm_bounded fun k ↦ ?_
    set t := Complex.zetaZeroPosOrd k
    have ht_pos : 0 < t := Complex.zetaZeroPosOrd_pos k
    have hexp_le : t * Real.exp (-(t ^ 2 / (2 * H ^ 2))) ≤ 2 * H ^ 2 := by
      have h1 : t ^ 2 / (2 * H ^ 2) + 1 ≤ Real.exp (t ^ 2 / (2 * H ^ 2)) := by
        linarith [Real.add_one_le_exp (t ^ 2 / (2 * H ^ 2))]
      have h2 : t ^ 2 + 2 * H ^ 2 ≤ 2 * H ^ 2 * Real.exp (t ^ 2 / (2 * H ^ 2)) := by
        have hmul : 2 * H ^ 2 * (t ^ 2 / (2 * H ^ 2) + 1) = t ^ 2 + 2 * H ^ 2 := by
          field_simp [hH_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * H ^ 2)
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_pos_of_pos hH_pos]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos ht_pos, abs_of_pos (by positivity : 0 < 1 / 4 + t ^ 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * t * |Real.sin (t * u₀)| / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2)))
        ≤ 2 * t * 1 / (1 / 4 + t ^ 2) * Real.exp (-(t ^ 2 / (2 * H ^ 2))) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (2 / (1 / 4 + t ^ 2)) * (t * Real.exp (-(t ^ 2 / (2 * H ^ 2)))) := by ring
      _ ≤ (2 / (1 / 4 + t ^ 2)) * (2 * H ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hZ_full : (∫ v : ℝ, (∑' k : ℕ, F k v).re) =
      -(∑' k : ℕ,
        (Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))) -
      (∑' k : ℕ,
        (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
          (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
          Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))) := by
    have hsumm_eval : Summable (fun k : ℕ ↦ ∫ v : ℝ, F k v) :=
      hF_summ_int.of_norm_bounded fun k ↦ norm_integral_le_integral_norm _
    have hre_int : (∫ v : ℝ, (∑' k : ℕ, F k v).re) = (∫ v : ℝ, ∑' k : ℕ, F k v).re :=
      Complex.reCLM.integral_comp_comm hint_sum
    rw [hre_int, ← htsum_int]
    have hre_tsum := Complex.reCLM.map_tsum hsumm_eval
    change (∑' k : ℕ, ∫ v : ℝ, F k v).re = ∑' k : ℕ, (∫ v : ℝ, F k v).re at hre_tsum
    rw [hre_tsum]
    simp_rw [hF_eval]
    rw [← tsum_neg, ← (hcos_summ.neg).tsum_sub hsin_summ]
    congr 1; ext k; ring
  have hcos_le : |∑' k : ℕ,
      (Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
        Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))| ≤ S₂ := by
    calc |∑' k : ℕ,
          (Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
            Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))|
        ≤ ∑' k : ℕ,
            |(Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
              Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hcos_summ.norm
      _ ≤ S₂ := hcos_summ.abs.tsum_le_tsum (fun k ↦ by
          rw [abs_mul, abs_div,
            abs_of_pos (by positivity : 0 < 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2),
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
            (div_le_div_of_nonneg_right ((Real.abs_cos_le_one _).trans (by norm_num))
              (by positivity))) hS₂_summ
  rw [hZ_split, hZ_full]
  set S_sin : ℝ := ∑' k : ℕ,
    (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
      (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
      Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))
  set S_cos : ℝ := ∑' k : ℕ,
    (Real.cos (Complex.zetaZeroPosOrd k * u₀) / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) *
      Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))
  set T_tail : ℝ := ∫ v in (Set.Icc (-1 : ℝ) 1)ᶜ, (∑' k : ℕ, F k v).re
  have hrearr : -S_cos - S_sin - T_tail - (-S_sin) = -(S_cos + T_tail) := by ring
  rw [hrearr, abs_neg]
  exact (abs_add_le S_cos T_tail).trans (by linarith)

/-- Under RH, the Gaussian-smoothed normalized Chebyshev error on `[-1, 1]` equals minus the
damped sine series over the positive ordinates of the non-trivial zeros of `ζ`, up to an
absolute `O(1)` error uniform in `H ≥ 4` and `u₀ ≥ 6 log H + 10`. -/
theorem gaussian_weighted_psi_formula (hRH : RiemannHypothesis) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∀ H u₀ : ℝ, 4 ≤ H → 6 * Real.log H + 10 ≤ u₀ →
      |(∫ v in (-1 : ℝ)..1,
          ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
            Real.exp ((u₀ + v) / 2)) * gaussianKernel H v) -
        (-(∑' k : ℕ,
          (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
            (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
            Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))))| ≤ C_err := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_psi1_sub_half_sq_le_of_rh hRH
  set S₂ : ℝ := ∑' k : ℕ, 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  set C₀ : ℝ := Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 2
  have hC₀_pos : 0 < C₀ := by
    have : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    positivity
  refine ⟨2 * C₁ + 4 * C₀ + 5 * S₂ + 1, by positivity, fun H u₀ hH hu₀ ↦ ?_⟩
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hu₀_ge10 : 10 ≤ u₀ := by linarith
  have hbdy := gaussian_psi_ibp_bdy hC₁_pos hC₁ hH hu₀_ge10
  obtain ⟨hi2, hE₀⟩ := gaussian_E0_integral_bound hH hu₀
  obtain ⟨hi1, hZ⟩ := gaussian_Z_integral_bound hRH (u₀ := u₀) hH
  have hUW'_eq : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      psi1Remainder (Real.exp (u₀ + v)) *
        (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) =
      -(psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) +
        (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
          ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have hx_gt1 : 1 < Real.exp (u₀ + v) := Real.one_lt_exp_iff.mpr (by linarith [hv.1])
    have hexp := chebyshev_psi1_explicit_formula hx_gt1
    have hre := re_tsum_psi1_zeroTerm_eq_tsum_nat hRH (u := u₀ + v)
    have hU_eq : psi1Remainder (Real.exp (u₀ + v)) =
        -(Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * psi1ZeroSum u₀ v) +
          psi1TrivialErr (Real.exp (u₀ + v)) := by
      unfold psi1Remainder psi1ZeroSum psi1TrivialErr
      rw [hexp, hre]; ring
    have hcancel : Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hU_eq]
    calc (-(Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * psi1ZeroSum u₀ v) +
            psi1TrivialErr (Real.exp (u₀ + v))) *
          (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v))
        = -((Real.exp ((3 / 2 : ℝ) * (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
            (psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v))) +
          (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
            ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v) := by ring
      _ = -(psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) +
          (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
            ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v) := by rw [hcancel, one_mul]
  have hInt_UW' : (∫ v in (-1 : ℝ)..1,
      psi1Remainder (Real.exp (u₀ + v)) *
        (Real.exp (-(3 / 2 : ℝ) * (u₀ + v)) * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v))) =
      -(∫ v in (-1 : ℝ)..1, psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)) +
        ∫ v in (-1 : ℝ)..1,
          (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
            ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v) := by
    rw [intervalIntegral.integral_congr (μ := volume) hUW'_eq,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]
  set I_lhs : ℝ := ∫ v in (-1 : ℝ)..1,
    ((Chebyshev.psi (Real.exp (u₀ + v)) - Real.exp (u₀ + v)) /
      Real.exp ((u₀ + v) / 2)) * gaussianKernel H v
  set I_Z : ℝ := ∫ v in (-1 : ℝ)..1,
    psi1ZeroSum u₀ v * ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)
  set I_E₀ : ℝ := ∫ v in (-1 : ℝ)..1,
    (psi1TrivialErr (Real.exp (u₀ + v)) * Real.exp (-(3 / 2 : ℝ) * (u₀ + v))) *
      ((-3 / 2 - H ^ 2 * v) * gaussianKernel H v)
  set S_sin : ℝ := ∑' k : ℕ,
    (2 * Complex.zetaZeroPosOrd k * Real.sin (Complex.zetaZeroPosOrd k * u₀)) /
      (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) *
      Real.exp (-((Complex.zetaZeroPosOrd k) ^ 2 / (2 * H ^ 2)))
  rw [hInt_UW'] at hbdy
  have hsplit : I_lhs - (-S_sin) = (I_lhs + (-I_Z + I_E₀)) + (I_Z - (-S_sin)) - I_E₀ := by ring
  rw [hsplit]
  have htri1 := abs_sub ((I_lhs + (-I_Z + I_E₀)) + (I_Z - (-S_sin))) I_E₀
  have htri2 := abs_add_le (I_lhs + (-I_Z + I_E₀)) (I_Z - (-S_sin))
  linarith

/-- The integral of the normalized Gaussian kernel over `[-1, 1]` is at most `1`. -/
lemma integral_gaussianKernel_Icc_le_one {H : ℝ} (hH : 0 < H) :
    ∫ v in (-1 : ℝ)..1, gaussianKernel H v ≤ 1 := by
  have hint := integrable_gaussianKernel hH
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hle : ∫ v in Set.Ioc (-1 : ℝ) 1, gaussianKernel H v ≤ ∫ v : ℝ, gaussianKernel H v :=
    MeasureTheory.setIntegral_le_integral hint (ae_of_all _ fun v ↦ (gaussianKernel_pos hH v).le)
  have heq : ∫ v : ℝ, gaussianKernel H v = 1 := by
    have h0 := gaussian_integral_cexp_I hH 0
    have hc : (∫ v : ℝ, (gaussianKernel H v : ℂ)) = 1 := by simpa using h0
    have hre := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)
    simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hre
    rw [hre, hc]
    simp
  linarith

end PaperLib.LSeries
