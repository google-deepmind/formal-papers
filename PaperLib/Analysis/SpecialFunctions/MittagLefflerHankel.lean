/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hankel Contour Asymptotics of Mittag-Leffler Functions

Establishes large-argument asymptotic expansions of the Mittag-Leffler functions
$E_\alpha(-x^\alpha)$ for all $\alpha > 0$ (both the purely algebraic expansion for
$0 < \alpha < 2$ and the exponential-plus-algebraic residue expansion for $\alpha \ge 2$) as well
as the sharp exponential growth bound for $t^{\alpha - 1}|E_{\alpha,\alpha}(-t^\alpha)|$ when
$\alpha > 2$.

All proofs are carried out under standard Lean axioms using the log-polar Hankel contour
representation of `Complex.Gamma⁻¹` and Cauchy's integral formula on axis-aligned rectangles.

## Main declarations

- `Real.mittagLefflerOne_neg_rpow_asymptotics_lt_two`: algebraic asymptotic expansion of
  $E_\alpha(-x^\alpha)$ as $x \to +\infty$ for $0 < \alpha < 2$.
- `Real.mittagLefflerOne_neg_rpow_asymptotics_ge_two`: exponential-sum plus $O(|x|^{-\alpha})$
  asymptotic expansion of $E_\alpha(-x^\alpha)$ as $x \to +\infty$ for $\alpha \ge 2$.
- `Real.exists_bound_exp_neg_cos_mul_rpow_mittagLeffler_self`: uniform exponential growth bound
  $\mathrm{e}^{-t \cos(\pi/\alpha)} t^{\alpha - 1} |E_{\alpha,\alpha}(-t^\alpha)| \le C$ for
  $\alpha > 2$ and $t \ge 0$.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Real Topology

namespace Real

/-! ### Algebraic Asymptotics for `0 < α < 2` -/

/-- Large-argument algebraic asymptotic expansion of the one-parameter Mittag-Leffler function
$E_\alpha(-x^\alpha)$ for $0 < \alpha < 2$: for every truncation order $N \in \mathbb{N}$,
$$E_\alpha(-x^\alpha) + \sum_{k=1}^{N} \frac{(-1)^k}{\Gamma(1 - \alpha k)\, x^{\alpha k}}
  = O\!\left(|x|^{-\alpha(N + 1)}\right) \quad (x \to +\infty).$$ -/
theorem mittagLefflerOne_neg_rpow_asymptotics_lt_two {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (N : ℕ) :
    (fun x : ℝ ↦ Real.mittagLefflerOne α (-(x ^ α)) +
      ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k) / (Real.Gamma (1 - α * (k : ℝ)) * x ^ (α * (k : ℝ))))
      =O[Filter.atTop] (fun x : ℝ ↦ |x| ^ (-(α * (N : ℝ) + α))) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_sub_sum_le_div_pow hα0 hα2 1 N
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hη : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hsum_eq :
      Real.mittagLefflerOne α (-(x ^ α)) +
        ∑ k ∈ Finset.Icc 1 N,
          ((-1 : ℝ) ^ k) / (Real.Gamma (1 - α * (k : ℝ)) * x ^ (α * (k : ℝ))) =
        Real.mittagLeffler α 1 (-(x ^ α)) -
          ∑ k ∈ Finset.Icc 1 N,
            (-1 : ℝ) ^ (k + 1) * (Real.Gamma (1 - α * (k : ℝ)))⁻¹ *
              (x ^ α) ^ (-(k : ℝ)) := by
    rw [Real.mittagLefflerOne_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_neg hη.le, ← Real.rpow_mul hx0.le, pow_succ]
    ring_nf
  rw [hsum_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpow_eq : (x ^ α) ^ (N + 1) = x ^ (α * (N : ℝ) + α) := by
    rw [← Real.rpow_natCast (x ^ α) (N + 1), ← Real.rpow_mul hx0.le, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hrhs : C / (x ^ α) ^ (N + 1) = C * |(|x| ^ (-(α * (N : ℝ) + α)))| := by
    rw [hpow_eq, abs_of_pos hx0, Real.rpow_neg hx0.le,
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hx0 _)), div_eq_mul_inv]
  exact (hbd (x ^ α) hη).trans_eq hrhs

/-! ### Shifted Log-Polar Hankel Contour Mechanics -/

private lemma re_exp_add_mul_I (u θ : ℝ) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_exp_exp_add_mul (c : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
      c * ((u : ℂ) + (θ : ℂ) * Complex.I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c.re * u - c.im * θ) := by
  rw [Complex.norm_exp, Complex.add_re, re_exp_add_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring_nf

private lemma integrableOn_hankelKernel_ray (a : ℝ) {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (c : ℂ) (ε : ℝ) (hε : ε = φ ∨ ε = -φ) :
    IntegrableOn
      (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (ε : ℂ) * Complex.I) +
        c * ((u : ℂ) + (ε : ℂ) * Complex.I)))
      (Set.Ioi a) := by
  have hcos : Real.cos ε < 0 := by
    rcases hε with rfl | rfl
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith [Real.pi_pos])
    · rw [Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith [Real.pi_pos])
  have hzero : Tendsto (fun u : ℝ ↦ (c.re + 1) * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c.re + 1)).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ Real.cos ε + (c.re + 1) * (u / Real.exp u)) atTop
      (𝓝 (Real.cos ε)) := by
    simpa using tendsto_const_nhds.add hzero
  have hev : ∀ᶠ u : ℝ in atTop, Real.exp u * Real.cos ε + c.re * u ≤ -u := by
    filter_upwards [hfac.eventually (gt_mem_nhds hcos)] with u hu
    have hexp : 0 < Real.exp u := Real.exp_pos u
    have hmul := mul_le_mul_of_nonneg_left hu.le hexp.le
    have hsimp : Real.exp u * (Real.cos ε + (c.re + 1) * (u / Real.exp u)) =
        Real.exp u * Real.cos ε + (c.re + 1) * u := by
      field_simp [hexp.ne']
    linarith
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp hev
  let B : ℝ := max a B₀
  have hsplit : Set.Ioi a = Set.Ioc a B ∪ Set.Ioi B :=
    (Set.Ioc_union_Ioi_eq_Ioi (le_max_left a B₀)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hdom :
        IntegrableOn (fun u : ℝ ↦ Real.exp (-c.im * ε) * Real.exp (-u)) (Set.Ioi B) :=
      (integrableOn_exp_neg_Ioi B).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_exp_exp_add_mul, ← Real.exp_add]
    have huB : B₀ ≤ u := (le_max_right a B₀).trans (mem_Ioi.mp hu).le
    have hle := hB₀ u huB
    exact Real.exp_le_exp.mpr (by linarith)

private lemma ml_term_tsum_eq (α : ℝ) (β z w : ℂ)
    (hw : ‖z * Complex.exp (-((α : ℂ) * w))‖ < 1) :
    (∑' n : ℕ, z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z) := by
  have hterm : ∀ n : ℕ,
      z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
        Complex.exp (Complex.exp w + (1 - β) * w) * (z * Complex.exp (-((α : ℂ) * w))) ^ n := by
    intro n
    rw [mul_pow, ← Complex.exp_natCast_mul]
    have hexp :
        Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
          Complex.exp (Complex.exp w + (1 - β) * w) *
            Complex.exp ((n : ℂ) * -((α : ℂ) * w)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hw]
  have hne : Complex.exp ((α : ℂ) * w) ≠ 0 := Complex.exp_ne_zero _
  have hsub : 1 - z * Complex.exp (-((α : ℂ) * w)) =
      (Complex.exp ((α : ℂ) * w) - z) / Complex.exp ((α : ℂ) * w) := by
    rw [Complex.exp_neg]; field_simp [hne]
  rw [hsub, inv_div]
  have hnum : Complex.exp (Complex.exp w + (1 - β) * w) * Complex.exp ((α : ℂ) * w) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← mul_div_assoc, hnum]

private lemma tsum_integral_ml_piece_shifted {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {α a : ℝ} (hα : 0 < α) (hγ_re : ∀ t ∈ s, a ≤ (γ t).re)
    (β z : ℂ) (hz : ‖z‖ < Real.exp (α * a))
    (hK : IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s) :
    Summable (fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) ∧
    (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z) := by
  let q : ℝ := ‖z‖ * Real.exp (-(α * a))
  have hq0 : 0 ≤ q := mul_nonneg (norm_nonneg z) (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hz
  let F : ℕ → ℝ → ℂ := fun n t ↦
    z ^ n * Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)
  have hF_norm : ∀ n t, t ∈ s →
      ‖F n t‖ ≤ q ^ n * ‖Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)‖ := by
    intro n t ht
    have hsplit : F n t =
        Complex.exp (Complex.exp (γ t) + (1 - β) * γ t) *
          (z * Complex.exp (-((α : ℂ) * γ t))) ^ n := by
      dsimp only [F]; rw [mul_pow, ← Complex.exp_natCast_mul]
      have hexp :
          Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
            Complex.exp (Complex.exp (γ t) + (1 - β) * γ t) *
              Complex.exp ((n : ℂ) * -((α : ℂ) * γ t)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hsplit, norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (norm_nonneg _)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * γ t)).re = -(α * (γ t).re) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hγ_re t ht]))
      (norm_nonneg z)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict s) := fun n ↦
    (hK.norm.const_mul (q ^ n)).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [F]; fun_prop))
      (by filter_upwards [ae_restrict_mem hs] with t ht; exact hF_norm n t ht)
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in s, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_right
        (∫ t in s, ‖Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)‖))
    calc ∫ t in s, ‖F n t‖
        ≤ ∫ t in s, q ^ n * ‖Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)‖ := by
          refine setIntegral_mono_on (hF_int n).norm (hK.norm.const_mul (q ^ n)) hs ?_
          intro t ht; exact hF_norm n t ht
      _ = q ^ n * ∫ t in s, ‖Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)‖ :=
          integral_const_mul _ _
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hterm_eq : ∀ n : ℕ,
      z ^ n * ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        ∫ t in s, F n t := fun n ↦ by
    dsimp only [F]; rw [integral_const_mul]
  have hsumm : Summable fun n : ℕ ↦ ∫ t in s, F n t :=
    Summable.of_norm (hF_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_integral_le_integral_norm _))
  refine ⟨by simpa only [hterm_eq] using hsumm, ?_⟩
  simp_rw [hterm_eq]
  rw [htsum]
  refine setIntegral_congr_fun hs fun t ht ↦ ?_
  have hw : ‖z * Complex.exp (-((α : ℂ) * γ t))‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, show (-((α : ℂ) * γ t)).re = -(α * (γ t).re) by simp]
    calc ‖z‖ * Real.exp (-(α * (γ t).re))
        ≤ ‖z‖ * Real.exp (-(α * a)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hγ_re t ht]))
            (norm_nonneg z)
      _ < 1 := hq1
  exact ml_term_tsum_eq α β z (γ t) hw

private lemma mittagLeffler_eq_hankelLogPolarIntegral_of_norm_lt_exp {α a φ : ℝ}
    (hα : 0 < α) (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * a)) :
    Complex.mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hml : Complex.mittagLeffler (α : ℂ) β z =
      (2 * (π : ℂ) * Complex.I)⁻¹ * ∑' n : ℕ,
        z ^ n * Complex.hankelLogPolarIntegral a φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) := by
    rw [Complex.mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv,
      Complex.inv_Gamma_eq_hankelLogPolarIntegral a hφ₁ hφ₂ ((α : ℂ) * n + β)]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_ml_piece_shifted (s := Set.Ioi a) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * Complex.I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelKernel_ray a hφ₁ hφ₂ (1 - β) φ (Or.inl rfl))
  have hneg := tsum_integral_ml_piece_shifted (s := Set.Ioi a) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * Complex.I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (by
      simpa [sub_eq_add_neg, neg_mul] using
        integrableOn_hankelKernel_ray a hφ₁ hφ₂ (1 - β) (-φ) (Or.inr rfl))
  have harc := tsum_integral_ml_piece_shifted (s := Set.Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (a : ℂ) + (θ : ℂ) * Complex.I) (by fun_prop) hα
    (fun _ _ ↦ by simp) β z hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hterm_split : ∀ n : ℕ,
      z ^ n * Complex.hankelLogPolarIntegral a φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      (z ^ n * ∫ u in Set.Ioi a,
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) + (φ : ℂ) * Complex.I))) -
      (z ^ n * ∫ u in Set.Ioi a,
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) - (φ : ℂ) * Complex.I))) +
      Complex.I * (z ^ n * ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) +
          (1 - ((α : ℂ) * n + β)) * ((a : ℂ) + (θ : ℂ) * Complex.I))) := by
    intro n
    rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]
    ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left Complex.I), hpos.1.tsum_sub hneg.1,
    tsum_mul_left, hpos.2, hneg.2, harc.2, Complex.hankelLogPolarIntegral_def,
    intervalIntegral.integral_of_le hle]

/-! ### Angle Selection, Denominator Bounds, and Rectangle Residue Extraction for `α ≥ 2` -/

private lemma norm_exp_add_pos_ge (r R ψ : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    R * |Real.cos (ψ / 2)| ≤ ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) + (R : ℂ)‖ := by
  have hnorm_sq : ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) + (R : ℂ)‖ ^ 2 =
      r ^ 2 + 2 * r * R * Real.cos ψ + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
      Complex.add_im, Complex.mul_im, add_zero]
    have hsc := Real.sin_sq_add_cos_sq ψ
    nlinarith
  have hcos : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (ψ / 2)
    rwa [show 2 * (ψ / 2) = ψ by ring] at h
  have hsq : (R * |Real.cos (ψ / 2)|) ^ 2 ≤
      ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) + (R : ℂ)‖ ^ 2 := by
    rw [hnorm_sq, hcos, mul_pow, sq_abs]
    set c : ℝ := Real.cos (ψ / 2)
    have hc1 : c ^ 2 ≤ 1 := Real.cos_sq_le_one (ψ / 2)
    by_cases h : c ^ 2 ≤ 1 / 2
    · have h1 : 0 ≤ (r + R * (2 * c ^ 2 - 1)) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ R ^ 2 * c ^ 2 * (3 - 4 * c ^ 2) := by
        have : 0 ≤ 3 - 4 * c ^ 2 := by linarith
        positivity
      nlinarith
    · have h1 : 0 ≤ 2 * c ^ 2 - 1 := by linarith
      have h2 : 0 ≤ 1 - c ^ 2 := by linarith
      nlinarith [sq_nonneg r, mul_nonneg hr hR, sq_nonneg R]
  nlinarith [norm_nonneg ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) + (R : ℂ)),
    mul_nonneg hR (abs_nonneg (Real.cos (ψ / 2)))]

private noncomputable def mlAngle (α : ℝ) : ℝ :=
  (π / 2 + min π (π * (2 * (Nat.floor ((α + 2) / 4) : ℝ) + 1) / α)) / 2

private noncomputable def mlDelta (α : ℝ) : ℝ :=
  min (3 / 4 : ℝ) |Real.cos (α * mlAngle α / 2)|

private noncomputable def mlVerticalCut (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then -mlAngle α
  else if k = 2 * Nat.floor ((α + 2) / 4) then mlAngle α
  else 2 * π * ((k : ℝ) - (Nat.floor ((α + 2) / 4) : ℝ)) / α

private lemma mlAngle_spec {α : ℝ} (hα2 : 2 ≤ α) :
    let N : ℕ := Nat.floor ((α + 2) / 4)
    1 ≤ N ∧ (2 * (N : ℝ) - 1) ≤ α / 2 ∧ α / 2 < 2 * (N : ℝ) + 1 ∧
      π / 2 < mlAngle α ∧ mlAngle α < π ∧
      mlAngle α < π * (2 * (N : ℝ) + 1) / α ∧
      0 < |Real.cos (α * mlAngle α / 2)| := by
  intro N
  have hα0 : 0 < α := by linarith
  have hN_ge1 : 1 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ (α + 2) / 4 := Nat.floor_le (by linarith)
  have hN_gt : (α + 2) / 4 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * (N : ℝ) - 1 ≤ α / 2 := by linarith
  have hhi : α / 2 < 2 * (N : ℝ) + 1 := by linarith
  have hπ_lt : π / 2 < π * (2 * (N : ℝ) + 1) / α := by
    rw [div_lt_div_iff₀ two_pos hα0]
    nlinarith [Real.pi_pos]
  have hmin_gt : π / 2 < min π (π * (2 * (N : ℝ) + 1) / α) :=
    lt_min (by linarith [Real.pi_pos]) hπ_lt
  have hφ₁ : π / 2 < mlAngle α := by unfold mlAngle; linarith
  have hφ₂ : mlAngle α < π := by
    unfold mlAngle; linarith [min_le_left π (π * (2 * (N : ℝ) + 1) / α)]
  have hφ₃ : mlAngle α < π * (2 * (N : ℝ) + 1) / α := by
    unfold mlAngle; linarith [min_le_right π (π * (2 * (N : ℝ) + 1) / α)]
  have hcos_pos : 0 < |Real.cos (α * mlAngle α / 2)| := by
    rw [abs_pos]
    have hshift :
        |Real.cos (α * mlAngle α / 2)| = Real.cos (α * mlAngle α / 2 - (N : ℝ) * π) := by
      have hper : Real.cos (α * mlAngle α / 2) =
          (-1 : ℝ) ^ N * Real.cos (α * mlAngle α / 2 - (N : ℝ) * π) := by
        have h := Real.cos_add_nat_mul_pi (α * mlAngle α / 2 - (N : ℝ) * π) N
        have heq : α * mlAngle α / 2 - (N : ℝ) * π + (N : ℝ) * π = α * mlAngle α / 2 := by ring
        rw [heq] at h
        exact h
      rw [hper, abs_mul, show |(-1 : ℝ) ^ N| = 1 by simp, one_mul]
      have harg_lo : -(π / 2) < α * mlAngle α / 2 - (N : ℝ) * π := by
        have h1 : α * (π / 2) < α * mlAngle α := mul_lt_mul_of_pos_left hφ₁ hα0
        nlinarith [Real.pi_pos]
      have harg_hi : α * mlAngle α / 2 - (N : ℝ) * π < π / 2 := by
        have h1 : α * mlAngle α < π * (2 * (N : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_left hφ₃ hα0
          rwa [mul_div_cancel₀ _ hα0.ne'] at this
        linarith [Real.pi_pos]
      exact abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩)
    intro hzero
    have hpos : 0 < Real.cos (α * mlAngle α / 2 - (N : ℝ) * π) := by
      have h1 : α * (π / 2) < α * mlAngle α := mul_lt_mul_of_pos_left hφ₁ hα0
      have h2 : α * mlAngle α < π * (2 * (N : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hφ₃ hα0
        rwa [mul_div_cancel₀ _ hα0.ne'] at this
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hzero, abs_zero] at hshift
    linarith
  exact ⟨hN_ge1, hlo, hhi, hφ₁, hφ₂, hφ₃, hcos_pos⟩

private lemma mlDelta_pos {α : ℝ} (hα2 : 2 ≤ α) : 0 < mlDelta α :=
  lt_min (by norm_num) (mlAngle_spec hα2).2.2.2.2.2.2

private lemma hankelLogPolarIntegral_sub_zero {b φ : ℝ} (hb : 0 < b) (G : ℂ → ℂ)
    (hpos : IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi 0))
    (hneg : IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) - (φ : ℂ) * Complex.I)) (Set.Ioi 0)) :
    Complex.hankelLogPolarIntegral b φ G - Complex.hankelLogPolarIntegral 0 φ G =
      (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) -
        (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + (φ : ℂ) * Complex.I)) +
        Complex.I * (∫ θ : ℝ in -φ..φ, G ((b : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ : ℝ in -φ..φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b :=
    (Set.Ioc_union_Ioi_eq_Ioi hb.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsp1 : ∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I) =
      (∫ u in (0 : ℝ)..b, G ((u : ℂ) + (φ : ℂ) * Complex.I)) +
        ∫ u in Set.Ioi b, G ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le hb.le,
      ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hpos.mono_set Ioc_subset_Ioi_self) (hpos.mono_set (Ioi_subset_Ioi hb.le)),
      ← hunion]
  have hsp2 : ∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I) =
      (∫ u in (0 : ℝ)..b, G ((u : ℂ) - (φ : ℂ) * Complex.I)) +
        ∫ u in Set.Ioi b, G ((u : ℂ) - (φ : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le hb.le,
      ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hneg.mono_set Ioc_subset_Ioi_self) (hneg.mono_set (Ioi_subset_Ioi hb.le)),
      ← hunion]
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def, hsp1, hsp2]
  have hneg_eq : (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) =
      ∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) - (φ : ℂ) * Complex.I) := by
    congr 1; ext u; push_cast; ring_nf
  rw [hneg_eq]
  simp only [Complex.ofReal_zero]
  ring

private lemma rect_boundary_split_vertical {a b : ℝ} {m : ℕ} (c : ℕ → ℝ) (G : ℂ → ℂ)
    (hb : ∀ k < m, IntervalIntegrable (fun y : ℝ ↦ G ((b : ℂ) + (y : ℂ) * Complex.I))
      volume (c k) (c (k + 1)))
    (ha : ∀ k < m, IntervalIntegrable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I))
      volume (c k) (c (k + 1))) :
    (∫ x : ℝ in a..b, G ((x : ℂ) + (c 0 : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, G ((x : ℂ) + (c m : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c 0..c m, G ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c 0..c m, G ((a : ℂ) + (y : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range m,
        ((∫ x : ℝ in a..b, G ((x : ℂ) + (c k : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, G ((x : ℂ) + (c (k + 1) : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in c k..c (k + 1), G ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in c k..c (k + 1), G ((a : ℂ) + (y : ℂ) * Complex.I))) := by
  have hhoriz :
      ∑ k ∈ Finset.range m,
        ((∫ x : ℝ in a..b, G ((x : ℂ) + (c k : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, G ((x : ℂ) + (c (k + 1) : ℂ) * Complex.I))) =
        (∫ x : ℝ in a..b, G ((x : ℂ) + (c 0 : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, G ((x : ℂ) + (c m : ℂ) * Complex.I)) :=
    Finset.sum_range_sub' (fun k ↦ ∫ x : ℝ in a..b, G ((x : ℂ) + (c k : ℂ) * Complex.I)) m
  have hvb :
      ∑ k ∈ Finset.range m, ∫ y : ℝ in c k..c (k + 1), G ((b : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y : ℝ in c 0..c m, G ((b : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.sum_integral_adjacent_intervals hb
  have hva :
      ∑ k ∈ Finset.range m, ∫ y : ℝ in c k..c (k + 1), G ((a : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y : ℝ in c 0..c m, G ((a : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.sum_integral_adjacent_intervals ha
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hhoriz, hvb, hva]

private lemma rect_boundary_div_exp_add_pole {α x a b c d y₀ : ℝ}
    (hα : 0 < α)
    (ha : a < Real.log x) (hb : Real.log x < b) (hc : c < y₀) (hd : y₀ < d)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hzero : Complex.exp ((α : ℂ) * ((Real.log x : ℂ) + (y₀ : ℂ) * Complex.I)) +
      ((x ^ α : ℝ) : ℂ) = 0)
    (huniq : ∀ w ∈ (Icc a b) ×ℂ (Icc c d),
      w ≠ (Real.log x : ℂ) + (y₀ : ℂ) * Complex.I →
      Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ) ≠ 0) :
    let D : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ)
    let w₀ : ℂ := (Real.log x : ℂ) + (y₀ : ℂ) * Complex.I
    (∫ u : ℝ in a..b, g ((u : ℂ) + (c : ℂ) * Complex.I) / D ((u : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ u : ℝ in a..b, g ((u : ℂ) + (d : ℂ) * Complex.I) / D ((u : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c..d,
        g ((b : ℂ) + (y : ℂ) * Complex.I) / D ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c..d,
        g ((a : ℂ) + (y : ℂ) * Complex.I) / D ((a : ℂ) + (y : ℂ) * Complex.I)) =
      (2 * (π : ℂ) * Complex.I) *
        (g w₀ / ((α : ℂ) * Complex.exp ((α : ℂ) * w₀))) := by
  intro D w₀
  have hw₀_re : w₀.re = Real.log x := by simp [w₀]
  have hw₀_im : w₀.im = y₀ := by simp [w₀]
  have hD_diff : Differentiable ℂ D := by
    dsimp only [D]; fun_prop
  have hD_deriv : HasDerivAt D ((α : ℂ) * Complex.exp ((α : ℂ) * w₀)) w₀ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w) (α : ℂ) w₀ := by
      simpa using (hasDerivAt_id w₀).const_mul (α : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w))
        (Complex.exp ((α : ℂ) * w₀) * (α : ℂ)) w₀ := h1.cexp
    simpa [D, mul_comm] using h2.add_const ((x ^ α : ℝ) : ℂ)
  let Q : ℂ → ℂ := dslope D w₀
  have hDw₀ : D w₀ = 0 := hzero
  have hQ_diff : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hD_diff.differentiableOn
  have hQ_w₀ : Q w₀ = (α : ℂ) * Complex.exp ((α : ℂ) * w₀) := by
    dsimp only [Q]; rw [dslope_same]; exact hD_deriv.deriv
  have hQ_ne : ∀ w ∈ (Icc a b) ×ℂ (Icc c d), Q w ≠ 0 := by
    intro w hw
    by_cases hww : w = w₀
    · rw [hww, hQ_w₀]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') (Complex.exp_ne_zero _)
    · dsimp only [Q]
      rw [dslope_of_ne _ hww, slope_def_field, hDw₀, sub_zero]
      exact div_ne_zero (huniq w hw hww) (sub_ne_zero.mpr hww)
  let F : ℂ → ℂ := fun w ↦ g w / Q w
  have hF_diff : ∀ w ∈ (Icc a b) ×ℂ (Icc c d), DifferentiableAt ℂ F w := fun w hw ↦
    (hg w).div (hQ_diff w) (hQ_ne w hw)
  have hrewrite : ∀ w : ℂ, w ≠ w₀ → (w - w₀)⁻¹ * F w = g w / D w := by
    intro w hne
    dsimp only [F, Q]
    rw [dslope_of_ne _ hne, slope_def_field, hDw₀, sub_zero]
    have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]
  have hbot : ∀ u : ℝ, g ((u : ℂ) + (c : ℂ) * Complex.I) / D ((u : ℂ) + (c : ℂ) * Complex.I) =
      (((u : ℂ) + (c : ℂ) * Complex.I) - w₀)⁻¹ • F ((u : ℂ) + (c : ℂ) * Complex.I) := by
    intro u
    have hne : (u : ℂ) + (c : ℂ) * Complex.I ≠ w₀ := fun h ↦
      hc.ne (by simpa [hw₀_im] using congrArg Complex.im h)
    exact (hrewrite _ hne).symm
  have htop : ∀ u : ℝ, g ((u : ℂ) + (d : ℂ) * Complex.I) / D ((u : ℂ) + (d : ℂ) * Complex.I) =
      (((u : ℂ) + (d : ℂ) * Complex.I) - w₀)⁻¹ • F ((u : ℂ) + (d : ℂ) * Complex.I) := by
    intro u
    have hne : (u : ℂ) + (d : ℂ) * Complex.I ≠ w₀ := fun h ↦
      hd.ne' (by simpa [hw₀_im] using congrArg Complex.im h)
    exact (hrewrite _ hne).symm
  have hright : ∀ y : ℝ, g ((b : ℂ) + (y : ℂ) * Complex.I) / D ((b : ℂ) + (y : ℂ) * Complex.I) =
      (((b : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ • F ((b : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    have hne : (b : ℂ) + (y : ℂ) * Complex.I ≠ w₀ := fun h ↦
      hb.ne' (by simpa [hw₀_re] using congrArg Complex.re h)
    exact (hrewrite _ hne).symm
  have hleft : ∀ y : ℝ, g ((a : ℂ) + (y : ℂ) * Complex.I) / D ((a : ℂ) + (y : ℂ) * Complex.I) =
      (((a : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ • F ((a : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ w₀ := fun h ↦
      ha.ne (by simpa [hw₀_re] using congrArg Complex.re h)
    exact (hrewrite _ hne).symm
  simp_rw [hbot, htop, hright, hleft]
  have hrect := Complex.integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F)
    (ha := by rwa [hw₀_re]) (hb := by rwa [hw₀_re])
    (hc := by rwa [hw₀_im]) (hd := by rwa [hw₀_im]) hF_diff
  simpa only [smul_eq_mul, F, hQ_w₀] using hrect

private lemma ml_denom_ray_lower_bound {α x : ℝ} (hx0 : 0 < x)
    (u s : ℝ) (hs : s = mlAngle α ∨ s = -mlAngle α) :
    mlDelta α * x ^ α ≤
      ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I)) + ((x ^ α : ℝ) : ℂ)‖ := by
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hrew : Complex.exp ((α : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I)) =
      ((Real.exp (α * u) : ℝ) : ℂ) * Complex.exp (((α * s : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrew]
  have hbd := norm_exp_add_pos_ge (Real.exp (α * u)) (x ^ α) (α * s)
    (Real.exp_pos _).le hxα_pos.le
  have hcos_eq : |Real.cos (α * s / 2)| = |Real.cos (α * mlAngle α / 2)| := by
    rcases hs with rfl | rfl
    · rfl
    · rw [show α * -mlAngle α / 2 = -(α * mlAngle α / 2) by ring, Real.cos_neg]
  calc mlDelta α * x ^ α
      ≤ |Real.cos (α * mlAngle α / 2)| * x ^ α :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hxα_pos.le
    _ = x ^ α * |Real.cos (α * s / 2)| := by rw [hcos_eq, mul_comm]
    _ ≤ _ := hbd

private lemma ml_denom_zero_lower_bound {α x : ℝ} (hα2 : 2 ≤ α) (hx2 : 2 ≤ x) (y : ℝ) :
    mlDelta α * x ^ α ≤
      ‖Complex.exp ((α : ℂ) * (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) + ((x ^ α : ℝ) : ℂ)‖ := by
  have hα0 : 0 < α := by linarith
  have hx0 : 0 < x := by linarith
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have h4 : (4 : ℝ) ≤ x ^ α := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2
      _ ≤ x ^ α := Real.rpow_le_rpow (by norm_num) hx2 hα0.le
  have hexp1 : ‖Complex.exp ((α : ℂ) * (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hrev := norm_sub_norm_le ((x ^ α : ℝ) : ℂ)
    (-Complex.exp ((α : ℂ) * (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
  rw [sub_neg_eq_add, norm_neg, hexp1, Complex.norm_real,
    Real.norm_of_nonneg hxα_pos.le] at hrev
  rw [add_comm (Complex.exp _) ((x ^ α : ℝ) : ℂ)]
  have hδ34 : mlDelta α ≤ 3 / 4 := min_le_left _ _
  nlinarith

private lemma ml_denom_b_ne_zero {α x : ℝ} (hα0 : 0 < α) (hx0 : 0 < x) (y : ℝ) :
    Complex.exp ((α : ℂ) * (((Real.log x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
      ((x ^ α : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have h1 :
      ‖Complex.exp ((α : ℂ) * (((Real.log x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ =
        Real.exp (α * (Real.log x + 1)) := by
    rw [Complex.norm_exp]; simp
  have h2 : Real.exp (α * (Real.log x + 1)) = x ^ α := by
    have h3 : Complex.exp ((α : ℂ) * (((Real.log x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        -((x ^ α : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left h0
    have h4 := congrArg (fun z : ℂ ↦ ‖z‖) h3
    rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg hxα_pos.le] at h4
    exact h4
  have h3 : x ^ α < Real.exp (α * (Real.log x + 1)) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x) α]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  linarith

private lemma ml_verticalCut_lt_pole {α : ℝ} (hα2 : 2 ≤ α) {k : ℕ}
    (hk : k < 2 * Nat.floor ((α + 2) / 4)) :
    let N : ℕ := Nat.floor ((α + 2) / 4)
    let y₀ : ℝ := π * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) - 1) / α
    mlVerticalCut α k < y₀ ∧ y₀ < mlVerticalCut α (k + 1) := by
  intro N y₀
  have hα0 : 0 < α := by linarith
  obtain ⟨hN1, hlo, _, hφ₁, _, _, _⟩ := mlAngle_spec hα2
  have h2N0 : 2 * Nat.floor ((α + 2) / 4) ≠ 0 := by omega
  constructor
  · dsimp only [mlVerticalCut, y₀]
    split_ifs with h0 h2
    · have : -mlAngle α < -(π / 2) := by linarith
      have h1 : -(π / 2) ≤ π * (2 * ((0 : ℤ) + 1 - (N : ℤ) : ℝ) - 1) / α := by
        rw [le_div_iff₀ hα0]
        push_cast; nlinarith [Real.pi_pos]
      subst h0; push_cast at h1 ⊢; linarith
    · omega
    · rw [div_lt_div_iff_of_pos_right hα0]
      push_cast; nlinarith [Real.pi_pos]
  · by_cases h2 : k + 1 = 2 * Nat.floor ((α + 2) / 4)
    · simp only [mlVerticalCut, h2, h2N0, ↓reduceIte, y₀]
      have h1 : π * (2 * ((k : ℝ) + 1 - (N : ℝ)) - 1) / α ≤ π / 2 := by
        rw [div_le_iff₀ hα0]
        have hkN : (k : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast h2
        dsimp only [N] at hkN ⊢
        nlinarith [Real.pi_pos]
      have h1' : π * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) - 1) / α =
          π * (2 * ((k : ℝ) + 1 - (N : ℝ)) - 1) / α := by push_cast; ring
      linarith
    · simp only [mlVerticalCut, Nat.succ_ne_zero k, h2, ↓reduceIte, y₀]
      rw [div_lt_div_iff_of_pos_right hα0]
      change π * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) - 1) <
        2 * π * (((k + 1 : ℕ) : ℝ) - (N : ℝ))
      push_cast; nlinarith [Real.pi_pos]

private lemma ml_pole_eq_zero {α x : ℝ} (hα0 : 0 < α) (hx0 : 0 < x) (n : ℤ) :
    Complex.exp ((α : ℂ) * ((Real.log x : ℂ) +
      ((π * (2 * (n : ℝ) - 1) / α : ℝ) : ℂ) * Complex.I)) + ((x ^ α : ℝ) : ℂ) = 0 := by
  have harg : (α : ℂ) * ((Real.log x : ℂ) +
      ((π * (2 * (n : ℝ) - 1) / α : ℝ) : ℂ) * Complex.I) =
      ((α * Real.log x : ℝ) : ℂ) +
        (((n - 1 : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) + (π : ℂ) * Complex.I) := by
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    push_cast; field_simp [hαc]; ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_pi_mul_I, ← Complex.ofReal_exp, mul_comm α (Real.log x),
    ← Real.rpow_def_of_pos hx0]
  ring

private lemma ml_pole_unique_in_subrect {α x : ℝ} (hα2 : 2 ≤ α) (hx0 : 0 < x)
    {k : ℕ} (hk : k < 2 * Nat.floor ((α + 2) / 4)) :
    let N : ℕ := Nat.floor ((α + 2) / 4)
    let y₀ : ℝ := π * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) - 1) / α
    ∀ w ∈ (Icc (0 : ℝ) (Real.log x + 1)) ×ℂ (Icc (mlVerticalCut α k) (mlVerticalCut α (k + 1))),
      w ≠ (Real.log x : ℂ) + (y₀ : ℂ) * Complex.I →
      Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ) ≠ 0 := by
  intro N y₀ w hw hne h0
  have hα0 : 0 < α := by linarith
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  obtain ⟨hN1, _, _, _, _, hφ₃, _⟩ := mlAngle_spec hα2
  have h2N0 : 2 * Nat.floor ((α + 2) / 4) ≠ 0 := by omega
  apply hne
  have hneg : Complex.exp ((α : ℂ) * w) = -((x ^ α : ℝ) : ℂ) :=
    eq_neg_of_add_eq_zero_left h0
  have hre : w.re = Real.log x := by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hneg
    rw [Complex.norm_exp, norm_neg, Complex.norm_real, Real.norm_of_nonneg hxα_pos.le,
      Real.rpow_def_of_pos hx0, show ((α : ℂ) * w).re = α * w.re by simp,
      mul_comm (Real.log x) α] at hnorm
    exact mul_left_cancel₀ hα0.ne' (Real.exp_injective hnorm)
  have him : w.im = y₀ := by
    have hexp_re : Complex.exp ((α : ℂ) * w) =
        ((x ^ α : ℝ) : ℂ) * Complex.exp (((α * w.im : ℝ) : ℂ) * Complex.I) := by
      have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      conv_lhs => rw [hw_eq, hre]
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm α (Real.log x), ← Real.rpow_def_of_pos hx0]
      congr 2; push_cast; ring
    rw [hexp_re] at hneg
    have hexp_im : Complex.exp (((α * w.im : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((π : ℂ) * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
      have hxc : ((x ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxα_pos.ne'
      exact mul_left_cancel₀ hxc (by simpa using hneg)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_im
    have hm_im : α * w.im = (2 * (m : ℝ) + 1) * π := by
      have hm_c : (((α * w.im : ℝ) : ℂ)) * Complex.I =
          ((((2 * (m : ℝ) + 1) * π : ℝ) : ℂ)) * Complex.I := by
        rw [hm]
        push_cast
        ring
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hm_c)
    have hlo_m : (k : ℤ) - (N : ℤ) ≤ m := by
      have hck_le : mlVerticalCut α k ≤ w.im := hw.2.1
      dsimp only [mlVerticalCut] at hck_le
      split_ifs at hck_le with h0 h2
      · have h1 : -(π * (2 * (N : ℝ) + 1) / α) < w.im := by linarith
        have h2' : -(π * (2 * (N : ℝ) + 1)) < α * w.im := by
          have := mul_lt_mul_of_pos_left h1 hα0
          rwa [mul_neg, mul_div_cancel₀ _ hα0.ne'] at this
        have h3 : -(2 * (N : ℝ) + 1) < 2 * (m : ℝ) + 1 := by nlinarith [Real.pi_pos]
        have h4 : (-(N : ℤ) - 1 : ℤ) < m := by
          have : (-(N : ℤ) - 1 : ℝ) < (m : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · omega
      · have h1 : 2 * π * ((k : ℝ) - (N : ℝ)) ≤ α * w.im := by
          have := mul_le_mul_of_nonneg_left hck_le hα0.le
          rwa [mul_div_cancel₀ _ hα0.ne'] at this
        have h2' : 2 * ((k : ℝ) - (N : ℝ)) ≤ 2 * (m : ℝ) + 1 := by nlinarith [Real.pi_pos]
        have h3 : (2 * ((k : ℤ) - (N : ℤ)) : ℤ) ≤ 2 * m + 1 := by exact_mod_cast h2'
        omega
    have hhi_m : m ≤ (k : ℤ) - (N : ℤ) := by
      have hle_ck : w.im ≤ mlVerticalCut α (k + 1) := hw.2.2
      by_cases h2 : k + 1 = 2 * Nat.floor ((α + 2) / 4)
      · simp only [mlVerticalCut, h2, h2N0, ↓reduceIte] at hle_ck
        have h1 : w.im < π * (2 * (N : ℝ) + 1) / α := by
          dsimp only [N]; linarith
        have h2' : α * w.im < π * (2 * (N : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_left h1 hα0
          rwa [mul_div_cancel₀ _ hα0.ne'] at this
        have h3 : 2 * (m : ℝ) + 1 < 2 * (N : ℝ) + 1 := by nlinarith [Real.pi_pos]
        have h4 : m < (N : ℤ) := by exact_mod_cast (show (m : ℝ) < (N : ℝ) by linarith)
        have hkN : k + 1 = 2 * N := h2
        omega
      · simp only [mlVerticalCut, Nat.succ_ne_zero k, h2, ↓reduceIte] at hle_ck
        change w.im ≤ 2 * π * (((k + 1 : ℕ) : ℝ) - (N : ℝ)) / α at hle_ck
        have h1 : α * w.im ≤ 2 * π * (((k + 1 : ℕ) : ℝ) - (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hle_ck hα0.le
          rwa [mul_div_cancel₀ _ hα0.ne'] at this
        have h2' : 2 * (m : ℝ) + 1 ≤ 2 * (((k + 1 : ℕ) : ℝ) - (N : ℝ)) := by
          nlinarith [Real.pi_pos]
        have h3 : (2 * m + 1 : ℤ) ≤ 2 * (((k + 1 : ℕ) : ℤ) - (N : ℤ)) := by
          exact_mod_cast h2'
        omega
    have hm_eq : m = (k : ℤ) - (N : ℤ) := le_antisymm hhi_m hlo_m
    have h2m : (2 * (m : ℝ) + 1) * π =
        π * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) - 1) := by
      rw [hm_eq]; push_cast; ring
    dsimp only [y₀]
    rw [← h2m, ← hm_im, mul_div_cancel_left₀ _ hα0.ne']
  exact Complex.ext (by simpa using hre) (by simpa using him)

private lemma ml_subrect_residue {α x : ℝ} (hα2 : 2 ≤ α) (β : ℝ) (hx2 : 2 ≤ x)
    {k : ℕ} (hk : k < 2 * Nat.floor ((α + 2) / 4)) :
    let N : ℕ := Nat.floor ((α + 2) / 4)
    let b : ℝ := Real.log x + 1
    let c : ℕ → ℝ := mlVerticalCut α
    let G : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - (β : ℂ)) * w) /
        (Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ))
    (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + (c k : ℂ) * Complex.I)) -
      (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + (c (k + 1) : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c k..c (k + 1), G ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in c k..c (k + 1), G (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
    (2 * (π : ℂ) * Complex.I) * ((1 / (α : ℂ)) *
      Complex.exp (Complex.exp ((Real.log x : ℂ) +
          Complex.I * (π : ℂ) * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℂ) - 1) / (α : ℂ)) +
        (1 - (β : ℂ)) * ((Real.log x : ℂ) +
          Complex.I * (π : ℂ) * (2 * (((k : ℤ) + 1 - (N : ℤ) : ℤ) : ℂ) - 1) / (α : ℂ)))) := by
  intro N b c G
  have hα0 : 0 < α := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hb_lt : Real.log x < b := by dsimp only [b]; linarith
  let n : ℤ := (k : ℤ) + 1 - (N : ℤ)
  let y₀ : ℝ := π * (2 * (n : ℝ) - 1) / α
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - (β : ℂ)) * w)
  obtain ⟨hck_lt, hy₀_lt⟩ := ml_verticalCut_lt_pole hα2 hk
  have hzero := ml_pole_eq_zero hα0 hx0 n
  have huniq := ml_pole_unique_in_subrect hα2 hx0 hk
  have hrect := rect_boundary_div_exp_add_pole hα0 hlogx hb_lt hck_lt hy₀_lt g
    (by fun_prop) hzero huniq
  rw [hrect]
  congr 1
  set w₀ : ℂ := (Real.log x : ℂ) + (y₀ : ℂ) * Complex.I
  have hw₀_eq : w₀ = (Real.log x : ℂ) +
      Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ) := by
    dsimp only [w₀, y₀]; push_cast; ring
  have hg_div : g w₀ / ((α : ℂ) * Complex.exp ((α : ℂ) * w₀)) =
      (1 / (α : ℂ)) * Complex.exp (Complex.exp w₀ + (1 - (β : ℂ)) * w₀) := by
    dsimp only [g]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have hexp_ne : Complex.exp ((α : ℂ) * w₀) ≠ 0 := Complex.exp_ne_zero _
    have hfac : Complex.exp (Complex.exp w₀ + (1 + (α : ℂ) - (β : ℂ)) * w₀) =
        Complex.exp (Complex.exp w₀ + (1 - (β : ℂ)) * w₀) *
          Complex.exp ((α : ℂ) * w₀) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hfac]; field_simp [hαc, hexp_ne]
  rw [hg_div, hw₀_eq]

private lemma ml_hankel_integrable_and_bound {α x : ℝ} (hα2 : 2 ≤ α) (β : ℝ) (hx2 : 2 ≤ x) :
    let φ : ℝ := mlAngle α
    let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - (β : ℂ)) * w)
    let G : ℂ → ℂ := fun w ↦ g w / (Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ))
    let M : ℝ :=
      (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖) +
      (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖) +
      (∫ θ in Set.Ioc (-φ) φ, ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖)
    IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi 0) ∧
    IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) - (φ : ℂ) * Complex.I)) (Set.Ioi 0) ∧
    ‖Complex.hankelLogPolarIntegral 0 φ G‖ ≤ (mlDelta α * x ^ α)⁻¹ * M := by
  intro φ g G M
  have hx0 : 0 < x := by linarith
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  obtain ⟨_, _, _, hφ₁, hφ₂, _, _⟩ := mlAngle_spec hα2
  have hδ : 0 < mlDelta α := mlDelta_pos hα2
  have hKpos : IntegrableOn (fun u : ℝ ↦ g ((u : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_hankelKernel_ray 0 hφ₁ hφ₂ (1 + (α : ℂ) - (β : ℂ)) φ (Or.inl rfl)
  have hKneg : IntegrableOn (fun u : ℝ ↦ g ((u : ℂ) - (φ : ℂ) * Complex.I)) (Set.Ioi (0 : ℝ)) := by
    simpa [g, sub_eq_add_neg, neg_mul] using
      integrableOn_hankelKernel_ray 0 hφ₁ hφ₂ (1 + (α : ℂ) - (β : ℂ)) (-φ) (Or.inr rfl)
  have hKarc :
      IntegrableOn (fun θ : ℝ ↦ g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) (Set.Ioc (-φ) φ) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hGpos_int :
      IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) + (φ : ℂ) * Complex.I)) (Set.Ioi 0) := by
    refine (hKpos.norm.const_mul (mlDelta α * x ^ α)⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ h0 ↦ ?_) measurableSet_Ioi
      have := ml_denom_ray_lower_bound (α := α) hx0 u φ (Or.inl rfl)
      rw [h0, norm_zero] at this
      linarith [mul_pos hδ hxα_pos]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp only [G]
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (mul_pos hδ hxα_pos) (ml_denom_ray_lower_bound (α := α) hx0 u φ (Or.inl rfl)))
        (norm_nonneg _)
  have hGneg_int :
      IntegrableOn (fun u : ℝ ↦ G ((u : ℂ) - (φ : ℂ) * Complex.I)) (Set.Ioi 0) := by
    refine (hKneg.norm.const_mul (mlDelta α * x ^ α)⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ h0 ↦ ?_) measurableSet_Ioi
      have := ml_denom_ray_lower_bound (α := α) hx0 u (-φ) (Or.inr rfl)
      have heq : (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I = (u : ℂ) - (φ : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, h0, norm_zero] at this
      linarith [mul_pos hδ hxα_pos]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp only [G]
      rw [norm_div, div_eq_inv_mul]
      have hbd := ml_denom_ray_lower_bound (α := α) hx0 u (-φ) (Or.inr rfl)
      have heq : (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I = (u : ℂ) - (φ : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq] at hbd
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hδ hxα_pos) hbd) (norm_nonneg _)
  refine ⟨hGpos_int, hGneg_int, ?_⟩
  have hle_φ : -φ ≤ φ := by linarith [Real.pi_pos]
  have hI1 : ‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
      (mlDelta α * x ^ α)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖ := by
    calc ‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖G ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ),
            (mlDelta α * x ^ α)⁻¹ * ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖ := by
          refine setIntegral_mono_on hGpos_int.norm (hKpos.norm.const_mul _) measurableSet_Ioi ?_
          intro u _
          dsimp only [G]; rw [norm_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (mul_pos hδ hxα_pos)
              (ml_denom_ray_lower_bound (α := α) hx0 u φ (Or.inl rfl))) (norm_nonneg _)
      _ = (mlDelta α * x ^ α)⁻¹ *
            ∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
          integral_const_mul _ _
  have hI2 : ‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I)‖ ≤
      (mlDelta α * x ^ α)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖ := by
    calc ‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖G ((u : ℂ) - (φ : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ),
            (mlDelta α * x ^ α)⁻¹ * ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖ := by
          refine setIntegral_mono_on hGneg_int.norm (hKneg.norm.const_mul _) measurableSet_Ioi ?_
          intro u _
          dsimp only [G]; rw [norm_div, div_eq_inv_mul]
          have hbd := ml_denom_ray_lower_bound (α := α) hx0 u (-φ) (Or.inr rfl)
          have heq : (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I = (u : ℂ) - (φ : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq] at hbd
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hδ hxα_pos) hbd) (norm_nonneg _)
      _ = (mlDelta α * x ^ α)⁻¹ *
            ∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖ :=
          integral_const_mul _ _
  have hGarc_int : IntegrableOn (fun θ : ℝ ↦ G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I))
      (Set.Ioc (-φ) φ) := by
    refine (Continuous.continuousOn (Continuous.div (by fun_prop)
      (by fun_prop) fun y h0 ↦ ?_)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have := ml_denom_zero_lower_bound hα2 hx2 y
    rw [h0, norm_zero] at this
    linarith [mul_pos hδ hxα_pos]
  have hI3 : ‖Complex.I * ∫ θ in -φ..φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
      (mlDelta α * x ^ α)⁻¹ *
        ∫ θ in Set.Ioc (-φ) φ, ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle_φ]
    calc ‖∫ θ in Set.Ioc (-φ) φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖
        ≤ ∫ θ in Set.Ioc (-φ) φ, ‖G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ in Set.Ioc (-φ) φ,
            (mlDelta α * x ^ α)⁻¹ * ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ := by
          refine setIntegral_mono_on hGarc_int.norm (hKarc.norm.const_mul _) measurableSet_Ioc ?_
          intro θ _
          dsimp only [G]; rw [norm_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (mul_pos hδ hxα_pos) (ml_denom_zero_lower_bound hα2 hx2 θ))
            (norm_nonneg _)
      _ = (mlDelta α * x ^ α)⁻¹ *
            ∫ θ in Set.Ioc (-φ) φ, ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ :=
          integral_const_mul _ _
  rw [Complex.hankelLogPolarIntegral_def]
  calc ‖(∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I)) +
          Complex.I * ∫ θ in -φ..φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖
      ≤ ‖(∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I))‖ +
          ‖Complex.I * ∫ θ in -φ..φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ (‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) + (φ : ℂ) * Complex.I)‖ +
          ‖∫ u in Set.Ioi (0 : ℝ), G ((u : ℂ) - (φ : ℂ) * Complex.I)‖) +
          ‖Complex.I * ∫ θ in -φ..φ, G (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (((mlDelta α * x ^ α)⁻¹ * (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖)) +
          ((mlDelta α * x ^ α)⁻¹ *
            (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖))) +
          ((mlDelta α * x ^ α)⁻¹ *
            (∫ θ in Set.Ioc (-φ) φ, ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖)) :=
        add_le_add (add_le_add hI1 hI2) hI3
    _ = (mlDelta α * x ^ α)⁻¹ * M := by dsimp only [M]; ring

private lemma sum_range_two_mul_eq_sum_Icc (N : ℕ) (f : ℤ → ℂ) :
    (∑ k ∈ Finset.range (2 * N), f ((k : ℤ) + 1 - (N : ℤ))) =
      ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), f n := by
  refine Finset.sum_nbij' (fun k ↦ (k : ℤ) + 1 - (N : ℤ)) (fun n ↦ (n - 1 + (N : ℤ)).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro k _; rfl

private lemma exists_bound_mittagLeffler_neg_rpow_sub_residues {α : ℝ} (hα2 : 2 ≤ α) (β : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) (-(x ^ α : ℝ)) -
        (1 / (α : ℂ)) *
          ∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ))
              (Nat.floor ((α + 2) / 4) : ℤ),
            Complex.exp (Complex.exp ((Real.log x : ℂ) +
                Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)) +
              (1 - (β : ℂ)) * ((Real.log x : ℂ) +
                Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)))‖ ≤
        C * x ^ (-α) := by
  have hα0 : 0 < α := by linarith
  let N : ℕ := Nat.floor ((α + 2) / 4)
  let φ : ℝ := mlAngle α
  obtain ⟨hN1, _, _, hφ₁, hφ₂, _, _⟩ := mlAngle_spec hα2
  have hδ : 0 < mlDelta α := mlDelta_pos hα2
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - (β : ℂ)) * w)
  let M : ℝ :=
    (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) + (φ : ℂ) * Complex.I)‖) +
    (∫ u in Set.Ioi (0 : ℝ), ‖g ((u : ℂ) - (φ : ℂ) * Complex.I)‖) +
    (∫ θ in Set.Ioc (-φ) φ, ‖g (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)‖)
  have hM0 : 0 ≤ M :=
    add_nonneg
      (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨(2 * π * mlDelta α)⁻¹ * (M + 1), by positivity, fun x hx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  let b : ℝ := Real.log x + 1
  have hb0 : 0 < b := by linarith
  let G : ℂ → ℂ := fun w ↦ g w / (Complex.exp ((α : ℂ) * w) + ((x ^ α : ℝ) : ℂ))
  have hnorm_lt : ‖(-((x ^ α : ℝ) : ℂ))‖ < Real.exp (α * b) := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hxα_pos.le,
      Real.rpow_def_of_pos hx0, mul_comm (Real.log x) α]
    exact Real.exp_lt_exp.mpr (by dsimp only [b]; nlinarith)
  have hML : Complex.mittagLeffler (α : ℂ) (β : ℂ) (-(x ^ α : ℝ)) =
      (2 * (π : ℂ) * Complex.I)⁻¹ * Complex.hankelLogPolarIntegral b φ G := by
    have h := mittagLeffler_eq_hankelLogPolarIntegral_of_norm_lt_exp hα0 hφ₁ hφ₂ (β : ℂ)
      (-((x ^ α : ℝ) : ℂ)) hnorm_lt
    simpa only [sub_neg_eq_add, G, g] using h
  obtain ⟨hGpos_int, hGneg_int, hH_bd⟩ := ml_hankel_integrable_and_bound hα2 β hx2
  have hc0 : mlVerticalCut α 0 = -mlAngle α := by simp [mlVerticalCut]
  have hc2N : mlVerticalCut α (2 * N) = mlAngle α := by
    have h2N : 2 * N ≠ 0 := by omega
    simp [mlVerticalCut, N, h2N]
  have hdiff_rect := hankelLogPolarIntegral_sub_zero hb0 G hGpos_int hGneg_int
  have hsplit_rect :
      Complex.hankelLogPolarIntegral b φ G - Complex.hankelLogPolarIntegral 0 φ G =
        ∑ k ∈ Finset.range (2 * N),
          ((∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + (mlVerticalCut α k : ℂ) * Complex.I)) -
            (∫ u : ℝ in (0 : ℝ)..b, G ((u : ℂ) + (mlVerticalCut α (k + 1) : ℂ) * Complex.I)) +
            Complex.I * (∫ y : ℝ in mlVerticalCut α k..mlVerticalCut α (k + 1),
              G ((b : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y : ℝ in mlVerticalCut α k..mlVerticalCut α (k + 1),
              G (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    change Complex.hankelLogPolarIntegral b (mlAngle α) G -
        Complex.hankelLogPolarIntegral 0 (mlAngle α) G = _
    rw [hdiff_rect, ← hc0, ← hc2N]
    refine rect_boundary_split_vertical (mlVerticalCut α) G (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · exact (Continuous.continuousOn (Continuous.div (by fun_prop)
        (by fun_prop) (ml_denom_b_ne_zero hα0 hx0))).intervalIntegrable
    · refine (Continuous.continuousOn (Continuous.div (by fun_prop)
        (by fun_prop) fun y h0 ↦ ?_)).intervalIntegrable
      have := ml_denom_zero_lower_bound hα2 hx2 y
      rw [h0, norm_zero] at this
      linarith [mul_pos hδ hxα_pos]
  let resTerm : ℤ → ℂ := fun n ↦
    Complex.exp (Complex.exp ((Real.log x : ℂ) +
        Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)) +
      (1 - (β : ℂ)) * ((Real.log x : ℂ) +
        Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)))
  have hsum_eq :
      Complex.hankelLogPolarIntegral b φ G - Complex.hankelLogPolarIntegral 0 φ G =
        (2 * (π : ℂ) * Complex.I) * ((1 / (α : ℂ)) *
          ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), resTerm n) := by
    rw [hsplit_rect, ← sum_range_two_mul_eq_sum_Icc N resTerm,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact ml_subrect_residue hα2 β hx2 (Finset.mem_range.mp hk)
  have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hml_sub :
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (-(x ^ α : ℝ)) -
        (1 / (α : ℂ)) * ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), resTerm n =
        (2 * (π : ℂ) * Complex.I)⁻¹ * Complex.hankelLogPolarIntegral 0 φ G := by
    rw [hML, eq_add_of_sub_eq' hsum_eq, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI,
      one_mul, add_sub_cancel_right]
  rw [show ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), _ =
      ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), resTerm n from rfl, hml_sub, norm_mul, norm_inv]
  have hnorm_2piI : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm_2piI]
  calc (2 * π)⁻¹ * ‖Complex.hankelLogPolarIntegral 0 φ G‖
      ≤ (2 * π)⁻¹ * ((mlDelta α * x ^ α)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left hH_bd (by positivity)
    _ ≤ (2 * π)⁻¹ * ((mlDelta α * x ^ α)⁻¹ * (M + 1)) := by gcongr; linarith
    _ = (2 * π * mlDelta α)⁻¹ * (M + 1) * x ^ (-α) := by
        rw [Real.rpow_neg hx0.le, mul_inv, mul_inv]; ring

/-! ### Exponential-Plus-Algebraic Asymptotics for `α ≥ 2` and Growth Bound for `α > 2` -/

/-- Large-argument asymptotic expansion of $E_\alpha(-x^\alpha)$ for $\alpha \ge 2$: letting
$N = \lfloor (\alpha + 2) / 4 \rfloor$, the difference between $E_\alpha(-x^\alpha)$ and the
finite exponential sum over the $2N$ Hankel-contour poles satisfies an $O(|x|^{-\alpha})$ bound
as $x \to +\infty$. -/
theorem mittagLefflerOne_neg_rpow_asymptotics_ge_two {α : ℝ} (hα2 : 2 ≤ α) :
    (fun x : ℝ ↦ (Real.mittagLefflerOne α (-(x ^ α)) : ℂ) -
      (1 / (α : ℂ)) *
        ∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ))
            (Nat.floor ((α + 2) / 4) : ℤ),
          Complex.exp
            (Complex.exp (Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ)) * (x : ℂ)))
      =O[Filter.atTop] (fun x : ℝ ↦ |x| ^ (-α)) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_mittagLeffler_neg_rpow_sub_residues hα2 1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx2
  have hx0 : 0 < x := by linarith
  have hcast : (Real.mittagLefflerOne α (-(x ^ α)) : ℂ) =
      Complex.mittagLeffler (α : ℂ) (1 : ℂ) (-(x ^ α : ℝ)) := by
    rw [Complex.ofReal_mittagLefflerOne, Complex.mittagLefflerOne_def, Complex.ofReal_neg]
  have hsum :
      (∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ))
          (Nat.floor ((α + 2) / 4) : ℤ),
        Complex.exp
          (Complex.exp (Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ)) * (x : ℂ))) =
      ∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ))
          (Nat.floor ((α + 2) / 4) : ℤ),
        Complex.exp (Complex.exp ((Real.log x : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)) +
          (1 - ((1 : ℝ) : ℂ)) * ((Real.log x : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Complex.ofReal_one, sub_self, zero_mul, add_zero]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx0, mul_comm (x : ℂ)]
  rw [hcast, hsum, Real.norm_eq_abs, abs_of_pos hx0,
    abs_of_pos (Real.rpow_pos_of_pos hx0 (-α))]
  simpa only [Complex.ofReal_one] using hbd x hx2

/-- Uniform exponential growth bound for $t^{\alpha - 1}|E_{\alpha,\alpha}(-t^\alpha)|$ when
$\alpha > 2$: there exists $C > 0$ such that for all $t \ge 0$,
$$\mathrm{e}^{-t \cos(\pi / \alpha)}\, t^{\alpha - 1}\, |E_{\alpha, \alpha}(-t^\alpha)| \le C.$$ -/
theorem exists_bound_exp_neg_cos_mul_rpow_mittagLeffler_self {α : ℝ} (hα2 : 2 < α) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      Real.exp (-(t * Real.cos (Real.pi / α))) *
        (t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|) ≤ C := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_mittagLeffler_neg_rpow_sub_residues hα2.le α
  let N : ℕ := Nat.floor ((α + 2) / 4)
  obtain ⟨_, hlo, _, _, _, _, _⟩ := mlAngle_spec hα2.le
  have hcos_pos : 0 < Real.cos (Real.pi / α) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos Real.pi_pos hα0]
    · rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-(t * Real.cos (Real.pi / α))) *
      (t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|)
  have hf_cont : ContinuousOn f (Set.Icc 0 2) := by
    refine Continuous.continuousOn ?_
    refine (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-(t * Real.cos (Real.pi / α)))).mul ?_
    refine (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).mul ?_
    exact ((contDiff_mittagLeffler hα0 α).continuous.comp
      ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα0.le).neg)).abs
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let C₂ : ℝ := (2 * (N : ℝ)) / α + C₀ / 2
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht0 ↦ ?_⟩
  by_cases ht2 : t ≤ 2
  · have hle := hC₁ t ⟨ht0, ht2⟩
    rw [Real.norm_eq_abs] at hle
    exact (le_abs_self _).trans (hle.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · push Not at ht2
    have ht_pos : 0 < t := by linarith
    have hspec := hbd t ht2.le
    set S : ℂ := (1 / (α : ℂ)) *
      ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
        Complex.exp (Complex.exp ((Real.log t : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)) +
          (1 - (α : ℂ)) * ((Real.log t : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)))
    have hML_le : |Real.mittagLeffler α α (-(t ^ α))| ≤ ‖S‖ + C₀ * t ^ (-α) := by
      have hcast : |Real.mittagLeffler α α (-(t ^ α))| =
          ‖Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(t ^ α : ℝ))‖ := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mittagLeffler, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hcast]
      have htri := norm_le_norm_add_norm_sub'
        (Complex.mittagLeffler (α : ℂ) (α : ℂ) (-(t ^ α : ℝ))) S
      linarith
    have hS_term : ∀ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
        ‖Complex.exp (Complex.exp ((Real.log t : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)) +
          (1 - (α : ℂ)) * ((Real.log t : ℂ) +
            Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ)))‖ ≤
          t ^ (1 - α) * Real.exp (t * Real.cos (Real.pi / α)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have harg_eq : (Real.log t : ℂ) + Complex.I * (π : ℂ) * (2 * (n : ℂ) - 1) / (α : ℂ) =
          (Real.log t : ℂ) + ((π * (2 * (n : ℝ) - 1) / α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg_eq, norm_exp_exp_add_mul]
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
        Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
      rw [Real.exp_log ht_pos, Real.exp_add, mul_comm,
        mul_comm (1 - α) (Real.log t), ← Real.rpow_def_of_pos ht_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_pos_of_pos ht_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      rw [← Real.cos_abs (π * (2 * (n : ℝ) - 1) / α)]
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
      · exact ⟨div_nonneg Real.pi_pos.le hα0.le,
          (div_le_iff₀ hα0).mpr (by nlinarith [Real.pi_pos])⟩
      · refine ⟨abs_nonneg _, ?_⟩
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα0, div_le_iff₀ hα0]
        have h1 : |2 * (n : ℝ) - 1| ≤ 2 * (N : ℝ) - 1 := by
          rw [abs_le]
          have hlo_n : (1 - (N : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hhi_n : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
          constructor <;> linarith
        nlinarith [Real.pi_pos]
      · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα0,
          div_le_div_iff_of_pos_right hα0]
        have h1 : (1 : ℝ) ≤ |2 * (n : ℝ) - 1| := by
          have hodd : (1 : ℤ) ≤ |2 * n - 1| := by
            rcases le_or_gt 0 (2 * n - 1) with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          exact_mod_cast hodd
        nlinarith [Real.pi_pos]
    have hcard : (Finset.Icc (1 - (N : ℤ)) (N : ℤ)).card = 2 * N := by
      rw [Int.card_Icc]; omega
    have hS_le :
        ‖S‖ ≤ ((2 * (N : ℝ)) / α) * (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) := by
      dsimp only [S]
      rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le]
      calc α⁻¹ * ‖∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), _‖
          ≤ α⁻¹ * ∑ n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ), ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hα0.le)
        _ ≤ α⁻¹ * ∑ _n ∈ Finset.Icc (1 - (N : ℤ)) (N : ℤ),
              (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_term) (inv_nonneg.mpr hα0.le)
        _ = ((2 * (N : ℝ)) / α) * (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            ring
    have hprod1 : t ^ (α - 1) * t ^ (1 - α) = 1 := by
      rw [← Real.rpow_add ht_pos, show (α - 1) + (1 - α) = 0 by ring, Real.rpow_zero]
    have hprod2 : t ^ (α - 1) * t ^ (-α) = t⁻¹ := by
      rw [← Real.rpow_add ht_pos, show (α - 1) + (-α) = -1 by ring, Real.rpow_neg_one]
    have hexp_le1 : Real.exp (-(t * Real.cos (π / α))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have ht_inv : t⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ two_pos ht2.le
    have hfinal : Real.exp (-(t * Real.cos (π / α))) *
        (t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|) ≤ C₂ := by
      calc Real.exp (-(t * Real.cos (π / α))) *
              (t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|)
          ≤ Real.exp (-(t * Real.cos (π / α))) *
              (t ^ (α - 1) * (((2 * (N : ℝ)) / α) *
                (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) + C₀ * t ^ (-α))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hML_le.trans (add_le_add hS_le le_rfl))
                (Real.rpow_pos_of_pos ht_pos _).le) (Real.exp_pos _).le
        _ = (2 * (N : ℝ)) / α +
              Real.exp (-(t * Real.cos (π / α))) * (C₀ * t⁻¹) := by
            have h1 : Real.exp (-(t * Real.cos (π / α))) *
                Real.exp (t * Real.cos (π / α)) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have h2 : t ^ (α - 1) * (((2 * (N : ℝ)) / α) *
                  (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) + C₀ * t ^ (-α)) =
                ((2 * (N : ℝ)) / α) * Real.exp (t * Real.cos (π / α)) + C₀ * t⁻¹ := by
              calc t ^ (α - 1) * (((2 * (N : ℝ)) / α) *
                      (t ^ (1 - α) * Real.exp (t * Real.cos (π / α))) + C₀ * t ^ (-α))
                  = ((2 * (N : ℝ)) / α) * (t ^ (α - 1) * t ^ (1 - α)) *
                      Real.exp (t * Real.cos (π / α)) +
                    C₀ * (t ^ (α - 1) * t ^ (-α)) := by ring
                _ = ((2 * (N : ℝ)) / α) * Real.exp (t * Real.cos (π / α)) + C₀ * t⁻¹ := by
                    rw [hprod1, hprod2, mul_one]
            rw [h2, mul_add]
            calc Real.exp (-(t * Real.cos (π / α))) *
                    ((2 * (N : ℝ)) / α * Real.exp (t * Real.cos (π / α))) +
                  Real.exp (-(t * Real.cos (π / α))) * (C₀ * t⁻¹)
                = (2 * (N : ℝ)) / α *
                    (Real.exp (-(t * Real.cos (π / α))) * Real.exp (t * Real.cos (π / α))) +
                  Real.exp (-(t * Real.cos (π / α))) * (C₀ * t⁻¹) := by ring
              _ = _ := by rw [h1, mul_one]
        _ ≤ (2 * (N : ℝ)) / α + 1 * (C₀ * (1 / 2)) := by gcongr
        _ = C₂ := by dsimp only [C₂]; ring
    exact hfinal.trans ((le_max_right _ _).trans (le_max_left _ _))

end Real
