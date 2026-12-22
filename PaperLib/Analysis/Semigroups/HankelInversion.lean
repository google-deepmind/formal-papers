module

public import PaperLib.Analysis.Semigroups.GevreyContourExt
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

/-!
# Hankel-Contour Resolvent Kernel and Inversion for $C_0$-Semigroups

This module develops the resolvent continuation and Hankel-contour semigroup inversion formula
underlying Taylor's Gevrey resolvent theorem for uniformly bounded complex-linear $C_0$-semigroups
on complex Banach spaces (Taylor, 1989, Chapter II; Chen–Triggiani, 1990), under standard Lean
axioms:

1. **Parabolic-sector resolvent extension (`resolvent_mem_and_norm_le_of_imag_rpow`)**:
   If `S.HasGrowthBound 0 M`, `R₀ ≥ 1`, and `‖R(iω, A)‖ ≤ K |ω|^{-Ψ}` for `|ω| ≥ R₀`, then the
   resolvent extends analytically to `{z : ℂ | R₀ ≤ |z.im| ∧ -(2 max K 1)⁻¹ |z.im|^Ψ ≤ z.re}`
   with `‖R(z, A)‖ ≤ 2 M (max K 1) |z.im|^{-Ψ}`.
2. **Hankel resolvent kernel (`gevreyResKer`) and ray estimates (`tail_bound_gevreyResKer`)**:
   For `0 < Ψ < 1`, the kernel `s ↦ s^n e^{st} R(s, A)` satisfies $\omega^{-2}$-integrable tail
   bounds along the Hankel rays `Re s = -c |Im s|^Ψ`.
3. **Time differentiation and Bromwich/Fourier inversion**:
   `t ↦ contourGamma c Ψ R₁ 1 (gevreyResKer S hS n t)` is differentiable on `(0, ∞)` with
   derivative `n + 1` (`hasDerivAt_contourGamma_gevreyResKer`), and for `n = 0` equals
   `(2π i) • S(t)` (`contourGamma_gevreyResKer_zero_eq_complexLinearOperator`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_mem_and_norm_le_of_imag_rpow`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.gevreyResKer`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.gevreyResKer_def`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.gevreyResKer_apply`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.tail_bound_gevreyResKer`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.hasDerivAt_contourGamma_gevreyResKer`
* `TauCeti.Semigroups.StronglyContinuousSemigroup`
  `.contourGamma_gevreyResKer_zero_eq_complexLinearOperator`

## References

* Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B.
  Rodrigues Mendes, *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as
  Timoshenko Beams with Thermoelastic Effects and Intermediate Damping*, arXiv:2309.04906 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Semigroups.GevreyContour Set Topology
open scoped Interval NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 1. Resolvent Continuation and Hankel Kernel Tail Estimates -/

section HankelKernel

/-- Analytic continuation and norm bound for the resolvent of a uniformly bounded
(`HasGrowthBound 0 M`) complex-linear $C_0$-semigroup from `iω` (`|ω| ≥ R₀ ≥ 1`) into the
fractional region `-(2 * max K 1)⁻¹ * |z.im| ^ Ψ ≤ z.re`. -/
theorem resolvent_mem_and_norm_le_of_imag_rpow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M Ψ R₀ K : ℝ} (hb : S.HasGrowthBound 0 M)
    (hR₀ : 1 ≤ R₀) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₀ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {z : ℂ} (hω : R₀ ≤ |z.im|) (hz : -(2 * max K 1)⁻¹ * |z.im| ^ Ψ ≤ z.re) :
    z ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤
        2 * M * max K 1 * |z.im| ^ (-Ψ) := by
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hc_pos : 0 < c := by positivity
  have hM_ge : 1 ≤ M := hb.one_le
  have hω_pos : 0 < |z.im| := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₀) hω
  rcases le_or_gt z.re (c * |z.im| ^ Ψ) with hre_le | hre_gt
  · set w : ℂ := (z.im : ℂ) * Complex.I
    have hw_mem : w ∈ (S.complexGenerator hS).continuousResolventSet := hres z.im hω
    have hRw_le : ‖LinearPMap.resolvent (S.complexGenerator hS) w‖ ≤ K₁ * |z.im| ^ (-Ψ) :=
      (hbound z.im hω).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg hω_pos.le _))
    have hdiff : z - w = (z.re : ℂ) := by apply Complex.ext <;> simp [w]
    have hre_abs : |z.re| ≤ c * |z.im| ^ Ψ := abs_le.mpr ⟨by linarith, hre_le⟩
    have hq_le : ‖z - w‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) w‖ ≤ 1 / 2 := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      calc |z.re| * ‖LinearPMap.resolvent (S.complexGenerator hS) w‖
          ≤ (c * |z.im| ^ Ψ) * (K₁ * |z.im| ^ (-Ψ)) :=
            mul_le_mul hre_abs hRw_le (norm_nonneg _) (by positivity)
        _ = (c * K₁) * (|z.im| ^ Ψ * |z.im| ^ (-Ψ)) := by ring
        _ = 1 / 2 := by
            rw [← Real.rpow_add hω_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            dsimp only [c]; field_simp [hK₁_pos.ne']
    have hq_lt : ‖z - w‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) w‖ < 1 :=
      lt_of_le_of_lt hq_le (by norm_num)
    have hnorm_trunc := LinearPMap.norm_resolvent_sub_sum_le hw_mem hq_lt 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hnorm_trunc
    refine ⟨TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hw_mem hq_lt,
      hnorm_trunc.trans ?_⟩
    calc ‖LinearPMap.resolvent (S.complexGenerator hS) w‖ /
          (1 - ‖z - w‖ * ‖LinearPMap.resolvent (S.complexGenerator hS) w‖)
        ≤ (K₁ * |z.im| ^ (-Ψ)) / (1 - 1 / 2) := by gcongr
      _ = 2 * 1 * K₁ * |z.im| ^ (-Ψ) := by ring
      _ ≤ 2 * M * K₁ * |z.im| ^ (-Ψ) := by gcongr
  · have hz_pos : 0 < z.re := lt_of_le_of_lt (by positivity) hre_gt
    refine ⟨S.mem_continuousResolventSet_complexGenerator hS hb hz_pos, ?_⟩
    have hnorm := S.norm_resolvent_complexGenerator_le hS hb hz_pos
    rw [sub_zero] at hnorm
    refine hnorm.trans ?_
    calc M / z.re ≤ M / (c * |z.im| ^ Ψ) := by gcongr
      _ = 2 * M * K₁ * |z.im| ^ (-Ψ) := by
          rw [Real.rpow_neg hω_pos.le]; dsimp only [c]
          field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hω_pos Ψ).ne']

/-- Resolvent-exponential Hankel kernel `s ↦ (s ^ n * exp (s * t)) • R(s, A)` in `X →L[ℂ] X`. -/
@[expose]
def gevreyResKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) (t : ℝ) (s : ℂ) :
    X →L[ℂ] X :=
  (s ^ n * Complex.exp (s * (t : ℂ))) • LinearPMap.resolvent (S.complexGenerator hS) s

/-- Unfolding identity for `gevreyResKer`. -/
theorem gevreyResKer_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) (t : ℝ) (s : ℂ) :
    S.gevreyResKer hS n t s =
      (s ^ n * Complex.exp (s * (t : ℂ))) • LinearPMap.resolvent (S.complexGenerator hS) s :=
  rfl

/-- Pointwise evaluation of `gevreyResKer`. -/
@[simp, grind =]
theorem gevreyResKer_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) (t : ℝ) (s : ℂ)
    (x : X) :
    S.gevreyResKer hS n t s x =
      (s ^ n * Complex.exp (s * (t : ℂ))) • LinearPMap.resolvent (S.complexGenerator hS) s x :=
  rfl

/-- Ray-branch resolvent membership and `ω⁻²` tail bound for `gevreyResKer`. -/
theorem tail_bound_gevreyResKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {sg_c sg_im : ℝ} (hsg_c : |sg_c| = 1) (hsg_im : |sg_im| = 1)
    (n : ℕ) {a t ω : ℝ} (ha : 0 < a) (hat : a ≤ t) (hω : R₁ < ω) :
    let K₁ : ℝ := max K 1
    let c : ℝ := (2 * K₁)⁻¹
    let s : ℂ := ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I
    s ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t s‖ ≤
        (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
          ((n + 2 : ℝ) / (Ψ * c * a)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ) := by
  dsimp only
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  set s : ℂ := ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hc_pos : 0 < c := by positivity
  have hω1 : 1 ≤ ω := (lt_of_le_of_lt hR₁ hω).le
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
  have him : |s.im| = ω := by simp [s, abs_mul, hsg_im, abs_of_pos hω_pos]
  have hre : s.re = -(2 * max K 1)⁻¹ * |s.im| ^ Ψ := by
    rw [him]; simp [s, c, K₁]
  obtain ⟨hs_mem, hs_norm⟩ := resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
    (by rw [him]; exact hω.le) (by rw [hre])
  refine ⟨hs_mem, ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  have hωΨ_le_ω : ω ^ Ψ ≤ ω := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hω1 hΨ1.le
  have hsnorm_le : ‖s‖ ≤ (c + 1) * ω := by
    have hsum : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hre_abs : |s.re| = c * ω ^ Ψ := by
      simp [s, abs_mul, abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg hω_pos.le _)]
    rw [hre_abs, him] at hsum
    linarith [mul_le_mul_of_nonneg_left hωΨ_le_ω hc_pos.le]
  have hωΨ1_le : ω ^ (Ψ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hω1 (sub_nonpos.mpr hΨ1.le)
  have hcoeff_le : ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ ≤ c * Ψ + 1 := by
    calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖
        ≤ ‖((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = |sg_c * c * Ψ * ω ^ (Ψ - 1)| + 1 := by simp [Complex.norm_real]
      _ = |sg_c| * c * Ψ * ω ^ (Ψ - 1) + 1 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hΨ0,
            abs_of_nonneg (Real.rpow_nonneg hω_pos.le _)]
      _ = c * Ψ * ω ^ (Ψ - 1) + 1 := by rw [hsg_c, one_mul]
      _ ≤ c * Ψ * 1 + 1 := by gcongr
      _ = c * Ψ + 1 := by ring
  have hR_le : ‖LinearPMap.resolvent (S.complexGenerator hS) s‖ ≤ 2 * M * K₁ := by
    have hω_neg : |s.im| ^ (-Ψ) ≤ 1 := by
      rw [him]
      exact Real.rpow_le_one_of_one_le_of_nonpos hω1 (neg_nonpos.mpr hΨ0.le)
    exact hs_norm.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hω_neg (by positivity))
  have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ ≤ Real.exp (-(c * a) * ω ^ Ψ) := by
    rw [Complex.norm_exp]
    have hsre : (s * (t : ℂ)).re = -(c * t) * ω ^ Ψ := by simp [s]; ring
    rw [hsre]
    have hca : c * a ≤ c * t := mul_le_mul_of_nonneg_left hat hc_pos.le
    exact Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hω_pos.le Ψ])
  have hspow_le : ‖s ^ n‖ ≤ (c + 1) ^ n * ω ^ n := by
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hsnorm_le n
  have homega := omega_rpow_mul_exp_neg_le (n := n) hΨ0 hc_pos ha hω1
  rw [norm_smul, gevreyResKer, norm_smul, norm_mul]
  calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ *
        ((‖s ^ n‖ * ‖Complex.exp (s * (t : ℂ))‖) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) s‖)
      ≤ (c * Ψ + 1) * (((c + 1) ^ n * ω ^ n * Real.exp (-(c * a) * ω ^ Ψ)) * (2 * M * K₁)) := by
        gcongr
    _ = (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n * (ω ^ n * Real.exp (-(c * a) * ω ^ Ψ)) := by
        ring
    _ ≤ (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
          (((n + 2 : ℝ) / (Ψ * c * a)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ)) := by
        gcongr
    _ = (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
          ((n + 2 : ℝ) / (Ψ * c * a)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ) := by ring

end HankelKernel

/-! ### 2. Differentiation Under the Contour Integral and Hankel Semigroup Inversion -/

section ContourInversion

private lemma res_continuousOn_horiz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {sg : ℝ} (hsg : |sg| = 1) (a b : ℝ) (hab : a ≤ b) (ha : -(2 * max K 1)⁻¹ * R₁ ^ Ψ ≤ a) :
    ContinuousOn (fun x : ℝ ↦ LinearPMap.resolvent (S.complexGenerator hS)
      ((x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I)) (Set.uIcc a b) := by
  have hcont := (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).continuousOn
  refine hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  have him : |((x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I).im| = R₁ := by
    simp [abs_mul, hsg, abs_of_pos (lt_of_lt_of_le zero_lt_one hR₁)]
  exact (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
    (by rw [him]) (by rw [him]; simpa using ha.trans hx.1)).1

private lemma continuousOn_ray_resKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {sg_c sg_im : ℝ} (hsg_c : |sg_c| = 1) (hsg_im : |sg_im| = 1) (n : ℕ) (t : ℝ) :
    let K₁ : ℝ := max K 1
    let c : ℝ := (2 * K₁)⁻¹
    ContinuousOn (fun ω : ℝ ↦ (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
      S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I))
      (Ioi R₁) := by
  dsimp only
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  have hcont_res := (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).continuousOn
  have hpow1 : ContinuousOn (fun ω : ℝ ↦ ω ^ (Ψ - 1)) (Ioi R₁) :=
    continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
  have hpow : ContinuousOn (fun ω : ℝ ↦ ω ^ Ψ) (Ioi R₁) :=
    continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
  have hcoeff : ContinuousOn (fun ω : ℝ ↦
      (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)) (Ioi R₁) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hpow1)).add
      continuousOn_const
  have harg : ContinuousOn (fun ω : ℝ ↦
      ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) (Ioi R₁) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hpow)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousOn
  have hres_cont : ContinuousOn (fun ω : ℝ ↦
      LinearPMap.resolvent (S.complexGenerator hS)
        (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)) (Ioi R₁) :=
    hcont_res.comp harg fun ω hω ↦
      (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im n
        zero_lt_one le_rfl hω).1
  have hscal : ContinuousOn (fun ω : ℝ ↦
      ((((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) ^ n *
        Complex.exp ((((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) *
          (t : ℂ)))) (Ioi R₁) :=
    (harg.pow n).mul (Complex.continuous_exp.comp_continuousOn (harg.mul continuousOn_const))
  exact hcoeff.smul (hscal.smul hres_cont)

private lemma hasDerivAt_segment_resKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {a b : ℝ} (p : ℝ → ℂ) (hp : Continuous p)
    (hres_cont : ContinuousOn (fun r : ℝ ↦ LinearPMap.resolvent (S.complexGenerator hS) (p r))
      (Set.uIcc a b))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ r in a..b, S.gevreyResKer hS n u (p r))
      (∫ r in a..b, S.gevreyResKer hS (n + 1) t (p r)) t := by
  let F : ℝ → ℝ → (X →L[ℂ] X) := fun u r ↦ S.gevreyResKer hS n u (p r)
  let F' : ℝ → ℝ → (X →L[ℂ] X) := fun u r ↦ S.gevreyResKer hS (n + 1) u (p r)
  let boundFn : ℝ → ℝ := fun r ↦
    ‖p r‖ ^ (n + 1) * Real.exp (|(p r).re| * (t + 1)) *
      ‖LinearPMap.resolvent (S.complexGenerator hS) (p r)‖
  have hbound_cont : ContinuousOn boundFn (Set.uIcc a b) :=
    ((hp.norm.pow (n + 1)).continuousOn.mul
      ((Real.continuous_exp.comp
        ((Complex.continuous_re.comp hp).abs.mul continuous_const)).continuousOn)).mul
      hres_cont.norm
  obtain ⟨rm, _, hrm_max⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, Set.left_mem_uIcc⟩ hbound_cont
  have hcont_F : ∀ u : ℝ, ContinuousOn (F u) (Set.uIcc a b) := fun u ↦
    ((hp.pow n).mul (Complex.continuous_exp.comp
      (hp.mul continuous_const))).continuousOn.smul hres_cont
  have hcont_F' : ContinuousOn (F' t) (Set.uIcc a b) :=
    ((hp.pow (n + 1)).mul (Complex.continuous_exp.comp
      (hp.mul continuous_const))).continuousOn.smul hres_cont
  have hF_meas : ∀ᶠ u in 𝓝 t,
      AEStronglyMeasurable (F u) (volume.restrict (Set.uIoc a b)) :=
    Eventually.of_forall fun u ↦
      ((hcont_F u).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF'u_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.uIoc a b)) :=
    (hcont_F'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbd : ∀ r ∈ Set.uIoc a b, ∀ u ∈ Metric.ball t (min (t / 2) 1), ‖F' u r‖ ≤ boundFn rm := by
    intro r hr u hu
    have hu_abs : |u| ≤ t + 1 := by
      have h1 : |u - t| < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
        (min_le_right _ _)
      linarith [abs_sub_abs_le_abs_sub u t, abs_of_pos ht]
    have hexp_re : (p r * (u : ℂ)).re = (p r).re * u := by simp
    have hnorm : ‖F' u r‖ ≤ boundFn r := by
      dsimp only [F', gevreyResKer, boundFn]
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_exp, hexp_re]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
      exact (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_abs (abs_nonneg _))
    exact hnorm.trans (hrm_max (Set.uIoc_subset_uIcc hr))
  have hdiff : ∀ r ∈ Set.uIoc a b, ∀ u ∈ Metric.ball t (min (t / 2) 1),
      HasDerivAt (fun v ↦ F v r) (F' u r) u := by
    intro r _ u _
    have hmul : HasDerivAt (fun v : ℝ ↦ p r * (v : ℂ)) (p r) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (p r)
    have hscal : HasDerivAt (fun v : ℝ ↦ p r ^ n * Complex.exp (p r * (v : ℂ)))
        (p r ^ (n + 1) * Complex.exp (p r * (u : ℂ))) u := by
      convert (hmul.cexp).const_mul (p r ^ n) using 1
      rw [pow_succ]; ring
    exact hscal.smul_const (LinearPMap.resolvent (S.complexGenerator hS) (p r))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (lt_min (half_pos ht) zero_lt_one))
    hF_meas (hcont_F t).intervalIntegrable hF'u_meas
    (Eventually.of_forall hbd) intervalIntegrable_const (Eventually.of_forall hdiff)).2

private lemma hasDerivAt_ray_resKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {sg_c sg_im : ℝ} (hsg_c : |sg_c| = 1) (hsg_im : |sg_im| = 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let K₁ : ℝ := max K 1
    let c : ℝ := (2 * K₁)⁻¹
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω in Ioi R₁,
        (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n u
            (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I))
      (∫ ω in Ioi R₁,
        (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS (n + 1) t
            (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)) t := by
  dsimp only
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  let sFn : ℝ → ℂ := fun ω ↦ ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I
  let coeffFn : ℝ → ℂ := fun ω ↦ (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)
  let F : ℝ → ℝ → (X →L[ℂ] X) := fun u ω ↦ coeffFn ω • S.gevreyResKer hS n u (sFn ω)
  let F' : ℝ → ℝ → (X →L[ℂ] X) := fun u ω ↦ coeffFn ω • S.gevreyResKer hS (n + 1) u (sFn ω)
  set M_dom : ℝ := (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ (n + 1) *
    (((n + 1 : ℕ) + 2 : ℝ) / (Ψ * c * (t / 2))) ^ (((n + 1 : ℕ) + 2 : ℝ) / Ψ)
  let bound : ℝ → ℝ := fun ω ↦ M_dom * ω ^ (-2 : ℝ)
  have hF_cont : ∀ u : ℝ, ContinuousOn (F u) (Ioi R₁) := fun u ↦
    continuousOn_ray_resKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im n u
  have hF'_cont : ContinuousOn (F' t) (Ioi R₁) :=
    continuousOn_ray_resKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im (n + 1) t
  have hF_int : IntegrableOn (F t) (Ioi R₁) := by
    have hdom_bd : ∀ ω ∈ Ioi R₁, ‖F t ω‖ ≤
        (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
          ((n + 2 : ℝ) / (Ψ * c * t)) ^ ((n + 2 : ℝ) / Ψ) * ω ^ (-2 : ℝ) := fun ω hω ↦
      (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im n ht le_rfl hω).2
    exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _).mono'
      ((hF_cont t).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono hdom_bd)
  have hbound_int : IntegrableOn bound (Ioi R₁) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul M_dom
  have h_bd : ∀ᵐ ω ∂volume.restrict (Ioi R₁), ∀ u ∈ Metric.ball t (t / 2),
      ‖F' u ω‖ ≤ bound ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω u hu
    have hu_ge : t / 2 ≤ u := by
      have h1 : |u - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      linarith [neg_abs_le (u - t)]
    exact (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im (n + 1)
      (half_pos ht) hu_ge hω).2
  have h_diff : ∀ᵐ ω ∂volume.restrict (Ioi R₁), ∀ u ∈ Metric.ball t (t / 2),
      HasDerivAt (fun v ↦ F v ω) (F' u ω) u := by
    filter_upwards with ω u _
    have hmul : HasDerivAt (fun v : ℝ ↦ sFn ω * (v : ℂ)) (sFn ω) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (sFn ω)
    have hscal : HasDerivAt (fun v : ℝ ↦ sFn ω ^ n * Complex.exp (sFn ω * (v : ℂ)))
        (sFn ω ^ (n + 1) * Complex.exp (sFn ω * (u : ℂ))) u := by
      convert (hmul.cexp).const_mul (sFn ω ^ n) using 1
      rw [pow_succ]; ring
    exact (hscal.smul_const (LinearPMap.resolvent (S.complexGenerator hS)
      (sFn ω))).const_smul (coeffFn ω)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht))
    (Eventually.of_forall fun u ↦ (hF_cont u).aestronglyMeasurable measurableSet_Ioi)
    hF_int (hF'_cont.aestronglyMeasurable measurableSet_Ioi) h_bd hbound_int h_diff).2

/-- Time derivative of the Hankel contour integral of `gevreyResKer` on `(0, ∞)`. -/
theorem hasDerivAt_contourGamma_gevreyResKer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ contourGamma (2 * max K 1)⁻¹ Ψ R₁ 1 (S.gevreyResKer hS n u))
      (contourGamma (2 * max K 1)⁻¹ Ψ R₁ 1 (S.gevreyResKer hS (n + 1) t)) t := by
  set c : ℝ := (2 * max K 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hab : -c * R₁ ^ Ψ ≤ 1 := by
    have : 0 ≤ c * R₁ ^ Ψ := by positivity
    linarith
  have h1 := hasDerivAt_ray_resKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound (sg_c := 1) (sg_im := -1)
    (by norm_num) (by norm_num) n ht
  have h2 := hasDerivAt_segment_resKer S hS (a := -c * R₁ ^ Ψ) (b := 1)
    (fun x : ℝ ↦ (x : ℂ) - (R₁ : ℂ) * Complex.I)
    (Complex.continuous_ofReal.sub continuous_const)
    ((res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := -1) (by norm_num) (-c * R₁ ^ Ψ) 1
      hab le_rfl).congr fun x _ ↦ by congr 1; push_cast; ring) n ht
  have h3 := (hasDerivAt_segment_resKer S hS (a := -R₁) (b := R₁)
    (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    ((LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun y _ ↦ S.mem_continuousResolventSet_complexGenerator hS hb (by simp)) n ht).const_smul
    Complex.I
  have h4 := hasDerivAt_segment_resKer S hS (a := -c * R₁ ^ Ψ) (b := 1)
    (fun x : ℝ ↦ (x : ℂ) + (R₁ : ℂ) * Complex.I)
    (Complex.continuous_ofReal.add continuous_const)
    ((res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := 1) (by norm_num) (-c * R₁ ^ Ψ) 1
      hab le_rfl).congr fun x _ ↦ by congr 1; push_cast; ring) n ht
  have h5 := hasDerivAt_ray_resKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound (sg_c := -1) (sg_im := 1)
    (by norm_num) (by norm_num) n ht
  simp_rw [contourGamma_def]
  convert (((h1.add h2).add h3).sub h4).add h5 using 1
  · ext u
    simp only [one_mul, neg_mul, Complex.ofReal_neg, Complex.ofReal_one, sub_eq_add_neg]; rfl
  · simp only [one_mul, neg_mul, Complex.ofReal_neg, Complex.ofReal_one, sub_eq_add_neg]; rfl

private lemma continuousOn_smul_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ℝ} {f : ℝ → ℂ} {g : ℝ → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x • g x) s :=
  hf.smul hg

private lemma contourIntegrable_resKer_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₁ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {t : ℝ} (ht : 0 < t) :
    ContourIntegrable (2 * max K 1)⁻¹ Ψ R₁ 1 (S.gevreyResKer hS 0 t) := by
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  have hab : -c * R₁ ^ Ψ ≤ 1 := by
    have : 0 ≤ c * R₁ ^ Ψ := by positivity
    linarith
  have hcont_res : ContinuousOn (LinearPMap.resolvent (S.complexGenerator hS))
      (S.complexGenerator hS).continuousResolventSet :=
    (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS)).continuousOn
  have htail : ∀ sg_c sg_im : ℝ, |sg_c| = 1 → |sg_im| = 1 →
      IntegrableOn (fun ω : ℝ ↦ (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
        S.gevreyResKer hS 0 t (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I))
        (Ioi R₁) := by
    intro sg_c sg_im hsg_c hsg_im
    have hcont_ω := continuousOn_ray_resKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im 0 t
    set M₀ : ℝ := (c * Ψ + 1) * (2 * M * K₁) * ((2 : ℝ) / (Ψ * c * t)) ^ ((2 : ℝ) / Ψ)
    have hint_dom : IntegrableOn (fun ω : ℝ ↦ M₀ * ω ^ (-2 : ℝ)) (Ioi R₁) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul M₀
    refine hint_dom.mono' (hcont_ω.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦ ?_)
    have htb := (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im 0
      ht le_rfl hω).2
    simpa only [M₀, c, K₁, pow_zero, mul_one, Nat.cast_zero, zero_add] using htb
  rw [ContourIntegrable_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (htail 1 (-1) (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
    dsimp only [gevreyResKer]
    simp only [one_mul, neg_mul, Complex.ofReal_neg, sub_eq_add_neg]
  · refine ContinuousOn.intervalIntegrable ?_
    have harg : Continuous (fun x : ℝ ↦ (x : ℂ) - (R₁ : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.sub continuous_const
    have hscal : Continuous (fun x : ℝ ↦
        ((x : ℂ) - (R₁ : ℂ) * Complex.I) ^ 0 *
          Complex.exp (((x : ℂ) - (R₁ : ℂ) * Complex.I) * (t : ℂ))) :=
      (harg.pow 0).mul (Complex.continuous_exp.comp (harg.mul continuous_const))
    have hrc : ContinuousOn (fun x : ℝ ↦
        LinearPMap.resolvent (S.complexGenerator hS) ((x : ℂ) - (R₁ : ℂ) * Complex.I))
        (Set.uIcc (-c * R₁ ^ Ψ) 1) :=
      (res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := -1) (by norm_num)
        (-c * R₁ ^ Ψ) 1 hab le_rfl).congr fun x _ ↦ by
        congr 1; simp [sub_eq_add_neg]
    exact continuousOn_smul_normed hscal.continuousOn hrc
  · refine ContinuousOn.intervalIntegrable ?_
    have harg : Continuous (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hscal : Continuous (fun y : ℝ ↦
        ((1 : ℂ) + (y : ℂ) * Complex.I) ^ 0 *
          Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))) :=
      (harg.pow 0).mul (Complex.continuous_exp.comp (harg.mul continuous_const))
    have hrc : ContinuousOn (fun y : ℝ ↦
        LinearPMap.resolvent (S.complexGenerator hS) ((1 : ℂ) + (y : ℂ) * Complex.I))
        (Set.uIcc (-R₁) R₁) :=
      hcont_res.comp harg.continuousOn fun y _ ↦
        S.mem_continuousResolventSet_complexGenerator hS hb (by simp)
    exact (continuousOn_smul_normed hscal.continuousOn hrc).congr fun y _ ↦ by
      simp [gevreyResKer]
  · refine ContinuousOn.intervalIntegrable ?_
    have harg : Continuous (fun x : ℝ ↦ (x : ℂ) + (R₁ : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hscal : Continuous (fun x : ℝ ↦
        ((x : ℂ) + (R₁ : ℂ) * Complex.I) ^ 0 *
          Complex.exp (((x : ℂ) + (R₁ : ℂ) * Complex.I) * (t : ℂ))) :=
      (harg.pow 0).mul (Complex.continuous_exp.comp (harg.mul continuous_const))
    have hrc : ContinuousOn (fun x : ℝ ↦
        LinearPMap.resolvent (S.complexGenerator hS) ((x : ℂ) + (R₁ : ℂ) * Complex.I))
        (Set.uIcc (-c * R₁ ^ Ψ) 1) :=
      (res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := 1) (by norm_num)
        (-c * R₁ ^ Ψ) 1 hab le_rfl).congr fun x _ ↦ by
        congr 1; simp
    exact continuousOn_smul_normed hscal.continuousOn hrc
  · refine (htail (-1) 1 (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
    dsimp only [gevreyResKer]
    simp only [neg_mul, one_mul, Complex.ofReal_neg]

/-- **Hankel-contour semigroup inversion**: for `0 < t` and a uniformly bounded complex-linear
`C₀`-semigroup with `‖R(iω, A)‖ ≤ K |ω|^{-Ψ}` (`0 < Ψ < 1`, `|ω| ≥ R₁ ≥ 1`),
`(2π i)⁻¹ • contourGamma (2 * max K 1)⁻¹ Ψ R₁ 1 (gevreyResKer S hS 0 t) =
S.complexLinearOperator hS t.toNNReal`. -/
theorem contourGamma_gevreyResKer_zero_eq_complexLinearOperator {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M Ψ R₁ K : ℝ}
    (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1) (hR₁ : 1 ≤ R₁) (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ))
    {t : ℝ} (ht : 0 < t) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        contourGamma (2 * max K 1)⁻¹ Ψ R₁ 1 (S.gevreyResKer hS 0 t) =
      S.complexLinearOperator hS t.toNNReal := by
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  have hc_pos : 0 < c := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set A := S.complexGenerator hS
  have hci0 : ContourIntegrable c Ψ R₁ 1 (S.gevreyResKer hS 0 t) :=
    contourIntegrable_resKer_zero hS hb hΨ0 hΨ1 hR₁ hK hres hbound ht
  have h_dense : Dense (S.generator.domainPow 2 : Set X) := S.dense_domainPow 2
  refine ContinuousLinearMap.ext fun x ↦ congrFun (Continuous.ext_on h_dense
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      contourGamma c Ψ R₁ 1 (S.gevreyResKer hS 0 t)).continuous
    (S.complexLinearOperator hS t.toNNReal).continuous fun y hy ↦ ?_) x
  have hy1 : y ∈ S.generator.domain := LinearPMap.domainPow_succ_le_domain S.generator 1 hy
  let x₁ : X := S.generator ⟨y, hy1⟩
  have hy2 : x₁ ∈ S.generator.domain := LinearPMap.domainPow_succ_le_domain S.generator 0
    (LinearPMap.mem_domainPow_succ.mp hy).2
  let x₂ : X := S.generator ⟨x₁, hy2⟩
  have hy_A : y ∈ A.domain := by
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
    exact hy1
  have hy₁_A : x₁ ∈ A.domain := by
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
    exact hy2
  have hAy : A ⟨y, hy_A⟩ = x₁ := S.complexGenerator_apply hS ⟨y, hy_A⟩
  have hAx₁ : A ⟨x₁, hy₁_A⟩ = x₂ := S.complexGenerator_apply hS ⟨x₁, hy₁_A⟩
  have hres_split : ∀ {z : ℂ}, z ∈ A.continuousResolventSet → z ≠ 0 →
      A.resolvent z y = z⁻¹ • y + (z ^ 2)⁻¹ • x₁ + (z ^ 2)⁻¹ • A.resolvent z x₂ := by
    intro z hz hz_ne
    have h_step : ∀ {w Aw : X} (hw : w ∈ A.domain), A ⟨w, hw⟩ = Aw →
        A.resolvent z w = z⁻¹ • w + z⁻¹ • A.resolvent z Aw := by
      intro w Aw hw hAw
      have h1 := LinearPMap.resolvent_smul_sub_apply hz ⟨w, hw⟩
      rw [hAw, map_sub, map_smul] at h1
      have h2 : z • A.resolvent z w = w + A.resolvent z Aw := eq_add_of_sub_eq h1
      calc A.resolvent z w = z⁻¹ • (z • A.resolvent z w) := (inv_smul_smul₀ hz_ne _).symm
        _ = z⁻¹ • (w + A.resolvent z Aw) := by rw [h2]
        _ = z⁻¹ • w + z⁻¹ • A.resolvent z Aw := smul_add _ _ _
    rw [h_step hy_A hAy, h_step hy₁_A hAx₁, smul_add, smul_smul, ← inv_pow, sq, add_assoc]
    simp only [smul_smul]
  let F₁ : ℂ → X := fun s ↦ (Complex.exp (s * (t : ℂ)) * s⁻¹) • y
  let F₂ : ℂ → X := fun s ↦ (Complex.exp (s * (t : ℂ)) * (s ^ 2)⁻¹) • x₁
  let F₃ : ℂ → X := fun s ↦ (Complex.exp (s * (t : ℂ)) * (s ^ 2)⁻¹) • A.resolvent s x₂
  have hL_ci : ∀ (z : X) (k : ℕ), ContourIntegrable c Ψ R₁ 1
      (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) * (s ^ k)⁻¹) • z) := by
    intro z k
    let L : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight z
    have hci_s := contourIntegrable_cexp_div_pow hc_pos hΨ0 hΨ1.le hR₁ one_ne_zero ht k
    have hL_ii : ∀ {f : ℝ → ℂ} {a b : ℝ}, IntervalIntegrable f volume a b →
        IntervalIntegrable (fun u ↦ L (f u)) volume a b :=
      fun hf ↦ ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
    rw [ContourIntegrable_def]
    exact ⟨IntegrableOn.congr_fun (L.integrable_comp hci_s.1)
        (fun ω _ ↦ by
          dsimp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
          rw [smul_eq_mul, mul_smul]) measurableSet_Ioi,
      hL_ii hci_s.2.1, hL_ii hci_s.2.2.1, hL_ii hci_s.2.2.2.1,
      IntegrableOn.congr_fun (L.integrable_comp hci_s.2.2.2.2)
        (fun ω _ ↦ by
          dsimp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
          rw [smul_eq_mul, mul_smul]) measurableSet_Ioi⟩
  have hF₁_ci : ContourIntegrable c Ψ R₁ 1 F₁ := by simpa [F₁] using hL_ci y 1
  have hF₂_ci : ContourIntegrable c Ψ R₁ 1 F₂ := by simpa [F₂] using hL_ci x₁ 2
  have hF₃_vert : Integrable (fun ω : ℝ ↦ F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I)) volume := by
    have harg : Continuous (fun ω : ℝ ↦ (1 : ℂ) + (ω : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hres_cont : Continuous (fun ω : ℝ ↦ A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) x₂) :=
      (continuousOn_univ.mp ((LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp
        harg.continuousOn fun ω _ ↦
          S.mem_continuousResolventSet_complexGenerator hS hb (by simp))).clm_apply continuous_const
    have hcont : Continuous (fun ω : ℝ ↦ F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I)) :=
      ((Complex.continuous_exp.comp (harg.mul continuous_const)).mul
        ((harg.pow 2).inv₀ fun ω h0 ↦ pow_ne_zero 2 (fun h1 ↦ by
          have := congrArg Complex.re h1; simp at this) h0)).smul hres_cont
    refine (integrable_inv_one_add_sq.const_mul (Real.exp t * M * ‖x₂‖)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hexp : ‖Complex.exp (((1 : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ))‖ = Real.exp t := by
      rw [Complex.norm_exp]; congr 1; simp
    have hsq : ‖(((1 : ℂ) + (ω : ℂ) * Complex.I) ^ 2)⁻¹‖ = (1 + ω ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.sq_norm]
      have hns : Complex.normSq ((1 : ℂ) + (ω : ℂ) * Complex.I) = 1 + ω ^ 2 := by
        simpa only [Complex.ofReal_one, one_pow] using Complex.normSq_add_mul_I 1 ω
      rw [hns]
    have hre_pos : (0 : ℝ) < ((1 : ℂ) + (ω : ℂ) * Complex.I).re := by simp
    have hr : ‖A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) x₂‖ ≤ M * ‖x₂‖ :=
      ((A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I)).le_opNorm x₂).trans
        (mul_le_mul_of_nonneg_right
          (by simpa using S.norm_resolvent_complexGenerator_le hS hb hre_pos)
          (norm_nonneg x₂))
    dsimp only [F₃]
    rw [norm_smul, norm_mul, hexp, hsq]
    calc Real.exp t * (1 + ω ^ 2)⁻¹ * ‖A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) x₂‖
        ≤ Real.exp t * (1 + ω ^ 2)⁻¹ * (M * ‖x₂‖) := by gcongr
      _ = Real.exp t * M * ‖x₂‖ * (1 + ω ^ 2)⁻¹ := by ring
  have hF₃_ci : ContourIntegrable c Ψ R₁ 1 F₃ := by
    have hab : -c * R₁ ^ Ψ ≤ 1 := by
      have : 0 ≤ c * R₁ ^ Ψ := by positivity
      linarith
    have hcont_res := (LinearPMap.analyticOnNhd_resolvent A).continuousOn
    have htail : ∀ sg_c sg_im : ℝ, |sg_c| = 1 → |sg_im| = 1 →
        IntegrableOn (fun ω : ℝ ↦
          (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            F₃ (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I))
          (Ioi R₁) := by
      intro sg_c sg_im hsg_c hsg_im
      have hpow1 : ContinuousOn (fun ω : ℝ ↦ ω ^ (Ψ - 1)) (Ioi R₁) :=
        continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
      have hpow : ContinuousOn (fun ω : ℝ ↦ ω ^ Ψ) (Ioi R₁) :=
        continuousOn_id.rpow_const fun ω hω ↦ Or.inl (lt_of_le_of_lt (by linarith) hω).ne'
      have hcoeff : ContinuousOn (fun ω : ℝ ↦
          (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)) (Ioi R₁) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hpow1)).add
          continuousOn_const
      have harg : ContinuousOn (fun ω : ℝ ↦
          ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) (Ioi R₁) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hpow)).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
      have hres_c : ContinuousOn (fun ω : ℝ ↦
          A.resolvent (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) x₂)
          (Ioi R₁) :=
        (hcont_res.comp harg fun ω hω ↦
          (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound hsg_c hsg_im 0
            ht le_rfl hω).1).clm_apply continuousOn_const
      have hscal : ContinuousOn (fun ω : ℝ ↦
          Complex.exp ((((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
            (((((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹))
          (Ioi R₁) :=
        (Complex.continuous_exp.comp_continuousOn (harg.mul continuousOn_const)).mul
          ((harg.pow 2).inv₀ fun ω hω h0 ↦ pow_ne_zero 2 (fun h1 ↦ by
            have him : |(((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I).im| =
                ω := by
              simp [abs_mul, hsg_im, abs_of_pos (lt_of_le_of_lt (by linarith) (mem_Ioi.mp hω))]
            dsimp only at h1
            rw [h1, Complex.zero_im, abs_zero] at him
            have hω1 : (1 : ℝ) < ω := lt_of_le_of_lt hR₁ (mem_Ioi.mp hω)
            linarith) h0)
      have hcont_ω := hcoeff.smul (hscal.smul hres_c)
      set M₀ : ℝ := (c * Ψ + 1) * (2 * M * K₁ * ‖x₂‖)
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by linarith : 0 < R₁)).const_mul M₀).mono'
        (hcont_ω.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦ ?_)
      have hω1 : 1 ≤ ω := (lt_of_le_of_lt hR₁ (mem_Ioi.mp hω)).le
      have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
      set s : ℂ := ((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I
      have him : |s.im| = ω := by simp [s, abs_mul, hsg_im, abs_of_pos hω_pos]
      have hre : s.re = -(2 * max K 1)⁻¹ * |s.im| ^ Ψ := by rw [him]; simp [s, c, K₁]
      have hr_bd := (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
        (by rw [him]; exact (mem_Ioi.mp hω).le) hre.ge).2
      have hω_neg_le : |s.im| ^ (-Ψ) ≤ 1 := by
        rw [him]; exact Real.rpow_le_one_of_one_le_of_nonpos hω1 (neg_nonpos.mpr hΨ0.le)
      have hr_x₂ : ‖A.resolvent s x₂‖ ≤ 2 * M * K₁ * ‖x₂‖ := by
        have hr_bd' : ‖A.resolvent s‖ ≤ 2 * M * K₁ := by
          calc ‖A.resolvent s‖ ≤ 2 * M * max K 1 * |s.im| ^ (-Ψ) := hr_bd
            _ = 2 * M * K₁ * |s.im| ^ (-Ψ) := rfl
            _ ≤ 2 * M * K₁ * 1 := mul_le_mul_of_nonneg_left hω_neg_le (by positivity)
            _ = 2 * M * K₁ := mul_one _
        exact ((A.resolvent s).le_opNorm x₂).trans
          (mul_le_mul_of_nonneg_right hr_bd' (norm_nonneg x₂))
      have hωΨ1_le : ω ^ (Ψ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hω1 (sub_nonpos.mpr hΨ1.le)
      have hcoeff_le : ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ ≤ c * Ψ + 1 := by
        calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖
            ≤ ‖((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
          _ = |sg_c| * c * Ψ * ω ^ (Ψ - 1) + 1 := by
              simp [Complex.norm_real, abs_of_pos hc_pos, abs_of_pos hΨ0,
                abs_of_nonneg (Real.rpow_nonneg hω_pos.le _)]
          _ ≤ c * Ψ * 1 + 1 := by rw [hsg_c, one_mul]; gcongr
          _ = c * Ψ + 1 := by ring
      have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre_st : (s * (t : ℂ)).re = -(c * t) * ω ^ Ψ := by simp [s]; ring
        rw [hre_st]
        have : 0 ≤ c * t * ω ^ Ψ := by positivity
        linarith
      have hsq_le : ‖(s ^ 2)⁻¹‖ ≤ ω ^ (-2 : ℝ) := by
        rw [norm_inv, norm_pow, Real.rpow_neg hω_pos.le, Real.rpow_two]
        have hωs : ω ≤ ‖s‖ := him ▸ Complex.abs_im_le_norm s
        exact inv_anti₀ (sq_pos_of_pos hω_pos) (sq_le_sq' (by linarith) hωs)
      rw [norm_smul]
      change _ * ‖F₃ s‖ ≤ _
      dsimp only [F₃]
      rw [norm_smul, norm_mul]
      calc ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)‖ *
            ((‖Complex.exp (s * (t : ℂ))‖ * ‖(s ^ 2)⁻¹‖) * ‖A.resolvent s x₂‖)
          ≤ (c * Ψ + 1) * ((1 * ω ^ (-2 : ℝ)) * (2 * M * K₁ * ‖x₂‖)) := by gcongr
        _ = M₀ * ω ^ (-2 : ℝ) := by dsimp only [M₀]; ring
    rw [ContourIntegrable_def]
    refine ⟨?_, ?_, hF₃_vert.intervalIntegrable, ?_, ?_⟩
    · refine (htail 1 (-1) (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
      simp only [one_mul, neg_mul, Complex.ofReal_neg, sub_eq_add_neg]
    · refine ContinuousOn.intervalIntegrable ?_
      have harg : Continuous (fun u : ℝ ↦ (u : ℂ) - (R₁ : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.sub continuous_const
      have hrc : ContinuousOn (fun u : ℝ ↦ A.resolvent ((u : ℂ) - (R₁ : ℂ) * Complex.I) x₂)
          (Set.uIcc (-c * R₁ ^ Ψ) 1) := by
        have h0 := (res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := -1) (by norm_num)
          (-c * R₁ ^ Ψ) 1 hab le_rfl).clm_apply (continuousOn_const (c := x₂))
        exact h0.congr fun u _ ↦ by dsimp only [A]; simp [sub_eq_add_neg, neg_mul]
      have hscal : ContinuousOn (fun u : ℝ ↦ Complex.exp (((u : ℂ) - (R₁ : ℂ) * Complex.I) *
          (t : ℂ)) * ((((u : ℂ) - (R₁ : ℂ) * Complex.I) ^ 2)⁻¹)) (Set.uIcc (-c * R₁ ^ Ψ) 1) :=
        (Complex.continuous_exp.comp (harg.mul continuous_const)).continuousOn.mul
          ((harg.continuousOn.pow 2).inv₀ fun u _ h0 ↦ pow_ne_zero 2 (fun h1 ↦ by
            have := congrArg Complex.im h1; simp at this; linarith) h0)
      exact hscal.smul hrc
    · refine ContinuousOn.intervalIntegrable ?_
      have harg : Continuous (fun u : ℝ ↦ (u : ℂ) + (R₁ : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hrc : ContinuousOn (fun u : ℝ ↦ A.resolvent ((u : ℂ) + (R₁ : ℂ) * Complex.I) x₂)
          (Set.uIcc (-c * R₁ ^ Ψ) 1) := by
        have h0 := (res_continuousOn_horiz hS hb hR₁ hK hres hbound (sg := 1) (by norm_num)
          (-c * R₁ ^ Ψ) 1 hab le_rfl).clm_apply (continuousOn_const (c := x₂))
        exact h0.congr fun u _ ↦ by dsimp only [A]; simp [one_mul]
      have hscal : ContinuousOn (fun u : ℝ ↦ Complex.exp (((u : ℂ) + (R₁ : ℂ) * Complex.I) *
          (t : ℂ)) * ((((u : ℂ) + (R₁ : ℂ) * Complex.I) ^ 2)⁻¹)) (Set.uIcc (-c * R₁ ^ Ψ) 1) :=
        (Complex.continuous_exp.comp (harg.mul continuous_const)).continuousOn.mul
          ((harg.continuousOn.pow 2).inv₀ fun u _ h0 ↦ pow_ne_zero 2 (fun h1 ↦ by
            have := congrArg Complex.im h1; simp at this; linarith) h0)
      exact hscal.smul hrc
    · refine (htail (-1) 1 (by norm_num) (by norm_num)).congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
      simp only [neg_mul, one_mul, Complex.ofReal_neg]
  have hF₃_horiz_tend : ∀ sg : ℝ, |sg| = 1 → Tendsto (fun R : ℝ ↦
      ∫ u in (-c * R ^ Ψ)..1, F₃ ((u : ℂ) + ((sg * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sg hsg
    have h0 : Tendsto (fun R : ℝ ↦
        (Real.exp t * (2 * M * K₁ * ‖x₂‖) * (1 + c)) * R ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
        (Real.exp t * (2 * M * K₁ * ‖x₂‖) * (1 + c))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop R₁] with R hR
    have hR1 : 1 ≤ R := hR₁.trans hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hlen : ‖1 - (-c * R ^ Ψ)‖ ≤ (1 + c) * R ^ Ψ := by
      have h1_le : 1 ≤ R ^ Ψ := Real.one_le_rpow hR1 hΨ0.le
      rw [Real.norm_of_nonneg (by nlinarith [show 0 ≤ c * R ^ Ψ by positivity])]
      linarith
    have hbd : ∀ u ∈ Set.uIoc (-c * R ^ Ψ) 1,
        ‖F₃ ((u : ℂ) + ((sg * R : ℝ) : ℂ) * Complex.I)‖ ≤
          Real.exp t * (2 * M * K₁ * ‖x₂‖) * R ^ (-Ψ) * R ^ (-2 : ℝ) := by
      intro u hu
      have hu_icc := Set.uIoc_subset_uIcc hu
      have hle_seg : -c * R ^ Ψ ≤ 1 := by
        have : 0 ≤ c * R ^ Ψ := by positivity
        linarith
      rw [Set.uIcc_of_le hle_seg] at hu_icc
      set s : ℂ := (u : ℂ) + ((sg * R : ℝ) : ℂ) * Complex.I
      have him : |s.im| = R := by simp [s, abs_mul, hsg, abs_of_pos hR_pos]
      have hre : -(2 * max K 1)⁻¹ * |s.im| ^ Ψ ≤ s.re := by
        rw [him]
        have hsre : s.re = u := by simp [s]
        rw [hsre]
        exact hu_icc.1
      have hr_bd := (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
        (by rw [him]; exact hR) hre).2
      have hr_x₂ : ‖A.resolvent s x₂‖ ≤ 2 * M * K₁ * R ^ (-Ψ) * ‖x₂‖ :=
        ((A.resolvent s).le_opNorm x₂).trans (mul_le_mul_of_nonneg_right
          (by simpa [him] using hr_bd) (norm_nonneg x₂))
      have hexp : ‖Complex.exp (s * (t : ℂ))‖ ≤ Real.exp t := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        have hre_st : (s * (t : ℂ)).re = u * t := by simp [s]
        rw [hre_st]
        nlinarith [hu_icc.2, ht]
      have hsq : ‖(s ^ 2)⁻¹‖ ≤ R ^ (-2 : ℝ) := by
        rw [norm_inv, norm_pow, Real.rpow_neg hR_pos.le, Real.rpow_two]
        have hRs : R ≤ ‖s‖ := him ▸ Complex.abs_im_le_norm s
        exact inv_anti₀ (sq_pos_of_pos hR_pos) (sq_le_sq' (by linarith) hRs)
      dsimp only [F₃]
      rw [norm_smul, norm_mul]
      calc ‖Complex.exp (s * (t : ℂ))‖ * ‖(s ^ 2)⁻¹‖ * ‖A.resolvent s x₂‖
          ≤ Real.exp t * R ^ (-2 : ℝ) * (2 * M * K₁ * R ^ (-Ψ) * ‖x₂‖) := by gcongr
        _ = Real.exp t * (2 * M * K₁ * ‖x₂‖) * R ^ (-Ψ) * R ^ (-2 : ℝ) := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    have hmul_cancel : R ^ (-Ψ) * R ^ Ψ = 1 := by
      rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
    calc (Real.exp t * (2 * M * K₁ * ‖x₂‖) * R ^ (-Ψ) * R ^ (-2 : ℝ)) * ‖1 - (-c * R ^ Ψ)‖
        ≤ (Real.exp t * (2 * M * K₁ * ‖x₂‖) * R ^ (-Ψ) * R ^ (-2 : ℝ)) * ((1 + c) * R ^ Ψ) := by
          gcongr
      _ = (Real.exp t * (2 * M * K₁ * ‖x₂‖) * (1 + c)) * (R ^ (-Ψ) * R ^ Ψ) * R ^ (-2 : ℝ) := by
          ring
      _ = (Real.exp t * (2 * M * K₁ * ‖x₂‖) * (1 + c)) * R ^ (-2 : ℝ) := by
          rw [hmul_cancel, mul_one]
  have hF₃_contour : contourGamma c Ψ R₁ 1 F₃ =
      Complex.I • ∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I) := by
    have hU : IsOpen (A.continuousResolventSet ∩ {z : ℂ | z ≠ 0}) :=
      (LinearPMap.isOpen_continuousResolventSet A).inter isOpen_ne
    have hF₃_diff : DifferentiableOn ℂ F₃ (A.continuousResolventSet ∩ {z : ℂ | z ≠ 0}) := by
      have hres_diff : DifferentiableOn ℂ (fun s : ℂ ↦ A.resolvent s x₂) A.continuousResolventSet :=
        (LinearPMap.analyticOnNhd_resolvent A).differentiableOn.clm_apply
          (differentiableOn_const x₂)
      have hscal_diff : DifferentiableOn ℂ
          (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * (s ^ 2)⁻¹) {z : ℂ | z ≠ 0} :=
        (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).differentiableOn.mul
          ((differentiableOn_id.pow 2).inv fun z hz ↦ pow_ne_zero 2 hz)
      exact (hscal_diff.mono Set.inter_subset_right).smul
        (hres_diff.mono Set.inter_subset_left)
    refine contourGamma_eq_vertical hU hF₃_diff hΨ0 (by linarith) ?_ hF₃_ci hF₃_vert ?_ ?_
    · intro z hz1 hz2 _
      have hmin : min (1 : ℝ) (-c * |z.im| ^ Ψ) = -c * |z.im| ^ Ψ :=
        min_eq_right (by nlinarith [show 0 ≤ c * |z.im| ^ Ψ by positivity])
      rw [hmin] at hz2
      have hne0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im, abs_zero] at hz1; linarith
      exact ⟨(resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound hz1 hz2).1, hne0⟩
    · simpa only [Complex.ofReal_one, one_mul] using hF₃_horiz_tend 1 (by norm_num)
    · refine (hF₃_horiz_tend (-1) (by norm_num)).congr' (Eventually.of_forall fun R ↦ ?_)
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 1; push_cast; ring
  have hF₃_vert_eval : (∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) • (S.realOperator t y - y - t • x₁) := by
    let h : ℝ → X := fun u ↦ if 0 ≤ u then Real.exp (-u) • (S.realOperator u y - y - u • x₁) else 0
    have hh_cont : Continuous h := by
      refine Continuous.if_le ?_ continuous_const continuous_const continuous_id fun u hu ↦ ?_
      · exact (Real.continuous_exp.comp continuous_neg).smul
          (((S.continuous_realOperator_apply y).sub continuous_const).sub
            (continuous_id.smul continuous_const))
      · rw [← hu, neg_zero, Real.exp_zero, one_smul, zero_smul, sub_zero,
          S.realOperator_of_nonpos_apply le_rfl y, sub_self]
    have hh_int : Integrable h volume := by
      have h_nonpos : IntegrableOn h (Iic 0) := by
        refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : X)) (Iic 0)).congr_fun
          (fun u hu ↦ ?_) measurableSet_Iic
        rcases lt_or_eq_of_le (mem_Iic.mp hu) with hlt | rfl
        · simp [h, not_le.mpr hlt]
        · simp [h]
      have h_pos : IntegrableOn h (Ioi 0) := by
        have hint1 : IntegrableOn (fun u : ℝ ↦ (M * ‖y‖ + ‖y‖) * Real.exp (-u)) (Ioi 0) := by
          simpa only [neg_one_mul, IntegrableOn, mul_comm (Real.exp _)] using
            (exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul (M * ‖y‖ + ‖y‖)
        have hint2 : IntegrableOn (fun u : ℝ ↦ (2 * ‖x₁‖) * Real.exp (-(1 / 2 : ℝ) * u))
            (Ioi 0) :=
          (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
        refine (hint1.add hint2).mono'
          ((hh_cont.continuousOn).aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
        have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
        have hS_bd : ‖S.realOperator u y‖ ≤ M * ‖y‖ :=
          ((S.realOperator u).le_opNorm y).trans (mul_le_mul_of_nonneg_right
            (by simpa using hb.bound u hu0) (norm_nonneg y))
        have hu_exp : u * Real.exp (-u) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
          have h1 := Real.add_one_le_exp (u / 2)
          have h2 : u ≤ 2 * Real.exp (u / 2) := by linarith
          calc u * Real.exp (-u) ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
        dsimp only [h]
        rw [ite_eq_left hu0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hsub_le : ‖S.realOperator u y - y - u • x₁‖ ≤
            ‖S.realOperator u y‖ + ‖y‖ + ‖u • x₁‖ := by
          have h1 : ‖S.realOperator u y - y - u • x₁‖ ≤
              ‖S.realOperator u y - y‖ + ‖u • x₁‖ := norm_sub_le _ _
          have h2 : ‖S.realOperator u y - y‖ ≤ ‖S.realOperator u y‖ + ‖y‖ := norm_sub_le _ _
          linarith
        calc Real.exp (-u) * ‖S.realOperator u y - y - u • x₁‖
            ≤ Real.exp (-u) * (‖S.realOperator u y‖ + ‖y‖ + ‖u • x₁‖) := by gcongr
          _ ≤ Real.exp (-u) * (M * ‖y‖ + ‖y‖ + u * ‖x₁‖) := by
              gcongr
              rw [norm_smul, Real.norm_of_nonneg hu0]
          _ = (M * ‖y‖ + ‖y‖) * Real.exp (-u) + (u * Real.exp (-u)) * ‖x₁‖ := by ring
          _ ≤ (M * ‖y‖ + ‖y‖) * Real.exp (-u) + (2 * Real.exp (-(1 / 2 : ℝ) * u)) * ‖x₁‖ := by
              gcongr
          _ = (M * ‖y‖ + ‖y‖) * Real.exp (-u) + (2 * ‖x₁‖) * Real.exp (-(1 / 2 : ℝ) * u) := by
              ring
      have h_univ := h_nonpos.union h_pos
      rwa [Iic_union_Ioi, integrableOn_univ] at h_univ
    have hfour_eq : ∀ ξ : ℝ,
        let s : ℂ := (1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
        FourierTransform.fourier h ξ = (s ^ 2)⁻¹ • A.resolvent s x₂ := by
      intro ξ
      set s : ℂ := (1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
      have hs_re : 0 < s.re := by simp [s]
      have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_re; linarith
      have hs_mem : s ∈ A.continuousResolventSet :=
        S.mem_continuousResolventSet_complexGenerator hS hb hs_re
      rw [Real.fourier_real_eq]
      have h_eq_oi : (∫ u : ℝ, Real.fourierChar (-(u * ξ)) • h u) =
          ∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • (S.realOperator u y - y - u • x₁) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun u hu ↦ ?_)]
        · refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
          dsimp only [h]
          rw [ite_eq_left hu0, Circle.smul_def, Real.fourierChar_apply,
            ← Complex.coe_smul (Real.exp (-u)), smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
          congr 2; push_cast [s]; ring
        · rw [Set.mem_Ioi, not_lt] at hu
          rcases lt_or_eq_of_le hu with hlt | rfl
          · simp [h, not_le.mpr hlt]
          · simp [h]
      rw [h_eq_oi]
      have hint_a : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • S.realOperator u y)
          (Ioi 0) := by
        have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • S.realOperator u y) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
            (S.continuous_realOperator_apply y)
        refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul (M * ‖y‖)).mono'
          hcont.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
        have hexp : ‖Complex.exp (-s * (u : ℂ))‖ = Real.exp (-1 * u) := by
          rw [Complex.norm_exp]; congr 1; simp [s]
        have hS_bd : ‖S.realOperator u y‖ ≤ M * ‖y‖ :=
          ((S.realOperator u).le_opNorm y).trans (mul_le_mul_of_nonneg_right
            (by simpa using hb.bound u (mem_Ioi.mp hu).le) (norm_nonneg y))
        rw [norm_smul, hexp, mul_comm (M * ‖y‖) _]
        exact mul_le_mul_of_nonneg_left hS_bd (Real.exp_pos _).le
      have hint_b : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • y) (Ioi 0) := by
        have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • y) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
            continuous_const
        refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul ‖y‖).mono'
          hcont.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ ?_)
        have hexp : ‖Complex.exp (-s * (u : ℂ))‖ = Real.exp (-1 * u) := by
          rw [Complex.norm_exp]; congr 1; simp [s]
        rw [norm_smul, hexp, mul_comm]
      have hint_c : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • (u • x₁)) (Ioi 0) := by
        have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) • (u • x₁)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
            (continuous_id.smul continuous_const)
        refine ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
            (2 * ‖x₁‖)).mono' hcont.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
        have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
        have hexp : ‖Complex.exp (-s * (u : ℂ))‖ = Real.exp (-u) := by
          rw [Complex.norm_exp]; congr 1; simp [s]
        have hu_exp : u * Real.exp (-u) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
          have h1 := Real.add_one_le_exp (u / 2)
          have h2 : u ≤ 2 * Real.exp (u / 2) := by linarith
          calc u * Real.exp (-u) ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
                rw [mul_assoc, ← Real.exp_add]; ring_nf
        rw [norm_smul, hexp, norm_smul, Real.norm_of_nonneg hu0]
        calc Real.exp (-u) * (u * ‖x₁‖) = (u * Real.exp (-u)) * ‖x₁‖ := by ring
          _ ≤ (2 * Real.exp (-(1 / 2 : ℝ) * u)) * ‖x₁‖ := by gcongr
          _ = 2 * ‖x₁‖ * Real.exp (-(1 / 2 : ℝ) * u) := by ring
      have h_res_eq : (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • S.realOperator u y) =
          A.resolvent s y := by
        have hr := (S.resolvent_complexGenerator_apply hS hb hs_re y).symm
        exact (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
          by rw [neg_mul]).symm.trans hr
      have h_b_eq : (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • y) = s⁻¹ • y := by
        have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt
            (fun v : ℝ ↦ (-s⁻¹ * Complex.exp (-s * (v : ℂ))) • y)
            (Complex.exp (-s * (u : ℂ)) • y) u := by
          intro u _
          have h1 : HasDerivAt (fun v : ℝ ↦ -s * (v : ℂ)) (-s) u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
          have h2 := (h1.cexp.const_mul (-s⁻¹)).smul_const y
          refine h2.congr_deriv ?_
          congr 1; field_simp [hs_ne]
        have htend : Tendsto (fun v : ℝ ↦ (-s⁻¹ * Complex.exp (-s * (v : ℂ))) • y) atTop (𝓝 0) := by
          have hcexp : Tendsto (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ))) atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine (Real.tendsto_exp_neg_atTop_nhds_zero).congr fun v ↦ ?_
            rw [Complex.norm_exp]; congr 1; simp [s]
          simpa only [mul_zero, zero_smul] using (hcexp.const_mul (-s⁻¹)).smul_const y
        have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_b htend
        simpa [sub_zero, neg_smul] using hi
      have h_c_eq : (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • (u • x₁)) =
          (s ^ 2)⁻¹ • x₁ := by
        have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt
            (fun v : ℝ ↦ ((-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹) * Complex.exp (-s * (v : ℂ))) • x₁)
            (Complex.exp (-s * (u : ℂ)) • (u • x₁)) u := by
          intro u _
          have h1 : HasDerivAt (fun v : ℝ ↦ -s * (v : ℂ)) (-s) u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
          have h2 : HasDerivAt (fun v : ℝ ↦ -(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹) (-s⁻¹) u := by
            have hof : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
            simpa using ((hof.neg.mul_const s⁻¹).sub_const (s ^ 2)⁻¹)
          have h3 := (h2.mul h1.cexp).smul_const x₁
          refine h3.congr_deriv ?_
          rw [← Complex.coe_smul u x₁, smul_smul]
          congr 1; field_simp [hs_ne]; ring
        have htend : Tendsto (fun v : ℝ ↦
            ((-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹) * Complex.exp (-s * (v : ℂ))) • x₁) atTop (𝓝 0) := by
          have hnorm : Tendsto (fun v : ℝ ↦
              ‖(-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹) * Complex.exp (-s * (v : ℂ))‖) atTop (𝓝 0) := by
            have hz1 : Tendsto (fun v : ℝ ↦ ‖s⁻¹‖ * (v * Real.exp (-v))) atTop (𝓝 0) := by
              simpa only [mul_zero, pow_one] using
                (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ‖s⁻¹‖
            have hz2 : Tendsto (fun v : ℝ ↦ ‖(s ^ 2)⁻¹‖ * Real.exp (-v)) atTop (𝓝 0) := by
              simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ‖(s ^ 2)⁻¹‖
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa only [add_zero] using hz1.add hz2)
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
            have hexp : ‖Complex.exp (-s * (v : ℂ))‖ = Real.exp (-v) := by
              rw [Complex.norm_exp]; congr 1; simp [s]
            rw [norm_mul, hexp]
            have htri : ‖-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹‖ ≤ v * ‖s⁻¹‖ + ‖(s ^ 2)⁻¹‖ := by
              calc ‖-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹‖
                  ≤ ‖(-(v : ℂ)) * s⁻¹‖ + ‖(s ^ 2)⁻¹‖ := norm_sub_le _ _
                _ = v * ‖s⁻¹‖ + ‖(s ^ 2)⁻¹‖ := by
                    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hv]
            calc ‖-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹‖ * Real.exp (-v)
                ≤ (v * ‖s⁻¹‖ + ‖(s ^ 2)⁻¹‖) * Real.exp (-v) :=
                  mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
              _ = ‖s⁻¹‖ * (v * Real.exp (-v)) + ‖(s ^ 2)⁻¹‖ * Real.exp (-v) := by ring
          have hcexp : Tendsto (fun v : ℝ ↦
              (-(v : ℂ) * s⁻¹ - (s ^ 2)⁻¹) * Complex.exp (-s * (v : ℂ))) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
          simpa only [zero_smul] using hcexp.smul_const x₁
        have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_c htend
        simpa [sub_zero, neg_smul] using hi
      have h_split_int : (∫ u in Ioi (0 : ℝ),
            Complex.exp (-s * (u : ℂ)) • (S.realOperator u y - y - u • x₁)) =
          (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • S.realOperator u y) -
            (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • y) -
            (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) • (u • x₁)) := by
        let fa : ℝ → X := fun u ↦ Complex.exp (-s * (u : ℂ)) • S.realOperator u y
        let fb : ℝ → X := fun u ↦ Complex.exp (-s * (u : ℂ)) • y
        let fc : ℝ → X := fun u ↦ Complex.exp (-s * (u : ℂ)) • (u • x₁)
        have hsub : ∀ u : ℝ,
            Complex.exp (-s * (u : ℂ)) • (S.realOperator u y - y - u • x₁) =
              fa u - fb u - fc u := fun u ↦ by
          dsimp only [fa, fb, fc]; simp [smul_sub]
        change ∫ u in Ioi (0 : ℝ),
            Complex.exp (-s * (u : ℂ)) • (S.realOperator u y - y - u • x₁) =
          (∫ u in Ioi (0 : ℝ), fa u) - (∫ u in Ioi (0 : ℝ), fb u) - (∫ u in Ioi (0 : ℝ), fc u)
        rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hsub u]
        exact (integral_sub (hint_a.sub hint_b) hint_c).trans
          (congrArg (· - _) (integral_sub hint_a hint_b))
      rw [h_split_int, h_res_eq, h_b_eq, h_c_eq, hres_split hs_mem hs_ne]
      abel
    have hf_int : Integrable (FourierTransform.fourier h) volume := by
      have harg : Continuous (fun ξ : ℝ ↦ (1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)
      have hcont : Continuous (FourierTransform.fourier h) := by
        refine Continuous.congr ?_ (fun ξ ↦ (hfour_eq ξ).symm)
        have hrc : Continuous (fun ξ : ℝ ↦
            A.resolvent ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x₂) :=
          (continuousOn_univ.mp
            ((LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp harg.continuousOn fun ξ _ ↦
              S.mem_continuousResolventSet_complexGenerator hS hb (by simp))).clm_apply
            continuous_const
        exact ((harg.pow 2).inv₀ fun ξ h0 ↦ pow_ne_zero 2 (fun h1 ↦ by
          have := congrArg Complex.re h1; simp at this) h0).smul hrc
      have hsq_int : Integrable (fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      refine (hsq_int.const_mul (M * ‖x₂‖)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [hfour_eq ξ, norm_smul, norm_inv, norm_pow, Complex.sq_norm]
      have hns : Complex.normSq ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) =
          1 + (2 * Real.pi * ξ) ^ 2 := by
        simpa only [Complex.ofReal_one, one_pow] using
          Complex.normSq_add_mul_I 1 (2 * Real.pi * ξ)
      have hre_pos : (0 : ℝ) < ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by simp
      have hr : ‖A.resolvent ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x₂‖ ≤
          M * ‖x₂‖ :=
        ((A.resolvent _).le_opNorm x₂).trans (mul_le_mul_of_nonneg_right
          (by simpa using S.norm_resolvent_complexGenerator_le hS hb hre_pos)
          (norm_nonneg x₂))
      rw [hns]
      calc (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ *
            ‖A.resolvent ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x₂‖
          ≤ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * (M * ‖x₂‖) := by gcongr
        _ = M * ‖x₂‖ * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by ring
    have hinv_at := congrFun (Continuous.fourierInv_fourier_eq hh_cont hh_int hf_int) t
    rw [Real.fourierInv_eq] at hinv_at
    have hinv_lhs : (∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ t) • FourierTransform.fourier h ξ) =
        (Real.exp (-t) * (2 * Real.pi)⁻¹) • ∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I) := by
      let g : ℝ → X := fun ω ↦
        (Complex.exp ((ω * t : ℝ) * Complex.I) * (((1 : ℂ) + (ω : ℂ) * Complex.I) ^ 2)⁻¹) •
          A.resolvent ((1 : ℂ) + (ω : ℂ) * Complex.I) x₂
      have h1 : (∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ t) • FourierTransform.fourier h ξ) =
          ∫ ξ : ℝ, g (2 * Real.pi * ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [g]
        rw [Circle.smul_def, Real.fourierChar_apply, hfour_eq ξ, smul_smul]
        congr 2
        have hin : inner ℝ ξ t = ξ * t := by
          rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
        rw [hin]; push_cast; ring_nf
      have h2 := MeasureTheory.Measure.integral_comp_mul_left g (2 * Real.pi)
      have h_pos_2pi : 0 < 2 * Real.pi := by positivity
      rw [abs_of_pos (inv_pos.mpr h_pos_2pi)] at h2
      have h3 : (∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I)) = Real.exp t • ∫ ω : ℝ, g ω := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [F₃, g]
        rw [← Complex.coe_smul (Real.exp t), smul_smul, Complex.ofReal_exp, ← mul_assoc,
          ← Complex.exp_add]
        congr 2; push_cast; ring_nf
      rw [h1, h2, h3, smul_smul]
      congr 1
      rw [mul_comm (Real.exp (-t)) _, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one]
    have hh_t : h t = Real.exp (-t) • (S.realOperator t y - y - t • x₁) := ite_eq_left ht.le
    rw [hinv_lhs, hh_t] at hinv_at
    have hmul := congrArg (fun v : X ↦ (2 * Real.pi) • Real.exp t • v) hinv_at
    have hL : (2 * Real.pi) • Real.exp t •
        ((Real.exp (-t) * (2 * Real.pi)⁻¹) • ∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I)) =
        ∫ ω : ℝ, F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I) := by
      rw [smul_smul, smul_smul]
      convert one_smul ℝ _
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      calc (2 * Real.pi * Real.exp t) * (Real.exp (-t) * (2 * Real.pi)⁻¹)
          = (2 * Real.pi * (2 * Real.pi)⁻¹) * (Real.exp t * Real.exp (-t)) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hpi_ne, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = 1 := one_mul 1
    have hR : (2 * Real.pi) • Real.exp t • (Real.exp (-t) • (S.realOperator t y - y - t • x₁)) =
        (2 * Real.pi : ℂ) • (S.realOperator t y - y - t • x₁) := by
      rw [smul_smul, smul_smul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one, ← Complex.coe_smul (2 * Real.pi)]
      push_cast; rfl
    rwa [hL, hR] at hmul
  have hF₃_contour_eval : contourGamma c Ψ R₁ 1 F₃ =
      (2 * (Real.pi : ℂ) * Complex.I) • (S.realOperator t y - y - t • x₁) := by
    rw [hF₃_contour, hF₃_vert_eval, smul_smul]
    congr 1; ring
  have hF₁_contour : contourGamma c Ψ R₁ 1 F₁ = (2 * (Real.pi : ℂ) * Complex.I) • y := by
    let L : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight y
    have hci := contourIntegrable_cexp_div_pow hc_pos hΨ0 hΨ1.le hR₁ one_ne_zero ht 1
    have heq := contourGamma_apply_clm L (by simpa only [pow_one] using hci)
    have hL_eq : (fun z : ℂ ↦ L (Complex.exp (z * (t : ℂ)) * z⁻¹)) = F₁ := rfl
    rw [hL_eq, contourGamma_cexp_div_id hc_pos hΨ0 hΨ1.le hR₁ zero_lt_one ht] at heq
    exact heq.symm.trans (by simp [L])
  have hF₂_contour : contourGamma c Ψ R₁ 1 F₂ =
      (2 * (Real.pi : ℂ) * Complex.I) • (t • x₁) := by
    let L : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight x₁
    have hci := contourIntegrable_cexp_div_pow hc_pos hΨ0 hΨ1.le hR₁ one_ne_zero ht 2
    have heq := contourGamma_apply_clm L hci
    have hL_eq : (fun z : ℂ ↦ L (Complex.exp (z * (t : ℂ)) * (z ^ 2)⁻¹)) = F₂ := rfl
    rw [hL_eq, contourGamma_cexp_div_sq hc_pos hΨ0 hΨ1.le hR₁ zero_lt_one ht] at heq
    refine heq.symm.trans ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [← Complex.coe_smul t x₁, smul_smul]
  have h_res_split_contour :
      contourGamma c Ψ R₁ 1 (fun s : ℂ ↦ S.gevreyResKer hS 0 t s y) =
        contourGamma c Ψ R₁ 1 (fun s : ℂ ↦ F₁ s + F₂ s + F₃ s) := by
    have hbranch : ∀ s : ℂ, s ∈ A.continuousResolventSet → s ≠ 0 →
        S.gevreyResKer hS 0 t s y = F₁ s + F₂ s + F₃ s := by
      intro s hs_mem hs_ne
      dsimp only [gevreyResKer, F₁, F₂, F₃]
      rw [pow_zero, one_mul]
      change Complex.exp (s * ↑t) • A.resolvent s y = _
      rw [hres_split hs_mem hs_ne, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    rw [contourGamma_def, contourGamma_def]
    simp only [Complex.ofReal_one]
    have h1 : ∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS 0 t (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) y =
        ∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          (F₁ (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
           F₂ (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
           F₃ (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
      have hs := (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound (sg_c := 1)
        (sg_im := -1) (by norm_num) (by norm_num) 0 ht le_rfl (mem_Ioi.mp hω)).1
      have hne : ((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith [mem_Ioi.mp hω]
      have hs' : ((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I ∈ A.continuousResolventSet := by
        simpa only [sub_eq_add_neg, neg_mul, Complex.ofReal_neg, one_mul] using hs
      exact congrArg (((((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)) • ·)
        (hbranch _ hs' hne)
    have h2 : ∫ u in (-c * R₁ ^ Ψ)..1, S.gevreyResKer hS 0 t ((u : ℂ) - (R₁ : ℂ) * Complex.I) y =
        ∫ u in (-c * R₁ ^ Ψ)..1,
          F₁ ((u : ℂ) - (R₁ : ℂ) * Complex.I) + F₂ ((u : ℂ) - (R₁ : ℂ) * Complex.I) +
            F₃ ((u : ℂ) - (R₁ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by nlinarith [show 0 ≤ c * R₁ ^ Ψ by positivity])] at hu
      set s : ℂ := (u : ℂ) - (R₁ : ℂ) * Complex.I
      have him : |s.im| = R₁ := by simp [s, abs_of_pos (lt_of_lt_of_le zero_lt_one hR₁)]
      have hre : -(2 * max K 1)⁻¹ * |s.im| ^ Ψ ≤ s.re := by
        rw [him]
        have hsre : s.re = u := by simp [s]
        rw [hsre]
        exact hu.1
      have hs := (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
        (by rw [him]) hre).1
      have hne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im, abs_zero] at him; linarith
      exact hbranch s hs hne
    have h3 : ∫ ω in (-R₁)..R₁, S.gevreyResKer hS 0 t ((1 : ℂ) + (ω : ℂ) * Complex.I) y =
        ∫ ω in (-R₁)..R₁, F₁ ((1 : ℂ) + (ω : ℂ) * Complex.I) +
          F₂ ((1 : ℂ) + (ω : ℂ) * Complex.I) + F₃ ((1 : ℂ) + (ω : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      set s : ℂ := (1 : ℂ) + (ω : ℂ) * Complex.I
      have hs := S.mem_continuousResolventSet_complexGenerator hS hb (by simp [s] : (0 : ℝ) < s.re)
      have hne : s ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [s] at this
      exact hbranch s hs hne
    have h4 : ∫ u in (-c * R₁ ^ Ψ)..1, S.gevreyResKer hS 0 t ((u : ℂ) + (R₁ : ℂ) * Complex.I) y =
        ∫ u in (-c * R₁ ^ Ψ)..1,
          F₁ ((u : ℂ) + (R₁ : ℂ) * Complex.I) + F₂ ((u : ℂ) + (R₁ : ℂ) * Complex.I) +
            F₃ ((u : ℂ) + (R₁ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by nlinarith [show 0 ≤ c * R₁ ^ Ψ by positivity])] at hu
      set s : ℂ := (u : ℂ) + (R₁ : ℂ) * Complex.I
      have him : |s.im| = R₁ := by simp [s, abs_of_pos (lt_of_lt_of_le zero_lt_one hR₁)]
      have hre : -(2 * max K 1)⁻¹ * |s.im| ^ Ψ ≤ s.re := by
        rw [him]
        have hsre : s.re = u := by simp [s]
        rw [hsre]
        exact hu.1
      have hs := (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres hbound
        (by rw [him]) hre).1
      have hne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im, abs_zero] at him; linarith
      exact hbranch s hs hne
    have h5 : ∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS 0 t (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) y =
        ∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          (F₁ (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) +
           F₂ (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) +
           F₃ (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
      have hs := (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres hbound (sg_c := -1)
        (sg_im := 1) (by norm_num) (by norm_num) 0 ht le_rfl (mem_Ioi.mp hω)).1
      have hne : ((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith [mem_Ioi.mp hω]
      have hs' : ((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I ∈ A.continuousResolventSet := by
        simpa only [one_mul] using hs
      exact congrArg (((((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I)) • ·)
        (hbranch _ hs' hne)
    rw [h1, h2, h3, h4, h5]
  have hF₁₂_ci : ContourIntegrable c Ψ R₁ 1 (fun s : ℂ ↦ F₁ s + F₂ s) := by
    rw [ContourIntegrable_def]
    exact ⟨IntegrableOn.congr_fun (hF₁_ci.1.add hF₂_ci.1)
        (fun ω _ ↦ by simp [smul_add]) measurableSet_Ioi,
      hF₁_ci.2.1.add hF₂_ci.2.1, hF₁_ci.2.2.1.add hF₂_ci.2.2.1,
      hF₁_ci.2.2.2.1.add hF₂_ci.2.2.2.1,
      IntegrableOn.congr_fun (hF₁_ci.2.2.2.2.add hF₂_ci.2.2.2.2)
        (fun ω _ ↦ by simp [smul_add]) measurableSet_Ioi⟩
  have hL_eval : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        contourGamma c Ψ R₁ 1 (S.gevreyResKer hS 0 t)) y =
      S.realOperator t y := by
    rw [smul_apply,
      ← ContinuousLinearMap.apply_apply (𝕜 := ℂ) (v := y),
      contourGamma_apply_clm (ContinuousLinearMap.apply ℂ X y) hci0]
    simp only [ContinuousLinearMap.apply_apply]
    rw [h_res_split_contour, contourGamma_add hF₁₂_ci hF₃_ci, contourGamma_add hF₁_ci hF₂_ci,
      hF₁_contour, hF₂_contour, hF₃_contour_eval, ← smul_add, ← smul_add, smul_smul,
      inv_mul_cancel₀ h2pi_ne, one_smul]
    abel
  rw [hL_eval, S.complexLinearOperator_apply hS]
  conv_lhs => rw [← Real.coe_toNNReal t ht.le]
  rw [S.realOperator_coe]

end ContourInversion

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
