module

public import Mathlib.NumberTheory.Chebyshev

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.Multiplicative.SelbergDelange.ComplexKeyhole
import PaperLib.NumberTheory.Multiplicative.SelbergDelange.LogZetaOne
import PaperLib.NumberTheory.SelbergDelange.RieszPerron
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Quantitative Prime Number Theorem with Logarithmic Error

This module proves the quantitative Prime Number Theorem (`PaperLib.exists_abs_theta_sub_le`):
for every $A > 0$, there exists $C > 0$ such that
$|\theta(y) - y| \le C y / (\log y)^A$ for all $y \ge 2$.

The proof uses Perron's formula for the second Riesz mean $R_2(\Lambda; x)$, shifts the contour
into the classical de la Vallée Poussin zero-free region via
`PaperLib.complex_keyhole_hankel_contour_shift`, evaluates the main residue term at $s = 1$ via
Cauchy's integral formula, and recovers $\psi(x)$ and $\theta(x)$ by two steps of elementary
monotone differencing.

## Main declarations

- `PaperLib.exists_abs_theta_sub_le`

## References

- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge, 2006,
  Chapter 6 (The Prime Number Theorem), pp. 166--203. ISBN: 978-0-521-84903-6.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, American Mathematical Society, Providence, RI, 2015,
  Chapter II.4 (The Prime Number Theorem), pp. 244--278. ISBN: 978-0-8218-9854-3.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace PaperLib

private lemma riemannZeta₁_ne_zero_of_riemannZeta_ne_zero' {s : ℂ} (h : riemannZeta s ≠ 0) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [riemannZeta₁_one]; exact one_ne_zero
  · intro h0
    have heq := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at heq
    exact h heq

private lemma hankelSingularityIntegral_one_eq {ρ x : ℝ} {H : ℂ → ℂ} (hρ : 0 < ρ)
    (hx : Real.exp (1 / ρ) < x)
    (hH : DifferentiableOn ℂ H (Metric.closedBall (1 : ℂ) ρ)) :
    Complex.hankelSingularityIntegral ρ H 1 x = H 1 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hL_gt : 1 / ρ < Real.log x := by
    rwa [← Real.log_exp (1 / ρ), Real.log_lt_log_iff (Real.exp_pos _) hx0]
  have hL_pos : 0 < Real.log x := (one_div_pos.mpr hρ).trans hL_gt
  set r : ℝ := (Real.log x)⁻¹ with hr_def
  have hr_pos : 0 < r := inv_pos.mpr hL_pos
  have hr_le : r ≤ ρ := by rw [hr_def, inv_le_comm₀ hL_pos hρ]; exact one_div ρ ▸ hL_gt.le
  rw [Complex.hankelSingularityIntegral_def, ← hr_def]
  have hsin : Complex.sin ((Real.pi : ℂ) * 1) = 0 := by
    rw [mul_one, Complex.sin_pi]
  rw [hsin, zero_div, zero_mul, zero_add]
  have hrpow : (r : ℂ) ^ ((1 : ℂ) - 1) = 1 := by simp
  rw [hrpow]
  let F : ℂ → ℂ := fun s ↦ H s * (x : ℂ) ^ (s - 1)
  have hF_diff : DiffContOnCl ℂ F (Metric.ball (1 : ℂ) r) := by
    have hsub : Metric.closedBall (1 : ℂ) r ⊆ Metric.closedBall (1 : ℂ) ρ :=
      Metric.closedBall_subset_closedBall hr_le
    have hF_on : DifferentiableOn ℂ F (Metric.closedBall (1 : ℂ) r) := by
      refine (hH.mono hsub).mul fun s _ ↦ ?_
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).differentiableWithinAt
    exact ⟨hF_on.mono Metric.ball_subset_closedBall,
      hF_on.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hcauchy := hF_diff.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (Metric.mem_ball_self hr_pos)
  have hF1 : F 1 = H 1 := by simp [F]
  rw [hF1] at hcauchy
  rw [← hcauchy]
  have hcirc_eq : (2 * (Real.pi : ℂ) * I)⁻¹ •
        ∮ z in C((1 : ℂ), r), (z - 1)⁻¹ • F z =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (1 + (r : ℂ) * Complex.exp (I * θ)) := by
    rw [circleIntegral, smul_eq_mul]
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap (1 : ℂ) r) θ • ((circleMap (1 : ℂ) r θ - 1)⁻¹ •
            F (circleMap (1 : ℂ) r θ))) =
        I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (1 + (r : ℂ) * Complex.exp (I * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have hcm : circleMap (1 : ℂ) r θ = 1 + (r : ℂ) * Complex.exp (I * (θ : ℂ)) := by
        simp [circleMap, mul_comm]
      have hcm_sub : circleMap (1 : ℂ) r θ - 1 = (r : ℂ) * Complex.exp (I * (θ : ℂ)) := by
        rw [hcm]; ring
      have hne : (r : ℂ) * Complex.exp (I * (θ : ℂ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      rw [hcm_sub, hcm]
      have hcm0 : circleMap (0 : ℂ) r θ = (r : ℂ) * Complex.exp (I * (θ : ℂ)) := by
        simp [circleMap, mul_comm]
      rw [hcm0]
      have h1 : (r : ℂ) * Complex.exp (I * (θ : ℂ)) * I *
          ((r : ℂ) * Complex.exp (I * (θ : ℂ)))⁻¹ = I := by
        rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
      calc (r : ℂ) * Complex.exp (I * (θ : ℂ)) * I *
            (((r : ℂ) * Complex.exp (I * (θ : ℂ)))⁻¹ * F (1 + (r : ℂ) * Complex.exp (I * (θ : ℂ))))
        _ = ((r : ℂ) * Complex.exp (I * (θ : ℂ)) * I * ((r : ℂ) * Complex.exp (I * (θ : ℂ)))⁻¹) *
            F (1 + (r : ℂ) * Complex.exp (I * (θ : ℂ))) := by ring
        _ = I * F (1 + (r : ℂ) * Complex.exp (I * (θ : ℂ))) := by rw [h1]
    rw [hint_eq]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    field_simp [h2pi, Complex.I_ne_zero]
  rw [hcirc_eq]
  have hper : Function.Periodic (fun θ : ℝ ↦ F (1 + (r : ℂ) * Complex.exp (I * θ)))
      (2 * Real.pi) := fun θ ↦ by
    have hexp : Complex.exp (I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (I * (θ : ℂ)) := by
      rw [show I * ((θ + 2 * Real.pi : ℝ) : ℂ) = I * (θ : ℂ) + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only
    rw [hexp]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [← hshift, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [F]

private lemma norm_prod_three_ge_im {σ t : ℝ} (hσ : 1 / 2 ≤ σ) :
    (1 / 4 + t ^ 2) * max 1 |t| ≤
      ‖(((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) * ((σ : ℂ) + t * I + 2))‖ := by
  have h1 : Real.sqrt (1 / 4 + t ^ 2) ≤ ‖(σ : ℂ) + t * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp [sq]; nlinarith
  have h2 : Real.sqrt (1 / 4 + t ^ 2) ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp [sq]; nlinarith
  have h3 : max 1 |t| ≤ ‖(σ : ℂ) + t * I + 2‖ := by
    refine max_le ?_ ?_
    · have hre : 1 ≤ ((σ : ℂ) + t * I + 2).re := by simp; linarith
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · have him : ((σ : ℂ) + t * I + 2).im = t := by simp
      calc |t| = |((σ : ℂ) + t * I + 2).im| := by rw [him]
        _ ≤ ‖(σ : ℂ) + t * I + 2‖ := Complex.abs_im_le_norm _
  rw [norm_mul, norm_mul]
  calc (1 / 4 + t ^ 2) * max 1 |t|
    _ = (Real.sqrt (1 / 4 + t ^ 2) * Real.sqrt (1 / 4 + t ^ 2)) * max 1 |t| := by
        rw [Real.mul_self_sqrt (by positivity)]
    _ ≤ (‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖) * ‖(σ : ℂ) + t * I + 2‖ := by
        gcongr

private lemma neg_logDeriv_riemannZeta_eq_sub {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hdiffζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hdiff1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  have heq : (fun w : ℂ ↦ (w - 1) * riemannZeta w) =ᶠ[𝓝 s] riemannZeta₁ := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    have hw' : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ hw', one_mul]
  have hld_eq : logDeriv (fun w : ℂ ↦ (w - 1) * riemannZeta w) s = logDeriv riemannZeta₁ s := by
    simp only [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hld : logDeriv riemannZeta₁ s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
    rw [← hld_eq, show (fun w : ℂ ↦ (w - 1) * riemannZeta w) = (fun w : ℂ ↦ w - 1) * riemannZeta
      from rfl, logDeriv_mul s hs1' hζne hdiff1 hdiffζ]
    have hd : logDeriv (fun w : ℂ ↦ w - 1) s = (s - 1)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hd]
  rw [hld]; ring

private lemma perron_tail_norm_le {P : ℝ → ℂ} {M T : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (hP_int : Integrable P)
    (hP_norm : ∀ t : ℝ, ‖P t‖ ≤ M / ((1 / 4 + t ^ 2) * max 1 |t|)) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t)‖ ≤ M / T ^ 2 := by
  have hsplit : (∫ t : ℝ, P t) - (∫ t in -T..T, P t) =
      (∫ t in Set.Ioi T, P t) + (∫ t in Set.Iic (-T), P t) := by
    have hIoc : (∫ t in -T..T, P t) = ∫ t in Set.Ioc (-T) T, P t :=
      intervalIntegral.integral_of_le (by linarith)
    rw [hIoc]
    have hdisj1 : Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2.1
    have hdisj2 : Disjoint (Set.Iic T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2
    have hunion1 : Set.Iic (-T) ∪ Set.Ioc (-T) T = Set.Iic T :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hunion2 : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have h1 : (∫ t : ℝ, P t) = (∫ t in Set.Iic T, P t) + ∫ t in Set.Ioi T, P t := by
      rw [← setIntegral_univ, ← hunion2,
        setIntegral_union hdisj2 measurableSet_Ioi hP_int.integrableOn hP_int.integrableOn]
    have h2 : (∫ t in Set.Iic T, P t) =
        (∫ t in Set.Iic (-T), P t) + ∫ t in Set.Ioc (-T) T, P t := by
      rw [← hunion1, setIntegral_union hdisj1 measurableSet_Ioc
        hP_int.integrableOn hP_int.integrableOn]
    rw [h1, h2]; ring
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hval_inv : ∫ t in Set.Ioi T, t ^ (-(2 : ℝ)) = T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT,
      show -(2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]; ring
  have hdom_pos : IntegrableOn (fun t : ℝ ↦ (M / T) * t ^ (-(2 : ℝ))) (Set.Ioi T) :=
    hint_inv.const_mul _
  have hpos_int : ‖∫ t in Set.Ioi T, P t‖ ≤ M / T ^ 2 := by
    calc ‖∫ t in Set.Ioi T, P t‖
      _ ≤ ∫ t in Set.Ioi T, ‖P t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, (M / T) * t ^ (-(2 : ℝ)) := by
          refine setIntegral_mono_on hP_int.norm.integrableOn hdom_pos measurableSet_Ioi
            fun t ht ↦ ?_
          have ht0 : 0 < t := hT.trans ht
          have htT : T ≤ max 1 |t| := ht.le.trans ((le_abs_self t).trans (le_max_right 1 |t|))
          have hden_ge : t ^ 2 * T ≤ (1 / 4 + t ^ 2) * max 1 |t| := by
            nlinarith only [htT, hT, sq_nonneg t]
          calc ‖P t‖
            _ ≤ M / ((1 / 4 + t ^ 2) * max 1 |t|) := hP_norm t
            _ ≤ M / (t ^ 2 * T) := div_le_div_of_nonneg_left hM (by positivity) hden_ge
            _ = (M / T) * t ^ (-(2 : ℝ)) := by
                rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]; ring
      _ = M / T ^ 2 := by rw [integral_const_mul, hval_inv]; ring
  have hneg_int : ‖∫ t in Set.Iic (-T), P t‖ ≤ M / T ^ 2 := by
    have hneg_eq : ∫ t in Set.Iic (-T), ‖P t‖ = ∫ t in Set.Ici T, ‖P (-t)‖ := by
      have hcomp : ∫ t : ℝ, Set.indicator (Set.Iic (-T)) (fun u ↦ ‖P u‖) (-t) =
          ∫ t : ℝ, Set.indicator (Set.Iic (-T)) (fun u ↦ ‖P u‖) t := by
        simpa using MeasureTheory.Measure.integral_comp_mul_left
          (fun t : ℝ ↦ Set.indicator (Set.Iic (-T)) (fun u ↦ ‖P u‖) t) (-1)
      have hLHS : ∫ t : ℝ, Set.indicator (Set.Iic (-T)) (fun u ↦ ‖P u‖) t =
          ∫ t in Set.Iic (-T), ‖P t‖ :=
        MeasureTheory.integral_indicator measurableSet_Iic
      have hRHS : ∫ t : ℝ, Set.indicator (Set.Iic (-T)) (fun u ↦ ‖P u‖) (-t) =
          ∫ t in Set.Ici T, ‖P (-t)‖ := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : T ≤ t
        · have hmt : -t ∈ Set.Iic (-T) := by simp; linarith
          simp [Set.indicator, ht, hmt]
        · have hmt : -t ∉ Set.Iic (-T) := by simp; linarith
          simp [Set.indicator, ht, hmt]
      linarith [hcomp, hLHS, hRHS]
    have hIci_eq : ∫ t in Set.Ici T, ‖P (-t)‖ = ∫ t in Set.Ioi T, ‖P (-t)‖ :=
      MeasureTheory.integral_Ici_eq_integral_Ioi
    have hPneg_int : IntegrableOn (fun t : ℝ ↦ ‖P (-t)‖) (Set.Ioi T) :=
      (hP_int.norm.comp_neg).integrableOn
    calc ‖∫ t in Set.Iic (-T), P t‖
      _ ≤ ∫ t in Set.Iic (-T), ‖P t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi T, ‖P (-t)‖ := hneg_eq.trans hIci_eq
      _ ≤ ∫ t in Set.Ioi T, (M / T) * t ^ (-(2 : ℝ)) := by
          refine setIntegral_mono_on hPneg_int hdom_pos measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := hT.trans ht
          have h1 := hP_norm (-t)
          simp only [neg_sq, abs_neg] at h1
          have htT : T ≤ max 1 |t| := ht.le.trans ((le_abs_self t).trans (le_max_right 1 |t|))
          have hden_ge : t ^ 2 * T ≤ (1 / 4 + t ^ 2) * max 1 |t| := by
            nlinarith only [htT, hT, sq_nonneg t]
          calc ‖P (-t)‖
            _ ≤ M / ((1 / 4 + t ^ 2) * max 1 |t|) := h1
            _ ≤ M / (t ^ 2 * T) := div_le_div_of_nonneg_left hM (by positivity) hden_ge
            _ = (M / T) * t ^ (-(2 : ℝ)) := by
                rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]; ring
      _ = M / T ^ 2 := by rw [integral_const_mul, hval_inv]; ring
  rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2pi_ge : 2 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Set.Ioi T, P t) + ∫ t in Set.Iic (-T), P t‖
    _ ≤ (2 * Real.pi)⁻¹ * (‖∫ t in Set.Ioi T, P t‖ + ‖∫ t in Set.Iic (-T), P t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (2 * (M / T ^ 2)) := by gcongr; linarith
    _ ≤ (1 / 2) * (2 * (M / T ^ 2)) := by
        gcongr; rw [one_div]; exact inv_anti₀ zero_lt_two h2pi_ge
    _ = M / T ^ 2 := by ring

private lemma perron_R2_contour_bounds {H : ℂ → ℂ} {K x L T ρ c C_r C_ld' : ℝ}
    (hK : 0 < K) (hx1 : 1 < x) (hL_def : L = Real.log x) (hL4 : 4 ≤ L)
    (hlogL1 : 1 ≤ Real.log L) (hlogL2_4L : (Real.log L) ^ 2 ≤ 4 * L)
    (hT_def : T = L ^ (K + 4)) (hT2 : 2 ≤ T) (hρ_pos : 0 < ρ) (h2ρ_lt1 : 2 * ρ < 1)
    (hc_def : c = 1 + 2 / L) (hc_gt1 : 1 < c)
    (hK12_le : (K + 12) * Real.log L ≤ ρ * L)
    (hC_r_pos : 0 < C_r) (hC_ld'_pos : 0 < C_ld')
    (hinv_ρ_le : 1 / ρ ≤ C_r * Real.log L)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)))
    (hg_core : ∀ s : ℂ, 1 - ρ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      ‖H s * (s - 1) ^ (-(1 : ℂ))‖ ≤
        (‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2) / ((1 / 4 + s.im ^ 2) * max 1 |s.im|)) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(1 : ℂ)) * (x : ℂ) ^ (s - 1)
    (∀ sgn : ℝ, |sgn| = 1 →
      ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ σ in (1 - ρ)..c, g ((σ : ℂ) + (sgn * T : ℝ) * I)‖ ≤
        2 * Real.exp 2 * (1 + C_ld') / L ^ K) ∧
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)‖ ≤
      4 * (C_r + C_ld') / L ^ K := by
  intro g
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  constructor
  · intro sgn hsgn
    have hnorm_coeff : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_I, mul_one,
        show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hseg : ∀ σ ∈ Set.uIoc (1 - ρ) c,
        ‖g ((σ : ℂ) + (sgn * T : ℝ) * I)‖ ≤
          4 * Real.exp 2 * (1 + C_ld') * L / T ^ 3 := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      let s : ℂ := (σ : ℂ) + (sgn * T : ℝ) * I
      have hs_re : s.re = σ := by simp [s]
      have hs_im : s.im = sgn * T := by simp [s]
      have hs_abs_im : |s.im| = T := by rw [hs_im, abs_mul, hsgn, one_mul, abs_of_pos hT0]
      have hs_ne1 : s ≠ 1 := by
        intro h; have := congr_arg Complex.im h; rw [hs_im, Complex.one_im] at this
        have : T = 0 := by rw [← hs_abs_im, hs_im, this, abs_zero]
        linarith
      have hs_sub_ge : T ≤ ‖s - 1‖ := by
        calc T = |s.im| := hs_abs_im.symm
          _ = |(s - 1).im| := by simp
          _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      have hcore := hg_core s (by rw [hs_re]; exact hσ.1.le) (by rw [hs_re]; exact hσ.2)
        (by rw [hs_abs_im]) hs_ne1
      have hinv_le : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hpow_le : ‖(x : ℂ) ^ (s - 1)‖ ≤ Real.exp 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre_le : (s - 1).re ≤ 2 / L := by simp [s]; linarith [hσ.2, hc_def]
        calc x ^ (s - 1).re
          _ ≤ x ^ (2 / L) := Real.rpow_le_rpow_of_exponent_le hx1.le hre_le
          _ = Real.exp 2 := by
              rw [Real.rpow_def_of_pos hx0, ← hL_def, mul_div_cancel₀ _ hL0.ne']
      have hden_ge : T ^ 3 ≤ (1 / 4 + s.im ^ 2) * max 1 |s.im| := by
        rw [hs_abs_im]
        have hsq : s.im ^ 2 = T ^ 2 := by rw [← sq_abs, hs_abs_im]
        rw [hsq, max_eq_right (by linarith : 1 ≤ T)]
        nlinarith only [hT0]
      dsimp only [g]
      rw [norm_mul]
      calc ‖H s * (s - 1) ^ (-(1 : ℂ))‖ * ‖(x : ℂ) ^ (s - 1)‖
        _ ≤ ((‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2) /
              ((1 / 4 + s.im ^ 2) * max 1 |s.im|)) * Real.exp 2 :=
            mul_le_mul hcore hpow_le (norm_nonneg _) (by positivity)
        _ ≤ ((1 + C_ld' * (4 * L)) / T ^ 3) * Real.exp 2 := by
            have hnum : ‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2 ≤ 1 + C_ld' * (4 * L) := by
              nlinarith only [hinv_le, hlogL2_4L, hC_ld'_pos]
            gcongr
        _ ≤ (4 * (1 + C_ld') * L / T ^ 3) * Real.exp 2 := by
            gcongr; nlinarith only [hL4, hC_ld'_pos]
        _ = 4 * Real.exp 2 * (1 + C_ld') * L / T ^ 3 := by ring
    have hL_div_T3 : L / T ^ 3 ≤ 1 / L ^ K := by
      have hpow_T3 : T ^ 3 = L ^ (3 * K + 12) := by
        rw [hT_def, ← Real.rpow_natCast (L ^ (K + 4)) 3, ← Real.rpow_mul hL0.le]
        congr 1; push_cast; ring
      rw [hpow_T3, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.rpow_one_add' hL0.le (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hlen : |c - (1 - ρ)| ≤ 2 := by
      have hc_le2 : c ≤ 2 := by
        rw [hc_def]; have : 2 / L ≤ 1 := (div_le_one hL0).mpr (by linarith); linarith
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2pi_ge : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [norm_mul, hnorm_coeff]
    calc (2 * Real.pi)⁻¹ * ‖∫ σ in (1 - ρ)..c, g ((σ : ℂ) + (sgn * T : ℝ) * I)‖
      _ ≤ (2 * Real.pi)⁻¹ * (4 * Real.exp 2 * (1 + C_ld') * L / T ^ 3 * |c - (1 - ρ)|) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_of_norm_le_const hseg) (by positivity)
      _ ≤ (1 / 4) * (4 * Real.exp 2 * (1 + C_ld') * L / T ^ 3 * 2) := by
          gcongr; rw [one_div]; exact inv_anti₀ (by norm_num) h2pi_ge
      _ = 2 * Real.exp 2 * (1 + C_ld') * (L / T ^ 3) := by ring
      _ ≤ 2 * Real.exp 2 * (1 + C_ld') * (1 / L ^ K) := by gcongr
      _ = 2 * Real.exp 2 * (1 + C_ld') / L ^ K := by ring
  · have hpow_left : ∀ t : ℝ, ‖(x : ℂ) ^ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1)‖ ≤
        L ^ (-(K + 12)) := by
      intro t
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : ((((1 - ρ : ℝ) : ℂ) + t * I) - 1).re = -ρ := by simp
      rw [hre, Real.rpow_def_of_pos hx0, ← hL_def, Real.rpow_def_of_pos hL0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hg_left : ∀ t ∈ Set.Icc (-T) T,
        ‖g (((1 - ρ : ℝ) : ℂ) + t * I)‖ ≤
          (4 * (C_r + C_ld') * L * L ^ (-(K + 12))) * (1 / 4 + t ^ 2)⁻¹ := by
      intro t ht
      let s : ℂ := ((1 - ρ : ℝ) : ℂ) + t * I
      have hs_re : s.re = 1 - ρ := by simp [s]
      have hs_im : s.im = t := by simp [s]
      have hs_abs_im : |s.im| ≤ T := by rw [hs_im]; exact abs_le.mpr ht
      have hs_ne1 : s ≠ 1 := by
        intro h; have := congr_arg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
      have hs_sub_ge : ρ ≤ ‖s - 1‖ := by
        have hre : (s - 1).re = -ρ := by simp [s]
        calc ρ = |(s - 1).re| := by rw [hre, abs_neg, abs_of_pos hρ_pos]
          _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
      have hinv_le : ‖s - 1‖⁻¹ ≤ C_r * Real.log L :=
        (inv_anti₀ hρ_pos hs_sub_ge).trans (by simpa [one_div] using hinv_ρ_le)
      have hcore := hg_core s (by rw [hs_re]) (by rw [hs_re]; linarith) hs_abs_im hs_ne1
      have hlogL_le : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL1]
      have hnum : ‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2 ≤ 4 * (C_r + C_ld') * L := by
        calc ‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2
          _ ≤ C_r * (Real.log L) ^ 2 + C_ld' * (Real.log L) ^ 2 := by
              nlinarith only [hinv_le, hlogL_le, hC_r_pos]
          _ = (C_r + C_ld') * (Real.log L) ^ 2 := by ring
          _ ≤ (C_r + C_ld') * (4 * L) := by gcongr
          _ = 4 * (C_r + C_ld') * L := by ring
      have hden_ge : 1 / 4 + t ^ 2 ≤ (1 / 4 + s.im ^ 2) * max 1 |s.im| := by
        rw [hs_im]; nlinarith only [le_max_left (1 : ℝ) |t|, sq_nonneg t]
      dsimp only [g]
      rw [norm_mul]
      calc ‖H s * (s - 1) ^ (-(1 : ℂ))‖ * ‖(x : ℂ) ^ (s - 1)‖
        _ ≤ ((‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2) /
              ((1 / 4 + s.im ^ 2) * max 1 |s.im|)) * L ^ (-(K + 12)) :=
            mul_le_mul hcore (hpow_left t) (norm_nonneg _) (by positivity)
        _ ≤ (4 * (C_r + C_ld') * L / (1 / 4 + t ^ 2)) * L ^ (-(K + 12)) := by gcongr
        _ = (4 * (C_r + C_ld') * L * L ^ (-(K + 12))) * (1 / 4 + t ^ 2)⁻¹ := by ring
    have hg_cont : ContinuousOn (fun t : ℝ ↦ g (((1 - ρ : ℝ) : ℂ) + t * I)) (Set.Icc (-T) T) := by
      have hH_c : ContinuousOn (fun t : ℝ ↦ H (((1 - ρ : ℝ) : ℂ) + t * I)) (Set.Icc (-T) T) :=
        hH_diff.continuousOn.comp (by fun_prop) fun t ht ↦
          ⟨⟨by simp; linarith, by simp; linarith⟩,
           ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩⟩
      have hpow1_c : ContinuousOn (fun t : ℝ ↦ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1) ^ (-(1 : ℂ)))
          (Set.Icc (-T) T) := by
        refine ContinuousOn.congr (f := fun t : ℝ ↦ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1)⁻¹) ?_
          fun t _ ↦ by rw [Complex.cpow_neg_one]
        refine ContinuousOn.inv₀ (by fun_prop) fun t _ ↦ ?_
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hpow2_c : ContinuousOn (fun t : ℝ ↦ (x : ℂ) ^ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1))
          (Set.Icc (-T) T) :=
        (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
      exact (hH_c.mul hpow1_c).mul hpow2_c
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 + t ^ 2)⁻¹) volume (-T) T :=
      (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _
    have hbound_int : ∫ t in -T..T, (1 / 4 + t ^ 2)⁻¹ ≤ 2 * Real.pi := by
      have h_all : Integrable (fun t : ℝ ↦ (1 / 4 + t ^ 2)⁻¹) := by
        have h2 : Integrable (fun t : ℝ ↦ (1 + (2 * t) ^ 2)⁻¹) := by
          simpa using integrable_inv_one_add_sq.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
        refine (h2.const_mul 4).congr (Eventually.of_forall fun t ↦ ?_)
        have hp1 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
        have hp2 : (0 : ℝ) < 1 + (2 * t) ^ 2 := by positivity
        field_simp [hp1.ne', hp2.ne']; ring
      have h_val : ∫ t : ℝ, (1 / 4 + t ^ 2)⁻¹ = 2 * Real.pi := by
        have hcomp : ∫ t : ℝ, (1 + (2 * t) ^ 2)⁻¹ = Real.pi / 2 := by
          rw [MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) 2,
            integral_univ_inv_one_add_sq, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
            smul_eq_mul]
          ring
        have heq : (fun t : ℝ ↦ (1 / 4 + t ^ 2)⁻¹) = fun t : ℝ ↦ 4 * (1 + (2 * t) ^ 2)⁻¹ := by
          ext t
          have hp1 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
          have hp2 : (0 : ℝ) < 1 + (2 * t) ^ 2 := by positivity
          field_simp [hp1.ne', hp2.ne']; ring
        rw [heq, integral_const_mul, hcomp]; ring
      rw [intervalIntegral.integral_of_le (by linarith), ← h_val]
      exact setIntegral_le_integral h_all (Eventually.of_forall fun t ↦ by positivity)
    have hL_pow_le : L * L ^ (-(K + 12)) ≤ 1 / L ^ K := by
      rw [one_div, ← Real.rpow_neg hL0.le,
        show L * L ^ (-(K + 12)) = L ^ (1 : ℝ) * L ^ (-(K + 12)) by rw [Real.rpow_one],
        ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)‖
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in -T..T, ‖g (((1 - ρ : ℝ) : ℂ) + t * I)‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith))
            (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * ∫ t in -T..T,
            (4 * (C_r + C_ld') * L * L ^ (-(K + 12))) * (1 / 4 + t ^ 2)⁻¹ := by
          gcongr
          exact intervalIntegral.integral_mono_on (by linarith)
            (hg_cont.norm.intervalIntegrable_of_Icc (by linarith))
            (hint_inv.const_mul _) hg_left
      _ = (2 * Real.pi)⁻¹ * ((4 * (C_r + C_ld') * L * L ^ (-(K + 12))) *
            ∫ t in -T..T, (1 / 4 + t ^ 2)⁻¹) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ (2 * Real.pi)⁻¹ * ((4 * (C_r + C_ld') * L * L ^ (-(K + 12))) * (2 * Real.pi)) := by
          gcongr
      _ = 4 * (C_r + C_ld') * (L * L ^ (-(K + 12))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ 4 * (C_r + C_ld') * (1 / L ^ K) := by gcongr
      _ = 4 * (C_r + C_ld') / L ^ K := by ring

private lemma exists_R2_vonMangoldt_asymp (K : ℝ) (hK : 0 < K) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x - x ^ 3 / 6| ≤
        C * x ^ 3 / (Real.log x) ^ K := by
  obtain ⟨ρ₀, c₀, hρ₀, hρ₀_le, hc₀, hbox, hstrip⟩ := exists_riemannZeta_zeroFree_params
  obtain ⟨C_ld, hC_ld_pos, hld⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_logDeriv_riemannZeta₁_bound_of_zeroFree
  let Λc : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  let H : ℂ → ℂ := fun s ↦
    (1 - (s - 1) * logDeriv riemannZeta₁ s) / (s * (s + 1) * (s + 2))
  have h_ev1 : ∀ᶠ L : ℝ in atTop,
      2 ≤ L ^ (K + 4) ∧
      Real.log (L ^ (K + 4) + 5) ≤ (K + 6) * Real.log L ∧
      4 / L < min (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) ∧
      (K + 12) * Real.log L ≤ min (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) * L ∧
      4 ≤ L ∧ 1 ≤ Real.log L := by
    have hlog_pow : Tendsto (fun L : ℝ ↦ Real.log L / L ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hlog2_div : Tendsto (fun L : ℝ ↦ (Real.log L) ^ 2 / L) atTop (𝓝 0) := by
      have hsq : Tendsto (fun L : ℝ ↦ (Real.log L / L ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using hlog_pow.pow 2
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [div_pow, ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hL.le]
      norm_num
    have hlog_div : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL; simp [Real.rpow_one])
    have h_l1 : ∀ᶠ L : ℝ in atTop, 4 ≤ L := eventually_ge_atTop 4
    have h_l2 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    have h_l3 : ∀ᶠ L : ℝ in atTop, 2 ≤ L ^ (K + 4) :=
      (tendsto_rpow_atTop (by positivity : 0 < K + 4)).eventually (eventually_ge_atTop 2)
    have h_l4 : ∀ᶠ L : ℝ in atTop, Real.log (L ^ (K + 4) + 5) ≤ (K + 6) * Real.log L := by
      filter_upwards [eventually_ge_atTop (5 : ℝ), h_l2] with L hL hlog1
      have h5 : L ^ (K + 4) + 5 ≤ L ^ (K + 6) := by
        have hL1 : 1 ≤ L := by linarith
        have h2 : L ^ (K + 4) * L ^ (2 : ℝ) = L ^ (K + 6) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        have hL2 : 25 ≤ L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
        have hpow1 : 1 ≤ L ^ (K + 4) := Real.one_le_rpow hL1 (by positivity)
        have h3 : 5 ≤ L ^ (K + 4) * (L ^ (2 : ℝ) - 1) := by
          calc (5 : ℝ) ≤ 1 * 24 := by norm_num
            _ ≤ L ^ (K + 4) * (L ^ (2 : ℝ) - 1) :=
                mul_le_mul hpow1 (by linarith) (by norm_num) (by linarith)
        linarith
      calc Real.log (L ^ (K + 4) + 5)
        _ ≤ Real.log (L ^ (K + 6)) := Real.log_le_log (by positivity) h5
        _ = (K + 6) * Real.log L := Real.log_rpow (by linarith) _
    have h_l5 : ∀ᶠ L : ℝ in atTop,
        4 / L < min (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) := by
      have ha : ∀ᶠ L : ℝ in atTop, 4 / L < ρ₀ / 2 := by
        filter_upwards [eventually_gt_atTop (8 / ρ₀)] with L hL
        have hL0 : 0 < L := lt_trans (by positivity) hL
        rw [div_lt_iff₀ hL0]; have := (div_lt_iff₀ hρ₀).mp hL; linarith
      have hb : ∀ᶠ L : ℝ in atTop, Real.log L / L < c₀ / (4 * (K + 6)) :=
        hlog_div.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [ha, hb, h_l1, h_l2] with L hLa hLb hL4 hlog1
      refine lt_min hLa ?_
      have h1 : 4 * (K + 6) * Real.log L < c₀ * L := by
        have hL0 : 0 < L := by linarith
        have := mul_lt_mul_of_pos_right hLb (by positivity : 0 < 4 * (K + 6) * L)
        field_simp [hL0.ne'] at this
        linarith
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      linarith
    have h_l6 : ∀ᶠ L : ℝ in atTop,
        (K + 12) * Real.log L ≤ min (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) * L := by
      have ha : ∀ᶠ L : ℝ in atTop, Real.log L / L ≤ (ρ₀ / 2) / (K + 12) :=
        hlog_div.eventually (Iic_mem_nhds (by positivity))
      have hb : ∀ᶠ L : ℝ in atTop, (Real.log L) ^ 2 / L ≤ c₀ / ((K + 6) * (K + 12)) :=
        hlog2_div.eventually (Iic_mem_nhds (by positivity))
      filter_upwards [ha, hb, h_l1, h_l2] with L hLa hLb hL4 hlog1
      have hL0 : 0 < L := by linarith
      rw [min_mul_of_nonneg _ _ hL0.le]
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_right hLa (by positivity : 0 ≤ (K + 12) * L)
        field_simp [hL0.ne'] at this; linarith
      · have := mul_le_mul_of_nonneg_right hLb (by positivity : 0 ≤ (K + 6) * (K + 12) * L)
        have hpos : (0 : ℝ) < (K + 6) * Real.log L := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        have hsq : (Real.log L) ^ 2 / L * ((K + 6) * (K + 12) * L) =
            (K + 6) * (K + 12) * (Real.log L) ^ 2 := by field_simp [hL0.ne']
        have hrhs : c₀ / ((K + 6) * (K + 12)) * ((K + 6) * (K + 12) * L) = c₀ * L := by
          field_simp
        rw [hsq, hrhs] at this
        nlinarith [sq (Real.log L)]
    filter_upwards [h_l1, h_l2, h_l3, h_l4, h_l5, h_l6] with L h1 h2 h3 h4 h5 h6
    exact ⟨h3, h4, h5, h6, h1, h2⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h_ev1
  have hlogDeriv_box : ContinuousOn (fun σ : ℝ ↦ ‖logDeriv riemannZeta₁ (σ : ℂ)‖)
      (Set.Icc 1 2) := by
    have hdiff_box : DifferentiableOn ℂ (logDeriv riemannZeta₁)
        (Set.Ioo (1 - 2 * ρ₀) (5 / 2) ×ℂ Set.Ioo (-3) 3) := by
      intro w hw
      have hne : riemannZeta₁ w ≠ 0 := hbox w hw
      have hhd : DifferentiableAt ℂ (deriv riemannZeta₁) w :=
        (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
          w (Set.mem_univ w)).deriv.differentiableAt
      have heq : logDeriv riemannZeta₁ = fun z ↦ deriv riemannZeta₁ z / riemannZeta₁ z := by
        ext z; rw [logDeriv_apply]
      rw [heq]
      exact (hhd.div differentiable_riemannZeta₁.differentiableAt hne).differentiableWithinAt
    refine (hdiff_box.continuousOn.comp Complex.continuous_ofReal.continuousOn fun σ hσ ↦ ?_).norm
    exact ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩, ⟨by simp, by simp⟩⟩
  obtain ⟨M₁_raw, hM₁_raw⟩ := isCompact_Icc.bddAbove_image hlogDeriv_box
  let M₁ : ℝ := max M₁_raw 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_bd : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ‖logDeriv riemannZeta₁ (σ : ℂ)‖ ≤ M₁ := fun σ hσ ↦
    (hM₁_raw ⟨σ, hσ, rfl⟩).trans (le_max_left _ _)
  let C_r : ℝ := max (2 / ρ₀) ((K + 6) / c₀)
  have hC_r_pos : 0 < C_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCr_ge : 1 ≤ C_r := by
    have : 1 ≤ 2 / ρ₀ := by rw [one_le_div hρ₀]; linarith
    exact this.trans (le_max_left _ _)
  let C_ld' : ℝ := C_ld * (K + 6 + Real.log C_r + 2) * C_r
  have hC_ld'_pos : 0 < C_ld' := by
    have hlogCr : 0 ≤ Real.log C_r := Real.log_nonneg hCr_ge
    positivity
  let C_err : ℝ :=
    Real.exp 2 * (1 + M₁) +
    4 * Real.exp 2 * (1 + C_ld') +
    4 * (C_r + C_ld')
  have hC_err_pos : 0 < C_err := by positivity
  let X₀ : ℝ := max 2 (Real.exp (max L₀ 4))
  refine ⟨X₀, le_max_left _ _, C_err, hC_err_pos, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL_def
  have hL_ge_max : max L₀ 4 ≤ L := by
    have hle : Real.exp (max L₀ 4) ≤ x := (le_max_right _ _).trans hx
    rw [hL_def, ← Real.log_exp (max L₀ 4)]
    exact Real.log_le_log (Real.exp_pos _) hle
  have hL_ge_L₀ : L₀ ≤ L := (le_max_left _ _).trans hL_ge_max
  obtain ⟨hT2, hlogT5, h4L_lt, hK12_le, hL4, hlogL1⟩ := hL₀ L hL_ge_L₀
  have hL0 : 0 < L := by linarith
  set T : ℝ := L ^ (K + 4) with hT_def
  set ρ : ℝ := min (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) with hρ_def
  set r : ℝ := L⁻¹ with hr_def
  set c : ℝ := 1 + 2 / L with hc_def
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hr0 : 0 < r := inv_pos.mpr hL0
  have hρ_pos : 0 < ρ := lt_trans (by positivity) h4L_lt
  have hρ_le_half : ρ ≤ ρ₀ / 2 := min_le_left _ _
  have h2ρ_lt1 : 2 * ρ < 1 := by linarith
  have h2r_lt_ρ : 2 * r < ρ := by
    have : 2 * r < 4 / L := by rw [hr_def, show 2 * L⁻¹ = 2 / L by ring]; gcongr; norm_num
    exact this.trans h4L_lt
  have hc1 : 1 + r < c := by
    have hr1 : L⁻¹ = 1 / L := (one_div L).symm
    rw [hr_def, hc_def, hr1]; gcongr; norm_num
  have hc_gt1 : 1 < c := by linarith
  have hc_le2 : c ≤ 2 := by
    rw [hc_def]; have : 2 / L ≤ 1 := (div_le_one hL0).mpr (by linarith); linarith
  have hc_lt52 : c < 5 / 2 := by linarith
  have hlogL2_4L : (Real.log L) ^ 2 ≤ 4 * L := by
    have h2 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL0)).trans (by linarith)
    rw [Real.log_sqrt hL0.le] at h2
    have h3 : Real.log L ≤ 2 * Real.sqrt L := by linarith
    have hsq : (Real.log L) ^ 2 ≤ (2 * Real.sqrt L) ^ 2 := sq_le_sq' (by linarith) h3
    rwa [mul_pow, Real.sq_sqrt hL0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  set r_T : ℝ := min (ρ₀ / 2) (c₀ / Real.log (T + 5)) with hrT_def
  have hlogT5_pos : 0 < Real.log (T + 5) := Real.log_pos (by linarith)
  have hρ_le_rT : ρ ≤ r_T := min_le_min le_rfl (div_le_div_of_nonneg_left hc₀.le hlogT5_pos hlogT5)
  have hrT_pos : 0 < r_T := hρ_pos.trans_le hρ_le_rT
  have hzf_T : ∀ w ∈ Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2),
      riemannZeta₁ w ≠ 0 := hstrip T (by linarith)
  have hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) := by
    intro w hw
    have hw_big : w ∈ Set.Ioo (1 - 4 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 2)) (T + 2) :=
      ⟨⟨by linarith [hw.1.1], hw.1.2⟩, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
    have hne : riemannZeta₁ w ≠ 0 := hzf_T w hw_big
    have hre_pos : 0 < w.re := by linarith [hw.1.1]
    have hden_ne : w * (w + 1) * (w + 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;>
        (have := congr_arg Complex.re h; simp at this; linarith)
    have hld_diff : DifferentiableAt ℂ (logDeriv riemannZeta₁) w := by
      have heq : logDeriv riemannZeta₁ = fun z ↦ deriv riemannZeta₁ z / riemannZeta₁ z := by
        ext z; rw [logDeriv_apply]
      rw [heq]
      have hhd : DifferentiableAt ℂ (deriv riemannZeta₁) w :=
        (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
          w (Set.mem_univ w)).deriv.differentiableAt
      exact hhd.div differentiable_riemannZeta₁.differentiableAt hne
    have hnum_diff : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (z - 1) * logDeriv riemannZeta₁ z) w :=
      (differentiableAt_const 1).sub
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul hld_diff)
    have hden_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1) * (z + 2)) w := by fun_prop
    exact (hnum_diff.div hden_diff hden_ne).differentiableWithinAt
  have hinv_ρ_le : 1 / ρ ≤ C_r * Real.log L := by
    rw [div_le_iff₀ hρ_pos]
    rcases min_cases (ρ₀ / 2) (c₀ / ((K + 6) * Real.log L)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hρ_def, hmin]
      have h1 : 2 / ρ₀ ≤ C_r := le_max_left _ _
      have h2 : (2 / ρ₀) * (ρ₀ / 2) = 1 := by field_simp [hρ₀.ne']
      have h3 : 2 / ρ₀ ≤ C_r * Real.log L := by nlinarith only [h1, hlogL1, hC_r_pos]
      nlinarith only [h2, h3, hρ₀]
    · rw [hρ_def, hmin]
      have h1 : (K + 6) / c₀ ≤ C_r := le_max_right _ _
      have h2 : ((K + 6) / c₀) * Real.log L * (c₀ / ((K + 6) * Real.log L)) = 1 := by
        have hpos : (0 : ℝ) < (K + 6) * Real.log L := by positivity
        field_simp [hc₀.ne', hpos.ne']
      have h4 := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ Real.log L * (c₀ / ((K + 6) * Real.log L)))
      linarith only [h2, h4]
  have hld_rect : ∀ s : ℂ, 1 - ρ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖logDeriv riemannZeta₁ s‖ ≤ C_ld' * (Real.log L) ^ 2 := by
    intro s hs_lo hs_hi hs_im
    have hs_rT : 1 - r_T ≤ s.re := by linarith only [hs_lo, hρ_le_rT]
    have hrT_le : r_T ≤ 1 / 20 := (min_le_left _ _).trans (by linarith only [hρ₀_le])
    have hbound := hld (r := r_T) (T := T) hrT_pos hrT_le (by linarith only [hT2])
      (fun w hw_re hw_im ↦ by
        by_cases hw52 : w.re < 5 / 2
        · exact hzf_T w ⟨⟨by linarith only [hw_re, hrT_pos], hw52⟩,
            ⟨by linarith only [(abs_le.mp hw_im).1], by linarith only [(abs_le.mp hw_im).2]⟩⟩
        · exact riemannZeta₁_ne_zero_of_riemannZeta_ne_zero'
            (riemannZeta_ne_zero_of_one_lt_re (by linarith only [hw52]))) s hs_rT hs_hi hs_im
    have hinv_rT : 1 / r_T ≤ C_r * Real.log L :=
      (one_div_le_one_div_of_le hρ_pos hρ_le_rT).trans hinv_ρ_le
    have hlog_num : Real.log ((T + 4) / r_T) + 1 ≤ (K + 6 + Real.log C_r + 2) * Real.log L := by
      have h1 : (T + 4) / r_T ≤ (T + 5) * (C_r * Real.log L) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by linarith only [hT2]) (by simpa [one_div] using hinv_rT)
          (inv_nonneg.mpr hrT_pos.le) (by linarith only [hT2])
      have h2 : Real.log ((T + 4) / r_T) ≤
          Real.log (T + 5) + Real.log C_r + Real.log (Real.log L) := by
        calc Real.log ((T + 4) / r_T)
          _ ≤ Real.log ((T + 5) * (C_r * Real.log L)) := Real.log_le_log (by positivity) h1
          _ = Real.log (T + 5) + Real.log (C_r * Real.log L) :=
              Real.log_mul (by linarith only [hT2]) (by positivity)
          _ = Real.log (T + 5) + (Real.log C_r + Real.log (Real.log L)) := by
              rw [Real.log_mul hC_r_pos.ne' (by linarith only [hlogL1])]
          _ = Real.log (T + 5) + Real.log C_r + Real.log (Real.log L) := by ring
      have h3 : Real.log (Real.log L) ≤ Real.log L :=
        (Real.log_le_sub_one_of_pos (by linarith only [hlogL1])).trans (by linarith only [hlogL1])
      have hlogCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr_ge
      nlinarith only [h2, h3, hlogT5, hlogCr_nn, hlogL1]
    have hlogCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr_ge
    calc ‖logDeriv riemannZeta₁ s‖
      _ ≤ C_ld * (Real.log ((T + 4) / r_T) + 1) / r_T := hbound
      _ = C_ld * (Real.log ((T + 4) / r_T) + 1) * (1 / r_T) := by ring
      _ ≤ C_ld * ((K + 6 + Real.log C_r + 2) * Real.log L) * (C_r * Real.log L) := by
          have hpos1 : 0 ≤ Real.log ((T + 4) / r_T) + 1 := by
            have hge : 1 ≤ (T + 4) / r_T := (one_le_div hrT_pos).mpr (by linarith)
            linarith [Real.log_nonneg hge]
          gcongr
      _ = C_ld' * (Real.log L) ^ 2 := by dsimp only [C_ld']; ring
  have hΛ_summ : LSeriesSummable Λc (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc_gt1)
  have hperron := rieszMeanC_eq_perronIntegral (k := 2) (by norm_num) hc_gt1 hΛ_summ hx0
  have hR2_real : rieszMeanC Λc 2 x =
      (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x : ℂ) := by
    apply Complex.ext
    · rw [rieszMeanC_re]; rfl
    · rw [rieszMeanC_im, Complex.ofReal_im]
      have hzero : (fun n : ℕ ↦ (Λc n).im) = fun _ ↦ (0 : ℝ) := by ext n; simp [Λc]
      rw [hzero]
      have hR0 : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y →
          ArithmeticFunction.rieszMean (fun _ ↦ (0 : ℝ)) k y = 0 := by
        intro k
        induction k with
        | zero => intro y _; simp [ArithmeticFunction.rieszMean_zero]
        | succ k ih =>
          intro y hy
          rw [ArithmeticFunction.rieszMean_succ]
          have hcongr : ∀ t ∈ Set.uIoc 0 y,
              ArithmeticFunction.rieszMean (fun _ ↦ (0 : ℝ)) k t = 0 := by
            intro t ht; rw [Set.uIoc_of_le hy] at ht; exact ih t ht.1.le
          rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
            intervalIntegral.integral_zero]
      exact hR0 2 x hx0.le
  have hL_bd : ∀ t : ℝ, ‖LSeries Λc ((c : ℂ) + t * I)‖ ≤ (1 + M₁) * L := by
    intro t
    have hnorm_sum : ‖LSeries Λc ((c : ℂ) + t * I)‖ ≤
        ∑' n : ℕ, ‖LSeries.term Λc (c : ℂ) n‖ := by
      calc ‖LSeries Λc ((c : ℂ) + t * I)‖
        _ ≤ ∑' n : ℕ, ‖LSeries.term Λc ((c : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (hΛ_summ.of_re_le_re (by simp)).norm
        _ ≤ ∑' n : ℕ, ‖LSeries.term Λc (c : ℂ) n‖ :=
            Summable.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re Λc (by simp) n)
              (hΛ_summ.of_re_le_re (by simp)).norm hΛ_summ.norm
    have htsum_eq : ∑' n : ℕ, ‖LSeries.term Λc (c : ℂ) n‖ =
        (-logDeriv riemannZeta (c : ℂ)).re := by
      have hhas := MeasureTheory.PolynomialSiegelWalfisz.hasSum_re_vonMangoldt hc_gt1
      rw [← hhas.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
    have hre_le : (-logDeriv riemannZeta (c : ℂ)).re ≤ (1 + M₁) * L := by
      rw [neg_logDeriv_riemannZeta_eq_sub (by simpa using hc_gt1)]
      have h1 : (((c : ℂ) - 1)⁻¹ - logDeriv riemannZeta₁ (c : ℂ)).re ≤
          ‖((c : ℂ) - 1)⁻¹ - logDeriv riemannZeta₁ (c : ℂ)‖ := Complex.re_le_norm _
      have h2 : ‖((c : ℂ) - 1)⁻¹‖ = L / 2 := by
        rw [norm_inv, show (c : ℂ) - 1 = ((2 / L : ℝ) : ℂ) by rw [hc_def]; push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_div]
      have h3 : ‖logDeriv riemannZeta₁ (c : ℂ)‖ ≤ M₁ :=
        hM₁_bd c ⟨hc_gt1.le, hc_le2⟩
      have htri := norm_sub_le ((c : ℂ) - 1)⁻¹ (logDeriv riemannZeta₁ (c : ℂ))
      nlinarith only [h1, h2, h3, htri, hL4, hM₁_pos]
    exact hnorm_sum.trans (htsum_eq ▸ hre_le)
  let P : ℝ → ℂ := fun t ↦
    LSeries Λc ((c : ℂ) + t * I) * (x : ℂ) ^ (((c : ℂ) + t * I) + 2) /
      (∏ j ∈ Finset.range 3, (((c : ℂ) + t * I) + (j : ℂ)))
  let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(1 : ℂ)) * (x : ℂ) ^ (s - 1)
  have hP_eq_g : ∀ t : ℝ, P t = (x : ℂ) ^ 3 * g ((c : ℂ) + t * I) := by
    intro t
    let s : ℂ := (c : ℂ) + t * I
    have hs1 : 1 < s.re := by simp [s, hc_gt1]
    have hs_ne1 : s - 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [s] at this; linarith
    have hprod3 : ∏ j ∈ Finset.range 3, (s + (j : ℂ)) = s * (s + 1) * (s + 2) := by
      simp [Finset.prod_range_succ]
    have hpow : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ 3 * (x : ℂ) ^ (s - 1) := by
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      rw [show (x : ℂ) ^ 3 = (x : ℂ) ^ ((3 : ℂ)) by norm_cast,
        ← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    have hL_eq : LSeries Λc s = (1 - (s - 1) * logDeriv riemannZeta₁ s) * (s - 1)⁻¹ := by
      rw [← MeasureTheory.PolynomialSiegelWalfisz.neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt
        hs1, neg_logDeriv_riemannZeta_eq_sub hs1]
      field_simp [hs_ne1]
    have hcpow_neg1 : (s - 1) ^ (-(1 : ℂ)) = (s - 1)⁻¹ := by rw [Complex.cpow_neg_one]
    dsimp only [P, g, H]
    change LSeries Λc s * (x : ℂ) ^ (s + 2) / (∏ j ∈ Finset.range 3, (s + (j : ℂ))) =
      (x : ℂ) ^ 3 * ((1 - (s - 1) * logDeriv riemannZeta₁ s) / (s * (s + 1) * (s + 2)) *
        (s - 1) ^ (-(1 : ℂ)) * (x : ℂ) ^ (s - 1))
    rw [hprod3, hpow, hL_eq, hcpow_neg1]
    ring
  have hP_norm : ∀ t : ℝ, ‖P t‖ ≤ (1 + M₁) * L * (x ^ 3 * Real.exp 2) /
      ((1 / 4 + t ^ 2) * max 1 |t|) := by
    intro t
    have hprod3 : ∏ j ∈ Finset.range 3, (((c : ℂ) + t * I) + (j : ℂ)) =
        ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I + 2) := by
      simp [Finset.prod_range_succ]
    have hden : (1 / 4 + t ^ 2) * max 1 |t| ≤
        ‖∏ j ∈ Finset.range 3, (((c : ℂ) + t * I) + (j : ℂ))‖ := by
      rw [hprod3]; exact norm_prod_three_ge_im (by linarith)
    have hpow_norm : ‖(x : ℂ) ^ (((c : ℂ) + t * I) + 2)‖ = x ^ 3 * Real.exp 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (((c : ℂ) + t * I) + 2).re = 3 + 2 / L := by simp [hc_def]; ring
      rw [hre, Real.rpow_add hx0, show x ^ (3 : ℝ) = x ^ 3 by norm_cast]
      congr 1
      rw [Real.rpow_def_of_pos hx0, ← hL_def, mul_div_cancel₀ _ hL0.ne']
    dsimp only [P]
    rw [norm_div, norm_mul, hpow_norm]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hL_bd t) (by positivity))
      (by positivity) hden
  have hP_int : Integrable P := by
    have hcont : Continuous P := by
      have hLcont : Continuous (fun t : ℝ ↦ LSeries Λc ((c : ℂ) + t * I)) := by
        have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hdiff : DifferentiableOn ℂ (LSeries Λc) {s : ℂ | 1 < s.re} := fun s hs ↦ by
          have heq : LSeries Λc =ᶠ[𝓝 s] fun w ↦ -logDeriv riemannZeta w := by
            filter_upwards [hopen.mem_nhds hs] with w hw
            exact (PolynomialSiegelWalfisz.neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt
              hw).symm
          have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
          have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
          have hdiff_ζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
          have hdiff_dζ : DifferentiableAt ℂ (deriv riemannZeta) s :=
            ((differentiableOn_riemannZeta.analyticOnNhd isOpen_ne).deriv s
              (Set.mem_compl_singleton_iff.mpr hs1)).differentiableAt
          have hld_d : DifferentiableAt ℂ (fun w ↦ -logDeriv riemannZeta w) s := by
            have : (fun w ↦ -logDeriv riemannZeta w) =
                fun w ↦ -(deriv riemannZeta w / riemannZeta w) := by
              ext w; simp [logDeriv_apply]
            rw [this]; exact (hdiff_dζ.div hdiff_ζ hne).neg
          exact (hld_d.congr_of_eventuallyEq heq).differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous (by fun_prop) (fun t ↦ by simp [hc_gt1])
      have hpow_c : Continuous (fun t : ℝ ↦ (x : ℂ) ^ (((c : ℂ) + t * I) + 2)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
      have hden_c : Continuous (fun t : ℝ ↦
          ∏ j ∈ Finset.range 3, (((c : ℂ) + t * I) + (j : ℂ))) := by fun_prop
      refine (hLcont.mul hpow_c).div hden_c fun t ↦ ?_
      have hprod3 : ∏ j ∈ Finset.range 3, (((c : ℂ) + t * I) + (j : ℂ)) =
          ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I + 2) := by
        simp [Finset.prod_range_succ]
      rw [hprod3]
      exact norm_ne_zero_iff.mp
        (lt_of_lt_of_le (by positivity) (norm_prod_three_ge_im (by linarith) (t := t))).ne'
    have hdom : Integrable (fun t : ℝ ↦ ((1 + M₁) * L * (x ^ 3 * Real.exp 2)) *
        ((1 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹) := by
      have h2 : Integrable (fun t : ℝ ↦ (1 + (2 * t) ^ 2)⁻¹) := by
        simpa using integrable_inv_one_add_sq.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
      refine (h2.const_mul (4 * ((1 + M₁) * L * (x ^ 3 * Real.exp 2)))).congr
        (Eventually.of_forall fun t ↦ ?_)
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 + t ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < 1 + (2 * t) ^ 2 := by positivity
      field_simp [hpos.ne', hpos2.ne']
      ring
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hmax : 1 ≤ max 1 |t| := le_max_left _ _
    have hle1 : (1 / 4 + t ^ 2) * 1 ≤ (1 / 4 + t ^ 2) * max 1 |t| := by gcongr
    have h14 : (1 / 2 : ℝ) ^ 2 + t ^ 2 = 1 / 4 + t ^ 2 := by ring
    rw [h14]
    exact (hP_norm t).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by linarith)) (by positivity))
  have htail_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t)‖ ≤
      Real.exp 2 * (1 + M₁) * x ^ 3 / L ^ K := by
    have htail1 := perron_tail_norm_le (M := (1 + M₁) * L * (x ^ 3 * Real.exp 2))
      (by positivity) hT0 hP_int hP_norm
    have hL_div_T2 : L / T ^ 2 ≤ 1 / L ^ K := by
      have hpow_T2 : T ^ 2 = L ^ (2 * K + 8) := by
        rw [hT_def, ← Real.rpow_natCast (L ^ (K + 4)) 2, ← Real.rpow_mul hL0.le]
        congr 1; push_cast; ring
      rw [hpow_T2, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.rpow_one_add' hL0.le (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t)‖
      _ ≤ (1 + M₁) * L * (x ^ 3 * Real.exp 2) / T ^ 2 := htail1
      _ = Real.exp 2 * (1 + M₁) * x ^ 3 * (L / T ^ 2) := by ring
      _ ≤ Real.exp 2 * (1 + M₁) * x ^ 3 * (1 / L ^ K) := by gcongr
      _ = Real.exp 2 * (1 + M₁) * x ^ 3 / L ^ K := by ring
  have hshift := complex_keyhole_hankel_contour_shift (H := H) (α := 1)
    hr0 h2r_lt_ρ hc1 hc_lt52 h2ρ_lt1 hT1 hx1 hr_def hH_diff
  dsimp only at hshift
  have hx_gt_exp : Real.exp (1 / ρ) < x := by
    have hlt : 1 / ρ < L := by
      have h1 : 1 / L < ρ := lt_trans (by gcongr; norm_num : 1 / L < 4 / L) h4L_lt
      rw [one_div]
      exact (inv_lt_comm₀ hρ_pos hL0).mpr (by simpa [one_div] using h1)
    rw [hL_def] at hlt
    exact (Real.log_lt_log_iff (Real.exp_pos _) hx0).mp (by rwa [Real.log_exp])
  have hH_ball : DifferentiableOn ℂ H (Metric.closedBall (1 : ℂ) ρ) :=
    hH_diff.mono fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre := abs_le.mp ((Complex.abs_re_le_norm (w - 1)).trans hw)
      have him := abs_le.mp ((Complex.abs_im_le_norm (w - 1)).trans hw)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hre him
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hhankel : Complex.hankelSingularityIntegral ρ H 1 x = 1 / 6 := by
    rw [hankelSingularityIntegral_one_eq hρ_pos hx_gt_exp hH_ball]
    dsimp only [H]; norm_num
  have hg_core : ∀ s : ℂ, 1 - ρ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      ‖H s * (s - 1) ^ (-(1 : ℂ))‖ ≤
        (‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2) / ((1 / 4 + s.im ^ 2) * max 1 |s.im|) := by
    intro s hs_lo hs_hi hs_im hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have heq : H s * (s - 1) ^ (-(1 : ℂ)) =
        ((s - 1)⁻¹ - logDeriv riemannZeta₁ s) / (s * (s + 1) * (s + 2)) := by
      dsimp only [H]; rw [Complex.cpow_neg_one]; field_simp [hs1']
    rw [heq, norm_div]
    have hnum : ‖(s - 1)⁻¹ - logDeriv riemannZeta₁ s‖ ≤
        ‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2 := by
      calc ‖(s - 1)⁻¹ - logDeriv riemannZeta₁ s‖
        _ ≤ ‖(s - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ s‖ := norm_sub_le _ _
        _ ≤ ‖s - 1‖⁻¹ + C_ld' * (Real.log L) ^ 2 := by
            rw [norm_inv]; linarith [hld_rect s hs_lo (hs_hi.trans hc_le2) hs_im]
    have hden : (1 / 4 + s.im ^ 2) * max 1 |s.im| ≤ ‖s * (s + 1) * (s + 2)‖ := by
      have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
      conv_rhs => rw [hs_eq]
      exact norm_prod_three_ge_im (by linarith)
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  obtain ⟨hhoriz_bd, hleft_bd⟩ := perron_R2_contour_bounds hK hx1 hL_def hL4 hlogL1
    hlogL2_4L hT_def hT2 hρ_pos h2ρ_lt1 hc_def hc_gt1 hK12_le hC_r_pos hC_ld'_pos hinv_ρ_le
    hH_diff hg_core
  have hmain_eq : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x : ℂ) -
        (x : ℂ) ^ 3 / 6 =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t) +
      (x : ℂ) ^ 3 * (
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I))) := by
    have htrunc : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, P t) =
        (x : ℂ) ^ 3 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, g ((c : ℂ) + t * I)) := by
      have hint : (∫ t in -T..T, P t) = (x : ℂ) ^ 3 * ∫ t in -T..T, g ((c : ℂ) + t * I) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ hP_eq_g t
      rw [hint]; ring
    rw [← hR2_real, hperron]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, P t) - (x : ℂ) ^ 3 / 6 = _
    have hsplit_c : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, P t) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, P t := by ring
    rw [hsplit_c, htrunc, hshift, hhankel]
    ring
  have habs_eq : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x - x ^ 3 / 6| =
      ‖(ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x : ℂ) -
        (x : ℂ) ^ 3 / 6‖ := by
    have hcast : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x : ℂ) -
          (x : ℂ) ^ 3 / 6 =
        ((ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x -
          x ^ 3 / 6 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hmain_eq]
  have htop := hhoriz_bd 1 (by simp)
  have hbot := hhoriz_bd (-1) (by simp)
  simp only [one_mul, neg_mul, Complex.ofReal_neg] at htop hbot
  have hbot' : ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)‖ ≤ 2 * Real.exp 2 * (1 + C_ld') / L ^ K := by
    simpa [g, sub_eq_add_neg] using hbot
  have hx3_norm : ‖(x : ℂ) ^ 3‖ = x ^ 3 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t) +
          (x : ℂ) ^ 3 * (
            (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
            (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)))‖
    _ ≤ ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t : ℝ, P t) - ∫ t in -T..T, P t)‖ +
        ‖(x : ℂ) ^ 3‖ * (
          ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I))‖ +
          ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I))‖ +
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I))‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        rw [norm_mul]
        gcongr
        have htri1 := norm_add_le
          (((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I))) -
            ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I))))
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)))
        have htri2 := norm_sub_le
          ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)))
          ((2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)))
        linarith only [htri1, htri2]
    _ ≤ Real.exp 2 * (1 + M₁) * x ^ 3 / L ^ K +
        x ^ 3 * (2 * Real.exp 2 * (1 + C_ld') / L ^ K +
          2 * Real.exp 2 * (1 + C_ld') / L ^ K +
          4 * (C_r + C_ld') / L ^ K) := by
        rw [hx3_norm]
        have hsum : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I))‖ +
            ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I))‖ +
            ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I))‖ ≤
            2 * Real.exp 2 * (1 + C_ld') / L ^ K +
            2 * Real.exp 2 * (1 + C_ld') / L ^ K +
            4 * (C_r + C_ld') / L ^ K := by linarith
        linarith [htail_bd, mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ x ^ 3)]
    _ = C_err * x ^ 3 / L ^ K := by dsimp only [C_err]; ring

private lemma exists_R1_vonMangoldt_asymp (B : ℝ) (hB : 1 ≤ B) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x - x ^ 2 / 2| ≤
        C₁ * x ^ 2 / (Real.log x) ^ B := by
  obtain ⟨X₀, hX₀_ge, C₂, hC₂_pos, hR₂⟩ := exists_R2_vonMangoldt_asymp (2 * B) (by positivity)
  have hΛ_nn : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n := fun _ ↦
    ArithmeticFunction.vonMangoldt_nonneg
  let X₁ : ℝ := max (2 * X₀) (Real.exp 4)
  let C₁ : ℝ := 1 + 16 * C₂ * 2 ^ (2 * B)
  refine ⟨X₁, by linarith [le_max_left (2 * X₀) (Real.exp 4)], C₁, by positivity, fun x hx ↦ ?_⟩
  have hx_2X₀ : 2 * X₀ ≤ x := (le_max_left _ _).trans hx
  have hx_exp4 : Real.exp 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL_def
  have hL4 : 4 ≤ L := by
    rw [hL_def, ← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos _) hx_exp4
  have hL0 : 0 < L := by linarith
  set δ : ℝ := L ^ (-B) with hδ_def
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_def, Real.rpow_neg hL0.le, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) ≤ L := hL4
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  set h : ℝ := x * δ with hh_def
  have hh_pos : 0 < h := mul_pos hx0 hδ_pos
  have hh_le : h ≤ x / 4 := by nlinarith
  have hxmh_ge : X₀ ≤ x - h := by linarith
  have hxph_ge : X₀ ≤ x + h := by linarith
  have hx_ge : X₀ ≤ x := by linarith
  have hlog_xmh : L / 2 ≤ Real.log (x - h) := by
    have h1 : x / 2 ≤ x - h := by linarith
    have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
    rw [Real.log_div hx0.ne' two_ne_zero] at h2
    have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith
  have hlog_xph : L ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
  have hpow_xmh : (L / 2) ^ (2 * B) ≤ (Real.log (x - h)) ^ (2 * B) :=
    Real.rpow_le_rpow (by positivity) hlog_xmh (by positivity)
  have hpow_xph : L ^ (2 * B) ≤ (Real.log (x + h)) ^ (2 * B) :=
    Real.rpow_le_rpow hL0.le hlog_xph (by positivity)
  have hE_x : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x - x ^ 3 / 6| ≤
      C₂ * x ^ 3 / L ^ (2 * B) := hR₂ x hx_ge
  have hE_p : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x + h) -
      (x + h) ^ 3 / 6| ≤ 8 * C₂ * x ^ 3 / L ^ (2 * B) := by
    have h1 := hR₂ (x + h) hxph_ge
    have hcube : (x + h) ^ 3 ≤ 8 * x ^ 3 := by
      have hxh : x + h ≤ 2 * x := by linarith
      calc (x + h) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) hxh 3
        _ = 8 * x ^ 3 := by ring
    calc |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x + h) -
            (x + h) ^ 3 / 6|
      _ ≤ C₂ * (x + h) ^ 3 / (Real.log (x + h)) ^ (2 * B) := h1
      _ ≤ C₂ * (8 * x ^ 3) / L ^ (2 * B) := by gcongr
      _ = 8 * C₂ * x ^ 3 / L ^ (2 * B) := by ring
  have hE_m : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x - h) -
      (x - h) ^ 3 / 6| ≤ C₂ * 2 ^ (2 * B) * x ^ 3 / L ^ (2 * B) := by
    have h1 := hR₂ (x - h) hxmh_ge
    have hcube : (x - h) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hdiv_pow : (L / 2) ^ (2 * B) = L ^ (2 * B) / 2 ^ (2 * B) :=
      Real.div_rpow hL0.le (by norm_num) _
    calc |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x - h) -
            (x - h) ^ 3 / 6|
      _ ≤ C₂ * (x - h) ^ 3 / (Real.log (x - h)) ^ (2 * B) := h1
      _ ≤ C₂ * x ^ 3 / (L / 2) ^ (2 * B) := by gcongr
      _ = C₂ * 2 ^ (2 * B) * x ^ 3 / L ^ (2 * B) := by
          rw [hdiv_pow, div_div_eq_mul_div]; ring
  set E₂ : ℝ := x ^ 3 / L ^ (2 * B)
  set E₁ : ℝ := x ^ 2 / L ^ B
  have hE₁_nn : 0 ≤ E₁ := by positivity
  have hE_ratio : E₂ / h = E₁ := by
    dsimp only [E₂, E₁]
    rw [hh_def, hδ_def, Real.rpow_neg hL0.le]
    have hsq : L ^ (2 * B) = L ^ B * L ^ B := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hp : (0 : ℝ) < L ^ B := Real.rpow_pos_of_pos hL0 _
    rw [hsq]; field_simp [hx0.ne', hp.ne']
  have hxh_eq : x * h = E₁ := by
    dsimp only [E₁]
    rw [hh_def, hδ_def, Real.rpow_neg hL0.le]; ring
  have h2pow : (1 : ℝ) ≤ 2 ^ (2 * B) := Real.one_le_rpow one_le_two (by positivity)
  have hE_x' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x - x ^ 3 / 6| ≤
      C₂ * E₂ := by simpa [E₂, mul_div_assoc] using hE_x
  have hE_p' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x + h) -
      (x + h) ^ 3 / 6| ≤ 8 * C₂ * E₂ := by simpa [E₂, mul_div_assoc] using hE_p
  have hE_m' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x - h) -
      (x - h) ^ 3 / 6| ≤ C₂ * 2 ^ (2 * B) * E₂ := by simpa [E₂, mul_div_assoc] using hE_m
  rw [abs_le]
  constructor
  · have hlow := ArithmeticFunction.rieszMean_diff_le hΛ_nn 1 (x := x) hh_pos
      (by linarith only [hh_le, hx0])
    have halg : ((x ^ 3 / 6 - (x - h) ^ 3 / 6) / h) - x ^ 2 / 2 = -(x * h / 2) + h ^ 2 / 6 := by
      field_simp [hh_pos.ne']; ring
    have hdiff_lo : ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x -
        ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x - h) ≥
        (x ^ 3 / 6 - (x - h) ^ 3 / 6) - (C₂ + C₂ * 2 ^ (2 * B)) * E₂ := by
      linarith only [(abs_le.mp hE_x').1, (abs_le.mp hE_m').2]
    have hdiv_lo : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x -
          ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x - h)) / h ≥
        x ^ 2 / 2 - x * h / 2 - (C₂ + C₂ * 2 ^ (2 * B)) * E₁ := by
      have h1 := div_le_div_of_nonneg_right hdiff_lo hh_pos.le
      rw [sub_div, mul_div_assoc, hE_ratio] at h1
      have h2 : 0 ≤ h ^ 2 / 6 := by positivity
      linarith only [halg, h1, h2]
    have hC1_ge : 1 + (C₂ + C₂ * 2 ^ (2 * B)) ≤ C₁ := by
      dsimp only [C₁]; nlinarith only [hC₂_pos, h2pow]
    have hrhs : C₁ * x ^ 2 / L ^ B = C₁ * E₁ := by dsimp only [E₁]; ring
    rw [hrhs]
    nlinarith only [hlow, hdiv_lo, hxh_eq, hC1_ge, hE₁_nn]
  · have hup := ArithmeticFunction.le_rieszMean_diff hΛ_nn 1 hx0.le hh_pos
    have halg : (((x + h) ^ 3 / 6 - x ^ 3 / 6) / h) - x ^ 2 / 2 = x * h / 2 + h ^ 2 / 6 := by
      field_simp [hh_pos.ne']; ring
    have hdiff_up : ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x + h) -
        ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x ≤
        ((x + h) ^ 3 / 6 - x ^ 3 / 6) + 9 * C₂ * E₂ := by
      linarith only [(abs_le.mp hE_p').2, (abs_le.mp hE_x').1]
    have hdiv_up : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 (x + h) -
          ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 2 x) / h ≤
        x ^ 2 / 2 + x * h / 2 + h ^ 2 / 6 + 9 * C₂ * E₁ := by
      have h1 := div_le_div_of_nonneg_right hdiff_up hh_pos.le
      rw [add_div, mul_div_assoc, hE_ratio] at h1
      linarith only [halg, h1]
    have hh2_le : h ^ 2 ≤ x * h := by nlinarith only [hh_pos, hh_le, hx0]
    have hC1_ge : 1 + 9 * C₂ ≤ C₁ := by dsimp only [C₁]; nlinarith only [hC₂_pos, h2pow]
    have hrhs : C₁ * x ^ 2 / L ^ B = C₁ * E₁ := by dsimp only [E₁]; ring
    rw [hrhs]
    nlinarith only [hup, hdiv_up, hh2_le, hxh_eq, hC1_ge, hE₁_nn]

private lemma exists_psi_asymp (A : ℝ) (hA : 0 < A) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, X₁ ≤ x →
      |Chebyshev.psi x - x| ≤ C₀ * x / (Real.log x) ^ (A + 1) := by
  obtain ⟨X₀, hX₀_ge, C₁, hC₁_pos, hR₁⟩ := exists_R1_vonMangoldt_asymp (2 * A + 2) (by linarith)
  have hΛ_nn : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n := fun _ ↦
    ArithmeticFunction.vonMangoldt_nonneg
  let X₁ : ℝ := max (2 * X₀) (Real.exp 4)
  let C₀ : ℝ := 1 + 8 * C₁ * 2 ^ (2 * A + 2)
  refine ⟨X₁, by linarith [le_max_left (2 * X₀) (Real.exp 4)], C₀, by positivity, fun x hx ↦ ?_⟩
  have hx_2X₀ : 2 * X₀ ≤ x := (le_max_left _ _).trans hx
  have hx_exp4 : Real.exp 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL_def
  have hL4 : 4 ≤ L := by
    rw [hL_def, ← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos _) hx_exp4
  have hL0 : 0 < L := by linarith
  set δ : ℝ := L ^ (-(A + 1)) with hδ_def
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_def, Real.rpow_neg hL0.le, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) ≤ L := hL4
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set h : ℝ := x * δ with hh_def
  have hh_pos : 0 < h := mul_pos hx0 hδ_pos
  have hh_le : h ≤ x / 4 := by nlinarith only [hh_def, hδ_le, hx0]
  have hxmh_ge : X₀ ≤ x - h := by linarith only [hx_2X₀, hh_le, hX₀_ge]
  have hx_ge : X₀ ≤ x := by linarith only [hx_2X₀, hX₀_ge]
  have hxph_ge : X₀ ≤ x + h := by linarith only [hx_ge, hh_pos]
  have hlog_xmh : L / 2 ≤ Real.log (x - h) := by
    have h1 : x / 2 ≤ x - h := by linarith only [hh_le, hx0]
    have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith only [hx0]) h1
    rw [Real.log_div hx0.ne' two_ne_zero] at h2
    have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith only [h2, hlog2, hL4, hL_def]
  have hlog_xph : L ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith only [hh_pos])
  have hpow_xmh : (L / 2) ^ (2 * A + 2) ≤ (Real.log (x - h)) ^ (2 * A + 2) :=
    Real.rpow_le_rpow (by positivity) hlog_xmh (by positivity)
  have hpow_xph : L ^ (2 * A + 2) ≤ (Real.log (x + h)) ^ (2 * A + 2) :=
    Real.rpow_le_rpow hL0.le hlog_xph (by positivity)
  have hE_x := hR₁ x hx_ge
  have hE_p : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x + h) -
      (x + h) ^ 2 / 2| ≤ 4 * C₁ * x ^ 2 / L ^ (2 * A + 2) := by
    have h1 := hR₁ (x + h) hxph_ge
    have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hh_le, hh_pos, hx0]
    calc |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x + h) -
            (x + h) ^ 2 / 2|
      _ ≤ C₁ * (x + h) ^ 2 / (Real.log (x + h)) ^ (2 * A + 2) := h1
      _ ≤ C₁ * (4 * x ^ 2) / L ^ (2 * A + 2) := by gcongr
      _ = 4 * C₁ * x ^ 2 / L ^ (2 * A + 2) := by ring
  have hE_m : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x - h) -
      (x - h) ^ 2 / 2| ≤ C₁ * 2 ^ (2 * A + 2) * x ^ 2 / L ^ (2 * A + 2) := by
    have h1 := hR₁ (x - h) hxmh_ge
    have hsq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith only [hh_le, hh_pos, hx0]
    have hdiv_pow : (L / 2) ^ (2 * A + 2) = L ^ (2 * A + 2) / 2 ^ (2 * A + 2) :=
      Real.div_rpow hL0.le (by norm_num) _
    calc |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x - h) -
            (x - h) ^ 2 / 2|
      _ ≤ C₁ * (x - h) ^ 2 / (Real.log (x - h)) ^ (2 * A + 2) := h1
      _ ≤ C₁ * x ^ 2 / (L / 2) ^ (2 * A + 2) := by gcongr
      _ = C₁ * 2 ^ (2 * A + 2) * x ^ 2 / L ^ (2 * A + 2) := by
          rw [hdiv_pow, div_div_eq_mul_div]; ring
  set E₁ : ℝ := x ^ 2 / L ^ (2 * A + 2)
  set E₀ : ℝ := x / L ^ (A + 1)
  have hE₀_nn : 0 ≤ E₀ := by positivity
  have hE_ratio : E₁ / h = E₀ := by
    dsimp only [E₁, E₀]
    rw [hh_def, hδ_def, Real.rpow_neg hL0.le]
    have hsq : L ^ (2 * A + 2) = L ^ (A + 1) * L ^ (A + 1) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hp : (0 : ℝ) < L ^ (A + 1) := Real.rpow_pos_of_pos hL0 _
    rw [hsq]; field_simp [hx0.ne', hp.ne']
  have hh_eq : h = E₀ := by
    dsimp only [E₀]
    rw [hh_def, hδ_def, Real.rpow_neg hL0.le, div_eq_mul_inv]
  have h2pow : (1 : ℝ) ≤ 2 ^ (2 * A + 2) := Real.one_le_rpow one_le_two (by positivity)
  have hE_x' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x - x ^ 2 / 2| ≤
      C₁ * E₁ := by simpa [E₁, mul_div_assoc] using hE_x
  have hE_p' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x + h) -
      (x + h) ^ 2 / 2| ≤ 4 * C₁ * E₁ := by simpa [E₁, mul_div_assoc] using hE_p
  have hE_m' : |ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x - h) -
      (x - h) ^ 2 / 2| ≤ C₁ * 2 ^ (2 * A + 2) * E₁ := by simpa [E₁, mul_div_assoc] using hE_m
  have hpsi_eq : Chebyshev.psi x =
      ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 0 x := by
    rw [Chebyshev.psi_eq_sum_Icc, ArithmeticFunction.rieszMean_zero]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn hnot ↦ ?_
    have hn0 : n = 0 := by
      rw [Finset.mem_Icc] at hn hnot
      omega
    rw [hn0, ArithmeticFunction.map_zero]
  rw [hpsi_eq, abs_le]
  constructor
  · have hlow := ArithmeticFunction.rieszMean_diff_le hΛ_nn 0 (x := x) hh_pos
      (by linarith only [hh_le, hx0])
    have halg : ((x ^ 2 / 2 - (x - h) ^ 2 / 2) / h) - x = -(h / 2) := by
      field_simp [hh_pos.ne']; ring
    have hdiff_lo : ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x -
        ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x - h) ≥
        (x ^ 2 / 2 - (x - h) ^ 2 / 2) - (C₁ + C₁ * 2 ^ (2 * A + 2)) * E₁ := by
      linarith only [(abs_le.mp hE_x').1, (abs_le.mp hE_m').2]
    have hdiv_lo : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x -
          ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x - h)) / h ≥
        x - h / 2 - (C₁ + C₁ * 2 ^ (2 * A + 2)) * E₀ := by
      have h1 := div_le_div_of_nonneg_right hdiff_lo hh_pos.le
      rw [sub_div, mul_div_assoc, hE_ratio] at h1
      linarith only [halg, h1]
    have hC0_ge : 1 + (C₁ + C₁ * 2 ^ (2 * A + 2)) ≤ C₀ := by
      dsimp only [C₀]; nlinarith only [hC₁_pos, h2pow]
    have hrhs : C₀ * x / L ^ (A + 1) = C₀ * E₀ := by dsimp only [E₀]; ring
    rw [hrhs]
    nlinarith only [hlow, hdiv_lo, hh_eq, hC0_ge, hE₀_nn]
  · have hup := ArithmeticFunction.le_rieszMean_diff hΛ_nn 0 hx0.le hh_pos
    have halg : (((x + h) ^ 2 / 2 - x ^ 2 / 2) / h) - x = h / 2 := by
      field_simp [hh_pos.ne']; ring
    have hdiff_up : ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x + h) -
        ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x ≤
        ((x + h) ^ 2 / 2 - x ^ 2 / 2) + 5 * C₁ * E₁ := by
      linarith only [(abs_le.mp hE_p').2, (abs_le.mp hE_x').1]
    have hdiv_up : (ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 (x + h) -
          ArithmeticFunction.rieszMean ArithmeticFunction.vonMangoldt 1 x) / h ≤
        x + h / 2 + 5 * C₁ * E₀ := by
      have h1 := div_le_div_of_nonneg_right hdiff_up hh_pos.le
      rw [add_div, mul_div_assoc, hE_ratio] at h1
      linarith only [halg, h1]
    have hC0_ge : 1 + 5 * C₁ ≤ C₀ := by dsimp only [C₀]; nlinarith only [hC₁_pos, h2pow]
    have hrhs : C₀ * x / L ^ (A + 1) = C₀ * E₀ := by dsimp only [E₀]; ring
    rw [hrhs]
    nlinarith only [hup, hdiv_up, hh_eq, hC0_ge, hE₀_nn]

/-- **Quantitative Prime Number Theorem**: for every $A > 0$, there exists $C > 0$ such that
$|\theta(y) - y| \le C y / (\log y)^A$ for all $y \ge 2$. -/
theorem exists_abs_theta_sub_le (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ A := by
  obtain ⟨X₁, hX₁_ge2, C₀, hC₀_pos, hR₀⟩ := exists_psi_asymp A hA
  have hlog_rpow_ev : ∀ᶠ y : ℝ in atTop,
      2 * Real.sqrt y * Real.log y ≤ y / (Real.log y) ^ A := by
    have ht1 : Tendsto (fun y : ℝ ↦ (Real.log y) ^ (A + 1) / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop
        (show (0 : ℝ) < (1 / 2) / (A + 1) by positivity)).tendsto_div_nhds_zero
      have hpow : Tendsto (fun y : ℝ ↦ (Real.log y / y ^ ((1 / 2 : ℝ) / (A + 1))) ^ (A + 1))
          atTop (𝓝 0) := by
        have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (A + 1)) 0 :=
          Real.continuousAt_rpow_const 0 (A + 1) (Or.inr (by positivity))
        have h0 : (0 : ℝ) ^ (A + 1) = 0 := Real.zero_rpow (by positivity)
        simpa [Function.comp_def, h0] using hcont.tendsto.comp h
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := zero_lt_one.trans hy
      have hlogy : 0 < Real.log y := Real.log_pos hy
      rw [Real.div_rpow hlogy.le (by positivity), ← Real.rpow_mul hy0.le,
        div_mul_cancel₀ _ (by positivity)]
    filter_upwards [ht1.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_gt_atTop (1 : ℝ)] with y hy hy1
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hlogy : 0 < Real.log y := Real.log_pos hy1
    have hsqrt : y ^ (1 / 2 : ℝ) = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
    have hpow_split : (Real.log y) ^ (A + 1) = (Real.log y) ^ A * Real.log y := by
      rw [Real.rpow_add hlogy, Real.rpow_one]
    rw [hsqrt, div_le_iff₀ (Real.sqrt_pos.mpr hy0)] at hy
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogy _)]
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    calc 2 * Real.sqrt y * Real.log y * (Real.log y) ^ A
      _ = 2 * Real.sqrt y * (Real.log y) ^ (A + 1) := by rw [hpow_split]; ring
      _ ≤ 2 * Real.sqrt y * (1 / 2 * Real.sqrt y) := by gcongr
      _ = y := by linarith [hsq]
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hlog_rpow_ev
  let X₃ : ℝ := max (max X₁ X₂) (Real.exp 2)
  have hX₃_ge2 : 2 ≤ X₃ := hX₁_ge2.trans ((le_max_left _ _).trans (le_max_left _ _))
  let C_final : ℝ := max (C₀ + 1) ((Real.log 4 + 1) * (Real.log X₃) ^ A)
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_final, hC_final_pos, fun y hy2 ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hyX₃ : X₃ ≤ y
  · have hyX₁ : X₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hyX₃)
    have hyX₂ : X₂ ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hyX₃)
    have hy_exp2 : Real.exp 2 ≤ y := (le_max_right _ _).trans hyX₃
    have hpsi := hR₀ y hyX₁
    have hdiff_nn : 0 ≤ Chebyshev.psi y - Chebyshev.theta y :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi y)
    have hdiff_le : Chebyshev.psi y - Chebyshev.theta y ≤ 2 * Real.sqrt y * Real.log y :=
      Chebyshev.psi_sub_theta_le (by linarith)
    have hsqrt_le : 2 * Real.sqrt y * Real.log y ≤ y / (Real.log y) ^ A := hX₂ y hyX₂
    have hlogy_ge1 : 1 ≤ Real.log y := by
      have h2 : 2 ≤ Real.log y := by
        rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos _) hy_exp2
      linarith
    have hpow_mono : (Real.log y) ^ A ≤ (Real.log y) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le hlogy_ge1 (by linarith)
    have hpsi_A : |Chebyshev.psi y - y| ≤ C₀ * y / (Real.log y) ^ A :=
      hpsi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_mono)
    have htri : |Chebyshev.theta y - y| ≤
        |Chebyshev.psi y - y| + |Chebyshev.psi y - Chebyshev.theta y| := by
      have heq : Chebyshev.theta y - y =
          (Chebyshev.psi y - y) - (Chebyshev.psi y - Chebyshev.theta y) := by ring
      rw [heq]; exact abs_sub _ _
    rw [abs_of_nonneg hdiff_nn] at htri
    calc |Chebyshev.theta y - y|
      _ ≤ C₀ * y / (Real.log y) ^ A + y / (Real.log y) ^ A := by
          linarith only [htri, hpsi_A, hdiff_le, hsqrt_le]
      _ = (C₀ + 1) * y / (Real.log y) ^ A := by ring
      _ ≤ C_final * y / (Real.log y) ^ A := by gcongr; exact le_max_left _ _
  · push Not at hyX₃
    have htheta_nn : 0 ≤ Chebyshev.theta y := Chebyshev.theta_nonneg y
    have htheta_le : Chebyshev.theta y ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy0.le
    have habs_le : |Chebyshev.theta y - y| ≤ (Real.log 4 + 1) * y := by
      rw [abs_le]
      have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> nlinarith
    have hlog_le : Real.log y ≤ Real.log X₃ := Real.log_le_log hy0 hyX₃.le
    have hpow_le : (Real.log y) ^ A ≤ (Real.log X₃) ^ A :=
      Real.rpow_le_rpow hlogy_pos.le hlog_le hA.le
    have hC_ge : (Real.log 4 + 1) * (Real.log X₃) ^ A ≤ C_final := le_max_right _ _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogy_pos _)]
    calc |Chebyshev.theta y - y| * (Real.log y) ^ A
      _ ≤ ((Real.log 4 + 1) * y) * (Real.log X₃) ^ A :=
          mul_le_mul habs_le hpow_le (by positivity) (by positivity)
      _ = ((Real.log 4 + 1) * (Real.log X₃) ^ A) * y := by ring
      _ ≤ C_final * y := mul_le_mul_of_nonneg_right hC_ge hy0.le

end PaperLib
