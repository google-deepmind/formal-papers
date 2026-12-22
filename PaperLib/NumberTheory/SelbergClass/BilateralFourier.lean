/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.LogDerivative
public import PaperLib.NumberTheory.SelbergClass.ZeroDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Bilateral Fourier Transform and Convergence for the Selberg Class

Bilateral Fourier (two-sided Mellin–Laplace) transform on $C_c^2(\mathbb{R}, \mathbb{C})$ and
convergence of the spectral, archimedean, and prime-power terms appearing in the Weil /
Rudnick–Sarnak explicit formula for $L$-functions $F$ in the Selberg class $\mathcal{S}$
(Rudnick–Sarnak 1996, *Duke Math. J.* 81, Proposition 2.1):

- `bilatFourier`, `bilatFourier_def`, `differentiable_bilatFourier`,
  `exists_norm_bilatFourier_le_div_one_add_sq`, `bilatFourier_inversion`,
  `bilatFourier_conj_reflect`, `bilatFourier_exp_mul`: entirety, vertical-strip
  $O((1 + \mathrm{Im}(s)^2)^{-1})$ decay, critical-line Fourier inversion, conjugate reflection,
  and exponential shift identities for $u \in C_c^2(\mathbb{R}, \mathbb{C})$.
- `IsSelbergClass.summable_analyticOrderNatAt_mul_bilatFourier`,
  `IsSelbergClass.integrable_weilArchimedean`, `hasFiniteSupport_weilPrimeSum`,
  `summable_weilPrimeSum`: absolute convergence of the spectral zero sum, critical-line
  archimedean integral, and prime-power sum.

## References

* Michael Farmer, *Strong multiplicity one for the Selberg class*, arXiv:2101.02771 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate FourierTransform Real

namespace SelbergClass

namespace SelbergLFunction

/-! ### 1. Bilateral Fourier Transform -/

/-- The bilateral Fourier (two-sided Mellin–Laplace) transform
$$\widehat{u}(s) = \int_{-\infty}^{\infty} u(x) e^{(s - 1/2)x}\,dx.$$ -/
noncomputable def bilatFourier (u : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, u x * Complex.exp ((s - 1 / 2) * (x : ℂ))

/-- Definitional unfolding of `SelbergClass.SelbergLFunction.bilatFourier`. -/
theorem bilatFourier_def (u : ℝ → ℂ) (s : ℂ) :
    bilatFourier u s = ∫ x : ℝ, u x * Complex.exp ((s - 1 / 2) * (x : ℂ)) := (rfl)

private lemma one_le_two_mul_log_add_two (t : ℝ) : (1 : ℝ) ≤ 2 * Real.log (|t| + 2) := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ |t| + 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ), abs_nonneg t]
  linarith [(Real.le_log_iff_exp_le (by positivity)).mpr hexp]

private lemma log_add_two_le_four_rpow_half {r : ℝ} (hr : 1 ≤ r) :
    Real.log (r + 2) ≤ 4 * r ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (r + 2) = 2 * Real.log ((r + 2) ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have h2 : (r + 2) ^ (1 / 2 : ℝ) ≤ 2 * r ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (by linarith : r + 2 ≤ 4 * r) (by positivity)).trans_eq
      (by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith),
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num)
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (r + 2) ^ (1 / 2 : ℝ))]

private lemma exists_radius_tsupport_subset {u : ℝ → ℂ} (hu : HasCompactSupport u) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, x ∉ Icc (-R) R → u x = 0 := by
  obtain ⟨M, hM⟩ := hu.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 1, le_max_right _ _, fun x hx ↦ by_contra fun hux ↦ ?_⟩
  have hmem := hM (subset_tsupport u (Function.mem_support.mpr hux))
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
  exact hx ⟨by linarith [le_max_left M 1], by linarith [le_max_left M 1]⟩

private lemma bilatFourier_eq_intervalIntegral {u : ℝ → ℂ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x : ℝ, x ∉ Icc (-R) R → u x = 0) (s : ℂ) :
    bilatFourier u s = ∫ x in (-R)..R, u x * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
  rw [bilatFourier_def, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hR x hx]).symm

/-- For $u \in C_c^2(\mathbb{R}, \mathbb{C})$, the bilateral Fourier transform $\widehat{u}(s)$
is entire on $\mathbb{C}$. -/
theorem differentiable_bilatFourier {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    Differentiable ℂ (bilatFourier u) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset hu_supp
  have hu_cont : Continuous u := hu_diff.continuous
  intro s₀
  let bound : ℝ → ℝ :=
    fun x ↦ if x ∈ Icc (-R) R then ‖u x‖ * R * Real.exp ((|s₀.re| + 2) * R) else 0
  have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ ball s₀ 1,
      ‖u x * ((x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)))‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x s hs ↦ ?_
    by_cases hx : x ∈ Icc (-R) R
    · simp only [bound, hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hs_dist : |s.re - s₀.re| ≤ 1 := (Complex.abs_re_le_norm (s - s₀)).trans
        (by simpa [Complex.dist_eq] using hs : ‖s - s₀‖ < 1).le
      have hs_re : |s.re - 1 / 2| ≤ |s₀.re| + 2 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hs_dist).1, neg_abs_le s₀.re],
         by linarith [(abs_le.mp hs_dist).2, le_abs_self s₀.re]⟩
      have hre_le : ((s - 1 / 2) * (x : ℂ)).re ≤ (|s₀.re| + 2) * R := by
        rw [show ((s - 1 / 2) * (x : ℂ)).re = (s.re - 1 / 2) * x by simp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul hs_re (abs_le.mpr hx) (abs_nonneg x) (by positivity)))
      exact (le_of_eq (by ring)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (norm_nonneg _))
        (Real.exp_le_exp.mpr hre_le) (Real.exp_nonneg _) (by positivity))
    · simp [bound, hR x hx]
  have h_bound_int : Integrable bound volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
    exact (((hu_cont.norm.mul continuous_const).mul
        continuous_const).continuousOn.integrableOn_Icc.congr_fun
        (fun x hx ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm) measurableSet_Icc).union
      ((integrableOn_zero (μ := volume) (s := (Icc (-R) R)ᶜ)).congr_fun
        (fun x hx ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm) measurableSet_Icc.compl)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s ↦ (hu_cont.mul (by fun_prop)).aestronglyMeasurable)
    ((hu_cont.mul (by fun_prop)).integrable_of_hasCompactSupport hu_supp.mul_right)
    (hu_cont.mul (continuous_ofReal.mul (by fun_prop))).aestronglyMeasurable
    h_bound h_bound_int (Filter.Eventually.of_forall fun x s _ ↦ by
      simpa [mul_comm (x : ℂ)] using
        ((by simpa using ((hasDerivAt_id' s).sub_const (1 / 2 : ℂ)).mul_const (x : ℂ) :
          HasDerivAt (fun z : ℂ ↦ (z - 1 / 2) * (x : ℂ)) (x : ℂ) s).cexp).const_mul (u x))
    ).2.differentiableAt

private lemma bilatFourier_eq_neg_inv_sq_mul_second_deriv {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) {L : ℝ} (hL1 : 1 ≤ L) (hL : ∀ x : ℝ, L - 1 < |x| → u x = 0)
    {s : ℂ} (hα : s - 1 / 2 ≠ 0) :
    bilatFourier u s = ((s - 1 / 2)⁻¹) ^ 2 *
      ∫ x in (-L)..L, deriv (deriv u) x * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
  set α : ℂ := s - 1 / 2
  have hvanish : ∀ c : ℝ, L ≤ |c| → u c = 0 ∧ deriv u c = 0 := fun c hc ↦ by
    have hev : u =ᶠ[𝓝 c] 0 := Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds c (by norm_num : (0 : ℝ) < 1 / 2)) fun y hy ↦ hL y (by
        have hdist : |y - c| < 1 / 2 := by simpa [Real.dist_eq] using hy
        have := abs_sub_abs_le_abs_sub c y; rw [abs_sub_comm] at this
        linarith [(abs_lt.mp hdist).2])
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; simp⟩
  have hibp : ∀ (f : ℝ → ℂ), Differentiable ℝ f → Continuous (deriv f) →
      f (-L) = 0 → f L = 0 → (∫ x in (-L)..L, f x * Complex.exp (α * (x : ℂ))) =
        -α⁻¹ * ∫ x in (-L)..L, deriv f x * Complex.exp (α * (x : ℂ)) := fun f hf1 hf2 hfn hfp ↦ by
    have hexp_cont : Continuous fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.ofRealCLM.continuous)
    have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (a := -L) (b := L) (u := f) (v := fun t : ℝ ↦ α⁻¹ * Complex.exp (α * (t : ℂ)))
      (u' := deriv f) (v' := fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
      hf1.continuous.continuousOn (hexp_cont.const_mul α⁻¹).continuousOn
      (fun x _ ↦ (hf1 x).hasDerivAt) (fun x _ ↦ by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α).cexp.const_mul α⁻¹
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at h1
        convert h1 using 1; field_simp [hα])
      (hf2.intervalIntegrable _ _) (hexp_cont.intervalIntegrable _ _)
    rw [hfn, hfp, intervalIntegral.integral_add
      (f := fun x ↦ deriv f x * (α⁻¹ * Complex.exp (α * (x : ℂ))))
      (g := fun x ↦ f x * Complex.exp (α * (x : ℂ)))
      ((hf2.mul (hexp_cont.const_mul α⁻¹)).intervalIntegrable _ _)
      ((hf1.continuous.mul hexp_cont).intervalIntegrable _ _)] at h
    simp only [zero_mul, sub_self] at h
    rw [show (∫ x in (-L)..L, deriv f x * (α⁻¹ * Complex.exp (α * (x : ℂ)))) =
        α⁻¹ * ∫ x in (-L)..L, deriv f x * Complex.exp (α * (x : ℂ)) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring] at h
    linear_combination h
  rw [bilatFourier_eq_intervalIntegral (R := L) (by linarith) (fun x hx ↦ hL x (by_contra fun hle ↦
    hx ⟨by linarith [(abs_le.mp (not_lt.mp hle)).1],
        by linarith [(abs_le.mp (not_lt.mp hle)).2]⟩)) s]
  change (∫ x in (-L)..L, u x * Complex.exp (α * (x : ℂ))) = _
  rw [hibp u (hu_diff.differentiable (by decide)) (hu_diff.continuous_deriv (by decide))
        (hvanish (-L) (by rw [abs_neg, abs_of_pos (by linarith)])).1
        (hvanish L (by rw [abs_of_pos (by linarith)])).1,
      hibp (deriv u) hu_diff.differentiable_deriv_two (hu_diff.deriv'.continuous_deriv (le_refl 1))
        (hvanish (-L) (by rw [abs_neg, abs_of_pos (by linarith)])).2
        (hvanish L (by rw [abs_of_pos (by linarith)])).2]; ring

/-- Uniform vertical-strip decay of the bilateral Fourier transform: for every
$u \in C_c^2(\mathbb{R}, \mathbb{C})$ and every $\sigma_0 > 0$, there exists $C > 0$ such that
$\|\widehat{u}(s)\| \le C / (1 + \mathrm{Im}(s)^2)$ whenever $|\mathrm{Re}(s)| \le \sigma_0$. -/
theorem exists_norm_bilatFourier_le_div_one_add_sq {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∃ C > 0, ∀ s : ℂ, |s.re| ≤ σ₀ → ‖bilatFourier u s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset hu_supp
  set L : ℝ := R + 1
  have hL : ∀ x : ℝ, L - 1 < |x| → u x = 0 := fun x hx ↦
    hR x fun hmem ↦ not_lt.mpr (abs_le.mpr hmem) (by dsimp [L] at hx; linarith)
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -L) (b := L)).exists_isMaxOn
    ⟨0, by constructor <;> linarith⟩ hu_diff.continuous.norm.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := (isCompact_Icc (a := -L) (b := L)).exists_isMaxOn
    ⟨0, by constructor <;> linarith⟩ (hu_diff.deriv'.continuous_deriv (le_refl 1)).norm.continuousOn
  set M₀ : ℝ := max ‖u x₀‖ 1; set M₂ : ℝ := max ‖deriv (deriv u) x₂‖ 1
  set E_max : ℝ := Real.exp ((σ₀ + 1) * L)
  set C₁ : ℝ := 4 * L * (M₀ * E_max); set C₂ : ℝ := 4 * L * (M₂ * E_max)
  refine ⟨max C₁ C₂, by positivity, fun s hs ↦ ?_⟩
  have hint_bd : ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → (∀ x ∈ Icc (-L) L, ‖f x‖ ≤ M) →
      ‖∫ x in (-L)..L, f x * Complex.exp ((s - 1 / 2) * (x : ℂ))‖ ≤
        2 * L * (M * E_max) := fun f M hM hf ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * E_max) fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx; rw [norm_mul, Complex.norm_exp]
      have hre : ((s - 1 / 2) * (x : ℂ)).re ≤ (σ₀ + 1) * L := by
        rw [show ((s - 1 / 2) * (x : ℂ)).re = (s.re - 1 / 2) * x by simp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul
          (abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩)
          (abs_le.mpr (Ioc_subset_Icc_self hx)) (abs_nonneg x) (by positivity)))
      exact mul_le_mul (hf x (Ioc_subset_Icc_self hx)) (Real.exp_le_exp.mpr hre)
        (Real.exp_nonneg _) hM).trans_eq
      (by rw [show L - (-L) = 2 * L by ring, abs_of_pos (by linarith)]; ring)
  by_cases him : |s.im| ≤ 1
  · have hden_le : 1 + s.im ^ 2 ≤ 2 := by nlinarith [abs_le.mp him]
    rw [bilatFourier_eq_intervalIntegral (R := L) (by linarith)
      (fun x hx ↦ hL x (by_contra fun hle ↦ hx ⟨by linarith [(abs_le.mp (not_lt.mp hle)).1],
        by linarith [(abs_le.mp (not_lt.mp hle)).2]⟩)) s]
    exact ((hint_bd u M₀ (by positivity) fun x hx ↦ (hx₀ hx).trans (le_max_left _ _)).trans_eq
      (by dsimp [C₁]; ring)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      hden_le).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · push Not at him
    have hα : s - 1 / 2 ≠ 0 := fun h ↦ by
      have h1 : s.im = 0 := by have := congrArg Complex.im h; simpa using this
      rw [h1, abs_zero] at him; linarith
    have hden_le : 1 + s.im ^ 2 ≤ 2 * ‖s - 1 / 2‖ ^ 2 := by
      have h2 : s.im ^ 2 ≤ ‖s - 1 / 2‖ ^ 2 := by
        rw [← sq_abs s.im]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
          (by simpa using Complex.abs_im_le_norm (s - 1 / 2))
      have h3 : (1 : ℝ) ≤ s.im ^ 2 := by rw [← sq_abs s.im]; nlinarith [abs_nonneg s.im]
      linarith
    rw [bilatFourier_eq_neg_inv_sq_mul_second_deriv hu_diff (by dsimp [L]; linarith) hL hα,
      norm_mul, norm_pow, norm_inv]
    refine (mul_le_mul_of_nonneg_left (hint_bd (deriv (deriv u)) M₂ (by positivity)
      fun x hx ↦ (hx₂ hx).trans (le_max_left _ _)) (by positivity)).trans
      (le_trans ?_ (div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by positivity)))
    rw [inv_pow, ← div_eq_inv_mul,
      div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hα)) (by positivity)]
    dsimp [C₂]; nlinarith [show 0 ≤ 2 * L * (M₂ * E_max) by positivity]

/-- **Fourier inversion along the critical line $\mathrm{Re}(s) = 1/2$** for
$u \in C_c^2(\mathbb{R}, \mathbb{C})$. -/
theorem bilatFourier_inversion {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) (x : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ))) = u x := by
  have hrel : ∀ r : ℝ, bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) =
      𝓕 u (-r / (2 * Real.pi)) := fun r ↦ by
    rw [bilatFourier_def, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm (u y)]; congr 2
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat]; field_simp [Real.pi_ne_zero]; ring
  obtain ⟨C, hC, hdecay⟩ := exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp zero_lt_one
  have hint_fourier : Integrable (𝓕 u) := by
    refine ((integrable_inv_one_add_sq.const_mul C).mono'
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        (hu_diff.continuous.integrable_of_hasCompactSupport hu_supp)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_))
    rw [show 𝓕 u w = bilatFourier u (1 / 2 + Complex.I * ((-2 * Real.pi * w : ℝ) : ℂ)) by
      rw [hrel]; field_simp [Real.pi_ne_zero]]
    refine (hdecay _ (by norm_num)).trans ?_
    have him : (1 / 2 + Complex.I * ((-2 * Real.pi * w : ℝ) : ℂ)).im = -2 * Real.pi * w := by simp
    rw [him, div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC.le
    have hpi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [show (-2 * Real.pi * w) ^ 2 = (2 * Real.pi) ^ 2 * w ^ 2 by ring]; nlinarith [sq_nonneg w]
  have hinv_x : (𝓕⁻ (𝓕 u)) x = u x := congrFun (hu_diff.continuous.fourierInv_fourier_eq
    (hu_diff.continuous.integrable_of_hasCompactSupport hu_supp) hint_fourier) x
  rw [Real.fourierInv_eq] at hinv_x
  let a : ℝ := -(2 * Real.pi)⁻¹
  have hchange := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (w : ℂ) * (x : ℂ)) * 𝓕 u w) a
  have habs_inv : |a⁻¹| = 2 * Real.pi := by
    dsimp only [a]; rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  have hscale : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ r : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℝ) : ℂ) * (x : ℂ)) *
        𝓕 u (a * r) = u x := by
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [← hinv_x, hchange, habs_inv, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial, ofReal_mul, ofReal_ofNat, smul_eq_mul]; congr 2; ring
  convert hscale using 1
  rw [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only; rw [show a * r = -r / (2 * Real.pi) by dsimp [a]; ring, hrel r,
    mul_comm (𝓕 u (-r / (2 * Real.pi)))]; congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- Conjugate-reflection identity for the bilateral Fourier transform:
$\widehat{\widetilde{u}}(s) = \overline{\widehat{u}(1 - \overline{s})}$ where
$\widetilde{u}(x) = \overline{u(-x)}$. -/
theorem bilatFourier_conj_reflect (u : ℝ → ℂ) (s : ℂ) :
    bilatFourier (fun x ↦ starRingEnd ℂ (u (-x))) s =
      starRingEnd ℂ (bilatFourier u (1 - starRingEnd ℂ s)) := by
  rw [bilatFourier_def, bilatFourier_def, ← integral_conj, ← integral_neg_eq_self (μ := volume)
    (fun x : ℝ ↦ starRingEnd ℂ (u x * Complex.exp ((1 - starRingEnd ℂ s - 1 / 2) * (x : ℂ))))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 1
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  simp only [map_mul, map_sub, map_one, Complex.conj_conj, map_neg, Complex.conj_ofReal,
    Complex.ofReal_neg, hhalf]; congr 1; ring

/-- Exponential-shift identity for the bilateral Fourier transform: multiplying $u(x)$ by
$e^{ax}$ shifts the transform argument from $s$ to $s + a$. -/
theorem bilatFourier_exp_mul (u : ℝ → ℂ) (a : ℝ) (s : ℂ) :
    bilatFourier (fun x ↦ u x * Complex.exp ((a : ℂ) * (x : ℂ))) s =
      bilatFourier u (s + (a : ℂ)) := by
  rw [bilatFourier_def, bilatFourier_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)

/-! ### 2. Convergence of Spectral, Archimedean, and Prime-Power Terms -/

section Convergence

variable {F : SelbergLFunction}

private lemma xiFunction_analyticOrderAt_ne_top (hF : F.IsSelbergClass) (z : ℂ) :
    analyticOrderAt F.xiFunction z ≠ ⊤ := fun htop ↦
  hF.xiFunction_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hF.xiEntire.analyticAt).mp htop)
      2)

private lemma xiFunction_divisor_toNat_eq (hF : F.IsSelbergClass) (z : ℂ) :
    (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat = analyticOrderNatAt F.xiFunction z ∧
      (F.xiFunction z = 0 ↔ 0 < (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) := by
  have hmer : MeromorphicOn F.xiFunction Set.univ :=
    fun w _ ↦ (hF.xiEntire.analyticAt w).meromorphicAt
  have hntop := xiFunction_analyticOrderAt_ne_top hF z
  have hdiv : (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat =
      analyticOrderNatAt F.xiFunction z := by
    rw [MeromorphicOn.divisor_apply hmer (Set.mem_univ z),
      (hF.xiEntire.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hntop]; simp
  refine ⟨hdiv, ?_⟩; rw [hdiv]; constructor
  · intro hz0; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hne0 : analyticOrderAt F.xiFunction z ≠ 0 := by
      rw [ne_eq, analyticOrderAt_eq_zero]; push Not; exact ⟨hF.xiEntire.analyticAt z, hz0⟩
    exact hne0 (by rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero])
  · intro hpos; by_contra hne
    have h0 : analyticOrderAt F.xiFunction z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
    simp [analyticOrderNatAt, h0] at hpos

/-- Absolute summability of the spectral zero sum
$\sum_\rho \mathrm{ord}_\rho(\xi_F) \widehat{u}(\rho)$ for every $F \in \mathcal{S}$ and
$u \in C_c^2(\mathbb{R}, \mathbb{C})$. -/
theorem IsSelbergClass.summable_analyticOrderNatAt_mul_bilatFourier (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    Summable fun ρ : {ρ : ℂ // F.xiFunction ρ = 0} ↦
      (analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val := by
  refine Summable.of_norm ?_
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp zero_lt_one
  obtain ⟨C_z, hC_z, hband⟩ := hF.exists_zeroCount_band_le_log
  have hfin_band : ∀ k : ℤ, ({s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} ∩
      Function.support
        (fun z ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat)).Finite := fun k ↦ by
    have hfin := TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support_of_isCompact (f := F.xiFunction) (U := Set.univ)
        (R := closedBall 0 (|(k : ℝ)| + 2) ∩
          Function.support (MeromorphicOn.divisor F.xiFunction Set.univ))
        (isCompact_closedBall 0 (|(k : ℝ)| + 2)) (subset_univ _) inter_subset_left)
    refine hfin.subset fun z ⟨⟨hz1, hz2⟩, hz_supp⟩ ↦
      ⟨⟨?_, fun h0 ↦ hz_supp (by simp [h0])⟩, hz_supp⟩
    have hre := hF.re_mem_Icc_of_xiFunction_eq_zero ((xiFunction_divisor_toNat_eq hF z).2.mpr
      (Nat.pos_of_ne_zero (Function.mem_support.mp hz_supp)))
    have him_abs : |z.im| ≤ |(k : ℝ)| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (k : ℝ)], by linarith [le_abs_self (k : ℝ)]⟩
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (by linarith [(abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩ : |z.re| ≤ 1)])
  let P : ℤ → Set {ρ : ℂ // F.xiFunction ρ = 0} := fun k ↦ {ρ | ⌊ρ.val.im⌋ = k}
  have hfin_k : ∀ k : ℤ, (P k).Finite := fun k ↦
    ((hfin_band k).preimage Subtype.val_injective.injOn).subset fun ρ (hρ : ⌊ρ.val.im⌋ = k) ↦
      ⟨⟨hρ ▸ Int.floor_le ρ.val.im, by
        have := Int.lt_floor_add_one ρ.val.im; rw [hρ] at this; exact_mod_cast this.le⟩,
       Function.mem_support.mpr ((xiFunction_divisor_toNat_eq hF ρ.val).2.mp ρ.property).ne'⟩
  let g : {ρ : ℂ // F.xiFunction ρ = 0} → ℝ :=
    fun ρ ↦ ‖(analyticOrderNatAt F.xiFunction ρ.val : ℂ) * bilatFourier u ρ.val‖
  let maj : ℤ → ℝ := fun k ↦ 3 * C_u * C_z * Real.log (|(k : ℝ)| + 2) / (1 + (k : ℝ) ^ 2)
  have hmaj_sum : Summable maj := by
    have hnat :
        Summable fun n : ℕ ↦ 3 * C_u * C_z * Real.log ((n : ℝ) + 2) / (1 + (n : ℝ) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      refine (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
        (add_left_injective 1)).mul_left (12 * C_u * C_z)).of_nonneg_of_le (fun n ↦ by
          have : 0 ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
          positivity) (fun n ↦ ?_)
      set m : ℕ := n + 1
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hpow : (m : ℝ) ^ (1 / 2 : ℝ) ≤ ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (1 + (m : ℝ) ^ 2) := by
        rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
          ← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
        linarith
      rw [div_le_iff₀ (by positivity)]; dsimp only [Function.comp_apply, m]
      calc 3 * C_u * C_z * Real.log ((m : ℝ) + 2)
          ≤ 3 * C_u * C_z * (4 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
            gcongr; exact log_add_two_le_four_rpow_half hm1
        _ ≤ 12 * C_u * C_z * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (1 + (m : ℝ) ^ 2) := by
            nlinarith [show 0 ≤ 12 * C_u * C_z by positivity]
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n ↦ by
        dsimp [maj]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
      hnat.congr fun n ↦ by
        dsimp [maj]
        simp [Int.cast_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩
  rw [← (Equiv.sigmaPreimageEquiv (fun ρ : {ρ : ℂ // F.xiFunction ρ =
      0} ↦ ⌊ρ.val.im⌋)).summable_iff]
  refine (summable_sigma_of_nonneg (f := fun p : Σ k : ℤ, P k ↦ g p.2)
    (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ by
      let _ : Fintype (P k) := (hfin_k k).fintype
      exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ absurd (Finset.mem_univ x) hx,
    hmaj_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
  let _ : Fintype (P k) := (hfin_k k).fintype; rw [tsum_fintype]
  have hfl1 : ∀ ρ : P k, (k : ℝ) ≤ ρ.val.val.im := fun ρ ↦ by
    have h : ⌊ρ.val.val.im⌋ = k := ρ.property; simpa [h] using Int.floor_le ρ.val.val.im
  have hfl2 : ∀ ρ : P k, ρ.val.val.im ≤ (k : ℝ) + 1 := fun ρ ↦ by
    have h : ⌊ρ.val.val.im⌋ = k := ρ.property
    have hlt := Int.lt_floor_add_one ρ.val.val.im; rw [h] at hlt; exact_mod_cast hlt.le
  have hinv_le : ∀ ρ : P k, 1 / (1 + ρ.val.val.im ^ 2) ≤ 3 / (1 + (k : ℝ) ^ 2) := fun ρ ↦ by
    have hk1 := hfl1 ρ; have hk2 := hfl2 ρ
    have hsq : (k : ℝ) ^ 2 ≤ 3 * ρ.val.val.im ^ 2 + 2 := by
      by_cases hk0 : (0 : ℝ) ≤ (k : ℝ)
      · nlinarith
      · push Not at hk0; nlinarith [sq_nonneg ((k : ℝ) + 1 - ρ.val.val.im),
          sq_nonneg ((k : ℝ) + 1 + ρ.val.val.im), sq_nonneg ((k : ℝ) + 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum_ord : (∑ ρ : P k, (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ)) ≤
      (TauCeti.zeroCount F.xiFunction Set.univ
        {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1} : ℝ) := by
    rw [← Nat.cast_sum]; refine Nat.cast_le.mpr ?_; rw [TauCeti.zeroCount_def]
    change _ ≤ ∑ᶠ z ∈ {s : ℂ | (k : ℝ) ≤ s.im ∧ s.im ≤ (k : ℝ) + 1},
      (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat
    have himg : (Finset.univ.image (fun ρ : P k ↦ ρ.val.val)).sum
        (fun z : ℂ ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) =
        ∑ ρ : P k, (MeromorphicOn.divisor F.xiFunction Set.univ ρ.val.val).toNat :=
      Finset.sum_image fun ρ₁ _ ρ₂ _ h ↦ Subtype.ext (Subtype.ext h)
    rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum
        (f := fun z ↦ (MeromorphicOn.divisor F.xiFunction Set.univ z).toNat) (hfin_band k),
      Finset.sum_congr rfl fun ρ _ ↦ ((xiFunction_divisor_toNat_eq hF ρ.val.val).1).symm, ← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
    rcases Finset.mem_image.mp hz with ⟨ρ, _, rfl⟩
    exact (hfin_band k).mem_toFinset.mpr ⟨⟨hfl1 ρ, hfl2 ρ⟩,
      Function.mem_support.mpr ((xiFunction_divisor_toNat_eq hF ρ.val.val).2.mp ρ.val.property).ne'⟩
  calc ∑ ρ : P k, g ρ
      ≤ ∑ ρ : P k, (3 * C_u / (1 +
          (k : ℝ) ^ 2)) * (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ) :=
        Finset.sum_le_sum fun ρ _ ↦ by
          dsimp only [g]; rw [norm_mul, Complex.norm_natCast]
          have hre := hF.re_mem_Icc_of_xiFunction_eq_zero ρ.val.property
          have hre1 : |ρ.val.val.re| ≤ 1 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
          calc (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ) * ‖bilatFourier u ρ.val.val‖
              ≤ (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ) * (C_u / (1 +
                  ρ.val.val.im ^ 2)) := by
                gcongr; exact hdecay ρ.val.val hre1
            _ ≤ (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ) * (C_u * (3 / (1 +
                (k : ℝ) ^ 2))) := by
                rw [div_eq_mul_inv, ← one_div]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinv_le ρ) hC_u.le)
                  (Nat.cast_nonneg _)
            _ = _ := by ring
    _ = (3 * C_u / (1 +
        (k : ℝ) ^ 2)) * ∑ ρ : P k, (analyticOrderNatAt F.xiFunction ρ.val.val : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (3 * C_u / (1 + (k : ℝ) ^ 2)) * (C_z * Real.log (|(k : ℝ)| + 2)) := by
        gcongr; exact hsum_ord.trans (hband (k : ℝ))
    _ = maj k := by dsimp [maj]; ring

private lemma exists_norm_digamma_gammaParam_le_log (hF : F.IsSelbergClass) :
    ∃ C > 0, ∀ (j : Fin F.numGamma) (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C * Real.log (|r| + 2) := by
  have hj_bound : ∀ j : Fin F.numGamma, ∃ C_j > 0, ∀ (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C_j * Real.log (|r| + 2) := fun j ↦ by
    have hlam := hF.gammaScale_pos j; have hmu := hF.gammaShift_re_nonneg j
    set δ₀ : ℝ := F.gammaScale j / 2; have hδ₀ : 0 < δ₀ := by positivity
    set K_hi : ℝ := F.gammaScale j * 3 + ‖F.gammaShift j‖ + 2
    have hK_hi_pos : 0 < K_hi := by dsimp [K_hi]; positivity
    set B_j : ℝ := 5 / δ₀ + max (|Real.log δ₀|) (Real.log K_hi) + Real.pi / 2
    have hB_pos : 0 < B_j := by
      dsimp only [B_j]
      linarith [le_trans (abs_nonneg (Real.log δ₀)) (le_max_left _ (Real.log K_hi)),
        show (0 : ℝ) < 5 / δ₀ by positivity, Real.pi_pos]
    refine ⟨4 * B_j + 2, by linarith, fun σ r hσ ↦ ?_⟩
    set w : ℂ := (F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) + F.gammaShift j
    have hw_re : δ₀ ≤ w.re := by
      rw [show w.re = F.gammaScale j * σ + (F.gammaShift j).re by simp [w]]
      dsimp [δ₀]; nlinarith [hσ.1]
    have hw_norm_lo : δ₀ ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hw_norm_hi : ‖w‖ ≤ K_hi * (|r| + 2) := by
      have h1 :=
        norm_add_le ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ))) (F.gammaShift j)
      have h2 : ‖(σ : ℂ) + Complex.I * (r : ℂ)‖ ≤ 2 + |r| := (norm_add_le _ _).trans
        (by simp; linarith [(abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩ : |σ| ≤ 2)])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam] at h1
      dsimp only [K_hi]; nlinarith [abs_nonneg r, norm_nonneg (F.gammaShift j)]
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
      exact Complex.abs_arg_le_pi_div_two_iff.mpr (lt_of_lt_of_le hδ₀ hw_re).le
    have hdig := (Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (by positivity : 0 < Real.pi / 2) (by linarith [Real.pi_pos]) harg).trans
      (div_le_div_of_nonneg_left (by rw [Real.cos_pi_div_two]; positivity) hδ₀ hw_norm_lo)
    rw [Real.cos_pi_div_two] at hdig
    have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by simp [Complex.log_re, Complex.log_im]; linarith)
    have hlog2_int := one_le_two_mul_log_add_two r
    set M_lk : ℝ := max (|Real.log δ₀|) (Real.log K_hi) + 1
    have hM_lk1 : (1 : ℝ) ≤ M_lk := by
      dsimp [M_lk]; linarith [abs_nonneg (Real.log δ₀), le_max_left (|Real.log δ₀|) (Real.log K_hi)]
    have hlogr_nn : 0 ≤ Real.log (|r| + 2) := Real.log_nonneg (by linarith [abs_nonneg r])
    have habs_log : |Real.log ‖w‖| ≤ 2 * M_lk * Real.log (|r| + 2) := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have := Real.log_le_log hδ₀ hw_norm_lo; have := neg_abs_le (Real.log δ₀)
        have : |Real.log δ₀| ≤ M_lk := (le_max_left _ _).trans (by dsimp [M_lk]; linarith)
        nlinarith [abs_nonneg (Real.log δ₀)]
      · have h1 := (Real.log_le_log (lt_of_lt_of_le hδ₀ hw_norm_lo) hw_norm_hi).trans_eq
          (Real.log_mul hK_hi_pos.ne' (by positivity))
        have h2 : Real.log K_hi ≤ M_lk - 1 := by
          dsimp [M_lk]; linarith [le_max_right (|Real.log δ₀|) (Real.log K_hi)]
        nlinarith
    have hnorm_w : ‖Complex.digamma w‖ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w‖ := by
      simpa using norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
    have hBj_eq : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / δ₀ + Real.pi / 2 ≤ B_j := by
      dsimp only [B_j]; norm_num
    have hb2 := mul_le_mul_of_nonneg_right (show 2 * M_lk ≤ 2 * B_j + 2 by
      dsimp only [M_lk, B_j]; linarith [show (0 : ℝ) < 5 / δ₀ by positivity, Real.pi_pos]) hlogr_nn
    linarith [show B_j ≤ 2 * B_j * Real.log (|r| + 2) by nlinarith,
      show (4 * B_j + 2) * Real.log (|r| + 2) =
        2 * B_j * Real.log (|r| + 2) + (2 * B_j + 2) * Real.log (|r| + 2) by ring]
  choose C_j hC_j hbd_j using hj_bound
  refine ⟨∑ j : Fin F.numGamma, C_j j + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hC_j j).le) zero_lt_one,
    fun j σ r hσ ↦ (hbd_j j σ r hσ).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun i _ ↦ (hC_j i).le) (Finset.mem_univ j)).trans (by linarith))
      (Real.log_nonneg (by linarith [abs_nonneg r])))⟩

private lemma integrable_log_abs_add_two_div_one_add_sq :
    Integrable (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) := by
  have hcont : Continuous (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) :=
    (Continuous.log (f := fun r : ℝ ↦ |r| + 2) (continuous_abs.add continuous_const) fun r ↦ by
      linarith [abs_nonneg r]).div (by fun_prop) fun r ↦ by positivity
  have hIoi : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
      4).mono' hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    rw [mem_Ioi] at hr
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg r])) (by positivity)),
      abs_of_pos (by linarith), div_le_iff₀ (by positivity)]
    exact (log_add_two_le_four_rpow_half hr.le).trans ((le_of_eq (by
      rw [mul_assoc, ← Real.rpow_add (by linarith), show (-3 / 2 : ℝ) + 2 = 1 / 2 by norm_num] :
      4 * r ^ (1 / 2 : ℝ) = 4 * r ^ (-3 / 2 : ℝ) * r ^ (2 : ℝ))).trans
      (by rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  have hIic : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Iic (-1)) := by
    have hmap : Measure.map (fun r : ℝ ↦ -r) (volume.restrict (Ioi 1)) =
        volume.restrict (Iio (-1)) := by
      rw [show Ioi (1 : ℝ) = Neg.neg ⁻¹' Iio (-1) by ext x; simp,
        ← Measure.restrict_map measurable_neg measurableSet_Iio,
        Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hIio : IntegrableOn (fun r : ℝ ↦ Real.log (|r| + 2) / (1 + r ^ 2)) (Iio (-1)) := by
      rw [IntegrableOn, ← hmap,
        integrable_map_measure (hmap ▸ hcont.aestronglyMeasurable) measurable_neg.aemeasurable]
      exact hIoi.congr_fun (fun r _ ↦ by simp only [Function.comp_apply, abs_neg, neg_sq])
        measurableSet_Ioi
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Iic (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) by
    ext r; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : r ≤ -1
    · exact Or.inl h1
    · by_cases h2 : r ≤ 1
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inr (by linarith))]
  exact hIic.union (hcont.continuousOn.integrableOn_Icc.union hIoi)

private lemma differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hΓ_an : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < z.re from hz]).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  exact fun z hz ↦ ((hΓ_an z hz).deriv.differentiableAt.div (hΓ_an z hz).differentiableAt
    (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt

private lemma continuous_gammaDigammaSum (hF : F.IsSelbergClass) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun r : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j) :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    (differentiableOn_digamma_re_pos.continuousOn.comp_continuous (by fun_prop) fun r ↦ by
      change 0 < ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j).re
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_self, add_zero]
      linarith [mul_pos (hF.gammaScale_pos j) hσ, hF.gammaShift_re_nonneg j])

private lemma norm_gammaDigammaSum_le (hF : F.IsSelbergClass) {C_ψ : ℝ}
    (hdig : ∀ (j : Fin F.numGamma) (σ r : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + Complex.I * (r : ℂ)) +
        F.gammaShift j)‖ ≤ C_ψ * Real.log (|r| + 2))
    {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (r : ℝ) :
    ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j)‖ ≤
      (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
  calc ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
          Complex.digamma ((F.gammaScale j : ℂ) * ((σ : ℂ) + (r : ℂ) * I) + F.gammaShift j)‖
      ≤ ∑ j : Fin F.numGamma, F.gammaScale j * (C_ψ * Real.log (|r| + 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hF.gammaScale_pos j),
            mul_comm (r : ℂ) I]
          exact mul_le_mul_of_nonneg_left (hdig j σ r hσ) (hF.gammaScale_pos j).le)
    _ = (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
        rw [← Finset.sum_mul, mul_assoc]

/-- Integrability of the critical-line archimedean Gamma/digamma factor against
$\widehat{u}(1/2 + ir)$ for every $F \in \mathcal{S}$ and $u \in C_c^2(\mathbb{R}, \mathbb{C})$. -/
theorem IsSelbergClass.integrable_weilArchimedean (hF : F.IsSelbergClass)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) :
    Integrable fun r : ℝ ↦
      bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
        ((Real.log F.conductor : ℂ) +
          ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
            (Complex.digamma
                ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
              starRingEnd ℂ
                (Complex.digamma
                  ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))) := by
  obtain ⟨C_u, hC_u, hdecay⟩ :=
    exists_norm_bilatFourier_le_div_one_add_sq hu_diff hu_supp zero_lt_one
  obtain ⟨C_ψ, hC_ψ, hdig⟩ := exists_norm_digamma_gammaParam_le_log hF
  have hcont_s : Continuous fun r : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) := by
    convert continuous_gammaDigammaSum hF (by norm_num : (0 : ℝ) < 1 / 2) using 6; push_cast; ring
  have hsplit : ∀ r : ℝ, (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
        starRingEnd ℂ (Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))) =
      (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)) +
        starRingEnd ℂ (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
          Complex.digamma
            ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)) := fun r ↦ by
    simp only [mul_add, Finset.sum_add_distrib, map_sum, map_mul, Complex.conj_ofReal]
  have hcont_sum : Continuous fun r : ℝ ↦ ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
        starRingEnd ℂ (Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j))) := by
    simp_rw [hsplit]; exact hcont_s.add (continuous_star.comp hcont_s)
  set K_arch : ℝ := 2 * |Real.log F.conductor| + 2 * (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ
  refine (integrable_log_abs_add_two_div_one_add_sq.const_mul (C_u * K_arch)).mono'
    (((differentiable_bilatFourier hu_diff hu_supp).continuous.comp (by fun_prop)).mul
      (continuous_const.add hcont_sum)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul]; have hlog2 := one_le_two_mul_log_add_two r
  have h1 : ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)‖ ≤
      (∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2) := by
    convert norm_gammaDigammaSum_le hF hdig (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 2) r using 5
    push_cast; ring
  have hsum_bd : ‖∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
        starRingEnd ℂ (Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))‖ ≤
      2 * ((∑ j : Fin F.numGamma, F.gammaScale j) * C_ψ * Real.log (|r| + 2)) := by
    rw [hsplit]; have := norm_add_le (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j))
      (starRingEnd ℂ (∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
        Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))
    rw [Complex.norm_conj] at this; linarith
  have harch_le : ‖(Real.log F.conductor : ℂ) + ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
        starRingEnd ℂ (Complex.digamma
          ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))‖ ≤
      K_arch * Real.log (|r| + 2) := by
    have htri := (norm_add_le _ _).trans (add_le_add
      (by simp : ‖(Real.log F.conductor : ℂ)‖ ≤ |Real.log F.conductor|) hsum_bd)
    dsimp only [K_arch]; nlinarith [abs_nonneg (Real.log F.conductor)]
  exact (mul_le_mul (by simpa using hdecay (1 / 2 + Complex.I * (r : ℂ)) (by norm_num))
    harch_le (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Convergence

private lemma hasFiniteSupport_weilPrimeBranch (c : ℕ → ℂ) {u : ℝ → ℂ}
    (hu_supp : HasCompactSupport u) (ε : ℝ) (hε : |ε| = 1) :
    Function.HasFiniteSupport fun m : ℕ ↦ c m * u (ε * Real.log (m : ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset hu_supp
  refine (Finset.finite_toSet (Finset.range (⌊Real.exp R⌋₊ + 2))).subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm; rw [Finset.coe_range, mem_Iio]; by_contra hle; push Not at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_gt : R < Real.log (m : ℝ) := (Real.lt_log_iff_exp_lt hm_pos).mpr
    ((Nat.lt_floor_add_one (Real.exp R)).trans_le
      (by exact_mod_cast (by omega : ⌊Real.exp R⌋₊ + 1 ≤ m)))
  exact hm (by simp [hR (ε * Real.log (m : ℝ)) fun hmem ↦ by
    have habs : |ε * Real.log (m : ℝ)| ≤ R := abs_le.mpr hmem
    rw [abs_mul, hε, one_mul, abs_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))]
      at habs
    linarith])

/-- When $u$ has compact support, the prime-power sum in the Weil explicit formula has finite
support. -/
theorem hasFiniteSupport_weilPrimeSum (F : SelbergLFunction)
    {u : ℝ → ℂ} (hu_supp : HasCompactSupport u) :
    Function.HasFiniteSupport fun m : ℕ ↦
      (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
        (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
          u (-Real.log (m : ℝ)) := by
  have h1 := hasFiniteSupport_weilPrimeBranch
    (fun m ↦ F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) hu_supp 1 abs_one
  have h2 := hasFiniteSupport_weilPrimeBranch
    (fun m ↦ starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) hu_supp (-1)
    (by norm_num)
  refine (h1.union h2).subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm; rw [Set.mem_union, Function.mem_support, Function.mem_support]
  by_contra hboth; push Not at hboth
  simp only [one_mul, neg_mul] at hboth
  rw [hboth.1, hboth.2, add_zero] at hm
  exact hm rfl

/-- Summability of the prime-power sum in the Weil explicit formula when $u$ has compact
support. -/
theorem summable_weilPrimeSum (F : SelbergLFunction)
    {u : ℝ → ℂ} (hu_supp : HasCompactSupport u) :
    Summable fun m : ℕ ↦
      (F.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
        (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
          u (-Real.log (m : ℝ)) := by
  have hfin := hasFiniteSupport_weilPrimeSum F hu_supp
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm ↦
    by_contra fun h0 ↦ hm (hfin.mem_toFinset.mpr h0)

end SelbergLFunction

end SelbergClass
