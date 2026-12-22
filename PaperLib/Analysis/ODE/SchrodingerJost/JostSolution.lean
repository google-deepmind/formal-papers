/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SchrodingerJost.CaratheodorySol
public import PaperLib.Analysis.ODE.SchrodingerJost.FaddeevPotential
public import PaperLib.Analysis.ODE.SchrodingerJost.LevinKernel
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Jost Solutions of the 1D Schrödinger Equation via Levin Representations

Construction of the right and left Jost solutions `ODE.jostRight` and `ODE.jostLeft` of
`-y'' + Q(x) y = ρ² y` for Faddeev–Marchenko potentials `Q ∈ L_{1,1}(ℝ)` and `0 ≤ ρ.im` via
Levin's integral representations, together with their `x → ±∞` asymptotics (for both `y` and `y'`),
conjugation symmetries, Volterra integral equations, and Carathéodory solution proofs under standard
Lean axioms.

## Main declarations

- `ODE.jostRight`, `ODE.jostLeft`, `ODE.jostRight_def`, `ODE.jostRight_apply`, `ODE.jostLeft_def`,
  `ODE.jostLeft_apply`, `ODE.jostLeft_eq_levin`, `ODE.jostRight_zero`, `ODE.jostLeft_zero`,
  `ODE.jostRight_star`, `ODE.jostLeft_star`.
- Asymptotics: `ODE.IsFaddeevPotential.tendsto_jostRight_mul_exp_atTop`,
  `ODE.IsFaddeevPotential.tendsto_jostLeft_mul_exp_atBot`,
  `ODE.IsFaddeevPotential.tendsto_deriv_jostRight_mul_exp_atTop`,
  `ODE.IsFaddeevPotential.tendsto_deriv_jostLeft_mul_exp_atBot`.
- ODE solutions: `ODE.IsFaddeevPotential.isSchrodingerSol_jostRight`,
  `ODE.IsFaddeevPotential.isSchrodingerSol_jostLeft`.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Metric Set Topology

private lemma continuousAt_setIntegral_Ioi_of_dom {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₀ : X} {a : X → ℝ} {F : X → ℝ → E} {bound : ℝ → ℝ} (ha : ContinuousAt a p₀)
    (hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioi (a p))))
    (hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ s ∂volume, a p < s → ‖F p s‖ ≤ bound s)
    (hbn : ∀ᵐ s ∂volume, 0 ≤ bound s) (hint : Integrable bound volume)
    (hpt : ∀ᵐ s ∂volume, a p₀ < s → ContinuousAt (fun p ↦ F p s) p₀) :
    ContinuousAt (fun p ↦ ∫ s in Ioi (a p), F p s) p₀ := by
  have hrew : (fun p ↦ ∫ s in Ioi (a p), F p s) = fun p ↦ ∫ s, (Ioi (a p)).indicator (F p) s :=
    funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm
  rw [hrew]; refine continuousAt_of_dominated ?_ ?_ hint ?_
  · filter_upwards [hmeas] with p hp
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hp
  · filter_upwards [hbound] with p hp
    filter_upwards [hp, hbn] with s hs h0
    by_cases hlt : a p < s
    · simpa [hlt] using hs hlt
    · simpa [hlt] using h0
  · filter_upwards [hpt, compl_mem_ae_iff.mpr (measure_singleton (a p₀))] with s hs hne
    rcases Ne.lt_or_gt hne with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : X ↦ (0 : E)) p₀).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Ioi_mem_nhds hlt)] with p hp
      simp [not_lt.mpr (mem_Ioi.mp hp).le]
    · refine (hs hgt).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Iio_mem_nhds hgt)] with p hp; simp [mem_Iio.mp hp]

private lemma continuous_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) : Continuous (fun x : ℝ ↦ ∫ s in Ioi x, f s) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_setIntegral_Ioi_of_dom continuousAt_id
    (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.restrict)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm
    (Filter.Eventually.of_forall fun _ _ ↦ continuousAt_const)

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp

private lemma norm_exp_I_mul_ofReal (ρ : ℂ) (y : ℝ) :
    ‖Complex.exp (Complex.I * ρ * (y : ℂ))‖ = Real.exp (-ρ.im * y) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

private lemma norm_exp_I_mul_ofReal_le_one {ρ : ℂ} (hρ : 0 ≤ ρ.im) {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (Complex.I * ρ * (y : ℂ))‖ ≤ 1 := by
  rw [norm_exp_I_mul_ofReal, Real.exp_le_one_iff]; nlinarith

private noncomputable def jostCosKernel (ρ : ℂ) (u : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.exp (Complex.I * ρ * (u : ℂ)) + Complex.exp (-Complex.I * ρ * (u : ℂ)))

private noncomputable def jostSinKernel (ρ : ℂ) (u : ℝ) : ℂ := ∫ w in (0 : ℝ)..u, jostCosKernel ρ w

private lemma continuous_jostCosKernel (ρ : ℂ) : Continuous (jostCosKernel ρ) := by
  unfold jostCosKernel; fun_prop

private lemma hasDerivAt_jostSinKernel (ρ : ℂ) (u : ℝ) :
    HasDerivAt (jostSinKernel ρ) (jostCosKernel ρ u) u := intervalIntegral.integral_hasDerivAt_right
  ((continuous_jostCosKernel ρ).intervalIntegrable 0 u)
  (continuous_jostCosKernel ρ).aestronglyMeasurable.stronglyMeasurableAtFilter
  (continuous_jostCosKernel ρ).continuousAt

private lemma hasDerivAt_jostCosKernel (ρ : ℂ) (u : ℝ) :
    HasDerivAt (jostCosKernel ρ) (-ρ ^ 2 * jostSinKernel ρ u) u := by
  let S : ℝ → ℂ := fun w ↦
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * ρ * (w : ℂ)) - Complex.exp (-Complex.I * ρ * (w : ℂ)))
  have hS : ∀ w : ℝ, HasDerivAt S (Complex.I * ρ * jostCosKernel ρ w) w := fun w ↦
    (((hasDerivAt_cexp_const_mul (Complex.I * ρ) w).sub
      (hasDerivAt_cexp_const_mul (-Complex.I * ρ) w)).const_mul (1 / 2 : ℂ)).congr_deriv
      (by dsimp [jostCosKernel]; ring)
  have hSu : S u = Complex.I * ρ * jostSinKernel ρ u := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u) (fun w _ ↦ hS w)
      (((continuous_jostCosKernel ρ).const_mul _).intervalIntegrable 0 u)
    rw [intervalIntegral.integral_const_mul, show S 0 = 0 by simp [S], sub_zero] at hftc
    exact hftc.symm
  exact (((hasDerivAt_cexp_const_mul (Complex.I * ρ) u).add
    (hasDerivAt_cexp_const_mul (-Complex.I * ρ) u)).const_mul (1 / 2 : ℂ)).congr_deriv <| by
      calc (1 / 2 : ℂ) * (Complex.I * ρ * Complex.exp (Complex.I * ρ * (u : ℂ)) +
              -Complex.I * ρ * Complex.exp (-Complex.I * ρ * (u : ℂ)))
          = Complex.I * ρ * S u := by dsimp [S]; ring
        _ = (Complex.I ^ 2) * ρ ^ 2 * jostSinKernel ρ u := by rw [hSu]; ring
        _ = -ρ ^ 2 * jostSinKernel ρ u := by rw [Complex.I_sq]; ring

private lemma two_mul_jostSinKernel_mul_exp (ρ : ℂ) (v d : ℝ) :
    (2 : ℂ) * jostSinKernel ρ v * Complex.exp (Complex.I * ρ * (d : ℂ)) =
      ∫ t in (d - v)..(v + d), Complex.exp (Complex.I * ρ * (t : ℂ)) := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ρ * (t : ℂ))
  have he_cont : Continuous e := by dsimp only [e]; fun_prop
  have hie : ∀ a b : ℝ, IntervalIntegrable e volume a b := fun a b ↦ he_cont.intervalIntegrable a b
  have hsplit : (2 : ℂ) * jostSinKernel ρ v * e d =
      (∫ w in (0 : ℝ)..v, e (d - w)) + ∫ w in (0 : ℝ)..v, e (w + d) := by
    have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := v) (μ := volume)
      (f := fun w : ℝ ↦ e (d - w)) (g := fun w : ℝ ↦ e (w + d))
      ((he_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 v)
      ((he_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 v)
    rw [← hadd, jostSinKernel, mul_assoc, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    have halg : (2 : ℂ) * (jostCosKernel ρ w * e d) =
        Complex.exp (-Complex.I * ρ * (w : ℂ)) * e d + e w * e d := by dsimp [jostCosKernel]; ring
    rw [halg, ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> · congr 1; push_cast; ring
  rw [hsplit, intervalIntegral.integral_comp_sub_left e d,
    intervalIntegral.integral_comp_add_right (f := e) d, sub_zero, zero_add,
    intervalIntegral.integral_add_adjacent_intervals (hie (d - v) d) (hie d (v + d))]

private lemma norm_jostSinKernel_mul_exp_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) {x w : ℝ} (hxw : x ≤ w) :
    ‖jostSinKernel ρ (w - x) * Complex.exp (Complex.I * ρ * (w : ℂ))‖ ≤
      (w - x) * Real.exp (-ρ.im * x) := by
  have hid := two_mul_jostSinKernel_mul_exp ρ (w - x) w
  rw [show w - (w - x) = x by ring, show w - x + w = 2 * w - x by ring, mul_assoc] at hid
  have hbnd : ‖∫ t in x..(2 * w - x), Complex.exp (Complex.I * ρ * (t : ℂ))‖ ≤
      Real.exp (-ρ.im * x) * |(2 * w - x) - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht; rw [norm_exp_I_mul_ofReal]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have h2 := congrArg norm hid
  rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) from by norm_num] at h2
  rw [show (2 * w - x) - x = 2 * (w - x) by ring, abs_of_nonneg (by linarith)] at hbnd; linarith

private lemma norm_sub_jostSinKernel_max_mul_exp_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) (R : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : R ≤ y₁) (hy₂ : R ≤ y₂) (s : ℝ) :
    ‖(jostSinKernel ρ (max (s - y₁) 0) - jostSinKernel ρ (max (s - y₂) 0)) *
        Complex.exp (Complex.I * ρ * (s : ℂ))‖ ≤ Real.exp (-ρ.im * R) * |y₁ - y₂| := by
  by_cases hs : s ≤ R
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_mul, norm_zero]
    positivity
  · push Not at hs
    let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ρ * (t : ℂ))
    have he : Continuous e := by dsimp only [e]; fun_prop
    have hie : ∀ a b : ℝ, IntervalIntegrable e volume a b := fun a b ↦ he.intervalIntegrable a b
    let v₁ : ℝ := max (s - y₁) 0; let v₂ : ℝ := max (s - y₂) 0
    have hdiff : (2 : ℂ) * ((jostSinKernel ρ v₁ - jostSinKernel ρ v₂) * e s) =
        (∫ t in (s - v₁)..(s - v₂), e t) + ∫ t in (v₂ + s)..(v₁ + s), e t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hie (s - v₁) (s - v₂)) (hie (s - v₂) (v₂ + s))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hie (s - v₁) (v₂ + s)) (hie (v₂ + s) (v₁ + s))
      have h3 : (2 : ℂ) * ((jostSinKernel ρ v₁ - jostSinKernel ρ v₂) * e s) =
          (2 : ℂ) * jostSinKernel ρ v₁ * e s - (2 : ℂ) * jostSinKernel ρ v₂ * e s := by ring
      rw [h3, two_mul_jostSinKernel_mul_exp ρ v₁ s, two_mul_jostSinKernel_mul_exp ρ v₂ s]
      linear_combination -h2 - h1
    have hR_le : ∀ a b : ℝ, R ≤ a → R ≤ b → ∀ t ∈ uIoc a b, ‖e t‖ ≤ Real.exp (-ρ.im * R) :=
      fun a b ha hb t ht ↦ by
        have hmin : R ≤ t := (le_min ha hb).trans (uIoc_subset_uIcc ht).1
        rw [norm_exp_I_mul_ofReal]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hsv₁ : R ≤ s - v₁ := by
      rcases le_total (s - y₁) 0 with h | h
      · simp [v₁, max_eq_right h, hs.le]
      · simp [v₁, max_eq_left h, hy₁]
    have hsv₂ : R ≤ s - v₂ := by
      rcases le_total (s - y₂) 0 with h | h
      · simp [v₂, max_eq_right h, hs.le]
      · simp [v₂, max_eq_left h, hy₂]
    have hb₁ := intervalIntegral.norm_integral_le_of_norm_le_const (hR_le _ _ hsv₁ hsv₂)
    have hR_v₂ : R ≤ v₂ + s := by linarith [le_max_right (s - y₂) 0]
    have hR_v₁ : R ≤ v₁ + s := by linarith [le_max_right (s - y₁) 0]
    have hb₂ := intervalIntegral.norm_integral_le_of_norm_le_const
      (hR_le (v₂ + s) (v₁ + s) hR_v₂ hR_v₁)
    have hn := (congrArg norm hdiff).trans_le ((norm_add_le _ _).trans (add_le_add hb₁ hb₂))
    rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) from by norm_num,
      show (s - v₂) - (s - v₁) = v₁ - v₂ by ring, show (v₁ + s) - (v₂ + s) = v₁ - v₂ by ring] at hn
    have hv_lip : |v₁ - v₂| ≤ |y₁ - y₂| :=
      (abs_max_sub_max_le_abs (s - y₁) (s - y₂) 0).trans_eq
        (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    have := mul_le_mul_of_nonneg_left hv_lip (Real.exp_nonneg (-ρ.im * R)); linarith

/-- The **right Jost solution** `f⁺(x, ρ) = e^{i ρ x} + ∫_{x}^{∞} A⁺(x, t) e^{i ρ t} dt`. -/
noncomputable def jostRight (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ρ * (x : ℂ)) +
    ∫ t in Ioi x, levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))

/-- Definitional formula for `ODE.jostRight`. -/
theorem jostRight_def (Q : ℝ → ℂ) (ρ : ℂ) :
    jostRight Q ρ = fun x : ℝ ↦ Complex.exp (Complex.I * ρ * (x : ℂ)) +
      ∫ t in Ioi x, levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ)) := by rfl

/-- Evaluation formula for `ODE.jostRight`. -/
theorem jostRight_apply (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    jostRight Q ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) +
      ∫ t in Ioi x, levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ)) := by rfl

/-- The **left Jost solution** `f⁻(x, ρ) = f⁺_{Q(-·)}(-x, ρ)`. -/
noncomputable def jostLeft (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ := jostRight (fun s ↦ Q (-s)) ρ (-x)

/-- Definitional reflection formula for `ODE.jostLeft`. -/
theorem jostLeft_def (Q : ℝ → ℂ) (ρ : ℂ) :
    jostLeft Q ρ = fun x : ℝ ↦ jostRight (fun s ↦ Q (-s)) ρ (-x) := by rfl

/-- Evaluation reflection formula for `ODE.jostLeft`. -/
theorem jostLeft_apply (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    jostLeft Q ρ x = jostRight (fun s ↦ Q (-s)) ρ (-x) := by rfl

/-- Levin transformation representation of `ODE.jostLeft` over `(-∞, x)`. -/
theorem jostLeft_eq_levin (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    jostLeft Q ρ x = Complex.exp (-Complex.I * ρ * (x : ℂ)) +
      ∫ t in Iio x, levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ)) := by
  rw [jostLeft_apply, jostRight_apply, Complex.ofReal_neg,
    show Complex.I * ρ * -(x : ℂ) = -Complex.I * ρ * (x : ℂ) by ring]; congr 1
  have h1 := integral_comp_neg_Ioi (-x)
    (fun t : ℝ ↦ levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ)))
  rw [neg_neg, integral_Iic_eq_integral_Iio] at h1; rw [← h1]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [levinKernelLeft_def, mul_neg]

/-- Evaluation of `ODE.jostRight` on `Q = 0`. -/
@[simp] theorem jostRight_zero (ρ : ℂ) (x : ℝ) :
    jostRight 0 ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) := by simp [jostRight_apply]

/-- Evaluation of `ODE.jostLeft` on `Q = 0`. -/
@[simp] theorem jostLeft_zero (ρ : ℂ) (x : ℝ) :
    jostLeft 0 ρ x = Complex.exp (-Complex.I * ρ * (x : ℂ)) := by rw [jostLeft_eq_levin]; simp

/-- Complex conjugation symmetry of `ODE.jostRight` taking `(Q, ρ)` to `(star Q, -star ρ)`. -/
theorem jostRight_star (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    jostRight (fun s ↦ Star.star (Q s)) (-Star.star ρ) x = Star.star (jostRight Q ρ x) := by
  have hexp : ∀ y : ℝ, Complex.exp (Complex.I * -Star.star ρ * (y : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (Complex.I * ρ * (y : ℂ))) := fun y ↦ by
    rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  rw [jostRight_apply, jostRight_apply]; change _ = (starRingEnd ℂ) _
  rw [map_add, ← hexp x, ← integral_conj]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [levinKernelRight_star, hexp t, map_mul]; rfl

/-- Complex conjugation symmetry of `ODE.jostLeft` taking `(Q, ρ)` to `(star Q, -star ρ)`. -/
theorem jostLeft_star (Q : ℝ → ℂ) (ρ : ℂ) (x : ℝ) :
    jostLeft (fun s ↦ Star.star (Q s)) (-Star.star ρ) x = Star.star (jostLeft Q ρ x) := by
  rw [jostLeft_apply, jostLeft_apply, ← jostRight_star]

private lemma integrableOn_levinKernelRight_mul_exp {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ)))
      (Ioi x) volume := by
  have he : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * ρ * (t : ℂ))) := by fun_prop
  refine ((hQ.integrableOn_levinKernelRight_Ioi x).norm.mul_const (Real.exp (-ρ.im * x))).mono'
    ((hQ.integrableOn_levinKernelRight_Ioi x).aestronglyMeasurable.mul
      he.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_exp_I_mul_ofReal]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht]))
    (norm_nonneg _)

private lemma norm_jostRight_mul_exp_sub_one_le {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    ‖jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ)) - 1‖ ≤
      faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x) := by
  have h1 : jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ)) - 1 =
      ∫ t in Ioi x, levinKernelRight Q x t * Complex.exp (Complex.I * ρ * ((t - x : ℝ) : ℂ)) := by
    rw [jostRight_apply, add_mul, ← Complex.exp_add,
      show Complex.I * ρ * (x : ℂ) + -Complex.I * ρ * (x : ℂ) = 0 by ring, Complex.exp_zero,
      add_sub_cancel_left, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1]
  have hint : IntegrableOn (fun t : ℝ ↦ levinKernelRight Q x t *
      Complex.exp (Complex.I * ρ * ((t - x : ℝ) : ℂ))) (Ioi x) volume :=
    IntegrableOn.congr_fun ((integrableOn_levinKernelRight_mul_exp hQ hρ x).mul_const
      (Complex.exp (-Complex.I * ρ * (x : ℂ))))
      (fun t _ ↦ by rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring) measurableSet_Ioi
  refine (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hint.norm (hQ.integrableOn_levinKernelRight_Ioi x).norm measurableSet_Ioi
      fun t ht ↦ ?_).trans (hQ.setIntegral_norm_levinKernelRight_Ioi_le x)
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_exp_I_mul_ofReal_le_one hρ (by linarith [mem_Ioi.mp ht]))

private lemma norm_jostRight_mul_exp_le {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) (x : ℝ) :
    ‖jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ))‖ ≤
      1 + faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x) := by
  have h := norm_sub_norm_le (jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ))) 1
  rw [norm_one] at h; linarith [norm_jostRight_mul_exp_sub_one_le hQ hρ x]

/-- Right Jost asymptotic `f⁺(x, ρ) e^{-i ρ x} → 1` as `x → ∞` for `0 ≤ ρ.im`. -/
theorem IsFaddeevPotential.tendsto_jostRight_mul_exp_atTop {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ jostRight Q ρ x * Complex.exp (-Complex.I * ρ * (x : ℂ))) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm := hQ.tendsto_faddeevMomentRight_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hm.mul (Real.continuous_exp.continuousAt.tendsto.comp hm))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall (norm_jostRight_mul_exp_sub_one_le hQ hρ))

/-- Left Jost asymptotic `f⁻(x, ρ) e^{i ρ x} → 1` as `x → -∞` for `0 ≤ ρ.im`. -/
theorem IsFaddeevPotential.tendsto_jostLeft_mul_exp_atBot {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ jostLeft Q ρ x * Complex.exp (Complex.I * ρ * (x : ℂ))) atBot (𝓝 1) := by
  simpa [jostLeft_apply, Function.comp_def, mul_neg] using
    (hQ.comp_neg.tendsto_jostRight_mul_exp_atTop hρ).comp Filter.tendsto_neg_atBot_atTop

private lemma continuous_jostRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) : Continuous (jostRight Q ρ) := by
  have he : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * ρ * (x : ℂ))) := by fun_prop
  refine he.add <| continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [show (fun x : ℝ ↦ ∫ t in Ioi x,
        levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))) =
      fun x : ℝ ↦ ∫ t : ℝ, (Ioi x).indicator (fun t ↦ levinKernelRight Q x t *
        Complex.exp (Complex.I * ρ * (t : ℂ))) t from
      funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm]
  let R : ℝ := x₀ - 1; let C : ℝ := Real.exp (faddeevMomentRight Q R) * Real.exp (-ρ.im * R)
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun x ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_levinKernelRight_mul_exp hQ hρ x).aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((hQ.integrableOn_half_tail_avg_Ioi R).1.mul_const C)) ?_
  · filter_upwards [Ioi_mem_nhds (by dsimp [R]; linarith : R < x₀)] with x hx
    refine Filter.Eventually.of_forall fun t ↦ ?_
    by_cases hxt : x < t
    · have hRt : R < t := (mem_Ioi.mp hx).trans hxt
      simp only [mem_Ioi.mpr hxt, indicator_of_mem, mem_Ioi.mpr hRt, norm_mul,
        norm_exp_I_mul_ofReal]
      have h1 := hQ.antitone_faddeevTailRight
        (show (R + t) / 2 ≤ (x + t) / 2 by linarith [mem_Ioi.mp hx])
      have h2 := Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight (mem_Ioi.mp hx).le)
      have h3 : Real.exp (-ρ.im * t) ≤ Real.exp (-ρ.im * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have := faddeevTailRight_nonneg Q ((x + t) / 2)
      have := faddeevTailRight_nonneg Q ((R + t) / 2)
      exact (mul_le_mul (hQ.norm_levinKernelRight_le hxt.le) h3 (by positivity)
        (by positivity)).trans (by dsimp [C]; rw [← mul_assoc]; gcongr)
    · simp only [mem_Ioi, hxt, not_false_eq_true, indicator_of_notMem, norm_zero]
      by_cases hRt : R < t
      · simp only [mem_Ioi.mpr hRt, indicator_of_mem]
        positivity [faddeevTailRight_nonneg Q ((R + t) / 2)]
      · simp [mem_Ioi, hRt]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with t ht
    rcases Ne.lt_or_gt ht with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) x₀).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with x hx; simp [not_lt.mpr (mem_Ioi.mp hx).le]
    · have hA_at : ContinuousAt (fun x : ℝ ↦ levinKernelRight Q x t *
          Complex.exp (Complex.I * ρ * (t : ℂ))) x₀ := by
        have hx_ker : ContinuousAt (fun x : ℝ ↦ levinKernelRight Q x t) x₀ :=
          (hQ.continuousOn_levinKernelRight.comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun x (hx : x ∈ Iic t) ↦ show x ≤ t from hx).continuousAt (Iic_mem_nhds hgt)
        exact hx_ker.mul continuousAt_const
      refine hA_at.congr ?_
      filter_upwards [Iio_mem_nhds hgt] with x hx; simp [mem_Iio.mp hx]

private lemma setIntegral_Ioi_eq_two_mul_shift (f : ℝ → ℂ) (w : ℝ) :
    (∫ τ in Ioi w, f τ) = (2 : ℂ) * ∫ u in Ioi (0 : ℝ), f (w + 2 * u) := by
  have h1 : (∫ τ in Ioi w, f τ) = ∫ s in Ioi (0 : ℝ), f (w + s) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun τ ↦ (Ioi w).indicator f τ) w,
      ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      by_cases hs : 0 < s <;> simp [hs, add_comm w s])
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi' (fun s ↦ f (w + s)) 0
    (by positivity : (0 : ℝ) < 2)
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_ofNat] at h2; exact h1.trans h2.symm

private lemma jostRight_eq_volterra {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) (x : ℝ) :
    jostRight Q ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) +
      ∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * jostRight Q ρ w) := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ρ * (t : ℂ))
  have he_cont : Continuous e := by dsimp only [e]; fun_prop
  have hsin_c : Continuous (jostSinKernel ρ) :=
    Differentiable.continuous fun u ↦ (hasDerivAt_jostSinKernel ρ u).differentiableAt
  let rem : ℝ → ℂ := fun w ↦ ∫ τ in Ioi w, levinKernelRight Q w τ * e τ
  have hrem_cont : Continuous rem :=
    ((continuous_jostRight hQ hρ).sub he_cont).congr fun w ↦ by simp [jostRight_apply, e, rem]
  have hQw_int1 : IntegrableOn (fun w : ℝ ↦ jostSinKernel ρ (w - x) * (Q w * e w))
      (Ioi x) volume :=
    ((hQ.integrableOn_sub_mul_norm_Ioi x).mul_const (Real.exp (-ρ.im * x))).mono'
      (((hsin_c.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.restrict).mul
        (hQ.integrable.aestronglyMeasurable.restrict.mul
          he_cont.aestronglyMeasurable.restrict)) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [show jostSinKernel ρ (w - x) * (Q w * e w) =
          Q w * (jostSinKernel ρ (w - x) * e w) by ring, norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_jostSinKernel_mul_exp_le hρ (mem_Ioi.mp hw).le)
        (norm_nonneg _)).trans_eq (by ring)
  have hQw_int2 : IntegrableOn (fun w : ℝ ↦ jostSinKernel ρ (w - x) * (Q w * rem w))
      (Ioi x) volume := by
    let M : ℝ := faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x) * Real.exp (-ρ.im * x)
    refine ((hQ.integrableOn_sub_mul_norm_Ioi x).mul_const M).mono'
      (((hsin_c.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.restrict).mul
        (hQ.integrable.aestronglyMeasurable.restrict.mul
          hrem_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hrem_eq :
        rem w = e w * (jostRight Q ρ w * Complex.exp (-Complex.I * ρ * (w : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← mul_assoc,
        show e w * jostRight Q ρ w * Complex.exp (-Complex.I * ρ * (w : ℂ)) =
          jostRight Q ρ w * (e w * Complex.exp (-Complex.I * ρ * (w : ℂ))) by ring,
        ← Complex.exp_add,
        show Complex.I * ρ * (w : ℂ) + -Complex.I * ρ * (w : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one, jostRight_apply]; ring
    rw [hrem_eq, show jostSinKernel ρ (w - x) * (Q w * (e w * (jostRight Q ρ w *
        Complex.exp (-Complex.I * ρ * (w : ℂ)) - 1))) = (jostSinKernel ρ (w - x) * e w) * Q w *
        (jostRight Q ρ w * Complex.exp (-Complex.I * ρ * (w : ℂ)) - 1) by ring,
      norm_mul, norm_mul]
    have hm := hQ.antitone_faddeevMomentRight (mem_Ioi.mp hw).le
    have hex := Real.exp_le_exp.mpr hm
    have := faddeevMomentRight_nonneg Q w; have := faddeevMomentRight_nonneg Q x
    have h2 : ‖jostRight Q ρ w * Complex.exp (-Complex.I * ρ * (w : ℂ)) - 1‖ ≤
        faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x) :=
      (norm_jostRight_mul_exp_sub_one_le hQ hρ w).trans (by gcongr)
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_right (norm_jostSinKernel_mul_exp_le hρ (mem_Ioi.mp hw).le)
        (norm_nonneg _))
      h2 (norm_nonneg _) (by positivity [sub_nonneg.mpr (mem_Ioi.mp hw).le])).trans_eq
      (by dsimp [M]; ring)
  have hI₁ : (∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * e w)) =
      ∫ t in Ioi x, ((1 / 2 : ℂ) * ∫ w in Ioi ((x + t) / 2), Q w) * e t := by
    let S₁ : Set (ℝ × ℝ) := {p | x < p.2 ∧ x < p.1 ∧ p.1 ≤ 2 * p.2 - x}
    have hS₁_meas : MeasurableSet S₁ :=
      (((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_const continuous_fst).measurableSet).inter
        (isClosed_le continuous_fst
          ((continuous_const.mul continuous_snd).sub continuous_const)).measurableSet).congr
        (Set.ext fun _ ↦ and_assoc)
    let F₁ : ℝ × ℝ → ℂ := S₁.indicator fun p ↦ (1 / 2 : ℂ) * Q p.2 * e p.1
    have hF₁_meas : AEStronglyMeasurable F₁ (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff hS₁_meas).mpr <|
        ((continuous_const.aestronglyMeasurable.mul
          (hQ.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).mul
          (he_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).restrict
    have hF₁_int : Integrable F₁ (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff' hF₁_meas]
      refine ⟨Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
      · by_cases hw : x < w
        · exact ((integrable_indicator_iff measurableSet_Ioc).mpr
            (((he_cont.const_mul ((1 / 2 : ℂ) * Q w)).continuousOn.integrableOn_Icc
              (a := x) (b := 2 * w - x)).mono_set Ioc_subset_Icc_self)).congr
            (Filter.Eventually.of_forall fun t ↦ by
              by_cases ht : t ∈ Ioc x (2 * w - x)
              · simp [F₁, S₁, hw, ht.1, ht.2]
              · simp [F₁, S₁, hw, show ¬(x < t ∧ t ≤ 2 * w - x) from ht])
        · exact (integrable_zero ℝ ℂ volume).congr
            (Filter.Eventually.of_forall fun t ↦ by simp [F₁, S₁, hw])
      · refine (((integrable_indicator_iff measurableSet_Ioi).mpr
            (hQ.integrableOn_sub_mul_norm_Ioi x)).mul_const (Real.exp (-ρ.im * x))).mono'
          ((hF₁_meas.norm.comp_measurePreserving
            Measure.measurePreserving_swap).integral_prod_right')
          (Filter.Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hw : x < w
        · simp only [mem_Ioi.mpr hw, indicator_of_mem]
          have hslice : (fun t : ℝ ↦ ‖F₁ (t, w)‖) =
              (Ioc x (2 * w - x)).indicator fun t ↦ (1 / 2) * ‖Q w‖ * ‖e t‖ :=
            funext fun t ↦ by
              by_cases ht : t ∈ Ioc x (2 * w - x)
              · simp [F₁, S₁, hw, ht.1, ht.2]
              · simp [F₁, S₁, hw, ht, show ¬(x < t ∧ t ≤ 2 * w - x) from ht]
          rw [hslice, integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le (by linarith)]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 2 * w - x)
            (C := (1 / 2) * ‖Q w‖ * Real.exp (-ρ.im * x))
            (f := fun t ↦ (1 / 2) * ‖Q w‖ * ‖e t‖) fun t ht ↦ by
              rw [uIoc_of_le (by linarith)] at ht
              rw [Real.norm_of_nonneg (by positivity), norm_exp_I_mul_ofReal]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
                (by positivity)
          rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
              by positivity),
            show (2 * w - x) - x = 2 * (w - x) by ring, abs_of_nonneg (by linarith)] at hb
          linarith
        · have hz : (fun t : ℝ ↦ ‖F₁ (t, w)‖) = fun _ ↦ 0 :=
            funext fun t ↦ by simp [F₁, S₁, hw]
          simp [hw, hz]
    have hfub := (integral_prod_symm F₁ hF₁_int).symm.trans (integral_prod F₁ hF₁_int)
    have hL : (∫ w : ℝ, ∫ t : ℝ, F₁ (t, w)) =
        ∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * e w) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      by_cases hw : x < w
      · simp only [mem_Ioi.mpr hw, indicator_of_mem]
        have hs : (fun t : ℝ ↦ F₁ (t, w)) =
            (Ioc x (2 * w - x)).indicator fun t ↦ (1 / 2 : ℂ) * Q w * e t :=
          funext fun t ↦ by
            by_cases ht : t ∈ Ioc x (2 * w - x)
            · simp [F₁, S₁, hw, ht.1, ht.2]
            · simp [F₁, S₁, hw, ht, show ¬(x < t ∧ t ≤ 2 * w - x) from ht]
        have hid := two_mul_jostSinKernel_mul_exp ρ (w - x) w
        rw [show w - (w - x) = x by ring, show w - x + w = 2 * w - x by ring] at hid
        rw [hs, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const_mul, ← hid]; ring
      · have hz : (fun t : ℝ ↦ F₁ (t, w)) = fun _ ↦ 0 :=
          funext fun t ↦ by simp [F₁, S₁, hw]
        simp [hw, hz]
    have hR : (∫ t : ℝ, ∫ w : ℝ, F₁ (t, w)) =
        ∫ t in Ioi x, ((1 / 2 : ℂ) * ∫ w in Ioi ((x + t) / 2), Q w) * e t := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : x < t
      · simp only [mem_Ioi.mpr ht, indicator_of_mem]
        have hs : (fun w : ℝ ↦ F₁ (t, w)) =
            (Ici ((x + t) / 2)).indicator fun w ↦ (1 / 2 : ℂ) * e t * Q w :=
          funext fun w ↦ by
            by_cases hw : (x + t) / 2 ≤ w
            · simp [F₁, S₁, ht, show x < w by linarith, show t ≤ 2 * w - x by linarith, hw]
              ring
            · simp [F₁, S₁, hw, show ¬(t ≤ 2 * w - x) by linarith]
        rw [hs, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_const_mul]; ring
      · have hz : (fun w : ℝ ↦ F₁ (t, w)) = fun _ ↦ 0 :=
          funext fun w ↦ by simp [F₁, S₁, ht]
        simp [ht, hz]
    rw [hL, hR] at hfub; exact hfub
  have hI₂ : (∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * rem w)) =
      ∫ t in Ioi x, (∫ u in (0 : ℝ)..((t - x) / 2),
        ∫ w in Ioi ((x + t) / 2 - u), Q w * levinKernelRight Q w (w + 2 * u)) * e t := by
    let S₂ : Set (ℝ × (ℝ × ℝ)) :=
      {p | x + 2 * p.2.1 < p.1 ∧ p.1 ≤ 2 * p.2.2 - x + 2 * p.2.1 ∧ 0 < p.2.1 ∧ x < p.2.2}
    have hS₂_meas : MeasurableSet S₂ := by
      have hp1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
      have hp21 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
      have hp22 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
      have hs1 : MeasurableSet {p : ℝ × ℝ × ℝ | x + 2 * p.2.1 < p.1} :=
        isOpen_lt (continuous_const.add (continuous_const.mul hp21)) hp1 |>.measurableSet
      have hs2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ≤ 2 * p.2.2 - x + 2 * p.2.1} :=
        isClosed_le hp1 (((continuous_const.mul hp22).sub continuous_const).add
          (continuous_const.mul hp21)) |>.measurableSet
      have hs3 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        isOpen_lt continuous_const hp21 |>.measurableSet
      have hs4 : MeasurableSet {p : ℝ × ℝ × ℝ | x < p.2.2} :=
        isOpen_lt continuous_const hp22 |>.measurableSet
      exact (((hs1.inter hs2).inter hs3).inter hs4).congr
        (Set.ext fun _ ↦ by simp only [S₂, mem_inter_iff, mem_ofPred_eq, and_assoc])
    let G : ℝ × (ℝ × ℝ) → ℂ := S₂.indicator fun p ↦
      Q p.2.2 * levinKernelRight Q p.2.2 (p.2.2 + 2 * p.2.1) * e p.1
    have hG_meas : AEStronglyMeasurable G (volume.prod (volume.prod volume)) := by
      have hA_cont : ContinuousOn
          (fun p : ℝ × (ℝ × ℝ) ↦ levinKernelRight Q p.2.2 (p.2.2 + 2 * p.2.1)) S₂ :=
        hQ.continuousOn_levinKernelRight.comp ((continuous_snd.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add (continuous_const.mul (continuous_fst.comp
            continuous_snd)))).continuousOn fun p hp ↦
              show p.2.2 ≤ p.2.2 + 2 * p.2.1 by linarith [hp.2.2.1]
      exact (aestronglyMeasurable_indicator_iff hS₂_meas).mpr <|
        (((hQ.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp
            Measure.quasiMeasurePreserving_snd)).restrict.mul
          (hA_cont.aestronglyMeasurable hS₂_meas)).mul
          (he_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).restrict)
    have hG_int : Integrable G (volume.prod (volume.prod volume)) := by
      rw [MeasureTheory.integrable_prod_iff' hG_meas]
      refine ⟨Filter.Eventually.of_forall fun q ↦ ?_, ?_⟩
      · by_cases hq : 0 < q.1 ∧ x < q.2
        · refine ((integrable_indicator_iff measurableSet_Ioc).mpr <|
            ((he_cont.const_mul (Q q.2 *
              levinKernelRight Q q.2 (q.2 + 2 * q.1))).continuousOn.integrableOn_Icc
              (a := x + 2 * q.1) (b := 2 * q.2 - x + 2 * q.1)).mono_set
              Ioc_subset_Icc_self).congr (Filter.Eventually.of_forall fun t ↦ by
              by_cases ht : t ∈ Ioc (x + 2 * q.1) (2 * q.2 - x + 2 * q.1)
              · simp [G, S₂, hq.1, hq.2, ht.1, ht.2]
              · simp [G, S₂, hq.1, hq.2,
                  show ¬(x + 2 * q.1 < t ∧ t ≤ 2 * q.2 - x + 2 * q.1) from ht])
        · exact (integrable_zero ℝ ℂ volume).congr (Filter.Eventually.of_forall fun t ↦ by
            simp [G, show (t, q) ∉ S₂ from fun h ↦ hq ⟨h.2.2.1, h.2.2.2⟩])
      · have hfu : Integrable ((Ioi (0 : ℝ)).indicator fun u ↦ faddeevTailRight Q (x + u))
            volume :=
          (((integrable_indicator_iff measurableSet_Ioi).mpr
            (hQ.integrableOn_faddeevTailRight_Ioi x)).comp_add_left x).congr
            (Filter.Eventually.of_forall fun u ↦ by
              by_cases hu : 0 < u <;> simp [hu, show x < x + u ↔ 0 < u by simp])
        let Cw : ℝ := Real.exp (-ρ.im * x) * Real.exp (faddeevMomentRight Q x)
        refine (hfu.mul_prod ((integrable_indicator_iff measurableSet_Ioi).mpr
          ((hQ.integrableOn_sub_mul_norm_Ioi x).const_mul Cw))).mono'
          ((hG_meas.norm.comp_measurePreserving
            Measure.measurePreserving_swap).integral_prod_right')
          (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hq : 0 < q.1 ∧ x < q.2
        · simp only [mem_Ioi.mpr hq.1, indicator_of_mem, mem_Ioi.mpr hq.2]
          have hslice : (fun t : ℝ ↦ ‖G (t, q)‖) =
              (Ioc (x + 2 * q.1) (2 * q.2 - x + 2 * q.1)).indicator fun t ↦
                ‖Q q.2‖ * ‖levinKernelRight Q q.2 (q.2 + 2 * q.1)‖ * ‖e t‖ :=
            funext fun t ↦ by
              by_cases ht : t ∈ Ioc (x + 2 * q.1) (2 * q.2 - x + 2 * q.1)
              · simp [G, S₂, hq.1, hq.2, ht.1, ht.2]
              · simp [G, S₂, hq.1, hq.2, ht,
                  show ¬(x + 2 * q.1 < t ∧ t ≤ 2 * q.2 - x + 2 * q.1) from ht]
          rw [hslice, integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le (by linarith [hq.2])]
          let Cq : ℝ := ‖Q q.2‖ * ‖levinKernelRight Q q.2 (q.2 + 2 * q.1)‖ * Real.exp (-ρ.im * x)
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := x + 2 * q.1) (b := 2 * q.2 - x + 2 * q.1) (C := Cq)
            (f := fun t ↦ ‖Q q.2‖ * ‖levinKernelRight Q q.2 (q.2 + 2 * q.1)‖ * ‖e t‖)
            fun t ht ↦ by
              rw [uIoc_of_le (by linarith [hq.2])] at ht
              rw [Real.norm_of_nonneg (by positivity), norm_exp_I_mul_ofReal]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [ht.1, hq.1])) (by positivity)
          rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith [hq.2]) fun _ _ ↦
              by positivity),
            show (2 * q.2 - x + 2 * q.1) - (x + 2 * q.1) = 2 * (q.2 - x) by ring,
            abs_of_nonneg (by linarith [hq.2])] at hb
          have ht_le := hQ.antitone_faddeevTailRight
            (show x + q.1 ≤ (q.2 + (q.2 + 2 * q.1)) / 2 by linarith [hq.2])
          have hex := Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight hq.2.le)
          have := faddeevTailRight_nonneg Q ((q.2 + (q.2 + 2 * q.1)) / 2)
          have := faddeevTailRight_nonneg Q (x + q.1)
          have hA_le : ‖levinKernelRight Q q.2 (q.2 + 2 * q.1)‖ ≤
              (1 / 2) * faddeevTailRight Q (x + q.1) * Real.exp (faddeevMomentRight Q x) :=
            (hQ.norm_levinKernelRight_le (by linarith [hq.1])).trans (by gcongr)
          have hnn : 0 ≤ 2 * (q.2 - x) * ‖Q q.2‖ * Real.exp (-ρ.im * x) := by
            have := sub_nonneg.mpr hq.2.le; positivity
          exact hb.trans <| (mul_le_mul_of_nonneg_left hA_le hnn).trans_eq'
            (by dsimp [Cq]; ring) |>.trans_eq (by dsimp [Cw]; ring)
        · have hz : (fun t : ℝ ↦ ‖G (t, q)‖) = fun _ ↦ 0 := funext fun t ↦ by
            simp [G, show (t, q) ∉ S₂ from fun h ↦ hq ⟨h.2.2.1, h.2.2.2⟩]
          rw [hz, integral_const, smul_zero]; refine mul_nonneg ?_ ?_
          · by_cases h1 : 0 < q.1
            · simp only [mem_Ioi.mpr h1, indicator_of_mem]
              exact faddeevTailRight_nonneg Q (x + q.1)
            · simp [h1]
          · by_cases h2 : x < q.2
            · simp only [mem_Ioi.mpr h2, indicator_of_mem]
              have := sub_nonneg.mpr h2.le; positivity
            · simp [h2]
    have hfub_L := (integral_prod_symm G hG_int).trans
      (integral_prod_symm (fun q : ℝ × ℝ ↦ ∫ t : ℝ, G (t, q)) hG_int.integral_prod_right)
    have hfub_R := integral_prod G hG_int
    have hL : (∫ w : ℝ, ∫ u : ℝ, ∫ t : ℝ, G (t, (u, w))) =
        ∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * rem w) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      by_cases hw : x < w
      · simp only [mem_Ioi.mpr hw, indicator_of_mem]
        have hrem_shift : jostSinKernel ρ (w - x) * (Q w * rem w) =
            ∫ u in Ioi (0 : ℝ), Q w * levinKernelRight Q w (w + 2 * u) *
              ((2 : ℂ) * jostSinKernel ρ (w - x) * e (w + 2 * u)) := by
          rw [show rem w = (2 : ℂ) *
                ∫ u in Ioi (0 : ℝ), levinKernelRight Q w (w + 2 * u) * e (w + 2 * u) from
              setIntegral_Ioi_eq_two_mul_shift _ w,
            show jostSinKernel ρ (w - x) * (Q w * ((2 : ℂ) *
                ∫ u in Ioi (0 : ℝ), levinKernelRight Q w (w + 2 * u) * e (w + 2 * u))) =
              (Q w * (2 : ℂ) * jostSinKernel ρ (w - x)) *
                ∫ u in Ioi (0 : ℝ), levinKernelRight Q w (w + 2 * u) * e (w + 2 * u) by ring,
            ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
        rw [hrem_shift, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        by_cases hu : 0 < u
        · simp only [mem_Ioi.mpr hu, indicator_of_mem]
          have hs : (fun t : ℝ ↦ G (t, (u, w))) =
              (Ioc (x + 2 * u) (2 * w - x + 2 * u)).indicator fun t ↦
                Q w * levinKernelRight Q w (w + 2 * u) * e t :=
            funext fun t ↦ by
              by_cases ht : t ∈ Ioc (x + 2 * u) (2 * w - x + 2 * u)
              · simp [G, S₂, hu, hw, ht.1, ht.2]
              · simp [G, S₂, hu, hw, ht,
                  show ¬(x + 2 * u < t ∧ t ≤ 2 * w - x + 2 * u) from ht]
          have hid := two_mul_jostSinKernel_mul_exp ρ (w - x) (w + 2 * u)
          rw [show w + 2 * u - (w - x) = x + 2 * u by ring,
            show w - x + (w + 2 * u) = 2 * w - x + 2 * u by ring] at hid
          rw [hs, integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_const_mul, hid]
        · have hz : (fun t : ℝ ↦ G (t, (u, w))) = fun _ ↦ 0 :=
            funext fun t ↦ by simp [G, S₂, hu]
          simp [hu, hz]
      · have hz : ∀ u : ℝ, (fun t : ℝ ↦ G (t, (u, w))) = fun _ ↦ 0 := fun u ↦
          funext fun t ↦ by simp [G, S₂, hw]
        simp [hw, hz]
    have hR : (∫ t : ℝ, ∫ q : ℝ × ℝ, G (t, q) ∂volume.prod volume) =
        ∫ t in Ioi x, (∫ u in (0 : ℝ)..((t - x) / 2),
          ∫ w in Ioi ((x + t) / 2 - u), Q w * levinKernelRight Q w (w + 2 * u)) * e t := by
      rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae ?_
      filter_upwards [(MeasureTheory.integrable_prod_iff hG_meas).mp hG_int |>.1] with t ht_int
      by_cases ht : x < t
      · simp only [mem_Ioi.mpr ht, indicator_of_mem]
        rw [integral_prod (fun q : ℝ × ℝ ↦ G (t, q)) ht_int,
          intervalIntegral.integral_of_le (by linarith : 0 ≤ (t - x) / 2),
          integral_Ioc_eq_integral_Ioo, ← integral_mul_const,
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Ioo 0 ((t - x) / 2)
        · simp only [hu, indicator_of_mem, ← integral_mul_const]
          have hs : (fun w : ℝ ↦ G (t, (u, w))) = (Ici ((x + t) / 2 - u)).indicator fun w ↦
              Q w * levinKernelRight Q w (w + 2 * u) * e t := funext fun w ↦ by
            by_cases hw : (x + t) / 2 - u ≤ w
            · simp [G, S₂, hu.1, show x < w by linarith [hu.2],
                show x + 2 * u < t by linarith [hu.2],
                show t ≤ 2 * w - x + 2 * u by linarith, hw]
            · simp [G, S₂, hw, show ¬(t ≤ 2 * w - x + 2 * u) by linarith]
          rw [hs, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
        · have hz : (fun w : ℝ ↦ G (t, (u, w))) = fun _ ↦ 0 := funext fun w ↦ by
            by_cases hu0 : 0 < u
            · simp [G, S₂, show ¬(x + 2 * u < t) from fun hlt ↦ hu ⟨hu0, by linarith⟩]
            · simp [G, S₂, hu0]
          simp [hu, hz]
      · have hz : (fun q : ℝ × ℝ ↦ G (t, q)) = fun _ ↦ 0 := funext fun q ↦ by
          by_cases hq1 : 0 < q.1
          · simp [G, S₂, show ¬(x + 2 * q.1 < t) by linarith]
          · simp [G, S₂, hq1]
        simp [ht, hz]
    exact hL.symm.trans (hfub_L.symm.trans (hfub_R.trans hR))
  have hsplit_jost : (∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * jostRight Q ρ w)) =
      (∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * e w)) +
      ∫ w in Ioi x, jostSinKernel ρ (w - x) * (Q w * rem w) := by
    rw [← integral_add hQw_int1 hQw_int2]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      dsimp [e, rem]; rw [jostRight_apply]; ring
  rw [hsplit_jost, hI₁, hI₂]
  have hint_g1 : IntegrableOn
      (fun t : ℝ ↦ ((1 / 2 : ℂ) * ∫ w in Ioi ((x + t) / 2), Q w) * e t) (Ioi x) volume := by
    have hc : Continuous (fun t : ℝ ↦ ((1 / 2 : ℂ) * ∫ w in Ioi ((x + t) / 2), Q w) * e t) :=
      (continuous_const.mul ((continuous_setIntegral_Ioi hQ.integrable).comp
        ((continuous_const.add continuous_id).div_const 2))).mul he_cont
    refine ((hQ.integrableOn_half_tail_avg_Ioi x).1.mul_const (Real.exp (-ρ.im * x))).mono'
      hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_exp_I_mul_ofReal]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans_eq (faddeevTailRight_apply Q _).symm)
        (by positivity))
      (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])) (by positivity)
      (mul_nonneg (by positivity) (faddeevTailRight_nonneg Q _))
  have hint_g2 : IntegrableOn (fun t : ℝ ↦ (∫ u in (0 : ℝ)..((t - x) / 2),
        ∫ w in Ioi ((x + t) / 2 - u), Q w * levinKernelRight Q w (w + 2 * u)) * e t)
      (Ioi x) volume :=
    IntegrableOn.congr_fun ((integrableOn_levinKernelRight_mul_exp hQ hρ x).sub hint_g1)
      (fun t ht ↦ by
        simp only [Pi.sub_apply, e]; rw [hQ.levinKernelRight_eq_goursat (mem_Ioi.mp ht).le]; ring)
      measurableSet_Ioi
  rw [← integral_add hint_g1 hint_g2, jostRight_apply]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    dsimp [e]; rw [hQ.levinKernelRight_eq_goursat (mem_Ioi.mp ht).le, add_mul]

private lemma norm_jostRight_le {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) {R s : ℝ} (hs : R ≤ s) :
    ‖jostRight Q ρ s‖ ≤
      (1 + faddeevMomentRight Q R * Real.exp (faddeevMomentRight Q R)) * Real.exp (-ρ.im * s) := by
  have heq : jostRight Q ρ s =
      (jostRight Q ρ s * Complex.exp (-Complex.I * ρ * (s : ℂ))) *
        Complex.exp (Complex.I * ρ * (s : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add,
      show -Complex.I * ρ * (s : ℂ) + Complex.I * ρ * (s : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one]
  rw [heq, norm_mul, norm_exp_I_mul_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hm := hQ.antitone_faddeevMomentRight hs; have hex := Real.exp_le_exp.mpr hm
  have := faddeevMomentRight_nonneg Q s; have := faddeevMomentRight_nonneg Q R
  exact (norm_jostRight_mul_exp_le hQ hρ s).trans (by gcongr)

private lemma norm_jostSinKernel_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) {x w : ℝ} (hxw : x ≤ w) :
    ‖jostSinKernel ρ (w - x)‖ ≤ (w - x) * Real.exp (ρ.im * w - ρ.im * x) := by
  have h1 := mul_le_mul_of_nonneg_right (norm_jostSinKernel_mul_exp_le hρ hxw)
    (Real.exp_nonneg (ρ.im * w))
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_assoc, ← Real.exp_add,
    show -ρ.im * w + ρ.im * w = 0 by ring, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add,
    show -ρ.im * x + ρ.im * w = ρ.im * w - ρ.im * x by ring] at h1
  exact h1

private lemma norm_sub_jostSinKernel_max_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) (R : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : R ≤ y₁) (hy₂ : R ≤ y₂) (s : ℝ) :
    ‖jostSinKernel ρ (max (s - y₁) 0) - jostSinKernel ρ (max (s - y₂) 0)‖ ≤
      Real.exp (ρ.im * s - ρ.im * R) * |y₁ - y₂| := by
  have h1 := mul_le_mul_of_nonneg_right (norm_sub_jostSinKernel_max_mul_exp_le hρ R hy₁ hy₂ s)
    (Real.exp_nonneg (ρ.im * s))
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_assoc, ← Real.exp_add,
    show -ρ.im * s + ρ.im * s = 0 by ring, Real.exp_zero, mul_one, mul_right_comm,
    ← Real.exp_add, show -ρ.im * R + ρ.im * s = ρ.im * s - ρ.im * R by ring] at h1
  exact h1

private lemma norm_jostCosKernel_mul_exp_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) {x s : ℝ} (hxs : x ≤ s) :
    ‖jostCosKernel ρ (s - x) * Complex.exp (Complex.I * ρ * (s : ℂ))‖ ≤ Real.exp (-ρ.im * x) := by
  have heq : jostCosKernel ρ (s - x) * Complex.exp (Complex.I * ρ * (s : ℂ)) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * ρ * ((2 * s - x : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ρ * (x : ℂ))) := by
    dsimp [jostCosKernel]; rw [mul_assoc, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; congr 1 <;> · congr 1; push_cast; ring
  rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have h1 : ‖Complex.exp (Complex.I * ρ * ((2 * s - x : ℝ) : ℂ))‖ ≤ Real.exp (-ρ.im * x) := by
    rw [norm_exp_I_mul_ofReal]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 := norm_exp_I_mul_ofReal ρ x
  linarith [norm_add_le (Complex.exp (Complex.I * ρ * ((2 * s - x : ℝ) : ℂ)))
    (Complex.exp (Complex.I * ρ * (x : ℂ)))]

private lemma norm_jostCosKernel_le {ρ : ℂ} (hρ : 0 ≤ ρ.im) {x s : ℝ} (hxs : x ≤ s) :
    ‖jostCosKernel ρ (s - x)‖ ≤ Real.exp (ρ.im * s - ρ.im * x) := by
  have h1 := mul_le_mul_of_nonneg_right (norm_jostCosKernel_mul_exp_le hρ hxs)
    (Real.exp_nonneg (ρ.im * s))
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_assoc, ← Real.exp_add,
    show -ρ.im * s + ρ.im * s = 0 by ring, Real.exp_zero, mul_one, ← Real.exp_add,
    show -ρ.im * x + ρ.im * s = ρ.im * s - ρ.im * x by ring] at h1
  exact h1

private lemma exp_sub_mul_exp_neg (a b c : ℝ) :
    Real.exp (a * b - a * c) * Real.exp (-a * b) = Real.exp (-a * c) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma integrable_mul_jostRight_Ici {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) (R : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Q s * jostRight Q ρ s) (Ici R) volume := by
  let M : ℝ :=
    (1 + faddeevMomentRight Q R * Real.exp (faddeevMomentRight Q R)) * Real.exp (-ρ.im * R)
  refine (hQ.integrable_norm.integrableOn.mul_const M).mono'
    (hQ.integrable.aestronglyMeasurable.restrict.mul
      (continuous_jostRight hQ hρ).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_jostRight_le hQ hρ (mem_Ici.mp hs)).trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs]))
    (by positivity [faddeevMomentRight_nonneg Q R])

private lemma hasDerivAt_jostRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) (x₀ : ℝ) :
    HasDerivAt (jostRight Q ρ) (Complex.I * ρ * Complex.exp (Complex.I * ρ * (x₀ : ℂ)) -
      ∫ s in Ioi x₀, jostCosKernel ρ (s - x₀) * (Q s * jostRight Q ρ s)) x₀ := by
  let R : ℝ := x₀ - 1
  let C_R : ℝ := 1 + faddeevMomentRight Q R * Real.exp (faddeevMomentRight Q R)
  let B₀ : ℝ := Real.exp (-ρ.im * R) * C_R
  let F : ℝ → ℝ → ℂ := fun y s ↦ jostSinKernel ρ (max (s - y) 0) * (Q s * jostRight Q ρ s)
  let F' : ℝ → ℂ := fun s ↦
    -(Ioi x₀).indicator (fun s ↦ jostCosKernel ρ (s - x₀) * (Q s * jostRight Q ρ s)) s
  have hsin_c : Continuous (jostSinKernel ρ) :=
    Differentiable.continuous fun u ↦ (hasDerivAt_jostSinKernel ρ u).differentiableAt
  have hF_int : ∀ y > R, Integrable (F y) volume := fun y hy ↦ by
    have hsupp : F y =
        (Ioi y).indicator fun s ↦ jostSinKernel ρ (s - y) * (Q s * jostRight Q ρ s) :=
      funext fun s ↦ by
        by_cases hs : y < s
        · simp [F, hs, max_eq_left (sub_nonneg.mpr hs.le)]
        · simp [F, hs, max_eq_right (sub_nonpos.mpr (not_lt.mp hs)), jostSinKernel]
    rw [hsupp, integrable_indicator_iff measurableSet_Ioi]
    refine ((hQ.integrableOn_sub_mul_norm_Ioi y).mul_const (C_R * Real.exp (-ρ.im * y))).mono'
      (((hsin_c.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (hQ.integrable.aestronglyMeasurable.mul
          (continuous_jostRight hQ hρ).aestronglyMeasurable)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (norm_jostSinKernel_le hρ (mem_Ioi.mp hs).le)
      (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ (hy.trans hs).le) (norm_nonneg _))
      (by positivity) (by positivity [sub_nonneg.mpr (mem_Ioi.mp hs).le])).trans_eq <| by
        calc ((s - y) * Real.exp (ρ.im * s - ρ.im * y)) * (‖Q s‖ * (C_R * Real.exp (-ρ.im * s)))
            = (s - y) * ‖Q s‖ * C_R *
                (Real.exp (ρ.im * s - ρ.im * y) * Real.exp (-ρ.im * s)) := by ring
          _ = (s - y) * ‖Q s‖ * (C_R * Real.exp (-ρ.im * y)) := by
              rw [exp_sub_mul_exp_neg]; ring
  have hF'_meas : AEStronglyMeasurable F' volume :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr <|
      (((continuous_jostCosKernel ρ).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (hQ.integrable.aestronglyMeasurable.mul
          (continuous_jostRight hQ hρ).aestronglyMeasurable)).restrict).neg
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_lip
    (s := Ici R) (Ici_mem_nhds (by dsimp [R]; linarith))
    (by filter_upwards [Ioi_mem_nhds (by dsimp [R]; linarith : R < x₀)] with y hy
        exact (hF_int y hy).aestronglyMeasurable)
    (hF_int x₀ (by dsimp [R]; linarith)) hF'_meas (Filter.Eventually.of_forall fun s ↦ ?_)
    (hQ.integrable_norm.const_mul B₀) ?_).2
  · have hsum := ((hasDerivAt_cexp_const_mul (Complex.I * ρ) x₀).add hderiv_int).congr_deriv (by
      change Complex.I * ρ * Complex.exp (Complex.I * ρ * (x₀ : ℂ)) + ∫ a : ℝ, F' a =
        Complex.I * ρ * Complex.exp (Complex.I * ρ * (x₀ : ℂ)) -
          ∫ s in Ioi x₀, jostCosKernel ρ (s - x₀) * (Q s * jostRight Q ρ s)
      dsimp [F']; rw [integral_neg, integral_indicator measurableSet_Ioi, sub_eq_add_neg])
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [jostRight_eq_volterra hQ hρ y, ← integral_indicator measurableSet_Ioi]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : y < s
    · simp [F, hs, max_eq_left (sub_nonneg.mpr hs.le)]
    · simp [F, hs, max_eq_right (sub_nonpos.mpr (not_lt.mp hs)), jostSinKernel]
  · refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity [faddeevMomentRight_nonneg Q R]),
      dist_eq_norm, Real.dist_eq]
    by_cases hs : s ≤ R
    · have h1 : s - y₁ ≤ 0 := by linarith [mem_Ici.mp hy₁]
      have h2 : s - y₂ ≤ 0 := by linarith [mem_Ici.mp hy₂]
      simp only [F, max_eq_right h1, max_eq_right h2,
        jostSinKernel, intervalIntegral.integral_same, zero_mul, sub_self, norm_zero]
      positivity [faddeevMomentRight_nonneg Q R]
    · push Not at hs
      rw [show F y₁ s - F y₂ s =
          (jostSinKernel ρ (max (s - y₁) 0) - jostSinKernel ρ (max (s - y₂) 0)) *
            (Q s * jostRight Q ρ s) by dsimp [F]; ring, norm_mul, norm_mul]
      exact (mul_le_mul (norm_sub_jostSinKernel_max_le hρ R hy₁ hy₂ s)
        (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ hs.le) (norm_nonneg _))
        (by positivity) (by positivity)).trans_eq <| by
          calc (Real.exp (ρ.im * s - ρ.im * R) * |y₁ - y₂|) *
                (‖Q s‖ * (C_R * Real.exp (-ρ.im * s)))
              = C_R * (Real.exp (ρ.im * s - ρ.im * R) * Real.exp (-ρ.im * s)) *
                  ‖Q s‖ * |y₁ - y₂| := by ring
            _ = B₀ * ‖Q s‖ * |y₁ - y₂| := by rw [exp_sub_mul_exp_neg]; dsimp [B₀]; ring
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with s hs
    rcases Ne.lt_or_gt hs with hlt | hgt
    · simp only [F', mem_Ioi, not_lt.mpr hlt.le, not_false_eq_true, indicator_of_notMem, neg_zero]
      refine (hasDerivAt_const x₀ (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlt] with y hy
      simp [F, max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hy).le), jostSinKernel]
    · simp only [F', mem_Ioi.mpr hgt, indicator_of_mem]
      have hc1 : HasDerivAt (fun y : ℝ ↦ jostSinKernel ρ (s - y))
          (-jostCosKernel ρ (s - x₀)) x₀ := by
        simpa [Function.comp_def] using
          (hasDerivAt_jostSinKernel ρ (s - x₀)).scomp x₀
            ((hasDerivAt_const x₀ s).sub (hasDerivAt_id x₀))
      refine ((hc1.mul_const (Q s * jostRight Q ρ s)).congr_deriv (by ring)).congr_of_eventuallyEq
        ?_
      filter_upwards [Iio_mem_nhds hgt] with y hy
      simp [F, max_eq_left (sub_nonneg.mpr (mem_Iio.mp hy).le)]

private lemma integrableOn_jostCosKernel_mul_Ioi {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ jostCosKernel ρ (s - x) * (Q s * jostRight Q ρ s))
      (Ioi x) volume := by
  let C_x : ℝ := 1 + faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x)
  refine (hQ.integrable_norm.integrableOn.mul_const (C_x * Real.exp (-ρ.im * x))).mono'
    ((((continuous_jostCosKernel ρ).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      (hQ.integrable.aestronglyMeasurable.mul
        (continuous_jostRight hQ hρ).aestronglyMeasurable)).restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (norm_jostCosKernel_le hρ (mem_Ioi.mp hs).le)
    (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ (mem_Ioi.mp hs).le) (norm_nonneg _))
    (by positivity) (by positivity)).trans_eq <| by
      calc Real.exp (ρ.im * s - ρ.im * x) * (‖Q s‖ * (C_x * Real.exp (-ρ.im * s)))
          = ‖Q s‖ * C_x * (Real.exp (ρ.im * s - ρ.im * x) * Real.exp (-ρ.im * s)) := by ring
        _ = ‖Q s‖ * (C_x * Real.exp (-ρ.im * x)) := by rw [exp_sub_mul_exp_neg]; ring

/-- Right Jost derivative asymptotic `(f⁺)'(x, ρ) e^{-i ρ x} → i ρ` as `x → ∞` (`0 ≤ ρ.im`). -/
theorem IsFaddeevPotential.tendsto_deriv_jostRight_mul_exp_atTop {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ deriv (jostRight Q ρ) x * Complex.exp (-Complex.I * ρ * (x : ℂ)))
      atTop (𝓝 (Complex.I * ρ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm := hQ.tendsto_faddeevMomentRight_atTop
  have hlim : Tendsto (fun x : ℝ ↦
      ((1 : ℝ) + faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x)) *
        faddeevTailRight Q x) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hm.mul
      (Real.continuous_exp.continuousAt.tendsto.comp hm))).mul hQ.tendsto_faddeevTailRight_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [(hasDerivAt_jostRight hQ hρ x).deriv, sub_mul,
    show Complex.I * ρ * Complex.exp (Complex.I * ρ * (x : ℂ)) *
        Complex.exp (-Complex.I * ρ * (x : ℂ)) = Complex.I * ρ by
      rw [mul_assoc, ← Complex.exp_add,
        show Complex.I * ρ * (x : ℂ) + -Complex.I * ρ * (x : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one], sub_sub_cancel_left, norm_neg, ← integral_mul_const]
  let C : ℝ := 1 + faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x)
  have hmc : IntegrableOn (fun s : ℝ ↦ jostCosKernel ρ (s - x) * (Q s * jostRight Q ρ s) *
      Complex.exp (-Complex.I * ρ * (x : ℂ))) (Ioi x) volume :=
    (integrableOn_jostCosKernel_mul_Ioi hQ hρ x).mul_const _
  refine (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hmc.norm (hQ.integrable_norm.integrableOn.const_mul C)
      measurableSet_Ioi fun s hs ↦ ?_).trans_eq
      (by rw [integral_const_mul, ← faddeevTailRight_apply])
  have hex : ‖Complex.exp (-Complex.I * ρ * (x : ℂ))‖ = Real.exp (ρ.im * x) := by
    simpa [neg_mul] using norm_exp_I_mul_ofReal (-ρ) x
  rw [norm_mul, norm_mul, norm_mul, hex]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (norm_jostCosKernel_le hρ (mem_Ioi.mp hs).le)
    (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ (mem_Ioi.mp hs).le) (norm_nonneg _))
    (by positivity) (by positivity)) (Real.exp_nonneg _)).trans_eq <| by
      calc Real.exp (ρ.im * s - ρ.im * x) * (‖Q s‖ * (C * Real.exp (-ρ.im * s))) *
            Real.exp (ρ.im * x)
          = C * ‖Q s‖ *
              ((Real.exp (ρ.im * s - ρ.im * x) * Real.exp (-ρ.im * s)) *
                Real.exp (ρ.im * x)) := by ring
        _ = C * ‖Q s‖ := by
            rw [exp_sub_mul_exp_neg, ← Real.exp_add,
              show -ρ.im * x + ρ.im * x = 0 by ring, Real.exp_zero, mul_one]

/-- Left Jost derivative asymptotic `(f⁻)'(x, ρ) e^{i ρ x} → -i ρ` as `x → -∞` (`0 ≤ ρ.im`). -/
theorem IsFaddeevPotential.tendsto_deriv_jostLeft_mul_exp_atBot {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Tendsto (fun x : ℝ ↦ deriv (jostLeft Q ρ) x * Complex.exp (Complex.I * ρ * (x : ℂ)))
      atBot (𝓝 (-Complex.I * ρ)) := by
  have hderiv : ∀ x : ℝ, deriv (jostLeft Q ρ) x =
      -deriv (jostRight (fun s ↦ Q (-s)) ρ) (-x) := fun x ↦ by
    rw [jostLeft_def]
    have hd_r : HasDerivAt (jostRight (fun s ↦ Q (-s)) ρ)
        (deriv (jostRight (fun s ↦ Q (-s)) ρ) (-x)) (-x) :=
      (hasDerivAt_jostRight hQ.comp_neg hρ (-x)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ jostRight (fun s ↦ Q (-s)) ρ (-t))
        (-deriv (jostRight (fun s ↦ Q (-s)) ρ) (-x)) x := by
      simpa [Function.comp_def] using (hd_r.scomp x (hasDerivAt_neg x)).congr_deriv (by simp)
    exact hcomp.deriv
  rw [show (-Complex.I * ρ : ℂ) = -(Complex.I * ρ) by ring]
  refine (((hQ.comp_neg.tendsto_deriv_jostRight_mul_exp_atTop hρ).neg).comp
    Filter.tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  dsimp [Function.comp_def]
  rw [hderiv x, Complex.ofReal_neg,
    show -Complex.I * ρ * -(x : ℂ) = Complex.I * ρ * (x : ℂ) by ring, neg_mul]

private lemma continuous_deriv_jostRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) : Continuous (deriv (jostRight Q ρ)) := by
  have heq : deriv (jostRight Q ρ) = fun x : ℝ ↦
      Complex.I * ρ * Complex.exp (Complex.I * ρ * (x : ℂ)) -
        ∫ s : ℝ, (Ioi x).indicator
          (fun s ↦ jostCosKernel ρ (s - x) * (Q s * jostRight Q ρ s)) s :=
    funext fun x ↦ by
      rw [(hasDerivAt_jostRight hQ hρ x).deriv, integral_indicator measurableSet_Ioi]
  rw [heq]
  have hce : Continuous (fun x : ℝ ↦ Complex.I * ρ * Complex.exp (Complex.I * ρ * (x : ℂ))) := by
    fun_prop
  refine hce.sub (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  let R : ℝ := x₀ - 1
  let C_R : ℝ := 1 + faddeevMomentRight Q R * Real.exp (faddeevMomentRight Q R)
  let M : ℝ := C_R * Real.exp (-ρ.im * R)
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun x ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_jostCosKernel_mul_Ioi hQ hρ x).aestronglyMeasurable) ?_
    (hQ.integrable_norm.mul_const M) ?_
  · filter_upwards [Ioi_mem_nhds (by dsimp [R]; linarith : R < x₀)] with x hx
    refine Filter.Eventually.of_forall fun s ↦ ?_
    by_cases hxs : x < s
    · simp only [mem_Ioi.mpr hxs, indicator_of_mem, norm_mul]
      have hRs : R < s := (mem_Ioi.mp hx).trans hxs
      have hcos_R : ‖jostCosKernel ρ (s - x)‖ ≤ Real.exp (ρ.im * s - ρ.im * R) :=
        (norm_jostCosKernel_le hρ hxs.le).trans (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx]))
      exact (mul_le_mul hcos_R
        (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ hRs.le) (norm_nonneg _))
        (by positivity) (by positivity)).trans_eq <| by
          calc Real.exp (ρ.im * s - ρ.im * R) * (‖Q s‖ * (C_R * Real.exp (-ρ.im * s)))
              = ‖Q s‖ * C_R * (Real.exp (ρ.im * s - ρ.im * R) * Real.exp (-ρ.im * s)) := by ring
            _ = ‖Q s‖ * M := by rw [exp_sub_mul_exp_neg]; dsimp [M]; ring
    · simp only [mem_Ioi, hxs, not_false_eq_true, indicator_of_notMem, norm_zero]
      positivity [faddeevMomentRight_nonneg Q R]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with s hs
    rcases Ne.lt_or_gt hs with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) x₀).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with x hx; simp [not_lt.mpr (mem_Ioi.mp hx).le]
    · have hc : Continuous (fun x : ℝ ↦ jostCosKernel ρ (s - x) * (Q s * jostRight Q ρ s)) :=
        ((continuous_jostCosKernel ρ).comp (continuous_const.sub continuous_id)).mul
          continuous_const
      refine hc.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds hgt] with x hx; simp [mem_Iio.mp hx]

/-- **Right Jost solution solves `-y'' + Q y = ρ² y`**: for `Q ∈ L_{1,1}(ℝ)` and `0 ≤ ρ.im`,
`ODE.jostRight Q ρ` is a Carathéodory solution of `-y'' + Q y = ρ² y` on `ℝ`. -/
theorem IsFaddeevPotential.isSchrodingerSol_jostRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : IsSchrodingerSol Q ρ (jostRight Q ρ) := by
  let f : ℝ → ℂ := jostRight Q ρ
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasDerivAt_jostRight hQ hρ x).differentiableAt
  refine isSchrodingerSol_iff.mpr ⟨hf_diff, continuous_deriv_jostRight hQ hρ, fun a b ↦ ?_⟩
  have hle : ∀ u v : ℝ, u ≤ v →
      deriv f v - deriv f u = ∫ t in u..v, (Q t - ρ ^ 2) * f t := fun u v huv ↦ by
    let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ρ * (t : ℂ))
    have he_cont : Continuous e := by dsimp only [e]; fun_prop
    have hsin_c : Continuous (jostSinKernel ρ) :=
      Differentiable.continuous fun w ↦ (hasDerivAt_jostSinKernel ρ w).differentiableAt
    let K : ℝ × ℝ → ℂ := ({p : ℝ × ℝ | u < p.1 ∧ p.1 ≤ v ∧ p.1 < p.2}).indicator
      fun p ↦ (ρ ^ 2 * jostSinKernel ρ (p.2 - p.1)) * (Q p.2 * f p.2)
    have hK_meas_set : MeasurableSet {p : ℝ × ℝ | u < p.1 ∧ p.1 ≤ v ∧ p.1 < p.2} :=
      (((isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst continuous_const).measurableSet).inter
        (isOpen_lt continuous_fst continuous_snd).measurableSet).congr (Set.ext fun _ ↦ and_assoc)
    have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff hK_meas_set).mpr <|
        ((continuous_const.mul
            (hsin_c.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable.mul
          ((hQ.integrable.aestronglyMeasurable.mul
              hf_diff.continuous.aestronglyMeasurable).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).restrict
    let C_u : ℝ := 1 + faddeevMomentRight Q u * Real.exp (faddeevMomentRight Q u)
    let Cu : ℝ := ‖ρ ^ 2‖ * Real.exp (-ρ.im * u) * C_u
    have hK_int : Integrable K (volume.prod volume) := by
      have hft : Integrable ((Ioc u v).indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      have hfs : Integrable ((Ioi u).indicator fun s : ℝ ↦ Cu * ((s - u) * ‖Q s‖)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          ((hQ.integrableOn_sub_mul_norm_Ioi u).const_mul Cu)
      refine (hft.mul_prod hfs).mono' hK_meas (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : u < p.1 ∧ p.1 ≤ v ∧ p.1 < p.2
      · have hp_mem : p ∈ {p : ℝ × ℝ | u < p.1 ∧ p.1 ≤ v ∧ p.1 < p.2} := hp
        have hpu : u < p.2 := hp.1.trans hp.2.2
        simp only [K, hp_mem, indicator_of_mem, show p.1 ∈ Ioc u v from ⟨hp.1, hp.2.1⟩,
          mem_Ioi.mpr hpu, one_mul, norm_mul]
        have hsin_u :
            ‖jostSinKernel ρ (p.2 - p.1)‖ ≤ (p.2 - u) * Real.exp (ρ.im * p.2 - ρ.im * u) :=
          (norm_jostSinKernel_le hρ hp.2.2.le).trans <| mul_le_mul (by linarith [hp.1])
            (Real.exp_le_exp.mpr (by nlinarith [hp.1])) (by positivity) (by linarith)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hsin_u (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_jostRight_le hQ hρ hpu.le) (norm_nonneg _))
          (by positivity) (by positivity [sub_nonneg.mpr hpu.le])).trans_eq <| by
            calc (‖ρ ^ 2‖ * ((p.2 - u) * Real.exp (ρ.im * p.2 - ρ.im * u))) *
                  (‖Q p.2‖ * (C_u * Real.exp (-ρ.im * p.2)))
                = ‖ρ ^ 2‖ * (Real.exp (ρ.im * p.2 - ρ.im * u) * Real.exp (-ρ.im * p.2)) * C_u *
                    ((p.2 - u) * ‖Q p.2‖) := by ring
              _ = Cu * ((p.2 - u) * ‖Q p.2‖) := by rw [exp_sub_mul_exp_neg]
      · have hp_nmem : p ∉ {p : ℝ × ℝ | u < p.1 ∧ p.1 ≤ v ∧ p.1 < p.2} := hp
        simp only [K, hp_nmem, not_false_eq_true, indicator_of_notMem, norm_zero]
        by_cases h1 : p.1 ∈ Ioc u v
        · by_cases h2 : u < p.2
          · simp only [h1, indicator_of_mem, mem_Ioi.mpr h2, one_mul]
            have := faddeevMomentRight_nonneg Q u; have := sub_nonneg.mpr h2.le; positivity
          · simp [h1, mem_Ioi, h2]
        · simp [h1]
    have hfub := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
    have hKL : (∫ t : ℝ, ∫ s : ℝ, K (t, s)) =
        ∫ t in Ioc u v, ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc u v
      · simp only [ht, indicator_of_mem, ← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
          by_cases hts : t < s <;> simp [K, ht.1, ht.2, hts])
      · have hz : (fun s : ℝ ↦ K (t, s)) = 0 := funext fun s ↦ by
          simp [K, show ¬(u < t ∧ t ≤ v ∧ t < s) from fun ⟨h1, h2, _⟩ ↦ ht ⟨h1, h2⟩]
        simp [ht, hz]
    have hKR : (∫ s : ℝ, ∫ t : ℝ, K (t, s)) =
        (∫ s in Ioc u v, (1 - jostCosKernel ρ (s - u)) * (Q s * f s)) +
        ∫ s in Ioi v, (jostCosKernel ρ (s - v) - jostCosKernel ρ (s - u)) * (Q s * f s) := by
      have hrow : (∫ s : ℝ, ∫ t : ℝ, K (t, s)) =
          ∫ s in Ioi u, (jostCosKernel ρ (s - min v s) - jostCosKernel ρ (s - u)) *
            (Q s * f s) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        by_cases hs : u < s
        · simp only [mem_Ioi.mpr hs, indicator_of_mem]
          have hslice : (fun t : ℝ ↦ K (t, s)) =
              (Ioc u (min v s)).indicator fun t ↦ (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s) :=
            funext fun t ↦ by
              by_cases ht : t ∈ Ioc u (min v s)
              · by_cases hts : t < s
                · simp [K, ht, ht.1, ht.2.trans (min_le_left v s), hts]
                · have heq_ts : t = s := le_antisymm (ht.2.trans (min_le_right v s)) (not_lt.mp hts)
                  subst heq_ts; simp [K, ht, jostSinKernel]
              · simp [K, ht, show ¬(u < t ∧ t ≤ v ∧ t < s) from
                  fun ⟨h1, h2, h3⟩ ↦ ht ⟨h1, le_min h2 h3.le⟩]
          have hftc : (∫ t in u..(min v s), ρ ^ 2 * jostSinKernel ρ (s - t)) =
              jostCosKernel ρ (s - min v s) - jostCosKernel ρ (s - u) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ jostCosKernel ρ (s - τ))
              (fun t _ ↦ by
                have hc : HasDerivAt (fun τ : ℝ ↦ jostCosKernel ρ (s - τ))
                    ((-ρ ^ 2 * jostSinKernel ρ (s - t)) * ((-1 : ℝ) : ℂ)) t := by
                  simpa [Function.comp_def] using
                    (hasDerivAt_jostCosKernel ρ (s - t)).scomp t
                      ((hasDerivAt_const t s).sub (hasDerivAt_id t))
                exact hc.congr_deriv (by simp))
              (((hsin_c.comp (continuous_const.sub continuous_id)).const_mul _).intervalIntegrable
                u (min v s))
          rw [hslice, integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le (le_min huv hs.le),
            intervalIntegral.integral_mul_const, hftc]
        · have hz : (fun t : ℝ ↦ K (t, s)) = 0 := funext fun t ↦ by
            simp [K, show ¬(u < t ∧ t ≤ v ∧ t < s) from fun ⟨h1, _, h3⟩ ↦ hs (h1.trans h3)]
          simp [hs, hz]
      have hcos0 : jostCosKernel ρ 0 = 1 := by
        simp only [jostCosKernel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; norm_num
      have hInt_m : IntegrableOn (fun s : ℝ ↦
          (jostCosKernel ρ (s - min v s) - jostCosKernel ρ (s - u)) * (Q s * f s))
          (Ioi u) volume := by
        have hv_i := integrableOn_jostCosKernel_mul_Ioi hQ hρ v
        have huv_i : IntegrableOn (fun s : ℝ ↦ Q s * f s) (Ioc u v) volume :=
          (integrable_mul_jostRight_Ici hQ hρ u).mono_set (fun _ ht ↦ ht.1.le)
        have h2 : IntegrableOn (fun s : ℝ ↦ jostCosKernel ρ (s - min v s) * (Q s * f s))
            (Ioi u) volume := by
          have hIoc_eq : IntegrableOn (fun s : ℝ ↦ jostCosKernel ρ (s - min v s) * (Q s * f s))
              (Ioc u v) volume :=
            huv_i.congr_fun (fun s hs ↦ by dsimp; rw [min_eq_right hs.2, sub_self, hcos0, one_mul])
              measurableSet_Ioc
          have hIoi_eq : IntegrableOn (fun s : ℝ ↦ jostCosKernel ρ (s - min v s) * (Q s * f s))
              (Ioi v) volume :=
            hv_i.congr_fun (fun s hs ↦ by dsimp [f]; rw [min_eq_left (mem_Ioi.mp hs).le])
              measurableSet_Ioi
          have hunion := hIoc_eq.union hIoi_eq
          rwa [Ioc_union_Ioi_eq_Ioi huv] at hunion
        exact IntegrableOn.congr_fun (h2.sub (integrableOn_jostCosKernel_mul_Ioi hQ hρ u))
          (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
      have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (s := Ioc u v) (t := Ioi v)
        (hInt_m.mono_set Ioc_subset_Ioi_self) (hInt_m.mono_set (Ioi_subset_Ioi huv))
      rw [Ioc_union_Ioi_eq_Ioi huv] at hsplit; rw [hrow, hsplit]; congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [min_eq_right hs.2, sub_self, hcos0]
      · refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        rw [min_eq_left (mem_Ioi.mp hs).le]
    rw [hKL, hKR] at hfub
    have hQf_uv : IntegrableOn (fun t : ℝ ↦ Q t * f t) (Ioc u v) volume :=
      (integrable_mul_jostRight_Ici hQ hρ u).mono_set fun _ ht ↦ ht.1.le
    have he_uv : IntegrableOn (fun t : ℝ ↦ ρ ^ 2 * e t) (Ioc u v) volume :=
      ((he_cont.const_mul (ρ ^ 2)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hK_uv : IntegrableOn
        (fun t : ℝ ↦ ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s))
        (Ioc u v) volume :=
      hK_int.integral_prod_left.integrableOn.congr_fun (fun t ht ↦ by
        rw [← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
          by_cases hts : t < s <;> simp [K, ht.1, ht.2, hts])) measurableSet_Ioc
    have hrhs : (∫ t in u..v, (Q t - ρ ^ 2) * f t) = (∫ t in Ioc u v, Q t * f t) -
        (∫ t in u..v, ρ ^ 2 * e t) -
        ∫ t in Ioc u v, ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s) := by
      have hsub1 : (∫ t in Ioc u v, Q t * f t - ρ ^ 2 * e t) =
          (∫ t in Ioc u v, Q t * f t) - ∫ t in Ioc u v, ρ ^ 2 * e t :=
        integral_sub hQf_uv he_uv
      have hsub2 : (∫ t in Ioc u v, (Q t * f t - ρ ^ 2 * e t) -
            ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s)) =
          (∫ t in Ioc u v, Q t * f t - ρ ^ 2 * e t) -
            ∫ t in Ioc u v, ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s) :=
        integral_sub (hQf_uv.sub he_uv) hK_uv
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
        ← hsub1, ← hsub2]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hv := jostRight_eq_volterra hQ hρ t
      have hmul : ρ ^ 2 * ∫ s in Ioi t, jostSinKernel ρ (s - t) * (Q s * f s) =
          ∫ s in Ioi t, (ρ ^ 2 * jostSinKernel ρ (s - t)) * (Q s * f s) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      dsimp [f, e] at hv hmul ⊢; rw [sub_mul, hv, mul_add, mul_add, hmul]; ring
    have he_ftc : -(∫ t in u..v, ρ ^ 2 * e t) = Complex.I * ρ * e v - Complex.I * ρ * e u := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        ((hasDerivAt_cexp_const_mul (Complex.I * ρ) t).const_mul (Complex.I * ρ)).congr_deriv
          (by calc (Complex.I * ρ) * (Complex.I * ρ * e t) = Complex.I ^ 2 * ρ ^ 2 * e t := by ring
                _ = -(ρ ^ 2 * e t) := by rw [Complex.I_sq]; ring))
        (((he_cont.const_mul (ρ ^ 2)).neg).intervalIntegrable u v)
    have hcos_u := integrableOn_jostCosKernel_mul_Ioi hQ hρ u
    have hcos_v := integrableOn_jostCosKernel_mul_Ioi hQ hρ v
    have h1_sub : (∫ s in Ioc u v, Q s * f s) -
        (∫ s in Ioc u v, (1 - jostCosKernel ρ (s - u)) * (Q s * f s)) =
        ∫ s in Ioc u v, jostCosKernel ρ (s - u) * (Q s * f s) := by
      rw [← integral_sub hQf_uv (IntegrableOn.congr_fun
        (hQf_uv.sub (hcos_u.mono_set Ioc_subset_Ioi_self))
        (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have h2_sub : (∫ s in Ioi v, (jostCosKernel ρ (s - v) - jostCosKernel ρ (s - u)) *
          (Q s * f s)) =
        (∫ s in Ioi v, jostCosKernel ρ (s - v) * (Q s * f s)) -
          ∫ s in Ioi v, jostCosKernel ρ (s - u) * (Q s * f s) := by
      rw [← integral_sub hcos_v (hcos_u.mono_set (Ioi_subset_Ioi huv))]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hunion_u : (∫ s in Ioi u, jostCosKernel ρ (s - u) * (Q s * f s)) =
        (∫ s in Ioc u v, jostCosKernel ρ (s - u) * (Q s * f s)) +
        ∫ s in Ioi v, jostCosKernel ρ (s - u) * (Q s * f s) := by
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (s := Ioc u v) (t := Ioi v)
        (hcos_u.mono_set Ioc_subset_Ioi_self) (hcos_u.mono_set (Ioi_subset_Ioi huv))
      rwa [Ioc_union_Ioi_eq_Ioi huv] at hu
    rw [hrhs, hfub, h2_sub, (hasDerivAt_jostRight hQ hρ v).deriv,
      (hasDerivAt_jostRight hQ hρ u).deriv, hunion_u]
    linear_combination -he_ftc - h1_sub
  rcases le_total a b with h | h; · exact hle a b h
  · rw [intervalIntegral.integral_symm b a, ← hle b a h]; ring

/-- **Left Jost solution solves `-y'' + Q y = ρ² y`**: for `Q ∈ L_{1,1}(ℝ)` and `0 ≤ ρ.im`,
`ODE.jostLeft Q ρ` is a Carathéodory solution of `-y'' + Q y = ρ² y` on `ℝ`. -/
theorem IsFaddeevPotential.isSchrodingerSol_jostLeft {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) : IsSchrodingerSol Q ρ (jostLeft Q ρ) := by
  rw [jostLeft_def]; simpa using (hQ.comp_neg.isSchrodingerSol_jostRight hρ).comp_neg

end ODE
