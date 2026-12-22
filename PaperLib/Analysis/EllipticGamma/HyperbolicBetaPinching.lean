module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGammaAnalytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pole-Pinching Normalization Limit for the Hyperbolic Beta Integral

This module establishes the pole-pinching normalization limit as $\varepsilon \to 0^+$ that fixes
the proportionality constant $C(\omega_1, \omega_2) = 1$ in the hyperbolic Askey--Wilson beta
integral.

For periods $\omega_1, \omega_2 \in \mathbb{C}$ with $\mathrm{Im}(\omega_1 / \omega_2) > 0$,
$\mathrm{Re}(\omega_1) > 0$, and $\mathrm{Re}(\omega_2) > 0$, and a complex parameter $w_0$
satisfying $\mathrm{Re}(w_0) > 0$ and $\mathrm{Re}((2 w_0 - (\omega_1 + \omega_2)) /
(\omega_1 \omega_2)) < 0$, we evaluate the limit as $\varepsilon \to 0^+$ of $\varepsilon$ times
the specialized hyperbolic beta integral at $(\varepsilon, \varepsilon, w_0, w_0)$ and match it
with the corresponding closed-form product limit
$\frac{(\omega_1 \omega_2)^{1/2}}{4 \pi} \widetilde{G}(w_0 \mid \omega_1, \omega_2)^4$.
All proofs use standard Lean axioms only.

## Main declarations

* `EllipticGamma.integrable_sq_div_one_add_sq_sq`,
  `EllipticGamma.integral_four_sq_div_one_add_sq_sq`: integrability of $u^2 / (1 + u^2)^2$ and
  evaluation $\int_{\mathbb{R}} \frac{4 u^2}{(1 + u^2)^2}\,du = 2\pi$.
* `EllipticGamma.hyperbolicBetaPinchIntegrand`: pinching integrand at
  $(\varepsilon, \varepsilon, w_0, w_0)$ with defining formula, applied simp lemma, and evenness.
* `EllipticGamma.tendsto_mul_hyperbolicBeta_pinch`,
  `EllipticGamma.tendsto_mul_hyperbolicBetaRHS_pinch`: matching pinching limits of $\varepsilon$
  times the integral and closed-form product as $\varepsilon \to 0^+$.
* `EllipticGamma.const_eq_one_of_hyperbolicBeta_pinch_eventually`,
  `EllipticGamma.const_eq_one_of_hyperbolicBeta_proportional`: deduction that any proportionality
  constant $C$ between the integral and closed-form product satisfies $C = 1$.
-/

public section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace EllipticGamma

open PaperLib.EllipticGamma

/-! ### Elementary real integral -/

section ElementaryIntegral

/-- Integrability of $u \mapsto u^2 / (1 + u^2)^2$ on $\mathbb{R}$. -/
theorem integrable_sq_div_one_add_sq_sq :
    MeasureTheory.Integrable (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2) ^ 2) := by
  refine integrable_inv_one_add_sq.mono'
    (Continuous.div (by fun_prop) (by fun_prop)
      fun x ↦ pow_ne_zero 2 (by positivity)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc u ^ 2 / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2) / (1 + u ^ 2) ^ 2 := by gcongr; linarith
    _ = (1 + u ^ 2)⁻¹ := by field_simp [hpos.ne']

private theorem tendsto_neg_div_one_add_sq_atTop :
    Tendsto (fun u : ℝ ↦ -u / (1 + u ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ u⁻¹) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hpos,
    div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

private theorem hasDerivAt_neg_div_one_add_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -x / (1 + x ^ 2)) ((u ^ 2 - 1) / (1 + u ^ 2) ^ 2) u := by
  have hnum : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    convert (hasDerivAt_pow 2 u).const_add (1 : ℝ) using 1; ring
  convert hnum.div hden (by positivity : (1 + u ^ 2 : ℝ) ≠ 0) using 1; ring

/-- Evaluation of the elementary pinching integral
$\int_{-\infty}^{\infty} \frac{4 u^2}{(1 + u^2)^2}\,du = 2\pi$. -/
theorem integral_four_sq_div_one_add_sq_sq :
    (∫ u : ℝ, (4 * u ^ 2) / (1 + u ^ 2) ^ 2) = 2 * Real.pi := by
  have hsub_eq : (fun u : ℝ ↦ (u ^ 2 - 1) / (1 + u ^ 2) ^ 2) =
      fun u : ℝ ↦ 2 * (u ^ 2 / (1 + u ^ 2) ^ 2) - (1 + u ^ 2)⁻¹ := by
    ext u
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hsub_int : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) / (1 + u ^ 2) ^ 2) := by
    rw [hsub_eq]; exact (integrable_sq_div_one_add_sq_sq.const_mul 2).sub integrable_inv_one_add_sq
  have hbot : Tendsto (fun u : ℝ ↦ -u / (1 + u ^ 2)) atBot (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using
      tendsto_neg_div_one_add_sq_atTop.neg.comp tendsto_neg_atBot_atTop
  have hzero : (∫ u : ℝ, (u ^ 2 - 1) / (1 + u ^ 2) ^ 2) = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto
      hasDerivAt_neg_div_one_add_sq hsub_int hbot tendsto_neg_div_one_add_sq_atTop
  have hdecomp : (fun u : ℝ ↦ (4 * u ^ 2) / (1 + u ^ 2) ^ 2) =
      fun u : ℝ ↦ 2 * (1 + u ^ 2)⁻¹ + 2 * ((u ^ 2 - 1) / (1 + u ^ 2) ^ 2) := by
    ext u
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [hdecomp, integral_add (integrable_inv_one_add_sq.const_mul 2) (hsub_int.const_mul 2),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq, hzero]
  ring

end ElementaryIntegral

/-! ### Pinching integrand and algebraic helpers -/

section PinchIntegrand

/-- Integrand of the hyperbolic Askey--Wilson beta integral specialized to the pinching parameters
$(\varepsilon, \varepsilon, w_0, w_0)$. -/
noncomputable def hyperbolicBetaPinchIntegrand (ω₁ ω₂ w₀ : ℂ) (ε t : ℝ) : ℂ :=
  ((hyperbolicGammaMer ((ε : ℂ) + Complex.I * (t : ℂ)) ω₁ ω₂ *
      hyperbolicGammaMer ((ε : ℂ) - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
    (hyperbolicGammaMer (w₀ + Complex.I * (t : ℂ)) ω₁ ω₂ *
      hyperbolicGammaMer (w₀ - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
    hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
    hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
    (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))

/-- Explicit defining formula for `hyperbolicBetaPinchIntegrand`. -/
theorem hyperbolicBetaPinchIntegrand_def (ω₁ ω₂ w₀ : ℂ) :
    hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ = fun ε t : ℝ ↦
      ((hyperbolicGammaMer ((ε : ℂ) + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer ((ε : ℂ) - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
        (hyperbolicGammaMer (w₀ + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer (w₀ - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
        hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- Applied defining formula for `hyperbolicBetaPinchIntegrand`. -/
@[simp, grind =]
theorem hyperbolicBetaPinchIntegrand_apply (ω₁ ω₂ w₀ : ℂ) (ε t : ℝ) :
    hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t =
      ((hyperbolicGammaMer ((ε : ℂ) + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer ((ε : ℂ) - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
        (hyperbolicGammaMer (w₀ + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer (w₀ - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 2 *
        hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- Evenness of `hyperbolicBetaPinchIntegrand` in the integration variable `t`. -/
theorem hyperbolicBetaPinchIntegrand_neg (ω₁ ω₂ w₀ : ℂ) (ε t : ℝ) :
    hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (-t) =
      hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t := by
  simp only [hyperbolicBetaPinchIntegrand_apply, Complex.ofReal_neg, mul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]; ring

private theorem cpow_half_ne_zero {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) :
    (ω₁ * ω₂) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hne := ne_zero_of_div_im_pos hω
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hne.1 hne.2)]; exact Complex.exp_ne_zero _

private theorem inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

private theorem tendsto_ofReal_mul_ne_zero {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * c) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * c) 0 := by fun_prop
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') hc

private theorem integrable_exp_neg_mul_abs_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-(a * |t|))) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * |t|))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun
      (fun t ht ↦ by simp [abs_of_pos ht, neg_mul]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * |t|))) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun t ht ↦ by simp [abs_of_nonpos ht]) measurableSet_Iic
  simpa [← Set.compl_Iic] using hneg.union hpos

private theorem le_exp_tail_of_le {x M a T s : ℝ} (ha : 0 < a) (hs : s ≤ T) (hx : x ≤ M) :
    x ≤ max M 0 * Real.exp (a * T) * Real.exp (-(a * s)) := by
  have hexp : 1 ≤ Real.exp (a * T) * Real.exp (-(a * s)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
  calc x ≤ max M 0 := hx.trans (le_max_left M 0)
    _ ≤ max M 0 * (Real.exp (a * T) * Real.exp (-(a * s))) := by
        simpa using mul_le_mul_of_nonneg_left hexp (le_max_right M 0)
    _ = max M 0 * Real.exp (a * T) * Real.exp (-(a * s)) := by ring

private theorem bernoulliTwoTwo_pinch_exponent {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (w₀ : ℂ) (ε t : ℝ) :
    2 * (-(π * I / 2 * bernoulliTwoTwo ((ε : ℂ) + I * (t : ℂ)) ω₁ ω₂) +
        π * I / 2 * bernoulliTwoTwo ((ε : ℂ) - I * (t : ℂ)) ω₁ ω₂) +
      2 * (-(π * I / 2 * bernoulliTwoTwo (w₀ + I * (t : ℂ)) ω₁ ω₂) +
        π * I / 2 * bernoulliTwoTwo (w₀ - I * (t : ℂ)) ω₁ ω₂) +
      (π * I / 2 * bernoulliTwoTwo (ω₁ + ω₂ - 2 * (I * (t : ℂ))) ω₁ ω₂ +
        -(π * I / 2 * bernoulliTwoTwo (ω₁ + ω₂ + 2 * (I * (t : ℂ))) ω₁ ω₂)) =
      ((2 * π * t : ℝ) : ℂ) * ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)) := by
  simp only [bernoulliTwoTwo_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hω₁, hω₂]; ring_nf; simp only [Complex.I_sq]; ring

private theorem continuousAt_pinchIntegrand_prod
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {p : ℝ × ℝ} (hp_re : 0 ≤ p.1) (hp_ne : 0 < p.1 ∨ p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ q.1 q.2) p := by
  set G : ℂ → ℂ := fun w ↦ hyperbolicGammaMer w ω₁ ω₂
  have hcomp : ∀ (f : ℝ × ℝ → ℂ), ContinuousAt f p → f p ∉ hyperbolicGammaPoles ω₁ ω₂ →
      ContinuousAt (fun q ↦ G (f q)) p := fun f hf hnp ↦
    ContinuousAt.comp (g := G) (f := f) (differentiableAt_hyperbolicGammaMer hω_im hnp).continuousAt
      hf
  have hz_ne : ∀ s : ℝ, s = p.2 ∨ s = -p.2 → ((p.1 : ℂ) + I * (s : ℂ)) ≠ 0 := by
    intro s hs h0
    rcases hp_ne with h1 | h2
    · have := congr_arg Complex.re h0; simp at this; linarith
    · have := congr_arg Complex.im h0; simp at this
      rcases hs with rfl | rfl <;> exact h2 (by linarith)
  have h1 := hcomp (fun q ↦ (q.1 : ℂ) + I * (q.2 : ℂ)) (by fun_prop)
    (not_mem_hyperbolicGammaPoles_of_re_nonneg_of_ne_zero hω₁_re hω₂_re (by simp [hp_re])
      (hz_ne p.2 (Or.inl rfl)))
  have h2 := hcomp (fun q ↦ (q.1 : ℂ) - I * (q.2 : ℂ)) (by fun_prop) (by
    rw [show (p.1 : ℂ) - I * (p.2 : ℂ) = (p.1 : ℂ) + I * ((-p.2 : ℝ) : ℂ) by push_cast; ring]
    exact not_mem_hyperbolicGammaPoles_of_re_nonneg_of_ne_zero hω₁_re hω₂_re (by simp [hp_re])
      (hz_ne (-p.2) (Or.inr rfl)))
  have h3 := hcomp (fun q ↦ w₀ + I * (q.2 : ℂ)) (by fun_prop)
    (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp [hw₀_re]))
  have h4 := hcomp (fun q ↦ w₀ - I * (q.2 : ℂ)) (by fun_prop)
    (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp [hw₀_re]))
  have h5 := hcomp (fun q ↦ ω₁ + ω₂ - 2 * (I * (q.2 : ℂ))) (by fun_prop)
    (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp; linarith))
  have h6 := hcomp (fun q ↦ ω₁ + ω₂ + 2 * (I * (q.2 : ℂ))) (by fun_prop)
    (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp; linarith))
  exact (((((h1.mul h2).pow 2).mul ((h3.mul h4).pow 2)).mul h5).mul h6).div_const _

private theorem continuous_pinchIntegrand_of_pos
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun t : ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_pinchIntegrand_prod hω_im hω₁_re hω₂_re hw₀_re (p := (ε, t)) hε.le
      (Or.inl hε)).comp (ContinuousAt.prodMk continuousAt_const continuousAt_id)

end PinchIntegrand

/-! ### Uniform tail decay, integrability, and outer integral vanishing -/

section OuterTail

private theorem exists_uniform_tail_bound
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_bal : ((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    ∃ (δ_bal lam T₀ C_tail : ℝ), 0 < δ_bal ∧ 0 < lam ∧ 0 ≤ T₀ ∧ 0 ≤ C_tail ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ_bal → ∀ t : ℝ, T₀ ≤ |t| →
        ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ ≤
          C_tail * Real.exp (-(2 * π * lam * |t|)) := by
  have hne := ne_zero_of_div_im_pos hω_im
  set lam : ℝ := -((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  set δ_bal : ℝ := lam / (2 * ‖(ω₁ * ω₂)⁻¹‖ + 1)
  have hδ_bal : 0 < δ_bal := div_pos hlam (by positivity)
  set R : ℝ := max (max δ_bal ‖w₀‖) ‖ω₁ + ω₂‖
  rcases hyperbolicGammaMer_asymptotic_neg hω_im hω₁_re hω₂_re R with ⟨T₁, hT₁, hneg⟩
  rcases hyperbolicGammaMer_asymptotic_pos hω_im hω₁_re hω₂_re R with ⟨T₂, _, hpos⟩
  set T₀ : ℝ := max T₁ T₂
  set C_tail : ℝ := 4 ^ 10 / ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖
  set G : ℂ → ℂ := fun z ↦ hyperbolicGammaMer z ω₁ ω₂
  set Ep : ℂ → ℝ := fun z ↦ ‖cexp (π * I / 2 * bernoulliTwoTwo z ω₁ ω₂)‖
  set En : ℂ → ℝ := fun z ↦ ‖cexp (-(π * I / 2 * bernoulliTwoTwo z ω₁ ω₂))‖
  refine ⟨δ_bal, lam, T₀, C_tail, hδ_bal, hlam, hT₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro ε hε0 hε_le t ht
  suffices hnonneg : ∀ s : ℝ, T₀ ≤ s →
      ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε s‖ ≤ C_tail * Real.exp (-(2 * π * lam * s)) by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht ⊢; exact hnonneg t ht
    · rw [abs_of_nonpos ht0] at ht ⊢; rw [← hyperbolicBetaPinchIntegrand_neg]; exact hnonneg (-t) ht
  intro s hs
  have hs0 : 0 ≤ s := (hT₁.trans (le_max_left _ _)).trans hs
  have hεR : ‖(ε : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hε0]
    exact hε_le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb1 : ‖G ((ε : ℂ) + I * (s : ℂ))‖ ≤ 4 * En ((ε : ℂ) + I * (s : ℂ)) :=
    (hpos (ε : ℂ) hεR s ((le_max_right T₁ T₂).trans hs)).2.2
  have hb2 : ‖G ((ε : ℂ) - I * (s : ℂ))‖ ≤ 4 * Ep ((ε : ℂ) - I * (s : ℂ)) := by
    have h := (hneg (ε : ℂ) hεR (-s) (by linarith [le_max_left T₁ T₂])).2.2
    rwa [show (ε : ℂ) + I * ((-s : ℝ) : ℂ) = (ε : ℂ) - I * (s : ℂ) by push_cast; ring] at h
  have hb3 : ‖G (w₀ + I * (s : ℂ))‖ ≤ 4 * En (w₀ + I * (s : ℂ)) :=
    (hpos w₀ ((le_max_right _ _).trans (le_max_left _ _)) s ((le_max_right T₁ T₂).trans hs)).2.2
  have hb4 : ‖G (w₀ - I * (s : ℂ))‖ ≤ 4 * Ep (w₀ - I * (s : ℂ)) := by
    have h := (hneg w₀ ((le_max_right _ _).trans (le_max_left _ _)) (-s)
      (by linarith [le_max_left T₁ T₂])).2.2
    rwa [show w₀ + I * ((-s : ℝ) : ℂ) = w₀ - I * (s : ℂ) by push_cast; ring] at h
  have hb5 : ‖G (ω₁ + ω₂ - 2 * (I * (s : ℂ)))‖ ≤ 4 * Ep (ω₁ + ω₂ - 2 * (I * (s : ℂ))) := by
    have h := (hneg (ω₁ + ω₂) (le_max_right _ _) (-2 * s) (by linarith [le_max_left T₁ T₂])).2.2
    rwa [show ω₁ + ω₂ + I * ((-2 * s : ℝ) : ℂ) = ω₁ + ω₂ - 2 * (I * (s : ℂ)) by
      push_cast; ring] at h
  have hb6 : ‖G (ω₁ + ω₂ + 2 * (I * (s : ℂ)))‖ ≤ 4 * En (ω₁ + ω₂ + 2 * (I * (s : ℂ))) := by
    have h := (hpos (ω₁ + ω₂) (le_max_right _ _) (2 * s) (by linarith [le_max_right T₁ T₂])).2.2
    rwa [show ω₁ + ω₂ + I * ((2 * s : ℝ) : ℂ) = ω₁ + ω₂ + 2 * (I * (s : ℂ)) by
      push_cast; ring] at h
  have h12 := pow_le_pow_left₀ (by positivity)
    (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)) 2
  have h34 := pow_le_pow_left₀ (by positivity)
    (mul_le_mul hb3 hb4 (norm_nonneg _) (by positivity)) 2
  have hprod_le := mul_le_mul (mul_le_mul h12 h34 (by positivity) (by positivity))
    (mul_le_mul hb5 hb6 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  have hexp_eq :
      ((En ((ε : ℂ) + I * (s : ℂ)) * Ep ((ε : ℂ) - I * (s : ℂ))) ^ 2 *
          (En (w₀ + I * (s : ℂ)) * Ep (w₀ - I * (s : ℂ))) ^ 2) *
        (Ep (ω₁ + ω₂ - 2 * (I * (s : ℂ))) * En (ω₁ + ω₂ + 2 * (I * (s : ℂ)))) =
      Real.exp (2 * π * s * ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re) := by
    dsimp only [Ep, En]
    simp only [← norm_mul, ← Complex.exp_add, ← norm_pow, ← exp_natCast_mul]
    rw [show (2 : ℕ) = (2 : ℂ) by rfl, bernoulliTwoTwo_pinch_exponent hne.1 hne.2 w₀ ε s,
      Complex.norm_exp, Complex.re_ofReal_mul]
  have hre_le : ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re ≤ -lam := by
    rw [show (2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂) =
        ((2 * ε : ℝ) : ℂ) * (ω₁ * ω₂)⁻¹ + (2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂) by
      push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring, Complex.add_re, Complex.re_ofReal_mul]
    have h1 : 2 * ε * (ω₁ * ω₂)⁻¹.re ≤ 2 * δ_bal * ‖(ω₁ * ω₂)⁻¹‖ := by
      have := Complex.re_le_norm (ω₁ * ω₂)⁻¹; nlinarith [norm_nonneg (ω₁ * ω₂)⁻¹]
    have h2 : 2 * δ_bal * ‖(ω₁ * ω₂)⁻¹‖ ≤ lam := by
      have hmul : δ_bal * (2 * ‖(ω₁ * ω₂)⁻¹‖ + 1) = lam := div_mul_cancel₀ lam (by positivity)
      nlinarith
    dsimp only [lam] at h2 ⊢; linarith
  have hden_pos : 0 < ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖ :=
    norm_pos_iff.mpr (mul_ne_zero two_ne_zero (cpow_half_ne_zero hω_im))
  rw [hyperbolicBetaPinchIntegrand_apply, norm_div]
  have hnum :
      ‖(G ((ε : ℂ) + I * (s : ℂ)) * G ((ε : ℂ) - I * (s : ℂ))) ^ 2 *
          (G (w₀ + I * (s : ℂ)) * G (w₀ - I * (s : ℂ))) ^ 2 *
          G (ω₁ + ω₂ - 2 * (I * (s : ℂ))) * G (ω₁ + ω₂ + 2 * (I * (s : ℂ)))‖ ≤
        4 ^ 10 * Real.exp (-(2 * π * lam * s)) := by
    simp only [norm_mul, norm_pow]
    have hstep : (‖G ((ε : ℂ) + I * (s : ℂ))‖ * ‖G ((ε : ℂ) - I * (s : ℂ))‖) ^ 2 *
        (‖G (w₀ + I * (s : ℂ))‖ * ‖G (w₀ - I * (s : ℂ))‖) ^ 2 *
        ‖G (ω₁ + ω₂ - 2 * (I * (s : ℂ)))‖ * ‖G (ω₁ + ω₂ + 2 * (I * (s : ℂ)))‖ ≤
        4 ^ 10 * Real.exp (2 * π * s * ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re) := by
      rw [← hexp_eq]; linarith
    refine hstep.trans ?_
    have harg : 2 * π * s * ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re ≤
        -(2 * π * lam * s) := by
      have h2pis : 0 ≤ 2 * π * s := by positivity
      nlinarith
    gcongr
  calc _ ≤ 4 ^ 10 * Real.exp (-(2 * π * lam * s)) / ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖ :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = C_tail * Real.exp (-(2 * π * lam * s)) := by dsimp only [C_tail]; ring

private theorem integrable_pinchIntegrand_of_small
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {ε lam T₀ C_tail : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (htail : ∀ t : ℝ, T₀ ≤ |t| →
      ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ ≤ C_tail * Real.exp (-(2 * π * lam * |t|))) :
    Integrable (fun t : ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t) := by
  have hcont := continuous_pinchIntegrand_of_pos hω_im hω₁_re hω₂_re hw₀_re hε
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -max T₀ 0) (b := max T₀ 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  set C : ℝ := max C_tail (max M 0 * Real.exp (2 * π * lam * max T₀ 0))
  refine ((integrable_exp_neg_mul_abs_real (by positivity : 0 < 2 * π * lam)).const_mul
    C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : T₀ ≤ |t|
  · exact (htail t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at ht
    have hle : |t| ≤ max T₀ 0 := ht.le.trans (le_max_left _ _)
    exact (le_exp_tail_of_le (by positivity : 0 < 2 * π * lam) hle (hM t (abs_le.mp hle))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private theorem tendsto_outer_pinch_zero
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {δ δ_bal lam T₀ C_tail : ℝ}
    (hδ : 0 < δ) (hδ_bal : 0 < δ_bal) (hlam : 0 < lam)
    (htail : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ_bal → ∀ t : ℝ, T₀ ≤ |t| →
      ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ ≤ C_tail * Real.exp (-(2 * π * lam * |t|))) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
        ∫ t in (Set.Icc (-δ) δ)ᶜ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set δ' : ℝ := min (δ / 2) δ_bal
  have hδ' : 0 < δ' := lt_min (by positivity) hδ_bal
  set T : ℝ := max T₀ δ
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ q.1 q.2)
    (s := Set.Icc 0 δ' ×ˢ Set.Icc δ T) fun q hq ↦
      (continuousAt_pinchIntegrand_prod hω_im hω₁_re hω₂_re hw₀_re hq.1.1
        (Or.inr (by linarith [hq.2.1]))).continuousWithinAt
  set C_out : ℝ := max C_tail (max M 0 * Real.exp (2 * π * lam * T))
  have hdom_int : Integrable (fun t : ℝ ↦ C_out * Real.exp (-(2 * π * lam * |t|))) :=
    (integrable_exp_neg_mul_abs_real (by positivity : 0 < 2 * π * lam)).const_mul C_out
  set K : ℝ := ∫ t : ℝ, C_out * Real.exp (-(2 * π * lam * |t|))
  have hlim_zero : Tendsto (fun ε : ℝ ↦ ε * K) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ ε * K) 0 := by fun_prop
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ')] with ε (hε0 : 0 < ε) (hε_lt : ε < δ')
  have hε_bal : ε ≤ δ_bal := hε_lt.le.trans (min_le_right _ _)
  have hbd_compl : ∀ t ∈ (Set.Icc (-δ) δ)ᶜ,
      ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ ≤ C_out * Real.exp (-(2 * π * lam * |t|)) := by
    intro t ht
    by_cases hT : T₀ ≤ |t|
    · exact (htail ε hε0.le hε_bal t hT).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · push Not at hT
      have hgt : δ < |t| := by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
      have hnorm_eq : ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ =
          ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε |t|‖ := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
        · rw [abs_of_nonpos ht0, hyperbolicBetaPinchIntegrand_neg]
      rw [hnorm_eq]
      exact (le_exp_tail_of_le (by positivity : 0 < 2 * π * lam) (hT.le.trans (le_max_left _ _))
        (hM (ε, |t|) ⟨⟨hε0.le, hε_lt.le⟩, ⟨hgt.le, hT.le.trans (le_max_left _ _)⟩⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hint_norm :
      ‖∫ t in (Set.Icc (-δ) δ)ᶜ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ ≤ K := by
    calc _ ≤ ∫ t in (Set.Icc (-δ) δ)ᶜ, ‖hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Set.Icc (-δ) δ)ᶜ, C_out * Real.exp (-(2 * π * lam * |t|)) :=
          setIntegral_mono_on
            (integrable_pinchIntegrand_of_small hω_im hω₁_re hω₂_re hw₀_re hε0 hlam
              (htail ε hε0.le hε_bal)).norm.integrableOn
            hdom_int.integrableOn measurableSet_Icc.compl hbd_compl
      _ ≤ K := setIntegral_le_integral hdom_int
          (Filter.Eventually.of_forall fun t ↦ mul_nonneg (le_trans (by positivity)
            (le_max_right _ _)) (Real.exp_pos _).le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  exact mul_le_mul_of_nonneg_left hint_norm hε0.le

end OuterTail

/-! ### Inner pinching limit via dominated convergence -/

section InnerPinch

private theorem rescaled_pinchIntegrand_eq (ω₁ ω₂ w₀ : ℂ) {ε u : ℝ} (hε : ε ≠ 0) (hu : u ≠ 0) :
    (ε : ℂ) ^ 2 * hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * u) =
      ((((ε : ℂ) + I * ((ε * u : ℝ) : ℂ)) *
          hyperbolicGammaMer ((ε : ℂ) + I * ((ε * u : ℝ) : ℂ)) ω₁ ω₂) *
        (((ε : ℂ) - I * ((ε * u : ℝ) : ℂ)) *
          hyperbolicGammaMer ((ε : ℂ) - I * ((ε * u : ℝ) : ℂ)) ω₁ ω₂)) ^ 2 *
        (hyperbolicGammaMer (w₀ + I * ((ε * u : ℝ) : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer (w₀ - I * ((ε * u : ℝ) : ℂ)) ω₁ ω₂) ^ 2 *
        (hyperbolicGammaMer (ω₁ + ω₂ - 2 * (I * ((ε * u : ℝ) : ℂ))) ω₁ ω₂ /
          (2 * (I * ((ε * u : ℝ) : ℂ)))) *
        (hyperbolicGammaMer (ω₁ + ω₂ + 2 * (I * ((ε * u : ℝ) : ℂ))) ω₁ ω₂ /
          (-(2 * (I * ((ε * u : ℝ) : ℂ))))) *
        (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) / (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have h1u : (1 + (u : ℂ) ^ 2) ≠ 0 := by
    have : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  set t : ℂ := ((ε * u : ℝ) : ℂ)
  set z₁ : ℂ := (ε : ℂ) + I * t; set z₂ : ℂ := (ε : ℂ) - I * t; set z₃ : ℂ := 2 * (I * t)
  set G : ℂ → ℂ := fun z ↦ hyperbolicGammaMer z ω₁ ω₂
  set A : ℂ := (G z₁ * G z₂) ^ 2 * (G (w₀ + I * t) * G (w₀ - I * t)) ^ 2 *
    G (ω₁ + ω₂ - z₃) * G (ω₁ + ω₂ + z₃)
  have hz12 : (z₁ * z₂) ^ 2 = (ε : ℂ) ^ 4 * (1 + (u : ℂ) ^ 2) ^ 2 := by
    have hI : z₁ * z₂ = (ε : ℂ) ^ 2 * (1 + (u : ℂ) ^ 2) := by
      dsimp only [z₁, z₂, t]; push_cast
      linear_combination -(ε : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I_sq
    rw [hI]; ring
  have hz34 : z₃ * (-z₃) = 4 * (ε : ℂ) ^ 2 * (u : ℂ) ^ 2 := by
    dsimp only [z₃, t]; push_cast
    linear_combination -4 * (ε : ℂ) ^ 2 * (u : ℂ) ^ 2 * Complex.I_sq
  have hz3_ne : z₃ ≠ 0 := by
    dsimp only [z₃, t]; push_cast
    exact mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero (mul_ne_zero hεc huc))
  rw [hyperbolicBetaPinchIntegrand_apply]
  change (ε : ℂ) ^ 2 * (A / (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))) = _
  have hrhs :
      ((z₁ * G z₁) * (z₂ * G z₂)) ^ 2 * (G (w₀ + I * t) * G (w₀ - I * t)) ^ 2 *
          (G (ω₁ + ω₂ - z₃) / z₃) * (G (ω₁ + ω₂ + z₃) / (-z₃)) *
          (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) / (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) =
        (z₁ * z₂) ^ 2 / (z₃ * (-z₃)) * (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) *
          (A / (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))) := by
    dsimp only [A]; field_simp [hz3_ne, neg_ne_zero.mpr hz3_ne]
  rw [hrhs, hz12, hz34]; congr 1; push_cast; field_simp [hεc, huc, h1u]

private theorem inner_integral_change_of_vars (ω₁ ω₂ w₀ : ℂ) {δ ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) * ∫ t in Set.Icc (-δ) δ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t =
      ∫ u : ℝ, (Set.Icc (-δ / ε) (δ / ε)).indicator
        (fun u : ℝ ↦ (ε : ℂ) ^ 2 * hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * u)) u := by
  have hind : ∀ u : ℝ,
      (Set.Icc (-δ) δ).indicator (hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε) (ε * u) =
        (Set.Icc (-δ / ε) (δ / ε)).indicator
          (fun v : ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * v)) u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (-δ / ε) (δ / ε)
    · have hεu : ε * u ∈ Set.Icc (-δ) δ :=
        ⟨by have := (div_le_iff₀ hε).mp hu.1; linarith,
         by have := (le_div_iff₀ hε).mp hu.2; linarith⟩
      rw [Set.indicator_of_mem hεu, Set.indicator_of_mem hu]
    · have hεu : ε * u ∉ Set.Icc (-δ) δ := fun hmem ↦ hu
        ⟨(div_le_iff₀ hε).mpr (by linarith [hmem.1]), (le_div_iff₀ hε).mpr (by linarith [hmem.2])⟩
      rw [Set.indicator_of_notMem hεu, Set.indicator_of_notMem hu]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (g := (Set.Icc (-δ) δ).indicator (hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε)) ε
  rw [abs_of_pos (inv_pos.mpr hε)] at hcomp
  have hsub : ∫ t in Set.Icc (-δ) δ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t =
      (ε : ℂ) * ∫ u : ℝ, (Set.Icc (-δ / ε) (δ / ε)).indicator
        (fun v : ℝ ↦ hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * v)) u := by
    rw [← integral_indicator measurableSet_Icc]
    have hsmul : ε • ∫ u : ℝ, (Set.Icc (-δ) δ).indicator
        (hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε) (ε * u) =
        ∫ t : ℝ, (Set.Icc (-δ) δ).indicator (hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε) t := by
      rw [hcomp, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    rw [← hsmul, Complex.real_smul]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall hind)
  rw [hsub, ← mul_assoc, ← sq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Icc (-δ / ε) (δ / ε) <;> simp [hu]

private theorem exists_local_residue_bounds
    {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) :
    ∃ (r C₁ C₂ : ℝ), 0 < r ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z * hyperbolicGammaMer z ω₁ ω₂‖ ≤ C₁) ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
        ‖hyperbolicGammaMer (ω₁ + ω₂ - z) ω₁ ω₂ / z‖ ≤ C₂) := by
  set ρ₀ : ℂ := (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π)
  rcases Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_mul_hyperbolicGammaMer_zero hω_im hω₁_re hω₂_re) 1 one_pos with ⟨r₁, hr₁, hb₁⟩
  rcases Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_hyperbolicGammaMer_reflection_div_zero hω_im hω₁_re hω₂_re) 1 one_pos with
      ⟨r₂, hr₂, hb₂⟩
  refine ⟨min r₁ r₂, ‖ρ₀‖ + 1, ‖2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖ + 1,
    lt_min hr₁ hr₂, by positivity, by positivity, ?_, ?_⟩
  · intro z hz0 hzr
    have hd := hb₁ hz0 (by simpa [dist_zero_right] using hzr.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le (z * hyperbolicGammaMer z ω₁ ω₂) ρ₀]
  · intro z hz0 hzr
    have hd := hb₂ hz0 (by simpa [dist_zero_right] using hzr.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (hyperbolicGammaMer (ω₁ + ω₂ - z) ω₁ ω₂ / z)
      (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ))]

private theorem tendsto_inner_pointwise
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (Set.Icc (-δ / ε) (δ / ε)).indicator
        (fun v : ℝ ↦ (ε : ℂ) ^ 2 * hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * v)) u)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (8 * π ^ 2) * hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4) *
        (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ))) := by
  set G : ℂ → ℂ := fun z ↦ hyperbolicGammaMer z ω₁ ω₂
  have hcpow_ne := cpow_half_ne_zero hω_im
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc1_ne : (1 + I * (u : ℂ)) ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this
  have hc2_ne : (1 - I * (u : ℂ)) ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this
  have hc3_ne : (2 * (I * (u : ℂ))) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hu))
  have hres := tendsto_mul_hyperbolicGammaMer_zero hω_im hω₁_re hω₂_re
  have hrefl := tendsto_hyperbolicGammaMer_reflection_div_zero hω_im hω₁_re hω₂_re
  have ht1 : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) + I * ((ε * u : ℝ) : ℂ)) *
      G ((ε : ℂ) + I * ((ε * u : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π))) :=
    (hres.comp (tendsto_ofReal_mul_ne_zero hc1_ne)).congr fun ε ↦ by
      simp only [Function.comp_apply, Complex.ofReal_mul]
      rw [show (ε : ℂ) * (1 + I * (u : ℂ)) = (ε : ℂ) + I * ((ε : ℂ) * (u : ℂ)) by ring]
  have ht2 : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) - I * ((ε * u : ℝ) : ℂ)) *
      G ((ε : ℂ) - I * ((ε * u : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π))) :=
    (hres.comp (tendsto_ofReal_mul_ne_zero hc2_ne)).congr fun ε ↦ by
      simp only [Function.comp_apply, Complex.ofReal_mul]
      rw [show (ε : ℂ) * (1 - I * (u : ℂ)) = (ε : ℂ) - I * ((ε : ℂ) * (u : ℂ)) by ring]
  have hw₀_cont : ContinuousAt G w₀ :=
    (differentiableAt_hyperbolicGammaMer hω_im
      (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re hw₀_re)).continuousAt
  have ht3 : Tendsto (fun ε : ℝ ↦ G (w₀ + I * ((ε * u : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (G w₀)) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ w₀ + I * ((ε * u : ℝ) : ℂ)) 0 := by fun_prop
    exact hw₀_cont.tendsto.comp (by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
  have ht4 : Tendsto (fun ε : ℝ ↦ G (w₀ - I * ((ε * u : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (G w₀)) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ w₀ - I * ((ε * u : ℝ) : ℂ)) 0 := by fun_prop
    exact hw₀_cont.tendsto.comp (by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
  have ht5 : Tendsto (fun ε : ℝ ↦
      G (ω₁ + ω₂ - 2 * (I * ((ε * u : ℝ) : ℂ))) / (2 * (I * ((ε * u : ℝ) : ℂ))))
      (𝓝[>] 0) (𝓝 (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ))) :=
    (hrefl.comp (tendsto_ofReal_mul_ne_zero hc3_ne)).congr fun ε ↦ by
      simp only [Function.comp_apply, Complex.ofReal_mul]
      rw [show (ε : ℂ) * (2 * (I * (u : ℂ))) = 2 * (I * ((ε : ℂ) * (u : ℂ))) by ring]
  have ht6 : Tendsto (fun ε : ℝ ↦
      G (ω₁ + ω₂ + 2 * (I * ((ε * u : ℝ) : ℂ))) / (-(2 * (I * ((ε * u : ℝ) : ℂ)))))
      (𝓝[>] 0) (𝓝 (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ))) :=
    (hrefl.comp (tendsto_ofReal_mul_ne_zero (neg_ne_zero.mpr hc3_ne))).congr fun ε ↦ by
      simp only [Function.comp_apply, Complex.ofReal_mul]
      rw [show ω₁ + ω₂ - (ε : ℂ) * -(2 * (I * (u : ℂ))) =
          ω₁ + ω₂ + 2 * (I * ((ε : ℂ) * (u : ℂ))) by ring,
        show (ε : ℂ) * -(2 * (I * (u : ℂ))) = -(2 * (I * ((ε : ℂ) * (u : ℂ)))) by ring]
  have hprod := ((((((ht1.mul ht2).pow 2).mul ((ht3.mul ht4).pow 2)).mul ht5).mul ht6).mul
    (tendsto_const_nhds (x := (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)))).div_const
      (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))
  have hlim_eq :
      ((((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π) * ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π))) ^ 2 *
          (G w₀ * G w₀) ^ 2) * (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ)) *
          (2 * π / (ω₁ * ω₂) ^ (1 / 2 : ℂ)) * (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) =
      ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (8 * π ^ 2) * G w₀ ^ 4) *
        (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) := by
    field_simp [hcpow_ne, hpi_ne]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ (by positivity : 0 < |u| + 1)))] with
    ε (hε0 : 0 < ε) (hε_lt : ε < δ / (|u| + 1))
  have hpair := abs_le.mp ((le_div_iff₀ hε0).mpr
    (by have := (lt_div_iff₀ (by positivity : 0 < |u| + 1)).mp hε_lt; nlinarith) : |u| ≤ δ / ε)
  have hu_mem : u ∈ Set.Icc (-δ / ε) (δ / ε) := ⟨by rw [neg_div]; exact hpair.1, hpair.2⟩
  rw [Set.indicator_of_mem hu_mem, rescaled_pinchIntegrand_eq ω₁ ω₂ w₀ hε0.ne' hu]

private theorem tendsto_inner_pinch
    {ω₁ ω₂ w₀ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re) {δ r C₁ C₂ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ < r)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z * hyperbolicGammaMer z ω₁ ω₂‖ ≤ C₁)
    (hb₂ : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      ‖hyperbolicGammaMer (ω₁ + ω₂ - z) ω₁ ω₂ / z‖ ≤ C₂) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
        ∫ t in Set.Icc (-δ) δ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π) * hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4)) := by
  set G : ℂ → ℂ := fun z ↦ hyperbolicGammaMer z ω₁ ω₂
  have hw₀_cont_pos : Continuous (fun t : ℝ ↦ G (w₀ + I * (t : ℂ))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := G) (f := fun s : ℝ ↦ w₀ + I * (s : ℂ))
        (differentiableAt_hyperbolicGammaMer hω_im
          (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp [hw₀_re]))).continuousAt
        (by fun_prop)
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
    hw₀_cont_pos.continuousOn
  set C₃ : ℝ := max M₃ 0
  have hC₃ : 0 ≤ C₃ := le_max_right M₃ 0
  have hC₃_pos : ∀ t ∈ Set.Icc (-δ) δ, ‖G (w₀ + I * (t : ℂ))‖ ≤ C₃ :=
    fun t ht ↦ (hM₃ t ht).trans (le_max_left M₃ 0)
  have hC₃_neg : ∀ t ∈ Set.Icc (-δ) δ, ‖G (w₀ - I * (t : ℂ))‖ ≤ C₃ := fun t ht ↦ by
    rw [show w₀ - I * (t : ℂ) = w₀ + I * ((-t : ℝ) : ℂ) by push_cast; ring]
    exact hC₃_pos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set C_dom : ℝ := C₁ ^ 4 * C₃ ^ 4 * C₂ ^ 2 * 4 / ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖
  set F : ℝ → ℝ → ℂ := fun ε u ↦ (Set.Icc (-δ / ε) (δ / ε)).indicator
    (fun v : ℝ ↦ (ε : ℂ) ^ 2 * hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε (ε * v)) u
  set L₀ : ℂ := (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (8 * π ^ 2) * G w₀ ^ 4
  set f_lim : ℝ → ℂ := fun u ↦ L₀ * (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)
  have hF_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (continuous_const.mul ((continuous_pinchIntegrand_of_pos hω_im hω₁_re hω₂_re hw₀_re
      hε).comp (continuous_const.mul continuous_id))).aestronglyMeasurable.indicator
      measurableSet_Icc
  have h_bound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ᵐ u : ℝ, ‖F ε u‖ ≤ C_dom * (u ^ 2 / (1 + u ^ 2) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with
      ε (hε0 : 0 < ε) (hε_lt : ε < δ / 2)
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by rw [ae_iff]; simp] with u hu
    by_cases hmem : u ∈ Set.Icc (-δ / ε) (δ / ε)
    · dsimp only [F]
      rw [Set.indicator_of_mem hmem, rescaled_pinchIntegrand_eq ω₁ ω₂ w₀ hε0.ne' hu]
      set t : ℝ := ε * u
      have ht_mem : t ∈ Set.Icc (-δ) δ :=
        ⟨by have := (div_le_iff₀ hε0).mp hmem.1; dsimp only [t]; linarith,
         by have := (le_div_iff₀ hε0).mp hmem.2; dsimp only [t]; linarith⟩
      have ht_abs : |t| ≤ δ := abs_le.mpr ht_mem
      have hz1_ne : ((ε : ℂ) + I * (t : ℂ)) ≠ 0 := fun h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith
      have hz2_ne : ((ε : ℂ) - I * (t : ℂ)) ≠ 0 := fun h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith
      have hz3_ne : (2 * (I * (t : ℂ))) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero hε0.ne' hu)))
      have hz3_norm : ‖2 * (I * (t : ℂ))‖ < r := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]; linarith
      have h1 := hb₁ _ hz1_ne ((norm_add_le _ _).trans_lt (by simp [abs_of_pos hε0]; linarith))
      have h2 := hb₁ _ hz2_ne ((norm_sub_le _ _).trans_lt (by simp [abs_of_pos hε0]; linarith))
      have h3 := hC₃_pos t ht_mem; have h4 := hC₃_neg t ht_mem
      have h5 := hb₂ _ hz3_ne hz3_norm
      have h6 : ‖G (ω₁ + ω₂ + 2 * (I * (t : ℂ))) / (-(2 * (I * (t : ℂ))))‖ ≤ C₂ := by
        rw [← show ω₁ + ω₂ - -(2 * (I * (t : ℂ))) = ω₁ + ω₂ + 2 * (I * (t : ℂ)) by ring]
        exact hb₂ _ (neg_ne_zero.mpr hz3_ne) (by rwa [norm_neg])
      have hden_pos : 0 < ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖ :=
        norm_pos_iff.mpr (mul_ne_zero two_ne_zero (cpow_half_ne_zero hω_im))
      have h12 : ‖(((ε : ℂ) + I * (t : ℂ)) * G ((ε : ℂ) + I * (t : ℂ))) *
          (((ε : ℂ) - I * (t : ℂ)) * G ((ε : ℂ) - I * (t : ℂ)))‖ ≤ C₁ * C₁ := by
        rw [norm_mul]; gcongr
      have h34 : ‖G (w₀ + I * (t : ℂ)) * G (w₀ - I * (t : ℂ))‖ ≤ C₃ * C₃ := by
        rw [norm_mul]; gcongr
      rw [norm_div]
      have hnum :
          ‖((((ε : ℂ) + I * (t : ℂ)) * G ((ε : ℂ) + I * (t : ℂ))) *
              (((ε : ℂ) - I * (t : ℂ)) * G ((ε : ℂ) - I * (t : ℂ)))) ^ 2 *
            (G (w₀ + I * (t : ℂ)) * G (w₀ - I * (t : ℂ))) ^ 2 *
            (G (ω₁ + ω₂ - 2 * (I * (t : ℂ))) / (2 * (I * (t : ℂ)))) *
            (G (ω₁ + ω₂ + 2 * (I * (t : ℂ))) / (-(2 * (I * (t : ℂ))))) *
            (((4 * u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)‖ ≤
          (C₁ * C₁) ^ 2 * (C₃ * C₃) ^ 2 * C₂ * C₂ * ((4 * u ^ 2) / (1 + u ^ 2) ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (4 * u ^ 2) / (1 + u ^ 2) ^ 2)]
        gcongr
      calc _ ≤ ((C₁ * C₁) ^ 2 * (C₃ * C₃) ^ 2 * C₂ * C₂ * ((4 * u ^ 2) / (1 + u ^ 2) ^ 2)) /
            ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖ := div_le_div_of_nonneg_right hnum hden_pos.le
        _ = C_dom * (u ^ 2 / (1 + u ^ 2) ^ 2) := by dsimp only [C_dom]; ring
    · dsimp only [F]; rw [Set.indicator_of_notMem hmem, norm_zero]
      have hCdom : 0 ≤ C_dom := by dsimp only [C_dom]; positivity
      positivity
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ ↦ C_dom * (u ^ 2 / (1 + u ^ 2) ^ 2)) hF_meas h_bound
    (integrable_sq_div_one_add_sq_sq.const_mul C_dom)
    (by filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by rw [ae_iff]; simp] with u hu
        exact tendsto_inner_pointwise hω_im hω₁_re hω₂_re hw₀_re hδ hu)
  have hint_lim : ∫ u : ℝ, f_lim u = (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π) * G w₀ ^ 4 := by
    dsimp only [f_lim, L₀]
    have hreal : (∫ a : ℝ, (((4 * a ^ 2) / (1 + a ^ 2) ^ 2 : ℝ) : ℂ)) =
        ((∫ a : ℝ, (4 * a ^ 2) / (1 + a ^ 2) ^ 2 : ℝ) : ℂ) := by
      have hint4 : Integrable (fun a : ℝ ↦ (4 * a ^ 2) / (1 + a ^ 2) ^ 2) := by
        simpa [mul_div_assoc] using integrable_sq_div_one_add_sq_sq.const_mul 4
      simpa using Complex.ofRealCLM.integral_comp_comm hint4
    rw [integral_const_mul, hreal, integral_four_sq_div_one_add_sq_sq]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_ne]; ring
  rw [hint_lim] at hdct
  exact hdct.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (inner_integral_change_of_vars ω₁ ω₂ w₀ hε).symm)

end InnerPinch

/-! ### Main pinching limit theorems and constant-equals-one corollary -/

section MainLimits

/-- **Pinching limit of the hyperbolic beta integral** as $\varepsilon \to 0^+$:
for $\mathrm{Im}(\omega_1 / \omega_2) > 0$, $\mathrm{Re}(\omega_1) > 0$, $\mathrm{Re}(\omega_2) >
0$,
$\mathrm{Re}(w_0) > 0$, and $\mathrm{Re}((2 w_0 - (\omega_1 + \omega_2)) / (\omega_1 \omega_2)) <
0$,
$$\lim_{\varepsilon \to 0^+} \varepsilon \int_{\mathbb{R}}
  \mathcal{I}_{\mathrm{pinch}}(\omega_1, \omega_2, w_0; \varepsilon, t)\,dt
  = \frac{(\omega_1 \omega_2)^{1/2}}{4 \pi} \widetilde{G}(w_0 \mid \omega_1, \omega_2)^4.$$ -/
theorem tendsto_mul_hyperbolicBeta_pinch
    {ω₁ ω₂ w₀ : ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re)
    (hw₀_bal : ((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    Filter.Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
      ∫ t : ℝ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * Real.pi) *
        hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4)) := by
  rcases exists_uniform_tail_bound hω_im hω₁_re hω₂_re hw₀_bal with
    ⟨δ_bal, lam, T₀, C_tail, hδ_bal, hlam, _, _, htail⟩
  rcases exists_local_residue_bounds hω_im hω₁_re hω₂_re with
    ⟨r, C₁, C₂, hr, hC₁, hC₂, hb₁, hb₂⟩
  set δ : ℝ := min (r / 4) δ_bal
  have hδ : 0 < δ := lt_min (by positivity) hδ_bal
  have h3δ : 3 * δ < r := by linarith [min_le_left (r / 4) δ_bal]
  have hsum := (tendsto_inner_pinch hω_im hω₁_re hω₂_re hw₀_re hδ h3δ hC₁ hC₂ hb₁ hb₂).add
    (tendsto_outer_pinch_zero hω_im hω₁_re hω₂_re hw₀_re hδ hδ_bal hlam htail)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ_bal)] with ε (hε0 : 0 < ε) (hε_lt : ε < δ_bal)
  have hint := integrable_pinchIntegrand_of_small hω_im hω₁_re hω₂_re hw₀_re hε0 hlam
    (htail ε hε0.le hε_lt.le)
  rw [← mul_add, MeasureTheory.integral_add_compl measurableSet_Icc hint]

/-- **Pinching limit of the closed-form hyperbolic beta product** as $\varepsilon \to 0^+$:
under the same hypotheses as `tendsto_mul_hyperbolicBeta_pinch`, the product side multiplied by
$\varepsilon$ converges to the same limit
$\frac{(\omega_1 \omega_2)^{1/2}}{4 \pi} \widetilde{G}(w_0 \mid \omega_1, \omega_2)^4$. -/
theorem tendsto_mul_hyperbolicBetaRHS_pinch
    {ω₁ ω₂ w₀ : ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re)
    (hw₀_bal : ((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    Filter.Tendsto (fun ε : ℝ ↦ (ε : ℂ) *
      (hyperbolicGammaMer (2 * (ε : ℂ)) ω₁ ω₂ *
        hyperbolicGammaMer ((ε : ℂ) + w₀) ω₁ ω₂ ^ 4 *
        hyperbolicGammaMer (2 * w₀) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀)) ω₁ ω₂))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * Real.pi) *
        hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4)) := by
  have h2ε : Tendsto (fun ε : ℝ ↦ 2 * (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) :=
    (tendsto_ofReal_mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)).congr fun ε ↦ mul_comm _ _
  have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * hyperbolicGammaMer (2 * (ε : ℂ)) ω₁ ω₂)
      (𝓝[>] 0) (𝓝 ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π))) := by
    have hres := ((tendsto_mul_hyperbolicGammaMer_zero hω_im hω₁_re hω₂_re).comp h2ε).const_mul
      (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (2 * π)) =
      (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π) by ring] at hres
    exact hres.congr fun ε ↦ by simp only [Function.comp_apply]; ring
  have h2 : Tendsto (fun ε : ℝ ↦ hyperbolicGammaMer ((ε : ℂ) + w₀) ω₁ ω₂ ^ 4)
      (𝓝[>] 0) (𝓝 (hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4)) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) + w₀) 0 := by fun_prop
    exact ((differentiableAt_hyperbolicGammaMer hω_im
      (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re hw₀_re)).continuousAt.tendsto.comp
      (by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)).pow 4
  have hrefl_re : 0 < ((ω₁ + ω₂ - 2 * w₀) / (ω₁ * ω₂)).re := by
    rw [show (ω₁ + ω₂ - 2 * w₀) / (ω₁ * ω₂) = -((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)) by ring,
      Complex.neg_re]; linarith
  have hrefl_notpole := not_mem_hyperbolicGammaPoles_of_re_div_mul_pos hω₁_re hω₂_re hrefl_re
  have hrefl_prod : hyperbolicGammaMer (2 * w₀) ω₁ ω₂ *
      hyperbolicGammaMer (ω₁ + ω₂ - 2 * w₀) ω₁ ω₂ = 1 := by
    rw [mul_comm]
    exact hyperbolicGammaMer_reflection hω_im
      (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re (by simp; linarith))
      (sub_not_mem_hyperbolicGammaPoles_iff.mp hrefl_notpole)
  have h3 : Tendsto (fun ε : ℝ ↦ hyperbolicGammaMer (2 * w₀) ω₁ ω₂ *
      hyperbolicGammaMer (ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀)) ω₁ ω₂) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀)) 0 := by fun_prop
    have harg : Tendsto (fun ε : ℝ ↦ ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀))
        (𝓝[>] 0) (𝓝 (ω₁ + ω₂ - 2 * w₀)) := by
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    simpa [hrefl_prod] using ((differentiableAt_hyperbolicGammaMer hω_im
      hrefl_notpole).continuousAt.tendsto.comp harg).const_mul (hyperbolicGammaMer (2 * w₀) ω₁ ω₂)
  have hprod := (h1.mul h2).mul h3
  rw [mul_one] at hprod
  exact hprod.congr fun ε ↦ by ring

/-- If a constant `C` relates the specialized pinching integral and closed-form product
eventually as $\varepsilon \to 0^+$ for some admissible `w₀` with
`hyperbolicGammaMer w₀ ω₁ ω₂ ≠ 0`, then `C = 1`. -/
theorem const_eq_one_of_hyperbolicBeta_pinch_eventually
    {ω₁ ω₂ w₀ C : ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hw₀_re : 0 < w₀.re)
    (hw₀_bal : ((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0)
    (hw₀_ne : hyperbolicGammaMer w₀ ω₁ ω₂ ≠ 0)
    (hprop : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ t : ℝ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t) =
        C * (hyperbolicGammaMer (2 * (ε : ℂ)) ω₁ ω₂ *
          hyperbolicGammaMer ((ε : ℂ) + w₀) ω₁ ω₂ ^ 4 *
          hyperbolicGammaMer (2 * w₀) ω₁ ω₂ *
          hyperbolicGammaMer (ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀)) ω₁ ω₂)) :
    C = 1 := by
  have hlhs := tendsto_mul_hyperbolicBeta_pinch hω_im hω₁_re hω₂_re hw₀_re hw₀_bal
  have hrhs' : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * ∫ t : ℝ, hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C * ((ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π) * hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4))) :=
    ((tendsto_mul_hyperbolicBetaRHS_pinch hω_im hω₁_re hω₂_re hw₀_re hw₀_bal).const_mul C).congr'
      (by filter_upwards [hprop] with ε hε; rw [hε]; ring)
  have heq := tendsto_nhds_unique hlhs hrhs'
  have hL_ne : (ω₁ * ω₂) ^ (1 / 2 : ℂ) / (4 * π) * hyperbolicGammaMer w₀ ω₁ ω₂ ^ 4 ≠ 0 :=
    mul_ne_zero (div_ne_zero (cpow_half_ne_zero hω_im)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (pow_ne_zero 4 hw₀_ne)
  exact mul_right_cancel₀ hL_ne (by rw [one_mul]; exact heq.symm)

/-- **Normalization constant equals one**: if a constant `C : ℂ` satisfies proportionality between
the meromorphic hyperbolic Askey--Wilson integral and closed-form product on all admissible
parameters `a : Fin 4 → ℂ`, then `C = 1`. -/
theorem const_eq_one_of_hyperbolicBeta_proportional
    {ω₁ ω₂ C : ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (hprop : ∀ a : Fin 4 → ℂ, (∀ j : Fin 4, 0 < (a j).re) →
      ((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 →
      (∫ t : ℝ,
        ((∏ j : Fin 4,
            hyperbolicGammaMer (a j + Complex.I * (t : ℂ)) ω₁ ω₂ *
              hyperbolicGammaMer (a j - Complex.I * (t : ℂ)) ω₁ ω₂) *
          hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
          hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))) =
        C * ((∏ j : Fin 4, ∏ k ∈ Finset.Ioi j,
            hyperbolicGammaMer (a j + a k) ω₁ ω₂) *
          hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, a j) ω₁ ω₂)) :
    C = 1 := by
  have hne := ne_zero_of_div_im_pos hω_im
  set w₀ : ℂ := ((1 / 8 : ℝ) : ℂ) * (ω₁ + ω₂)
  have hw₀_re_eq : w₀.re = (1 / 8 : ℝ) * (ω₁.re + ω₂.re) := by
    dsimp only [w₀]; rw [Complex.re_ofReal_mul, Complex.add_re]
  have hw₀_re : 0 < w₀.re := by rw [hw₀_re_eq]; linarith
  have hw₀_bal : ((2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 := by
    rw [show (2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂) = ((-(3 / 4) : ℝ) : ℂ) * (ω₂⁻¹ + ω₁⁻¹) by
      dsimp only [w₀]; push_cast; field_simp [hne.1, hne.2]; ring,
      Complex.re_ofReal_mul, Complex.add_re]
    nlinarith [inv_re_pos hω₁_re, inv_re_pos hω₂_re]
  have hw₀_ne : hyperbolicGammaMer w₀ ω₁ ω₂ ≠ 0 :=
    hyperbolicGammaMer_ne_zero hω_im
      (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re hw₀_re)
      (not_mem_hyperbolicGammaZeros_of_re_lt hω₁_re hω₂_re (by rw [hw₀_re_eq]; linarith))
  have hbal_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 :=
    nhdsWithin_le_nhds ((Complex.continuous_re.comp (by fun_prop :
      Continuous (fun ε : ℝ ↦ (2 * (ε : ℂ) + 2 * w₀ - (ω₁ + ω₂)) / (ω₁ * ω₂)))).continuousAt
      |>.eventually (Iio_mem_nhds (by simpa using hw₀_bal)))
  refine const_eq_one_of_hyperbolicBeta_pinch_eventually hω_im hω₁_re hω₂_re
    hw₀_re hw₀_bal hw₀_ne ?_
  filter_upwards [self_mem_nhdsWithin, hbal_ev] with ε (hε0 : 0 < ε) hε_bal
  let a : Fin 4 → ℂ := ![(ε : ℂ), (ε : ℂ), w₀, w₀]
  have ha_re : ∀ j : Fin 4, 0 < (a j).re := fun j ↦ by fin_cases j <;> simp [a, hε0, hw₀_re]
  have ha_sum : ∑ j : Fin 4, a j = 2 * (ε : ℂ) + 2 * w₀ := by
    simp only [Fin.sum_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hspec := hprop a ha_re (by rw [ha_sum]; exact hε_bal)
  have hint_eq : ∀ t : ℝ,
      ((∏ j : Fin 4,
          hyperbolicGammaMer (a j + I * (t : ℂ)) ω₁ ω₂ *
            hyperbolicGammaMer (a j - I * (t : ℂ)) ω₁ ω₂) *
        hyperbolicGammaMer (ω₁ + ω₂ - 2 * (I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * (I * (t : ℂ))) ω₁ ω₂) /
      (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) =
      hyperbolicBetaPinchIntegrand ω₁ ω₂ w₀ ε t := fun t ↦ by
    rw [hyperbolicBetaPinchIntegrand_apply]
    simp only [Fin.prod_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hrhs_eq :
      (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGammaMer (a j + a k) ω₁ ω₂) *
        hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, a j) ω₁ ω₂ =
      hyperbolicGammaMer (2 * (ε : ℂ)) ω₁ ω₂ * hyperbolicGammaMer ((ε : ℂ) + w₀) ω₁ ω₂ ^ 4 *
        hyperbolicGammaMer (2 * w₀) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ - (2 * (ε : ℂ) + 2 * w₀)) ω₁ ω₂ := by
    rw [ha_sum, Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide, show Finset.Ioi (2 : Fin 4) = {3} by decide,
      show Finset.Ioi (3 : Fin 4) = ∅ by decide]
    simp only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (ε : ℂ) + (ε : ℂ) = 2 * (ε : ℂ) by ring, show w₀ + w₀ = 2 * w₀ by ring]
    ring
  rw [← hrhs_eq, ← hspec]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hint_eq t).symm)

end MainLimits

end EllipticGamma
