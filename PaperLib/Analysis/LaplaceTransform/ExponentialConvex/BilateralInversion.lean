module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStrip

import PaperLib.Analysis.StokesOseenExterior.HatBoxCoords
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Complex Inversion Formula for Bilateral Laplace–Stieltjes Transforms

Complex inversion theorem for bilateral Riemann–Stieltjes Laplace transforms (Widder,
*The Laplace Transform*, Ch. VI, Thm. 5b): for $\mu : \mathbb{R} \to \mathbb{C}$ of locally
bounded variation with $\mu(t) = \frac{1}{2}(\mu(t+) + \mu(t-))$ and transform $F$ on
$\{a < \mathrm{Re}\,s < b\}$, $(2\pi)^{-1} \int_{-R}^{R} (F(c + i y)/(c + i y))
e^{(c + i y)t}\,dy$ converges to $\mu(t) - \mu(-\infty)$ ($c > 0$) and $\mu(t) - \mu(+\infty)$
($c < 0$), in real-variable and contour forms, with concrete witnesses.

## Main declarations

- `BilateralLaplace.tendsto_inversion_of_pos`, `BilateralLaplace.tendsto_inversion_of_neg`,
  `BilateralLaplace.tendsto_inversion_of_pos_of_isMidpointNormalized`,
  `BilateralLaplace.tendsto_inversion_of_neg_of_isMidpointNormalized`,
  `BilateralLaplace.tendsto_inversion_contour_of_pos`,
  `BilateralLaplace.tendsto_inversion_contour_of_neg`,
  `BilateralLaplace.tendsto_inversion_unitStep`,
  `BilateralLaplace.tendsto_inversion_twoSidedExp_of_pos`,
  `BilateralLaplace.tendsto_inversion_twoSidedExp_of_neg`.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set
open scoped Topology Complex Interval NNReal ENNReal FourierTransform RealInnerProductSpace
namespace BilateralLaplace

/-! ### Exponential Tail Bounds and $L^1$ Representation of $F(c + i y) / (c + i y)$ -/

private lemma cexp_strip_decay_of_pos {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hF : HasBilateralLaplaceOnStrip μ a b F)
    {c : ℝ} (hc : 0 < c) (hca : a < (c : EReal)) (hcb : (c : EReal) < b) :
    ∃ M d : ℝ, 0 ≤ M ∧ 0 < d ∧ ∀ u : ℝ,
      ‖Complex.exp (-(c : ℂ) * u) * (μ u - limUnder atBot μ)‖ ≤ M * Real.exp (-d * |u|) := by
  obtain ⟨c₀, hc₀, hc₀a, hc₀c⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ a < (c₀ : EReal) ∧ c₀ < c := by
    induction a with
    | bot => exact ⟨c / 2, half_pos hc, EReal.bot_lt_coe _, half_lt_self hc⟩
    | coe a₀ => rw [EReal.coe_lt_coe_iff] at hca; exact ⟨(max a₀ 0 + c) / 2, by positivity,
        EReal.coe_lt_coe_iff.2 (by linarith [le_max_left a₀ 0, max_lt hca hc]),
        by linarith [max_lt hca hc]⟩
    | top => simp at hca
  obtain ⟨c₁, hcc₁, hc₁b⟩ : ∃ c₁ : ℝ, c < c₁ ∧ (c₁ : EReal) < b := by
    induction b with
    | top => exact ⟨c + 1, by linarith, EReal.coe_lt_top _⟩
    | coe b₀ => rw [EReal.coe_lt_coe_iff] at hcb
                exact ⟨(c + b₀) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | bot => simp at hcb
  obtain ⟨M₀, hM₀0, hM₀⟩ := (hF.apply (by simpa using hc₀a)
    (by simpa using (EReal.coe_lt_coe hc₀c).trans hcb)).bounded_cexp_sub_limUnder_of_pos hμ hc₀
  obtain ⟨M₁, _, hM₁⟩ := (hF.apply (by simpa using hca.trans (EReal.coe_lt_coe hcc₁))
    (by simpa using hc₁b)).bounded_cexp_sub_limUnder_of_pos hμ (hc.trans hcc₁)
  let d : ℝ := min (c - c₀) (c₁ - c)
  refine ⟨max M₀ M₁, d, le_max_of_le_left hM₀0, lt_min (sub_pos.2 hc₀c) (sub_pos.2 hcc₁), ?_⟩
  have hstep : ∀ c' M' u : ℝ,
      (∀ w : ℝ, ‖Complex.exp (-(c' : ℂ) * w) * (μ w - limUnder atBot μ)‖ ≤ M') →
      (c' - c) * u ≤ -d * |u| →
      ‖Complex.exp (-(c : ℂ) * u) * (μ u - limUnder atBot μ)‖ ≤ M' * Real.exp (-d * |u|) := by
    intro c' M' u hM' hle
    have heq : Complex.exp (-(c : ℂ) * u) * (μ u - limUnder atBot μ) = Complex.exp
        (((c' - c : ℝ) : ℂ) * u) * (Complex.exp (-(c' : ℂ) * u) * (μ u - limUnder atBot μ)) := by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.ofReal_re, mul_comm M']
    exact mul_le_mul (Real.exp_le_exp.2 hle) (hM' u) (norm_nonneg _) (Real.exp_pos _).le
  intro u; rcases le_total 0 u with hu | hu
  · exact (hstep c₀ M₀ u hM₀ (by rw [abs_of_nonneg hu]; nlinarith [min_le_left (c - c₀) (c₁ - c)])
      ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hstep c₁ M₁ u hM₁ (by rw [abs_of_nonpos hu]; nlinarith [min_le_right (c - c₀) (c₁ - c)])
      ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma integrable_cexp_sub_limUnder {μ : ℝ → ℂ} {M d c : ℝ} (hd : 0 < d)
    (hμ : LocallyBoundedVariationOn μ univ) (hbd : ∀ u : ℝ,
      ‖Complex.exp (-(c : ℂ) * u) * (μ u - limUnder atBot μ)‖ ≤ M * Real.exp (-d * |u|)) (y : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * u) * (μ u - limUnder atBot μ)) volume := by
  have hdecay : Integrable (fun u : ℝ ↦ Real.exp (-d * |u|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact integrableOn_union.2 ⟨(integrableOn_exp_mul_Iic hd 0).congr_fun
      (fun u hu ↦ by rw [abs_of_nonpos hu, mul_neg, neg_mul, neg_neg]) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hd) 0).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi⟩
  refine (hdecay.const_mul M).mono' ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * u)).aestronglyMeasurable.mul
      (hμ.aestronglyMeasurable.sub aestronglyMeasurable_const)) (Eventually.of_forall fun u ↦ ?_)
  simpa only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
    add_zero] using hbd u

private lemma integrable_shifted_cexp {μ : ℝ → ℂ} {M d c : ℝ} (hd : 0 < d)
    (hμ : LocallyBoundedVariationOn μ univ) (hbd : ∀ u : ℝ,
      ‖Complex.exp (-(c : ℂ) * u) * (μ u - limUnder atBot μ)‖ ≤ M * Real.exp (-d * |u|)) (t : ℝ) :
    Integrable (fun v : ℝ ↦ Complex.exp ((c : ℂ) * v) * (μ (t - v) - limUnder atBot μ)) volume := by
  have h0 := integrable_cexp_sub_limUnder hd hμ hbd 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  refine (((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
    (MeasurableEquiv.subLeft t).measurableEmbedding |>.2 h0).const_mul
    (Complex.exp ((c : ℂ) * t))).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_def]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma shifted_cexp_integrand_eq {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hF : HasBilateralLaplaceOnStrip μ a b F)
    {c : ℝ} (hc : 0 < c) (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t y : ℝ) :
    (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t) =
      ∫ v : ℝ, Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) *
        (Complex.exp ((c : ℂ) * v) * (μ (t - v) - limUnder atBot μ)) := by
  obtain ⟨M, d, _, hd, hbd⟩ := cexp_strip_decay_of_pos hμ hF hc hca hcb
  let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I; let l : ℂ := limUnder atBot μ
  have hs_ne : s ≠ 0 := fun h0 ↦ hc.ne' (by simpa [s] using congr_arg Complex.re h0)
  have hnorm : ∀ u : ℝ, ‖Complex.exp (-s * u) * (μ u - l)‖ ≤ M * Real.exp (-d * |u|) :=
    fun u ↦ by simpa [s, Complex.norm_exp] using hbd u
  have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-d * |u|)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hd))).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by simp [abs_of_nonneg hu]
  have htop_0 : Tendsto (fun u : ℝ ↦ Complex.exp (-s * u) * (μ u - l)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hnorm (by simpa using hexp_lim.const_mul M)
  have hbot_0 : Tendsto (fun u : ℝ ↦ Complex.exp (-s * u) * (μ u - l)) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hnorm <| by
      simpa only [Function.comp_def, abs_neg, mul_zero] using
        (hexp_lim.comp tendsto_neg_atBot_atTop).const_mul M
  have hrhs : Tendsto (fun p : ℝ × ℝ ↦ riemannStieltjesCExp μ s p.1 p.2) (atBot ×ˢ atTop)
      (𝓝 (s * ∫ u : ℝ, Complex.exp (-s * u) * (μ u - l))) := by
    have hcomb := ((htop_0.comp tendsto_snd).sub (hbot_0.comp tendsto_fst)).add
      ((tendsto_const_nhds (x := s)).mul (intervalIntegral_tendsto_integral
        (integrable_cexp_sub_limUnder hd hμ hbd y) tendsto_fst tendsto_snd))
    rw [sub_zero, zero_add] at hcomb; exact hcomb.congr fun p ↦ by
      dsimp only [Function.comp_def]
      rw [← riemannStieltjesCExp_sub_const l s (hμ.intervalIntegrable p.1 p.2),
        riemannStieltjesCExp_apply]
  have hFs : F s = s * ∫ u : ℝ, Complex.exp (-s * u) * (μ u - l) := tendsto_nhds_unique
    ((hasBilateralLaplace_iff _ _ _).1 (hF.apply (by simpa [s] using hca)
      (by simpa [s] using hcb))) hrhs
  have hcongr : (fun u : ℝ ↦ Complex.exp (-s * u) * (μ u - l) * Complex.exp (s * t)) =
      fun u : ℝ ↦ Complex.exp ((y : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((c : ℂ) * ((t - u : ℝ) : ℂ)) * (μ (t - (t - u)) - l)) := by
    ext u; rw [sub_sub_cancel, mul_right_comm _ (μ u - l), ← mul_assoc (Complex.exp _),
      ← Complex.exp_add, ← Complex.exp_add]; congr 2; simp only [s]; push_cast; ring
  rw [show (c : ℂ) + (y : ℂ) * Complex.I = s from rfl, hFs, mul_div_cancel_left₀ _ hs_ne,
    ← integral_mul_const, hcongr]
  exact integral_sub_left_eq_self (fun v : ℝ ↦ Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) *
    (Complex.exp ((c : ℂ) * v) * (μ (t - v) - l))) volume t

/-! ### Fubini Reduction to the Dirichlet Kernel and Tail Vanishing -/

private lemma cexp_ofReal_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I]; push_cast; simp

private lemma inversion_integral_eq_dirichlet {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hF : HasBilateralLaplaceOnStrip μ a b F)
    {c : ℝ} (hc : 0 < c) (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t R : ℝ) (hR : 0 < R) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, (F ((c : ℂ) + (y : ℂ) * Complex.I) /
        ((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t) =
      (Real.pi : ℂ)⁻¹ * ∫ v : ℝ, ((Real.sin (R * v) / v : ℝ) : ℂ) *
        (Complex.exp ((c : ℂ) * v) * (μ (t - v) - limUnder atBot μ)) := by
  let ψ : ℝ → ℂ := fun v ↦ Complex.exp ((c : ℂ) * v) * (μ (t - v) - limUnder atBot μ)
  obtain ⟨_, d, _, hd, hbd⟩ := cexp_strip_decay_of_pos hμ hF hc hca hcb
  have hψ_int := integrable_shifted_cexp hd hμ hbd t
  let ν : Measure ℝ := volume.restrict (Ioc (-R) R)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((p.1 : ℂ) * p.2 * Complex.I) * ψ p.2) (ν.prod volume) := by
    refine (hψ_int.norm.comp_snd ν).mono' ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((p.1 : ℂ) * p.2 * Complex.I)).aestronglyMeasurable.mul
        hψ_int.aestronglyMeasurable.comp_snd) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, show (p.1 : ℂ) * p.2 * Complex.I = ((p.1 * p.2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hLHS : ∫ y in (-R)..R, (F ((c : ℂ) + (y : ℂ) * Complex.I) /
        ((c : ℂ) + (y : ℂ) * Complex.I)) * Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t) =
      ∫ y, (∫ v : ℝ, Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) * ψ v) ∂ν := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦
      shifted_cexp_integrand_eq hμ hF hc hca hcb t y
  have hae : (fun v : ℝ ↦ ∫ y, Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) * ψ v ∂ν) =ᵐ[volume]
      fun v : ℝ ↦ 2 * (((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv
    have hv0 : v ≠ 0 := by simpa using hv
    let w : ℂ := (v : ℂ) * Complex.I
    have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hv0) Complex.I_ne_zero
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const w
        convert h1.cexp.div_const w using 1; rw [mul_div_cancel_right₀ _ hw])
      ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp ((y : ℂ) * w)).intervalIntegrable (-R) R)
    simp only [w, ← mul_assoc] at heval
    rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), heval,
      ← sub_div, show (R : ℂ) * v * Complex.I = ((R * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (-R : ℝ) * (v : ℂ) * Complex.I = ((-(R * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; field_simp [Complex.ofReal_ne_zero.2 hv0, Complex.I_ne_zero]; ring
  rw [hLHS, MeasureTheory.integral_integral_swap hint_prod, integral_congr_ae hae,
    integral_const_mul, ← mul_assoc]
  dsimp only [ψ]; congr 1; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]

private lemma tendsto_integral_tail_sin_div_mul {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) :
    Tendsto (fun R : ℝ ↦ ∫ v in {v : ℝ | 1 < |v|}, ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v)
      atTop (𝓝 0) := by
  let S : Set ℝ := {v : ℝ | 1 < |v|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  let η : ℝ → ℂ := S.indicator fun v : ℝ ↦ ((v : ℂ)⁻¹) * ψ v
  have hη_int : Integrable η volume := by
    refine hψ.norm.mono' (((Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable).mul
      hψ.aestronglyMeasurable).indicator hS) (Eventually.of_forall fun v ↦ ?_)
    dsimp only [η]; by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (show (1 : ℝ) < |v| from hv).le)
    · rw [Set.indicator_of_notMem hv, norm_zero]; exact norm_nonneg _
  have hfourier : ∀ R : ℝ, ∫ v in S, ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v =
      (2 * Complex.I)⁻¹ * (𝓕 η (-R / (2 * Real.pi)) - 𝓕 η (R / (2 * Real.pi))) := fun R ↦ by
    have hind : S.indicator (fun v : ℝ ↦ ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v) =
        fun v : ℝ ↦ (Real.sin (R * v) : ℂ) * η v := by
      ext v; by_cases hv : v ∈ S
      · simp only [Set.indicator_of_mem hv, η]; push_cast; rw [div_eq_mul_inv]; ring
      · simp only [Set.indicator_of_notMem hv, η, mul_zero]
    have heq_f : (fun v : ℝ ↦ (Real.sin (R * v) : ℂ) * η v) = fun v : ℝ ↦ (2 * Complex.I)⁻¹ *
        (Complex.exp (↑(-2 * Real.pi * ⟪v, -R / (2 * Real.pi)⟫) * Complex.I) • η v -
          Complex.exp (↑(-2 * Real.pi * ⟪v, R / (2 * Real.pi)⟫) * Complex.I) • η v) := by
      ext v; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [show -2 * Real.pi * (-R / (2 * Real.pi) * v) = R * v by field_simp [Real.pi_ne_zero],
        show -2 * Real.pi * (R / (2 * Real.pi) * v) = -(R * v) by field_simp [Real.pi_ne_zero],
        cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; field_simp [Complex.I_ne_zero]; ring
    have hconv : ∀ ξ : ℝ, Integrable (fun v : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫) * Complex.I) • η v) volume := fun ξ ↦ by
      simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using
        (Real.fourierIntegral_convergent_iff ξ).2 hη_int
    rw [← integral_indicator hS, hind, heq_f, integral_const_mul,
      integral_sub (hconv _) (hconv _), ← Real.fourier_eq', ← Real.fourier_eq']
  have hlim : Tendsto (fun R : ℝ ↦ (2 * Complex.I)⁻¹ *
      (𝓕 η (-R / (2 * Real.pi)) - 𝓕 η (R / (2 * Real.pi)))) atTop (𝓝 0) := by
    simpa using (((Real.zero_at_infty_fourier η).comp
      ((tendsto_neg_atTop_atBot.atBot_div_const Real.two_pi_pos).mono_right atBot_le_cocompact)).sub
      ((Real.zero_at_infty_fourier η).comp ((tendsto_id.atTop_div_const
        Real.two_pi_pos).mono_right atTop_le_cocompact))).const_mul (2 * Complex.I)⁻¹
  exact hlim.congr fun R ↦ (hfourier R).symm

/-! ### Local Dirichlet–Jordan Estimate on $(0, 1]$ via Stieltjes Measures -/

private lemma abs_sin_mul_div_le (R v : ℝ) : |Real.sin (R * v) / v| ≤ |R| := by
  by_cases hv : v = 0; · simp [hv]
  · rw [abs_div, div_le_iff₀ (abs_pos.2 hv)]
    simpa [abs_mul] using Real.abs_sin_sub_sin_le (R * v) 0

private lemma integrable_sin_div_mul {ν : Measure ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ ν) (R : ℝ) :
    Integrable (fun v : ℝ ↦ ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v) ν := by
  refine (hψ.norm.const_mul |R|).mono' ((Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      measurable_id)).aestronglyMeasurable.mul hψ.aestronglyMeasurable) (Eventually.of_forall ?_)
  intro v; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_sin_mul_div_le R v) (norm_nonneg _)

private lemma intervalIntegrable_sin_mul_div (R a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ Real.sin (R * v) / v) volume a b :=
  MeasureTheory.IntegrableOn.intervalIntegrable <| (integrableOn_const (C := |R|) (by simp)).mono'
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact abs_sin_mul_div_le R v)

private lemma integral_zero_to_y_sin_mul_div {R y : ℝ} (hR : 0 < R) :
    ∫ v in (0 : ℝ)..y, Real.sin (R * v) / v = ∫ u in (0 : ℝ)..(R * y), Real.sin u / u := by
  have heq : (fun v : ℝ ↦ Real.sin (R * v) / v) = fun v : ℝ ↦ R * (Real.sin (R * v) / (R * v)) := by
    ext v; by_cases hv : v = 0; · simp [hv]
    · field_simp [hR.ne', hv]
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u / u) hR.ne', mul_zero,
    smul_eq_mul, mul_inv_cancel_left₀ hR.ne']

private lemma integral_Icc_sin_mul_div_eq {R x : ℝ} (hR : 0 < R) :
    ∫ v in x..1, Real.sin (R * v) / v =
      (∫ u in (0 : ℝ)..R, Real.sin u / u) - (∫ u in (0 : ℝ)..(R * x), Real.sin u / u) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_mul_div R 0 x) (intervalIntegrable_sin_mul_div R x 1)
  rw [integral_zero_to_y_sin_mul_div hR, integral_zero_to_y_sin_mul_div hR, mul_one] at hsplit
  linarith

private lemma tendsto_integral_Ioc_zero_one_sin_div_mul_stieltjes (S : StieltjesFunction ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, (Real.sin (R * v) / v) * (S v - S 0))
      atTop (𝓝 0) := by
  let σ : Measure ℝ := S.measure.restrict (Ioc 0 1)
  let vol : Measure ℝ := volume.restrict (Ioc 0 1)
  have hσ_fin : IsFiniteMeasure σ := isFiniteMeasure_restrict.2 (by simp)
  have hvol_fin : IsFiniteMeasure vol := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hT : MeasurableSet T := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfub : ∀ R : ℝ, ∫ v in Ioc (0 : ℝ) 1, (Real.sin (R * v) / v) * (S v - S 0) =
      ∫ x in Ioc (0 : ℝ) 1, (∫ v in x..1, Real.sin (R * v) / v) ∂S.measure := fun R ↦ by
    let K : ℝ → ℝ → ℝ := fun x v ↦ if x ≤ v then Real.sin (R * v) / v else 0
    have hK_eq : Function.uncurry K = T.indicator fun p : ℝ × ℝ ↦ Real.sin (R * p.2) / p.2 := by
      ext ⟨x, v⟩; simp [K, T, Set.indicator]
    have hK_int : Integrable (Function.uncurry K) (σ.prod vol) := by
      refine (integrable_const (|R|)).mono' (by rw [hK_eq]; exact (((Real.continuous_sin.comp
          (continuous_const.mul continuous_snd)).measurable.div
          measurable_snd).aestronglyMeasurable).indicator hT) (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry_def, K]
      split_ifs; · rw [Real.norm_eq_abs]; exact abs_sin_mul_div_le R p.2
      · simp
    have hLHS : (∫ v, (∫ x, K x v ∂σ) ∂vol) =
        ∫ v in Ioc (0 : ℝ) 1, (Real.sin (R * v) / v) * (S v - S 0) :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        rw [show (fun x ↦ K x v) = (Iic v).indicator fun _ ↦ Real.sin (R * v) / v by
            ext x; simp [K, Set.indicator], setIntegral_indicator measurableSet_Iic,
          show Ioc (0 : ℝ) 1 ∩ Iic v = Ioc 0 v by ext x; simp; grind, setIntegral_const,
          smul_eq_mul, Measure.real, S.measure_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 (S.mono hv.1.le))]; ring
    have hRHS : (∫ x, (∫ v, K x v ∂vol) ∂σ) =
        ∫ x in Ioc (0 : ℝ) 1, (∫ v in x..1, Real.sin (R * v) / v) ∂S.measure :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [show (fun v ↦ K x v) = (Ici x).indicator fun v ↦ Real.sin (R * v) / v by
            ext v; simp [K, Set.indicator], setIntegral_indicator measurableSet_Ici,
          show Ioc (0 : ℝ) 1 ∩ Ici x = Icc x 1 by ext v; simp; grind,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
    rw [← hLHS, ← hRHS, MeasureTheory.integral_integral_swap hK_int]
  have hmeas : ∀ R : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ ∫ v in x..1, Real.sin (R * v) / v) σ :=
    fun R ↦ by
      have hsub : (fun x : ℝ ↦ ∫ v in x..1, Real.sin (R * v) / v) = fun x : ℝ ↦
          (∫ v in (0 : ℝ)..1, Real.sin (R * v) / v) -
            (∫ v in (0 : ℝ)..x, Real.sin (R * v) / v) := funext fun x ↦ by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sin_mul_div R 0 x) (intervalIntegrable_sin_mul_div R x 1)]
      rw [hsub]; exact (continuous_const.sub (intervalIntegral.continuous_primitive
        (intervalIntegrable_sin_mul_div R) 0)).aestronglyMeasurable
  have hbd : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂σ, ‖∫ v in x..1, Real.sin (R * v) / v‖ ≤ (8 : ℝ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ae_restrict_of_forall_mem measurableSet_Ioc
      fun x hx ↦ by
        rw [Real.norm_eq_abs, integral_Icc_sin_mul_div_eq hR]
        exact (abs_sub _ _).trans (by linarith [TauCeti.PDE.abs_integral_sin_div_le hR.le,
          TauCeti.PDE.abs_integral_sin_div_le (mul_nonneg hR.le hx.1.le)])
  have hlim : ∀ᵐ x ∂σ, Tendsto (fun R : ℝ ↦ ∫ v in x..1, Real.sin (R * v) / v) atTop (𝓝 0) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
      have hdiff := TauCeti.Contour.tendsto_integral_sin_div_atTop.sub
        (TauCeti.Contour.tendsto_integral_sin_div_atTop.comp (tendsto_id.atTop_mul_const hx.1))
      rw [sub_self] at hdiff; exact hdiff.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
        (integral_Icc_sin_mul_div_eq hR).symm)
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (8 : ℝ))
    (Eventually.of_forall hmeas) hbd (integrable_const (8 : ℝ)) hlim
  rw [integral_zero] at hdct; exact hdct.congr fun R ↦ (hfub R).symm

private noncomputable def extendIoc (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then sInf (f '' Ioc 0 1) else if x ≤ 1 then f x else f 1

private lemma monotone_extendIoc {f : ℝ → ℝ} (hf : MonotoneOn f (Ioc 0 1))
    (hf_bdd : BddBelow (f '' Ioc 0 1)) : Monotone (extendIoc f) := fun x y hxy ↦ by
  dsimp only [extendIoc]
  by_cases hx0 : x ≤ 0 <;> by_cases hy0 : y ≤ 0 <;> simp only [hx0, hy0, ↓reduceIte]
  · rfl
  · split_ifs with hy1
    · exact csInf_le hf_bdd ⟨y, ⟨lt_of_not_ge hy0, hy1⟩, rfl⟩
    · exact csInf_le hf_bdd ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  · exact absurd (hxy.trans hy0) hx0
  · by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1 <;> simp only [hx1, hy1, ↓reduceIte]
    exacts [hf ⟨lt_of_not_ge hx0, hx1⟩ ⟨lt_of_not_ge hy0, hy1⟩ hxy,
      hf ⟨lt_of_not_ge hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1, absurd (hxy.trans hy1) hx1, le_rfl]

private lemma tendsto_right_extendIoc {f : ℝ → ℝ} (hf : MonotoneOn f (Ioc 0 1))
    (hf_bdd : BddBelow (f '' Ioc 0 1)) :
    Tendsto (extendIoc f) (𝓝[>] 0) (𝓝 (sInf (f '' Ioc 0 1))) := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (sInf (f '' Ioc 0 1))) := tendsto_order.2
    ⟨fun _ ha ↦ Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦
      ha.trans_le (csInf_le hf_bdd ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩),
    fun _ hb ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hyb⟩ :=
        (csInf_lt_iff hf_bdd ⟨f 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩).1 hb
      exact Eventually.mono (Ioo_mem_nhdsGT hy.1) fun x hx ↦
        (hf ⟨hx.1, hx.2.le.trans hy.2⟩ hy hx.2.le).trans_lt hyb⟩
  exact ht.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ by
    simp [extendIoc, not_le.2 hx.1, hx.2.le])

private lemma tendsto_integral_Ioc_zero_one_sin_div_mul_real {h : ℝ → ℝ}
    (hh_bv : BoundedVariationOn h (Icc 0 1)) (hh_lim : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, (Real.sin (R * v) / v) * h v) atTop (𝓝 0) := by
  have hh_Ioc : BoundedVariationOn h (Ioc 0 1) := hh_bv.mono Ioc_subset_Icc_self
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq, hvar⟩ :=
    hh_Ioc.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  let V : ℝ := (eVariationOn h (Ioc 0 1)).toReal
  have hleV : ∀ x ∈ Ioc (0 : ℝ) 1, variationOnFromTo h (Ioc 0 1) x 1 ≤ V := fun _ _ ↦
    (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hh_Ioc)
  have hp₁_bdd : BddBelow (p₁ '' Ioc 0 1) := ⟨p₁ 1 - V, fun _ ⟨x, hx, heq⟩ ↦ by
    subst heq; have := hvar x hx 1 ⟨zero_lt_one, le_rfl⟩
    have := sub_nonneg.2 (hq₁ hx ⟨zero_lt_one, le_rfl⟩ hx.2); linarith [hleV x hx]⟩
  have hq₁_bdd : BddBelow (q₁ '' Ioc 0 1) := ⟨q₁ 1 - V, fun _ ⟨x, hx, heq⟩ ↦ by
    subst heq; have := hvar x hx 1 ⟨zero_lt_one, le_rfl⟩
    have := sub_nonneg.2 (hp₁ hx ⟨zero_lt_one, le_rfl⟩ hx.2); linarith [hleV x hx]⟩
  have hp_mono := monotone_extendIoc hp₁ hp₁_bdd; have hq_mono := monotone_extendIoc hq₁ hq₁_bdd
  have hp_lim := tendsto_right_extendIoc hp₁ hp₁_bdd
  have hq_lim := tendsto_right_extendIoc hq₁ hq₁_bdd
  let Sp := hp_mono.stieltjesFunction; let Sq := hq_mono.stieltjesFunction
  have hS0_eq : Sp 0 = Sq 0 := by
    have hSp0 : Sp 0 = sInf (p₁ '' Ioc 0 1) := by
      rw [Monotone.stieltjesFunction_eq]; exact _root_.rightLim_eq_of_tendsto hp_lim
    have hSq0 : Sq 0 = sInf (q₁ '' Ioc 0 1) := by
      rw [Monotone.stieltjesFunction_eq]; exact _root_.rightLim_eq_of_tendsto hq_lim
    linarith [tendsto_nhds_unique ((hp_lim.sub hq_lim).congr' (Eventually.mono
      (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ by
        simp [extendIoc, not_le.2 hx.1, hx.2.le, hpq])) hh_lim]
  have hae : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)), h v = (Sp v - Sp 0) - (Sq v - Sq 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.2 (hp_mono.countable_not_continuousAt.measure_zero volume)),
      ae_restrict_of_ae (ae_iff.2 (hq_mono.countable_not_continuousAt.measure_zero volume))]
      with v hv hvp hvq
    have hpv : Sp v = p₁ v := by
      rw [Monotone.stieltjesFunction_eq, (by simpa using hvp : ContinuousAt (extendIoc p₁)
        v).continuousWithinAt.rightLim_eq]; simp [extendIoc, not_le.2 hv.1, hv.2]
    have hqv : Sq v = q₁ v := by
      rw [Monotone.stieltjesFunction_eq, (by simpa using hvq : ContinuousAt (extendIoc q₁)
        v).continuousWithinAt.rightLim_eq]; simp [extendIoc, not_le.2 hv.1, hv.2]
    have hhv : h v = p₁ v - q₁ v := by rw [hpq]; rfl
    rw [hpv, hqv, hS0_eq, hhv]; ring
  have hint_st : ∀ (S : StieltjesFunction ℝ) (R : ℝ),
      IntegrableOn (fun v : ℝ ↦ (Real.sin (R * v) / v) * (S v - S 0)) (Ioc 0 1) volume :=
    fun S R ↦ (integrableOn_const (C := |R| * |S 1 - S 0|) (by simp)).mono'
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        measurable_id).aestronglyMeasurable.mul
        (S.mono.measurable.sub measurable_const).aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (abs_sin_mul_div_le R v) ?_ (abs_nonneg _) (abs_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.2 (S.mono hv.1.le))]
        exact (sub_le_sub_right (S.mono hv.2) _).trans (le_abs_self _))
  have hdiff := (tendsto_integral_Ioc_zero_one_sin_div_mul_stieltjes Sp).sub
    (tendsto_integral_Ioc_zero_one_sin_div_mul_stieltjes Sq)
  rw [sub_zero] at hdiff; refine hdiff.congr fun R ↦ ?_
  rw [← integral_sub (hint_st Sp R) (hint_st Sq R)]
  refine integral_congr_ae ?_; filter_upwards [hae] with v hv; rw [hv]; ring

private lemma boundedVariationOn_sub_const {φ : ℝ → ℂ} {s : Set ℝ}
    (hφ : BoundedVariationOn φ s) (L : ℂ) : BoundedVariationOn (fun v ↦ φ v - L) s := by
  have hlip : LipschitzWith 1 (fun z : ℂ ↦ z - L) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm]
  exact hlip.comp_boundedVariationOn hφ

private lemma tendsto_integral_Ioc_zero_one_sin_div_mul {φ : ℝ → ℂ} {L : ℂ}
    (hφ_bv : BoundedVariationOn φ (Icc 0 1)) (hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, ((Real.sin (R * v) / v : ℝ) : ℂ) * φ v)
      atTop (𝓝 ((Real.pi / 2 : ℂ) * L)) := by
  let ψ : ℝ → ℂ := fun v ↦ φ v - L
  have hψ_bv := boundedVariationOn_sub_const hφ_bv L
  have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by simpa [ψ] using hφ_lim.sub_const L
  have hψ_int : ∀ R : ℝ,
      IntegrableOn (fun v : ℝ ↦ ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v) (Ioc 0 1) volume :=
    fun R ↦ integrable_sin_div_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hψ_bv.intervalIntegrable (by rw [uIcc_of_le zero_le_one]))) R
  have hclm : ∀ T : ℂ →L[ℝ] ℝ, Tendsto (fun R : ℝ ↦
      T (∫ v in Ioc (0 : ℝ) 1, ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v)) atTop (𝓝 0) :=
    fun T ↦ by
      have hT_lip : LipschitzWith ‖T‖₊ T := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_eq_norm, ← map_sub] using T.le_opNorm (x - y)
      have hT_lim : Tendsto (fun v ↦ T (ψ v)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using (T.continuous.tendsto 0).comp hψ_lim
      refine (tendsto_integral_Ioc_zero_one_sin_div_mul_real
        (hT_lip.comp_boundedVariationOn hψ_bv) hT_lim).congr fun R ↦ ?_
      rw [← T.integral_comp_comm (hψ_int R)]
      exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
        rw [← Complex.real_smul, T.map_smul, smul_eq_mul]; rfl
  have hψ_t : Tendsto
      (fun R : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, ((Real.sin (R * v) / v : ℝ) : ℂ) * ψ v) atTop (𝓝 0) := by
    simpa [Complex.re_add_im] using ((Complex.continuous_ofReal.tendsto 0).comp
      (hclm Complex.reCLM)).add (((Complex.continuous_ofReal.tendsto 0).comp
      (hclm Complex.imCLM)).mul_const Complex.I)
  have hsin_t : Tendsto (fun R : ℝ ↦
      ∫ v in Ioc (0 : ℝ) 1, ((Real.sin (R * v) / v : ℝ) : ℂ) * L)
      atTop (𝓝 ((Real.pi / 2 : ℂ) * L)) := by
    have hdir : Tendsto (fun R : ℝ ↦ ((∫ x in (0 : ℝ)..R, Real.sin x / x : ℝ) : ℂ) * L)
        atTop (𝓝 ((Real.pi / 2 : ℂ) * L)) := by
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_ofNat] using
        ((Complex.continuous_ofReal.tendsto (Real.pi / 2)).comp
          TauCeti.Contour.tendsto_integral_sin_div_atTop).mul_const L
    refine hdir.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    have heq := integral_zero_to_y_sin_mul_div hR (y := 1)
    rw [mul_one, intervalIntegral.integral_of_le zero_le_one] at heq
    have hof := Complex.ofRealCLM.integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).1 (intervalIntegrable_sin_mul_div R 0 1))
    dsimp only; rw [← heq]; exact (congr_arg (· * L) hof.symm).trans (integral_mul_const _ _).symm
  have hint_sin : ∀ R : ℝ,
      IntegrableOn (fun v : ℝ ↦ ((Real.sin (R * v) / v : ℝ) : ℂ) * L) (Ioc 0 1) volume :=
    fun R ↦ ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_sin_mul_div R 0 1)).ofReal.mul_const L
  have hsum := hψ_t.add hsin_t; rw [zero_add] at hsum; refine hsum.congr fun R ↦ ?_
  rw [← integral_add (hψ_int R) (hint_sin R)]
  exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by dsimp only [ψ]; ring

/-! ### Main Inversion Theorems -/

private lemma monotone_locallyBoundedVariationOn {f : ℝ → ℝ} (hf : Monotone f) :
    LocallyBoundedVariationOn f univ := fun a b _ _ ↦ by
  simpa only [univ_inter] using
    (hf.monotoneOn univ).locallyBoundedVariationOn a b (mem_univ _) (mem_univ _)

private lemma boundedVariationOn_cexp_real_mul (c : ℝ) :
    BoundedVariationOn (fun v : ℝ ↦ Complex.exp ((c : ℂ) * v)) (Icc 0 1) := by
  have heq : (fun v : ℝ ↦ Complex.exp ((c : ℂ) * v)) =
      fun v : ℝ ↦ ((Real.exp (c * v) : ℝ) : ℂ) := by
    ext v; rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  have hbv_mono : ∀ {f : ℝ → ℝ}, Monotone f → BoundedVariationOn f (Icc 0 1) := fun hf ↦ by
    simpa only [univ_inter] using
      monotone_locallyBoundedVariationOn hf 0 1 (mem_univ _) (mem_univ _)
  rw [heq]; rcases le_total 0 c with hc | hc
  · exact Complex.ofRealCLM.lipschitzWith.comp_boundedVariationOn
      (hbv_mono fun _ _ h ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hc))
  · simpa [Function.comp_def] using (-Complex.ofRealCLM).lipschitzWith.comp_boundedVariationOn
      (hbv_mono fun _ _ h ↦ neg_le_neg (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h hc)))

/-- **Complex inversion formula for positive abscissae** (Widder, Ch. VI, Thm. 5b): for $\mu$
of locally bounded variation with $\mu(t) = \frac{1}{2}(\mu(t+) + \mu(t-))$ and transform $F$
on $\{a < \mathrm{Re}\,s < b\}$, if $0 < c \in (a, b)$ then
$(2\pi)^{-1} \int_{-R}^{R} (F(c + i y)/(c + i y)) e^{(c + i y)t}\,dy \to \mu(t) - \mu(-\infty)$.
-/
theorem tendsto_inversion_of_pos {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hμ_mid : ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t))
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : 0 < c)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (μ t - limUnder atBot μ)) := by
  let l : ℂ := limUnder atBot μ
  let phiPos : ℝ → ℂ := fun v ↦ Complex.exp ((c : ℂ) * v) * (μ (t - v) - l)
  let phiNeg : ℝ → ℂ := fun v ↦ Complex.exp (-(c : ℂ) * v) * (μ (t + v) - l)
  obtain ⟨_, d, _, hd, hbd⟩ := cexp_strip_decay_of_pos hμ hF hc hca hcb
  have hψ_int := integrable_shifted_cexp hd hμ hbd t
  have hphiPos_bv : BoundedVariationOn phiPos (Icc 0 1) :=
    (boundedVariationOn_cexp_real_mul c).smul (boundedVariationOn_sub_const
      (ne_top_of_le_ne_top (hμ (t - 1) t (mem_univ _) (mem_univ _))
        (eVariationOn.comp_le_of_antitoneOn μ (fun v ↦ t - v) (fun _ _ _ _ h ↦ sub_le_sub_left h t)
          fun _ (hv : _ ∈ Icc 0 1) ↦ ⟨mem_univ _, sub_le_sub_left hv.2 t, sub_le_self t hv.1⟩))
      l)
  have hphiNeg_bv : BoundedVariationOn phiNeg (Icc 0 1) := by
    have hexp := boundedVariationOn_cexp_real_mul (-c)
    simp only [Complex.ofReal_neg] at hexp
    exact hexp.smul (boundedVariationOn_sub_const
      (ne_top_of_le_ne_top (hμ t (t + 1) (mem_univ _) (mem_univ _))
        (eVariationOn.comp_le_of_monotoneOn μ (fun v ↦ t + v) (fun _ _ _ _ h ↦ add_le_add_right h t)
          fun _ (hv : _ ∈ Icc 0 1) ↦ ⟨mem_univ _, le_add_of_nonneg_right hv.1,
            add_le_add_right hv.2 t⟩)) l)
  have hmapL : Tendsto (fun v : ℝ ↦ t - v) (𝓝[>] 0) (𝓝[<] t) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))),
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hv ↦ sub_lt_self t hv)⟩
  have hmapR : Tendsto (fun v : ℝ ↦ t + v) (𝓝[>] 0) (𝓝[>] t) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_const_nhds.add (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))),
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hv ↦ lt_add_of_pos_right t hv)⟩
  have hexp_lim : ∀ a : ℝ, Tendsto (fun v : ℝ ↦ Complex.exp ((a : ℂ) * v)) (𝓝[>] 0) (𝓝 1) :=
    fun a ↦ by simpa using (((by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp ((a : ℂ) * v)).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hphiPos_lim : Tendsto phiPos (𝓝[>] 0) (𝓝 (Function.leftLim μ t - l)) := by
    simpa [phiPos] using (hexp_lim c).mul (((hμ.tendsto_leftLim t).comp hmapL).sub_const l)
  have hphiNeg_lim : Tendsto phiNeg (𝓝[>] 0) (𝓝 (Function.rightLim μ t - l)) := by
    simpa [phiNeg] using (hexp_lim (-c)).mul (((hμ.tendsto_rightLim t).comp hmapR).sub_const l)
  have hneg_loc : Tendsto (fun R : ℝ ↦
      ∫ v in Ico (-1 : ℝ) 0, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v)
      atTop (𝓝 ((Real.pi / 2 : ℂ) * (Function.rightLim μ t - l))) := by
    refine (tendsto_integral_Ioc_zero_one_sin_div_mul hphiNeg_bv hphiNeg_lim).congr fun R ↦ ?_
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun v : ℝ ↦ ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v) (Ico (-1 : ℝ) 0)
    rw [show Neg.neg ⁻¹' Ico (-1 : ℝ) 0 = Ioc (0 : ℝ) 1 by ext v; simp] at hmp
    rw [← hmp]; refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [show Real.sin (R * (-v)) / (-v) = Real.sin (R * v) / v by
        rw [mul_neg, Real.sin_neg, neg_div_neg_eq],
      show phiPos (-v) = phiNeg v by simp [phiPos, phiNeg, sub_eq_add_neg, neg_mul] ]
  have hsplit_eq : ∀ R : ℝ, ∫ v : ℝ, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v =
      (∫ v in {v : ℝ | 1 < |v|}, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v) +
        ((∫ v in Ico (-1 : ℝ) 0, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v) +
          ∫ v in Ioc (0 : ℝ) 1, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v) := fun R ↦ by
    have hF_int := integrable_sin_div_mul hψ_int R
    have hd23 : Disjoint (Ico (-1 : ℝ) 0) (Ioc 0 1) :=
      Set.disjoint_left.2 fun _ h2 h3 ↦ by linarith [h2.2, h3.1]
    have hd123 : Disjoint {v : ℝ | 1 < |v|} (Ico (-1) 0 ∪ Ioc 0 1) :=
      Set.disjoint_left.2 fun v h1 h23 ↦ by
        rcases lt_abs.1 (show (1 : ℝ) < |v| from h1) with h | h <;>
          rcases h23 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hunion : {v : ℝ | 1 < |v|} ∪ (Ico (-1) 0 ∪ Ioc 0 1) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext v; simp only [mem_union, mem_ofPred_eq, mem_Ico, mem_Ioc, mem_compl_iff,
        mem_singleton_iff, lt_abs]; grind
    rw [show ∫ v : ℝ, ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v =
        ∫ v in {v : ℝ | 1 < |v|} ∪ (Ico (-1) 0 ∪ Ioc 0 1),
          ((Real.sin (R * v) / v : ℝ) : ℂ) * phiPos v by
        rw [hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) hF_int, integral_singleton,
          Measure.real, measure_singleton, ENNReal.toReal_zero, zero_smul, sub_zero],
      setIntegral_union hd123 (measurableSet_Ico.union measurableSet_Ioc)
        hF_int.integrableOn hF_int.integrableOn,
      setIntegral_union hd23 measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn]
  have hcomb := ((tendsto_integral_tail_sin_div_mul hψ_int).add
    (hneg_loc.add (tendsto_integral_Ioc_zero_one_sin_div_mul hphiPos_bv hphiPos_lim))).const_mul
    (Real.pi : ℂ)⁻¹
  have hlim_eq : (Real.pi : ℂ)⁻¹ * (0 + ((Real.pi / 2 : ℂ) * (Function.rightLim μ t - l) +
      (Real.pi / 2 : ℂ) * (Function.leftLim μ t - l))) = μ t - l := by
    have hmid := hμ_mid t
    rw [Complex.real_smul, show ((2⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num] at hmid
    rw [hmid]; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]; ring
  rw [hlim_eq] at hcomb
  exact hcomb.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
    dsimp only; rw [inversion_integral_eq_dirichlet hμ hF hc hca hcb t R hR, hsplit_eq R])

/-- Specialization of `BilateralLaplace.tendsto_inversion_of_pos` to
`Function.IsMidpointNormalized`. -/
theorem tendsto_inversion_of_pos_of_isMidpointNormalized {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hμ_norm : Function.IsMidpointNormalized μ)
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : 0 < c)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (μ t - limUnder atBot μ)) :=
  tendsto_inversion_of_pos hμ hμ_norm.apply_eq hF hc hca hcb t

/-- **Complex inversion formula for negative abscissae** (Widder, Ch. VI, Thm. 5b): for $\mu$
of locally bounded variation with $\mu(t) = \frac{1}{2}(\mu(t+) + \mu(t-))$ and transform $F$
on $\{a < \mathrm{Re}\,s < b\}$, if $0 > c \in (a, b)$ then
$(2\pi)^{-1} \int_{-R}^{R} (F(c + i y)/(c + i y)) e^{(c + i y)t}\,dy \to \mu(t) - \mu(+\infty)$.
-/
theorem tendsto_inversion_of_neg {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hμ_mid : ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t))
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : c < 0)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (μ t - limUnder atTop μ)) := by
  let ν : ℝ → ℂ := fun u ↦ -μ (-u)
  have hν_bv : LocallyBoundedVariationOn ν univ := fun p q _ _ ↦ by
    have hlip : LipschitzWith 1 (fun z : ℂ ↦ -z) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev, NNReal.coe_one, one_mul]
    exact hlip.comp_boundedVariationOn (ne_top_of_le_ne_top (hμ (-q) (-p) (mem_univ _) (mem_univ _))
      (eVariationOn.comp_le_of_antitoneOn μ (fun u ↦ -u) (fun _ _ _ _ h ↦ neg_le_neg h)
        fun _ ht ↦ ⟨mem_univ _, neg_le_neg ht.2.2, neg_le_neg ht.2.1⟩))
  have hν_mid : ∀ u : ℝ, ν u = (2⁻¹ : ℝ) • (Function.rightLim ν u + Function.leftLim ν u) := by
    intro u
    have hmapR : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] u) (𝓝[<] (-u)) := tendsto_nhdsWithin_iff.2
      ⟨(continuous_neg.tendsto u).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hx ↦ mem_Iio.2 (neg_lt_neg hx))⟩
    have hmapL : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] u) (𝓝[>] (-u)) := tendsto_nhdsWithin_iff.2
      ⟨(continuous_neg.tendsto u).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hx ↦ mem_Ioi.2 (neg_lt_neg hx))⟩
    have hR : Function.rightLim ν u = -Function.leftLim μ (-u) :=
      _root_.rightLim_eq_of_tendsto ((hμ.tendsto_leftLim (-u)).comp hmapR).neg
    have hL : Function.leftLim ν u = -Function.rightLim μ (-u) :=
      _root_.leftLim_eq_of_tendsto ((hμ.tendsto_rightLim (-u)).comp hmapL).neg
    rw [hR, hL, show -Function.leftLim μ (-u) + -Function.rightLim μ (-u) =
      -(Function.rightLim μ (-u) + Function.leftLim μ (-u)) by abel, smul_neg, ← hμ_mid (-u)]
  have hν_strip : HasBilateralLaplaceOnStrip ν (-b) (-a) (fun s ↦ F (-s)) := by
    rw [hasBilateralLaplaceOnStrip_iff]; intro s hsa hsb
    have ha' : a < ((-s).re : EReal) := by
      rw [Complex.neg_re, EReal.coe_neg]; exact EReal.neg_lt_neg_iff.1 (by simpa using hsb)
    have hb' : ((-s).re : EReal) < b := by
      rw [Complex.neg_re, EReal.coe_neg]; exact EReal.neg_lt_neg_iff.1 (by simpa using hsa)
    simpa [ν] using (hasBilateralLaplace_reflect_iff μ (-s) (F (-s))).2 (hF.apply ha' hb')
  have hpos := tendsto_inversion_of_pos hν_bv hν_mid hν_strip (neg_pos.2 hc)
    (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hcb)
    (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hca) (-t)
  have hl_top : Tendsto μ atTop (𝓝 (limUnder atTop μ)) := by
    obtain ⟨l, hl⟩ := (hF.apply hca hcb).tendsto_atTop_of_neg hμ hc; rwa [hl.limUnder_eq]
  have hν_bot : limUnder atBot ν = -limUnder atTop μ :=
    (hl_top.neg.comp tendsto_neg_atBot_atTop).limUnder_eq
  have hneg := hpos.neg
  rw [show -(ν (-t) - limUnder atBot ν) = μ t - limUnder atTop μ by
    simp only [ν, neg_neg, hν_bot]; ring] at hneg
  refine hneg.congr fun R ↦ ?_
  have hsub := intervalIntegral.integral_comp_neg (a := -R) (b := R) fun y : ℝ ↦
    (F (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp ((((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) * ((-t : ℝ) : ℂ))
  rw [neg_neg] at hsub
  have hint_eq : ∫ y in (-R)..R, (F (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
      (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp ((((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) * ((-t : ℝ) : ℂ)) =
    -∫ y in (-R)..R, (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t) := by
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show -(((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = (c : ℂ) + (y : ℂ) * Complex.I by
        push_cast; ring,
      show (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = -((c : ℂ) + (y : ℂ) * Complex.I) by
        push_cast; ring, div_neg,
      show -((c : ℂ) + (y : ℂ) * Complex.I) * ((-t : ℝ) : ℂ) =
        ((c : ℂ) + (y : ℂ) * Complex.I) * t by push_cast; ring, neg_mul]
  rw [hint_eq]; ring

/-- Specialization of `BilateralLaplace.tendsto_inversion_of_neg` to
`Function.IsMidpointNormalized`. -/
theorem tendsto_inversion_of_neg_of_isMidpointNormalized {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hμ_norm : Function.IsMidpointNormalized μ)
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : c < 0)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        (F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (μ t - limUnder atTop μ)) :=
  tendsto_inversion_of_neg hμ hμ_norm.apply_eq hF hc hca hcb t

private lemma tendsto_inversion_contour_of_real {g : ℝ → ℂ} {L : ℂ}
    (hg : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, g y) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-R)..R, g y * Complex.I) atTop (𝓝 L) := hg.congr fun R ↦ by
  rw [intervalIntegral.integral_mul_const, mul_left_comm, mul_comm ((2 * (Real.pi : ℂ))⁻¹)]
  congr 1; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero, Complex.I_ne_zero]

/-- **Contour-integral form of complex inversion at positive abscissae**:
$(2\pi i)^{-1} \int_{-R}^{R} (F(c + i y)/(c + i y)) e^{(c + i y)t} i\,dy \to \mu(t) - \mu(-\infty)$.
-/
theorem tendsto_inversion_contour_of_pos {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hμ_mid : ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t))
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : 0 < c)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y in (-R)..R,
        ((F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t)) * Complex.I)
      atTop (𝓝 (μ t - limUnder atBot μ)) :=
  tendsto_inversion_contour_of_real (tendsto_inversion_of_pos hμ hμ_mid hF hc hca hcb t)

/-- **Contour-integral form of complex inversion at negative abscissae**:
$(2\pi i)^{-1} \int_{-R}^{R} (F(c + i y)/(c + i y)) e^{(c + i y)t} i\,dy \to \mu(t) - \mu(+\infty)$.
-/
theorem tendsto_inversion_contour_of_neg {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hμ_mid : ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t))
    (hF : HasBilateralLaplaceOnStrip μ a b F) {c : ℝ} (hc : c < 0)
    (hca : a < (c : EReal)) (hcb : (c : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y in (-R)..R,
        ((F ((c : ℂ) + (y : ℂ) * Complex.I) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t)) * Complex.I)
      atTop (𝓝 (μ t - limUnder atTop μ)) :=
  tendsto_inversion_contour_of_real (tendsto_inversion_of_neg hμ hμ_mid hF hc hca hcb t)

/-! ### Concrete Inversion Witnesses -/

/-- **Unit-step jump witness**: complex inversion along $c > 0$ for the midpoint-normalized unit
jump ($F(s) = 1$ on $\{\mathrm{Re}\,s > 0\}$) converges to $0$ ($t < 0$), $2^{-1}$ ($t = 0$), and
$1$ ($t > 0$). -/
theorem tendsto_inversion_unitStep {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        ((1 : ℂ) / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (if t < 0 then (0 : ℂ) else if t = 0 then 2⁻¹ else 1)) := by
  let μR : ℝ → ℝ := fun u ↦ if u < 0 then -2⁻¹ else if u = 0 then 0 else 2⁻¹
  let μ : ℝ → ℂ := fun u ↦ (μR u : ℂ)
  have hmono : Monotone μR := fun x y hxy ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
      simp only [μR] <;> split_ifs <;> linarith
  have hμ_bv : LocallyBoundedVariationOn μ univ :=
    Complex.ofRealCLM.lipschitzWith.comp_locallyBoundedVariationOn
      (monotone_locallyBoundedVariationOn hmono)
  have hμ_mid : ∀ u : ℝ, μ u = (2⁻¹ : ℝ) • (Function.rightLim μ u + Function.leftLim μ u) := by
    intro u
    have hR : Function.rightLim μ u = if u < 0 then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
      refine _root_.rightLim_eq_of_tendsto ?_; split_ifs with hu
      · exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT hu) fun _ hx ↦ by
          simp [μ, μR, hx.2])
      · exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
          have hx0 : 0 < x := lt_of_le_of_lt (not_lt.1 hu) (mem_Ioi.1 hx)
          simp [μ, μR, not_lt.2 hx0.le, hx0.ne'])
    have hL : Function.leftLim μ u = if u ≤ 0 then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
      refine _root_.leftLim_eq_of_tendsto ?_; split_ifs with hu
      · exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
          simp [μ, μR, lt_of_lt_of_le (mem_Iio.1 hx) hu])
      · exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsLT (lt_of_not_ge hu))
          fun x hx ↦ by simp [μ, μR, not_lt.2 hx.1.le, hx.1.ne'])
    rw [hR, hL, Complex.real_smul]; rcases lt_trichotomy u 0 with hu | rfl | hu
    · simp [μ, μR, hu, hu.le]; norm_num
    · simp [μ, μR]
    · simp [μ, μR, not_lt.2 hu.le, not_le.2 hu, hu.ne']; norm_num
  have hF : HasBilateralLaplaceOnStrip μ 0 ⊤ (fun _ ↦ 1) := by
    rw [hasBilateralLaplaceOnStrip_iff]; intro s hs0 _
    have hs : s ≠ 0 := fun h0 ↦ by simp [h0] at hs0
    rw [hasBilateralLaplace_iff]; refine tendsto_const_nhds.congr' (Eventually.mono
      ((tendsto_fst.eventually (eventually_lt_atBot 0)).and
        (tendsto_snd.eventually (eventually_gt_atTop 0))) fun p hp ↦ ?_)
    have hconst : ∀ a b : ℝ, ∀ c₀ : ℂ, a ≤ b → (∀ u ∈ Ioo a b, μ u = c₀) →
        ∫ u in a..b, Complex.exp (-s * u) * μ u =
          c₀ * ((-s)⁻¹ * (Complex.exp (-s * b) - Complex.exp (-s * a))) := fun a b c₀ hab hμc ↦ by
      have hcon : ∫ u in a..b, Complex.exp (-s * u) * μ u =
          ∫ u in a..b, c₀ * Complex.exp (-s * u) :=
        intervalIntegral.integral_congr_ae <| Eventually.mono (compl_mem_ae_iff.2
          (Set.Countable.measure_zero (Set.toFinite ({a, b} : Set ℝ)).countable _))
          fun u hu hmem ↦ by
            rw [uIoc_of_le hab] at hmem
            rw [hμc u ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hu (by simp [h])⟩, mul_comm]
      have hder : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (-s)⁻¹ * Complex.exp (-s * x))
          (Complex.exp (-s * u)) u := fun u ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
        convert h1.cexp.const_mul (-s)⁻¹ using 1; field_simp [hs]
      rw [hcon, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hder u) ((by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-s * u)).intervalIntegrable a b)]; ring
    dsimp only; rw [← riemannStieltjesCExp_add (hμ_bv.intervalIntegrable p.1 0)
      (hμ_bv.intervalIntegrable 0 p.2), riemannStieltjesCExp_apply, riemannStieltjesCExp_apply,
      hconst p.1 0 (-2⁻¹) hp.1.le (fun u hu ↦ by simp [μ, μR, hu.2]),
      hconst 0 p.2 (2⁻¹) hp.2.le (fun u hu ↦ by simp [μ, μR, not_lt.2 hu.1.le, hu.1.ne'])]
    simp [μ, μR, hp.1, not_lt.2 hp.2.le, hp.2.ne']; field_simp [hs]; ring
  have hbot : Tendsto μ atBot (𝓝 (-2⁻¹ : ℂ)) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun u hu ↦ by simp [μ, μR, hu])
  have hinv := tendsto_inversion_of_pos hμ_bv hμ_mid hF hc (EReal.coe_pos.2 hc)
    (EReal.coe_lt_top c) t
  rw [hbot.limUnder_eq, show μ t - (-2⁻¹ : ℂ) = if t < 0 then (0 : ℂ) else if t = 0 then 2⁻¹
    else 1 by dsimp only [μ, μR]; split_ifs <;> push_cast <;> norm_num] at hinv
  exact hinv

private lemma twoSidedExp_setup :
    let μ : ℝ → ℂ := fun t ↦ ((if 0 ≤ t then 1 - Real.exp (-t) else Real.exp t - 1 : ℝ) : ℂ)
    LocallyBoundedVariationOn μ univ ∧
      (∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t)) ∧
      HasBilateralLaplaceOnStrip μ (-1) 1 (fun s ↦ (1 + s)⁻¹ + (1 - s)⁻¹) ∧
      limUnder atBot μ = (-1 : ℂ) ∧ limUnder atTop μ = (1 : ℂ) := by
  let μ : ℝ → ℂ := fun t ↦ ((if 0 ≤ t then 1 - Real.exp (-t) else Real.exp t - 1 : ℝ) : ℂ)
  have hmono : Monotone fun t : ℝ ↦ if 0 ≤ t then 1 - Real.exp (-t) else Real.exp t - 1 :=
    fun x y hxy ↦ by
      dsimp only; split_ifs with hx hy hy
      · linarith [Real.exp_le_exp.2 (neg_le_neg hxy)]
      · linarith
      · linarith [Real.exp_le_one_iff.2 (le_of_not_ge hx), Real.exp_le_one_iff.2 (neg_nonpos.2 hy)]
      · linarith [Real.exp_le_exp.2 hxy]
  have hμ_bv : LocallyBoundedVariationOn μ univ :=
    Complex.ofRealCLM.lipschitzWith.comp_locallyBoundedVariationOn
      (monotone_locallyBoundedVariationOn hmono)
  have hprim : ∀ t : ℝ, μ t = ∫ u in (0 : ℝ)..t, ((Real.exp (-|u|) : ℝ) : ℂ) := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun x : ℝ ↦ -Complex.exp (-(x : ℂ)))
          (Complex.exp (-(u : ℂ))) u := fun u _ ↦ by
        convert ((Complex.ofRealCLM.hasDerivAt (x := u)).neg.cexp).neg using 1 <;> [rfl; simp]
      rw [intervalIntegral.integral_congr (a := 0) (b := t) (g := fun u : ℝ ↦
          Complex.exp (-(u : ℂ))) fun u hu ↦ by
          rw [uIcc_of_le ht] at hu; rw [abs_of_nonneg hu.1, Complex.ofReal_exp]; simp,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun
          u : ℝ ↦ Complex.exp (-(u : ℂ))).intervalIntegrable 0 t)]
      simp [μ, ht, Complex.ofReal_exp]; ring
    · have hd : ∀ u ∈ uIcc t 0, HasDerivAt (fun x : ℝ ↦ Complex.exp (x : ℂ))
          (Complex.exp (u : ℂ)) u := fun u _ ↦ by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).cexp
      rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_congr (a := t) (b := 0)
          (g := fun u : ℝ ↦ Complex.exp (u : ℂ)) fun u hu ↦ by
          rw [uIcc_of_le ht.le] at hu; rw [abs_of_nonpos hu.2, neg_neg, Complex.ofReal_exp],
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun
          u : ℝ ↦ Complex.exp (u : ℂ)).intervalIntegrable t 0)]
      simp [μ, not_le.2 ht, Complex.ofReal_exp]
  have hcont : Continuous μ := by
    rw [show μ = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, ((Real.exp (-|u|) : ℝ) : ℂ) from funext hprim]
    exact intervalIntegral.continuous_primitive ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_abs.neg)).intervalIntegrable) 0
  have hμ_mid : ∀ t : ℝ, μ t = (2⁻¹ : ℝ) • (Function.rightLim μ t + Function.leftLim μ t) :=
    fun t ↦ by rw [hcont.continuousAt.continuousWithinAt.rightLim_eq,
      hcont.continuousAt.continuousWithinAt.leftLim_eq, ← two_smul ℝ (μ t), smul_smul]; norm_num
  have hF : HasBilateralLaplaceOnStrip μ (-1) 1 (fun s ↦ (1 + s)⁻¹ + (1 - s)⁻¹) := by
    rw [hasBilateralLaplaceOnStrip_iff]; intro s hsa hsb
    rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hsa
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hsb
    have ha₁ : 0 < (1 - s).re := by simp; linarith
    have ha₂ : (-(1 + s)).re < 0 := by simp; linarith
    have heq₁ : ∀ u ∈ Iic (0 : ℝ),
        Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ) = Complex.exp ((1 - s) * u) :=
      fun u hu ↦ by rw [abs_of_nonpos hu, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
    have heq₂ : ∀ u ∈ Ioi (0 : ℝ),
        Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ) = Complex.exp (-(1 + s) * u) :=
      fun u hu ↦ by
        rw [abs_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have hIic : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ))
        (Iic 0) volume := (integrableOn_exp_mul_complex_Iic ha₁ 0).congr_fun
      (fun u hu ↦ (heq₁ u hu).symm) measurableSet_Iic
    have hIoi : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ))
        (Ioi 0) volume := (integrableOn_exp_mul_complex_Ioi ha₂ 0).congr_fun
      (fun u hu ↦ (heq₂ u hu).symm) measurableSet_Ioi
    have hint : Integrable (fun u : ℝ ↦ Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ))
        volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact integrableOn_union.2 ⟨hIic, hIoi⟩
    have hsum : ∫ u : ℝ, Complex.exp (-s * u) * ((Real.exp (-|u|) : ℝ) : ℂ) =
        (1 + s)⁻¹ + (1 - s)⁻¹ := by
      rw [← intervalIntegral.integral_Iic_add_Ioi hIic hIoi,
        setIntegral_congr_fun measurableSet_Iic heq₁, setIntegral_congr_fun measurableSet_Ioi heq₂,
        integral_exp_mul_complex_Iic ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
      rw [add_comm ((1 - s)⁻¹)]; congr 1; rw [neg_div_neg_eq, one_div]
    rw [hasBilateralLaplace_iff, ← hsum]
    exact (intervalIntegral_tendsto_integral hint tendsto_fst tendsto_snd).congr
      fun p ↦ (riemannStieltjesCExp_absCont ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp continuous_abs.neg)).locallyIntegrable) hprim s p.1 p.2).symm
  have hbot : Tendsto μ atBot (𝓝 (-1 : ℂ)) := by
    have htR : Tendsto (fun t : ℝ ↦ Real.exp t - 1) atBot (𝓝 (-1 : ℝ)) := by
      simpa using Real.tendsto_exp_atBot.sub_const 1
    have htC := (Complex.continuous_ofReal.tendsto (-1)).comp htR
    rw [Complex.ofReal_neg, Complex.ofReal_one] at htC
    exact htC.congr' ((eventually_lt_atBot 0).mono fun t ht ↦ by simp [μ, not_le.2 ht])
  have htop : Tendsto μ atTop (𝓝 (1 : ℂ)) := by
    have htR : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have htC := (Complex.continuous_ofReal.tendsto 1).comp htR
    rw [Complex.ofReal_one] at htC
    exact htC.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ by simp [μ, ht])
  exact ⟨hμ_bv, hμ_mid, hF, hbot.limUnder_eq, htop.limUnder_eq⟩

/-- **Two-sided exponential witness (positive abscissa)**: for $0 < c < 1$, inverting
$F(s) = (1 + s)^{-1} + (1 - s)^{-1}$ yields $2 - e^{-t}$ ($t \ge 0$) and $e^t$ ($t < 0$). -/
theorem tendsto_inversion_twoSidedExp_of_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        ((((1 : ℂ) + ((c : ℂ) + (y : ℂ) * Complex.I))⁻¹ +
            (1 - ((c : ℂ) + (y : ℂ) * Complex.I))⁻¹) /
          ((c : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (if 0 ≤ t then ((2 - Real.exp (-t) : ℝ) : ℂ) else ((Real.exp t : ℝ) : ℂ))) := by
  obtain ⟨hμ_bv, hμ_mid, hF, hbot, _⟩ := twoSidedExp_setup
  have hinv := tendsto_inversion_of_pos hμ_bv hμ_mid hF hc0
    (by rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith)
    (EReal.coe_lt_coe_iff.2 hc1) t
  rw [hbot, show ((if 0 ≤ t then 1 - Real.exp (-t) else Real.exp t - 1 : ℝ) : ℂ) - (-1 : ℂ) =
    if 0 ≤ t then ((2 - Real.exp (-t) : ℝ) : ℂ) else ((Real.exp t : ℝ) : ℂ) by
    split_ifs <;> push_cast <;> ring] at hinv
  exact hinv

/-- **Two-sided exponential witness (negative abscissa)**: for $-1 < c < 0$, inverting
$F(s) = (1 + s)^{-1} + (1 - s)^{-1}$ yields $-e^{-t}$ ($t \ge 0$) and $e^t - 2$ ($t < 0$). -/
theorem tendsto_inversion_twoSidedExp_of_neg {c : ℝ} (hc1 : -1 < c) (hc0 : c < 0) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R,
        ((((1 : ℂ) + ((c : ℂ) + (y : ℂ) * Complex.I))⁻¹ +
            (1 - ((c : ℂ) + (y : ℂ) * Complex.I))⁻¹) /
          ((c : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * t))
      atTop (𝓝 (if 0 ≤ t then ((-Real.exp (-t) : ℝ) : ℂ) else ((Real.exp t - 2 : ℝ) : ℂ))) := by
  obtain ⟨hμ_bv, hμ_mid, hF, _, htop⟩ := twoSidedExp_setup
  have hinv := tendsto_inversion_of_neg hμ_bv hμ_mid hF hc0
    (by rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; exact hc1)
    (EReal.coe_lt_coe_iff.2 (by linarith)) t
  rw [htop, show ((if 0 ≤ t then 1 - Real.exp (-t) else Real.exp t - 1 : ℝ) : ℂ) - (1 : ℂ) =
    if 0 ≤ t then ((-Real.exp (-t) : ℝ) : ℂ) else ((Real.exp t - 2 : ℝ) : ℂ) by
    split_ifs <;> push_cast <;> ring] at hinv
  exact hinv

end BilateralLaplace
