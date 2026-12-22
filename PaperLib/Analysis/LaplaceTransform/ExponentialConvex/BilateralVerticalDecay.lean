module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStrip

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.LaplaceTransform.Truncated
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Strip Holomorphicity and Vertical-Line Decay for Bilateral Laplace Transforms

This module establishes holomorphicity of a bilateral Riemann–Stieltjes Laplace transform $F(s)$
on its open vertical strip of convergence $\{s \in \mathbb{C} : a < \mathrm{Re}\,s < b\}$, and
proves Widder's uniform vertical-line decay $F(x + i y) / y \to 0$ uniformly for $x$ in any
compact subinterval $[x_1, x_2] \subset (a, b)$ as $|y| \to \infty$ (Widder, *The Laplace
Transform*, Chapter II, Section 13).

## Main declarations

- `BilateralLaplace.differentiableOn_strip`: holomorphicity of $F$ on $\{s \in \mathbb{C} :
  a < \mathrm{Re}\,s < b\}$ from `HasBilateralLaplaceOnStrip μ a b F`.
- `BilateralLaplace.tendsto_div_im_uniform_of_hasBilateralLaplaceOnStrip`: uniform vanishing of
  $F(x + i y) / y$ on compact subintervals $[x_1, x_2] \subset (a, b)$ as $|y| \to \infty$.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex Interval NNReal ENNReal FourierTransform RealInnerProductSpace

namespace BilateralLaplace

private lemma tendsto_cexp_neg_mul_bounded_atTop {φ : ℝ → ℂ} {M : ℝ}
    (hφ : ∀ t ∈ Ici (0 : ℝ), ‖φ t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-z * t) * φ t) atTop (𝓝 0) := by
  have hMlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-z.re * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hz))).const_mul M
    rwa [mul_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hφ t ht) (Real.exp_pos _).le

private lemma halfLine_strip_representation {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {c₁ c₂ : ℝ} (_hc₁₂ : c₁ < c₂) {L₁ L₂ : ℂ}
    (hL₁ : HasBilateralLaplace μ (c₁ : ℂ) L₁) (hL₂ : HasBilateralLaplace μ (c₂ : ℂ) L₂) :
    ∃ (alphaP gammaM : ℝ → ℂ) (M₁ M₂ : ℝ),
      AEStronglyMeasurable alphaP (volume.restrict (Ici 0)) ∧
      AEStronglyMeasurable gammaM (volume.restrict (Ici 0)) ∧
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t ∈ Ici (0 : ℝ), ‖alphaP t‖ ≤ M₁) ∧
      (∀ u ∈ Ici (0 : ℝ), ‖gammaM u‖ ≤ M₂) ∧
      ∀ s : ℂ, c₁ < s.re → s.re < c₂ →
        HasBilateralLaplace μ s
          ((s - c₁) * (∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)) +
            (s - c₂) * (∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u))) := by
  let alphaP : ℝ → ℂ := fun t ↦ riemannStieltjesCExp μ (c₁ : ℂ) 0 t
  let gammaM : ℝ → ℂ := fun u ↦ riemannStieltjesCExp μ (c₂ : ℂ) 0 (-u)
  obtain ⟨M₁, hM₁0, hM₁⟩ := hL₁.exists_bound_riemannStieltjesCExp_Ici hμ
  obtain ⟨M₂, hM₂0, hM₂⟩ := hL₂.exists_bound_riemannStieltjesCExp_Iic hμ
  have hγ_bd : ∀ u ∈ Ici (0 : ℝ), ‖gammaM u‖ ≤ M₂ := fun u hu ↦ hM₂ (-u) (by simpa using hu)
  have hlocμ := hμ.locallyIntegrable
  have hα_meas : AEStronglyMeasurable alphaP (volume.restrict (Ici 0)) :=
    (locallyIntegrable_riemannStieltjesCExp hμ (c₁ : ℂ)).aestronglyMeasurable.restrict
  have hγ_meas : AEStronglyMeasurable gammaM (volume.restrict (Ici 0)) :=
    ((locallyIntegrable_riemannStieltjesCExp hμ
      (c₂ : ℂ)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving).restrict
  refine ⟨alphaP, gammaM, M₁, M₂, hα_meas, hγ_meas, hM₁0, hM₂0, hM₁, hγ_bd, fun s hs1 hs2 ↦ ?_⟩
  have hint1 : IntegrableOn (fun t : ℝ ↦ alphaP t * Complex.exp (-(s - c₁) * t)) (Ici 0) :=
    TauCeti.integrableOn_mul_cexp_neg_mul hα_meas hM₁ (by simpa using sub_pos.2 hs1)
  have hint2 : IntegrableOn (fun u : ℝ ↦ gammaM u * Complex.exp (-(c₂ - s) * u)) (Ici 0) :=
    TauCeti.integrableOn_mul_cexp_neg_mul hγ_meas hγ_bd (by simpa using sub_pos.2 hs2)
  have hpos_tend : Tendsto (fun B : ℝ ↦ riemannStieltjesCExp μ s 0 B) atTop
      (𝓝 ((s - c₁) * ∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t))) := by
    have heq : ∀ B : ℝ, riemannStieltjesCExp μ s 0 B =
        Complex.exp (-(s - c₁) * B) * alphaP B +
          (s - c₁) * ∫ t in (0 : ℝ)..B, alphaP t * Complex.exp (-(s - c₁) * t) := fun B ↦ by
      rw [← riemannStieltjesCExp_iterate hlocμ (c₁ : ℂ) s 0 B, riemannStieltjesCExp_apply]
      simp only [alphaP, riemannStieltjesCExp_self, mul_zero, sub_zero]
      congr 2; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hbd1 := tendsto_cexp_neg_mul_bounded_atTop hM₁ (by simpa using sub_pos.2 hs1 :
      0 < (s - (c₁ : ℂ)).re)
    have hbd2 : Tendsto (fun B : ℝ ↦ ∫ t in (0 : ℝ)..B, alphaP t * Complex.exp (-(s - c₁) * t))
        atTop (𝓝 (∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t))) := by
      rw [integral_Ici_eq_integral_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).1 hint1) tendsto_id
    have htot := (hbd1.add ((tendsto_const_nhds (x := s - (c₁ : ℂ))).mul hbd2)).congr
      fun B ↦ (heq B).symm
    rwa [zero_add] at htot
  have hneg_tend : Tendsto (fun A : ℝ ↦ riemannStieltjesCExp μ s A 0) atBot
      (𝓝 ((s - c₂) * ∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u))) := by
    have heq : ∀ A : ℝ, riemannStieltjesCExp μ s A 0 =
        -(Complex.exp (-(c₂ - s) * (-A)) * gammaM (-A)) +
          (s - c₂) * ∫ u in (0 : ℝ)..(-A), gammaM u * Complex.exp (-(c₂ - s) * u) := fun A ↦ by
      rw [← riemannStieltjesCExp_iterate hlocμ (c₂ : ℂ) s A 0, riemannStieltjesCExp_apply]
      simp only [riemannStieltjesCExp_self, mul_zero, zero_sub]
      have hsub : ∫ t in A..0, Complex.exp (-(s - c₂) * t) * riemannStieltjesCExp μ (c₂ : ℂ) 0 t =
          ∫ u in (0 : ℝ)..(-A), gammaM u * Complex.exp (-(c₂ - s) * u) := by
        have hcongr :
            ∫ t in A..0, Complex.exp (-(s - c₂) * t) * riemannStieltjesCExp μ (c₂ : ℂ) 0 t =
              ∫ t in A..0, (fun u : ℝ ↦ gammaM u * Complex.exp (-(c₂ - s) * u)) (-t) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            dsimp only
            simp only [gammaM, neg_neg, mul_comm]
            congr 2; push_cast; ring
        rw [hcongr, intervalIntegral.integral_comp_neg
          (fun u : ℝ ↦ gammaM u * Complex.exp (-(c₂ - s) * u)), neg_zero]
      have hexp : Complex.exp (-(s - c₂) * A) = Complex.exp (-(c₂ - s) * (-A)) := by
        congr 1; ring
      rw [hsub, hexp]; simp only [gammaM, neg_neg]
    have hbd1 : Tendsto (fun A : ℝ ↦ -(Complex.exp (-(c₂ - s) * (-A)) * gammaM (-A)))
        atBot (𝓝 0) := by
      have h := (tendsto_cexp_neg_mul_bounded_atTop hγ_bd
        (by simpa using sub_pos.2 hs2 : 0 < ((c₂ : ℂ) - s).re)).neg.comp
        tendsto_neg_atBot_atTop
      rw [neg_zero] at h
      exact h.congr fun A ↦ by simp only [Function.comp_def, Complex.ofReal_neg]
    have hbd2 : Tendsto (fun A : ℝ ↦ ∫ u in (0 : ℝ)..(-A), gammaM u * Complex.exp (-(c₂ - s) * u))
        atBot (𝓝 (∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u))) := by
      rw [integral_Ici_eq_integral_Ioi]
      exact (intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).1 hint2) tendsto_id).comp
        tendsto_neg_atBot_atTop
    have htot := (hbd1.add ((tendsto_const_nhds (x := s - (c₂ : ℂ))).mul hbd2)).congr
      fun A ↦ (heq A).symm
    rwa [zero_add] at htot
  rw [hasBilateralLaplace_iff]
  have hsum := (hneg_tend.comp tendsto_fst).add (hpos_tend.comp tendsto_snd)
  rw [add_comm] at hsum
  exact hsum.congr fun p ↦
    riemannStieltjesCExp_add (hμ.intervalIntegrable p.1 0) (hμ.intervalIntegrable 0 p.2)

private lemma exists_real_between_ereal_real {a : EReal} {x : ℝ} (h : a < (x : EReal)) :
    ∃ c : ℝ, a < (c : EReal) ∧ c < x := by
  induction a with
  | bot => exact ⟨x - 1, EReal.bot_lt_coe _, by linarith⟩
  | coe a₀ =>
      rw [EReal.coe_lt_coe_iff] at h
      exact ⟨(a₀ + x) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
  | top => simp at h

private lemma exists_real_between_real_ereal {x : ℝ} {b : EReal} (h : (x : EReal) < b) :
    ∃ c : ℝ, x < c ∧ (c : EReal) < b := by
  induction b with
  | top => exact ⟨x + 1, by linarith, EReal.coe_lt_top _⟩
  | coe b₀ =>
      rw [EReal.coe_lt_coe_iff] at h
      exact ⟨(x + b₀) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  | bot => simp at h

/-- **Strip holomorphicity** (Widder, Ch. II): if $\mu : \mathbb{R} \to \mathbb{C}$ has locally
bounded variation on $\mathbb{R}$ and its bilateral Laplace–Stieltjes transform $F(s)$ converges on
$\{s \in \mathbb{C} : a < \mathrm{Re}\,s < b\}$, then $F$ is holomorphic on that strip. -/
theorem differentiableOn_strip {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hF : HasBilateralLaplaceOnStrip μ a b F) :
    DifferentiableOn ℂ F {s : ℂ | a < (s.re : EReal) ∧ (s.re : EReal) < b} := by
  intro s₀ hs₀
  obtain ⟨c₁, hc₁a, hc₁⟩ := exists_real_between_ereal_real hs₀.1
  obtain ⟨c₂, hc₂, hc₂b⟩ := exists_real_between_real_ereal hs₀.2
  obtain ⟨alphaP, gammaM, _, _, _, _, _, _, hM₁, hM₂, hrepr⟩ :=
    halfLine_strip_representation hμ (hc₁.trans hc₂)
      (hF.apply (by simpa using hc₁a) (by simpa using (EReal.coe_lt_coe hc₁).trans hs₀.2))
      (hF.apply (by simpa using hs₀.1.trans (EReal.coe_lt_coe hc₂)) (by simpa using hc₂b))
  let U : Set ℂ := {s : ℂ | c₁ < s.re ∧ s.re < c₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  let G : ℂ → ℂ := fun s ↦
    (s - c₁) * (∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)) +
      (s - c₂) * (∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u))
  have hG_diff : DifferentiableOn ℂ G U := fun s hs ↦ by
    have hd1 := ((TauCeti.differentiableOn_integral_mul_cexp_neg_mul hM₁).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using sub_pos.2 hs.1 : 0 < (s - (c₁ : ℂ)).re))).comp s
      (differentiableAt_id.sub (differentiableAt_const _))
    have hd2 := ((TauCeti.differentiableOn_integral_mul_cexp_neg_mul hM₂).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using sub_pos.2 hs.2 : 0 < ((c₂ : ℂ) - s).re))).comp s
      ((differentiableAt_const _).sub differentiableAt_id)
    exact (((differentiableAt_id.sub (differentiableAt_const _)).mul hd1).add
      ((differentiableAt_id.sub (differentiableAt_const _)).mul hd2)).differentiableWithinAt
  have hGF : EqOn G F U := fun s hs ↦ (hrepr s hs.1 hs.2).unique
    (hF.apply (hc₁a.trans (EReal.coe_lt_coe hs.1)) ((EReal.coe_lt_coe hs.2).trans hc₂b))
  exact ((hG_diff.differentiableAt (hU_open.mem_nhds ⟨hc₁, hc₂⟩)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨hc₁, hc₂⟩)
      fun s hs ↦ (hGF hs).symm)).differentiableWithinAt

private lemma norm_cexp_neg_sub_cexp_neg_le {δ u v t : ℝ} (ht : 0 ≤ t) (hu : δ ≤ u)
    (hv : δ ≤ v) :
    ‖Complex.exp (-(u : ℂ) * t) - Complex.exp (-(v : ℂ) * t)‖ ≤
      |u - v| * t * Real.exp (-δ * t) := by
  wlog huv : u ≤ v generalizing u v
  · rw [norm_sub_rev, abs_sub_comm u v]; exact this hv hu (le_of_not_ge huv)
  have heqC : Complex.exp (-(u : ℂ) * t) - Complex.exp (-(v : ℂ) * t) =
      ((Real.exp (-u * t) - Real.exp (-v * t) : ℝ) : ℂ) := by push_cast; simp
  rw [heqC, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))),
    abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 huv)]
  have hfact : Real.exp (-u * t) - Real.exp (-v * t) =
      Real.exp (-u * t) * (1 - Real.exp (-((v - u) * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1 : 1 - Real.exp (-((v - u) * t)) ≤ (v - u) * t := by
    linarith [Real.add_one_le_exp (-((v - u) * t))]
  have h1nn : 0 ≤ 1 - Real.exp (-((v - u) * t)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sub_nonneg.2 huv) ht)))
  calc Real.exp (-u * t) - Real.exp (-v * t)
      = Real.exp (-u * t) * (1 - Real.exp (-((v - u) * t))) := hfact
    _ ≤ Real.exp (-δ * t) * ((v - u) * t) :=
        mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) h1 h1nn (Real.exp_pos _).le
    _ = (v - u) * t * Real.exp (-δ * t) := by ring

private lemma tendsto_integral_Ici_cexp_uniform_Icc {φ : ℝ → ℂ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ici 0)))
    (hφ_bd : ∀ t ∈ Ici (0 : ℝ), ‖φ t‖ ≤ M) (hM : 0 ≤ M)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ Y > (0 : ℝ), ∀ u ∈ Icc δ R, ∀ y : ℝ, Y < |y| →
      ‖∫ t in Ici (0 : ℝ), φ t * Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * t)‖ < η := by
  let f : ℝ → ℝ → ℂ := fun u t ↦ if 0 ≤ t then φ t * Complex.exp (-(u : ℂ) * t) else 0
  have hf_int : ∀ u : ℝ, δ ≤ u → Integrable (f u) volume := fun u hu ↦ by
    rw [show f u = (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ φ t * Complex.exp (-(u : ℂ) * t))
        by ext t; by_cases ht : 0 ≤ t <;> simp [f, Set.indicator, ht],
      integrable_indicator_iff measurableSet_Ici]
    exact TauCeti.integrableOn_mul_cexp_neg_mul hφ_meas hφ_bd (by simpa using hδ.trans_le hu)
  have hf_fourier : ∀ u y : ℝ,
      (∫ t in Ici (0 : ℝ), φ t * Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * t)) =
        𝓕 (f u) (y / (2 * Real.pi)) := fun u y ↦ by
    rw [Real.fourier_eq']
    have heq_int : (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * ⟪t, y / (2 * Real.pi)⟫) * Complex.I) • f u t) =
        (Ici (0 : ℝ)).indicator
          (fun t : ℝ ↦ φ t * Complex.exp (-((u : ℂ) + (y : ℂ) * Complex.I) * t)) := by
      ext t; by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht, smul_eq_mul]
        simp only [f, ht, ↓reduceIte, RCLike.inner_apply, conj_trivial]
        have hpi : (-2 * Real.pi * (y / (2 * Real.pi) * t)) = -(y * t) := by
          field_simp [Real.pi_ne_zero]
        rw [hpi, Complex.ofReal_neg, Complex.ofReal_mul, mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      · rw [Set.indicator_of_notMem ht]; simp [f, ht]
    rw [heq_int, integral_indicator measurableSet_Ici]
  have hL1_lip : ∀ u ∈ Icc δ R, ∀ v ∈ Icc δ R, ∀ y : ℝ,
      ‖𝓕 (f u) y - 𝓕 (f v) y‖ ≤ (M * (4 / δ ^ 2)) * |u - v| := by
    intro u hu v hv y
    have hsub : 𝓕 (f u) y - 𝓕 (f v) y = 𝓕 (f u - f v) y := by
      simp only [Real.fourier_eq]
      rw [← integral_sub ((Real.fourierIntegral_convergent_iff _).2 (hf_int u hu.1))
        ((Real.fourierIntegral_convergent_iff _).2 (hf_int v hv.1))]
      congr 1; ext t; simp [Pi.sub_apply, smul_sub]
    rw [hsub]
    refine (Real.norm_fourier_le_integral_norm (f u - f v) y).trans ?_
    have hpw : ∀ t : ℝ, ‖(f u - f v) t‖ ≤ (Ici (0 : ℝ)).indicator
        (fun t : ℝ ↦ M * |u - v| * (2 / δ) * Real.exp (-(δ / 2) * t)) t := by
      intro t; by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht, Pi.sub_apply]
        simp only [f, ht, ↓reduceIte, ← mul_sub, norm_mul]
        have hlin_exp : t * Real.exp (-δ * t) ≤ (2 / δ) * Real.exp (-(δ / 2) * t) := by
          have hlin : (δ / 2) * t ≤ Real.exp ((δ / 2) * t) := by
            linarith [Real.add_one_le_exp ((δ / 2) * t)]
          have ht_le : t * Real.exp (-(δ / 2) * t) ≤ 2 / δ := by
            rw [le_div_iff₀ hδ]
            calc t * Real.exp (-(δ / 2) * t) * δ
                = 2 * ((δ / 2) * t * Real.exp (-(δ / 2) * t)) := by ring
              _ ≤ 2 * (Real.exp ((δ / 2) * t) * Real.exp (-(δ / 2) * t)) := by gcongr
              _ = 2 := by
                  rw [← Real.exp_add, show (δ / 2) * t + -(δ / 2) * t = 0 by ring,
                    Real.exp_zero, mul_one]
          rw [show Real.exp (-δ * t) = Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t)
            by rw [← Real.exp_add]; congr 1; ring]
          calc t * (Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t))
              = (t * Real.exp (-(δ / 2) * t)) * Real.exp (-(δ / 2) * t) := by ring
            _ ≤ (2 / δ) * Real.exp (-(δ / 2) * t) :=
                mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        calc ‖φ t‖ * ‖Complex.exp (-(u : ℂ) * t) - Complex.exp (-(v : ℂ) * t)‖
            ≤ M * (|u - v| * t * Real.exp (-δ * t)) :=
              mul_le_mul (hφ_bd t ht) (norm_cexp_neg_sub_cexp_neg_le ht hu.1 hv.1)
                (norm_nonneg _) hM
          _ = M * |u - v| * (t * Real.exp (-δ * t)) := by ring
          _ ≤ M * |u - v| * ((2 / δ) * Real.exp (-(δ / 2) * t)) :=
              mul_le_mul_of_nonneg_left hlin_exp (by positivity)
          _ = M * |u - v| * (2 / δ) * Real.exp (-(δ / 2) * t) := by ring
      · rw [Set.indicator_of_notMem ht, Pi.sub_apply]; simp [f, ht]
    have hint_rhs : Integrable ((Ici (0 : ℝ)).indicator
        (fun t : ℝ ↦ M * |u - v| * (2 / δ) * Real.exp (-(δ / 2) * t))) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      exact ((integrableOn_Ici_iff_integrableOn_Ioi).2
        (exp_neg_integrableOn_Ioi 0 (half_pos hδ))).const_mul _
    have hint_le := integral_mono ((hf_int u hu.1).sub (hf_int v hv.1)).norm hint_rhs hpw
    rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero] at hint_le
    refine hint_le.trans_eq ?_; field_simp [hδ.ne']; ring
  let C := M * (4 / δ ^ 2) + 1; have hC : 0 < C := by positivity
  let r := η / (2 * C); have hr : 0 < r := by positivity
  have hex_Y : ∀ u₀ ∈ Icc δ R, ∃ Y₀ > (0 : ℝ), ∀ y : ℝ, Y₀ < |y| →
      ‖𝓕 (f u₀) (y / (2 * Real.pi))‖ < η / 2 := by
    intro u₀ _
    have hmem : ∀ᶠ w in cocompact ℝ, ‖𝓕 (f u₀) w‖ < η / 2 := by
      simpa only [dist_zero_right] using
        (Real.zero_at_infty_fourier (f u₀)).eventually (Metric.ball_mem_nhds 0 (half_pos hη))
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
      Filter.eventually_atTop] at hmem
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hmem
    refine ⟨max 1 (max (-A) B) * (2 * Real.pi),
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) Real.two_pi_pos, fun y hy ↦ ?_⟩
    have hbig : max (-A) B < |y / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, lt_div_iff₀ Real.two_pi_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right 1 _) Real.two_pi_pos.le) hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg (div_nonneg hy0 Real.two_pi_pos.le)] at hbig
      exact hB _ ((le_max_right _ _).trans hbig.le)
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy0 Real.two_pi_pos.le)] at hbig
      exact hA _ (by linarith [le_max_left (-A) B])
  choose Y₀ _ hY₀ using fun u₀ (hu₀ : u₀ ∈ Icc δ R) ↦ hex_Y u₀ hu₀
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun u₀ : Icc δ R ↦ Metric.ball (u₀ : ℝ) r) (fun _ ↦ Metric.isOpen_ball)
    fun u hu ↦ mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self hr⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨u₀, hu₀s, _⟩ := mem_iUnion₂.1 (hs ⟨hδR, le_rfl⟩); exact ⟨u₀, hu₀s⟩
  refine ⟨max 1 (s.sup' hs_ne fun u₀ ↦ Y₀ u₀.val u₀.property),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu y hy ↦ ?_⟩
  rw [hf_fourier u y]
  obtain ⟨u₀, hu₀s, hu_ball⟩ := mem_iUnion₂.1 (hs hu)
  have h1 := hY₀ u₀.val u₀.property y
    (((Finset.le_sup' (fun v : Icc δ R ↦ Y₀ v.val v.property) hu₀s).trans
      (le_max_right 1 _)).trans_lt hy)
  have h2 : ‖𝓕 (f u) (y / (2 * Real.pi)) - 𝓕 (f u₀.val) (y / (2 * Real.pi))‖ < η / 2 := by
    calc ‖𝓕 (f u) (y / (2 * Real.pi)) - 𝓕 (f u₀.val) (y / (2 * Real.pi))‖
        ≤ (M * (4 / δ ^ 2)) * |u - u₀.val| :=
          hL1_lip u hu u₀.val u₀.property (y / (2 * Real.pi))
      _ < C * r := by
          have hdist : |u - u₀.val| < r := by
            simpa [Real.dist_eq] using Metric.mem_ball.1 hu_ball
          have hMC : M * (4 / δ ^ 2) < C := by simp [C]
          nlinarith [hdist, hMC, abs_nonneg (u - u₀.val)]
      _ = η / 2 := by simp only [r]; field_simp [hC.ne']
  calc ‖𝓕 (f u) (y / (2 * Real.pi))‖
      = ‖(𝓕 (f u) (y / (2 * Real.pi)) - 𝓕 (f u₀.val) (y / (2 * Real.pi))) +
          𝓕 (f u₀.val) (y / (2 * Real.pi))‖ := by ring_nf
    _ ≤ ‖𝓕 (f u) (y / (2 * Real.pi)) - 𝓕 (f u₀.val) (y / (2 * Real.pi))‖ +
          ‖𝓕 (f u₀.val) (y / (2 * Real.pi))‖ := norm_add_le _ _
    _ < η := by linarith

private lemma norm_sub_add_mul_I_div_le {x c y : ℝ} (hy0 : 0 < |y|) (hxy : |x - c| ≤ |y|) :
    ‖(((x : ℂ) + (y : ℂ) * Complex.I) - (c : ℂ)) / (y : ℂ)‖ ≤ 2 := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_pos.1 hy0)
  rw [show (((x : ℂ) + (y : ℂ) * Complex.I) - (c : ℂ)) / (y : ℂ) =
      (((x - c) / y : ℝ) : ℂ) + Complex.I by push_cast; field_simp [hy_ne]; ring]
  calc ‖(((x - c) / y : ℝ) : ℂ) + Complex.I‖
      ≤ ‖(((x - c) / y : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
    _ = |x - c| / |y| + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Complex.norm_I]
    _ ≤ 1 + 1 := by gcongr; rwa [div_le_one hy0]
    _ = 2 := one_add_one_eq_two

/-- **Order on vertical lines** (Widder, Ch. II): if $\mu : \mathbb{R} \to \mathbb{C}$ has
locally bounded variation on $\mathbb{R}$ and its bilateral Laplace–Stieltjes transform $F(s)$
converges on $\{s \in \mathbb{C} : a < \mathrm{Re}\,s < b\}$, then on every compact horizontal
subinterval $[x_1, x_2] \subset (a, b)$ one has $F(x + i y) / y \to 0$ uniformly in
$x \in [x_1, x_2]$ as $|y| \to \infty$. -/
theorem tendsto_div_im_uniform_of_hasBilateralLaplaceOnStrip {μ : ℝ → ℂ} {a b : EReal}
    {F : ℂ → ℂ} (hμ : LocallyBoundedVariationOn μ univ)
    (hF : HasBilateralLaplaceOnStrip μ a b F) {x₁ x₂ : ℝ} (hx₁ : a < (x₁ : EReal))
    (hx₁₂ : x₁ ≤ x₂) (hx₂ : (x₂ : EReal) < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y > (0 : ℝ), ∀ x ∈ Icc x₁ x₂, ∀ y : ℝ, Y < |y| →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I) / (y : ℂ)‖ < ε := by
  obtain ⟨c₁, hc₁a, hc₁⟩ := exists_real_between_ereal_real hx₁
  obtain ⟨c₂, hc₂, hc₂b⟩ := exists_real_between_real_ereal hx₂
  obtain ⟨alphaP, gammaM, M₁, M₂, hα_meas, hγ_meas, hM₁0, hM₂0, hM₁, hM₂, hrepr⟩ :=
    halfLine_strip_representation hμ (hc₁.trans (hx₁₂.trans_lt hc₂))
      (hF.apply (by simpa using hc₁a)
        (by simpa using (EReal.coe_lt_coe (hc₁.trans_le hx₁₂)).trans hx₂))
      (hF.apply (by simpa using hx₁.trans (EReal.coe_lt_coe (hx₁₂.trans_lt hc₂)))
        (by simpa using hc₂b))
  obtain ⟨Y₁, _, hI₁⟩ := tendsto_integral_Ici_cexp_uniform_Icc hα_meas hM₁ hM₁0
    (sub_pos.2 hc₁) (sub_le_sub_right hx₁₂ c₁) (by positivity : 0 < ε / 4)
  obtain ⟨Y₂, _, hI₂⟩ := tendsto_integral_Ici_cexp_uniform_Icc hγ_meas hM₂ hM₂0
    (sub_pos.2 hc₂) (sub_le_sub_left hx₁₂ c₂) (by positivity : 0 < ε / 4)
  refine ⟨max (max Y₁ Y₂) (max 1 (c₂ - c₁)),
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_right _ _)), fun x hx y hy ↦ ?_⟩
  have hy_pos : 0 < |y| :=
    (lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_right _ _))).trans hy
  have hy_c : c₂ - c₁ < |y| :=
    ((le_max_right 1 (c₂ - c₁)).trans (le_max_right (max Y₁ Y₂) _)).trans_lt hy
  let s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hs1 : c₁ < s.re := by simpa [s] using hc₁.trans_le hx.1
  have hs2 : s.re < c₂ := by simpa [s] using hx.2.trans_lt hc₂
  have hFs : F s = (s - c₁) * (∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)) +
      (s - c₂) * (∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u)) :=
    (hF.apply (hc₁a.trans (EReal.coe_lt_coe hs1))
      ((EReal.coe_lt_coe hs2).trans hc₂b)).unique (hrepr s hs1 hs2)
  have h1_ratio : ‖(s - c₁) / (y : ℂ)‖ ≤ 2 := norm_sub_add_mul_I_div_le hy_pos (by
    rw [abs_of_nonneg (sub_nonneg.2 (hc₁.le.trans hx.1))]; linarith [hx.2.trans hc₂.le])
  have h2_ratio : ‖(s - c₂) / (y : ℂ)‖ ≤ 2 := norm_sub_add_mul_I_div_le hy_pos (by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hx.2.trans hc₂.le))]
    linarith [hc₁.le.trans hx.1])
  have hint1_bd : ‖∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)‖ < ε / 4 := by
    rw [show s - (c₁ : ℂ) = ((x - c₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I by
      simp only [s]; push_cast; ring]
    exact hI₁ (x - c₁) ⟨sub_le_sub_right hx.1 c₁, sub_le_sub_right hx.2 c₁⟩ y
      (((le_max_left Y₁ Y₂).trans (le_max_left _ _)).trans_lt hy)
  have hint2_bd : ‖∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u)‖ < ε / 4 := by
    rw [show (c₂ : ℂ) - s = ((c₂ - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by
      simp only [s]; push_cast; ring]
    exact hI₂ (c₂ - x) ⟨sub_le_sub_left hx.2 c₂, sub_le_sub_left hx.1 c₂⟩ (-y) (by
      rw [abs_neg]; exact ((le_max_right Y₁ Y₂).trans (le_max_left _ _)).trans_lt hy)
  change ‖F s / (y : ℂ)‖ < ε
  rw [hFs, add_div, mul_div_right_comm, mul_div_right_comm]
  calc ‖((s - c₁) / (y : ℂ)) * (∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)) +
          ((s - c₂) / (y : ℂ)) * (∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u))‖
      ≤ ‖(s - c₁) / (y : ℂ)‖ * ‖∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)‖ +
          ‖(s - c₂) / (y : ℂ)‖ * ‖∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ 2 * ‖∫ t in Ici (0 : ℝ), alphaP t * Complex.exp (-(s - c₁) * t)‖ +
          2 * ‖∫ u in Ici (0 : ℝ), gammaM u * Complex.exp (-(c₂ - s) * u)‖ := by gcongr
    _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
    _ = ε := by ring

end BilateralLaplace
