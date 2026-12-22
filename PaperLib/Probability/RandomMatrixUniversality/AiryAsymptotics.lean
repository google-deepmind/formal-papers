module

public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifted-Contour Airy Representation and Exponential Tail Asymptotics

This module establishes the shifted-contour Gaussian-damped integral representation of the real
Airy function `Real.airyAi` and its derivative `deriv Real.airyAi`, derives explicit
stretched-exponential right-tail bounds, proves half-line integrability, and identifies the real
Airy Christoffel--Darboux kernel `airyKernel` with the positive-shift integral
`∫_{u > 0} Ai(x + u) Ai(y + u) du`.

## Main declarations

* `ProbabilityTheory.twAiContourInt₁`: shifted-contour Airy integrand
  `exp (I * (t + σ * I) ^ 3 / 3 + I * x * (t + σ * I))`.
* `ProbabilityTheory.tw_ai_eq_contourInt₁`,
  `ProbabilityTheory.tw_dai_eq_contourInt₁`: contour integral identities for
  `Real.airyAi` and `deriv Real.airyAi` at every height `σ > 0`.
* `ProbabilityTheory.abs_airyAi_le_of_pos`, `ProbabilityTheory.tw_abs_ai_le_exp₁`,
  `ProbabilityTheory.tw_abs_dai_le_exp₁`: right-tail stretched-exponential decay bounds.
* `ProbabilityTheory.integrableOn_exp_neg_rpow_Ioi`,
  `ProbabilityTheory.tw_intOn_ai_Ioi`, `ProbabilityTheory.integrableOn_deriv_airyAi_Ioi`,
  `ProbabilityTheory.tw_re_aiKer_eq_int_Ioi₁`: half-line integrability and integral kernel
  representation of `airyKernel`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-! ### Elementary growth and Gaussian integrability helpers -/

private lemma pow_add_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) hm k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha k]
        · rw [max_eq_left h]; linarith [pow_nonneg hb k]

private lemma norm_ofReal_add_mul_I_le (t : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ ≤ |t| + σ :=
  (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_nonneg hσ])

private lemma tendsto_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ (a * u ^ 2) ^ k * Real.exp (-(a * u ^ 2))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ ↦ u ^ (2 * k) * Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
    have h := h1.const_mul ((a ^ k)⁻¹)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    rw [mul_pow, ← pow_mul, neg_mul]
    field_simp [pow_ne_zero k ha.ne']
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  omega

private lemma integrable_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-a * t ^ 2)) := by
  have hhalf : 0 < a / 2 := half_pos ha
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_pow_mul_exp_neg_mul_sq hhalf k)).2 1 zero_lt_one)
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ k * Real.exp (-(a / 2) * u ^ 2))
      (Icc 0 (max R 1)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ((integrable_exp_neg_mul_sq hhalf).const_mul (max M 1)).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : |t| ^ k * Real.exp (-(a / 2) * t ^ 2) ≤ max M 1 := by
    by_cases ht : |t| ≤ max R 1
    · have h1 := hM |t| ⟨abs_nonneg t, ht⟩
      rw [Real.norm_of_nonneg (by positivity), sq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have h1 := (hR |t| (le_trans (le_max_left R 1) (le_of_not_ge ht))).le
      rw [sq_abs] at h1
      exact h1.trans (le_max_right _ _)
  calc |t| ^ k * Real.exp (-a * t ^ 2)
      = |t| ^ k * Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ max M 1 * Real.exp (-(a / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma integrableOn_poly_exp_quad_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (c + r) ^ k * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hhalf : 0 < a / 2 := half_pos ha
  have h1 := (integrable_pow_mul_exp_neg_mul_sq hhalf k).integrableOn (s := Ioi 0)
  have h0 := (integrable_exp_neg_mul_sq hhalf).integrableOn (s := Ioi 0)
  have hdom : IntegrableOn (fun r : ℝ ↦
      Real.exp (b ^ 2 / (2 * a)) * (2 ^ k * (c ^ k + |r| ^ k) * Real.exp (-(a / 2) * r ^ 2)))
      (Ioi 0) :=
    ((((h0.const_mul (c ^ k)).add h1).const_mul (2 ^ k)).const_mul
      (Real.exp (b ^ 2 / (2 * a)))).congr (Eventually.of_forall fun r ↦ by
        simp only [Pi.add_apply]; ring)
  refine hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
  have hr0 : 0 ≤ r := hr.out.le
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (c + r) ^ k ≤ 2 ^ k * (c ^ k + |r| ^ k) := by
    rw [abs_of_nonneg hr0]; exact pow_add_le_two_pow hc hr0 k
  have hexp : Real.exp (-a * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
    have hid : -a * r ^ 2 + b * r =
        b ^ 2 / (2 * a) + -(a / 2) * r ^ 2 - (a / 2) * (r - b / a) ^ 2 := by
      field_simp [ha.ne']; ring
    linarith
  calc (c + r) ^ k * Real.exp (-a * r ^ 2 + b * r)
      ≤ (2 ^ k * (c ^ k + |r| ^ k)) * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = Real.exp (b ^ 2 / (2 * a)) * (2 ^ k * (c ^ k + |r| ^ k) * Real.exp (-(a / 2) * r ^ 2)) :=
        by ring

/-! ### Shifted-contour Airy integrand and basic properties -/

/-- Shifted-contour Airy integrand `exp (I * (t + σ * I) ^ 3 / 3 + I * x * (t + σ * I))`. -/
def twAiContourInt₁ (σ x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
    Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))

/-- Definitional expansion of `ProbabilityTheory.twAiContourInt₁`. -/
theorem tw_aiContourInt_def₁ (σ x t : ℝ) :
    twAiContourInt₁ σ x t =
      Complex.exp (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
        Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) := (rfl)

private lemma airyPhase_re (σ x t : ℝ) :
    (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
      Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)).re =
      -σ * t ^ 2 + σ ^ 3 / 3 - x * σ := by
  have h1 : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
      Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
      ((-σ * t ^ 2 + σ ^ 3 / 3 - x * σ : ℝ) : ℂ) +
      ((t ^ 3 / 3 + (x - σ ^ 2) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- Exact modulus of `twAiContourInt₁ σ x t`: Gaussian damping in `t` for `σ > 0`. -/
@[simp]
theorem norm_airyContourIntegrand (σ x t : ℝ) :
    ‖twAiContourInt₁ σ x t‖ = Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - x * σ) := by
  rw [tw_aiContourInt_def₁, Complex.norm_exp, airyPhase_re]

private lemma airyContourIntegrand_neg_t (σ x t : ℝ) :
    twAiContourInt₁ σ x (-t) = starRingEnd ℂ (twAiContourInt₁ σ x t) := by
  rw [tw_aiContourInt_def₁, tw_aiContourInt_def₁, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, map_ofNat]
  ring

private lemma continuous_airyContourIntegrand_t (σ x : ℝ) :
    Continuous (twAiContourInt₁ σ x) := by
  unfold twAiContourInt₁; fun_prop

private lemma integrable_poly_mul_airyContour {σ : ℝ} (hσ : 0 < σ) (x : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) + (σ : ℂ) * Complex.I) ^ k * twAiContourInt₁ σ x t) := by
  have hint : Integrable (fun t : ℝ ↦
      Real.exp (σ ^ 3 / 3 - x * σ) * (2 ^ k * (|t| ^ k + σ ^ k) * Real.exp (-σ * t ^ 2))) :=
    ((((integrable_pow_mul_exp_neg_mul_sq hσ k).add
      ((integrable_exp_neg_mul_sq hσ).const_mul (σ ^ k))).const_mul (2 ^ k)).const_mul
        (Real.exp (σ ^ 3 / 3 - x * σ))).congr (Eventually.of_forall fun t ↦ by
          simp only [Pi.add_apply]; ring)
  refine hint.mono' (((continuous_ofReal.add continuous_const).pow k |>.mul
    (continuous_airyContourIntegrand_t σ x)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_pow, norm_airyContourIntegrand]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_ofReal_add_mul_I_le t hσ.le) k).trans
    (pow_add_le_two_pow (abs_nonneg t) hσ.le k)
  have hexp : Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - x * σ) =
      Real.exp (σ ^ 3 / 3 - x * σ) * Real.exp (-σ * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  calc ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ ^ k *
        (Real.exp (σ ^ 3 / 3 - x * σ) * Real.exp (-σ * t ^ 2))
      ≤ 2 ^ k * (|t| ^ k + σ ^ k) * (Real.exp (σ ^ 3 / 3 - x * σ) * Real.exp (-σ * t ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (σ ^ 3 / 3 - x * σ) * (2 ^ k * (|t| ^ k + σ ^ k) * Real.exp (-σ * t ^ 2)) := by
        ring

private lemma integrable_airyContour {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (twAiContourInt₁ σ x) := by
  simpa using integrable_poly_mul_airyContour hσ x 0

private lemma hasDerivAt_airyContour_t (σ x t : ℝ) :
    HasDerivAt (twAiContourInt₁ σ x)
      (Complex.I * (((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 + (x : ℂ)) *
        twAiContourInt₁ σ x t) t := by
  unfold twAiContourInt₁
  have hz : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (σ : ℂ) * Complex.I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((σ : ℂ) * Complex.I)
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3)
      (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2) t :=
    (((hz.pow 3).const_mul Complex.I).div_const 3).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (x : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I))
      (Complex.I * (x : ℂ)) t := by
    simpa using hz.const_mul (Complex.I * (x : ℂ))
  refine ((h1.add h2).cexp).congr_deriv ?_
  simp only [Pi.add_apply]; ring

private lemma hasDerivAt_airyContour_sigma (σ x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ twAiContourInt₁ s x t)
      (Complex.I * (Complex.I * (((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 + (x : ℂ)) *
        twAiContourInt₁ σ x t)) σ := by
  unfold twAiContourInt₁
  have hz : HasDerivAt (fun s : ℝ ↦ (t : ℂ) + (s : ℂ) * Complex.I) Complex.I σ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const Complex.I).const_add (t : ℂ)
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((t : ℂ) + (s : ℂ) * Complex.I) ^ 3 / 3)
      (Complex.I * (3 * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 * Complex.I) / 3) σ :=
    ((hz.pow 3).const_mul Complex.I).div_const 3
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (x : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))
      (Complex.I * (x : ℂ) * Complex.I) σ := hz.const_mul (Complex.I * (x : ℂ))
  refine ((h1.add h2).cexp).congr_deriv ?_
  simp only [Pi.add_apply]; ring

private lemma integral_airyContour_indep_sigma {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x : ℝ) :
    ∫ t : ℝ, twAiContourInt₁ σ₁ x t = ∫ t : ℝ, twAiContourInt₁ σ₂ x t := by
  have hderiv : ∀ σ ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ ∫ t : ℝ, twAiContourInt₁ s x t) 0 σ := by
    intro σ hσ
    have hσ0 : 0 < σ := hσ
    have hδ : 0 < σ / 2 := half_pos hσ0
    let bound : ℝ → ℝ := fun t ↦
      Real.exp ((3 * σ / 2) ^ 3 / 3 + |x| * (3 * σ / 2)) *
        (4 * (|t| ^ 2 + (3 * σ / 2) ^ 2) + |x|) * Real.exp (-(σ / 2) * t ^ 2)
    have hbound_int : Integrable bound :=
      ((((integrable_pow_mul_exp_neg_mul_sq hδ 2).const_mul 4).add
        ((integrable_exp_neg_mul_sq hδ).const_mul
          (4 * (3 * σ / 2) ^ 2 + |x|))).const_mul
            (Real.exp ((3 * σ / 2) ^ 3 / 3 + |x| * (3 * σ / 2)))).congr
        (Eventually.of_forall fun t ↦ by simp only [bound, Pi.add_apply]; ring)
    have hF' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s t ↦ twAiContourInt₁ s x t)
      (F' := fun s t ↦ Complex.I * (Complex.I *
        (((t : ℂ) + (s : ℂ) * Complex.I) ^ 2 + (x : ℂ)) * twAiContourInt₁ s x t))
      (Metric.ball_mem_nhds σ hδ)
      (Eventually.of_forall fun s ↦ (continuous_airyContourIntegrand_t s x).aestronglyMeasurable)
      (integrable_airyContour hσ0 x)
      ((continuous_const.mul ((continuous_const.mul
        (((continuous_ofReal.add continuous_const).pow 2).add continuous_const)).mul
          (continuous_airyContourIntegrand_t σ x))).aestronglyMeasurable)
      (Eventually.of_forall fun t s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hs_lo : σ / 2 < s := by linarith
        have hs_hi : s < 3 * σ / 2 := by linarith
        have hs_pos : 0 < s := hδ.trans hs_lo
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
          norm_airyContourIntegrand]
        have htri1 : ‖((t : ℂ) + (s : ℂ) * Complex.I) ^ 2 + (x : ℂ)‖ ≤
            4 * (|t| ^ 2 + (3 * σ / 2) ^ 2) + |x| := by
          have hts : ‖(t : ℂ) + (s : ℂ) * Complex.I‖ ≤ |t| + 3 * σ / 2 :=
            (norm_ofReal_add_mul_I_le t hs_pos.le).trans (by linarith)
          calc ‖((t : ℂ) + (s : ℂ) * Complex.I) ^ 2 + (x : ℂ)‖
              ≤ ‖(t : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 + ‖(x : ℂ)‖ := by
                rw [← norm_pow]; exact norm_add_le _ _
            _ ≤ (|t| + 3 * σ / 2) ^ 2 + |x| := by
                rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
            _ ≤ 4 * (|t| ^ 2 + (3 * σ / 2) ^ 2) + |x| := by
                nlinarith [sq_nonneg (|t| - 3 * σ / 2)]
        have hexp : Real.exp (-s * t ^ 2 + s ^ 3 / 3 - x * s) ≤
            Real.exp ((3 * σ / 2) ^ 3 / 3 + |x| * (3 * σ / 2)) * Real.exp (-(σ / 2) * t ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hcub : s ^ 3 ≤ (3 * σ / 2) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_hi.le 3
          have hxs : -x * s ≤ |x| * (3 * σ / 2) := by
            calc -x * s ≤ |x| * s := by nlinarith [neg_le_abs x, hs_pos]
              _ ≤ |x| * (3 * σ / 2) := by nlinarith [abs_nonneg x]
          have hsq : -s * t ^ 2 ≤ -(σ / 2) * t ^ 2 := by nlinarith [sq_nonneg t]
          linarith
        calc ‖((t : ℂ) + (s : ℂ) * Complex.I) ^ 2 + (x : ℂ)‖ *
              Real.exp (-s * t ^ 2 + s ^ 3 / 3 - x * s)
            ≤ (4 * (|t| ^ 2 + (3 * σ / 2) ^ 2) + |x|) *
                (Real.exp ((3 * σ / 2) ^ 3 / 3 + |x| * (3 * σ / 2)) *
                  Real.exp (-(σ / 2) * t ^ 2)) :=
              mul_le_mul htri1 hexp (Real.exp_pos _).le (by positivity)
          _ = bound t := by dsimp [bound]; ring)
      hbound_int
      (Eventually.of_forall fun t s _ ↦ hasDerivAt_airyContour_sigma s x t)
    have hzero : ∫ t : ℝ, Complex.I * (Complex.I * (((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 +
        (x : ℂ)) * twAiContourInt₁ σ x t) = 0 := by
      rw [integral_const_mul]
      have hderiv_int : Integrable (fun t : ℝ ↦
          Complex.I * (((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 + (x : ℂ)) *
            twAiContourInt₁ σ x t) :=
        (((integrable_poly_mul_airyContour hσ0 x 2).add
          ((integrable_airyContour hσ0 x).const_mul (x : ℂ))).const_mul Complex.I).congr
          (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)
      rw [integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_airyContour_t σ x)
        hderiv_int (integrable_airyContour hσ0 x), mul_zero]
    rw [hzero] at hF'
    exact hF'.2
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun σ hσ ↦ (hderiv σ hσ).differentiableAt.differentiableWithinAt)
    (fun σ hσ ↦ (hderiv σ hσ).deriv) hσ₁ hσ₂

private lemma hasDerivAt_airyContour_x_mul_poly (σ x t : ℝ) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k *
        twAiContourInt₁ σ y t)
      ((Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ (k + 1) *
        twAiContourInt₁ σ x t) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ twAiContourInt₁ σ y t)
      (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * twAiContourInt₁ σ x t) x := by
    unfold twAiContourInt₁
    have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
        Complex.I * (y : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))
        (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) x := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).mul_const
        ((t : ℂ) + (σ : ℂ) * Complex.I)).const_add
          (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3)
    exact (h1.cexp).congr_deriv (by ring)
  exact (hx.const_mul ((Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k)).congr_deriv (by ring)

private lemma hasDerivAt_integral_airyContour_poly {σ : ℝ} (hσ : 0 < σ) (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k *
        twAiContourInt₁ σ y t)
      (∫ t : ℝ, (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ (k + 1) *
        twAiContourInt₁ σ x t) x := by
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (σ ^ 3 / 3 + (|x| + 1) * σ) *
      (2 ^ (k + 1) * (|t| ^ (k + 1) + σ ^ (k + 1)) * Real.exp (-σ * t ^ 2))
  have hbound_int : Integrable bound :=
    ((((integrable_pow_mul_exp_neg_mul_sq hσ (k + 1)).add
      ((integrable_exp_neg_mul_sq hσ).const_mul (σ ^ (k + 1)))).const_mul
        (2 ^ (k + 1))).const_mul (Real.exp (σ ^ 3 / 3 + (|x| + 1) * σ))).congr
      (Eventually.of_forall fun t ↦ by simp only [bound, Pi.add_apply]; ring)
  have hint_k : Integrable (fun t : ℝ ↦
      (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k * twAiContourInt₁ σ x t) := by
    simpa [mul_pow, mul_assoc] using (integrable_poly_mul_airyContour hσ x k).const_mul
      (Complex.I ^ k)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y ↦
      (((continuous_const.mul (continuous_ofReal.add continuous_const)).pow k).mul
        (continuous_airyContourIntegrand_t σ y)).aestronglyMeasurable)
    hint_k
    ((((continuous_const.mul (continuous_ofReal.add continuous_const)).pow (k + 1)).mul
      (continuous_airyContourIntegrand_t σ x)).aestronglyMeasurable)
    (Eventually.of_forall fun t y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_abs : |y| ≤ |x| + 1 := by
        calc |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := by linarith
          _ = |x| + 1 := by ring
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, norm_airyContourIntegrand]
      have h1 := (pow_le_pow_left₀ (norm_nonneg _)
        (norm_ofReal_add_mul_I_le t hσ.le) (k + 1)).trans
          (pow_add_le_two_pow (abs_nonneg t) hσ.le (k + 1))
      have hexp : Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - y * σ) ≤
          Real.exp (σ ^ 3 / 3 + (|x| + 1) * σ) * Real.exp (-σ * t ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs y, hσ])
      calc ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ ^ (k + 1) * Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - y * σ)
          ≤ 2 ^ (k + 1) * (|t| ^ (k + 1) + σ ^ (k + 1)) *
              (Real.exp (σ ^ 3 / 3 + (|x| + 1) * σ) * Real.exp (-σ * t ^ 2)) :=
            mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
        _ = bound t := by dsimp [bound]; ring)
    hbound_int
    (Eventually.of_forall fun t y _ ↦ hasDerivAt_airyContour_x_mul_poly σ y t k)).2

private def airyContourFn (x : ℝ) : ℝ :=
  ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ, twAiContourInt₁ 1 x t).re

private lemma hasDerivAt_airyContourFn (x : ℝ) :
    HasDerivAt airyContourFn
      (((2 * Real.pi)⁻¹ : ℝ) *
        (∫ t : ℝ, Complex.I * ((t : ℂ) + Complex.I) * twAiContourInt₁ 1 x t).re) x := by
  have h := hasDerivAt_integral_airyContour_poly zero_lt_one x 0
  simp only [pow_zero, one_mul, zero_add, pow_one, Complex.ofReal_one] at h
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul ((2 * Real.pi)⁻¹ : ℝ)

private lemma hasDerivAt_deriv_airyContourFn (x : ℝ) :
    HasDerivAt (deriv airyContourFn) (x * airyContourFn x) x := by
  have hderiv_eq : deriv airyContourFn = fun y : ℝ ↦
      ((2 * Real.pi)⁻¹ : ℝ) *
        (∫ t : ℝ, Complex.I * ((t : ℂ) + Complex.I) * twAiContourInt₁ 1 y t).re :=
    funext fun y ↦ (hasDerivAt_airyContourFn y).deriv
  rw [hderiv_eq]
  have h := hasDerivAt_integral_airyContour_poly zero_lt_one x 1
  simp only [pow_one, Complex.ofReal_one, one_mul] at h
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul
    ((2 * Real.pi)⁻¹ : ℝ)).congr_deriv ?_
  have ha := integrable_poly_mul_airyContour zero_lt_one x 2
  have hb := (integrable_airyContour zero_lt_one x).const_mul (x : ℂ)
  simp only [Complex.ofReal_one, one_mul] at ha
  have hderiv_int : Integrable (fun t : ℝ ↦
      Complex.I * (((t : ℂ) + Complex.I) ^ 2 + (x : ℂ)) * twAiContourInt₁ 1 x t) :=
    ((ha.add hb).const_mul Complex.I).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
    (by simpa [Complex.ofReal_one] using hasDerivAt_airyContour_t 1 x)
    hderiv_int (integrable_airyContour zero_lt_one x)
  have hmul : ∫ t : ℝ, (((t : ℂ) + Complex.I) ^ 2 + (x : ℂ)) * twAiContourInt₁ 1 x t = 0 := by
    have h1 : Complex.I * ∫ t : ℝ, (((t : ℂ) + Complex.I) ^ 2 + (x : ℂ)) *
        twAiContourInt₁ 1 x t = 0 := by
      rw [← integral_const_mul]; simpa only [mul_assoc] using hzero
    exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  have hadd : (∫ t : ℝ, ((t : ℂ) + Complex.I) ^ 2 * twAiContourInt₁ 1 x t) +
      (x : ℂ) * (∫ t : ℝ, twAiContourInt₁ 1 x t) = 0 := by
    rw [← integral_const_mul, ← integral_add ha hb]; simpa only [add_mul] using hmul
  have hsplit : ∫ t : ℝ, (Complex.I * ((t : ℂ) + Complex.I)) ^ 2 * twAiContourInt₁ 1 x t =
      (x : ℂ) * ∫ t : ℝ, twAiContourInt₁ 1 x t := by
    have hsq : ∫ t : ℝ, (Complex.I * ((t : ℂ) + Complex.I)) ^ 2 * twAiContourInt₁ 1 x t =
        -(∫ t : ℝ, ((t : ℂ) + Complex.I) ^ 2 * twAiContourInt₁ 1 x t) := by
      rw [← integral_neg]; congr 1; ext t; rw [mul_pow, Complex.I_sq]; ring
    rw [hsq]; linear_combination -hadd
  rw [Complex.reCLM_apply, hsplit, Complex.re_ofReal_mul]
  dsimp [airyContourFn]; ring

/-! ### Exact values at `x = 0` via ray rotation `z(θ, r) = i σ + r e^{i θ}` -/

private def airyRayIntegrand (k : ℕ) (σ θ r : ℝ) : ℂ :=
  (Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ k *
    Complex.exp (Complex.I *
      ((σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3) *
    Complex.exp ((θ : ℂ) * Complex.I)

private lemma airyRayPhase_re (σ θ r : ℝ) :
    (Complex.I * ((σ : ℂ) * Complex.I +
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3).re =
      -(r ^ 3 / 3) * Real.sin (3 * θ) - σ * r ^ 2 * Real.cos (2 * θ) +
        σ ^ 2 * r * Real.sin θ + σ ^ 3 / 3 := by
  have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he3 : Complex.exp ((θ : ℂ) * Complex.I) ^ 3 =
      (Real.cos (3 * θ) : ℂ) + (Real.sin (3 * θ) : ℂ) * Complex.I := by
    rw [← Complex.exp_natCast_mul,
      show ((3 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((3 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp : Complex.I * ((σ : ℂ) * Complex.I +
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3 =
      Complex.I * (r : ℂ) ^ 3 * Complex.exp ((θ : ℂ) * Complex.I) ^ 3 / 3 -
      (σ : ℂ) * (r : ℂ) ^ 2 * Complex.exp ((θ : ℂ) * Complex.I) ^ 2 -
      Complex.I * (σ : ℂ) ^ 2 * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (σ : ℂ) ^ 3 / 3 := by
    ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring
  rw [hexp, he3, he2, he1]
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_airyRayIntegrand (k : ℕ) (σ θ r : ℝ) :
    ‖airyRayIntegrand k σ θ r‖ =
      ‖(σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ k *
        Real.exp (-(r ^ 3 / 3) * Real.sin (3 * θ) - σ * r ^ 2 * Real.cos (2 * θ) +
          σ ^ 2 * r * Real.sin θ + σ ^ 3 / 3) := by
  unfold airyRayIntegrand
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
    Complex.norm_exp_ofReal_mul_I, mul_one, airyRayPhase_re]

private lemma norm_ray_z_le {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ σ + r :=
  (norm_add_le _ _).trans_eq (by
    simp [Complex.norm_real, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hσ, abs_of_nonneg hr])

private lemma norm_airyRayIntegrand_le_gauss (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 6) {r : ℝ} (hr : 0 ≤ r) :
    ‖airyRayIntegrand k σ θ r‖ ≤
      (σ + r) ^ k * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r + σ ^ 3 / 3) := by
  rw [norm_airyRayIntegrand]
  have hpi := Real.pi_pos
  have hsin3 : 0 ≤ Real.sin (3 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos2 : 1 / 2 ≤ Real.cos (2 * θ) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (show 2 * θ ≤ Real.pi / 3 by linarith)
    simpa [Real.cos_pi_div_three] using h
  have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hexp : -(r ^ 3 / 3) * Real.sin (3 * θ) - σ * r ^ 2 * Real.cos (2 * θ) +
      σ ^ 2 * r * Real.sin θ + σ ^ 3 / 3 ≤ -(σ / 2) * r ^ 2 + σ ^ 2 * r + σ ^ 3 / 3 := by
    have h1 : 0 ≤ r ^ 3 / 3 * Real.sin (3 * θ) := by positivity
    have h2 : (σ / 2) * r ^ 2 ≤ σ * r ^ 2 * Real.cos (2 * θ) := by
      have : 0 ≤ σ * r ^ 2 := by positivity
      nlinarith
    have h3 : σ ^ 2 * r * Real.sin θ ≤ σ ^ 2 * r := by
      have : 0 ≤ σ ^ 2 * r := by positivity
      nlinarith
    linarith
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ray_z_le hσ.le θ hr) k)
    (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)

private def airyRayDerivBody (k : ℕ) (σ θ r : ℝ) : ℂ :=
  let e := Complex.exp ((θ : ℂ) * Complex.I)
  let z := (σ : ℂ) * Complex.I + (r : ℂ) * e
  ((k : ℂ) * (Complex.I * z) ^ (k - 1) * (Complex.I * (r : ℂ) * e) +
    (Complex.I * z) ^ k * (Complex.I * z ^ 2 * (r : ℂ) * e + 1)) *
    Complex.exp (Complex.I * z ^ 3 / 3) * e

private lemma hasDerivAt_airyRay_theta (k : ℕ) (σ θ r : ℝ) :
    HasDerivAt (fun α : ℝ ↦ airyRayIntegrand k σ α r)
      (Complex.I * airyRayDerivBody k σ θ r) θ := by
  unfold airyRayIntegrand airyRayDerivBody
  set e : ℝ → ℂ := fun α ↦ Complex.exp ((α : ℂ) * Complex.I)
  have he : HasDerivAt e (Complex.I * e θ) θ :=
    (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp).congr_deriv (by
      simp [e]; ring)
  set z : ℝ → ℂ := fun α ↦ (σ : ℂ) * Complex.I + (r : ℂ) * e α
  have hz : HasDerivAt z (Complex.I * (r : ℂ) * e θ) θ :=
    ((he.const_mul (r : ℂ)).const_add ((σ : ℂ) * Complex.I)).congr_deriv (by ring)
  have hp := (hz.const_mul Complex.I).pow k
  have hex := (((hz.pow 3).const_mul Complex.I).div_const 3).cexp
  exact ((hp.mul hex).mul he).congr_deriv (by simp [z, e]; ring)

private lemma hasDerivAt_r_mul_airyRay (k : ℕ) (σ θ r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) * airyRayIntegrand k σ θ u)
      (airyRayDerivBody k σ θ r) r := by
  unfold airyRayIntegrand airyRayDerivBody
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set z : ℝ → ℂ := fun u ↦ (σ : ℂ) * Complex.I + (u : ℂ) * e
  have hz : HasDerivAt z e r := by
    simpa [z] using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e).const_add
      ((σ : ℂ) * Complex.I)
  have hp := (hz.const_mul Complex.I).pow k
  have hex := (((hz.pow 3).const_mul Complex.I).div_const 3).cexp
  exact ((Complex.ofRealCLM.hasDerivAt (x := r)).mul ((hp.mul hex).mul_const e)).congr_deriv
    (by simp [z, e]; ring)

private lemma integral_airyRay_zero_eq_pi_div_six (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ 0 r =
      ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 6) r := by
  let bound : ℝ → ℝ := fun r ↦
    Real.exp (σ ^ 3 / 3) *
      ((k : ℝ) * (σ + r) ^ (k - 1 + 1) + (σ + r) ^ (k + 3) + (σ + r) ^ k) *
      Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have i1 := integrableOn_poly_exp_quad_Ioi (half_pos hσ) (σ ^ 2) hσ.le (k - 1 + 1)
    have i2 := integrableOn_poly_exp_quad_Ioi (half_pos hσ) (σ ^ 2) hσ.le (k + 3)
    have i3 := integrableOn_poly_exp_quad_Ioi (half_pos hσ) (σ ^ 2) hσ.le k
    exact (((i1.const_mul (k : ℝ)).add (i2.add i3)).const_mul (Real.exp (σ ^ 3 / 3))).congr
      (Eventually.of_forall fun r ↦ by simp only [bound, Pi.add_apply]; ring)
  have hG_bound : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 6), ∀ r : ℝ, 0 ≤ r →
      ‖airyRayDerivBody k σ θ r‖ ≤ bound r := by
    intro θ hθ r hr
    have hE : ‖Complex.exp (Complex.I *
        ((σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 3 / 3)‖ ≤
        Real.exp (σ ^ 3 / 3) * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r) := by
      have h0 := norm_airyRayIntegrand_le_gauss 0 hσ hθ.1 hθ.2 hr
      rw [norm_airyRayIntegrand, pow_zero, one_mul, pow_zero, one_mul] at h0
      rw [Complex.norm_exp, airyRayPhase_re]
      exact h0.trans_eq (by rw [add_comm _ (σ ^ 3 / 3), Real.exp_add])
    have hz := norm_ray_z_le hσ.le θ hr
    have hrs : r ≤ σ + r := by linarith
    unfold airyRayDerivBody
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfac : ‖(k : ℂ) * (Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I))) ^ (k - 1) *
        (Complex.I * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      (Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ k *
        (Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 *
          (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1)‖ ≤
        (k : ℝ) * (σ + r) ^ (k - 1 + 1) + (σ + r) ^ (k + 3) + (σ + r) ^ k := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      have h1 : (k : ℝ) * ‖(σ : ℂ) * Complex.I + (r : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (k - 1) * r ≤
          (k : ℝ) * (σ + r) ^ (k - 1 + 1) := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hz (k - 1)) (Nat.cast_nonneg k))
          hrs hr (by positivity)
      have h2 : ‖Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 * (r : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ≤ (σ + r) ^ 3 + 1 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_one]
        have : ‖(σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 * r ≤
            (σ + r) ^ 2 * (σ + r) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) hrs hr (by positivity)
        linarith [show (σ + r) ^ 2 * (σ + r) = (σ + r) ^ 3 by ring]
      have h3 : ‖(σ : ℂ) * Complex.I + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ k *
          ‖Complex.I * ((σ : ℂ) * Complex.I + (r : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 * (r : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ≤ (σ + r) ^ (k + 3) + (σ + r) ^ k := by
        have hm := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) h2 (norm_nonneg _)
          (by positivity)
        exact hm.trans_eq (by rw [mul_add, ← pow_add, mul_one])
      linarith
    calc _ ≤ ((k : ℝ) * (σ + r) ^ (k - 1 + 1) + (σ + r) ^ (k + 3) + (σ + r) ^ k) *
          (Real.exp (σ ^ 3 / 3) * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r)) :=
        mul_le_mul hfac hE (norm_nonneg _) (by positivity)
      _ = bound r := by dsimp [bound]; ring
  have hG_zero : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 6),
      ∫ r in Ioi (0 : ℝ), airyRayDerivBody k σ θ r = 0 := by
    intro θ hθ
    have hG_int : IntegrableOn (airyRayDerivBody k σ θ) (Ioi 0) :=
      hbound_int.mono' (by unfold airyRayDerivBody; fun_prop)
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ hG_bound θ hθ r hr.out.le)
    have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * airyRayIntegrand k σ θ r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_pow_mul_exp_neg_mul_sq (by positivity : 0 < σ / 4) (k + 1)).const_mul
          (2 ^ (k + 1) * Real.exp (σ ^ 3 + σ ^ 3 / 3)))
      filter_upwards [eventually_ge_atTop (max σ 0)] with r hr
      have hr0 : 0 ≤ r := le_trans (le_max_right _ _) hr
      have hrσ : σ ≤ r := le_trans (le_max_left _ _) hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have h1 := norm_airyRayIntegrand_le_gauss k hσ hθ.1 hθ.2 hr0
      have hp : (σ + r) ^ (k + 1) ≤ (2 * r) ^ (k + 1) := by gcongr; linarith
      have he : Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r + σ ^ 3 / 3) ≤
          Real.exp (σ ^ 3 + σ ^ 3 / 3) * Real.exp (-(σ / 4) * r ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 2 * σ)])
      calc r * ‖airyRayIntegrand k σ θ r‖
          ≤ (σ + r) * ((σ + r) ^ k * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r + σ ^ 3 / 3)) :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
        _ = (σ + r) ^ (k + 1) * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r + σ ^ 3 / 3) := by ring
        _ ≤ (2 * r) ^ (k + 1) * (Real.exp (σ ^ 3 + σ ^ 3 / 3) * Real.exp (-(σ / 4) * r ^ 2)) :=
            mul_le_mul hp he (Real.exp_pos _).le (by positivity)
        _ = 2 ^ (k + 1) * Real.exp (σ ^ 3 + σ ^ 3 / 3) *
              (r ^ (k + 1) * Real.exp (-(σ / 4 * r ^ 2))) := by rw [mul_pow, ← neg_mul]; ring
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun r _ ↦ hasDerivAt_r_mul_airyRay k σ θ r) hG_int htend
  have hF_dom : IntegrableOn (fun r : ℝ ↦
      Real.exp (σ ^ 3 / 3) * ((σ + r) ^ k * Real.exp (-(σ / 2) * r ^ 2 + σ ^ 2 * r))) (Ioi 0) :=
    (integrableOn_poly_exp_quad_Ioi (half_pos hσ) (σ ^ 2) hσ.le k).const_mul (Real.exp (σ ^ 3 / 3))
  have hF_int : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 6), IntegrableOn (airyRayIntegrand k σ θ) (Ioi 0) :=
    fun θ hθ ↦ hF_dom.mono' (by unfold airyRayIntegrand; fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
        (norm_airyRayIntegrand_le_gauss k hσ hθ.1 hθ.2 hr.out.le).trans_eq (by
          rw [Real.exp_add]; ring))
  have hcont : ContinuousOn (fun θ : ℝ ↦ ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ θ r)
      (Icc 0 (Real.pi / 6)) :=
    continuousOn_of_dominated
      (fun θ _ ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous (airyRayIntegrand k σ θ)).aestronglyMeasurable)
      (fun θ hθ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
        (norm_airyRayIntegrand_le_gauss k hσ hθ.1 hθ.2 hr.out.le).trans_eq (by
          rw [Real.exp_add]; ring))
      hF_dom (ae_of_all _ fun r ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous (fun θ ↦ airyRayIntegrand k σ θ r)).continuousOn)
  have hderiv_Ioo : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 6),
      HasDerivAt (fun α : ℝ ↦ ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ α r) 0 θ := by
    intro θ hθ
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun α r ↦ airyRayIntegrand k σ α r)
      (F' := fun α r ↦ Complex.I * airyRayDerivBody k σ α r)
      (isOpen_Ioo.mem_nhds hθ)
      (Eventually.of_forall fun α ↦ (by unfold airyRayIntegrand; fun_prop :
        Continuous (airyRayIntegrand k σ α)).aestronglyMeasurable)
      (hF_int θ ⟨hθ.1.le, hθ.2.le⟩)
      ((by unfold airyRayDerivBody; fun_prop :
        Continuous (fun r ↦ Complex.I * airyRayDerivBody k σ θ r)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr α hα ↦ by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hG_bound α ⟨hα.1.le, hα.2.le⟩ r hr.out.le)
      hbound_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun r _ α _ ↦ hasDerivAt_airyRay_theta k σ α r)
    rw [integral_const_mul, hG_zero θ ⟨hθ.1.le, hθ.2.le⟩, mul_zero] at hd
    exact hd.2
  have hconst_Ioo : ∀ θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 6), ∀ θ₂ ∈ Ioo (0 : ℝ) (Real.pi / 6),
      (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ θ₁ r) =
        ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ θ₂ r :=
    fun θ₁ h1 θ₂ h2 ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun θ hθ ↦ (hderiv_Ioo θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ (hderiv_Ioo θ hθ).deriv) h1 h2
  have hmid : Real.pi / 12 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hleft : (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ 0 r) =
      ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 12) r := by
    have ht1 := (hcont 0 (left_mem_Icc.mpr (by positivity))).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have ht2 : Tendsto (fun θ : ℝ ↦ ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ θ r)
        (𝓝[Ioo 0 (Real.pi / 6)] 0)
        (𝓝 (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 12) r)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun θ hθ ↦
        (hconst_Ioo θ hθ (Real.pi / 12) hmid).symm)
    have hne : (𝓝[Ioo (0 : ℝ) (Real.pi / 6)] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 6)]
        exact left_mem_Icc.mpr (by positivity))
    exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne ht1 ht2
  have hright : (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 6) r) =
      ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 12) r := by
    have ht1 := (hcont (Real.pi / 6) (right_mem_Icc.mpr (by positivity))).mono_left
      (nhdsWithin_mono (Real.pi / 6) Ioo_subset_Icc_self)
    have ht2 : Tendsto (fun θ : ℝ ↦ ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ θ r)
        (𝓝[Ioo 0 (Real.pi / 6)] (Real.pi / 6))
        (𝓝 (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 12) r)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun θ hθ ↦
        (hconst_Ioo θ hθ (Real.pi / 12) hmid).symm)
    have hne : (𝓝[Ioo (0 : ℝ) (Real.pi / 6)] (Real.pi / 6)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 6)]
        exact right_mem_Icc.mpr (by positivity))
    exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne ht1 ht2
  exact hleft.trans hright.symm

private lemma tendsto_integral_airyRay_pi_div_six (k : ℕ) :
    Tendsto (fun σ : ℝ ↦ ∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ (Real.pi / 6) r)
      (𝓝[>] 0)
      (𝓝 ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ k *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ))) := by
  have hlim_val :
      (Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ k *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) =
      ∫ r in Ioi (0 : ℝ),
        (Complex.I * ((r : ℂ) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I))) ^ k *
          Complex.exp (-(r ^ 3 / 3 : ℂ)) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) := by
    rw [show ((∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) =
        ∫ r in Ioi (0 : ℝ), ((r ^ k * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) from integral_ofReal.symm,
      ← integral_const_mul]
    congr 1; ext r; push_cast [Complex.ofReal_exp]; ring
  rw [hlim_val]
  let bound : ℝ → ℝ := fun r ↦ (1 + r) ^ k * Real.exp (-(r ^ 3 / 3) + r / 2 + 1 / 3)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ ↦
        Real.exp (4 / 3) * ((1 + r) ^ k * Real.exp (-(1 / 3) * r ^ 2 + (1 / 2) * r))) (Ioi 0) :=
      (integrableOn_poly_exp_quad_Ioi (a := 1 / 3) (by positivity) (1 / 2) zero_le_one k).const_mul
        (Real.exp (4 / 3))
    refine hdom.mono' (by dsimp [bound]; fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    have hr0 : 0 ≤ r := hr.out.le
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp [bound]
    rw [← mul_assoc, mul_comm (Real.exp (4 / 3)), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    by_cases hr1 : r ≤ 1
    · have : r ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ r ^ 3 := by positivity
      linarith
    · have : r ^ 2 ≤ r ^ 3 := by nlinarith
      linarith
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun σ ↦ (by unfold airyRayIntegrand; fun_prop :
      Continuous (airyRayIntegrand k σ (Real.pi / 6))).aestronglyMeasurable)
    ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.out.le
    rw [norm_airyRayIntegrand]
    have hz : ‖(σ : ℂ) * Complex.I +
        (r : ℂ) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)‖ ≤ 1 + r :=
      (norm_ray_z_le hσ.1.le (Real.pi / 6) hr0).trans (by linarith [hσ.2])
    have hsin3 : Real.sin (3 * (Real.pi / 6)) = 1 := by
      rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos2 : Real.cos (2 * (Real.pi / 6)) = 1 / 2 := by
      rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [hsin3, hcos2, Real.sin_pi_div_six]
    have hexp : -(r ^ 3 / 3) * 1 - σ * r ^ 2 * (1 / 2) + σ ^ 2 * r * (1 / 2) + σ ^ 3 / 3 ≤
        -(r ^ 3 / 3) + r / 2 + 1 / 3 := by
      have h1 : 0 ≤ σ * r ^ 2 * (1 / 2) :=
        mul_nonneg (mul_nonneg hσ.1.le (sq_nonneg r)) (by norm_num)
      have h2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
      have h3 : σ ^ 3 ≤ 1 := by nlinarith [hσ.1, hσ.2]
      nlinarith
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) (Real.exp_le_exp.mpr hexp)
      (Real.exp_pos _).le (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦ ?_
    have h0 : Tendsto (fun σ : ℝ ↦ airyRayIntegrand k σ (Real.pi / 6) r) (𝓝[>] 0)
        (𝓝 (airyRayIntegrand k 0 (Real.pi / 6) r)) := by
      have hc : Continuous (fun σ : ℝ ↦ airyRayIntegrand k σ (Real.pi / 6) r) := by
        unfold airyRayIntegrand; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval : airyRayIntegrand k 0 (Real.pi / 6) r =
        (Complex.I * ((r : ℂ) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I))) ^ k *
          Complex.exp (-(r ^ 3 / 3 : ℂ)) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) := by
      unfold airyRayIntegrand
      have h3 : Complex.I * ((0 : ℂ) * Complex.I + (r : ℂ) *
          Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 3 / 3 = -(r ^ 3 / 3 : ℂ) := by
        rw [zero_mul, zero_add, mul_pow, ← Complex.exp_natCast_mul,
          show ((3 : ℕ) : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring_nf; simp [Complex.I_sq]; ring
      rw [Complex.ofReal_zero, h3, zero_mul, zero_add]
    rwa [hval] at h0

private lemma integral_r_pow_exp_neg_cube_div_three (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) =
      (3 : ℝ) ^ (((k : ℝ) - 2) / 3) * Real.Gamma (((k : ℝ) + 1) / 3) := by
  have hGamma := Real.Gamma_eq_integral (show (0 : ℝ) < ((k : ℝ) + 1) / 3 by positivity)
  have hscale : ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 3 / 3)) =
      (3 : ℝ) ^ (((k : ℝ) + 1) / 3) * ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-y ^ 3) := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have h := integral_comp_mul_left_Ioi (fun r : ℝ ↦ r ^ k * Real.exp (-(r ^ 3 / 3))) (0 : ℝ) hpos
    rw [mul_zero] at h
    have hr : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h1 : ∀ y : ℝ, ((3 : ℝ) ^ ((1 : ℝ) / 3) * y) ^ k *
        Real.exp (-(((3 : ℝ) ^ ((1 : ℝ) / 3) * y) ^ 3 / 3)) =
        (3 : ℝ) ^ ((k : ℝ) / 3) * (y ^ k * Real.exp (-y ^ 3)) := fun y ↦ by
      rw [mul_pow, mul_pow, hr, mul_div_cancel_left₀ _ three_ne_zero,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    simp_rw [h1, integral_const_mul] at h
    have h2 := congrArg ((3 : ℝ) ^ ((1 : ℝ) / 3) * ·) h
    simp only [smul_eq_mul] at h2
    rw [mul_inv_cancel_left₀ hpos.ne'] at h2
    rw [← h2, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hpow_int : ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-y ^ 3) =
      (3 : ℝ)⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((((k : ℝ) + 1) / 3) - 1) := by
    have h := integral_comp_rpow_Ioi
      (fun u : ℝ ↦ Real.exp (-u) * u ^ ((((k : ℝ) + 1) / 3) - 1)) (p := 3) (by norm_num)
    have hcongr : ∫ y in Ioi (0 : ℝ),
        (|(3 : ℝ)| * y ^ ((3 : ℝ) - 1)) • (Real.exp (-y ^ (3 : ℝ)) *
          (y ^ (3 : ℝ)) ^ ((((k : ℝ) + 1) / 3) - 1)) =
        (3 : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-y ^ 3) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hy
      rw [abs_of_pos three_pos, smul_eq_mul, ← Real.rpow_mul hy0.le,
        show (3 : ℝ) * (((k : ℝ) + 1) / 3 - 1) = (k : ℝ) - 2 by ring,
        show (3 : ℝ) - 1 = 2 by norm_num]
      have hy2 : y ^ (2 : ℝ) * y ^ ((k : ℝ) - 2) = y ^ k := by
        rw [← Real.rpow_add hy0, show (2 : ℝ) + ((k : ℝ) - 2) = (k : ℝ) by ring, Real.rpow_natCast]
      have hy3 : y ^ (3 : ℝ) = y ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hy3]
      calc 3 * y ^ (2 : ℝ) * (Real.exp (-y ^ 3) * y ^ ((k : ℝ) - 2))
          = 3 * (y ^ (2 : ℝ) * y ^ ((k : ℝ) - 2) * Real.exp (-y ^ 3)) := by ring
        _ = 3 * (y ^ k * Real.exp (-y ^ 3)) := by rw [hy2]
    rw [hcongr] at h
    linarith
  rw [hscale, hpow_int, ← hGamma, ← mul_assoc, ← Real.rpow_neg_one 3, ← Real.rpow_add (by norm_num)]
  congr 2; ring

private lemma integral_airyContour_zero_eq_two_re_ray (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k *
        twAiContourInt₁ σ 0 t).re =
      2 * (∫ r in Ioi (0 : ℝ), airyRayIntegrand k σ 0 r).re := by
  let f : ℝ → ℂ := fun t ↦ (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)) ^ k *
    twAiContourInt₁ σ 0 t
  have hf_int : Integrable f := by
    simpa [f, mul_pow, mul_assoc] using (integrable_poly_mul_airyContour hσ 0 k).const_mul
      (Complex.I ^ k)
  have hf_neg : ∀ t : ℝ, f (-t) = starRingEnd ℂ (f t) := fun t ↦ by
    dsimp [f]
    rw [airyContourIntegrand_neg_t, map_mul, map_pow, map_mul, Complex.conj_I, map_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_neg]
    congr 1; congr 1; ring
  have hsplit : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), f t) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn
      hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ t in Iic (0 : ℝ), f t = starRingEnd ℂ (∫ t in Ioi (0 : ℝ), f t) := by
    have h1 : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f (-t) := by
      have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
      simpa only [neg_zero] using h.symm
    rw [h1]; simp_rw [hf_neg]; exact integral_conj
  have hray : ∀ r : ℝ, f r = airyRayIntegrand k σ 0 r := fun r ↦ by
    dsimp [f]; unfold airyRayIntegrand twAiContourInt₁
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero, mul_zero]
    rw [add_comm (r : ℂ) ((σ : ℂ) * Complex.I)]
  rw [hsplit, hneg, Complex.add_re, Complex.conj_re, ← two_mul]
  congr 1
  exact congrArg Complex.re (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hray r)

private lemma airyContourFn_zero : airyContourFn 0 = Real.airyAi 0 := by
  have hconst : ∀ σ : ℝ, 0 < σ →
      airyContourFn 0 =
        (Real.pi⁻¹ : ℝ) * (∫ r in Ioi (0 : ℝ), airyRayIntegrand 0 σ (Real.pi / 6) r).re := by
    intro σ hσ
    dsimp [airyContourFn]
    rw [integral_airyContour_indep_sigma zero_lt_one hσ 0]
    have h2 := integral_airyContour_zero_eq_two_re_ray 0 hσ
    simp only [pow_zero, one_mul] at h2
    rw [h2, integral_airyRay_zero_eq_pi_div_six 0 hσ]; ring
  have htend : Tendsto (fun σ : ℝ ↦ (Real.pi⁻¹ : ℝ) *
      (∫ r in Ioi (0 : ℝ), airyRayIntegrand 0 σ (Real.pi / 6) r).re) (𝓝[>] 0)
      (𝓝 ((Real.pi⁻¹ : ℝ) * ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 0 *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ 0 * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)).re)) :=
    ((Complex.continuous_re.tendsto _).comp (tendsto_integral_airyRay_pi_div_six 0)).const_mul _
  have hconst_tend : Tendsto (fun σ : ℝ ↦ (Real.pi⁻¹ : ℝ) *
      (∫ r in Ioi (0 : ℝ), airyRayIntegrand 0 σ (Real.pi / 6) r).re) (𝓝[>] 0)
      (𝓝 (airyContourFn 0)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ hconst σ hσ)
  have heq : airyContourFn 0 = (Real.pi⁻¹ : ℝ) *
      ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 0 *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ 0 * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)).re :=
    tendsto_nhds_unique hconst_tend htend
  rw [heq, pow_zero, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six,
    integral_r_pow_exp_neg_cube_div_three 0, Real.airyAi_zero]
  simp only [Nat.cast_zero, zero_sub, zero_add]
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at href
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hG1 : Real.Gamma (1 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by
    field_simp [hG2, hs3] at href ⊢; linarith
  rw [hG1, show (-2 : ℝ) / 3 = -2 / 3 by ring]
  field_simp [Real.pi_ne_zero, hG2, hs3]

private lemma deriv_airyContourFn_zero : deriv airyContourFn 0 = deriv Real.airyAi 0 := by
  have hconst : ∀ σ : ℝ, 0 < σ →
      deriv airyContourFn 0 =
        (Real.pi⁻¹ : ℝ) * (∫ r in Ioi (0 : ℝ), airyRayIntegrand 1 σ (Real.pi / 6) r).re := by
    intro σ hσ
    rw [(hasDerivAt_airyContourFn 0).deriv]
    have hshift : ∫ t : ℝ, Complex.I * ((t : ℂ) + Complex.I) * twAiContourInt₁ 1 0 t =
        ∫ t : ℝ, Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * twAiContourInt₁ σ 0 t := by
      have h1 := hasDerivAt_integral_airyContour_poly zero_lt_one 0 0
      have h2 := hasDerivAt_integral_airyContour_poly hσ 0 0
      simp only [pow_zero, one_mul, zero_add, pow_one, Complex.ofReal_one] at h1 h2
      have hfun : (fun y : ℝ ↦ ∫ t : ℝ, twAiContourInt₁ 1 y t) =
          (fun y : ℝ ↦ ∫ t : ℝ, twAiContourInt₁ σ y t) :=
        funext fun y ↦ integral_airyContour_indep_sigma zero_lt_one hσ y
      rw [hfun] at h1; exact h1.unique h2
    rw [hshift]
    have h2 := integral_airyContour_zero_eq_two_re_ray 1 hσ
    simp only [pow_one] at h2
    rw [h2, integral_airyRay_zero_eq_pi_div_six 1 hσ]; ring
  have htend : Tendsto (fun σ : ℝ ↦ (Real.pi⁻¹ : ℝ) *
      (∫ r in Ioi (0 : ℝ), airyRayIntegrand 1 σ (Real.pi / 6) r).re) (𝓝[>] 0)
      (𝓝 ((Real.pi⁻¹ : ℝ) * ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 1 *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ 1 * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)).re)) :=
    ((Complex.continuous_re.tendsto _).comp (tendsto_integral_airyRay_pi_div_six 1)).const_mul _
  have hconst_tend : Tendsto (fun σ : ℝ ↦ (Real.pi⁻¹ : ℝ) *
      (∫ r in Ioi (0 : ℝ), airyRayIntegrand 1 σ (Real.pi / 6) r).re) (𝓝[>] 0)
      (𝓝 (deriv airyContourFn 0)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ hconst σ hσ)
  have heq : deriv airyContourFn 0 = (Real.pi⁻¹ : ℝ) *
      ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 1 *
        Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        ((∫ r in Ioi (0 : ℝ), r ^ 1 * Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)).re :=
    tendsto_nhds_unique hconst_tend htend
  have hre : ((Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ 1 *
      Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)).re = -(Real.sqrt 3 / 2) := by
    rw [pow_one, mul_assoc, ← Complex.exp_add,
      show ((Real.pi / 6 : ℝ) : ℂ) * Complex.I + ((Real.pi / 6 : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.I_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre,
    integral_r_pow_exp_neg_cube_div_three 1, Real.deriv_airyAi_zero]
  simp only [Nat.cast_one]
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at href
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hG2 : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    field_simp [hG1, hs3] at href ⊢; linarith
  rw [show ((1 : ℝ) - 2) / 3 = -1 / 3 by norm_num, show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num, hG2]
  field_simp [Real.pi_ne_zero, hG1, hs3]

private lemma airyContourFn_eq_airyAi (x : ℝ) : airyContourFn x = Real.airyAi x := by
  have h := Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq
    (fun y ↦ (hasDerivAt_airyContourFn y).differentiableAt)
    (fun y ↦ (hasDerivAt_deriv_airyContourFn y).differentiableAt)
    (fun y ↦ (hasDerivAt_deriv_airyContourFn y).deriv) x
  rw [airyContourFn_zero, deriv_airyContourFn_zero] at h
  have h1 : Real.pi * (Real.airyAi 0 * deriv Real.airyBi 0 -
      deriv Real.airyAi 0 * Real.airyBi 0) = 1 := by
    rw [Real.wronskian_airyAi_airyBi 0, mul_inv_cancel₀ Real.pi_ne_zero]
  rw [h1, one_mul, show Real.airyAi 0 * deriv Real.airyAi 0 -
    deriv Real.airyAi 0 * Real.airyAi 0 = 0 by ring, mul_zero, zero_mul, add_zero] at h
  exact h

/-- **Shifted-contour integral representation of `Real.airyAi`** at any positive height `σ > 0`. -/
theorem tw_ai_eq_contourInt₁ {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Real.airyAi x = ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ, twAiContourInt₁ σ x t).re := by
  rw [← airyContourFn_eq_airyAi x, airyContourFn, integral_airyContour_indep_sigma zero_lt_one hσ x]

/-- **Shifted-contour integral representation of `deriv Real.airyAi`** at any height `σ > 0`. -/
theorem tw_dai_eq_contourInt₁ {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    deriv Real.airyAi x =
      ((2 * Real.pi)⁻¹ : ℝ) *
        (∫ t : ℝ, Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) *
          twAiContourInt₁ σ x t).re := by
  have hfun : Real.airyAi = fun y : ℝ ↦
      ((2 * Real.pi)⁻¹ : ℝ) * (∫ t : ℝ, twAiContourInt₁ σ y t).re :=
    funext fun y ↦ tw_ai_eq_contourInt₁ hσ y
  rw [hfun]
  have h := hasDerivAt_integral_airyContour_poly hσ x 0
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).const_mul ((2 * Real.pi)⁻¹ : ℝ)).deriv

/-! ### Stretched-exponential right-tail decay and integral Airy kernel identity -/

private lemma exp_saddle_split {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.exp (-Real.sqrt x * t ^ 2 + Real.sqrt x ^ 3 / 3 - x * Real.sqrt x) =
      Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) * Real.exp (-Real.sqrt x * t ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  have hsq : Real.sqrt x ^ 3 = x * Real.sqrt x := by rw [pow_succ, Real.sq_sqrt hx.le]
  rw [hx32, hsq]; ring

/-- Explicit stretched-exponential right-tail bound for `Real.airyAi x` (`x > 0`), obtained by
choosing the saddle-point contour height `σ = √x`. -/
theorem abs_airyAi_le_of_pos {x : ℝ} (hx : 0 < x) :
    |Real.airyAi x| ≤
      (2 * Real.sqrt Real.pi * x ^ ((1 : ℝ) / 4))⁻¹ *
        Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) := by
  have hσ : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [tw_ai_eq_contourInt₁ hσ x, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  have hre : |(∫ t : ℝ, twAiContourInt₁ (Real.sqrt x) x t).re| ≤
      ∫ t : ℝ, ‖twAiContourInt₁ (Real.sqrt x) x t‖ :=
    (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
  have hint : ∫ t : ℝ, ‖twAiContourInt₁ (Real.sqrt x) x t‖ =
      Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) * Real.sqrt (Real.pi / Real.sqrt x) := by
    simp_rw [norm_airyContourIntegrand, exp_saddle_split hx]
    rw [integral_const_mul, integral_gaussian]
  calc (2 * Real.pi)⁻¹ * |(∫ t : ℝ, twAiContourInt₁ (Real.sqrt x) x t).re|
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) *
          Real.sqrt (Real.pi / Real.sqrt x)) := by gcongr; rwa [← hint]
    _ = (2 * Real.sqrt Real.pi * x ^ ((1 : ℝ) / 4))⁻¹ *
          Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) := by
        have hx14 : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
        rw [Real.sqrt_div Real.pi_pos.le, hx14]
        have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos hx _).ne']
        nlinarith [hpi]

/-- Uniform right-tail stretched-exponential decay of `Real.airyAi` on `[s₀, ∞)`. -/
theorem tw_abs_ai_le_exp₁ (s₀ : ℝ) :
    ∃ C > 0, ∀ x : ℝ, s₀ ≤ x →
      |Real.airyAi x| ≤ C * Real.exp (-(2 / 3) * (max x 0) ^ ((3 : ℝ) / 2)) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦
      |Real.airyAi x| * Real.exp ((2 / 3) * (max x 0) ^ ((3 : ℝ) / 2))) (Icc s₀ (max s₀ 1)) :=
    ((Real.continuous_airyAi.abs).mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ max s₀ 1
  · have h1 := hM x ⟨hx, hx1⟩
    rw [Real.norm_of_nonneg (by positivity)] at h1
    calc |Real.airyAi x|
        = |Real.airyAi x| * Real.exp ((2 / 3) * (max x 0) ^ ((3 : ℝ) / 2)) *
            Real.exp (-(2 / 3) * (max x 0) ^ ((3 : ℝ) / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ max M 1 * Real.exp (-(2 / 3) * (max x 0) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (Real.exp_pos _).le
  · have hx_gt : 1 < x := lt_of_le_of_lt (le_max_right s₀ 1) (lt_of_not_ge hx1)
    have hpos := abs_airyAi_le_of_pos (zero_lt_one.trans hx_gt)
    rw [max_eq_left (zero_le_one.trans hx_gt.le)]
    have hcoef : (2 * Real.sqrt Real.pi * x ^ ((1 : ℝ) / 4))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx_gt.le (by norm_num)
      have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
      nlinarith
    exact hpos.trans (mul_le_mul_of_nonneg_right (hcoef.trans (le_max_right M 1))
      (Real.exp_pos _).le)

private lemma continuous_deriv_airyAi : Continuous (deriv Real.airyAi) := by
  have h : deriv Real.airyAi = fun x : ℝ ↦ (deriv TauCeti.airyAi (x : ℂ)).re := funext fun x ↦ by
    have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal x)
    exact hc.symm
  rw [h]
  exact Complex.continuous_re.comp
    (differentiable_deriv_airyAi.continuous.comp Complex.continuous_ofReal)

private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) = (2 * a)⁻¹ * Real.sqrt (Real.pi / a) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -u / (2 * a) * Real.exp (-a * u ^ 2))
      ((t ^ 2 - (2 * a)⁻¹) * Real.exp (-a * t ^ 2)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -u / (2 * a)) (-(2 * a)⁻¹) t :=
      ((hasDerivAt_id t).neg.div_const (2 * a)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u ^ 2))
        (Real.exp (-a * t ^ 2) * (-2 * a * t)) t :=
      ((((hasDerivAt_id t).pow 2).const_mul (-a)).exp).congr_deriv (by simp; ring)
    exact (hd1.mul hd2).congr_deriv (by field_simp [ha.ne']; ring)
  have hint_f : Integrable (fun t : ℝ ↦ -t / (2 * a) * Real.exp (-a * t ^ 2)) :=
    ((integrable_pow_mul_exp_neg_mul_sq ha 1).const_mul (2 * a)⁻¹).mono' (by fun_prop)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * a),
          abs_of_pos (Real.exp_pos _), pow_one]
        ring_nf; rfl)
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2)) :=
    (integrable_pow_mul_exp_neg_mul_sq ha 2).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [sq_abs])
  have hint0 : Integrable (fun t : ℝ ↦ (2 * a)⁻¹ * Real.exp (-a * t ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul (2 * a)⁻¹
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((hint2.sub hint0).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)) hint_f
  have hsub : (∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2)) -
      (2 * a)⁻¹ * (∫ t : ℝ, Real.exp (-a * t ^ 2)) = 0 := by
    rw [← integral_const_mul, ← integral_sub hint2 hint0]
    simpa only [sub_mul] using hzero
  rw [integral_gaussian] at hsub
  exact sub_eq_zero.mp hsub

/-- Uniform right-tail stretched-exponential decay of `deriv Real.airyAi` on `[s₀, ∞)`. -/
theorem tw_abs_dai_le_exp₁ (s₀ : ℝ) :
    ∃ C > 0, ∀ x : ℝ, s₀ ≤ x →
      |deriv Real.airyAi x| ≤ C * Real.exp (-(1 / 2) * (max x 0) ^ ((3 : ℝ) / 2)) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦
      |deriv Real.airyAi x| * Real.exp ((1 / 2) * (max x 0) ^ ((3 : ℝ) / 2)))
      (Icc s₀ (max s₀ 1)) :=
    ((continuous_deriv_airyAi.abs).mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  refine ⟨max M 10, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ max s₀ 1
  · have h1 := hM x ⟨hx, hx1⟩
    rw [Real.norm_of_nonneg (by positivity)] at h1
    calc |deriv Real.airyAi x|
        = |deriv Real.airyAi x| * Real.exp ((1 / 2) * (max x 0) ^ ((3 : ℝ) / 2)) *
            Real.exp (-(1 / 2) * (max x 0) ^ ((3 : ℝ) / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ max M 10 * Real.exp (-(1 / 2) * (max x 0) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (Real.exp_pos _).le
  · have hx_gt : 1 < x := lt_of_le_of_lt (le_max_right s₀ 1) (lt_of_not_ge hx1)
    have hx0 : 0 < x := zero_lt_one.trans hx_gt
    have hσ : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    rw [tw_dai_eq_contourInt₁ hσ x, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), max_eq_left hx0.le]
    have hint1 : Integrable (fun t : ℝ ↦
        ‖Complex.I * ((t : ℂ) + (Real.sqrt x : ℂ) * Complex.I) *
          twAiContourInt₁ (Real.sqrt x) x t‖) :=
      (((integrable_poly_mul_airyContour hσ x 1).const_mul Complex.I).congr
        (Eventually.of_forall fun t ↦ by ring)).norm
    have hint2 : Integrable (fun t : ℝ ↦
        Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) *
          ((1 + Real.sqrt x) * Real.exp (-Real.sqrt x * t ^ 2) +
            t ^ 2 * Real.exp (-Real.sqrt x * t ^ 2))) :=
      (((integrable_exp_neg_mul_sq hσ).const_mul (1 + Real.sqrt x)).add
        ((integrable_pow_mul_exp_neg_mul_sq hσ 2).congr
          (Eventually.of_forall fun t ↦ by dsimp only; rw [sq_abs]))).const_mul _
    have hre : |(∫ t : ℝ, Complex.I * ((t : ℂ) + (Real.sqrt x : ℂ) * Complex.I) *
        twAiContourInt₁ (Real.sqrt x) x t).re| ≤
        Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) *
          ((2 + Real.sqrt x) * Real.sqrt (Real.pi / Real.sqrt x)) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      have hmono := integral_mono hint1 hint2 fun t ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_airyContourIntegrand,
          exp_saddle_split hx0]
        have htri := (norm_ofReal_add_mul_I_le t hσ.le).trans
          (by nlinarith [sq_abs t, sq_nonneg (|t| - 1)] :
            |t| + Real.sqrt x ≤ 1 + Real.sqrt x + t ^ 2)
        have hpe : 0 ≤ Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) * Real.exp (-Real.sqrt x * t ^ 2) :=
          by positivity
        calc ‖(t : ℂ) + (Real.sqrt x : ℂ) * Complex.I‖ *
              (Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) * Real.exp (-Real.sqrt x * t ^ 2))
            ≤ (1 + Real.sqrt x + t ^ 2) *
                (Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) * Real.exp (-Real.sqrt x * t ^ 2)) :=
              mul_le_mul_of_nonneg_right htri hpe
          _ = _ := by ring
      refine hmono.trans ?_
      rw [integral_const_mul, integral_add
        ((integrable_exp_neg_mul_sq hσ).const_mul (1 + Real.sqrt x))
        ((integrable_pow_mul_exp_neg_mul_sq hσ 2).congr
          (Eventually.of_forall fun t ↦ by dsimp only; rw [sq_abs])),
        integral_const_mul, integral_gaussian, integral_sq_mul_exp_neg_mul_sq hσ]
      have hinv : (2 * Real.sqrt x)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        have : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt zero_le_one hx0.le]; linarith
        linarith
      gcongr
      nlinarith [Real.sqrt_nonneg (Real.pi / Real.sqrt x)]
    have hsqrt_le : Real.sqrt (Real.pi / Real.sqrt x) ≤ Real.sqrt Real.pi :=
      Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le
        (by rw [Real.le_sqrt zero_le_one hx0.le]; linarith))
    have h2pi : Real.sqrt Real.pi / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three, Real.sqrt_nonneg Real.pi]
    have hpoly_exp : (2 + Real.sqrt x) * Real.exp (-(1 / 6) * x ^ ((3 : ℝ) / 2)) ≤ 10 := by
      have h1 := Real.add_one_le_exp ((1 / 6) * x ^ ((3 : ℝ) / 2))
      have hx_le : Real.sqrt x ≤ x ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx_gt.le (by norm_num)
      have h2 : 2 + Real.sqrt x ≤ 10 * Real.exp ((1 / 6) * x ^ ((3 : ℝ) / 2)) := by
        have : 0 ≤ x ^ ((3 : ℝ) / 2) := by positivity
        linarith
      rw [show -(1 / 6) * x ^ ((3 : ℝ) / 2) = -((1 / 6) * x ^ ((3 : ℝ) / 2)) by ring, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by
        rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one])
    have hexp_diff : Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2)) =
        Real.exp (-(1 / 6) * x ^ ((3 : ℝ) / 2)) * Real.exp (-(1 / 2) * x ^ ((3 : ℝ) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (2 * Real.pi)⁻¹ *
          |(∫ t : ℝ, Complex.I * ((t : ℂ) + (Real.sqrt x : ℂ) * Complex.I) *
            twAiContourInt₁ (Real.sqrt x) x t).re|
        ≤ (Real.sqrt (Real.pi / Real.sqrt x) / (2 * Real.pi)) *
            ((2 + Real.sqrt x) * Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2))) := by
          have := mul_le_mul_of_nonneg_left hre (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
          exact this.trans_eq (by ring)
      _ ≤ 1 * ((2 + Real.sqrt x) * Real.exp (-(2 / 3) * x ^ ((3 : ℝ) / 2))) := by
          gcongr; exact (div_le_div_of_nonneg_right hsqrt_le (by positivity)).trans h2pi
      _ = ((2 + Real.sqrt x) * Real.exp (-(1 / 6) * x ^ ((3 : ℝ) / 2))) *
            Real.exp (-(1 / 2) * x ^ ((3 : ℝ) / 2)) := by rw [one_mul, hexp_diff]; ring
      _ ≤ 10 * Real.exp (-(1 / 2) * x ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
      _ ≤ max M 10 * Real.exp (-(1 / 2) * x ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right M 10) (Real.exp_pos _).le

/-- Exponential decay `exp (-c * (max x 0) ^ (3/2))` is integrable on `(s, ∞)` for any `c > 0`. -/
theorem integrableOn_exp_neg_rpow_Ioi {c : ℝ} (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * (max x 0) ^ ((3 : ℝ) / 2))) (Ioi s) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-c * (max x 0) ^ ((3 : ℝ) / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)))
  have h1 := hcont.integrableOn_Ioc (μ := volume) (a := s) (b := max s 1)
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * (max x 0) ^ ((3 : ℝ) / 2)))
      (Ioi (max s 1)) := by
    refine (integrableOn_exp_mul_Ioi (a := -c) (by linarith) (max s 1)).mono'
      hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_right s 1) hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, max_eq_left (zero_le_one.trans hx1.le)]
    apply Real.exp_le_exp.mpr
    have hpow : x ≤ x ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
    nlinarith
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left s 1)]
  exact h1.union h2

/-- `Real.airyAi` is integrable on every right half-line `(s, ∞)`. -/
theorem tw_intOn_ai_Ioi (s : ℝ) : IntegrableOn Real.airyAi (Ioi s) := by
  obtain ⟨C, _, hC⟩ := tw_abs_ai_le_exp₁ s
  refine ((integrableOn_exp_neg_rpow_Ioi (by norm_num : (0 : ℝ) < 2 / 3) s).const_mul C).mono'
    Real.continuous_airyAi.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hC x hx.out.le)

/-- `deriv Real.airyAi` is integrable on every right half-line `(s, ∞)`. -/
theorem integrableOn_deriv_airyAi_Ioi (s : ℝ) : IntegrableOn (deriv Real.airyAi) (Ioi s) := by
  obtain ⟨C, _, hC⟩ := tw_abs_dai_le_exp₁ s
  refine ((integrableOn_exp_neg_rpow_Ioi (by norm_num : (0 : ℝ) < 1 / 2) s).const_mul C).mono'
    continuous_deriv_airyAi.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hC x hx.out.le)

/-- **Positive-shift integral identity for the Airy kernel**:
`K_Ai(x, y) = ∫_{u > 0} Ai(x + u) Ai(y + u) du`. -/
theorem tw_re_aiKer_eq_int_Ioi₁ (x y : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re =
      ∫ u in Ioi (0 : ℝ), Real.airyAi (x + u) * Real.airyAi (y + u) := by
  obtain ⟨Cx, hCx, hbx⟩ := tw_abs_ai_le_exp₁ x
  obtain ⟨Cy, hCy, hby⟩ := tw_abs_ai_le_exp₁ y
  have hint : IntegrableOn (fun u : ℝ ↦ Real.airyAi (x + u) * Real.airyAi (y + u)) (Ioi 0) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.airyAi (x + u) * Real.airyAi (y + u)) :=
      (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))
    have h1 := hcont.integrableOn_Ioc (μ := volume) (a := 0) (b := max 0 (1 - x))
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.airyAi (x + u) * Real.airyAi (y + u))
        (Ioi (max 0 (1 - x))) := by
      refine ((integrableOn_exp_mul_Ioi (a := -(2 / 3)) (by norm_num) (max 0 (1 - x))).const_mul
        (Cx * Cy * Real.exp (-(2 / 3) * x))).mono' hcont.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
      have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu.out.le
      have hxu : 1 ≤ x + u := by linarith [le_max_right (0 : ℝ) (1 - x), hu.out]
      rw [Real.norm_eq_abs, abs_mul]
      have h1u := hbx (x + u) (by linarith)
      rw [max_eq_left (by linarith)] at h1u
      have h2u : |Real.airyAi (y + u)| ≤ Cy :=
        (hby (y + u) (by linarith)).trans (mul_le_of_le_one_right hCy.le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))))
      have hpow : x + u ≤ (x + u) ^ ((3 : ℝ) / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hxu (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have hexp : Real.exp (-(2 / 3) * (x + u) ^ ((3 : ℝ) / 2)) ≤
          Real.exp (-(2 / 3) * x) * Real.exp (-(2 / 3) * u) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc |Real.airyAi (x + u)| * |Real.airyAi (y + u)|
          ≤ (Cx * (Real.exp (-(2 / 3) * x) * Real.exp (-(2 / 3) * u))) * Cy :=
            mul_le_mul (h1u.trans (mul_le_mul_of_nonneg_left hexp hCx.le)) h2u (abs_nonneg _)
              (by positivity)
        _ = Cx * Cy * Real.exp (-(2 / 3) * x) * Real.exp (-(2 / 3) * u) := by ring
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_left 0 (1 - x))]
    exact h1.union h2
  have hlim_int : Tendsto (fun T : ℝ ↦
      ∫ u in (0 : ℝ)..T, Real.airyAi (x + u) * Real.airyAi (y + u)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.airyAi (x + u) * Real.airyAi (y + u))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hker_zero : Tendsto (fun T : ℝ ↦ (airyKernel ((x + T : ℝ) : ℂ) ((y + T : ℝ) : ℂ)).re)
      atTop (𝓝 0) := by
    obtain ⟨Cdx, hCdx, hbdx⟩ := tw_abs_dai_le_exp₁ x
    obtain ⟨Cdy, hCdy, hbdy⟩ := tw_abs_dai_le_exp₁ y
    by_cases hxy : x = y
    · subst hxy
      have hlim_dom : Tendsto (fun T : ℝ ↦
          (Cdx ^ 2 + (x + T) * Cx ^ 2) * Real.exp (-(x + T))) atTop (𝓝 0) := by
        have ht : Tendsto (fun u : ℝ ↦ (Cdx ^ 2 + u * Cx ^ 2) * Real.exp (-u)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
            simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          simpa [add_mul, mul_assoc, mul_left_comm] using
            (h0.const_mul (Cdx ^ 2)).add (h1.const_mul (Cx ^ 2))
        exact ht.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
      refine squeeze_zero_norm' ?_ hlim_dom
      filter_upwards [eventually_ge_atTop (max 0 (1 - x))] with T hT
      have hT0 : 0 ≤ T := le_trans (le_max_left _ _) hT
      have hxT : 1 ≤ x + T := by linarith [le_max_right (0 : ℝ) (1 - x)]
      rw [airyKernel_diag, Complex.sub_re,
        show (deriv TauCeti.airyAi ((x + T : ℝ) : ℂ)) ^ 2 =
          ((deriv Real.airyAi (x + T) ^ 2 : ℝ) : ℂ) by
          rw [TauCeti.deriv_airyAi_ofReal]; push_cast; rfl,
        show ((x + T : ℝ) : ℂ) * TauCeti.airyAi ((x + T : ℝ) : ℂ) ^ 2 =
          (((x + T) * Real.airyAi (x + T) ^ 2 : ℝ) : ℂ) by
          rw [← Real.ofReal_airyAi]; push_cast; rfl,
        Complex.ofReal_re, Complex.ofReal_re, Real.norm_eq_abs]
      have hd := hbdx (x + T) (by linarith)
      have ha := hbx (x + T) (by linarith)
      rw [max_eq_left (by linarith)] at hd ha
      have hpow : x + T ≤ (x + T) ^ ((3 : ℝ) / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hxT (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have he1 : Real.exp (-(1 / 2) * (x + T) ^ ((3 : ℝ) / 2)) ^ 2 ≤ Real.exp (-(x + T)) := by
        rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-(2 / 3) * (x + T) ^ ((3 : ℝ) / 2)) ^ 2 ≤ Real.exp (-(x + T)) := by
        rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc |deriv Real.airyAi (x + T) ^ 2 - (x + T) * Real.airyAi (x + T) ^ 2|
          ≤ |deriv Real.airyAi (x + T)| ^ 2 + (x + T) * |Real.airyAi (x + T)| ^ 2 := by
            refine (abs_sub _ _).trans ?_
            rw [abs_pow, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + T), abs_pow]
        _ ≤ (Cdx * Real.exp (-(1 / 2) * (x + T) ^ ((3 : ℝ) / 2))) ^ 2 +
            (x + T) * (Cx * Real.exp (-(2 / 3) * (x + T) ^ ((3 : ℝ) / 2))) ^ 2 := by gcongr
        _ ≤ (Cdx ^ 2 + (x + T) * Cx ^ 2) * Real.exp (-(x + T)) := by
            have hm1 := mul_le_mul_of_nonneg_left he1 (sq_nonneg Cdx)
            have hm2 := mul_le_mul_of_nonneg_left he2
              (mul_nonneg (by linarith : 0 ≤ x + T) (sq_nonneg Cx))
            rw [mul_pow, mul_pow]
            linarith
    · have hlim_dom : Tendsto (fun T : ℝ ↦
          ((Cdx * Cy + Cx * Cdy) / |x - y|) * Real.exp (-(1 / 2) * (min x y + T))) atTop (𝓝 0) := by
        have ht : Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2) * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
        simpa using (ht.comp (tendsto_atTop_add_const_left atTop (min x y) tendsto_id)).const_mul
          ((Cdx * Cy + Cx * Cdy) / |x - y|)
      refine squeeze_zero_norm' ?_ hlim_dom
      filter_upwards [eventually_ge_atTop (max 0 (1 - min x y))] with T hT
      have hT0 : 0 ≤ T := le_trans (le_max_left _ _) hT
      have hmT : 1 ≤ min x y + T := by linarith [le_max_right (0 : ℝ) (1 - min x y)]
      have hneC : ((x + T : ℝ) : ℂ) ≠ ((y + T : ℝ) : ℂ) := fun hc ↦
        hxy (by exact_mod_cast add_right_cancel (Complex.ofReal_injective hc))
      rw [airyKernel_of_ne hneC]
      have hnum : (TauCeti.airyAi ((x + T : ℝ) : ℂ) * deriv TauCeti.airyAi ((y + T : ℝ) : ℂ) -
          deriv TauCeti.airyAi ((x + T : ℝ) : ℂ) * TauCeti.airyAi ((y + T : ℝ) : ℂ)) /
          (((x + T : ℝ) : ℂ) - ((y + T : ℝ) : ℂ)) =
          (((Real.airyAi (x + T) * deriv Real.airyAi (y + T) -
            deriv Real.airyAi (x + T) * Real.airyAi (y + T)) / (x - y) : ℝ) : ℂ) := by
        rw [← Real.ofReal_airyAi, ← Real.ofReal_airyAi, TauCeti.deriv_airyAi_ofReal,
          TauCeti.deriv_airyAi_ofReal]
        push_cast; ring_nf
      rw [hnum, Complex.ofReal_re, Real.norm_eq_abs, abs_div]
      have h1 := hbx (x + T) (by linarith)
      have h2 := hby (y + T) (by linarith)
      have h3 := hbdx (x + T) (by linarith)
      have h4 := hbdy (y + T) (by linarith)
      have hxT0 : 1 ≤ x + T := by linarith [min_le_left x y]
      have hyT0 : 1 ≤ y + T := by linarith [min_le_right x y]
      rw [max_eq_left (by linarith)] at h1 h3
      rw [max_eq_left (by linarith)] at h2 h4
      have hpx : min x y + T ≤ (x + T) ^ ((3 : ℝ) / 2) :=
        (by linarith [min_le_left x y] : min x y + T ≤ x + T).trans
          (by simpa using Real.rpow_le_rpow_of_exponent_le hxT0 (by norm_num : (1 : ℝ) ≤ 3 / 2))
      have hpy : min x y + T ≤ (y + T) ^ ((3 : ℝ) / 2) :=
        (by linarith [min_le_right x y] : min x y + T ≤ y + T).trans
          (by simpa using Real.rpow_le_rpow_of_exponent_le hyT0 (by norm_num : (1 : ℝ) ≤ 3 / 2))
      have ha1 : |Real.airyAi (x + T)| ≤ Cx :=
        h1.trans (mul_le_of_le_one_right hCx.le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))))
      have ha2 : |Real.airyAi (y + T)| ≤ Cy :=
        h2.trans (mul_le_of_le_one_right hCy.le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))))
      have hd1 : |deriv Real.airyAi (x + T)| ≤ Cdx * Real.exp (-(1 / 2) * (min x y + T)) :=
        h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCdx.le)
      have hd2 : |deriv Real.airyAi (y + T)| ≤ Cdy * Real.exp (-(1 / 2) * (min x y + T)) :=
        h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCdy.le)
      have hnum_le : |Real.airyAi (x + T) * deriv Real.airyAi (y + T) -
          deriv Real.airyAi (x + T) * Real.airyAi (y + T)| ≤
          (Cdx * Cy + Cx * Cdy) * Real.exp (-(1 / 2) * (min x y + T)) := by
        calc |Real.airyAi (x + T) * deriv Real.airyAi (y + T) -
              deriv Real.airyAi (x + T) * Real.airyAi (y + T)|
            ≤ |Real.airyAi (x + T)| * |deriv Real.airyAi (y + T)| +
              |deriv Real.airyAi (x + T)| * |Real.airyAi (y + T)| := by
                exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ Cx * (Cdy * Real.exp (-(1 / 2) * (min x y + T))) +
              (Cdx * Real.exp (-(1 / 2) * (min x y + T))) * Cy :=
            add_le_add (mul_le_mul ha1 hd2 (abs_nonneg _) hCx.le)
              (mul_le_mul hd1 ha2 (abs_nonneg _) (by positivity))
          _ = (Cdx * Cy + Cx * Cdy) * Real.exp (-(1 / 2) * (min x y + T)) := by ring
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum_le (abs_nonneg _)
  have hlim_lhs : Tendsto (fun T : ℝ ↦
      (airyKernel (x : ℂ) (y : ℂ)).re - (airyKernel ((x + T : ℝ) : ℂ) ((y + T : ℝ) : ℂ)).re)
      atTop (𝓝 ((airyKernel (x : ℂ) (y : ℂ)).re)) := by
    simpa using (tendsto_const_nhds (x := (airyKernel (x : ℂ) (y : ℂ)).re)).sub hker_zero
  exact tendsto_nhds_unique (hlim_lhs.congr fun T ↦
    re_airyKernel_ofReal_sub_shift_eq_intervalIntegral x y T) hlim_int

end ProbabilityTheory
