module

public import PaperLib.Analysis.SpecialFunctions.MeijerG.ErdelyiKober

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Mellin Convolution of $G^{2,0}_{0,2}$ and $G^{2,1}_{1,3}$ ($G^{2,3}_{3,3}$)

This module extends the vertical-contour Mellin–Barnes theory of `Real.meijerG` under standard Lean
axioms with the Mellin-convolution integral evaluation of $G^{2,0}_{0,2}$ against $G^{2,1}_{1,3}$
(Gradshteyn–Ryzhik Eq. 7.811.1) and sharp failure of pole separation and integrability beyond the
convergence strip.

## Main declarations

* `Real.integrableOn_meijerG_zero_two_mul_meijerG_one_three`:
  integrability of $x \mapsto G^{2,0}_{0,2}(\lambda x \mid - ; c_0, c_1)
  G^{2,1}_{1,3}(\mu x \mid -\alpha ; b_0, b_1, -1 - \alpha)$ on $(0, \infty)$ throughout the
  separation strip $\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$.
* `Real.hasMellin_integral_meijerG_zero_two_mul_meijerG_one_three`:
  complex Mellin transform of the convolution integral
  $z \mapsto \int_0^\infty G^{2,0}_{0,2}(x \mid - ; c_0, c_1)
  G^{2,1}_{1,3}(z x \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}x$.
* `Real.meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three`,
  `Real.integral_meijerG_zero_two_mul_meijerG_one_three`,
  `Real.meijerG_three_three_pos`, `Real.continuousOn_meijerG_three_three`:
  exact evaluation of the Mellin convolution as
  $G^{2,3}_{3,3}(z \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha)$, scaled
  $(\lambda, \mu)$ integral evaluation, strict positivity, and continuity on $(0, \infty)$.
* `Real.not_meijerGSeparated_three_three_of_le`,
  `Real.not_integrableOn_meijerG_zero_two_mul_meijerG_one_three`:
  sharpness beyond the convergence strip: pole collision ($1 + c_0 \le -b_1$) violates
  `Real.MeijerGSeparated`, and at $b_1 = c_1 = 0$, $c_0 \le -1$ the convolution integrand fails to
  be integrable on $(0, \infty)$.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, *On
  the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
  RIS-aided Systems*, arXiv:2202.05979 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Part 1: Scaling bounds, Mellin transform, and convolution evaluation ($G^{2,3}_{3,3}$) -/

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma hasMellin_meijerG_zero_two (b₀ b₁ : ℝ) {u : ℂ} (hu : max (-b₀) (-b₁) < u.re) :
    HasMellin (fun x : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] x : ℂ)) u
      (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u)) := by
  have hB := hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt b₀ b₁ hu
  have heq : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) • (meijerG 2 0 ![] ![b₀, b₁] x : ℂ))
      (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) •
        ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ)) (Ioi 0) :=
    fun x hx ↦ by dsimp only; rw [meijerG_zero_two_eq_besselK b₀ b₁ hx]
  refine ⟨hB.1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq, ← mellin, hB.2]

private lemma meijerG_zero_two_shift_second (b₀ b₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    meijerG 2 0 ![] ![b₀, b₁] t = t ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] t := by
  have ha : (fun j : Fin 0 ↦ (![] j : ℝ) + b₁) = ![] := funext fun j ↦ Fin.elim0 j
  have hb : (fun k : Fin 2 ↦ (![b₀ - b₁, 0] k : ℝ) + b₁) = ![b₀, b₁] := by
    funext k; fin_cases k <;> simp
  have hs := meijerG_shift 2 0 ![] ![b₀ - b₁, 0] b₁ ht (Or.inl ⟨by norm_num, by norm_num⟩)
  rwa [ha, hb] at hs

private lemma meijerG_zero_two_le_of_le (b₀ b₁ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    meijerG 2 0 ![] ![b₀, b₁] t₂ ≤ (t₂ / t₁) ^ b₁ * meijerG 2 0 ![] ![b₀, b₁] t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le hle
  rw [meijerG_zero_two_shift_second b₀ b₁ ht₂, meijerG_zero_two_shift_second b₀ b₁ ht₁]
  have hanti : meijerG 2 0 ![] ![b₀ - b₁, 0] t₂ ≤ meijerG 2 0 ![] ![b₀ - b₁, 0] t₁ :=
    antitoneOn_meijerG_zero_two_zero (b₀ - b₁) ht₁ ht₂ hle
  have hpow : t₂ ^ b₁ = (t₂ / t₁) ^ b₁ * t₁ ^ b₁ := by
    rw [← Real.mul_rpow (div_nonneg ht₂.le ht₁.le) ht₁.le, div_mul_cancel₀ t₂ ht₁.ne']
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg ht₁.le _))
    (Real.rpow_nonneg (div_nonneg ht₂.le ht₁.le) _)

private lemma integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul {α b₀ b₁ a : ℝ}
    (hsep : max (-b₀) (-b₁) < 1 + α) (ha : 0 < a) :
    IntegrableOn (fun w : ℝ ↦ w ^ α * meijerG 2 0 ![] ![b₀, b₁] (a * w)) (Ioo 0 1) := by
  have hconv : MellinConvergent (fun w : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] (a * w) : ℂ))
      ((1 + α : ℝ) : ℂ) :=
    (MellinConvergent.comp_mul_left ha).mpr
      (hasMellin_meijerG_zero_two b₀ b₁ (u := ((1 + α : ℝ) : ℂ)) (by simpa using hsep)).1
  have hIoi : IntegrableOn (fun w : ℝ ↦ w ^ α * meijerG 2 0 ![] ![b₀, b₁] (a * w)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hconv)
      (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
    simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      add_sub_cancel_left, ← Complex.ofReal_cpow hw.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hIoi.mono_set Ioo_subset_Ioi_self

private lemma meijerG_one_three_le_of_le {α b₀ b₁ t₁ t₂ : ℝ}
    (hsep : max (-b₀) (-b₁) < 1 + α) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t₂ ≤
      (t₂ / t₁) ^ b₁ * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le hle
  rw [meijerG_one_three_eq_integral_meijerG_zero_two hsep ht₂,
    meijerG_one_three_eq_integral_meijerG_zero_two hsep ht₁, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul hsep ht₂)
    ((integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul hsep ht₁).const_mul _) measurableSet_Ioo
    fun w hw ↦ ?_
  have hbound := meijerG_zero_two_le_of_le b₀ b₁ (mul_pos ht₁ hw.1)
    (mul_le_mul_of_nonneg_right hle hw.1.le)
  have hdiv : t₂ * w / (t₁ * w) = t₂ / t₁ := mul_div_mul_right t₂ t₁ hw.1.ne'
  rw [hdiv] at hbound
  calc w ^ α * meijerG 2 0 ![] ![b₀, b₁] (t₂ * w)
      ≤ w ^ α * ((t₂ / t₁) ^ b₁ * meijerG 2 0 ![] ![b₀, b₁] (t₁ * w)) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hw.1.le _)
    _ = (t₂ / t₁) ^ b₁ * (w ^ α * meijerG 2 0 ![] ![b₀, b₁] (t₁ * w)) := by ring

private lemma integrable_mellin_conv_prod {α b₀ b₁ c₀ c₁ : ℝ} {u : ℂ}
    (h1 : max (-b₀) (-b₁) < u.re) (h2 : u.re < 1 + α)
    (h3 : u.re < 1 + c₀) (h4 : u.re < 1 + c₁) :
    Integrable (Function.uncurry fun z x : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hα : max (-b₀) (-b₁) < 1 + α := h1.trans h2
  have hcont_on : ContinuousOn (Function.uncurry fun z x : ℝ ↦
      (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    have h1c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (u - 1))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_fst).continuousOn
        fun p hp ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp.1))
    have h2c : ContinuousOn (fun p : ℝ × ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_meijerG_zero_two c₀ c₁).comp continuousOn_snd fun p hp ↦ hp.2
    have h3c : ContinuousOn (fun p : ℝ × ℝ ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (p.1 * p.2))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_meijerG_one_three hα).comp (continuousOn_fst.mul continuousOn_snd)
        fun p hp ↦ mem_Ioi.mpr (mul_pos hp.1 hp.2)
    exact h1c.mul (Complex.continuous_ofReal.comp_continuousOn (h2c.mul h3c))
  have haesm : AEStronglyMeasurable (Function.uncurry fun z x : ℝ ↦
      (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hcont_on.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [MeasureTheory.integrable_prod_iff' haesm]
  have hM := hasMellin_meijerG_one_three (α := α) (b₀ := b₀) (b₁ := b₁) (u := (u.re : ℂ))
    (by simpa using h1) (by simpa using h2)
  set K : ℝ := Real.Gamma (b₀ + u.re) * Real.Gamma (b₁ + u.re) / (1 + α - u.re)
  have hslice : ∀ x ∈ Ioi (0 : ℝ),
      IntegrableOn (fun z : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)) (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), ‖(z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)‖) =
        (x ^ ((1 - u.re) - 1) * meijerG 2 0 ![] ![c₀, c₁] x) * K := fun x (hx : 0 < x) ↦ by
    have hconv_x : MellinConvergent
        (fun z : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (x * z) : ℂ)) (u.re : ℂ) :=
      (MellinConvergent.comp_mul_left hx).mpr hM.1
    have hreal_x : IntegrableOn (fun z : ℝ ↦
        meijerG 2 0 ![] ![c₀, c₁] x *
          (z ^ (u.re - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x))) (Ioi 0) := by
      refine IntegrableOn.congr_fun
        ((Complex.reCLM.integrable_comp hconv_x).const_mul (meijerG 2 0 ![] ![c₀, c₁] x))
        (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
      simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm z x]
    have hcont_z : ContinuousOn (fun z : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)) (Ioi 0) :=
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun z (hz : 0 < z) ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hz))).mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          ((continuousOn_meijerG_one_three hα).comp (continuousOn_id.mul continuousOn_const)
            fun z (hz : 0 < z) ↦ mem_Ioi.mpr (mul_pos hz hx))))
    have hnorm_eq : ∀ z ∈ Ioi (0 : ℝ),
        ‖(z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)‖ =
        meijerG 2 0 ![] ![c₀, c₁] x *
          (z ^ (u.re - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x)) := fun z (hz : 0 < z) ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
          (meijerG_zero_two_pos c₀ c₁ hx).le
          (meijerG_one_three_pos hα (mul_pos hz hx)).le)]
      ring
    refine ⟨hreal_x.mono' (hcont_z.aestronglyMeasurable measurableSet_Ioi) ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hnorm_eq z hz).le
    · rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul]
      have hscale : ∫ z in Ioi (0 : ℝ),
            z ^ (u.re - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) =
          x ^ (-u.re) * K := by
        have hm := mellin_comp_mul_left
          (fun t : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t : ℂ)) (u.re : ℂ) hx
        rw [hM.2] at hm
        have hre := congrArg Complex.re hm
        have hlhs : mellin (fun z : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (x * z) : ℂ))
              (u.re : ℂ) =
            ((∫ z in Ioi (0 : ℝ),
              z ^ (u.re - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ) := by
          rw [mellin, ← integral_ofReal_complex]
          refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
          rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul, mul_comm x z]
        rw [hlhs, Complex.ofReal_re, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le,
          ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
          ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
          ← Complex.ofReal_mul, ← Complex.ofReal_div, smul_eq_mul, ← Complex.ofReal_mul,
          Complex.ofReal_re] at hre
        exact hre
      rw [hscale, show (1 - u.re) - 1 = -u.re by ring]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hslice x hx).1
  · refine IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_meijerG_zero_two (b₀ := c₀) (b₁ := c₁) (s := 1 - u.re)
        (max_lt (by linarith) (by linarith))).mul_const K)
      (fun x hx ↦ (hslice x hx).2.symm) measurableSet_Ioi

private lemma integrableOn_meijerG_zero_two_mul_meijerG_one_three_unit {α b₀ b₁ c₀ c₁ z : ℝ}
    (hα : max (-b₀) (-b₁) < 1 + α) (hc₀ : max (-b₀) (-b₁) < 1 + c₀)
    (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hz : 0 < z) :
    IntegrableOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x)) (Ioi 0) := by
  set lo : ℝ := max (-b₀) (-b₁)
  set hi : ℝ := min (1 + α) (min (1 + c₀) (1 + c₁))
  have hlo_lt_hi : lo < hi := lt_min hα (lt_min hc₀ hc₁)
  set σ : ℝ := (lo + hi) / 2
  have h1 : max (-b₀) (-b₁) < (σ : ℂ).re := by
    simp only [Complex.ofReal_re, σ]
    change lo < (lo + hi) / 2
    linarith
  have h2 : (σ : ℂ).re < 1 + α := by
    simp [σ]
    have hle : hi ≤ 1 + α := min_le_left _ _
    linarith
  have h3 : (σ : ℂ).re < 1 + c₀ := by
    simp [σ]
    have hle : hi ≤ 1 + c₀ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h4 : (σ : ℂ).re < 1 + c₁ := by
    simp [σ]
    have hle : hi ≤ 1 + c₁ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hprod := integrable_mellin_conv_prod (α := α) (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁)
    (u := (σ : ℂ)) h1 h2 h3 h4
  have hae : ∀ᵐ z₁ : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      IntegrableOn (fun x : ℝ ↦ (z₁ : ℂ) ^ ((σ : ℂ) - 1) *
        ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x) : ℝ) : ℂ)) (Ioi 0) :=
    (MeasureTheory.integrable_prod_iff hprod.1).mp hprod |>.1
  have hpos_meas : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 z) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
      Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hz).ne'
  have hex : ∃ z₁ ∈ Ioo (0 : ℝ) z,
      IntegrableOn (fun x : ℝ ↦ (z₁ : ℂ) ^ ((σ : ℂ) - 1) *
        ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x) : ℝ) : ℂ)) (Ioi 0) := by
    by_contra h
    push Not at h
    have hsub : Ioo (0 : ℝ) z ⊆ {z₁ : ℝ | ¬ IntegrableOn (fun x : ℝ ↦ (z₁ : ℂ) ^ ((σ : ℂ) - 1) *
        ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x) : ℝ) : ℂ)) (Ioi 0)} :=
      fun z₁ hz₁ ↦ h z₁ hz₁
    exact hpos_meas (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨z₁, hz₁_mem, hz₁_int⟩ := hex
  have hz₁_pos : 0 < z₁ := hz₁_mem.1
  have hz₁_le : z₁ ≤ z := hz₁_mem.2.le
  have hz₁_rpow_pos : 0 < z₁ ^ (σ - 1) := Real.rpow_pos_of_pos hz₁_pos _
  have hint_z₁ : IntegrableOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x)) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((Complex.reCLM.integrable_comp hz₁_int).const_mul (z₁ ^ (σ - 1))⁻¹)
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hz₁_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_assoc, inv_mul_cancel₀ hz₁_rpow_pos.ne', one_mul]
  have hcont_z : ContinuousOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x)) (Ioi 0) :=
    (continuousOn_meijerG_zero_two c₀ c₁).mul
      ((continuousOn_meijerG_one_three hα).comp (continuousOn_const.mul continuousOn_id)
        fun x (hx : 0 < x) ↦ mem_Ioi.mpr (mul_pos hz hx))
  refine (hint_z₁.const_mul ((z / z₁) ^ b₁)).mono'
    (hcont_z.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (meijerG_zero_two_pos c₀ c₁ hx).le
    (meijerG_one_three_pos hα (mul_pos hz hx)).le)]
  have hbound := meijerG_one_three_le_of_le hα (mul_pos hz₁_pos hx)
    (mul_le_mul_of_nonneg_right hz₁_le hx.le)
  rw [mul_div_mul_right z z₁ hx.ne'] at hbound
  calc meijerG 2 0 ![] ![c₀, c₁] x * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x)
      ≤ meijerG 2 0 ![] ![c₀, c₁] x *
          ((z / z₁) ^ b₁ * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x)) :=
        mul_le_mul_of_nonneg_left hbound (meijerG_zero_two_pos c₀ c₁ hx).le
    _ = (z / z₁) ^ b₁ *
          (meijerG 2 0 ![] ![c₀, c₁] x * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z₁ * x)) := by ring

/-- Integrability of the Mellin-convolution product
$x \mapsto G^{2,0}_{0,2}(\lambda x \mid - ; c_0, c_1)\,
G^{2,1}_{1,3}(\mu x \mid -\alpha ; b_0, b_1, -1 - \alpha)$ on $(0, \infty)$ whenever
$\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$ and $\lambda, \mu > 0$. -/
theorem integrableOn_meijerG_zero_two_mul_meijerG_one_three {α b₀ b₁ c₀ c₁ lam μ : ℝ}
    (hα : max (-b₀) (-b₁) < 1 + α) (hc₀ : max (-b₀) (-b₁) < 1 + c₀)
    (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hlam : 0 < lam) (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] (lam * x) *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (μ * x)) (Ioi 0) := by
  have hunit := integrableOn_meijerG_zero_two_mul_meijerG_one_three_unit hα hc₀ hc₁
    (div_pos hμ hlam)
  have hind : Integrable (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
      meijerG 2 0 ![] ![c₀, c₁] t *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (μ / lam * t)) y) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hunit
  have hcomp := hind.comp_mul_left' hlam.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show lam * x ∈ Ioi (0 : ℝ) from mul_pos hlam hx),
      indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ← mul_assoc, div_mul_cancel₀ μ hlam.ne']
  · rw [indicator_of_notMem (show lam * x ∉ Ioi (0 : ℝ) from fun h ↦
        hx ((mul_pos_iff_of_pos_left hlam).mp h)),
      indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]

/-- Complex Mellin transform of the convolution of $G^{2,0}_{0,2}$ and $G^{2,1}_{1,3}$: for
$\max(-b_0, -b_1) < \mathrm{Re}(u) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$,
$\mathcal{M}\!\left[z \mapsto \int_0^\infty G^{2,0}_{0,2}(x \mid - ; c_0, c_1)\,
G^{2,1}_{1,3}(z x \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}x\right](u) =
\Gamma(b_0 + u)\,\Gamma(b_1 + u)\,\Gamma(c_0 + 1 - u)\,\Gamma(c_1 + 1 - u) / (1 + \alpha - u)$. -/
theorem hasMellin_integral_meijerG_zero_two_mul_meijerG_one_three {α b₀ b₁ c₀ c₁ : ℝ} {u : ℂ}
    (h1 : max (-b₀) (-b₁) < u.re) (h2 : u.re < 1 + α)
    (h3 : u.re < 1 + c₀) (h4 : u.re < 1 + c₁) :
    HasMellin
      (fun z : ℝ ↦ ((∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ))
      u
      (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) *
        Complex.Gamma ((c₀ : ℂ) + 1 - u) * Complex.Gamma ((c₁ : ℂ) + 1 - u) /
        (1 + (α : ℂ) - u)) := by
  have hprod := integrable_mellin_conv_prod (α := α) (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁)
    h1 h2 h3 h4
  have hlhs : ∀ z ∈ Ioi (0 : ℝ),
      ∫ x in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ) =
      (z : ℂ) ^ (u - 1) • ((∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ) :=
    fun z _ ↦ by rw [integral_const_mul, integral_ofReal_complex, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hlhs z hz
  · rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hlhs,
      MeasureTheory.integral_integral_swap hprod]
    have hM13 := hasMellin_meijerG_one_three (α := α) (b₀ := b₀) (b₁ := b₁) h1 h2
    have hM02 := hasMellin_meijerG_zero_two c₀ c₁ (u := 1 - u)
      (by simp only [Complex.sub_re, Complex.one_re]; exact max_lt (by linarith) (by linarith))
    set G13 : ℂ := Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) /
      (1 + (α : ℂ) - u)
    have hinner : ∀ x ∈ Ioi (0 : ℝ),
        (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)) =
        ((x : ℂ) ^ ((1 - u) - 1) • (meijerG 2 0 ![] ![c₀, c₁] x : ℂ)) * G13 :=
      fun x (hx : 0 < x) ↦ by
      have hcongr : (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) * ((meijerG 2 0 ![] ![c₀, c₁] x *
            meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) : ℝ) : ℂ)) =
          (meijerG 2 0 ![] ![c₀, c₁] x : ℂ) *
            mellin (fun z : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (x * z) : ℂ)) u := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        rw [Complex.ofReal_mul, smul_eq_mul, mul_comm z x]; ring
      rw [hcongr,
        mellin_comp_mul_left (fun t : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t : ℂ)) u hx,
        hM13.2, smul_eq_mul, smul_eq_mul, show (1 - u) - 1 = -u by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
    change mellin (fun x : ℝ ↦ (meijerG 2 0 ![] ![c₀, c₁] x : ℂ)) (1 - u) * G13 = _
    rw [hM02.2, show (c₀ : ℂ) + (1 - u) = (c₀ : ℂ) + 1 - u by ring,
      show (c₁ : ℂ) + (1 - u) = (c₁ : ℂ) + 1 - u by ring]
    dsimp only [G13]; ring

private lemma continuousAt_integral_meijerG_zero_two_mul_meijerG_one_three
    {α b₀ b₁ c₀ c₁ z : ℝ} (hα : max (-b₀) (-b₁) < 1 + α)
    (hc₀ : max (-b₀) (-b₁) < 1 + c₀) (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hz : 0 < z) :
    ContinuousAt (fun z' : ℝ ↦ ∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z' * x)) z := by
  set C : ℝ := max 1 ((4 : ℝ) ^ b₁)
  have hbound_int : Integrable (fun x : ℝ ↦ C * (meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z / 2 * x))) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_meijerG_zero_two_mul_meijerG_one_three_unit hα hc₀ hc₁
      (half_pos hz)).const_mul C
  refine continuousAt_of_dominated (bound := fun x : ℝ ↦ C * (meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z / 2 * x))) ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_gt_nhds hz] with z' hz'
    have hcont : ContinuousOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z' * x)) (Ioi 0) :=
      (continuousOn_meijerG_zero_two c₀ c₁).mul
        ((continuousOn_meijerG_one_three hα).comp (continuousOn_const.mul continuousOn_id)
          fun x (hx : 0 < x) ↦ mem_Ioi.mpr (mul_pos hz' hx))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [Ioo_mem_nhds (half_lt_self hz) (lt_two_mul_self hz)] with z' hz'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hz'_pos : 0 < z' := (half_pos hz).trans hz'.1
    have hratio_ge : 1 ≤ z' / (z / 2) := (one_le_div (half_pos hz)).mpr hz'.1.le
    have hratio_le : z' / (z / 2) ≤ 4 := (div_le_iff₀ (half_pos hz)).mpr (by linarith [hz'.2])
    have hpow_le : (z' / (z / 2)) ^ b₁ ≤ C := by
      rcases le_or_gt 0 b₁ with hb₁ | hb₁
      · exact (Real.rpow_le_rpow (by linarith) hratio_le hb₁).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hratio_ge hb₁.le).trans (le_max_left _ _)
    have hbound := meijerG_one_three_le_of_le hα (mul_pos (half_pos hz) hx)
      (mul_le_mul_of_nonneg_right hz'.1.le hx.le)
    rw [mul_div_mul_right z' (z / 2) hx.ne'] at hbound
    rw [Real.norm_of_nonneg (mul_nonneg (meijerG_zero_two_pos c₀ c₁ hx).le
      (meijerG_one_three_pos hα (mul_pos hz'_pos hx)).le)]
    calc meijerG 2 0 ![] ![c₀, c₁] x * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z' * x)
        ≤ meijerG 2 0 ![] ![c₀, c₁] x *
            ((z' / (z / 2)) ^ b₁ * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z / 2 * x)) :=
          mul_le_mul_of_nonneg_left hbound (meijerG_zero_two_pos c₀ c₁ hx).le
      _ ≤ meijerG 2 0 ![] ![c₀, c₁] x *
            (C * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z / 2 * x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le
              (meijerG_one_three_pos hα (mul_pos (half_pos hz) hx)).le)
            (meijerG_zero_two_pos c₀ c₁ hx).le
      _ = C * (meijerG 2 0 ![] ![c₀, c₁] x *
            meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z / 2 * x)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun z' : ℝ ↦ z' * x)
      (g := fun y : ℝ ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y)
      ((continuousOn_meijerG_one_three hα).continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hz hx))) (by fun_prop))

private lemma continuous_gamma_vertical_pos {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_gamma_vertical_neg {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) - (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma verticalIntegrable_meijerG_three_three_kernel {α b₀ b₁ c₀ c₁ σ : ℝ}
    (hb₀ : -b₀ < σ) (hb₁ : -b₁ < σ) (hα : σ < 1 + α) (hc₀ : σ < 1 + c₀) (hc₁ : σ < 1 + c₁) :
    Complex.VerticalIntegrable
      (fun u : ℂ ↦ Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) *
        Complex.Gamma ((c₀ : ℂ) + 1 - u) * Complex.Gamma ((c₁ : ℂ) + 1 - u) /
        (1 + (α : ℂ) - u)) σ := by
  have h1_raw : Integrable (fun t : ℝ ↦
      Complex.Gamma (((b₀ + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : Integrable (fun t : ℝ ↦
      Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
    simpa [Complex.ofReal_add, add_assoc] using h1_raw
  have hcont_b₁ : Continuous (fun t : ℝ ↦
      Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical_pos (show 0 < b₁ + σ by linarith)).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  have hcont_c₀ : Continuous (fun t : ℝ ↦
      Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical_neg (show 0 < c₀ + 1 - σ by linarith)).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  have hcont_c₁ : Continuous (fun t : ℝ ↦
      Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical_neg (show 0 < c₁ + 1 - σ by linarith)).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  have hdenom : Continuous (fun t : ℝ ↦ 1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        (1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
    simp_rw [div_eq_mul_inv]
    exact (((h1.aestronglyMeasurable.mul hcont_b₁.aestronglyMeasurable).mul
      hcont_c₀.aestronglyMeasurable).mul hcont_c₁.aestronglyMeasurable).mul
      hdenom.measurable.inv.aestronglyMeasurable
  set M : ℝ := Real.Gamma (b₁ + σ) * Real.Gamma (c₀ + 1 - σ) * Real.Gamma (c₁ + 1 - σ) *
    (1 + α - σ)⁻¹
  refine (h1.norm.const_mul M).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  have hb₁_re : 0 < ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  have hc₀_re : 0 < ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  have hc₁_re : 0 < ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  have hα_pos : 0 < 1 + α - σ := sub_pos.mpr hα
  have hGb₁ : ‖Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.Gamma (b₁ + σ) := by
    simpa [add_assoc] using Complex.norm_Gamma_le_Gamma_re hb₁_re
  have hGc₀ : ‖Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.Gamma (c₀ + 1 - σ) := by
    simpa [sub_eq_add_neg, add_assoc] using Complex.norm_Gamma_le_Gamma_re hc₀_re
  have hGc₁ : ‖Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.Gamma (c₁ + 1 - σ) := by
    simpa [sub_eq_add_neg, add_assoc] using Complex.norm_Gamma_le_Gamma_re hc₁_re
  have hinv_le : ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ (1 + α - σ)⁻¹ := by
    refine inv_anti₀ hα_pos ?_
    calc 1 + α - σ = |(1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by
          simp [abs_of_pos hα_pos]
      _ ≤ ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
  have hprod_le :
      ‖Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
      ‖Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
      ‖Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
      ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ M :=
    mul_le_mul
      (mul_le_mul (mul_le_mul hGb₁ hGc₀ (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
        hGc₁ (norm_nonneg _)
        (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le))
      hinv_le (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (by linarith)).le)
        (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [norm_div, norm_mul, norm_mul, norm_mul, div_eq_mul_inv]
  calc ‖Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
      = (‖Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma ((c₀ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖Complex.Gamma ((c₁ : ℂ) + 1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
        ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) *
        ‖Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := by ring
    _ ≤ M * ‖Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ :=
        mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)

/-- Mellin-convolution evaluation of $G^{2,3}_{3,3}$ (Gradshteyn–Ryzhik Eq. 7.811.1): for
$\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$ and $z > 0$,
$G^{2,3}_{3,3}(z \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha) =
\int_0^\infty G^{2,0}_{0,2}(x \mid - ; c_0, c_1)\,
G^{2,1}_{1,3}(z x \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}x$. -/
theorem meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three
    {α b₀ b₁ c₀ c₁ z : ℝ} (hα : max (-b₀) (-b₁) < 1 + α)
    (hc₀ : max (-b₀) (-b₁) < 1 + c₀) (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hz : 0 < z) :
    meijerG 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] z =
      ∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x) := by
  have hsepG : MeijerGSeparated 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] := by
    rw [meijerGSeparated_iff]
    refine ⟨by decide, le_rfl, fun j k _ hk ↦ ?_⟩
    fin_cases j <;> fin_cases k
    · simpa using (le_max_left (-b₀) (-b₁)).trans_lt hc₁
    · simpa using (le_max_right (-b₀) (-b₁)).trans_lt hc₁
    · exact absurd hk (by decide)
    · simpa using (le_max_left (-b₀) (-b₁)).trans_lt hα
    · simpa using (le_max_right (-b₀) (-b₁)).trans_lt hα
    · exact absurd hk (by decide)
    · simpa using (le_max_left (-b₀) (-b₁)).trans_lt hc₀
    · simpa using (le_max_right (-b₀) (-b₁)).trans_lt hc₀
    · exact absurd hk (by decide)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsepG)
  set σ : ℝ := meijerGAbscissa 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α]
  have hσ_b₀ : -b₀ < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ_b₁ : -b₁ < σ := by simpa using hvalid.2.2.1 1 (by decide)
  have hσ_lo : max (-b₀) (-b₁) < σ := max_lt hσ_b₀ hσ_b₁
  have hσ_c₁ : σ < 1 + c₁ := by simpa [sub_neg_eq_add] using hvalid.2.2.2 0 (by decide)
  have hσ_α : σ < 1 + α := by simpa [sub_neg_eq_add] using hvalid.2.2.2 1 (by decide)
  have hσ_c₀ : σ < 1 + c₀ := by simpa [sub_neg_eq_add] using hvalid.2.2.2 2 (by decide)
  have hK : ∀ u : ℂ, u.re < 1 + α →
      Complex.meijerGKernel 2 3 (fun j : Fin 3 ↦ ((![-c₁, -α, -c₀] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ)) u =
      Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) *
        Complex.Gamma ((c₀ : ℂ) + 1 - u) * Complex.Gamma ((c₁ : ℂ) + 1 - u) /
        (1 + (α : ℂ) - u) := fun u hu ↦ by
    have hw_pos : 0 < (1 + (α : ℂ) - u).re := by simp; linarith
    have hw_ne : 1 + (α : ℂ) - u ≠ 0 := fun h ↦ by simp [h] at hw_pos
    have hΓw : Complex.Gamma (1 + (α : ℂ) - u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
    rw [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬ (2 : ℕ) < 2 by decide,
      show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    rw [show (1 : ℂ) - (-1 - (α : ℂ)) - u = (1 + (α : ℂ) - u) + 1 by ring,
      show (1 : ℂ) - -(α : ℂ) - u = 1 + (α : ℂ) - u by ring,
      show (1 : ℂ) - -(c₀ : ℂ) - u = (c₀ : ℂ) + 1 - u by ring,
      show (1 : ℂ) - -(c₁ : ℂ) - u = (c₁ : ℂ) + 1 - u by ring,
      Complex.Gamma_add_one (1 + (α : ℂ) - u) hw_ne]
    field_simp [hw_ne, hΓw]
  have hmellin : ∀ t : ℝ,
      mellin (fun z' : ℝ ↦ ((∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z' * x) : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 2 3 (fun j : Fin 3 ↦ ((![-c₁, -α, -c₀] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu1 : max (-b₀) (-b₁) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ_lo]
    have hu2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 + α := by simp [hσ_α]
    have hu3 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 + c₀ := by simp [hσ_c₀]
    have hu4 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 + c₁ := by simp [hσ_c₁]
    rw [(hasMellin_integral_meijerG_zero_two_mul_meijerG_one_three hu1 hu2 hu3 hu4).2, hK _ hu2]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 3 (fun j : Fin 3 ↦ ((![-c₁, -α, -c₀] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ))) σ :=
    (verticalIntegrable_meijerG_three_three_kernel hσ_b₀ hσ_b₁ hσ_α hσ_c₀ hσ_c₁).congr
      (Eventually.of_forall fun _ ↦ (hK _ (by simp [hσ_α])).symm)
  exact meijerG_eq_of_mellin hz hsepG
    (continuousAt_integral_meijerG_zero_two_mul_meijerG_one_three hα hc₀ hc₁ hz)
    (hasMellin_integral_meijerG_zero_two_mul_meijerG_one_three (u := (σ : ℂ))
      (by simpa using hσ_lo) (by simpa using hσ_α) (by simpa using hσ_c₀)
      (by simpa using hσ_c₁)).1
    hmellin hvert

/-- Scaled Mellin-convolution integral (Gradshteyn–Ryzhik Eq. 7.811.1): for
$\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$ and $\lambda, \mu > 0$,
$\int_0^\infty G^{2,0}_{0,2}(\lambda x \mid - ; c_0, c_1)\,
G^{2,1}_{1,3}(\mu x \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}x =
\lambda^{-1} G^{2,3}_{3,3}(\mu / \lambda \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha)$. -/
theorem integral_meijerG_zero_two_mul_meijerG_one_three {α b₀ b₁ c₀ c₁ lam μ : ℝ}
    (hα : max (-b₀) (-b₁) < 1 + α) (hc₀ : max (-b₀) (-b₁) < 1 + c₀)
    (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] (lam * x) *
        meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (μ * x) =
      lam⁻¹ * meijerG 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] (μ / lam) := by
  have himg : (fun x : ℝ ↦ lam * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hlam hx,
      fun hy ↦ ⟨y / lam, div_pos hy hlam, mul_div_cancel₀ y hlam.ne'⟩⟩
  have hchange :
      ∫ y in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] y *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (μ / lam * y) =
        ∫ x in Ioi (0 : ℝ), |lam| • (meijerG 2 0 ![] ![c₀, c₁] (lam * x) *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (μ / lam * (lam * x))) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ ((hasDerivAt_id' x).const_mul lam).congr_deriv (mul_one lam) |>.hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hlam.ne' h), himg]
  rw [meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three hα hc₀ hc₁
    (div_pos hμ hlam), hchange, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos hlam, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul,
    show μ / lam * (lam * x) = μ * x by field_simp]

/-- Strict positivity of $G^{2,3}_{3,3}(z \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha)$ on
$(0, \infty)$ throughout the convergence strip
$\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$. -/
theorem meijerG_three_three_pos {α b₀ b₁ c₀ c₁ z : ℝ} (hα : max (-b₀) (-b₁) < 1 + α)
    (hc₀ : max (-b₀) (-b₁) < 1 + c₀) (hc₁ : max (-b₀) (-b₁) < 1 + c₁) (hz : 0 < z) :
    0 < meijerG 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] z := by
  rw [meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three hα hc₀ hc₁ hz]
  have hint := integrableOn_meijerG_zero_two_mul_meijerG_one_three_unit hα hc₀ hc₁ hz
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, c₁] x *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x)) ∩ Ioi 0 :=
      fun x hx ↦ ⟨(mul_pos (meijerG_zero_two_pos c₀ c₁ hx.1)
        (meijerG_one_three_pos hα (mul_pos hz hx.1))).ne', hx.1⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact mul_nonneg (meijerG_zero_two_pos c₀ c₁ hx).le
      (meijerG_one_three_pos hα (mul_pos hz hx)).le
  · exact hint

/-- Continuity of $z \mapsto G^{2,3}_{3,3}(z \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha)$ on
$(0, \infty)$ throughout the convergence strip
$\max(-b_0, -b_1) < \min(1 + \alpha, 1 + c_0, 1 + c_1)$. -/
theorem continuousOn_meijerG_three_three {α b₀ b₁ c₀ c₁ : ℝ} (hα : max (-b₀) (-b₁) < 1 + α)
    (hc₀ : max (-b₀) (-b₁) < 1 + c₀) (hc₁ : max (-b₀) (-b₁) < 1 + c₁) :
    ContinuousOn (fun z ↦ meijerG 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] z) (Ioi 0) :=
  ContinuousOn.congr
    (f := fun z ↦ ∫ x in Ioi (0 : ℝ), meijerG 2 0 ![] ![c₀, c₁] x *
      meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] (z * x))
    (fun _ hz ↦
      (continuousAt_integral_meijerG_zero_two_mul_meijerG_one_three
        hα hc₀ hc₁ hz).continuousWithinAt)
    (fun _ hz ↦
      meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three hα hc₀ hc₁ hz)

/-! ### Part 2: Sharpness — pole collision and non-integrability beyond the convergence strip -/

/-- Pole-separation failure for
$G^{2,3}_{3,3}(\cdot \mid -c_1, -\alpha, -c_0 ; b_0, b_1, -1 - \alpha)$ whenever
$1 + c_0 \le -b_1$: the upper pole at $1 - (-c_0) = 1 + c_0$ collides with or crosses the lower
pole at $-b_1$. -/
theorem not_meijerGSeparated_three_three_of_le {α b₀ b₁ c₀ c₁ : ℝ} (h : 1 + c₀ ≤ -b₁) :
    ¬ MeijerGSeparated 2 3 ![-c₁, -α, -c₀] ![b₀, b₁, -1 - α] := by
  intro hsep
  rw [meijerGSeparated_iff] at hsep
  have hlt := hsep.2.2 2 1 (by decide) (by decide)
  simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
    Matrix.tail_cons, sub_neg_eq_add] at hlt
  linarith

private lemma meijerG_zero_two_swap (b₀ b₁ z : ℝ) :
    meijerG 2 0 ![] ![b₀, b₁] z = meijerG 2 0 ![] ![b₁, b₀] z := by
  have heq : (![b₁, b₀] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![b₀, b₁] := by
    funext k; fin_cases k <;> simp
  have hcomp := meijerG_comp_equiv 2 0 ![] ![b₁, b₀] (Equiv.refl (Fin 0)) (fun j ↦ Fin.elim0 j)
    (Equiv.swap (0 : Fin 2) 1) (fun k ↦ by fin_cases k <;> decide) z
  simpa [heq] using hcomp

private lemma meijerG_zero_two_first_zero_shift (c₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    meijerG 2 0 ![] ![c₀, 0] t = t ^ c₀ * meijerG 2 0 ![] ![-c₀, 0] t := by
  have ha : (fun j : Fin 0 ↦ (![] j : ℝ) + c₀) = ![] := funext fun j ↦ Fin.elim0 j
  have hb : (fun k : Fin 2 ↦ (![0, -c₀] k : ℝ) + c₀) = ![c₀, 0] := by
    funext k; fin_cases k <;> simp
  have hs := meijerG_shift 2 0 ![] ![0, -c₀] c₀ ht (Or.inl ⟨by norm_num, by norm_num⟩)
  rw [ha, hb, meijerG_zero_two_swap 0 (-c₀) t] at hs
  exact hs

/-- Non-integrability of the Mellin-convolution integrand beyond the pole-separation boundary:
when $\alpha > 0$, $b_0 \ge 0$, $c_0 \le -1$, and $\lambda, \mu > 0$, the product
$x \mapsto G^{2,0}_{0,2}(\lambda x \mid - ; c_0, 0)\,
G^{2,1}_{1,3}(\mu x \mid -\alpha ; b_0, 0, -1 - \alpha)$ is bounded below on $(0, 1)$ by a
positive multiple of $x^{-1}$ and is therefore not integrable on $(0, \infty)$. -/
theorem not_integrableOn_meijerG_zero_two_mul_meijerG_one_three {α b₀ c₀ lam μ : ℝ}
    (hα : 0 < α) (hb₀ : 0 ≤ b₀) (hc₀ : c₀ ≤ -1) (hlam : 0 < lam) (hμ : 0 < μ) :
    ¬ IntegrableOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, 0] (lam * x) *
      meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x)) (Ioi 0) := by
  intro hint
  have hsep_b : max (-b₀) (-(0 : ℝ)) < 1 + α := max_lt (by linarith) (by linarith)
  set C₁ : ℝ := (α + 1)⁻¹ * meijerG 2 0 ![] ![b₀, 0] μ
  have hC₁_pos : 0 < C₁ :=
    mul_pos (inv_pos.mpr (by linarith)) (meijerG_zero_two_pos b₀ 0 hμ)
  have hlower_one_three : ∀ x ∈ Ioo (0 : ℝ) 1,
      C₁ ≤ meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x) := fun x hx ↦ by
    rw [meijerG_one_three_eq_integral_meijerG_zero_two hsep_b (mul_pos hμ hx.1)]
    have hrpow_int : IntegrableOn (fun w : ℝ ↦ w ^ α) (Ioo 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (show -1 < α by linarith) (a := 0) (b :=
        1)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
      exact h.congr_set_ae Ioo_ae_eq_Ioc
    have hrpow_val : ∫ w in Ioo (0 : ℝ) 1, w ^ α = (α + 1)⁻¹ := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        integral_rpow (Or.inl (show -1 < α by linarith))]
      rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
    have hconst_int : IntegrableOn (fun w : ℝ ↦ w ^ α * meijerG 2 0 ![] ![b₀, 0] μ) (Ioo 0 1) :=
      hrpow_int.mul_const _
    calc C₁ = ∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, 0] μ := by
          rw [integral_mul_const, hrpow_val]
      _ ≤ ∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, 0] (μ * x * w) := by
          refine setIntegral_mono_on hconst_int
            (integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul hsep_b (mul_pos hμ hx.1))
            measurableSet_Ioo fun w hw ↦ ?_
          have hxw_le : μ * x * w ≤ μ := by
            have h1 : x * w ≤ 1 := by nlinarith [hx.2, hw.1, hw.2]
            calc μ * x * w = μ * (x * w) := by ring
              _ ≤ μ * 1 := mul_le_mul_of_nonneg_left h1 hμ.le
              _ = μ := mul_one μ
          exact mul_le_mul_of_nonneg_left
            (antitoneOn_meijerG_zero_two_zero b₀ (mul_pos (mul_pos hμ hx.1) hw.1) hμ hxw_le)
            (Real.rpow_nonneg hw.1.le _)
  set C₂ : ℝ := lam ^ c₀ * meijerG 2 0 ![] ![-c₀, 0] lam
  have hC₂_pos : 0 < C₂ :=
    mul_pos (Real.rpow_pos_of_pos hlam _) (meijerG_zero_two_pos (-c₀) 0 hlam)
  have hlower_zero_two : ∀ x ∈ Ioo (0 : ℝ) 1,
      C₂ * x⁻¹ ≤ meijerG 2 0 ![] ![c₀, 0] (lam * x) := fun x hx ↦ by
    rw [meijerG_zero_two_first_zero_shift c₀ (mul_pos hlam hx.1),
      Real.mul_rpow hlam.le hx.1.le]
    have hxinv_le : x⁻¹ ≤ x ^ c₀ := by
      rw [← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hc₀
    have hanti : meijerG 2 0 ![] ![-c₀, 0] lam ≤ meijerG 2 0 ![] ![-c₀, 0] (lam * x) :=
      antitoneOn_meijerG_zero_two_zero (-c₀) (mul_pos hlam hx.1) hlam
        (by nlinarith [hx.2])
    calc C₂ * x⁻¹ = (lam ^ c₀ * x⁻¹) * meijerG 2 0 ![] ![-c₀, 0] lam := by
          dsimp only [C₂]; ring
      _ ≤ (lam ^ c₀ * x ^ c₀) * meijerG 2 0 ![] ![-c₀, 0] (lam * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxinv_le (Real.rpow_nonneg hlam.le _)) hanti
            (meijerG_zero_two_pos (-c₀) 0 hlam).le
            (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hx.1.le _))
  set C : ℝ := C₂ * C₁
  have hC_pos : 0 < C := mul_pos hC₂_pos hC₁_pos
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ meijerG 2 0 ![] ![c₀, 0] (lam * x) *
      meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x)) (Ioo 0 1) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := by
    refine (hint_Ioo.const_mul C⁻¹).mono' (measurable_inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le)]
    have hprod_ge : C * x⁻¹ ≤ meijerG 2 0 ![] ![c₀, 0] (lam * x) *
        meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x) := by
      calc C * x⁻¹ = (C₂ * x⁻¹) * C₁ := by dsimp only [C]; ring
        _ ≤ meijerG 2 0 ![] ![c₀, 0] (lam * x) *
              meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x) :=
            mul_le_mul (hlower_zero_two x hx) (hlower_one_three x hx) hC₁_pos.le
              (meijerG_zero_two_pos c₀ 0 (mul_pos hlam hx.1)).le
    calc x⁻¹ = C⁻¹ * (C * x⁻¹) := by field_simp [hC_pos.ne']
      _ ≤ C⁻¹ * (meijerG 2 0 ![] ![c₀, 0] (lam * x) *
            meijerG 2 1 ![-α] ![b₀, 0, -1 - α] (μ * x)) :=
          mul_le_mul_of_nonneg_left hprod_ge (inv_nonneg.mpr hC_pos.le)
  have hinv_Ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) :=
    hinv_int.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hinv_interval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_Ioc
  rw [intervalIntegrable_inv_iff] at hinv_interval
  rcases hinv_interval with h0 | h0
  · exact zero_ne_one h0
  · exact h0 (by simp)

end Real

end
