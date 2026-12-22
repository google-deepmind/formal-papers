module

public import PaperLib.Analysis.SpecialFunctions.MeijerG.Reductions

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
# Erdélyi–Kober Integrals of Meijer $G$-Functions ($G^{2,1}_{1,3}$ and $G^{2,2}_{2,4}$)

This module extends the Mellin–Barnes theory of `Real.meijerG` under standard Lean axioms with
monotonicity of $G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ and two canonical Erdélyi–Kober integral
evaluations (Prudnikov–Brychkov–Marichev Vol. 3 §2.24.2):

* the truncated power integral of $G^{2,0}_{0,2}$ producing $G^{2,1}_{1,3}$;
* the cumulative integral of $G^{2,1}_{1,3}$ producing $G^{2,2}_{2,4}$.

## Main declarations

* `Real.strictAntiOn_meijerG_zero_two_zero`, `Real.antitoneOn_meijerG_zero_two_zero`:
  strict antitone monotonicity of $z \mapsto G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ on $(0, \infty)$.
* `Real.hasMellin_integral_Ioo_meijerG_zero_two`,
  `Real.meijerG_one_three_eq_integral_meijerG_zero_two`,
  `Real.integral_Ioo_rpow_mul_meijerG_zero_two`, `Real.meijerG_one_three_pos`,
  `Real.continuousOn_meijerG_one_three`, `Real.hasMellin_meijerG_one_three`,
  `Real.integrableOn_rpow_mul_meijerG_one_three`:
  complex Mellin transform, Erdélyi–Kober integral representation
  $G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha) =
  \int_0^1 w^\alpha G^{2,0}_{0,2}(z w \mid - ; b_0, b_1)\,\mathrm{d}w$, scaled $(0, T)$ integral,
  positivity, continuity, Mellin transform, and Mellin-strip integrability for $G^{2,1}_{1,3}$.
* `Real.meijerG_two_four_eq_integral_meijerG_one_three`, `Real.integral_Ioo_meijerG_one_three`,
  `Real.meijerG_two_four_pos`, `Real.continuousOn_meijerG_two_four`:
  cumulative integral representation
  $G^{2,2}_{2,4}(z \mid 1, 1 - \alpha ; b_0 + 1, b_1 + 1, -\alpha, 0) =
  \int_0^z G^{2,1}_{1,3}(t \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}t$, positivity, and
  continuity on $(0, \infty)$.
* `Real.meijerG_one_three_neg_half_half_zero`, `Real.meijerG_two_four_one_half_zero_one_pos`:
  concrete closed-form and non-vacuity witnesses.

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

/-! ### Part 1: Strict antitone monotonicity of $G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ -/

/-- Strict antitone monotonicity of $z \mapsto G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ on $(0, \infty)$,
following from $\frac{\mathrm{d}}{\mathrm{d}z} G^{2,0}_{0,2}(z \mid - ; b_0, 0) =
-G^{2,0}_{0,2}(z \mid - ; b_0 - 1, 0) < 0$. -/
theorem strictAntiOn_meijerG_zero_two_zero (b₀ : ℝ) :
    StrictAntiOn (fun z ↦ meijerG 2 0 ![] ![b₀, 0] z) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) (continuousOn_meijerG_zero_two b₀ 0) ?_
  intro z hz
  rw [interior_Ioi] at hz
  rw [(hasDerivAt_meijerG_zero_two_zero b₀ hz).deriv]
  exact neg_lt_zero.mpr (meijerG_zero_two_pos (b₀ - 1) 0 hz)

/-- Antitone monotonicity of $z \mapsto G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ on $(0, \infty)$. -/
theorem antitoneOn_meijerG_zero_two_zero (b₀ : ℝ) :
    AntitoneOn (fun z ↦ meijerG 2 0 ![] ![b₀, 0] z) (Ioi 0) :=
  (strictAntiOn_meijerG_zero_two_zero b₀).antitoneOn

/-! ### Part 2: Erdélyi–Kober truncated power integral of $G^{2,0}_{0,2}$ ($G^{2,1}_{1,3}$) -/

private lemma measurable_cpow_pair {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ f a ^ g a := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c :=
  measurable_cpow_pair Complex.continuous_ofReal.measurable measurable_const

private lemma continuous_gamma_vertical_shift {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma verticalIntegrable_gamma_add_mul_gamma_add {b₀ b₁ σ : ℝ} (h₀ : -b₀ < σ)
    (h₁ : -b₁ < σ) :
    Complex.VerticalIntegrable
      (fun u : ℂ ↦ Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u)) σ := by
  have h1 : Integrable (fun t : ℝ ↦
      Complex.Gamma (((b₀ + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1' : Integrable (fun t : ℝ ↦
      Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
    simpa [Complex.ofReal_add, add_assoc] using h1
  have hcont2 : Continuous (fun t : ℝ ↦
      Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical_shift (show 0 < b₁ + σ by linarith)).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  refine (h1'.norm.const_mul (Real.Gamma (b₁ + σ))).mono'
    (h1'.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  have hre : 0 < ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  exact mul_le_mul_of_nonneg_right
    (by simpa [add_assoc] using Complex.norm_Gamma_le_Gamma_re hre) (norm_nonneg _)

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

private lemma integrableOn_Ioo_zero_one_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun w : ℝ ↦ w ^ r) (Ioo 0 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.congr_set_ae Ioo_ae_eq_Ioc

private lemma integral_Ioo_zero_one_cpow {c : ℂ} (hc : -1 < c.re) :
    ∫ w in Ioo (0 : ℝ) 1, (w : ℂ) ^ c = (c + 1)⁻¹ := by
  have hc1_pos : 0 < (c + 1).re := by simp; linarith
  have hc1_ne : c + 1 ≠ 0 := fun h ↦ by simp [h] at hc1_pos
  have hIoc : ∫ w in Ioo (0 : ℝ) 1, (w : ℂ) ^ c = ∫ w in (0 : ℝ)..1, (w : ℂ) ^ c := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (c + 1) / (c + 1)) ((x : ℂ) ^ c) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (c + 1))
        ((c + 1) * (x : ℂ) ^ ((c + 1) - 1)) x := by
      have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := c + 1)
        (Or.inl (by simpa using hx.1))).comp_ofReal
      simpa using h
    refine (h1.div_const (c + 1)).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hc1_ne]
  have hint : IntervalIntegrable (fun w : ℝ ↦ (w : ℂ) ^ c) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine (integrableOn_Ioo_zero_one_rpow hc).mono'
      (measurable_cpow_const_ofReal c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
  have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (c + 1) / (c + 1)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (c + 1).re / ‖c + 1‖) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hc1_pos.le).tendsto 0).div_const ‖c + 1‖
      rw [Real.zero_rpow hc1_pos.ne', zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (c + 1) / (c + 1)) (𝓝[<] 1) (𝓝 ((c + 1)⁻¹)) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (c + 1) / (c + 1)) 1 :=
      ((Complex.continuousAt_ofReal_cpow_const 1 (c + 1) (Or.inr one_ne_zero)).div_const _)
    simpa [Complex.ofReal_one, Complex.one_cpow, one_div] using
      hc1.tendsto.mono_left nhdsWithin_le_nhds
  rw [hIoc, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint h0 h1,
    sub_zero]

private lemma integrable_mellin_ek_prod {α b₀ b₁ : ℝ} {u : ℂ}
    (h1 : max (-b₀) (-b₁) < u.re) (h2 : u.re < 1 + α) :
    Integrable (Function.uncurry fun z w : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hcont_on : ContinuousOn (Function.uncurry fun z w : ℝ ↦
      (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ))
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    have h1c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (u - 1))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_fst).continuousOn
        fun p hp ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp.1)))
    have h2c : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ α) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      continuousOn_snd.rpow_const fun p hp ↦ Or.inl hp.2.1.ne'
    have h3c : ContinuousOn (fun p : ℝ × ℝ ↦ meijerG 2 0 ![] ![b₀, b₁] (p.1 * p.2))
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      (continuousOn_meijerG_zero_two b₀ b₁).comp (continuousOn_fst.mul continuousOn_snd)
        fun p hp ↦ mem_Ioi.mpr (mul_pos hp.1 hp.2.1)
    exact h1c.mul (Complex.continuous_ofReal.comp_continuousOn (h2c.mul h3c))
  have haesm : AEStronglyMeasurable (Function.uncurry fun z w : ℝ ↦
      (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hcont_on.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [MeasureTheory.integrable_prod_iff' haesm]
  have hM := hasMellin_meijerG_zero_two b₀ b₁ (u := (u.re : ℂ)) (by simpa using h1)
  have hslice : ∀ w ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun z : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)) (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), ‖(z : ℂ) ^ (u - 1) *
          ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)‖) =
        w ^ (α - u.re) * (Real.Gamma (b₀ + u.re) * Real.Gamma (b₁ + u.re)) := fun w hw ↦ by
    have hconv_w : MellinConvergent (fun z : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] (w * z) : ℂ))
        (u.re : ℂ) := (MellinConvergent.comp_mul_left hw.1).mpr hM.1
    have hreal_w : IntegrableOn (fun z : ℝ ↦
        w ^ α * (z ^ (u.re - 1) * meijerG 2 0 ![] ![b₀, b₁] (z * w))) (Ioi 0) := by
      refine IntegrableOn.congr_fun ((Complex.reCLM.integrable_comp hconv_w).const_mul (w ^ α))
        (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
      simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm z w]
    have hcont_z : ContinuousOn (fun z : ℝ ↦
        (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)) (Ioi 0) :=
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun z (hz : 0 < z) ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hz))).mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          ((continuousOn_meijerG_zero_two b₀ b₁).comp (continuousOn_id.mul continuousOn_const)
            fun z (hz : 0 < z) ↦ mem_Ioi.mpr (mul_pos hz hw.1))))
    have hnorm_eq : ∀ z ∈ Ioi (0 : ℝ),
        ‖(z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)‖ =
        w ^ α * (z ^ (u.re - 1) * meijerG 2 0 ![] ![b₀, b₁] (z * w)) := fun z (hz : 0 < z) ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _)
          (meijerG_zero_two_pos b₀ b₁ (mul_pos hz hw.1)).le)]
      ring
    refine ⟨hreal_w.mono' (hcont_z.aestronglyMeasurable measurableSet_Ioi) ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hnorm_eq z hz).le
    · rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul]
      have hscale : ∫ z in Ioi (0 : ℝ), z ^ (u.re - 1) * meijerG 2 0 ![] ![b₀, b₁] (z * w) =
          w ^ (-u.re) * (Real.Gamma (b₀ + u.re) * Real.Gamma (b₁ + u.re)) := by
        have hm := mellin_comp_mul_left (fun t : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] t : ℂ))
          (u.re : ℂ) hw.1
        rw [hM.2] at hm
        have hre := congrArg Complex.re hm
        have hlhs : mellin (fun z : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] (w * z) : ℂ)) (u.re : ℂ) =
            ((∫ z in Ioi (0 : ℝ), z ^ (u.re - 1) * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ) := by
          rw [mellin, ← integral_ofReal_complex]
          refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
          rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul, mul_comm w z]
        rw [hlhs, Complex.ofReal_re, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hw.1.le,
          ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
          ← Complex.ofReal_mul, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
        exact hre
      rw [hscale, ← mul_assoc, ← Real.rpow_add hw.1, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact (hslice w hw).1
  · refine IntegrableOn.congr_fun
      ((integrableOn_Ioo_zero_one_rpow (show -1 < α - u.re by linarith)).mul_const
        (Real.Gamma (b₀ + u.re) * Real.Gamma (b₁ + u.re)))
      (fun w hw ↦ (hslice w hw).2.symm) measurableSet_Ioo

/-- Complex Mellin transform of the Erdélyi–Kober truncated power integral of $G^{2,0}_{0,2}$:
for $\max(-b_0, -b_1) < \mathrm{Re}(u) < 1 + \alpha$,
$\mathcal{M}\!\left[z \mapsto \int_0^1 w^\alpha G^{2,0}_{0,2}(z w \mid - ; b_0, b_1)\,
\mathrm{d}w\right](u) = \Gamma(b_0 + u)\,\Gamma(b_1 + u) / (1 + \alpha - u)$. -/
theorem hasMellin_integral_Ioo_meijerG_zero_two {α b₀ b₁ : ℝ} {u : ℂ}
    (h1 : max (-b₀) (-b₁) < u.re) (h2 : u.re < 1 + α) :
    HasMellin
      (fun z : ℝ ↦ ((∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ))
      u (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) / (1 + (α : ℂ) - u)) := by
  have hprod := integrable_mellin_ek_prod (α := α) (b₀ := b₀) (b₁ := b₁) h1 h2
  have hlhs : ∀ z ∈ Ioi (0 : ℝ),
      ∫ w in Ioo (0 : ℝ) 1,
        (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ) =
      (z : ℂ) ^ (u - 1) •
        ((∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ) :=
    fun z _ ↦ by rw [integral_const_mul, integral_ofReal_complex, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hlhs z hz
  · rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hlhs,
      MeasureTheory.integral_integral_swap hprod]
    have hM := hasMellin_meijerG_zero_two b₀ b₁ h1
    have hinner : ∀ w ∈ Ioo (0 : ℝ) 1,
        (∫ z in Ioi (0 : ℝ),
          (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)) =
        (w : ℂ) ^ ((α : ℂ) - u) *
          (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u)) := fun w hw ↦ by
      have hcongr : (∫ z in Ioi (0 : ℝ),
            (z : ℂ) ^ (u - 1) * ((w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)) =
          ((w ^ α : ℝ) : ℂ) *
            mellin (fun z : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] (w * z) : ℂ)) u := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        rw [Complex.ofReal_mul, smul_eq_mul, mul_comm z w]; ring
      rw [hcongr,
        mellin_comp_mul_left (fun t : ℝ ↦ (meijerG 2 0 ![] ![b₀, b₁] t : ℂ)) u hw.1, hM.2,
        smul_eq_mul, Complex.ofReal_cpow hw.1.le, ← mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hw.1.ne'), ← sub_eq_add_neg]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const,
      integral_Ioo_zero_one_cpow (by simp; linarith),
      show (α : ℂ) - u + 1 = 1 + (α : ℂ) - u by ring, inv_mul_eq_div]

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

private lemma continuousAt_integral_Ioo_meijerG_zero_two {α b₀ b₁ z : ℝ}
    (hsep : max (-b₀) (-b₁) < 1 + α) (hz : 0 < z) :
    ContinuousAt
      (fun x : ℝ ↦ ∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (x * w)) z := by
  set C : ℝ := max 1 ((4 : ℝ) ^ b₁)
  have hbound_int : Integrable (fun w : ℝ ↦
      C * (w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z / 2 * w))) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul hsep (half_pos hz)).const_mul C
  refine continuousAt_of_dominated (bound := fun w : ℝ ↦
      C * (w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z / 2 * w))) ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_gt_nhds hz] with x hx
    have hcont : ContinuousOn (fun w : ℝ ↦ w ^ α * meijerG 2 0 ![] ![b₀, b₁] (x * w)) (Ioo 0 1) :=
      (continuousOn_id.rpow_const fun w (hw : w ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hw.1.ne').mul
        ((continuousOn_meijerG_zero_two b₀ b₁).comp (continuousOn_const.mul continuousOn_id)
          fun w (hw : w ∈ Ioo (0 : ℝ) 1) ↦ mem_Ioi.mpr (mul_pos hx hw.1))
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhds (half_lt_self hz) (lt_two_mul_self hz)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hx_pos : 0 < x := (half_pos hz).trans hx.1
    have hxw_pos : 0 < x * w := mul_pos hx_pos hw.1
    have hzw_pos : 0 < z / 2 * w := mul_pos (half_pos hz) hw.1
    have hshift : ∀ t : ℝ, 0 < t →
        meijerG 2 0 ![] ![b₀, b₁] t = t ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] t := fun t ht ↦ by
      have ha : (fun j : Fin 0 ↦ (![] j : ℝ) + b₁) = ![] := funext fun j ↦ Fin.elim0 j
      have hb : (fun k : Fin 2 ↦ (![b₀ - b₁, 0] k : ℝ) + b₁) = ![b₀, b₁] := by
        funext k; fin_cases k <;> simp
      have hs := meijerG_shift 2 0 ![] ![b₀ - b₁, 0] b₁ ht (Or.inl ⟨by norm_num, by norm_num⟩)
      rwa [ha, hb] at hs
    have hanti : meijerG 2 0 ![] ![b₀ - b₁, 0] (x * w) ≤
        meijerG 2 0 ![] ![b₀ - b₁, 0] (z / 2 * w) :=
      antitoneOn_meijerG_zero_two_zero (b₀ - b₁) hzw_pos hxw_pos
        (mul_le_mul_of_nonneg_right hx.1.le hw.1.le)
    have hratio_ge : 1 ≤ x / (z / 2) := (one_le_div (half_pos hz)).mpr hx.1.le
    have hratio_le : x / (z / 2) ≤ 4 := (div_le_iff₀ (half_pos hz)).mpr (by linarith [hx.2])
    have hpow_le : (x / (z / 2)) ^ b₁ ≤ C := by
      rcases le_or_gt 0 b₁ with hb₁ | hb₁
      · exact (Real.rpow_le_rpow (by linarith) hratio_le hb₁).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hratio_ge hb₁.le).trans (le_max_left _ _)
    have hratio_eq : x / (z / 2) * (z / 2 * w) = x * w := by field_simp [(half_pos hz).ne']
    have hpow_mul : (x * w) ^ b₁ = (x / (z / 2)) ^ b₁ * (z / 2 * w) ^ b₁ := by
      rw [← Real.mul_rpow (by positivity) hzw_pos.le, hratio_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _)
      (meijerG_zero_two_pos b₀ b₁ hxw_pos).le), hshift (x * w) hxw_pos, hshift (z / 2 * w) hzw_pos,
      hpow_mul]
    have hle1 : (x / (z / 2)) ^ b₁ * (z / 2 * w) ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] (x * w) ≤
        C * ((z / 2 * w) ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] (z / 2 * w)) := by
      rw [mul_assoc]
      exact mul_le_mul hpow_le
        (mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg hzw_pos.le _))
        (mul_nonneg (Real.rpow_nonneg hzw_pos.le _)
          (meijerG_zero_two_pos (b₀ - b₁) 0 hxw_pos).le)
        (le_trans zero_le_one (le_max_left _ _))
    calc w ^ α * ((x / (z / 2)) ^ b₁ * (z / 2 * w) ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] (x * w))
        ≤ w ^ α * (C * ((z / 2 * w) ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] (z / 2 * w))) :=
          mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hw.1.le _)
      _ = C * (w ^ α * ((z / 2 * w) ^ b₁ * meijerG 2 0 ![] ![b₀ - b₁, 0] (z / 2 * w))) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun x : ℝ ↦ x * w)
      (g := fun y : ℝ ↦ meijerG 2 0 ![] ![b₀, b₁] y)
      ((continuousOn_meijerG_zero_two b₀ b₁).continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hz hw.1))) (by fun_prop))

/-- Erdélyi–Kober truncated power integral evaluation (Prudnikov Vol. 3 §2.24.2): for
$\max(-b_0, -b_1) < 1 + \alpha$ and $z > 0$,
$G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha) =
\int_0^1 w^\alpha G^{2,0}_{0,2}(z w \mid - ; b_0, b_1)\,\mathrm{d}w$. -/
theorem meijerG_one_three_eq_integral_meijerG_zero_two {α b₀ b₁ z : ℝ}
    (hsep : max (-b₀) (-b₁) < 1 + α) (hz : 0 < z) :
    meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z =
      ∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) := by
  have hsepG : MeijerGSeparated 2 1 ![-α] ![b₀, b₁, -1 - α] := by
    rw [meijerGSeparated_iff]
    refine ⟨by decide, le_rfl, fun j k hj hk ↦ ?_⟩
    fin_cases j; fin_cases k
    · simpa using (le_max_left (-b₀) (-b₁)).trans_lt hsep
    · simpa using (le_max_right (-b₀) (-b₁)).trans_lt hsep
    · exact absurd hk (by decide)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsepG)
  set σ : ℝ := meijerGAbscissa 2 1 ![-α] ![b₀, b₁, -1 - α]
  have hσ0 : -b₀ < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ1 : -b₁ < σ := by simpa using hvalid.2.2.1 1 (by decide)
  have hσ_lo : max (-b₀) (-b₁) < σ := max_lt hσ0 hσ1
  have hσ_hi : σ < 1 + α := by simpa [sub_neg_eq_add] using hvalid.2.2.2 0 (by decide)
  have hK : ∀ u : ℂ, u.re < 1 + α →
      Complex.meijerGKernel 2 1 (fun j : Fin 1 ↦ ((![-α] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ)) u =
      Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) / (1 + (α : ℂ) - u) :=
    fun u hu ↦ by
      have hw_pos : 0 < (1 + (α : ℂ) - u).re := by simp; linarith
      have hw_ne : 1 + (α : ℂ) - u ≠ 0 := fun h ↦ by simp [h] at hw_pos
      have hΓw : Complex.Gamma (1 + (α : ℂ) - u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
      rw [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬ (2 : ℕ) < 2 by decide,
        Nat.zero_lt_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      rw [show (1 : ℂ) - (-1 - (α : ℂ)) - u = (1 + (α : ℂ) - u) + 1 by ring,
        show (1 : ℂ) - -(α : ℂ) - u = 1 + (α : ℂ) - u by ring,
        Complex.Gamma_add_one (1 + (α : ℂ) - u) hw_ne]
      field_simp [hw_ne, hΓw]
  have hmellin : ∀ t : ℝ,
      mellin (fun x : ℝ ↦
        ((∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (x * w) : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 2 1 (fun j : Fin 1 ↦ ((![-α] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu1 : max (-b₀) (-b₁) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ_lo]
    have hu2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 + α := by simp [hσ_hi]
    rw [(hasMellin_integral_Ioo_meijerG_zero_two hu1 hu2).2, hK _ hu2]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 1 (fun j : Fin 1 ↦ ((![-α] j : ℝ) : ℂ))
        (fun k : Fin 3 ↦ ((![b₀, b₁, -1 - α] k : ℝ) : ℂ))) σ := by
    have hΓ2 := verticalIntegrable_gamma_add_mul_gamma_add hσ0 hσ1
    have hdenom : Continuous (fun t : ℝ ↦ 1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          (1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
      simp_rw [div_eq_mul_inv]
      exact hΓ2.aestronglyMeasurable.mul hdenom.measurable.inv.aestronglyMeasurable
    have hdiv : Complex.VerticalIntegrable
        (fun u : ℂ ↦ Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) /
          (1 + (α : ℂ) - u)) σ := by
      refine (hΓ2.norm.const_mul (1 + α - σ)⁻¹).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
      have hpos : 0 < 1 + α - σ := sub_pos.mpr hσ_hi
      have hnorm_d : 1 + α - σ ≤ ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        calc 1 + α - σ = |(1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by
              simp [abs_of_pos hpos]
          _ ≤ ‖1 + (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hnorm_d) (norm_nonneg _)
    exact hdiv.congr (Eventually.of_forall fun _ ↦ (hK _ (by simp [hσ_hi])).symm)
  exact meijerG_eq_of_mellin hz hsepG (continuousAt_integral_Ioo_meijerG_zero_two hsep hz)
    (hasMellin_integral_Ioo_meijerG_zero_two (u := (σ : ℂ))
      (by simpa using hσ_lo) (by simpa using hσ_hi)).1
    hmellin hvert

/-- Scaled Erdélyi–Kober power integral on $(0, T)$: for $\max(-b_0, -b_1) < 1 + \alpha$ and
$T > 0$, $\int_0^T t^\alpha G^{2,0}_{0,2}(t \mid - ; b_0, b_1)\,\mathrm{d}t =
T^{1 + \alpha} G^{2,1}_{1,3}(T \mid -\alpha ; b_0, b_1, -1 - \alpha)$. -/
theorem integral_Ioo_rpow_mul_meijerG_zero_two {α b₀ b₁ T : ℝ}
    (hsep : max (-b₀) (-b₁) < 1 + α) (hT : 0 < T) :
    ∫ t in Ioo (0 : ℝ) T, t ^ α * meijerG 2 0 ![] ![b₀, b₁] t =
      T ^ (1 + α) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] T := by
  have himg : (fun w : ℝ ↦ T * w) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) T := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨w, ⟨hw0, hw1⟩, htw⟩ ↦ htw ▸ ⟨mul_pos hT hw0, by nlinarith⟩, fun ⟨ht0, htT⟩ ↦
      ⟨t / T, ⟨div_pos ht0 hT, (div_lt_one hT).mpr htT⟩, mul_div_cancel₀ t hT.ne'⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun w _ ↦ ((hasDerivAt_id' w).const_mul T).congr_deriv (mul_one T) |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hT.ne' h),
    meijerG_one_three_eq_integral_meijerG_zero_two hsep hT, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  rw [smul_eq_mul, abs_of_pos hT, Real.mul_rpow hT.le hw.1.le, Real.rpow_add hT, Real.rpow_one]
  ring

/-- Strict positivity of $G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha)$ on $(0, \infty)$
whenever $\max(-b_0, -b_1) < 1 + \alpha$. -/
theorem meijerG_one_three_pos {α b₀ b₁ z : ℝ} (hsep : max (-b₀) (-b₁) < 1 + α) (hz : 0 < z) :
    0 < meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z := by
  rw [meijerG_one_three_eq_integral_meijerG_zero_two hsep hz]
  have hint := integrableOn_Ioo_rpow_mul_meijerG_zero_two_mul hsep hz
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun w : ℝ ↦ w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w)) ∩ Ioo 0 1 :=
      fun w hw ↦ ⟨(mul_pos (Real.rpow_pos_of_pos hw.1 _)
        (meijerG_zero_two_pos b₀ b₁ (mul_pos hz hw.1))).ne', hw⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact mul_nonneg (Real.rpow_nonneg hw.1.le _) (meijerG_zero_two_pos b₀ b₁ (mul_pos hz hw.1)).le
  · exact hint

/-- Continuity of $z \mapsto G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha)$ on $(0, \infty)$
whenever $\max(-b_0, -b_1) < 1 + \alpha$. -/
theorem continuousOn_meijerG_one_three {α b₀ b₁ : ℝ} (hsep : max (-b₀) (-b₁) < 1 + α) :
    ContinuousOn (fun z ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun z ↦
      ∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w))
    (fun z hz ↦ (continuousAt_integral_Ioo_meijerG_zero_two hsep hz).continuousWithinAt)
    (fun z hz ↦ meijerG_one_three_eq_integral_meijerG_zero_two hsep hz)

/-- Complex Mellin transform of $G^{2,1}_{1,3}$: for
$\max(-b_0, -b_1) < \mathrm{Re}(u) < 1 + \alpha$,
$\mathcal{M}[z \mapsto G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha)](u) =
\Gamma(b_0 + u)\,\Gamma(b_1 + u) / (1 + \alpha - u)$. -/
theorem hasMellin_meijerG_one_three {α b₀ b₁ : ℝ} {u : ℂ}
    (h1 : max (-b₀) (-b₁) < u.re) (h2 : u.re < 1 + α) :
    HasMellin (fun z : ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z : ℂ)) u
      (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) / (1 + (α : ℂ) - u)) := by
  have hsep : max (-b₀) (-b₁) < 1 + α := h1.trans h2
  have hI := hasMellin_integral_Ioo_meijerG_zero_two h1 h2
  have heq : EqOn (fun z : ℝ ↦ (z : ℂ) ^ (u - 1) • (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z : ℂ))
      (fun z : ℝ ↦ (z : ℂ) ^ (u - 1) •
        ((∫ w in Ioo (0 : ℝ) 1, w ^ α * meijerG 2 0 ![] ![b₀, b₁] (z * w) : ℝ) : ℂ)) (Ioi 0) :=
    fun z hz ↦ by dsimp only; rw [meijerG_one_three_eq_integral_meijerG_zero_two hsep hz]
  refine ⟨hI.1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq, ← mellin, hI.2]

/-- Integrability of the Mellin integrand
$z \mapsto z^{s - 1} G^{2,1}_{1,3}(z \mid -\alpha ; b_0, b_1, -1 - \alpha)$ on $(0, \infty)$ for
$\max(-b_0, -b_1) < s < 1 + \alpha$. -/
theorem integrableOn_rpow_mul_meijerG_one_three {α b₀ b₁ s : ℝ}
    (h1 : max (-b₀) (-b₁) < s) (h2 : s < 1 + α) :
    IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] z) (Ioi 0) := by
  have hm := (hasMellin_meijerG_one_three (α := α) (b₀ := b₀) (b₁ := b₁) (u := (s : ℂ))
    (by simpa using h1) (by simpa using h2)).1
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hm)
    (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Part 3: Cumulative integral of $G^{2,1}_{1,3}$ ($G^{2,2}_{2,4}$) -/

private lemma lowerConeIndicator_slice_y {g : ℝ × ℝ → ℂ} {y : ℝ} (hy : 0 < y) :
    (fun x : ℝ ↦ ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}).indicator g (x, y)) =
      (Ioi y).indicator (fun x : ℝ ↦ g (x, y)) := by
  ext x; by_cases hx : y < x
  · rw [indicator_of_mem (show (x, y) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from ⟨hy, hx⟩),
      indicator_of_mem hx]
  · rw [indicator_of_notMem (show (x, y) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from fun h ↦ hx h.2),
      indicator_of_notMem hx]

private lemma integral_Ioi_cpow_of_re_lt_zero {y : ℝ} (hy : 0 < y) {u : ℂ} (hu : u.re < 0) :
    ∫ x in Ioi y, (x : ℂ) ^ (u - 1) = (-u)⁻¹ * (y : ℂ) ^ u := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hd : ∀ x ∈ Ici y, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ u / u) ((x : ℂ) ^ (u - 1)) x := by
    intro x (hx : y ≤ x)
    have hxp : 0 < x := hy.trans_le hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ u) (u * (x : ℂ) ^ (u - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := u)
        (Or.inl (by simpa using hxp))).comp_ofReal
      simpa using hc
    exact (h1.div_const u).congr_deriv (by field_simp [hu_ne])
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1)) (Ioi y) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (show u.re - 1 < -1 by linarith) hy).mono'
      (measurable_cpow_const_ofReal (u - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : y < x)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re, Complex.one_re]
  have htop : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ u / u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ x ^ u.re / ‖u‖) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < -u.re by linarith)).div_const ‖u‖
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htop
  rw [zero_sub] at hftc
  rw [hftc]; field_simp [hu_ne]

private lemma integrable_cone_meijerG_one_three {α b₀ b₁ : ℝ} {u : ℂ}
    (hα : 0 < α) (hu1 : max (-b₀ - 1) (-b₁ - 1) < u.re) (hu2 : u.re < 0) :
    Integrable (({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}).indicator fun q ↦
      (q.1 : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] q.2 : ℂ))
      (volume.prod volume) := by
  have hsep : max (-b₀) (-b₁) < 1 + α := by
    have h0 : -b₀ - 1 < u.re := (le_max_left _ _).trans_lt hu1
    have h1 : -b₁ - 1 < u.re := (le_max_right _ _).trans_lt hu1
    exact max_lt (by linarith) (by linarith)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] q.2 : ℂ)
  have hcont_S : ContinuousOn (fun q : ℝ × ℝ ↦
      (q.1 : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] q.2 : ℂ)) S := by
    have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (u - 1)) S :=
      ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_fst).continuousOn
        fun q hq ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hq.1.trans hq.2))
    have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] q.2 : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_meijerG_one_three hsep).comp continuousOn_snd fun q hq ↦ hq.1)
    exact hc1.mul hc2
  have haesm : AEStronglyMeasurable F (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS).mpr (hcont_S.aestronglyMeasurable hS)
  rw [MeasureTheory.integrable_prod_iff' haesm]
  have hslice : ∀ y : ℝ, Integrable (fun x : ℝ ↦ F (x, y)) volume ∧
      (∫ x : ℝ, ‖F (x, y)‖) = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (-u.re)⁻¹ * (t ^ ((u.re + 1) - 1) *
          meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t)) y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · have hzero : ∀ x : ℝ, F (x, y) = 0 := fun x ↦
        indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hy h.1) _
      exact ⟨by simp [hzero], by
        simp only [hzero, norm_zero, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm⟩
    · have hF_eq : (fun x : ℝ ↦ F (x, y)) = (Ioi y).indicator (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y : ℂ)) :=
        lowerConeIndicator_slice_y hy
      have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (u.re - 1)) (Ioi y) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hy
      have hpos_y : 0 ≤ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y :=
        (meijerG_one_three_pos hsep hy).le
      have hint_x : IntegrableOn (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y : ℂ)) (Ioi y) volume := by
        refine (hint_rpow.mul_const (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y)).mono'
          ((measurable_cpow_const_ofReal (u - 1)).mul measurable_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : y < x)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hpos_y]
      refine ⟨by rw [hF_eq, integrable_indicator_iff measurableSet_Ioi]; exact hint_x, ?_⟩
      have hnorm_eq : (fun x : ℝ ↦ ‖F (x, y)‖) = (Ioi y).indicator (fun x : ℝ ↦
          x ^ (u.re - 1) * meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y) := by
        ext x; rw [congrFun hF_eq x]; by_cases hx : x ∈ Ioi y
        · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re, Complex.one_re,
            Complex.norm_real, Real.norm_of_nonneg hpos_y]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
      rw [hnorm_eq, integral_indicator measurableSet_Ioi, indicator_of_mem hy, integral_mul_const,
        integral_Ioi_rpow_of_lt (by linarith) hy, sub_add_cancel, add_sub_cancel_right,
        show -y ^ u.re / u.re = (-u.re)⁻¹ * y ^ u.re by field_simp [hu2.ne], mul_assoc]
  refine ⟨Eventually.of_forall fun y ↦ (hslice y).1, ?_⟩
  simp_rw [fun y ↦ (hslice y).2]; rw [integrable_indicator_iff measurableSet_Ioi]
  have hu1' : max (-b₀) (-b₁) < u.re + 1 := by
    have h0 : -b₀ - 1 < u.re := (le_max_left _ _).trans_lt hu1
    have h1 : -b₁ - 1 < u.re := (le_max_right _ _).trans_lt hu1
    exact max_lt (by linarith) (by linarith)
  exact (integrableOn_rpow_mul_meijerG_one_three hu1' (by linarith)).const_mul (-u.re)⁻¹

private lemma hasMellin_integral_Ioo_meijerG_one_three {α b₀ b₁ : ℝ} {u : ℂ}
    (hα : 0 < α) (hu1 : max (-b₀ - 1) (-b₁ - 1) < u.re) (hu2 : u.re < 0) :
    HasMellin
      (fun z : ℝ ↦ ((∫ t in Ioo (0 : ℝ) z, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t : ℝ) : ℂ)) u
      (Complex.Gamma ((b₀ + 1 : ℝ) + u) * Complex.Gamma ((b₁ + 1 : ℝ) + u) /
        ((-u) * ((α : ℂ) - u))) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  let f : ℝ → ℝ → ℂ := fun x y ↦
    S.indicator (fun q ↦ (q.1 : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] q.2 : ℂ))
      (x, y)
  have hint : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_cone_meijerG_one_three hα hu1 hu2
  have hslice_x : ∀ x : ℝ, ∫ y : ℝ, f x y = (Ioi (0 : ℝ)).indicator
      (fun z : ℝ ↦ (z : ℂ) ^ (u - 1) •
        ((∫ t in Ioo (0 : ℝ) z, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t : ℝ) : ℂ)) x := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · have h0 : ∀ y : ℝ, f x y = 0 := fun y ↦
        indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hx (h.1.trans h.2)) _
      simp only [h0, integral_zero]
      exact (indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _).symm
    · have h1 : (fun y : ℝ ↦ f x y) = (Ioo (0 : ℝ) x).indicator (fun y : ℝ ↦
          (x : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y : ℂ)) := by
        ext y; dsimp only [f]; by_cases hy : y ∈ Ioo (0 : ℝ) x
        · rw [indicator_of_mem (show (x, y) ∈ S from hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ S from hy), indicator_of_notMem hy]
      rw [h1, integral_indicator measurableSet_Ioo, indicator_of_mem hx, smul_eq_mul,
        integral_const_mul, integral_ofReal_complex]
  refine ⟨?_, ?_⟩
  · have hint_left := hint.integral_prod_left
    change Integrable (fun x : ℝ ↦ ∫ y : ℝ, f x y) volume at hint_left
    rwa [funext hslice_x, integrable_indicator_iff measurableSet_Ioi] at hint_left
  · rw [mellin, ← integral_indicator measurableSet_Ioi, ← funext hslice_x,
      MeasureTheory.integral_integral_swap hint]
    have hslice_y : ∀ y : ℝ, ∫ x : ℝ, f x y = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (-u)⁻¹ * ((t : ℂ) ^ ((u + 1) - 1) •
          (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t : ℂ))) y := fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · have h0 : ∀ x : ℝ, f x y = 0 := fun x ↦
          indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hy h.1) _
        simp only [h0, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm
      · have h1 : (fun x : ℝ ↦ f x y) = (Ioi y).indicator (fun x : ℝ ↦
            (x : ℂ) ^ (u - 1) * (meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] y : ℂ)) :=
          lowerConeIndicator_slice_y hy
        rw [h1, integral_indicator measurableSet_Ioi, indicator_of_mem hy, integral_mul_const,
          integral_Ioi_cpow_of_re_lt_zero hy hu2, mul_assoc, add_sub_cancel_right, smul_eq_mul]
    rw [funext hslice_y, integral_indicator measurableSet_Ioi, integral_const_mul]
    have hu1' : max (-b₀) (-b₁) < (u + 1).re := by
      have h0 : -b₀ - 1 < u.re := (le_max_left _ _).trans_lt hu1
      have h1 : -b₁ - 1 < u.re := (le_max_right _ _).trans_lt hu1
      simp only [Complex.add_re, Complex.one_re]; exact max_lt (by linarith) (by linarith)
    have hu2' : (u + 1).re < 1 + α := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hm13 := (hasMellin_meijerG_one_three (α := α) (b₀ := b₀) (b₁ := b₁) hu1' hu2').2
    rw [mellin] at hm13
    have hnu_ne : -u ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hαu_ne : (α : ℂ) - u ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [hm13, show (b₀ : ℂ) + (u + 1) = ((b₀ + 1 : ℝ) : ℂ) + u by push_cast; ring,
      show (b₁ : ℂ) + (u + 1) = ((b₁ + 1 : ℝ) : ℂ) + u by push_cast; ring,
      show 1 + (α : ℂ) - (u + 1) = (α : ℂ) - u by ring]
    field_simp [hnu_ne, hαu_ne]

private lemma integrable_meijerG_one_three_volume {α b₀ b₁ : ℝ}
    (hα : 0 < α) (hb₀ : -1 < b₀) (hb₁ : -1 < b₁) :
    Integrable (fun t : ℝ ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) volume := by
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) (Ioi 0) := by
    refine (integrableOn_rpow_mul_meijerG_one_three (α := α) (b₀ := b₀) (b₁ := b₁) (s := 1)
      (max_lt (by linarith) (by linarith)) (by linarith)).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  rw [← integrable_indicator_iff measurableSet_Ioi] at hint_Ioi
  refine hint_Ioi.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · exact indicator_of_mem ht _
  · dsimp only; rw [indicator_of_notMem ht, meijerG_of_nonpos _ _ _ _ (not_lt.mp ht)]

/-- Cumulative integral evaluation yielding $G^{2,2}_{2,4}$: for $\alpha > 0$, $b_0 > -1$,
$b_1 > -1$, and $z > 0$,
$G^{2,2}_{2,4}(z \mid 1, 1 - \alpha ; b_0 + 1, b_1 + 1, -\alpha, 0) =
\int_0^z G^{2,1}_{1,3}(t \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}t$. -/
theorem meijerG_two_four_eq_integral_meijerG_one_three {α b₀ b₁ z : ℝ}
    (hα : 0 < α) (hb₀ : -1 < b₀) (hb₁ : -1 < b₁) (hz : 0 < z) :
    meijerG 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0] z =
      ∫ t in Ioo (0 : ℝ) z, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t := by
  have hsepG : MeijerGSeparated 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0] := by
    rw [meijerGSeparated_iff]
    refine ⟨by decide, le_rfl, fun j k hj hk ↦ ?_⟩
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hk (by decide)
      | (simp; linarith)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsepG)
  set σ : ℝ := meijerGAbscissa 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0]
  have hσ0 : -(b₀ + 1) < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ1 : -(b₁ + 1) < σ := by simpa using hvalid.2.2.1 1 (by decide)
  have hσ_lo : max (-b₀ - 1) (-b₁ - 1) < σ := max_lt (by linarith) (by linarith)
  have hσ_hi : σ < 0 := by simpa using hvalid.2.2.2 0 (by decide)
  have hK : ∀ u : ℂ, u.re < 0 →
      Complex.meijerGKernel 2 2 (fun j : Fin 2 ↦ ((![1, 1 - α] j : ℝ) : ℂ))
        (fun k : Fin 4 ↦ ((![b₀ + 1, b₁ + 1, -α, 0] k : ℝ) : ℂ)) u =
      Complex.Gamma (((b₀ + 1 : ℝ) : ℂ) + u) * Complex.Gamma (((b₁ + 1 : ℝ) : ℂ) + u) /
        ((-u) * ((α : ℂ) - u)) := fun u hu ↦ by
    have hnu_pos : 0 < (-u).re := by simp [hu]
    have hnu_ne : -u ≠ 0 := fun h ↦ by simp [h] at hnu_pos
    have hΓnu : Complex.Gamma (-u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnu_pos
    have hαu_pos : 0 < ((α : ℂ) - u).re := by simp; linarith
    have hαu_ne : (α : ℂ) - u ≠ 0 := fun h ↦ by simp [h] at hαu_pos
    have hΓαu : Complex.Gamma ((α : ℂ) - u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hαu_pos
    rw [Complex.meijerGKernel_def, Fin.prod_univ_four, Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_sub, sub_zero, sub_self, zero_sub]
    rw [show (1 : ℂ) - -(α : ℂ) - u = ((α : ℂ) - u) + 1 by ring,
      show (1 : ℂ) - u = (-u) + 1 by ring,
      show (1 : ℂ) - (1 - (α : ℂ)) - u = (α : ℂ) - u by ring,
      Complex.Gamma_add_one ((α : ℂ) - u) hαu_ne,
      Complex.Gamma_add_one (-u) hnu_ne]
    field_simp [hnu_ne, hΓnu, hαu_ne, hΓαu]
  have hmellin : ∀ t : ℝ,
      mellin (fun x : ℝ ↦
        ((∫ s in Ioo (0 : ℝ) x, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] s : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 2 2 (fun j : Fin 2 ↦ ((![1, 1 - α] j : ℝ) : ℂ))
        (fun k : Fin 4 ↦ ((![b₀ + 1, b₁ + 1, -α, 0] k : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu1 : max (-b₀ - 1) (-b₁ - 1) < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ_lo]
    have hu2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 0 := by simp [hσ_hi]
    rw [(hasMellin_integral_Ioo_meijerG_one_three hα hu1 hu2).2, hK _ hu2]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 2 (fun j : Fin 2 ↦ ((![1, 1 - α] j : ℝ) : ℂ))
        (fun k : Fin 4 ↦ ((![b₀ + 1, b₁ + 1, -α, 0] k : ℝ) : ℂ))) σ := by
    have hΓ2 := verticalIntegrable_gamma_add_mul_gamma_add hσ0 hσ1
    have hdenom : Continuous (fun t : ℝ ↦
        (-((σ : ℂ) + (t : ℂ) * Complex.I)) * ((α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.mul
        (continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.Gamma (((b₀ + 1 : ℝ) : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.Gamma (((b₁ + 1 : ℝ) : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          ((-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            ((α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)))) volume := by
      simp_rw [div_eq_mul_inv]
      exact hΓ2.aestronglyMeasurable.mul hdenom.measurable.inv.aestronglyMeasurable
    have hdiv : Complex.VerticalIntegrable
        (fun u : ℂ ↦ Complex.Gamma (((b₀ + 1 : ℝ) : ℂ) + u) *
          Complex.Gamma (((b₁ + 1 : ℝ) : ℂ) + u) / ((-u) * ((α : ℂ) - u))) σ := by
      refine (hΓ2.norm.const_mul ((-σ) * (α - σ))⁻¹).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
      have hpos1 : 0 < -σ := neg_pos.mpr hσ_hi
      have hpos2 : 0 < α - σ := by linarith
      have hnorm1 : -σ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        calc -σ = |(-((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by simp [abs_of_pos hpos1]
          _ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
      have hnorm2 : α - σ ≤ ‖(α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        calc α - σ = |((α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by
              simp [abs_of_pos hpos2]
          _ ≤ ‖(α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
      have hnorm_prod : (-σ) * (α - σ) ≤
          ‖(-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            ((α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul]
        exact mul_le_mul hnorm1 hnorm2 hpos2.le (norm_nonneg _)
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hpos1 hpos2) hnorm_prod)
        (norm_nonneg _)
    exact hdiv.congr (Eventually.of_forall fun _ ↦ (hK _ (by simp [hσ_hi])).symm)
  have hcont : ContinuousAt
      (fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) x, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) z := by
    have hint_vol := integrable_meijerG_one_three_volume hα hb₀ hb₁
    have hprim : Continuous (fun x : ℝ ↦
        ∫ t in (0 : ℝ)..x, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hint_vol.intervalIntegrable) 0
    refine hprim.continuousAt.congr ?_
    filter_upwards [eventually_gt_nhds hz] with x hx
    rw [intervalIntegral.integral_of_le hx.le]
    exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
  exact meijerG_eq_of_mellin hz hsepG hcont
    (hasMellin_integral_Ioo_meijerG_one_three hα (u := (σ : ℂ))
      (by simpa using hσ_lo) (by simpa using hσ_hi)).1
    hmellin hvert

/-- Symmetric convenience form of the cumulative integral of $G^{2,1}_{1,3}$: for $\alpha > 0$,
$b_0 > -1$, $b_1 > -1$, and $z > 0$,
$\int_0^z G^{2,1}_{1,3}(t \mid -\alpha ; b_0, b_1, -1 - \alpha)\,\mathrm{d}t =
G^{2,2}_{2,4}(z \mid 1, 1 - \alpha ; b_0 + 1, b_1 + 1, -\alpha, 0)$. -/
theorem integral_Ioo_meijerG_one_three {α b₀ b₁ z : ℝ}
    (hα : 0 < α) (hb₀ : -1 < b₀) (hb₁ : -1 < b₁) (hz : 0 < z) :
    ∫ t in Ioo (0 : ℝ) z, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t =
      meijerG 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0] z :=
  (meijerG_two_four_eq_integral_meijerG_one_three hα hb₀ hb₁ hz).symm

/-- Strict positivity of $G^{2,2}_{2,4}(z \mid 1, 1 - \alpha ; b_0 + 1, b_1 + 1, -\alpha, 0)$ on
$(0, \infty)$ for $\alpha > 0$, $b_0 > -1$, and $b_1 > -1$. -/
theorem meijerG_two_four_pos {α b₀ b₁ z : ℝ}
    (hα : 0 < α) (hb₀ : -1 < b₀) (hb₁ : -1 < b₁) (hz : 0 < z) :
    0 < meijerG 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0] z := by
  have hsep : max (-b₀) (-b₁) < 1 + α := max_lt (by linarith) (by linarith)
  rw [meijerG_two_four_eq_integral_meijerG_one_three hα hb₀ hb₁ hz]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioo (0 : ℝ) z ⊆
        Function.support (fun t : ℝ ↦ meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) ∩ Ioo 0 z :=
      fun t ht ↦ ⟨(meijerG_one_three_pos hsep ht.1).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hz)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (meijerG_one_three_pos hsep ht.1).le
  · exact (integrable_meijerG_one_three_volume hα hb₀ hb₁).integrableOn

/-- Continuity of $z \mapsto G^{2,2}_{2,4}(z \mid 1, 1 - \alpha ; b_0 + 1, b_1 + 1, -\alpha, 0)$
on $(0, \infty)$ for $\alpha > 0$, $b_0 > -1$, and $b_1 > -1$. -/
theorem continuousOn_meijerG_two_four {α b₀ b₁ : ℝ}
    (hα : 0 < α) (hb₀ : -1 < b₀) (hb₁ : -1 < b₁) :
    ContinuousOn (fun z ↦ meijerG 2 2 ![1, 1 - α] ![b₀ + 1, b₁ + 1, -α, 0] z) (Ioi 0) := by
  have hint_vol := integrable_meijerG_one_three_volume hα hb₀ hb₁
  have hprim : Continuous (fun z : ℝ ↦
      ∫ t in (0 : ℝ)..z, meijerG 2 1 ![-α] ![b₀, b₁, -1 - α] t) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hint_vol.intervalIntegrable) 0
  refine hprim.continuousOn.congr fun z (hz : 0 < z) ↦ ?_
  dsimp only
  rw [meijerG_two_four_eq_integral_meijerG_one_three hα hb₀ hb₁ hz,
    intervalIntegral.integral_of_le hz.le, setIntegral_congr_set Ioo_ae_eq_Ioc]

/-! ### Part 4: Concrete closed-form and non-vacuity witnesses -/

/-- Closed-form witness for $G^{2,1}_{1,3}$ at $(\alpha, b_0, b_1) = (-1/2, 1/2, 0)$:
for every $z > 0$,
$G^{2,1}_{1,3}(z \mid 1/2 ; 1/2, 0, -1/2) = \frac{\sqrt{\pi}}{\sqrt{z}}(1 - e^{-2\sqrt{z}})$. -/
theorem meijerG_one_three_neg_half_half_zero {z : ℝ} (hz : 0 < z) :
    meijerG 2 1 ![1 / 2] ![1 / 2, 0, -1 / 2] z =
      Real.sqrt Real.pi / Real.sqrt z * (1 - Real.exp (-2 * Real.sqrt z)) := by
  have hsep : max (-(1 / 2 : ℝ)) (-0) < 1 + (-1 / 2 : ℝ) := by norm_num
  have hG := meijerG_one_three_eq_integral_meijerG_zero_two (α := -1 / 2) (b₀ := 1 / 2)
    (b₁ := 0) hsep hz
  have ha : ![-(-1 / 2 : ℝ)] = ![1 / 2] := by ext j; fin_cases j; norm_num
  have hb : ![1 / 2, 0, -1 - (-1 / 2 : ℝ)] = ![1 / 2, 0, -1 / 2] := by
    ext k; fin_cases k <;> norm_num
  rw [ha, hb] at hG
  rw [hG]
  have himg : (fun w : ℝ ↦ 2 * Real.sqrt (z * w)) '' Ioo (0 : ℝ) 1 =
      Ioo (0 : ℝ) (2 * Real.sqrt z) := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨w, ⟨hw0, hw1⟩, hwu⟩ ↦ ?_, fun ⟨hu0, hu1⟩ ↦ ?_⟩
    · rw [← hwu]
      refine ⟨by positivity, ?_⟩
      have hsq : Real.sqrt (z * w) < Real.sqrt z :=
        Real.sqrt_lt_sqrt (mul_nonneg hz.le hw0.le) (by nlinarith)
      linarith
    · refine ⟨u ^ 2 / (4 * z), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]
        have hsq : u ^ 2 < (2 * Real.sqrt z) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hz]) hu1
        rw [mul_pow, Real.sq_sqrt hz.le] at hsq
        linarith
      · rw [show z * (u ^ 2 / (4 * z)) = (u / 2) ^ 2 by field_simp [hz.ne']; ring,
          Real.sqrt_sq (by linarith)]
        ring
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ 2 * Real.sqrt (z * t))
        (Real.sqrt z * w ^ (-1 / 2 : ℝ)) (Ioo 0 1) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ z * t) z w := by
      simpa using (hasDerivAt_id' w).const_mul z
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (z * t))
        (2 * (1 / (2 * Real.sqrt (z * w)) * z)) w :=
      ((Real.hasDerivAt_sqrt (mul_pos hz hw.1).ne').comp w h1).const_mul 2
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [Real.sqrt_mul hz.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hw.1.le,
      ← Real.sqrt_eq_rpow]
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw.1
    field_simp [hsz.ne', hsw.ne']
    rw [Real.sq_sqrt hz.le]
  have hinj : InjOn (fun t : ℝ ↦ 2 * Real.sqrt (z * t)) (Ioo 0 1) := by
    intro w₁ hw₁ w₂ hw₂ h
    have hsq : Real.sqrt (z * w₁) = Real.sqrt (z * w₂) := by linarith
    have hmul : z * w₁ = z * w₂ :=
      (Real.sqrt_inj (mul_nonneg hz.le hw₁.1.le) (mul_nonneg hz.le hw₂.1.le)).mp hsq
    exact mul_left_cancel₀ hz.ne' hmul
  have hexp_int : ∫ u in (0 : ℝ)..2 * Real.sqrt z, Real.exp (-u) =
      1 - Real.exp (-2 * Real.sqrt z) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (2 * Real.sqrt z),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u := fun u _ ↦ by
      have h := (((hasDerivAt_id' u).neg.exp).neg).congr_deriv (by ring)
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
    rw [neg_zero, Real.exp_zero, show -(2 * Real.sqrt z) = -2 * Real.sqrt z by ring]; ring
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ (Real.sqrt Real.pi / Real.sqrt z) * Real.exp (-u))
  rw [himg, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt z),
    hexp_int] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  rw [meijerG_zero_two_half_zero (mul_pos hz hw.1), smul_eq_mul,
    abs_of_pos (mul_pos (Real.sqrt_pos.mpr hz) (Real.rpow_pos_of_pos hw.1 _)),
    show -(2 * Real.sqrt (z * w)) = -2 * Real.sqrt (z * w) by ring]
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  field_simp [hsz.ne']

/-- Non-vacuity positivity witness for $G^{2,2}_{2,4}$ at $(\alpha, b_0, b_1, z) = (1, 1/2, 0, 1)$:
$0 < G^{2,2}_{2,4}(1 \mid 1, 0 ; 3/2, 1, -1, 0)$. -/
theorem meijerG_two_four_one_half_zero_one_pos :
    0 < meijerG 2 2 ![1, 0] ![3 / 2, 1, -1, 0] 1 := by
  have h := meijerG_two_four_pos (α := 1) (b₀ := 1 / 2) (b₁ := 0) (z := 1)
    zero_lt_one (by norm_num) (by norm_num) zero_lt_one
  have ha : ![1, 1 - (1 : ℝ)] = ![1, 0] := by ext j; fin_cases j <;> norm_num
  have hb : ![1 / 2 + 1, 0 + 1, -(1 : ℝ), 0] = ![3 / 2, 1, -1, 0] := by
    ext k; fin_cases k <;> norm_num
  rwa [ha, hb] at h

end Real

end
