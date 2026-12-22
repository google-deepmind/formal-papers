module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Kolmogorov
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dalang's Spectral Condition, Heat-Kernel Green Increments, and Sample-Path Regularity

This module formalizes Dalang's resolvent spectral criterion for linear parabolic stochastic
partial differential equations driven by spatially homogeneous Gaussian noise, the space-time
white-noise dimensional dichotomy between $d = 1$ and $d \ge 2$, exact Gauss–Weierstrass
Green-function increment variances for the one-dimensional linear stochastic heat equation, and
the hypercontractivity bridge from centered Gaussian increments to the Kolmogorov condition.

## Main declarations

* `ProbabilityTheory.dalangHorizonEnergy`, `ProbabilityTheory.dalangResolventIntegral`,
  `ProbabilityTheory.SatisfiesDalangCondition`, `ProbabilityTheory.radialSpectralMeasure`,
  `ProbabilityTheory.dalangHorizonEnergy_lt_top_iff`: Dalang's spectral equivalence and
  dimensional dichotomy ($d = 1$ vs. $d \ge 2$).
* `ProbabilityTheory.shePointwiseVariance`, `ProbabilityTheory.sheSpatialIncrementEnergy`,
  `ProbabilityTheory.sheTemporalIncrementEnergy`, `ProbabilityTheory.shePointwiseVariance_eq`,
  `ProbabilityTheory.sheSpatialIncrementEnergy_le`,
  `ProbabilityTheory.sheTemporalIncrementEnergy_eq`: stochastic heat Green variance and sharp
  $(1/2, 1)$ space-time $L^2$ increment formulas and bounds.
* `ProbabilityTheory.gaussianKolmogorovConst`,
  `ProbabilityTheory.isKolmogorovProcess_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.isKolmogorovProcess_sheSpatial`,
  `ProbabilityTheory.isKolmogorovProcess_sheTemporal`: centered Gaussian moment bridge to
  `ProbabilityTheory.IsKolmogorovProcess` and stochastic heat regularity corollaries.
-/

@[expose] public section

open Filter MeasureTheory Real Set TauCeti
open scoped ENNReal NNReal Topology Convolution

namespace ProbabilityTheory

/-! ### Dalang's Parabolic Spectral Criterion and Dimensional Dichotomy -/

section DalangCriterion

variable {E : Type*} [MeasurableSpace E]

/-- Dalang's finite-horizon parabolic spectral energy
$\mathcal{D}_{\mu,\psi}(t) = \int_{(0, t]} \bigl(\int_E e^{-2\psi(\xi) r}\,d\mu(\xi)\bigr)\,dr
\in [0, \infty]$ for a spectral measure $\mu$ on $E$ and symbol $\psi \colon E \to \mathbb{R}$. -/
noncomputable def dalangHorizonEnergy (μ : Measure E) (ψ : E → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioc 0 t, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-2 * ψ ξ * r)) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.dalangHorizonEnergy`. -/
lemma dalangHorizonEnergy_def (μ : Measure E) (ψ : E → ℝ) (t : ℝ) :
    dalangHorizonEnergy μ ψ t =
      ∫⁻ r in Set.Ioc 0 t, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-2 * ψ ξ * r)) ∂μ := rfl

/-- At horizon $t = 0$, Dalang's finite-horizon spectral energy vanishes. -/
@[simp, grind =] lemma dalangHorizonEnergy_zero (μ : Measure E) (ψ : E → ℝ) :
    dalangHorizonEnergy μ ψ 0 = 0 := by simp [dalangHorizonEnergy_def]

/-- For the zero spectral measure, Dalang's finite-horizon spectral energy vanishes. -/
@[simp, grind =] lemma dalangHorizonEnergy_zero_measure (ψ : E → ℝ) (t : ℝ) :
    dalangHorizonEnergy (0 : Measure E) ψ t = 0 := by simp [dalangHorizonEnergy_def]

/-- For any nonpositive horizon $t \le 0$, Dalang's finite-horizon spectral energy vanishes. -/
@[grind =]
lemma dalangHorizonEnergy_of_nonpos (μ : Measure E) (ψ : E → ℝ) {t : ℝ} (ht : t ≤ 0) :
    dalangHorizonEnergy μ ψ t = 0 := by
  simp [dalangHorizonEnergy_def, Set.Ioc_eq_empty (not_lt.mpr ht)]

/-- Dalang's resolvent spectral integral
$\mathcal{R}_{\mu,\psi} = \int_E (1 + \psi(\xi))^{-1}\,d\mu(\xi) \in [0, \infty]$. -/
noncomputable def dalangResolventIntegral (μ : Measure E) (ψ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ψ ξ)⁻¹) ∂μ

/-- Definitional unfolding of `ProbabilityTheory.dalangResolventIntegral`. -/
lemma dalangResolventIntegral_def (μ : Measure E) (ψ : E → ℝ) :
    dalangResolventIntegral μ ψ = ∫⁻ ξ, ENNReal.ofReal ((1 + ψ ξ)⁻¹) ∂μ := rfl

/-- For the zero spectral measure, Dalang's resolvent spectral integral vanishes. -/
@[simp, grind =] lemma dalangResolventIntegral_zero_measure (ψ : E → ℝ) :
    dalangResolventIntegral (0 : Measure E) ψ = 0 := by simp [dalangResolventIntegral_def]

/-- Dalang's spectral condition $\mathcal{R}_{\mu,\psi} < \infty$ for a spectral measure $\mu$
and Fourier dissipation symbol $\psi$. -/
def SatisfiesDalangCondition (μ : Measure E) (ψ : E → ℝ) : Prop :=
  dalangResolventIntegral μ ψ < ⊤

/-- Characterization of `ProbabilityTheory.SatisfiesDalangCondition` as finiteness of
`ProbabilityTheory.dalangResolventIntegral`. -/
@[simp, grind =] lemma satisfiesDalangCondition_iff (μ : Measure E) (ψ : E → ℝ) :
    SatisfiesDalangCondition μ ψ ↔ dalangResolventIntegral μ ψ < ⊤ := Iff.rfl

/-- The zero spectral measure trivially satisfies Dalang's spectral condition for every symbol
$\psi$. -/
lemma satisfiesDalangCondition_zero_measure (ψ : E → ℝ) :
    SatisfiesDalangCondition (0 : Measure E) ψ := by simp

/-- Horizon monotonicity of `ProbabilityTheory.dalangHorizonEnergy` for $t_1 \le t_2$. -/
theorem dalangHorizonEnergy_mono (μ : Measure E) (ψ : E → ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    dalangHorizonEnergy μ ψ t₁ ≤ dalangHorizonEnergy μ ψ t₂ :=
  lintegral_mono_set (Set.Ioc_subset_Ioc_right h)

/-- Tonelli interchange for `ProbabilityTheory.dalangHorizonEnergy` on an $s$-finite measure $\mu$
with measurable symbol $\psi$ and horizon $t > 0$. -/
theorem dalangHorizonEnergy_eq_lintegral_intervalIntegral (μ : Measure E) [SFinite μ]
    {ψ : E → ℝ} (hψ : Measurable ψ) {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy μ ψ t =
      ∫⁻ ξ, ENNReal.ofReal (∫ r in (0 : ℝ)..t, Real.exp (-2 * ψ ξ * r)) ∂μ := by
  rw [dalangHorizonEnergy_def]
  have hmeas : Measurable (Function.uncurry fun (r : ℝ) (ξ : E) ↦
      ENNReal.ofReal (Real.exp (-2 * ψ ξ * r))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (hψ.comp measurable_snd)).mul measurable_fst))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun ξ ↦ ?_
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (-2 * ψ ξ * r)) := by fun_prop
  rw [intervalIntegral.integral_of_le ht.le,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (Filter.Eventually.of_forall fun r ↦ (Real.exp_pos _).le)]

private lemma scalar_dalang_bounds {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    (1 - Real.exp (-2 * t)) / (2 * (1 + u)) ≤ ∫ r in (0 : ℝ)..t, Real.exp (-2 * u * r) ∧
      ∫ r in (0 : ℝ)..t, Real.exp (-2 * u * r) ≤ (2 * t + 1) / (1 + u) := by
  have hu1 : 0 < 1 + u := by linarith
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hint_exp : ∀ c : ℝ, c ≠ 0 →
      ∫ r in (0 : ℝ)..t, Real.exp (c * r) = (Real.exp (c * t) - 1) / c := fun c hc ↦ by
    have hd : ∀ r ∈ Set.uIcc 0 t,
        HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (c * r)) r := fun r _ ↦ by
      refine (((hasDerivAt_id r).const_mul c).exp.div_const c).congr_deriv ?_
      simp only [id_eq]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (c * r)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]; ring
  by_cases hu_le : u ≤ 1
  · have hmono1 : ∫ r in (0 : ℝ)..t, Real.exp (-2 * r) ≤
        ∫ r in (0 : ℝ)..t, Real.exp (-2 * u * r) :=
      intervalIntegral.integral_mono_on ht.le
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-2 * r)).intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-2 * u * r)).intervalIntegrable 0 t)
        fun r hr ↦ Real.exp_le_exp.mpr (by nlinarith [hr.1])
    have hmono2 : ∫ r in (0 : ℝ)..t, Real.exp (-2 * u * r) ≤ ∫ r in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht.le
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-2 * u * r)).intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t)
        fun r hr ↦ Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
    rw [hint_exp (-2) (by norm_num)] at hmono1
    rw [show ∫ r in (0 : ℝ)..t, (1 : ℝ) = t by simp] at hmono2
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith),
      (le_div_iff₀ hu1).mpr (by nlinarith)⟩
  · push Not at hu_le
    rw [hint_exp (-2 * u) (by linarith)]
    have hexp_mono : Real.exp (-2 * u * t) < Real.exp (-2 * t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hexp_pos : 0 < Real.exp (-2 * u * t) := Real.exp_pos _
    rw [show (Real.exp (-2 * u * t) - 1) / (-2 * u) = (1 - Real.exp (-2 * u * t)) / (2 * u) by
      ring]
    exact ⟨(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith),
      (div_le_div_iff₀ (by positivity) hu1).mpr (by nlinarith)⟩

/-- Lower resolvent bound for `ProbabilityTheory.dalangHorizonEnergy`: for an $s$-finite measure
$\mu$, nonnegative measurable symbol $\psi \ge 0$, and $t > 0$,
$\frac{1 - e^{-2t}}{2}\,\mathcal{R}_{\mu,\psi} \le \mathcal{D}_{\mu,\psi}(t)$. -/
theorem le_dalangHorizonEnergy (μ : Measure E) [SFinite μ] {ψ : E → ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ ξ, 0 ≤ ψ ξ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((1 - Real.exp (-2 * t)) / 2) * dalangResolventIntegral μ ψ ≤
      dalangHorizonEnergy μ ψ t := by
  rw [dalangHorizonEnergy_eq_lintegral_intervalIntegral μ hψ ht, dalangResolventIntegral_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  have hu1 : 0 < 1 + ψ ξ := by linarith [hψ0 ξ]
  have hc : 0 ≤ (1 - Real.exp (-2 * t)) / 2 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_eq : (1 - Real.exp (-2 * t)) / 2 * (1 + ψ ξ)⁻¹ =
      (1 - Real.exp (-2 * t)) / (2 * (1 + ψ ξ)) := by field_simp [hu1.ne']
  exact h_eq.trans_le (scalar_dalang_bounds (hψ0 ξ) ht).1

/-- Upper resolvent bound for `ProbabilityTheory.dalangHorizonEnergy`: for an $s$-finite measure
$\mu$, nonnegative measurable symbol $\psi \ge 0$, and $t > 0$,
$\mathcal{D}_{\mu,\psi}(t) \le (2t + 1)\,\mathcal{R}_{\mu,\psi}$. -/
theorem dalangHorizonEnergy_le (μ : Measure E) [SFinite μ] {ψ : E → ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ ξ, 0 ≤ ψ ξ) {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy μ ψ t ≤ ENNReal.ofReal (2 * t + 1) * dalangResolventIntegral μ ψ := by
  rw [dalangHorizonEnergy_eq_lintegral_intervalIntegral μ hψ ht, dalangResolventIntegral_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [div_eq_mul_inv] using
    (scalar_dalang_bounds (hψ0 ξ) ht).2)

/-- **Dalang's theorem (resolvent form)**: for an $s$-finite measure $\mu$, nonnegative measurable
symbol $\psi \colon E \to \mathbb{R}$, and horizon $t > 0$,
$\mathcal{D}_{\mu,\psi}(t) < \infty \iff \mathcal{R}_{\mu,\psi} < \infty$. -/
theorem dalangHorizonEnergy_lt_top_iff_resolvent (μ : Measure E) [SFinite μ] {ψ : E → ℝ}
    (hψ : Measurable ψ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy μ ψ t < ⊤ ↔ dalangResolventIntegral μ ψ < ⊤ := by
  refine ⟨fun hD ↦ ?_, fun hR ↦ (dalangHorizonEnergy_le μ hψ hψ0 ht).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)⟩
  have hc_pos : 0 < (1 - Real.exp (-2 * t)) / 2 := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  have hmul := (le_dalangHorizonEnergy μ hψ hψ0 ht).trans_lt hD
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul
  exact lt_irrefl ⊤ hmul

/-- **Dalang's theorem**: for an $s$-finite measure $\mu$, nonnegative measurable symbol
$\psi \colon E \to \mathbb{R}$, and horizon $t > 0$, $\mathcal{D}_{\mu,\psi}(t) < \infty$ holds
if and only if `ProbabilityTheory.SatisfiesDalangCondition` holds for $(\mu, \psi)$. -/
theorem dalangHorizonEnergy_lt_top_iff (μ : Measure E) [SFinite μ] {ψ : E → ℝ}
    (hψ : Measurable ψ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy μ ψ t < ⊤ ↔ SatisfiesDalangCondition μ ψ :=
  dalangHorizonEnergy_lt_top_iff_resolvent μ hψ hψ0 ht

end DalangCriterion

section DimensionalDichotomy

/-- On $\mathbb{R}$ with Lebesgue measure and $\psi_1(\xi) = \xi^2$, Dalang's resolvent integral
equals $\pi$. -/
theorem dalangResolventIntegral_volume_sq :
    dalangResolventIntegral (volume : Measure ℝ) (fun ξ : ℝ ↦ ξ ^ 2) = ENNReal.ofReal Real.pi := by
  rw [dalangResolventIntegral_def, ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
    (Filter.Eventually.of_forall fun ξ ↦ by positivity), integral_univ_inv_one_add_sq]

/-- One-dimensional Lebesgue measure with $\xi \mapsto \xi^2$ satisfies Dalang's condition. -/
theorem satisfiesDalangCondition_volume_sq :
    SatisfiesDalangCondition (volume : Measure ℝ) (fun ξ : ℝ ↦ ξ ^ 2) := by
  rw [satisfiesDalangCondition_iff, dalangResolventIntegral_volume_sq]; exact ENNReal.ofReal_lt_top

/-- In spatial dimension $1$, the finite-horizon parabolic spectral energy of Laplacian space-time
white noise is finite for every $t > 0$. -/
theorem dalangHorizonEnergy_volume_sq_lt_top {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy (volume : Measure ℝ) (fun ξ : ℝ ↦ ξ ^ 2) t < ⊤ :=
  (dalangHorizonEnergy_lt_top_iff volume (by fun_prop) (fun ξ ↦ sq_nonneg ξ) ht).mpr
    satisfiesDalangCondition_volume_sq

/-- The $d$-dimensional radial Lebesgue spectral measure
$\mu_d(dr) = r^{d - 1}\mathbf{1}_{(0,\infty)}(r)\,dr$ on $\mathbb{R}$. -/
noncomputable def radialSpectralMeasure (d : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r ↦ ENNReal.ofReal (r ^ (d - 1)))

/-- Definitional unfolding of `ProbabilityTheory.radialSpectralMeasure`. -/
lemma radialSpectralMeasure_def (d : ℕ) :
    radialSpectralMeasure d =
      (volume.restrict (Set.Ioi 0)).withDensity (fun r ↦ ENNReal.ofReal (r ^ (d - 1))) := rfl

/-- For every spatial dimension $d \ge 2$, Dalang's resolvent integral for
`ProbabilityTheory.radialSpectralMeasure` and symbol $r \mapsto r^2$ diverges to $+\infty$. -/
theorem dalangResolventIntegral_radialSpectralMeasure_sq {d : ℕ} (hd : 2 ≤ d) :
    dalangResolventIntegral (radialSpectralMeasure d) (fun r : ℝ ↦ r ^ 2) = ⊤ := by
  rw [dalangResolventIntegral_def, radialSpectralMeasure_def]
  have hmeas_f : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1))) := by fun_prop
  have hmeas_g : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((1 + r ^ 2)⁻¹)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_f hmeas_g]
  have h_inv_top : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r⁻¹) = ⊤ := by
    by_contra hlt
    have hlt' : ∫⁻ r in Set.Ioi (1 : ℝ), ‖r⁻¹‖ₑ < ⊤ :=
      lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
        Real.eNorm_eq_ofReal (inv_nonneg.mpr (zero_le_one.trans (Set.mem_Ioi.mp hr).le)))
        (lt_top_iff_ne_top.mpr hlt)
    exact not_integrableOn_Ioi_inv ⟨measurable_inv.aestronglyMeasurable, hlt'⟩
  have hsub : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((2 : ℝ)⁻¹ * r⁻¹) ≤
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ((fun r ↦ ENNReal.ofReal (r ^ (d - 1))) * fun r ↦ ENNReal.ofReal ((1 + r ^ 2)⁻¹)) r := by
    refine (setLIntegral_mono (hmeas_f.mul hmeas_g) fun r hr ↦ ?_).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one))
    simp only [Pi.mul_apply]
    have hr1 : 1 ≤ r := (Set.mem_Ioi.mp hr).le
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : r ≤ r ^ (d - 1) := by simpa using pow_le_pow_right₀ hr1 (by omega : 1 ≤ d - 1)
    calc (2 : ℝ)⁻¹ * r⁻¹ = r / (2 * r ^ 2) := by field_simp
      _ ≤ r ^ (d - 1) / (1 + r ^ 2) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      _ = r ^ (d - 1) * (1 + r ^ 2)⁻¹ := div_eq_mul_inv _ _
  have htop_left : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((2 : ℝ)⁻¹ * r⁻¹) = ⊤ := by
    have hcongr : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal ((2 : ℝ)⁻¹ * r⁻¹) =
        ENNReal.ofReal ((2 : ℝ)⁻¹) * ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r⁻¹) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ENNReal.ofReal_mul (by positivity)
    rw [hcongr, h_inv_top, ENNReal.mul_top (by simp)]
  exact top_unique (htop_left ▸ hsub)

/-- For $d \ge 2$, the radial measure $\mu_d$ with $r \mapsto r^2$ fails Dalang's condition. -/
theorem not_satisfiesDalangCondition_radialSpectralMeasure_sq {d : ℕ} (hd : 2 ≤ d) :
    ¬ SatisfiesDalangCondition (radialSpectralMeasure d) (fun r : ℝ ↦ r ^ 2) := by
  rw [satisfiesDalangCondition_iff, dalangResolventIntegral_radialSpectralMeasure_sq hd]
  exact lt_irrefl ⊤

/-- For every spatial dimension $d \ge 2$ and horizon $t > 0$, the finite-horizon spectral energy
of Laplacian space-time white noise under $\mu_d$ equals $+\infty$. -/
theorem dalangHorizonEnergy_radialSpectralMeasure_sq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    dalangHorizonEnergy (radialSpectralMeasure d) (fun r : ℝ ↦ r ^ 2) t = ⊤ := by
  have hsfin : SFinite (radialSpectralMeasure d) := by
    rw [radialSpectralMeasure_def]; infer_instance
  rw [← top_le_iff, ← not_lt]
  exact mt (dalangHorizonEnergy_lt_top_iff (radialSpectralMeasure d) (by fun_prop)
    (fun r ↦ sq_nonneg r) ht).mp (not_satisfiesDalangCondition_radialSpectralMeasure_sq hd)

end DimensionalDichotomy

/-! ### One-Dimensional Heat-Kernel Space-Time White-Noise Increments -/

section HeatKernelIncrements

/-- Pointwise linear stochastic heat Green variance
$\mathcal{V}_{\mathrm{SHE}}(t, x) = \int_{(0, t]} \int_{\mathbb{R}} G_{t - r}(x - z)^2\,dz\,dr$
defined via `TauCeti.heatKernel` on $\mathbb{R}$. -/
noncomputable def shePointwiseVariance (t x : ℝ) : ℝ :=
  ∫ r in Set.Ioc 0 t, ∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.shePointwiseVariance`. -/
lemma shePointwiseVariance_def (t x : ℝ) :
    shePointwiseVariance t x = ∫ r in Set.Ioc 0 t, ∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2 := rfl

/-- At time $t = 0$, the pointwise stochastic heat Green variance vanishes. -/
@[simp, grind =] lemma shePointwiseVariance_zero_left (x : ℝ) :
    shePointwiseVariance 0 x = 0 := by simp [shePointwiseVariance_def]

/-- At any nonpositive time $t \le 0$, the pointwise stochastic heat Green variance vanishes. -/
lemma shePointwiseVariance_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    shePointwiseVariance t x = 0 := by
  simp [shePointwiseVariance_def, Set.Ioc_eq_empty (not_lt.mpr ht)]

/-- Spatial $L^2$ Green increment energy
$\Delta_{\mathrm{sp}}(t, x, y) = \int_{(0, t]} \int_{\mathbb{R}} (G_{t - r}(x - z) -
G_{t - r}(y - z))^2\,dz\,dr$ for the one-dimensional stochastic heat equation. -/
noncomputable def sheSpatialIncrementEnergy (t x y : ℝ) : ℝ :=
  ∫ r in Set.Ioc 0 t, ∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (t - r) (y - z)) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.sheSpatialIncrementEnergy`. -/
lemma sheSpatialIncrementEnergy_def (t x y : ℝ) :
    sheSpatialIncrementEnergy t x y =
      ∫ r in Set.Ioc 0 t, ∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (t - r) (y - z)) ^ 2 :=
  rfl

/-- The spatial $L^2$ Green increment energy vanishes on the diagonal $x = y$. -/
@[simp, grind =] lemma sheSpatialIncrementEnergy_self (t x : ℝ) :
    sheSpatialIncrementEnergy t x x = 0 := by simp [sheSpatialIncrementEnergy_def]

/-- At time $t = 0$, the spatial $L^2$ Green increment energy vanishes. -/
@[simp, grind =] lemma sheSpatialIncrementEnergy_zero_left (x y : ℝ) :
    sheSpatialIncrementEnergy 0 x y = 0 := by simp [sheSpatialIncrementEnergy_def]

/-- Symmetry of `ProbabilityTheory.sheSpatialIncrementEnergy` in its spatial arguments $x$ and
$y$. -/
lemma sheSpatialIncrementEnergy_symm (t x y : ℝ) :
    sheSpatialIncrementEnergy t x y = sheSpatialIncrementEnergy t y x := by
  simp only [sheSpatialIncrementEnergy_def]
  congr 1 with r; congr 1 with z; ring

/-- Temporal $L^2$ Green increment energy
$\Delta_{\mathrm{tm}}(s, t, x) = \int_{(0, s]} \int_{\mathbb{R}} (G_{t - r}(x - z) -
G_{s - r}(x - z))^2\,dz\,dr + \int_{(s, t]} \int_{\mathbb{R}} G_{t - r}(x - z)^2\,dz\,dr$
for the one-dimensional stochastic heat equation. -/
noncomputable def sheTemporalIncrementEnergy (s t x : ℝ) : ℝ :=
  (∫ r in Set.Ioc 0 s, ∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (s - r) (x - z)) ^ 2) +
    ∫ r in Set.Ioc s t, ∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.sheTemporalIncrementEnergy`. -/
lemma sheTemporalIncrementEnergy_def (s t x : ℝ) :
    sheTemporalIncrementEnergy s t x =
      (∫ r in Set.Ioc 0 s,
          ∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (s - r) (x - z)) ^ 2) +
        ∫ r in Set.Ioc s t, ∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2 := rfl

/-- The temporal $L^2$ Green increment energy vanishes on the diagonal $s = t$. -/
@[simp, grind =] lemma sheTemporalIncrementEnergy_self (t x : ℝ) :
    sheTemporalIncrementEnergy t t x = 0 := by simp [sheTemporalIncrementEnergy_def]

private lemma sqrt_four_mul (y : ℝ) : √(4 * y) = 2 * √y := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma heatKernel_real_eq {u : ℝ} (hu : 0 < u) (w : ℝ) :
    heatKernel u w = 1 / √(4 * Real.pi * u) * Real.exp (-w ^ 2 / (4 * u)) := by
  rw [heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < 4 * Real.pi * u := by positivity
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
    one_div]

/-- Spatial correlation identity for the one-dimensional heat kernel: for all $u, v > 0$ and
$x, y \in \mathbb{R}$, $\int_{\mathbb{R}} G_u(x - z)\,G_v(y - z)\,dz = G_{u + v}(x - y)$. -/
theorem integral_heatKernel_mul_heatKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    ∫ z : ℝ, heatKernel u (x - z) * heatKernel v (y - z) = heatKernel (u + v) (x - y) := by
  have hconv := congr_fun (heatKernel_convolution_heatKernel hu hv) (x - y)
  rw [convolution_def] at hconv
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  calc ∫ z : ℝ, heatKernel u (x - z) * heatKernel v (y - z)
    _ = ∫ z : ℝ, heatKernel u (x - z) * heatKernel v (z - y) := by
      congr 1 with z; rw [show y - z = -(z - y) by ring, heatKernel_neg]
    _ = ∫ z : ℝ, heatKernel u (x - (z + x)) * heatKernel v ((z + x) - y) :=
      (integral_add_right_eq_self (μ := volume)
        (fun z : ℝ ↦ heatKernel u (x - z) * heatKernel v (z - y)) x).symm
    _ = ∫ z : ℝ, heatKernel u (-z) * heatKernel v (x - y + z) := by
      congr 1 with z; rw [show x - (z + x) = -z by ring, show z + x - y = x - y + z by ring]
    _ = ∫ z : ℝ, heatKernel u z * heatKernel v (x - y - z) := by
      rw [← integral_neg_eq_self]
      congr 1 with z; rw [neg_neg, ← sub_eq_add_neg]
    _ = heatKernel (u + v) (x - y) := hconv

private lemma integrable_heatKernel_mul_heatKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    Integrable (fun z : ℝ ↦ heatKernel u (x - z) * heatKernel v (y - z)) volume :=
  ((memLp_heatKernel (E := ℝ) hu (q := 2) (by norm_num)).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).integrable_mul
    ((memLp_heatKernel (E := ℝ) hv (q := 2) (by norm_num)).comp_measurePreserving
      (volume.measurePreserving_sub_left y))

/-- Squared $L^2(\mathbb{R})$ norm of the shifted one-dimensional heat kernel: for $u > 0$ and
$x \in \mathbb{R}$, $\int_{\mathbb{R}} G_u(x - z)^2\,dz = \frac{1}{\sqrt{8\pi u}}$. -/
theorem integral_heatKernel_sq {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ∫ z : ℝ, heatKernel u (x - z) ^ 2 = 1 / √(8 * Real.pi * u) := by
  have h := integral_heatKernel_mul_heatKernel hu hu x x
  simp only [← sq, sub_self] at h
  rw [h, heatKernel_real_eq (by positivity)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  congr 2; ring

private lemma integrableOn_inv_sqrt_sub_mul {a b c d m : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hm : 0 < m) (hd : m * b ≤ d) :
    IntegrableOn (fun r : ℝ ↦ 1 / √(c * (d - m * r))) (Set.Ioc a b) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h_eq : IntervalIntegrable (fun u : ℝ ↦ 1 / √(c * u)) volume (d - m * b) (d - m * a) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num)).const_mul
      (1 / √c)).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by nlinarith)] at hu
    have hu0 : 0 < u := by nlinarith [hu.1]
    rw [Real.sqrt_mul hc.le, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hu0.le,
      ← Real.sqrt_eq_rpow]
    ring
  have h1' : IntervalIntegrable (fun x ↦ 1 / √(c * (d - x))) volume (m * a) (m * b) := by
    simpa only [sub_sub_cancel] using h_eq.symm.comp_sub_left d
  have h2 := h1'.comp_mul_left (c := m)
  rwa [mul_div_cancel_left₀ a hm.ne', mul_div_cancel_left₀ b hm.ne'] at h2

private lemma integral_Ioc_inv_sqrt_sub_mul {a b c d m : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hm : 0 < m) (hd : m * b ≤ d) :
    ∫ r in Set.Ioc a b, 1 / √(c * (d - m * r)) =
      (2 / (m * √c)) * (√(d - m * a) - √(d - m * b)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_mul (fun u ↦ 1 / √(c * u)) hm.ne' d, smul_eq_mul]
  have hcongr : ∫ u in d - m * b..d - m * a, 1 / √(c * u) =
      (1 / √c) * ∫ u in d - m * b..d - m * a, u ^ (-(1 : ℝ) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by nlinarith)] at hu
    rcases eq_or_lt_of_le (by nlinarith [hu.1] : 0 ≤ u) with rfl | hupos
    · rw [Real.zero_rpow (by norm_num)]; simp
    · rw [Real.sqrt_mul hc.le, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hupos.le,
        ← Real.sqrt_eq_rpow]
      ring
  rw [hcongr, integral_rpow (Or.inl (by norm_num)),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

private lemma integral_Ioc_heatKernel_sq {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ∫ r in Set.Ioc s t, (∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2) =
      √(t - s) / √(2 * Real.pi) := by
  have hcongr : ∫ r in Set.Ioc s t, (∫ z : ℝ, heatKernel (t - r) (x - z) ^ 2) =
      ∫ r in Set.Ioc s t, 1 / √(8 * Real.pi * (t - 1 * r)) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [one_mul]; exact integral_heatKernel_sq (sub_pos.mpr hr.2) x
  rw [hcongr, integral_Ioc_inv_sqrt_sub_mul hst (by positivity) one_pos (by linarith)]
  simp only [one_mul, sub_self, Real.sqrt_zero, sub_zero]
  rw [show (8 : ℝ) * Real.pi = 4 * (2 * Real.pi) by ring, sqrt_four_mul]
  field_simp

/-- Exact pointwise variance of the one-dimensional linear stochastic heat equation: for every
$t \ge 0$ and $x \in \mathbb{R}$, $\mathcal{V}_{\mathrm{SHE}}(t, x) = \sqrt{t / (2\pi)}$. -/
theorem shePointwiseVariance_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    shePointwiseVariance t x = √(t / (2 * Real.pi)) := by
  rw [shePointwiseVariance_def, integral_Ioc_heatKernel_sq ht x, sub_zero, Real.sqrt_div ht]

/-- Nonnegativity of the spatial $L^2$ increment energy
`ProbabilityTheory.sheSpatialIncrementEnergy`. -/
theorem sheSpatialIncrementEnergy_nonneg (t x y : ℝ) :
    0 ≤ sheSpatialIncrementEnergy t x y := by
  rw [sheSpatialIncrementEnergy_def]
  exact setIntegral_nonneg measurableSet_Ioc fun r _ ↦ integral_nonneg fun z ↦ sq_nonneg _

private lemma integral_heatKernel_sub_sq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    ∫ z : ℝ, (heatKernel u (x - z) - heatKernel v (y - z)) ^ 2 =
      1 / √(8 * Real.pi * u) + 1 / √(8 * Real.pi * v) - 2 * heatKernel (u + v) (x - y) := by
  have hint_u : Integrable (fun z : ℝ ↦ heatKernel u (x - z) ^ 2) volume := by
    simpa only [sq] using integrable_heatKernel_mul_heatKernel hu hu x x
  have hint_v : Integrable (fun z : ℝ ↦ heatKernel v (y - z) ^ 2) volume := by
    simpa only [sq] using integrable_heatKernel_mul_heatKernel hv hv y y
  have hint_uv := integrable_heatKernel_mul_heatKernel hu hv x y
  calc ∫ z : ℝ, (heatKernel u (x - z) - heatKernel v (y - z)) ^ 2
    _ = ∫ z : ℝ, ((heatKernel u (x - z) ^ 2 + heatKernel v (y - z) ^ 2) -
          2 * (heatKernel u (x - z) * heatKernel v (y - z))) := by congr 1 with z; ring
    _ = (∫ z : ℝ, (heatKernel u (x - z) ^ 2 + heatKernel v (y - z) ^ 2)) -
          ∫ z : ℝ, 2 * (heatKernel u (x - z) * heatKernel v (y - z)) :=
        integral_sub (hint_u.add hint_v) (hint_uv.const_mul 2)
    _ = 1 / √(8 * Real.pi * u) + 1 / √(8 * Real.pi * v) - 2 * heatKernel (u + v) (x - y) := by
        rw [integral_add hint_u hint_v, integral_const_mul, integral_heatKernel_sq hu x,
          integral_heatKernel_sq hv y, integral_heatKernel_mul_heatKernel hu hv x y]

/-- Integral representation of the spatial $L^2$ increment energy: for $t \ge 0$ and
$x, y \in \mathbb{R}$,
$\Delta_{\mathrm{sp}}(t, x, y) = \int_{(0, t]} (2\pi u)^{-1/2}(1 - e^{-(x - y)^2/(8u)})\,du$. -/
theorem sheSpatialIncrementEnergy_eq {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    sheSpatialIncrementEnergy t x y =
      ∫ u in Set.Ioc 0 t, (1 / √(2 * Real.pi * u)) * (1 - Real.exp (-(x - y) ^ 2 / (8 * u))) := by
  rw [sheSpatialIncrementEnergy_def]
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  have hcongr : ∫ r in Set.Ioc 0 t,
      (∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (t - r) (y - z)) ^ 2) =
      ∫ r in Set.Ioc 0 t, (1 / √(2 * Real.pi * (t - r))) *
        (1 - Real.exp (-(x - y) ^ 2 / (8 * (t - r)))) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hu : 0 < t - r := sub_pos.mpr hr.2
    rw [integral_heatKernel_sub_sq hu hu x y, heatKernel_real_eq (by positivity)]
    rw [show 4 * Real.pi * (t - r + (t - r)) = 8 * Real.pi * (t - r) by ring,
      show 4 * (t - r + (t - r)) = 8 * (t - r) by ring,
      show 8 * Real.pi * (t - r) = 4 * (2 * Real.pi * (t - r)) by ring, sqrt_four_mul]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi * (t - r))]
    ring
  rw [hcongr, ← intervalIntegral.integral_of_le htpos.le,
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ (1 / √(2 * Real.pi * u)) * (1 - Real.exp (-(x - y) ^ 2 / (8 * u)))) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le htpos.le]

/-- Explicit uniform Lipschitz-in-variance spatial increment bound for $t \ge 0$ and
$x, y \in \mathbb{R}$: $\Delta_{\mathrm{sp}}(t, x, y) \le \frac{9}{4\sqrt{2\pi}}\,|x - y|$. -/
theorem sheSpatialIncrementEnergy_le {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    sheSpatialIncrementEnergy t x y ≤ (9 / (4 * √(2 * Real.pi))) * |x - y| := by
  set a : ℝ := |x - y|
  have ha : 0 ≤ a := abs_nonneg _
  rw [sheSpatialIncrementEnergy_eq ht, show (x - y) ^ 2 = a ^ 2 from (sq_abs (x - y)).symm]
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · rw [← ha0]; simp
  set T : ℝ := max t (a ^ 2)
  have hT_ge_t : t ≤ T := le_max_left _ _
  have hT_ge_a2 : a ^ 2 ≤ T := le_max_right _ _
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos hapos
  have hT_pos : 0 < T := ha2_pos.trans_le hT_ge_a2
  set f : ℝ → ℝ := fun u ↦ (1 / √(2 * Real.pi * u)) * (1 - Real.exp (-a ^ 2 / (8 * u)))
  have hf_bounds : ∀ u, 0 ≤ f u ∧ f u ≤ 1 / √(2 * Real.pi * u) := fun u ↦ by
    by_cases hu : 0 < u
    · have hexp_le : Real.exp (-a ^ 2 / (8 * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      exact ⟨mul_nonneg (by positivity) (by linarith),
        mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-a ^ 2 / (8 * u))])⟩
    · have h0 : √(2 * Real.pi * u) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hu))
      simp [f, h0]
  have hf_meas : AEStronglyMeasurable f volume := (by fun_prop : Measurable f).aestronglyMeasurable
  have hg_int :
      ∀ b, 0 ≤ b → IntegrableOn (fun u : ℝ ↦ 1 / √(2 * Real.pi * u)) (Set.Ioc 0 b) volume := by
    intro b hb
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num)).const_mul
      (1 / √(2 * Real.pi))).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le hb] at hu
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), show -(1 : ℝ) / 2 = -(1 / 2) by ring,
      Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
    ring
  have hf_int_T : IntegrableOn f (Set.Ioc 0 T) volume := by
    refine (hg_int T hT_pos.le).mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
    rw [Real.norm_of_nonneg (hf_bounds u).1]
    exact (hf_bounds u).2
  have hmono_T : ∫ u in Set.Ioc 0 t, f u ≤ ∫ u in Set.Ioc 0 T, f u :=
    setIntegral_mono_set hf_int_T (Filter.Eventually.of_forall fun u ↦ (hf_bounds u).1)
      (Eventually.of_forall <| Set.Ioc_subset_Ioc_right hT_ge_t)
  have hf_int_1 := hf_int_T.mono_set (Set.Ioc_subset_Ioc_right hT_ge_a2)
  have hf_int_2 := hf_int_T.mono_set (Set.Ioc_subset_Ioc_left ha2_pos.le)
  have hsplit : ∫ u in Set.Ioc 0 T, f u =
      (∫ u in Set.Ioc 0 (a ^ 2), f u) + ∫ u in Set.Ioc (a ^ 2) T, f u := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha2_pos.le hT_ge_a2,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf_int_1 hf_int_2]
  have h1 : ∫ u in Set.Ioc 0 (a ^ 2), f u ≤ 2 * a / √(2 * Real.pi) := by
    calc ∫ u in Set.Ioc 0 (a ^ 2), f u
      _ ≤ ∫ u in Set.Ioc 0 (a ^ 2), 1 / √(2 * Real.pi * u) :=
        setIntegral_mono_on hf_int_1
          (hg_int (a ^ 2) ha2_pos.le) measurableSet_Ioc fun u _ ↦ (hf_bounds u).2
      _ = (1 / √(2 * Real.pi)) * ∫ u in (0 : ℝ)..(a ^ 2), u ^ (-(1 : ℝ) / 2) := by
        rw [← intervalIntegral.integral_of_le ha2_pos.le, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ha2_pos.le] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hupos
        · rw [Real.zero_rpow (by norm_num)]; simp
        · rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
            show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hupos.le, ← Real.sqrt_eq_rpow]
          ring
      _ = 2 * a / √(2 * Real.pi) := by
        rw [integral_rpow (Or.inl (by norm_num)),
          show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_zero, Real.sqrt_sq ha]
        ring
  have h2 : ∫ u in Set.Ioc (a ^ 2) T, f u ≤ a / (4 * √(2 * Real.pi)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-(3 : ℝ) / 2)) (Set.Icc (a ^ 2) T) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ne_of_gt (ha2_pos.trans_le hu.1))
    have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(3 : ℝ) / 2)) volume (a ^ 2) T :=
      hcont.intervalIntegrable_of_Icc hT_ge_a2
    calc ∫ u in Set.Ioc (a ^ 2) T, f u
      _ ≤ ∫ u in Set.Ioc (a ^ 2) T, (a ^ 2 / (8 * √(2 * Real.pi))) * u ^ (-(3 : ℝ) / 2) := by
        refine setIntegral_mono_on hf_int_2
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_ge_a2).mp (hrpow_int.const_mul _))
          measurableSet_Ioc fun u hu ↦ ?_
        have hu_pos : 0 < u := ha2_pos.trans hu.1
        have hexp_bound : 1 - Real.exp (-a ^ 2 / (8 * u)) ≤ a ^ 2 / (8 * u) := by
          have hexp_ge := Real.add_one_le_exp (-a ^ 2 / (8 * u))
          have h_neg : -a ^ 2 / (8 * u) = -(a ^ 2 / (8 * u)) := by ring
          linarith
        calc f u ≤ (1 / √(2 * Real.pi * u)) * (a ^ 2 / (8 * u)) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
          _ = (a ^ 2 / (8 * √(2 * Real.pi))) * u ^ (-(3 : ℝ) / 2) := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
              show -(3 : ℝ) / 2 = -(1 / 2 + 1) by ring, Real.rpow_neg hu_pos.le,
              Real.rpow_add hu_pos, ← Real.sqrt_eq_rpow, Real.rpow_one]
            field_simp
      _ = (a ^ 2 / (8 * √(2 * Real.pi))) * ∫ u in (a ^ 2)..T, u ^ (-(3 : ℝ) / 2) := by
        rw [← intervalIntegral.integral_of_le hT_ge_a2, intervalIntegral.integral_const_mul]
      _ ≤ a / (4 * √(2 * Real.pi)) := by
        have h0_not : (0 : ℝ) ∉ Set.uIcc (a ^ 2) T := by
          rw [Set.uIcc_of_le hT_ge_a2]; exact fun h0 ↦ by linarith [h0.1]
        rw [integral_rpow (Or.inr ⟨by norm_num, h0_not⟩),
          show -(3 : ℝ) / 2 + 1 = -(1 / 2) by ring,
          Real.rpow_neg hT_pos.le, Real.rpow_neg ha2_pos.le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq ha]
        have hT_inv : 0 ≤ (√T)⁻¹ := by positivity
        have h_le : ((√T)⁻¹ - a⁻¹) / (-(1 / 2 : ℝ)) ≤ 2 * a⁻¹ := by
          have : ((√T)⁻¹ - a⁻¹) / (-(1 / 2 : ℝ)) = 2 * a⁻¹ - 2 * (√T)⁻¹ := by ring
          linarith
        calc (a ^ 2 / (8 * √(2 * Real.pi))) * (((√T)⁻¹ - a⁻¹) / (-(1 / 2)))
          _ ≤ (a ^ 2 / (8 * √(2 * Real.pi))) * (2 * a⁻¹) :=
            mul_le_mul_of_nonneg_left h_le (by positivity)
          _ = a / (4 * √(2 * Real.pi)) := by field_simp [hapos.ne']; ring
  linarith [show 2 * a / √(2 * Real.pi) + a / (4 * √(2 * Real.pi)) =
      (9 / (4 * √(2 * Real.pi))) * a by ring]

/-- Exact closed-form formula for the temporal $L^2$ Green increment energy: for $0 \le s \le t$
and $x \in \mathbb{R}$,
$\Delta_{\mathrm{tm}}(s, t, x) = \frac{\sqrt{t} + \sqrt{s}}{\sqrt{2\pi}} -
\frac{\sqrt{t + s} - \sqrt{t - s}}{\sqrt{\pi}}$. -/
theorem sheTemporalIncrementEnergy_eq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    sheTemporalIncrementEnergy s t x =
      (√t + √s) / √(2 * Real.pi) - (√(t + s) - √(t - s)) / √Real.pi := by
  rw [sheTemporalIncrementEnergy_def, integral_Ioc_heatKernel_sq hst x]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have h_hist : ∫ r in Set.Ioc 0 s,
      (∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (s - r) (x - z)) ^ 2) =
      (√t - √(t - s) + √s) / √(2 * Real.pi) - (√(t + s) - √(t - s)) / √Real.pi := by
    have hcongr : ∫ r in Set.Ioc 0 s,
        (∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (s - r) (x - z)) ^ 2) =
        ∫ r in Set.Ioc 0 s,
          ((1 / √(8 * Real.pi * (t - 1 * r)) + 1 / √(8 * Real.pi * (s - 1 * r))) -
            1 / √(Real.pi * (t + s - 2 * r))) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have ht_pos : 0 < t - r := by linarith [hr.2]
      have hs_r_pos : 0 < s - r := sub_pos.mpr hr.2
      have hts_pos : 0 < t + s - 2 * r := by linarith
      rw [integral_heatKernel_sub_sq ht_pos hs_r_pos x x, heatKernel_real_eq (by positivity)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one, one_mul]
      rw [show 4 * Real.pi * (t - r + (s - r)) = 4 * (Real.pi * (t + s - 2 * r)) by ring,
        sqrt_four_mul]
      field_simp [Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos hts_pos)]
    have hi1 := integrableOn_inv_sqrt_sub_mul hs_pos.le (c := 8 * Real.pi) (d := t) (m := 1)
      (by positivity) one_pos (by linarith)
    have hi2 := integrableOn_inv_sqrt_sub_mul hs_pos.le (c := 8 * Real.pi) (d := s) (m := 1)
      (by positivity) one_pos (by linarith)
    have hi3 := integrableOn_inv_sqrt_sub_mul hs_pos.le (c := Real.pi) (d := t + s) (m := 2)
      (by positivity) two_pos (by linarith)
    have hsplit_int : ∫ r in Set.Ioc 0 s,
        ((1 / √(8 * Real.pi * (t - 1 * r)) + 1 / √(8 * Real.pi * (s - 1 * r))) -
          1 / √(Real.pi * (t + s - 2 * r))) =
        ((∫ r in Set.Ioc 0 s, 1 / √(8 * Real.pi * (t - 1 * r))) +
          ∫ r in Set.Ioc 0 s, 1 / √(8 * Real.pi * (s - 1 * r))) -
          ∫ r in Set.Ioc 0 s, 1 / √(Real.pi * (t + s - 2 * r)) :=
      (integral_sub (hi1.add hi2) hi3).trans
        (congrArg (· - ∫ r in Set.Ioc 0 s, 1 / √(Real.pi * (t + s - 2 * r)))
          (integral_add hi1 hi2))
    rw [hcongr, hsplit_int,
      integral_Ioc_inv_sqrt_sub_mul hs_pos.le (by positivity) one_pos (by linarith),
      integral_Ioc_inv_sqrt_sub_mul hs_pos.le (by positivity) one_pos (by linarith),
      integral_Ioc_inv_sqrt_sub_mul hs_pos.le (by positivity) two_pos (by linarith)]
    simp only [mul_zero, sub_zero, one_mul, sub_self, Real.sqrt_zero]
    rw [show (8 : ℝ) * Real.pi = 4 * (2 * Real.pi) by ring, sqrt_four_mul,
      show t + s - 2 * s = t - s by ring]
    field_simp
  rw [h_hist]
  ring

/-- Attainment of the lower temporal constant $(2\pi)^{-1/2}$ at $s = 0$:
$\Delta_{\mathrm{tm}}(0, t, x) = \sqrt{t} / \sqrt{2\pi}$ for $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem sheTemporalIncrementEnergy_zero_left {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    sheTemporalIncrementEnergy 0 t x = √t / √(2 * Real.pi) := by
  rw [sheTemporalIncrementEnergy_eq le_rfl ht x]; simp

/-- Sharp lower bound for the temporal $L^2$ Green increment energy: for $s \le t$ and
$x \in \mathbb{R}$, $\frac{\sqrt{t - s}}{\sqrt{2\pi}} \le \Delta_{\mathrm{tm}}(s, t, x)$. -/
theorem le_sheTemporalIncrementEnergy {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    √(t - s) / √(2 * Real.pi) ≤ sheTemporalIncrementEnergy s t x := by
  rw [sheTemporalIncrementEnergy_def, integral_Ioc_heatKernel_sq hst x]
  have h_hist_nonneg : 0 ≤ ∫ r in Set.Ioc 0 s,
      ∫ z : ℝ, (heatKernel (t - r) (x - z) - heatKernel (s - r) (x - z)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦ integral_nonneg fun z ↦ sq_nonneg _
  linarith

private lemma add_sqrt_div_sqrt_two_pi_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (√t + √s) / √(2 * Real.pi) ≤ √(t + s) / √Real.pi := by
  have hsq : (√t + √s) ^ 2 ≤ (√2 * √(t + s)) ^ 2 := by
    rw [add_sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by linarith : 0 ≤ t + s)]
    nlinarith [sq_nonneg (√t - √s), Real.sq_sqrt ht, Real.sq_sqrt hs]
  have hle : √t + √s ≤ √2 * √(t + s) := le_of_sq_le_sq hsq (by positivity)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.sqrt_pos.mpr Real.pi_pos]

/-- Sharp upper bound for the temporal $L^2$ Green increment energy: for $0 \le s \le t$ and
$x \in \mathbb{R}$, $\Delta_{\mathrm{tm}}(s, t, x) \le \frac{\sqrt{t - s}}{\sqrt{\pi}}$. -/
theorem sheTemporalIncrementEnergy_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    sheTemporalIncrementEnergy s t x ≤ √(t - s) / √Real.pi := by
  rw [sheTemporalIncrementEnergy_eq hs hst x, sub_div]
  linarith [add_sqrt_div_sqrt_two_pi_le hs (hs.trans hst)]

/-- Asymptotic sharpness of the upper constant $\frac{1}{\sqrt{\pi}}$ in
`ProbabilityTheory.sheTemporalIncrementEnergy_le`: for any fixed lag $h \ge 0$ and site
$x \in \mathbb{R}$, $\Delta_{\mathrm{tm}}(s, s + h, x) \to \frac{\sqrt{h}}{\sqrt{\pi}}$ as
$s \to +\infty$. -/
theorem tendsto_sheTemporalIncrementEnergy_atTop {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    Tendsto (fun s : ℝ ↦ sheTemporalIncrementEnergy s (s + h) x) atTop (𝓝 (√h / √Real.pi)) := by
  have hdiff : Tendsto
      (fun s : ℝ ↦ (√(s + h) + √s) / √(2 * Real.pi) - √(s + h + s) / √Real.pi) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun s : ℝ ↦ √(s + h)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop h tendsto_id)).congr fun s ↦
          (Real.sqrt_eq_rpow (s + h)).symm
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := h)).div_atTop
      (hsqrt_top.const_mul_atTop (by positivity : 0 < √(2 * Real.pi))))
    filter_upwards [Filter.eventually_gt_atTop 0] with s hs
    have hs0 : 0 < s := hs
    have hsh : 0 < s + h := by linarith
    have h_nonpos : (√(s + h) + √s) / √(2 * Real.pi) - √(s + h + s) / √Real.pi ≤ 0 := by
      linarith [add_sqrt_div_sqrt_two_pi_le hs0.le hsh.le]
    rw [Real.norm_eq_abs, abs_of_nonpos h_nonpos, neg_sub]
    have h1 : √2 * √(s + h + s) ≤ 2 * √(s + h) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by linarith : 0 ≤ s + h + s), Real.sq_sqrt hsh.le]
      linarith
    have h2 : √(s + h) - √s ≤ h / √(s + h) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (√(s + h) - √s) * √(s + h) ≤ (√(s + h) - √s) * (√(s + h) + √s) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_pos.mpr hs0])
          (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
      have hdiff_sq : (√(s + h) - √s) * (√(s + h) + √s) = h := by
        nlinarith [mul_self_sqrt hsh.le, mul_self_sqrt hs0.le]
      linarith
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hnum : √2 * √(s + h + s) - (√(s + h) + √s) ≤ h / √(s + h) := by linarith
    calc √(s + h + s) / √Real.pi - (√(s + h) + √s) / (√2 * √Real.pi)
      _ = (√2 * √(s + h + s) - (√(s + h) + √s)) / (√2 * √Real.pi) := by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
          Real.sqrt_ne_zero'.mpr Real.pi_pos]
      _ ≤ (h / √(s + h)) / (√2 * √Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = h / (√2 * √Real.pi * √(s + h)) := by ring
  have hadd := hdiff.add (tendsto_const_nhds (x := √h / √Real.pi))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with s hs
  rw [sheTemporalIncrementEnergy_eq hs (by linarith) x, add_sub_cancel_left]
  ring

end HeatKernelIncrements

/-! ### Gaussian Hypercontractivity Bridge to the Kolmogorov Continuity Condition -/

section GaussianKolmogorovBridge

/-- Explicit centered Gaussian moment constant
$M_n(K) = (2K)^{n/2}\,\frac{\Gamma((n + 1)/2)}{\sqrt{\pi}} \in \mathbb{R}_{\ge 0}$ appearing in
the Kolmogorov moment bound for centered Gaussian increments with variance constant
$K \in \mathbb{R}_{\ge 0}$. -/
noncomputable def gaussianKolmogorovConst (K : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((2 * (K : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi)

/-- Definitional unfolding of `ProbabilityTheory.gaussianKolmogorovConst`. -/
lemma gaussianKolmogorovConst_def (K : ℝ≥0) (n : ℕ) :
    gaussianKolmogorovConst K n =
      Real.toNNReal ((2 * (K : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi) :=
  rfl

/-- Real coercion of `ProbabilityTheory.gaussianKolmogorovConst`, evaluating to
$(2K)^{n/2}\,\Gamma((n + 1)/2) / \sqrt{\pi}$. -/
@[simp, grind =] lemma coe_gaussianKolmogorovConst (K : ℝ≥0) (n : ℕ) :
    (gaussianKolmogorovConst K n : ℝ) =
      (2 * (K : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi := by
  rw [gaussianKolmogorovConst_def, Real.coe_toNNReal]
  have := Real.Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / 2)
  positivity

/-- For any positive integer moment order $n \ge 1$, the Gaussian Kolmogorov constant vanishes
at variance constant $K = 0$. -/
@[simp] lemma gaussianKolmogorovConst_zero_left {n : ℕ} (hn : 1 ≤ n) :
    gaussianKolmogorovConst 0 n = 0 := by
  ext; rw [coe_gaussianKolmogorovConst, NNReal.coe_zero, mul_zero,
    Real.zero_rpow (by positivity : (n : ℝ) / 2 ≠ 0), zero_mul, zero_div]

/-- **Centered Gaussian increment bridge to Kolmogorov processes**: if a measurable real-valued
process $X \colon T \to \Omega \to \mathbb{R}$ on a pseudo-metric space $T$ has centered Gaussian
increments $X_s - X_t \sim \mathcal{N}(0, v(s, t))$ under $P$ with variance bound
$v(s, t) \le K\,d_T(s, t)^{2\alpha}$ ($\alpha > 0$), then for every integer $n \ge 1$, $X$
satisfies `ProbabilityTheory.IsKolmogorovProcess` with exponents $(n, n\alpha)$ and constant
`ProbabilityTheory.gaussianKolmogorovConst` $K$ $n$. -/
theorem isKolmogorovProcess_of_hasLaw_gaussianReal
    {T Ω : Type*} [PseudoMetricSpace T] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    {α : ℝ} (hα : 0 < α) {K : ℝ≥0} {v : T → T → ℝ≥0}
    (hlaw : ∀ s t, HasLaw (fun ω ↦ X s ω - X t ω) (gaussianReal 0 (v s t)) P)
    (hv : ∀ s t, (v s t : ℝ) ≤ (K : ℝ) * dist s t ^ (2 * α))
    {n : ℕ} (hn : 1 ≤ n) :
    IsKolmogorovProcess X P (n : ℝ) ((n : ℝ) * α) (gaussianKolmogorovConst K n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hX ?_ hn_pos (mul_pos hn_pos hα)
  intro s t
  have h_edist : ∀ ω, edist (X s ω) (X t ω) ^ (n : ℝ) =
      ENNReal.ofReal (|X s ω - X t ω| ^ n) := fun ω ↦ by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hn_pos.le,
      Real.rpow_natCast]
  simp_rw [h_edist]
  have h_meas_abs : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ n)) := by fun_prop
  rw [(hlaw s t).lintegral_comp h_meas_abs.aemeasurable]
  have hint : Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 (v s t)) := by
    have hm := (memLp_id_gaussianReal' (μ := 0) (v := v s t) (n : ℝ≥0∞) (by simp)).norm
    have hp := hm.integrable_norm_rpow (p := (n : ℝ≥0∞)) (by positivity) (by simp)
    simpa [Real.rpow_natCast] using hp
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ by positivity)]
  have hmom := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 (v s t) n
  simp only [sub_zero] at hmom
  rw [hmom, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (mul_pos hn_pos hα).le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [coe_gaussianKolmogorovConst]
  have hGamma_pos := Real.Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / 2)
  have hGamma : 0 ≤ Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi := by positivity
  have h2v : 2 * (v s t : ℝ) ≤ 2 * (K : ℝ) * dist s t ^ (2 * α) := by linarith [hv s t]
  have hrpow : (2 * (v s t : ℝ)) ^ ((n : ℝ) / 2) ≤
      (2 * (K : ℝ)) ^ ((n : ℝ) / 2) * dist s t ^ ((n : ℝ) * α) := by
    refine (Real.rpow_le_rpow (by positivity) h2v (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul dist_nonneg]
    congr 2; ring
  have hmul := mul_le_mul_of_nonneg_right hrpow hGamma
  linarith [show (2 * (v s t : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi =
      (2 * (v s t : ℝ)) ^ ((n : ℝ) / 2) * (Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi) by ring,
    show ((2 * (K : ℝ)) ^ ((n : ℝ) / 2) * dist s t ^ ((n : ℝ) * α)) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi) =
      (2 * (K : ℝ)) ^ ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) / √Real.pi *
        dist s t ^ ((n : ℝ) * α) by ring]

/-- Spatial Kolmogorov regularity for the linear stochastic heat equation: if
$X \colon \mathbb{R} \to \Omega \to \mathbb{R}$ is measurable with increments
$X_x - X_y \sim \mathcal{N}(0, \Delta_{\mathrm{sp}}(t_0, x, y))$ ($t_0 \ge 0$), then $X$ satisfies
`ProbabilityTheory.IsKolmogorovProcess` with exponents $(n, n/2)$ for all $n \ge 1$. -/
theorem isKolmogorovProcess_sheSpatial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ x, Measurable (X x)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hlaw : ∀ x y, HasLaw (fun ω ↦ X x ω - X y ω)
      (gaussianReal 0 (Real.toNNReal (sheSpatialIncrementEnergy t₀ x y))) P)
    {n : ℕ} (hn : 1 ≤ n) :
    IsKolmogorovProcess X P (n : ℝ) ((n : ℝ) / 2)
      (gaussianKolmogorovConst (Real.toNNReal (9 / (4 * √(2 * Real.pi)))) n) := by
  have h := isKolmogorovProcess_of_hasLaw_gaussianReal hX (α := 1 / 2) (by norm_num)
    (K := Real.toNNReal (9 / (4 * √(2 * Real.pi)))) hlaw (fun x y ↦ ?_) hn
  · simpa only [div_eq_mul_inv, one_mul] using h
  · rw [Real.coe_toNNReal _ (sheSpatialIncrementEnergy_nonneg t₀ x y),
      Real.coe_toNNReal _ (by positivity), Real.dist_eq,
      show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
    exact sheSpatialIncrementEnergy_le ht₀ x y

/-- For every $n \ge 3$, the spatial Kolmogorov exponent $n / 2$ exceeds $1$. -/
theorem one_lt_sheSpatial_kolmogorovExponent {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < (n : ℝ) / 2 := by
  linarith [show (3 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]

/-- Temporal Kolmogorov regularity for the linear stochastic heat equation: if
$Y \colon \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ is measurable with increments
$Y_s - Y_t \sim \mathcal{N}(0, \Delta_{\mathrm{tm}}(\min(s, t), \max(s, t), x_0))$, then $Y$
satisfies `ProbabilityTheory.IsKolmogorovProcess` with exponents $(n, n/4)$ for all $n \ge 1$. -/
theorem isKolmogorovProcess_sheTemporal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (x₀ : ℝ)
    (hlaw : ∀ s t : ℝ≥0, HasLaw (fun ω ↦ Y s ω - Y t ω)
      (gaussianReal 0
        (Real.toNNReal (sheTemporalIncrementEnergy (min (s : ℝ) t) (max (s : ℝ) t) x₀))) P)
    {n : ℕ} (hn : 1 ≤ n) :
    IsKolmogorovProcess Y P (n : ℝ) ((n : ℝ) / 4)
      (gaussianKolmogorovConst (Real.toNNReal (1 / √Real.pi)) n) := by
  have h := isKolmogorovProcess_of_hasLaw_gaussianReal hY (α := 1 / 4) (by norm_num)
    (K := Real.toNNReal (1 / √Real.pi)) hlaw (fun s t ↦ ?_) hn
  · simpa only [div_eq_mul_inv, one_mul] using h
  · have hmin_nonneg : 0 ≤ min (s : ℝ) (t : ℝ) := le_min s.coe_nonneg t.coe_nonneg
    have hmin_le_max : min (s : ℝ) (t : ℝ) ≤ max (s : ℝ) (t : ℝ) := min_le_max
    have h_nonneg : 0 ≤ sheTemporalIncrementEnergy (min (s : ℝ) t) (max (s : ℝ) t) x₀ :=
      (by positivity : (0 : ℝ) ≤ √(max (s : ℝ) t - min (s : ℝ) t) / √(2 * Real.pi)).trans
        (le_sheTemporalIncrementEnergy hmin_le_max x₀)
    rw [Real.coe_toNNReal _ h_nonneg, Real.coe_toNNReal _ (by positivity), NNReal.dist_eq,
      show (2 : ℝ) * (1 / 4) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    calc sheTemporalIncrementEnergy (min (s : ℝ) t) (max (s : ℝ) t) x₀
      _ ≤ √(max (s : ℝ) t - min (s : ℝ) t) / √Real.pi :=
        sheTemporalIncrementEnergy_le hmin_nonneg hmin_le_max x₀
      _ = (1 / √Real.pi) * √|(s : ℝ) - (t : ℝ)| := by
        rw [max_sub_min_eq_abs, abs_sub_comm]; ring

/-- For every $n \ge 5$, the temporal Kolmogorov exponent $n / 4$ exceeds $1$. -/
theorem one_lt_sheTemporal_kolmogorovExponent {n : ℕ} (hn : 5 ≤ n) : (1 : ℝ) < (n : ℝ) / 4 := by
  linarith [show (5 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]

end GaussianKolmogorovBridge

end ProbabilityTheory
