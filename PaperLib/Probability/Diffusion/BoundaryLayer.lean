/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Boundary-Layer Coordinate Maps, Logarithmic Exit Bounds, and Doeblin Half-Cylinder Contraction

This module provides probabilistic and analytic tools for singular-perturbation boundary-layer
analysis, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Boundary-layer blow-up and logarithmic coordinate maps** (`blowUpCoordEquiv`,
   `logRadialEquiv`, `deriv_comp_log`, `deriv_deriv_comp_log`, `secondDeriv_comp_log`,
   `cauchyEuler_comp_log`): homeomorphisms $(y, z) \mapsto (y, z / \varepsilon)$ and
   $z \mapsto \ln z$ together with the second-order logarithmic chain rule transforming
   Cauchy–Euler terms $z^2 \alpha u''(z) + z \beta u'(z)$ into constant-coefficient derivatives
   $\alpha f''(\ln z) + (\beta - \alpha) f'(\ln z)$.
2. **Power-law supermartingale ruin and two-sided harmonic exit bounds**
   (`prob_le_of_nonneg_stopped_expectation_le`, `prob_hitBefore_le_rpow`,
   `tendsto_const_mul_div_rpow_atTop_zero`, `twoSidedHarmonicExitProbBounds`,
   `twoSidedHarmonicExitProbBounds_in`, `twoSidedHarmonicExitProbBounds_perturbed`,
   `twoSidedHarmonicExitProbBounds_in_perturbed`): Markov/supermartingale ruin bounds for hitting
   probabilities and two-sided harmonic exit estimates, including relative-error perturbations.
3. **Doeblin minorization contraction, half-cylinder convergence, and Riesz exit measures**
   (`abs_integral_sub_le_one_sub_mul_osc`, `uniformCauchy_of_geometric_oscillation`,
   `tendsto_of_geometric_oscillation`, `existsUnique_probMeasure_of_positive_functional`):
   oscillation contraction under a common Doeblin minorization, uniform half-cylinder convergence
   to a scalar limit under geometric oscillation decay, and uniqueness of the Borel probability
   exit measure on a compact metric space via Riesz–Markov–Kakutani.

## Main declarations

* `PaperLib.ProbabilityTheory.blowUpCoordEquiv`, `PaperLib.ProbabilityTheory.logRadialEquiv`:
  boundary-layer blow-up and logarithmic radial homeomorphisms.
* `PaperLib.ProbabilityTheory.deriv_comp_log`,
  `PaperLib.ProbabilityTheory.deriv_deriv_comp_log`,
  `PaperLib.ProbabilityTheory.secondDeriv_comp_log`,
  `PaperLib.ProbabilityTheory.cauchyEuler_comp_log`: logarithmic first- and second-order chain
  rules.
* `PaperLib.ProbabilityTheory.prob_le_of_nonneg_stopped_expectation_le`,
  `PaperLib.ProbabilityTheory.prob_hitBefore_le_rpow`,
  `PaperLib.ProbabilityTheory.tendsto_const_mul_div_rpow_atTop_zero`: supermartingale ruin
  inequality and power-law escape limit.
* `PaperLib.ProbabilityTheory.twoSidedHarmonicExitProbBounds`,
  `PaperLib.ProbabilityTheory.twoSidedHarmonicExitProbBounds_in`,
  `PaperLib.ProbabilityTheory.twoSidedHarmonicExitProbBounds_perturbed`,
  `PaperLib.ProbabilityTheory.twoSidedHarmonicExitProbBounds_in_perturbed`: two-sided harmonic
  exit probability bounds and perturbed specializations.
* `PaperLib.ProbabilityTheory.abs_integral_sub_le_one_sub_mul_osc`,
  `PaperLib.ProbabilityTheory.uniformCauchy_of_geometric_oscillation`,
  `PaperLib.ProbabilityTheory.tendsto_of_geometric_oscillation`,
  `PaperLib.ProbabilityTheory.existsUnique_probMeasure_of_positive_functional`: Doeblin coupling
  contraction, uniform half-cylinder convergence, and Riesz exit-measure uniqueness.

## References

* Mark Freidlin, Leonid Koralov, *Perturbations of Parabolic Equations and Diffusion Processes
  with Degeneration: Boundary Problems, Metastability, and Homogenization*, arXiv:2112.14224
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

section CoordinateMaps

/-- Boundary-layer blow-up homeomorphism `(y, z) ↦ (y, z / ε)` on `S × ℝ` for `0 < ε`. -/
noncomputable def blowUpCoordEquiv {S : Type*} [TopologicalSpace S] (ε : ℝ) (hε : 0 < ε) :
    (S × ℝ) ≃ₜ (S × ℝ) where
  toFun p := (p.1, p.2 / ε)
  invFun q := (q.1, ε * q.2)
  left_inv p := Prod.ext rfl (by field_simp [hε.ne'])
  right_inv q := Prod.ext rfl (by field_simp [hε.ne'])
  continuous_toFun := continuous_fst.prodMk (continuous_snd.div_const ε)
  continuous_invFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)

/-- Forward evaluation of `PaperLib.ProbabilityTheory.blowUpCoordEquiv`. -/
@[simp, grind =] lemma blowUpCoordEquiv_apply {S : Type*} [TopologicalSpace S]
    (ε : ℝ) (hε : 0 < ε) (p : S × ℝ) :
    blowUpCoordEquiv ε hε p = (p.1, p.2 / ε) := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.blowUpCoordEquiv`. -/
@[simp, grind =] lemma blowUpCoordEquiv_symm_apply {S : Type*} [TopologicalSpace S]
    (ε : ℝ) (hε : 0 < ε) (q : S × ℝ) :
    (blowUpCoordEquiv ε hε).symm q = (q.1, ε * q.2) := by rfl

/-- Radial logarithmic homeomorphism `{z : ℝ // 0 < z} ≃ₜ ℝ` sending `z` to `Real.log z`. -/
noncomputable def logRadialEquiv : {z : ℝ // 0 < z} ≃ₜ ℝ where
  toFun z := Real.log z.val
  invFun r := ⟨Real.exp r, Real.exp_pos r⟩
  left_inv z := Subtype.ext (Real.exp_log z.property)
  right_inv r := Real.log_exp r
  continuous_toFun :=
    Real.continuousOn_log.comp_continuous continuous_subtypeVal (fun z ↦ z.property.ne')
  continuous_invFun := Real.continuous_exp.subtype_mk _

/-- Forward evaluation of `PaperLib.ProbabilityTheory.logRadialEquiv`. -/
@[simp, grind =] lemma logRadialEquiv_apply (z : {z : ℝ // 0 < z}) :
    logRadialEquiv z = Real.log z.val := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.logRadialEquiv`. -/
@[simp, grind =] lemma logRadialEquiv_symm_apply (r : ℝ) :
    logRadialEquiv.symm r = ⟨Real.exp r, Real.exp_pos r⟩ := by rfl

/-- First-order logarithmic chain rule: for `0 < z` and any `f : ℝ → ℝ`,
`deriv (fun x ↦ f (Real.log x)) z = deriv f (Real.log z) / z`. -/
theorem deriv_comp_log {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    deriv (fun x ↦ f (Real.log x)) z = deriv f (Real.log z) / z := by
  by_cases hf : DifferentiableAt ℝ f (Real.log z)
  · have hlog : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz.ne'
    have hcomp : HasDerivAt (fun x ↦ f (Real.log x)) (deriv f (Real.log z) * z⁻¹) z :=
      hf.hasDerivAt.comp z hlog
    rw [hcomp.deriv, div_eq_mul_inv]
  · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ f (Real.log x)) z := by
      intro hdiff
      have hexp : HasDerivAt Real.exp (Real.exp (Real.log z)) (Real.log z) :=
        Real.hasDerivAt_exp (Real.log z)
      have hdiff' : DifferentiableAt ℝ (fun x ↦ f (Real.log x)) (Real.exp (Real.log z)) := by
        rwa [Real.exp_log hz]
      have hcomp := hdiff'.comp (Real.log z) hexp.differentiableAt
      exact hf (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp))
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, zero_div]

/-- Second derivative of `x ↦ f (Real.log x)` at `0 < z` when `deriv f` is differentiable at
`Real.log z`. -/
theorem deriv_deriv_comp_log {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ (deriv f) (Real.log z)) :
    deriv (deriv (fun x ↦ f (Real.log x))) z =
      (deriv (deriv f) (Real.log z) - deriv f (Real.log z)) / z ^ 2 := by
  have hev : deriv (fun x ↦ f (Real.log x)) =ᶠ[𝓝 z] fun x ↦ deriv f (Real.log x) / x := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact deriv_comp_log hx
  rw [hev.deriv_eq]
  have hlog : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz.ne'
  have hnum : HasDerivAt (fun x ↦ deriv f (Real.log x))
      (deriv (deriv f) (Real.log z) * z⁻¹) z := hf.hasDerivAt.comp z hlog
  have hden : HasDerivAt (fun x : ℝ ↦ x) 1 z := hasDerivAt_id z
  have hdiv : HasDerivAt (fun x ↦ deriv f (Real.log x) / x)
      ((deriv (deriv f) (Real.log z) * z⁻¹ * z - deriv f (Real.log z) * 1) / z ^ 2) z :=
    hnum.div hden hz.ne'
  rw [hdiv.deriv]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hz_ne]

/-- Logarithmic second-order chain rule: for `0 < z` and `deriv f` differentiable at
`Real.log z`, `z ^ 2 * (f ∘ log)''(z) + z * (f ∘ log)'(z) = f''(log z)`. -/
theorem secondDeriv_comp_log {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ (deriv f) (Real.log z)) :
    z ^ 2 * deriv (deriv (fun x ↦ f (Real.log x))) z +
      z * deriv (fun x ↦ f (Real.log x)) z = deriv (deriv f) (Real.log z) := by
  rw [deriv_deriv_comp_log hz hf, deriv_comp_log hz]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hz_ne]
  ring

/-- Cauchy–Euler logarithmic transformation:
`z ^ 2 * α * (f ∘ log)''(z) + z * β * (f ∘ log)'(z) = α * f''(log z) + (β - α) * f'(log z)`. -/
theorem cauchyEuler_comp_log {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : DifferentiableAt ℝ (deriv f) (Real.log z)) (α β : ℝ) :
    z ^ 2 * α * deriv (deriv (fun x ↦ f (Real.log x))) z +
      z * β * deriv (fun x ↦ f (Real.log x)) z =
      α * deriv (deriv f) (Real.log z) + (β - α) * deriv f (Real.log z) := by
  rw [deriv_deriv_comp_log hz hf, deriv_comp_log hz]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hz_ne]
  ring

end CoordinateMaps

section SupermartingaleRuinBounds

/-- **Supermartingale ruin inequality (Markov bound on a stopped supermartingale)**:
if `W` is nonnegative a.e. and integrable under a finite measure `P`, and `c ≤ W` a.e. on a
measurable event `A` (`0 < c`), then `P.real A ≤ (∫ ω, W ω ∂P) / c`. -/
theorem prob_le_of_nonneg_stopped_expectation_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℝ} (hW_int : Integrable W P)
    (hW_nonneg : 0 ≤ᵐ[P] W) {A : Set Ω} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c)
    (hAW : ∀ᵐ ω ∂P, ω ∈ A → c ≤ W ω) :
    P.real A ≤ (∫ ω, W ω ∂P) / c := by
  have hc_int : IntegrableOn (fun _ ↦ c) A P := integrableOn_const
  have hAW_rest : (fun _ ↦ c) ≤ᵐ[P.restrict A] W := (ae_restrict_iff' hA).2 hAW
  have h1 : c * P.real A = ∫ _ in A, c ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in A, c ∂P ≤ ∫ ω in A, W ω ∂P :=
    integral_mono_ae hc_int hW_int.integrableOn hAW_rest
  have h3 : ∫ ω in A, W ω ∂P ≤ ∫ ω, W ω ∂P :=
    setIntegral_le_integral hW_int hW_nonneg
  have hmul : c * P.real A ≤ ∫ ω, W ω ∂P := h1 ▸ h2.trans h3
  exact (le_div_iff₀' hc).2 hmul

/-- **Power-law ruin bound**: if `W ω = φ_val ω * Z_stop ω ^ (-lam)` (`lam > 0`, `φ_val ≥ c_φ > 0`,
`Z_stop > 0` a.e.) satisfies `∫ ω, W ω ∂P ≤ C_φ * z ^ (-lam)`, then for every `r > 0` with
`{ω | Z_stop ω ≤ r}` measurable, `P.real {ω | Z_stop ω ≤ r} ≤ (C_φ / c_φ) * (r / z) ^ lam`. -/
theorem prob_hitBefore_le_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {φ_val Z_stop : Ω → ℝ}
    {lam c_φ C_φ z r : ℝ} (hlam : 0 < lam) (hc_φ : 0 < c_φ) (hz : 0 < z) (hr : 0 < r)
    (hZ_meas : MeasurableSet {ω | Z_stop ω ≤ r})
    (hZ_pos : ∀ᵐ ω ∂P, 0 < Z_stop ω)
    (hφ : ∀ᵐ ω ∂P, c_φ ≤ φ_val ω)
    (hW_int : Integrable (fun ω ↦ φ_val ω * Z_stop ω ^ (-lam)) P)
    (hW_exp : ∫ ω, φ_val ω * Z_stop ω ^ (-lam) ∂P ≤ C_φ * z ^ (-lam)) :
    P.real {ω | Z_stop ω ≤ r} ≤ (C_φ / c_φ) * (r / z) ^ lam := by
  have hW_nonneg : 0 ≤ᵐ[P] fun ω ↦ φ_val ω * Z_stop ω ^ (-lam) := by
    filter_upwards [hZ_pos, hφ] with ω hωZ hωφ
    exact mul_nonneg (hc_φ.le.trans hωφ) (Real.rpow_nonneg hωZ.le _)
  have hc_pos : 0 < c_φ * r ^ (-lam) := mul_pos hc_φ (Real.rpow_pos_of_pos hr _)
  have hAW : ∀ᵐ ω ∂P, ω ∈ {ω | Z_stop ω ≤ r} →
      c_φ * r ^ (-lam) ≤ φ_val ω * Z_stop ω ^ (-lam) := by
    filter_upwards [hZ_pos, hφ] with ω hωZ hωφ hωr
    have hrpow : r ^ (-lam) ≤ Z_stop ω ^ (-lam) :=
      Real.rpow_le_rpow_of_nonpos hωZ hωr (neg_nonpos.mpr hlam.le)
    exact mul_le_mul hωφ hrpow (Real.rpow_nonneg hr.le _) (hc_φ.le.trans hωφ)
  have hbound := prob_le_of_nonneg_stopped_expectation_le hW_int hW_nonneg hZ_meas hc_pos hAW
  refine hbound.trans ((div_le_div_iff_of_pos_right hc_pos).2 hW_exp |>.trans_eq ?_)
  have hr_pow : r ^ (-lam) = (r ^ lam)⁻¹ := Real.rpow_neg hr.le lam
  have hz_pow : z ^ (-lam) = (z ^ lam)⁻¹ := Real.rpow_neg hz.le lam
  rw [hr_pow, hz_pow, Real.div_rpow hr.le hz.le]
  have hr_ne : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr lam).ne'
  have hz_ne : z ^ lam ≠ 0 := (Real.rpow_pos_of_pos hz lam).ne'
  have hc_ne : c_φ ≠ 0 := hc_φ.ne'
  field_simp [hr_ne, hz_ne, hc_ne]

/-- As `z → ∞`, `(C * (r / z) ^ lam) → 0` for any `lam > 0`. -/
theorem tendsto_const_mul_div_rpow_atTop_zero (C r lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun z ↦ C * (r / z) ^ lam) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun z : ℝ ↦ r / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ lam) (𝓝 0) (𝓝 ((0 : ℝ) ^ lam)) :=
    (Real.continuous_rpow_const hlam.le).continuousAt.tendsto
  have hzero : (0 : ℝ) ^ lam = 0 := Real.zero_rpow hlam.ne'
  rw [hzero] at hrpow
  simpa using (tendsto_const_nhds (x := C)).mul (hrpow.comp hdiv)

private lemma indicator_sum_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_in A_out : Set Ω}
    (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    (hOutMeas : MeasurableSet A_out) (aIn aOut : ℝ) :
    ∫ ω, (A_in.indicator (fun _ ↦ aIn) ω + A_out.indicator (fun _ ↦ aOut) ω) ∂P =
      aIn + (aOut - aIn) * P.real A_out := by
  have hInEq : A_in = A_outᶜ := by
    ext ω
    constructor
    · intro hω hω'
      exact hDisj.le_bot ⟨hω, hω'⟩
    · intro hω
      have : ω ∈ A_in ∪ A_out := hUnion.symm ▸ Set.mem_univ ω
      exact this.resolve_right hω
  have hInMeas : MeasurableSet A_in := hInEq ▸ hOutMeas.compl
  have hIntIn : Integrable (A_in.indicator (fun _ ↦ aIn)) P :=
    (integrableOn_const (C := aIn)).integrable_indicator hInMeas
  have hIntOut : Integrable (A_out.indicator (fun _ ↦ aOut)) P :=
    (integrableOn_const (C := aOut)).integrable_indicator hOutMeas
  rw [integral_add hIntIn hIntOut, integral_indicator hInMeas, integral_indicator hOutMeas,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    hInEq, measureReal_compl hOutMeas]
  simp [measureReal_def]
  ring

private lemma indicator_sum_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A_in A_out : Set Ω} (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    {W : Ω → ℝ} {aIn aOut : ℝ}
    (hAE : ∀ᵐ ω ∂P, (ω ∈ A_in → aIn ≤ W ω) ∧ (ω ∈ A_out → aOut ≤ W ω)) :
    ∀ᵐ ω ∂P, A_in.indicator (fun _ ↦ aIn) ω + A_out.indicator (fun _ ↦ aOut) ω ≤ W ω := by
  filter_upwards [hAE] with ω hω
  by_cases hOut : ω ∈ A_out
  · have hNotIn : ω ∉ A_in := fun hIn ↦ hDisj.le_bot ⟨hIn, hOut⟩
    simp [hNotIn, hOut, hω.2 hOut]
  · have hIn : ω ∈ A_in := (hUnion.symm ▸ Set.mem_univ ω).resolve_right hOut
    simp [hIn, hOut, hω.1 hIn]

private lemma le_indicator_sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A_in A_out : Set Ω} (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    {W : Ω → ℝ} {aIn aOut : ℝ}
    (hAE : ∀ᵐ ω ∂P, (ω ∈ A_in → W ω ≤ aIn) ∧ (ω ∈ A_out → W ω ≤ aOut)) :
    ∀ᵐ ω ∂P, W ω ≤ A_in.indicator (fun _ ↦ aIn) ω + A_out.indicator (fun _ ↦ aOut) ω := by
  filter_upwards [hAE] with ω hω
  by_cases hOut : ω ∈ A_out
  · have hNotIn : ω ∉ A_in := fun hIn ↦ hDisj.le_bot ⟨hIn, hOut⟩
    simp [hNotIn, hOut, hω.2 hOut]
  · have hIn : ω ∈ A_in := (hUnion.symm ▸ Set.mem_univ ω).resolve_right hOut
    simp [hIn, hOut, hω.1 hIn]

/-- **Two-sided harmonic exit probability bounds**: on a probability space `P` partitioned into
`A_in` and `A_out`, upper and lower supermartingale and submartingale barriers `W_sup`, `W_sub`
yield exact two-sided bounds on `P.real A_out`. -/
theorem twoSidedHarmonicExitProbBounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_in A_out : Set Ω}
    (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    (hOutMeas : MeasurableSet A_out)
    {W_sup W_sub : Ω → ℝ} (hSupInt : Integrable W_sup P) (hSubInt : Integrable W_sub P)
    {vSup vSub aInSup aOutSup aInSub aOutSub : ℝ}
    (hSupExp : ∫ ω, W_sup ω ∂P ≤ vSup)
    (hSupAE : ∀ᵐ ω ∂P, (ω ∈ A_in → aInSup ≤ W_sup ω) ∧ (ω ∈ A_out → aOutSup ≤ W_sup ω))
    (hSupLt : aInSup < aOutSup)
    (hSubExp : vSub ≤ ∫ ω, W_sub ω ∂P)
    (hSubAE : ∀ᵐ ω ∂P, (ω ∈ A_in → W_sub ω ≤ aInSub) ∧ (ω ∈ A_out → W_sub ω ≤ aOutSub))
    (hSubLt : aInSub < aOutSub) :
    (vSub - aInSub) / (aOutSub - aInSub) ≤ P.real A_out ∧
      P.real A_out ≤ (vSup - aInSup) / (aOutSup - aInSup) := by
  have hInEq : A_in = A_outᶜ := by
    ext ω
    exact ⟨fun h h' ↦ hDisj.le_bot ⟨h, h'⟩,
      fun h ↦ (hUnion.symm ▸ Set.mem_univ ω).resolve_right h⟩
  have hInMeas : MeasurableSet A_in := hInEq ▸ hOutMeas.compl
  constructor
  · have hIndInt : Integrable
        (fun ω ↦ A_in.indicator (fun _ ↦ aInSub) ω + A_out.indicator (fun _ ↦ aOutSub) ω) P :=
      ((integrableOn_const (C := aInSub)).integrable_indicator hInMeas).add
        ((integrableOn_const (C := aOutSub)).integrable_indicator hOutMeas)
    have hMono := integral_mono_ae hSubInt hIndInt (le_indicator_sum_ae hDisj hUnion hSubAE)
    rw [indicator_sum_integral_eq hDisj hUnion hOutMeas] at hMono
    have hDiff : vSub - aInSub ≤ (aOutSub - aInSub) * P.real A_out := by
      linarith [hSubExp.trans hMono]
    exact (div_le_iff₀' (sub_pos.mpr hSubLt)).2 hDiff
  · have hIndInt : Integrable
        (fun ω ↦ A_in.indicator (fun _ ↦ aInSup) ω + A_out.indicator (fun _ ↦ aOutSup) ω) P :=
      ((integrableOn_const (C := aInSup)).integrable_indicator hInMeas).add
        ((integrableOn_const (C := aOutSup)).integrable_indicator hOutMeas)
    have hMono := integral_mono_ae hIndInt hSupInt (indicator_sum_le_ae hDisj hUnion hSupAE)
    rw [indicator_sum_integral_eq hDisj hUnion hOutMeas] at hMono
    have hDiff : (aOutSup - aInSup) * P.real A_out ≤ vSup - aInSup := by
      linarith [hMono.trans hSupExp]
    exact (le_div_iff₀' (sub_pos.mpr hSupLt)).2 hDiff

/-- **Two-sided harmonic inner-hit probability bounds**: dual of
`twoSidedHarmonicExitProbBounds` for `P.real A_in` when barriers are larger on `A_in` than on
`A_out`. -/
theorem twoSidedHarmonicExitProbBounds_in {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_in A_out : Set Ω}
    (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    (hOutMeas : MeasurableSet A_out)
    {W_sup W_sub : Ω → ℝ} (hSupInt : Integrable W_sup P) (hSubInt : Integrable W_sub P)
    {vSup vSub aInSup aOutSup aInSub aOutSub : ℝ}
    (hSupExp : ∫ ω, W_sup ω ∂P ≤ vSup)
    (hSupAE : ∀ᵐ ω ∂P, (ω ∈ A_in → aInSup ≤ W_sup ω) ∧ (ω ∈ A_out → aOutSup ≤ W_sup ω))
    (hSupLt : aOutSup < aInSup)
    (hSubExp : vSub ≤ ∫ ω, W_sub ω ∂P)
    (hSubAE : ∀ᵐ ω ∂P, (ω ∈ A_in → W_sub ω ≤ aInSub) ∧ (ω ∈ A_out → W_sub ω ≤ aOutSub))
    (hSubLt : aOutSub < aInSub) :
    (vSub - aOutSub) / (aInSub - aOutSub) ≤ P.real A_in ∧
      P.real A_in ≤ (vSup - aOutSup) / (aInSup - aOutSup) := by
  have hInEq : A_in = A_outᶜ := by
    ext ω
    exact ⟨fun h h' ↦ hDisj.le_bot ⟨h, h'⟩,
      fun h ↦ (hUnion.symm ▸ Set.mem_univ ω).resolve_right h⟩
  have hInMeas : MeasurableSet A_in := hInEq ▸ hOutMeas.compl
  have hSupAE' : ∀ᵐ ω ∂P, (ω ∈ A_out → aOutSup ≤ W_sup ω) ∧ (ω ∈ A_in → aInSup ≤ W_sup ω) :=
    hSupAE.mono fun _ h ↦ ⟨h.2, h.1⟩
  have hSubAE' : ∀ᵐ ω ∂P, (ω ∈ A_out → W_sub ω ≤ aOutSub) ∧ (ω ∈ A_in → W_sub ω ≤ aInSub) :=
    hSubAE.mono fun _ h ↦ ⟨h.2, h.1⟩
  exact twoSidedHarmonicExitProbBounds hDisj.symm (Set.union_comm A_in A_out ▸ hUnion) hInMeas
    hSupInt hSubInt hSupExp hSupAE' hSupLt hSubExp hSubAE' hSubLt

/-- **Perturbed two-sided harmonic exit probability bounds**: if upper and lower barriers
normalized by `K > 0` satisfy `0 ≤ W_sup` on `A_in`, `K ≤ W_sup` on `A_out` with
`∫ ω, W_sup ω ∂P ≤ (1 + η) * V`, and `W_sub ≤ b` on `A_in`, `W_sub ≤ K` on `A_out` (`0 ≤ b < K`)
with `(1 - η) * V + b ≤ ∫ ω, W_sub ω ∂P` for `0 ≤ V`, then
`(1 - η) * (V / K) ≤ P.real A_out ∧ P.real A_out ≤ (1 + η) * (V / K)`. -/
theorem twoSidedHarmonicExitProbBounds_perturbed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_in A_out : Set Ω}
    (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    (hOutMeas : MeasurableSet A_out)
    {W_sup W_sub : Ω → ℝ} (hSupInt : Integrable W_sup P) (hSubInt : Integrable W_sub P)
    {V K b η : ℝ} (hV : 0 ≤ V) (hK : 0 < K) (hb_nonneg : 0 ≤ b) (hb_lt : b < K)
    (hSupExp : ∫ ω, W_sup ω ∂P ≤ (1 + η) * V)
    (hSupAE : ∀ᵐ ω ∂P, (ω ∈ A_in → 0 ≤ W_sup ω) ∧ (ω ∈ A_out → K ≤ W_sup ω))
    (hSubExp : (1 - η) * V + b ≤ ∫ ω, W_sub ω ∂P)
    (hSubAE : ∀ᵐ ω ∂P, (ω ∈ A_in → W_sub ω ≤ b) ∧ (ω ∈ A_out → W_sub ω ≤ K)) :
    (1 - η) * (V / K) ≤ P.real A_out ∧ P.real A_out ≤ (1 + η) * (V / K) := by
  have h2 := twoSidedHarmonicExitProbBounds hDisj hUnion hOutMeas hSupInt hSubInt
    hSupExp hSupAE hK hSubExp hSubAE hb_lt
  constructor
  · by_cases hη_le : 1 - η ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hη_le (div_nonneg hV hK.le)).trans measureReal_nonneg
    · push Not at hη_le
      have hv_pos : 0 ≤ (1 - η) * V := mul_nonneg hη_le.le hV
      have hden_le : K - b ≤ K := sub_le_self K hb_nonneg
      calc (1 - η) * (V / K) = ((1 - η) * V) / K := by ring
        _ ≤ ((1 - η) * V) / (K - b) := div_le_div_of_nonneg_left hv_pos (sub_pos.mpr hb_lt) hden_le
        _ = (((1 - η) * V + b) - b) / (K - b) := by ring_nf
        _ ≤ P.real A_out := h2.1
  · calc P.real A_out ≤ ((1 + η) * V - 0) / (K - 0) := h2.2
      _ = (1 + η) * (V / K) := by rw [sub_zero, sub_zero]; ring

/-- **Perturbed two-sided harmonic inner-hit probability bounds**: dual of
`twoSidedHarmonicExitProbBounds_perturbed` for `P.real A_in` when barriers are larger on
`A_in` than on `A_out`. -/
theorem twoSidedHarmonicExitProbBounds_in_perturbed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_in A_out : Set Ω}
    (hDisj : Disjoint A_in A_out) (hUnion : A_in ∪ A_out = Set.univ)
    (hOutMeas : MeasurableSet A_out)
    {W_sup W_sub : Ω → ℝ} (hSupInt : Integrable W_sup P) (hSubInt : Integrable W_sub P)
    {V K b η : ℝ} (hV : 0 ≤ V) (hK : 0 < K) (hb_nonneg : 0 ≤ b) (hb_lt : b < K)
    (hSupExp : ∫ ω, W_sup ω ∂P ≤ (1 + η) * V)
    (hSupAE : ∀ᵐ ω ∂P, (ω ∈ A_in → K ≤ W_sup ω) ∧ (ω ∈ A_out → 0 ≤ W_sup ω))
    (hSubExp : (1 - η) * V + b ≤ ∫ ω, W_sub ω ∂P)
    (hSubAE : ∀ᵐ ω ∂P, (ω ∈ A_in → W_sub ω ≤ K) ∧ (ω ∈ A_out → W_sub ω ≤ b)) :
    (1 - η) * (V / K) ≤ P.real A_in ∧ P.real A_in ≤ (1 + η) * (V / K) := by
  have hInEq : A_in = A_outᶜ := by
    ext ω
    exact ⟨fun h h' ↦ hDisj.le_bot ⟨h, h'⟩,
      fun h ↦ (hUnion.symm ▸ Set.mem_univ ω).resolve_right h⟩
  have hInMeas : MeasurableSet A_in := hInEq ▸ hOutMeas.compl
  have hSupAE' : ∀ᵐ ω ∂P, (ω ∈ A_out → 0 ≤ W_sup ω) ∧ (ω ∈ A_in → K ≤ W_sup ω) :=
    hSupAE.mono fun _ h ↦ ⟨h.2, h.1⟩
  have hSubAE' : ∀ᵐ ω ∂P, (ω ∈ A_out → W_sub ω ≤ b) ∧ (ω ∈ A_in → W_sub ω ≤ K) :=
    hSubAE.mono fun _ h ↦ ⟨h.2, h.1⟩
  exact twoSidedHarmonicExitProbBounds_perturbed hDisj.symm (Set.union_comm A_in A_out ▸ hUnion)
    hInMeas hSupInt hSubInt hV hK hb_nonneg hb_lt hSupExp hSupAE' hSubExp hSubAE'

end SupermartingaleRuinBounds

section DoeblinContractionAndExitMeasure

/-- **Doeblin minorization oscillation contraction**: if two probability measures `P₁, P₂`
share a minorization `c • ν ≤ P₁, P₂` with `c ∈ [0, 1]` and probability measure `ν`, then for
every bounded measurable `g` with `m ≤ g ≤ M`, `|∫ g ∂P₁ - ∫ g ∂P₂| ≤ (1 - c) * (M - m)`. -/
theorem abs_integral_sub_le_one_sub_mul_osc {E : Type*} [MeasurableSpace E]
    {P₁ P₂ ν : Measure E} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure ν] {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hP₁ : ∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ P₁ A)
    (hP₂ : ∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ P₂ A)
    {g : E → ℝ} (hg : Measurable g) {m M : ℝ}
    (hg_bounds : ∀ x, m ≤ g x ∧ g x ≤ M) :
    |∫ x, g x ∂P₁ - ∫ x, g x ∂P₂| ≤ (1 - c) * (M - m) := by
  let ν₀ : Measure E := ENNReal.ofReal c • ν
  have hν₀_le₁ : ν₀ ≤ P₁ := Measure.le_iff.mpr fun A hA ↦ hP₁ A hA
  have hν₀_le₂ : ν₀ ≤ P₂ := Measure.le_iff.mpr fun A hA ↦ hP₂ A hA
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨by simp [ν₀]⟩
  let R₁ : Measure E := P₁ - ν₀
  let R₂ : Measure E := P₂ - ν₀
  have hR₁_fin : IsFiniteMeasure R₁ := isFiniteMeasure_of_le P₁ Measure.sub_le
  have hR₂_fin : IsFiniteMeasure R₂ := isFiniteMeasure_of_le P₂ Measure.sub_le
  have hR₁_add : R₁ + ν₀ = P₁ := Measure.sub_add_cancel_of_le hν₀_le₁
  have hR₂_add : R₂ + ν₀ = P₂ := Measure.sub_add_cancel_of_le hν₀_le₂
  have hν₀_real : ν₀.real Set.univ = c := by
    simp [ν₀, measureReal_def, ENNReal.toReal_ofReal hc.1]
  have hR₁_real : R₁.real Set.univ = 1 - c := by
    have hadd : (R₁ + ν₀) Set.univ = P₁ Set.univ := by rw [hR₁_add]
    have h1 : R₁.real Set.univ + ν₀.real Set.univ = P₁.real Set.univ := by
      simp only [measureReal_def, add_apply] at hadd ⊢
      rw [← ENNReal.toReal_add (measure_ne_top R₁ _) (measure_ne_top ν₀ _), hadd]
    have hP₁_one : P₁.real Set.univ = 1 := by simp [measureReal_def]
    linarith [hν₀_real, hP₁_one]
  have hR₂_real : R₂.real Set.univ = 1 - c := by
    have hadd : (R₂ + ν₀) Set.univ = P₂ Set.univ := by rw [hR₂_add]
    have h1 : R₂.real Set.univ + ν₀.real Set.univ = P₂.real Set.univ := by
      simp only [measureReal_def, add_apply] at hadd ⊢
      rw [← ENNReal.toReal_add (measure_ne_top R₂ _) (measure_ne_top ν₀ _), hadd]
    have hP₂_one : P₂.real Set.univ = 1 := by simp [measureReal_def]
    linarith [hν₀_real, hP₂_one]
  have hg_int : ∀ (μ : Measure E) [IsFiniteMeasure μ], Integrable g μ := fun μ _ ↦
    Integrable.of_mem_Icc m M hg.aemeasurable (.of_forall hg_bounds)
  have hP₁_eq : ∫ x, g x ∂P₁ = ∫ x, g x ∂R₁ + ∫ x, g x ∂ν₀ := by
    rw [← hR₁_add]
    exact integral_add_measure (hg_int R₁) (hg_int ν₀)
  have hP₂_eq : ∫ x, g x ∂P₂ = ∫ x, g x ∂R₂ + ∫ x, g x ∂ν₀ := by
    rw [← hR₂_add]
    exact integral_add_measure (hg_int R₂) (hg_int ν₀)
  have hsub_eq : ∫ x, g x ∂P₁ - ∫ x, g x ∂P₂ = ∫ x, g x ∂R₁ - ∫ x, g x ∂R₂ := by
    linarith [hP₁_eq, hP₂_eq]
  have hR₁_lo : m * (1 - c) ≤ ∫ x, g x ∂R₁ := by
    calc m * (1 - c) = ∫ _ : E, m ∂R₁ := by rw [integral_const, smul_eq_mul, hR₁_real, mul_comm]
      _ ≤ ∫ x, g x ∂R₁ := integral_mono (integrable_const m) (hg_int R₁) fun x ↦ (hg_bounds x).1
  have hR₁_hi : ∫ x, g x ∂R₁ ≤ M * (1 - c) := by
    calc ∫ x, g x ∂R₁ ≤ ∫ _ : E, M ∂R₁ :=
          integral_mono (hg_int R₁) (integrable_const M) fun x ↦ (hg_bounds x).2
      _ = M * (1 - c) := by rw [integral_const, smul_eq_mul, hR₁_real, mul_comm]
  have hR₂_lo : m * (1 - c) ≤ ∫ x, g x ∂R₂ := by
    calc m * (1 - c) = ∫ _ : E, m ∂R₂ := by rw [integral_const, smul_eq_mul, hR₂_real, mul_comm]
      _ ≤ ∫ x, g x ∂R₂ := integral_mono (integrable_const m) (hg_int R₂) fun x ↦ (hg_bounds x).1
  have hR₂_hi : ∫ x, g x ∂R₂ ≤ M * (1 - c) := by
    calc ∫ x, g x ∂R₂ ≤ ∫ _ : E, M ∂R₂ :=
          integral_mono (hg_int R₂) (integrable_const M) fun x ↦ (hg_bounds x).2
      _ = M * (1 - c) := by rw [integral_const, smul_eq_mul, hR₂_real, mul_comm]
  rw [hsub_eq, abs_le]
  constructor <;> linarith

private lemma exists_nat_three_mul_pow_lt {c : ℝ} (O₀ : ℝ) {ε : ℝ}
    (hc : 0 < c ∧ c ≤ 1) (hε : 0 < ε) :
    ∃ n : ℕ, 3 * (1 - c) ^ n * max O₀ 0 < ε := by
  have hlt : 1 - c < 1 := by linarith [hc.1]
  have hnn : 0 ≤ 1 - c := by linarith [hc.2]
  have hlim : Tendsto (fun n : ℕ ↦ 3 * (1 - c) ^ n * max O₀ 0) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
    simpa using ((tendsto_const_nhds (x := (3 : ℝ))).mul hp).mul tendsto_const_nhds
  exact (hlim.eventually (gt_mem_nhds hε)).exists

/-- **Uniform Cauchy property along a diverging sequence under geometric tail decay**:
if `|u (y, z₁) - u (y, z₂)| ≤ osc z₁` (`z₁ ≤ z₂`) and `osc (z_seq n) ≤ (1 - c) ^ n * O₀`
with `0 < c ≤ 1` and `z_seq n → ∞`, then `{u (y, z_seq n)}` is uniformly Cauchy in `y : S`. -/
theorem uniformCauchy_of_geometric_oscillation {S : Type*} {u : S × ℝ → ℝ}
    {osc : ℝ → ℝ} {z_seq : ℕ → ℝ} {c O₀ : ℝ}
    (h_tail : ∀ y z₁ z₂, z₁ ≤ z₂ → |u (y, z₁) - u (y, z₂)| ≤ osc z₁)
    (h_geom : ∀ n : ℕ, osc (z_seq n) ≤ (1 - c) ^ n * O₀)
    (hc : 0 < c ∧ c ≤ 1) (hz_lim : Tendsto z_seq atTop atTop) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y : S,
      |u (y, z_seq m) - u (y, z_seq n)| < ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_three_mul_pow_lt O₀ hc hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_lim.eventually (eventually_ge_atTop (z_seq k)))
  refine ⟨N, fun m hm n hn y ↦ ?_⟩
  have h1 := h_tail y (z_seq k) (z_seq m) (hN m hm)
  have h2 := h_tail y (z_seq k) (z_seq n) (hN n hn)
  have hosc : osc (z_seq k) ≤ (1 - c) ^ k * max O₀ 0 := by
    refine (h_geom k).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg (by linarith [hc.2]) _)
  have hpow_nn : 0 ≤ (1 - c) ^ k * max O₀ 0 :=
    mul_nonneg (pow_nonneg (by linarith [hc.2]) _) (le_max_right _ _)
  calc |u (y, z_seq m) - u (y, z_seq n)|
      ≤ |u (y, z_seq m) - u (y, z_seq k)| + |u (y, z_seq k) - u (y, z_seq n)| :=
        abs_sub_le _ _ _
    _ = |u (y, z_seq k) - u (y, z_seq m)| + |u (y, z_seq k) - u (y, z_seq n)| := by
        rw [abs_sub_comm]
    _ ≤ osc (z_seq k) + osc (z_seq k) := add_le_add h1 h2
    _ ≤ 2 * ((1 - c) ^ k * max O₀ 0) := by linarith
    _ ≤ 3 * (1 - c) ^ k * max O₀ 0 := by linarith
    _ < ε := hk

/-- **Uniform half-cylinder limit**: under geometric decay of both slice oscillation and tail
increments along a sequence `z_seq n → ∞`, `u (y, z)` converges uniformly in `y : S` both as
`z → ∞` and along `z_seq` to a single constant `L : ℝ`. -/
theorem tendsto_of_geometric_oscillation {S : Type*} {u : S × ℝ → ℝ}
    {osc : ℝ → ℝ} {z_seq : ℕ → ℝ} {c O₀ : ℝ}
    (h_slice : ∀ y₁ y₂ z, |u (y₁, z) - u (y₂, z)| ≤ osc z)
    (h_tail : ∀ y z₁ z₂, z₁ ≤ z₂ → |u (y, z₁) - u (y, z₂)| ≤ osc z₁)
    (h_geom : ∀ n : ℕ, osc (z_seq n) ≤ (1 - c) ^ n * O₀)
    (hc : 0 < c ∧ c ≤ 1) (hz_lim : Tendsto z_seq atTop atTop) :
    ∃ L : ℝ, TendstoUniformly (fun z y ↦ u (y, z)) (fun _ ↦ L) atTop ∧
      TendstoUniformly (fun n y ↦ u (y, z_seq n)) (fun _ ↦ L) atTop := by
  by_cases hS : Nonempty S
  · obtain ⟨y₀⟩ := hS
    have hCauchy : Cauchy (Filter.map (fun z ↦ u (y₀, z)) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_three_mul_pow_lt O₀ hc hε
      refine ⟨(fun z ↦ u (y₀, z)) '' Set.Ici (z_seq k),
        Filter.mem_map.2 (Filter.mem_of_superset (eventually_ge_atTop (z_seq k)) fun z hz ↦
          ⟨z, hz, rfl⟩), ?_⟩
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      have h1 := h_tail y₀ (z_seq k) z₁ hz₁
      have h2 := h_tail y₀ (z_seq k) z₂ hz₂
      have hosc : osc (z_seq k) ≤ (1 - c) ^ k * max O₀ 0 :=
        (h_geom k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (pow_nonneg (by linarith [hc.2]) _))
      have hpow_nn : 0 ≤ (1 - c) ^ k * max O₀ 0 :=
        mul_nonneg (pow_nonneg (by linarith [hc.2]) _) (le_max_right _ _)
      rw [Real.dist_eq]
      calc |u (y₀, z₁) - u (y₀, z₂)|
          ≤ |u (y₀, z₁) - u (y₀, z_seq k)| + |u (y₀, z_seq k) - u (y₀, z₂)| :=
            abs_sub_le _ _ _
        _ = |u (y₀, z_seq k) - u (y₀, z₁)| + |u (y₀, z_seq k) - u (y₀, z₂)| := by
            rw [abs_sub_comm]
        _ ≤ osc (z_seq k) + osc (z_seq k) := add_le_add h1 h2
        _ ≤ 2 * ((1 - c) ^ k * max O₀ 0) := by linarith
        _ ≤ 3 * (1 - c) ^ k * max O₀ 0 := by linarith
        _ < ε := hk
    obtain ⟨L, hL⟩ := CompleteSpace.complete hCauchy
    have hunif : TendstoUniformly (fun z y ↦ u (y, z)) (fun _ ↦ L) atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_three_mul_pow_lt O₀ hc hε
      have hosc : osc (z_seq k) ≤ (1 - c) ^ k * max O₀ 0 :=
        (h_geom k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (pow_nonneg (by linarith [hc.2]) _))
      refine (eventually_ge_atTop (z_seq k)).mono fun z hz y ↦ ?_
      have h_diff_le : ∀ z' ≥ z_seq k, |u (y, z) - u (y₀, z')| ≤ 3 * osc (z_seq k) := by
        intro z' hz'
        have ha := h_tail y (z_seq k) z hz
        have hb := h_slice y y₀ (z_seq k)
        have hc' := h_tail y₀ (z_seq k) z' hz'
        calc |u (y, z) - u (y₀, z')|
            ≤ |u (y, z) - u (y, z_seq k)| + |u (y, z_seq k) - u (y₀, z')| := abs_sub_le _ _ _
          _ = |u (y, z_seq k) - u (y, z)| + |u (y, z_seq k) - u (y₀, z')| := by
              rw [abs_sub_comm (u (y, z)) (u (y, z_seq k))]
          _ ≤ |u (y, z_seq k) - u (y, z)| +
                (|u (y, z_seq k) - u (y₀, z_seq k)| + |u (y₀, z_seq k) - u (y₀, z')|) :=
              add_le_add (le_refl _) (abs_sub_le _ _ _)
          _ ≤ osc (z_seq k) + (osc (z_seq k) + osc (z_seq k)) :=
              add_le_add ha (add_le_add hb hc')
          _ = 3 * osc (z_seq k) := by ring
      have h_ev : ∀ᶠ z' in atTop, |u (y, z) - u (y₀, z')| ≤ 3 * osc (z_seq k) :=
        (eventually_ge_atTop (z_seq k)).mono h_diff_le
      have h_tend : Tendsto (fun z' ↦ |u (y, z) - u (y₀, z')|) atTop (𝓝 |u (y, z) - L|) :=
        (tendsto_const_nhds.sub hL).abs
      have h_lim_le : |u (y, z) - L| ≤ 3 * osc (z_seq k) :=
        le_of_tendsto h_tend h_ev
      rw [Real.dist_eq, abs_sub_comm]
      calc |u (y, z) - L|
          ≤ 3 * osc (z_seq k) := h_lim_le
        _ ≤ 3 * ((1 - c) ^ k * max O₀ 0) := mul_le_mul_of_nonneg_left hosc (by norm_num)
        _ < ε := by linarith
    exact ⟨L, hunif, fun _ hV ↦ hz_lim.eventually (hunif _ hV)⟩
  · rw [not_nonempty_iff] at hS
    have hunif : TendstoUniformly (fun z y ↦ u (y, z)) (fun _ ↦ (0 : ℝ)) atTop :=
      Metric.tendstoUniformly_iff.2 fun _ _ ↦ Eventually.of_forall fun _ y ↦ hS.elim y
    exact ⟨0, hunif, fun _ hV ↦ hz_lim.eventually (hunif _ hV)⟩

/-- **Riesz exit measure on a compact metric space**: every normalized positive linear functional
`Λ : C(S, ℝ) →ₗ[ℝ] ℝ` (`(∀ y, 0 ≤ f y) → 0 ≤ Λ f`, `Λ 1 = 1`) on a compact metric space `S` is
represented by a unique Borel probability measure `ν`. -/
theorem existsUnique_probMeasure_of_positive_functional {S : Type*}
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (Λ : C(S, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f : C(S, ℝ), (∀ y, 0 ≤ f y) → 0 ≤ Λ f) (hone : Λ 1 = 1) :
    ∃! ν : Measure S, IsProbabilityMeasure ν ∧ ∀ f : C(S, ℝ), Λ f = ∫ y, f y ∂ν := by
  let Λc : CompactlySupportedContinuousMap S ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ Λ.map_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun r g ↦ Λ.map_smul r g.toContinuousMap
      monotone' := fun g₁ g₂ h ↦ by
        have h0 := hpos (g₂.toContinuousMap - g₁.toContinuousMap) fun y ↦ sub_nonneg.mpr (h y)
        change 0 ≤ Λ (g₂.toContinuousMap - g₁.toContinuousMap) at h0
        rw [Λ.map_sub] at h0
        exact sub_nonneg.mp h0 }
  let ν : Measure S := RealRMK.rieszMeasure Λc
  have hint : ∀ f : C(S, ℝ), Λ f = ∫ y, f y ∂ν := fun f ↦ by
    let fc : CompactlySupportedContinuousMap S ℝ :=
      ⟨f, HasCompactSupport.of_compactSpace f⟩
    exact (RealRMK.integral_rieszMeasure Λc fc).symm
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hν_one : ν Set.univ = 1 := by
    have hint1 : ∫ _ : S, (1 : ℝ) ∂ν = 1 := by
      simpa [hone] using (hint 1).symm
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at hint1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), hint1, ENNReal.ofReal_one]
  refine ⟨ν, ⟨⟨hν_one⟩, hint⟩, ?_⟩
  rintro μ ⟨hμ_prob, hμ_int⟩
  have : IsProbabilityMeasure ν := ⟨hν_one⟩
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  change ∫ y, g.toContinuousMap y ∂μ = ∫ y, g.toContinuousMap y ∂ν
  rw [← hμ_int g.toContinuousMap, hint g.toContinuousMap]

end DoeblinContractionAndExitMeasure

section Witnesses

/-- Concrete witness for `secondDeriv_comp_log` using `f r = r ^ 2` at `z = 1`. -/
example :
    (1 : ℝ) ^ 2 * deriv (deriv (fun x ↦ (Real.log x) ^ 2)) 1 +
      (1 : ℝ) * deriv (fun x ↦ (Real.log x) ^ 2) 1 =
      deriv (deriv (fun r : ℝ ↦ r ^ 2)) (Real.log 1) ∧
      deriv (deriv (fun r : ℝ ↦ r ^ 2)) (Real.log 1) = 2 := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2
  have hdf : deriv f = fun r ↦ 2 * r := by
    ext r
    simp [f]
  have hf2 : DifferentiableAt ℝ (deriv f) (Real.log 1) := by
    rw [hdf]
    fun_prop
  have hlog := secondDeriv_comp_log (f := f) (z := 1) one_pos hf2
  have hval : deriv (deriv f) (Real.log 1) = 2 := by
    rw [hdf]
    simp
  exact ⟨hlog, hval⟩

/-- Concrete sharp witness for `abs_integral_sub_le_one_sub_mul_osc` on `Bool` at `c = 1 / 2`. -/
example :
    let P₁ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let P₂ : Measure Bool := Measure.dirac false
    let ν : Measure Bool := Measure.dirac false
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure ν ∧
      (∀ A, MeasurableSet A → ENNReal.ofReal (1 / 2 : ℝ) * ν A ≤ P₁ A) ∧
      (∀ A, MeasurableSet A → ENNReal.ofReal (1 / 2 : ℝ) * ν A ≤ P₂ A) ∧
      |∫ x, g x ∂P₁ - ∫ x, g x ∂P₂| = (1 - (1 / 2 : ℝ)) * (1 - 0) := by
  dsimp only
  have hc_eq : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hP₁_prob : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  refine ⟨hP₁_prob, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro A _
    rw [hc_eq]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact le_self_add
  · intro A _
    rw [hc_eq]
    exact mul_le_of_le_one_left bot_le (by norm_num)
  · have hP₁_int : ∫ x, (if x then (1 : ℝ) else 0) ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac false +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac true) = 1 / 2 := by
      have hf1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have hf2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have h1 : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
        Integrable.of_mem_Icc 0 1 (Measurable.of_discrete.aemeasurable)
          (.of_forall fun b ↦ by cases b <;> norm_num)
      have h2 : Integrable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
        Integrable.of_mem_Icc 0 1 (Measurable.of_discrete.aemeasurable)
          (.of_forall fun b ↦ by cases b <;> norm_num)
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable),
        integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable)]
      simp [ENNReal.toReal_inv]
    have hP₂_int : ∫ x, (if x then (1 : ℝ) else 0) ∂(Measure.dirac false) = 0 := by
      rw [integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable)]
      simp
    rw [hP₁_int, hP₂_int]
    norm_num

/-- Negative / sharpness witness at `c = 0`: `Dirac 0` vs `Dirac 1` on `Fin 2` admits no
positive Doeblin minorization `c > 0` and violates every strict contraction `(1 - c) * (1 - 0)`. -/
example :
    let P₁ : Measure (Fin 2) := Measure.dirac 0
    let P₂ : Measure (Fin 2) := Measure.dirac 1
    let g : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    |∫ x, g x ∂P₁ - ∫ x, g x ∂P₂| = 1 ∧
      (∀ c : ℝ, 0 < c → ¬ (|∫ x, g x ∂P₁ - ∫ x, g x ∂P₂| ≤ (1 - c) * (1 - 0))) ∧
      ¬ ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν) (c : ℝ), 0 < c ∧
        (∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ P₁ A) ∧
        (∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ P₂ A) := by
  dsimp only
  have hval : |∫ x, ((x : Fin 2) : ℝ) ∂(Measure.dirac (0 : Fin 2)) -
      ∫ x, ((x : Fin 2) : ℝ) ∂(Measure.dirac (1 : Fin 2))| = 1 := by
    rw [integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable),
      integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable)]
    norm_num
  refine ⟨hval, ?_, ?_⟩
  · intro c hc hle
    rw [hval] at hle
    linarith
  · rintro ⟨ν, hν, c, hc, h1, h2⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hν0 : ENNReal.ofReal c * ν {0} ≤ 0 := by
      simpa [Measure.dirac_apply' _ (measurableSet_singleton (0 : Fin 2)), h01] using
        h2 {0} (measurableSet_singleton 0)
    have hν1 : ENNReal.ofReal c * ν {1} ≤ 0 := by
      simpa [Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 2)), h01.symm] using
        h1 {1} (measurableSet_singleton 1)
    have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have h0_zero : ν {0} = 0 := by
      rcases mul_eq_zero.mp (le_antisymm hν0 bot_le) with h | h
      · exact absurd h hc_ne
      · exact h
    have h1_zero : ν {1} = 0 := by
      rcases mul_eq_zero.mp (le_antisymm hν1 bot_le) with h | h
      · exact absurd h hc_ne
      · exact h
    have huniv : (Set.univ : Set (Fin 2)) = {0} ∪ {1} := by
      ext i
      fin_cases i <;> simp
    have hle_zero : ν Set.univ ≤ 0 := by
      rw [huniv]
      exact (measure_union_le {0} {1}).trans (by simp [h0_zero, h1_zero])
    have hone : (1 : ℝ≥0∞) ≤ 0 := by
      simp [measure_univ] at hle_zero
    exact absurd hone (by norm_num)

end Witnesses

end PaperLib.ProbabilityTheory
