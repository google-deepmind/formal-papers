module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Privacy Amplification by Subsampling and Optimal Advanced Composition

This module develops two foundational composition and amplification theorems of measure-theoretic
$(\varepsilon, \delta)$-differential privacy on arbitrary measurable spaces, proved from first
principles under standard Lean axioms:

1. **Privacy amplification by Poisson subsampling** (Balle, Barthe, and Gaboardi, *Privacy
   Amplification by Subsampling: Tight Analyses via Couplings and Divergences*, NeurIPS 2018):
   if finite measures satisfy $P_1 \approx_{\varepsilon, \delta} P_0$ ($\varepsilon, \delta \ge 0$),
   then for every subsampling rate $\gamma \in [0, 1]$, $(1 - \gamma) P_0 + \gamma P_1$ and $P_0$
   are $(\ln(1 + \gamma(e^\varepsilon - 1)),\, \gamma \delta)$-indistinguishable, lifting through
   Giry probability-kernel mixtures (`Measure.bind`) with exactness at $\delta = 0$.
2. **Optimal $N$-fold composition of $(\varepsilon, \delta)$-differential privacy** (Kairouz, Oh,
   and Viswanath, *The Composition Theorem for Differential Privacy*, IEEE Trans. Inform. Theory
   63(6):4037--4049, 2017; Dwork, Rothblum, and Vadhan, *Boosting and Differential Privacy*, FOCS
   2010): any probability measures $P \approx_{\varepsilon, \delta} Q$ ($\varepsilon \ge 0$,
   $\delta < 1$) admit probability measures $P_0 \approx_{\varepsilon, 0} Q_0$ and mass-$\delta$
   remainders $R_P, R_Q$ with $P = (1 - \delta) P_0 + R_P$ and $Q = (1 - \delta) Q_0 + R_Q$;
   combining convexity of $u \mapsto u^{\lambda + 1}$ with Hoeffding's cumulant bound, Chernoff
   tails, and the layer-cake hockey-stick integral yields three-branch optimal composition on
   heterogeneous finite product spaces.
3. **Boolean randomized response and sharpness witnesses**: exact $(\varepsilon, 0)$-privacy of
   Warner's Boolean randomized response, strict sublinear improvement
   $\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta}) < N \varepsilon$ above the quadratic
   threshold (and concretely at $N = 100$), and exactness of subsampled amplification.

## Main declarations

- `InformationTheory.subsampledApproxDPEps`,
  `InformationTheory.approxIndistinguishableReal_subsampled`,
  `InformationTheory.IsApproxIndistinguishable.subsampled_mixture`,
  `InformationTheory.IsApproxIndistinguishable.subsampled_mixture_symm`,
  `InformationTheory.IsApproxIndistinguishable.bind_subsampled_mixture`.
- `InformationTheory.kovCompositionEps`, `InformationTheory.kovCompositionDelta`,
  `InformationTheory.kovCompositionDelta_mem_Ico`, `InformationTheory.kovCompositionDelta_le_add`,
  `InformationTheory.kovCompositionEps_lt_linear`.
- `InformationTheory.IsApproxIndistinguishable.exists_pure_decomposition`,
  `InformationTheory.IsApproxIndistinguishable.mgf_llr_le`,
  `InformationTheory.IsApproxIndistinguishable.fintype_pi_kov`,
  `InformationTheory.IsApproxIndistinguishable.pi_kov`,
  `InformationTheory.IsDifferentiallyPrivate.fintype_pi_kov`,
  `InformationTheory.IsDifferentiallyPrivate.pi_kov`.
- `InformationTheory.randomizedResponseBool`,
  `InformationTheory.isApproxIndistinguishable_randomizedResponseBool`,
  `InformationTheory.not_isApproxIndistinguishable_subsampled_lt`,
  `InformationTheory.kovCompositionEps_hundred_lt`,
  `InformationTheory.not_isApproxIndistinguishable_pi_randomizedResponseBool_zero_zero`.

## References

* Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, et al.,
  *Comparing privacy notions for protection against reconstruction attacks in machine learning*,
  arXiv:2502.04045 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InformationTheory

private lemma measureReal_add_ofReal_smul {Y : Type*} [MeasurableSpace Y]
    (P₀ P₁ : Measure Y) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : Set Y) :
    (ENNReal.ofReal a • P₀ + ENNReal.ofReal b • P₁).real E = a * P₀.real E + b * P₁.real E := by
  have h₀ : ENNReal.ofReal a * P₀ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ E)
  have h₁ : ENNReal.ofReal b * P₁ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ E)
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add h₀ h₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← measureReal_def, ← measureReal_def]

/-! ### Poisson subsampling privacy amplification in $(\varepsilon, \delta)$-DP -/

section SubsamplingAmplification

/-- Amplified privacy parameter $\varepsilon'(\gamma, \varepsilon) = \ln(1 + \gamma(e^\varepsilon -
1))$ under Poisson subsampling at rate $\gamma$. -/
noncomputable def subsampledApproxDPEps (γ ε : ℝ) : ℝ := Real.log (1 + γ * (Real.exp ε - 1))

/-- Unfolding formula for `InformationTheory.subsampledApproxDPEps`. -/
lemma subsampledApproxDPEps_def :
    subsampledApproxDPEps = fun γ ε ↦ Real.log (1 + γ * (Real.exp ε - 1)) := by rfl

@[simp, grind =]
lemma subsampledApproxDPEps_apply (γ ε : ℝ) :
    subsampledApproxDPEps γ ε = Real.log (1 + γ * (Real.exp ε - 1)) := by rfl

/-- For $\gamma \ge 0$ and $\varepsilon \ge 0$, $\ln(1 + \gamma(e^\varepsilon - 1)) \ge 0$. -/
lemma subsampledApproxDPEps_nonneg {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    0 ≤ subsampledApproxDPEps γ ε := by
  rw [subsampledApproxDPEps_apply]; exact Real.log_nonneg (by nlinarith [Real.one_le_exp hε])

/-- For $\gamma \in [0, 1]$ and $\varepsilon \ge 0$, $\ln(1 + \gamma(e^\varepsilon - 1)) \le
\varepsilon$. -/
lemma subsampledApproxDPEps_le {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε) :
    subsampledApproxDPEps γ ε ≤ ε := by
  rw [subsampledApproxDPEps_apply]; have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  exact (Real.log_le_log (by nlinarith) (by nlinarith)).trans_eq (Real.log_exp ε)

/-- For $\gamma \in [0, 1)$ and $\varepsilon > 0$, $\ln(1 + \gamma(e^\varepsilon - 1)) <
\varepsilon$. -/
lemma subsampledApproxDPEps_lt {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε : 0 < ε) :
    subsampledApproxDPEps γ ε < ε := by
  rw [subsampledApproxDPEps_apply]; have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  exact (Real.log_lt_log (by nlinarith) (by nlinarith)).trans_eq (Real.log_exp ε)

/-- Scalar Poisson subsampling amplification: if $p_1 \approx_{\varepsilon, \delta} p_0$ with
$\varepsilon, \delta \ge 0$, $p_0 \ge 0$, and $\gamma \in [0, 1]$, then
$(1 - \gamma) p_0 + \gamma p_1 \approx_{\ln(1 + \gamma(e^\varepsilon - 1)),\, \gamma \delta} p_0$.
-/
theorem approxIndistinguishableReal_subsampled {γ ε δ p₀ p₁ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hp₀ : 0 ≤ p₀)
    (h : ApproxIndistinguishableReal ε δ p₁ p₀) :
    ApproxIndistinguishableReal (subsampledApproxDPEps γ ε) (γ * δ)
      ((1 - γ) * p₀ + γ * p₁) p₀ := by
  rcases hγ with ⟨hγ₀, hγ₁⟩
  rcases (approxIndistinguishableReal_iff _ _ _ _).mp h with ⟨h₁₀, h₀₁⟩
  set E := Real.exp ε; set E_inv := Real.exp (-ε)
  have hE_ge : 1 ≤ E := Real.one_le_exp hε
  have hE_inv_pos : 0 < E_inv := Real.exp_pos (-ε)
  have hEE : E * E_inv = 1 := by
    dsimp [E, E_inv]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE_inv_le : E_inv ≤ 1 := by nlinarith
  set c := 1 + γ * (E - 1)
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  have hexp_sub : Real.exp (subsampledApproxDPEps γ ε) = c := by
    rw [subsampledApproxDPEps_apply]; exact Real.exp_log hc_pos
  rw [approxIndistinguishableReal_iff, hexp_sub]; refine ⟨by dsimp [c]; nlinarith, ?_⟩
  have hp₁_ge : E_inv * (p₀ - δ) ≤ p₁ := by
    have hmul := mul_le_mul_of_nonneg_left h₀₁ hE_inv_pos.le; nlinarith
  have hmix_ge : c * ((1 - γ + γ * E_inv) * p₀ - γ * E_inv * δ) + γ * δ ≤
      c * ((1 - γ) * p₀ + γ * p₁) + γ * δ := by
    have hcγ : 0 ≤ c * γ := mul_nonneg hc_pos.le hγ₀; nlinarith
  have hcoeff_p : 1 ≤ c * (1 - γ + γ * E_inv) := by
    have hE_inv_eq : E_inv = 1 / E := eq_div_of_mul_eq (by linarith) (by linarith)
    have hE_ne : E ≠ 0 := by linarith
    have hid : c * (1 - γ + γ * E_inv) = 1 + γ * (1 - γ) * E_inv * (E - 1) ^ 2 := by
      dsimp [c]; rw [hE_inv_eq]; field_simp [hE_ne]; ring
    rw [hid]
    have hprod : 0 ≤ γ * (1 - γ) * E_inv * (E - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hγ₀ (sub_nonneg.mpr hγ₁)) hE_inv_pos.le) (sq_nonneg _)
    linarith
  have hcoeff_δ : 0 ≤ γ * δ - c * (γ * E_inv * δ) := by
    have hid : γ * δ - c * (γ * E_inv * δ) = γ * δ * (1 - γ) * (1 - E_inv) := calc
      γ * δ - (1 + γ * (E - 1)) * (γ * E_inv * δ)
          = γ * δ * (1 - E_inv) - γ ^ 2 * δ * (E * E_inv - E_inv) := by ring
      _ = γ * δ * (1 - γ) * (1 - E_inv) := by rw [hEE]; ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (mul_nonneg hγ₀ hδ) (sub_nonneg.mpr hγ₁))
      (sub_nonneg.mpr hE_inv_le)
  nlinarith

/-- A convex combination $(1 - \gamma) P_0 + \gamma P_1$ of two probability measures with
$\gamma \in [0, 1]$ is a probability measure. -/
theorem isProbabilityMeasure_subsampled_mixture {Y : Type*} [MeasurableSpace Y]
    {P₀ P₁ : Measure Y} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - γ) • P₀ + ENNReal.ofReal γ • P₁) := by
  exact ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hγ.2) hγ.1, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Measure-theoretic Poisson subsampling amplification: if $P_1 \approx_{\varepsilon, \delta} P_0$
with $\varepsilon, \delta \ge 0$ and $\gamma \in [0, 1]$, then
$(1 - \gamma) P_0 + \gamma P_1 \approx_{\ln(1 + \gamma(e^\varepsilon - 1)),\, \gamma \delta} P_0$.
-/
theorem IsApproxIndistinguishable.subsampled_mixture {Y : Type*} [MeasurableSpace Y]
    {γ ε δ : ℝ} {P₀ P₁ : Measure Y} (h : IsApproxIndistinguishable ε δ P₁ P₀)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxIndistinguishable (subsampledApproxDPEps γ ε) (γ * δ)
      (ENNReal.ofReal (1 - γ) • P₀ + ENNReal.ofReal γ • P₁) P₀ := by
  have _ : IsFiniteMeasure P₁ := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure P₀ := h.isFiniteMeasure_right
  have _ : IsFiniteMeasure (ENNReal.ofReal (1 - γ) • P₀ + ENNReal.ofReal γ • P₁) := ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₀ Set.univ),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₁ Set.univ)⟩⟩
  rw [isApproxIndistinguishable_iff_forall]; intro E hE
  rw [measureReal_add_ofReal_smul P₀ P₁ (sub_nonneg.mpr hγ.2) hγ.1 E]
  exact approxIndistinguishableReal_subsampled hγ hε hδ measureReal_nonneg
    (h.approxIndistinguishableReal hE)

/-- Symmetric form of measure-theoretic Poisson subsampling amplification:
$P_0 \approx_{\ln(1 + \gamma(e^\varepsilon - 1)),\, \gamma \delta} (1 - \gamma) P_0 + \gamma P_1$.
-/
theorem IsApproxIndistinguishable.subsampled_mixture_symm {Y : Type*} [MeasurableSpace Y]
    {γ ε δ : ℝ} {P₀ P₁ : Measure Y} (h : IsApproxIndistinguishable ε δ P₁ P₀)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxIndistinguishable (subsampledApproxDPEps γ ε) (γ * δ)
      P₀ (ENNReal.ofReal (1 - γ) • P₀ + ENNReal.ofReal γ • P₁) :=
  (h.subsampled_mixture hγ hε hδ).symm

/-- Kernel-mixture Poisson subsampling amplification: if conditioned on an auxiliary random draw
$\omega \sim \nu$, a mechanism outputs $P_0(\omega)$ when the target record is excluded and
$P_1(\omega) \approx_{\varepsilon, \delta} P_0(\omega)$ when included (with inclusion probability
$\gamma \in [0, 1]$), then the marginal subsampled law is
$(\ln(1 + \gamma(e^\varepsilon - 1)),\, \gamma \delta)$-indistinguishable from $\nu \gg\!\!= P_0$.
-/
theorem IsApproxIndistinguishable.bind_subsampled_mixture {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P₀ P₁ : Ω → Measure Y} {γ ε δ : ℝ}
    (hP₀m : AEMeasurable P₀ ν) (hP₁m : AEMeasurable P₁ ν)
    (hP₀prob : ∀ᵐ ω ∂ν, IsProbabilityMeasure (P₀ ω))
    (hP₁prob : ∀ᵐ ω ∂ν, IsProbabilityMeasure (P₁ ω))
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hPQ : ∀ᵐ ω ∂ν, IsApproxIndistinguishable ε δ (P₁ ω) (P₀ ω)) :
    IsApproxIndistinguishable (subsampledApproxDPEps γ ε) (γ * δ)
      (ν.bind fun ω ↦ ENNReal.ofReal (1 - γ) • P₀ ω + ENNReal.ofReal γ • P₁ ω)
      (ν.bind P₀) := by
  have hmk_meas : Measurable
      (fun ω ↦ ENNReal.ofReal (1 - γ) • hP₀m.mk P₀ ω + ENNReal.ofReal γ • hP₁m.mk P₁ ω) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hE).comp hP₀m.measurable_mk).const_mul _).add
      (((Measure.measurable_coe hE).comp hP₁m.measurable_mk).const_mul _)
  have hmix_meas :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (1 - γ) • P₀ ω + ENNReal.ofReal γ • P₁ ω) ν := by
    refine hmk_meas.aemeasurable.congr ?_
    filter_upwards [hP₀m.ae_eq_mk, hP₁m.ae_eq_mk] with ω h₀ h₁ using by rw [h₀, h₁]
  refine IsApproxIndistinguishable.bind_of_isProbabilityMeasure hmix_meas hP₀m ?_ hP₀prob ?_
  · filter_upwards [hP₀prob, hP₁prob] with ω h₀ h₁
    exact @isProbabilityMeasure_subsampled_mixture _ _ _ _ h₀ h₁ _ hγ
  · filter_upwards [hPQ] with ω hω using hω.subsampled_mixture hγ hε hδ

end SubsamplingAmplification

/-! ### Kairouz--Oh--Viswanath optimal $N$-fold composition parameters -/

section KOVParameters

/-- Kairouz--Oh--Viswanath three-branch $N$-fold composition privacy parameter
$\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta})$, taking the minimum of the linear
bound $N\varepsilon$, the improved hockey-stick sub-Gaussian bound, and the Dwork--Rothblum--Vadhan
Chernoff sub-Gaussian bound. -/
noncomputable def kovCompositionEps (N : ℕ) (ε δTilde : ℝ) : ℝ :=
  min ((N : ℝ) * ε)
    (min
      ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
        ε * Real.sqrt (2 * (N : ℝ) *
          Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε ^ 2) / δTilde)))
      ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
        ε * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde))))

/-- Unfolding formula for `InformationTheory.kovCompositionEps`. -/
lemma kovCompositionEps_def :
    kovCompositionEps = fun (N : ℕ) (ε δTilde : ℝ) ↦
      min ((N : ℝ) * ε) (min
        ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
          ε * Real.sqrt (2 * (N : ℝ) *
            Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε ^ 2) / δTilde)))
        ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
          ε * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)))) := by rfl

@[simp, grind =]
lemma kovCompositionEps_apply (N : ℕ) (ε δTilde : ℝ) :
    kovCompositionEps N ε δTilde =
      min ((N : ℝ) * ε) (min
        ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
          ε * Real.sqrt (2 * (N : ℝ) *
            Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε ^ 2) / δTilde)))
        ((N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
          ε * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)))) := by rfl

/-- At $N = 0$, $\varepsilon_{\mathrm{KOV}}(0, \varepsilon, \tilde{\delta}) = 0$. -/
lemma kovCompositionEps_zero_left (ε δTilde : ℝ) :
    kovCompositionEps 0 ε δTilde = 0 := by simp [kovCompositionEps_apply]

/-- Linear upper bound $\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta}) \le
N \varepsilon$. -/
lemma kovCompositionEps_le_linear (N : ℕ) (ε δTilde : ℝ) :
    kovCompositionEps N ε δTilde ≤ (N : ℝ) * ε := by
  rw [kovCompositionEps_apply]; exact min_le_left _ _

/-- For $\varepsilon \ge 0$, $\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta}) \ge 0$. -/
lemma kovCompositionEps_nonneg {N : ℕ} {ε δTilde : ℝ} (hε : 0 ≤ ε) :
    0 ≤ kovCompositionEps N ε δTilde := by
  rw [kovCompositionEps_apply]
  have h1 : 0 ≤ (N : ℝ) * ε := by positivity
  have hμ : 0 ≤ (N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) :=
    mul_nonneg h1 (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by linarith [Real.exp_pos ε]))
  exact le_min h1 (le_min (add_nonneg hμ (mul_nonneg hε (Real.sqrt_nonneg _)))
    (add_nonneg hμ (mul_nonneg hε (Real.sqrt_nonneg _))))

/-- Strict sublinear improvement threshold: whenever $\varepsilon > 0$,
$\tilde{\delta} \in (0, 1)$, and $N > \frac{(e^\varepsilon + 1)^2}{2} \ln(1 / \tilde{\delta})$,
we have $\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta}) < N \varepsilon$. -/
theorem kovCompositionEps_lt_linear {N : ℕ} {ε δTilde : ℝ}
    (hε : 0 < ε) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (hN : ((Real.exp ε + 1) ^ 2 / 2) * Real.log (1 / δTilde) < (N : ℝ)) :
    kovCompositionEps N ε δTilde < (N : ℝ) * ε := by
  have hlog_pos : 0 < Real.log (1 / δTilde) := Real.log_pos ((one_lt_div hδT₀).mpr hδT₁)
  have hden_pos : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hsq_lt :
      2 * (N : ℝ) * Real.log (1 / δTilde) < ((N : ℝ) * (2 / (Real.exp ε + 1))) ^ 2 := by
    rw [mul_pow, div_pow, ← mul_div_assoc]
    exact (lt_div_iff₀ (sq_pos_of_pos hden_pos)).mpr (by nlinarith)
  have hsqrt_lt :
      Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)) < (N : ℝ) * (2 / (Real.exp ε + 1)) :=
    (Real.sqrt_lt' (by positivity)).mpr hsq_lt
  have hbranch3 :
      (N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
        ε * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)) < (N : ℝ) * ε := by
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hε
    have hid : (N : ℝ) * ε - (N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) =
        ε * ((N : ℝ) * (2 / (Real.exp ε + 1))) := by field_simp; ring
    linarith
  rw [kovCompositionEps_apply]; exact min_lt_iff.mpr (Or.inr (min_lt_iff.mpr (Or.inr hbranch3)))

/-- Kairouz--Oh--Viswanath $N$-fold composition failure parameter
$\delta_{\mathrm{KOV}}(N, \delta, \tilde{\delta}) = 1 - (1 - \delta)^N (1 - \tilde{\delta})$. -/
def kovCompositionDelta (N : ℕ) (δ δTilde : ℝ) : ℝ := 1 - (1 - δ) ^ N * (1 - δTilde)

/-- Unfolding formula for `InformationTheory.kovCompositionDelta`. -/
lemma kovCompositionDelta_def :
    kovCompositionDelta = fun (N : ℕ) (δ δTilde : ℝ) ↦ 1 - (1 - δ) ^ N * (1 - δTilde) := by rfl

@[simp, grind =]
lemma kovCompositionDelta_apply (N : ℕ) (δ δTilde : ℝ) :
    kovCompositionDelta N δ δTilde = 1 - (1 - δ) ^ N * (1 - δTilde) := by rfl

/-- At $N = 0$, $\delta_{\mathrm{KOV}}(0, \delta, \tilde{\delta}) = \tilde{\delta}$. -/
lemma kovCompositionDelta_zero_left (δ δTilde : ℝ) :
    kovCompositionDelta 0 δ δTilde = δTilde := by simp [kovCompositionDelta_apply]

/-- When $\delta = 0$, $\delta_{\mathrm{KOV}}(N, 0, \tilde{\delta}) = \tilde{\delta}$. -/
lemma kovCompositionDelta_zero_delta (N : ℕ) (δTilde : ℝ) :
    kovCompositionDelta N 0 δTilde = δTilde := by simp [kovCompositionDelta_apply]

/-- For $\delta \in [0, 1)$ and $\tilde{\delta} \in [0, 1)$,
$1 - (1 - \delta)^N (1 - \tilde{\delta}) \in [0, 1)$. -/
lemma kovCompositionDelta_mem_Ico (N : ℕ) {δ δTilde : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hδT₀ : 0 ≤ δTilde) (hδT₁ : δTilde < 1) :
    kovCompositionDelta N δ δTilde ∈ Set.Ico (0 : ℝ) 1 := by
  rw [kovCompositionDelta_apply, Set.mem_Ico]
  have hpow_pos : 0 < (1 - δ) ^ N := pow_pos (sub_pos.mpr hδ₁) N
  have hpow_le : (1 - δ) ^ N ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ₁.le) (by linarith)
  have hprod_pos : 0 < (1 - δ) ^ N * (1 - δTilde) := mul_pos hpow_pos (sub_pos.mpr hδT₁)
  have hprod_le : (1 - δ) ^ N * (1 - δTilde) ≤ 1 * 1 :=
    mul_le_mul hpow_le (by linarith) (sub_nonneg.mpr hδT₁.le) zero_le_one
  exact ⟨by linarith, by linarith⟩

/-- Comparison with additive failure accumulation: for $\delta, \tilde{\delta} \in [0, 1]$,
$1 - (1 - \delta)^N (1 - \tilde{\delta}) \le N \delta + \tilde{\delta}$. -/
lemma kovCompositionDelta_le_add (N : ℕ) {δ δTilde : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδT₀ : 0 ≤ δTilde) (hδT₁ : δTilde ≤ 1) :
    kovCompositionDelta N δ δTilde ≤ (N : ℝ) * δ + δTilde := by
  rw [kovCompositionDelta_apply]
  have hbern : 1 - (N : ℝ) * δ ≤ (1 - δ) ^ N := by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -δ) (by linarith) N
  have hmul := mul_le_mul_of_nonneg_right hbern (sub_nonneg.mpr hδT₁)
  linarith [show 0 ≤ (N : ℝ) * δ * δTilde by positivity]

end KOVParameters

/-! ### Step A: $(\varepsilon, \delta) \to (\varepsilon, 0)$ measure decomposition -/

section PureDecomposition

/-- Evaluating $(\alpha, \beta)$-indistinguishability on the empty event forces $\beta \ge 0$. -/
lemma IsApproxIndistinguishable.nonneg_right {Y : Type*} [MeasurableSpace Y]
    {α β : ℝ} {P Q : Measure Y} (h : IsApproxIndistinguishable α β P Q) : 0 ≤ β := by
  simpa using (h.approxIndistinguishableReal MeasurableSet.empty).1

private lemma withDensity_ofReal_decomp {Y : Type*} [MeasurableSpace Y]
    {μ P : Measure Y} [IsProbabilityMeasure P]
    {f g : Y → ℝ} {α δ : ℝ} (hα_pos : 0 < α) (h1δ_nn : 0 ≤ 1 - δ) (h1δ_le : 1 - δ ≤ α)
    (hf_int : Integrable f μ) (hg_meas : Measurable g) (hg_int : Integrable g μ)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ f y)
    (hg_mass : ∫ y, g y ∂μ = α)
    (hP_eq : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) = P) :
    let P₀ := μ.withDensity fun y ↦ ENNReal.ofReal (g y / α)
    let R := μ.withDensity fun y ↦ ENNReal.ofReal (f y - (1 - δ) * (g y / α))
    IsProbabilityMeasure P₀ ∧ (∀ E, MeasurableSet E → P₀.real E = ∫ y in E, g y / α ∂μ) ∧
      P = ENNReal.ofReal (1 - δ) • P₀ + R ∧ R Set.univ = ENNReal.ofReal δ := by
  intro P₀ R
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int.div_const α)
        (Filter.Eventually.of_forall fun y ↦ div_nonneg (hg_nn y) hα_pos.le),
      integral_div, hg_mass, div_self hα_pos.ne', ENNReal.ofReal_one]⟩
  have hP₀_eval : ∀ E, MeasurableSet E → P₀.real E = ∫ y in E, g y / α ∂μ := fun E hE ↦ by
    rw [measureReal_def, withDensity_apply _ hE,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int.div_const α).integrableOn
        (Filter.Eventually.of_forall fun y ↦ div_nonneg (hg_nn y) hα_pos.le),
      ENNReal.toReal_ofReal (setIntegral_nonneg hE fun y _ ↦ div_nonneg (hg_nn y) hα_pos.le)]
  have hratio_le : (1 - δ) / α ≤ 1 := (div_le_one hα_pos).mpr h1δ_le
  have hrem_nn : ∀ y, 0 ≤ f y - (1 - δ) * (g y / α) := fun y ↦ by
    have hle : (1 - δ) * (g y / α) ≤ f y := calc
      (1 - δ) * (g y / α) = ((1 - δ) / α) * g y := by ring
      _ ≤ 1 * g y := mul_le_mul_of_nonneg_right hratio_le (hg_nn y)
      _ ≤ f y := by linarith [hg_le y]
    linarith
  have hg_enn : Measurable fun y ↦ ENNReal.ofReal (g y / α) :=
    (hg_meas.div_const α).ennreal_ofReal
  have hP_decomp : P = ENNReal.ofReal (1 - δ) • P₀ + R := by
    refine Measure.ext fun E hE ↦ ?_
    rw [← hP_eq, add_apply, smul_apply, smul_eq_mul, withDensity_apply _ hE, withDensity_apply _ hE,
      withDensity_apply _ hE, ← lintegral_const_mul _ hg_enn,
      ← lintegral_add_left (hg_enn.const_mul _)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul h1δ_nn,
      ← ENNReal.ofReal_add (mul_nonneg h1δ_nn (div_nonneg (hg_nn y) hα_pos.le)) (hrem_nn y),
      add_sub_cancel]
  have hf_mass : ∫ y, f y ∂μ = 1 := by
    have h1 : ENNReal.ofReal (∫ y, f y ∂μ) = 1 := by
      have hLHS := ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)
      have hRHS : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) = 1 := by
        rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ,
          hP_eq, measure_univ]
      exact hLHS.trans hRHS
    simpa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] using congrArg ENNReal.toReal h1
  have hR_univ : R Set.univ = ENNReal.ofReal δ := by
    dsimp [R]
    have hrem_int : Integrable (fun y ↦ f y - (1 - δ) * (g y / α)) μ :=
      hf_int.sub ((hg_int.div_const α).const_mul _)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hrem_int (Filter.Eventually.of_forall hrem_nn),
      integral_sub hf_int ((hg_int.div_const α).const_mul _),
      integral_const_mul, integral_div, hf_mass, hg_mass, div_self hα_pos.ne']
    ring_nf
  exact ⟨hP₀_prob, hP₀_eval, hP_decomp, hR_univ⟩

private lemma exists_pure_decomposition_of_le {Y : Type*} [MeasurableSpace Y]
    {ε δ : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hε : 0 ≤ ε) (hδ₁ : δ < 1) (μ : Measure Y)
    (p q : Y → ℝ) (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hP_eq : μ.withDensity (fun y ↦ ENNReal.ofReal (p y)) = P)
    (hQ_eq : μ.withDensity (fun y ↦ ENNReal.ofReal (q y)) = Q)
    (α_P α_Q : ℝ) (hαP_eq : α_P = ∫ y, min (p y) (Real.exp ε * q y) ∂μ)
    (hαQ_eq : α_Q = ∫ y, min (q y) (Real.exp ε * p y) ∂μ)
    (hαQ_ge : 1 - δ ≤ α_Q) (hαQP : α_Q ≤ α_P) :
    ∃ (P₀ Q₀ R_P R_Q : Measure Y),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q₀ ∧ IsApproxIndistinguishable ε 0 P₀ Q₀ ∧
      P = ENNReal.ofReal (1 - δ) • P₀ + R_P ∧ Q = ENNReal.ofReal (1 - δ) • Q₀ + R_Q ∧
      R_P Set.univ = ENNReal.ofReal δ ∧ R_Q Set.univ = ENNReal.ofReal δ := by
  set p₁ : Y → ℝ := fun y ↦ min (p y) (Real.exp ε * q y)
  set q₁ : Y → ℝ := fun y ↦ min (q y) (Real.exp ε * p y)
  have hp₁_meas : Measurable p₁ := hp_meas.min (hq_meas.const_mul _)
  have hq₁_meas : Measurable q₁ := hq_meas.min (hp_meas.const_mul _)
  have hp₁_nn : ∀ y, 0 ≤ p₁ y := fun y ↦ le_min (hp_nn y) (mul_nonneg (Real.exp_nonneg ε) (hq_nn y))
  have hq₁_nn : ∀ y, 0 ≤ q₁ y := fun y ↦ le_min (hq_nn y) (mul_nonneg (Real.exp_nonneg ε) (hp_nn y))
  have hp₁_int : Integrable p₁ μ := hp_int.inf (hq_int.const_mul _)
  have hq₁_int : Integrable q₁ μ := hq_int.inf (hp_int.const_mul _)
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hexp_mul_neg : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmin_ratio :
      ∀ {a b : ℝ}, 0 ≤ a → min a (Real.exp ε * b) ≤ Real.exp ε * min b (Real.exp ε * a) :=
    fun {a b} ha ↦ by
      rw [mul_min_of_nonneg _ _ (Real.exp_nonneg ε)]
      refine le_min (min_le_right _ _) ((min_le_left _ _).trans ?_)
      nlinarith [one_le_mul_of_one_le_of_one_le hexp_ge hexp_ge]
  have hp₁_q₁ : ∀ y, p₁ y ≤ Real.exp ε * q₁ y := fun y ↦ hmin_ratio (hp_nn y)
  have hq₁_p₁ : ∀ y, q₁ y ≤ Real.exp ε * p₁ y := fun y ↦ hmin_ratio (hq_nn y)
  have hαQ_pos : 0 < α_Q := lt_of_lt_of_le (sub_pos.mpr hδ₁) hαQ_ge
  have hp₂_exists :
      ∃ p₂ : Y → ℝ, Measurable p₂ ∧ Integrable p₂ μ ∧ (∀ y, 0 ≤ p₂ y) ∧ (∀ y, p₂ y ≤ p y) ∧
        (∀ y, p₂ y ≤ Real.exp ε * q₁ y) ∧ (∀ y, q₁ y ≤ Real.exp ε * p₂ y) ∧
        ∫ y, p₂ y ∂μ = α_Q := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hpq_eq : p₁ = q₁ := by ext y; simp [p₁, q₁, min_comm]
      exact ⟨p₁, hp₁_meas, hp₁_int, hp₁_nn, fun _ ↦ min_le_left _ _, hp₁_q₁, hq₁_p₁,
        by rw [hαQ_eq, hpq_eq]⟩
    · have hexp_neg_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hden_pos : 0 < α_P - Real.exp (-ε) * α_Q := by nlinarith
      set t : ℝ := (α_P - α_Q) / (α_P - Real.exp (-ε) * α_Q)
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hαQP) hden_pos.le
      have ht₁ : t ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith [Real.exp_pos (-ε)])
      set p₂ : Y → ℝ := fun y ↦ (1 - t) * p₁ y + t * (Real.exp (-ε) * q₁ y)
      refine ⟨p₂, (hp₁_meas.const_mul _).add ((hq₁_meas.const_mul _).const_mul _),
        (hp₁_int.const_mul _).add ((hq₁_int.const_mul _).const_mul _), ?_, ?_, ?_, ?_, ?_⟩
      · exact fun y ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hp₁_nn y))
          (mul_nonneg ht₀ (mul_nonneg (Real.exp_nonneg _) (hq₁_nn y)))
      · intro y
        have hlow : Real.exp (-ε) * q₁ y ≤ p₁ y := calc
          Real.exp (-ε) * q₁ y ≤ Real.exp (-ε) * (Real.exp ε * p₁ y) :=
            mul_le_mul_of_nonneg_left (hq₁_p₁ y) (Real.exp_nonneg _)
          _ = (Real.exp ε * Real.exp (-ε)) * p₁ y := by ring
          _ = p₁ y := by rw [hexp_mul_neg, one_mul]
        exact (show p₂ y ≤ p₁ y by dsimp [p₂]; nlinarith).trans (min_le_left _ _)
      · intro y
        have h₂ : Real.exp (-ε) * q₁ y ≤ Real.exp ε * q₁ y :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hq₁_nn y)
        dsimp [p₂]; nlinarith [hp₁_q₁ y]
      · intro y
        have hmul : Real.exp ε * (Real.exp (-ε) * q₁ y) = q₁ y := by
          calc Real.exp ε * (Real.exp (-ε) * q₁ y) = (Real.exp ε * Real.exp (-ε)) * q₁ y := by ring
            _ = q₁ y := by rw [hexp_mul_neg, one_mul]
        dsimp [p₂]; nlinarith [hq₁_p₁ y]
      · dsimp [p₂]
        rw [integral_add (hp₁_int.const_mul _) ((hq₁_int.const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, ← hαP_eq, ← hαQ_eq]
        linarith [show t * (α_P - Real.exp (-ε) * α_Q) = α_P - α_Q from
          div_mul_cancel₀ _ hden_pos.ne']
  rcases hp₂_exists with ⟨p₂, hp₂_meas, hp₂_int, hp₂_nn, hp₂_le, hp₂_q₁, hq₁_p₂, hp₂_mass⟩
  obtain ⟨hP₀_prob, hP₀_eval, hP_decomp, hRP_univ⟩ :=
    withDensity_ofReal_decomp hαQ_pos (by linarith) hαQ_ge hp_int hp₂_meas hp₂_int
      hp_nn hp₂_nn hp₂_le hp₂_mass hP_eq
  obtain ⟨hQ₀_prob, hQ₀_eval, hQ_decomp, hRQ_univ⟩ :=
    withDensity_ofReal_decomp hαQ_pos (by linarith) hαQ_ge hq_int hq₁_meas hq₁_int
      hq_nn hq₁_nn (fun _ ↦ min_le_left _ _) hαQ_eq.symm hQ_eq
  let P₀ := μ.withDensity fun y ↦ ENNReal.ofReal (p₂ y / α_Q)
  let Q₀ := μ.withDensity fun y ↦ ENNReal.ofReal (q₁ y / α_Q)
  have _ : IsProbabilityMeasure P₀ := hP₀_prob; have _ : IsProbabilityMeasure Q₀ := hQ₀_prob
  refine ⟨P₀, Q₀, _, _, hP₀_prob, hQ₀_prob, ?_, hP_decomp, hQ_decomp, hRP_univ, hRQ_univ⟩
  rw [isApproxIndistinguishable_iff_forall]; intro E hE
  rw [approxIndistinguishableReal_iff, hP₀_eval E hE, hQ₀_eval E hE, add_zero, add_zero,
    ← integral_const_mul, ← integral_const_mul]
  refine ⟨setIntegral_mono (hp₂_int.div_const α_Q).integrableOn
      ((hq₁_int.div_const α_Q).const_mul _).integrableOn fun y ↦ ?_,
    setIntegral_mono (hq₁_int.div_const α_Q).integrableOn
      ((hp₂_int.div_const α_Q).const_mul _).integrableOn fun y ↦ ?_⟩
  · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hp₂_q₁ y) hαQ_pos.le
  · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hq₁_p₂ y) hαQ_pos.le

private lemma integral_min_rnDeriv_ge_one_sub {Y : Type*} [MeasurableSpace Y]
    {ε δ : ℝ} {P Q μ : Measure Y} [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure μ]
    (hP_ac : P ≪ μ) (hQ_ac : Q ≪ μ)
    (hle : ∀ E, MeasurableSet E → P.real E ≤ Real.exp ε * Q.real E + δ) :
    1 - δ ≤ ∫ y, min ((P.rnDeriv μ y).toReal) (Real.exp ε * (Q.rnDeriv μ y).toReal) ∂μ := by
  let p : Y → ℝ := fun y ↦ (P.rnDeriv μ y).toReal
  let q : Y → ℝ := fun y ↦ (Q.rnDeriv μ y).toReal
  have hp_meas : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  let S : Set Y := {y | Real.exp ε * q y < p y}
  have hS : MeasurableSet S := measurableSet_lt (hq_meas.const_mul _) hp_meas
  have hdiff_eq : (fun y ↦ p y - min (p y) (Real.exp ε * q y)) =
      S.indicator fun y ↦ p y - Real.exp ε * q y := by
    ext y; by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, min_eq_right (show Real.exp ε * q y < p y from hy).le]
    · rw [Set.indicator_of_notMem hy, min_eq_left (not_lt.mp hy), sub_self]
  have hp_univ : ∫ y, p y ∂μ = 1 := by
    simpa [p, probReal_univ] using Measure.integral_toReal_rnDeriv hP_ac
  have h_one_sub :
      1 - (∫ y, min (p y) (Real.exp ε * q y) ∂μ) = P.real S - Real.exp ε * Q.real S := calc
    1 - ∫ y, min (p y) (Real.exp ε * q y) ∂μ
        = (∫ y, p y ∂μ) - ∫ y, min (p y) (Real.exp ε * q y) ∂μ := by rw [hp_univ]
    _ = ∫ y, (p y - min (p y) (Real.exp ε * q y)) ∂μ :=
      (integral_sub hp_int (hp_int.inf (hq_int.const_mul _))).symm
    _ = ∫ y in S, (p y - Real.exp ε * q y) ∂μ := by rw [hdiff_eq, integral_indicator hS]
    _ = (∫ y in S, p y ∂μ) - Real.exp ε * ∫ y in S, q y ∂μ := by
      rw [integral_sub hp_int.integrableOn (hq_int.const_mul _).integrableOn, integral_const_mul]
    _ = P.real S - Real.exp ε * Q.real S := by
      rw [Measure.setIntegral_toReal_rnDeriv hP_ac S, Measure.setIntegral_toReal_rnDeriv hQ_ac S]
  linarith [hle S hS]

/-- Pure-domination decomposition of $(\varepsilon, \delta)$-indistinguishable probability
measures: if $P \approx_{\varepsilon, \delta} Q$ on an arbitrary measurable space with
$\varepsilon \ge 0$ and $\delta < 1$ (note $\delta \ge 0$ holds automatically by
`IsApproxIndistinguishable.nonneg_right`), then there exist probability measures $P_0, Q_0$ and
measures $R_P, R_Q$ of total mass $\delta$ such that $P_0 \approx_{\varepsilon, 0} Q_0$,
$P = (1 - \delta) P_0 + R_P$, and $Q = (1 - \delta) Q_0 + R_Q$. -/
theorem IsApproxIndistinguishable.exists_pure_decomposition {Y : Type*} [MeasurableSpace Y]
    {ε δ : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : IsApproxIndistinguishable ε δ P Q) (hε : 0 ≤ ε) (hδ₁ : δ < 1) :
    ∃ (P₀ Q₀ R_P R_Q : Measure Y),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure Q₀ ∧ IsApproxIndistinguishable ε 0 P₀ Q₀ ∧
      P = ENNReal.ofReal (1 - δ) • P₀ + R_P ∧ Q = ENNReal.ofReal (1 - δ) • Q₀ + R_Q ∧
      R_P Set.univ = ENNReal.ofReal δ ∧ R_Q Set.univ = ENNReal.ofReal δ := by
  let μ : Measure Y := P + Q
  have hP_ac : P ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ_ac : Q ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p : Y → ℝ := fun y ↦ (P.rnDeriv μ y).toReal; let q : Y → ℝ := fun y ↦ (Q.rnDeriv μ y).toReal
  have hp_meas : Measurable p := (P.measurable_rnDeriv μ).ennreal_toReal
  have hq_meas : Measurable q := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hp_nn : ∀ y, 0 ≤ p y := fun _ ↦ ENNReal.toReal_nonneg
  have hq_nn : ∀ y, 0 ≤ q y := fun _ ↦ ENNReal.toReal_nonneg
  have hp_int : Integrable p μ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q μ := Measure.integrable_toReal_rnDeriv
  have hP_eq : μ.withDensity (fun y ↦ ENNReal.ofReal (p y)) = P := by
    have hae : (fun y ↦ ENNReal.ofReal (p y)) =ᵐ[μ] P.rnDeriv μ := by
      filter_upwards [Measure.rnDeriv_lt_top P μ] with y hy using ENNReal.ofReal_toReal hy.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P μ hP_ac]
  have hQ_eq : μ.withDensity (fun y ↦ ENNReal.ofReal (q y)) = Q := by
    have hae : (fun y ↦ ENNReal.ofReal (q y)) =ᵐ[μ] Q.rnDeriv μ := by
      filter_upwards [Measure.rnDeriv_lt_top Q μ] with y hy using ENNReal.ofReal_toReal hy.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq Q μ hQ_ac]
  set α_P : ℝ := ∫ y, min (p y) (Real.exp ε * q y) ∂μ
  set α_Q : ℝ := ∫ y, min (q y) (Real.exp ε * p y) ∂μ
  have hαP_ge : 1 - δ ≤ α_P :=
    integral_min_rnDeriv_ge_one_sub hP_ac hQ_ac fun E hE ↦ (hPQ.approxIndistinguishableReal hE).1
  have hαQ_ge : 1 - δ ≤ α_Q :=
    integral_min_rnDeriv_ge_one_sub hQ_ac hP_ac fun E hE ↦ (hPQ.approxIndistinguishableReal hE).2
  rcases le_total α_Q α_P with hQP | hPQ_le
  · exact exists_pure_decomposition_of_le hε hδ₁ μ p q hp_meas hq_meas hp_nn hq_nn
      hp_int hq_int hP_eq hQ_eq α_P α_Q rfl rfl hαQ_ge hQP
  · obtain ⟨Q₀, P₀, R_Q, R_P, hQ₀_prob, hP₀_prob, hQ₀P₀, hQ_d, hP_d, hRQ_u, hRP_u⟩ :=
      exists_pure_decomposition_of_le hε hδ₁ μ q p hq_meas hp_meas hq_nn hp_nn
        hq_int hp_int hQ_eq hP_eq α_Q α_P rfl rfl hαP_ge hPQ_le
    exact ⟨P₀, Q₀, R_P, R_Q, hP₀_prob, hQ₀_prob, hQ₀P₀.symm, hP_d, hQ_d, hRP_u, hRQ_u⟩

end PureDecomposition

/-! ### Step B: Pure $(\varepsilon, 0)$-DP log-likelihood moment generating function bound -/

section PureLogLikelihoodMGF

private lemma hoeffding_bernoulli_cgf {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · simp only [sub_zero, zero_mul, add_zero]; exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
  · simp only [sub_self, one_mul, zero_add]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg t])
  have hpos : ∀ u : ℝ, 0 < 1 - p + p * Real.exp u := fun u ↦ by nlinarith [Real.exp_pos u]
  let φ : ℝ → ℝ := fun u ↦ p * u + u ^ 2 / 8 - Real.log (1 - p + p * Real.exp u)
  let φ' : ℝ → ℝ := fun u ↦ p + u / 4 - (p * Real.exp u) / (1 - p + p * Real.exp u)
  have hderiv_φ : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    have hd_num : HasDerivAt (fun v ↦ 1 - p + p * Real.exp v) (p * Real.exp u) u := by
      simpa using ((hasDerivAt_exp u).const_mul p).const_add (1 - p)
    have h1 : HasDerivAt (fun v ↦ p * v) p u := by simpa using (hasDerivAt_id u).const_mul p
    have h2 : HasDerivAt (fun v ↦ v ^ 2 / 8) (u / 4) u := by
      convert ((hasDerivAt_pow 2 u).div_const 8) using 1; ring
    exact (h1.add h2).sub (hd_num.log (hpos u).ne')
  have hderiv_φ' : ∀ u : ℝ,
      HasDerivAt φ' (1 / 4 - ((p * Real.exp u) / (1 - p + p * Real.exp u)) *
        (1 - (p * Real.exp u) / (1 - p + p * Real.exp u))) u := fun u ↦ by
    have hd_lin : HasDerivAt (fun v ↦ p + v / 4) (1 / 4) u := by
      simpa using ((hasDerivAt_id u).div_const 4).const_add p
    have hd1 : HasDerivAt (fun v ↦ p * Real.exp v) (p * Real.exp u) u :=
      (hasDerivAt_exp u).const_mul p
    have hd2 : HasDerivAt (fun v ↦ 1 - p + p * Real.exp v) (p * Real.exp u) u := by
      simpa using hd1.const_add (1 - p)
    refine (hd_lin.sub (hd1.div hd2 (hpos u).ne')).congr_deriv ?_; field_simp [(hpos u).ne']
  have hφ'_mono : Monotone φ' := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hderiv_φ' u).differentiableAt) fun u ↦ ?_
    rw [(hderiv_φ' u).deriv]
    nlinarith [sq_nonneg (2 * ((p * Real.exp u) / (1 - p + p * Real.exp u)) - 1)]
  have hφ'_zero : φ' 0 = 0 := by simp [φ']
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_cont : Continuous φ := Differentiable.continuous fun u ↦ (hderiv_φ u).differentiableAt
  have hφ_nn : 0 ≤ φ t := by
    rcases le_total 0 t with ht_nn | ht_np
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont.continuousOn
        (fun u _ ↦ (hderiv_φ u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hderiv_φ u).deriv, ← hφ'_zero]; exact hφ'_mono (le_of_lt (by simpa using hu))
      simpa [hφ_zero] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht_nn ht_nn
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Iic 0) hφ_cont.continuousOn
        (fun u _ ↦ (hderiv_φ u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hderiv_φ u).deriv, ← hφ'_zero]; exact hφ'_mono (le_of_lt (by simpa using hu))
      simpa [hφ_zero] using hanti ht_np (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) ht_np
  have hlog_le : Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8 := by
    dsimp [φ] at hφ_nn; linarith
  simpa [Real.exp_log (hpos t)] using Real.exp_le_exp.mpr hlog_le

private lemma hoeffding_two_point_exp {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ℝ) :
    p * Real.exp x + (1 - p) * Real.exp (-x) ≤ Real.exp ((2 * p - 1) * x + x ^ 2 / 2) := by
  have h := mul_le_mul_of_nonneg_left (hoeffding_bernoulli_cgf hp₀ hp₁ (2 * x))
    (Real.exp_nonneg (-x))
  have hlhs : Real.exp (-x) * (1 - p + p * Real.exp (2 * x)) =
      p * Real.exp x + (1 - p) * Real.exp (-x) := by
    calc Real.exp (-x) * (1 - p + p * Real.exp (2 * x))
        = p * (Real.exp (-x) * Real.exp (2 * x)) + (1 - p) * Real.exp (-x) := by ring
      _ = p * Real.exp x + (1 - p) * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have hrhs : Real.exp (-x) * Real.exp (p * (2 * x) + (2 * x) ^ 2 / 8) =
      Real.exp ((2 * p - 1) * x + x ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
  rwa [hlhs, hrhs] at h

/-- Moment generating function bound for the log-likelihood ratio of pure $(\varepsilon, 0)$
indistinguishable probability measures: for $\varepsilon \ge 0$ and $\lambda \ge 0$,
$\int e^{\lambda \ln(dP_0 / dQ_0)}\, dP_0 \le
  \exp\bigl(\lambda \varepsilon \frac{e^\varepsilon - 1}{e^\varepsilon + 1}
    + \frac{1}{2}\lambda^2 \varepsilon^2\bigr)$. -/
theorem IsApproxIndistinguishable.mgf_llr_le {Y : Type*} [MeasurableSpace Y]
    {ε : ℝ} {P₀ Q₀ : Measure Y} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (h : IsApproxIndistinguishable ε 0 P₀ Q₀) (hε : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, Real.exp (t * llr P₀ Q₀ y) ∂P₀) ≤
      Real.exp (t * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) + t ^ 2 * ε ^ 2 / 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [h.eq_of_zero_zero]
    have hae : (fun y ↦ Real.exp (t * llr Q₀ Q₀ y)) =ᵐ[Q₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Q₀.rnDeriv_self] with y hy using by simp [llr_def, hy]
    rw [integral_congr_ae hae]; simp
  · have hAC : P₀ ≪ Q₀ := h.absolutelyContinuous
    have hAC_symm : Q₀ ≪ P₀ := h.symm.absolutelyContinuous
    let r : Y → ℝ := fun y ↦ (P₀.rnDeriv Q₀ y).toReal
    have hr_meas : Measurable r := (P₀.measurable_rnDeriv Q₀).ennreal_toReal
    have hr_int : Integrable r Q₀ := Measure.integrable_toReal_rnDeriv
    have hr_mean : ∫ y, r y ∂Q₀ = 1 := by
      simpa [r, probReal_univ] using Measure.integral_toReal_rnDeriv hAC
    have hr_mem_Q : ∀ᵐ y ∂Q₀, r y ∈ Set.Icc (Real.exp (-ε)) (Real.exp ε) :=
      hAC_symm h.ae_toReal_rnDeriv_mem_Icc
    have hexp_diff_pos : 0 < Real.exp ε - Real.exp (-ε) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hchange : (∫ y, Real.exp (t * llr P₀ Q₀ y) ∂P₀) = ∫ y, (r y) ^ (t + 1) ∂Q₀ := by
      rw [← integral_toReal_rnDeriv_mul hAC]; refine integral_congr_ae ?_
      filter_upwards [hr_mem_Q] with y ⟨hlow, _⟩
      have hr_pos : 0 < r y := lt_of_lt_of_le (Real.exp_pos (-ε)) hlow
      change r y * Real.exp (t * Real.log (r y)) = r y ^ (t + 1)
      rw [mul_comm t, ← Real.rpow_def_of_pos hr_pos, add_comm t 1, Real.rpow_add hr_pos,
        Real.rpow_one]
    let θ : Y → ℝ := fun y ↦ (r y - Real.exp (-ε)) / (Real.exp ε - Real.exp (-ε))
    have hθ_int : Integrable θ Q₀ := (hr_int.sub (integrable_const _)).div_const _
    have h1θ_int : Integrable (fun y ↦ 1 - θ y) Q₀ := (integrable_const 1).sub hθ_int
    have hconv_ae : ∀ᵐ y ∂Q₀, (r y) ^ (t + 1) ≤
        θ y * Real.exp ((t + 1) * ε) + (1 - θ y) * Real.exp (-(t + 1) * ε) := by
      filter_upwards [hr_mem_Q] with y ⟨hlow, hhigh⟩
      have hθ₀ : 0 ≤ θ y := div_nonneg (sub_nonneg.mpr hlow) hexp_diff_pos.le
      have hθ₁ : 0 ≤ 1 - θ y := by
        rw [show 1 - θ y = (Real.exp ε - r y) / (Real.exp ε - Real.exp (-ε)) by
          dsimp [θ]; rw [one_sub_div hexp_diff_pos.ne']; ring]
        exact div_nonneg (sub_nonneg.mpr hhigh) hexp_diff_pos.le
      have hcomb : θ y * Real.exp ε + (1 - θ y) * Real.exp (-ε) = r y := by
        dsimp [θ]; field_simp [hexp_diff_pos.ne']; ring
      have hineq := (convexOn_rpow (p := t + 1) (by linarith)).2
        (Set.mem_Ici.mpr (Real.exp_nonneg ε)) (Set.mem_Ici.mpr (Real.exp_nonneg (-ε)))
        hθ₀ hθ₁ (by linarith)
      simp only [smul_eq_mul] at hineq; rw [hcomb, ← Real.exp_mul, ← Real.exp_mul] at hineq
      rwa [show ε * (t + 1) = (t + 1) * ε by ring, show -ε * (t + 1) = -(t + 1) * ε by ring]
        at hineq
    have hrpow_int : Integrable (fun y ↦ (r y) ^ (t + 1)) Q₀ := by
      refine Integrable.mono' (g := fun _ ↦ Real.exp ((t + 1) * ε)) (integrable_const _)
        (hr_meas.pow_const (t + 1)).aestronglyMeasurable ?_
      filter_upwards [hr_mem_Q] with y ⟨hlow, hhigh⟩
      have hr_nn : 0 ≤ r y := (Real.exp_nonneg (-ε)).trans hlow
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_nn _)]
      exact (Real.rpow_le_rpow hr_nn hhigh (by linarith)).trans_eq (by rw [← Real.exp_mul]; ring_nf)
    have hint_le : (∫ y, (r y) ^ (t + 1) ∂Q₀) ≤
        (Real.exp ε / (Real.exp ε + 1)) * Real.exp (t * ε) +
          (1 - Real.exp ε / (Real.exp ε + 1)) * Real.exp (-(t * ε)) := by
      have hθ_mean : ∫ y, θ y ∂Q₀ = 1 / (Real.exp ε + 1) := by
        dsimp [θ]
        rw [integral_div, integral_sub hr_int (integrable_const _), hr_mean, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
        have hmul : Real.exp ε * Real.exp (-ε) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hfact : Real.exp ε - Real.exp (-ε) = (1 - Real.exp (-ε)) * (Real.exp ε + 1) := by
          calc Real.exp ε - Real.exp (-ε)
              = Real.exp ε + 1 - Real.exp ε * Real.exp (-ε) - Real.exp (-ε) := by rw [hmul]; ring
            _ = (1 - Real.exp (-ε)) * (Real.exp ε + 1) := by ring
        have hnum_ne : 1 - Real.exp (-ε) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
        rw [hfact, div_mul_eq_div_div, div_self hnum_ne]
      have hstep := integral_mono_ae hrpow_int ((hθ_int.mul_const _).add (h1θ_int.mul_const _))
        hconv_ae
      change (∫ x, r x ^ (t + 1) ∂Q₀) ≤
          ∫ x, θ x * Real.exp ((t + 1) * ε) + (1 - θ x) * Real.exp (-(t + 1) * ε) ∂Q₀ at hstep
      rw [integral_add (hθ_int.mul_const _) (h1θ_int.mul_const _),
        integral_mul_const, integral_mul_const, integral_sub (integrable_const 1) hθ_int,
        integral_const, probReal_univ, smul_eq_mul, one_mul, hθ_mean] at hstep
      refine hstep.trans_eq ?_
      have hden_ne : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
      have hexp_ne : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
      have he1 : Real.exp ((t + 1) * ε) = Real.exp ε * Real.exp (t * ε) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-(t + 1) * ε) = (Real.exp ε)⁻¹ * Real.exp (-(t * ε)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]; field_simp [hden_ne, hexp_ne]; ring
    let p_opt : ℝ := Real.exp ε / (Real.exp ε + 1)
    have hp_opt₀ : 0 ≤ p_opt := div_nonneg (Real.exp_nonneg ε) (by linarith [Real.exp_pos ε])
    have hp_opt₁ : p_opt ≤ 1 := (div_le_one (by linarith [Real.exp_pos ε])).mpr (by linarith)
    have hhoeff := hoeffding_two_point_exp hp_opt₀ hp_opt₁ (t * ε)
    have h2p : 2 * p_opt - 1 = (Real.exp ε - 1) / (Real.exp ε + 1) := by
      dsimp [p_opt]; field_simp [show Real.exp ε + 1 ≠ 0 by linarith [Real.exp_pos ε]]; ring
    rw [hchange]; refine hint_le.trans (hhoeff.trans_eq ?_); rw [h2p]; congr 1; ring

end PureLogLikelihoodMGF

/-! ### Step C & Step D: $N$-fold product sub-Gaussian hockey-stick & KOV composition -/

section KOVProductComposition

private lemma IsApproxIndistinguishable.min_left {Y : Type*} [MeasurableSpace Y]
    {α₁ α₂ β : ℝ} {P Q : Measure Y}
    (h₁ : IsApproxIndistinguishable α₁ β P Q) (h₂ : IsApproxIndistinguishable α₂ β P Q) :
    IsApproxIndistinguishable (min α₁ α₂) β P Q := by
  rcases min_choice α₁ α₂ with h | h <;> rwa [h]

private lemma tprod_mono {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (ν i)] (h : ∀ i, μ i ≤ ν i) :
    ∀ l : List ι, Measure.tprod l μ ≤ Measure.tprod l ν
  | [] => le_rfl
  | i :: l => by simp only [Measure.tprod_cons]; exact Measure.prod_mono (h i) (tprod_mono h l)

private lemma pi_mono_of_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (ν i)] (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  classical
  have _ : ∀ i, IsFiniteMeasure (μ i) :=
    fun i ↦ ⟨lt_of_le_of_lt (h i Set.univ) (measure_lt_top (ν i) Set.univ)⟩
  have _ : Encodable ι := Fintype.toEncodable ι
  rw [← Measure.pi'_eq_pi μ, ← Measure.pi'_eq_pi ν, Measure.pi', Measure.pi']
  exact Measure.map_mono (tprod_mono h (Encodable.sortedUniv ι))
    (MeasurableEquiv.piMeasurableEquivTProd (Encodable.sortedUniv_nodup ι)
      Encodable.mem_sortedUniv).symm.measurable

private lemma smul_pow_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P₀ P : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P i)]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ENNReal.ofReal c • P₀ i ≤ P i) :
    ENNReal.ofReal (c ^ Fintype.card ι) • Measure.pi P₀ ≤ Measure.pi P := by
  have _ : ∀ i, SigmaFinite ((P₀ i).withDensity fun _ ↦ ENNReal.ofReal c) := fun i ↦ by
    rw [withDensity_const]
    have _ : IsFiniteMeasure (ENNReal.ofReal c • P₀ i) :=
      ⟨lt_of_le_of_lt (h i Set.univ) (measure_lt_top (P i) Set.univ)⟩
    infer_instance
  have hpi_eq : ENNReal.ofReal (c ^ Fintype.card ι) • Measure.pi P₀ =
      Measure.pi fun i ↦ ENNReal.ofReal c • P₀ i := calc
    ENNReal.ofReal (c ^ Fintype.card ι) • Measure.pi P₀
        = (∏ _i : ι, ENNReal.ofReal c) • Measure.pi P₀ := by
          rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hc]
    _ = (Measure.pi P₀).withDensity (fun _ ↦ ∏ _i : ι, ENNReal.ofReal c) := by
          rw [withDensity_const]
    _ = Measure.pi (fun i ↦ (P₀ i).withDensity fun _ ↦ ENNReal.ofReal c) :=
          (TauCeti.pi_withDensity P₀ fun _ ↦ measurable_const).symm
    _ = Measure.pi fun i ↦ ENNReal.ofReal c • P₀ i := by simp_rw [withDensity_const]
  rw [hpi_eq]; exact pi_mono_of_le h

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) = c⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t ↦ -(c⁻¹ * Real.exp (-(c * t)))) (Real.exp (-(c * x))) x := by
    intro x _
    have hd : HasDerivAt (fun t ↦ -(c⁻¹ * Real.exp (-(c * t))))
        (-(c⁻¹ * (Real.exp (-(c * id x)) * -(c * 1)))) x :=
      (((((hasDerivAt_id x).const_mul c).neg).exp).const_mul c⁻¹).neg
    refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hc.ne']
  have hlim : Filter.Tendsto (fun t ↦ -(c⁻¹ * Real.exp (-(c * t)))) Filter.atTop (nhds 0) := by
    have h1 := Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ Real.exp_nonneg _) hlim

private lemma pure_pi_hockey_and_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {P₀ Q₀ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (Q₀ i)]
    {ε : ℝ} (hε : 0 < ε) (h : ∀ i, IsApproxIndistinguishable ε 0 (P₀ i) (Q₀ i)) :
    let N := Fintype.card ι
    let L : (∀ i, X i) → ℝ := fun y ↦ ∑ i : ι, llr (P₀ i) (Q₀ i) (y i)
    let μ₀ := (N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))
    let σ := Real.sqrt ((N : ℝ) * ε ^ 2)
    Measurable L ∧ Integrable L (Measure.pi P₀) ∧
      (∀ ε' : ℝ, Integrable (fun y ↦ 1 - Real.exp (ε' - L y)) (Measure.pi P₀)) ∧
      (∀ (ε' : ℝ) {S : Set (∀ i, X i)}, MeasurableSet S →
        (Measure.pi P₀).real S - Real.exp ε' * (Measure.pi Q₀).real S ≤
          ∫ y, ({y | ε' < L y}.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Measure.pi P₀) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        (Measure.pi P₀).real {y | μ₀ + s < L y} ≤ Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
  intro N L μ₀ σ
  let Pbar : Measure (∀ i, X i) := Measure.pi P₀
  let Qbar : Measure (∀ i, X i) := Measure.pi Q₀
  have hL_meas : Measurable L := Finset.measurable_sum Finset.univ fun i _ ↦
    ((P₀ i).measurable_rnDeriv (Q₀ i)).ennreal_toReal.log.comp (measurable_pi_apply i)
  have hcoord_ae : ∀ᵐ y ∂Pbar, ∀ i : ι, |llr (P₀ i) (Q₀ i) (y i)| ≤ ε ∧
      (Q₀ i).rnDeriv (P₀ i) (y i) = ENNReal.ofReal (Real.exp (-llr (P₀ i) (Q₀ i) (y i))) := by
    rw [ae_all_iff]; intro i
    have hi_ae : ∀ᵐ x ∂P₀ i, |llr (P₀ i) (Q₀ i) x| ≤ ε ∧
        (Q₀ i).rnDeriv (P₀ i) x = ENNReal.ofReal (Real.exp (-llr (P₀ i) (Q₀ i) x)) := by
      filter_upwards [(h i).ae_abs_llr_le, (h i).ae_toReal_rnDeriv_mem_Icc,
        Measure.inv_rnDeriv' (h i).absolutelyContinuous,
        (h i).ae_rnDeriv_le_exp] with x habs ⟨hlow, _⟩ hinv htop
      refine ⟨habs, ?_⟩
      have hr_pos : 0 < ((P₀ i).rnDeriv (Q₀ i) x).toReal := lt_of_lt_of_le (Real.exp_pos (-ε)) hlow
      have hne_top : (P₀ i).rnDeriv (Q₀ i) x ≠ ⊤ :=
        (lt_of_le_of_lt htop ENNReal.ofReal_lt_top).ne
      rw [Pi.inv_apply] at hinv
      rw [← inv_inv ((Q₀ i).rnDeriv (P₀ i) x), hinv, llr_def, Real.exp_neg, Real.exp_log hr_pos,
        ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_toReal hne_top]
    exact (Measure.quasiMeasurePreserving_eval P₀ i).ae hi_ae
  have hL_bdd : ∀ᵐ y ∂Pbar, |L y| ≤ (N : ℝ) * ε := by
    filter_upwards [hcoord_ae] with y hy
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ (hy i).1).trans_eq (by simp [N]))
  have hL_int : Integrable L Pbar := by
    refine Integrable.mono' (integrable_const ((N : ℝ) * ε)) hL_meas.aestronglyMeasurable ?_
    filter_upwards [hL_bdd] with y hy using by rwa [Real.norm_eq_abs]
  have hQbar_eq : Qbar = Pbar.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-L y))) := by
    have hQi : ∀ i : ι, (P₀ i).withDensity ((Q₀ i).rnDeriv (P₀ i)) = Q₀ i :=
      fun i ↦ Measure.withDensity_rnDeriv_eq (Q₀ i) (P₀ i) (h i).symm.absolutelyContinuous
    have _ : ∀ i : ι, SigmaFinite ((P₀ i).withDensity ((Q₀ i).rnDeriv (P₀ i))) :=
      fun i ↦ by rw [hQi i]; infer_instance
    calc Qbar = Measure.pi (fun i ↦ (P₀ i).withDensity ((Q₀ i).rnDeriv (P₀ i))) := by
          simp_rw [hQi]; rfl
      _ = Pbar.withDensity (fun y ↦ ∏ i : ι, (Q₀ i).rnDeriv (P₀ i) (y i)) :=
          TauCeti.pi_withDensity P₀ fun i ↦ (Q₀ i).measurable_rnDeriv (P₀ i)
      _ = Pbar.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-L y))) := by
          refine withDensity_congr_ae ?_
          filter_upwards [hcoord_ae] with y hy
          calc (∏ i : ι, (Q₀ i).rnDeriv (P₀ i) (y i))
              = ∏ i : ι, ENNReal.ofReal (Real.exp (-llr (P₀ i) (Q₀ i) (y i))) :=
                Finset.prod_congr rfl fun i _ ↦ (hy i).2
            _ = ENNReal.ofReal (∏ i : ι, Real.exp (-llr (P₀ i) (Q₀ i) (y i))) :=
                (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _).symm
            _ = ENNReal.ofReal (Real.exp (-L y)) := by
                rw [← Real.exp_sum]; simp [L, Finset.sum_neg_distrib]
  have hexp_negL_int : Integrable (fun y ↦ Real.exp (-L y)) Pbar := by
    refine Integrable.mono' (integrable_const (Real.exp ((N : ℝ) * ε)))
      (hL_meas.neg.exp).aestronglyMeasurable ?_
    filter_upwards [hL_bdd] with y hy
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [abs_le.mp hy])
  have hbase_int : ∀ ε' : ℝ, Integrable (fun y ↦ 1 - Real.exp (ε' - L y)) Pbar := fun ε' ↦ by
    refine (integrable_const 1).sub ((hexp_negL_int.const_mul (Real.exp ε')).congr ?_)
    exact Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [← Real.exp_add]; ring_nf
  have hhockey : ∀ (ε' : ℝ) {S : Set (∀ i, X i)}, MeasurableSet S →
      Pbar.real S - Real.exp ε' * Qbar.real S ≤
        ∫ y, ({y | ε' < L y}.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Pbar := by
    intro ε' S hS
    have hQ_S : Qbar.real S = ∫ y in S, Real.exp (-L y) ∂Pbar := by
      rw [hQbar_eq, measureReal_def, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hexp_negL_int.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ Real.exp_nonneg _)]
    have hP_S : Pbar.real S = ∫ _y in S, (1 : ℝ) ∂Pbar := by simp
    have hLHS : Pbar.real S - Real.exp ε' * Qbar.real S =
        ∫ y, (S.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Pbar := by
      rw [hP_S, hQ_S, ← integral_const_mul,
        ← integral_sub (integrable_const (1 : ℝ)).integrableOn
          (hexp_negL_int.const_mul _).integrableOn, ← integral_indicator hS]
      exact congrArg (fun f ↦ ∫ y, S.indicator f y ∂Pbar)
        (funext fun y ↦ by rw [← Real.exp_add]; ring_nf)
    rw [hLHS]
    refine integral_mono ((hbase_int ε').indicator hS)
      ((hbase_int ε').indicator (measurableSet_lt measurable_const hL_meas)) fun y ↦ ?_
    by_cases hyE : y ∈ {y | ε' < L y}
    · have hlt : ε' < L y := hyE
      have hnn : 0 ≤ 1 - Real.exp (ε' - L y) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      rw [Set.indicator_of_mem hyE]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
      · rw [Set.indicator_of_notMem hyS]; exact hnn
    · have hle : L y ≤ ε' := not_lt.mp hyE
      rw [Set.indicator_of_notMem hyE]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
        linarith [Real.one_le_exp (show 0 ≤ ε' - L y by linarith)]
      · rw [Set.indicator_of_notMem hyS]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_sq : σ ^ 2 = (N : ℝ) * ε ^ 2 := Real.sq_sqrt (by positivity)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hmgf_prod : ∀ {t : ℝ}, 0 ≤ t →
      (∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar) ≤ Real.exp (t ^ 2 * σ ^ 2 / 2) := by
    intro t ht
    let μ_step : ℝ := ε * ((Real.exp ε - 1) / (Real.exp ε + 1))
    have hprod_eq : (fun y ↦ Real.exp (t * (L y - μ₀))) =
        fun y ↦ ∏ i : ι, Real.exp (t * (llr (P₀ i) (Q₀ i) (y i) - μ_step)) := by
      ext y; rw [← Real.exp_sum]; congr 1
      simp only [L, μ₀, μ_step, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod
      (fun i x ↦ Real.exp (t * (llr (P₀ i) (Q₀ i) x - μ_step)))]
    have hcoord_le : ∀ i : ι,
        (∫ x, Real.exp (t * (llr (P₀ i) (Q₀ i) x - μ_step)) ∂P₀ i) ≤
          Real.exp (t ^ 2 * ε ^ 2 / 2) := fun i ↦ by
      have hsplit : (fun x ↦ Real.exp (t * (llr (P₀ i) (Q₀ i) x - μ_step))) =
          fun x ↦ Real.exp (-(t * μ_step)) * Real.exp (t * llr (P₀ i) (Q₀ i) x) := by
        ext x; rw [← Real.exp_add]; ring_nf
      rw [hsplit, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left ((h i).mgf_llr_le hε.le ht)
        (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]; congr 1; dsimp [μ_step]; ring
    calc (∏ i : ι, ∫ x, Real.exp (t * (llr (P₀ i) (Q₀ i) x - μ_step)) ∂P₀ i)
          ≤ ∏ _i : ι, Real.exp (t ^ 2 * ε ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord_le i
      _ = (Real.exp (t ^ 2 * ε ^ 2 / 2)) ^ N := by simp [N]
      _ = Real.exp (t ^ 2 * σ ^ 2 / 2) := by rw [← exp_natCast_mul, hσ_sq]; congr 1; ring
  have htail : ∀ {s : ℝ}, 0 ≤ s →
      Pbar.real {y | μ₀ + s < L y} ≤ Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
    intro s hs
    set t : ℝ := s / σ ^ 2
    have ht : 0 ≤ t := div_nonneg hs (sq_nonneg σ)
    let E_tail : Set (∀ i, X i) := {y | μ₀ + s < L y}
    have hE_meas : MeasurableSet E_tail := measurableSet_lt measurable_const hL_meas
    have hexp_int : Integrable (fun y ↦ Real.exp (t * (L y - μ₀))) Pbar := by
      refine Integrable.mono' (integrable_const (Real.exp (t * ((N : ℝ) * ε + |μ₀|))))
        (((hL_meas.sub measurable_const).const_mul t).exp).aestronglyMeasurable ?_
      filter_upwards [hL_bdd] with y hy
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [abs_le.mp hy, le_abs_self μ₀, neg_le_abs μ₀]) ht)
    have hmarkov : Real.exp (t * s) * Pbar.real E_tail ≤ ∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar :=
      calc Real.exp (t * s) * Pbar.real E_tail = ∫ _y in E_tail, Real.exp (t * s) ∂Pbar := by
            simp [mul_comm]
        _ ≤ ∫ y in E_tail, Real.exp (t * (L y - μ₀)) ∂Pbar :=
            setIntegral_mono_on (integrable_const _).integrableOn hexp_int.integrableOn hE_meas
              fun y (hy : μ₀ + s < L y) ↦
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
        _ ≤ ∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar :=
            setIntegral_le_integral hexp_int (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf_prod ht))
      (Real.exp_nonneg (-(t * s)))
    calc Pbar.real E_tail = Real.exp (-(t * s)) * (Real.exp (t * s) * Pbar.real E_tail) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(t * s)) * Real.exp (t ^ 2 * σ ^ 2 / 2) := hmul
      _ = Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; dsimp [t]
          field_simp [(sq_pos_of_pos hσ_pos).ne']; ring
  exact ⟨hL_meas, hL_int, hbase_int, hhockey, htail⟩

private lemma pure_pi_le_branch2_and_branch3 {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {P₀ Q₀ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (Q₀ i)]
    {ε δTilde : ℝ} (hε : 0 < ε) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (h : ∀ i, IsApproxIndistinguishable ε 0 (P₀ i) (Q₀ i)) :
    let N := Fintype.card ι
    let μ₀ := (N : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))
    let ε₂ := μ₀ + ε * Real.sqrt (2 * (N : ℝ) *
      Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε ^ 2) / δTilde))
    let ε₃ := μ₀ + ε * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde))
    ∀ S : Set (∀ i, X i), MeasurableSet S →
      (Measure.pi P₀).real S ≤ Real.exp ε₂ * (Measure.pi Q₀).real S + δTilde ∧
      (Measure.pi P₀).real S ≤ Real.exp ε₃ * (Measure.pi Q₀).real S + δTilde := by
  intro N μ₀ ε₂ ε₃
  obtain ⟨hL_meas, hL_int, hbase_int, hhockey, htail⟩ := pure_pi_hockey_and_tail hε h
  let Pbar : Measure (∀ i, X i) := Measure.pi P₀
  let L : (∀ i, X i) → ℝ := fun y ↦ ∑ i : ι, llr (P₀ i) (Q₀ i) (y i)
  let σ : ℝ := Real.sqrt ((N : ℝ) * ε ^ 2)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ_pos).ne'
  have hsqrt_rewrite : ∀ {B : ℝ}, 0 ≤ B →
      ε * Real.sqrt (2 * (N : ℝ) * B) = σ * Real.sqrt (2 * B) := fun {B} hB ↦ by
    dsimp [σ]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hε.le, ← Real.sqrt_mul (sq_nonneg ε),
      Real.sq_sqrt (sq_nonneg ε), show ε ^ 2 * (2 * ↑N * B) = ↑N * ε ^ 2 * (2 * B) by ring]
  intro S hS; refine ⟨?_, ?_⟩
  · have hlog2_gt_one : 1 < Real.log (Real.exp 1 + σ / δTilde) := by
      have hexp_lt : Real.exp 1 < Real.exp 1 + σ / δTilde := by linarith [div_pos hσ_pos hδT₀]
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
    set B₂ : ℝ := 2 * Real.log (Real.exp 1 + σ / δTilde)
    have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; linarith
    set s₂ : ℝ := σ * Real.sqrt B₂
    have hε₂_eq : ε₂ = μ₀ + s₂ := by dsimp [ε₂, s₂, B₂, σ]; rw [hsqrt_rewrite (by linarith)]
    have hs₂_gt_σ : σ < s₂ := by
      have hsqrt_gt : 1 < Real.sqrt B₂ := by rw [Real.lt_sqrt zero_le_one]; dsimp [B₂]; linarith
      simpa using mul_lt_mul_of_pos_left hsqrt_gt hσ_pos
    have hs₂_pos : 0 < s₂ := hσ_pos.trans hs₂_gt_σ
    let f₂ : (∀ i, X i) → ℝ := fun y ↦ max 0 (L y - ε₂)
    have hf₂_int : Integrable f₂ Pbar := (integrable_const 0).sup (hL_int.sub (integrable_const ε₂))
    have h_ind_le : ∀ y,
        ({y | ε₂ < L y}.indicator fun y ↦ 1 - Real.exp (ε₂ - L y)) y ≤ f₂ y := fun y ↦ by
      by_cases hy : y ∈ {y | ε₂ < L y}
      · rw [Set.indicator_of_mem hy]
        exact le_max_of_le_right (by linarith [Real.add_one_le_exp (ε₂ - L y)])
      · rw [Set.indicator_of_notMem hy]; exact le_max_left 0 _
    have hlayer : ∫ y, f₂ y ∂Pbar =
        ∫ t in Set.Ioi (0 : ℝ), Pbar.real {y | μ₀ + (s₂ + t) < L y} := by
      rw [hf₂_int.integral_eq_integral_meas_lt
        (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      congr 1; ext y; simp only [Set.mem_ofPred_eq, f₂, lt_max_iff, hε₂_eq]
      exact ⟨fun h ↦ by rcases h with h0 | hlt <;> linarith, fun hlt ↦ Or.inr (by linarith)⟩
    have hrate_pos : 0 < s₂ / σ ^ 2 := div_pos hs₂_pos (sq_pos_of_pos hσ_pos)
    have htail_dom : ∀ {t : ℝ}, 0 < t → Pbar.real {y | μ₀ + (s₂ + t) < L y} ≤
        Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(s₂ / σ ^ 2 * t)) := fun {t} ht ↦ by
      refine (htail (by linarith)).trans ?_; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h2σ : 0 < 2 * σ ^ 2 := by positivity
      refine (div_le_div_of_nonneg_right (show -(s₂ + t) ^ 2 ≤ -(s₂ ^ 2 + 2 * s₂ * t)
        by nlinarith [sq_nonneg t]) h2σ.le).trans_eq ?_; field_simp [hσ2_ne]; ring
    have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(s₂ / σ ^ 2 * t))) (Set.Ioi 0) volume := by
      have hval := integral_exp_neg_mul_Ioi hrate_pos
      have hint_base : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₂ / σ ^ 2 * t)))
          (Set.Ioi 0) volume := by
        by_contra hnot; rw [integral_undef hnot] at hval
        exact inv_ne_zero hrate_pos.ne' hval.symm
      exact hint_base.const_mul _
    have hanti : Antitone (fun t : ℝ ↦ Pbar {y | μ₀ + (s₂ + t) < L y}) :=
      fun a b hab ↦ measure_mono fun y (hy : μ₀ + (s₂ + b) < L y) ↦
        (show μ₀ + (s₂ + a) < L y by linarith)
    have hmeas_tail : IntegrableOn (fun t : ℝ ↦ Pbar.real {y | μ₀ + (s₂ + t) < L y})
        (Set.Ioi 0) volume := by
      refine hdom_int.mono' hanti.measurable.ennreal_toReal.aestronglyMeasurable ?_
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail_dom ht
    have hmono := setIntegral_mono_on hmeas_tail hdom_int measurableSet_Ioi fun _ ht ↦ htail_dom ht
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hrate_pos, inv_div] at hmono
    have hexp_s₂ : Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) = (Real.exp 1 + σ / δTilde)⁻¹ := by
      have hs₂_sq : s₂ ^ 2 / (2 * σ ^ 2) = Real.log (Real.exp 1 + σ / δTilde) := by
        calc (σ * Real.sqrt B₂) ^ 2 / (2 * σ ^ 2) = σ ^ 2 * B₂ / (2 * σ ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hB₂_nn]
          _ = B₂ / 2 := by field_simp [hσ2_ne]
          _ = Real.log (Real.exp 1 + σ / δTilde) := by dsimp [B₂]; ring
      rw [neg_div, hs₂_sq, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hexp_s₂] at hmono
    have hint_bound : (∫ t in Set.Ioi (0 : ℝ), Pbar.real {y | μ₀ + (s₂ + t) < L y}) ≤ δTilde := by
      refine hmono.trans ?_
      have h1 : (Real.exp 1 + σ / δTilde)⁻¹ ≤ (σ / δTilde)⁻¹ :=
        inv_anti₀ (div_pos hσ_pos hδT₀) (by linarith [Real.exp_pos 1])
      have h2 : σ ^ 2 / s₂ ≤ σ := by
        rw [div_le_iff₀ hs₂_pos, sq]; exact mul_le_mul_of_nonneg_left hs₂_gt_σ.le hσ_pos.le
      calc (Real.exp 1 + σ / δTilde)⁻¹ * (σ ^ 2 / s₂) ≤ (σ / δTilde)⁻¹ * σ :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = δTilde := by rw [inv_div, div_mul_cancel₀ _ hσ_pos.ne']
    have hstep := (hhockey ε₂ hS).trans
      (integral_mono ((hbase_int ε₂).indicator (measurableSet_lt measurable_const hL_meas))
        hf₂_int h_ind_le)
    rw [hlayer] at hstep; linarith [hstep.trans hint_bound]
  · have hlog3_pos : 0 < Real.log (1 / δTilde) := Real.log_pos ((one_lt_div hδT₀).mpr hδT₁)
    set B₃ : ℝ := 2 * Real.log (1 / δTilde)
    have hB₃_nn : 0 ≤ B₃ := by dsimp [B₃]; linarith
    set s₃ : ℝ := σ * Real.sqrt B₃
    have hε₃_eq : ε₃ = μ₀ + s₃ := by dsimp [ε₃, s₃, B₃, σ]; rw [hsqrt_rewrite hlog3_pos.le]
    have hs₃_nn : 0 ≤ s₃ := by positivity
    have h_ind_le_one : ∀ y,
        ({y | ε₃ < L y}.indicator fun y ↦ 1 - Real.exp (ε₃ - L y)) y ≤
          ({y | ε₃ < L y}.indicator fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ {y | ε₃ < L y}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; linarith [Real.exp_pos (ε₃ - L y)]
      · simp [hy]
    have hE₃_meas : MeasurableSet {y | ε₃ < L y} := measurableSet_lt measurable_const hL_meas
    have hstep := (hhockey ε₃ hS).trans
      (integral_mono ((hbase_int ε₃).indicator hE₃_meas)
        ((integrable_const (1 : ℝ)).indicator hE₃_meas) h_ind_le_one)
    have hind_eval : (∫ y, ({y | ε₃ < L y}.indicator fun _ ↦ (1 : ℝ)) y ∂Pbar) =
        Pbar.real {y | μ₀ + s₃ < L y} := by
      rw [integral_indicator_const _ hE₃_meas, smul_eq_mul, mul_one, hε₃_eq]
    rw [hind_eval] at hstep
    have hexp_s₃ : Real.exp (-s₃ ^ 2 / (2 * σ ^ 2)) = δTilde := by
      have hs₃_sq : s₃ ^ 2 / (2 * σ ^ 2) = Real.log (1 / δTilde) := by
        calc (σ * Real.sqrt B₃) ^ 2 / (2 * σ ^ 2) = σ ^ 2 * B₃ / (2 * σ ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hB₃_nn]
          _ = B₃ / 2 := by field_simp [hσ2_ne]
          _ = Real.log (1 / δTilde) := by dsimp [B₃]; ring
      rw [neg_div, hs₃_sq, Real.exp_neg, Real.exp_log (div_pos one_pos hδT₀), one_div, inv_inv]
    linarith [hstep.trans ((htail hs₃_nn).trans_eq hexp_s₃)]

private lemma pure_fintype_pi_kov {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {P₀ Q₀ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (Q₀ i)]
    {ε δTilde : ℝ} (hε : 0 ≤ ε) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (h : ∀ i, IsApproxIndistinguishable ε 0 (P₀ i) (Q₀ i)) :
    IsApproxIndistinguishable (kovCompositionEps (Fintype.card ι) ε δTilde) δTilde
      (Measure.pi P₀) (Measure.pi Q₀) := by
  by_cases hι : Nonempty ι
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hzero : kovCompositionEps (Fintype.card ι) 0 δTilde = 0 := by
        simp [kovCompositionEps_apply]
      rw [hzero]
      have h0 := IsApproxIndistinguishable.pi h
      rw [Finset.sum_const_zero] at h0; exact h0.mono le_rfl hδT₀.le
    · have hbranch1 : IsApproxIndistinguishable ((Fintype.card ι : ℝ) * ε) δTilde
          (Measure.pi P₀) (Measure.pi Q₀) := by
        have hpi := IsApproxIndistinguishable.pi h
        have hsum : (∑ _i : ι, ε) = (Fintype.card ι : ℝ) * ε := by simp
        rw [hsum] at hpi; exact hpi.mono le_rfl hδT₀.le
      have hfwd := @pure_pi_le_branch2_and_branch3 ι _ hι X _ P₀ Q₀ _ _ ε δTilde
        hε_pos hδT₀ hδT₁ h
      have hbwd := @pure_pi_le_branch2_and_branch3 ι _ hι X _ Q₀ P₀ _ _ ε δTilde
        hε_pos hδT₀ hδT₁ fun i ↦ (h i).symm
      have hbranch2 : IsApproxIndistinguishable
          ((Fintype.card ι : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
            ε * Real.sqrt (2 * (Fintype.card ι : ℝ) *
              Real.log (Real.exp 1 + Real.sqrt ((Fintype.card ι : ℝ) * ε ^ 2) / δTilde)))
          δTilde (Measure.pi P₀) (Measure.pi Q₀) := by
        rw [isApproxIndistinguishable_iff_forall]
        exact fun S hS ↦
          (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨(hfwd S hS).1, (hbwd S hS).1⟩
      have hbranch3 : IsApproxIndistinguishable
          ((Fintype.card ι : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
            ε * Real.sqrt (2 * (Fintype.card ι : ℝ) * Real.log (1 / δTilde)))
          δTilde (Measure.pi P₀) (Measure.pi Q₀) := by
        rw [isApproxIndistinguishable_iff_forall]
        exact fun S hS ↦
          (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨(hfwd S hS).2, (hbwd S hS).2⟩
      rw [kovCompositionEps_apply]; exact hbranch1.min_left (hbranch2.min_left hbranch3)
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hcard, kovCompositionEps_zero_left]
    have h0 : IsApproxIndistinguishable (∑ _i : ι, (0 : ℝ)) 0
        (Measure.pi P₀) (Measure.pi Q₀) := IsApproxIndistinguishable.pi fun i ↦ hempty.elim i
    rw [Finset.sum_const_zero] at h0; exact h0.mono le_rfl hδT₀.le

private lemma approxIndistinguishable_of_smul_le {Y : Type*} [MeasurableSpace Y]
    {P₀ Q₀ P Q : Measure Y}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε' δTilde c : ℝ} (hc₀ : 0 ≤ c)
    (hP : ENNReal.ofReal c • P₀ ≤ P) (hQ : ENNReal.ofReal c • Q₀ ≤ Q)
    (h0 : IsApproxIndistinguishable ε' δTilde P₀ Q₀) :
    IsApproxIndistinguishable ε' (1 - c * (1 - δTilde)) P Q := by
  have hlower : ∀ {M₀ M : Measure Y} [IsProbabilityMeasure M],
      ENNReal.ofReal c • M₀ ≤ M → ∀ A : Set Y, c * M₀.real A ≤ M.real A :=
    fun {_ M} _ hle A ↦ by
      simpa [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀,
        ← measureReal_def] using ENNReal.toReal_mono (measure_ne_top M A) (hle A)
  rw [isApproxIndistinguishable_iff_forall]; intro S hS
  have hlowP := hlower hP S; have hlowPc := hlower hP Sᶜ
  have hlowQ := hlower hQ S; have hlowQc := hlower hQ Sᶜ
  rw [measureReal_compl hS, probReal_univ, measureReal_compl hS, probReal_univ] at hlowPc hlowQc
  have hupP : P.real S ≤ (1 - c) + c * P₀.real S := by linarith
  have hupQ : Q.real S ≤ (1 - c) + c * Q₀.real S := by linarith
  rcases (approxIndistinguishableReal_iff _ _ _ _).mp (h0.approxIndistinguishableReal hS) with
    ⟨hPQ₀, hQP₀⟩
  have hexp_pos : 0 < Real.exp ε' := Real.exp_pos ε'
  rw [approxIndistinguishableReal_iff]; exact ⟨by nlinarith, by nlinarith⟩

/-- Kairouz--Oh--Viswanath optimal finite-product composition over an arbitrary `Fintype` index set
$\iota$ with heterogeneous measurable outcome spaces: if $P_i \approx_{\varepsilon, \delta} Q_i$
for every $i \in \iota$ ($\varepsilon \ge 0$, $\delta < 1$, $0 < \tilde{\delta} < 1$), then
$\bigotimes_{i \in \iota} P_i \approx_{\varepsilon_{\mathrm{KOV}}(|\iota|, \varepsilon,
\tilde{\delta}),\, \delta_{\mathrm{KOV}}(|\iota|, \delta, \tilde{\delta})}
\bigotimes_{i \in \iota} Q_i$. -/
theorem IsApproxIndistinguishable.fintype_pi_kov {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {P Q : ∀ i, Measure (Y i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ δTilde : ℝ} (hε : 0 ≤ ε) (hδ₁ : δ < 1) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (h : ∀ i, IsApproxIndistinguishable ε δ (P i) (Q i)) :
    IsApproxIndistinguishable
      (kovCompositionEps (Fintype.card ι) ε δTilde)
      (kovCompositionDelta (Fintype.card ι) δ δTilde)
      (Measure.pi P) (Measure.pi Q) := by
  have hexists := fun i ↦ (h i).exists_pure_decomposition hε hδ₁
  choose P₀ Q₀ R_P R_Q hP₀_prob hQ₀_prob hP₀Q₀ hP_eq hQ_eq _ _ using hexists
  have _ : ∀ i, IsProbabilityMeasure (P₀ i) := hP₀_prob
  have _ : ∀ i, IsProbabilityMeasure (Q₀ i) := hQ₀_prob
  have hP_dom : ∀ i, ENNReal.ofReal (1 - δ) • P₀ i ≤ P i := fun i ↦ by
    rw [hP_eq i]; exact Measure.le_add_right le_rfl
  have hQ_dom : ∀ i, ENNReal.ofReal (1 - δ) • Q₀ i ≤ Q i := fun i ↦ by
    rw [hQ_eq i]; exact Measure.le_add_right le_rfl
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁.le
  have hpi_P := smul_pow_pi_le h1δ_nn hP_dom
  have hpi_Q := smul_pow_pi_le h1δ_nn hQ_dom
  have hpure := pure_fintype_pi_kov hε hδT₀ hδT₁ hP₀Q₀
  rw [kovCompositionDelta_apply]
  exact approxIndistinguishable_of_smul_le (pow_nonneg h1δ_nn _) hpi_P hpi_Q hpure

/-- Kairouz--Oh--Viswanath optimal $N$-fold product composition on `Fin N` with heterogeneous
measurable outcome spaces: if $P_i \approx_{\varepsilon, \delta} Q_i$ for every $i : \mathrm{Fin}\,
N$ ($\varepsilon \ge 0$, $\delta < 1$, $0 < \tilde{\delta} < 1$), then
$\bigotimes_{i=0}^{N-1} P_i \approx_{\varepsilon_{\mathrm{KOV}}(N, \varepsilon, \tilde{\delta}),\,
\delta_{\mathrm{KOV}}(N, \delta, \tilde{\delta})} \bigotimes_{i=0}^{N-1} Q_i$. -/
theorem IsApproxIndistinguishable.pi_kov {N : ℕ}
    {Y : Fin N → Type*} [∀ i, MeasurableSpace (Y i)] {P Q : ∀ i, Measure (Y i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ δTilde : ℝ} (hε : 0 ≤ ε) (hδ₁ : δ < 1) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (h : ∀ i, IsApproxIndistinguishable ε δ (P i) (Q i)) :
    IsApproxIndistinguishable
      (kovCompositionEps N ε δTilde)
      (kovCompositionDelta N δ δTilde)
      (Measure.pi P) (Measure.pi Q) := by
  simpa [Fintype.card_fin] using
    IsApproxIndistinguishable.fintype_pi_kov hε hδ₁ hδT₀ hδT₁ h

/-- Independent finite-family composition of $(\varepsilon, \delta)$-differentially private
probability mechanisms over an arbitrary `Fintype` index set $\iota$. -/
theorem IsDifferentiallyPrivate.fintype_pi_kov {Z ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {n : ℕ}
    {A : (i : ι) → (Fin n → Z) → Measure (Y i)}
    (hProb : ∀ i S, IsProbabilityMeasure (A i S))
    {ε δ δTilde : ℝ} (hε : 0 ≤ ε) (hδ₁ : δ < 1) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (hDP : ∀ i, IsDifferentiallyPrivate (A i) ε δ) :
    IsDifferentiallyPrivate (fun S ↦ Measure.pi fun i ↦ A i S)
      (kovCompositionEps (Fintype.card ι) ε δTilde)
      (kovCompositionDelta (Fintype.card ι) δ δTilde) := by
  rw [isDifferentiallyPrivate_iff]; intro S S' hAdj
  have _ : ∀ i, IsProbabilityMeasure (A i S) := fun i ↦ hProb i S
  have _ : ∀ i, IsProbabilityMeasure (A i S') := fun i ↦ hProb i S'
  exact IsApproxIndistinguishable.fintype_pi_kov hε hδ₁ hδT₀ hδT₁
    fun i ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP i) S S' hAdj

/-- Independent $N$-fold composition of $(\varepsilon, \delta)$-differentially private probability
mechanisms on $Z^n$ with heterogeneous output spaces $(Y_i)_{i < N}$. -/
theorem IsDifferentiallyPrivate.pi_kov {Z : Type*} {N n : ℕ}
    {Y : Fin N → Type*} [∀ i, MeasurableSpace (Y i)]
    {A : (i : Fin N) → (Fin n → Z) → Measure (Y i)}
    (hProb : ∀ i S, IsProbabilityMeasure (A i S))
    {ε δ δTilde : ℝ} (hε : 0 ≤ ε) (hδ₁ : δ < 1) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (hDP : ∀ i, IsDifferentiallyPrivate (A i) ε δ) :
    IsDifferentiallyPrivate (fun S ↦ Measure.pi fun i ↦ A i S)
      (kovCompositionEps N ε δTilde)
      (kovCompositionDelta N δ δTilde) := by
  simpa [Fintype.card_fin] using
    IsDifferentiallyPrivate.fintype_pi_kov hProb hε hδ₁ hδT₀ hδT₁ hDP

end KOVProductComposition

/-! ### Boolean randomized response, non-vacuity, and sharpness witnesses -/

section RandomizedResponseSharpness

/-- Warner's Boolean randomized response distribution with parameter $\varepsilon \in \mathbb{R}$,
assigning mass $\frac{e^\varepsilon}{e^\varepsilon + 1}$ to the input bit $b$ and mass
$\frac{1}{e^\varepsilon + 1}$ to $\neg b$. -/
noncomputable def randomizedResponseBool (ε : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
    ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b)

/-- Unfolding formula for `InformationTheory.randomizedResponseBool`. -/
lemma randomizedResponseBool_def :
    randomizedResponseBool = fun (ε : ℝ) (b : Bool) ↦
      ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b) := by rfl

@[simp, grind =]
lemma randomizedResponseBool_apply (ε : ℝ) (b : Bool) :
    randomizedResponseBool ε b =
      ENNReal.ofReal (Real.exp ε / (Real.exp ε + 1)) • Measure.dirac b +
        ENNReal.ofReal (1 / (Real.exp ε + 1)) • Measure.dirac (!b) := by rfl

/-- For every $\varepsilon \in \mathbb{R}$ and $b \in \mathrm{Bool}$,
`randomizedResponseBool ε b` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_randomizedResponseBool (ε : ℝ) (b : Bool) :
    IsProbabilityMeasure (randomizedResponseBool ε b) := by
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hp₀ : 0 ≤ Real.exp ε / (Real.exp ε + 1) := div_nonneg (Real.exp_nonneg ε) hden.le
  have hq₀ : 0 ≤ 1 / (Real.exp ε + 1) := div_nonneg zero_le_one hden.le
  have hsum : Real.exp ε / (Real.exp ε + 1) + 1 / (Real.exp ε + 1) = 1 := by
    rw [← add_div, div_self hden.ne']
  refine ⟨?_⟩; rw [randomizedResponseBool_apply]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp₀ hq₀, hsum, ENNReal.ofReal_one]

private lemma randomizedResponseBool_real_singleton (ε : ℝ) (b x : Bool) :
    (randomizedResponseBool ε b).real {x} =
      if x = b then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) := by
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  rw [randomizedResponseBool_apply, measureReal_add_ofReal_smul _ _
    (div_nonneg (Real.exp_nonneg ε) hden.le) (div_nonneg zero_le_one hden.le)]
  cases b <;> cases x <;> simp

/-- For $\varepsilon \ge 0$, Boolean randomized response on `true` and `false` is
$(\varepsilon, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_randomizedResponseBool {ε : ℝ} (hε : 0 ≤ ε) (b₁ b₂ : Bool) :
    IsApproxIndistinguishable ε 0 (randomizedResponseBool ε b₁) (randomizedResponseBool ε b₂) := by
  by_cases hbb : b₁ = b₂
  · subst hbb; exact isApproxIndistinguishable_refl _ hε le_rfl
  · rw [isApproxIndistinguishable_iff_forall]; intro E _
    have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    have hp₀ : 0 ≤ Real.exp ε / (Real.exp ε + 1) := div_nonneg (Real.exp_nonneg ε) hden.le
    have hq₀ : 0 ≤ 1 / (Real.exp ε + 1) := div_nonneg zero_le_one hden.le
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hexp2 : 1 ≤ Real.exp ε * Real.exp ε := one_le_mul_of_one_le_of_one_le hexp hexp
    have h₁ : 0 ≤ (Measure.dirac true).real E := measureReal_nonneg
    have h₂ : 0 ≤ (Measure.dirac false).real E := measureReal_nonneg
    have hle1 : Real.exp ε / (Real.exp ε + 1) = Real.exp ε * (1 / (Real.exp ε + 1)) := by ring
    have hle2 : 1 / (Real.exp ε + 1) ≤ Real.exp ε * (Real.exp ε / (Real.exp ε + 1)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hexp2 hden.le
    rw [randomizedResponseBool_apply, randomizedResponseBool_apply,
      measureReal_add_ofReal_smul _ _ hp₀ hq₀, measureReal_add_ofReal_smul _ _ hp₀ hq₀,
      approxIndistinguishableReal_iff, add_zero, add_zero]
    cases b₁ <;> cases b₂ <;> simp at hbb <;> simp only [Bool.not_true, Bool.not_false] <;>
      exact ⟨by nlinarith, by nlinarith⟩

/-- First-coordinate Boolean randomized response on $Z^n = \mathrm{Bool}^{n+1}$ is
$(\varepsilon, 0)$-differentially private for every $\varepsilon \ge 0$. -/
theorem isDifferentiallyPrivate_randomizedResponseBool {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate
      (fun (S : Fin (n + 1) → Bool) ↦ randomizedResponseBool ε (S 0)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  exact fun S S' _ ↦ isApproxIndistinguishable_randomizedResponseBool hε (S 0) (S' 0)

/-- Exactness of Poisson subsampling amplification at $\delta = 0$: for $\varepsilon > 0$,
$\gamma \in (0, 1]$, and any $\varepsilon' < \ln(1 + \gamma(e^\varepsilon - 1))$, the $\gamma$-mixed
randomized response law $(1 - \gamma) P_0 + \gamma P_1$ fails $(\varepsilon', 0)$
indistinguishability against $P_0 = \mathrm{randomizedResponseBool}\,\varepsilon\,\mathrm{false}$.
-/
theorem not_isApproxIndistinguishable_subsampled_lt {γ ε ε' : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) (hε' : ε' < subsampledApproxDPEps γ ε) :
    ¬ IsApproxIndistinguishable ε' 0
      (ENNReal.ofReal (1 - γ) • randomizedResponseBool ε false +
        ENNReal.ofReal γ • randomizedResponseBool ε true)
      (randomizedResponseBool ε false) := by
  intro h; have htrue := (h.approxIndistinguishableReal (MeasurableSet.singleton true)).1
  rw [measureReal_add_ofReal_smul _ _ (sub_nonneg.mpr hγ₁) hγ₀.le,
    randomizedResponseBool_real_singleton, randomizedResponseBool_real_singleton, add_zero] at htrue
  simp only [reduceCtorEq, ↓reduceIte] at htrue
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hq_pos : 0 < 1 / (Real.exp ε + 1) := div_pos one_pos hden
  have hmix_eq : (1 - γ) * (1 / (Real.exp ε + 1)) + γ * (Real.exp ε / (Real.exp ε + 1)) =
      (1 + γ * (Real.exp ε - 1)) * (1 / (Real.exp ε + 1)) := by ring
  rw [hmix_eq] at htrue
  have hc_le : 1 + γ * (Real.exp ε - 1) ≤ Real.exp ε' := le_of_mul_le_mul_right htrue hq_pos
  have hc_pos : 0 < 1 + γ * (Real.exp ε - 1) := by nlinarith [Real.one_lt_exp_iff.mpr hε]
  have hlog_le : subsampledApproxDPEps γ ε ≤ ε' := by
    rw [subsampledApproxDPEps_apply]
    exact (Real.log_le_log hc_pos hc_le).trans_eq (Real.log_exp ε')
  linarith

/-- Concrete non-asymptotic numerical witness: at $N = 100$, $\varepsilon = 1$, and
$\tilde{\delta} = e^{-2}$, the Kairouz--Oh--Viswanath composed privacy budget satisfies
$\varepsilon_{\mathrm{KOV}}(100, 1, e^{-2}) < 70 < 100$. -/
theorem kovCompositionEps_hundred_lt : kovCompositionEps 100 1 (Real.exp (-2)) < 70 := by
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hden : 0 < Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
  have hfrac : (Real.exp 1 - 1) / (Real.exp 1 + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden two_pos]; linarith
  have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hsqrt : Real.sqrt (2 * (100 : ℝ) * 2) = 20 := by
    rw [show (2 * (100 : ℝ) * 2) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbranch3 : (100 : ℝ) * 1 * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) +
      1 * Real.sqrt (2 * (100 : ℝ) * Real.log (1 / Real.exp (-2))) < 70 := by
    rw [hlog, hsqrt]; linarith
  rw [kovCompositionEps_apply]; exact min_lt_iff.mpr (Or.inr (min_lt_iff.mpr (Or.inr hbranch3)))

/-- Concrete $100$-fold composition witness on Boolean randomized response: composing $100$
independent $(1, 0)$-DP randomized response mechanisms achieves
$(\varepsilon_{\mathrm{KOV}}(100, 1, e^{-2}), e^{-2})$-indistinguishability with
$\varepsilon_{\mathrm{KOV}}(100, 1, e^{-2}) < 70 < 100$. -/
theorem isApproxIndistinguishable_pi_randomizedResponseBool_hundred :
    IsApproxIndistinguishable (kovCompositionEps 100 1 (Real.exp (-2))) (Real.exp (-2))
      (Measure.pi fun (_ : Fin 100) ↦ randomizedResponseBool 1 true)
      (Measure.pi fun (_ : Fin 100) ↦ randomizedResponseBool 1 false) := by
  have hkov := IsApproxIndistinguishable.pi_kov (N := 100) (ε := 1) (δ := 0)
    (δTilde := Real.exp (-2)) zero_le_one zero_lt_one (Real.exp_pos (-2))
    (Real.exp_lt_one_iff.mpr (by norm_num))
    fun _ ↦ isApproxIndistinguishable_randomizedResponseBool zero_le_one true false
  rwa [kovCompositionDelta_zero_delta] at hkov

/-- Non-degeneracy witness: for every $N \ge 1$ and $\varepsilon > 0$, the $N$-fold product of
Boolean randomized response on `true` versus `false` is not $(0, 0)$-indistinguishable. -/
theorem not_isApproxIndistinguishable_pi_randomizedResponseBool_zero_zero
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsApproxIndistinguishable 0 0
      (Measure.pi fun (_ : Fin N) ↦ randomizedResponseBool ε true)
      (Measure.pi fun (_ : Fin N) ↦ randomizedResponseBool ε false) := by
  intro h0
  let S : Set (Fin N → Bool) := Set.pi Set.univ fun _ ↦ ({true} : Set Bool)
  have hpi := congrArg (fun μ : Measure (Fin N → Bool) ↦ (μ S).toReal) h0.eq_of_zero_zero
  rw [Measure.pi_pi, Measure.pi_pi, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_pow, ← measureReal_def,
    ← measureReal_def] at hpi
  have hreal : (randomizedResponseBool ε true).real {true} =
      (randomizedResponseBool ε false).real {true} :=
    (pow_left_inj₀ measureReal_nonneg measureReal_nonneg hN.ne').mp hpi
  rw [randomizedResponseBool_real_singleton, randomizedResponseBool_real_singleton] at hreal
  simp only [↓reduceIte, Bool.true_eq_false] at hreal
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  linarith [Real.one_lt_exp_iff.mpr hε, (div_left_inj₀ hden.ne').mp hreal]

end RandomizedResponseSharpness

end InformationTheory
