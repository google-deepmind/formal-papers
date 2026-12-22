module

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.Convex.FiniteMean

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Score Function, Fisher Information, and Cramér–Rao Efficiency for Exponential Laws

Parametric score and Fisher information for the rate-parametrized exponential distribution family
$\theta \mapsto \mathrm{expMeasure}(\theta)$ ($\theta > 0$) on $\mathbb{R}$, together with i.i.d.
product Fisher information $I_n(\theta) = n\,\theta^{-2}$ and exact Cramér–Rao efficiency of
the sample mean (`TauCeti.finiteMean ℝ`) for estimating the scale parameter
$\psi(\theta) = \theta^{-1}$.

## Main declarations

- `InformationTheory.expScoreFun`, `InformationTheory.expScore`: pointwise and
  $L^2(\mathrm{expMeasure}(\theta))$ score function $x \mapsto \theta^{-1} - x$ for the
  rate-parametrized exponential law.
- `InformationTheory.hasScoreAt_expMeasure`: quadratic-mean differentiability of
  $\theta \mapsto \mathrm{expMeasure}(\theta)$ at every $\theta > 0$.
- `InformationTheory.fisherInfo_expMeasure`, `InformationTheory.toReal_fisherInfo_expMeasure`:
  single-observation Fisher information $I(\theta) = \theta^{-2}$ for $\theta > 0$.
- `InformationTheory.fisherInfo_pi_expMeasure`, `InformationTheory.toReal_fisherInfo_pi_expMeasure`:
  i.i.d. sample Fisher information $I_{\iota}(\theta) = |\iota|\,\theta^{-2}$ for $\theta > 0$.
- `InformationTheory.integral_finiteMean_pi_expMeasure`,
  `InformationTheory.variance_finiteMean_pi_expMeasure`,
  `InformationTheory.cramerRao_eq_finiteMean_pi_expMeasure`: unbiasedness of the sample mean for
  the scale parameter $\theta^{-1}$, variance $(|\iota|\,\theta^2)^{-1}$, and exact Cramér–Rao
  equality.

## References

* Eddy Kwessi, *Information Theory in a Darwinian Evolution Population Dynamics Model*,
  arXiv:2403.05044 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

section SingleObservation

/-- Pointwise score function $x \mapsto \theta^{-1} - x$ for the rate-parametrized exponential
distribution $\mathrm{expMeasure}(\theta)$ ($\theta > 0$). -/
@[expose] noncomputable def expScoreFun (θ x : ℝ) : ℝ := θ⁻¹ - x

/-- Definitional unfolding of `expScoreFun`. -/
lemma expScoreFun_def (θ x : ℝ) : expScoreFun θ x = θ⁻¹ - x := rfl

/-- Evaluation lemma for `expScoreFun`. -/
@[simp] lemma expScoreFun_apply (θ x : ℝ) : expScoreFun θ x = θ⁻¹ - x := rfl

/-- Square-integrability of `expScoreFun θ` under `ProbabilityTheory.expMeasure θ` for `0 < θ`. -/
theorem memLp_expScoreFun {θ : ℝ} (hθ : 0 < θ) :
    MemLp (expScoreFun θ) 2 (ProbabilityTheory.expMeasure θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  have h1 : MemLp (fun _ : ℝ ↦ θ⁻¹) 2 (ProbabilityTheory.expMeasure θ) := memLp_const θ⁻¹
  have h2 : MemLp id 2 (ProbabilityTheory.expMeasure θ) :=
    TauCeti.Probability.memLp_id_expMeasure hθ
  exact (h1.sub h2).congr_norm (by unfold expScoreFun; fun_prop) (ae_of_all _ fun _ ↦ rfl)

/-- The $L^2(\mathrm{expMeasure}(\theta))$ score element representing $x \mapsto \theta^{-1} - x$.
-/
noncomputable def expScore (θ : ℝ) : Lp ℝ 2 (ProbabilityTheory.expMeasure θ) := by
  classical
  exact if hθ : 0 < θ then (memLp_expScoreFun hθ).toLp (expScoreFun θ) else 0

/-- Almost-everywhere pointwise formula for `expScore θ` when `0 < θ`. -/
theorem expScore_ae_eq {θ : ℝ} (hθ : 0 < θ) :
    (expScore θ : ℝ → ℝ) =ᵐ[ProbabilityTheory.expMeasure θ] expScoreFun θ := by
  classical
  have hdef : expScore θ = (memLp_expScoreFun hθ).toLp (expScoreFun θ) := by
    unfold expScore
    exact dite_eq_left_of_eq_true (eq_true hθ)
  rw [hdef]
  exact (memLp_expScoreFun hθ).coeFn_toLp

private lemma tilted_id_expMeasure_one {t : ℝ} (ht : t < 1) :
    (ProbabilityTheory.expMeasure 1).tilted (t * id ·) =
      ProbabilityTheory.expMeasure (1 - t) := by
  have hr : 0 < 1 - t := sub_pos.mpr ht
  have hmgf : mgf id (ProbabilityTheory.expMeasure 1) t = 1 / (1 - t) :=
    TauCeti.Probability.mgf_id_expMeasure zero_lt_one ht
  have hexp1 : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  ext s hs
  rw [tilted_mul_apply_mgf' hs, hmgf, TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hexp1 (by fun_prop) hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp only [Pi.mul_apply, exponentialPDF_eq]
  split_ifs with hx
  · rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_one (Real.exp_nonneg _))]
    congr 1
    have hr0 : 1 - t ≠ 0 := hr.ne'
    calc
      1 * Real.exp (-(1 * x)) * (Real.exp (t * id x) / (1 / (1 - t)))
          = (1 - t) * (Real.exp (-x) * Real.exp (t * x)) := by
            simp only [id_eq]
            field_simp [hr0]
      _ = (1 - t) * Real.exp (-((1 - t) * x)) := by
            rw [← Real.exp_add]
            congr 2
            ring
  · simp

private lemma interior_integrableExpSet_id_expMeasure_one :
    interior (integrableExpSet id (ProbabilityTheory.expMeasure 1)) = Set.Iio 1 := by
  rw [TauCeti.Probability.integrableExpSet_id_expMeasure zero_lt_one, isOpen_Iio.interior_eq]

/-- For every rate $\theta > 0$, the exponential family $t \mapsto \mathrm{expMeasure}(t)$ is
differentiable in quadratic mean at $\theta$ with score `expScore θ`. -/
theorem hasScoreAt_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    HasScoreAt ProbabilityTheory.expMeasure θ (expScore θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hprobθ : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  have hη : 1 - θ ∈ interior (integrableExpSet id (ProbabilityTheory.expMeasure 1)) := by
    rw [interior_integrableExpSet_id_expMeasure_one, Set.mem_Iio]
    linarith
  have htilt := hasScoreAt_tilted_mul (μ := ProbabilityTheory.expMeasure 1) (X := id) hη
  have hphi : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := (hasDerivAt_id θ).const_sub 1
  have hcomp := htilt.comp_hasDerivAt hphi
  have hfam : (fun t : ℝ ↦ (ProbabilityTheory.expMeasure 1).tilted ((1 - t) * id ·)) =ᶠ[𝓝 θ]
      ProbabilityTheory.expMeasure := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    rw [tilted_id_expMeasure_one (by linarith), sub_sub_cancel]
  have hθ_eq : (ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·) =
      ProbabilityTheory.expMeasure θ := hfam.self_of_nhds
  let Pθ := (ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·)
  have : IsProbabilityMeasure Pθ := by
    dsimp only [Pθ]
    rw [hθ_eq]
    exact hprobθ
  have hu_ae : (((-1 : ℝ) • tiltedScore id (ProbabilityTheory.expMeasure 1) hη :
        Lp ℝ 2 Pθ) : ℝ → ℝ) =ᵐ[Pθ]
      fun x : ℝ ↦ deriv (cgf id (ProbabilityTheory.expMeasure 1)) (1 - θ) - x := by
    have h1 := Lp.coeFn_smul (-1 : ℝ) (tiltedScore id (ProbabilityTheory.expMeasure 1) hη)
    have h2 := tiltedScore_ae_eq (X := id) (μ := ProbabilityTheory.expMeasure 1) hη
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, id_eq]
    ring
  have hcgf_deriv : deriv (cgf id (ProbabilityTheory.expMeasure 1)) (1 - θ) = θ⁻¹ := by
    set c := deriv (cgf id (ProbabilityTheory.expMeasure 1)) (1 - θ)
    have hint0 : ∫ x, ((-1 : ℝ) • tiltedScore id (ProbabilityTheory.expMeasure 1) hη) x ∂Pθ = 0 :=
      hcomp.integral_eq_zero
    have hid_int : ∫ x : ℝ, x ∂Pθ = θ⁻¹ := by
      change ∫ x : ℝ, x ∂((ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·)) = θ⁻¹
      rw [hθ_eq, TauCeti.Probability.integral_id_expMeasure hθ]
    have h_id_integrable : Integrable (fun x : ℝ ↦ x) Pθ := by
      change Integrable id ((ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·))
      rw [hθ_eq]
      exact (TauCeti.Probability.memLp_id_expMeasure hθ).integrable one_le_two
    rw [integral_congr_ae hu_ae, integral_sub (integrable_const c) h_id_integrable,
      integral_const, probReal_univ, one_smul, hid_int] at hint0
    linarith
  have hscore_ae : (expScore θ : ℝ → ℝ) =ᵐ[Pθ] expScoreFun θ := by
    change (expScore θ : ℝ → ℝ) =ᵐ[(ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·)]
      expScoreFun θ
    rw [hθ_eq]
    exact expScore_ae_eq hθ
  have hueq : (((-1 : ℝ) • tiltedScore id (ProbabilityTheory.expMeasure 1) hη :
        Lp ℝ 2 Pθ) : ℝ → ℝ) =ᵐ[Pθ] expScore θ := by
    filter_upwards [hu_ae, hscore_ae] with x hx1 hx2
    rw [hx1, hcgf_deriv, hx2, expScoreFun_apply]
  exact hcomp.congr_nhds hfam hueq

/-- Single-observation Fisher information of the exponential law $\mathrm{expMeasure}(\theta)$ is
$\theta^{-2}$ for $\theta > 0$. -/
theorem fisherInfo_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo ProbabilityTheory.expMeasure θ = ENNReal.ofReal ((θ ^ 2)⁻¹) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  have hη : 1 - θ ∈ interior (integrableExpSet id (ProbabilityTheory.expMeasure 1)) := by
    rw [interior_integrableExpSet_id_expMeasure_one, Set.mem_Iio]
    linarith
  have htilt := hasScoreAt_tilted_mul (μ := ProbabilityTheory.expMeasure 1) (X := id) hη
  have hphi : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := (hasDerivAt_id θ).const_sub 1
  have hcomp := htilt.comp_hasDerivAt hphi
  have hfam : (fun t : ℝ ↦ (ProbabilityTheory.expMeasure 1).tilted ((1 - t) * id ·)) =ᶠ[𝓝 θ]
      ProbabilityTheory.expMeasure := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    rw [tilted_id_expMeasure_one (by linarith), sub_sub_cancel]
  have hθ_eq : (ProbabilityTheory.expMeasure 1).tilted ((1 - θ) * id ·) =
      ProbabilityTheory.expMeasure θ := hfam.self_of_nhds
  rw [← fisherInfo_congr_nhds hfam, hcomp.fisherInfo_eq, neg_one_smul, norm_neg,
    ← htilt.fisherInfo_eq, fisherInfo_tilted_mul_eq_ofReal_variance hη, hθ_eq,
    TauCeti.Probability.variance_id_expMeasure hθ]

/-- Real-valued single-observation Fisher information of $\mathrm{expMeasure}(\theta)$ is
$\theta^{-2}$ for $\theta > 0$. -/
theorem toReal_fisherInfo_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo ProbabilityTheory.expMeasure θ).toReal = (θ ^ 2)⁻¹ := by
  rw [fisherInfo_expMeasure hθ, ENNReal.toReal_ofReal (by positivity)]

end SingleObservation

section SampleAndCramerRao

/-- Sample Fisher information of an i.i.d. exponential sample indexed by a finite type $\iota$ is
$|\iota|\,\theta^{-2}$ for $\theta > 0$. -/
theorem fisherInfo_pi_expMeasure (ι : Type*) [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure t) θ =
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((θ ^ 2)⁻¹) := by
  rw [(hasScoreAt_expMeasure hθ).fisherInfo_pi, fisherInfo_expMeasure hθ]

/-- Real-valued sample Fisher information of an i.i.d. exponential sample indexed by $\iota$ is
$|\iota|\,\theta^{-2}$ for $\theta > 0$. -/
theorem toReal_fisherInfo_pi_expMeasure (ι : Type*) [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure t) θ).toReal =
      Fintype.card ι * (θ ^ 2)⁻¹ := by
  rw [fisherInfo_pi_expMeasure ι hθ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]

/-- Square-integrability of `TauCeti.finiteMean ℝ` under the i.i.d. exponential product measure. -/
theorem memLp_finiteMean_pi_expMeasure (ι : Type*) [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    MemLp (TauCeti.finiteMean ℝ : (ι → ℝ) → ℝ) 2
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  exact (TauCeti.Probability.memLp_id_expMeasure hθ).finiteMean_pi

/-- Under the rate-parametrized i.i.d. exponential law $\mathrm{expMeasure}(\theta)^{\otimes \iota}$
with $\iota$ nonempty and $\theta > 0$, the sample mean has expectation $\theta^{-1}$. -/
theorem integral_finiteMean_pi_expMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, TauCeti.finiteMean ℝ x ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure θ) =
      θ⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  exact (TauCeti.integral_finiteMean_pi (f := fun x ↦ x)
    ((TauCeti.Probability.memLp_id_expMeasure hθ).integrable one_le_two)).trans
    (TauCeti.Probability.integral_id_expMeasure hθ)

/-- Under $\mathrm{expMeasure}(\theta)^{\otimes \iota}$ with $\theta > 0$,
the sample mean has variance $(|\iota|\,\theta^2)^{-1}$. -/
theorem variance_finiteMean_pi_expMeasure (ι : Type*) [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    variance (TauCeti.finiteMean ℝ : (ι → ℝ) → ℝ)
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure θ) =
      ((Fintype.card ι : ℝ) * θ ^ 2)⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  exact (TauCeti.variance_finiteMean_pi (f := id)
    (TauCeti.Probability.memLp_id_expMeasure hθ)).trans
    (by rw [TauCeti.Probability.variance_id_expMeasure hθ, mul_inv])

/-- Derivative of the expected sample mean $\theta \mapsto \theta^{-1}$ at $\theta > 0$. -/
theorem hasDerivAt_integral_finiteMean_pi_expMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt
      (fun t ↦ ∫ x, TauCeti.finiteMean ℝ x ∂(Measure.pi fun _ : ι ↦
        ProbabilityTheory.expMeasure t))
      (-(θ ^ 2)⁻¹) θ := by
  have h_eq : (fun t ↦ ∫ x, TauCeti.finiteMean ℝ x ∂(Measure.pi fun _ : ι ↦
      ProbabilityTheory.expMeasure t)) =ᶠ[𝓝 θ] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    exact integral_finiteMean_pi_expMeasure ι ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  simpa using (hasDerivAt_inv hθ.ne')

/-- Exact Cramér–Rao equality for the sample mean under
$\mathrm{expMeasure}(\theta)^{\otimes \iota}$:
$(\psi'(\theta))^2 = \mathrm{Var}_\theta(T_\iota)\, I_\iota(\theta)$ where
$\psi(\theta) = \theta^{-1}$. -/
theorem cramerRao_eq_finiteMean_pi_expMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ : 0 < θ) :
    (-(θ ^ 2)⁻¹) ^ 2 =
      variance (TauCeti.finiteMean ℝ : (ι → ℝ) → ℝ)
          (Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure θ) *
        (fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ ProbabilityTheory.expMeasure t) θ).toReal := by
  rw [variance_finiteMean_pi_expMeasure ι hθ, toReal_fisherInfo_pi_expMeasure ι hθ]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hθ0 : θ ≠ 0 := hθ.ne'
  field_simp [hcard, hθ0]

end SampleAndCramerRao

end InformationTheory
