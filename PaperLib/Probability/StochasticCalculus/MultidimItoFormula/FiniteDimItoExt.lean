module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Algebra.BigOperators.Fin

/-!
# Basis-Free Fréchet `C²` Itô Formula on Finite-Dimensional Real Normed Spaces

Coordinate-free continuous Brownian Itô processes (`IsFiniteDimItoProcess`, formulated via
continuous real-linear functionals `ℓ : E →L[ℝ] ℝ` without `[MeasurableSpace E]` or `[BorelSpace E]`
assumptions), global `C²(E)` and open-domain `C²(U)` Fréchet Itô formulas, continuous bilinear Itô
product rules, and `ℝ × ℝ` benchmarks/sharpness on a raw filtration `ℱ` under standard Lean axioms.

## Main declarations
* `ProbabilityTheory`: `IsFiniteDimItoProcess`, `isFiniteDimItoProcess_iff`,
  `IsBrownianItoProcess.isFiniteDimItoProcess`, `isFiniteDimItoProcess_finset_sum`,
  `isFiniteDimItoProcess_pi`, `isFiniteDimItoProcess_pi_of_isBrownianItoProcess`,
  `exists_nontrivial_ito_log_norm_sq_punctured_plane`, `exists_nontrivial_not_ito_without_hessian`.
* `ProbabilityTheory.IsFiniteDimItoProcess`: `ae_forall_linear`, `ae_forall_linear_Iic`,
  `stronglyAdapted`, `adapted_comp_continuousOn`, `isStronglyPredictable_linear_of_continuous`,
  `indist`, `const`, `const_det`, `map_clm`, `add`, `smul`, `neg`, `sub`, `prod`,
  `locallyBrownianIntegrable_fderiv_on`, `locallyBrownianIntegrable_fderiv`, `ito_formula_contDiff`,
  `comp_contDiff`, `ito_formula_contDiffOn`, `ito_formula_contDiffOn_predictable`,
  `ito_formula_contDiffOn_isBrownianItoProcess`, `ito_formula_contDiff_isBrownianItoProcess`,
  `bilin_leftSample`, `bilin`.

## References

* John E. Gough, Nina H. Amini, *An Exact Formula for Quantum Entropy Production along Quantum
  Trajectories*, arXiv:2407.06378 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Dual-functional carrier and linear/coordinate combinators -/

section CarrierAndCombinators

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_and_setIntegral_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {A : Set α} {μ : Measure α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A μ) : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A μ ∧
      (∫ x in A, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x in A, f i x ∂μ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    exact ⟨hfun ▸ ha_int.add hs_int, by
      simp_rw [Finset.sum_insert ha]; rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma locallyBrownianIntegrable_finset_sum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), H i t ω) = 0 by ext; simp]
    exact locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_zero
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) = H a + fun t ω ↦ ∑ i ∈ s, H i t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    exact (hH a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma localItoIntegral_finset_sum_indist {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), H i t ω) = 0 by ext; simp,
      show (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), hW.localItoIntegral (H i) t ω) = 0 by
        ext; simp]; exact hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have hs := fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    rw [show (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) = H a + fun t ω ↦ ∑ i ∈ s, H i t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    filter_upwards [hW.localItoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s))
      (locallyBrownianIntegrable_finset_sum s hs), ih hs] with ω hadd hih t
    rw [Finset.sum_insert ha]; exact (hadd t).trans (congrArg (_ + ·) (hih t))

private lemma measurable_comp_continuousOn_open {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : α → E}
    (hf : Measurable f) {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContinuousOn g U)
    (hmem : ∀ a, f a ∈ U) : Measurable (fun a ↦ g (f a)) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  rw [show (fun a ↦ g (f a)) ⁻¹' V = f ⁻¹' (U ∩ g ⁻¹' V) by ext a; simp [hmem a]]
  exact hf (hg.isOpen_inter_preimage hU hV).measurableSet

namespace ProbabilityTheory

/-- `IsFiniteDimItoProcess hW X₀ b σ X` characterizes `X : ℝ≥0 → Ω → E` as a continuous Brownian
Itô process in a real normed space `E` driven by `W` with initial value `X₀`, drift `b`, and
diffusion `σ`, tested along all `ℓ : E →L[ℝ] ℝ` without requiring `[MeasurableSpace E]`. -/
structure IsFiniteDimItoProcess {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (X₀ : Ω → E) (b σ X : ℝ≥0 → Ω → E) : Prop where
  /-- Almost-sure sample-path continuity of `X` in the norm topology of `E`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  /-- Almost-sure agreement of `X 0` with `X₀`. -/
  zero_ae_eq : X 0 =ᵐ[P] X₀
  /-- Adaptedness of every continuous real-linear projection `t ω ↦ ℓ (X t ω)`. -/
  adapted_linear : ∀ ℓ : E →L[ℝ] ℝ, Adapted ℱ (fun t ω ↦ ℓ (X t ω))
  /-- Pathwise local Lebesgue integrability of every projected drift `s ↦ ℓ (b s ω)`. -/
  drift_integrableOn :
    ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ ℓ (b s ω)) (Ioc 0 t) nnvolume
  /-- Local Brownian integrability of every projected diffusion `t ω ↦ ℓ (σ t ω)`. -/
  diff_locallyBrownianIntegrable :
    ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun t ω ↦ ℓ (σ t ω))
  /-- Fixed-time scalar Itô decomposition along every `ℓ : E →L[ℝ] ℝ`. -/
  ae_eq_linear : ∀ (ℓ : E →L[ℝ] ℝ) (t : ℝ≥0), (fun ω ↦ ℓ (X t ω)) =ᵐ[P] fun ω ↦
    ℓ (X₀ ω) + (∫ s in Ioc 0 t, ℓ (b s ω) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ ℓ (σ s ω')) t ω

@[simp, grind =] theorem isFiniteDimItoProcess_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → E} {b σ X : ℝ≥0 → Ω → E} :
    IsFiniteDimItoProcess hW X₀ b σ X ↔ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ X 0 =ᵐ[P] X₀ ∧
      (∀ ℓ : E →L[ℝ] ℝ, Adapted ℱ (fun t ω ↦ ℓ (X t ω))) ∧
      (∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ ℓ (b s ω)) (Ioc 0 t) nnvolume) ∧
      (∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun t ω ↦ ℓ (σ t ω))) ∧
      (∀ (ℓ : E →L[ℝ] ℝ) (t : ℝ≥0), (fun ω ↦ ℓ (X t ω)) =ᵐ[P] fun ω ↦
        ℓ (X₀ ω) + (∫ s in Ioc 0 t, ℓ (b s ω) ∂nnvolume) +
          hW.localItoIntegral (fun s ω' ↦ ℓ (σ s ω')) t ω) :=
  ⟨fun h ↦ ⟨h.ae_continuous, h.zero_ae_eq, h.adapted_linear, h.drift_integrableOn,
      h.diff_locallyBrownianIntegrable, h.ae_eq_linear⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

private lemma isFiniteDimItoProcess_real_of_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Y₀ : Ω → ℝ} {μ ν Y : ℝ≥0 → Ω → ℝ} (hcY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (h0 : Y 0 =ᵐ[P] Y₀) (had : Adapted ℱ Y)
    (hμ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 t) nnvolume)
    (hν : LocallyBrownianIntegrable ℱ P ν) (heq : ∀ t : ℝ≥0, Y t =ᵐ[P] fun ω ↦
      Y₀ ω + (∫ s in Ioc 0 t, μ s ω ∂nnvolume) + hW.localItoIntegral ν t ω) :
    IsFiniteDimItoProcess hW Y₀ μ ν Y := by
  have hlin (ℓ : ℝ →L[ℝ] ℝ) (x : ℝ) : ℓ x = ℓ 1 * x := by simpa [mul_comm] using ℓ.map_smul x 1
  refine ⟨hcY, h0, fun ℓ t ↦ ℓ.continuous.measurable.comp (had t), fun ℓ ↦ hμ.mono fun ω hω t ↦ by
      rw [show (fun s ↦ ℓ (μ s ω)) = fun s ↦ ℓ 1 * μ s ω from funext fun _ ↦ hlin ℓ _]
      exact (hω t).const_mul (ℓ 1),
    fun ℓ ↦ by
      rw [show (fun t ω ↦ ℓ (ν t ω)) = fun t ω ↦ ℓ 1 * ν t ω from funext₂ fun _ _ ↦ hlin ℓ _]
      exact hν.const_mul (ℓ 1), fun ℓ t ↦ ?_⟩
  filter_upwards [heq t, (hW.localItoIntegral_const_mul_indist hc (ℓ 1) hν).ae_eq_eval t]
    with ω ht hImul
  rw [show (fun s ω' ↦ ℓ (ν s ω')) = fun s ω' ↦ ℓ 1 * ν s ω' from funext₂ fun _ _ ↦ hlin ℓ _,
    show (fun s ↦ ℓ (μ s ω)) = fun s ↦ ℓ 1 * μ s ω from funext fun _ ↦ hlin ℓ _,
    hlin ℓ (Y t ω), hlin ℓ (Y₀ ω), hImul, integral_const_mul, ht]; ring

/-- Every scalar `L²` `IsBrownianItoProcess` is an `IsFiniteDimItoProcess` on `ℝ`. -/
theorem IsBrownianItoProcess.isFiniteDimItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoProcess hW X₀ b σ X) :
    IsFiniteDimItoProcess hW X₀ b σ X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine isFiniteDimItoProcess_real_of_decomp hc h.ae_continuous (h.zero_ae_eq hc)
    (fun t ↦ (h.stronglyAdapted t).measurable)
    h.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
    h.brownianIntegrable_diffusion.locallyBrownianIntegrable fun t ↦ ?_
  filter_upwards [h.ae_eq_decomp t,
    (hW.localItoIntegral_eq_itoIntegral_indist hc h.brownianIntegrable_diffusion).ae_eq_eval t]
    with _ hd hI; rw [hI, hd, timeMeasure_eq_nnvolume_restrict]

namespace IsFiniteDimItoProcess
section NormedSpace

variable {Ω E E' E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ Y₀ : Ω → E} {b σ b₁ σ₁ b₂ σ₂ X Y : ℝ≥0 → Ω → E}

/-- Simultaneous all-time scalar Itô decomposition along any `ℓ : E →L[ℝ] ℝ`. -/
theorem ae_forall_linear (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) (ℓ : E →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ℓ (X t ω) = ℓ (X₀ ω) + (∫ s in Ioc 0 t, ℓ (b s ω) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ ℓ (σ s ω')) t ω := by
  refine (indist_iff_forall_ae_eq (h.ae_continuous.mono fun _ hcω ↦ ℓ.continuous.comp hcω) ?_).mpr
    (h.ae_eq_linear ℓ)
  filter_upwards [h.drift_integrableOn ℓ,
    hW.ae_continuous_localItoIntegral hc (h.diff_locallyBrownianIntegrable ℓ)] with _ hbω hIω
  exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hbω)).add hIω

/-- Simultaneous all-time scalar Itô decomposition anchored at `X 0 ω` over `Iic t`. -/
theorem ae_forall_linear_Iic (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) (ℓ : E →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ℓ (X t ω) = ℓ (X 0 ω) +
      hW.localItoIntegral (fun s ω' ↦ ℓ (σ s ω')) t ω + ∫ s in Iic t, ℓ (b s ω) ∂nnvolume := by
  filter_upwards [h.zero_ae_eq, h.ae_forall_linear hc ℓ] with _ h0 hall t
  rw [hall t, h0, integral_Iic_eq_Ioc]; ring

/-- Everywhere-continuous paths imply strong predictability of every linear projection. -/
theorem isStronglyPredictable_linear_of_continuous (h : IsFiniteDimItoProcess hW X₀ b σ X)
    (hcX : ∀ ω, Continuous (fun t ↦ X t ω)) (ℓ : E →L[ℝ] ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ ℓ (X t ω)) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ (h.adapted_linear ℓ t).stronglyMeasurable) (fun ω ↦ ℓ.continuous.comp (hcX ω))

/-- Constant `ℱ 0`-measurable random vectors form an `IsFiniteDimItoProcess`. -/
theorem const (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hX₀ : ∀ ℓ : E →L[ℝ] ℝ, Measurable[ℱ 0] (fun ω ↦ ℓ (X₀ ω))) :
    IsFiniteDimItoProcess hW X₀ 0 0 (fun _ ω ↦ X₀ ω) := by
  have h0 (ℓ : E →L[ℝ] ℝ) : (fun t (ω : Ω) ↦ ℓ ((0 : ℝ≥0 → Ω → E) t ω)) = 0 := by ext; simp
  refine ⟨.of_forall fun _ ↦ continuous_const, EventuallyEq.rfl,
    fun ℓ t ↦ (hX₀ ℓ).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl,
    fun _ ↦ .of_forall fun _ _ ↦ by simp,
    fun ℓ ↦ by rw [h0 ℓ]; exact locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_zero,
    fun ℓ t ↦ ?_⟩
  rw [h0 ℓ]; filter_upwards [(hW.localItoIntegral_zero_indist hc).ae_eq_eval t] with ω hI0
  have hI0' : hW.localItoIntegral 0 t ω = 0 := hI0; simp [hI0']

/-- Deterministic constant vectors form an `IsFiniteDimItoProcess`. -/
theorem const_det (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (x₀ : E) :
    IsFiniteDimItoProcess hW (fun _ ↦ x₀) 0 0 (fun _ _ ↦ x₀) := const hc fun _ ↦ measurable_const

/-- Pushforward of `IsFiniteDimItoProcess` under a continuous real-linear map `L : E →L[ℝ] E'`. -/
theorem map_clm (h : IsFiniteDimItoProcess hW X₀ b σ X) (L : E →L[ℝ] E') :
    IsFiniteDimItoProcess hW (fun ω ↦ L (X₀ ω)) (fun t ω ↦ L (b t ω))
      (fun t ω ↦ L (σ t ω)) (fun t ω ↦ L (X t ω)) :=
  ⟨h.ae_continuous.mono fun _ hcω ↦ L.continuous.comp hcω,
    h.zero_ae_eq.mono fun _ h0 ↦ congrArg L h0,
    fun ℓ' ↦ h.adapted_linear (ℓ'.comp L), fun ℓ' ↦ h.drift_integrableOn (ℓ'.comp L),
    fun ℓ' ↦ h.diff_locallyBrownianIntegrable (ℓ'.comp L), fun ℓ' ↦ h.ae_eq_linear (ℓ'.comp L)⟩

/-- Closure of `IsFiniteDimItoProcess` under addition. -/
theorem add (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsFiniteDimItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsFiniteDimItoProcess hW Y₀ b₂ σ₂ Y) :
    IsFiniteDimItoProcess hW (X₀ + Y₀) (b₁ + b₂) (σ₁ + σ₂) (X + Y) := by
  have hadd2 (ℓ : E →L[ℝ] ℝ) (U V : ℝ≥0 → Ω → E) :
      (fun t ω ↦ ℓ ((U + V) t ω)) = (fun t ω ↦ ℓ (U t ω)) + fun t ω ↦ ℓ (V t ω) := by
    ext; simp [map_add]
  refine ⟨(h₁.ae_continuous.and h₂.ae_continuous).mono fun _ ⟨c₁, c₂⟩ ↦ c₁.add c₂,
    h₁.zero_ae_eq.add h₂.zero_ae_eq, fun ℓ t ↦ by
      dsimp only; rw [show (fun ω ↦ ℓ ((X + Y) t ω)) = (fun ω ↦ ℓ (X t ω)) + fun ω ↦ ℓ (Y t ω) by
        ext; simp [map_add]]; exact (h₁.adapted_linear ℓ t).add (h₂.adapted_linear ℓ t),
    fun ℓ ↦ (h₁.drift_integrableOn ℓ |>.and (h₂.drift_integrableOn ℓ)).mono fun ω ⟨i₁, i₂⟩ t ↦ by
      rw [show (fun s ↦ ℓ ((b₁ + b₂) s ω)) = (fun s ↦ ℓ (b₁ s ω)) + fun s ↦ ℓ (b₂ s ω) by
        ext; simp [map_add]]; exact (i₁ t).add (i₂ t),
    fun ℓ ↦ by
      rw [hadd2 ℓ]; exact (h₁.diff_locallyBrownianIntegrable ℓ).add
        (h₂.diff_locallyBrownianIntegrable ℓ), fun ℓ t ↦ ?_⟩
  rw [hadd2 ℓ]; filter_upwards [h₁.ae_eq_linear ℓ t, h₂.ae_eq_linear ℓ t, h₁.drift_integrableOn ℓ,
    h₂.drift_integrableOn ℓ, (hW.localItoIntegral_add_indist hc
      (h₁.diff_locallyBrownianIntegrable ℓ) (h₂.diff_locallyBrownianIntegrable ℓ)).ae_eq_eval t]
    with ω e₁ e₂ i₁ i₂ hI
  have hI' : hW.localItoIntegral ((fun s ω' ↦ ℓ (σ₁ s ω')) + fun s ω' ↦ ℓ (σ₂ s ω')) t ω =
      hW.localItoIntegral (fun s ω' ↦ ℓ (σ₁ s ω')) t ω +
        hW.localItoIntegral (fun s ω' ↦ ℓ (σ₂ s ω')) t ω := hI
  simp only [Pi.add_apply, map_add]; rw [integral_add (i₁ t) (i₂ t), hI', e₁, e₂]; ring

/-- Closure of `IsFiniteDimItoProcess` under real scalar multiplication. -/
theorem smul (h : IsFiniteDimItoProcess hW X₀ b σ X) (c : ℝ) :
    IsFiniteDimItoProcess hW (fun ω ↦ c • X₀ ω) (fun t ω ↦ c • b t ω)
      (fun t ω ↦ c • σ t ω) (fun t ω ↦ c • X t ω) := h.map_clm (c • ContinuousLinearMap.id ℝ E)

/-- Closure of `IsFiniteDimItoProcess` under negation. -/
theorem neg (h : IsFiniteDimItoProcess hW X₀ b σ X) :
    IsFiniteDimItoProcess hW (-X₀) (-b) (-σ) (-X) := h.map_clm (-ContinuousLinearMap.id ℝ E)

/-- Closure of `IsFiniteDimItoProcess` under subtraction. -/
theorem sub (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsFiniteDimItoProcess hW X₀ b₁ σ₁ X) (h₂ : IsFiniteDimItoProcess hW Y₀ b₂ σ₂ Y) :
    IsFiniteDimItoProcess hW (X₀ - Y₀) (b₁ - b₂) (σ₁ - σ₂) (X - Y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add hc h₂.neg

/-- Closure of `IsFiniteDimItoProcess` under binary Cartesian products `E₁ × E₂`. -/
theorem prod (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₁₀ : Ω → E₁} {b₁' σ₁' X₁ : ℝ≥0 → Ω → E₁} {X₂₀ : Ω → E₂} {b₂' σ₂' X₂ : ℝ≥0 → Ω → E₂}
    (h₁ : IsFiniteDimItoProcess hW X₁₀ b₁' σ₁' X₁) (h₂ : IsFiniteDimItoProcess hW X₂₀ b₂' σ₂' X₂) :
    IsFiniteDimItoProcess hW (fun ω ↦ (X₁₀ ω, X₂₀ ω)) (fun t ω ↦ (b₁' t ω, b₂' t ω))
      (fun t ω ↦ (σ₁' t ω, σ₂' t ω)) (fun t ω ↦ (X₁ t ω, X₂ t ω)) := by
  convert (h₁.map_clm (.inl ℝ E₁ E₂)).add hc (h₂.map_clm (.inr ℝ E₁ E₂)) using 1 <;> ext <;> simp

end NormedSpace
section FiniteDimensionalHelpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → E} {b σ X Y : ℝ≥0 → Ω → E}

/-- On a finite-dimensional real normed space `E`, `IsFiniteDimItoProcess` implies
`StronglyAdapted ℱ X` in the norm topology (with no `[MeasurableSpace E]` assumption). -/
theorem stronglyAdapted (h : IsFiniteDimItoProcess hW X₀ b σ X) : StronglyAdapted ℱ X := by
  let e := Module.finBasis ℝ E; intro t
  rw [show X t = fun ω ↦ ∑ i, (e.coord i).toContinuousLinearMap (X t ω) • e i from
    funext fun ω ↦ (e.sum_repr (X t ω)).symm]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (h.adapted_linear (e.coord i).toContinuousLinearMap t).stronglyMeasurable.smul_const (e i)

/-- Composing a finite-dimensional Itô process taking values in an open set `U ⊆ E` with a
`ContinuousOn` scalar function `g : E → ℝ` yields an `ℱ`-adapted real process. -/
theorem adapted_comp_continuousOn (h : IsFiniteDimItoProcess hW X₀ b σ X)
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContinuousOn g U) (hmem : ∀ t ω, X t ω ∈ U) :
    Adapted ℱ (fun t ω ↦ g (X t ω)) := by
  let mE : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  exact fun t ↦ @measurable_comp_continuousOn_open Ω E (ℱ t) _ mE _ _
    (h.stronglyAdapted t).measurable _ hU _ hg (hmem t)

/-- Uniqueness up to `P`-indistinguishability on any finite-dimensional real normed space `E`. -/
theorem indist (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h₁ : IsFiniteDimItoProcess hW X₀ b σ X) (h₂ : IsFiniteDimItoProcess hW X₀ b σ Y) :
    X ≡ᵐ[P] Y := by
  let e := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  filter_upwards [ae_all_iff.mpr fun i ↦ h₁.ae_forall_linear hc (c i),
    ae_all_iff.mpr fun i ↦ h₂.ae_forall_linear hc (c i)] with ω heq₁ heq₂ t
  rw [← e.sum_repr (X t ω), ← e.sum_repr (Y t ω)]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • e i) ((heq₁ i t).trans (heq₂ i t).symm)

end FiniteDimensionalHelpers
end IsFiniteDimItoProcess

/-- Closure of `IsFiniteDimItoProcess` under finite sums. -/
theorem isFiniteDimItoProcess_finset_sum {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s : Finset ι) {X₀ : ι → Ω → E}
    {b σ X : ι → ℝ≥0 → Ω → E} (h : ∀ i ∈ s, IsFiniteDimItoProcess hW (X₀ i) (b i) (σ i) (X i)) :
    IsFiniteDimItoProcess hW (fun ω ↦ ∑ i ∈ s, X₀ i ω) (fun t ω ↦ ∑ i ∈ s, b i t ω)
      (fun t ω ↦ ∑ i ∈ s, σ i t ω) (fun t ω ↦ ∑ i ∈ s, X i t ω) := by classical
  induction s using Finset.induction_on with
  | empty => convert IsFiniteDimItoProcess.const_det (hW := hW) hc (0 : E) using 1 <;> ext <;> simp
  | insert a s ha ih =>
    convert (h a (Finset.mem_insert_self a s)).add hc
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) using 1 <;>
      ext <;> simp [Finset.sum_insert ha]

/-- Coordinate assembly on `ι → ℝ` from `[Fintype ι]` scalar `IsFiniteDimItoProcess` components. -/
theorem isFiniteDimItoProcess_pi {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : ι → Ω → ℝ} {b σ X : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i : ι, IsFiniteDimItoProcess hW (X₀ i) (b i) (σ i) (X i)) :
    IsFiniteDimItoProcess hW (fun ω i ↦ X₀ i ω) (fun t ω i ↦ b i t ω)
      (fun t ω i ↦ σ i t ω) (fun t ω i ↦ X i t ω) := by classical
  convert isFiniteDimItoProcess_finset_sum (E := ι → ℝ) hc Finset.univ (fun i _ ↦
    (h i).map_clm (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i)) using 1 <;>
    ext <;> simp [Pi.single_apply]

/-- Coordinate assembly on `ι → ℝ` from `[Fintype ι]` scalar `IsBrownianItoProcess` components. -/
theorem isFiniteDimItoProcess_pi_of_isBrownianItoProcess {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : ι → Ω → ℝ} {b σ X : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i : ι, IsBrownianItoProcess hW (X₀ i) (b i) (σ i) (X i)) :
    IsFiniteDimItoProcess hW (fun ω i ↦ X₀ i ω) (fun t ω i ↦ b i t ω)
      (fun t ω i ↦ σ i t ω) (fun t ω i ↦ X i t ω) :=
  isFiniteDimItoProcess_pi hc fun i ↦ (h i).isFiniteDimItoProcess hc

end ProbabilityTheory
end CarrierAndCombinators

/-! ### Section 2: Fréchet Taylor bounds and pathwise polarized quadratic variation -/

section TaylorAndPolarization

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_line_slice_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x v : E) (θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ F (x + r • v)) (fderiv ℝ F (x + θ • v) v) θ :=
  ((hF.differentiable two_ne_zero).differentiableAt).hasFDerivAt.comp_hasDerivAt θ
    (by simpa [one_smul] using ((hasDerivAt_id θ).smul_const v).const_add x)

private lemma deriv_line_slice_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x v : E) (θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ fderiv ℝ F (x + r • v) v)
      (fderiv ℝ (fderiv ℝ F) (x + θ • v) v v) θ := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v θ := by
    simpa [one_smul] using ((hasDerivAt_id θ).smul_const v).const_add x
  exact (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + θ • v) (((hF.fderiv_right (m := 1)
    le_rfl).differentiable one_ne_zero).differentiableAt.hasFDerivAt)).comp_hasDerivAt θ hline)

private lemma frechet_second_order_taylor_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) M, ∀ y ∈ Metric.closedBall (0 : E) M, ‖y - x‖ ≤ δ →
      |F y - F x - fderiv ℝ F x (y - x) - (1 / 2) * fderiv ℝ (fderiv ℝ F) x (y - x) (y - x)| ≤
        ε * ‖y - x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : E) M).uniformContinuousOn_of_continuous
      ((hF.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).continuousOn) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  let v := y - x; let a₁ := fderiv ℝ F x v; let a₂ := fderiv ℝ (fderiv ℝ F) x v v
  let ψ (r : ℝ) : ℝ := F (x + r • v) - F x - r * a₁ - (1 / 2) * a₂ * r ^ 2
  let ψ' (r : ℝ) : ℝ := fderiv ℝ F (x + r • v) v - a₁ - r * a₂
  let ψ'' (r : ℝ) : ℝ := fderiv ℝ (fderiv ℝ F) (x + r • v) v v - a₂
  have hψ_d (r : ℝ) : HasDerivAt ψ (ψ' r) r :=
    (((deriv_line_slice_first hF x v r).sub_const (F x)).sub
      (by simpa using (hasDerivAt_id r).mul_const a₁)).sub
      (((hasDerivAt_pow 2 r).const_mul ((1 / 2) * a₂)).congr_deriv (by simp [pow_one]; ring))
  have hψ'_d (r : ℝ) : HasDerivAt ψ' (ψ'' r) r :=
    ((deriv_line_slice_second hF x v r).sub_const a₁).sub
      (by simpa using (hasDerivAt_id r).mul_const a₂)
  obtain ⟨θ₁, hθ₁, hmvt₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun r _ ↦ (hψ_d r).continuousAt.continuousWithinAt) fun r _ ↦ hψ_d r
  obtain ⟨θ₂, hθ₂, hmvt₂⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hθ₁.1
    (fun r _ ↦ (hψ'_d r).continuousAt.continuousWithinAt) fun r _ ↦ hψ'_d r
  have hθ₂_01 : θ₂ ∈ Ioo (0 : ℝ) 1 := ⟨hθ₂.1, hθ₂.2.trans hθ₁.2⟩
  have hmid_mem : x + θ₂ • v ∈ Metric.closedBall (0 : E) M := by
    rw [show x + θ₂ • v = (1 - θ₂) • x + θ₂ • y by simp [v, sub_smul, smul_sub]; abel]
    exact convex_closedBall (0 : E) M hx hy (by linarith [hθ₂_01.2]) hθ₂_01.1.le (by ring)
  have hmid_dist : dist (x + θ₂ • v) x ≤ δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ₂_01.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg v) hθ₂_01.2.le).trans hxy
  have hD2_le : ‖fderiv ℝ (fderiv ℝ F) (x + θ₂ • v) - fderiv ℝ (fderiv ℝ F) x‖ ≤ ε := by
    simpa [dist_eq_norm] using huc (x + θ₂ • v) hmid_mem x hx hmid_dist
  have hψ''_le : |ψ'' θ₂| ≤ ε * ‖v‖ ^ 2 := by
    rw [show ψ'' θ₂ = (fderiv ℝ (fderiv ℝ F) (x + θ₂ • v) - fderiv ℝ (fderiv ℝ F) x) v v by
      simp [ψ'', a₂], ← Real.norm_eq_abs]
    linarith [ContinuousLinearMap.le_opNorm₂
        (fderiv ℝ (fderiv ℝ F) (x + θ₂ • v) - fderiv ℝ (fderiv ℝ F) x) v v,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2_le (norm_nonneg v))
        (norm_nonneg v), show ε * ‖v‖ * ‖v‖ = ε * ‖v‖ ^ 2 by ring]
  have hrel : ψ 1 = θ₁ * ψ'' θ₂ := by
    have h0 : ψ 0 = 0 := by simp [ψ]
    have h0' : ψ' 0 = 0 := by simp [ψ', a₁]
    rw [h0, sub_zero, sub_zero, div_one] at hmvt₁
    rw [h0', sub_zero, sub_zero, eq_div_iff hθ₁.1.ne'] at hmvt₂; linarith
  rw [show F y - F x - a₁ - (1 / 2) * a₂ = ψ 1 by simp [ψ, v], hrel, abs_mul, abs_of_pos hθ₁.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hθ₁.2.le).trans hψ''_le

private lemma norm_sq_le_basis_coord_sum_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : Module.Basis (Fin d) ℝ E) (v : E) :
    ‖v‖ ^ 2 ≤ (∑ j : Fin d, ‖e j‖ ^ 2) * ∑ i : Fin d, (e.coord i v) ^ 2 := by
  have hle : ‖v‖ ≤ ∑ i : Fin d, |e.coord i v| * ‖e i‖ := by
    conv_lhs => rw [← e.sum_repr v]
    exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ |e.coord i v|)
    (fun i : Fin d ↦ ‖e i‖)
  simp only [sq_abs] at hcs; linarith [pow_le_pow_left₀ (norm_nonneg v) hle 2]

private lemma clm_apply_eq_basis_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (e : Module.Basis (Fin d) ℝ E) (L : E →L[ℝ] ℝ) (v : E) :
    L v = ∑ i : Fin d, L (e i) * (e.coord i).toContinuousLinearMap v := by
  conv_lhs => rw [← e.sum_repr v]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl

private lemma clm2_apply_self_eq_basis_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (e : Module.Basis (Fin d) ℝ E)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    H v w = ∑ i : Fin d, ∑ j : Fin d, H (e i) (e j) *
      ((e.coord i).toContinuousLinearMap v * (e.coord j).toContinuousLinearMap w) := by
  conv_lhs => rw [← e.sum_repr v]
  rw [map_sum, sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, clm_apply_eq_basis_sum e (H (e i)) w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    have hci : e.coord i v = (e.coord i).toContinuousLinearMap v := rfl
    change e.coord i v * _ = _; rw [hci]; ring

private lemma exists_finset_localizing_stopping {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι)
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (σ i)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧ ∀ i ∈ s, ∀ R, BrownianIntegrable ℱ P
        (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ ν R ω then σ i r ω else 0) := by
  classical
  have hite {τ₁ τ₂ : Ω → WithTop ℝ≥0} (f : ℝ≥0 → Ω → ℝ) :
      (fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ (τ₁ ⊓ τ₂) ω then f r ω else 0) =
      fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ τ₂ ω then
        (if (r : WithTop ℝ≥0) ≤ τ₁ ω then f r ω else 0) else 0 := by
    ext r ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ ↦ ⊤, fun _ _ ↦ by simp, fun _ _ _ _ ↦ le_rfl,
      fun u ↦ .of_forall fun _ ↦ ⟨0, WithTop.coe_lt_top u⟩, fun _ hi ↦ False.elim (by simp at hi)⟩
  | insert a s ha ih =>
    obtain ⟨τa, hτa_loc, hτa_mono, -, hτa_bi⟩ :=
      (hσ a (Finset.mem_insert_self a s)).exists_isLocalizingSequence_brownianIntegrable
    obtain ⟨νs, hνs_st, hνs_mono, hνs_ev, hνs_bi⟩ :=
      ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi)
    refine ⟨fun R ↦ τa R ⊓ νs R, fun R ↦ (hτa_loc.isStoppingTime R).min (hνs_st R),
      fun _ _ hle ω ↦ inf_le_inf (hτa_mono hle ω) (hνs_mono hle ω), fun u ↦ ?_, fun i hi R ↦ ?_⟩
    · filter_upwards [hτa_loc.tendsto_top, hνs_ev u] with ω htop ⟨R₂, hR₂⟩
      obtain ⟨R₁, hR₁⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).exists
      exact ⟨max R₁ R₂, lt_inf_iff.mpr ⟨lt_of_lt_of_le hR₁ (hτa_mono (le_max_left R₁ R₂) ω),
        lt_of_lt_of_le hR₂ (hνs_mono (le_max_right R₁ R₂) ω)⟩⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hite]; exact (hτa_bi R).ite_le (hνs_st R)
      · rw [show (fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ (τa R ⊓ νs R) ω then σ i r ω else 0) =
            fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ τa R ω then
              (if (r : WithTop ℝ≥0) ≤ νs R ω then σ i r ω else 0) else 0 by
          ext r ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind]
        exact (hνs_bi i his R).ite_le (hτa_loc.isStoppingTime R)

private lemma exists_strictMono_ae_finset_quadVar
    {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (S : Finset α) {η : α → ℝ≥0 → Ω → ℝ} (hη : ∀ a ∈ S, BrownianIntegrable 𝒢 P (η a))
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ a ∈ S,
      ∃ hg : ∀ u : ℝ≥0, IntegrableOn (fun s ↦ (η a s ω) ^ 2) (Ioc 0 u) nnvolume,
        HasPathwiseQuadVarAlong (fun r ↦ hW.itoIntegral (η a) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ sq_nonneg _) hg) 0 (T : ℝ) atTop
          (fun m k ↦ (grid (φ m) k : ℝ)) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, .of_forall fun _ _ ha ↦ False.elim (by simp at ha)⟩
  | insert a S ha ih =>
    obtain ⟨φ₁, hφ₁, hS⟩ := ih fun x hx ↦ hη x (Finset.mem_insert_of_mem hx)
    have hg₁ (m : ℕ) := hgrid (φ₁ m); have hm₁ := hmesh.comp hφ₁.tendsto_atTop
    have ha_bi := hη a (Finset.mem_insert_self a S)
    obtain ⟨φ₂, hφ₂, hqva⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (hW.ae_continuous_itoIntegral hc ha_bi) (fun _ _ ↦ sq_nonneg _)
      ha_bi.locallyBrownianIntegrable.ae_integrableOn_sq hg₁ hm₁ fun u hu ↦ by
        simpa only [itoQuadVar_def] using hW.tendstoInMeasure_covariationSum_itoIntegral hc ha_bi
          (fun m ↦ isGridPartition_min hu (hg₁ m)) (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
            (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hg₁ m).monotone u)) hm₁)
    refine ⟨fun m ↦ φ₁ (φ₂ m), hφ₁.comp hφ₂, ?_⟩
    filter_upwards [hqva, hS] with ω ⟨hga, hqa⟩ hqS x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact ⟨hga, hqa⟩
    · obtain ⟨hgx, hqx⟩ := hqS x hxS; exact ⟨hgx, hasPathwiseQuadVarAlong_comp_nat hqx hφ₂⟩

private lemma integrableOn_cont_mul_Ioc {g f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) (hf : IntegrableOn f (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g s * f s) (Ioc 0 t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hf.norm.const_mul C).mono'
    (((hg.mono fun _ (hs : _ ∈ Ioc 0 t) ↦ ⟨zero_le, hs.2⟩).aestronglyMeasurable
      measurableSet_Ioc).mul hf.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩) (abs_nonneg _))

private lemma tendsto_polarized_cross_of_quadVar_add_sub
    {Z₁ Z₂ : ℝ → ℝ} {σ₁ σ₂ : ℝ≥0 → ℝ} {t : ℝ≥0} {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    {hgP : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σ₁ s + σ₂ s) ^ 2) (Ioc 0 S) nnvolume}
    {hgM : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ (σ₁ s - σ₂ s) ^ 2) (Ioc 0 S) nnvolume}
    (hqvP : HasPathwiseQuadVarAlong (fun r ↦ Z₁ r + Z₂ r)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgP) 0 (t : ℝ) atTop τ)
    (hqvM : HasPathwiseQuadVarAlong (fun r ↦ Z₁ r - Z₂ r)
      (densityStieltjes (fun _ ↦ sq_nonneg _) hgM) 0 (t : ℝ) atTop τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
    Tendsto (fun k ↦ ∑ l : Fin (N k), h (τ k l.castSucc) *
        ((Z₁ (τ k l.succ) - Z₁ (τ k l.castSucc)) * (Z₂ (τ k l.succ) - Z₂ (τ k l.castSucc))))
      atTop (𝓝 (∫ s in Ioc 0 t, h (s : ℝ) * (σ₁ s * σ₂ s) ∂nnvolume)) := by
  have hP := (hasPathwiseQuadVarAlong_iff.mp hqvP).2.2.2.2 h hh
  have hM := (hasPathwiseQuadVarAlong_iff.mp hqvM).2.2.2.2 h hh
  rw [setIntegral_densityStieltjes_eq _ hgP t hh] at hP
  rw [setIntegral_densityStieltjes_eq _ hgM t hh] at hM
  have hh_nn : ContinuousOn (fun s : ℝ≥0 ↦ h (s : ℝ)) (Icc 0 t) :=
    hh.comp NNReal.continuous_coe.continuousOn fun s hs ↦
      ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
  have hdiff := (hP.sub hM).div_const 4
  rw [← integral_sub (integrableOn_cont_mul_Ioc hh_nn (hgP t))
      (integrableOn_cont_mul_Ioc hh_nn (hgM t)), ← integral_div,
    setIntegral_congr_fun measurableSet_Ioc (g := fun s : ℝ≥0 ↦ h (s : ℝ) * (σ₁ s * σ₂ s))
      fun _ _ ↦ by ring] at hdiff
  refine hdiff.congr fun k ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pathwise_frechet_ito_stopped_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {t : ℝ≥0} {x σ_vec : ℝ≥0 → E} {L₁ : ℝ}
    {N : ℕ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition t (grid k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (grid k) : ℝ)) atTop (𝓝 0)) (hcx : Continuous x)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ E)
    (hσ_lp : ∀ i : Fin d, MemLp (fun s ↦ (e.coord i).toContinuousLinearMap (σ_vec s)) 2
      (nnvolume.restrict (Ioc 0 t)))
    (hS₁ : Tendsto (fun k ↦ ∑ l : Fin (N k),
      fderiv ℝ F (x (grid k l.castSucc)) (x (grid k l.succ) - x (grid k l.castSucc))) atTop (𝓝 L₁))
    (hcross : ∀ (i j : Fin d) (h : ℝ → ℝ), ContinuousOn h (Icc 0 (t : ℝ)) →
      Tendsto (fun k ↦ ∑ l : Fin (N k), h (grid k l.castSucc : ℝ) *
        (((e.coord i).toContinuousLinearMap (x (grid k l.succ)) -
            (e.coord i).toContinuousLinearMap (x (grid k l.castSucc))) *
          ((e.coord j).toContinuousLinearMap (x (grid k l.succ)) -
            (e.coord j).toContinuousLinearMap (x (grid k l.castSucc)))))
        atTop (𝓝 (∫ s in Ioc 0 t, h (s : ℝ) * ((e.coord i).toContinuousLinearMap (σ_vec s) *
          (e.coord j).toContinuousLinearMap (σ_vec s)) ∂nnvolume))) :
    F (x t) - F (x 0) = L₁ +
      ∫ s in Ioc 0 t, (1 / 2) * fderiv ℝ (fderiv ℝ F) (x s) (σ_vec s) (σ_vec s) ∂nnvolume := by
  let c (i : Fin d) : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  let dx (k : ℕ) (l : Fin (N k)) : E := x (grid k l.succ) - x (grid k l.castSucc)
  let hij (i j : Fin d) (r : ℝ) : ℝ := (1 / 2) * fderiv ℝ (fderiv ℝ F) (x r.toNNReal) (e i) (e j)
  have hhij_cont (i j : Fin d) : Continuous (hij i j) :=
    continuous_const.mul ((((ContinuousLinearMap.apply ℝ ℝ (e j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))).continuous.comp
      ((hF.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)).comp
      (hcx.comp continuous_real_toNNReal))
  let S₁ (k : ℕ) : ℝ := ∑ l : Fin (N k), fderiv ℝ F (x (grid k l.castSucc)) (dx k l)
  let S₂ (k : ℕ) : ℝ :=
    ∑ l : Fin (N k), (1 / 2) * fderiv ℝ (fderiv ℝ F) (x (grid k l.castSucc)) (dx k l) (dx k l)
  have hS₂_eq (k : ℕ) : S₂ k = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin (N k),
      hij i j (grid k l.castSucc : ℝ) * ((c i (x (grid k l.succ)) - c i (x (grid k l.castSucc))) *
        (c j (x (grid k l.succ)) - c j (x (grid k l.castSucc)))) := by
    trans ∑ l : Fin (N k), ∑ i : Fin d, ∑ j : Fin d, hij i j (grid k l.castSucc : ℝ) *
      ((c i (x (grid k l.succ)) - c i (x (grid k l.castSucc))) *
        (c j (x (grid k l.succ)) - c j (x (grid k l.castSucc))))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [clm2_apply_self_eq_basis_sum e (fderiv ℝ (fderiv ℝ F) (x (grid k l.castSucc)))
        (dx k l) (dx k l), Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_sub (c i), ← map_sub (c j)]; dsimp only [hij, c, dx]; rw [Real.toNNReal_coe]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hS₂_lim : Tendsto S₂ atTop (𝓝 (∫ s in Ioc 0 t,
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (x s) (σ_vec s) (σ_vec s) ∂nnvolume)) := by
    have h_in (i : Fin d) := integrableOn_and_setIntegral_finset_sum Finset.univ fun j _ ↦
      integrableOn_cont_mul_Ioc ((hhij_cont i j).comp NNReal.continuous_coe).continuousOn
        ((hσ_lp i).integrable_mul (hσ_lp j))
    have h_out := integrableOn_and_setIntegral_finset_sum Finset.univ fun i _ ↦ (h_in i).1
    rw [show (∫ s in Ioc 0 t,
          (1 / 2) * fderiv ℝ (fderiv ℝ F) (x s) (σ_vec s) (σ_vec s) ∂nnvolume) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ s in Ioc 0 t,
          hij i j (s : ℝ) * (c i (σ_vec s) * c j (σ_vec s)) ∂nnvolume by
      refine (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans
        (h_out.2.trans (Finset.sum_congr rfl fun i _ ↦ (h_in i).2))
      rw [clm2_apply_self_eq_basis_sum e (fderiv ℝ (fderiv ℝ F) (x s)) (σ_vec s) (σ_vec s),
        Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Function.comp_apply, Pi.mul_apply, hij, c]; rw [Real.toNNReal_coe]; ring]
    exact (tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦
      hcross i j (hij i j) (hhij_cont i j).continuousOn).congr fun k ↦ (hS₂_eq k).symm
  let rem (k : ℕ) : ℝ := ∑ l : Fin (N k), (F (x (grid k l.succ)) - F (x (grid k l.castSucc)) -
    fderiv ℝ F (x (grid k l.castSucc)) (dx k l) -
    (1 / 2) * fderiv ℝ (fderiv ℝ F) (x (grid k l.castSucc)) (dx k l) (dx k l))
  have hdecomp (k : ℕ) : F (x t) - F (x 0) = S₁ k + S₂ k + rem k := by
    have htel := Fin.sum_univ_succ_sub_castSucc fun l ↦ F (x (grid k l))
    rw [(hπ k).last_eq, (hπ k).zero_eq] at htel; rw [← htel]
    dsimp only [S₁, S₂, rem]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε₀ hε₀
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hcx.continuousOn
    let Q (k : ℕ) : ℝ :=
      ∑ l : Fin (N k), ∑ i : Fin d, (c i (x (grid k l.succ)) - c i (x (grid k l.castSucc))) ^ 2
    let Qlim : ℝ := ∑ i : Fin d, ∫ s in Ioc 0 t, (1 : ℝ) * (c i (σ_vec s) * c i (σ_vec s)) ∂nnvolume
    have hQ_tendsto : Tendsto Q atTop (𝓝 Qlim) :=
      (tendsto_sum_finset Finset.univ fun i _ ↦ hcross i i (fun _ ↦ 1) continuousOn_const).congr
        fun k ↦ by
          dsimp only [Q]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hQ_tendsto 1 zero_lt_one
    let C_b : ℝ := ∑ j : Fin d, ‖e j‖ ^ 2; have hCb_nn : 0 ≤ C_b := sum_nonneg fun _ _ ↦ sq_nonneg _
    let C_tot : ℝ := C_b * (|Qlim| + 1) + 1; have hCtot_pos : 0 < C_tot := by positivity
    let ε : ℝ := ε₀ / (2 * C_tot)
    obtain ⟨δ, hδ, htay⟩ := frechet_second_order_taylor_closedBall hF M (by positivity : 0 < ε)
    obtain ⟨η, hη, huc_x⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := (0 : ℝ≥0))
      (b := t)).uniformContinuousOn_of_continuous hcx.continuousOn) δ hδ
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hmesh η hη; refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hQk_le : Q k ≤ |Qlim| + 1 := by
      have hd := hK₁ k ((le_max_left K₁ K₂).trans hk)
      rw [Real.dist_eq] at hd; linarith [abs_sub_abs_le_abs_sub (Q k) Qlim, le_abs_self (Q k)]
    have hmesh_k : (partitionMesh (grid k) : ℝ) < η := by
      simpa [Real.dist_eq, abs_of_nonneg (NNReal.coe_nonneg _)] using
        hK₂ k ((le_max_right K₁ K₂).trans hk)
    have hstep_le (l : Fin (N k)) :
        |F (x (grid k l.succ)) - F (x (grid k l.castSucc)) -
          fderiv ℝ F (x (grid k l.castSucc)) (dx k l) -
          (1 / 2) * fderiv ℝ (fderiv ℝ F) (x (grid k l.castSucc)) (dx k l) (dx k l)| ≤
          ε * (C_b * ∑ i : Fin d, (c i (x (grid k l.succ)) - c i (x (grid k l.castSucc))) ^ 2) := by
      have hl0 := (hπ k).mem_Icc l.castSucc; have hl1 := (hπ k).mem_Icc l.succ
      have hx0 : x (grid k l.castSucc) ∈ Metric.closedBall (0 : E) M := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hM _ hl0
      have hx1 : x (grid k l.succ) ∈ Metric.closedBall (0 : E) M := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hM _ hl1
      have hle_step :
          (grid k l.succ : ℝ) - (grid k l.castSucc : ℝ) ≤ (partitionMesh (grid k) : ℝ) := by
        rw [← NNReal.coe_sub ((hπ k).monotone (Fin.castSucc_le_succ l)), partitionMesh_def]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup
          (f := fun j : Fin (N k) ↦ grid k j.succ - grid k j.castSucc) (Finset.mem_univ l))
      have hdist_grid : dist (grid k l.castSucc) (grid k l.succ) < η := by
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ((hπ k).monotone (Fin.castSucc_le_succ l))))]
        exact hle_step.trans_lt hmesh_k
      have hdx : ‖dx k l‖ ≤ δ := by
        have hlt := huc_x (grid k l.castSucc) hl0 (grid k l.succ) hl1 hdist_grid
        rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
      refine (htay _ hx0 _ hx1 hdx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (norm_sq_le_basis_coord_sum_sq e _).trans_eq (congrArg (C_b * ·)
        (Finset.sum_congr rfl fun i _ ↦ ?_))
      change (e.coord i (dx k l)) ^ 2 = _; rw [map_sub]; rfl
    rw [Real.dist_eq, sub_zero]
    have hsum_le : |rem k| ≤ ε * (C_b * Q k) := by
      dsimp only [rem, Q]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun l _ ↦ hstep_le l).trans_eq (by rw [← mul_sum, ← mul_sum]))
    have h1 : C_b * Q k ≤ C_tot := by
      dsimp only [C_tot]; nlinarith [mul_le_mul_of_nonneg_left hQk_le hCb_nn]
    have h2 : ε * C_tot = ε₀ / 2 := by dsimp only [ε]; field_simp
    nlinarith [show 0 ≤ ε by positivity]
  exact tendsto_nhds_unique tendsto_const_nhds (by
    simpa only [add_zero] using ((hS₁.add hS₂_lim).add hrem_zero).congr fun k ↦ (hdecomp k).symm)

end TaylorAndPolarization

/-! ### Section 3: Global `C²(E)` and open-domain `C²(U)` Fréchet Itô formulas -/

section FrechetItoFormulas
namespace ProbabilityTheory.IsFiniteDimItoProcess
section

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → E} {b σ X : ℝ≥0 → Ω → E}

private abbrev itoDrift (F : E → ℝ) (b σ X : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) : ℝ :=
  fderiv ℝ F (X s ω) (b s ω) + (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω)

private abbrev itoDiffLeft (F : E → ℝ) (σ X : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) : ℝ :=
  fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)

/-- Chain-rule local Brownian integrability of `s ω ↦ fderiv ℝ F (predictableLeftSample X s ω)
(σ s ω)` on an open domain `U ⊆ E` when `X` stays in `U` almost surely for all time. -/
theorem locallyBrownianIntegrable_fderiv_on (h : IsFiniteDimItoProcess hW X₀ b σ X)
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) := by
  let mE : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E; let e := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  have hpred_X := isStronglyPredictable_predictableLeftSample h.stronglyAdapted
  have hdf_contOn : ContinuousOn (fderiv ℝ F) U :=
    (hF.fderivWithin hU.uniqueDiffOn (m := 1) le_rfl).continuousOn.congr fun _ hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hcoord (i : Fin (Module.finrank ℝ E)) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (e i) * c i (σ s ω)) := by
    have hg_pred :
        IsStronglyPredictable ℱ (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (e i)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((measurable_fderiv_apply_const ℝ F (e i)).comp hpred_X.measurable).stronglyMeasurable
    have hg_cont :
        ∀ᵐ ω ∂P, Continuous (fun s ↦ fderiv ℝ F (predictableLeftSample X s ω) (e i)) := by
      filter_upwards [h.ae_continuous, hX_mem] with _ hcω hmemω
      exact (((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp_continuousOn
        hdf_contOn).comp_continuous hcω hmemω).congr fun s ↦ by
        dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
        rw [predictableLeftSample_eq_of_continuous hcω s]
    exact (h.diff_locallyBrownianIntegrable (c i)).mul_continuous_predictable hg_pred hg_cont
  have hsum := locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ hcoord i
  rwa [show (fun s ω ↦ ∑ i : Fin (Module.finrank ℝ E),
      fderiv ℝ F (predictableLeftSample X s ω) (e i) * c i (σ s ω)) = itoDiffLeft F σ X from
    funext₂ fun s ω ↦ (clm_apply_eq_basis_sum e _ (σ s ω)).symm] at hsum

/-- Chain-rule local Brownian integrability for globally `C²` functions `F : E → ℝ`. -/
theorem locallyBrownianIntegrable_fderiv (h : IsFiniteDimItoProcess hW X₀ b σ X)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) :=
  h.locallyBrownianIntegrable_fderiv_on isOpen_univ hF.contDiffOn (.of_forall fun _ _ ↦ mem_univ _)

private lemma ae_integrableOn_ito_drift_parts_on (h : IsFiniteDimItoProcess hW X₀ b σ X)
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω)) (Ioc 0 t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω))
        (Ioc 0 t) nnvolume := by
  let e := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  have hdf1 : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    (hF.fderivWithin hU.uniqueDiffOn (m := 1) le_rfl).congr fun _ hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hddf0 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U :=
    (hdf1.fderivWithin hU.uniqueDiffOn (m := 0) le_rfl).continuousOn.congr fun _ hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  filter_upwards [h.ae_continuous, hX_mem, ae_all_iff.mpr fun i ↦ h.drift_integrableOn (c i),
    ae_all_iff.mpr fun i ↦ (h.diff_locallyBrownianIntegrable (c i)).ae_memLp_timeMeasure]
    with ω hcω hmemω hbω hσlp t
  have hmap : MapsTo (fun s ↦ X s ω) (Icc 0 t) U := fun s _ ↦ hmemω s
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ fderiv ℝ F (X s ω) (b s ω)) =
        fun s ↦ ∑ i, fderiv ℝ F (X s ω) (e i) * c i (b s ω) from
      funext fun s ↦ clm_apply_eq_basis_sum e (fderiv ℝ F (X s ω)) (b s ω)]
    exact (integrableOn_and_setIntegral_finset_sum Finset.univ fun i _ ↦
      integrableOn_cont_mul_Ioc (((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp_continuousOn
        hdf1.continuousOn).comp hcω.continuousOn hmap) (hbω i t)).1
  · rw [show (fun s ↦ (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω)) = fun s ↦
        ∑ i, ∑ j, ((1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (e i) (e j)) *
          (c i (σ s ω) * c j (σ s ω)) by
      ext s; rw [clm2_apply_self_eq_basis_sum e _ (σ s ω) (σ s ω), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring]
    refine (integrableOn_and_setIntegral_finset_sum Finset.univ fun i _ ↦ ?_).1
    refine (integrableOn_and_setIntegral_finset_sum Finset.univ fun j _ ↦
      integrableOn_cont_mul_Ioc ?_ ?_).1
    · exact continuousOn_const.mul ((((ContinuousLinearMap.apply ℝ ℝ (e j)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))).continuous.comp_continuousOn
        hddf0).comp hcω.continuousOn hmap)
    · have hlp (k : Fin (Module.finrank ℝ E)) :
          MemLp (fun s ↦ c k (σ s ω)) 2 (nnvolume.restrict (Ioc 0 t)) := by
        simpa only [timeMeasure_eq_nnvolume_restrict] using hσlp k t
      exact (hlp i).integrable_mul (hlp j)

private lemma ito_formula_contDiff_fixed_time (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {F : E → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0) :
    (fun ω ↦ F (X t ω)) =ᵐ[P] fun ω ↦ F (X₀ ω) + (∫ s in Ioc 0 t, itoDrift F b σ X s ω ∂nnvolume) +
      hW.localItoIntegral (itoDiffLeft F σ X) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; let d := Module.finrank ℝ E
  let e := Module.finBasis ℝ E; let c (i : Fin d) : E →L[ℝ] ℝ := (e.coord i).toContinuousLinearMap
  let mE : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdf_cont : Continuous (fderiv ℝ F) := (hF.fderiv_right (m := 1) le_rfl).continuous
  let Gi (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := fderiv ℝ F (X s ω) (e i)
  have hGi_cont (i : Fin d) : Continuous (fun x : E ↦ fderiv ℝ F x (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp hdf_cont
  have hS_sum := tendstoInMeasure_finset_sum_real (Finset.univ : Finset (Fin d)) fun i _ ↦
    hW.tendstoInMeasure_dyadic_riemannIto_local hc (G := Gi i)
      (fun s ↦ (hGi_cont i).measurable.comp (h.stronglyAdapted s).measurable)
      (h.ae_continuous.mono fun _ hcω ↦ (hGi_cont i).comp hcω)
      (h.adapted_linear (c i)) (h.diff_locallyBrownianIntegrable (c i))
      ((h.drift_integrableOn (c i)).mono fun _ hi ↦ (integrableOn_Iic_iff_Ioc t).mpr (hi t))
      ((h.ae_forall_linear_Iic hc (c i)).mono fun _ hall s _ ↦ hall s)
  have hGi_loc (i : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ predictableLeftSample (Gi i) s ω * c i (σ s ω)) :=
    (h.diff_locallyBrownianIntegrable (c i)).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample fun s ↦
        (hGi_cont i).comp_stronglyMeasurable (h.stronglyAdapted s))
      (h.ae_continuous.mono fun _ hcω ↦ ((hGi_cont i).comp hcω).congr fun s ↦ by
        dsimp only [Function.comp_apply, Gi]
        exact (predictableLeftSample_eq_of_continuous (X := Gi i) ((hGi_cont i).comp hcω) s).symm)
  have hI_sum_eq : (fun u ω ↦ ∑ i : Fin d,
      hW.localItoIntegral (fun s ω' ↦ predictableLeftSample (Gi i) s ω' * c i (σ s ω')) u ω) ≡ᵐ[P]
      hW.localItoIntegral (itoDiffLeft F σ X) :=
    (localItoIntegral_finset_sum_indist hW hc Finset.univ fun i _ ↦ hGi_loc i).symm.trans
      (hW.localItoIntegral_congr_indist hc
        (locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ hGi_loc i)
        (h.locallyBrownianIntegrable_fderiv hF).isStronglyPredictable
        fun _ ↦ h.ae_continuous.mono fun ω hcω ↦ .of_forall fun s ↦ by
          rw [itoDiffLeft, clm_apply_eq_basis_sum e _ (σ s ω)]; refine sum_congr rfl fun i _ ↦ ?_
          rw [predictableLeftSample_eq_of_continuous (X := Gi i) ((hGi_cont i).comp hcω) s,
            predictableLeftSample_eq_of_continuous hcω s])
  obtain ⟨ν, hν_st, -, hν_ev, hσ_bi⟩ := exists_finset_localizing_stopping
    (Finset.univ : Finset (Fin d)) fun i _ ↦ h.diff_locallyBrownianIntegrable (c i)
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω → F (X t ω) - F (X 0 ω) =
      hW.localItoIntegral (itoDiffLeft F σ X) t ω +
        ∫ s in Ioc 0 t, itoDrift F b σ X s ω ∂nnvolume := by
    let σR (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ ν R ω then c i (σ s ω) else 0
    let η : (Fin d × Fin d) × Bool → ℝ≥0 → Ω → ℝ := fun q ↦
      match q.2 with | true => σR q.1.1 + σR q.1.2 | false => σR q.1.1 - σR q.1.2
    have hη_bi (q : (Fin d × Fin d) × Bool) : BrownianIntegrable ℱ P (η q) := by
      rcases q with ⟨⟨i, j⟩, (_ | _)⟩
      · exact (hσ_bi i (Finset.mem_univ i) R).sub (hσ_bi j (Finset.mem_univ j) R)
      · exact (hσ_bi i (Finset.mem_univ i) R).add (hσ_bi j (Finset.mem_univ j) R)
    obtain ⟨φ, hφ, hqv_all⟩ := exists_strictMono_ae_finset_quadVar hW hc
      (Finset.univ : Finset ((Fin d × Fin d) × Bool)) (fun q _ ↦ hη_bi q) hπ hmesh
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS_sum.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [h.ae_continuous, ae_all_iff.mpr fun i ↦ h.drift_integrableOn (c i),
      ae_all_iff.mpr fun i ↦ h.ae_forall_linear_Iic hc (c i),
      ae_all_iff.mpr fun i ↦ (h.diff_locallyBrownianIntegrable (c i)).ae_memLp_timeMeasure,
      ae_all_iff.mpr fun i ↦ hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc
        (h.diff_locallyBrownianIntegrable (c i)) (hν_st R) (hσ_bi i (Finset.mem_univ i) R),
      ae_all_iff.mpr fun p : Fin d × Fin d ↦ hW.itoIntegral_add_indist hc
        (hσ_bi p.1 (Finset.mem_univ _) R) (hσ_bi p.2 (Finset.mem_univ _) R),
      ae_all_iff.mpr fun p : Fin d × Fin d ↦ hW.itoIntegral_sub_indist hc
        (hσ_bi p.1 (Finset.mem_univ _) R) (hσ_bi p.2 (Finset.mem_univ _) R), hqv_all, hS_ae,
      hI_sum_eq.ae_eq_eval t, h.ae_integrableOn_ito_drift_parts_on isOpen_univ hF.contDiffOn
        (.of_forall fun _ _ ↦ Set.mem_univ _)]
      with ω hcX hbω hXω hσlp hstop hlin_add hlin_sub hqvω hSω hIeq hd_parts htν
    let n_seq (k : ℕ) := φ (ψ k); let grid (k : ℕ) := uniformNNRealGrid t (n_seq k)
    have hZ_decomp (i : Fin d) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
        c i (X r.toNNReal ω) = hW.itoIntegral (σR i) r.toNNReal ω +
          (c i (X 0 ω) + ∫ u in Ioc 0 (min r.toNNReal t), c i (b u ω) ∂nnvolume) := by
      have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hst : stoppedProcess (hW.localItoIntegral fun s ω' ↦ c i (σ s ω')) (ν R) r.toNNReal ω =
          hW.itoIntegral (σR i) r.toNNReal ω := hstop i r.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htν.le)] at hst
      rw [hXω i r.toNNReal, hst, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
    have hcross (i j : Fin d) (hh_fn : ℝ → ℝ) (hh : ContinuousOn hh_fn (Icc 0 (t : ℝ))) :
        Tendsto (fun k ↦ ∑ l : Fin (2 ^ (n_seq k)), hh_fn (grid k l.castSucc : ℝ) *
          ((c i (X (grid k l.succ) ω) - c i (X (grid k l.castSucc) ω)) *
            (c j (X (grid k l.succ) ω) - c j (X (grid k l.castSucc) ω))))
          atTop (𝓝 (∫ s in Ioc 0 t, hh_fn (s : ℝ) * (c i (σ s ω) * c j (σ s ω)) ∂nnvolume)) := by
      obtain ⟨hgP, hqP⟩ := hqvω ((i, j), true) (Finset.mem_univ _)
      obtain ⟨hgM, hqM⟩ := hqvω ((i, j), false) (Finset.mem_univ _)
      have hAP := continuousOn_and_bv_real_integral (c i (X 0 ω) + c j (X 0 ω))
        ((hbω i t).add (hbω j t))
      have hAM := continuousOn_and_bv_real_integral (c i (X 0 ω) - c j (X 0 ω))
        ((hbω i t).sub (hbω j t))
      have hqvZ_P : HasPathwiseQuadVarAlong (fun r ↦ c i (X r.toNNReal ω) + c j (X r.toNNReal ω))
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgP) 0 (t : ℝ) atTop (fun k l ↦ (grid k l : ℝ)) :=
        hasPathwiseQuadVarAlong_congr_Icc ((hasPathwiseQuadVarAlong_comp_nat hqP
          hψ).add_of_boundedVariationOn t.coe_nonneg hAP.1 hAP.2) fun r hr ↦ by
            have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
            have hp : hW.itoIntegral (σR i + σR j) r.toNNReal ω =
                hW.itoIntegral (σR i) r.toNNReal ω + hW.itoIntegral (σR j) r.toNNReal ω :=
              hlin_add (i, j) r.toNNReal
            dsimp only [Pi.add_apply, η]; rw [hp, hZ_decomp i r hr, hZ_decomp j r hr,
              min_eq_left hr_le, integral_add ((hbω i t).mono_set (Ioc_subset_Ioc_right hr_le))
                ((hbω j t).mono_set (Ioc_subset_Ioc_right hr_le))]; ring
      have hqvZ_M : HasPathwiseQuadVarAlong (fun r ↦ c i (X r.toNNReal ω) - c j (X r.toNNReal ω))
          (densityStieltjes (fun _ ↦ sq_nonneg _) hgM) 0 (t : ℝ) atTop (fun k l ↦ (grid k l : ℝ)) :=
        hasPathwiseQuadVarAlong_congr_Icc ((hasPathwiseQuadVarAlong_comp_nat hqM
          hψ).add_of_boundedVariationOn t.coe_nonneg hAM.1 hAM.2) fun r hr ↦ by
            have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
            have hm : hW.itoIntegral (σR i - σR j) r.toNNReal ω =
                hW.itoIntegral (σR i) r.toNNReal ω - hW.itoIntegral (σR j) r.toNNReal ω :=
              hlin_sub (i, j) r.toNNReal
            dsimp only [Pi.add_apply, Pi.sub_apply, η]; rw [hm, hZ_decomp i r hr, hZ_decomp j r hr,
              min_eq_left hr_le, integral_sub ((hbω i t).mono_set (Ioc_subset_Ioc_right hr_le))
                ((hbω j t).mono_set (Ioc_subset_Ioc_right hr_le))]; ring
      have hpol := tendsto_polarized_cross_of_quadVar_add_sub
        (Z₁ := fun r ↦ c i (X r.toNNReal ω)) (Z₂ := fun r ↦ c j (X r.toNNReal ω)) hqvZ_P hqvZ_M hh
      rw [setIntegral_congr_fun measurableSet_Ioc
        (g := fun s : ℝ≥0 ↦ hh_fn (s : ℝ) * (c i (σ s ω) * c j (σ s ω))) fun s hs ↦ by
          dsimp only [σR]; split_ifs with hle
          · rfl
          · exact absurd ((WithTop.coe_le_coe.mpr hs.2).trans htν.le) hle] at hpol
      exact hpol.congr fun k ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [Real.toNNReal_coe]
    have hGi_b_int (i : Fin d) :
        IntegrableOn (fun s ↦ Gi i s ω * c i (b s ω)) (Ioc 0 t) nnvolume :=
      integrableOn_cont_mul_Ioc ((hGi_cont i).comp hcX).continuousOn (hbω i t)
    have hL₁_lim : Tendsto (fun k ↦ ∑ l : Fin (2 ^ (n_seq k)),
        fderiv ℝ F (X (grid k l.castSucc) ω) (X (grid k l.succ) ω - X (grid k l.castSucc) ω))
        atTop (𝓝 (hW.localItoIntegral (itoDiffLeft F σ X) t ω +
          ∫ s in Ioc 0 t, fderiv ℝ F (X s ω) (b s ω) ∂nnvolume)) := by
      rw [show hW.localItoIntegral (itoDiffLeft F σ X) t ω +
          ∫ s in Ioc 0 t, fderiv ℝ F (X s ω) (b s ω) ∂nnvolume =
          ∑ i : Fin d, (hW.localItoIntegral
            (fun s ω' ↦ predictableLeftSample (Gi i) s ω' * c i (σ s ω')) t ω +
            ∫ s in Iic t, Gi i s ω * c i (b s ω) ∂nnvolume) by
        rw [Finset.sum_add_distrib, hIeq]; congr 1; simp_rw [integral_Iic_eq_Ioc]
        rw [← (integrableOn_and_setIntegral_finset_sum Finset.univ fun i _ ↦ hGi_b_int i).2]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
          clm_apply_eq_basis_sum e (fderiv ℝ F (X s ω)) (b s ω)]
      refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [clm_apply_eq_basis_sum e (fderiv ℝ F (X (grid k l.castSucc) ω))
        (X (grid k l.succ) ω - X (grid k l.castSucc) ω)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change _ = fderiv ℝ F (X (grid k l.castSucc) ω) (e i) * c i _; rw [map_sub (c i)]
        dsimp only [Gi, grid]; simp only [uniformNNRealGrid_apply, Fin.val_castSucc]; rfl
    have hσ_lp_ω (i : Fin d) : MemLp (fun s ↦ c i (σ s ω)) 2 (nnvolume.restrict (Ioc 0 t)) := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using hσlp i t
    have hpath := pathwise_frechet_ito_stopped_identity hF (fun k ↦ hπ (n_seq k))
      (hmesh.comp (hφ.comp hψ).tendsto_atTop) hcX e hσ_lp_ω hL₁_lim hcross
    dsimp only [itoDrift]; rw [integral_add (hd_parts t).1 (hd_parts t).2]; linarith
  filter_upwards [h.zero_ae_eq, hν_ev t, ae_all_iff.mpr hon_R] with ω h0 ⟨R, hR⟩ hon
  have h1 := hon R hR; rw [h0] at h1; linarith

/-- **Global `C²(E)` Fréchet Itô formula** on any finite-dimensional real normed space `E`. -/
theorem ito_formula_contDiff (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) = F (X₀ ω) +
      (∫ s in Ioc 0 t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω)) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ s ω')) t ω := by
  refine (indist_iff_forall_ae_eq (h.ae_continuous.mono fun _ hcω ↦ hF.continuous.comp hcω) ?_).mpr
    (h.ito_formula_contDiff_fixed_time hc hF)
  filter_upwards [h.ae_integrableOn_ito_drift_parts_on isOpen_univ hF.contDiffOn
      (.of_forall fun _ _ ↦ Set.mem_univ _),
    hW.ae_continuous_localItoIntegral hc (h.locallyBrownianIntegrable_fderiv hF)] with _ hdω hIω
  exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable
    fun t ↦ (hdω t).1.add (hdω t).2)).add hIω

/-- Closure of `IsFiniteDimItoProcess` under composition with any globally `C²` map `F : E → ℝ`. -/
theorem comp_contDiff (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    IsFiniteDimItoProcess hW (fun ω ↦ F (X₀ ω))
      (fun s ω ↦ fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω))
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) (fun t ω ↦ F (X t ω)) :=
  isFiniteDimItoProcess_real_of_decomp hc (h.ae_continuous.mono fun _ hcω ↦ hF.continuous.comp hcω)
    (h.zero_ae_eq.mono fun _ h0 ↦ congrArg F h0)
    (fun t ↦ (hF.continuous.comp_stronglyMeasurable (h.stronglyAdapted t)).measurable)
    ((h.ae_integrableOn_ito_drift_parts_on isOpen_univ hF.contDiffOn
      (.of_forall fun _ _ ↦ Set.mem_univ _)).mono fun _ hd t ↦ (hd t).1.add (hd t).2)
    (h.locallyBrownianIntegrable_fderiv hF)
    fun t ↦ (h.ito_formula_contDiff hc hF).mono fun _ hito ↦ hito t

/-- **Open-domain `C²(U)` Fréchet Itô formula** (`IsOpen U`, `ContDiffOn ℝ 2 F U`, and
`∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U`) on any finite-dimensional real normed space `E`. -/
theorem ito_formula_contDiffOn (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) = F (X₀ ω) +
      (∫ s in Ioc 0 t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω)) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ s ω')) t ω := by
  have hHF := h.locallyBrownianIntegrable_fderiv_on hU hF hX_mem
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hF
  choose W_n g_n hWn_open hKn_sub _ hgn_c2 hgn_eq using hext
  have hloc_eq (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂P, (∀ s ≤ t, X s ω ∈ W_n n) →
      hW.localItoIntegral (itoDiffLeft F σ X) t ω =
        hW.localItoIntegral (itoDiffLeft (g_n n) σ X) t ω := by
    have hHg := h.locallyBrownianIntegrable_fderiv (hgn_c2 n)
    filter_upwards [h.ae_continuous, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hsub hzero hmemW
    have h0 := hzero fun s hs ↦ by
      have hdg : fderiv ℝ (g_n n) (X s ω) = fderiv ℝ F (X s ω) := Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem ((hWn_open n).mem_nhds (hmemW s hs.2)) fun y hy ↦ hgn_eq n y hy)
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s, hdg, sub_self]
    dsimp only [Pi.sub_apply] at hsub; linarith
  have hpoint (t : ℝ≥0) : (fun ω ↦ F (X t ω)) =ᵐ[P] fun ω ↦ F (X₀ ω) +
      (∫ s in Ioc 0 t, itoDrift F b σ X s ω ∂nnvolume) +
        hW.localItoIntegral (itoDiffLeft F σ X) t ω := by
    filter_upwards [h.ae_continuous, h.zero_ae_eq, hX_mem,
      ae_all_iff.mpr fun n ↦ h.ito_formula_contDiff hc (hgn_c2 n),
      ae_all_iff.mpr fun n ↦ hloc_eq n t] with ω hcX h0 hmem hgn_ito hlocω
    obtain ⟨S_fin, hS_fin⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image_of_continuousOn
      hcX.continuousOn).elim_finite_subcover (openExhaustion U) (isOpen_openExhaustion U)
      fun x ⟨s, _, hxs⟩ ↦ Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s))
    let n := S_fin.sup id; have hmemW (s : ℝ≥0) (hs : s ≤ t) : X s ω ∈ W_n n := by
      obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkS) hxk))
    have h1 := hgn_ito n t
    rw [hgn_eq n _ (hmemW t le_rfl), hgn_eq n _ (h0 ▸ hmemW 0 zero_le), ← hlocω n hmemW] at h1
    refine h1.trans (congrArg (fun v ↦ F (X₀ ω) + v + _)
      (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_))
    have hdg_ev : fderiv ℝ (g_n n) =ᶠ[𝓝 (X s ω)] fderiv ℝ F := by
      filter_upwards [(hWn_open n).mem_nhds (hmemW s hs.2)] with y hy
      exact Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem ((hWn_open n).mem_nhds hy) fun z hz ↦ hgn_eq n z hz)
    simp only [itoDrift, hdg_ev.self_of_nhds, hdg_ev.fderiv_eq]
  refine (indist_iff_forall_ae_eq ((h.ae_continuous.and hX_mem).mono fun _ ⟨hcω, hm⟩ ↦
    hF.continuousOn.comp_continuous hcω hm) ?_).mpr hpoint
  filter_upwards [h.ae_integrableOn_ito_drift_parts_on hU hF hX_mem,
    hW.ae_continuous_localItoIntegral hc hHF] with _ hdω hIω
  exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable
    fun t ↦ (hdω t).1.add (hdω t).2)).add hIω

/-- Strongly predictable specialization of `ito_formula_contDiffOn`. -/
theorem ito_formula_contDiffOn_predictable (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hσF_pred : IsStronglyPredictable ℱ (fun s ω ↦ fderiv ℝ F (X s ω) (σ s ω))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) = F (X₀ ω) +
      (∫ s in Ioc 0 t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (σ s ω) (σ s ω)) ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ fderiv ℝ F (X s ω') (σ s ω')) t ω := by
  have hcongr := hW.localItoIntegral_congr_indist hc
    (h.locallyBrownianIntegrable_fderiv_on hU hF hX_mem) hσF_pred
    fun _ ↦ h.ae_continuous.mono fun _ hcω ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [h.ito_formula_contDiffOn hc hU hF hX_mem, hcongr] with _ hito heq t
  rw [← heq t]; exact hito t

/-- **`L²` `IsBrownianItoProcess` upgrade of `ito_formula_contDiffOn`**. -/
theorem ito_formula_contDiffOn_isBrownianItoProcess (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hX_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hFX_ad : Adapted ℱ (fun t ω ↦ F (X t ω)))
    (hF₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ F (X₀ ω))) (hF₀_lp : MemLp (fun ω ↦ F (X₀ ω)) 2 P)
    (hbF : BrownianIntegrable ℱ P (fun t ω ↦ fderiv ℝ F (X t ω) (b t ω) +
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (X t ω) (σ t ω) (σ t ω)))
    (hσF : BrownianIntegrable ℱ P (fun t ω ↦ fderiv ℝ F (X t ω) (σ t ω))) :
    IsBrownianItoProcess hW (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ fderiv ℝ F (X t ω) (b t ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X t ω) (σ t ω) (σ t ω))
      (fun t ω ↦ fderiv ℝ F (X t ω) (σ t ω)) (fun t ω ↦ F (X t ω)) := by
  refine isBrownianItoProcess_iff.mpr ⟨hF₀_sm, hF₀_lp, hbF, hσF,
    fun t ↦ (hFX_ad t).stronglyMeasurable,
    (h.ae_continuous.and hX_mem).mono fun _ ⟨hcω, hm⟩ ↦ hF.continuousOn.comp_continuous hcω hm,
    fun t ↦ ?_⟩
  filter_upwards [h.ito_formula_contDiffOn_predictable hc hU hF hX_mem hσF.isStronglyPredictable,
    (hW.localItoIntegral_eq_itoIntegral_indist hc hσF).ae_eq_eval t] with _ hito hIeq
  rw [hito t, hIeq, timeMeasure_eq_nnvolume_restrict]

/-- Global `C²(E)` `L²` `IsBrownianItoProcess` upgrade of `ito_formula_contDiff`. -/
theorem ito_formula_contDiff_isBrownianItoProcess (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsFiniteDimItoProcess hW X₀ b σ X) {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hF₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ F (X₀ ω))) (hF₀_lp : MemLp (fun ω ↦ F (X₀ ω)) 2 P)
    (hbF : BrownianIntegrable ℱ P (fun t ω ↦ fderiv ℝ F (X t ω) (b t ω) +
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (X t ω) (σ t ω) (σ t ω)))
    (hσF : BrownianIntegrable ℱ P (fun t ω ↦ fderiv ℝ F (X t ω) (σ t ω))) :
    IsBrownianItoProcess hW (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ fderiv ℝ F (X t ω) (b t ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X t ω) (σ t ω) (σ t ω))
      (fun t ω ↦ fderiv ℝ F (X t ω) (σ t ω)) (fun t ω ↦ F (X t ω)) :=
  h.ito_formula_contDiffOn_isBrownianItoProcess hc isOpen_univ hF.contDiffOn
    (.of_forall fun _ _ ↦ Set.mem_univ _)
    (fun t ↦ (hF.continuous.comp_stronglyMeasurable (h.stronglyAdapted t)).measurable)
    hF₀_sm hF₀_lp hbF hσF

end
end ProbabilityTheory.IsFiniteDimItoProcess
end FrechetItoFormulas

/-! ### Section 4: Continuous bilinear Itô product rule -/

section BilinearProductRule

private lemma isStronglyPredictable_of_linear {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → E} (hp : ∀ ℓ : E →L[ℝ] ℝ, IsStronglyPredictable ℱ (fun t ω ↦ ℓ (Z t ω))) :
    IsStronglyPredictable ℱ Z := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; let e := Module.finBasis ℝ E
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry Z)
  rw [show Function.uncurry Z = fun p ↦ ∑ i, (e.coord i).toContinuousLinearMap (Z p.1 p.2) • e i
    from funext fun p ↦ (e.sum_repr (Z p.1 p.2)).symm]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (hp (e.coord i).toContinuousLinearMap).smul_const (e i)

private lemma isStronglyPredictable_bilin_term {Ω E₁ E₂ E₃ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ≥0 → Ω → E₁} {Y' : ℝ≥0 → Ω → E₂}
    (hσ : ∀ c : E₁ →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun t ω ↦ c (σ t ω)))
    (hpY : IsStronglyPredictable ℱ Y') (M : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (ℓ : E₃ →L[ℝ] ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ ℓ (M (σ t ω) (Y' t ω))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; let e := Module.finBasis ℝ E₁
  change StronglyMeasurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ ℓ (M (σ p.1 p.2) (Y' p.1 p.2))
  rw [show (fun p : ℝ≥0 × Ω ↦ ℓ (M (σ p.1 p.2) (Y' p.1 p.2))) = fun p ↦
      ∑ i, ℓ (M (e i) (Y' p.1 p.2)) * (e.coord i).toContinuousLinearMap (σ p.1 p.2) from
    funext fun p ↦ clm_apply_eq_basis_sum e (ℓ.comp (M.flip (Y' p.1 p.2))) (σ p.1 p.2)]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    ((ℓ.comp (M (e i))).continuous.comp_stronglyMeasurable hpY).mul
      (hσ (e.coord i).toContinuousLinearMap).isStronglyPredictable

namespace ProbabilityTheory.IsFiniteDimItoProcess
section

variable {Ω E₁ E₂ E₃ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {hW : IsFilteredPreBrownianReal ℱ W P}
  {X₀ : Ω → E₁} {b₁ σ₁ X : ℝ≥0 → Ω → E₁} {Y₀ : Ω → E₂} {b₂ σ₂ Y : ℝ≥0 → Ω → E₂}

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma bilinear_fderiv_identities (M : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (ℓ : E₃ →L[ℝ] ℝ) :
    let Bℓ : E₁ →L[ℝ] E₂ →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E₂ E₃ ℝ ℓ).comp M
    let Fℓ : E₁ × E₂ → ℝ := fun p ↦ Bℓ p.1 p.2
    ContDiff ℝ 2 Fℓ ∧ (∀ p q : E₁ × E₂, fderiv ℝ Fℓ p q = ℓ (M p.1 q.2 + M q.1 p.2)) ∧
      (∀ p q : E₁ × E₂, (1 / 2) * fderiv ℝ (fderiv ℝ Fℓ) p q q = ℓ (M q.1 q.2)) := by
  intro Bℓ Fℓ; have hbilin : IsBoundedBilinearMap ℝ Fℓ := Bℓ.isBoundedBilinearMap
  have hdf_eq : fderiv ℝ Fℓ = hbilin.isBoundedLinearMap_deriv.toContinuousLinearMap :=
    funext fun p ↦ (hbilin.hasFDerivAt p).fderiv
  refine ⟨hbilin.contDiff, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · rw [hdf_eq]; exact (hbilin.deriv_apply p q).trans (map_add ℓ (M p.1 q.2) (M q.1 p.2)).symm
  · rw [hdf_eq, ContinuousLinearMap.fderiv]; change (1 / 2) * (hbilin.deriv q q) = ℓ (M q.1 q.2)
    rw [hbilin.deriv_apply]; change (1 / 2) * (ℓ (M q.1 q.2) + ℓ (M q.1 q.2)) = ℓ (M q.1 q.2); ring

private lemma isStronglyPredictable_bilin_diffusion {X' : ℝ≥0 → Ω → E₁} {Y' : ℝ≥0 → Ω → E₂}
    (hX : IsFiniteDimItoProcess hW X₀ b₁ σ₁ X) (hY : IsFiniteDimItoProcess hW Y₀ b₂ σ₂ Y)
    (hpX : IsStronglyPredictable ℱ X') (hpY : IsStronglyPredictable ℱ Y')
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (ℓ : E₃ →L[ℝ] ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ ℓ (M (σ₁ t ω) (Y' t ω) + M (X' t ω) (σ₂ t ω))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ ℓ (M (σ₁ p.1 p.2) (Y' p.1 p.2) + _)
  rw [show (fun p : ℝ≥0 × Ω ↦ ℓ (M (σ₁ p.1 p.2) (Y' p.1 p.2) + M (X' p.1 p.2) (σ₂ p.1 p.2))) =
      (fun p : ℝ≥0 × Ω ↦ ℓ (M (σ₁ p.1 p.2) (Y' p.1 p.2))) +
        fun p ↦ ℓ (M.flip (σ₂ p.1 p.2) (X' p.1 p.2)) by ext; simp [map_add]]
  exact (isStronglyPredictable_bilin_term hX.diff_locallyBrownianIntegrable hpY M ℓ).add
    (isStronglyPredictable_bilin_term hY.diff_locallyBrownianIntegrable hpX M.flip ℓ)

/-- **Continuous bilinear Itô product rule (predictable left-sample form)**. -/
theorem bilin_leftSample (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hX : IsFiniteDimItoProcess hW X₀ b₁ σ₁ X) (hY : IsFiniteDimItoProcess hW Y₀ b₂ σ₂ Y)
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E₃) :
    IsFiniteDimItoProcess hW (fun ω ↦ M (X₀ ω) (Y₀ ω))
      (fun t ω ↦ M (b₁ t ω) (Y t ω) + M (X t ω) (b₂ t ω) + M (σ₁ t ω) (σ₂ t ω))
      (fun t ω ↦ M (σ₁ t ω) (predictableLeftSample Y t ω) +
        M (predictableLeftSample X t ω) (σ₂ t ω)) (fun t ω ↦ M (X t ω) (Y t ω)) := by
  let Z := hX.prod hc hY
  have hp_diff (ℓ : E₃ →L[ℝ] ℝ) := isStronglyPredictable_bilin_diffusion hX hY
    (isStronglyPredictable_predictableLeftSample hX.stronglyAdapted)
    (isStronglyPredictable_predictableLeftSample hY.stronglyAdapted) M ℓ
  have hdiff_ae {Fℓ : E₁ × E₂ → ℝ} (ℓ : E₃ →L[ℝ] ℝ)
      (hdf1 : ∀ p q : E₁ × E₂, fderiv ℝ Fℓ p q = ℓ (M p.1 q.2 + M q.1 p.2)) :
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, fderiv ℝ Fℓ (predictableLeftSample (fun t ω' ↦ (X t ω', Y t ω')) s ω)
        (σ₁ s ω, σ₂ s ω) = ℓ (M (σ₁ s ω) (predictableLeftSample Y s ω) +
          M (predictableLeftSample X s ω) (σ₂ s ω)) :=
    (hX.ae_continuous.and hY.ae_continuous).mono fun ω ⟨hcX, hcY⟩ s ↦ by
      rw [predictableLeftSample_eq_of_continuous (X := fun t ω' ↦ (X t ω', Y t ω'))
          (hcX.prodMk hcY) s, predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s,
        hdf1 (X s ω, Y s ω) (σ₁ s ω, σ₂ s ω), map_add, map_add, add_comm]
  refine ⟨(hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨c₁, c₂⟩ ↦
      M.isBoundedBilinearMap.continuous.comp (c₁.prodMk c₂),
    (hX.zero_ae_eq.and hY.zero_ae_eq).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2],
    fun ℓ t ↦ ((ℓ.continuous.comp M.isBoundedBilinearMap.continuous).comp_stronglyMeasurable
      ((hX.stronglyAdapted t).prodMk (hY.stronglyAdapted t))).measurable,
    fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ t ↦ ?_⟩
  · obtain ⟨hFℓ, hdf1, hdf2⟩ := bilinear_fderiv_identities M ℓ
    filter_upwards [Z.ae_integrableOn_ito_drift_parts_on isOpen_univ hFℓ.contDiffOn
      (.of_forall fun _ _ ↦ Set.mem_univ _)] with ω hdω u
    refine ((hdω u).1.add (hdω u).2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.add_apply]; rw [hdf1 (X s ω, Y s ω) (b₁ s ω, b₂ s ω),
      hdf2 (X s ω, Y s ω) (σ₁ s ω, σ₂ s ω)]; simp only [map_add]; ring
  · obtain ⟨hFℓ, hdf1, _⟩ := bilinear_fderiv_identities M ℓ
    exact (Z.locallyBrownianIntegrable_fderiv hFℓ).congr (hp_diff ℓ)
      ((hdiff_ae ℓ hdf1).mono fun _ hω _ ↦ .of_forall hω)
  · obtain ⟨hFℓ, hdf1, hdf2⟩ := bilinear_fderiv_identities M ℓ
    have hcongr := hW.localItoIntegral_congr_indist hc (Z.locallyBrownianIntegrable_fderiv hFℓ)
      (hp_diff ℓ) fun _ ↦ (hdiff_ae ℓ hdf1).mono fun _ hω ↦ .of_forall hω
    filter_upwards [Z.ito_formula_contDiff hc hFℓ, hcongr.ae_eq_eval t] with ω hito hIeq
    have ht : ℓ (M (X t ω) (Y t ω)) = ℓ (M (X₀ ω) (Y₀ ω)) + _ + _ := hito t
    rw [ht, hIeq]; congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [hdf1 (X s ω, Y s ω) (b₁ s ω, b₂ s ω), hdf2 (X s ω, Y s ω) (σ₁ s ω, σ₂ s ω)]
      simp only [map_add]; ring

/-- **Continuous bilinear Itô product rule (strongly predictable specialization)**. -/
theorem bilin (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hX : IsFiniteDimItoProcess hW X₀ b₁ σ₁ X) (hY : IsFiniteDimItoProcess hW Y₀ b₂ σ₂ Y)
    (hX_pred : ∀ ℓ : E₁ →L[ℝ] ℝ, IsStronglyPredictable ℱ (fun t ω ↦ ℓ (X t ω)))
    (hY_pred : ∀ ℓ : E₂ →L[ℝ] ℝ, IsStronglyPredictable ℱ (fun t ω ↦ ℓ (Y t ω)))
    (M : E₁ →L[ℝ] E₂ →L[ℝ] E₃) :
    IsFiniteDimItoProcess hW (fun ω ↦ M (X₀ ω) (Y₀ ω))
      (fun t ω ↦ M (b₁ t ω) (Y t ω) + M (X t ω) (b₂ t ω) + M (σ₁ t ω) (σ₂ t ω))
      (fun t ω ↦ M (σ₁ t ω) (Y t ω) + M (X t ω) (σ₂ t ω)) (fun t ω ↦ M (X t ω) (Y t ω)) := by
  have hbase := hX.bilin_leftSample hc hY M
  have hσ_pred (ℓ : E₃ →L[ℝ] ℝ) := isStronglyPredictable_bilin_diffusion hX hY
    (isStronglyPredictable_of_linear hX_pred) (isStronglyPredictable_of_linear hY_pred) M ℓ
  have hae_eq : ∀ᵐ ω ∂P,
      ∀ s : ℝ≥0, predictableLeftSample X s ω = X s ω ∧ predictableLeftSample Y s ω = Y s ω :=
    (hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨hcX, hcY⟩ s ↦
      ⟨predictableLeftSample_eq_of_continuous hcX s, predictableLeftSample_eq_of_continuous hcY s⟩
  refine ⟨hbase.ae_continuous, hbase.zero_ae_eq, hbase.adapted_linear, hbase.drift_integrableOn,
    fun ℓ ↦ (hbase.diff_locallyBrownianIntegrable ℓ).congr (hσ_pred ℓ)
      (hae_eq.mono fun _ hω _ ↦ .of_forall fun s ↦ by dsimp only; rw [(hω s).1, (hω s).2]),
    fun ℓ t ↦ ?_⟩
  have hcongr := hW.localItoIntegral_congr_indist hc (hbase.diff_locallyBrownianIntegrable ℓ)
    (hσ_pred ℓ) fun _ ↦ hae_eq.mono fun _ hω ↦ .of_forall fun s ↦ by rw [(hω s).1, (hω s).2]
  filter_upwards [hbase.ae_eq_linear ℓ t, hcongr.ae_eq_eval t] with _ heq hIeq; rwa [← hIeq]

end
end ProbabilityTheory.IsFiniteDimItoProcess
end BilinearProductRule

/-! ### Section 5: Non-vacuous `ℝ × ℝ` benchmarks and Hessian-trace sharpness -/

section BenchmarksAndSharpness
namespace ProbabilityTheory

private lemma exists_wiener_model_finite_dim :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsBrownianItoProcess hW (fun _ ↦ 1) 1 0 (fun t _ ↦ 1 + (t : ℝ)) ∧
      IsBrownianItoProcess hW 0 0 1 W := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm; let P := stdWienerInfinitePi
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, P, inferInstance, ℱ, gluedWienerProcess, hW,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    continuous_gluedWienerProcess,
    isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 1, h1_bi, h0_bi,
      fun _ ↦ stronglyMeasurable_const,
      .of_forall fun _ ↦ continuous_const.add NNReal.continuous_coe, fun t ↦ ?_⟩,
    isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h1_bi,
      fun t ↦ (hW.adapted t).stronglyMeasurable, hc, fun t ↦ ?_⟩⟩
  · filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hI0
    have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [hI0', Measure.real]
  · filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω hI1
    have hI1' : hW.itoIntegral 1 t ω = gluedWienerProcess t ω := hI1; simp [hI1']

private lemma brownianIntegrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyPredictable ℱ g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t ω, |g t ω| ≤ C) :
    BrownianIntegrable ℱ P g :=
  ⟨hg, fun _ ↦ (memLp_const C).mono (hg.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun ⟨t, ω⟩ ↦ by
      change ‖g t ω‖ ≤ ‖C‖; rw [Real.norm_eq_abs, Real.norm_of_nonneg hC0]; exact hC t ω)⟩

private lemma log_norm_sq_punctured_plane_derivs {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.log (p.1 ^ 2 + p.2 ^ 2)
    fderiv ℝ F (x, y) (1, 0) = 2 * x / (x ^ 2 + y ^ 2) ∧
      fderiv ℝ F (x, y) (0, 1) = 2 * y / (x ^ 2 + y ^ 2) ∧
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (x, y) (0, 1) (0, 1) =
        (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
  intro F
  have hU_open : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≠ 0} :=
    isOpen_ne_fun ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hF_c2 : ContDiffOn ℝ 2 F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≠ 0} :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.log fun _ hp ↦ hp
  have hF_diff (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) : DifferentiableAt ℝ F p :=
    (hF_c2.differentiableOn two_ne_zero).differentiableAt (hU_open.mem_nhds hp)
  have hd1 : fderiv ℝ F (x, y) (1, 0) = 2 * x / (x ^ 2 + y ^ 2) :=
    ((hF_diff (x, y) hpos.ne').hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique
      (((show HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x by
        simpa [pow_one] using hasDerivAt_pow 2 x).add_const (y ^ 2)).log hpos.ne')
  have hd2 (v : ℝ) (hv : x ^ 2 + v ^ 2 ≠ 0) : fderiv ℝ F (x, v) (0, 1) = 2 * v / (x ^ 2 + v ^ 2) :=
    ((hF_diff (x, v) hv).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))).unique
      (((show HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v by
        simpa [pow_one] using hasDerivAt_pow 2 v).const_add (x ^ 2)).log hv)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (((hF_c2.fderivWithin hU_open.uniqueDiffOn (m := 1) le_rfl).congr fun _ hp ↦
      (fderivWithin_of_isOpen hU_open hp).symm).differentiableOn one_ne_zero).differentiableAt
      (hU_open.mem_nhds hpos.ne')
  have hslice1 : HasDerivAt (fun v : ℝ ↦ fderiv ℝ F (x, v) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (x, y) (0, 1) (0, 1)) y :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y)
      hdf_diff.hasFDerivAt).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
  have hslice2 : HasDerivAt (fun v : ℝ ↦ fderiv ℝ F (x, v) (0, 1))
      ((2 * (x ^ 2 + y ^ 2) - (2 * y) * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2) y := by
    have hn : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    have hd : HasDerivAt (fun v : ℝ ↦ x ^ 2 + v ^ 2) (2 * y) y := by
      simpa [pow_one] using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    refine ((hn.mul (hd.inv hpos.ne')).congr_of_eventuallyEq ?_).congr_deriv
      (by dsimp only [Pi.inv_apply]; have := hpos.ne'; field_simp; ring)
    filter_upwards [(isOpen_ne_fun (continuous_const.add (continuous_id.pow 2))
      continuous_const).mem_nhds hpos.ne'] with v hv
    exact (hd2 v hv).trans (div_eq_mul_inv (2 * v) (x ^ 2 + v ^ 2))
  exact ⟨hd1, hd2 y hpos.ne', by rw [hslice1.unique hslice2]; ring⟩

/-- **Positive open-domain benchmark on `ℝ × ℝ`**: `X_t = (1 + t, W_t)` evolves inside `{(0, 0)}ᶜ`
and `Real.log ((1 + t)² + W_t²)` is a scalar `L²` `IsBrownianItoProcess`. -/
theorem exists_nontrivial_ito_log_norm_sq_punctured_plane :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsFiniteDimItoProcess hW (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
        (fun _ _ ↦ ((1 : ℝ), (0 : ℝ))) (fun _ _ ↦ ((0 : ℝ), (1 : ℝ)))
        (fun t ω ↦ (1 + (t : ℝ), W t ω)) ∧
      IsBrownianItoProcess hW (fun _ ↦ 0)
        (fun t ω ↦ 2 * (1 + (t : ℝ)) / ((1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2) +
          ((1 + (t : ℝ)) ^ 2 - (W t ω) ^ 2) / ((1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2) ^ 2)
        (fun t ω ↦ 2 * W t ω / ((1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2))
        (fun t ω ↦ Real.log ((1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2)) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hnt, hcW, hX₁, hX₂⟩ := exists_wiener_model_finite_dim
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let X : ℝ≥0 → Ω → ℝ × ℝ := fun t ω ↦ (1 + (t : ℝ), W t ω)
  have hX_fd : IsFiniteDimItoProcess hW (fun _ ↦ (1, 0)) (fun _ _ ↦ (1, 0)) (fun _ _ ↦ (0, 1)) X :=
    (hX₁.isFiniteDimItoProcess hc).prod hc (hX₂.isFiniteDimItoProcess hc)
  let U : Set (ℝ × ℝ) := {(0 : ℝ × ℝ)}ᶜ; let F : ℝ × ℝ → ℝ := fun p ↦ Real.log (p.1 ^ 2 + p.2 ^ 2)
  have hF : ContDiffOn ℝ 2 F U :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.log fun p hp h0 ↦ hp
      (Set.mem_singleton_iff.mpr (Prod.ext
        (by_contra fun hne ↦ by linarith [sq_pos_of_ne_zero hne, sq_nonneg p.2])
        (by_contra fun hne ↦ by linarith [sq_pos_of_ne_zero hne, sq_nonneg p.1])))
  have hpos (t : ℝ≥0) (ω : Ω) : 1 ≤ (1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2 := by
    nlinarith [sq_nonneg (W t ω), sq_nonneg (t : ℝ), t.coe_nonneg]
  have hmem_all (t : ℝ≥0) (ω : Ω) : X t ω ∈ U := by
    rw [Set.mem_compl_singleton_iff]; intro h0
    have h1 : 1 + (t : ℝ) = 0 := congrArg Prod.fst h0; linarith [t.coe_nonneg]
  have hWp := StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hcW
  have ht_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ (1 : ℝ) + (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const.add NNReal.continuous_coe)
  let r2 (t : ℝ≥0) (ω : Ω) : ℝ := (1 + (t : ℝ)) ^ 2 + (W t ω) ^ 2
  have hr2_pred : IsStronglyPredictable ℱ r2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact (ht_pred.pow 2).add (hWp.pow 2)
  have hb_expl : BrownianIntegrable ℱ P (fun t ω ↦
      2 * (1 + (t : ℝ)) / r2 t ω + ((1 + (t : ℝ)) ^ 2 - (W t ω) ^ 2) / (r2 t ω) ^ 2) := by
    refine brownianIntegrable_of_abs_le (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((ht_pred.const_mul 2).div hr2_pred).add
        (((ht_pred.pow 2).sub (hWp.pow 2)).div (hr2_pred.pow 2)))
      (by positivity : (0 : ℝ) ≤ 3) fun t ω ↦ (abs_add_le _ _).trans ?_
    have hr2_pos : 0 < r2 t ω := lt_of_lt_of_le zero_lt_one (hpos t ω)
    have h1 : |2 * (1 + (t : ℝ)) / r2 t ω| ≤ 2 := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + (t : ℝ))), abs_of_pos hr2_pos,
        div_le_iff₀ hr2_pos]
      dsimp only [r2]; nlinarith [sq_nonneg (t : ℝ), sq_nonneg (W t ω), t.coe_nonneg]
    have h2 : |((1 + (t : ℝ)) ^ 2 - (W t ω) ^ 2) / (r2 t ω) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (r2 t ω)), div_le_iff₀ (sq_pos_of_pos hr2_pos)]
      have habs : |(1 + (t : ℝ)) ^ 2 - (W t ω) ^ 2| ≤ r2 t ω :=
        abs_le.mpr ⟨by dsimp only [r2]; nlinarith [sq_nonneg (1 + (t : ℝ)), sq_nonneg (W t ω)],
          by dsimp only [r2]; nlinarith [sq_nonneg (1 + (t : ℝ)), sq_nonneg (W t ω)]⟩
      nlinarith [hpos t ω]
    linarith
  have hσ_expl : BrownianIntegrable ℱ P (fun t ω ↦ 2 * W t ω / r2 t ω) :=
    brownianIntegrable_of_abs_le (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact (hWp.const_mul 2).div hr2_pred)
      zero_le_one fun t ω ↦ by
        have hr2_pos : 0 < r2 t ω := lt_of_lt_of_le zero_lt_one (hpos t ω)
        rw [abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos, abs_mul, abs_of_nonneg zero_le_two]
        dsimp only [r2]; nlinarith [sq_nonneg (|W t ω| - 1), sq_abs (W t ω), sq_nonneg (t : ℝ),
          t.coe_nonneg]
  have hderiv_b : (fun (t : ℝ≥0) (ω : Ω) ↦ fderiv ℝ F (X t ω) ((1 : ℝ), (0 : ℝ)) +
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (X t ω) ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))) =
      fun (t : ℝ≥0) (ω : Ω) ↦ 2 * (1 + (t : ℝ)) / r2 t ω +
        ((1 + (t : ℝ)) ^ 2 - (W t ω) ^ 2) / (r2 t ω) ^ 2 := funext₂ fun t ω ↦ by
    obtain ⟨hd1, -, hdd2⟩ :=
      log_norm_sq_punctured_plane_derivs (lt_of_lt_of_le zero_lt_one (hpos t ω))
    exact congrArg₂ (· + ·) hd1 hdd2
  have hderiv_σ : (fun (t : ℝ≥0) (ω : Ω) ↦ fderiv ℝ F (X t ω) ((0 : ℝ), (1 : ℝ))) =
      fun (t : ℝ≥0) (ω : Ω) ↦ 2 * W t ω / r2 t ω := funext₂ fun t ω ↦
    (log_norm_sq_punctured_plane_derivs (lt_of_lt_of_le zero_lt_one (hpos t ω))).2.1
  have hito := hX_fd.ito_formula_contDiffOn_isBrownianItoProcess hc isOpen_compl_singleton hF
    (.of_forall fun ω t ↦ hmem_all t ω)
    (hX_fd.adapted_comp_continuousOn isOpen_compl_singleton hF.continuousOn hmem_all)
    stronglyMeasurable_const (memLp_const _) (hderiv_b ▸ hb_expl) (hderiv_σ ▸ hσ_expl)
  rw [show (fun _ : Ω ↦ F ((1 : ℝ), (0 : ℝ))) = fun _ ↦ 0 by ext; simp [F], hderiv_b, hderiv_σ]
    at hito; exact ⟨Ω, mΩ, P, hP, ℱ, W, hW, hnt, hcW, hX_fd, hito⟩

/-- **Negative sharpness witness on `ℝ × ℝ`**: omitting `(1 / 2) * D²F(X)(σ, σ)` fails for
`X_t = (W_t, W_t)` and `F(x, y) = x * y`. -/
theorem exists_nontrivial_not_ito_without_hessian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X : ℝ≥0 → Ω → ℝ × ℝ) (F : ℝ × ℝ → ℝ), Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧ ContDiff ℝ 2 F ∧
      IsFiniteDimItoProcess hW (fun _ ↦ (0, 0)) 0 (fun _ _ ↦ (1, 1)) X ∧
      ¬ ((fun ω ↦ F (X 1 ω)) =ᵐ[P] fun ω ↦ F (0, 0) +
          (∫ s in Ioc 0 (1 : ℝ≥0), fderiv ℝ F (X s ω) (0 : ℝ × ℝ) ∂nnvolume) +
          hW.localItoIntegral
            (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (1, 1)) 1 ω) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hnt, hcW, -, hW_ito⟩ := exists_wiener_model_finite_dim
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let X : ℝ≥0 → Ω → ℝ × ℝ := fun t ω ↦ (W t ω, W t ω); let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hX_fd : IsFiniteDimItoProcess hW (fun _ ↦ (0, 0)) 0 (fun _ _ ↦ (1, 1)) X :=
    (hW_ito.isFiniteDimItoProcess hc).prod hc (hW_ito.isFiniteDimItoProcess hc)
  have hF : ContDiff ℝ 2 F := isBoundedBilinearMap_mul.contDiff
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, F, hnt, hcW, hF, hX_fd, fun hfalse ↦ ?_⟩
  obtain ⟨-, -, hdf2⟩ := IsFiniteDimItoProcess.bilinear_fderiv_identities
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hae_bad : ∀ᵐ ω ∂P, False := by
    filter_upwards [hX_fd.ito_formula_contDiff hc hF, hfalse] with ω ht hf; have ht1 := ht 1
    have hhess_int : (∫ s in Ioc 0 (1 : ℝ≥0), (fderiv ℝ F (X s ω) ((0 : ℝ≥0 → Ω → ℝ × ℝ) s ω) +
        (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (1, 1) (1, 1)) ∂nnvolume) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ : ℝ≥0 ↦ (1 : ℝ)) fun s _ ↦ by
        have hh : (1 / 2) * fderiv ℝ (fderiv ℝ F) (X s ω) (1, 1) (1, 1) = 1 := by
          simpa [F] using hdf2 (X s ω) (1, 1)
        simp only [Pi.zero_apply, ContinuousLinearMap.map_zero, zero_add, hh]]
      change ∫ _, (1 : ℝ) ∂(nnvolume.restrict (Ioc 0 (1 : ℝ≥0))) = 1
      rw [← timeMeasure_eq_nnvolume_restrict]; simp [Measure.real]
    have hF00 : F (0, 0) = 0 := by simp [F]
    rw [hF00, zero_add, hhess_int] at ht1
    simp only [hF00, zero_add, ContinuousLinearMap.map_zero, integral_zero] at hf; linarith
  exact hae_bad.exists.choose_spec

end ProbabilityTheory
end BenchmarksAndSharpness
end
end
