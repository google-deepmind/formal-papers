module

public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Interventional Markov Kernels, $g$-Computation, and Back-Door and Front-Door Identification

Measure-theoretic causal interventions on canonical `MeasureTheory.Measure` and
`ProbabilityTheory.Kernel` carriers across arbitrary measurable spaces: fixed-action slice kernels
and single-stage / front-door adjustment laws; surgical Dirac truncation and normed-space Bochner
$g$-computation; Bayesian-inverse disintegrations and latent-confounder back-door and front-door
identification; Robins's sequential two-stage $g$-computation formula; and Simpson's confounding
sign reversal between observational and interventional risk contrasts.

## Main declarations

- `ProbabilityTheory.sliceActionKernel`, `ProbabilityTheory.backdoorMeasure`,
  `ProbabilityTheory.mediatorMarginalKernel`, `ProbabilityTheory.frontdoorMeasure`,
  `ProbabilityTheory.snd_compProd_const_dirac_compProd`,
  `ProbabilityTheory.integral_backdoorMeasure`
- `ProbabilityTheory.IsBayesianInverse`, `ProbabilityTheory.isBayesianInverse_id`,
  `ProbabilityTheory.isBayesianInverse_posterior`, `ProbabilityTheory.obsBackdoorOutcomeKernel`,
  `ProbabilityTheory.backdoorMeasure_comap_snd`, `ProbabilityTheory.map_obs_marginal_backdoor`,
  `ProbabilityTheory.backdoorMeasure_latent_eq_obs`
- `ProbabilityTheory.latentFrontdoorLaw`, `ProbabilityTheory.obsFrontdoorOutcomeKernel`,
  `ProbabilityTheory.map_obs_marginal_frontdoor`,
  `ProbabilityTheory.mediatorMarginalKernel_obsFrontdoorOutcomeKernel`,
  `ProbabilityTheory.frontdoorMeasure_obsFrontdoorOutcomeKernel`,
  `ProbabilityTheory.exists_frontdoor_nonMarkov_counterexample`
- `ProbabilityTheory.snd_sequential_two_stage_g_formula`, `ProbabilityTheory.simpsonPriorZ`,
  `ProbabilityTheory.simpsonTrtKernel`, `ProbabilityTheory.simpsonOutKernel`,
  `ProbabilityTheory.simpson_sign_reversal`, `ProbabilityTheory.exists_simpson_sign_reversal`

## References

* Ang Li, Scott Mueller, Xin Shu, Judea Pearl, *Epsilon-Identifiability of Causal Quantities*,
  arXiv:2301.12022 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Fixed-action slice kernels, back-door laws, and front-door laws -/

section SliceAndBackdoor

variable {𝒵 𝒳 𝒴 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Fixed-action slice kernel `κ_{Y | Z, do(x)} : Kernel 𝒵 𝒴` obtained by composing an outcome
kernel `κ : Kernel (𝒵 × 𝒳) 𝒴` with the deterministic section `z ↦ (z, x)`. -/
@[expose]
noncomputable def sliceActionKernel (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) : Kernel 𝒵 𝒴 :=
  κ ∘ₖ Kernel.deterministic (fun z ↦ (z, x)) (measurable_id.prodMk measurable_const)

/-- Definitional equation for `sliceActionKernel`. -/
theorem sliceActionKernel_def (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) : sliceActionKernel κ x =
    κ ∘ₖ Kernel.deterministic (fun z ↦ (z, x)) (measurable_id.prodMk measurable_const) := rfl

/-- Pointwise evaluation of `sliceActionKernel κ x` at `z` equals `κ (z, x)`. -/
@[simp, grind =] theorem sliceActionKernel_apply (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) (z : 𝒵) :
    sliceActionKernel κ x z = κ (z, x) := by
  rw [sliceActionKernel_def, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]

/-- `sliceActionKernel` preserves $s$-finiteness. -/
instance instIsSFiniteKernelSliceActionKernel (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsSFiniteKernel κ] (x : 𝒳) :
    IsSFiniteKernel (sliceActionKernel κ x) := by rw [sliceActionKernel_def]; infer_instance

/-- `sliceActionKernel` preserves finiteness. -/
instance instIsFiniteKernelSliceActionKernel (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsFiniteKernel κ] (x : 𝒳) :
    IsFiniteKernel (sliceActionKernel κ x) := by rw [sliceActionKernel_def]; infer_instance

/-- `sliceActionKernel` preserves the Markov property. -/
instance instIsMarkovKernelSliceActionKernel (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsMarkovKernel κ] (x : 𝒳) :
    IsMarkovKernel (sliceActionKernel κ x) := by rw [sliceActionKernel_def]; infer_instance

/-- Back-door ($g$-computation) adjustment measure `sliceActionKernel κ x ∘ₘ μZ` at `x`. -/
@[expose]
noncomputable def backdoorMeasure (μZ : Measure 𝒵) (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) : Measure 𝒴 :=
  sliceActionKernel κ x ∘ₘ μZ

/-- Definitional equation for `backdoorMeasure`. -/
theorem backdoorMeasure_def (μZ : Measure 𝒵) (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) :
    backdoorMeasure μZ κ x = sliceActionKernel κ x ∘ₘ μZ := rfl

/-- Evaluation of `backdoorMeasure μZ κ x` on a measurable outcome event `B`. -/
theorem backdoorMeasure_apply (μZ : Measure 𝒵) (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    backdoorMeasure μZ κ x B = ∫⁻ z, κ (z, x) B ∂μZ := by
  rw [backdoorMeasure_def, Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [sliceActionKernel_apply]

/-- Real-valued evaluation of `backdoorMeasure μZ κ x` on `B` for a finite outcome kernel `κ`. -/
theorem backdoorMeasure_real_apply (μZ : Measure 𝒵)
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsFiniteKernel κ] (x : 𝒳) {B : Set 𝒴} (hB : MeasurableSet B) :
    (backdoorMeasure μZ κ x).real B = ∫ z, (κ (z, x)).real B ∂μZ := by
  let g : 𝒵 → ℝ≥0∞ := fun z ↦ κ (z, x) B
  have hg : Measurable g := (κ.measurable_coe hB).comp (measurable_id.prodMk measurable_const)
  rw [Measure.real, backdoorMeasure_apply μZ κ x hB]
  exact (integral_toReal (f := g) hg.aemeasurable
    (ae_of_all μZ fun z ↦ measure_lt_top (κ (z, x)) B)).symm

/-- Back-door adjustment against a point-mass confounder law `Measure.dirac z₀` yields `κ (z₀, x)`.
-/
@[simp, grind =] theorem backdoorMeasure_dirac [MeasurableSingletonClass 𝒵] (z₀ : 𝒵)
    (κ : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) : backdoorMeasure (Measure.dirac z₀) κ x = κ (z₀, x) := by
  ext B hB; rw [backdoorMeasure_apply _ _ _ hB, lintegral_dirac]

/-- `backdoorMeasure` preserves $s$-finiteness when `μZ` and `κ` are $s$-finite. -/
instance instSFiniteBackdoorMeasure (μZ : Measure 𝒵) [SFinite μZ]
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsSFiniteKernel κ] (x : 𝒳) :
    SFinite (backdoorMeasure μZ κ x) := by rw [backdoorMeasure_def]; infer_instance

/-- `backdoorMeasure` preserves finiteness when `μZ` is finite and `κ` is a finite kernel. -/
instance instIsFiniteMeasureBackdoorMeasure (μZ : Measure 𝒵) [IsFiniteMeasure μZ]
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsFiniteKernel κ] (x : 𝒳) :
    IsFiniteMeasure (backdoorMeasure μZ κ x) := by rw [backdoorMeasure_def]; infer_instance

/-- `backdoorMeasure` is a probability measure for probability `μZ` and Markov `κ`. -/
instance instIsProbabilityMeasureBackdoorMeasure (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsMarkovKernel κ] (x : 𝒳) :
    IsProbabilityMeasure (backdoorMeasure μZ κ x) := by rw [backdoorMeasure_def]; infer_instance

end SliceAndBackdoor

section FrontdoorDefs

variable {𝒳 ℳ 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [MeasurableSpace 𝒴]

/-- Marginalized mediator-to-outcome kernel `κ̄_{Y | do(M)}(μX, κY) : Kernel ℳ 𝒴` integrating out
the treatment coordinate `x' ~ μX` via `κY ∘ₖ (Kernel.const ℳ μX ×ₖ Kernel.id)`. -/
@[expose]
noncomputable def mediatorMarginalKernel (μX : Measure 𝒳) (κY : Kernel (𝒳 × ℳ) 𝒴) : Kernel ℳ 𝒴 :=
  κY ∘ₖ (Kernel.const ℳ μX ×ₖ Kernel.id)

/-- Definitional equation for `mediatorMarginalKernel`. -/
theorem mediatorMarginalKernel_def (μX : Measure 𝒳) (κY : Kernel (𝒳 × ℳ) 𝒴) :
    mediatorMarginalKernel μX κY = κY ∘ₖ (Kernel.const ℳ μX ×ₖ Kernel.id) := rfl

/-- Lebesgue-integral evaluation of `mediatorMarginalKernel μX κY m` on `B` for $s$-finite `μX`. -/
theorem mediatorMarginalKernel_apply_lintegral (μX : Measure 𝒳) [SFinite μX]
    (κY : Kernel (𝒳 × ℳ) 𝒴) (m : ℳ) {B : Set 𝒴} (hB : MeasurableSet B) :
    mediatorMarginalKernel μX κY m B = ∫⁻ x', κY (x', m) B ∂μX := by
  rw [mediatorMarginalKernel_def, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_prod_id (κY.measurable_coe hB), Kernel.const_apply]

/-- `mediatorMarginalKernel` preserves $s$-finiteness. -/
instance instIsSFiniteKernelMediatorMarginalKernel (μX : Measure 𝒳)
    (κY : Kernel (𝒳 × ℳ) 𝒴) [IsSFiniteKernel κY] :
    IsSFiniteKernel (mediatorMarginalKernel μX κY) := by
  rw [mediatorMarginalKernel_def]; infer_instance

/-- `mediatorMarginalKernel` preserves finiteness when `μX` is finite. -/
instance instIsFiniteKernelMediatorMarginalKernel (μX : Measure 𝒳) [IsFiniteMeasure μX]
    (κY : Kernel (𝒳 × ℳ) 𝒴) [IsFiniteKernel κY] :
    IsFiniteKernel (mediatorMarginalKernel μX κY) := by
  rw [mediatorMarginalKernel_def]; infer_instance

/-- `mediatorMarginalKernel` is Markov when `μX` is a probability measure and `κY` is Markov. -/
instance instIsMarkovKernelMediatorMarginalKernel (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (κY : Kernel (𝒳 × ℳ) 𝒴) [IsMarkovKernel κY] :
    IsMarkovKernel (mediatorMarginalKernel μX κY) := by
  rw [mediatorMarginalKernel_def]; infer_instance

/-- Front-door adjustment measure `mediatorMarginalKernel μX κY ∘ₘ (κM x)` at `x`. -/
@[expose]
noncomputable def frontdoorMeasure (μX : Measure 𝒳) (κM : Kernel 𝒳 ℳ)
    (κY : Kernel (𝒳 × ℳ) 𝒴) (x : 𝒳) : Measure 𝒴 := mediatorMarginalKernel μX κY ∘ₘ (κM x)

/-- Definitional equation for `frontdoorMeasure`. -/
theorem frontdoorMeasure_def (μX : Measure 𝒳) (κM : Kernel 𝒳 ℳ) (κY : Kernel (𝒳 × ℳ) 𝒴)
    (x : 𝒳) : frontdoorMeasure μX κM κY x = mediatorMarginalKernel μX κY ∘ₘ (κM x) := rfl

/-- Iterated Lebesgue-integral formula for `frontdoorMeasure μX κM κY x B` under $s$-finiteness. -/
theorem frontdoorMeasure_apply (μX : Measure 𝒳) [SFinite μX] (κM : Kernel 𝒳 ℳ)
    (κY : Kernel (𝒳 × ℳ) 𝒴) (x : 𝒳) {B : Set 𝒴} (hB : MeasurableSet B) :
    frontdoorMeasure μX κM κY x B = ∫⁻ m, ∫⁻ x', κY (x', m) B ∂μX ∂(κM x) := by
  rw [frontdoorMeasure_def, Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [mediatorMarginalKernel_apply_lintegral μX κY _ hB]

/-- `frontdoorMeasure` is $s$-finite when `κM` and `κY` are $s$-finite kernels. -/
instance instSFiniteFrontdoorMeasure (μX : Measure 𝒳) (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM]
    (κY : Kernel (𝒳 × ℳ) 𝒴) [IsSFiniteKernel κY] (x : 𝒳) :
    SFinite (frontdoorMeasure μX κM κY x) := by rw [frontdoorMeasure_def]; infer_instance

/-- `frontdoorMeasure` preserves finiteness. -/
instance instIsFiniteMeasureFrontdoorMeasure (μX : Measure 𝒳) [IsFiniteMeasure μX]
    (κM : Kernel 𝒳 ℳ) [IsFiniteKernel κM] (κY : Kernel (𝒳 × ℳ) 𝒴) [IsFiniteKernel κY] (x : 𝒳) :
    IsFiniteMeasure (frontdoorMeasure μX κM κY x) := by rw [frontdoorMeasure_def]; infer_instance

/-- `frontdoorMeasure` is a probability measure for probability `μX` and Markov `κM`, `κY`. -/
instance instIsProbabilityMeasureFrontdoorMeasure (μX : Measure 𝒳) [IsProbabilityMeasure μX]
    (κM : Kernel 𝒳 ℳ) [IsMarkovKernel κM] (κY : Kernel (𝒳 × ℳ) 𝒴) [IsMarkovKernel κY] (x : 𝒳) :
    IsProbabilityMeasure (frontdoorMeasure μX κM κY x) := by
  rw [frontdoorMeasure_def]; infer_instance

end FrontdoorDefs

/-! ### 2. Surgical Dirac truncation, Markov reduction, and Bochner $g$-computation -/

section SurgicalAndBochner

variable {𝒵 𝒳 𝒴 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Composing $s$-finite `μZ` with `Kernel.const 𝒵 (Measure.dirac x)` maps `z ↦ (z, x)`. -/
theorem compProd_const_dirac_eq_map (μZ : Measure 𝒵) [SFinite μZ] (x : 𝒳) :
    μZ ⊗ₘ Kernel.const 𝒵 (Measure.dirac x) = μZ.map (fun z ↦ (z, x)) := by
  rw [show Kernel.const 𝒵 (Measure.dirac x) = Kernel.deterministic (fun _ ↦ x) measurable_const
    by ext z; simp [Kernel.deterministic_apply], Measure.compProd_deterministic]

/-- **Surgical Dirac truncation marginal identity**: replacing the treatment kernel in a
three-stage chain on `(𝒵 × 𝒳) × 𝒴` by `Kernel.const 𝒵 (Measure.dirac x)` yields a joint measure
whose `𝒴`-marginal equals `backdoorMeasure μZ κ x`. -/
theorem snd_compProd_const_dirac_compProd (μZ : Measure 𝒵) [SFinite μZ]
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsSFiniteKernel κ] (x : 𝒳) :
    ((μZ ⊗ₘ Kernel.const 𝒵 (Measure.dirac x)) ⊗ₘ κ).snd = backdoorMeasure μZ κ x := by
  have hsec : Measurable (fun z : 𝒵 ↦ (z, x)) := measurable_id.prodMk measurable_const
  rw [Measure.snd_compProd, compProd_const_dirac_eq_map,
    ← Measure.deterministic_comp_eq_map hsec, Measure.comp_assoc,
    ← sliceActionKernel_def, ← backdoorMeasure_def]

/-- Cylinder-event surgical Dirac truncation on `Set.univ ×ˢ B`. -/
theorem compProd_const_dirac_compProd_univ_prod (μZ : Measure 𝒵) [SFinite μZ]
    (κ : Kernel (𝒵 × 𝒳) 𝒴) [IsSFiniteKernel κ] (x : 𝒳) {B : Set 𝒴} (hB : MeasurableSet B) :
    ((μZ ⊗ₘ Kernel.const 𝒵 (Measure.dirac x)) ⊗ₘ κ) (Set.univ ×ˢ B) = backdoorMeasure μZ κ x B := by
  rw [← show Prod.snd ⁻¹' B = (Set.univ : Set (𝒵 × 𝒳)) ×ˢ B by ext p; simp,
    ← Measure.snd_apply hB, snd_compProd_const_dirac_compProd]

/-- Unconfounded reduction: `backdoorMeasure μZ (κY.prodMkLeft 𝒵) x = κY x` for probability `μZ`. -/
@[simp, grind =] theorem backdoorMeasure_prodMkLeft (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (κY : Kernel 𝒳 𝒴) (x : 𝒳) : backdoorMeasure μZ (κY.prodMkLeft 𝒵) x = κY x := by
  ext B hB; rw [backdoorMeasure_apply _ _ _ hB]; simp

/-- Bochner integrability against `backdoorMeasure μZ κ x` via `μZ`-fiber integrability. -/
theorem integrable_backdoorMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {μZ : Measure 𝒵} {κ : Kernel (𝒵 × 𝒳) 𝒴} {x : 𝒳} {f : 𝒴 → E}
    (hf : AEStronglyMeasurable f (backdoorMeasure μZ κ x)) :
    Integrable f (backdoorMeasure μZ κ x) ↔
      (∀ᵐ z ∂μZ, Integrable f (κ (z, x))) ∧
        Integrable (fun z ↦ ∫ y, ‖f y‖ ∂(κ (z, x))) μZ := by
  rw [backdoorMeasure_def, Measure.integrable_comp_iff hf]
  simp_rw [sliceActionKernel_apply]

/-- **Bochner $g$-computation formula**: for any real normed-space-valued function `f : 𝒴 → E`
integrable with respect to `backdoorMeasure μZ κ x`, its interventional expectation equals the
iterated Bochner integral over `z ~ μZ` and `y ~ κ (z, x)`. -/
theorem integral_backdoorMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μZ : Measure 𝒵} {κ : Kernel (𝒵 × 𝒳) 𝒴} {x : 𝒳} {f : 𝒴 → E}
    (hf : Integrable f (backdoorMeasure μZ κ x)) :
    ∫ y, f y ∂(backdoorMeasure μZ κ x) = ∫ z, (∫ y, f y ∂(κ (z, x))) ∂μZ := by
  rw [backdoorMeasure_def, Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]
  simp_rw [sliceActionKernel_apply]

end SurgicalAndBochner

/-! ### 3. Bayesian-inverse kernels and latent-confounder back-door identification -/

section BayesianInverse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Predicate asserting that `π : Kernel β α` is a Bayesian inverse (posterior disintegration) of
`κ : Kernel α β` with respect to a prior measure `μ : Measure α`, i.e.
`(κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap`. -/
@[expose]
def IsBayesianInverse (μ : Measure α) (κ : Kernel α β) (π : Kernel β α) : Prop :=
  (κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap

/-- Definitional equation for `IsBayesianInverse`. -/
theorem isBayesianInverse_def (μ : Measure α) (κ : Kernel α β) (π : Kernel β α) :
    IsBayesianInverse μ κ π = ((κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap) := rfl

/-- Characterization of `IsBayesianInverse μ κ π` as `(κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap`. -/
theorem isBayesianInverse_iff (μ : Measure α) (κ : Kernel α β) (π : Kernel β α) :
    IsBayesianInverse μ κ π ↔ (κ ∘ₘ μ) ⊗ₘ π = (μ ⊗ₘ κ).map Prod.swap := Iff.rfl

/-- Swapping `(κ ∘ₘ μ) ⊗ₘ π` recovers the forward joint measure `μ ⊗ₘ κ`. -/
theorem IsBayesianInverse.map_swap {μ : Measure α} {κ : Kernel α β} {π : Kernel β α}
    (h : IsBayesianInverse μ κ π) :
    ((κ ∘ₘ μ) ⊗ₘ π).map Prod.swap = μ ⊗ₘ κ := by
  rw [(isBayesianInverse_iff μ κ π).mp h, Measure.map_map measurable_swap measurable_swap]
  simp [Function.comp_def]

private lemma IsBayesianInverse.lintegral_compProd {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {π : Kernel β α} [IsSFiniteKernel π]
    (h : IsBayesianInverse μ κ π) {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ab, g ab ∂(μ ⊗ₘ κ) = ∫⁻ b, ∫⁻ a, g (a, b) ∂(π b) ∂(κ ∘ₘ μ) := by
  rw [← h.map_swap, lintegral_map hg measurable_swap,
    Measure.lintegral_compProd (f := fun p : β × α ↦ g p.swap) (hg.comp measurable_swap)]
  rfl

/-- Pushing a Bayesian-inverse disintegration onto `α` yields `(μ ⊗ₘ κ).fst`. -/
theorem IsBayesianInverse.comp_eq_fst {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {π : Kernel β α} [IsSFiniteKernel π]
    (h : IsBayesianInverse μ κ π) :
    π ∘ₘ (κ ∘ₘ μ) = (μ ⊗ₘ κ).fst := by
  rw [← Measure.snd_compProd, (isBayesianInverse_iff μ κ π).mp h, Measure.snd_map_swap]

/-- Marginal recovery `π ∘ₘ (κ ∘ₘ μ) = μ` when `κ` is a Markov kernel. -/
theorem IsBayesianInverse.comp_eq_self {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsMarkovKernel κ] {π : Kernel β α} [IsSFiniteKernel π]
    (h : IsBayesianInverse μ κ π) :
    π ∘ₘ (κ ∘ₘ μ) = μ := by rw [h.comp_eq_fst, Measure.fst_compProd]

/-- The identity kernel `Kernel.id` is its own Bayesian inverse for any $s$-finite measure `μ`. -/
theorem isBayesianInverse_id (μ : Measure α) [SFinite μ] :
    IsBayesianInverse μ Kernel.id Kernel.id := by
  rw [isBayesianInverse_iff, Measure.id_comp, Measure.compProd_id]
  have hdiag : Measurable (@Function.diag α) := measurable_id.prodMk measurable_id
  have hswap : Prod.swap ∘ (@Function.diag α) = Function.diag := funext fun _ ↦ rfl
  rw [Measure.map_map measurable_swap hdiag, hswap]

/-- On a nonempty standard Borel space, `κ†μ` satisfies `IsBayesianInverse μ κ (κ†μ)`. -/
theorem isBayesianInverse_posterior [StandardBorelSpace α] [Nonempty α]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ] :
    IsBayesianInverse μ κ (κ†μ) :=
  compProd_posterior_eq_map_swap

/-- Nontrivial positive witness for `IsBayesianInverse` on the two-element carrier `Bool`. -/
theorem exists_isBayesianInverse_bool :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (κ π : Kernel Bool Bool)
      (_ : IsMarkovKernel κ) (_ : IsMarkovKernel π), IsBayesianInverse μ κ π :=
  ⟨Measure.dirac true, inferInstance, .id, .id, inferInstance, inferInstance,
    isBayesianInverse_id _⟩

/-- Nontrivial negative witness for `IsBayesianInverse` among Markov kernels on `Bool`. -/
theorem exists_not_isBayesianInverse_bool :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (κ π : Kernel Bool Bool)
      (_ : IsMarkovKernel κ) (_ : IsMarkovKernel π), ¬ IsBayesianInverse μ κ π := by
  refine ⟨Measure.dirac true, inferInstance, Kernel.id,
    Kernel.const Bool (Measure.dirac false), inferInstance, inferInstance, ?_⟩
  rw [isBayesianInverse_iff, Measure.id_comp, Measure.compProd_id]
  intro h
  have hdiag : Measurable (@Function.diag Bool) := measurable_id.prodMk measurable_id
  have h1 := congr_arg (fun ν : Measure (Bool × Bool) ↦ ν {(true, true)}) h
  rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_dirac,
    Measure.map_apply measurable_swap (measurableSet_singleton _),
    Measure.map_apply hdiag (measurable_swap (measurableSet_singleton _))] at h1
  simp [Function.diag] at h1

end BayesianInverse

section LatentBackdoor

variable {𝒰 𝒵 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒰] [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Latent-confounder back-door identification, outcome-side blocking**: when the latent outcome
kernel factors through `(𝒵 × 𝒳)` via `κY.comap (fun p : (𝒰 × 𝒵) × 𝒳 ↦ (p.1.2, p.2))`, the latent
interventional law `backdoorMeasure (μU ⊗ₘ κZ) ... x` equals the observable back-door adjustment
law `backdoorMeasure (κZ ∘ₘ μU) κY x`. -/
theorem backdoorMeasure_comap_snd (μU : Measure 𝒰) [SFinite μU]
    (κZ : Kernel 𝒰 𝒵) [IsSFiniteKernel κZ] (κY : Kernel (𝒵 × 𝒳) 𝒴) (x : 𝒳) :
    backdoorMeasure (μU ⊗ₘ κZ)
      (κY.comap (fun p : (𝒰 × 𝒵) × 𝒳 ↦ (p.1.2, p.2))
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) x =
      backdoorMeasure (κZ ∘ₘ μU) κY x := by
  ext B hB
  have hg : Measurable (fun z : 𝒵 ↦ κY (z, x) B) :=
    (κY.measurable_coe hB).comp (measurable_id.prodMk measurable_const)
  rw [backdoorMeasure_apply _ _ _ hB, backdoorMeasure_apply _ _ _ hB,
    ← Measure.snd_compProd μU κZ, Measure.snd,
    lintegral_map (f := fun z : 𝒵 ↦ κY (z, x) B) hg measurable_snd]
  rfl

/-- Observable conditional outcome kernel `κ_{Y | Z, X}^{obs} : Kernel (𝒵 × 𝒳) 𝒴` obtained by
integrating out the latent confounder `u ~ π z` via `κY ∘ₖ ((π ×ₖ Kernel.id) ∥ₖ Kernel.id)`. -/
@[expose]
noncomputable def obsBackdoorOutcomeKernel (π : Kernel 𝒵 𝒰)
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) : Kernel (𝒵 × 𝒳) 𝒴 := κY ∘ₖ ((π ×ₖ Kernel.id) ∥ₖ Kernel.id)

/-- Definitional equation for `obsBackdoorOutcomeKernel`. -/
theorem obsBackdoorOutcomeKernel_def (π : Kernel 𝒵 𝒰) (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) :
    obsBackdoorOutcomeKernel π κY = κY ∘ₖ ((π ×ₖ Kernel.id) ∥ₖ Kernel.id) := rfl

/-- Lebesgue-integral evaluation of `obsBackdoorOutcomeKernel π κY (z, x')` on `B`. -/
theorem obsBackdoorOutcomeKernel_apply_lintegral (π : Kernel 𝒵 𝒰) [IsSFiniteKernel π]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) (z : 𝒵) (x' : 𝒳) {B : Set 𝒴} (hB : MeasurableSet B) :
    obsBackdoorOutcomeKernel π κY (z, x') B = ∫⁻ u, κY ((u, z), x') B ∂(π z) := by
  rw [obsBackdoorOutcomeKernel_def, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_parallelComp _ (κY.measurable_coe hB)]
  simp only [Kernel.id_apply]
  have h1 (uz : 𝒰 × 𝒵) : ∫⁻ x'', κY (uz, x'') B ∂Measure.dirac x' = κY (uz, x') B :=
    lintegral_dirac' x' ((κY.measurable_coe hB).comp (measurable_const.prodMk measurable_id))
  simp_rw [h1]
  exact Kernel.lintegral_prod_id (f := fun uz ↦ κY (uz, x') B)
    ((κY.measurable_coe hB).comp (measurable_id.prodMk measurable_const)) π z

/-- `obsBackdoorOutcomeKernel` preserves $s$-finiteness. -/
instance instIsSFiniteKernelObsBackdoorOutcomeKernel (π : Kernel 𝒵 𝒰)
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) [IsSFiniteKernel κY] :
    IsSFiniteKernel (obsBackdoorOutcomeKernel π κY) := by
  rw [obsBackdoorOutcomeKernel_def]; infer_instance

/-- `obsBackdoorOutcomeKernel` preserves finiteness. -/
instance instIsFiniteKernelObsBackdoorOutcomeKernel (π : Kernel 𝒵 𝒰) [IsFiniteKernel π]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) [IsFiniteKernel κY] :
    IsFiniteKernel (obsBackdoorOutcomeKernel π κY) := by
  rw [obsBackdoorOutcomeKernel_def]; infer_instance

/-- `obsBackdoorOutcomeKernel` preserves the Markov property. -/
instance instIsMarkovKernelObsBackdoorOutcomeKernel (π : Kernel 𝒵 𝒰) [IsMarkovKernel π]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) [IsMarkovKernel κY] :
    IsMarkovKernel (obsBackdoorOutcomeKernel π κY) := by
  rw [obsBackdoorOutcomeKernel_def]; infer_instance

/-- **Latent-confounder back-door identification, observable joint marginal under treatment-side
blocking**: if `π` is an $s$-finite Bayesian inverse of `κZ` with respect to `μU` and treatment is
generated from `𝒵` alone via `κX.prodMkLeft 𝒰`, then pushing forward the latent joint law along
`(((u, z), x'), y) ↦ ((z, x'), y)` yields `((κZ ∘ₘ μU) ⊗ₘ κX) ⊗ₘ obsBackdoorOutcomeKernel π κY`. -/
theorem map_obs_marginal_backdoor {μU : Measure 𝒰} [SFinite μU]
    {κZ : Kernel 𝒰 𝒵} [IsSFiniteKernel κZ] {π : Kernel 𝒵 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κZ π) (κX : Kernel 𝒵 𝒳) [IsSFiniteKernel κX]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) [IsSFiniteKernel κY] :
    ((((μU ⊗ₘ κZ) ⊗ₘ κX.prodMkLeft 𝒰) ⊗ₘ κY).map
      (fun p : ((𝒰 × 𝒵) × 𝒳) × 𝒴 ↦ ((p.1.1.2, p.1.2), p.2))) =
      (((κZ ∘ₘ μU) ⊗ₘ κX) ⊗ₘ obsBackdoorOutcomeKernel π κY) := by
  ext S hS
  let proj : ((𝒰 × 𝒵) × 𝒳) × 𝒴 → (𝒵 × 𝒳) × 𝒴 := fun p ↦ ((p.1.1.2, p.1.2), p.2)
  have hproj : Measurable proj :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  rw [Measure.map_apply hproj hS, Measure.compProd_apply (hproj hS), Measure.compProd_apply hS,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hproj hS)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS),
    hπ.lintegral_compProd
      (Measurable.lintegral_kernel_prod_right' (Kernel.measurable_kernel_prodMk_left (hproj hS)))]
  refine lintegral_congr fun z ↦ ?_
  have hpre_eq (u : 𝒰) (x' : 𝒳) :
      Prod.mk ((u, z), x') ⁻¹' (proj ⁻¹' S) = Prod.mk (z, x') ⁻¹' S := rfl
  simp only [Kernel.prodMkLeft_apply, hpre_eq]
  have hm : Measurable (fun p : 𝒰 × 𝒳 ↦ κY ((p.1, z), p.2) (Prod.mk (z, p.2) ⁻¹' S)) :=
    (Kernel.measurable_kernel_prodMk_left (hproj hS)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun x' ↦
    (obsBackdoorOutcomeKernel_apply_lintegral π κY z x' (measurable_prodMk_left hS)).symm

/-- **Latent-confounder back-door identification, treatment-side blocking**: for any $s$-finite
Bayesian inverse `π` of `(μU, κZ)`, the latent interventional law `backdoorMeasure (μU ⊗ₘ κZ) κY x`
equals the observable law `backdoorMeasure (κZ ∘ₘ μU) (obsBackdoorOutcomeKernel π κY) x`. -/
theorem backdoorMeasure_latent_eq_obs {μU : Measure 𝒰} [SFinite μU]
    {κZ : Kernel 𝒰 𝒵} [IsSFiniteKernel κZ] {π : Kernel 𝒵 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κZ π) (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) (x : 𝒳) :
    backdoorMeasure (μU ⊗ₘ κZ) κY x =
      backdoorMeasure (κZ ∘ₘ μU) (obsBackdoorOutcomeKernel π κY) x := by
  ext B hB
  let g : 𝒰 × 𝒵 → ℝ≥0∞ := fun uz ↦ κY (uz, x) B
  have hg : Measurable g := (κY.measurable_coe hB).comp (measurable_id.prodMk measurable_const)
  rw [backdoorMeasure_apply _ _ _ hB, backdoorMeasure_apply _ _ _ hB,
    hπ.lintegral_compProd (g := g) hg]
  simp_rw [g, obsBackdoorOutcomeKernel_apply_lintegral π κY _ x hB]

/-- Specialization of `map_obs_marginal_backdoor` to the canonical posterior `κZ†μU`. -/
theorem map_obs_marginal_backdoor_posterior [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (μU : Measure 𝒰) [IsFiniteMeasure μU] (κZ : Kernel 𝒰 𝒵) [IsFiniteKernel κZ]
    (κX : Kernel 𝒵 𝒳) [IsSFiniteKernel κX]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) [IsSFiniteKernel κY] :
    ((((μU ⊗ₘ κZ) ⊗ₘ κX.prodMkLeft 𝒰) ⊗ₘ κY).map
      (fun p : ((𝒰 × 𝒵) × 𝒳) × 𝒴 ↦ ((p.1.1.2, p.1.2), p.2))) =
      (((κZ ∘ₘ μU) ⊗ₘ κX) ⊗ₘ obsBackdoorOutcomeKernel (κZ†μU) κY) :=
  map_obs_marginal_backdoor (isBayesianInverse_posterior μU κZ) κX κY

/-- Specialization of `backdoorMeasure_latent_eq_obs` to the canonical posterior `κZ†μU`. -/
theorem backdoorMeasure_latent_eq_obs_posterior [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (μU : Measure 𝒰) [IsFiniteMeasure μU] (κZ : Kernel 𝒰 𝒵) [IsFiniteKernel κZ]
    (κY : Kernel ((𝒰 × 𝒵) × 𝒳) 𝒴) (x : 𝒳) :
    backdoorMeasure (μU ⊗ₘ κZ) κY x =
      backdoorMeasure (κZ ∘ₘ μU) (obsBackdoorOutcomeKernel (κZ†μU) κY) x :=
  backdoorMeasure_latent_eq_obs (isBayesianInverse_posterior μU κZ) κY x

end LatentBackdoor

/-! ### 4. Pearl's front-door adjustment theorem -/

section FrontdoorAdjustment

variable {𝒰 𝒳 ℳ 𝒴 : Type*}
  [MeasurableSpace 𝒰] [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [MeasurableSpace 𝒴]

/-- Latent interventional outcome law `κY ∘ₘ (μU.prod (κM x))` under `do(X := x)` in the
front-door causal graph `U → X → M → Y` with `U → Y`. -/
@[expose]
noncomputable def latentFrontdoorLaw (μU : Measure 𝒰) (κM : Kernel 𝒳 ℳ)
    (κY : Kernel (𝒰 × ℳ) 𝒴) (x : 𝒳) : Measure 𝒴 := κY ∘ₘ (μU.prod (κM x))

/-- Definitional equation for `latentFrontdoorLaw`. -/
theorem latentFrontdoorLaw_def (μU : Measure 𝒰) (κM : Kernel 𝒳 ℳ) (κY : Kernel (𝒰 × ℳ) 𝒴)
    (x : 𝒳) : latentFrontdoorLaw μU κM κY x = κY ∘ₘ (μU.prod (κM x)) := rfl

/-- Evaluation of `latentFrontdoorLaw μU κM κY x` on a measurable outcome event `B`. -/
theorem latentFrontdoorLaw_apply (μU : Measure 𝒰)
    (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM] (κY : Kernel (𝒰 × ℳ) 𝒴) (x : 𝒳)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    latentFrontdoorLaw μU κM κY x B = ∫⁻ u, ∫⁻ m, κY (u, m) B ∂(κM x) ∂μU := by
  rw [latentFrontdoorLaw_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_prod _ (κY.measurable_coe hB).aemeasurable]

/-- `latentFrontdoorLaw` preserves $s$-finiteness. -/
instance instSFiniteLatentFrontdoorLaw (μU : Measure 𝒰) [SFinite μU]
    (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM] (κY : Kernel (𝒰 × ℳ) 𝒴) [IsSFiniteKernel κY] (x : 𝒳) :
    SFinite (latentFrontdoorLaw μU κM κY x) := by rw [latentFrontdoorLaw_def]; infer_instance

/-- `latentFrontdoorLaw` is a probability measure for probability `μU` and Markov `κM`, `κY`. -/
instance instIsProbabilityMeasureLatentFrontdoorLaw (μU : Measure 𝒰) [IsProbabilityMeasure μU]
    (κM : Kernel 𝒳 ℳ) [IsMarkovKernel κM] (κY : Kernel (𝒰 × ℳ) 𝒴) [IsMarkovKernel κY] (x : 𝒳) :
    IsProbabilityMeasure (latentFrontdoorLaw μU κM κY x) := by
  rw [latentFrontdoorLaw_def]; infer_instance

/-- Observable conditional outcome kernel `κ_{Y | X, M}^{obs} : Kernel (𝒳 × ℳ) 𝒴` in the
front-door model, integrating `u ~ π x'` via `κY ∘ₖ (π ∥ₖ Kernel.id)`. -/
@[expose]
noncomputable def obsFrontdoorOutcomeKernel (π : Kernel 𝒳 𝒰) (κY : Kernel (𝒰 × ℳ) 𝒴) :
    Kernel (𝒳 × ℳ) 𝒴 := κY ∘ₖ (π ∥ₖ Kernel.id)

/-- Definitional equation for `obsFrontdoorOutcomeKernel`. -/
theorem obsFrontdoorOutcomeKernel_def (π : Kernel 𝒳 𝒰) (κY : Kernel (𝒰 × ℳ) 𝒴) :
    obsFrontdoorOutcomeKernel π κY = κY ∘ₖ (π ∥ₖ Kernel.id) := rfl

/-- Lebesgue-integral evaluation of `obsFrontdoorOutcomeKernel π κY (x', m)` on `B`. -/
theorem obsFrontdoorOutcomeKernel_apply_lintegral (π : Kernel 𝒳 𝒰) [IsSFiniteKernel π]
    (κY : Kernel (𝒰 × ℳ) 𝒴) (x' : 𝒳) (m : ℳ) {B : Set 𝒴} (hB : MeasurableSet B) :
    obsFrontdoorOutcomeKernel π κY (x', m) B = ∫⁻ u, κY (u, m) B ∂(π x') := by
  rw [obsFrontdoorOutcomeKernel_def, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_parallelComp _ (κY.measurable_coe hB)]
  simp only [Kernel.id_apply]
  have h1 (u : 𝒰) : ∫⁻ m', κY (u, m') B ∂Measure.dirac m = κY (u, m) B :=
    lintegral_dirac' m ((κY.measurable_coe hB).comp (measurable_const.prodMk measurable_id))
  simp_rw [h1]

/-- `obsFrontdoorOutcomeKernel` preserves $s$-finiteness. -/
instance instIsSFiniteKernelObsFrontdoorOutcomeKernel (π : Kernel 𝒳 𝒰) (κY : Kernel (𝒰 × ℳ) 𝒴)
    [IsSFiniteKernel κY] : IsSFiniteKernel (obsFrontdoorOutcomeKernel π κY) := by
  rw [obsFrontdoorOutcomeKernel_def]; infer_instance

/-- `obsFrontdoorOutcomeKernel` preserves finiteness. -/
instance instIsFiniteKernelObsFrontdoorOutcomeKernel (π : Kernel 𝒳 𝒰) [IsFiniteKernel π]
    (κY : Kernel (𝒰 × ℳ) 𝒴) [IsFiniteKernel κY] :
    IsFiniteKernel (obsFrontdoorOutcomeKernel π κY) := by
  rw [obsFrontdoorOutcomeKernel_def]; infer_instance

/-- `obsFrontdoorOutcomeKernel` preserves the Markov property. -/
instance instIsMarkovKernelObsFrontdoorOutcomeKernel (π : Kernel 𝒳 𝒰) [IsMarkovKernel π]
    (κY : Kernel (𝒰 × ℳ) 𝒴) [IsMarkovKernel κY] :
    IsMarkovKernel (obsFrontdoorOutcomeKernel π κY) := by
  rw [obsFrontdoorOutcomeKernel_def]; infer_instance

/-- **Front-door observable joint marginal**: in the four-variable observational chain
`((U, X), M, Y)` generated by `μU`, `κX`, `κM.prodMkLeft 𝒰`, and `κY` acting on `(U, M)`, pushing
forward along `(((u, x'), m), y) ↦ ((x', m), y)` yields
`((κX ∘ₘ μU) ⊗ₘ κM) ⊗ₘ obsFrontdoorOutcomeKernel π κY` for any $s$-finite Bayesian inverse `π`. -/
theorem map_obs_marginal_frontdoor {μU : Measure 𝒰} [SFinite μU]
    {κX : Kernel 𝒰 𝒳} [IsSFiniteKernel κX] {π : Kernel 𝒳 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κX π) (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM]
    (κY : Kernel (𝒰 × ℳ) 𝒴) [IsSFiniteKernel κY] :
    ((((μU ⊗ₘ κX) ⊗ₘ κM.prodMkLeft 𝒰) ⊗ₘ
      (κY.comap (fun p : (𝒰 × 𝒳) × ℳ ↦ (p.1.1, p.2))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).map
      (fun p : ((𝒰 × 𝒳) × ℳ) × 𝒴 ↦ ((p.1.1.2, p.1.2), p.2))) =
      (((κX ∘ₘ μU) ⊗ₘ κM) ⊗ₘ obsFrontdoorOutcomeKernel π κY) := by
  ext S hS
  let sel : (𝒰 × 𝒳) × ℳ → 𝒰 × ℳ := fun p ↦ (p.1.1, p.2)
  have hsel : Measurable sel := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let proj : ((𝒰 × 𝒳) × ℳ) × 𝒴 → (𝒳 × ℳ) × 𝒴 := fun p ↦ ((p.1.1.2, p.1.2), p.2)
  have hproj : Measurable proj :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  rw [Measure.map_apply hproj hS, Measure.compProd_apply (hproj hS), Measure.compProd_apply hS,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hproj hS)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS),
    hπ.lintegral_compProd
      (Measurable.lintegral_kernel_prod_right' (Kernel.measurable_kernel_prodMk_left (hproj hS)))]
  refine lintegral_congr fun x' ↦ ?_
  have hpre_eq (u : 𝒰) (m : ℳ) :
      Prod.mk ((u, x'), m) ⁻¹' (proj ⁻¹' S) = Prod.mk (x', m) ⁻¹' S := rfl
  simp only [Kernel.prodMkLeft_apply, Kernel.comap_apply, hpre_eq]
  have hm : Measurable (fun p : 𝒰 × ℳ ↦ κY p (Prod.mk (x', p.2) ⁻¹' S)) := by
    change Measurable (fun p : 𝒰 × ℳ ↦
      (κY.comap sel hsel) ((p.1, x'), p.2) (Prod.mk ((p.1, x'), p.2) ⁻¹' (proj ⁻¹' S)))
    exact (Kernel.measurable_kernel_prodMk_left (hproj hS)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun m ↦
    (obsFrontdoorOutcomeKernel_apply_lintegral π κY x' m (measurable_prodMk_left hS)).symm

/-- **Mediator intervention recovery ($s$-finite form)**: for arbitrary $s$-finite `μU`, `κX`, `π`
with `IsBayesianInverse μU κX π`, marginalizing `obsFrontdoorOutcomeKernel π κY` against
`κX ∘ₘ μU` recovers `sliceActionKernel κY m ∘ₘ (μU ⊗ₘ κX).fst`. -/
theorem mediatorMarginalKernel_obsFrontdoorOutcomeKernel_eq_comp_fst {μU : Measure 𝒰}
    [SFinite μU] {κX : Kernel 𝒰 𝒳} [IsSFiniteKernel κX] {π : Kernel 𝒳 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κX π) (κY : Kernel (𝒰 × ℳ) 𝒴) (m : ℳ) :
    mediatorMarginalKernel (κX ∘ₘ μU) (obsFrontdoorOutcomeKernel π κY) m =
      sliceActionKernel κY m ∘ₘ (μU ⊗ₘ κX).fst := by
  ext B hB
  let g : 𝒰 → ℝ≥0∞ := fun u ↦ κY (u, m) B
  have hg : Measurable g := (κY.measurable_coe hB).comp (measurable_id.prodMk measurable_const)
  rw [mediatorMarginalKernel_apply_lintegral _ _ _ hB, ← hπ.comp_eq_fst,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [obsFrontdoorOutcomeKernel_apply_lintegral π κY _ m hB, sliceActionKernel_apply]
  exact (Measure.lintegral_bind (Kernel.aemeasurable _) (f := g) hg.aemeasurable).symm

/-- **Mediator intervention recovery (Markov treatment mechanism)**: when `κX` is a Markov kernel
and `IsBayesianInverse μU κX π`, marginalizing `obsFrontdoorOutcomeKernel π κY` against `κX ∘ₘ μU`
recovers the latent mediator interventional law `sliceActionKernel κY m ∘ₘ μU`. -/
theorem mediatorMarginalKernel_obsFrontdoorOutcomeKernel {μU : Measure 𝒰} [SFinite μU]
    {κX : Kernel 𝒰 𝒳} [IsMarkovKernel κX] {π : Kernel 𝒳 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κX π) (κY : Kernel (𝒰 × ℳ) 𝒴) (m : ℳ) :
    mediatorMarginalKernel (κX ∘ₘ μU) (obsFrontdoorOutcomeKernel π κY) m =
      sliceActionKernel κY m ∘ₘ μU := by
  rw [mediatorMarginalKernel_obsFrontdoorOutcomeKernel_eq_comp_fst hπ κY m, Measure.fst_compProd]

/-- **Pearl's front-door adjustment ($s$-finite form)**: for arbitrary $s$-finite `μU`, `κX`, `κM`,
`π` with `IsBayesianInverse μU κX π`, the observable front-door law equals
`latentFrontdoorLaw (μU ⊗ₘ κX).fst κM κY x`. -/
theorem frontdoorMeasure_obsFrontdoorOutcomeKernel_eq_fst {μU : Measure 𝒰} [SFinite μU]
    {κX : Kernel 𝒰 𝒳} [IsSFiniteKernel κX] {π : Kernel 𝒳 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κX π) (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM]
    (κY : Kernel (𝒰 × ℳ) 𝒴) (x : 𝒳) :
    frontdoorMeasure (κX ∘ₘ μU) κM (obsFrontdoorOutcomeKernel π κY) x =
      latentFrontdoorLaw (μU ⊗ₘ κX).fst κM κY x := by
  ext B hB
  rw [frontdoorMeasure_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    latentFrontdoorLaw_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_prod_symm _ (κY.measurable_coe hB).aemeasurable]
  refine lintegral_congr fun m ↦ ?_
  rw [mediatorMarginalKernel_obsFrontdoorOutcomeKernel_eq_comp_fst hπ κY m,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [sliceActionKernel_apply]

/-- **Pearl's front-door adjustment theorem**: when `κX` is a Markov kernel and `π` is an
$s$-finite Bayesian inverse of `(μU, κX)`, the observable front-door adjustment law equals the true
latent interventional law `latentFrontdoorLaw μU κM κY x`. -/
theorem frontdoorMeasure_obsFrontdoorOutcomeKernel {μU : Measure 𝒰} [SFinite μU]
    {κX : Kernel 𝒰 𝒳} [IsMarkovKernel κX] {π : Kernel 𝒳 𝒰} [IsSFiniteKernel π]
    (hπ : IsBayesianInverse μU κX π) (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM]
    (κY : Kernel (𝒰 × ℳ) 𝒴) (x : 𝒳) :
    frontdoorMeasure (κX ∘ₘ μU) κM (obsFrontdoorOutcomeKernel π κY) x =
      latentFrontdoorLaw μU κM κY x := by
  rw [frontdoorMeasure_obsFrontdoorOutcomeKernel_eq_fst hπ κM κY x, Measure.fst_compProd]

/-- Specialization of Pearl's front-door adjustment theorem to the canonical posterior `κX†μU`. -/
theorem frontdoorMeasure_obsFrontdoorOutcomeKernel_posterior [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (μU : Measure 𝒰) [IsFiniteMeasure μU] (κX : Kernel 𝒰 𝒳) [IsMarkovKernel κX]
    (κM : Kernel 𝒳 ℳ) [IsSFiniteKernel κM] (κY : Kernel (𝒰 × ℳ) 𝒴) (x : 𝒳) :
    frontdoorMeasure (κX ∘ₘ μU) κM (obsFrontdoorOutcomeKernel (κX†μU) κY) x =
      latentFrontdoorLaw μU κM κY x :=
  frontdoorMeasure_obsFrontdoorOutcomeKernel (isBayesianInverse_posterior μU κX) κM κY x

/-- Counterexample showing that `[IsMarkovKernel κX]` cannot be weakened to `[IsSFiniteKernel κX]`
(or `[IsFiniteKernel κX]`) in `mediatorMarginalKernel_obsFrontdoorOutcomeKernel` and
`frontdoorMeasure_obsFrontdoorOutcomeKernel`: taking `κX = 0` on `Bool` makes `κX ∘ₘ μU = 0`, so
every Markov kernel `π` satisfies `IsBayesianInverse μU κX π`, yet both observable adjustments
collapse to the zero measure whereas the latent interventional laws have unit mass. -/
theorem exists_frontdoor_nonMarkov_counterexample :
    ∃ (μU : Measure Bool) (_ : IsProbabilityMeasure μU) (κX : Kernel Bool Bool)
      (_ : IsFiniteKernel κX) (κM π : Kernel Bool Bool) (_ : IsMarkovKernel κM)
      (_ : IsMarkovKernel π) (κY : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel κY),
      IsBayesianInverse μU κX π ∧
      mediatorMarginalKernel (κX ∘ₘ μU) (obsFrontdoorOutcomeKernel π κY) true ≠
        sliceActionKernel κY true ∘ₘ μU ∧
      frontdoorMeasure (κX ∘ₘ μU) κM (obsFrontdoorOutcomeKernel π κY) true ≠
        latentFrontdoorLaw μU κM κY true := by
  refine ⟨Measure.dirac true, inferInstance, 0, inferInstance, .id, .id, inferInstance,
    inferInstance, Kernel.const (Bool × Bool) (Measure.dirac true), inferInstance,
    by simp [IsBayesianInverse], ?_, ?_⟩
  · intro h
    have h1 := congr_arg (fun ν : Measure Bool ↦ ν {true}) h
    rw [mediatorMarginalKernel_apply_lintegral _ _ _ (measurableSet_singleton true),
      ← backdoorMeasure_def, backdoorMeasure_dirac] at h1
    simp at h1
  · intro h
    have h1 := congr_arg (fun ν : Measure Bool ↦ ν {true}) h
    rw [frontdoorMeasure_apply _ _ _ _ (measurableSet_singleton true)] at h1
    simp [latentFrontdoorLaw_def] at h1

end FrontdoorAdjustment

/-! ### 5. Robins's sequential two-stage $g$-computation and Simpson's sign reversal -/

section SequentialGFormula

variable {ℒ₀ 𝒜₁ ℒ₁ 𝒜₂ 𝒴 : Type*}
  [MeasurableSpace ℒ₀] [MeasurableSpace 𝒜₁] [MeasurableSpace ℒ₁]
  [MeasurableSpace 𝒜₂] [MeasurableSpace 𝒴]

/-- **Robins's sequential two-stage $g$-computation formula**: in the five-stage interventional
law `((((μL0 ⊗ₘ δ_{a₁}) ⊗ₘ κL1) ⊗ₘ δ_{a₂}) ⊗ₘ κY)` on time-varying covariates `(ℒ₀, ℒ₁)` and
fixed sequential actions `(a₁, a₂)`, the `𝒴`-marginal evaluates on every measurable set `B` to
`∫⁻ l₀, ∫⁻ l₁, κY (((l₀, a₁), l₁), a₂) B ∂(κL1 (l₀, a₁)) ∂μL0`. -/
theorem snd_sequential_two_stage_g_formula (μL0 : Measure ℒ₀) [SFinite μL0]
    (κL1 : Kernel (ℒ₀ × 𝒜₁) ℒ₁) [IsSFiniteKernel κL1]
    (κY : Kernel (((ℒ₀ × 𝒜₁) × ℒ₁) × 𝒜₂) 𝒴) [IsSFiniteKernel κY]
    (a₁ : 𝒜₁) (a₂ : 𝒜₂) {B : Set 𝒴} (hB : MeasurableSet B) :
    (((((μL0 ⊗ₘ Kernel.const ℒ₀ (Measure.dirac a₁)) ⊗ₘ κL1) ⊗ₘ
      Kernel.const ((ℒ₀ × 𝒜₁) × ℒ₁) (Measure.dirac a₂)) ⊗ₘ κY).snd) B =
      ∫⁻ l₀, ∫⁻ l₁, κY (((l₀, a₁), l₁), a₂) B ∂(κL1 (l₀, a₁)) ∂μL0 := by
  rw [snd_compProd_const_dirac_compProd, backdoorMeasure_apply _ _ _ hB]
  have hmY : Measurable (fun p : (ℒ₀ × 𝒜₁) × ℒ₁ ↦ κY (p, a₂) B) :=
    (κY.measurable_coe hB).comp (measurable_id.prodMk measurable_const)
  rw [Measure.lintegral_compProd hmY, compProd_const_dirac_eq_map]
  let g : ℒ₀ × 𝒜₁ → ℝ≥0∞ := fun p ↦ ∫⁻ l₁, κY ((p, l₁), a₂) B ∂(κL1 p)
  have hg : Measurable g := hmY.lintegral_kernel_prod_right'
  exact lintegral_map (f := g) hg (measurable_id.prodMk measurable_const)

/-- Cylinder-event form of Robins's sequential two-stage $g$-computation on `Set.univ ×ˢ B`. -/
theorem sequential_two_stage_g_formula_univ_prod (μL0 : Measure ℒ₀) [SFinite μL0]
    (κL1 : Kernel (ℒ₀ × 𝒜₁) ℒ₁) [IsSFiniteKernel κL1]
    (κY : Kernel (((ℒ₀ × 𝒜₁) × ℒ₁) × 𝒜₂) 𝒴) [IsSFiniteKernel κY]
    (a₁ : 𝒜₁) (a₂ : 𝒜₂) {B : Set 𝒴} (hB : MeasurableSet B) :
    ((((μL0 ⊗ₘ Kernel.const ℒ₀ (Measure.dirac a₁)) ⊗ₘ κL1) ⊗ₘ
      Kernel.const ((ℒ₀ × 𝒜₁) × ℒ₁) (Measure.dirac a₂)) ⊗ₘ κY) (Set.univ ×ˢ B) =
      ∫⁻ l₀, ∫⁻ l₁, κY (((l₀, a₁), l₁), a₂) B ∂(κL1 (l₀, a₁)) ∂μL0 := by
  rw [← show Prod.snd ⁻¹' B = (Set.univ : Set (((ℒ₀ × 𝒜₁) × ℒ₁) × 𝒜₂)) ×ˢ B by ext p; simp,
    ← Measure.snd_apply hB, snd_sequential_two_stage_g_formula μL0 κL1 κY a₁ a₂ hB]

end SequentialGFormula

section SimpsonReversal

private noncomputable def simpsonPairMeasure (q p : ℝ≥0) : Measure Bool :=
  (q : ℝ≥0∞) • Measure.dirac false + (p : ℝ≥0∞) • Measure.dirac true

@[simp] private lemma simpsonPairMeasure_singleton_true (q p : ℝ≥0) :
    simpsonPairMeasure q p {true} = (p : ℝ≥0∞) := by simp [simpsonPairMeasure]

@[simp] private lemma simpsonPairMeasure_singleton_false (q p : ℝ≥0) :
    simpsonPairMeasure q p {false} = (q : ℝ≥0∞) := by simp [simpsonPairMeasure]

private lemma isProbabilityMeasure_simpsonPairMeasure {q p : ℝ≥0} (h : (q : ℝ) + p = 1) :
    IsProbabilityMeasure (simpsonPairMeasure q p) := by
  constructor
  have hqp : q + p = 1 := by exact_mod_cast h
  simp [simpsonPairMeasure, ← ENNReal.coe_add, hqp]

/-- Fair binary confounder prior `μ_Z({false}) = μ_Z({true}) = 1/2` for Simpson's reversal. -/
@[expose]
noncomputable def simpsonPriorZ : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional equation for `simpsonPriorZ`. -/
theorem simpsonPriorZ_def : simpsonPriorZ =
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl

private lemma simpsonPriorZ_eq_pair : simpsonPriorZ = simpsonPairMeasure (1 / 2) (1 / 2) := by
  simp [simpsonPriorZ_def, simpsonPairMeasure]

/-- Each singleton `{z}` has mass `1 / 2` under `simpsonPriorZ`. -/
@[simp, grind =] theorem simpsonPriorZ_singleton (z : Bool) : simpsonPriorZ {z} = 1 / 2 := by
  cases z <;> simp [simpsonPriorZ_eq_pair]

/-- `simpsonPriorZ` is a probability measure on `Bool`. -/
scoped instance instIsProbabilityMeasureSimpsonPriorZ : IsProbabilityMeasure simpsonPriorZ := by
  rw [simpsonPriorZ_eq_pair]; exact isProbabilityMeasure_simpsonPairMeasure (by push_cast; norm_num)

/-- Confounded binary treatment Markov kernel `κ_{X | Z}` (`1/5` at `false`, `4/5` at `true`). -/
@[expose]
noncomputable def simpsonTrtKernel : Kernel Bool Bool :=
  Kernel.boolKernel
    (((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true)
    (((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true)

/-- Definitional equation for `simpsonTrtKernel`. -/
theorem simpsonTrtKernel_def : simpsonTrtKernel = Kernel.boolKernel
    (((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true)
    (((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      ((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) := rfl

private lemma simpsonTrtKernel_apply_eq_pair (z : Bool) : simpsonTrtKernel z =
    if z then simpsonPairMeasure (1 / 5) (4 / 5) else simpsonPairMeasure (4 / 5) (1 / 5) := by
  cases z <;> rfl

/-- Treatment probability `simpsonTrtKernel z {true}` equals `4 / 5` at `true` and `1 / 5` at
`false`. -/
@[simp, grind =] theorem simpsonTrtKernel_singleton_true (z : Bool) :
    simpsonTrtKernel z {true} = if z then (4 / 5 : ℝ≥0) else (1 / 5 : ℝ≥0) := by
  cases z <;> simp [simpsonTrtKernel_apply_eq_pair]

/-- `simpsonTrtKernel` is a Markov kernel on `Bool`. -/
scoped instance instIsMarkovKernelSimpsonTrtKernel : IsMarkovKernel simpsonTrtKernel where
  isProbabilityMeasure z := by
    rw [simpsonTrtKernel_apply_eq_pair]
    cases z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact isProbabilityMeasure_simpsonPairMeasure (by push_cast; norm_num)

/-- Binary outcome Markov kernel `κ_{Y | Z, X}` with stratum risks `2/5`, `1/5`, `9/10`, `7/10`. -/
@[expose]
noncomputable def simpsonOutKernel : Kernel (Bool × Bool) Bool :=
  Kernel.ofFunOfCountable fun zx ↦
    let q : ℝ≥0 := if zx.1 then (if zx.2 then 3 / 10 else 1 / 10) else if zx.2 then 4 / 5 else 3 / 5
    let p : ℝ≥0 := if zx.1 then (if zx.2 then 7 / 10 else 9 / 10) else if zx.2 then 1 / 5 else 2 / 5
    (q : ℝ≥0∞) • Measure.dirac false + (p : ℝ≥0∞) • Measure.dirac true

/-- Definitional evaluation equation for `simpsonOutKernel`. -/
theorem simpsonOutKernel_def (zx : Bool × Bool) : simpsonOutKernel zx =
    let q : ℝ≥0 := if zx.1 then (if zx.2 then 3 / 10 else 1 / 10) else if zx.2 then 4 / 5 else 3 / 5
    let p : ℝ≥0 := if zx.1 then (if zx.2 then 7 / 10 else 9 / 10) else if zx.2 then 1 / 5 else 2 / 5
    (q : ℝ≥0∞) • Measure.dirac false + (p : ℝ≥0∞) • Measure.dirac true := rfl

private lemma simpsonOutKernel_apply_eq_pair (zx : Bool × Bool) : simpsonOutKernel zx =
    if zx.1 then
      if zx.2 then simpsonPairMeasure (3 / 10) (7 / 10) else simpsonPairMeasure (1 / 10) (9 / 10)
    else
      if zx.2 then simpsonPairMeasure (4 / 5) (1 / 5) else simpsonPairMeasure (3 / 5) (2 / 5) := by
  rcases zx with ⟨_ | _, _ | _⟩ <;> rfl

/-- Stratum-specific outcome probability `simpsonOutKernel (z, x) {true}` for each `(z, x)`. -/
@[simp, grind =]
theorem simpsonOutKernel_singleton_true (z x : Bool) : simpsonOutKernel (z, x) {true} =
    if z then (if x then (7 / 10 : ℝ≥0) else (9 / 10 : ℝ≥0))
    else (if x then (1 / 5 : ℝ≥0) else (2 / 5 : ℝ≥0)) := by
  cases z <;> cases x <;> simp [simpsonOutKernel_apply_eq_pair]

/-- `simpsonOutKernel` is a Markov kernel on `(Bool × Bool)` to `Bool`. -/
scoped instance instIsMarkovKernelSimpsonOutKernel : IsMarkovKernel simpsonOutKernel where
  isProbabilityMeasure zx := by
    rw [simpsonOutKernel_apply_eq_pair]
    rcases zx with ⟨_ | _, _ | _⟩ <;>
      exact isProbabilityMeasure_simpsonPairMeasure (by push_cast; norm_num)

private lemma simpson_joint_apply (S : Set ((Bool × Bool) × Bool)) :
    (((simpsonPriorZ ⊗ₘ simpsonTrtKernel) ⊗ₘ simpsonOutKernel) S) =
      ∑ z : Bool, ∑ x : Bool,
        simpsonPriorZ {z} * simpsonTrtKernel z {x} *
          simpsonOutKernel (z, x) (Prod.mk (z, x) ⁻¹' S) := by
  rw [Measure.compProd_apply (DiscreteMeasurableSpace.forall_measurableSet S),
    lintegral_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hzx : (simpsonPriorZ ⊗ₘ simpsonTrtKernel) {(z, x)} =
      simpsonPriorZ {z} * simpsonTrtKernel z {x} := by
    rw [show ({(z, x)} : Set (Bool × Bool)) = {z} ×ˢ {x} by ext p; cases p; simp,
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
    simp
  rw [hzx, mul_comm (simpsonOutKernel (z, x) _)]

private lemma simpson_joint_real_trt (b : Bool) :
    (((simpsonPriorZ ⊗ₘ simpsonTrtKernel) ⊗ₘ simpsonOutKernel).real {p | p.1.2 = b}) = 1 / 2 := by
  have hpre (z x : Bool) : Prod.mk (z, x) ⁻¹' ({p : (Bool × Bool) × Bool | p.1.2 = b}) =
      if x = b then Set.univ else ∅ := by ext y; cases x <;> cases b <;> simp
  rw [Measure.real, simpson_joint_apply]
  cases b <;>
    · simp only [Fintype.sum_bool, hpre, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        measure_univ, measure_empty, mul_one, mul_zero, add_zero, zero_add, simpsonPriorZ_eq_pair,
        simpsonTrtKernel_apply_eq_pair, simpsonPairMeasure_singleton_true,
        simpsonPairMeasure_singleton_false, ← ENNReal.coe_mul, ← ENNReal.coe_add,
        ENNReal.coe_toReal]
      push_cast; norm_num

private lemma simpson_joint_real_trt_out_true (b : Bool) :
    (((simpsonPriorZ ⊗ₘ simpsonTrtKernel) ⊗ₘ simpsonOutKernel).real
      {p | p.1.2 = b ∧ p.2 = true}) = if b then 3 / 10 else 1 / 4 := by
  have hpre (z x : Bool) :
      Prod.mk (z, x) ⁻¹' ({p : (Bool × Bool) × Bool | p.1.2 = b ∧ p.2 = true}) =
        if x = b then {true} else ∅ := by ext y; cases x <;> cases b <;> simp
  rw [Measure.real, simpson_joint_apply]
  cases b <;>
    · simp only [Fintype.sum_bool, hpre, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        measure_empty, mul_zero, add_zero, zero_add, simpsonPriorZ_eq_pair,
        simpsonTrtKernel_apply_eq_pair, simpsonOutKernel_apply_eq_pair,
        simpsonPairMeasure_singleton_true, simpsonPairMeasure_singleton_false, ← ENNReal.coe_mul,
        ← ENNReal.coe_add, ENNReal.coe_toReal]
      push_cast; norm_num

private lemma simpson_backdoor_real_apply (x : Bool) :
    (backdoorMeasure simpsonPriorZ simpsonOutKernel x).real {true} =
      if x then 9 / 20 else 13 / 20 := by
  rw [Measure.real, backdoorMeasure_apply _ _ _ (measurableSet_singleton true), lintegral_fintype]
  cases x <;>
    · simp only [Fintype.sum_bool, simpsonPriorZ_eq_pair, simpsonOutKernel_apply_eq_pair,
        Bool.false_eq_true, ↓reduceIte, simpsonPairMeasure_singleton_true,
        simpsonPairMeasure_singleton_false, ← ENNReal.coe_mul, ← ENNReal.coe_add,
        ENNReal.coe_toReal]
      push_cast; norm_num

/-- **Simpson's confounding sign reversal**: under `P := (simpsonPriorZ ⊗ₘ simpsonTrtKernel) ⊗ₘ
simpsonOutKernel`, both treatment arms have positive probability (`1/2`), the observational risk
difference `P(Y = true | X = true) - P(Y = true | X = false)` is strictly positive (`+1/10 > 0`),
yet in every confounder stratum `z : Bool` switching `X` from `false` to `true` strictly lowers
outcome risk and the causal `do`-contrast is strictly negative (`-1/5 < 0`). -/
theorem simpson_sign_reversal :
    let P := (simpsonPriorZ ⊗ₘ simpsonTrtKernel) ⊗ₘ simpsonOutKernel
    P.real {p | p.1.2 = true} > 0 ∧ P.real {p | p.1.2 = false} > 0 ∧
    P.real {p | p.1.2 = true ∧ p.2 = true} / P.real {p | p.1.2 = true} -
      P.real {p | p.1.2 = false ∧ p.2 = true} / P.real {p | p.1.2 = false} > 0 ∧
    (∀ z : Bool,
      (simpsonOutKernel (z, true)).real {true} < (simpsonOutKernel (z, false)).real {true}) ∧
    (backdoorMeasure simpsonPriorZ simpsonOutKernel true).real {true} -
      (backdoorMeasure simpsonPriorZ simpsonOutKernel false).real {true} < 0 := by
  dsimp only
  refine ⟨by rw [simpson_joint_real_trt true]; norm_num,
    by rw [simpson_joint_real_trt false]; norm_num,
    by rw [simpson_joint_real_trt true, simpson_joint_real_trt false,
        simpson_joint_real_trt_out_true true, simpson_joint_real_trt_out_true false]; norm_num,
    fun z ↦ ?_,
    by rw [simpson_backdoor_real_apply true, simpson_backdoor_real_apply false]; norm_num⟩
  cases z <;>
    · simp only [Measure.real, simpsonOutKernel_apply_eq_pair, Bool.false_eq_true, ↓reduceIte,
        simpsonPairMeasure_singleton_true, ENNReal.coe_toReal]
      push_cast; norm_num

/-- Existential formulation of Simpson's confounding sign reversal on `Bool`. -/
theorem exists_simpson_sign_reversal :
    ∃ (μZ : Measure Bool) (_ : IsProbabilityMeasure μZ) (κX : Kernel Bool Bool)
      (_ : IsMarkovKernel κX) (κY : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel κY),
      let P := (μZ ⊗ₘ κX) ⊗ₘ κY
      P.real {p | p.1.2 = true} > 0 ∧ P.real {p | p.1.2 = false} > 0 ∧
      P.real {p | p.1.2 = true ∧ p.2 = true} / P.real {p | p.1.2 = true} -
        P.real {p | p.1.2 = false ∧ p.2 = true} / P.real {p | p.1.2 = false} > 0 ∧
      (∀ z : Bool, (κY (z, true)).real {true} < (κY (z, false)).real {true}) ∧
      (backdoorMeasure μZ κY true).real {true} -
        (backdoorMeasure μZ κY false).real {true} < 0 :=
  ⟨simpsonPriorZ, inferInstance, simpsonTrtKernel, inferInstance, simpsonOutKernel, inferInstance,
    simpson_sign_reversal⟩

end SimpsonReversal

end ProbabilityTheory
