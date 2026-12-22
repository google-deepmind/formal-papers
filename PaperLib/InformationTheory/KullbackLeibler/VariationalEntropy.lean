module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Conditional Differential Entropy, ELBO, and Barber–Agakov Variational Bounds

This module develops Jensen's inequality and its strict-concavity equality characterization for
`Real.log`, conditional relative differential entropy via disintegration kernels, density-level
conditional differential entropy and chain rules (using
`PaperLib.InformationTheory.densityDiffEntropy` and `InformationTheory.densityRelEntropy` via
`PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic`),
the Evidence Lower Bound (ELBO) with its exact Kullback–Leibler decomposition, and the
Barber–Agakov variational lower bound on mutual information with its fiberwise Kullback–Leibler
gap identity and finite-alphabet witnesses.

## Main declarations

- **Jensen's inequality for `Real.log`**:
  `InformationTheory.integral_log_le_log_integral`,
  `InformationTheory.integral_log_eq_log_integral_iff`,
  `InformationTheory.integral_log_lt_log_integral_of_not_ae_const`.
- **Conditional differential entropy and chain rule**:
  `InformationTheory.condRelDiffEntropy`, `InformationTheory.condRelDiffEntropy_def`,
  `InformationTheory.condRelDiffEntropy_zero`, `InformationTheory.condRelDiffEntropy_prod`,
  `InformationTheory.condDiffEntropy`, `InformationTheory.condDiffEntropy_def`,
  `InformationTheory.condDiffEntropy_zero`, `InformationTheory.condDiffEntropy_prod`,
  `InformationTheory.marginalFstDensity`, `InformationTheory.marginalFstDensity_def`,
  `InformationTheory.marginalFstDensity_zero`, `InformationTheory.marginalSndDensity`,
  `InformationTheory.marginalSndDensity_def`, `InformationTheory.marginalSndDensity_zero`,
  `InformationTheory.condDensity`, `InformationTheory.condDensity_def`,
  `InformationTheory.condDensity_zero`,
  `InformationTheory.condDensityDiffEntropy`, `InformationTheory.condDensityDiffEntropy_def`,
  `InformationTheory.condDensityDiffEntropy_zero`,
  `InformationTheory.condRelDiffEntropy_withDensity_eq_condDensityDiffEntropy`,
  `InformationTheory.condDiffEntropy_withDensity_eq_condDensityDiffEntropy`,
  `InformationTheory.densityDiffEntropy_prod_eq_add`,
  `InformationTheory.mutualInfo_density_eq_integral`,
  `InformationTheory.mutualInfo_density_symm`.
- **Evidence Lower Bound (ELBO)**:
  `InformationTheory.variationalELBO`, `InformationTheory.variationalELBO_def`,
  `InformationTheory.variationalELBO_eq_neg_densityRelEntropy`,
  `InformationTheory.klDiv_variational_ne_top`,
  `InformationTheory.log_marginal_eq_klDiv_add_variationalELBO`,
  `InformationTheory.variationalELBO_le_log_marginal`,
  `InformationTheory.variationalELBO_eq_log_marginal_iff`.
- **Barber–Agakov variational lower bound and witnesses**:
  `InformationTheory.barberAgakovBound`, `InformationTheory.barberAgakovBound_def`,
  `InformationTheory.barberAgakovBound_zero_left`,
  `InformationTheory.barberAgakov_kl_gap`, `InformationTheory.fiberwise_kl_nonneg`,
  `InformationTheory.barberAgakovBound_le_mutualInfo`,
  `InformationTheory.barberAgakovBound_eq_mutualInfo_iff`,
  `InformationTheory.witnessJointDensity`, `InformationTheory.witnessReversedSupportCond`,
  `InformationTheory.barberAgakovBound_witnessJointDensity_eq`,
  `InformationTheory.witnessReversedSupportCond_not_ac_and_klDiv_eq_top`.

## References

* Nuojin Cheng, Leonard Papenmeier, Stephen Becker, Luigi Nardi, *A Unified Framework for
  Entropy Search and Expected Improvement in Bayesian Optimization*, arXiv:2501.18756 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

open PaperLib.InformationTheory

section JensenLog

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hf_int : Integrable f μ) : 0 < ∫ ω, f ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int, pos_iff_ne_zero]
  intro hsupp
  have hzero : ∀ᵐ ω ∂μ, f ω = 0 := ae_iff.mpr (by simpa [Function.support] using hsupp)
  obtain ⟨ω, hpos, hz⟩ := (hf_pos.and hzero).exists
  exact hpos.ne' hz

private lemma integral_div_sub_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hm : ∫ ω, f ω ∂μ ≠ 0) :
    ∫ ω, (f ω / (∫ x, f x ∂μ) - 1) ∂μ = 0 := by
  have hdiv : Integrable (fun ω ↦ f ω / ∫ x, f x ∂μ) μ := hf_int.div_const _
  rw [integral_sub hdiv (integrable_const 1), integral_div, div_self hm,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- **Jensen's inequality for `Real.log`**: for a probability measure `μ` and a `μ`-almost
everywhere positive integrable function `f` with `Real.log ∘ f` integrable,
`∫ ω, Real.log (f ω) ∂μ ≤ Real.log (∫ ω, f ω ∂μ)`. -/
theorem integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hf_int : Integrable f μ) (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ) :
    ∫ ω, Real.log (f ω) ∂μ ≤ Real.log (∫ ω, f ω ∂μ) := by
  set m := ∫ ω, f ω ∂μ
  have hm : 0 < m := integral_pos_of_ae_pos hf_pos hf_int
  have hle : ∀ᵐ ω ∂μ, Real.log (f ω) - Real.log m ≤ f ω / m - 1 := by
    filter_upwards [hf_pos] with ω hfx
    rw [← Real.log_div hfx.ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hfx hm)
  have h1 : Integrable (fun ω ↦ Real.log (f ω) - Real.log m) μ :=
    hlog_int.sub (integrable_const (Real.log m))
  have h2 : Integrable (fun ω ↦ f ω / m - 1) μ :=
    (hf_int.div_const m).sub (integrable_const 1)
  have hint_le := integral_mono_ae h1 h2 hle
  rw [integral_sub hlog_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_div_sub_one hf_int hm.ne'] at hint_le
  linarith

/-- **Strict-concavity equality characterization in Jensen's inequality for `Real.log`**:
`∫ ω, Real.log (f ω) ∂μ = Real.log (∫ ω, f ω ∂μ)` if and only if `f` is `μ`-almost
everywhere equal to its mean `∫ ω, f ω ∂μ`. -/
theorem integral_log_eq_log_integral_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hf_int : Integrable f μ) (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ) :
    ∫ ω, Real.log (f ω) ∂μ = Real.log (∫ ω, f ω ∂μ) ↔
      f =ᵐ[μ] fun _ ↦ ∫ ω, f ω ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hm : 0 < m := integral_pos_of_ae_pos hf_pos hf_int
  have h1 : Integrable (fun ω ↦ Real.log (f ω) - Real.log m) μ :=
    hlog_int.sub (integrable_const (Real.log m))
  have h2 : Integrable (fun ω ↦ f ω / m - 1) μ :=
    (hf_int.div_const m).sub (integrable_const 1)
  let g : Ω → ℝ := fun ω ↦ (f ω / m - 1) - (Real.log (f ω) - Real.log m)
  have hg_int : Integrable g μ := h2.sub h1
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hf_pos] with ω hfx
    change 0 ≤ (f ω / m - 1) - (Real.log (f ω) - Real.log m)
    rw [sub_nonneg, ← Real.log_div hfx.ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hfx hm)
  have hg_eq : ∫ ω, g ω ∂μ = Real.log m - ∫ ω, Real.log (f ω) ∂μ := by
    change ∫ ω, (f ω / m - 1) - (Real.log (f ω) - Real.log m) ∂μ = _
    rw [integral_sub h2 h1, integral_div_sub_one hf_int hm.ne',
      integral_sub hlog_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  rw [eq_comm, ← sub_eq_zero, ← hg_eq, integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int]
  refine Filter.eventually_congr (hf_pos.mono fun ω hfx ↦ ?_)
  change (f ω / m - 1) - (Real.log (f ω) - Real.log m) = 0 ↔ f ω = m
  rw [sub_eq_zero, eq_comm, ← Real.log_div hfx.ne' hm.ne']
  refine ⟨fun h ↦ (div_eq_one_iff_eq hm.ne').mp (by_contra fun hne ↦
    (Real.log_lt_sub_one_of_pos (div_pos hfx hm) hne).ne h), fun h ↦ by simp [h, hm.ne']⟩

/-- **Strict Jensen gap for `Real.log`**: if `f` is not `μ`-almost everywhere constant,
then `0 < Real.log (∫ ω, f ω ∂μ) - ∫ ω, Real.log (f ω) ∂μ`. -/
theorem integral_log_lt_log_integral_of_not_ae_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω)
    (hf_int : Integrable f μ) (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ)
    (hne : ¬ (f =ᵐ[μ] fun _ ↦ ∫ ω, f ω ∂μ)) :
    0 < Real.log (∫ ω, f ω ∂μ) - ∫ ω, Real.log (f ω) ∂μ :=
  sub_pos.mpr ((integral_log_le_log_integral hf_pos hf_int hlog_int).lt_of_ne
    (mt (integral_log_eq_log_integral_iff hf_pos hf_int hlog_int).mp hne))

end JensenLog

section ConditionalDifferentialEntropy

/-- **Conditional relative differential entropy** of a finite joint measure `ρ` on `α × β`
given the first coordinate, defined via disintegration as
`∫ a, (relDiffEntropy mβ (ρ.condKernel a)).toReal ∂ρ.fst`. -/
noncomputable def condRelDiffEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (mβ : Measure β) (ρ : Measure (α × β))
    [IsFiniteMeasure ρ] : ℝ :=
  ∫ a, (relDiffEntropy mβ (ρ.condKernel a)).toReal ∂ρ.fst

/-- Definitional unfolding of `condRelDiffEntropy`. -/
theorem condRelDiffEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (mβ : Measure β) (ρ : Measure (α × β))
    [IsFiniteMeasure ρ] :
    condRelDiffEntropy mβ ρ = ∫ a, (relDiffEntropy mβ (ρ.condKernel a)).toReal ∂ρ.fst :=
  rfl

/-- Conditional relative differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem condRelDiffEntropy_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (mβ : Measure β) :
    condRelDiffEntropy mβ (0 : Measure (α × β)) = 0 := by
  simp [condRelDiffEntropy_def]

/-- For a product of probability measures `μ.prod ν` with finite `relDiffEntropy mβ ν`,
conditional relative differential entropy coerces back to `relDiffEntropy mβ ν`. -/
theorem condRelDiffEntropy_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (mβ : Measure β) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hbot : relDiffEntropy mβ ν ≠ ⊥) (htop : relDiffEntropy mβ ν ≠ ⊤) :
    ((condRelDiffEntropy mβ (μ.prod ν) : ℝ) : EReal) = relDiffEntropy mβ ν := by
  have hdis : μ.prod ν = (μ.prod ν).fst ⊗ₘ Kernel.const α ν := by
    rw [Measure.fst_prod, Measure.compProd_const]
  have hkern : ∀ᵐ a ∂(μ.prod ν).fst, Kernel.const α ν a = (μ.prod ν).condKernel a :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (Kernel.const α ν) hdis
  rw [condRelDiffEntropy_def]
  have hae : (fun a ↦ (relDiffEntropy mβ ((μ.prod ν).condKernel a)).toReal) =ᵐ[(μ.prod ν).fst]
      fun _ ↦ (relDiffEntropy mβ ν).toReal := by
    filter_upwards [hkern] with a ha
    rw [← ha, Kernel.const_apply]
  rw [integral_congr_ae hae, integral_const, Measure.fst_prod, probReal_univ, smul_eq_mul,
    one_mul, EReal.coe_toReal htop hbot]

/-- **Conditional Lebesgue differential entropy** of a finite measure `ρ` on `α × ℝ` given the
first coordinate. -/
noncomputable def condDiffEntropy {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsFiniteMeasure ρ] : ℝ :=
  condRelDiffEntropy volume ρ

/-- Definitional unfolding of `condDiffEntropy` as `condRelDiffEntropy volume ρ`. -/
theorem condDiffEntropy_def {α : Type*} [MeasurableSpace α] (ρ : Measure (α × ℝ))
    [IsFiniteMeasure ρ] :
    condDiffEntropy ρ = condRelDiffEntropy volume ρ :=
  rfl

/-- Conditional Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem condDiffEntropy_zero {α : Type*} [MeasurableSpace α] :
    condDiffEntropy (0 : Measure (α × ℝ)) = 0 := by
  simp [condDiffEntropy_def]

/-- For a product of probability measures `μ.prod ν` on `α × ℝ` with finite `diffEntropy ν`,
conditional Lebesgue differential entropy coerces back to `diffEntropy ν`. -/
theorem condDiffEntropy_prod {α : Type*} [MeasurableSpace α] (μ : Measure α) (ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hbot : diffEntropy ν ≠ ⊥) (htop : diffEntropy ν ≠ ⊤) :
    ((condDiffEntropy (μ.prod ν) : ℝ) : EReal) = diffEntropy ν := by
  rw [condDiffEntropy_def, diffEntropy_def] at *
  exact condRelDiffEntropy_prod volume μ ν hbot htop

/-- **First marginal density** `p₁(a) = ∫ b, p(a, b) dmβ` of a joint density `p : α × β → ℝ`. -/
noncomputable def marginalFstDensity {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (p : α × β → ℝ) (a : α) : ℝ :=
  ∫ b, p (a, b) ∂mβ

/-- Definitional unfolding of `marginalFstDensity`. -/
theorem marginalFstDensity_def {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (p : α × β → ℝ) (a : α) :
    marginalFstDensity mβ p a = ∫ b, p (a, b) ∂mβ :=
  rfl

/-- First marginal density of the zero function vanishes. -/
@[simp, grind =]
theorem marginalFstDensity_zero {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (a : α) :
    marginalFstDensity mβ (0 : α × β → ℝ) a = 0 := by
  simp [marginalFstDensity_def]

/-- **Second marginal density** `p₂(b) = ∫ a, p(a, b) dmα` of a joint density `p : α × β → ℝ`. -/
noncomputable def marginalSndDensity {α β : Type*} [MeasurableSpace α]
    (mα : Measure α) (p : α × β → ℝ) (b : β) : ℝ :=
  ∫ a, p (a, b) ∂mα

/-- Definitional unfolding of `marginalSndDensity`. -/
theorem marginalSndDensity_def {α β : Type*} [MeasurableSpace α]
    (mα : Measure α) (p : α × β → ℝ) (b : β) :
    marginalSndDensity mα p b = ∫ a, p (a, b) ∂mα :=
  rfl

/-- Second marginal density of the zero function vanishes. -/
@[simp, grind =]
theorem marginalSndDensity_zero {α β : Type*} [MeasurableSpace α]
    (mα : Measure α) (b : β) :
    marginalSndDensity mα (0 : α × β → ℝ) b = 0 := by
  simp [marginalSndDensity_def]

/-- **Conditional density** `p(b | a) = p(a, b) / p₁(a)` induced by a joint density `p`. -/
noncomputable def condDensity {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (p : α × β → ℝ) (a : α) (b : β) : ℝ :=
  p (a, b) / marginalFstDensity mβ p a

/-- Definitional unfolding of `condDensity`. -/
theorem condDensity_def {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (p : α × β → ℝ) (a : α) (b : β) :
    condDensity mβ p a b = p (a, b) / marginalFstDensity mβ p a :=
  rfl

/-- Conditional density of the zero function vanishes. -/
@[simp, grind =]
theorem condDensity_zero {α β : Type*} [MeasurableSpace β]
    (mβ : Measure β) (a : α) (b : β) :
    condDensity mβ (0 : α × β → ℝ) a b = 0 := by
  simp [condDensity_def]

/-- **Density-level conditional differential entropy**
`-∫ z, p z * Real.log (condDensity mβ p z.1 z.2) ∂(mα.prod mβ)`. -/
noncomputable def condDensityDiffEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) (p : α × β → ℝ) : ℝ :=
  -∫ z, p z * Real.log (condDensity mβ p z.1 z.2) ∂(mα.prod mβ)

/-- Definitional unfolding of `condDensityDiffEntropy`. -/
theorem condDensityDiffEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) (p : α × β → ℝ) :
    condDensityDiffEntropy mα mβ p =
      -∫ z, p z * Real.log (condDensity mβ p z.1 z.2) ∂(mα.prod mβ) :=
  rfl

/-- Density-level conditional differential entropy of the zero function vanishes. -/
@[simp, grind =]
theorem condDensityDiffEntropy_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) :
    condDensityDiffEntropy mα mβ (0 : α × β → ℝ) = 0 := by
  simp [condDensityDiffEntropy_def]

private lemma integrable_of_integral_eq_one {γ : Type*} [MeasurableSpace γ] {m : Measure γ}
    {f : γ → ℝ} (hf : ∫ x, f x ∂m = 1) : Integrable f m := by
  by_contra h
  rw [integral_undef h] at hf
  norm_num at hf

private lemma integrable_mul_log_marginalFstDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα) :
    Integrable (fun z ↦ p z * Real.log (marginalFstDensity mβ p z.1)) (mα.prod mβ) := by
  set p₁ := marginalFstDensity mβ p
  have hp1_meas : AEStronglyMeasurable p₁ mα := hp_int.aestronglyMeasurable.integral_prod_right'
  have hlog1_meas : AEStronglyMeasurable (fun a ↦ Real.log (p₁ a)) mα :=
    (Real.measurable_log.comp_aemeasurable hp1_meas.aemeasurable).aestronglyMeasurable
  have hprod_meas : AEStronglyMeasurable (fun z : α × β ↦ p z * Real.log (p₁ z.1))
      (mα.prod mβ) := hp_int.aestronglyMeasurable.mul hlog1_meas.comp_fst
  refine (integrable_prod_iff hprod_meas).mpr ⟨?_, ?_⟩
  · filter_upwards [hp_int.prod_right_ae] with a ha
    exact ha.mul_const (Real.log (p₁ a))
  · have hnorm_eq : (fun a ↦ ∫ b, ‖p (a, b) * Real.log (p₁ a)‖ ∂mβ) =
        fun a ↦ ‖p₁ a * Real.log (p₁ a)‖ := by
      funext a
      have hp1_nn : 0 ≤ p₁ a := integral_nonneg fun b ↦ hp_nonneg (a, b)
      have hinner : (fun b ↦ ‖p (a, b) * Real.log (p₁ a)‖) =
          fun b ↦ p (a, b) * |Real.log (p₁ a)| := by
        funext b
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg (a, b))]
      rw [hinner, integral_mul_const]
      change p₁ a * |Real.log (p₁ a)| = ‖p₁ a * Real.log (p₁ a)‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp1_nn]
    rw [hnorm_eq]
    exact hp1_log.norm

private lemma integral_mul_log_marginalFstDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} (h_int : Integrable (fun z ↦ p z * Real.log (marginalFstDensity mβ p z.1))
      (mα.prod mβ)) :
    ∫ z, p z * Real.log (marginalFstDensity mβ p z.1) ∂(mα.prod mβ) =
      ∫ a, marginalFstDensity mβ p a * Real.log (marginalFstDensity mβ p a) ∂mα := by
  rw [integral_prod _ h_int]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [integral_mul_const, marginalFstDensity_def]

private lemma ae_ne_zero_imp_marginalFstDensity_ne_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod mβ)) :
    ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → marginalFstDensity mβ p z.1 ≠ 0 := by
  let p₁ := marginalFstDensity mβ p
  let p_mk := hp_int.aestronglyMeasurable.mk p
  let m_mk := hp_int.aestronglyMeasurable.integral_prod_right'.mk p₁
  have hp_mk_eq : p =ᵐ[mα.prod mβ] p_mk := hp_int.aestronglyMeasurable.ae_eq_mk
  have hm_mk_eq : p₁ =ᵐ[mα] m_mk :=
    hp_int.aestronglyMeasurable.integral_prod_right'.ae_eq_mk
  have hp_meas : Measurable p_mk := hp_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm_meas : Measurable m_mk :=
    hp_int.aestronglyMeasurable.integral_prod_right'.stronglyMeasurable_mk.measurable
  let S : Set (α × β) := {z | p_mk z ≠ 0 ∧ m_mk z.1 = 0}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_singleton (0 : ℝ)).compl.preimage hp_meas).inter
      ((measurableSet_singleton (0 : ℝ)).preimage (hm_meas.comp measurable_fst))
  have hS_null : (mα.prod mβ) S = 0 := by
    rw [Measure.prod_apply hS_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)]
    filter_upwards [hp_int.prod_right_ae, Measure.ae_ae_of_ae_prod hp_mk_eq, hm_mk_eq] with
      a ha_int ha_p ha_m
    by_cases hm0 : m_mk a = 0
    · have hint0 : ∫ b, p (a, b) ∂mβ = 0 := ha_m.trans hm0
      have hp0 : ∀ᵐ b ∂mβ, p (a, b) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b ↦ hp_nonneg (a, b)) ha_int).mp hint0
      have hmk0 : ∀ᵐ b ∂mβ, (a, b) ∉ S := by
        filter_upwards [hp0, ha_p] with b hb1 hb2
        have hpmk0 : p_mk (a, b) = 0 := by rw [← hb2, hb1]
        simp [S, hpmk0]
      simpa [Set.preimage] using ae_iff.mp hmk0
    · have hempty : Prod.mk a ⁻¹' S = ∅ := by
        ext b
        simp [S, hm0]
      simp [hempty]
  have hnotS : ∀ᵐ z ∂(mα.prod mβ), z ∉ S := ae_iff.mpr (by simpa using hS_null)
  have hfst_ae : (fun z : α × β ↦ p₁ z.1) =ᵐ[mα.prod mβ] fun z ↦ m_mk z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hm_mk_eq
  filter_upwards [hnotS, hp_mk_eq, hfst_ae] with z hz hzp hzm hpz hp1z
  have h1 : p_mk z ≠ 0 := by rw [← hzp]; exact hpz
  have h2 : m_mk z.1 = 0 := by rw [← hzm]; exact hp1z
  exact hz ⟨h1, h2⟩

private lemma ae_ne_zero_imp_marginalSndDensity_ne_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod mβ)) :
    ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → marginalSndDensity mα p z.2 ≠ 0 := by
  have h := ae_ne_zero_imp_marginalFstDensity_ne_zero (mα := mβ) (mβ := mα)
    (fun q : β × α ↦ hp_nonneg q.swap) hp_int.swap
  exact (Measure.measurePreserving_swap (μ := mα) (ν := mβ)).quasiMeasurePreserving.ae h

/-- **Differential entropy chain rule for joint densities**:
`densityDiffEntropy (mα.prod mβ) p` equals
`densityDiffEntropy mα (marginalFstDensity mβ p) + condDensityDiffEntropy mα mβ p`. -/
theorem densityDiffEntropy_prod_eq_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ] {p : α × β → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod mβ))
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hsupp : ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → marginalFstDensity mβ p z.1 ≠ 0) :
    densityDiffEntropy (mα.prod mβ) p =
      densityDiffEntropy mα (marginalFstDensity mβ p) + condDensityDiffEntropy mα mβ p := by
  have hp_fst_int := integrable_mul_log_marginalFstDensity hp_nonneg hp_int hp1_log
  have hae : (fun z ↦ p z * Real.log (p z)) =ᵐ[mα.prod mβ]
      fun z ↦ p z * Real.log (marginalFstDensity mβ p z.1) +
        p z * Real.log (condDensity mβ p z.1 z.2) := by
    filter_upwards [hsupp] with z hz
    by_cases hpz : p z = 0
    · simp [hpz]
    · have hp1z := hz hpz
      rw [condDensity_def, Real.log_div hpz hp1z]
      ring
  have hp_cond_int : Integrable (fun z ↦ p z * Real.log (condDensity mβ p z.1 z.2))
      (mα.prod mβ) := by
    refine (hp_log.sub hp_fst_int).congr (hae.mono fun z hz ↦ ?_)
    dsimp only [Pi.sub_apply] at hz ⊢
    linarith
  rw [densityDiffEntropy_def, densityDiffEntropy_def, condDensityDiffEntropy_def,
    integral_congr_ae hae, integral_add hp_fst_int hp_cond_int,
    integral_mul_log_marginalFstDensity hp_fst_int]
  ring

/-- **Density-level mutual information representation**:
`densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p` equals
`∫ z, p z * Real.log (p z / (marginalFstDensity mβ p z.1 * marginalSndDensity mα p z.2))`
integrated against `mα.prod mβ`. -/
theorem mutualInfo_density_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ] {p : α × β → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_one : ∫ z, p z ∂(mα.prod mβ) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hp2_log : Integrable (fun b ↦ marginalSndDensity mα p b *
      Real.log (marginalSndDensity mα p b)) mβ) :
    densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p =
      ∫ z, p z * Real.log (p z / (marginalFstDensity mβ p z.1 *
        marginalSndDensity mα p z.2)) ∂(mα.prod mβ) := by
  have hp_int := integrable_of_integral_eq_one hp_one
  have hsupp1 := ae_ne_zero_imp_marginalFstDensity_ne_zero hp_nonneg hp_int
  have hsupp2 := ae_ne_zero_imp_marginalSndDensity_ne_zero hp_nonneg hp_int
  have hchain := densityDiffEntropy_prod_eq_add hp_nonneg hp_int hp_log hp1_log hsupp1
  have hp_fst_int := integrable_mul_log_marginalFstDensity hp_nonneg hp_int hp1_log
  have hp_snd_int : Integrable (fun z ↦ p z * Real.log (marginalSndDensity mα p z.2))
      (mα.prod mβ) :=
    (integrable_mul_log_marginalFstDensity (mα := mβ) (mβ := mα)
      (fun q : β × α ↦ hp_nonneg q.swap) hp_int.swap hp2_log).swap
  have hint_snd : ∫ z, p z * Real.log (marginalSndDensity mα p z.2) ∂(mα.prod mβ) =
      ∫ b, marginalSndDensity mα p b * Real.log (marginalSndDensity mα p b) ∂mβ := by
    rw [← integral_prod_swap]
    exact integral_mul_log_marginalFstDensity (integrable_mul_log_marginalFstDensity (mα := mβ)
      (mβ := mα) (fun q : β × α ↦ hp_nonneg q.swap) hp_int.swap hp2_log)
  have hae : (fun z ↦ p z * Real.log (p z / (marginalFstDensity mβ p z.1 *
      marginalSndDensity mα p z.2))) =ᵐ[mα.prod mβ]
      fun z ↦ (p z * Real.log (p z) - p z * Real.log (marginalFstDensity mβ p z.1)) -
        p z * Real.log (marginalSndDensity mα p z.2) := by
    filter_upwards [hsupp1, hsupp2] with z h1 h2
    by_cases hpz : p z = 0
    · simp [hpz]
    · rw [Real.log_div hpz (mul_ne_zero (h1 hpz) (h2 hpz)), Real.log_mul (h1 hpz) (h2 hpz)]
      ring
  have hsub1 : Integrable
      (fun z ↦ p z * Real.log (p z) - p z * Real.log (marginalFstDensity mβ p z.1))
      (mα.prod mβ) := hp_log.sub hp_fst_int
  rw [integral_congr_ae hae, integral_sub hsub1 hp_snd_int,
    integral_sub hp_log hp_fst_int, integral_mul_log_marginalFstDensity hp_fst_int, hint_snd]
  rw [densityDiffEntropy_def, densityDiffEntropy_def] at hchain
  rw [densityDiffEntropy_def]
  linarith

/-- **Symmetry of density-level mutual information**:
`h(Y) - h(Y | X) = h(X) - h(X | Y)`. -/
theorem mutualInfo_density_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ] {p : α × β → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_one : ∫ z, p z ∂(mα.prod mβ) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hp2_log : Integrable (fun b ↦ marginalSndDensity mα p b *
      Real.log (marginalSndDensity mα p b)) mβ) :
    densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p =
      densityDiffEntropy mα (marginalFstDensity mβ p) -
        condDensityDiffEntropy mβ mα (p ∘ Prod.swap) := by
  have hp_swap_one : ∫ q, (p ∘ Prod.swap) q ∂(mβ.prod mα) = 1 := by
    rw [← integral_prod_swap]
    exact hp_one
  have h_swap_fst : marginalFstDensity mα (p ∘ Prod.swap) = marginalSndDensity mα p := rfl
  have h_swap_snd : marginalSndDensity mβ (p ∘ Prod.swap) = marginalFstDensity mβ p := rfl
  have hp2_log' : Integrable (fun b ↦ marginalFstDensity mα (p ∘ Prod.swap) b *
      Real.log (marginalFstDensity mα (p ∘ Prod.swap) b)) mβ := hp2_log
  have hp1_log' : Integrable (fun a ↦ marginalSndDensity mβ (p ∘ Prod.swap) a *
      Real.log (marginalSndDensity mβ (p ∘ Prod.swap) a)) mα := hp1_log
  rw [mutualInfo_density_eq_integral hp_nonneg hp_one hp_log hp1_log hp2_log, ← h_swap_snd,
    mutualInfo_density_eq_integral (p := p ∘ Prod.swap) (fun q ↦ hp_nonneg q.swap) hp_swap_one
      hp_log.swap hp2_log' hp1_log', ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [h_swap_fst, h_swap_snd, Prod.fst_swap, Prod.snd_swap, mul_comm (marginalFstDensity mβ p z.2)]

/-- **Disintegration-to-density bridge for conditional relative differential entropy**:
for a nonnegative joint density `p ∈ L¹(mα ⊗ mβ)` with finite joint and first-marginal
differential entropy integrals, the kernel-disintegration conditional entropy of
`weightedMeasure (mα.prod mβ) p` coincides with `condDensityDiffEntropy mα mβ p`. -/
theorem condRelDiffEntropy_withDensity_eq_condDensityDiffEntropy
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ] {p : α × β → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod mβ))
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα) :
    @condRelDiffEntropy α β _ _ _ _ mβ (weightedMeasure (mα.prod mβ) p)
        (isFiniteMeasure_weightedMeasure hp_int) =
      condDensityDiffEntropy mα mβ p := by
  let ρ : Measure (α × β) := weightedMeasure (mα.prod mβ) p
  let : IsFiniteMeasure ρ := isFiniteMeasure_weightedMeasure hp_int
  set p₁ : α → ℝ := marginalFstDensity mβ p
  set p_mk : α × β → ℝ := hp_int.aestronglyMeasurable.mk p
  have hp_mk_meas : Measurable p_mk :=
    hp_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp_mk_eq : p =ᵐ[mα.prod mβ] p_mk := hp_int.aestronglyMeasurable.ae_eq_mk
  let q_mk : α × β → ℝ := fun z ↦ max (p_mk z) 0
  have hq_mk_meas : Measurable q_mk := hp_mk_meas.max measurable_const
  have hq_mk_nn : ∀ z, 0 ≤ q_mk z := fun z ↦ le_max_right _ _
  have hp_qmk_eq : p =ᵐ[mα.prod mβ] q_mk :=
    hp_mk_eq.mono fun z hz ↦ by dsimp only [q_mk]; rw [← hz, max_eq_left (hp_nonneg z)]
  have hρ_qmk : ρ = (mα.prod mβ).withDensity (fun z ↦ ENNReal.ofReal (q_mk z)) := by
    rw [← weightedMeasure_def]
    exact weightedMeasure_congr_ae hp_qmk_eq
  let g : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, ENNReal.ofReal (q_mk (a, b)) ∂mβ
  have hg_meas : Measurable g := hq_mk_meas.ennreal_ofReal.lintegral_prod_right'
  have hg_ae : g =ᵐ[mα] fun a ↦ ENNReal.ofReal (p₁ a) := by
    filter_upwards [hp_int.prod_right_ae, Measure.ae_ae_of_ae_prod hp_qmk_eq] with a ha_int ha_pq
    dsimp only [g, p₁]
    rw [lintegral_congr_ae (ha_pq.mono fun b hb ↦ by rw [← hb]), marginalFstDensity_def,
      ← ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all _ fun b ↦ hp_nonneg (a, b))]
  have hρ_fst_g : ρ.fst = mα.withDensity g := by
    ext s hs
    rw [Measure.fst_apply hs, withDensity_apply _ hs, hρ_qmk,
      withDensity_apply _ (measurable_fst hs)]
    have hpre : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) :=
      Set.ext fun ⟨_, _⟩ ↦ by simp
    rw [hpre, setLIntegral_prod _ hq_mk_meas.ennreal_ofReal.aemeasurable.restrict]
    exact setLIntegral_congr_fun hs fun a _ ↦ setLIntegral_univ _
  have hp1_meas : AEMeasurable p₁ mα :=
    hp_int.aestronglyMeasurable.integral_prod_right'.aemeasurable
  have hp1_nn : 0 ≤ᵐ[mα] p₁ := ae_of_all _ fun a ↦ integral_nonneg fun b ↦ hp_nonneg (a, b)
  have hρ_fst : ρ.fst = weightedMeasure mα p₁ := by
    rw [hρ_fst_g, weightedMeasure_def]
    exact withDensity_congr_ae hg_ae
  let S : Set α := {a | 0 < g a ∧ g a < ⊤}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.preimage hg_meas).inter (measurableSet_Iio.preimage hg_meas)
  let f : α → β → ℝ≥0∞ := fun a b ↦ if a ∈ S then ENNReal.ofReal (q_mk (a, b)) / g a else 0
  have hf_meas : Measurable (Function.uncurry f) :=
    Measurable.ite (measurable_fst hS_meas)
      ((hq_mk_meas.ennreal_ofReal).div (hg_meas.comp measurable_fst)) measurable_const
  let κ : Kernel α β := ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const α mβ) f
  have hκ_fin : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
    rw [ProbabilityTheory.Kernel.withDensity_apply' _ hf_meas a Set.univ,
      ProbabilityTheory.Kernel.const_apply, setLIntegral_univ]
    by_cases ha : a ∈ S
    · have ha_ne0 : g a ≠ 0 := ha.1.ne'
      have ha_netop : g a ≠ ⊤ := ha.2.ne
      simp only [f, ha, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const (g a)⁻¹ (f := fun b ↦ ENNReal.ofReal (q_mk (a, b)))
          (hq_mk_meas.ennreal_ofReal.comp measurable_prodMk_left),
        ← div_eq_mul_inv, ENNReal.div_self ha_ne0 ha_netop]
    · simp [f, ha]
  have hdis : ρ = ρ.fst ⊗ₘ κ := by
    ext s hs
    rw [Measure.compProd_apply hs, hρ_fst_g,
      lintegral_withDensity_eq_lintegral_mul mα hg_meas
        (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs),
      hρ_qmk, withDensity_apply _ hs, ← lintegral_indicator hs]
    have hprod_eq : (fun z : α × β ↦ s.indicator (fun z ↦ ENNReal.ofReal (q_mk z)) z) =
        fun z : α × β ↦ (Prod.mk z.1 ⁻¹' s).indicator (fun b ↦ ENNReal.ofReal (q_mk (z.1, b)))
          z.2 := by
      ext ⟨a, b⟩
      by_cases hab : (a, b) ∈ s <;> simp [hab]
    rw [hprod_eq, lintegral_prod _ (((hq_mk_meas.ennreal_ofReal).indicator hs).aemeasurable.congr
      (ae_of_all _ fun z ↦ by
        rcases z with ⟨a, b⟩
        by_cases hab : (a, b) ∈ s <;> simp [hab]))]
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with a ha_g
    have hκ_apply : κ a (Prod.mk a ⁻¹' s) = ∫⁻ b in Prod.mk a ⁻¹' s, f a b ∂mβ := by
      rw [ProbabilityTheory.Kernel.withDensity_apply' _ hf_meas a,
        ProbabilityTheory.Kernel.const_apply]
    dsimp only [Pi.mul_apply]
    rw [hκ_apply, ← lintegral_indicator (measurable_prodMk_left hs)]
    by_cases haS : a ∈ S
    · have ha_ne0 : g a ≠ 0 := haS.1.ne'
      have ha_netop : g a ≠ ⊤ := haS.2.ne
      rw [← lintegral_const_mul _ ((hf_meas.of_uncurry_left).indicator (measurable_prodMk_left hs))]
      refine lintegral_congr_ae (ae_of_all _ fun b ↦ ?_)
      by_cases hb : b ∈ Prod.mk a ⁻¹' s
      · simp [f, haS, hb, ENNReal.mul_div_cancel ha_ne0 ha_netop]
      · simp [hb]
    · have hg_lt : g a < ⊤ := by rw [ha_g]; exact ENNReal.ofReal_lt_top
      have hg0 : g a = 0 := by
        by_contra hne
        exact haS ⟨pos_iff_ne_zero.mpr hne, hg_lt⟩
      have hrhs0 : ∫⁻ b, (Prod.mk a ⁻¹' s).indicator (fun b ↦ ENNReal.ofReal (q_mk (a, b))) b
          ∂mβ = 0 := by
        refine le_antisymm ?_ zero_le
        calc ∫⁻ b, (Prod.mk a ⁻¹' s).indicator (fun b ↦ ENNReal.ofReal (q_mk (a, b))) b ∂mβ
            ≤ ∫⁻ b, ENNReal.ofReal (q_mk (a, b)) ∂mβ :=
              lintegral_mono fun b ↦ Set.indicator_le_self _ _ b
          _ = 0 := hg0
      simp [hg0, hrhs0]
  have hkern : ∀ᵐ a ∂ρ.fst, κ a = ρ.condKernel a :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hdis
  have hp_supp := ae_ne_zero_imp_marginalFstDensity_ne_zero hp_nonneg hp_int
  have hp_fst_int := integrable_mul_log_marginalFstDensity hp_nonneg hp_int hp1_log
  have hp_cond_int : Integrable (fun z ↦ p z * Real.log (condDensity mβ p z.1 z.2))
      (mα.prod mβ) := by
    have hae : (fun z ↦ p z * Real.log (condDensity mβ p z.1 z.2)) =ᵐ[mα.prod mβ]
        fun z ↦ p z * Real.log (p z) - p z * Real.log (p₁ z.1) := by
      filter_upwards [hp_supp] with z hz
      by_cases hpz : p z = 0
      · simp [hpz]
      · rw [condDensity_def, Real.log_div hpz (hz hpz)]
        ring
    exact (hp_log.sub hp_fst_int).congr hae.symm
  have h_ae_eq : (fun a ↦ p₁ a * (relDiffEntropy mβ (κ a)).toReal) =ᵐ[mα]
      fun a ↦ -∫ b, p (a, b) * Real.log (condDensity mβ p a b) ∂mβ := by
    filter_upwards [hp_int.prod_right_ae, hp_cond_int.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp_qmk_eq, hg_ae] with a ha_p ha_cond ha_pq ha_g
    rcases (integral_nonneg fun b ↦ hp_nonneg (a, b) : 0 ≤ p₁ a).eq_or_lt with hp1_0 | hp1_pos
    · have hp_zero : ∀ᵐ b ∂mβ, p (a, b) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b ↦ hp_nonneg (a, b)) ha_p).mp
          hp1_0.symm
      have h0 : (fun b ↦ p (a, b) * Real.log (condDensity mβ p a b)) =ᵐ[mβ] fun _ ↦ 0 :=
        hp_zero.mono fun b hb ↦ by simp [hb]
      have hint_zero : ∫ b, p (a, b) * Real.log (condDensity mβ p a b) ∂mβ = 0 := by
        rw [integral_congr_ae h0, integral_zero]
      have hp1_eq0 : p₁ a = 0 := by
        dsimp only [p₁]
        rw [marginalFstDensity_def, ← hp1_0]
      rw [hp1_eq0, zero_mul, hint_zero, neg_zero]
    · have haS : a ∈ S := by
        change 0 < g a ∧ g a < ⊤
        rw [ha_g]
        exact ⟨ENNReal.ofReal_pos.mpr hp1_pos, ENNReal.ofReal_lt_top⟩
      have hκ_eq : κ a = weightedMeasure mβ (condDensity mβ p a) := by
        rw [ProbabilityTheory.Kernel.withDensity_apply _ hf_meas a,
          ProbabilityTheory.Kernel.const_apply, weightedMeasure_def]
        refine withDensity_congr_ae ?_
        filter_upwards [ha_pq] with b hb
        simp only [f, haS, ↓reduceIte, ha_g, ← hb, condDensity_def]
        dsimp only [p₁]
        rw [marginalFstDensity_def, ENNReal.ofReal_div_of_pos hp1_pos]
      have hc_meas : AEMeasurable (condDensity mβ p a) mβ :=
        ha_p.aestronglyMeasurable.aemeasurable.div_const (p₁ a)
      have hc_nn : 0 ≤ᵐ[mβ] condDensity mβ p a :=
        ae_of_all _ fun b ↦ div_nonneg (hp_nonneg (a, b)) hp1_pos.le
      have hc_log_int : Integrable
          (fun b ↦ condDensity mβ p a b * Real.log (condDensity mβ p a b)) mβ := by
        have heq : (fun b ↦ condDensity mβ p a b * Real.log (condDensity mβ p a b)) =
            fun b ↦ (p₁ a)⁻¹ * (p (a, b) * Real.log (condDensity mβ p a b)) := by
          funext b
          rw [condDensity_def]
          ring
        rw [heq]
        exact ha_cond.const_mul (p₁ a)⁻¹
      have hrel := relDiffEntropy_withDensity_eq_densityDiffEntropy hc_meas hc_nn hc_log_int
      rw [hκ_eq, hrel, EReal.toReal_coe, densityDiffEntropy_def, mul_neg,
        ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
      have hp1_pos' : 0 < marginalFstDensity mβ p a := hp1_pos
      dsimp only [p₁]
      rw [condDensity_def, ← mul_assoc, mul_div_cancel₀ _ hp1_pos'.ne']
  calc
    condRelDiffEntropy mβ ρ = ∫ a, (relDiffEntropy mβ (ρ.condKernel a)).toReal ∂ρ.fst := rfl
    _ = ∫ a, (relDiffEntropy mβ (κ a)).toReal ∂ρ.fst :=
        integral_congr_ae (hkern.mono fun a ha ↦ by dsimp only; rw [← ha])
    _ = ∫ a, p₁ a * (relDiffEntropy mβ (κ a)).toReal ∂mα := by
        rw [hρ_fst, integral_weightedMeasure hp1_meas hp1_nn]
        simp only [smul_eq_mul]
    _ = ∫ a, (-∫ b, p (a, b) * Real.log (condDensity mβ p a b) ∂mβ) ∂mα :=
        integral_congr_ae h_ae_eq
    _ = -∫ a, ∫ b, p (a, b) * Real.log (condDensity mβ p a b) ∂mβ ∂mα := integral_neg _
    _ = -∫ z, p z * Real.log (condDensity mβ p z.1 z.2) ∂(mα.prod mβ) := by
        rw [integral_prod _ hp_cond_int]
    _ = condDensityDiffEntropy mα mβ p := rfl

/-- **Disintegration-to-density bridge for conditional Lebesgue differential entropy** on
`α × ℝ`. -/
theorem condDiffEntropy_withDensity_eq_condDensityDiffEntropy
    {α : Type*} [MeasurableSpace α] {mα : Measure α} [SigmaFinite mα] {p : α × ℝ → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_int : Integrable p (mα.prod volume))
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod volume))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity volume p a *
      Real.log (marginalFstDensity volume p a)) mα) :
    @condDiffEntropy α _ (weightedMeasure (mα.prod volume) p)
        (isFiniteMeasure_weightedMeasure hp_int) =
      condDensityDiffEntropy mα volume p :=
  condRelDiffEntropy_withDensity_eq_condDensityDiffEntropy hp_nonneg hp_int hp_log hp1_log

end ConditionalDifferentialEntropy

section VariationalELBO

/-- **Evidence Lower Bound (ELBO)** `∫ z, q z * Real.log (pJoint z / q z) dm` for an
unnormalized joint density `pJoint` and variational density `q` against reference measure `m`. -/
noncomputable def variationalELBO {α : Type*} [MeasurableSpace α] (m : Measure α)
    (pJoint q : α → ℝ) : ℝ :=
  ∫ z, q z * Real.log (pJoint z / q z) ∂m

/-- Definitional unfolding of `variationalELBO`. -/
theorem variationalELBO_def {α : Type*} [MeasurableSpace α] (m : Measure α)
    (pJoint q : α → ℝ) :
    variationalELBO m pJoint q = ∫ z, q z * Real.log (pJoint z / q z) ∂m :=
  rfl

/-- Exact bridge relating `variationalELBO` to negative `InformationTheory.densityRelEntropy`:
`variationalELBO m pJoint q = -densityRelEntropy m q pJoint`. -/
theorem variationalELBO_eq_neg_densityRelEntropy {α : Type*} [MeasurableSpace α] (m : Measure α)
    (pJoint q : α → ℝ) :
    variationalELBO m pJoint q = -densityRelEntropy m q pJoint := by
  rw [variationalELBO_def, densityRelEntropy_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← mul_neg, ← Real.log_inv, inv_div]

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (m : Measure α) {f : α → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_one : ∫ z, f z ∂m = 1) :
    IsProbabilityMeasure (m.withDensity fun z ↦ ENNReal.ofReal (f z)) where
  measure_univ := by
    have hf_int := integrable_of_integral_eq_one hf_one
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
      ENNReal.ofReal_one]

private lemma elbo_klDiv_aux {α : Type*} [MeasurableSpace α] (m : Measure α) [SigmaFinite m]
    (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z) (hp_int : Integrable pJoint m)
    (hZ_pos : 0 < ∫ z, pJoint z ∂m) (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    let Z := ∫ z, pJoint z ∂m
    let μ := m.withDensity fun z ↦ ENNReal.ofReal (q z)
    let ν := m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / Z)
    klDiv μ ν ≠ ⊤ ∧ Real.log Z = (klDiv μ ν).toReal + variationalELBO m pJoint q := by
  set Z := ∫ z, pJoint z ∂m
  set μ := m.withDensity fun z ↦ ENNReal.ofReal (q z)
  set ν := m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / Z)
  have hq_int := integrable_of_integral_eq_one hq_one
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal m hq_nonneg hq_one
  have hν_one : ∫ z, pJoint z / Z ∂m = 1 := by
    rw [integral_div, div_self hZ_pos.ne']
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal m (fun z ↦ div_nonneg (hp_nonneg z) hZ_pos.le) hν_one
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    rw [withDensity_apply _ hs] at hνs ⊢
    have hp_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (pJoint z / Z)) (m.restrict s) :=
      (hp_int.div_const Z).aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
    have hzero_p : ∀ᵐ z ∂(m.restrict s), ENNReal.ofReal (pJoint z / Z) = 0 :=
      (lintegral_eq_zero_iff' hp_meas).mp hνs
    have hzero_q : ∀ᵐ z ∂(m.restrict s), ENNReal.ofReal (q z) = 0 := by
      filter_upwards [hzero_p, ae_restrict_of_ae hq_ac] with z hzp hzac
      rw [ENNReal.ofReal_eq_zero] at hzp ⊢
      have hp0 : pJoint z = 0 :=
        le_antisymm (by simpa using (div_le_iff₀ hZ_pos).mp hzp) (hp_nonneg z)
      by_contra hq_pos
      exact hzac (by linarith) hp0
    exact (lintegral_eq_zero_iff'
      hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict).mpr hzero_q
  have hμm : μ ≪ m := withDensity_absolutelyContinuous _ _
  have hrn_μ : μ.rnDeriv m =ᵐ[m] fun z ↦ ENNReal.ofReal (q z) :=
    Measure.rnDeriv_withDensity₀ m hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hrn_ν : ν.rnDeriv m =ᵐ[m] fun z ↦ ENNReal.ofReal (pJoint z / Z) :=
    Measure.rnDeriv_withDensity₀ m
      (hp_int.div_const Z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let h : α → ℝ := fun z ↦ Real.log Z + Real.log (q z) - Real.log (pJoint z)
  have h_llr_eq : llr μ ν =ᵐ[μ] h := by
    filter_upwards [hμm.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := m) hμν), hμm.ae_le hrn_μ,
      hμm.ae_le hrn_ν, Measure.rnDeriv_pos hμm, Measure.rnDeriv_pos hμν,
      hμν.ae_le (Measure.rnDeriv_lt_top μ ν), hμm.ae_le hq_ac] with
      z hmul hμz hνz hpos_m hpos_ν hlt_ν hzac
    have hqz : 0 < q z := by
      have hne : ENNReal.ofReal (q z) ≠ 0 := hμz ▸ hpos_m.ne'
      exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
    have hpz : 0 < pJoint z := lt_of_le_of_ne (hp_nonneg z) (hzac hqz.ne').symm
    have hpZ_pos : 0 < pJoint z / Z := div_pos hpz hZ_pos
    have hprod_toReal : (μ.rnDeriv ν z).toReal * (pJoint z / Z) = q z := by
      have h1 := congrArg ENNReal.toReal hmul
      simp only [Pi.mul_apply, ENNReal.toReal_mul, hμz, hνz, ENNReal.toReal_ofReal hqz.le,
        ENNReal.toReal_ofReal hpZ_pos.le] at h1
      exact h1
    have hrn_eq : (μ.rnDeriv ν z).toReal = q z / (pJoint z / Z) :=
      eq_div_of_mul_eq hpZ_pos.ne' hprod_toReal
    rw [llr_def]
    dsimp only
    rw [hrn_eq, Real.log_div hqz.ne' hpZ_pos.ne', Real.log_div hpz.ne' hZ_pos.ne']
    dsimp only [h]
    ring
  have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (q z)) m :=
    hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_top : ∀ᵐ z ∂m, ENNReal.ofReal (q z) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hqh_int : Integrable (fun z ↦ q z * h z) m := by
    have heq : (fun z ↦ q z * h z) =
        fun z ↦ q z * Real.log Z + q z * Real.log (q z) - q z * Real.log (pJoint z) := by
      funext z
      dsimp only [h]
      ring
    rw [heq]
    exact ((hq_int.mul_const (Real.log Z)).add hq_log_q).sub hq_log_p
  have hh_int : Integrable h μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hf_meas hf_top]
    refine hqh_int.congr (ae_of_all _ fun z ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nonneg z)]
  have h_llr_int : Integrable (llr μ ν) μ := hh_int.congr h_llr_eq.symm
  refine ⟨klDiv_ne_top hμν h_llr_int, ?_⟩
  rw [toReal_klDiv hμν h_llr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae h_llr_eq, integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top h]
  have hsmul_eq : (fun z ↦ (ENNReal.ofReal (q z)).toReal • h z) =
      fun z ↦ q z * Real.log Z + (q z * Real.log (q z) - q z * Real.log (pJoint z)) := by
    funext z
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hq_nonneg z), h]
    ring
  have hmul_Z : Integrable (fun z ↦ q z * Real.log Z) m := hq_int.mul_const _
  have hsub_qp : Integrable (fun z ↦ q z * Real.log (q z) - q z * Real.log (pJoint z)) m :=
    hq_log_q.sub hq_log_p
  rw [hsmul_eq, integral_add hmul_Z hsub_qp, integral_mul_const, hq_one, one_mul]
  have helbo_eq : variationalELBO m pJoint q =
      -∫ z, (q z * Real.log (q z) - q z * Real.log (pJoint z)) ∂m := by
    rw [variationalELBO_def, ← integral_neg]
    refine integral_congr_ae (hq_ac.mono fun z hz ↦ ?_)
    dsimp only
    by_cases hqz : q z = 0
    · simp [hqz]
    · have hpz := hz hqz
      rw [Real.log_div hpz hqz]
      ring
  linarith

/-- Finiteness of the Kullback–Leibler divergence between the variational density `q` and the
normalized posterior `pJoint / Z`. -/
theorem klDiv_variational_ne_top {α : Type*} [MeasurableSpace α] (m : Measure α) [SigmaFinite m]
    (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z) (hp_int : Integrable pJoint m)
    (hZ_pos : 0 < ∫ z, pJoint z ∂m) (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    klDiv (m.withDensity fun z ↦ ENNReal.ofReal (q z))
      (m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / ∫ x, pJoint x ∂m)) ≠ ⊤ :=
  (elbo_klDiv_aux m pJoint q hp_nonneg hp_int hZ_pos hq_nonneg hq_one hq_ac hq_log_q hq_log_p).1

/-- **ELBO–KL decomposition identity**:
`Real.log (∫ z, pJoint z ∂m) = (klDiv μ ν).toReal + variationalELBO m pJoint q`. -/
theorem log_marginal_eq_klDiv_add_variationalELBO {α : Type*} [MeasurableSpace α]
    (m : Measure α) [SigmaFinite m] (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z)
    (hp_int : Integrable pJoint m) (hZ_pos : 0 < ∫ z, pJoint z ∂m)
    (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    Real.log (∫ z, pJoint z ∂m) =
      (klDiv (m.withDensity fun z ↦ ENNReal.ofReal (q z))
        (m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / ∫ x, pJoint x ∂m))).toReal +
      variationalELBO m pJoint q :=
  (elbo_klDiv_aux m pJoint q hp_nonneg hp_int hZ_pos hq_nonneg hq_one hq_ac hq_log_q hq_log_p).2

/-- **Evidence Lower Bound (ELBO) inequality**:
`variationalELBO m pJoint q ≤ Real.log (∫ z, pJoint z ∂m)`. -/
theorem variationalELBO_le_log_marginal {α : Type*} [MeasurableSpace α]
    (m : Measure α) [SigmaFinite m] (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z)
    (hp_int : Integrable pJoint m) (hZ_pos : 0 < ∫ z, pJoint z ∂m)
    (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    variationalELBO m pJoint q ≤ Real.log (∫ z, pJoint z ∂m) := by
  have hde := log_marginal_eq_klDiv_add_variationalELBO m pJoint q hp_nonneg hp_int hZ_pos
    hq_nonneg hq_one hq_ac hq_log_q hq_log_p
  linarith [ENNReal.toReal_nonneg (a := klDiv (m.withDensity fun z ↦ ENNReal.ofReal (q z))
    (m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / ∫ x, pJoint x ∂m)))]

/-- **Exact attainment characterization in the ELBO inequality**:
`variationalELBO m pJoint q = Real.log (∫ z, pJoint z ∂m)` if and only if `q` equals the
exact normalized posterior `fun z ↦ pJoint z / ∫ x, pJoint x ∂m` `m`-almost everywhere. -/
theorem variationalELBO_eq_log_marginal_iff {α : Type*} [MeasurableSpace α]
    (m : Measure α) [SigmaFinite m] (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z)
    (hp_int : Integrable pJoint m) (hZ_pos : 0 < ∫ z, pJoint z ∂m)
    (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    variationalELBO m pJoint q = Real.log (∫ z, pJoint z ∂m) ↔
      q =ᵐ[m] fun z ↦ pJoint z / ∫ x, pJoint x ∂m := by
  set Z := ∫ x, pJoint x ∂m
  set μ := m.withDensity fun z ↦ ENNReal.ofReal (q z)
  set ν := m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / Z)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal m hq_nonneg hq_one
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal m
    (fun z ↦ div_nonneg (hp_nonneg z) hZ_pos.le) (by rw [integral_div, div_self hZ_pos.ne'])
  have hne : klDiv μ ν ≠ ⊤ := klDiv_variational_ne_top m pJoint q hp_nonneg hp_int hZ_pos
    hq_nonneg hq_one hq_ac hq_log_q hq_log_p
  have hde := log_marginal_eq_klDiv_add_variationalELBO m pJoint q hp_nonneg hp_int hZ_pos
    hq_nonneg hq_one hq_ac hq_log_q hq_log_p
  have hkl_eq : (klDiv μ ν).toReal = 0 ↔ klDiv μ ν = 0 := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hne]
  have hkl_zero : variationalELBO m pJoint q = Real.log Z ↔ μ = ν := by
    rw [← klDiv_eq_zero_iff (μ := μ) (ν := ν), ← hkl_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hkl_zero]
  have hq_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (q z)) m :=
    (integrable_of_integral_eq_one hq_one).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hp_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (pJoint z / Z)) m :=
    (hp_int.div_const Z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [withDensity_eq_iff_of_sigmaFinite hq_meas hp_meas]
  refine Filter.eventually_congr (ae_of_all _ fun z ↦ ?_)
  exact ENNReal.ofReal_eq_ofReal_iff (hq_nonneg z) (div_nonneg (hp_nonneg z) hZ_pos.le)

end VariationalELBO

section BarberAgakov

/-- **Barber–Agakov variational lower bound** on mutual information:
`densityDiffEntropy mβ (marginalSndDensity mα p)` plus
`∫ z, p z * Real.log (qCond z.1 z.2) ∂(mα.prod mβ)`. -/
noncomputable def barberAgakovBound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) (p : α × β → ℝ) (qCond : α → β → ℝ) : ℝ :=
  densityDiffEntropy mβ (marginalSndDensity mα p) +
    ∫ z, p z * Real.log (qCond z.1 z.2) ∂(mα.prod mβ)

/-- Definitional unfolding of `barberAgakovBound`. -/
theorem barberAgakovBound_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) (p : α × β → ℝ) (qCond : α → β → ℝ) :
    barberAgakovBound mα mβ p qCond =
      densityDiffEntropy mβ (marginalSndDensity mα p) +
        ∫ z, p z * Real.log (qCond z.1 z.2) ∂(mα.prod mβ) :=
  rfl

/-- Barber–Agakov bound vanishes when the joint density is identically zero. -/
@[simp, grind =]
theorem barberAgakovBound_zero_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mα : Measure α) (mβ : Measure β) (qCond : α → β → ℝ) :
    barberAgakovBound mα mβ 0 qCond = 0 := by
  have hzero : marginalSndDensity mα (0 : α × β → ℝ) = 0 :=
    funext fun b ↦ marginalSndDensity_zero mα b
  rw [barberAgakovBound_def, hzero, densityDiffEntropy_zero]
  simp

private lemma barberAgakov_gap_integrable_and_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} {qCond : α → β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z)
    (hp_int : Integrable p (mα.prod mβ))
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hq_ac : ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → qCond z.1 z.2 ≠ 0)
    (hq_log : Integrable (fun z ↦ p z * Real.log (qCond z.1 z.2)) (mα.prod mβ)) :
    let gap := fun z : α × β ↦ p z * Real.log (condDensity mβ p z.1 z.2 / qCond z.1 z.2)
    Integrable gap (mα.prod mβ) ∧
      (∀ᵐ a ∂mα, (∫ b, gap (a, b) ∂mβ) = marginalFstDensity mβ p a *
        densityRelEntropy mβ (condDensity mβ p a) (qCond a)) ∧
      densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p =
        barberAgakovBound mα mβ p qCond +
          ∫ a, marginalFstDensity mβ p a *
            densityRelEntropy mβ (condDensity mβ p a) (qCond a) ∂mα := by
  set p₁ := marginalFstDensity mβ p
  set pCond := condDensity mβ p
  have hsupp := ae_ne_zero_imp_marginalFstDensity_ne_zero hp_nonneg hp_int
  have hp_fst_int := integrable_mul_log_marginalFstDensity hp_nonneg hp_int hp1_log
  have hp_cond_int : Integrable (fun z ↦ p z * Real.log (pCond z.1 z.2)) (mα.prod mβ) := by
    have hae : (fun z ↦ p z * Real.log (pCond z.1 z.2)) =ᵐ[mα.prod mβ]
        fun z ↦ p z * Real.log (p z) - p z * Real.log (p₁ z.1) := by
      filter_upwards [hsupp] with z hz
      by_cases hpz : p z = 0
      · simp [hpz]
      · dsimp only [pCond]
        rw [condDensity_def, Real.log_div hpz (hz hpz)]
        ring
    exact (hp_log.sub hp_fst_int).congr hae.symm
  let gap : α × β → ℝ := fun z ↦ p z * Real.log (pCond z.1 z.2 / qCond z.1 z.2)
  have hgap_ae : gap =ᵐ[mα.prod mβ]
      fun z ↦ p z * Real.log (pCond z.1 z.2) - p z * Real.log (qCond z.1 z.2) := by
    filter_upwards [hsupp, hq_ac] with z h1 h2
    dsimp only [gap]
    by_cases hpz : p z = 0
    · simp [hpz]
    · have hp1z := h1 hpz
      have hqz := h2 hpz
      have hpc : pCond z.1 z.2 ≠ 0 := div_ne_zero hpz hp1z
      rw [Real.log_div hpc hqz]
      ring
  have hgap_int : Integrable gap (mα.prod mβ) :=
    (hp_cond_int.sub hq_log).congr hgap_ae.symm
  have hfiber_ae : ∀ᵐ a ∂mα, (∫ b, gap (a, b) ∂mβ) =
      p₁ a * densityRelEntropy mβ (pCond a) (qCond a) := by
    filter_upwards [hp_int.prod_right_ae] with a ha_int
    dsimp only [gap]
    rw [densityRelEntropy_def]
    by_cases hp1a : p₁ a = 0
    · have hp0 : ∀ᵐ b ∂mβ, p (a, b) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b ↦ hp_nonneg (a, b)) ha_int).mp hp1a
      have hgap0 : (fun b ↦ p (a, b) * Real.log (pCond a b / qCond a b)) =ᵐ[mβ] fun _ ↦ 0 :=
        hp0.mono fun b hb ↦ by simp [hb]
      rw [integral_congr_ae hgap0, integral_zero, hp1a, zero_mul]
    · have heq : (fun b ↦ p (a, b) * Real.log (pCond a b / qCond a b)) =
          fun b ↦ p₁ a * (pCond a b * Real.log (pCond a b / qCond a b)) := by
        funext b
        have hp_eq : p (a, b) = p₁ a * pCond a b := (mul_div_cancel₀ _ hp1a).symm
        rw [hp_eq, mul_assoc]
      rw [heq, integral_const_mul]
  refine ⟨hgap_int, hfiber_ae, ?_⟩
  have hgap_val : ∫ z, gap z ∂(mα.prod mβ) =
      (∫ z, p z * Real.log (pCond z.1 z.2) ∂(mα.prod mβ)) -
        ∫ z, p z * Real.log (qCond z.1 z.2) ∂(mα.prod mβ) := by
    rw [integral_congr_ae hgap_ae, integral_sub hp_cond_int hq_log]
  have hfub : ∫ z, gap z ∂(mα.prod mβ) =
      ∫ a, p₁ a * densityRelEntropy mβ (pCond a) (qCond a) ∂mα := by
    rw [integral_prod gap hgap_int, integral_congr_ae hfiber_ae]
  rw [condDensityDiffEntropy_def, barberAgakovBound_def]
  linarith

/-- **Exact Barber–Agakov Kullback–Leibler gap identity**:
`densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p` equals
`barberAgakovBound mα mβ p qCond` plus the expected fiberwise Kullback–Leibler divergence
`densityRelEntropy mβ (condDensity mβ p a) (qCond a)`. -/
theorem barberAgakov_kl_gap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} {qCond : α → β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z)
    (hp_one : ∫ z, p z ∂(mα.prod mβ) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hq_ac : ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → qCond z.1 z.2 ≠ 0)
    (hq_log : Integrable (fun z ↦ p z * Real.log (qCond z.1 z.2)) (mα.prod mβ)) :
    densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p =
      barberAgakovBound mα mβ p qCond +
        ∫ a, marginalFstDensity mβ p a *
          densityRelEntropy mβ (condDensity mβ p a) (qCond a) ∂mα :=
  (barberAgakov_gap_integrable_and_eq hp_nonneg (integrable_of_integral_eq_one hp_one)
    hp_log hp1_log hq_ac hq_log).2.2

/-- **Nonnegativity of the fiberwise conditional Kullback–Leibler divergence** on every integrable
fiber `a` satisfying forward absolute continuity `∀ᵐ b ∂mβ, p (a, b) ≠ 0 → qCond a b ≠ 0` and
log-quotient integrability. -/
theorem fiberwise_kl_nonneg {α β : Type*} [MeasurableSpace β]
    {mβ : Measure β} {p : α × β → ℝ} {qCond : α → β → ℝ} (a : α)
    (hp_nonneg : ∀ b, 0 ≤ p (a, b)) (hp_int : Integrable (fun b ↦ p (a, b)) mβ)
    (hq_nonneg : ∀ b, 0 ≤ qCond a b) (hq_one : ∫ b, qCond a b ∂mβ = 1)
    (hq_ac : ∀ᵐ b ∂mβ, p (a, b) ≠ 0 → qCond a b ≠ 0)
    (hkl_int : Integrable (fun b ↦ condDensity mβ p a b *
      Real.log (condDensity mβ p a b / qCond a b)) mβ) :
    0 ≤ densityRelEntropy mβ (condDensity mβ p a) (qCond a) := by
  have hp1_nn : 0 ≤ marginalFstDensity mβ p a := integral_nonneg hp_nonneg
  rcases hp1_nn.eq_or_lt with hp10 | hp1_pos
  · have hzero : condDensity mβ p a = 0 := by
      funext b
      dsimp only [condDensity]
      rw [← hp10, div_zero, Pi.zero_apply]
    rw [hzero, densityRelEntropy_def]
    simp
  · have hpc_int : Integrable (condDensity mβ p a) mβ :=
      hp_int.div_const (marginalFstDensity mβ p a)
    have hpc_one : ∫ b, condDensity mβ p a b ∂mβ = 1 := by
      simp_rw [condDensity_def]
      rw [integral_div, ← marginalFstDensity_def, div_self hp1_pos.ne']
    have hq_int : Integrable (qCond a) mβ := integrable_of_integral_eq_one hq_one
    have hpc_nn : 0 ≤ᵐ[mβ] condDensity mβ p a :=
      ae_of_all _ fun b ↦ div_nonneg (hp_nonneg b) hp1_pos.le
    have hpq : ∀ᵐ b ∂mβ, qCond a b = 0 → condDensity mβ p a b = 0 := by
      filter_upwards [hq_ac] with b hb hqb
      have hpb : p (a, b) = 0 := by
        by_contra hne
        exact hb hne hqb
      simp [condDensity_def, hpb]
    exact densityRelEntropy_nonneg hpc_nn (ae_of_all _ hq_nonneg) hpq hpc_int hq_int
      (hpc_one.trans hq_one.symm) hkl_int

/-- **Barber–Agakov variational lower bound on mutual information**:
for any variational conditional density `qCond` satisfying forward absolute continuity
`∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → qCond z.1 z.2 ≠ 0`, `barberAgakovBound mα mβ p qCond` is bounded
above by `densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p`. -/
theorem barberAgakovBound_le_mutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} {qCond : α → β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z)
    (hp_one : ∫ z, p z ∂(mα.prod mβ) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hq_nonneg : ∀ a b, 0 ≤ qCond a b) (hq_one : ∀ a, ∫ b, qCond a b ∂mβ = 1)
    (hq_ac : ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → qCond z.1 z.2 ≠ 0)
    (hq_log : Integrable (fun z ↦ p z * Real.log (qCond z.1 z.2)) (mα.prod mβ)) :
    barberAgakovBound mα mβ p qCond ≤
      densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p := by
  have hp_int := integrable_of_integral_eq_one hp_one
  obtain ⟨hgap_int, _, hgap⟩ := barberAgakov_gap_integrable_and_eq hp_nonneg hp_int
    hp_log hp1_log hq_ac hq_log
  have hnonneg : 0 ≤ ∫ a, marginalFstDensity mβ p a *
      densityRelEntropy mβ (condDensity mβ p a) (qCond a) ∂mα := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hp_int.prod_right_ae, hgap_int.prod_right_ae,
      Measure.ae_ae_of_ae_prod hq_ac] with a ha_int ha_gap ha_ac
    dsimp only [Pi.zero_apply]
    have hp1_nn : 0 ≤ marginalFstDensity mβ p a := integral_nonneg fun b ↦ hp_nonneg (a, b)
    rcases hp1_nn.eq_or_lt with hp10 | hp1_pos
    · rw [← hp10, zero_mul]
    · have hkl_int : Integrable (fun b ↦ condDensity mβ p a b *
          Real.log (condDensity mβ p a b / qCond a b)) mβ := by
        have heq : (fun b ↦ condDensity mβ p a b *
              Real.log (condDensity mβ p a b / qCond a b)) =
            fun b ↦ (marginalFstDensity mβ p a)⁻¹ *
              (p (a, b) * Real.log (condDensity mβ p a b / qCond a b)) := by
          funext b
          simp only [condDensity_def]
          ring
        rw [heq]
        exact ha_gap.const_mul (marginalFstDensity mβ p a)⁻¹
      exact mul_nonneg hp1_pos.le
        (fiberwise_kl_nonneg a (fun b ↦ hp_nonneg (a, b)) ha_int (hq_nonneg a) (hq_one a)
          ha_ac hkl_int)
  linarith

/-- **Exact attainment characterization in the Barber–Agakov inequality**:
equality holds if and only if `qCond z.1 z.2 = condDensity mβ p z.1 z.2` almost everywhere on
`{z | 0 < p z}`. -/
theorem barberAgakovBound_eq_mutualInfo_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} [SigmaFinite mα] [SigmaFinite mβ]
    {p : α × β → ℝ} {qCond : α → β → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z)
    (hp_one : ∫ z, p z ∂(mα.prod mβ) = 1)
    (hp_log : Integrable (fun z ↦ p z * Real.log (p z)) (mα.prod mβ))
    (hp1_log : Integrable (fun a ↦ marginalFstDensity mβ p a *
      Real.log (marginalFstDensity mβ p a)) mα)
    (hq_nonneg : ∀ a b, 0 ≤ qCond a b) (hq_one : ∀ a, ∫ b, qCond a b ∂mβ = 1)
    (hq_ac : ∀ᵐ z ∂(mα.prod mβ), p z ≠ 0 → qCond z.1 z.2 ≠ 0)
    (hq_log : Integrable (fun z ↦ p z * Real.log (qCond z.1 z.2)) (mα.prod mβ)) :
    barberAgakovBound mα mβ p qCond =
      densityDiffEntropy mβ (marginalSndDensity mα p) - condDensityDiffEntropy mα mβ p ↔
      ∀ᵐ z ∂(mα.prod mβ), 0 < p z → qCond z.1 z.2 = condDensity mβ p z.1 z.2 := by
  refine ⟨fun hba ↦ ?_, fun heq ↦ ?_⟩
  · have hp_int := integrable_of_integral_eq_one hp_one
    obtain ⟨hgap_int, hfiber_ae, hgap_eq⟩ := barberAgakov_gap_integrable_and_eq hp_nonneg hp_int
      hp_log hp1_log hq_ac hq_log
    set p₁ := marginalFstDensity mβ p
    set pCond := condDensity mβ p
    set D : α → ℝ := fun a ↦ densityRelEntropy mβ (pCond a) (qCond a)
    have hD_int : Integrable (fun a ↦ p₁ a * D a) mα :=
      hgap_int.integral_prod_left.congr hfiber_ae
    have hD_nn : 0 ≤ᵐ[mα] fun a ↦ p₁ a * D a := by
      filter_upwards [hp_int.prod_right_ae, hgap_int.prod_right_ae,
        Measure.ae_ae_of_ae_prod hq_ac] with a ha_int ha_gap ha_ac
      dsimp only [Pi.zero_apply]
      have hp1_nn : 0 ≤ p₁ a := integral_nonneg fun b ↦ hp_nonneg (a, b)
      rcases hp1_nn.eq_or_lt with hp10 | hp1_pos
      · rw [← hp10, zero_mul]
      · have hkl_int : Integrable
            (fun b ↦ pCond a b * Real.log (pCond a b / qCond a b)) mβ := by
          have heq : (fun b ↦ pCond a b * Real.log (pCond a b / qCond a b)) =
              fun b ↦ (p₁ a)⁻¹ * (p (a, b) * Real.log (pCond a b / qCond a b)) := by
            funext b
            simp only [pCond, condDensity_def]
            ring
          rw [heq]
          exact ha_gap.const_mul (p₁ a)⁻¹
        exact mul_nonneg hp1_pos.le
          (fiberwise_kl_nonneg a (fun b ↦ hp_nonneg (a, b)) ha_int (hq_nonneg a) (hq_one a)
            ha_ac hkl_int)
    have hD_zero : ∀ᵐ a ∂mα, p₁ a * D a = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp (by linarith)
    have hfib_eq : ∀ᵐ a ∂mα, p₁ a ≠ 0 → ∀ᵐ b ∂mβ, qCond a b = pCond a b := by
      filter_upwards [hp_int.prod_right_ae, hgap_int.prod_right_ae,
        Measure.ae_ae_of_ae_prod hq_ac, hD_zero] with
        a ha_int ha_gap ha_ac ha_zero hp1_ne
      have hp1_pos : 0 < p₁ a :=
        lt_of_le_of_ne (integral_nonneg fun b ↦ hp_nonneg (a, b)) (Ne.symm hp1_ne)
      have hDa : D a = 0 := (mul_eq_zero.mp ha_zero).resolve_left hp1_ne
      have hpc_kl_int : Integrable (fun b ↦ pCond a b * Real.log (pCond a b / qCond a b)) mβ := by
        have heq : (fun b ↦ pCond a b * Real.log (pCond a b / qCond a b)) =
            fun b ↦ (p₁ a)⁻¹ * (p (a, b) * Real.log (pCond a b / qCond a b)) := by
          funext b
          simp only [pCond, condDensity_def]
          ring
        rw [heq]
        exact ha_gap.const_mul (p₁ a)⁻¹
      have hpc_int : Integrable (pCond a) mβ := ha_int.div_const (p₁ a)
      have hpc_one : ∫ b, pCond a b ∂mβ = 1 := by
        simp_rw [pCond, condDensity_def]
        rw [integral_div, ← marginalFstDensity_def, div_self hp1_pos.ne']
      have hq_int := integrable_of_integral_eq_one (hq_one a)
      have hpc_nn : 0 ≤ᵐ[mβ] pCond a :=
        ae_of_all _ fun b ↦ div_nonneg (hp_nonneg (a, b)) hp1_pos.le
      have hpq : ∀ᵐ b ∂mβ, qCond a b = 0 → pCond a b = 0 := by
        filter_upwards [ha_ac] with b hb hqb
        have hpb : p (a, b) = 0 := by
          by_contra hne
          exact hb hne hqb
        simp [pCond, condDensity_def, hpb]
      exact ((densityRelEntropy_eq_zero_iff hpc_nn (ae_of_all _ (hq_nonneg a)) hpq hpc_int hq_int
        (hpc_one.trans (hq_one a).symm) hpc_kl_int).mp hDa).symm
    let p_mk := hp_int.aestronglyMeasurable.mk p
    let ql_mk := hq_log.aestronglyMeasurable.mk (fun z ↦ p z * Real.log (qCond z.1 z.2))
    let p1_mk := hp_int.aestronglyMeasurable.integral_prod_right'.mk p₁
    have hp_mk_eq : p =ᵐ[mα.prod mβ] p_mk := hp_int.aestronglyMeasurable.ae_eq_mk
    have hql_mk_eq : (fun z ↦ p z * Real.log (qCond z.1 z.2)) =ᵐ[mα.prod mβ] ql_mk :=
      hq_log.aestronglyMeasurable.ae_eq_mk
    have hp1_mk_eq : p₁ =ᵐ[mα] p1_mk :=
      hp_int.aestronglyMeasurable.integral_prod_right'.ae_eq_mk
    have hp_mk_meas : Measurable p_mk :=
      hp_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hql_mk_meas : Measurable ql_mk :=
      hq_log.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hp1_mk_meas : Measurable p1_mk :=
      hp_int.aestronglyMeasurable.integral_prod_right'.stronglyMeasurable_mk.measurable
    let q_mk : α × β → ℝ := fun z ↦ if 0 < p_mk z then Real.exp (ql_mk z / p_mk z) else 0
    have hq_mk_meas : Measurable q_mk :=
      Measurable.ite (measurableSet_Ioi.preimage hp_mk_meas)
        (hql_mk_meas.div hp_mk_meas).exp measurable_const
    let E : Set (α × β) := {z | 0 < p_mk z ∧ q_mk z ≠ p_mk z / p1_mk z.1}
    have hE_meas : MeasurableSet E :=
      (measurableSet_Ioi.preimage hp_mk_meas).inter
        (measurableSet_eq_fun hq_mk_meas (hp_mk_meas.div (hp1_mk_meas.comp measurable_fst))).compl
    have hq_agree : ∀ᵐ z ∂(mα.prod mβ), 0 < p z → qCond z.1 z.2 = q_mk z := by
      filter_upwards [hp_mk_eq, hql_mk_eq, hq_ac] with z hzp hzql hzac hpz
      have hp_mk_pos : 0 < p_mk z := by rw [← hzp]; exact hpz
      have hqz : 0 < qCond z.1 z.2 := lt_of_le_of_ne (hq_nonneg z.1 z.2) (Ne.symm (hzac hpz.ne'))
      dsimp only [q_mk]
      split_ifs
      rw [← hzp, ← hzql, mul_div_cancel_left₀ _ hpz.ne', Real.exp_log hqz]
    have hE_ae : ∀ᵐ z ∂(mα.prod mβ), z ∉ E := by
      rw [Measure.ae_prod_iff_ae_ae hE_meas.compl]
      filter_upwards [hp_int.prod_right_ae, Measure.ae_ae_of_ae_prod hp_mk_eq,
        Measure.ae_ae_of_ae_prod hq_agree, hp1_mk_eq, hfib_eq] with
        a ha_int ha_p ha_q ha_p1 ha_fib
      by_cases hp1a : p₁ a = 0
      · have hp0 : ∀ᵐ b ∂mβ, p (a, b) = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun b ↦ hp_nonneg (a, b)) ha_int).mp hp1a
        filter_upwards [hp0, ha_p] with b hb0 hbp
        have hpmk_not_pos : ¬ 0 < p_mk (a, b) := by rw [← hbp, hb0]; norm_num
        simp [E, hpmk_not_pos]
      · filter_upwards [ha_p, ha_q, ha_fib hp1a] with b hbp hbq hbfib ⟨hpmk_pos, hne⟩
        have hp_pos : 0 < p (a, b) := by rw [hbp]; exact hpmk_pos
        have ha_p1' : marginalFstDensity mβ p a = p1_mk a := ha_p1
        apply hne
        rw [← hbq hp_pos, hbfib]
        dsimp only [pCond]
        rw [condDensity_def, hbp, ha_p1']
    have hfst_ae : (fun z : α × β ↦ p₁ z.1) =ᵐ[mα.prod mβ] fun z ↦ p1_mk z.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hp1_mk_eq
    filter_upwards [hE_ae, hp_mk_eq, hq_agree, hfst_ae] with z hzE hzp hzq hzp1 hpz
    have hpmk_pos : 0 < p_mk z := by rw [← hzp]; exact hpz
    have hmk_eq : q_mk z = p_mk z / p1_mk z.1 := by
      by_contra hne
      exact hzE ⟨hpmk_pos, hne⟩
    rw [hzq hpz, hmk_eq]
    dsimp only [pCond]
    rw [condDensity_def, ← hzp, ← hzp1]
  · have hae : (fun z ↦ p z * Real.log (qCond z.1 z.2)) =ᵐ[mα.prod mβ]
        fun z ↦ p z * Real.log (condDensity mβ p z.1 z.2) := by
      filter_upwards [heq] with z hz
      rcases (hp_nonneg z).eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · rw [hz hp_pos]
    rw [barberAgakovBound_def, condDensityDiffEntropy_def, integral_congr_ae hae]
    ring

/-- Concrete joint probability mass function on `Fin 2 × Fin 2` with
`p(0,0) = 1/2`, `p(0,1) = 0`, `p(1,0) = 1/4`, `p(1,1) = 1/4`. -/
noncomputable def witnessJointDensity : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 1 / 2
  | (0, 1) => 0
  | (1, 0) => 1 / 4
  | (1, 1) => 1 / 4

/-- Variational conditional density on `Fin 2 × Fin 2` supported only on `{(0,0), (1,0)}`,
satisfying the reversed condition `q(a, b) ≠ 0 → p(a, b) ≠ 0` while violating forward absolute
continuity `p(1, 1) ≠ 0 → q(1, 1) ≠ 0`. -/
noncomputable def witnessReversedSupportCond : Fin 2 → Fin 2 → ℝ
  | _, 0 => 1
  | _, 1 => 0

private lemma witnessJointDensity_nonneg : ∀ z : Fin 2 × Fin 2, 0 ≤ witnessJointDensity z := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [witnessJointDensity]

private lemma integral_witnessJointDensity :
    ∫ z, witnessJointDensity z ∂((Measure.count : Measure (Fin 2)).prod Measure.count) = 1 := by
  rw [integral_prod _ .of_finite]
  simp [Fin.sum_univ_two, witnessJointDensity]
  norm_num

/-- **Exact attainment witness** for the Barber–Agakov bound on `Fin 2 × Fin 2` when
`qCond = condDensity Measure.count witnessJointDensity`. -/
theorem barberAgakovBound_witnessJointDensity_eq :
    let m : Measure (Fin 2) := Measure.count
    let qOpt := condDensity m witnessJointDensity
    (∀ a b, 0 ≤ qOpt a b) ∧ (∀ a, ∫ b, qOpt a b ∂m = 1) ∧
      barberAgakovBound m m witnessJointDensity qOpt =
        densityDiffEntropy m (marginalSndDensity m witnessJointDensity) -
          condDensityDiffEntropy m m witnessJointDensity := by
  set m : Measure (Fin 2) := Measure.count
  set qOpt := condDensity m witnessJointDensity
  have hfst : ∀ a : Fin 2, marginalFstDensity m witnessJointDensity a = 1 / 2 := by
    intro a
    fin_cases a <;>
      simp only [marginalFstDensity_def, m, integral_count, Fin.sum_univ_two,
        witnessJointDensity] <;>
      norm_num
  have hnonneg : ∀ a b, 0 ≤ qOpt a b := fun a b ↦
    div_nonneg (witnessJointDensity_nonneg (a, b)) (by rw [hfst a]; norm_num)
  have hone : ∀ a, ∫ b, qOpt a b ∂m = 1 := by
    intro a
    simp_rw [qOpt, condDensity_def, hfst a]
    fin_cases a <;>
      simp only [m, integral_count, Fin.sum_univ_two, witnessJointDensity] <;>
      norm_num
  refine ⟨hnonneg, hone, ?_⟩
  exact (barberAgakovBound_eq_mutualInfo_iff witnessJointDensity_nonneg integral_witnessJointDensity
    .of_finite .of_finite hnonneg hone (ae_of_all _ fun z hz ↦ by
      simp only [qOpt, condDensity_def, hfst z.1]
      exact div_ne_zero hz (by norm_num)) .of_finite).mpr (ae_of_all _ fun _ _ ↦ rfl)

/-- **Reversed-support divergence witness** showing the necessity of forward absolute continuity
`p z ≠ 0 → qCond z.1 z.2 ≠ 0`: `witnessReversedSupportCond` is a valid conditional probability
mass function satisfying the reversed support condition `q(b | a) ≠ 0 → p(a, b) ≠ 0` everywhere,
yet at `a = 1` the true conditional measure `μ₁ = weightedMeasure m (condDensity m p 1)` fails
to be absolutely continuous with respect to `ν₁ = weightedMeasure m (q 1)` (at `{1}`) and
satisfies `klDiv μ₁ ν₁ = ⊤`. -/
theorem witnessReversedSupportCond_not_ac_and_klDiv_eq_top :
    let m : Measure (Fin 2) := Measure.count
    let μ₁ := weightedMeasure m (condDensity m witnessJointDensity 1)
    let ν₁ := weightedMeasure m (witnessReversedSupportCond 1)
    (∀ a b, 0 ≤ witnessReversedSupportCond a b) ∧
      (∀ a, ∫ b, witnessReversedSupportCond a b ∂m = 1) ∧
      (∀ a b, witnessReversedSupportCond a b ≠ 0 → witnessJointDensity (a, b) ≠ 0) ∧
      (witnessJointDensity (1, 1) ≠ 0 ∧ witnessReversedSupportCond 1 1 = 0) ∧
      ¬ (μ₁ ≪ ν₁) ∧ klDiv μ₁ ν₁ = ⊤ := by
  set m : Measure (Fin 2) := Measure.count
  set μ₁ := weightedMeasure m (condDensity m witnessJointDensity 1)
  set ν₁ := weightedMeasure m (witnessReversedSupportCond 1)
  have hnonneg : ∀ a b, 0 ≤ witnessReversedSupportCond a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [witnessReversedSupportCond]
  have hone : ∀ a, ∫ b, witnessReversedSupportCond a b ∂m = 1 := by
    intro a
    fin_cases a <;> simp [m, Fin.sum_univ_two, witnessReversedSupportCond]
  have hrev : ∀ a b, witnessReversedSupportCond a b ≠ 0 → witnessJointDensity (a, b) ≠ 0 := by
    intro a b hq
    fin_cases a <;> fin_cases b <;>
      simp_all [witnessReversedSupportCond, witnessJointDensity]
  have hfail : witnessJointDensity (1, 1) ≠ 0 ∧ witnessReversedSupportCond 1 1 = 0 := by
    simp [witnessJointDensity, witnessReversedSupportCond]
  have hfst : marginalFstDensity Measure.count witnessJointDensity 1 = 1 / 2 := by
    simp only [marginalFstDensity_def, integral_count, Fin.sum_univ_two, witnessJointDensity]
    norm_num
  have hval : condDensity Measure.count witnessJointDensity 1 1 = 1 / 2 := by
    rw [condDensity_def, hfst, witnessJointDensity]
    norm_num
  have hμ₁_pos : μ₁ ({1} : Set (Fin 2)) = ENNReal.ofReal (1 / 2) := by
    dsimp only [μ₁, m]
    rw [weightedMeasure_def, withDensity_apply _ (measurableSet_singleton 1),
      ← lintegral_indicator (measurableSet_singleton 1), lintegral_count,
      tsum_fintype, Fin.sum_univ_two]
    simp [hval]
  have hν₁_zero : ν₁ ({1} : Set (Fin 2)) = 0 := by
    dsimp only [ν₁, m]
    rw [weightedMeasure_def, withDensity_apply _ (measurableSet_singleton 1),
      ← lintegral_indicator (measurableSet_singleton 1), lintegral_count,
      tsum_fintype, Fin.sum_univ_two]
    simp [witnessReversedSupportCond]
  have hnot_ac : ¬ (μ₁ ≪ ν₁) := by
    intro hac
    have h0 : μ₁ ({1} : Set (Fin 2)) = 0 := hac hν₁_zero
    rw [hμ₁_pos] at h0
    norm_num at h0
  exact ⟨hnonneg, hone, hrev, hfail, hnot_ac, klDiv_of_not_ac hnot_ac⟩

end BarberAgakov

end InformationTheory
