module

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.KullbackLeibler.Tilted

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gibbs Variational Principle for Lower-Bounded Potentials

Bridge between unweighted Gibbs posteriors (`ProbabilityTheory.gibbsPosterior`), exponential
tilting (`MeasureTheory.Measure.tilted`), and Kullback–Leibler relative entropy
(`InformationTheory.klDiv`) for general measurable, almost-everywhere lower-bounded potentials on
arbitrary measurable spaces.

## Main declarations

* `ProbabilityTheory.gibbsPosterior_eq_tilted`: unconditional measure equality
  `gibbsPosterior γ c = γ.tilted fun x ↦ -c x`.
* `ProbabilityTheory.gibbsPartition_add_const`, `ProbabilityTheory.gibbsPartition_sub_const`,
  `ProbabilityTheory.gibbsPosterior_add_const`, `ProbabilityTheory.gibbsPosterior_sub_const`:
  additive-shift scaling and invariance for unweighted Gibbs partitions and posteriors.
* `ProbabilityTheory.integrable_exp_neg_of_bddBelow`,
  `ProbabilityTheory.gibbsPartition_pos_of_bddBelow`,
  `ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_of_bddBelow`,
  `ProbabilityTheory.gibbsPartition_le_measureReal_mul_exp_neg_of_bddBelow`,
  `ProbabilityTheory.gibbsPartition_le_exp_neg_of_bddBelow`,
  `ProbabilityTheory.gibbsPartition_le_one_of_nonneg`: well-posedness and partition bounds under
  almost-everywhere lower-bounded potentials.
* `ProbabilityTheory.integrable_gibbsPosterior_of_integrable_of_bddBelow`,
  `ProbabilityTheory.integrable_self_gibbsPosterior_of_integrable_of_bddBelow`,
  `ProbabilityTheory.integrable_self_gibbsPosterior_of_bddBelow`: integrability transfer from `γ`
  to `gibbsPosterior γ c` and automatic integrability of `c` under `gibbsPosterior γ c`.
* `InformationTheory.klDiv_gibbsPosterior_add_ofReal_neg_log_gibbsPartition`,
  `InformationTheory.ofReal_neg_log_gibbsPartition_le_lintegral_add_klDiv`,
  `InformationTheory.lintegral_add_klDiv_eq_ofReal_neg_log_gibbsPartition_iff`,
  `InformationTheory.ofReal_neg_log_gibbsPartition_eq_lintegral_add_klDiv_iff`,
  `InformationTheory.klDiv_gibbsPosterior_of_bddBelow`,
  `InformationTheory.ofReal_sub_log_gibbsPartition_le_lintegral_add_klDiv`,
  `InformationTheory.lintegral_sub_add_klDiv_eq_ofReal_sub_log_gibbsPartition_iff`,
  `InformationTheory.ofReal_sub_log_gibbsPartition_eq_lintegral_sub_add_klDiv_iff`:
  extended-nonnegative Gibbs variational identities and equality characterizations requiring no
  integrability assumption on the potential.
* `InformationTheory.klDiv_gibbsPosterior_ne_top_of_integrable`,
  `InformationTheory.klDiv_gibbsPosterior_ne_top_iff`,
  `InformationTheory.toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log`,
  `InformationTheory.neg_log_gibbsPartition_le_toReal_klDiv_add_integral`,
  `InformationTheory.toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff`,
  `InformationTheory.klDiv_gibbsPosterior_self_ne_top`,
  `InformationTheory.toReal_klDiv_gibbsPosterior_add_integral`,
  `InformationTheory.existsUnique_gibbsPosterior_minimizer`,
  `InformationTheory.isLeast_toReal_klDiv_add_integral`: real-valued Gibbs variational principle,
  finiteness equivalence, automatic attainment, and uniqueness of the Gibbs minimizer.
* `InformationTheory.gibbsPartition_gaussianReal_std_half_sq`,
  `InformationTheory.gibbsPosterior_gaussianReal_std_half_sq`,
  `InformationTheory.toReal_klDiv_gaussianReal_half_add_half_sq`,
  `InformationTheory.neg_log_gibbsPartition_lt_klDiv_add_integral_gaussianReal_std_half_sq`:
  concrete Gaussian witnesses for the quadratic potential $c(x) = x^2 / 2$ under
  $\mathcal{N}(0, 1)$.

## References

* Anant A. Joshi, Amirhossein Taghvaei, Prashant G. Mehta, *Error Analysis of Sampling
  Algorithms for Approximating Stochastic Optimal Control*, arXiv:2504.02198 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section BridgeAndWellPosedness

variable {α : Type*} [MeasurableSpace α]

/-- Unconditional identification between `ProbabilityTheory.gibbsPosterior` and exponential
tilting `MeasureTheory.Measure.tilted`: `gibbsPosterior γ c = γ.tilted fun x ↦ -c x`. -/
theorem gibbsPosterior_eq_tilted (γ : Measure α) (c : α → ℝ) :
    gibbsPosterior γ c = γ.tilted fun x ↦ -c x := by
  ext s hs
  rw [gibbsPosterior_apply γ c hs, tilted_apply' γ (fun x ↦ -c x) hs]
  simp only [gibbsDensity_apply, gibbsPartition_eq_integral, div_eq_inv_mul]

/-- Shifting `c` by an additive constant `m` scales `gibbsPartition` by `exp (-m)`. -/
theorem gibbsPartition_add_const (γ : Measure α) (c : α → ℝ) (m : ℝ) :
    gibbsPartition γ (fun x ↦ c x + m) = Real.exp (-m) * gibbsPartition γ c := by
  rw [gibbsPartition_def, weightedGibbsPartition_add_const, ← gibbsPartition_def]

/-- Subtracting a constant `m` from `c` scales `gibbsPartition` by `exp m`. -/
theorem gibbsPartition_sub_const (γ : Measure α) (c : α → ℝ) (m : ℝ) :
    gibbsPartition γ (fun x ↦ c x - m) = Real.exp m * gibbsPartition γ c := by
  simpa [sub_eq_add_neg] using gibbsPartition_add_const γ c (-m)

/-- Shifting `c` by an additive constant `m` leaves `gibbsPosterior` invariant. -/
theorem gibbsPosterior_add_const (γ : Measure α) (c : α → ℝ) (m : ℝ) :
    gibbsPosterior γ (fun x ↦ c x + m) = gibbsPosterior γ c := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_add_const, ← gibbsPosterior_def]

/-- Subtracting a constant `m` from `c` leaves `gibbsPosterior` invariant. -/
theorem gibbsPosterior_sub_const (γ : Measure α) (c : α → ℝ) (m : ℝ) :
    gibbsPosterior γ (fun x ↦ c x - m) = gibbsPosterior γ c := by
  simpa [sub_eq_add_neg] using gibbsPosterior_add_const γ c (-m)

/-- Under a finite measure `γ`, if `c` is `γ`-almost everywhere measurable and bounded below
`γ`-almost everywhere, then `x ↦ exp (-c x)` is `γ`-integrable. -/
theorem integrable_exp_neg_of_bddBelow {γ : Measure α} [IsFiniteMeasure γ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    Integrable (fun x ↦ Real.exp (-c x)) γ := by
  obtain ⟨M, hM⟩ := hbdd
  refine (integrable_const (Real.exp (-M))).mono'
    (Real.continuous_exp.measurable.comp_aemeasurable hc.neg).aestronglyMeasurable ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (neg_le_neg hx)

/-- Under a nonzero finite measure `γ`, if `c` is `γ`-almost everywhere measurable and bounded
below `γ`-almost everywhere, then `gibbsPartition γ c > 0`. -/
theorem gibbsPartition_pos_of_bddBelow {γ : Measure α} [IsFiniteMeasure γ] [NeZero γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    0 < gibbsPartition γ c :=
  gibbsPartition_pos (integrable_exp_neg_of_bddBelow hc hbdd)

/-- Under a nonzero finite measure `γ`, if `c` is `γ`-almost everywhere measurable and bounded
below `γ`-almost everywhere, then `gibbsPosterior γ c` is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_of_bddBelow {γ : Measure α} [IsFiniteMeasure γ]
    [NeZero γ] {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    IsProbabilityMeasure (gibbsPosterior γ c) :=
  isProbabilityMeasure_gibbsPosterior (integrable_exp_neg_of_bddBelow hc hbdd)

/-- Under a finite measure `γ`, if `M ≤ c x` `γ`-almost everywhere, then
`gibbsPartition γ c ≤ γ.real Set.univ * exp (-M)`. -/
theorem gibbsPartition_le_measureReal_mul_exp_neg_of_bddBelow {γ : Measure α} [IsFiniteMeasure γ]
    {c : α → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    gibbsPartition γ c ≤ γ.real Set.univ * Real.exp (-M) := by
  rw [gibbsPartition_eq_integral]
  by_cases hexp : Integrable (fun x ↦ Real.exp (-c x)) γ
  · refine (integral_mono_ae hexp (integrable_const (Real.exp (-M))) ?_).trans_eq ?_
    · exact hM.mono fun _ hx ↦ Real.exp_le_exp.mpr (neg_le_neg hx)
    · simp [smul_eq_mul]
  · rw [integral_undef hexp]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)

/-- Under a probability measure `γ`, if `M ≤ c x` `γ`-almost everywhere, then
`gibbsPartition γ c ≤ exp (-M)`. -/
theorem gibbsPartition_le_exp_neg_of_bddBelow {γ : Measure α} [IsProbabilityMeasure γ]
    {c : α → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    gibbsPartition γ c ≤ Real.exp (-M) := by
  simpa using gibbsPartition_le_measureReal_mul_exp_neg_of_bddBelow hM

/-- Under a probability measure `γ`, if `0 ≤ c x` `γ`-almost everywhere, then
`gibbsPartition γ c ≤ 1`. -/
theorem gibbsPartition_le_one_of_nonneg {γ : Measure α} [IsProbabilityMeasure γ] {c : α → ℝ}
    (hc0 : 0 ≤ᵐ[γ] c) : gibbsPartition γ c ≤ 1 := by
  simpa using gibbsPartition_le_exp_neg_of_bddBelow (M := 0) hc0

/-- If `γ` is finite, `c` is `γ`-almost everywhere measurable and bounded below `γ`-almost
everywhere, and `f` is `γ`-integrable into a real normed space `E`, then `f` is also integrable
under `gibbsPosterior γ c`. -/
theorem integrable_gibbsPosterior_of_integrable_of_bddBelow {γ : Measure α} [IsFiniteMeasure γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hf : Integrable f γ) :
    Integrable f (gibbsPosterior γ c) := by
  obtain ⟨M, hM⟩ := hbdd
  have hexp : Integrable (fun x ↦ Real.exp (-c x)) γ := integrable_exp_neg_of_bddBelow hc ⟨M, hM⟩
  rw [gibbsPosterior_eq_tilted, integrable_tilted_iff hexp]
  refine (hf.norm.const_mul (Real.exp (-M))).mono'
    ((Real.continuous_exp.measurable.comp_aemeasurable hc.neg).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) ?_
  filter_upwards [hM] with x hx
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) (norm_nonneg _)

/-- Specialization of `ProbabilityTheory.integrable_gibbsPosterior_of_integrable_of_bddBelow` to
the potential `f = c`: if `c` is `γ`-integrable and `γ`-almost everywhere bounded below, then `c` is
integrable under `gibbsPosterior γ c`. -/
theorem integrable_self_gibbsPosterior_of_integrable_of_bddBelow {γ : Measure α}
    [IsFiniteMeasure γ] {c : α → ℝ} (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x)
    (hc_int : Integrable c γ) :
    Integrable c (gibbsPosterior γ c) :=
  integrable_gibbsPosterior_of_integrable_of_bddBelow hc_int.aemeasurable hbdd hc_int

end BridgeAndWellPosedness

end ProbabilityTheory

namespace InformationTheory

section ExtendedNonnegativeVariational

variable {α : Type*} [MeasurableSpace α]

/-- **Extended-nonnegative Gibbs change-of-reference identity** for nonnegative potentials:
for probability measures `μ` and `γ` and a `γ`-almost-everywhere measurable, `γ`-almost-everywhere
nonnegative potential `c` (with no integrability hypothesis),
`klDiv μ (gibbsPosterior γ c) + ENNReal.ofReal (-log (gibbsPartition γ c)) =
  ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ`. -/
theorem klDiv_gibbsPosterior_add_ofReal_neg_log_gibbsPartition {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hc0 : 0 ≤ᵐ[γ] c) :
    klDiv μ (gibbsPosterior γ c) + ENNReal.ofReal (-Real.log (gibbsPartition γ c)) =
      ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ := by
  rw [gibbsPosterior_eq_tilted, gibbsPartition_eq_integral]
  exact TauCeti.klDiv_tilted_neg_add_ofReal_neg_log hc hc0

/-- **Extended-nonnegative Gibbs variational lower bound** for nonnegative potentials: without any
integrability assumption on `c`,
`ENNReal.ofReal (-log (gibbsPartition γ c)) ≤ ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ`. -/
theorem ofReal_neg_log_gibbsPartition_le_lintegral_add_klDiv {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hc0 : 0 ≤ᵐ[γ] c) :
    ENNReal.ofReal (-Real.log (gibbsPartition γ c)) ≤
      ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ := by
  rw [← klDiv_gibbsPosterior_add_ofReal_neg_log_gibbsPartition hc hc0]
  exact le_add_self

/-- **Equality characterization in the extended-nonnegative Gibbs variational bound** for
nonnegative potentials: equality holds if and only if `μ = gibbsPosterior γ c`. -/
theorem lintegral_add_klDiv_eq_ofReal_neg_log_gibbsPartition_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hc0 : 0 ≤ᵐ[γ] c) :
    ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ =
        ENNReal.ofReal (-Real.log (gibbsPartition γ c)) ↔
      μ = gibbsPosterior γ c := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc ⟨0, hc0⟩
  rw [← klDiv_gibbsPosterior_add_ofReal_neg_log_gibbsPartition hc hc0]
  nth_rw 2 [← zero_add (ENNReal.ofReal (-Real.log (gibbsPartition γ c)))]
  rw [ENNReal.add_left_inj ENNReal.ofReal_ne_top, klDiv_eq_zero_iff]

/-- Symmetric form of `InformationTheory.lintegral_add_klDiv_eq_ofReal_neg_log_gibbsPartition_iff`.
-/
theorem ofReal_neg_log_gibbsPartition_eq_lintegral_add_klDiv_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hc0 : 0 ≤ᵐ[γ] c) :
    ENNReal.ofReal (-Real.log (gibbsPartition γ c)) =
        ∫⁻ x, ENNReal.ofReal (c x) ∂μ + klDiv μ γ ↔
      μ = gibbsPosterior γ c := by
  rw [eq_comm, lintegral_add_klDiv_eq_ofReal_neg_log_gibbsPartition_iff hc hc0]

/-- **Shifted extended-nonnegative Gibbs change-of-reference identity** for arbitrary
lower-bounded potentials `M ≤ c` (`γ`-a.e.):
`klDiv μ (gibbsPosterior γ c) + ENNReal.ofReal (-M - log (gibbsPartition γ c)) =
  ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ`. -/
theorem klDiv_gibbsPosterior_of_bddBelow {γ μ : Measure α} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ) {M : ℝ}
    (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    klDiv μ (gibbsPosterior γ c) + ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) =
      ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ := by
  have hc' : AEMeasurable (fun x ↦ c x - M) γ := hc.sub aemeasurable_const
  have hc'0 : 0 ≤ᵐ[γ] fun x ↦ c x - M := hM.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hid := klDiv_gibbsPosterior_add_ofReal_neg_log_gibbsPartition (μ := μ) hc' hc'0
  have hZ : 0 < gibbsPartition γ c := gibbsPartition_pos_of_bddBelow hc ⟨M, hM⟩
  rwa [gibbsPosterior_sub_const, gibbsPartition_sub_const,
    Real.log_mul (Real.exp_pos M).ne' hZ.ne', Real.log_exp, neg_add, ← sub_eq_add_neg] at hid

/-- **Shifted extended-nonnegative Gibbs variational lower bound** for lower-bounded potentials
`M ≤ c` (`γ`-a.e.). -/
theorem ofReal_sub_log_gibbsPartition_le_lintegral_add_klDiv {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ)
    {M : ℝ} (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) ≤
      ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ := by
  rw [← klDiv_gibbsPosterior_of_bddBelow hc hM]
  exact le_add_self

/-- **Equality characterization in the shifted extended-nonnegative Gibbs variational bound** for
lower-bounded potentials `M ≤ c` (`γ`-a.e.). -/
theorem lintegral_sub_add_klDiv_eq_ofReal_sub_log_gibbsPartition_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ)
    {M : ℝ} (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ =
        ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) ↔
      μ = gibbsPosterior γ c := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc ⟨M, hM⟩
  rw [← klDiv_gibbsPosterior_of_bddBelow hc hM]
  nth_rw 2 [← zero_add (ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)))]
  rw [ENNReal.add_left_inj ENNReal.ofReal_ne_top, klDiv_eq_zero_iff]

/-- Symmetric form of
`InformationTheory.lintegral_sub_add_klDiv_eq_ofReal_sub_log_gibbsPartition_iff`. -/
theorem ofReal_sub_log_gibbsPartition_eq_lintegral_sub_add_klDiv_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ)
    {M : ℝ} (hM : ∀ᵐ x ∂γ, M ≤ c x) :
    ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) =
        ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ ↔
      μ = gibbsPosterior γ c := by
  rw [eq_comm, lintegral_sub_add_klDiv_eq_ofReal_sub_log_gibbsPartition_iff hc hM]

end ExtendedNonnegativeVariational

section RealVariationalAndMinimizer

variable {α : Type*} [MeasurableSpace α]

/-- Whenever `γ` and `μ` are probability measures, `c` is `γ`-almost-everywhere measurable and
bounded below, `c` is `μ`-integrable, and `klDiv μ γ ≠ ∞`, the relative entropy
`klDiv μ (gibbsPosterior γ c)` is finite. -/
theorem klDiv_gibbsPosterior_ne_top_of_integrable {γ μ : Measure α} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) (hc_int : Integrable c μ) (hkl : klDiv μ γ ≠ ∞) :
    klDiv μ (gibbsPosterior γ c) ≠ ∞ := by
  obtain ⟨M, hM⟩ := hbdd
  have hμγ : μ ≪ γ := (klDiv_ne_top_iff.mp hkl).1
  have hMμ : ∀ᵐ x ∂μ, M ≤ c x := hμγ.ae_le hM
  have hsub_nn : 0 ≤ᵐ[μ] fun x ↦ c x - M := hMμ.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hsub_int : Integrable (fun x ↦ c x - M) μ := hc_int.sub (integrable_const M)
  have hid := klDiv_gibbsPosterior_of_bddBelow (μ := μ) hc hM
  have hrhs : ∫⁻ x, ENNReal.ofReal (c x - M) ∂μ + klDiv μ γ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hkl⟩
  have hlhs : klDiv μ (gibbsPosterior γ c) +
      ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) ≠ ∞ := by
    rw [hid]
    exact hrhs
  exact (ENNReal.add_ne_top.mp hlhs).1

/-- Finiteness of `klDiv μ (gibbsPosterior γ c)` is equivalent to `klDiv μ γ ≠ ∞ ∧ Integrable c μ`
for any probability measure `μ` and lower-bounded `γ`-almost-everywhere measurable potential `c`. -/
theorem klDiv_gibbsPosterior_ne_top_iff {γ μ : Measure α} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] {c : α → ℝ} (hc : AEMeasurable c γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    klDiv μ (gibbsPosterior γ c) ≠ ∞ ↔ klDiv μ γ ≠ ∞ ∧ Integrable c μ := by
  refine ⟨fun hG ↦ ?_, fun ⟨hkl, hc_int⟩ ↦
    klDiv_gibbsPosterior_ne_top_of_integrable hc hbdd hc_int hkl⟩
  obtain ⟨M, hM⟩ := hbdd
  have hid := klDiv_gibbsPosterior_of_bddBelow (μ := μ) hc hM
  have hlhs : klDiv μ (gibbsPosterior γ c) +
      ENNReal.ofReal (-M - Real.log (gibbsPartition γ c)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hG, ENNReal.ofReal_ne_top⟩
  rw [hid] at hlhs
  obtain ⟨hlint_ne, hkl⟩ := ENNReal.add_ne_top.mp hlhs
  have hμγ : μ ≪ γ := (klDiv_ne_top_iff.mp hkl).1
  have hMμ : ∀ᵐ x ∂μ, M ≤ c x := hμγ.ae_le hM
  have hsub_nn : 0 ≤ᵐ[μ] fun x ↦ c x - M := hMμ.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hsub_meas : AEStronglyMeasurable (fun x ↦ c x - M) μ :=
    ((hc.mono_ac hμγ).sub aemeasurable_const).aestronglyMeasurable
  have hsub_int : Integrable (fun x ↦ c x - M) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hsub_meas hsub_nn).mp hlint_ne
  refine ⟨hkl, (hsub_int.add (integrable_const M)).congr (ae_of_all _ fun x ↦ ?_)⟩
  simp [Pi.add_apply]

/-- **Real-valued Gibbs variational identity** for unbounded lower-bounded potentials:
`(klDiv μ γ).toReal + ∫ x, c x ∂μ =
  (klDiv μ (gibbsPosterior γ c)).toReal - log (gibbsPartition γ c)`. -/
theorem toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x)
    (hc_int : Integrable c μ) (hkl : klDiv μ γ ≠ ∞) :
    (klDiv μ γ).toReal + ∫ x, c x ∂μ =
      (klDiv μ (gibbsPosterior γ c)).toReal - Real.log (gibbsPartition γ c) := by
  obtain ⟨M, hM⟩ := hbdd
  have hμγ : μ ≪ γ := (klDiv_ne_top_iff.mp hkl).1
  have hMμ : ∀ᵐ x ∂μ, M ≤ c x := hμγ.ae_le hM
  have hsub_nn : 0 ≤ᵐ[μ] fun x ↦ c x - M := hMμ.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hsub_int : Integrable (fun x ↦ c x - M) μ := hc_int.sub (integrable_const M)
  have hZ_pos : 0 < gibbsPartition γ c := gibbsPartition_pos_of_bddBelow hc ⟨M, hM⟩
  have hZ_le : gibbsPartition γ c ≤ Real.exp (-M) := gibbsPartition_le_exp_neg_of_bddBelow hM
  have hlog_le : Real.log (gibbsPartition γ c) ≤ -M := by
    simpa [Real.log_exp] using Real.log_le_log hZ_pos hZ_le
  have hconst_nn : 0 ≤ -M - Real.log (gibbsPartition γ c) := by linarith
  have hG_ne : klDiv μ (gibbsPosterior γ c) ≠ ∞ :=
    klDiv_gibbsPosterior_ne_top_of_integrable hc ⟨M, hM⟩ hc_int hkl
  have hid := congrArg ENNReal.toReal (klDiv_gibbsPosterior_of_bddBelow (μ := μ) hc hM)
  rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn,
    ENNReal.toReal_add hG_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hkl,
    ENNReal.toReal_ofReal hconst_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hsub_nn)] at hid
  have hint_sub : ∫ x, (c x - M) ∂μ = ∫ x, c x ∂μ - M := by
    rw [integral_sub hc_int (integrable_const M), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [hint_sub] at hid
  linarith

/-- **Real-valued Gibbs variational lower bound** for unbounded lower-bounded potentials:
`-log (gibbsPartition γ c) ≤ (klDiv μ γ).toReal + ∫ x, c x ∂μ`. -/
theorem neg_log_gibbsPartition_le_toReal_klDiv_add_integral {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x)
    (hc_int : Integrable c μ) (hkl : klDiv μ γ ≠ ∞) :
    -Real.log (gibbsPartition γ c) ≤ (klDiv μ γ).toReal + ∫ x, c x ∂μ := by
  rw [toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log hc hbdd hc_int hkl]
  linarith [ENNReal.toReal_nonneg (a := klDiv μ (gibbsPosterior γ c))]

/-- **Uniqueness characterization in the real-valued Gibbs variational bound**: among probability
measures `μ` with `klDiv μ γ ≠ ∞` and `Integrable c μ`, equality
`(klDiv μ γ).toReal + ∫ x, c x ∂μ = -log (gibbsPartition γ c)` holds if and only if
`μ = gibbsPosterior γ c`. -/
theorem toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {c : α → ℝ}
    (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x)
    (hc_int : Integrable c μ) (hkl : klDiv μ γ ≠ ∞) :
    (klDiv μ γ).toReal + ∫ x, c x ∂μ = -Real.log (gibbsPartition γ c) ↔
      μ = gibbsPosterior γ c := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd
  have hne : klDiv μ (gibbsPosterior γ c) ≠ ∞ :=
    klDiv_gibbsPosterior_ne_top_of_integrable hc hbdd hc_int hkl
  rw [toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log hc hbdd hc_int hkl,
    sub_eq_neg_self, ENNReal.toReal_eq_zero_iff]
  simp only [hne, or_false, klDiv_eq_zero_iff]

/-- For any probability measure `γ` and `γ`-almost-everywhere measurable lower-bounded potential
`c`, `klDiv (gibbsPosterior γ c) γ` is automatically finite (without assuming `Integrable c γ`).
-/
theorem klDiv_gibbsPosterior_self_ne_top {γ : Measure α} [IsProbabilityMeasure γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    klDiv (gibbsPosterior γ c) γ ≠ ∞ := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd
  exact ((klDiv_gibbsPosterior_ne_top_iff (μ := gibbsPosterior γ c) hc hbdd).mp (by simp)).1

/-- For any probability measure `γ` and `γ`-almost-everywhere measurable lower-bounded potential
`c`, `c` is automatically integrable under `gibbsPosterior γ c` (without assuming
`Integrable c γ`). -/
theorem _root_.ProbabilityTheory.integrable_self_gibbsPosterior_of_bddBelow {γ : Measure α}
    [IsProbabilityMeasure γ] {c : α → ℝ} (hc : AEMeasurable c γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    Integrable c (gibbsPosterior γ c) := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd
  exact ((klDiv_gibbsPosterior_ne_top_iff (μ := gibbsPosterior γ c) hc hbdd).mp (by simp)).2

/-- **Attainment at the Gibbs posterior**: for any probability measure `γ` and
`γ`-almost-everywhere measurable lower-bounded potential `c`,
`(klDiv (gibbsPosterior γ c) γ).toReal + ∫ x, c x ∂(gibbsPosterior γ c) =
  -log (gibbsPartition γ c)`. -/
theorem toReal_klDiv_gibbsPosterior_add_integral {γ : Measure α} [IsProbabilityMeasure γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    (klDiv (gibbsPosterior γ c) γ).toReal + ∫ x, c x ∂(gibbsPosterior γ c) =
      -Real.log (gibbsPartition γ c) := by
  have hprob : IsProbabilityMeasure (gibbsPosterior γ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd
  have hkl := klDiv_gibbsPosterior_self_ne_top hc hbdd
  have hc_int := integrable_self_gibbsPosterior_of_bddBelow hc hbdd
  rw [toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log hc hbdd hc_int hkl,
    klDiv_self, ENNReal.toReal_zero, zero_sub]

/-- **Existence and uniqueness of the Gibbs variational minimizer**: `gibbsPosterior γ c` is the
unique probability measure `μ` satisfying `klDiv μ γ ≠ ∞` and `Integrable c μ` at which
`(klDiv μ γ).toReal + ∫ x, c x ∂μ = -log (gibbsPartition γ c)`. -/
theorem existsUnique_gibbsPosterior_minimizer {γ : Measure α} [IsProbabilityMeasure γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    ∃! μ : Measure α, IsProbabilityMeasure μ ∧ klDiv μ γ ≠ ∞ ∧ Integrable c μ ∧
      (klDiv μ γ).toReal + ∫ x, c x ∂μ = -Real.log (gibbsPartition γ c) := by
  refine ⟨gibbsPosterior γ c, ⟨isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd,
    klDiv_gibbsPosterior_self_ne_top hc hbdd, integrable_self_gibbsPosterior_of_bddBelow hc hbdd,
    toReal_klDiv_gibbsPosterior_add_integral hc hbdd⟩, ?_⟩
  rintro μ ⟨hμ, hkl, hc_int, heq⟩
  let := hμ
  exact (toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff hc hbdd hc_int hkl).mp heq

/-- **Variational characterization of `-log (gibbsPartition γ c)` via `IsLeast`**:
`-log (gibbsPartition γ c)` is the least value of `(klDiv μ γ).toReal + ∫ x, c x ∂μ` over all
probability measures `μ` with `klDiv μ γ ≠ ∞` and `Integrable c μ`. -/
theorem isLeast_toReal_klDiv_add_integral {γ : Measure α} [IsProbabilityMeasure γ]
    {c : α → ℝ} (hc : AEMeasurable c γ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂γ, M ≤ c x) :
    IsLeast
      ((fun μ : Measure α ↦ (klDiv μ γ).toReal + ∫ x, c x ∂μ) ''
        {μ : Measure α | IsProbabilityMeasure μ ∧ klDiv μ γ ≠ ∞ ∧ Integrable c μ})
      (-Real.log (gibbsPartition γ c)) := by
  refine ⟨⟨gibbsPosterior γ c, ⟨isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd,
    klDiv_gibbsPosterior_self_ne_top hc hbdd, integrable_self_gibbsPosterior_of_bddBelow hc hbdd⟩,
    toReal_klDiv_gibbsPosterior_add_integral hc hbdd⟩, ?_⟩
  rintro _ ⟨μ, ⟨hμ, hkl, hc_int⟩, rfl⟩
  let := hμ
  exact neg_log_gibbsPartition_le_toReal_klDiv_add_integral hc hbdd hc_int hkl

end RealVariationalAndMinimizer

section Witnesses

private lemma gaussianPDFReal_std_mul_exp_neg_half_sq (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-(x ^ 2 / 2)) =
      (√2)⁻¹ * gaussianPDFReal 0 (2⁻¹ : ℝ≥0) x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, NNReal.coe_inv,
    NNReal.coe_ofNat]
  have hsqrt : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have hpi : 2 * π * (2 : ℝ)⁻¹ = π := by ring
  have hexp : -(x ^ 2) / 2 + -(x ^ 2 / 2) = -(x ^ 2) / (2 * (2 : ℝ)⁻¹) := by ring
  rw [hsqrt, mul_inv, hpi, show -(x ^ 2) / (2 * (2 : ℝ)⁻¹) = -(x ^ 2) / (2 * 2⁻¹) by rfl,
    ← hexp, Real.exp_add]
  ring

/-- Concrete partition evaluation: under the standard Gaussian prior `gaussianReal 0 1` and
quadratic potential `c x = x ^ 2 / 2`, the Gibbs partition function equals `(√2)⁻¹`. -/
theorem gibbsPartition_gaussianReal_std_half_sq :
    gibbsPartition (gaussianReal 0 1) (fun x ↦ x ^ 2 / 2) = (√2)⁻¹ := by
  rw [gibbsPartition_eq_integral, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_std_mul_exp_neg_half_sq, integral_const_mul]
  rw [integral_gaussianPDFReal_eq_one 0 (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0), mul_one]

/-- Concrete Gibbs posterior identification: tilting `gaussianReal 0 1` by the quadratic potential
`c x = x ^ 2 / 2` yields the half-variance centered Gaussian `gaussianReal 0 (2⁻¹ : ℝ≥0)`. -/
theorem gibbsPosterior_gaussianReal_std_half_sq :
    gibbsPosterior (gaussianReal 0 1) (fun x ↦ x ^ 2 / 2) = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
    ← gibbsPartition_def, gibbsPartition_gaussianReal_std_half_sq, inv_inv]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  calc gaussianPDFReal 0 1 x * (√2 * Real.exp (-(x ^ 2 / 2)))
      = √2 * (gaussianPDFReal 0 1 x * Real.exp (-(x ^ 2 / 2))) := by ring
    _ = √2 * ((√2)⁻¹ * gaussianPDFReal 0 (2⁻¹ : ℝ≥0) x) := by
          rw [gaussianPDFReal_std_mul_exp_neg_half_sq]
    _ = gaussianPDFReal 0 (2⁻¹ : ℝ≥0) x := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]

/-- Exact attainment witness on the Gaussian quadratic example: at the minimizer
`gaussianReal 0 (2⁻¹ : ℝ≥0)`, the KL divergence plus potential energy equals
`-log (√2)⁻¹ = (1 / 2) * log 2`. -/
theorem toReal_klDiv_gaussianReal_half_add_half_sq :
    (klDiv (gaussianReal 0 (2⁻¹ : ℝ≥0)) (gaussianReal 0 1)).toReal +
        ∫ x, x ^ 2 / 2 ∂gaussianReal 0 (2⁻¹ : ℝ≥0) =
      -Real.log (√2)⁻¹ ∧
      -Real.log (√2)⁻¹ = (1 / 2 : ℝ) * Real.log 2 := by
  have hc : AEMeasurable (fun x : ℝ ↦ x ^ 2 / 2) (gaussianReal 0 1) := by fun_prop
  have hbdd : ∃ M : ℝ, ∀ᵐ x ∂gaussianReal 0 1, M ≤ x ^ 2 / 2 :=
    ⟨0, ae_of_all _ fun x ↦ by positivity⟩
  have h_att := toReal_klDiv_gibbsPosterior_add_integral hc hbdd
  rw [gibbsPosterior_gaussianReal_std_half_sq, gibbsPartition_gaussianReal_std_half_sq] at h_att
  refine ⟨h_att, ?_⟩
  rw [Real.log_inv, neg_neg, Real.sqrt_eq_rpow, Real.log_rpow two_pos]

/-- Strict suboptimality witness on the Gaussian quadratic example: the prior `gaussianReal 0 1`
is strictly suboptimal in the Gibbs variational problem for `c x = x ^ 2 / 2`, since
`-log (√2)⁻¹ = (1 / 2) * log 2 < 1 / 2 = (klDiv (gaussianReal 0 1) (gaussianReal 0 1)).toReal +
∫ x, x ^ 2 / 2 ∂gaussianReal 0 1`. -/
theorem neg_log_gibbsPartition_lt_klDiv_add_integral_gaussianReal_std_half_sq :
    -Real.log (√2)⁻¹ <
      (klDiv (gaussianReal 0 1) (gaussianReal 0 1)).toReal +
        ∫ x, x ^ 2 / 2 ∂gaussianReal 0 1 := by
  have hlhs : -Real.log (√2)⁻¹ = (1 / 2 : ℝ) * Real.log 2 :=
    toReal_klDiv_gaussianReal_half_add_half_sq.2
  have hsq : ∫ x, x ^ 2 / 2 ∂gaussianReal 0 1 = 1 / 2 := by
    rw [integral_div, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  have hrhs : (klDiv (gaussianReal 0 1) (gaussianReal 0 1)).toReal +
      ∫ x, x ^ 2 / 2 ∂gaussianReal 0 1 = 1 / 2 := by
    rw [klDiv_self, ENNReal.toReal_zero, zero_add, hsq]
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2
  rw [hlhs, hrhs]
  linarith

end Witnesses

end InformationTheory
