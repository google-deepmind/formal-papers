module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total-Variation Covariance Bounds, Conditional Independence, and Inhomogeneous Dobrushin Decay

This module develops total-variation integral and mixture bounds, total-variation covariance bounds
via regular conditional distributions, conditional-independence law decompositions and conditional
total-variation bounds, time-inhomogeneous Markov kernel composition with Dobrushin contraction, and
concrete sharpness and contraction witnesses:

1. **Total-Variation Integral Bounds**: variational upper bounds for bounded measurable and
   `AEStronglyMeasurable` functions under `MeasureTheory.tvDist`, diameter-halved centering bounds
   on `Set.Icc a b` for equal-mass finite measures, and normalized `[0, 1]` total-variation bounds.
2. **Markov Kernel Mixture Total-Variation Bounds**: convexity of `MeasureTheory.etvDist` and
   `MeasureTheory.tvDist` under composition with Markov kernels (`κ ∘ₘ μ` vs `η ∘ₘ μ`), almost
   everywhere uniform bounds, and constant-kernel specializations (`κ ∘ₘ μ` vs `ν`).
3. **Total-Variation Control of Covariance via Regular Conditional Distributions**: covariance
   factorization `cov[X, Y; P] = P[X * Y] - P[X] * P[Y]` for `X ∈ L^∞, Y ∈ L^1` without an `L^2`
   moment assumption on `Y`, and resulting bounds on `|cov[g ∘ U, h ∘ V; P]|` in terms of
   `tvDist (condDistrib U V P (V ω)) (P.map U)` and `∫ ω, |h (V ω)| ∂P`.
4. **Conditional Independence Law Decomposition**: conditional-expectation representations of
   `P.real (A ∩ B)` and `(P[|B]).real A` under `ProbabilityTheory.CondIndep`, countable fiber
   total-probability decompositions under `ProbabilityTheory.CondIndepSet`, disintegration
   `(P[|V ⁻¹' B]).map U = condDistrib U Z P ∘ₘ (P[|V ⁻¹' B]).map Z` under `U ⟂ᵢ[Z, hZ; P] V`, and
   resulting total-variation bounds for conditioned laws.
5. **Time-Inhomogeneous Markov Kernel Composition & Dobrushin Decay**: time-ordered composition
   `ProbabilityTheory.inhomogCompKernel κ a b`, Chapman–Kolmogorov semigroup identity, Dobrushin
   ergodic-coefficient product bounds, and exponential total-variation contraction.
6. **Concrete Sharpness and Contraction Witnesses**: symmetric Rademacher witness on `Bool`
   attaining exact equality in the conditional-distribution covariance bound (and refuting the
   factor-`1/2`-dropped formula), and a genuinely time-inhomogeneous Markov family on `Bool`
   exhibiting exponential contraction at rate `(1 / 2) ^ n`.

## Main declarations

* `ProbabilityTheory.abs_integral_sub_le_bound_mul_tvDist_of_aestronglyMeasurable`,
  `ProbabilityTheory.abs_integral_sub_le_bound_mul_tvDist`,
  `ProbabilityTheory.abs_integral_sub_le_half_diam_mul_tvDist`,
  `ProbabilityTheory.abs_integral_sub_le_two_mul_probTvDist`: bounded-function integral
  differences controlled by `tvDist`.
* `ProbabilityTheory.etvDist_comp_le_lintegral`, `ProbabilityTheory.tvDist_comp_le_of_ae_tvDist_le`,
  `ProbabilityTheory.tvDist_comp_le_integral`, `ProbabilityTheory.etvDist_comp_const_le_lintegral`,
  `ProbabilityTheory.tvDist_comp_le_of_ae_tvDist_const_le`,
  `ProbabilityTheory.tvDist_comp_const_le_integral`: Markov kernel mixture total-variation bounds.
* `ProbabilityTheory.covariance_eq_sub_of_bdd_left`,
  `ProbabilityTheory.abs_covariance_comp_le_of_ae_tvDist_condDistrib_le`,
  `ProbabilityTheory.abs_covariance_comp_le_of_ae_tvDist_condDistrib_mem_Icc_le`,
  `ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le`,
  `ProbabilityTheory.abs_covariance_comp_le_of_forall_tvDist_condDistrib_condDistrib_le`:
  total-variation bounds on `|cov[g ∘ U, h ∘ V; P]|` via `condDistrib`.
* `ProbabilityTheory.measureReal_inter_eq_setIntegral_condExp_of_condIndep`,
  `ProbabilityTheory.cond_apply_eq_integral_condExp_of_condIndep`,
  `ProbabilityTheory.cond_apply_eq_tsum_cond_mul_of_countable`,
  `ProbabilityTheory.cond_real_apply_eq_tsum_cond_mul_of_countable`,
  `ProbabilityTheory.cond_map_eq_condDistrib_comp_of_condIndepFun`,
  `ProbabilityTheory.tvDist_cond_le_of_condIndep_of_ae_tvDist_le`,
  `ProbabilityTheory.tvDist_cond_le_of_condIndep_of_forall_tvDist_le`: conditional-independence law
  decompositions and total-variation bounds.
* `ProbabilityTheory.inhomogCompKernel`, `ProbabilityTheory.inhomogCompKernel_comp`,
  `ProbabilityTheory.dobrushinCoeff_inhomogCompKernel_le`,
  `ProbabilityTheory.tvDist_inhomogCompKernel_comp_le`,
  `ProbabilityTheory.tvDist_inhomogCompKernel_apply_le`: time-inhomogeneous Markov kernel
  composition and Dobrushin contraction.
* `ProbabilityTheory.exists_bool_rademacher_tvCovariance_sharpness`,
  `ProbabilityTheory.exists_bool_inhomog_markov_tvDist_contraction`: concrete sharpness and
  contraction witnesses on `Bool`.

## References

* Su Jia, Peter Frazier, Nathan Kallus, Christina Lee Yu, *Experimentation Under Non-stationary
  Interference*, arXiv:2511.06685 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Total-Variation Integral Bounds -/

section TVIntegralBounds

variable {α : Type*} [MeasurableSpace α]

/-- **Total-variation integral bound (`AEStronglyMeasurable` version)**: if `μ₁, μ₂` are finite
measures on `α`, `g : α → ℝ` is a.e. strongly measurable with respect to `μ₁ + μ₂`, and `|g x| ≤ M`
almost everywhere under both `μ₁` and `μ₂` (`0 ≤ M`), then
`|∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ M * tvDist μ₁ μ₂`. -/
theorem abs_integral_sub_le_bound_mul_tvDist_of_aestronglyMeasurable
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : α → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g (μ₁ + μ₂))
    (hg₁ : ∀ᵐ x ∂μ₁, |g x| ≤ M) (hg₂ : ∀ᵐ x ∂μ₂, |g x| ≤ M) :
    |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ M * tvDist μ₁ μ₂ := by
  have : IsFiniteMeasure (μ₁ ⊓ μ₂) := isFiniteMeasure_of_le μ₁ inf_le_left
  have : IsFiniteMeasure (μ₁ - (μ₁ ⊓ μ₂)) := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have : IsFiniteMeasure (μ₂ - (μ₁ ⊓ μ₂)) := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hint₁ : Integrable g μ₁ := Integrable.of_bound
    (hg.mono_measure (Measure.le_add_right le_rfl)) M
    (hg₁.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hint₂ : Integrable g μ₂ := Integrable.of_bound
    (hg.mono_measure (Measure.le_add_left le_rfl)) M
    (hg₂.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have h1 : ∫ x, g x ∂μ₁ = ∫ x, g x ∂(μ₁ - (μ₁ ⊓ μ₂)) + ∫ x, g x ∂(μ₁ ⊓ μ₂) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : μ₁ ⊓ μ₂ ≤ μ₁)]
    exact integral_add_measure (hint₁.mono_measure Measure.sub_le) (hint₁.mono_measure inf_le_left)
  have h2 : ∫ x, g x ∂μ₂ = ∫ x, g x ∂(μ₂ - (μ₁ ⊓ μ₂)) + ∫ x, g x ∂(μ₁ ⊓ μ₂) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_right : μ₁ ⊓ μ₂ ≤ μ₂)]
    exact integral_add_measure (hint₂.mono_measure Measure.sub_le) (hint₂.mono_measure inf_le_right)
  have hb₁ : |∫ x, g x ∂(μ₁ - (μ₁ ⊓ μ₂))| ≤ M * (μ₁ - (μ₁ ⊓ μ₂)).real univ := by
    have hae : ∀ᵐ x ∂(μ₁ - (μ₁ ⊓ μ₂)), ‖g x‖ ≤ M :=
      (hg₁.filter_mono (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le).mono fun _ hx ↦ by
        rwa [Real.norm_eq_abs]
    simpa [Real.norm_eq_abs, mul_comm] using norm_integral_le_of_norm_le_const hae
  have hb₂ : |∫ x, g x ∂(μ₂ - (μ₁ ⊓ μ₂))| ≤ M * (μ₂ - (μ₁ ⊓ μ₂)).real univ := by
    have hae : ∀ᵐ x ∂(μ₂ - (μ₁ ⊓ μ₂)), ‖g x‖ ≤ M :=
      (hg₂.filter_mono (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_le).mono fun _ hx ↦ by
        rwa [Real.norm_eq_abs]
    simpa [Real.norm_eq_abs, mul_comm] using norm_integral_le_of_norm_le_const hae
  have hsub : ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ =
      ∫ x, g x ∂(μ₁ - (μ₁ ⊓ μ₂)) - ∫ x, g x ∂(μ₂ - (μ₁ ⊓ μ₂)) := by linarith
  rw [hsub, tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add hb₁ hb₂)

/-- **Total-variation integral bound**: for finite measures `μ₁, μ₂` on `α` and a measurable
function `g : α → ℝ` bounded pointwise by `|g x| ≤ M` (`0 ≤ M`),
`|∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ M * tvDist μ₁ μ₂`. -/
theorem abs_integral_sub_le_bound_mul_tvDist
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : α → ℝ} {M : ℝ} (hg : Measurable g) (hg_bdd : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ M * tvDist μ₁ μ₂ :=
  abs_integral_sub_le_bound_mul_tvDist_of_aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall hg_bdd) (Eventually.of_forall hg_bdd)

/-- **Interval-range total-variation integral bound**: for finite measures `μ₁, μ₂` of equal total
mass `μ₁ Set.univ = μ₂ Set.univ` (in particular, two probability measures) and a measurable function
`g : α → ℝ` taking values in `[a, b]` (`a ≤ b`),
`|∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ ((b - a) / 2) * tvDist μ₁ μ₂`. -/
theorem abs_integral_sub_le_half_diam_mul_tvDist
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmass : μ₁ univ = μ₂ univ) {g : α → ℝ} {a b : ℝ} (hg : Measurable g)
    (hg_mem : ∀ x, g x ∈ Icc a b) :
    |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ ((b - a) / 2) * tvDist μ₁ μ₂ := by
  set c : ℝ := (a + b) / 2
  set M : ℝ := (b - a) / 2
  have hshift_bdd : ∀ x, |g x - c| ≤ M := fun x ↦
    abs_le.mpr ⟨by dsimp [c, M]; linarith [(hg_mem x).1], by dsimp [c, M]; linarith [(hg_mem x).2]⟩
  have hint_bdd : ∀ x, ‖g x‖ ≤ max |a| |b| := fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hg_mem x).1, le_max_left |a| |b|, neg_abs_le a],
      by linarith [(hg_mem x).2, le_max_right |a| |b|, le_abs_self b]⟩
  have hint₁ : Integrable g μ₁ :=
    Integrable.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall hint_bdd)
  have hint₂ : Integrable g μ₂ :=
    Integrable.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall hint_bdd)
  have heq : ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x, (g x - c) ∂μ₁ - ∫ x, (g x - c) ∂μ₂ := by
    rw [integral_sub hint₁ (integrable_const c), integral_sub hint₂ (integrable_const c),
      integral_const, integral_const, measureReal_def, hmass, ← measureReal_def]; ring
  rw [heq]
  exact abs_integral_sub_le_bound_mul_tvDist (hg.sub measurable_const) hshift_bdd

/-- **Normalized total-variation integral bound**: if `g : α → ℝ` is measurable with `|g x| ≤ M`
(`0 ≤ M`) and the `[0, 1]`-normalized total-variation distance satisfies `tvDist μ₁ μ₂ / 2 ≤ δ`,
then `|∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ 2 * M * δ`. -/
theorem abs_integral_sub_le_two_mul_probTvDist
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : α → ℝ} {M δ : ℝ} (hg : Measurable g) (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    (htv : tvDist μ₁ μ₂ / 2 ≤ δ) :
    |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ 2 * M * δ := by
  have h2 : tvDist μ₁ μ₂ ≤ 2 * δ := by linarith
  calc |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤ M * tvDist μ₁ μ₂ :=
        abs_integral_sub_le_bound_mul_tvDist hg hg_bdd
    _ ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left h2 hM
    _ = 2 * M * δ := by ring

end TVIntegralBounds

/-! ### 2. Markov Kernel Mixture Total-Variation Bounds -/

section KernelMixtureTV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Extended total-variation convexity under Markov kernel composition**: for Markov kernels
`κ, η : Kernel α β` and a probability measure `μ` on `α` (without countability or standard-Borel
assumptions on `β`), `etvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫⁻ x, etvDist (κ x) (η x) ∂μ`. -/
theorem etvDist_comp_le_lintegral (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    etvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫⁻ x, etvDist (κ x) (η x) ∂μ := by
  have htwo : 2 * ((2 : ℝ≥0∞)⁻¹ * ∫⁻ x, etvDist (κ x) (η x) ∂μ) =
      ∫⁻ x, etvDist (κ x) (η x) ∂μ := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← htwo, etvDist_le_two_mul_iff (by simp [measure_univ])]
  intro A hA
  have hpt : ∀ x, κ x A ≤ η x A + (2 : ℝ≥0∞)⁻¹ * etvDist (κ x) (η x) := fun x ↦
    (etvDist_le_two_mul_iff (by simp [measure_univ])).mp
      (by rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]) A hA
  calc
    (κ ∘ₘ μ) A = ∫⁻ x, κ x A ∂μ := Measure.bind_apply hA κ.aemeasurable
    _ ≤ ∫⁻ x, (η x A + (2 : ℝ≥0∞)⁻¹ * etvDist (κ x) (η x)) ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, η x A ∂μ) + ∫⁻ x, (2 : ℝ≥0∞)⁻¹ * etvDist (κ x) (η x) ∂μ :=
      lintegral_add_left (η.measurable_coe hA) _
    _ = (η ∘ₘ μ) A + (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, etvDist (κ x) (η x) ∂μ := by
      rw [Measure.bind_apply hA η.aemeasurable, lintegral_const_mul']
      exact ENNReal.inv_ne_top.mpr two_ne_zero

/-- **Almost-everywhere total-variation bound for Markov kernel mixtures**: if `0 ≤ δ` and
`tvDist (κ x) (η x) ≤ δ` for `μ`-almost every `x`, then `tvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ δ`. -/
theorem tvDist_comp_le_of_ae_tvDist_le (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ᵐ x ∂μ, tvDist (κ x) (η x) ≤ δ) :
    tvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ δ := by
  have hetv : ∀ᵐ x ∂μ, etvDist (κ x) (η x) ≤ ENNReal.ofReal δ := by
    filter_upwards [htv] with x hx
    exact (ENNReal.ofReal_toReal (etvDist_ne_top (κ x) (η x))) ▸ ENNReal.ofReal_le_ofReal hx
  have hle : etvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ENNReal.ofReal δ :=
    (etvDist_comp_le_lintegral κ η μ).trans
      ((lintegral_mono_ae hetv).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  simpa only [tvDist, ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Bochner-integral total-variation bound for Markov kernel mixtures**: if
`x ↦ tvDist (κ x) (η x)` is a.e. strongly measurable under `μ`, then
`tvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫ x, tvDist (κ x) (η x) ∂μ`. -/
theorem tvDist_comp_le_integral (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (hmeas : AEStronglyMeasurable (fun x ↦ tvDist (κ x) (η x)) μ) :
    tvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫ x, tvDist (κ x) (η x) ∂μ := by
  have hetv_eq : (fun x ↦ etvDist (κ x) (η x)) = fun x ↦ ENNReal.ofReal (tvDist (κ x) (η x)) :=
    funext fun x ↦ (ENNReal.ofReal_toReal (etvDist_ne_top (κ x) (η x))).symm
  have h2 : ∀ x, etvDist (κ x) (η x) ≤ 2 := fun x ↦
    etvDist_le_add.trans_eq (by rw [measure_univ, measure_univ]; norm_num)
  have hae_meas : AEMeasurable (fun x ↦ etvDist (κ x) (η x)) μ :=
    hetv_eq ▸ hmeas.aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ x, etvDist (κ x) (η x) ∂μ) ≠ ∞ :=
    ne_of_lt ((lintegral_mono h2).trans_lt (by simp [measure_univ]))
  have hint_eq : (∫⁻ x, etvDist (κ x) (η x) ∂μ).toReal = ∫ x, tvDist (κ x) (η x) ∂μ := by
    simpa only [tvDist] using (integral_toReal hae_meas
      (Eventually.of_forall fun x ↦ (h2 x).trans_lt ENNReal.ofNat_lt_top)).symm
  rw [tvDist, ← hint_eq]
  exact ENNReal.toReal_mono hfin (etvDist_comp_le_lintegral κ η μ)

/-- **Extended total-variation bound for a Markov mixture against a fixed probability law**:
`etvDist (κ ∘ₘ μ) ν ≤ ∫⁻ x, etvDist (κ x) ν ∂μ`. -/
theorem etvDist_comp_const_le_lintegral (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    etvDist (κ ∘ₘ μ) ν ≤ ∫⁻ x, etvDist (κ x) ν ∂μ := by
  simpa using etvDist_comp_le_lintegral κ (Kernel.const α ν) μ

/-- **Almost-everywhere total-variation bound for a Markov mixture against a fixed probability
law**: if `0 ≤ δ` and `tvDist (κ x) ν ≤ δ` for `μ`-almost every `x`, then
`tvDist (κ ∘ₘ μ) ν ≤ δ`. -/
theorem tvDist_comp_le_of_ae_tvDist_const_le (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ) (htv : ∀ᵐ x ∂μ, tvDist (κ x) ν ≤ δ) :
    tvDist (κ ∘ₘ μ) ν ≤ δ := by
  simpa using tvDist_comp_le_of_ae_tvDist_le κ (Kernel.const α ν) μ hδ (by simpa using htv)

/-- **Bochner-integral total-variation bound for a Markov mixture against a fixed probability
law**: if `x ↦ tvDist (κ x) ν` is `μ`-a.e. strongly measurable, then
`tvDist (κ ∘ₘ μ) ν ≤ ∫ x, tvDist (κ x) ν ∂μ`. -/
theorem tvDist_comp_const_le_integral (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (hmeas : AEStronglyMeasurable (fun x ↦ tvDist (κ x) ν) μ) :
    tvDist (κ ∘ₘ μ) ν ≤ ∫ x, tvDist (κ x) ν ∂μ := by
  simpa using tvDist_comp_le_integral κ (Kernel.const α ν) μ (by simpa using hmeas)

end KernelMixtureTV

/-! ### 3. Total-Variation Control of Covariance via Regular Conditional Distributions -/

section TVCovarianceCondDistrib

/-- **Covariance expansion under `L^∞ × L^1` hypotheses**: on a probability space `(Ω, P)`, if `X`
is a.e. strongly measurable and bounded a.e. by `M`, and `Y` is `P`-integrable, then `X * Y` is
integrable and `cov[X, Y; P] = ∫ ω, X ω * Y ω ∂P - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)` without requiring
`Y ∈ L^2(P)`. -/
theorem covariance_eq_sub_of_bdd_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {M : ℝ} (hX : AEStronglyMeasurable X P)
    (hX_bdd : ∀ᵐ ω ∂P, |X ω| ≤ M) (hY : Integrable Y P) :
    cov[X, Y; P] = (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) := by
  have hX_norm : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M := hX_bdd.mono fun _ h ↦ by rwa [Real.norm_eq_abs]
  have hX_int : Integrable X P := Integrable.of_bound hX M hX_norm
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hY.bdd_mul hX hX_norm
  have h1 : Integrable (fun ω ↦ X ω * P[Y]) P := hX_int.mul_const _
  have h2 : Integrable (fun ω ↦ P[X] * Y ω) P := hY.const_mul _
  have h3 : Integrable (fun _ : Ω ↦ P[X] * P[Y]) P := integrable_const _
  have h12 : Integrable (fun ω ↦ X ω * Y ω - X ω * P[Y]) P := hXY_int.sub h1
  have h34 : Integrable (fun ω ↦ P[X] * Y ω - P[X] * P[Y]) P := h2.sub h3
  have hexp : (fun ω ↦ (X ω - P[X]) * (Y ω - P[Y])) =
      fun ω ↦ (X ω * Y ω - X ω * P[Y]) - (P[X] * Y ω - P[X] * P[Y]) := funext fun _ ↦ by ring
  rw [covariance, hexp, integral_sub h12 h34, integral_sub hXY_int h1, integral_sub h2 h3,
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
  [Nonempty α] [MeasurableSpace β]

/-- **Total-variation covariance bound via regular conditional distributions**: on a probability
space `(Ω, P)`, let `U : Ω → α` (`α` nonempty standard Borel) and `V : Ω → β` be measurable,
`g : α → ℝ` measurable with `|g u| ≤ M` (`0 ≤ M`), and `h : β → ℝ` measurable with
`h ∘ V ∈ L^1(P)`. If `tvDist (condDistrib U V P (V ω)) (P.map U) ≤ δ` for `P`-almost every `ω`, then
`|cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ M * δ * ∫ ω, |h (V ω)| ∂P`. -/
theorem abs_covariance_comp_le_of_ae_tvDist_condDistrib_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    {g : α → ℝ} {M : ℝ} (hg : Measurable g) (hM : 0 ≤ M) (hg_bdd : ∀ u, |g u| ≤ M)
    {h : β → ℝ} (hh : Measurable h) (hh_int : Integrable (fun ω ↦ h (V ω)) P)
    {δ : ℝ} (htv : ∀ᵐ ω ∂P, tvDist (condDistrib U V P (V ω)) (P.map U) ≤ δ) :
    |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ M * δ * ∫ ω, |h (V ω)| ∂P := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hgU_meas : Measurable (fun ω ↦ g (U ω)) := hg.comp hU
  have hgU_bdd : ∀ ω, |g (U ω)| ≤ M := fun ω ↦ hg_bdd (U ω)
  have hcov : cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P] =
      (∫ ω, g (U ω) * h (V ω) ∂P) - (∫ ω, g (U ω) ∂P) * (∫ ω, h (V ω) ∂P) :=
    covariance_eq_sub_of_bdd_left hgU_meas.aestronglyMeasurable
      (Eventually.of_forall hgU_bdd) hh_int
  let F : β × α → ℝ := fun p ↦ g p.2 * h p.1
  have hF_meas : StronglyMeasurable F :=
    ((hg.comp measurable_snd).mul (hh.comp measurable_fst)).stronglyMeasurable
  have hF_int : Integrable (fun ω ↦ F (V ω, U ω)) P :=
    hh_int.bdd_mul hgU_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hgU_bdd ω)
  have hce : P[fun ω ↦ F (V ω, U ω) | MeasurableSpace.comap V ‹MeasurableSpace β›] =ᵐ[P]
      fun ω ↦ ∫ u, F (V ω, u) ∂condDistrib U V P (V ω) :=
    condExp_prod_ae_eq_integral_condDistrib hV hU.aemeasurable hF_meas hF_int
  have hprod_int_eq : ∫ ω, g (U ω) * h (V ω) ∂P =
      ∫ ω, h (V ω) * (∫ u, g u ∂condDistrib U V P (V ω)) ∂P := by
    calc
      ∫ ω, g (U ω) * h (V ω) ∂P
        = ∫ ω, P[fun ω' ↦ F (V ω', U ω') | MeasurableSpace.comap V ‹MeasurableSpace β›] ω ∂P :=
        (integral_condExp hV.comap_le).symm
      _ = ∫ ω, (∫ u, F (V ω, u) ∂condDistrib U V P (V ω)) ∂P := integral_congr_ae hce
      _ = ∫ ω, h (V ω) * (∫ u, g u ∂condDistrib U V P (V ω)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp [F]
        rw [integral_mul_const, mul_comm]
  have hmarg_g : ∫ ω, g (U ω) ∂P = ∫ u, g u ∂(P.map U) :=
    (integral_map hU.aemeasurable hg.aestronglyMeasurable).symm
  have hprod_marg_eq : (∫ ω, g (U ω) ∂P) * (∫ ω, h (V ω) ∂P) =
      ∫ ω, h (V ω) * (∫ u, g u ∂(P.map U)) ∂P := by
    rw [hmarg_g, mul_comm, ← integral_mul_const]
  let φ : Ω → ℝ := fun ω ↦ ∫ u, g u ∂condDistrib U V P (V ω)
  have hφ_meas : StronglyMeasurable φ :=
    ((hg.comp measurable_snd).stronglyMeasurable.integral_condDistrib).comp_measurable hV
  have hφ_bdd : ∀ ω, |φ ω| ≤ M := fun ω ↦ by
    have hae : ∀ᵐ u ∂condDistrib U V P (V ω), ‖g u‖ ≤ M :=
      Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hg_bdd u
    simpa [φ, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
  have hterm1_int : Integrable (fun ω ↦ h (V ω) * φ ω) P := by
    simpa only [mul_comm] using
      hh_int.bdd_mul hφ_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hφ_bdd ω)
  have hterm2_int : Integrable (fun ω ↦ h (V ω) * ∫ u, g u ∂(P.map U)) P :=
    hh_int.mul_const _
  have hsub_int : Integrable (fun ω ↦ h (V ω) * (φ ω - ∫ u, g u ∂(P.map U))) P := by
    have heq : (fun ω ↦ h (V ω) * (φ ω - ∫ u, g u ∂(P.map U))) =
        fun ω ↦ h (V ω) * φ ω - h (V ω) * ∫ u, g u ∂(P.map U) := funext fun _ ↦ by ring
    exact heq ▸ hterm1_int.sub hterm2_int
  have hdiff_eq : cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P] =
      ∫ ω, h (V ω) * (φ ω - ∫ u, g u ∂(P.map U)) ∂P := by
    rw [hcov, hprod_int_eq, hprod_marg_eq, ← integral_sub hterm1_int hterm2_int]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [φ]; ring)
  have hpt_bound : ∀ᵐ ω ∂P,
      |h (V ω) * (φ ω - ∫ u, g u ∂(P.map U))| ≤ (M * δ) * |h (V ω)| := by
    filter_upwards [htv] with ω hω
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_integral_sub_le_bound_mul_tvDist hg hg_bdd).trans
      (mul_le_mul_of_nonneg_left hω hM)) (abs_nonneg _)
  rw [hdiff_eq]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hsub_int.abs (hh_int.abs.const_mul (M * δ)) hpt_bound).trans_eq
      (integral_const_mul _ _))

/-- **Interval-range total-variation covariance bound via regular conditional distributions**: if
`g : α → ℝ` is measurable with `g u ∈ Set.Icc a b` (`a ≤ b`), `h ∘ V ∈ L^1(P)`, and
`tvDist (condDistrib U V P (V ω)) (P.map U) ≤ δ` a.e., then
`|cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ ((b - a) / 2) * δ * ∫ ω, |h (V ω)| ∂P`. -/
theorem abs_covariance_comp_le_of_ae_tvDist_condDistrib_mem_Icc_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    {g : α → ℝ} {a b : ℝ} (hg : Measurable g) (hab : a ≤ b) (hg_mem : ∀ u, g u ∈ Icc a b)
    {h : β → ℝ} (hh : Measurable h) (hh_int : Integrable (fun ω ↦ h (V ω)) P)
    {δ : ℝ}
    (htv : ∀ᵐ ω ∂P, tvDist (condDistrib U V P (V ω)) (P.map U) ≤ δ) :
    |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤
      ((b - a) / 2) * δ * ∫ ω, |h (V ω)| ∂P := by
  set c : ℝ := (a + b) / 2
  set M : ℝ := (b - a) / 2
  have hg_shift_bdd : ∀ u, |g u - c| ≤ M := fun u ↦
    abs_le.mpr ⟨by dsimp [c, M]; linarith [(hg_mem u).1], by dsimp [c, M]; linarith [(hg_mem u).2]⟩
  have hgU_int : Integrable (fun ω ↦ g (U ω)) P :=
    Integrable.of_bound (hg.comp hU).aestronglyMeasurable (max |a| |b|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hg_mem (U ω)).1, le_max_left |a| |b|, neg_abs_le a],
          by linarith [(hg_mem (U ω)).2, le_max_right |a| |b|, le_abs_self b]⟩)
  rw [← covariance_sub_const_left hgU_int c]
  exact abs_covariance_comp_le_of_ae_tvDist_condDistrib_le hU hV (hg.sub measurable_const)
    (by dsimp [M]; linarith) hg_shift_bdd hh hh_int htv

/-- **Normalized `[0, 1]` total-variation covariance bound**: if `|g u| ≤ M` (`0 ≤ M`),
`h ∘ V ∈ L^1(P)`, and `tvDist (condDistrib U V P (V ω)) (P.map U) / 2 ≤ δ` a.e., then
`|cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ 2 * M * δ * ∫ ω, |h (V ω)| ∂P`. -/
theorem abs_covariance_comp_le_of_ae_probTvDist_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    {g : α → ℝ} {M : ℝ} (hg : Measurable g) (hM : 0 ≤ M) (hg_bdd : ∀ u, |g u| ≤ M)
    {h : β → ℝ} (hh : Measurable h) (hh_int : Integrable (fun ω ↦ h (V ω)) P)
    {δ : ℝ}
    (htv : ∀ᵐ ω ∂P, tvDist (condDistrib U V P (V ω)) (P.map U) / 2 ≤ δ) :
    |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ 2 * M * δ * ∫ ω, |h (V ω)| ∂P := by
  have h := abs_covariance_comp_le_of_ae_tvDist_condDistrib_le hU hV hg hM hg_bdd hh hh_int
    (δ := 2 * δ) (htv.mono fun _ hω ↦ by linarith)
  linarith

/-- **Pairwise conditional-distribution total-variation covariance bound**: if every pair of fibers
satisfies `tvDist (condDistrib U V P v₁) (condDistrib U V P v₂) ≤ δ` (`0 ≤ δ`), then comparing
against the disintegrated marginal `P.map U = condDistrib U V P ∘ₘ P.map V` yields
`|cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ M * δ * ∫ ω, |h (V ω)| ∂P`. -/
theorem abs_covariance_comp_le_of_forall_tvDist_condDistrib_condDistrib_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    {g : α → ℝ} {M : ℝ} (hg : Measurable g) (hM : 0 ≤ M) (hg_bdd : ∀ u, |g u| ≤ M)
    {h : β → ℝ} (hh : Measurable h) (hh_int : Integrable (fun ω ↦ h (V ω)) P)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ v₁ v₂ : β, tvDist (condDistrib U V P v₁) (condDistrib U V P v₂) ≤ δ) :
    |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| ≤ M * δ * ∫ ω, |h (V ω)| ∂P := by
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hmarg : ∀ v : β, tvDist (condDistrib U V P v) (P.map U) ≤ δ := fun v ↦ by
    rw [← condDistrib_comp_map hV.aemeasurable hU.aemeasurable, tvDist_comm]
    exact tvDist_comp_le_of_ae_tvDist_const_le (condDistrib U V P) (P.map V)
      (condDistrib U V P v) hδ (Eventually.of_forall fun v' ↦ htv v' v)
  exact abs_covariance_comp_le_of_ae_tvDist_condDistrib_le hU hV hg hM hg_bdd hh hh_int
    (Eventually.of_forall fun ω ↦ hmarg (V ω))

end TVCovarianceCondDistrib

/-! ### 4. Conditional Independence Law Decomposition -/

section CondIndepDecomposition

section SubSigmaAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]

/-- **Intersection mass via conditional expectation under `CondIndep`**: if `mA` and `mB` are
conditionally independent given `mZ` (`mZ, mA, mB ≤ mΩ`), `A` is `mA`-measurable, and `B` is
`mB`-measurable, then
`P.real (A ∩ B) = ∫ ω in B, P[A.indicator (fun _ ↦ (1 : ℝ)) | mZ] ω ∂P`. -/
theorem measureReal_inter_eq_setIntegral_condExp_of_condIndep
    {mZ mA mB : MeasurableSpace Ω} (hmZ : mZ ≤ mΩ) (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (hCI : CondIndep mZ mA mB hmZ P) {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    P.real (A ∩ B) = ∫ ω in B, P[A.indicator (fun _ ↦ (1 : ℝ)) | mZ] ω ∂P := by
  have hA₀ : MeasurableSet[mΩ] A := hmA _ hA
  have hB₀ : MeasurableSet[mΩ] B := hmB _ hB
  set fA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  set fB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hfB_int : Integrable fB P := (integrable_const (1 : ℝ)).indicator hB₀
  have hfAB_eq : fA * fB = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) :=
    (Set.inter_indicator_one (s := A) (t := B) (M₀ := ℝ)).symm
  have hsplit : P[fA * fB | mZ] =ᵐ[P] P[fA | mZ] * P[fB | mZ] :=
    hfAB_eq ▸ (condIndep_iff mZ mA mB hmZ hmA hmB P).mp hCI A B hA hB
  have hind_mul : B.indicator (P[fA | mZ]) = P[fA | mZ] * fB := by
    ext ω; by_cases hω : ω ∈ B <;> simp [fB, hω]
  have hceB_int : Integrable (P[fA | mZ] * fB) P := hind_mul ▸ integrable_condExp.indicator hB₀
  have hpull : P[P[fA | mZ] * fB | mZ] =ᵐ[P] P[fA | mZ] * P[fB | mZ] :=
    condExp_mul_of_aestronglyMeasurable_left
      stronglyMeasurable_condExp.aestronglyMeasurable hceB_int hfB_int
  calc
    P.real (A ∩ B) = ∫ ω, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_indicator (hA₀.inter hB₀), setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω, P[fA * fB | mZ] ω ∂P := by rw [← hfAB_eq, integral_condExp hmZ]
    _ = ∫ ω, P[P[fA | mZ] * fB | mZ] ω ∂P := integral_congr_ae (hsplit.trans hpull.symm)
    _ = ∫ ω in B, P[fA | mZ] ω ∂P := by
      rw [integral_condExp hmZ, ← hind_mul, integral_indicator hB₀]

/-- **Conditioned-event probability as expectation of `P[1_A | mZ]` under `P[|B]`**: if `mA` and
`mB` are conditionally independent given `mZ`, `A` is `mA`-measurable, and `B` is `mB`-measurable,
then `(P[|B]).real A = ∫ ω, P[A.indicator (fun _ ↦ (1 : ℝ)) | mZ] ω ∂(P[|B])`. -/
theorem cond_apply_eq_integral_condExp_of_condIndep
    {mZ mA mB : MeasurableSpace Ω} (hmZ : mZ ≤ mΩ) (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (hCI : CondIndep mZ mA mB hmZ P) {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    (P[|B]).real A = ∫ ω, P[A.indicator (fun _ ↦ (1 : ℝ)) | mZ] ω ∂(P[|B]) := by
  rw [measureReal_def, cond_apply (hmB _ hB), Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    measureReal_inter_eq_setIntegral_condExp_of_condIndep hmZ hmA hmB hCI hA hB,
    ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def]

end SubSigmaAlgebra

section CountableConditioning

variable {Ω γ : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

private lemma exists_fiber_const_condExp {Z : Ω → γ} (hZ : Measurable Z) (z : γ) {C : Set Ω}
    (hC : MeasurableSet C) :
    ∃ c : ℝ, (∀ᵐ ω ∂(P.restrict (Z ⁻¹' {z})),
      (P⟦C | MeasurableSpace.comap Z inferInstance⟧) ω = c) ∧
      c * P.real (Z ⁻¹' {z}) = P.real (Z ⁻¹' {z} ∩ C) := by
  set E : Set Ω := Z ⁻¹' {z}
  have hE : MeasurableSet E := hZ (measurableSet_singleton z)
  have hE_comap : MeasurableSet[MeasurableSpace.comap Z inferInstance] E :=
    ⟨{z}, measurableSet_singleton z, rfl⟩
  obtain ⟨g, -, hg⟩ :=
    (stronglyMeasurable_condExp :
      StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        (P⟦C | MeasurableSpace.comap Z inferInstance⟧)).exists_eq_measurable_comp
  have hae : ∀ᵐ ω ∂(P.restrict E), (P⟦C | MeasurableSpace.comap Z inferInstance⟧) ω = g z := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    simpa [Function.comp_apply, mem_singleton_iff.mp hω] using congrFun hg ω
  refine ⟨g z, hae, ?_⟩
  calc
    g z * P.real E = ∫ _ in E, g z ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ = ∫ ω in E, (P⟦C | MeasurableSpace.comap Z inferInstance⟧) ω ∂P :=
      (integral_congr_ae hae).symm
    _ = P.real (E ∩ C) := by
      rw [setIntegral_condExp hZ.comap_le ((integrable_const _).indicator hC) hE_comap,
        setIntegral_indicator hC, setIntegral_const, smul_eq_mul, mul_one, inter_comm]

variable [StandardBorelSpace Ω] [Countable γ]

/-- **Countable conditional-independence law decomposition (`ℝ≥0∞`)**: if `A` and `B` are
conditionally independent given a measurable variable `Z : Ω → γ` taking values in a countable
measurable-singleton space `γ`, then for every measurable `A, B`,
`(P[|B]) A = ∑' z : γ, (P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z})`. -/
theorem cond_apply_eq_tsum_cond_mul_of_countable {Z : Ω → γ} (hZ : Measurable Z)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hCI : CondIndepSet (MeasurableSpace.comap Z inferInstance) hZ.comap_le A B P) :
    (P[|B]) A = ∑' z : γ, (P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z}) := by
  have hsplit := (condIndepSet_iff _ hZ.comap_le A B hA hB P).mp hCI
  have hfiber : ∀ z : γ, P (Z ⁻¹' {z} ∩ (A ∩ B)) * P (Z ⁻¹' {z}) =
      P (Z ⁻¹' {z} ∩ A) * P (Z ⁻¹' {z} ∩ B) := by
    intro z
    set E : Set Ω := Z ⁻¹' {z}
    obtain ⟨cA, hcA, hcA_int⟩ := exists_fiber_const_condExp (P := P) hZ z hA
    obtain ⟨cB, hcB, hcB_int⟩ := exists_fiber_const_condExp (P := P) hZ z hB
    obtain ⟨cAB, hcAB, hcAB_int⟩ := exists_fiber_const_condExp (P := P) hZ z (hA.inter hB)
    have hsplit_E : ∀ᵐ ω ∂(P.restrict E), cAB = cA * cB := by
      filter_upwards [ae_restrict_of_ae hsplit, hcA, hcB, hcAB] with ω hω hωA hωB hωAB
      rw [← hωAB, hω, Pi.mul_apply, hωA, hωB]
    have hreal_prod : P.real (E ∩ (A ∩ B)) * P.real E = P.real (E ∩ A) * P.real (E ∩ B) := by
      by_cases hPE : P E = 0
      · have h1 : P (E ∩ (A ∩ B)) = 0 := measure_mono_null inter_subset_left hPE
        have h2 : P (E ∩ A) = 0 := measure_mono_null inter_subset_left hPE
        simp [measureReal_def, hPE, h1, h2]
      · have hne : P.restrict E ≠ 0 := by
          intro h0
          exact hPE (by simpa using congrArg (fun μ ↦ μ univ) h0)
        have : NeZero (P.restrict E) := ⟨hne⟩
        obtain ⟨_, hc_eq⟩ := hsplit_E.exists
        calc
          P.real (E ∩ (A ∩ B)) * P.real E = (cAB * P.real E) * P.real E := by rw [hcAB_int]
          _ = (cA * P.real E) * (cB * P.real E) := by rw [hc_eq]; ring
          _ = P.real (E ∩ A) * P.real (E ∩ B) := by rw [hcA_int, hcB_int]
    have hofReal := congrArg ENNReal.ofReal hreal_prod
    rwa [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal] at hofReal
  have hterm : ∀ z : γ,
      (P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z}) = (P B)⁻¹ * P (Z ⁻¹' {z} ∩ (A ∩ B)) := by
    intro z
    set E : Set Ω := Z ⁻¹' {z}
    have hE : MeasurableSet E := hZ (measurableSet_singleton z)
    by_cases hPE : P E = 0
    · simp [E, cond_eq_zero_of_meas_eq_zero hPE, measure_mono_null inter_subset_left hPE]
    · rw [cond_apply hE, cond_apply hB, Set.inter_comm B E]
      calc
        (P E)⁻¹ * P (E ∩ A) * ((P B)⁻¹ * P (E ∩ B))
          = (P B)⁻¹ * ((P E)⁻¹ * (P (E ∩ A) * P (E ∩ B))) := by ac_rfl
        _ = (P B)⁻¹ * ((P E)⁻¹ * (P (E ∩ (A ∩ B)) * P E)) := by rw [← hfiber z]
        _ = (P B)⁻¹ * (P (E ∩ (A ∩ B)) * ((P E)⁻¹ * P E)) := by ac_rfl
        _ = (P B)⁻¹ * P (E ∩ (A ∩ B)) := by
          rw [ENNReal.inv_mul_cancel hPE (measure_ne_top P E), mul_one]
  have hunion : (⋃ z : γ, Z ⁻¹' {z} ∩ (A ∩ B)) = A ∩ B := by ext ω; simp
  have hdisj : Pairwise (Disjoint on fun z : γ ↦ Z ⁻¹' {z} ∩ (A ∩ B)) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_singleton_iff.mp h₁.1).symm.trans (mem_singleton_iff.mp h₂.1))
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj
    (fun z ↦ (hZ (measurableSet_singleton z)).inter (hA.inter hB)), hunion,
    cond_apply hB, Set.inter_comm B A]

/-- **Countable conditional-independence law decomposition (`ℝ`)**: under the hypotheses of
`cond_apply_eq_tsum_cond_mul_of_countable`, the real-valued conditional probabilities satisfy
`(P[|B]).real A = ∑' z : γ, (P[|Z ⁻¹' {z}]).real A * (P[|B]).real (Z ⁻¹' {z})`, and the right-hand
series is summable. -/
theorem cond_real_apply_eq_tsum_cond_mul_of_countable {Z : Ω → γ} (hZ : Measurable Z)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hCI : CondIndepSet (MeasurableSpace.comap Z inferInstance) hZ.comap_le A B P)
    (hPB : P B ≠ 0) :
    Summable (fun z : γ ↦ (P[|Z ⁻¹' {z}]).real A * (P[|B]).real (Z ⁻¹' {z})) ∧
      (P[|B]).real A = ∑' z : γ, (P[|Z ⁻¹' {z}]).real A * (P[|B]).real (Z ⁻¹' {z}) := by
  have : IsProbabilityMeasure (P[|B]) := cond_isProbabilityMeasure hPB
  have henn := cond_apply_eq_tsum_cond_mul_of_countable hZ hA hB hCI
  have hne_top : ∀ z : γ, (P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z}) ≠ ∞ := fun z ↦
    ENNReal.mul_ne_top (by
      by_cases h0 : P (Z ⁻¹' {z}) = 0
      · simp [cond_eq_zero_of_meas_eq_zero h0]
      · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure h0
        exact measure_ne_top _ _) (measure_ne_top _ _)
  have htsum_ne_top : (∑' z : γ, (P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z})) ≠ ∞ := by
    rw [← henn]
    exact measure_ne_top (P[|B]) A
  have hsum : Summable (fun z : γ ↦ ((P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z})).toReal) :=
    ENNReal.summable_toReal htsum_ne_top
  have hmul_eq : (fun z : γ ↦ (P[|Z ⁻¹' {z}]).real A * (P[|B]).real (Z ⁻¹' {z})) =
      fun z : γ ↦ ((P[|Z ⁻¹' {z}]) A * (P[|B]) (Z ⁻¹' {z})).toReal := by
    ext z
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  refine ⟨hmul_eq ▸ hsum, ?_⟩
  rw [measureReal_def, henn, ENNReal.tsum_toReal_eq hne_top, ← hmul_eq]

end CountableConditioning

section CondIndepFunDisintegration

variable {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [MeasurableSpace γ]

/-- **Conditioned pushforward disintegration under conditional independence**: if `U : Ω → α` and
`V : Ω → β` are conditionally independent given `Z : Ω → γ` (`U ⟂ᵢ[Z, hZ; P] V`), then for every
measurable event `B : Set β`,
`(P[|V ⁻¹' B]).map U = condDistrib U Z P ∘ₘ (P[|V ⁻¹' B]).map Z`. -/
theorem cond_map_eq_condDistrib_comp_of_condIndepFun
    {U : Ω → α} {V : Ω → β} {Z : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z)
    (hCI : U ⟂ᵢ[Z, hZ; P] V) {B : Set β} (hB : MeasurableSet B) :
    (P[|V ⁻¹' B]).map U = condDistrib U Z P ∘ₘ (P[|V ⁻¹' B]).map Z := by
  ext A hA
  have hUA : MeasurableSet (U ⁻¹' A) := hU hA
  have hmapZ_meas : Measurable fun z : γ ↦ condDistrib U Z P z A :=
    Kernel.measurable_coe _ hA
  rw [Measure.map_apply hU hA, Measure.bind_apply hA (condDistrib U Z P).aemeasurable,
    lintegral_map hmapZ_meas hZ, ProbabilityTheory.cond, _root_.smul_apply, smul_eq_mul,
    lintegral_smul_measure, smul_eq_mul, Measure.restrict_apply hUA]
  congr 1
  have hCI' : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V inferInstance)
      hZ.comap_le P :=
    (condIndepFun_iff_condIndep _ _ U V P).mp hCI
  have hreal_inter : P.real (U ⁻¹' A ∩ V ⁻¹' B) =
      ∫ ω in V ⁻¹' B, P[(U ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Z inferInstance] ω ∂P :=
    measureReal_inter_eq_setIntegral_condExp_of_condIndep hZ.comap_le hU.comap_le hV.comap_le hCI'
      ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hint_cd : ∫ ω in V ⁻¹' B, (condDistrib U Z P (Z ω)).real A ∂P =
      P.real (U ⁻¹' A ∩ V ⁻¹' B) :=
    hreal_inter ▸ integral_congr_ae (ae_restrict_of_ae (condDistrib_ae_eq_condExp hZ hU hA))
  have hl_toReal : (∫⁻ ω in V ⁻¹' B, condDistrib U Z P (Z ω) A ∂P).toReal =
      ∫ ω in V ⁻¹' B, (condDistrib U Z P (Z ω)).real A ∂P := by
    simp_rw [measureReal_def]
    exact (integral_toReal (hmapZ_meas.comp hZ).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)).symm
  have hl_ne_top : (∫⁻ ω in V ⁻¹' B, condDistrib U Z P (Z ω) A ∂P) ≠ ∞ :=
    ne_of_lt (((lintegral_mono fun _ ↦ prob_le_one).trans
      (by simp [measure_mono (subset_univ _)])).trans_lt (measure_lt_top P univ))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) hl_ne_top).mp
    (by rw [hl_toReal, hint_cd, measureReal_def])

/-- **Conditional total-variation bound under conditional independence (`a.e.` version)**: if `U`
and `V` are conditionally independent given `Z` (`U ⟂ᵢ[Z, hZ; P] V`), `B : Set β` is measurable with
`P (V ⁻¹' B) ≠ 0`, `ν` is a probability measure on `α`, `0 ≤ δ`, and
`tvDist (condDistrib U Z P z) ν ≤ δ` for `(P[|V ⁻¹' B]).map Z`-almost every `z`, then
`tvDist ((P[|V ⁻¹' B]).map U) ν ≤ δ`. -/
theorem tvDist_cond_le_of_condIndep_of_ae_tvDist_le
    {U : Ω → α} {V : Ω → β} {Z : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z)
    (hCI : U ⟂ᵢ[Z, hZ; P] V) {B : Set β} (hB : MeasurableSet B) (hPB : P (V ⁻¹' B) ≠ 0)
    (ν : Measure α) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ᵐ z ∂((P[|V ⁻¹' B]).map Z), tvDist (condDistrib U Z P z) ν ≤ δ) :
    tvDist ((P[|V ⁻¹' B]).map U) ν ≤ δ := by
  have : IsProbabilityMeasure (P[|V ⁻¹' B]) := cond_isProbabilityMeasure hPB
  have : IsProbabilityMeasure ((P[|V ⁻¹' B]).map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [cond_map_eq_condDistrib_comp_of_condIndepFun hU hV hZ hCI hB]
  exact tvDist_comp_le_of_ae_tvDist_const_le (condDistrib U Z P) ((P[|V ⁻¹' B]).map Z) ν hδ htv

/-- **Conditional total-variation bound under conditional independence (pointwise version)**: if `U`
and `V` are conditionally independent given `Z` (`U ⟂ᵢ[Z, hZ; P] V`), `B : Set β` is measurable with
`P (V ⁻¹' B) ≠ 0`, `ν` is a probability measure on `α`, `0 ≤ δ`, and
`tvDist (condDistrib U Z P z) ν ≤ δ` for all `z : γ`, then
`tvDist ((P[|V ⁻¹' B]).map U) ν ≤ δ`. -/
theorem tvDist_cond_le_of_condIndep_of_forall_tvDist_le
    {U : Ω → α} {V : Ω → β} {Z : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z)
    (hCI : U ⟂ᵢ[Z, hZ; P] V) {B : Set β} (hB : MeasurableSet B) (hPB : P (V ⁻¹' B) ≠ 0)
    (ν : Measure α) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ∀ z : γ, tvDist (condDistrib U Z P z) ν ≤ δ) :
    tvDist ((P[|V ⁻¹' B]).map U) ν ≤ δ :=
  tvDist_cond_le_of_condIndep_of_ae_tvDist_le hU hV hZ hCI hB hPB ν hδ (Eventually.of_forall htv)

end CondIndepFunDisintegration

end CondIndepDecomposition

/-! ### 5. Time-Inhomogeneous Markov Kernel Composition & Dobrushin Decay -/

section InhomogeneousMarkov

variable {α : Type*} [MeasurableSpace α]

/-- **Time-inhomogeneous Markov kernel composition**: given one-step transition kernels
`κ : ℕ → Kernel α α` and time indices `a, b : ℕ`, `inhomogCompKernel κ a b` composes
`κ (b - 1) ∘ₖ ⋯ ∘ₖ κ a` when `a ≤ b` and equals `Kernel.id` when `b ≤ a`. -/
def inhomogCompKernel (κ : ℕ → Kernel α α) (a b : ℕ) : Kernel α α :=
  if h : b ≤ a then Kernel.id
  else @Nat.leRec a (fun _ _ ↦ Kernel α α) Kernel.id
    (fun t _ η ↦ κ t ∘ₖ η) b (Nat.le_of_not_ge h)

/-- Definitional unfolding of `inhomogCompKernel`. -/
theorem inhomogCompKernel_def (κ : ℕ → Kernel α α) (a b : ℕ) :
    inhomogCompKernel κ a b =
      if h : b ≤ a then Kernel.id
      else @Nat.leRec a (fun _ _ ↦ Kernel α α) Kernel.id
        (fun t _ η ↦ κ t ∘ₖ η) b (Nat.le_of_not_ge h) := rfl

/-- For `b ≤ a`, `inhomogCompKernel κ a b` equals the identity kernel `Kernel.id`. -/
theorem inhomogCompKernel_le (κ : ℕ → Kernel α α) {a b : ℕ} (hba : b ≤ a) :
    inhomogCompKernel κ a b = Kernel.id := by rw [inhomogCompKernel, dite_eq_left hba]

/-- At equal endpoints `b = a`, `inhomogCompKernel κ a a = Kernel.id`. -/
@[simp, grind =]
theorem inhomogCompKernel_self (κ : ℕ → Kernel α α) (a : ℕ) :
    inhomogCompKernel κ a a = Kernel.id := inhomogCompKernel_le κ le_rfl

private lemma inhomogCompKernel_eq_leRec (κ : ℕ → Kernel α α) {a b : ℕ} (hab : a ≤ b) :
    inhomogCompKernel κ a b =
      @Nat.leRec a (fun _ _ ↦ Kernel α α) Kernel.id (fun t _ η ↦ κ t ∘ₖ η) b hab := by
  obtain rfl | hlt := eq_or_lt_of_le hab
  · simp
  · rw [inhomogCompKernel, dite_eq_right (not_le.mpr hlt)]

/-- Right-step recursion for `inhomogCompKernel`: for `a ≤ b`,
`inhomogCompKernel κ a (b + 1) = κ b ∘ₖ inhomogCompKernel κ a b`. -/
theorem inhomogCompKernel_succ_right (κ : ℕ → Kernel α α) {a b : ℕ} (hab : a ≤ b) :
    inhomogCompKernel κ a (b + 1) = κ b ∘ₖ inhomogCompKernel κ a b := by
  rw [inhomogCompKernel_eq_leRec κ (Nat.le_succ_of_le hab),
    inhomogCompKernel_eq_leRec κ hab, Nat.leRec_succ]

/-- One-step evaluation `inhomogCompKernel κ a (a + 1) = κ a`. -/
@[simp, grind =]
theorem inhomogCompKernel_succ_self (κ : ℕ → Kernel α α) (a : ℕ) :
    inhomogCompKernel κ a (a + 1) = κ a := by
  rw [inhomogCompKernel_succ_right κ le_rfl, inhomogCompKernel_self, Kernel.comp_id]

/-- **Chapman–Kolmogorov composition law** for `inhomogCompKernel`: for `a ≤ b ≤ c`,
`inhomogCompKernel κ b c ∘ₖ inhomogCompKernel κ a b = inhomogCompKernel κ a c`. -/
theorem inhomogCompKernel_comp (κ : ℕ → Kernel α α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    inhomogCompKernel κ b c ∘ₖ inhomogCompKernel κ a b = inhomogCompKernel κ a c := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ k hbk ih =>
    rw [inhomogCompKernel_succ_right κ hbk, Kernel.comp_assoc, ih,
      ← inhomogCompKernel_succ_right κ (hab.trans hbk)]

/-- When every one-step kernel `κ n` is Markov, `inhomogCompKernel κ a b` is a Markov kernel. -/
instance instIsMarkovKernelInhomogCompKernel (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    (a b : ℕ) : IsMarkovKernel (inhomogCompKernel κ a b) := by
  obtain hab | hba := le_total a b
  · induction b, hab using Nat.le_induction with
    | base => rw [inhomogCompKernel_self]; infer_instance
    | succ k hak _ => rw [inhomogCompKernel_succ_right κ hak]; infer_instance
  · rw [inhomogCompKernel_le κ hba]; infer_instance

/-- **Dobrushin ergodic-coefficient bound for time-inhomogeneous compositions**: if every step `κ t`
for `a ≤ t < b` is Markov and satisfies `dobrushinCoeff (κ t) ≤ ρ` (`0 ≤ ρ`), then
`dobrushinCoeff (inhomogCompKernel κ a b) ≤ ρ ^ (b - a)`. -/
theorem dobrushinCoeff_inhomogCompKernel_le (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t, a ≤ t → t < b → dobrushinCoeff (κ t) ≤ ρ) :
    dobrushinCoeff (inhomogCompKernel κ a b) ≤ ρ ^ (b - a) := by
  obtain hab | hba := le_total a b
  · induction b, hab using Nat.le_induction with
    | base =>
      rw [Nat.sub_self, pow_zero, inhomogCompKernel_self]
      exact dobrushinCoeff_le_one Kernel.id
    | succ k hak ih =>
      have hk_sub : k + 1 - a = (k - a) + 1 := Nat.succ_sub hak
      rw [hk_sub, pow_succ, inhomogCompKernel_succ_right κ hak]
      have hih : dobrushinCoeff (inhomogCompKernel κ a k) ≤ ρ ^ (k - a) :=
        ih fun t hat htk ↦ hstep t hat (Nat.lt_succ_of_lt htk)
      have hk_le : dobrushinCoeff (κ k) ≤ ρ := hstep k hak (Nat.lt_succ_self k)
      calc
        dobrushinCoeff (κ k ∘ₖ inhomogCompKernel κ a k)
          ≤ dobrushinCoeff (inhomogCompKernel κ a k) * dobrushinCoeff (κ k) :=
          dobrushinCoeff_comp_le (inhomogCompKernel κ a k) (κ k)
        _ ≤ ρ ^ (k - a) * ρ :=
          mul_le_mul hih hk_le (dobrushinCoeff_nonneg _) (pow_nonneg hρ _)
  · rw [Nat.sub_eq_zero_of_le hba, pow_zero, inhomogCompKernel_le κ hba]
    exact dobrushinCoeff_le_one Kernel.id

/-- **Exponential total-variation contraction for time-inhomogeneous Markov chains**: if every step
`κ t` (`a ≤ t < b`) satisfies `dobrushinCoeff (κ t) ≤ ρ` (`0 ≤ ρ`), then for any probability
measures `μ₁, μ₂` on `α`,
`tvDist (inhomogCompKernel κ a b ∘ₘ μ₁) (inhomogCompKernel κ a b ∘ₘ μ₂) ≤`
`ρ ^ (b - a) * tvDist μ₁ μ₂`. -/
theorem tvDist_inhomogCompKernel_comp_le (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t, a ≤ t → t < b → dobrushinCoeff (κ t) ≤ ρ)
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist (inhomogCompKernel κ a b ∘ₘ μ₁) (inhomogCompKernel κ a b ∘ₘ μ₂) ≤
      ρ ^ (b - a) * tvDist μ₁ μ₂ :=
  (tvDist_comp_le_mul_dobrushinCoeff (inhomogCompKernel κ a b) (by simp [measure_univ])).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_inhomogCompKernel_le κ hρ hstep) tvDist_nonneg)

/-- **Pointwise state-pair total-variation bound for time-inhomogeneous Markov chains**: under the
hypotheses of `tvDist_inhomogCompKernel_comp_le`, for any initial states `s₁, s₂ : α`,
`tvDist (inhomogCompKernel κ a b s₁) (inhomogCompKernel κ a b s₂) ≤ 2 * ρ ^ (b - a)`. -/
theorem tvDist_inhomogCompKernel_apply_le (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ t, a ≤ t → t < b → dobrushinCoeff (κ t) ≤ ρ) (s₁ s₂ : α) :
    tvDist (inhomogCompKernel κ a b s₁) (inhomogCompKernel κ a b s₂) ≤ 2 * ρ ^ (b - a) :=
  (tvDist_le_two_mul_dobrushinCoeff (inhomogCompKernel κ a b) s₁ s₂).trans
    (mul_le_mul_of_nonneg_left (dobrushinCoeff_inhomogCompKernel_le κ hρ hstep) zero_le_two)

end InhomogeneousMarkov

/-! ### 6. Concrete Sharpness and Contraction Witnesses -/

section Witnesses

/-- **Symmetric Rademacher covariance sharpness witness on `Bool`**: for the uniform measure `P` on
`Bool`, `U = V = id`, and `g = h = (fun b ↦ if b then 1 else -1)`, one has `|g| ≤ 1`,
`∫ |h (V ω)| ∂P = 1`, `tvDist (condDistrib U V P (V ω)) (P.map U) = 1` a.e., and
`|cov[g ∘ U, h ∘ V; P]| = 1`, attaining exact equality in
`abs_covariance_comp_le_of_ae_tvDist_condDistrib_le` (`1 = 1 * 1 * 1`) while strictly refuting the
factor-`1/2`-dropped normalized formula `M * (tvDist / 2) * ∫ |h| = 1 / 2 < 1`. -/
theorem exists_bool_rademacher_tvCovariance_sharpness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (U V : Bool → Bool) (g h : Bool → ℝ),
      Measurable U ∧ Measurable V ∧ Measurable g ∧ Measurable h ∧
      (∀ b, |g b| ≤ 1) ∧ Integrable (fun ω ↦ h (V ω)) P ∧
      (∀ᵐ ω ∂P, tvDist (condDistrib U V P (V ω)) (P.map U) = 1) ∧
      ∫ ω, |h (V ω)| ∂P = 1 ∧
      |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| = 1 ∧
      (1 : ℝ) * (1 / 2 : ℝ) * (∫ ω, |h (V ω)| ∂P) <
        |cov[fun ω ↦ g (U ω), fun ω ↦ h (V ω); P]| := by
  let p : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) <| by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let P : Measure Bool := p.toMeasure
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hint (f : Bool → ℝ) : ∫ b, f b ∂P = (f true + f false) / 2 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      smul_eq_mul]; ring
  have hsingleton (b : Bool) : P.real {b} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton b)]; simp [p]
  have hgbdd : ∀ b, |g b| ≤ 1 := fun b ↦ by cases b <;> norm_num [g]
  have hg_int : Integrable g P := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    1 (Eventually.of_forall fun b ↦ by simpa [Real.norm_eq_abs] using hgbdd b)
  have habs_int : ∫ ω, |g ω| ∂P = 1 := by rw [hint]; norm_num [g]
  have hcov : |cov[g, g; P]| = 1 := by
    rw [covariance_eq_sub_of_bdd_left Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall hgbdd) hg_int, hint, hint]; norm_num [g]
  have hcd : ∀ᵐ ω ∂P, tvDist (condDistrib id id P ω) (P.map id) = 1 := by
    have hae_id : condDistrib (id : Bool → Bool) id P =ᵐ[P.map id] Kernel.id :=
      condDistrib_self aemeasurable_id
    rw [Measure.map_id] at hae_id
    filter_upwards [hae_id] with b hb
    rw [Measure.map_id, hb, Kernel.id_apply, tvDist_dirac_left, hsingleton b]; norm_num
  refine ⟨P, inferInstance, id, id, g, g, measurable_id, measurable_id, Measurable.of_discrete,
    Measurable.of_discrete, hgbdd, hg_int, hcd, by simpa using habs_int, by simpa using hcov, ?_⟩
  change (1 : ℝ) * (1 / 2 : ℝ) * (∫ ω, |g ω| ∂P) < |cov[g, g; P]|
  rw [habs_int, hcov]; norm_num

/-- **Time-inhomogeneous 2-state Markov contraction witness on `Bool`**: defining
`κ t := resetMixtureKernel (1 / 2) (Measure.dirac (t % 2 == 1))` gives a genuinely
time-inhomogeneous family (`κ 0 ≠ κ 1`) of Markov kernels on `Bool` with uniform Dobrushin
coefficient `dobrushinCoeff (κ t) = 1 / 2` and exponential total-variation contraction
`tvDist (inhomogCompKernel κ 0 n ∘ₘ μ₁) (inhomogCompKernel κ 0 n ∘ₘ μ₂) ≤`
`(1 / 2) ^ n * tvDist μ₁ μ₂`, attaining exact one-step contraction
`tvDist (κ 0 true) (κ 0 false) = 1 < 2 = tvDist δ_true δ_false`. -/
theorem exists_bool_inhomog_markov_tvDist_contraction :
    ∃ κ : ℕ → Kernel Bool Bool,
      (∀ t, IsMarkovKernel (κ t)) ∧
      κ 0 ≠ κ 1 ∧
      (∀ t, dobrushinCoeff (κ t) = 1 / 2) ∧
      (∀ (n : ℕ) (μ₁ μ₂ : Measure Bool) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        tvDist (inhomogCompKernel κ 0 n ∘ₘ μ₁) (inhomogCompKernel κ 0 n ∘ₘ μ₂) ≤
          (1 / 2 : ℝ) ^ n * tvDist μ₁ μ₂) ∧
      tvDist (inhomogCompKernel κ 0 1 true) (inhomogCompKernel κ 0 1 false) = 1 ∧
      tvDist (Measure.dirac true) (Measure.dirac false) = 2 := by
  let κ : ℕ → Kernel Bool Bool :=
    fun t ↦ resetMixtureKernel (1 / 2) (Measure.dirac (t % 2 == 1))
  have hmarkov : ∀ t, IsMarkovKernel (κ t) := fun t ↦
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  have hdob : ∀ t, dobrushinCoeff (κ t) = 1 / 2 := fun t ↦ by
    simpa [κ] using
      (dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1 / 2) (by norm_num) (by norm_num)
        (Measure.dirac (t % 2 == 1))).trans (by norm_num)
  have hne : κ 0 ≠ κ 1 := by
    intro heq
    have hval := congrArg (fun η : Kernel Bool Bool ↦ η true {false}) heq
    have h0 : κ 0 true {false} = ENNReal.ofReal (1 / 2) := by
      change resetMixtureKernel (1 / 2) (Measure.dirac false) true {false} = ENNReal.ofReal (1 / 2)
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)]
    have h1 : κ 1 true {false} = 0 := by
      change resetMixtureKernel (1 / 2) (Measure.dirac true) true {false} = 0
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)]
    rw [h0, h1] at hval
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne' hval
  have hdirac_tv : tvDist (Measure.dirac true) (Measure.dirac false) = 2 := by
    rw [tvDist_dirac_left, measureReal_def,
      Measure.dirac_apply' false (MeasurableSet.singleton true)]; simp
  have hone_step : tvDist (inhomogCompKernel κ 0 1 true) (inhomogCompKernel κ 0 1 false) = 1 := by
    rw [inhomogCompKernel_succ_self]
    have hkf : κ 0 false = Measure.dirac false := by
      ext B _
      change resetMixtureKernel (1 / 2) (Measure.dirac false) false B = Measure.dirac false B
      rw [resetMixtureKernel_apply', ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hkt_f : (κ 0 true).real {false} = 1 / 2 := by
      rw [measureReal_def]
      change (resetMixtureKernel (1 / 2) (Measure.dirac false) true {false}).toReal = 1 / 2
      rw [resetMixtureKernel_apply', Measure.dirac_apply' true (MeasurableSet.singleton false),
        Measure.dirac_apply' false (MeasurableSet.singleton false)]; simp
    rw [hkf, tvDist_comm, tvDist_dirac_left, hkt_f]; norm_num
  refine ⟨κ, hmarkov, hne, hdob, fun n μ₁ μ₂ _ _ ↦ tvDist_inhomogCompKernel_comp_le κ
    (by norm_num) (fun t _ _ ↦ (hdob t).le) μ₁ μ₂, hone_step, hdirac_tv⟩

end Witnesses

end ProbabilityTheory
