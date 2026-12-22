module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential-Weights Updates and Entropic Mirror Descent

This module develops bounded-range uncentered cumulant generating function (Hoeffding) bounds,
signed exponential-weights updates `expWeightsUpdate P η h = P.tilted (fun x ↦ -η * h x)`,
the exact entropic mirror-descent variational identity and unique minimization characterization
for relative entropy `InformationTheory.klDiv`, one-step Kullback–Leibler potential-drop
inequalities, sequential and selective multi-step replay density representations, telescoping
regret and weighted mistake-count bounds, and sharp two-point witnesses on general nontrivial
measurable spaces.

## Main declarations

* Bounded-range uncentered MGF and CGF bounds:
  `InformationTheory.integrable_exp_mul_of_ae_abs_le`,
  `InformationTheory.integral_exp_mul_pos_of_mem_Icc`,
  `InformationTheory.integral_exp_mul_pos_of_ae_abs_le`,
  `InformationTheory.integral_exp_mul_le_of_mem_Icc`,
  `InformationTheory.log_integral_exp_mul_le_of_mem_Icc`,
  `InformationTheory.integral_exp_mul_le_of_ae_abs_le`,
  `InformationTheory.log_integral_exp_mul_le_of_ae_abs_le`.
* Exponential-weights update and API:
  `InformationTheory.expWeightsUpdate`,
  `InformationTheory.expWeightsUpdate_def`,
  `InformationTheory.expWeightsUpdate_zero_measure`,
  `InformationTheory.expWeightsUpdate_zero_step`,
  `InformationTheory.expWeightsUpdate_zero_loss`,
  `InformationTheory.expWeightsUpdate_const`,
  `InformationTheory.expWeightsUpdate_congr`,
  `InformationTheory.expWeightsUpdate_absolutelyContinuous`,
  `InformationTheory.absolutelyContinuous_expWeightsUpdate`,
  `InformationTheory.absolutelyContinuous_expWeightsUpdate_of_ae_abs_le`,
  `InformationTheory.isProbabilityMeasure_expWeightsUpdate`,
  `InformationTheory.isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le`,
  `InformationTheory.expWeightsUpdate_expWeightsUpdate`,
  `InformationTheory.integral_expWeightsUpdate`,
  `InformationTheory.klDiv_expWeightsUpdate_ne_top_iff`,
  `InformationTheory.klDiv_expWeightsUpdate_self_ne_top`.
* Exact entropic mirror-descent variational identity and unique minimizer:
  `InformationTheory.mirror_descent_variational_eq`,
  `InformationTheory.neg_log_integral_exp_le_mirror_descent_obj`,
  `InformationTheory.mirror_descent_obj_expWeightsUpdate`,
  `InformationTheory.mirror_descent_obj_eq_iff`,
  `InformationTheory.existsUnique_mirror_descent_minimizer`.
* One-step entropic mirror-descent drop:
  `InformationTheory.toReal_klDiv_expWeightsUpdate_sub_le_of_mem_Icc`,
  `InformationTheory.toReal_klDiv_expWeightsUpdate_sub_le_of_ae_abs_le`,
  `InformationTheory.le_toReal_klDiv_sub_expWeightsUpdate_of_ae_abs_le`,
  `InformationTheory.toReal_klDiv_expWeightsUpdate_sub_le_of_gap`,
  `InformationTheory.le_toReal_klDiv_sub_expWeightsUpdate_of_gap`.
* Sequential multi-step replay, selective updates, and telescoping regret bounds:
  `InformationTheory.expWeightsReplay`,
  `InformationTheory.expWeightsReplay_def`,
  `InformationTheory.expWeightsReplay_nil`,
  `InformationTheory.expWeightsReplay_cons`,
  `InformationTheory.expWeightsReplay_append`,
  `InformationTheory.expWeightsReplay_concat`,
  `InformationTheory.expWeightsReplay_eq_expWeightsUpdate_sum`,
  `InformationTheory.isProbabilityMeasure_expWeightsReplay`,
  `InformationTheory.klDiv_expWeightsReplay_ne_top_iff`,
  `InformationTheory.expWeightsSeq`,
  `InformationTheory.expWeightsSeq_zero`,
  `InformationTheory.expWeightsSeq_succ`,
  `InformationTheory.expWeightsSeq_eq_expWeightsReplay`,
  `InformationTheory.expWeightsSeq_eq_expWeightsUpdate_sum`,
  `InformationTheory.isProbabilityMeasure_expWeightsSeq`,
  `InformationTheory.klDiv_expWeightsSeq_ne_top_iff`,
  `InformationTheory.sum_toReal_klDiv_sub_eq`,
  `InformationTheory.sum_toReal_klDiv_sub_le`,
  `InformationTheory.sum_mul_integral_sub_le_klDiv_add_sum_sq`,
  `InformationTheory.sum_mul_integral_sub_le_klDiv_add_mul_sq`,
  `InformationTheory.sum_fin_mul_integral_sub_le_klDiv_add_mul_sq`,
  `InformationTheory.sum_weighted_drop_le_toReal_klDiv_sub`,
  `InformationTheory.sum_weighted_drop_le_toReal_klDiv`,
  `InformationTheory.card_mul_drop_le_toReal_klDiv`,
  `InformationTheory.selective_expWeights_eq_expWeightsUpdate_sum_filter`,
  `InformationTheory.selective_expWeights_eq_expWeightsUpdate_sum`,
  `InformationTheory.selective_expWeights_isProbabilityMeasure`,
  `InformationTheory.selective_expWeights_klDiv_ne_top`,
  `InformationTheory.selective_expWeights_weighted_drop_le`.
* Non-vacuity and sharpness witnesses:
  `InformationTheory.exists_cgf_gt_of_lt_half`,
  `InformationTheory.exists_strict_mirror_descent_drop`.

## References

* Lukasz Stettner, *Stability of long run functionals with respect to stationary Markov
  controls*, arXiv:2412.00587 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Bounded-range uncentered MGF and CGF bounds -/

section BoundedCGF

variable {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ}

private lemma integrable_of_ae_abs_le [IsFiniteMeasure P] (hX : AEMeasurable X P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |X x| ≤ M) : Integrable X P :=
  Integrable.of_mem_Icc (-M) M hX (hM.mono fun _ hx ↦ abs_le.mp hx)

/-- If `X` is `P`-a.e. measurable and satisfies `|X x| ≤ M` `P`-a.e. under a finite measure `P`,
then `x ↦ exp (v * X x)` is `P`-integrable for every `v : ℝ`. -/
theorem integrable_exp_mul_of_ae_abs_le [IsFiniteMeasure P] (hX : AEMeasurable X P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |X x| ≤ M) (v : ℝ) : Integrable (fun x ↦ exp (v * X x)) P :=
  integrable_exp_mul_of_mem_Icc hX (hM.mono fun _ hx ↦ abs_le.mp hx)

/-- Under a nonzero finite measure `P`, the moment generating integral `∫ exp (v * X) ∂P` of a
`P`-a.e. `[a, b]`-valued measurable function is strictly positive for every `v : ℝ`. -/
theorem integral_exp_mul_pos_of_mem_Icc [IsFiniteMeasure P] [NeZero P] {a b : ℝ}
    (hX : AEMeasurable X P) (hIcc : ∀ᵐ x ∂P, X x ∈ Icc a b) (v : ℝ) :
    0 < ∫ x, exp (v * X x) ∂P :=
  integral_exp_pos (integrable_exp_mul_of_mem_Icc hX hIcc)

/-- Under a nonzero finite measure `P`, the moment generating integral `∫ exp (v * X) ∂P` of a
`P`-a.e. `M`-bounded measurable function is strictly positive for every `v : ℝ`. -/
theorem integral_exp_mul_pos_of_ae_abs_le [IsFiniteMeasure P] [NeZero P]
    (hX : AEMeasurable X P) {M : ℝ} (hM : ∀ᵐ x ∂P, |X x| ≤ M) (v : ℝ) :
    0 < ∫ x, exp (v * X x) ∂P :=
  integral_exp_pos (integrable_exp_mul_of_ae_abs_le hX hM v)

/-- **Uncentered Hoeffding MGF bound**: if `P` is a probability measure and `X` is `P`-a.e.
measurable with `X x ∈ [a, b]` `P`-a.e., then for every `v : ℝ`,
`∫ x, exp (v * X x) ∂P ≤ exp (v * ∫ x, X x ∂P + v ^ 2 * (b - a) ^ 2 / 8)`. -/
theorem integral_exp_mul_le_of_mem_Icc [IsProbabilityMeasure P] {a b : ℝ}
    (hX : AEMeasurable X P) (hIcc : ∀ᵐ x ∂P, X x ∈ Icc a b) (v : ℝ) :
    ∫ x, exp (v * X x) ∂P ≤ exp (v * ∫ x, X x ∂P + v ^ 2 * (b - a) ^ 2 / 8) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc hX hIcc
  have hmgf := hsub.mgf_le v
  have hfactor :
      mgf (fun x ↦ X x - ∫ y, X y ∂P) P v =
        (∫ x, exp (v * X x) ∂P) * exp (-(v * ∫ y, X y ∂P)) := by
    rw [mgf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← exp_add]
    congr 1
    ring
  rw [hfactor] at hmgf
  have hmul := mul_le_mul_of_nonneg_right hmgf (exp_pos (v * ∫ y, X y ∂P)).le
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, ← exp_add] at hmul
  refine hmul.trans_eq ?_
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  have hab : (|b - a| / 2) ^ 2 = (b - a) ^ 2 / 4 := by
    rw [div_pow, sq_abs]
    norm_num
  rw [hab]
  ring

/-- **Uncentered Hoeffding CGF bound**: if `P` is a probability measure and `X` is `P`-a.e.
measurable with `X x ∈ [a, b]` `P`-a.e., then for every `v : ℝ`,
`log (∫ x, exp (v * X x) ∂P) ≤ v * ∫ x, X x ∂P + v ^ 2 * (b - a) ^ 2 / 8`. -/
theorem log_integral_exp_mul_le_of_mem_Icc [IsProbabilityMeasure P] {a b : ℝ}
    (hX : AEMeasurable X P) (hIcc : ∀ᵐ x ∂P, X x ∈ Icc a b) (v : ℝ) :
    log (∫ x, exp (v * X x) ∂P) ≤ v * ∫ x, X x ∂P + v ^ 2 * (b - a) ^ 2 / 8 := by
  rw [log_le_iff_le_exp (integral_exp_mul_pos_of_mem_Icc hX hIcc v)]
  exact integral_exp_mul_le_of_mem_Icc hX hIcc v

/-- **Symmetric uncentered Hoeffding MGF bound**: if `P` is a probability measure and `X` is
`P`-a.e. measurable with `|X x| ≤ M` `P`-a.e., then for every `v : ℝ`,
`∫ x, exp (v * X x) ∂P ≤ exp (v * ∫ x, X x ∂P + v ^ 2 * M ^ 2 / 2)`. -/
theorem integral_exp_mul_le_of_ae_abs_le [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {M : ℝ} (hM : ∀ᵐ x ∂P, |X x| ≤ M) (v : ℝ) :
    ∫ x, exp (v * X x) ∂P ≤ exp (v * ∫ x, X x ∂P + v ^ 2 * M ^ 2 / 2) := by
  have h := integral_exp_mul_le_of_mem_Icc hX (hM.mono fun _ hx ↦ abs_le.mp hx) v
  refine h.trans_eq ?_
  congr 1
  ring

/-- **Symmetric uncentered Hoeffding CGF bound**: if `P` is a probability measure and `X` is
`P`-a.e. measurable with `|X x| ≤ M` `P`-a.e., then for every `v : ℝ`,
`log (∫ x, exp (v * X x) ∂P) ≤ v * ∫ x, X x ∂P + v ^ 2 * M ^ 2 / 2`. -/
theorem log_integral_exp_mul_le_of_ae_abs_le [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {M : ℝ} (hM : ∀ᵐ x ∂P, |X x| ≤ M) (v : ℝ) :
    log (∫ x, exp (v * X x) ∂P) ≤ v * ∫ x, X x ∂P + v ^ 2 * M ^ 2 / 2 := by
  rw [log_le_iff_le_exp (integral_exp_mul_pos_of_ae_abs_le hX hM v)]
  exact integral_exp_mul_le_of_ae_abs_le hX hM v

end BoundedCGF

/-! ### General signed exponential tilting and change of reference -/

section SignedTilted

variable {α : Type*} [MeasurableSpace α] {P R : Measure α} {f : α → ℝ}

private lemma klDiv_tilted_right_ne_top_iff [IsFiniteMeasure R] [IsProbabilityMeasure P]
    (hexp : Integrable (fun x ↦ exp (f x)) P) (hfR : R ≪ P → Integrable f R) :
    klDiv R (P.tilted f) ≠ ∞ ↔ klDiv R P ≠ ∞ := by
  rw [klDiv_ne_top_iff, klDiv_ne_top_iff]
  refine ⟨fun ⟨hRt, hllr'⟩ ↦ ?_, fun ⟨hRP, hllr⟩ ↦
    ⟨hRP.trans (absolutelyContinuous_tilted hexp),
      integrable_llr_tilted_right hRP (hfR hRP) hllr hexp⟩⟩
  have hRP : R ≪ P := hRt.trans (tilted_absolutelyContinuous P f)
  have h_eq : llr R P =ᵐ[R] fun x ↦ llr R (P.tilted f) x + f x - log (∫ z, exp (f z) ∂P) :=
    (llr_tilted_right hRP hexp).mono fun _ hx ↦ by linarith
  exact ⟨hRP, (integrable_congr h_eq).mpr ((hllr'.add (hfR hRP)).sub (integrable_const _))⟩

private lemma klDiv_tilted_left_ne_top [IsProbabilityMeasure P]
    (hexp : Integrable (fun x ↦ exp (f x)) P) (hf_int : Integrable f (P.tilted f)) :
    klDiv (P.tilted f) P ≠ ∞ := by
  have : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hexp
  have hac : P.tilted f ≪ P := tilted_absolutelyContinuous P f
  exact klDiv_ne_top hac ((integrable_congr (hac.ae_le (log_rnDeriv_tilted_left_self hexp))).mpr
    (hf_int.sub (integrable_const _)))

private lemma toReal_klDiv_tilted_right [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (hfR : Integrable f R) (hexp : Integrable (fun x ↦ exp (f x)) P) (hkl : klDiv R P ≠ ∞) :
    (klDiv R (P.tilted f)).toReal =
      (klDiv R P).toReal - ∫ x, f x ∂R + log (∫ x, exp (f x) ∂P) := by
  obtain ⟨hRP, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hexp
  have hRt : R ≪ P.tilted f := hRP.trans (absolutelyContinuous_tilted hexp)
  rw [toReal_klDiv_of_measure_eq hRt (by simp), toReal_klDiv_of_measure_eq hRP (by simp)]
  exact integral_llr_tilted_right hRP hfR hexp hllr

end SignedTilted

/-! ### Signed exponential-weights update and variational characterization -/

section ExpWeightsUpdate

variable {α : Type*} [MeasurableSpace α]

/-- The **exponential-weights update** (entropic mirror-descent step) of a measure `P` with step
size `η : ℝ` and loss function `h : α → ℝ`, defined as the exponentially tilted measure
`P.tilted (fun x ↦ -η * h x)` with Radon–Nikodym density proportional to `exp (-η * h x)` with
respect to `P`. -/
noncomputable def expWeightsUpdate (P : Measure α) (η : ℝ) (h : α → ℝ) : Measure α :=
  P.tilted (fun x ↦ -η * h x)

/-- Definitional unfolding of `InformationTheory.expWeightsUpdate` in terms of `Measure.tilted`. -/
theorem expWeightsUpdate_def (P : Measure α) (η : ℝ) (h : α → ℝ) :
    expWeightsUpdate P η h = P.tilted (fun x ↦ -η * h x) := by rfl

@[simp, grind =]
theorem expWeightsUpdate_zero_measure (η : ℝ) (h : α → ℝ) :
    expWeightsUpdate (0 : Measure α) η h = 0 := by
  simp [expWeightsUpdate_def]

@[simp, grind =]
theorem expWeightsUpdate_zero_step (P : Measure α) [IsProbabilityMeasure P] (h : α → ℝ) :
    expWeightsUpdate P 0 h = P := by
  simp [expWeightsUpdate_def]

@[simp, grind =]
theorem expWeightsUpdate_zero_loss (P : Measure α) [IsProbabilityMeasure P] (η : ℝ) :
    expWeightsUpdate P η 0 = P := by
  simp [expWeightsUpdate_def]

@[simp]
theorem expWeightsUpdate_const (P : Measure α) [IsProbabilityMeasure P] (η c : ℝ) :
    expWeightsUpdate P η (fun _ ↦ c) = P := by
  rw [expWeightsUpdate_def]
  exact tilted_const P (-η * c)

/-- Congruence of `expWeightsUpdate` under `P`-a.e. equality of loss functions. -/
theorem expWeightsUpdate_congr {P : Measure α} {η : ℝ} {h₁ h₂ : α → ℝ} (h : h₁ =ᵐ[P] h₂) :
    expWeightsUpdate P η h₁ = expWeightsUpdate P η h₂ := by
  rw [expWeightsUpdate_def, expWeightsUpdate_def]
  refine tilted_congr ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- Every exponential-weights update is absolutely continuous with respect to `P`. -/
theorem expWeightsUpdate_absolutelyContinuous (P : Measure α) (η : ℝ) (h : α → ℝ) :
    expWeightsUpdate P η h ≪ P :=
  tilted_absolutelyContinuous P _

/-- Conversely, `P` is absolutely continuous with respect to `expWeightsUpdate P η h` whenever
`x ↦ exp (-η * h x)` is `P`-integrable. -/
theorem absolutelyContinuous_expWeightsUpdate {P : Measure α} {η : ℝ} {h : α → ℝ}
    (hexp : Integrable (fun x ↦ exp (-η * h x)) P) : P ≪ expWeightsUpdate P η h :=
  absolutelyContinuous_tilted hexp

/-- For a finite measure `P` and `P`-a.e. bounded measurable loss `h`, `P` is absolutely
continuous with respect to `expWeightsUpdate P η h`. -/
theorem absolutelyContinuous_expWeightsUpdate_of_ae_abs_le {P : Measure α} [IsFiniteMeasure P]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    P ≪ expWeightsUpdate P η h :=
  absolutelyContinuous_expWeightsUpdate (integrable_exp_mul_of_ae_abs_le hh hM (-η))

/-- `expWeightsUpdate P η h` is a probability measure whenever `P ≠ 0` and
`x ↦ exp (-η * h x)` is `P`-integrable. -/
theorem isProbabilityMeasure_expWeightsUpdate {P : Measure α} [NeZero P] {η : ℝ} {h : α → ℝ}
    (hexp : Integrable (fun x ↦ exp (-η * h x)) P) :
    IsProbabilityMeasure (expWeightsUpdate P η h) :=
  isProbabilityMeasure_tilted hexp

/-- For a probability measure `P` and `P`-a.e. bounded measurable loss `h`,
`expWeightsUpdate P η h` is a probability measure for every `η : ℝ`. -/
theorem isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le {P : Measure α}
    [IsProbabilityMeasure P] {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    IsProbabilityMeasure (expWeightsUpdate P η h) :=
  isProbabilityMeasure_expWeightsUpdate (integrable_exp_mul_of_ae_abs_le hh hM (-η))

/-- Composing two exponential-weights updates with the same step size `η` equals a single
exponential-weights update with the summed loss `h₁ + h₂`. -/
theorem expWeightsUpdate_expWeightsUpdate {P : Measure α} {η : ℝ} {h₁ h₂ : α → ℝ}
    (hexp : Integrable (fun x ↦ exp (-η * h₁ x)) P) :
    expWeightsUpdate (expWeightsUpdate P η h₁) η h₂ =
      expWeightsUpdate P η (fun x ↦ h₁ x + h₂ x) := by
  rw [expWeightsUpdate_def, expWeightsUpdate_def, expWeightsUpdate_def, tilted_tilted hexp]
  congr 1 with x
  simp only [Pi.add_apply]
  ring

/-- Integration against `expWeightsUpdate P η h` reweights by `exp (-η * h x) / Z`. -/
theorem integral_expWeightsUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure α) (η : ℝ) (h : α → ℝ) (g : α → E) :
    ∫ x, g x ∂(expWeightsUpdate P η h) =
      ∫ x, (exp (-η * h x) / ∫ y, exp (-η * h y) ∂P) • g x ∂P :=
  integral_tilted (fun x ↦ -η * h x) g

/-- For a `P`-a.e. bounded measurable loss `h` and any finite measure `R`, finiteness of
`klDiv R (expWeightsUpdate P η h)` is equivalent to finiteness of `klDiv R P`. -/
theorem klDiv_expWeightsUpdate_ne_top_iff {P R : Measure α} [IsFiniteMeasure R]
    [IsProbabilityMeasure P] {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    klDiv R (expWeightsUpdate P η h) ≠ ∞ ↔ klDiv R P ≠ ∞ :=
  klDiv_tilted_right_ne_top_iff (integrable_exp_mul_of_ae_abs_le hh hM (-η)) fun hRP ↦
    (integrable_of_ae_abs_le (hh.mono_ac hRP) (hRP.ae_le hM)).const_mul (-η)

/-- For a `P`-a.e. bounded measurable loss `h`, the relative entropy of `expWeightsUpdate P η h`
with respect to `P` is finite. -/
theorem klDiv_expWeightsUpdate_self_ne_top {P : Measure α} [IsProbabilityMeasure P]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    klDiv (expWeightsUpdate P η h) P ≠ ∞ := by
  have hexp : Integrable (fun x ↦ exp (-η * h x)) P :=
    integrable_exp_mul_of_ae_abs_le hh hM (-η)
  have : IsProbabilityMeasure (expWeightsUpdate P η h) :=
    isProbabilityMeasure_expWeightsUpdate hexp
  have hac : expWeightsUpdate P η h ≪ P := expWeightsUpdate_absolutelyContinuous P η h
  rw [expWeightsUpdate_def]
  exact klDiv_tilted_left_ne_top hexp
    ((integrable_of_ae_abs_le (hh.mono_ac hac) (hac.ae_le hM)).const_mul (-η))

/-- **Exact entropic mirror-descent variational identity**: for probability measures `P` and `R`
with `klDiv R P ≠ ∞`, a `P`-a.e. bounded measurable loss `h`, and any `η : ℝ`,
`η * ∫ h ∂R + (klDiv R P).toReal = (klDiv R (expWeightsUpdate P η h)).toReal - log Z`, where
`Z = ∫ exp (-η * h) ∂P`. -/
theorem mirror_descent_variational_eq {P R : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |h x| ≤ M) (hkl : klDiv R P ≠ ∞) (η : ℝ) :
    η * ∫ x, h x ∂R + (klDiv R P).toReal =
      (klDiv R (expWeightsUpdate P η h)).toReal - log (∫ x, exp (-η * h x) ∂P) := by
  have hRP : R ≪ P := (klDiv_ne_top_iff.mp hkl).1
  have hhR : Integrable h R := integrable_of_ae_abs_le (hh.mono_ac hRP) (hRP.ae_le hM)
  have hexp : Integrable (fun x ↦ exp (-η * h x)) P :=
    integrable_exp_mul_of_ae_abs_le hh hM (-η)
  have hid := toReal_klDiv_tilted_right (f := fun x ↦ -η * h x) (hhR.const_mul (-η)) hexp hkl
  rw [integral_const_mul] at hid
  rw [expWeightsUpdate_def, hid]
  ring

/-- **Entropic mirror-descent variational lower bound**: the log-partition free energy
`-log (∫ exp (-η * h) ∂P)` lower-bounds `η * ∫ h ∂R + (klDiv R P).toReal` over all probability
measures `R` with `klDiv R P ≠ ∞`. -/
theorem neg_log_integral_exp_le_mirror_descent_obj {P R : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |h x| ≤ M) (hkl : klDiv R P ≠ ∞) (η : ℝ) :
    -log (∫ x, exp (-η * h x) ∂P) ≤ η * ∫ x, h x ∂R + (klDiv R P).toReal := by
  rw [mirror_descent_variational_eq hh hM hkl η]
  linarith [ENNReal.toReal_nonneg (a := klDiv R (expWeightsUpdate P η h))]

/-- The exponential-weights update attains the mirror-descent variational minimum
`-log (∫ exp (-η * h) ∂P)`. -/
theorem mirror_descent_obj_expWeightsUpdate {P : Measure α} [IsProbabilityMeasure P]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    η * ∫ x, h x ∂(expWeightsUpdate P η h) + (klDiv (expWeightsUpdate P η h) P).toReal =
      -log (∫ x, exp (-η * h x) ∂P) := by
  have : IsProbabilityMeasure (expWeightsUpdate P η h) :=
    isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hh hM η
  have hkl : klDiv (expWeightsUpdate P η h) P ≠ ∞ :=
    klDiv_expWeightsUpdate_self_ne_top hh hM η
  rw [mirror_descent_variational_eq hh hM hkl η, klDiv_self, ENNReal.toReal_zero, zero_sub]

/-- **Uniqueness characterization of the mirror-descent minimizer**: among probability measures `R`
with `klDiv R P ≠ ∞`, the objective `η * ∫ h ∂R + (klDiv R P).toReal` equals
`-log (∫ exp (-η * h) ∂P)` if and only if `R = expWeightsUpdate P η h`. -/
theorem mirror_descent_obj_eq_iff {P R : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ}
    (hM : ∀ᵐ x ∂P, |h x| ≤ M) (hkl : klDiv R P ≠ ∞) (η : ℝ) :
    η * ∫ x, h x ∂R + (klDiv R P).toReal = -log (∫ x, exp (-η * h x) ∂P) ↔
      R = expWeightsUpdate P η h := by
  have : IsProbabilityMeasure (expWeightsUpdate P η h) :=
    isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hh hM η
  have hne : klDiv R (expWeightsUpdate P η h) ≠ ∞ :=
    (klDiv_expWeightsUpdate_ne_top_iff hh hM η).mpr hkl
  rw [mirror_descent_variational_eq hh hM hkl η, sub_eq_neg_self, ENNReal.toReal_eq_zero_iff]
  simp only [hne, or_false, klDiv_eq_zero_iff]

/-- Existence and uniqueness of the entropic mirror-descent minimizer: `expWeightsUpdate P η h`
is the unique probability measure `R` with `klDiv R P ≠ ∞` attaining
`η * ∫ h ∂R + (klDiv R P).toReal = -log (∫ exp (-η * h) ∂P)`. -/
theorem existsUnique_mirror_descent_minimizer {P : Measure α} [IsProbabilityMeasure P]
    {h : α → ℝ} (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M) (η : ℝ) :
    ∃! R : Measure α, IsProbabilityMeasure R ∧ klDiv R P ≠ ∞ ∧
      η * ∫ x, h x ∂R + (klDiv R P).toReal = -log (∫ x, exp (-η * h x) ∂P) := by
  refine ⟨expWeightsUpdate P η h, ⟨isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hh hM η,
    klDiv_expWeightsUpdate_self_ne_top hh hM η,
    mirror_descent_obj_expWeightsUpdate hh hM η⟩, ?_⟩
  rintro R ⟨hRprob, hkl, heq⟩
  exact (mirror_descent_obj_eq_iff hh hM hkl η).mp heq

end ExpWeightsUpdate

/-! ### One-step entropic mirror-descent drop -/

section OneStepDrop

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α} {h : α → ℝ}

/-- **One-step entropic mirror-descent bound (general bounded range `[a, b]`)**: for probability
measures `P` and `Q` with `klDiv Q P ≠ ∞`, a `P`-a.e. measurable loss `h` taking values in `[a, b]`
`P`-a.e., and any `η : ℝ`, `(klDiv Q (expWeightsUpdate P η h)).toReal - (klDiv Q P).toReal` is at
most `η * (∫ h ∂Q - ∫ h ∂P) + η ^ 2 * (b - a) ^ 2 / 8`. -/
theorem toReal_klDiv_expWeightsUpdate_sub_le_of_mem_Icc [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b : ℝ} (hh : AEMeasurable h P) (hIcc : ∀ᵐ x ∂P, h x ∈ Icc a b)
    (hkl : klDiv Q P ≠ ∞) (η : ℝ) :
    (klDiv Q (expWeightsUpdate P η h)).toReal - (klDiv Q P).toReal ≤
      η * (∫ x, h x ∂Q - ∫ x, h x ∂P) + η ^ 2 * (b - a) ^ 2 / 8 := by
  have hM : ∀ᵐ x ∂P, |h x| ≤ max |a| |b| := by
    filter_upwards [hIcc] with x ⟨hax, hxb⟩
    rw [abs_le]
    constructor
    · linarith [neg_le_abs a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hid := mirror_descent_variational_eq hh hM hkl η
  have hcgf := log_integral_exp_mul_le_of_mem_Icc hh hIcc (-η)
  rw [neg_sq] at hcgf
  linarith

/-- **One-step entropic mirror-descent bound (`|h| ≤ M`)**: for probability measures `P` and `Q`
with `klDiv Q P ≠ ∞`, a `P`-a.e. measurable loss `h` satisfying `|h x| ≤ M` `P`-a.e., and any
`η : ℝ`, `(klDiv Q (expWeightsUpdate P η h)).toReal - (klDiv Q P).toReal` is at most
`η * (∫ h ∂Q - ∫ h ∂P) + η ^ 2 * M ^ 2 / 2`. -/
theorem toReal_klDiv_expWeightsUpdate_sub_le_of_ae_abs_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv Q P ≠ ∞) (η : ℝ) :
    (klDiv Q (expWeightsUpdate P η h)).toReal - (klDiv Q P).toReal ≤
      η * (∫ x, h x ∂Q - ∫ x, h x ∂P) + η ^ 2 * M ^ 2 / 2 := by
  have hle := toReal_klDiv_expWeightsUpdate_sub_le_of_mem_Icc hh
    (hM.mono fun _ hx ↦ abs_le.mp hx) hkl η
  refine hle.trans_eq ?_
  ring

/-- Equivalent potential-drop form of `toReal_klDiv_expWeightsUpdate_sub_le_of_ae_abs_le`:
`η * (∫ h ∂P - ∫ h ∂Q) - η ^ 2 * M ^ 2 / 2` lower-bounds
`(klDiv Q P).toReal - (klDiv Q (expWeightsUpdate P η h)).toReal`. -/
theorem le_toReal_klDiv_sub_expWeightsUpdate_of_ae_abs_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hh : AEMeasurable h P) {M : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv Q P ≠ ∞) (η : ℝ) :
    η * (∫ x, h x ∂P - ∫ x, h x ∂Q) - η ^ 2 * M ^ 2 / 2 ≤
      (klDiv Q P).toReal - (klDiv Q (expWeightsUpdate P η h)).toReal := by
  have hle := toReal_klDiv_expWeightsUpdate_sub_le_of_ae_abs_le hh hM hkl η
  linarith

/-- One-step KL change under a nonnegative step size `0 ≤ η` and loss gap
`γ ≤ ∫ h ∂P - ∫ h ∂Q`. -/
theorem toReal_klDiv_expWeightsUpdate_sub_le_of_gap [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hh : AEMeasurable h P) {M γ η : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv Q P ≠ ∞) (hη : 0 ≤ η) (hgap : γ ≤ ∫ x, h x ∂P - ∫ x, h x ∂Q) :
    (klDiv Q (expWeightsUpdate P η h)).toReal - (klDiv Q P).toReal ≤
      -(η * γ) + η ^ 2 * M ^ 2 / 2 := by
  have hle := toReal_klDiv_expWeightsUpdate_sub_le_of_ae_abs_le hh hM hkl η
  have hmul : η * (∫ x, h x ∂Q - ∫ x, h x ∂P) ≤ -(η * γ) := by
    have := mul_le_mul_of_nonneg_left hgap hη
    linarith
  linarith

/-- Lower bound on the one-step KL drop
`(klDiv Q P).toReal - (klDiv Q (expWeightsUpdate P η h)).toReal` under `0 ≤ η` and loss gap
`γ ≤ ∫ h ∂P - ∫ h ∂Q`. -/
theorem le_toReal_klDiv_sub_expWeightsUpdate_of_gap [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hh : AEMeasurable h P) {M γ η : ℝ} (hM : ∀ᵐ x ∂P, |h x| ≤ M)
    (hkl : klDiv Q P ≠ ∞) (hη : 0 ≤ η) (hgap : γ ≤ ∫ x, h x ∂P - ∫ x, h x ∂Q) :
    η * γ - η ^ 2 * M ^ 2 / 2 ≤
      (klDiv Q P).toReal - (klDiv Q (expWeightsUpdate P η h)).toReal := by
  have hle := toReal_klDiv_expWeightsUpdate_sub_le_of_gap hh hM hkl hη hgap
  linarith

end OneStepDrop

/-! ### Sequential replay, selective updates, and telescoping regret bounds -/

section SequentialReplay

variable {α : Type*} [MeasurableSpace α]

/-- Iterated exponential-weights replay along a finite list of losses `hs`, folding
`P ↦ expWeightsUpdate P η h` from left to right starting from prior `ν`. -/
noncomputable def expWeightsReplay (ν : Measure α) (η : ℝ) (hs : List (α → ℝ)) : Measure α :=
  hs.foldl (fun P h ↦ expWeightsUpdate P η h) ν

/-- Definitional unfolding of `InformationTheory.expWeightsReplay`. -/
theorem expWeightsReplay_def (ν : Measure α) (η : ℝ) (hs : List (α → ℝ)) :
    expWeightsReplay ν η hs = hs.foldl (fun P h ↦ expWeightsUpdate P η h) ν := by rfl

@[simp, grind =]
theorem expWeightsReplay_nil (ν : Measure α) (η : ℝ) :
    expWeightsReplay ν η [] = ν := by rfl

@[simp, grind =]
theorem expWeightsReplay_cons (ν : Measure α) (η : ℝ) (h : α → ℝ) (hs : List (α → ℝ)) :
    expWeightsReplay ν η (h :: hs) = expWeightsReplay (expWeightsUpdate ν η h) η hs := by rfl

@[simp, grind =]
theorem expWeightsReplay_append (ν : Measure α) (η : ℝ) (hs₁ hs₂ : List (α → ℝ)) :
    expWeightsReplay ν η (hs₁ ++ hs₂) =
      expWeightsReplay (expWeightsReplay ν η hs₁) η hs₂ := by
  simp [expWeightsReplay_def, List.foldl_append]

/-- Appending a single loss `h` to the replay list applies one `expWeightsUpdate`. -/
theorem expWeightsReplay_concat (ν : Measure α) (η : ℝ) (hs : List (α → ℝ)) (h : α → ℝ) :
    expWeightsReplay ν η (hs ++ [h]) = expWeightsUpdate (expWeightsReplay ν η hs) η h := by
  simp [expWeightsReplay_def]

private lemma aemeasurable_and_ae_abs_le_list_sum {ν : Measure α} {hs : List (α → ℝ)}
    (hb : ∀ h ∈ hs, AEMeasurable h ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h x| ≤ M) :
    AEMeasurable (fun x ↦ (hs.map (fun h ↦ h x)).sum) ν ∧
      ∃ M : ℝ, ∀ᵐ x ∂ν, |(hs.map (fun h ↦ h x)).sum| ≤ M := by
  induction hs with
  | nil =>
    exact ⟨by simp, 0, ae_of_all _ fun _ ↦ by simp⟩
  | cons h tl ih =>
    obtain ⟨hmeas_h, M_h, hM_h⟩ := hb h (List.mem_cons_self ..)
    obtain ⟨hmeas_tl, M_tl, hM_tl⟩ := ih fun g hg ↦ hb g (List.mem_cons_of_mem _ hg)
    refine ⟨?_, M_h + M_tl, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact hmeas_h.add hmeas_tl
    · filter_upwards [hM_h, hM_tl] with x hx htl
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add hx htl)

/-- **Replay density identity (list form)**: replaying exponential-weights updates along a list
`hs` of `ν`-a.e. bounded measurable losses with fixed step size `η` equals a single
exponential-weights update of the prior `ν` by the cumulative loss `∑ h ∈ hs, h`. -/
theorem expWeightsReplay_eq_expWeightsUpdate_sum {ν : Measure α} [IsProbabilityMeasure ν]
    {η : ℝ} {hs : List (α → ℝ)}
    (hb : ∀ h ∈ hs, AEMeasurable h ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h x| ≤ M) :
    expWeightsReplay ν η hs =
      expWeightsUpdate ν η (fun x ↦ (hs.map (fun h ↦ h x)).sum) := by
  induction hs using List.reverseRecOn with
  | nil =>
    simp [expWeightsReplay_nil, expWeightsUpdate_const]
  | append_singleton hs h ih =>
    have hb_hs : ∀ g ∈ hs, AEMeasurable g ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |g x| ≤ M :=
      fun g hg ↦ hb g (List.mem_append_left _ hg)
    obtain ⟨hmeas_sum, M_sum, hM_sum⟩ := aemeasurable_and_ae_abs_le_list_sum hb_hs
    have hexp : Integrable (fun x ↦ exp (-η * (hs.map (fun g ↦ g x)).sum)) ν :=
      integrable_exp_mul_of_ae_abs_le hmeas_sum hM_sum (-η)
    rw [expWeightsReplay_concat, ih hb_hs, expWeightsUpdate_expWeightsUpdate hexp]
    congr 1 with x
    simp

/-- `expWeightsReplay ν η hs` is a probability measure whenever `ν` is a probability measure and
each loss in `hs` is `ν`-a.e. bounded and measurable. -/
theorem isProbabilityMeasure_expWeightsReplay {ν : Measure α} [IsProbabilityMeasure ν]
    {η : ℝ} {hs : List (α → ℝ)}
    (hb : ∀ h ∈ hs, AEMeasurable h ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h x| ≤ M) :
    IsProbabilityMeasure (expWeightsReplay ν η hs) := by
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_list_sum hb
  rw [expWeightsReplay_eq_expWeightsUpdate_sum hb]
  exact isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hmeas hM η

/-- Finiteness of `klDiv Q (expWeightsReplay ν η hs)` is equivalent to finiteness of
`klDiv Q ν`. -/
theorem klDiv_expWeightsReplay_ne_top_iff {ν Q : Measure α} [IsProbabilityMeasure ν]
    [IsFiniteMeasure Q] {η : ℝ} {hs : List (α → ℝ)}
    (hb : ∀ h ∈ hs, AEMeasurable h ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h x| ≤ M) :
    klDiv Q (expWeightsReplay ν η hs) ≠ ∞ ↔ klDiv Q ν ≠ ∞ := by
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_list_sum hb
  rw [expWeightsReplay_eq_expWeightsUpdate_sum hb]
  exact klDiv_expWeightsUpdate_ne_top_iff hmeas hM η

/-- Sequential exponential-weights iterates `P₀ = ν`, `P_{n+1} = expWeightsUpdate P_n η (h n)`
along a sequence of losses `h : ℕ → α → ℝ`. -/
noncomputable def expWeightsSeq (ν : Measure α) (η : ℝ) (h : ℕ → α → ℝ) : ℕ → Measure α
  | 0 => ν
  | n + 1 => expWeightsUpdate (expWeightsSeq ν η h n) η (h n)

@[simp, grind =]
theorem expWeightsSeq_zero (ν : Measure α) (η : ℝ) (h : ℕ → α → ℝ) :
    expWeightsSeq ν η h 0 = ν := by rfl

@[simp, grind =]
theorem expWeightsSeq_succ (ν : Measure α) (η : ℝ) (h : ℕ → α → ℝ) (n : ℕ) :
    expWeightsSeq ν η h (n + 1) = expWeightsUpdate (expWeightsSeq ν η h n) η (h n) := by rfl

/-- `expWeightsSeq ν η h n` agrees with `expWeightsReplay` along
`List.ofFn (fun q : Fin n ↦ h q)`. -/
theorem expWeightsSeq_eq_expWeightsReplay (ν : Measure α) (η : ℝ) (h : ℕ → α → ℝ) (n : ℕ) :
    expWeightsSeq ν η h n = expWeightsReplay ν η (List.ofFn fun q : Fin n ↦ h q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expWeightsSeq_succ, ih, List.ofFn_succ', List.concat_eq_append, expWeightsReplay_concat]
    simp only [Fin.val_castSucc, Fin.val_last]

private lemma aemeasurable_and_ae_abs_le_finset_sum {ι : Type*} {ν : Measure α}
    {s : Finset ι} {h : ι → α → ℝ}
    (hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M) :
    AEMeasurable (fun x ↦ ∑ q ∈ s, h q x) ν ∧
      ∃ M : ℝ, ∀ᵐ x ∂ν, |∑ q ∈ s, h q x| ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, 0, ae_of_all _ fun _ ↦ by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hmeas_a, M_a, hM_a⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨hmeas_s, M_s, hM_s⟩ := ih fun q hq ↦ hb q (Finset.mem_insert_of_mem hq)
    refine ⟨?_, M_a + M_s, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact hmeas_a.add hmeas_s
    · filter_upwards [hM_a, hM_s] with x hxa hxs
      rw [Finset.sum_insert ha]
      exact (abs_add_le _ _).trans (add_le_add hxa hxs)

/-- **Replay density identity (indexed sequence form)**: after `n` exponential-weights updates
with `ν`-a.e. bounded measurable losses `h 0, ..., h (n - 1)`,
`expWeightsSeq ν η h n = expWeightsUpdate ν η (fun x ↦ ∑ q ∈ Finset.range n, h q x)`. -/
theorem expWeightsSeq_eq_expWeightsUpdate_sum {ν : Measure α} [IsProbabilityMeasure ν]
    {η : ℝ} {h : ℕ → α → ℝ} {n : ℕ}
    (hb : ∀ q < n, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M) :
    expWeightsSeq ν η h n =
      expWeightsUpdate ν η (fun x ↦ ∑ q ∈ Finset.range n, h q x) := by
  induction n with
  | zero => simp [expWeightsUpdate_const]
  | succ n ih =>
    have hb_n : ∀ q < n, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M :=
      fun q hq ↦ hb q (Nat.lt_succ_of_lt hq)
    obtain ⟨hmeas_sum, M_sum, hM_sum⟩ :=
      aemeasurable_and_ae_abs_le_finset_sum (s := Finset.range n) (h := h)
        fun q hq ↦ hb_n q (Finset.mem_range.mp hq)
    have hexp : Integrable (fun x ↦ exp (-η * ∑ q ∈ Finset.range n, h q x)) ν :=
      integrable_exp_mul_of_ae_abs_le hmeas_sum hM_sum (-η)
    rw [expWeightsSeq_succ, ih hb_n, expWeightsUpdate_expWeightsUpdate hexp]
    congr 1 with x
    rw [Finset.sum_range_succ]

/-- `expWeightsSeq ν η h n` is a probability measure whenever each loss `h q` (`q < n`) is
`ν`-a.e. bounded and measurable. -/
theorem isProbabilityMeasure_expWeightsSeq {ν : Measure α} [IsProbabilityMeasure ν]
    {η : ℝ} {h : ℕ → α → ℝ} {n : ℕ}
    (hb : ∀ q < n, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M) :
    IsProbabilityMeasure (expWeightsSeq ν η h n) := by
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_finset_sum (s := Finset.range n) (h := h)
    fun q hq ↦ hb q (Finset.mem_range.mp hq)
  rw [expWeightsSeq_eq_expWeightsUpdate_sum hb]
  exact isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hmeas hM η

/-- Finiteness of `klDiv Q (expWeightsSeq ν η h n)` is equivalent to finiteness of `klDiv Q ν`. -/
theorem klDiv_expWeightsSeq_ne_top_iff {ν Q : Measure α} [IsProbabilityMeasure ν]
    [IsFiniteMeasure Q] {η : ℝ} {h : ℕ → α → ℝ} {n : ℕ}
    (hb : ∀ q < n, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M) :
    klDiv Q (expWeightsSeq ν η h n) ≠ ∞ ↔ klDiv Q ν ≠ ∞ := by
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_finset_sum (s := Finset.range n) (h := h)
    fun q hq ↦ hb q (Finset.mem_range.mp hq)
  rw [expWeightsSeq_eq_expWeightsUpdate_sum hb]
  exact klDiv_expWeightsUpdate_ne_top_iff hmeas hM η

/-- Exact telescoping identity for the real-valued Kullback–Leibler potential along any sequence of
measures `P : ℕ → Measure α`. -/
theorem sum_toReal_klDiv_sub_eq (Q : Measure α) (P : ℕ → Measure α) (m : ℕ) :
    ∑ q ∈ Finset.range m, ((klDiv Q (P q)).toReal - (klDiv Q (P (q + 1))).toReal) =
      (klDiv Q (P 0)).toReal - (klDiv Q (P m)).toReal := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Upper bound on the telescoping sum of real-valued Kullback–Leibler drops along any sequence of
measures `P : ℕ → Measure α`. -/
theorem sum_toReal_klDiv_sub_le (Q : Measure α) (P : ℕ → Measure α) (m : ℕ) :
    ∑ q ∈ Finset.range m, ((klDiv Q (P q)).toReal - (klDiv Q (P (q + 1))).toReal) ≤
      (klDiv Q (P 0)).toReal := by
  rw [sum_toReal_klDiv_sub_eq]
  linarith [ENNReal.toReal_nonneg (a := klDiv Q (P m))]

/-- **Telescoping regret bound with per-step bounds `M q`**: for probability measures `ν` and `Q`
with `klDiv Q ν ≠ ∞` and `m` losses `h q` satisfying `|h q x| ≤ M q` `ν`-a.e.,
`∑ q < m, η * (∫ h q ∂P_q - ∫ h q ∂Q) ≤ (klDiv Q ν).toReal + ∑ q < m, η ^ 2 * (M q) ^ 2 / 2`. -/
theorem sum_mul_integral_sub_le_klDiv_add_sum_sq {ν Q : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] {h : ℕ → α → ℝ} {M : ℕ → ℝ} {m : ℕ}
    (hkl : klDiv Q ν ≠ ∞) (hmeas : ∀ q < m, AEMeasurable (h q) ν)
    (hbound : ∀ q < m, ∀ᵐ x ∂ν, |h q x| ≤ M q) (η : ℝ) :
    ∑ q ∈ Finset.range m,
        η * (∫ x, h q x ∂(expWeightsSeq ν η h q) - ∫ x, h q x ∂Q) ≤
      (klDiv Q ν).toReal + ∑ q ∈ Finset.range m, η ^ 2 * M q ^ 2 / 2 := by
  have hstep : ∀ q ∈ Finset.range m,
      η * (∫ x, h q x ∂(expWeightsSeq ν η h q) - ∫ x, h q x ∂Q) - η ^ 2 * M q ^ 2 / 2 ≤
        (klDiv Q (expWeightsSeq ν η h q)).toReal -
          (klDiv Q (expWeightsSeq ν η h (q + 1))).toReal := by
    intro q hq
    have hqm : q < m := Finset.mem_range.mp hq
    have hb_q : ∀ r < q, AEMeasurable (h r) ν ∧ ∃ C : ℝ, ∀ᵐ x ∂ν, |h r x| ≤ C :=
      fun r hr ↦ ⟨hmeas r (hr.trans hqm), M r, hbound r (hr.trans hqm)⟩
    have : IsProbabilityMeasure (expWeightsSeq ν η h q) :=
      isProbabilityMeasure_expWeightsSeq hb_q
    have hac : expWeightsSeq ν η h q ≪ ν := by
      rw [expWeightsSeq_eq_expWeightsUpdate_sum hb_q]
      exact expWeightsUpdate_absolutelyContinuous ν η _
    have hkl_q : klDiv Q (expWeightsSeq ν η h q) ≠ ∞ :=
      (klDiv_expWeightsSeq_ne_top_iff hb_q).mpr hkl
    rw [expWeightsSeq_succ]
    exact le_toReal_klDiv_sub_expWeightsUpdate_of_ae_abs_le
      ((hmeas q hqm).mono_ac hac) (hac.ae_le (hbound q hqm)) hkl_q η
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib] at hsum
  have htele := sum_toReal_klDiv_sub_le Q (expWeightsSeq ν η h) m
  simp only [expWeightsSeq_zero] at htele
  linarith

/-- **Telescoping regret bound with uniform bound `M`**: for probability measures `ν` and `Q`
with `klDiv Q ν ≠ ∞` and `m` losses `h q` satisfying `|h q x| ≤ M` `ν`-a.e.,
`∑ q < m, η * (∫ h q ∂P_q - ∫ h q ∂Q) ≤ (klDiv Q ν).toReal + m * (η ^ 2 * M ^ 2 / 2)`. -/
theorem sum_mul_integral_sub_le_klDiv_add_mul_sq {ν Q : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] {h : ℕ → α → ℝ} {M : ℝ} {m : ℕ}
    (hkl : klDiv Q ν ≠ ∞) (hmeas : ∀ q < m, AEMeasurable (h q) ν)
    (hbound : ∀ q < m, ∀ᵐ x ∂ν, |h q x| ≤ M) (η : ℝ) :
    ∑ q ∈ Finset.range m,
        η * (∫ x, h q x ∂(expWeightsSeq ν η h q) - ∫ x, h q x ∂Q) ≤
      (klDiv Q ν).toReal + (m : ℝ) * (η ^ 2 * M ^ 2 / 2) := by
  have hle := sum_mul_integral_sub_le_klDiv_add_sum_sq (M := fun _ ↦ M) hkl hmeas hbound η
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- `Fin m`-indexed telescoping regret bound with uniform bound `M`. -/
theorem sum_fin_mul_integral_sub_le_klDiv_add_mul_sq {ν Q : Measure α} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure Q] {m : ℕ} {h : Fin m → α → ℝ} {M : ℝ}
    (hkl : klDiv Q ν ≠ ∞) (hmeas : ∀ q : Fin m, AEMeasurable (h q) ν)
    (hbound : ∀ q : Fin m, ∀ᵐ x ∂ν, |h q x| ≤ M) (η : ℝ) :
    ∑ q : Fin m,
        η * (∫ x, h q x ∂(expWeightsReplay ν η
            (List.ofFn fun r : Fin q.val ↦ h ⟨r.val, r.isLt.trans q.isLt⟩)) -
          ∫ x, h q x ∂Q) ≤
      (klDiv Q ν).toReal + (m : ℝ) * (η ^ 2 * M ^ 2 / 2) := by
  let h' : ℕ → α → ℝ := fun q ↦ if hq : q < m then h ⟨q, hq⟩ else 0
  have hreg := sum_mul_integral_sub_le_klDiv_add_mul_sq (h := h') (M := M) (m := m) hkl
    (fun q hq ↦ by simpa [h', hq] using hmeas ⟨q, hq⟩)
    (fun q hq ↦ by simpa [h', hq] using hbound ⟨q, hq⟩) η
  rw [← Fin.sum_univ_eq_sum_range] at hreg
  refine (le_of_eq ?_).trans hreg
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hseq : expWeightsSeq ν η h' q.val =
      expWeightsReplay ν η (List.ofFn fun r : Fin q.val ↦ h ⟨r.val, r.isLt.trans q.isLt⟩) := by
    rw [expWeightsSeq_eq_expWeightsReplay]
    congr 2
    funext r
    simp [h', r.isLt.trans q.isLt]
  rw [← hseq]
  simp [h', q.isLt]

/-- **Selective weighted-drop telescoping lemma (exact remainder)**: if `P : ℕ → Measure α` drops
its real-valued relative entropy from `Q` by at least `w q` on active steps `q ∈ s` and does not
increase it on inactive steps `q ∉ s`, then
`∑ q ∈ s, w q ≤ (klDiv Q (P 0)).toReal - (klDiv Q (P m)).toReal`. -/
theorem sum_weighted_drop_le_toReal_klDiv_sub {m : ℕ} (Q : Measure α) (P : ℕ → Measure α)
    (s : Finset (Fin m)) (w : Fin m → ℝ)
    (h_act : ∀ q ∈ s, w q ≤ (klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal)
    (h_inact : ∀ q : Fin m, q ∉ s → (klDiv Q (P (q.val + 1))).toReal ≤ (klDiv Q (P q.val)).toReal) :
    ∑ q ∈ s, w q ≤ (klDiv Q (P 0)).toReal - (klDiv Q (P m)).toReal := by
  classical
  have hle : ∑ q ∈ s, w q ≤
      ∑ q : Fin m, ((klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal) := by
    calc ∑ q ∈ s, w q
      _ ≤ ∑ q ∈ s, ((klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal) :=
          Finset.sum_le_sum h_act
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin m)),
            ((klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_
          intro q _ hqs
          exact sub_nonneg.mpr (h_inact q hqs)
  have htele :
      ∑ q : Fin m, ((klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal) =
        (klDiv Q (P 0)).toReal - (klDiv Q (P m)).toReal := by
    rw [Fin.sum_univ_eq_sum_range
      (fun q ↦ (klDiv Q (P q)).toReal - (klDiv Q (P (q + 1))).toReal)]
    exact sum_toReal_klDiv_sub_eq Q P m
  exact hle.trans_eq htele

/-- **Selective weighted-drop telescoping lemma**: under the hypotheses of
`sum_weighted_drop_le_toReal_klDiv_sub`, `∑ q ∈ s, w q ≤ (klDiv Q (P 0)).toReal`. -/
theorem sum_weighted_drop_le_toReal_klDiv {m : ℕ} (Q : Measure α) (P : ℕ → Measure α)
    (s : Finset (Fin m)) (w : Fin m → ℝ)
    (h_act : ∀ q ∈ s, w q ≤ (klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal)
    (h_inact : ∀ q : Fin m, q ∉ s → (klDiv Q (P (q.val + 1))).toReal ≤ (klDiv Q (P q.val)).toReal) :
    ∑ q ∈ s, w q ≤ (klDiv Q (P 0)).toReal := by
  have h := sum_weighted_drop_le_toReal_klDiv_sub Q P s w h_act h_inact
  linarith [ENNReal.toReal_nonneg (a := klDiv Q (P m))]

/-- **Mistake-count bound for uniform selective KL drops**: if each active step `q ∈ s` decreases
`(klDiv Q (P q)).toReal` by at least `δ` and inactive steps do not increase it, then
`(s.card : ℝ) * δ ≤ (klDiv Q (P 0)).toReal`. -/
theorem card_mul_drop_le_toReal_klDiv {m : ℕ} (Q : Measure α) (P : ℕ → Measure α)
    (s : Finset (Fin m)) {δ : ℝ}
    (h_act : ∀ q ∈ s, δ ≤ (klDiv Q (P q.val)).toReal - (klDiv Q (P (q.val + 1))).toReal)
    (h_inact : ∀ q : Fin m, q ∉ s → (klDiv Q (P (q.val + 1))).toReal ≤ (klDiv Q (P q.val)).toReal) :
    (s.card : ℝ) * δ ≤ (klDiv Q (P 0)).toReal := by
  have h := sum_weighted_drop_le_toReal_klDiv Q P s (fun _ ↦ δ) h_act h_inact
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- **Selective exponential-weights replay density at intermediate step `k ≤ m`**: if a sequence
`P : ℕ → Measure α` starts at `P 0 = ν`, applies `expWeightsUpdate` with bounded measurable loss
`h q` on active steps `q ∈ s`, and leaves `P` unchanged on inactive steps `q ∉ s`, then
`P k = expWeightsUpdate ν η (fun x ↦ ∑ q ∈ s.filter (fun q ↦ q.val < k), h q x)`. -/
theorem selective_expWeights_eq_expWeightsUpdate_sum_filter {m : ℕ} {ν : Measure α}
    [IsProbabilityMeasure ν] (P : ℕ → Measure α) (s : Finset (Fin m)) (η : ℝ)
    (h : Fin m → α → ℝ) (h0 : P 0 = ν)
    (hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M)
    (h_act : ∀ q ∈ s, P (q.val + 1) = expWeightsUpdate (P q.val) η (h q))
    (h_inact : ∀ q : Fin m, q ∉ s → P (q.val + 1) = P q.val) :
    ∀ k ≤ m, P k = expWeightsUpdate ν η (fun x ↦ ∑ q ∈ s.filter (fun q ↦ q.val < k), h q x) := by
  intro k hk
  induction k with
  | zero =>
    simp [h0, expWeightsUpdate_const]
  | succ k ih =>
    have hkm : k < m := hk
    let qk : Fin m := ⟨k, hkm⟩
    have ihk := ih hkm.le
    by_cases hqk : qk ∈ s
    · have hfilt : s.filter (fun q : Fin m ↦ q.val < k + 1) =
          insert qk (s.filter (fun q : Fin m ↦ q.val < k)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hq, hle⟩
          rcases hle.eq_or_lt with heq | hlt
          · left; exact Fin.ext heq
          · right; exact ⟨hq, hlt⟩
        · rintro (rfl | ⟨hq, hlt⟩)
          · exact ⟨hqk, le_rfl⟩
          · exact ⟨hq, hlt.le⟩
      have hnotmem : qk ∉ s.filter (fun q : Fin m ↦ q.val < k) := by
        simp [qk]
      obtain ⟨hmeas_sum, M_sum, hM_sum⟩ :=
        aemeasurable_and_ae_abs_le_finset_sum (s := s.filter (fun q : Fin m ↦ q.val < k)) (h := h)
          fun q hq ↦ hb q (Finset.mem_filter.mp hq).1
      have hexp : Integrable
          (fun x ↦ exp (-η * ∑ q ∈ s.filter (fun q : Fin m ↦ q.val < k), h q x)) ν :=
        integrable_exp_mul_of_ae_abs_le hmeas_sum hM_sum (-η)
      rw [show k + 1 = qk.val + 1 from rfl, h_act qk hqk, show qk.val = k from rfl, ihk,
        expWeightsUpdate_expWeightsUpdate hexp]
      congr 1 with x
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
    · have hfilt : s.filter (fun q : Fin m ↦ q.val < k + 1) =
          s.filter (fun q : Fin m ↦ q.val < k) := by
        ext q
        simp only [Finset.mem_filter, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hq, hle⟩
          refine ⟨hq, lt_of_le_of_ne hle fun heq ↦ hqk ?_⟩
          have : q = qk := Fin.ext heq
          rwa [← this]
        · rintro ⟨hq, hlt⟩
          exact ⟨hq, hlt.le⟩
      rw [show k + 1 = qk.val + 1 from rfl, h_inact qk hqk, show qk.val = k from rfl, ihk, hfilt]

/-- **Selective exponential-weights replay density identity**: at the terminal step `m`,
`P m = expWeightsUpdate ν η (fun x ↦ ∑ q ∈ s, h q x)`. -/
theorem selective_expWeights_eq_expWeightsUpdate_sum {m : ℕ} {ν : Measure α}
    [IsProbabilityMeasure ν] (P : ℕ → Measure α) (s : Finset (Fin m)) (η : ℝ)
    (h : Fin m → α → ℝ) (h0 : P 0 = ν)
    (hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M)
    (h_act : ∀ q ∈ s, P (q.val + 1) = expWeightsUpdate (P q.val) η (h q))
    (h_inact : ∀ q : Fin m, q ∉ s → P (q.val + 1) = P q.val) :
    P m = expWeightsUpdate ν η (fun x ↦ ∑ q ∈ s, h q x) := by
  have hrep := selective_expWeights_eq_expWeightsUpdate_sum_filter P s η h h0 hb h_act h_inact m
    le_rfl
  have hfilt : s.filter (fun q : Fin m ↦ q.val < m) = s := by
    ext q
    simp
  rwa [hfilt] at hrep

/-- Every intermediate measure `P k` (`k ≤ m`) of a selective exponential-weights procedure is a
probability measure. -/
theorem selective_expWeights_isProbabilityMeasure {m : ℕ} {ν : Measure α}
    [IsProbabilityMeasure ν] (P : ℕ → Measure α) (s : Finset (Fin m)) (η : ℝ)
    (h : Fin m → α → ℝ) (h0 : P 0 = ν)
    (hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M)
    (h_act : ∀ q ∈ s, P (q.val + 1) = expWeightsUpdate (P q.val) η (h q))
    (h_inact : ∀ q : Fin m, q ∉ s → P (q.val + 1) = P q.val) :
    ∀ k ≤ m, IsProbabilityMeasure (P k) := by
  intro k hk
  rw [selective_expWeights_eq_expWeightsUpdate_sum_filter P s η h h0 hb h_act h_inact k hk]
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_finset_sum
    (s := s.filter (fun q : Fin m ↦ q.val < k)) (h := h)
    fun q hq ↦ hb q (Finset.mem_filter.mp hq).1
  exact isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hmeas hM η

/-- Every intermediate measure `P k` (`k ≤ m`) of a selective exponential-weights procedure
preserves finiteness of `klDiv Q (P k)` whenever `klDiv Q ν ≠ ∞`. -/
theorem selective_expWeights_klDiv_ne_top {m : ℕ} {ν Q : Measure α}
    [IsProbabilityMeasure ν] [IsFiniteMeasure Q] (P : ℕ → Measure α) (s : Finset (Fin m)) (η : ℝ)
    (h : Fin m → α → ℝ) (h0 : P 0 = ν) (hkl : klDiv Q ν ≠ ∞)
    (hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ M : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ M)
    (h_act : ∀ q ∈ s, P (q.val + 1) = expWeightsUpdate (P q.val) η (h q))
    (h_inact : ∀ q : Fin m, q ∉ s → P (q.val + 1) = P q.val) :
    ∀ k ≤ m, klDiv Q (P k) ≠ ∞ := by
  intro k hk
  rw [selective_expWeights_eq_expWeightsUpdate_sum_filter P s η h h0 hb h_act h_inact k hk]
  obtain ⟨hmeas, M, hM⟩ := aemeasurable_and_ae_abs_le_finset_sum
    (s := s.filter (fun q : Fin m ↦ q.val < k)) (h := h)
    fun q hq ↦ hb q (Finset.mem_filter.mp hq).1
  exact (klDiv_expWeightsUpdate_ne_top_iff hmeas hM η).mpr hkl

/-- **Selective exponential-weights weighted-drop bound**: for any procedure `P : ℕ → Measure α`
starting at `P 0 = ν` that applies `expWeightsUpdate` with `0 ≤ η` on active steps `q ∈ s` (where
`|h q| ≤ M q` `ν`-a.e. and `γ q ≤ ∫ h q ∂(P q) - ∫ h q ∂Q`) and leaves `P` unchanged on inactive
steps `q ∉ s`,
`∑ q ∈ s, (η * γ q - η ^ 2 * M q ^ 2 / 2) ≤ (klDiv Q ν).toReal`. -/
theorem selective_expWeights_weighted_drop_le {m : ℕ} {ν Q : Measure α}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] (P : ℕ → Measure α) (s : Finset (Fin m))
    {η : ℝ} (hη : 0 ≤ η) (h : Fin m → α → ℝ) (M γ : Fin m → ℝ)
    (h0 : P 0 = ν) (hkl : klDiv Q ν ≠ ∞)
    (hmeas : ∀ q ∈ s, AEMeasurable (h q) ν)
    (hbound : ∀ q ∈ s, ∀ᵐ x ∂ν, |h q x| ≤ M q)
    (h_act : ∀ q ∈ s, P (q.val + 1) = expWeightsUpdate (P q.val) η (h q))
    (h_inact : ∀ q : Fin m, q ∉ s → P (q.val + 1) = P q.val)
    (hgap : ∀ q ∈ s, γ q ≤ ∫ x, h q x ∂(P q.val) - ∫ x, h q x ∂Q) :
    ∑ q ∈ s, (η * γ q - η ^ 2 * M q ^ 2 / 2) ≤ (klDiv Q ν).toReal := by
  have hb : ∀ q ∈ s, AEMeasurable (h q) ν ∧ ∃ C : ℝ, ∀ᵐ x ∂ν, |h q x| ≤ C :=
    fun q hq ↦ ⟨hmeas q hq, M q, hbound q hq⟩
  rw [← h0]
  refine sum_weighted_drop_le_toReal_klDiv Q P s (fun q ↦ η * γ q - η ^ 2 * M q ^ 2 / 2)
    ?_ ?_
  · intro q hq
    have hrep := selective_expWeights_eq_expWeightsUpdate_sum_filter P s η h h0 hb h_act h_inact
      q.val q.isLt.le
    have : IsProbabilityMeasure (P q.val) :=
      selective_expWeights_isProbabilityMeasure P s η h h0 hb h_act h_inact q.val q.isLt.le
    have hac : P q.val ≪ ν := by
      rw [hrep]
      exact expWeightsUpdate_absolutelyContinuous ν η _
    have hkl_q : klDiv Q (P q.val) ≠ ∞ :=
      selective_expWeights_klDiv_ne_top P s η h h0 hkl hb h_act h_inact q.val q.isLt.le
    rw [h_act q hq]
    exact le_toReal_klDiv_sub_expWeightsUpdate_of_gap
      ((hmeas q hq).mono_ac hac) (hac.ae_le (hbound q hq)) hkl_q hη (hgap q hq)
  · intro q hqs
    rw [h_inact q hqs]

end SequentialReplay

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma one_add_half_sq_le_cosh_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    1 + v ^ 2 / 2 ≤ (exp v + exp (-v)) / 2 := by
  have hneg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := fun t ↦ by
    have h := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ exp t - exp (-t) - 2 * t := by
    let g : ℝ → ℝ := fun t ↦ exp t - exp (-t) - 2 * t
    have hderiv : ∀ t : ℝ, HasDerivAt g (exp t + exp (-t) - 2) t := fun t ↦ by
      have h_lin : HasDerivAt (fun s ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert ((hasDerivAt_exp t).sub (hneg_deriv t)).sub h_lin using 1
      ring
    have hmono : Monotone g := by
      refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
      rw [(hderiv t).deriv]
      have hpos : 0 < exp t := exp_pos t
      have hsq : 0 ≤ (exp t - 1) ^ 2 / exp t := div_nonneg (sq_nonneg _) hpos.le
      have heq : (exp t - 1) ^ 2 / exp t = exp t + exp (-t) - 2 := by
        rw [exp_neg]
        field_simp [hpos.ne']
        ring
      linarith
    intro t ht
    have h0 := hmono ht
    simp only [g, exp_zero, neg_zero, sub_self, mul_zero] at h0
    exact h0
  let f : ℝ → ℝ := fun t ↦ exp t + exp (-t) - (2 + t ^ 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (exp t - exp (-t) - 2 * t) t := fun t ↦ by
    have h_sq : HasDerivAt (fun s : ℝ ↦ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (2 : ℝ)
    convert ((hasDerivAt_exp t).add (hneg_deriv t)).sub h_sq using 1
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hf_deriv t).deriv]
    exact h1 t (le_of_lt (by simpa [interior_Ici] using ht))
  have hle := hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hv hv
  simp only [f, exp_zero, neg_zero, sq, mul_zero, add_zero] at hle
  linarith

private lemma isProbabilityMeasure_twoPoint {α : Type*} [MeasurableSpace α] (x y : α) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) where
  measure_univ := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← one_div]
    exact ENNReal.add_halves 1

private lemma integral_twoPoint {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) {f : α → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) =
      (f x + f y) / 2 := by
  have hx : Integrable f ((2⁻¹ : ℝ≥0) • Measure.dirac x) :=
    (integrable_dirac (a := x) (by simp)).smul_measure_nnreal
  have hy : Integrable f ((2⁻¹ : ℝ≥0) • Measure.dirac y) :=
    (integrable_dirac (a := y) (by simp)).smul_measure_nnreal
  rw [integral_add_measure hx hy, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac' f x hf.stronglyMeasurable, integral_dirac' f y hf.stronglyMeasurable]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- **Sharpness of the `1/2` constant in the symmetric Hoeffding CGF bound**: on every nontrivial
measurable space with measurable singletons, for every `c < 1 / 2`, there exist a probability
measure `P`, a measurable function `X : α → ℝ` with `∀ x, |X x| ≤ 1` and `∫ x, X x ∂P = 0`, and
`v > 0` such that `c * v ^ 2 < log (∫ x, exp (v * X x) ∂P)`. -/
theorem exists_cgf_gt_of_lt_half {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Nontrivial α] {c : ℝ} (hc : c < 1 / 2) :
    ∃ (P : Measure α) (X : α → ℝ) (v : ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ (∀ x, |X x| ≤ 1) ∧
        ∫ x, X x ∂P = 0 ∧ 0 < v ∧ c * v ^ 2 < log (∫ x, exp (v * X x) ∂P) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint x y
  let X : α → ℝ := fun z ↦ if z = x then 1 else -1
  have hX_meas : Measurable X :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have hX_bound : ∀ z, |X z| ≤ 1 := fun z ↦ by
    by_cases hz : z = x <;> simp [X, hz]
  have hX_mean : ∫ z, X z ∂P = 0 := by
    rw [integral_twoPoint x y hX_meas]
    simp [X, hxy.symm]
  have hmgf (v : ℝ) : ∫ z, exp (v * X z) ∂P = (exp v + exp (-v)) / 2 := by
    have hmeas : Measurable (fun z ↦ exp (v * X z)) := (hX_meas.const_mul v).exp
    rw [integral_twoPoint x y hmeas]
    simp [X, hxy.symm]
  have hlog_lb {v : ℝ} (hv : 0 ≤ v) :
      v ^ 2 / (2 + v ^ 2) ≤ log (∫ z, exp (v * X z) ∂P) := by
    rw [hmgf v]
    have hpos : 0 < 1 + v ^ 2 / 2 := by positivity
    have hcosh := one_add_half_sq_le_cosh_of_nonneg hv
    have h1 := one_sub_inv_le_log_of_pos hpos
    have h2 : log (1 + v ^ 2 / 2) ≤ log ((exp v + exp (-v)) / 2) :=
      log_le_log hpos hcosh
    have h3 : 1 - (1 + v ^ 2 / 2)⁻¹ = v ^ 2 / (2 + v ^ 2) := by
      field_simp
      ring
    linarith
  by_cases hc0 : c ≤ 0
  · refine ⟨P, X, 1, inferInstance, hX_meas, hX_bound, hX_mean, zero_lt_one, ?_⟩
    have hlb := hlog_lb zero_le_one
    have h1 : (1 : ℝ) ^ 2 / (2 + 1 ^ 2) = 1 / 3 := by norm_num
    rw [h1] at hlb
    nlinarith
  · push Not at hc0
    let t : ℝ := (1 / c - 2) / 2
    have ht : 0 < t := by
      have h2c : 2 < 1 / c := by
        rw [lt_div_iff₀ hc0]
        linarith
      dsimp [t]
      linarith
    let v : ℝ := Real.sqrt t
    have hv : 0 < v := Real.sqrt_pos.mpr ht
    have hvsq : v ^ 2 = t := Real.sq_sqrt ht.le
    refine ⟨P, X, v, inferInstance, hX_meas, hX_bound, hX_mean, hv, ?_⟩
    have hlb := hlog_lb hv.le
    rw [hvsq] at hlb ⊢
    have hstrict : c * t < t / (2 + t) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 + t)]
      have hden : 2 + t = 1 + 1 / (2 * c) := by
        dsimp [t]
        field_simp [hc0.ne']
        ring
      have h2ct : c * (2 + t) < 1 := by
        rw [hden]
        have : c * (1 + 1 / (2 * c)) = c + 1 / 2 := by
          field_simp [hc0.ne']
        linarith
      nlinarith
    linarith

/-- **Non-vacuity and strict KL drop witness**: on every nontrivial measurable space with
measurable singletons, there exist probability measures `P, Q` and a measurable loss `h : α → ℝ`
with `∀ x, |h x| ≤ 1` such that `klDiv Q P ≠ ∞`,
`0 < (klDiv Q (expWeightsUpdate P 1 h)).toReal < (klDiv Q P).toReal`,
`expWeightsUpdate P 1 h ≠ P`, `expWeightsUpdate P 1 h ≠ Q`, and `P` is strictly suboptimal for
the mirror-descent variational objective at `η = 1`. -/
theorem exists_strict_mirror_descent_drop {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nontrivial α] :
    ∃ (P Q : Measure α) (h : α → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable h ∧
        (∀ x, |h x| ≤ 1) ∧ klDiv Q P ≠ ∞ ∧
        0 < (klDiv Q (expWeightsUpdate P 1 h)).toReal ∧
        (klDiv Q (expWeightsUpdate P 1 h)).toReal < (klDiv Q P).toReal ∧
        expWeightsUpdate P 1 h ≠ P ∧ expWeightsUpdate P 1 h ≠ Q ∧
        -log (∫ x, exp (-1 * h x) ∂P) < 1 * ∫ x, h x ∂P + (klDiv P P).toReal := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  let Q : Measure α := Measure.dirac x
  have : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint x y
  have : IsProbabilityMeasure Q := Measure.dirac.isProbabilityMeasure
  let h : α → ℝ := fun z ↦ if z = x then -1 else 1
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have hh_bound : ∀ z, |h z| ≤ 1 := fun z ↦ by
    by_cases hz : z = x <;> simp [h, hz]
  have hac : Q ≪ P := by
    intro s hs
    rw [add_apply, smul_apply, add_eq_zero] at hs
    have h0 := hs.1
    rw [ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (by simp)
  have hkl : klDiv Q P ≠ ∞ := klDiv_ne_top hac (integrable_dirac (by simp))
  have hhP : ∫ z, h z ∂P = 0 := by
    rw [integral_twoPoint x y hh_meas]
    simp [h, hxy.symm]
  have hhQ : ∫ z, h z ∂Q = -1 := by
    rw [integral_dirac' h x hh_meas.stronglyMeasurable]
    simp [h]
  have hZ : ∫ z, exp (-1 * h z) ∂P = (exp 1 + exp (-1)) / 2 := by
    have hmeas : Measurable (fun z ↦ exp (-1 * h z)) := (hh_meas.const_mul (-1)).exp
    rw [integral_twoPoint x y hmeas]
    simp [h, hxy.symm]
  have hZ_gt_one : 1 < (exp 1 + exp (-1)) / 2 := by
    have hcosh := one_add_half_sq_le_cosh_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  have hZ_lt_exp : (exp 1 + exp (-1)) / 2 < exp 1 := by
    have : exp (-1) < exp 1 := exp_lt_exp.mpr (by norm_num)
    linarith
  have hlogZ_pos : 0 < log (∫ z, exp (-1 * h z) ∂P) := by
    rw [hZ]
    exact log_pos hZ_gt_one
  have hlogZ_lt_one : log (∫ z, exp (-1 * h z) ∂P) < 1 := by
    rw [hZ, log_lt_iff_lt_exp (by positivity)]
    exact hZ_lt_exp
  have hid := mirror_descent_variational_eq (P := P) (R := Q) hh_meas.aemeasurable
    (ae_of_all _ hh_bound) hkl 1
  have hdrop : (klDiv Q (expWeightsUpdate P 1 h)).toReal < (klDiv Q P).toReal := by
    rw [hhQ] at hid
    linarith
  have hne_P : expWeightsUpdate P 1 h ≠ P := by
    intro heq
    rw [heq] at hdrop
    exact lt_irrefl _ hdrop
  have hne_Q : expWeightsUpdate P 1 h ≠ Q := by
    intro heq
    have hP_ac : P ≪ expWeightsUpdate P 1 h :=
      absolutelyContinuous_expWeightsUpdate_of_ae_abs_le hh_meas.aemeasurable
        (ae_of_all _ hh_bound) 1
    have hQy : Q {y} = 0 := by
      simp [Q, Measure.dirac_apply' x (measurableSet_singleton y), hxy]
    have hPy : P {y} = 0 := hP_ac (by rwa [heq])
    have hPy_pos : P {y} ≠ 0 := by
      simp [P, ENNReal.smul_def, Measure.dirac_apply_of_mem (mem_singleton y)]
    exact hPy_pos hPy
  have : IsProbabilityMeasure (expWeightsUpdate P 1 h) :=
    isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hh_meas.aemeasurable
      (ae_of_all _ hh_bound) 1
  have hkl_ne_top : klDiv Q (expWeightsUpdate P 1 h) ≠ ∞ :=
    (klDiv_expWeightsUpdate_ne_top_iff hh_meas.aemeasurable (ae_of_all _ hh_bound) 1).mpr hkl
  have hkl_pos : 0 < (klDiv Q (expWeightsUpdate P 1 h)).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ?_)
    intro h0
    rw [ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with hzero | htop
    · exact hne_Q ((klDiv_eq_zero_iff.mp hzero).symm)
    · exact hkl_ne_top htop
  refine ⟨P, Q, h, inferInstance, inferInstance, hh_meas, hh_bound, hkl, hkl_pos, hdrop,
    hne_P, hne_Q, ?_⟩
  rw [hhP, klDiv_self, ENNReal.toReal_zero]
  linarith

end Witnesses

end InformationTheory
