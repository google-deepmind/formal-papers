module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Norm-Sub-Gaussian Random Vectors: Definition, Basic Properties, Moments, and Tails

A random vector `X : Ω → E` taking values in a normed additive commutative group `E` is
*norm-sub-Gaussian* with parameter `σ > 0` under a measure `P` if `exp (‖X ω‖ ^ 2 / σ ^ 2)` is
`P`-integrable with integral at most `exp 1`.

This module establishes the foundational predicate `ProbabilityTheory.HasNormSubgaussian`, its
characterization and projections, finiteness of the underlying measure, invariance under a.e.
equality, identical distributions, negation, scaling, and parameter enlargement, bounded-norm and
zero criteria, `L¹`/`L²` and exponential-moment integrability bounds, quadratic tail bounds, and
concrete positive and negative witnesses on the Rademacher law.

## Main declarations

- `ProbabilityTheory.HasNormSubgaussian`, `ProbabilityTheory.hasNormSubgaussian_def`,
  `ProbabilityTheory.hasNormSubgaussian_iff`, `ProbabilityTheory.HasNormSubgaussian.pos`,
  `ProbabilityTheory.HasNormSubgaussian.integrable_exp`,
  `ProbabilityTheory.HasNormSubgaussian.integral_exp_le`: definition, definitional unfolding,
  simplification characterization, and basic projections.
- `ProbabilityTheory.HasNormSubgaussian.isFiniteMeasure`,
  `ProbabilityTheory.HasNormSubgaussian.congr`,
  `ProbabilityTheory.HasNormSubgaussian.identDistrib`,
  `ProbabilityTheory.HasNormSubgaussian.mono`, `ProbabilityTheory.HasNormSubgaussian.neg`,
  `ProbabilityTheory.HasNormSubgaussian.const_smul`, `ProbabilityTheory.HasNormSubgaussian.zero`,
  `ProbabilityTheory.HasNormSubgaussian.of_norm_le`: structural closure and sufficient criteria.
- `ProbabilityTheory.HasNormSubgaussian.integrable_norm`,
  `ProbabilityTheory.HasNormSubgaussian.integrable_norm_sq`,
  `ProbabilityTheory.HasNormSubgaussian.integrable`,
  `ProbabilityTheory.HasNormSubgaussian.memLp_two`,
  `ProbabilityTheory.HasNormSubgaussian.integrable_norm_sq_mul_exp`,
  `ProbabilityTheory.HasNormSubgaussian.integral_norm_sq_mul_exp_le`: moment and
  exponential-moment integrability and the `9 * σ ^ 2` bound.
- `ProbabilityTheory.HasNormSubgaussian.measureReal_norm_sq_ge_le`,
  `ProbabilityTheory.HasNormSubgaussian.measureReal_norm_sq_gt_le`,
  `ProbabilityTheory.HasNormSubgaussian.measureReal_norm_sq_gt_delta_le`: exponential tail bounds
  for `‖X‖ ^ 2`.
- `ProbabilityTheory.hasNormSubgaussian_id_rademacherMeasure`,
  `ProbabilityTheory.not_hasNormSubgaussian_const_two_one`: positive and negative witnesses on the
  Rademacher measure.

## References

* Feng Zhu, Robert W. Heath Jr., Aritra Mitra, *High-Probability Convergence of SGD via Batched
  Updates*, arXiv:2609.12765 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

section Definition

/-- A random vector `X : Ω → E` is norm-sub-Gaussian with parameter `σ` under a measure `P` if
`0 < σ`, the map `ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` is `P`-integrable, and its integral is at
most `Real.exp 1`. -/
def HasNormSubgaussian {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
    ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ Real.exp 1

/-- Definitional equality unfolding `ProbabilityTheory.HasNormSubgaussian`. -/
theorem hasNormSubgaussian_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ) (P : Measure Ω := by volume_tac) :
    HasNormSubgaussian X σ P =
      (0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
        ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ Real.exp 1) :=
  rfl

/-- Logical equivalence characterizing `ProbabilityTheory.HasNormSubgaussian`. -/
@[simp, grind =]
theorem hasNormSubgaussian_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {X : Ω → E} {σ : ℝ} {P : Measure Ω} :
    HasNormSubgaussian X σ P ↔
      0 < σ ∧ Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P ∧
        ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ Real.exp 1 :=
  Iff.rfl

end Definition

namespace HasNormSubgaussian

section Basic

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {X : Ω → E} {σ : ℝ} {P : Measure Ω}

/-- The norm-sub-Gaussian parameter `σ` is strictly positive. -/
theorem pos (h : HasNormSubgaussian X σ P) : 0 < σ :=
  h.1

/-- For a norm-sub-Gaussian random vector `X` with parameter `σ`, the function
`ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` is `P`-integrable. -/
theorem integrable_exp (h : HasNormSubgaussian X σ P) :
    Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
  h.2.1

/-- For a norm-sub-Gaussian random vector `X` with parameter `σ`, the integral of
`ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` with respect to `P` is at most `Real.exp 1`. -/
theorem integral_exp_le (h : HasNormSubgaussian X σ P) :
    ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ Real.exp 1 :=
  h.2.2

/-- Any measure supporting a norm-sub-Gaussian random vector is finite, because the integrand
`Real.exp (‖X ω‖ ^ 2 / σ ^ 2)` is everywhere at least `1`. -/
theorem isFiniteMeasure (h : HasNormSubgaussian X σ P) : IsFiniteMeasure P := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := by
    refine h.integrable_exp.mono' aestronglyMeasurable_const (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg zero_le_one]
    exact Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1

private lemma aemeasurable_norm (h : HasNormSubgaussian X σ P) :
    AEMeasurable (fun ω ↦ ‖X ω‖) P := by
  have hσ0 : σ ^ 2 ≠ 0 := pow_ne_zero 2 h.pos.ne'
  have hfun : (fun ω ↦ ‖X ω‖) =
      fun ω ↦ Real.sqrt (σ ^ 2 * Real.log (Real.exp (‖X ω‖ ^ 2 / σ ^ 2))) := by
    ext ω
    rw [Real.log_exp, mul_div_cancel₀ _ hσ0, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  exact ((h.integrable_exp.aemeasurable.log).const_mul (σ ^ 2)).sqrt

/-- The norm-sub-Gaussian property is invariant under `P`-almost-everywhere equality. -/
theorem congr (h : HasNormSubgaussian X σ P) {Y : Ω → E} (hXY : X =ᵐ[P] Y) :
    HasNormSubgaussian Y σ P := by
  have hexp :
      (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) =ᵐ[P] (fun ω ↦ Real.exp (‖Y ω‖ ^ 2 / σ ^ 2)) := by
    filter_upwards [hXY] with ω hω
    rw [hω]
  refine ⟨h.pos, h.integrable_exp.congr hexp, ?_⟩
  rw [← integral_congr_ae hexp]
  exact h.integral_exp_le

/-- The norm-sub-Gaussian property transfers across identically distributed random vectors when
norms are measurable on the codomain. -/
theorem identDistrib {Ω' : Type*} [MeasurableSpace Ω'] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Q : Measure Ω'} {Y : Ω' → E}
    (h : HasNormSubgaussian X σ P) (hXY : IdentDistrib X Y P Q) :
    HasNormSubgaussian Y σ Q := by
  have hexp : IdentDistrib (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2))
      (fun ω ↦ Real.exp (‖Y ω‖ ^ 2 / σ ^ 2)) P Q :=
    hXY.norm.comp (u := fun r : ℝ ↦ Real.exp (r ^ 2 / σ ^ 2)) (by fun_prop)
  refine ⟨h.pos, hexp.integrable_snd h.integrable_exp, ?_⟩
  rw [← hexp.integral_eq]
  exact h.integral_exp_le

/-- Increasing the parameter preserves the norm-sub-Gaussian property. -/
theorem mono (h : HasNormSubgaussian X σ P) {σ' : ℝ} (hσ : σ ≤ σ') :
    HasNormSubgaussian X σ' P := by
  have hσ' : 0 < σ' := h.pos.trans_le hσ
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ' ^ 2)) P :=
    (((h.aemeasurable_norm.pow_const 2).div_const (σ' ^ 2)).exp).aestronglyMeasurable
  have hpt : ∀ ω, Real.exp (‖X ω‖ ^ 2 / σ' ^ 2) ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    intro ω
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h.pos)
      (pow_le_pow_left₀ h.pos.le hσ 2)
  have hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ' ^ 2)) P := by
    refine h.integrable_exp.mono' hmeas (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine ⟨hσ', hint, ?_⟩
  exact (integral_mono hint h.integrable_exp hpt).trans h.integral_exp_le

/-- Negating a norm-sub-Gaussian random vector preserves the norm-sub-Gaussian property with the
same parameter. -/
theorem neg (h : HasNormSubgaussian X σ P) : HasNormSubgaussian (-X) σ P := by
  simpa only [hasNormSubgaussian_iff, Pi.neg_apply, norm_neg] using h

/-- Scaling a norm-sub-Gaussian random vector by a nonzero real scalar `c` multiplies the
parameter by `|c|`. -/
theorem const_smul [NormedSpace ℝ E] (h : HasNormSubgaussian X σ P) {c : ℝ} (hc : c ≠ 0) :
    HasNormSubgaussian (c • X) (|c| * σ) P := by
  have hexp : (fun ω ↦ Real.exp (‖(c • X) ω‖ ^ 2 / (|c| * σ) ^ 2)) =
      fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    ext ω
    congr 1
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow]
    field_simp [abs_ne_zero.mpr hc, h.pos.ne']
  refine ⟨mul_pos (abs_pos.mpr hc) h.pos, ?_, ?_⟩
  · rw [hexp]
    exact h.integrable_exp
  · simp_rw [hexp]
    exact h.integral_exp_le

/-- Under any probability measure, the zero random vector is norm-sub-Gaussian for every strictly
positive parameter `σ`. -/
theorem zero {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    HasNormSubgaussian (0 : Ω → E) σ P := by
  refine ⟨hσ, ?_, ?_⟩
  · simp
  · simp [Real.one_le_exp zero_le_one]

/-- Under a probability measure, an a.e. strongly measurable random vector whose norm is almost
surely bounded by `σ > 0` is norm-sub-Gaussian with parameter `σ`. -/
theorem of_norm_le {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ)
    (hXm : AEStronglyMeasurable X P) (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ σ) :
    HasNormSubgaussian X σ P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P := by
    have hnorm : AEStronglyMeasurable (fun ω ↦ ‖X ω‖) P := hXm.norm
    exact (((hnorm.aemeasurable.pow_const 2).div_const (σ ^ 2)).exp).aestronglyMeasurable
  have hae : ∀ᵐ ω ∂P, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ≤ Real.exp 1 := by
    filter_upwards [hb] with ω hω
    rw [Real.exp_le_exp, div_le_one (sq_pos_of_pos hσ)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P := by
    refine (integrable_const (Real.exp 1)).mono' hmeas ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hω
  refine ⟨hσ, hint, ?_⟩
  have hint_le : ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ ∫ _ : Ω, Real.exp 1 ∂P :=
    integral_mono_ae hint (integrable_const _) hae
  simpa using hint_le

end Basic

section Moments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {X : Ω → E} {σ : ℝ} {P : Measure Ω}

/-- The norm `ω ↦ ‖X ω‖` of a norm-sub-Gaussian random vector is `P`-integrable. -/
theorem integrable_norm (h : HasNormSubgaussian X σ P) :
    Integrable (fun ω ↦ ‖X ω‖) P := by
  refine (h.integrable_exp.const_mul (σ / 2)).mono' h.aemeasurable_norm.aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hσ : 0 < σ := h.pos
  let u : ℝ := ‖X ω‖ / σ
  have h2u : 2 * u ≤ u ^ 2 + 1 := by
    calc 2 * u = u ^ 2 + 1 - (u - 1) ^ 2 := by ring
      _ ≤ u ^ 2 + 1 := sub_le_self _ (sq_nonneg _)
  have hu2_eq : u ^ 2 = ‖X ω‖ ^ 2 / σ ^ 2 := by simp [u, div_pow]
  have hexp : u ^ 2 + 1 ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    rw [← hu2_eq]
    exact Real.add_one_le_exp (u ^ 2)
  have hu : u ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) / 2 := by linarith
  have hmul : σ * u ≤ (σ / 2) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    calc σ * u ≤ σ * (Real.exp (‖X ω‖ ^ 2 / σ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hu hσ.le
      _ = (σ / 2) * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by ring
  simpa [u, mul_div_cancel₀ _ hσ.ne'] using hmul

/-- The squared norm `ω ↦ ‖X ω‖ ^ 2` of a norm-sub-Gaussian random vector is `P`-integrable. -/
theorem integrable_norm_sq (h : HasNormSubgaussian X σ P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  refine (h.integrable_exp.const_mul (σ ^ 2)).mono'
    (h.aemeasurable_norm.pow_const 2).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hσ : 0 < σ ^ 2 := sq_pos_of_pos h.pos
  have hexp : ‖X ω‖ ^ 2 / σ ^ 2 ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
    linarith [Real.add_one_le_exp (‖X ω‖ ^ 2 / σ ^ 2)]
  calc ‖X ω‖ ^ 2 = σ ^ 2 * (‖X ω‖ ^ 2 / σ ^ 2) := (mul_div_cancel₀ _ hσ.ne').symm
    _ ≤ σ ^ 2 * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := mul_le_mul_of_nonneg_left hexp hσ.le

/-- Any a.e. strongly measurable norm-sub-Gaussian random vector is `P`-integrable. -/
theorem integrable (h : HasNormSubgaussian X σ P) (hXm : AEStronglyMeasurable X P) :
    Integrable X P :=
  (integrable_norm_iff hXm).mp h.integrable_norm

/-- Any a.e. strongly measurable norm-sub-Gaussian random vector belongs to `ℒ²(P)`. -/
theorem memLp_two (h : HasNormSubgaussian X σ P) (hXm : AEStronglyMeasurable X P) :
    MemLp X 2 P :=
  (memLp_two_iff_integrable_sq_norm hXm).mpr h.integrable_norm_sq

private lemma norm_sq_mul_exp_le (hσ : 0 < σ) {lam : ℝ} (hlam : lam ≤ 1 / σ) (r : ℝ)
    (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (lam * r) ≤
      2 * Real.exp (1 / 2) * σ ^ 2 * Real.exp (r ^ 2 / σ ^ 2) := by
  let u : ℝ := r / σ
  have hlam_r : lam * r ≤ u := by
    calc lam * r ≤ (1 / σ) * r := mul_le_mul_of_nonneg_right hlam hr
      _ = u := by simp [u, div_eq_inv_mul]
  have hu_half : u ≤ 1 / 2 + u ^ 2 / 2 := by
    calc u = 1 / 2 + u ^ 2 / 2 - (u - 1) ^ 2 / 2 := by ring
      _ ≤ 1 / 2 + u ^ 2 / 2 := sub_le_self _ (by positivity)
  have hexp_lam : Real.exp (lam * r) ≤ Real.exp (1 / 2) * Real.exp (u ^ 2 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact hlam_r.trans hu_half
  have hu2_exp : u ^ 2 ≤ 2 * Real.exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  have hr2 : r ^ 2 ≤ 2 * σ ^ 2 * Real.exp (u ^ 2 / 2) := by
    calc r ^ 2 = σ ^ 2 * u ^ 2 := by simp [u, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]
      _ ≤ σ ^ 2 * (2 * Real.exp (u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hu2_exp (sq_nonneg σ)
      _ = 2 * σ ^ 2 * Real.exp (u ^ 2 / 2) := by ring
  calc r ^ 2 * Real.exp (lam * r)
      ≤ (2 * σ ^ 2 * Real.exp (u ^ 2 / 2)) * (Real.exp (1 / 2) * Real.exp (u ^ 2 / 2)) :=
          mul_le_mul hr2 hexp_lam (Real.exp_pos _).le
            (by positivity)
    _ = 2 * Real.exp (1 / 2) * σ ^ 2 * (Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 2)) := by
          ring
    _ = 2 * Real.exp (1 / 2) * σ ^ 2 * Real.exp (r ^ 2 / σ ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          simp only [u, div_pow]
          ring

/-- For any norm-sub-Gaussian random vector `X` with parameter `σ` and any `lam ≤ 1 / σ`, the
exponentially weighted squared norm `ω ↦ ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)` is
`P`-integrable. -/
theorem integrable_norm_sq_mul_exp (h : HasNormSubgaussian X σ P) {lam : ℝ} (hlam : lam ≤ 1 / σ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)) P := by
  have hmeas :
      AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)) P :=
    ((h.aemeasurable_norm.pow_const 2).mul
      ((aemeasurable_const.mul h.aemeasurable_norm).exp)).aestronglyMeasurable
  refine (h.integrable_exp.const_mul (2 * Real.exp (1 / 2) * σ ^ 2)).mono' hmeas
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact norm_sq_mul_exp_le h.pos hlam (‖X ω‖) (norm_nonneg _)

/-- For any norm-sub-Gaussian random vector `X` with parameter `σ` and any `lam ≤ 1 / σ`, the
expectation of `‖X‖ ^ 2 * Real.exp (lam * ‖X‖)` is bounded by `9 * σ ^ 2`. -/
theorem integral_norm_sq_mul_exp_le (h : HasNormSubgaussian X σ P) {lam : ℝ} (hlam : lam ≤ 1 / σ) :
    ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P ≤ 9 * σ ^ 2 := by
  have hint_lhs : Integrable (fun ω ↦ ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖)) P :=
    h.integrable_norm_sq_mul_exp hlam
  have hint_rhs : Integrable (fun ω ↦ 2 * Real.exp (1 / 2) * σ ^ 2 *
      Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P :=
    h.integrable_exp.const_mul _
  have h_int : ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P ≤
      2 * Real.exp (1 / 2) * σ ^ 2 * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P := by
    calc ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P
        ≤ ∫ ω, 2 * Real.exp (1 / 2) * σ ^ 2 * Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P :=
            integral_mono hint_lhs hint_rhs fun ω ↦
              norm_sq_mul_exp_le h.pos hlam (‖X ω‖) (norm_nonneg _)
      _ = 2 * Real.exp (1 / 2) * σ ^ 2 * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P :=
            integral_const_mul _ _
  have h_exp_bound : 2 * Real.exp (3 / 2) ≤ 9 := by
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq_lt : (Real.exp (3 / 2 : ℝ)) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
      rw [hsq]
      calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := by
            gcongr
        _ < (9 / 2 : ℝ) ^ 2 := by norm_num
    have hhalf : Real.exp (3 / 2 : ℝ) ≤ 9 / 2 := by
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    linarith
  calc ∫ ω, ‖X ω‖ ^ 2 * Real.exp (lam * ‖X ω‖) ∂P
      ≤ 2 * Real.exp (1 / 2) * σ ^ 2 * ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P := h_int
    _ ≤ 2 * Real.exp (1 / 2) * σ ^ 2 * Real.exp 1 := by
          gcongr
          exact h.integral_exp_le
    _ = (2 * Real.exp (3 / 2)) * σ ^ 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) * Real.exp 1 = Real.exp (3 / 2 : ℝ) := by
            rw [← Real.exp_add]
            norm_num
          calc 2 * Real.exp (1 / 2) * σ ^ 2 * Real.exp 1
              = 2 * (Real.exp (1 / 2) * Real.exp 1) * σ ^ 2 := by ring
            _ = 2 * Real.exp (3 / 2) * σ ^ 2 := by rw [hexp]
    _ ≤ 9 * σ ^ 2 := mul_le_mul_of_nonneg_right h_exp_bound (sq_nonneg σ)

end Moments

section Tails

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {X : Ω → E} {σ : ℝ} {P : Measure Ω}

/-- Upper tail bound on `‖X‖ ^ 2` for a norm-sub-Gaussian random vector (closed threshold). -/
theorem measureReal_norm_sq_ge_le (h : HasNormSubgaussian X σ P) (s : ℝ) :
    P.real {ω | s ≤ ‖X ω‖ ^ 2} ≤ Real.exp (-s / σ ^ 2 + 1) := by
  have hσ : 0 < σ ^ 2 := sq_pos_of_pos h.pos
  have hset : {ω | s ≤ ‖X ω‖ ^ 2} =
      {ω | Real.exp (s / σ ^ 2) ≤ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, div_le_div_iff_of_pos_right hσ]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
    h.integrable_exp (Real.exp (s / σ ^ 2))
  rw [← hset] at hmarkov
  have hle : Real.exp (s / σ ^ 2) * P.real {ω | s ≤ ‖X ω‖ ^ 2} ≤ Real.exp 1 :=
    hmarkov.trans h.integral_exp_le
  have hdiv := (le_div_iff₀' (Real.exp_pos (s / σ ^ 2))).mpr hle
  rw [← Real.exp_sub] at hdiv
  exact hdiv.trans_eq (congrArg Real.exp (by ring))

/-- Upper tail bound on `‖X‖ ^ 2` for a norm-sub-Gaussian random vector (strict threshold). -/
theorem measureReal_norm_sq_gt_le (h : HasNormSubgaussian X σ P) (s : ℝ) :
    P.real {ω | s < ‖X ω‖ ^ 2} ≤ Real.exp (-s / σ ^ 2 + 1) := by
  have hfin : IsFiniteMeasure P := h.isFiniteMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (h.measureReal_norm_sq_ge_le s)

/-- High-probability level-`δ` tail bound on `‖X‖ ^ 2` for a norm-sub-Gaussian random vector. -/
theorem measureReal_norm_sq_gt_delta_le (h : HasNormSubgaussian X σ P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | σ ^ 2 * Real.log (Real.exp 1 / δ) < ‖X ω‖ ^ 2} ≤ δ := by
  refine (h.measureReal_norm_sq_gt_le (σ ^ 2 * Real.log (Real.exp 1 / δ))).trans_eq ?_
  have hσ : σ ^ 2 ≠ 0 := pow_ne_zero 2 h.pos.ne'
  rw [neg_div, mul_div_cancel_left₀ _ hσ, Real.log_div (Real.exp_pos 1).ne' hδ.ne',
    Real.log_exp, show -(1 - Real.log δ) + 1 = Real.log δ by ring, Real.exp_log hδ]

end Tails

end HasNormSubgaussian

section Witnesses

/-- The identity random variable on `ℝ` under the Rademacher law is norm-sub-Gaussian with
parameter `1`. -/
theorem hasNormSubgaussian_id_rademacherMeasure :
    HasNormSubgaussian id 1 TauCeti.Probability.rademacherMeasure := by
  refine ⟨one_pos, TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp only [id_eq, Real.norm_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), neg_neg,
    Real.norm_of_nonneg zero_le_one, one_pow, div_one, smul_eq_mul]
  linarith

/-- The constant random variable `2` under the Rademacher law is not norm-sub-Gaussian with
parameter `1`. -/
theorem not_hasNormSubgaussian_const_two_one :
    ¬ HasNormSubgaussian (fun _ : ℝ ↦ (2 : ℝ)) 1 TauCeti.Probability.rademacherMeasure := by
  intro h
  have hle := h.integral_exp_le
  rw [TauCeti.Probability.integral_rademacherMeasure] at hle
  simp only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), one_pow, div_one,
    smul_eq_mul] at hle
  norm_num at hle
  have hexp : Real.exp 4 ≤ Real.exp 1 := by linarith
  have h4 : (4 : ℝ) ≤ 1 := Real.exp_le_exp.mp hexp
  norm_num at h4

end Witnesses

end ProbabilityTheory
