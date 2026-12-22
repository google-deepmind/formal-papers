module

public import PaperLib.Probability.Concentration.Bennett

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Stopped Sequential Conditional Chernoff Bounds

This module develops stopped sequential (martingale-filtration) lower-tail and upper-tail
conditional Chernoff bounds for `[0, 1]`-valued adapted random variables on a nested sequence of
stopping events `A n ⊆ ... ⊆ A 1 ⊆ A 0 = Set.univ`, extending the independent multiplicative
Chernoff inequalities of `PaperLib.Probability.Concentration.MultiplicativeChernoff` to arbitrary
dependent filtrations with predictable stopping:

- **Deterministic algebraic inequalities**:
  - `exp (-u) ≤ 1 - u + u ^ 2 / 2` and `1 - p + p * exp (-u) ≤ exp (-p * u + p * u ^ 2 / 2)` for
    `u ≥ 0`, `p ≥ 0`;
  - quadratic lower-tail tilt product bound
    `exp ((ε / p) * (p - ε)) * (1 - p + p * exp (-(ε / p))) ≤ exp (-(ε ^ 2 / (2 * p)))` for
    `p > 0`, `ε ≥ 0`;
  - sharper lower-tail Bennett-rate bound `exp (-p * bennettRate (-ε / p))` (`0 < p`, `0 ≤ ε < p`)
    dominating `exp (-(ε ^ 2 / (2 * p)))`;
  - symmetric upper-tail Bennett-rate and rational Bernstein bounds
    `exp (-p * bennettRate (ε / p)) ≤ exp (-ε ^ 2 / (2 * p + 2 * ε / 3))` (`0 < p`, `0 ≤ ε`).
- **One-step conditional MGF bounds**:
  - general unit-interval conditional chord bound
    `P[fun ω ↦ exp (t * J ω) | m₀] ≤ᵐ[P] fun ω ↦ 1 + P[J | m₀] ω * (exp t - 1)` for all `t : ℝ`;
  - event-localized lower-tail and upper-tail conditional MGF bounds on `m₀`-measurable events `A`.
- **Stopped sequential conditional MGF and Chernoff inequalities**:
  - backward-induction conditional MGF bounds for nested predictable stopping events
    `A (j + 1) ⊆ A j`, `MeasurableSet[ℋ j] (A (j + 1))`, `A 0 = Set.univ`;
  - lower-tail conditional, `ℋ 0`-event-integrated, unconditional, and fixed-event (`A k = univ`)
    Chernoff bounds with both quadratic rate `exp (-(n : ℝ) * ε ^ 2 / (2 * p))` (`0 < p ≤ 1`,
    `0 ≤ ε`, weak `≤` and strict `<` variants) and sharper Bennett rate
    `exp (-(n : ℝ) * p * bennettRate (-ε / p))` (`0 < p ≤ 1`, `0 ≤ ε < p`);
  - symmetric upper-tail conditional, `ℋ 0`-event-integrated, unconditional, and fixed-event
    Chernoff bounds with both Bennett rate `exp (-(n : ℝ) * p * bennettRate (ε / p))` and rational
    Bernstein rate `exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3))` (`0 < p`, `0 ≤ ε`).
- **Non-vacuity and sharpness witnesses on `Fin 2 → Bool`**:
  - positive dependent stopping witness where `A 2` depends nontrivially on `J 0` (not independent)
    and is essential for the step-1 conditional drift bound;
  - negative sharpness witnesses showing that dropping nesting `A (j + 1) ⊆ A j` violates the
    unconditional Chernoff bound and dropping predictability `MeasurableSet[ℋ j] (A (j + 1))`
    violates the one-step conditional MGF bound.

## Main declarations

- `ProbabilityTheory.exp_neg_le_one_sub_add_sq_div_two`,
  `ProbabilityTheory.one_sub_add_mul_exp_neg_le_exp`,
  `ProbabilityTheory.exp_mul_one_sub_add_mul_exp_neg_le`,
  `ProbabilityTheory.exp_neg_log_mul_one_sub_add_mul_exp_le_bennettRate`,
  `ProbabilityTheory.exp_neg_mul_bennettRate_neg_div_le`,
  `ProbabilityTheory.exp_neg_log_mul_one_sub_add_mul_exp_pos_le_bennettRate`,
  `ProbabilityTheory.exp_neg_mul_bennettRate_div_le`: deterministic algebraic tilt and rate bounds.
- `ProbabilityTheory.condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one`,
  `ProbabilityTheory.condExp_indicator_exp_neg_mul_le_of_le_condExp`,
  `ProbabilityTheory.condExp_indicator_exp_mul_le_of_condExp_le`: one-step conditional MGF bounds.
- `ProbabilityTheory.condExp_indicator_exp_neg_mul_sum_range_le`,
  `ProbabilityTheory.condExp_indicator_exp_mul_sum_range_le`: stopped sequential conditional MGF
  bounds by backward induction.
- `ProbabilityTheory.condExp_indicator_sum_range_le_le_exp_bennettRate`,
  `ProbabilityTheory.condExp_indicator_sum_range_le_le_exp`,
  `ProbabilityTheory.condExp_indicator_sum_range_lt_le_exp`,
  `ProbabilityTheory.measureReal_inter_sum_range_le_le_exp_bennettRate`,
  `ProbabilityTheory.measureReal_inter_sum_range_le_le_exp`,
  `ProbabilityTheory.measureReal_inter_sum_range_lt_le_exp`,
  `ProbabilityTheory.measureReal_stopped_sum_range_le_le_exp_bennettRate`,
  `ProbabilityTheory.measureReal_stopped_sum_range_le_le_exp`,
  `ProbabilityTheory.measureReal_stopped_sum_range_lt_le_exp`,
  `ProbabilityTheory.measureReal_sum_range_le_le_exp_of_le_condExp`: stopped sequential lower-tail
  Chernoff bounds.
- `ProbabilityTheory.condExp_indicator_sum_range_ge_le_exp_bennettRate`,
  `ProbabilityTheory.condExp_indicator_sum_range_ge_le_exp`,
  `ProbabilityTheory.measureReal_inter_sum_range_ge_le_exp_bennettRate`,
  `ProbabilityTheory.measureReal_inter_sum_range_ge_le_exp`,
  `ProbabilityTheory.measureReal_stopped_sum_range_ge_le_exp_bennettRate`,
  `ProbabilityTheory.measureReal_stopped_sum_range_ge_le_exp`,
  `ProbabilityTheory.measureReal_sum_range_ge_le_exp_of_condExp_le`: stopped sequential upper-tail
  Chernoff bounds.
- `ProbabilityTheory.exists_nontrivial_sequential_chernoff_dependent_witness`,
  `ProbabilityTheory.exists_nonnested_violates_sequential_chernoff`,
  `ProbabilityTheory.exists_nonpredictable_violates_oneStep_condExp_mgf`: non-vacuity and
  sharpness witnesses on `Fin 2 → Bool`.

## References

* Zheyang Xiong, Fangshuo Liao, Anastasios Kyrillidis, *Strong Lottery Ticket Hypothesis with
  $\varepsilon$--perturbation*, arXiv:2210.16589 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### Deterministic algebraic tilt and rate inequalities -/

section AlgebraicInequalities

/-- Second-order Taylor upper bound for `exp (-u)` on `[0, ∞)`:
`exp (-u) ≤ 1 - u + u ^ 2 / 2` for every `u ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hmono := monotone_intervalIntegral_bennettKernel (neg_nonpos.mpr hu)
  have hzero : (∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * 0)) = 1 / 2 := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, integral_id]
    norm_num
  have hphi := bennettPhi_eq_sq_mul_intervalIntegral (-u)
  rw [bennettPhi_def] at hphi
  have hle : Real.exp (-u) - 1 - (-u) ≤ (-u) ^ 2 * (1 / 2) := by
    rw [hphi]
    exact mul_le_mul_of_nonneg_left (hzero ▸ hmono) (sq_nonneg (-u))
  linarith

/-- For every `p ≥ 0` and `u ≥ 0`,
`1 - p + p * exp (-u) ≤ exp (-p * u + p * u ^ 2 / 2)`. -/
theorem one_sub_add_mul_exp_neg_le_exp {p u : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) :
    1 - p + p * Real.exp (-u) ≤ Real.exp (-p * u + p * u ^ 2 / 2) := by
  have h1 : p * Real.exp (-u) ≤ p * (1 - u + u ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (exp_neg_le_one_sub_add_sq_div_two hu) hp
  have h2 := Real.add_one_le_exp (-p * u + p * u ^ 2 / 2)
  linarith

/-- **Quadratic lower-tail tilt product inequality**: for every `p > 0` and `ε ≥ 0`,
`exp ((ε / p) * (p - ε)) * (1 - p + p * exp (-(ε / p))) ≤ exp (-(ε ^ 2 / (2 * p)))`. -/
theorem exp_mul_one_sub_add_mul_exp_neg_le {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    Real.exp ((ε / p) * (p - ε)) * (1 - p + p * Real.exp (-(ε / p))) ≤
      Real.exp (-(ε ^ 2 / (2 * p))) := by
  have hu : 0 ≤ ε / p := div_nonneg hε hp.le
  calc
    Real.exp ((ε / p) * (p - ε)) * (1 - p + p * Real.exp (-(ε / p)))
      ≤ Real.exp ((ε / p) * (p - ε)) * Real.exp (-p * (ε / p) + p * (ε / p) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (one_sub_add_mul_exp_neg_le_exp hp.le hu) (Real.exp_pos _).le
    _ = Real.exp (-(ε ^ 2 / (2 * p))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hp.ne']
        ring

/-- **Bennett-rate lower-tail tilt product inequality**: for `0 < p` and `ε < p`, at the optimal
tilt `u = -log (1 - ε / p)`,
`exp ((-log (1 - ε / p)) * (p - ε)) * (1 - p + p * exp (log (1 - ε / p))) ≤
  exp (-p * bennettRate (-ε / p))`. -/
theorem exp_neg_log_mul_one_sub_add_mul_exp_le_bennettRate {p ε : ℝ} (hp : 0 < p)
    (hεp : ε < p) :
    Real.exp ((-Real.log (1 - ε / p)) * (p - ε)) *
        (1 - p + p * Real.exp (-(-Real.log (1 - ε / p)))) ≤
      Real.exp (-p * bennettRate (-ε / p)) := by
  have hq : 0 < 1 - ε / p := by
    rw [sub_pos, div_lt_one hp]
    exact hεp
  have hlin : 1 - p + p * Real.exp (-(-Real.log (1 - ε / p))) = 1 - ε := by
    rw [neg_neg, Real.exp_log hq]
    field_simp [hp.ne']
    ring
  calc
    Real.exp ((-Real.log (1 - ε / p)) * (p - ε)) *
        (1 - p + p * Real.exp (-(-Real.log (1 - ε / p))))
      = Real.exp ((-Real.log (1 - ε / p)) * (p - ε)) * (1 - ε) := by rw [hlin]
    _ ≤ Real.exp ((-Real.log (1 - ε / p)) * (p - ε)) * Real.exp (-ε) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-ε)]) (Real.exp_pos _).le
    _ = Real.exp (-p * bennettRate (-ε / p)) := by
        rw [← Real.exp_add]
        congr 1
        rw [bennettRate_def]
        have harg : 1 + -ε / p = 1 - ε / p := by ring
        rw [harg]
        field_simp [hp.ne']
        ring

/-- Lower-tail Bennett rate dominates the quadratic rate: for `0 < p`, `0 ≤ ε`, and `ε < p`,
`exp (-p * bennettRate (-ε / p)) ≤ exp (-(ε ^ 2 / (2 * p)))`. -/
theorem exp_neg_mul_bennettRate_neg_div_le {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hεp : ε < p) :
    Real.exp (-p * bennettRate (-ε / p)) ≤ Real.exp (-(ε ^ 2 / (2 * p))) := by
  have hrate := mul_le_mul_of_nonneg_left
    (sq_div_two_le_bennettRate_neg (div_nonneg hε hp.le) ((div_lt_one hp).mpr hεp)) hp.le
  have harg : -(ε / p) = -ε / p := by ring
  rw [harg] at hrate
  have halg : p * ((ε / p) ^ 2 / 2) = ε ^ 2 / (2 * p) := by
    field_simp [hp.ne']
  rw [halg] at hrate
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Bennett-rate upper-tail tilt product inequality**: for `0 < p` and `0 ≤ ε`, at the optimal
tilt `u = log (1 + ε / p) ≥ 0`,
`exp (-(log (1 + ε / p)) * (p + ε)) * (1 - p + p * exp (log (1 + ε / p))) ≤
  exp (-p * bennettRate (ε / p))`. -/
theorem exp_neg_log_mul_one_sub_add_mul_exp_pos_le_bennettRate {p ε : ℝ} (hp : 0 < p)
    (hε : 0 ≤ ε) :
    Real.exp (-(Real.log (1 + ε / p)) * (p + ε)) *
        (1 - p + p * Real.exp (Real.log (1 + ε / p))) ≤
      Real.exp (-p * bennettRate (ε / p)) := by
  have hq : 0 < 1 + ε / p := by positivity
  have hlin : 1 - p + p * Real.exp (Real.log (1 + ε / p)) = 1 + ε := by
    rw [Real.exp_log hq]
    field_simp [hp.ne']
    ring
  calc
    Real.exp (-(Real.log (1 + ε / p)) * (p + ε)) *
        (1 - p + p * Real.exp (Real.log (1 + ε / p)))
      = Real.exp (-(Real.log (1 + ε / p)) * (p + ε)) * (1 + ε) := by rw [hlin]
    _ ≤ Real.exp (-(Real.log (1 + ε / p)) * (p + ε)) * Real.exp ε :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ε]) (Real.exp_pos _).le
    _ = Real.exp (-p * bennettRate (ε / p)) := by
        rw [← Real.exp_add]
        congr 1
        rw [bennettRate_def]
        field_simp [hp.ne']
        ring

/-- Upper-tail Bennett rate dominates the rational Bernstein rate: for `0 < p` and `0 ≤ ε`,
`exp (-p * bennettRate (ε / p)) ≤ exp (-ε ^ 2 / (2 * p + 2 * ε / 3))`. -/
theorem exp_neg_mul_bennettRate_div_le {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    Real.exp (-p * bennettRate (ε / p)) ≤ Real.exp (-ε ^ 2 / (2 * p + 2 * ε / 3)) := by
  have hrate := mul_le_mul_of_nonneg_left
    (bernstein_rate_le_bennettRate (div_nonneg hε hp.le)) hp.le
  have hden1 : 2 * (1 + ε / p / 3) ≠ 0 := by positivity
  have hden2 : 2 * p + 2 * ε / 3 ≠ 0 := by positivity
  have halg : p * ((ε / p) ^ 2 / (2 * (1 + ε / p / 3))) = ε ^ 2 / (2 * p + 2 * ε / 3) := by
    field_simp [hp.ne', hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(ε ^ 2 / (2 * p + 2 * ε / 3)) = -ε ^ 2 / (2 * p + 2 * ε / 3) := by ring
  linarith

end AlgebraicInequalities

/-! ### One-step conditional MGF bounds on `[0, 1]` -/

section OneStepConditionalMGF

variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

private lemma integrable_exp_mul_of_ae_mem_Icc_finite {J : Ω → ℝ} (hJ : AEMeasurable J P)
    (h01 : ∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * J ω)) P := by
  refine Integrable.of_bound
    (Real.measurable_exp.comp_aemeasurable (hJ.const_mul t)).aestronglyMeasurable
    (1 + |Real.exp t - 1|) ?_
  filter_upwards [h01] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hchord := exp_mul_le_one_add_mul_exp_sub_one hω t
  have hmul : J ω * (Real.exp t - 1) ≤ |Real.exp t - 1| := by
    calc
      J ω * (Real.exp t - 1) ≤ J ω * |Real.exp t - 1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hω.1
      _ ≤ 1 * |Real.exp t - 1| := mul_le_mul_of_nonneg_right hω.2 (abs_nonneg _)
      _ = |Real.exp t - 1| := one_mul _
  linarith

/-- **One-step conditional unit-interval chord bound**: for any sub-σ-algebra `m₀ ≤ mΩ`, finite
measure `P`, and a.e.-measurable `[0, 1]`-valued random variable `J`, for every real tilt `t : ℝ`,
`P[fun ω ↦ exp (t * J ω) | m₀] ≤ᵐ[P] fun ω ↦ 1 + P[J | m₀] ω * (exp t - 1)`. -/
theorem condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one (hm₀ : m₀ ≤ mΩ) {J : Ω → ℝ}
    (hJ : AEMeasurable J P) (h01 : ∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    P[fun ω ↦ Real.exp (t * J ω) | m₀] ≤ᵐ[P]
      fun ω ↦ 1 + P[J | m₀] ω * (Real.exp t - 1) := by
  have hJ_int : Integrable J P := Integrable.of_mem_Icc 0 1 hJ h01
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * J ω)) P :=
    integrable_exp_mul_of_ae_mem_Icc_finite hJ h01 t
  have hpt : (fun ω ↦ Real.exp (t * J ω)) ≤ᵐ[P] fun ω ↦ 1 + (Real.exp t - 1) * J ω := by
    filter_upwards [h01] with ω hω
    linarith [exp_mul_le_one_add_mul_exp_sub_one hω t]
  have hmono := condExp_mono (m := m₀) hexp_int
    ((integrable_const (1 : ℝ)).add (hJ_int.const_mul (Real.exp t - 1))) hpt
  have hadd := condExp_add (integrable_const (1 : ℝ)) (hJ_int.const_mul (Real.exp t - 1)) m₀
  rw [condExp_const hm₀] at hadd
  filter_upwards [hmono, hadd, condExp_smul (m := m₀) (μ := P) (Real.exp t - 1) J] with ω h1 h2 h3
  have h3' : P[fun x ↦ (Real.exp t - 1) * J x | m₀] ω = (Real.exp t - 1) * P[J | m₀] ω := h3
  rw [h2, Pi.add_apply, h3'] at h1
  linarith

/-- **One-step lower-tail conditional MGF bound on an `m₀`-measurable event**: if `m₀ ≤ mΩ`, `A` is
`m₀`-measurable, `J` is a.e. measurable with values in `[0, 1]` a.e., and `p ≤ P[J | m₀]` a.e. on
`A`, then for every `u ≥ 0`,
`P[A.indicator (fun ω ↦ exp (-u * J ω)) | m₀] ≤ᵐ[P] A.indicator (fun _ ↦ 1 - p + p * exp (-u))`. -/
theorem condExp_indicator_exp_neg_mul_le_of_le_condExp (hm₀ : m₀ ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[m₀] A) {J : Ω → ℝ} (hJ : AEMeasurable J P)
    (h01 : ∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) {p u : ℝ} (hu : 0 ≤ u)
    (hcond : ∀ᵐ ω ∂P, ω ∈ A → p ≤ P[J | m₀] ω) :
    P[A.indicator (fun ω ↦ Real.exp (-u * J ω)) | m₀] ≤ᵐ[P]
      A.indicator (fun _ ↦ 1 - p + p * Real.exp (-u)) := by
  have hexp_int := integrable_exp_mul_of_ae_mem_Icc_finite hJ h01 (-u)
  have hneg : Real.exp (-u) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  filter_upwards [condExp_indicator hexp_int hA,
    condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one hm₀ hJ h01 (-u), hcond] with ω h1 h2 h3
  rw [h1]
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    have hmul : P[J | m₀] ω * (Real.exp (-u) - 1) ≤ p * (Real.exp (-u) - 1) :=
      mul_le_mul_of_nonpos_right (h3 hω) hneg
    linarith
  · simp only [Set.indicator_of_notMem hω, le_refl]

/-- **One-step upper-tail conditional MGF bound on an `m₀`-measurable event**: if `m₀ ≤ mΩ`, `A` is
`m₀`-measurable, `J` is a.e. measurable with values in `[0, 1]` a.e., and `P[J | m₀] ≤ p` a.e. on
`A`, then for every `u ≥ 0`,
`P[A.indicator (fun ω ↦ exp (u * J ω)) | m₀] ≤ᵐ[P] A.indicator (fun _ ↦ 1 - p + p * exp u)`. -/
theorem condExp_indicator_exp_mul_le_of_condExp_le (hm₀ : m₀ ≤ mΩ) {A : Set Ω}
    (hA : MeasurableSet[m₀] A) {J : Ω → ℝ} (hJ : AEMeasurable J P)
    (h01 : ∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) {p u : ℝ} (hu : 0 ≤ u)
    (hcond : ∀ᵐ ω ∂P, ω ∈ A → P[J | m₀] ω ≤ p) :
    P[A.indicator (fun ω ↦ Real.exp (u * J ω)) | m₀] ≤ᵐ[P]
      A.indicator (fun _ ↦ 1 - p + p * Real.exp u) := by
  have hexp_int := integrable_exp_mul_of_ae_mem_Icc_finite hJ h01 u
  have hpos : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  filter_upwards [condExp_indicator hexp_int hA,
    condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one hm₀ hJ h01 u, hcond] with ω h1 h2 h3
  rw [h1]
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    have hmul : P[J | m₀] ω * (Real.exp u - 1) ≤ p * (Real.exp u - 1) :=
      mul_le_mul_of_nonneg_right (h3 hω) hpos
    linarith
  · simp only [Set.indicator_of_notMem hω, le_refl]

end OneStepConditionalMGF

/-! ### Stopped sequential conditional MGF and Chernoff bounds -/

section SequentialChernoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma le_of_step_mono {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {i j : ℕ} (hij : i ≤ j) : ℋ i ≤ ℋ j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hℋ_mono _)

private lemma measurableSet_stoppedEvent {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) :
    ∀ n, MeasurableSet[mΩ] (A n)
  | 0 => hA0 ▸ MeasurableSet.univ
  | n + 1 => hℋ_le n _ (hA_meas n)

private lemma stronglyMeasurable_sum_range {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) :
    StronglyMeasurable[ℋ n] (fun ω ↦ ∑ j ∈ Finset.range n, J j ω) :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    (hJ_meas j).mono (le_of_step_mono hℋ_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

private lemma integrable_indicator_exp_mul_sum_range [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (n : ℕ) :
    Integrable ((A n).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω))) P := by
  have hS_meas : StronglyMeasurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.range n, J j ω) :=
    (stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)
  have hA_m : MeasurableSet[mΩ] (A n) := measurableSet_stoppedEvent hℋ_le hA0 hA_meas n
  refine Integrable.of_bound
    ((Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul t)).indicator
      hA_m).aestronglyMeasurable
    (Real.exp (|t| * (n : ℝ))) ?_
  have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, J j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ hJ01 j
  filter_upwards [hall] with ω hω
  by_cases hωA : ω ∈ A n
  · simp only [Set.indicator_of_mem hωA, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, J j ω :=
      Finset.sum_nonneg fun j hj ↦ (hω j hj).1
    have hsum_le : ∑ j ∈ Finset.range n, J j ω ≤ (n : ℝ) := by
      simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun j ↦ J j ω) 1
        fun j hj ↦ (hω j hj).2
    refine Real.exp_le_exp.mpr ?_
    calc
      t * ∑ j ∈ Finset.range n, J j ω ≤ |t| * ∑ j ∈ Finset.range n, J j ω :=
        mul_le_mul_of_nonneg_right (le_abs_self t) hsum_nn
      _ ≤ |t| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)
  · simp only [Set.indicator_of_notMem hωA, norm_zero]
    exact (Real.exp_pos _).le

private lemma condExp_indicator_exp_mul_sum_range_le_of_oneStep [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {t c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hstep : ∀ j < n, P[(A (j + 1)).indicator (fun ω ↦ Real.exp (t * J j ω)) | ℋ j] ≤ᵐ[P]
      (A (j + 1)).indicator (fun _ ↦ c)) :
    P[(A n).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω)) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ c ^ n := by
  induction n with
  | zero =>
    simp only [hA0, Set.indicator_univ, Finset.range_zero, Finset.sum_empty, mul_zero,
      Real.exp_zero, pow_zero]
    rw [condExp_const (hℋ_le 0)]
  | succ n ih =>
    have hIH := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    let F : Ω → ℝ :=
      (A (n + 1)).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω))
    let G : Ω → ℝ := (A (n + 1)).indicator (fun ω ↦ Real.exp (t * J n ω))
    have hF_meas : StronglyMeasurable[ℋ n] F :=
      (Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).const_mul t)).indicator (hA_meas n)
    have hprod_eq :
        (A (n + 1)).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range (n + 1), J j ω)) =
          F * G := by
      ext ω
      by_cases hω : ω ∈ A (n + 1)
      · simp [F, G, Set.indicator_of_mem hω, Finset.sum_range_succ, mul_add, Real.exp_add]
      · simp [F, G, Set.indicator_of_notMem hω]
    have hprod_int : Integrable (F * G) P := by
      rw [← hprod_eq]
      exact integrable_indicator_exp_mul_sum_range hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 t (n + 1)
    have hG_int : Integrable G P :=
      (integrable_exp_mul_of_ae_mem_Icc_finite ((hJ_meas n).mono (hℋ_le (n + 1))).aemeasurable
        (hJ01 n) t).indicator (hℋ_le n _ (hA_meas n))
    have hAn_int :
        Integrable ((A n).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω))) P :=
      integrable_indicator_exp_mul_sum_range hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 t n
    have hstep_n :
        P[F * G | ℋ n] ≤ᵐ[P]
          c • (A n).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω)) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hF_meas hprod_int hG_int,
        hstep n (Nat.lt_succ_self n)] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hω : ω ∈ A (n + 1)
      · have hωn : ω ∈ A n := hA_anti n hω
        have hF_val : F ω = Real.exp (t * ∑ j ∈ Finset.range n, J j ω) :=
          Set.indicator_of_mem hω _
        have h2' : P[G | ℋ n] ω ≤ c := by simpa [G, Set.indicator_of_mem hω] using h2
        rw [hF_val, Set.indicator_of_mem hωn]
        exact (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have hF_zero : F ω = 0 := Set.indicator_of_notMem hω _
        rw [hF_zero, zero_mul]
        exact mul_nonneg hc (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)
    have htower : P[F * G | ℋ 0] =ᵐ[P] P[P[F * G | ℋ n] | ℋ 0] :=
      (condExp_condExp_of_le (le_of_step_mono hℋ_mono (Nat.zero_le n)) (hℋ_le n)).symm
    rw [hprod_eq]
    filter_upwards [htower,
      condExp_mono (m := ℋ 0) integrable_condExp (hAn_int.const_mul c) hstep_n,
      condExp_smul (m := ℋ 0) (μ := P) c
        ((A n).indicator (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω))), hIH] with
        ω h1 h2 h3 h4
    have h3' :
        P[c • (A n).indicator (fun ω' ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω')) | ℋ 0] ω =
          c * P[(A n).indicator (fun ω' ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω')) | ℋ 0] ω :=
      h3
    calc
      P[F * G | ℋ 0] ω = P[P[F * G | ℋ n] | ℋ 0] ω := h1
      _ ≤ c * P[(A n).indicator
            (fun ω' ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω')) | ℋ 0] ω := by
          rw [← h3']; exact h2
      _ ≤ c * c ^ n := mul_le_mul_of_nonneg_left h4 hc
      _ = c ^ (n + 1) := by rw [pow_succ']

/-- **Stopped sequential lower-tail conditional MGF bound**: let `ℋ` be a monotone filtration with
`ℋ j ≤ mΩ`, `A` a nested predictable stopping sequence (`A 0 = univ`, `A (j + 1) ⊆ A j`,
`MeasurableSet[ℋ j] (A (j + 1))`), and `J` an adapted `[0, 1]`-valued sequence satisfying
`p ≤ P[J j | ℋ j]` a.e. on `A (j + 1)` for `j < n` (`p ∈ [0, 1]`). Then for every `u ≥ 0`,
`P[(A n).indicator (fun ω ↦ exp (-u * ∑ j ∈ range n, J j ω)) | ℋ 0] ≤ᵐ[P]
  fun _ ↦ (1 - p + p * exp (-u)) ^ n`. -/
theorem condExp_indicator_exp_neg_mul_sum_range_le [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P[(A n).indicator (fun ω ↦ Real.exp (-u * ∑ j ∈ Finset.range n, J j ω)) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ (1 - p + p * Real.exp (-u)) ^ n := by
  have hc : 0 ≤ 1 - p + p * Real.exp (-u) := by
    have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have h2 : 0 ≤ p * Real.exp (-u) := mul_nonneg hp.1 (Real.exp_pos _).le
    linarith
  exact condExp_indicator_exp_mul_sum_range_le_of_oneStep hℋ_mono hℋ_le hA0 hA_anti hA_meas
    hJ_meas hJ01 hc n fun j hj ↦
      condExp_indicator_exp_neg_mul_le_of_le_condExp (hℋ_le j) (hA_meas j)
        ((hJ_meas j).mono (hℋ_le (j + 1))).aemeasurable (hJ01 j) hu (hcond j hj)

/-- **Stopped sequential upper-tail conditional MGF bound**: let `ℋ` be a monotone filtration with
`ℋ j ≤ mΩ`, `A` a nested predictable stopping sequence (`A 0 = univ`, `A (j + 1) ⊆ A j`,
`MeasurableSet[ℋ j] (A (j + 1))`), and `J` an adapted `[0, 1]`-valued sequence satisfying
`P[J j | ℋ j] ≤ p` a.e. on `A (j + 1)` for `j < n` (`0 ≤ p`). Then for every `u ≥ 0`,
`P[(A n).indicator (fun ω ↦ exp (u * ∑ j ∈ range n, J j ω)) | ℋ 0] ≤ᵐ[P]
  fun _ ↦ (1 - p + p * exp u) ^ n`. -/
theorem condExp_indicator_exp_mul_sum_range_le [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p u : ℝ} (hp : 0 ≤ p)
    (hu : 0 ≤ u) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P[(A n).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω)) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ (1 - p + p * Real.exp u) ^ n := by
  have hc : 0 ≤ 1 - p + p * Real.exp u := by
    have h1 : 0 ≤ p * (Real.exp u - 1) := mul_nonneg hp (sub_nonneg.mpr (Real.one_le_exp hu))
    linarith
  exact condExp_indicator_exp_mul_sum_range_le_of_oneStep hℋ_mono hℋ_le hA0 hA_anti hA_meas
    hJ_meas hJ01 hc n fun j hj ↦
      condExp_indicator_exp_mul_le_of_condExp_le (hℋ_le j) (hA_meas j)
        ((hJ_meas j).mono (hℋ_le (j + 1))).aemeasurable (hJ01 j) hu (hcond j hj)

private lemma condExp_indicator_event_le_of_exp_le [IsFiniteMeasure P]
    {m₀ : MeasurableSpace Ω} {E An : Set Ω} (hE : MeasurableSet[mΩ] E)
    {S : Ω → ℝ} {t θ B : ℝ} (hMGF_int : Integrable (An.indicator (fun ω ↦ Real.exp (t * S ω))) P)
    (hMGF : P[An.indicator (fun ω ↦ Real.exp (t * S ω)) | m₀] ≤ᵐ[P] fun _ ↦ B)
    (hdom : ∀ ω ∈ E, ω ∈ An ∧ Real.exp (t * θ) ≤ Real.exp (t * S ω)) :
    P[E.indicator (1 : Ω → ℝ) | m₀] ≤ᵐ[P] fun _ ↦ Real.exp (-(t * θ)) * B := by
  have hE_int : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hE
  have hpt : E.indicator (1 : Ω → ℝ) ≤ᵐ[P]
      Real.exp (-(t * θ)) • An.indicator (fun ω ↦ Real.exp (t * S ω)) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ E
    · obtain ⟨hωA, hle⟩ := hdom ω hω
      simp only [Set.indicator_of_mem hω, Pi.one_apply, Set.indicator_of_mem hωA]
      calc
        (1 : ℝ) = Real.exp (-(t * θ)) * Real.exp (t * θ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-(t * θ)) * Real.exp (t * S ω) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    · simp only [Set.indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)
  filter_upwards [condExp_mono (m := m₀) hE_int (hMGF_int.const_mul _) hpt,
    condExp_smul (m := m₀) (μ := P) (Real.exp (-(t * θ)))
      (An.indicator (fun ω ↦ Real.exp (t * S ω))), hMGF] with ω h1 h2 h3
  have h2' :
      P[Real.exp (-(t * θ)) • An.indicator (fun ω' ↦ Real.exp (t * S ω')) | m₀] ω =
        Real.exp (-(t * θ)) * P[An.indicator (fun ω' ↦ Real.exp (t * S ω')) | m₀] ω := h2
  calc
    P[E.indicator (1 : Ω → ℝ) | m₀] ω
      ≤ Real.exp (-(t * θ)) * P[An.indicator (fun ω' ↦ Real.exp (t * S ω')) | m₀] ω := by
        rw [← h2']; exact h1
    _ ≤ Real.exp (-(t * θ)) * B := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

private lemma measureReal_inter_le_of_condExp_indicator_le [IsFiniteMeasure P]
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ) {G E : Set Ω}
    (hG : MeasurableSet[m₀] G) (hE : MeasurableSet[mΩ] E) {C : ℝ}
    (hce : P[E.indicator (1 : Ω → ℝ) | m₀] ≤ᵐ[P] fun _ ↦ C) :
    P.real (G ∩ E) ≤ P.real G * C := by
  have hE_int : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hE
  have hG_mΩ : MeasurableSet[mΩ] G := hm₀ G hG
  have hLHS : ∫ ω in G, P[E.indicator (1 : Ω → ℝ) | m₀] ω ∂P = P.real (G ∩ E) := by
    rw [setIntegral_condExp hm₀ hE_int hG, ← integral_indicator hG_mΩ, Set.indicator_indicator,
      integral_indicator_one (hG_mΩ.inter hE)]
  have hRHS : ∫ _ω in G, C ∂P = P.real G * C := by
    rw [setIntegral_const, smul_eq_mul]
  rw [← hLHS, ← hRHS]
  exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn
    (integrable_const C).integrableOn (ae_restrict_of_ae hce)

private lemma measurableSet_stoppedEvent_inter_le {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω}
    (hA0 : A 0 = Set.univ) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) (θ : ℝ) :
    MeasurableSet[mΩ] (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ θ}) :=
  (measurableSet_stoppedEvent hℋ_le hA0 hA_meas n).inter
    (measurableSet_le ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable
      measurable_const)

private lemma measurableSet_stoppedEvent_inter_lt {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω}
    (hA0 : A 0 = Set.univ) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) (θ : ℝ) :
    MeasurableSet[mΩ] (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < θ}) :=
  (measurableSet_stoppedEvent hℋ_le hA0 hA_meas n).inter
    (measurableSet_lt ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable
      measurable_const)

private lemma measurableSet_stoppedEvent_inter_ge {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω}
    (hA0 : A 0 = Set.univ) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) (θ : ℝ) :
    MeasurableSet[mΩ] (A n ∩ {ω | θ ≤ ∑ j ∈ Finset.range n, J j ω}) :=
  (measurableSet_stoppedEvent hℋ_le hA0 hA_meas n).inter
    (measurableSet_le measurable_const
      ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable)

/-! #### Lower-tail stopped sequential Chernoff bounds -/

/-- **Lower-tail Bennett-rate conditional sequential Chernoff bound**: for `p ∈ (0, 1]`,
`0 ≤ ε < p`, and `n : ℕ`,
`P[(A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}).indicator 1 | ℋ 0] ≤ᵐ[P]
  fun _ ↦ exp (-(n : ℝ) * p * bennettRate (-ε / p))`. -/
theorem condExp_indicator_sum_range_le_le_exp_bennettRate [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hεp : ε < p) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P[(A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ) |
        ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (-(n : ℝ) * p * bennettRate (-ε / p)) := by
  set u : ℝ := -Real.log (1 - ε / p)
  have hu : 0 ≤ u := neg_nonneg.mpr
    (Real.log_nonpos (sub_pos.mpr ((div_lt_one hp0).mpr hεp)).le
      (sub_le_self 1 (div_nonneg hε0 hp0.le)))
  have hce := condExp_indicator_event_le_of_exp_le
    (measurableSet_stoppedEvent_inter_le hℋ_mono hℋ_le hA0 hA_meas hJ_meas n ((p - ε) * (n : ℝ)))
    (integrable_indicator_exp_mul_sum_range hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 (-u) n)
    (condExp_indicator_exp_neg_mul_sum_range_le hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01
      ⟨hp0.le, hp1⟩ hu n hcond)
    fun ω hω ↦ ⟨hω.1, Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω.2 (neg_nonpos.mpr hu))⟩
  have hnn : 0 ≤ Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u)) :=
    mul_nonneg (Real.exp_pos _).le
      (by linarith [sub_nonneg.mpr hp1, mul_nonneg hp0.le (Real.exp_pos (-u)).le])
  refine hce.trans (Filter.Eventually.of_forall fun _ ↦ ?_)
  calc
    Real.exp (-(-u * ((p - ε) * (n : ℝ)))) * (1 - p + p * Real.exp (-u)) ^ n
      = (Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u))) ^ n := by
        rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    _ ≤ Real.exp (-p * bennettRate (-ε / p)) ^ n :=
        pow_le_pow_left₀ hnn (exp_neg_log_mul_one_sub_add_mul_exp_le_bennettRate hp0 hεp) n
    _ = Real.exp (-(n : ℝ) * p * bennettRate (-ε / p)) := by
        rw [← exp_natCast_mul]; congr 1; ring

/-- **Lower-tail quadratic conditional sequential Chernoff bound**: for `p ∈ (0, 1]`, `ε ≥ 0`,
and `n : ℕ`,
`P[(A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}).indicator 1 | ℋ 0] ≤ᵐ[P]
  fun _ ↦ exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem condExp_indicator_sum_range_le_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P[(A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ) |
        ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  set u : ℝ := ε / p
  have hu : 0 ≤ u := div_nonneg hε hp0.le
  have hce := condExp_indicator_event_le_of_exp_le
    (measurableSet_stoppedEvent_inter_le hℋ_mono hℋ_le hA0 hA_meas hJ_meas n ((p - ε) * (n : ℝ)))
    (integrable_indicator_exp_mul_sum_range hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 (-u) n)
    (condExp_indicator_exp_neg_mul_sum_range_le hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01
      ⟨hp0.le, hp1⟩ hu n hcond)
    fun ω hω ↦ ⟨hω.1, Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω.2 (neg_nonpos.mpr hu))⟩
  have hnn : 0 ≤ Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u)) :=
    mul_nonneg (Real.exp_pos _).le
      (by linarith [sub_nonneg.mpr hp1, mul_nonneg hp0.le (Real.exp_pos (-u)).le])
  refine hce.trans (Filter.Eventually.of_forall fun _ ↦ ?_)
  calc
    Real.exp (-(-u * ((p - ε) * (n : ℝ)))) * (1 - p + p * Real.exp (-u)) ^ n
      = (Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u))) ^ n := by
        rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    _ ≤ Real.exp (-(ε ^ 2 / (2 * p))) ^ n :=
        pow_le_pow_left₀ hnn (exp_mul_one_sub_add_mul_exp_neg_le hp0 hε) n
    _ = Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
        rw [← exp_natCast_mul]; congr 1; ring

/-- **Strict lower-tail quadratic conditional sequential Chernoff bound**: for `p ∈ (0, 1]`,
`ε ≥ 0`, and `n : ℕ`,
`P[(A n ∩ {ω | ∑ j ∈ range n, J j ω < (p - ε) * n}).indicator 1 | ℋ 0] ≤ᵐ[P]
  fun _ ↦ exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem condExp_indicator_sum_range_lt_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P[(A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ) |
        ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  have hlt_int : Integrable
      ((A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_stoppedEvent_inter_lt hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
  have hle_int : Integrable
      ((A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_stoppedEvent_inter_le hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
  have hss : A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)} ⊆
      A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)} :=
    fun _ h ↦ ⟨h.1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h.2))⟩
  have hsub :
      (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ) ≤ᵐ[P]
        (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}).indicator (1 : Ω → ℝ) :=
    Filter.Eventually.of_forall fun ω ↦
      Set.indicator_le_indicator_of_subset hss (fun _ ↦ zero_le_one) ω
  exact (condExp_mono (m := ℋ 0) hlt_int hle_int hsub).trans
    (condExp_indicator_sum_range_le_le_exp hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1
      hε n hcond)

/-- **Event-integrated lower-tail Bennett-rate sequential Chernoff bound**: for any
`ℋ 0`-measurable event `G`, `p ∈ (0, 1]`, `0 ≤ ε < p`, and `n : ℕ`,
`P.real (G ∩ A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}) ≤
  P.real G * exp (-(n : ℝ) * p * bennettRate (-ε / p))`. -/
theorem measureReal_inter_sum_range_le_le_exp_bennettRate [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[ℋ 0] G)
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ j, A (j + 1) ⊆ A j)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hεp : ε < p) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (G ∩ A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}) ≤
      P.real G * Real.exp (-(n : ℝ) * p * bennettRate (-ε / p)) := by
  rw [Set.inter_assoc]
  exact measureReal_inter_le_of_condExp_indicator_le (hℋ_le 0) hG
    (measurableSet_stoppedEvent_inter_le hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
    (condExp_indicator_sum_range_le_le_exp_bennettRate hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas
      hJ01 hp0 hp1 hε0 hεp n hcond)

/-- **Event-integrated lower-tail quadratic sequential Chernoff bound**: for any `ℋ 0`-measurable
event `G`, `p ∈ (0, 1]`, `ε ≥ 0`, and `n : ℕ`,
`P.real (G ∩ A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}) ≤
  P.real G * exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem measureReal_inter_sum_range_le_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[ℋ 0] G)
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ j, A (j + 1) ⊆ A j)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (G ∩ A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}) ≤
      P.real G * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  rw [Set.inter_assoc]
  exact measureReal_inter_le_of_condExp_indicator_le (hℋ_le 0) hG
    (measurableSet_stoppedEvent_inter_le hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
    (condExp_indicator_sum_range_le_le_exp hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1
      hε n hcond)

/-- **Strict event-integrated lower-tail quadratic sequential Chernoff bound**: for any
`ℋ 0`-measurable event `G`, `p ∈ (0, 1]`, `ε ≥ 0`, and `n : ℕ`,
`P.real (G ∩ A n ∩ {ω | ∑ j ∈ range n, J j ω < (p - ε) * n}) ≤
  P.real G * exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem measureReal_inter_sum_range_lt_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[ℋ 0] G)
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ j, A (j + 1) ⊆ A j)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (G ∩ A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)}) ≤
      P.real G * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  rw [Set.inter_assoc]
  exact measureReal_inter_le_of_condExp_indicator_le (hℋ_le 0) hG
    (measurableSet_stoppedEvent_inter_lt hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
    (condExp_indicator_sum_range_lt_le_exp hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1
      hε n hcond)

/-- **Unconditional stopped lower-tail Bennett-rate sequential Chernoff bound**: on a probability
space `(Ω, P)`, for `p ∈ (0, 1]`, `0 ≤ ε < p`, and `n : ℕ`,
`P.real (A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}) ≤
  exp (-(n : ℝ) * p * bennettRate (-ε / p))`. -/
theorem measureReal_stopped_sum_range_le_le_exp_bennettRate [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (hεp : ε < p) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}) ≤
      Real.exp (-(n : ℝ) * p * bennettRate (-ε / p)) := by
  simpa using measureReal_inter_sum_range_le_le_exp_bennettRate hℋ_mono hℋ_le MeasurableSet.univ
    hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1 hε0 hεp n hcond

/-- **Unconditional stopped lower-tail quadratic sequential Chernoff bound**: on a probability
space `(Ω, P)`, for `p ∈ (0, 1]`, `ε ≥ 0`, and `n : ℕ`,
`P.real (A n ∩ {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n}) ≤ exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem measureReal_stopped_sum_range_le_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)}) ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  simpa using measureReal_inter_sum_range_le_le_exp hℋ_mono hℋ_le MeasurableSet.univ
    hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1 hε n hcond

/-- **Strict unconditional stopped lower-tail quadratic sequential Chernoff bound**: on a
probability space `(Ω, P)`, for `p ∈ (0, 1]`, `ε ≥ 0`, and `n : ℕ`,
`P.real (A n ∩ {ω | ∑ j ∈ range n, J j ω < (p - ε) * n}) ≤ exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem measureReal_stopped_sum_range_lt_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → p ≤ P[J j | ℋ j] ω) :
    P.real (A n ∩ {ω | ∑ j ∈ Finset.range n, J j ω < (p - ε) * (n : ℝ)}) ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  simpa using measureReal_inter_sum_range_lt_le_exp hℋ_mono hℋ_le MeasurableSet.univ
    hA0 hA_anti hA_meas hJ_meas hJ01 hp0 hp1 hε n hcond

/-- **Fixed-event (`A k = Set.univ`) lower-tail sequential Chernoff bound**: on a probability space
`(Ω, P)`, if `p ≤ P[J j | ℋ j]` a.e. for all `j < n` (`p ∈ (0, 1]`, `ε ≥ 0`), then
`P.real {ω | ∑ j ∈ range n, J j ω ≤ (p - ε) * n} ≤ exp (-(n : ℝ) * ε ^ 2 / (2 * p))`. -/
theorem measureReal_sum_range_le_le_exp_of_le_condExp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 ≤ ε) (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, p ≤ P[J j | ℋ j] ω) :
    P.real {ω | ∑ j ∈ Finset.range n, J j ω ≤ (p - ε) * (n : ℝ)} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p)) := by
  simpa using measureReal_stopped_sum_range_le_le_exp (A := fun _ ↦ Set.univ) hℋ_mono hℋ_le
    rfl (fun _ ↦ Set.Subset.rfl) (fun _ ↦ MeasurableSet.univ) hJ_meas hJ01 hp0 hp1 hε n
    fun j hj ↦ (hcond j hj).mono fun _ h _ ↦ h

/-! #### Upper-tail stopped sequential Chernoff bounds -/

/-- **Upper-tail Bennett-rate conditional sequential Chernoff bound**: for `p > 0`, `ε ≥ 0`, and
`n : ℕ`,
`P[(A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}).indicator 1 | ℋ 0] ≤ᵐ[P]
  fun _ ↦ exp (-(n : ℝ) * p * bennettRate (ε / p))`. -/
theorem condExp_indicator_sum_range_ge_le_exp_bennettRate [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P[(A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}).indicator (1 : Ω → ℝ) |
        ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (-(n : ℝ) * p * bennettRate (ε / p)) := by
  set u : ℝ := Real.log (1 + ε / p)
  have hu : 0 ≤ u := Real.log_nonneg (by linarith [div_nonneg hε hp.le])
  have hce := condExp_indicator_event_le_of_exp_le
    (measurableSet_stoppedEvent_inter_ge hℋ_mono hℋ_le hA0 hA_meas hJ_meas n ((p + ε) * (n : ℝ)))
    (integrable_indicator_exp_mul_sum_range hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 u n)
    (condExp_indicator_exp_mul_sum_range_le hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp.le
      hu n hcond)
    fun ω hω ↦ ⟨hω.1, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 hu)⟩
  have hnn : 0 ≤ Real.exp (-u * (p + ε)) * (1 - p + p * Real.exp u) :=
    mul_nonneg (Real.exp_pos _).le
      (by linarith [mul_nonneg hp.le (sub_nonneg.mpr (Real.one_le_exp hu))])
  refine hce.trans (Filter.Eventually.of_forall fun _ ↦ ?_)
  calc
    Real.exp (-(u * ((p + ε) * (n : ℝ)))) * (1 - p + p * Real.exp u) ^ n
      = (Real.exp (-u * (p + ε)) * (1 - p + p * Real.exp u)) ^ n := by
        rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    _ ≤ Real.exp (-p * bennettRate (ε / p)) ^ n :=
        pow_le_pow_left₀ hnn (exp_neg_log_mul_one_sub_add_mul_exp_pos_le_bennettRate hp hε) n
    _ = Real.exp (-(n : ℝ) * p * bennettRate (ε / p)) := by
        rw [← exp_natCast_mul]; congr 1; ring

/-- **Upper-tail rational Bernstein conditional sequential Chernoff bound**: for `p > 0`, `ε ≥ 0`,
and `n : ℕ`,
`P[(A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}).indicator 1 | ℋ 0] ≤ᵐ[P]
  fun _ ↦ exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3))`. -/
theorem condExp_indicator_sum_range_ge_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P[(A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}).indicator (1 : Ω → ℝ) |
        ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3)) := by
  refine (condExp_indicator_sum_range_ge_le_exp_bennettRate hℋ_mono hℋ_le hA0 hA_anti hA_meas
    hJ_meas hJ01 hp hε n hcond).trans (Filter.Eventually.of_forall fun _ ↦ ?_)
  have h1 := exp_neg_mul_bennettRate_div_le hp hε
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  simpa only [← exp_natCast_mul, show (n : ℝ) * (-p * bennettRate (ε / p)) =
      -(n : ℝ) * p * bennettRate (ε / p) by ring,
    show (n : ℝ) * (-ε ^ 2 / (2 * p + 2 * ε / 3)) =
      -(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3) by ring] using h2

/-- **Event-integrated upper-tail Bennett-rate sequential Chernoff bound**: for any
`ℋ 0`-measurable event `G`, `p > 0`, `ε ≥ 0`, and `n : ℕ`,
`P.real (G ∩ A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}) ≤
  P.real G * exp (-(n : ℝ) * p * bennettRate (ε / p))`. -/
theorem measureReal_inter_sum_range_ge_le_exp_bennettRate [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[ℋ 0] G)
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ j, A (j + 1) ⊆ A j)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P.real (G ∩ A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}) ≤
      P.real G * Real.exp (-(n : ℝ) * p * bennettRate (ε / p)) := by
  rw [Set.inter_assoc]
  exact measureReal_inter_le_of_condExp_indicator_le (hℋ_le 0) hG
    (measurableSet_stoppedEvent_inter_ge hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
    (condExp_indicator_sum_range_ge_le_exp_bennettRate hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas
      hJ01 hp hε n hcond)

/-- **Event-integrated upper-tail rational Bernstein sequential Chernoff bound**: for any
`ℋ 0`-measurable event `G`, `p > 0`, `ε ≥ 0`, and `n : ℕ`,
`P.real (G ∩ A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}) ≤
  P.real G * exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3))`. -/
theorem measureReal_inter_sum_range_ge_le_exp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[ℋ 0] G)
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ j, A (j + 1) ⊆ A j)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P.real (G ∩ A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}) ≤
      P.real G * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3)) := by
  rw [Set.inter_assoc]
  exact measureReal_inter_le_of_condExp_indicator_le (hℋ_le 0) hG
    (measurableSet_stoppedEvent_inter_ge hℋ_mono hℋ_le hA0 hA_meas hJ_meas n _)
    (condExp_indicator_sum_range_ge_le_exp hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas hJ01 hp hε
      n hcond)

/-- **Unconditional stopped upper-tail Bennett-rate sequential Chernoff bound**: on a probability
space `(Ω, P)`, for `p > 0`, `ε ≥ 0`, and `n : ℕ`,
`P.real (A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}) ≤
  exp (-(n : ℝ) * p * bennettRate (ε / p))`. -/
theorem measureReal_stopped_sum_range_ge_le_exp_bennettRate [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P.real (A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}) ≤
      Real.exp (-(n : ℝ) * p * bennettRate (ε / p)) := by
  simpa using measureReal_inter_sum_range_ge_le_exp_bennettRate hℋ_mono hℋ_le MeasurableSet.univ
    hA0 hA_anti hA_meas hJ_meas hJ01 hp hε n hcond

/-- **Unconditional stopped upper-tail rational Bernstein sequential Chernoff bound**: on a
probability space `(Ω, P)`, for `p > 0`, `ε ≥ 0`, and `n : ℕ`,
`P.real (A n ∩ {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω}) ≤
  exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3))`. -/
theorem measureReal_stopped_sum_range_ge_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p) :
    P.real (A n ∩ {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}) ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3)) := by
  simpa using measureReal_inter_sum_range_ge_le_exp hℋ_mono hℋ_le MeasurableSet.univ
    hA0 hA_anti hA_meas hJ_meas hJ01 hp hε n hcond

/-- **Fixed-event (`A k = Set.univ`) upper-tail sequential Chernoff bound**: on a probability space
`(Ω, P)`, if `P[J j | ℋ j] ≤ p` a.e. for all `j < n` (`p > 0`, `ε ≥ 0`), then
`P.real {ω | (p + ε) * n ≤ ∑ j ∈ range n, J j ω} ≤
  exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3))`. -/
theorem measureReal_sum_range_ge_le_exp_of_condExp_le [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, P[J j | ℋ j] ω ≤ p) :
    P.real {ω | (p + ε) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * p + 2 * ε / 3)) := by
  simpa using measureReal_stopped_sum_range_ge_le_exp (A := fun _ ↦ Set.univ) hℋ_mono hℋ_le
    rfl (fun _ ↦ Set.Subset.rfl) (fun _ ↦ MeasurableSet.univ) hJ_meas hJ01 hp hε n
    fun j hj ↦ (hcond j hj).mono fun _ h _ ↦ h

end SequentialChernoff

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section Witnesses

private noncomputable def twoBitProb : Measure (Fin 2 → Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_twoBitProb : IsProbabilityMeasure twoBitProb := by
  constructor
  rw [twoBitProb, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
  rw [hcard]
  simp [ENNReal.inv_mul_cancel]

private def twoBit (a b : Bool) : Fin 2 → Bool :=
  Fin.cons a (Fin.cons b Fin.elim0)

private lemma sum_twoBit (f : (Fin 2 → Bool) → ℝ) :
    ∑ ω : Fin 2 → Bool, f ω =
      f (twoBit true true) + f (twoBit true false) +
      f (twoBit false true) + f (twoBit false false) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {twoBit true true, twoBit true false, twoBit false true, twoBit false false} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show twoBit true true ≠ twoBit true false by decide,
    show twoBit true true ≠ twoBit false true by decide,
    show twoBit true true ≠ twoBit false false by decide,
    show twoBit true false ≠ twoBit false true by decide,
    show twoBit true false ≠ twoBit false false by decide,
    show twoBit false true ≠ twoBit false false by decide,
    or_self, not_false_eq_true]
  ring

private lemma integral_twoBitProb (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoBitProb = (∑ ω : Fin 2 → Bool, f ω) / 4 := by
  rw [twoBitProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    MeasureTheory.integral_count, smul_eq_mul, inv_mul_eq_div]

private lemma setIntegral_twoBitProb (s : Set (Fin 2 → Bool)) (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω in s, f ω ∂twoBitProb = (∑ ω : Fin 2 → Bool, s.indicator f ω) / 4 := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_twoBitProb]

private lemma twoBitProb_real_apply (s : Set (Fin 2 → Bool)) :
    twoBitProb.real s = (∑ ω : Fin 2 → Bool, s.indicator (fun _ ↦ (1 : ℝ)) ω) / 4 := by
  rw [← integral_indicator_one (μ := twoBitProb) MeasurableSet.of_discrete, integral_twoBitProb]
  rfl

private lemma twoBitProb_forall_of_ae {p : (Fin 2 → Bool) → Prop}
    (h : ∀ᵐ ω ∂twoBitProb, p ω) (ω : Fin 2 → Bool) : p ω := by
  by_contra hnot
  have hzero : twoBitProb {ω' | ¬ p ω'} = 0 := ae_iff.mp h
  have hpos : 0 < twoBitProb {ω} := by
    rw [twoBitProb, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
    exact ENNReal.inv_pos.mpr (by norm_num)
  have hle : twoBitProb {ω} ≤ twoBitProb {ω' | ¬ p ω'} :=
    measure_mono (Set.singleton_subset_iff.mpr hnot)
  exact hpos.ne' (le_antisymm (hle.trans_eq hzero) bot_le)

private lemma condExp_bot_twoBitProb (f : (Fin 2 → Bool) → ℝ) (c : ℝ)
    (hsum : ∑ ω : Fin 2 → Bool, f ω = 4 * c) :
    twoBitProb[f | ⊥] =ᵐ[twoBitProb] fun _ ↦ c := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le (Integrable.of_finite (μ := twoBitProb))
    (fun _ _ _ ↦ (integrable_const c).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro s hs _
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · rw [setIntegral_univ, setIntegral_univ, integral_twoBitProb, integral_twoBitProb, hsum,
      sum_twoBit]
    ring

/-- **Positive dependent-stopping non-vacuity witness on `Fin 2 → Bool`**: there exists a
`[Nontrivial]` probability space `(Fin 2 → Bool, P)` with filtration `ℋ`, nested predictable
stopping events `A`, and `[0, 1]`-valued adapted variables `J` such that:
1. `A 2` is NOT independent of `J 0`
   (`P.real (A 2 ∩ {ω | J 0 ω = 1 / 4}) ≠ P.real (A 2) * P.real {ω | J 0 ω = 1 / 4}`);
2. `P[J 0 | ℋ 0] = 1 / 2` on `A 1` and `P[J 1 | ℋ 1] = 1 / 2` on `A 2` (while
   `P[J 1 | ℋ 1] = 0` outside `A 2`);
3. both the lower-tail and upper-tail sequential Chernoff bounds hold nontrivially with positive
   tail probability at `p = 1 / 2`, `ε = 1 / 8`, `n = 2`. -/
theorem exists_nontrivial_sequential_chernoff_dependent_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (ℋ : ℕ → MeasurableSpace (Fin 2 → Bool)) (A : ℕ → Set (Fin 2 → Bool))
      (J : ℕ → (Fin 2 → Bool) → ℝ),
      (∀ j, ℋ j ≤ ℋ (j + 1)) ∧
      (∀ j, ℋ j ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool))) ∧
      A 0 = Set.univ ∧ (∀ j, A (j + 1) ⊆ A j) ∧ (∀ j, MeasurableSet[ℋ j] (A (j + 1))) ∧
      (∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) ∧
      (∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j < 2, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → (1 / 2 : ℝ) ≤ P[J j | ℋ j] ω) ∧
      (∀ j < 2, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ (1 / 2 : ℝ)) ∧
      P.real (A 2 ∩ {ω | J 0 ω = 1 / 4}) ≠ P.real (A 2) * P.real {ω | J 0 ω = 1 / 4} ∧
      0 < P.real (A 2 ∩ {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (1 / 2 - 1 / 8) * (2 : ℝ)}) ∧
      P.real (A 2 ∩ {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (1 / 2 - 1 / 8) * (2 : ℝ)}) ≤
        Real.exp (-(2 : ℝ) * (1 / 8 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ))) ∧
      0 < P.real (A 2 ∩ {ω | (1 / 2 + 1 / 8) * (2 : ℝ) ≤ ∑ j ∈ Finset.range 2, J j ω}) ∧
      P.real (A 2 ∩ {ω | (1 / 2 + 1 / 8) * (2 : ℝ) ≤ ∑ j ∈ Finset.range 2, J j ω}) ≤
        Real.exp (-(2 : ℝ) * (1 / 8 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ) + 2 * (1 / 8 : ℝ) / 3)) := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let ℋ : ℕ → MeasurableSpace (Fin 2 → Bool)
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤
    | _ + 2 => inferInstance
  have hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1) := by
    intro j; rcases j with _ | _ | _
    · exact bot_le
    · exact fun _ _ ↦ MeasurableSet.of_discrete
    · exact le_rfl
  have hℋ_le : ∀ j, ℋ j ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool)) :=
    fun _ _ _ ↦ MeasurableSet.of_discrete
  let A : ℕ → Set (Fin 2 → Bool)
    | 0 => Set.univ
    | 1 => Set.univ
    | _ + 2 => {ω | ω 0 = true}
  let J : ℕ → (Fin 2 → Bool) → ℝ
    | 0 => fun ω ↦ if ω 0 then (1 / 4 : ℝ) else 3 / 4
    | 1 => fun ω ↦ if ω 0 && ω 1 then (1 : ℝ) else 0
    | _ + 2 => fun _ ↦ 1 / 2
  have hA_anti : ∀ j, A (j + 1) ⊆ A j := by
    intro j; rcases j with _ | _ | _
    · exact Set.Subset.rfl
    · exact Set.subset_univ _
    · exact Set.Subset.rfl
  have hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)) := by
    intro j; rcases j with _ | _ | _
    · exact MeasurableSet.univ
    · exact ⟨{true}, trivial, rfl⟩
    · exact MeasurableSet.of_discrete
  have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := by
    intro j; rcases j with _ | _
    · refine Measurable.stronglyMeasurable ?_
      change Measurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤]
        ((fun b : Bool ↦ if b then (1 / 4 : ℝ) else 3 / 4) ∘ fun ω : Fin 2 → Bool ↦ ω 0)
      exact Measurable.comp (fun _ _ ↦ trivial) (comap_measurable _)
    · exact (Measurable.of_discrete (α := Fin 2 → Bool)).stronglyMeasurable
  have hJ01 : ∀ j, ∀ᵐ ω ∂twoBitProb, J j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; refine Filter.Eventually.of_forall fun ω ↦ ?_
    rcases j with _ | _ | _ <;> dsimp only [J]
    · split_ifs <;> constructor <;> norm_num
    · split_ifs <;> constructor <;> norm_num
    · constructor <;> norm_num
  have hce0 : twoBitProb[J 0 | ℋ 0] =ᵐ[twoBitProb] fun _ ↦ (1 / 2 : ℝ) := by
    refine condExp_bot_twoBitProb (J 0) (1 / 2) ?_
    rw [sum_twoBit]; simp only [J, twoBit, Fin.cons_zero]; norm_num
  let g1 : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then (1 / 2 : ℝ) else 0
  have hg1_meas : StronglyMeasurable[ℋ 1] g1 := by
    refine Measurable.stronglyMeasurable ?_
    change Measurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤]
      ((fun b : Bool ↦ if b then (1 / 2 : ℝ) else 0) ∘ fun ω : Fin 2 → Bool ↦ ω 0)
    exact Measurable.comp (fun _ _ ↦ trivial) (comap_measurable _)
  have hce1 : twoBitProb[J 1 | ℋ 1] =ᵐ[twoBitProb] g1 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (hℋ_le 1)
      (Integrable.of_finite (μ := twoBitProb))
      (fun _ _ _ ↦ (Integrable.of_finite (μ := twoBitProb)).integrableOn) ?_
      hg1_meas.aestronglyMeasurable).symm
    intro s hs _
    rcases hs with ⟨t, -, rfl⟩
    rw [setIntegral_twoBitProb, setIntegral_twoBitProb, sum_twoBit, sum_twoBit]
    congr 1
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
      simp [g1, J, twoBit, Set.indicator, Set.mem_preimage, ht, hf] <;> norm_num
  have hcond_lo : ∀ j < 2, ∀ᵐ ω ∂twoBitProb, ω ∈ A (j + 1) →
      (1 / 2 : ℝ) ≤ twoBitProb[J j | ℋ j] ω := by
    intro j hj; interval_cases j
    · exact hce0.mono fun _ h _ ↦ by rw [h]
    · exact hce1.mono fun _ h hA2 ↦ by rw [h]; simp [g1, show _ = true from hA2]
  have hcond_hi : ∀ j < 2, ∀ᵐ ω ∂twoBitProb, ω ∈ A (j + 1) →
      twoBitProb[J j | ℋ j] ω ≤ (1 / 2 : ℝ) := by
    intro j hj; interval_cases j
    · exact hce0.mono fun _ h _ ↦ by rw [h]
    · exact hce1.mono fun _ h hA2 ↦ by rw [h]; simp [g1, show _ = true from hA2]
  have hdep : twoBitProb.real (A 2 ∩ {ω | J 0 ω = 1 / 4}) ≠
      twoBitProb.real (A 2) * twoBitProb.real {ω | J 0 ω = 1 / 4} := by
    have hEq : {ω : Fin 2 → Bool | J 0 ω = 1 / 4} = A 2 := by
      ext ω; simp only [A, J, Set.mem_ofPred_eq]; cases h0 : ω 0 <;> norm_num
    rw [hEq, Set.inter_self, twoBitProb_real_apply, sum_twoBit]
    simp only [A, Set.indicator, Set.mem_ofPred_eq, twoBit, Fin.cons_zero]
    norm_num
  have hlo_pos :
      0 < twoBitProb.real
        (A 2 ∩ {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (1 / 2 - 1 / 8) * (2 : ℝ)}) := by
    rw [twoBitProb_real_apply, sum_twoBit]
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, A, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, J, twoBit, Fin.cons_zero, Fin.cons_one]
    norm_num
  have hhi_pos :
      0 < twoBitProb.real
        (A 2 ∩ {ω | (1 / 2 + 1 / 8) * (2 : ℝ) ≤ ∑ j ∈ Finset.range 2, J j ω}) := by
    rw [twoBitProb_real_apply, sum_twoBit]
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, A, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, J, twoBit, Fin.cons_zero, Fin.cons_one]
    norm_num
  refine ⟨twoBitProb, isProbabilityMeasure_twoBitProb, ℋ, A, J, hℋ_mono, hℋ_le, rfl, hA_anti,
    hA_meas, hJ_meas, hJ01, hcond_lo, hcond_hi, hdep, hlo_pos, ?_, hhi_pos, ?_⟩
  · exact measureReal_stopped_sum_range_le_le_exp (p := 1 / 2) (ε := 1 / 8) hℋ_mono hℋ_le rfl
      hA_anti hA_meas hJ_meas hJ01 (by norm_num) (by norm_num) (by norm_num) 2 hcond_lo
  · exact measureReal_stopped_sum_range_ge_le_exp (p := 1 / 2) (ε := 1 / 8) hℋ_mono hℋ_le rfl
      hA_anti hA_meas hJ_meas hJ01 (by norm_num) (by norm_num) 2 hcond_hi

/-- **Negative sharpness witness (dropping nesting `A (j + 1) ⊆ A j`)**: on `Fin 2 → Bool`, if
`A 0 = univ`, `A 1 = ∅`, `A 2 = univ` (predictable at every step, violating only `A 2 ⊆ A 1`),
with `J 0 = 0`, `J 1 = 1`, `p = 1`, `ε = 1 / 2`, then all other hypotheses of the stopped
lower-tail Chernoff bound hold while the conclusion strictly fails (`1 > exp (-1 / 4)`). -/
theorem exists_nonnested_violates_sequential_chernoff :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (ℋ : ℕ → MeasurableSpace (Fin 2 → Bool)) (A : ℕ → Set (Fin 2 → Bool))
      (J : ℕ → (Fin 2 → Bool) → ℝ),
      (∀ j, ℋ j ≤ ℋ (j + 1)) ∧
      (∀ j, ℋ j ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool))) ∧
      A 0 = Set.univ ∧ (∀ j, MeasurableSet[ℋ j] (A (j + 1))) ∧
      (∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) ∧
      (∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j < 2, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → (1 : ℝ) ≤ P[J j | ℋ j] ω) ∧
      Real.exp (-(2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ))) <
        P.real (A 2 ∩ {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (1 - 1 / 2) * (2 : ℝ)}) := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let ℋ : ℕ → MeasurableSpace (Fin 2 → Bool) := fun _ ↦ inferInstance
  let A : ℕ → Set (Fin 2 → Bool)
    | 0 => Set.univ
    | 1 => ∅
    | _ + 2 => Set.univ
  let J : ℕ → (Fin 2 → Bool) → ℝ
    | 0 => fun _ ↦ 0
    | _ + 1 => fun _ ↦ 1
  have hcond : ∀ j < 2, ∀ᵐ ω ∂twoBitProb, ω ∈ A (j + 1) →
      (1 : ℝ) ≤ twoBitProb[J j | ℋ j] ω := by
    intro j hj; interval_cases j
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim h
    · refine Filter.Eventually.of_forall fun _ _ ↦ ?_
      change (1 : ℝ) ≤ twoBitProb[fun _ ↦ (1 : ℝ) | inferInstance] _
      rw [condExp_const le_rfl]
  refine ⟨twoBitProb, isProbabilityMeasure_twoBitProb, ℋ, A, J, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    rfl, fun _ ↦ MeasurableSet.of_discrete, fun j ↦ by cases j <;> exact stronglyMeasurable_const,
    fun j ↦ Filter.Eventually.of_forall fun _ ↦ by cases j <;> constructor <;> norm_num, hcond, ?_⟩
  have hev : A 2 ∩ {ω : Fin 2 → Bool | ∑ j ∈ Finset.range 2, J j ω ≤ (1 - 1 / 2) * (2 : ℝ)} =
      Set.univ := by
    ext ω
    simp only [A, Set.univ_inter, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, J]
    norm_num
  rw [hev, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Negative sharpness witness (dropping predictability `MeasurableSet[ℋ 0] (A 1)`)**: on
`Fin 2 → Bool` with `m₀ = ⊥`, `J ω = if ω 0 then 0 else 1` (`P[J | m₀] = 1 / 2` everywhere),
and non-predictable `A = {ω | ω 0 = true}`, the one-step conditional MGF bound
`P[A.indicator (fun ω ↦ exp (-1 * J ω)) | m₀] ≤ᵐ[P] A.indicator (fun _ ↦ 1/2 + 1/2 * exp (-1))`
fails on the positive-measure event `Aᶜ`. -/
theorem exists_nonpredictable_violates_oneStep_condExp_mgf :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (m₀ : MeasurableSpace (Fin 2 → Bool)) (A : Set (Fin 2 → Bool))
      (J : (Fin 2 → Bool) → ℝ),
      m₀ ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool)) ∧ ¬ MeasurableSet[m₀] A ∧
      AEMeasurable J P ∧ (∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ω ∈ A → (1 / 2 : ℝ) ≤ P[J | m₀] ω) ∧
      ¬ (P[A.indicator (fun ω ↦ Real.exp (-(1 : ℝ) * J ω)) | m₀] ≤ᵐ[P]
          A.indicator (fun _ ↦ 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-1))) := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  let J : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then 0 else 1
  have hA_not : ¬ MeasurableSet[⊥] A := by
    intro hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with h0 | h1
    · have : twoBit true true ∈ A := rfl
      rw [h0] at this; exact this
    · have : twoBit false true ∈ A := by rw [h1]; trivial
      exact Bool.false_ne_true this
  have hceJ : twoBitProb[J | ⊥] =ᵐ[twoBitProb] fun _ ↦ (1 / 2 : ℝ) := by
    refine condExp_bot_twoBitProb J (1 / 2) ?_
    rw [sum_twoBit]; simp only [J, twoBit, Fin.cons_zero]; norm_num
  have hceA :
      twoBitProb[A.indicator (fun ω ↦ Real.exp (-(1 : ℝ) * J ω)) | ⊥] =ᵐ[twoBitProb]
        fun _ ↦ (1 / 2 : ℝ) := by
    refine condExp_bot_twoBitProb _ (1 / 2) ?_
    rw [sum_twoBit]; simp only [Set.indicator, Set.mem_ofPred_eq, A, J, twoBit, Fin.cons_zero]
    norm_num
  refine ⟨twoBitProb, isProbabilityMeasure_twoBitProb, ⊥, A, J, bot_le, hA_not,
    Measurable.of_discrete.aemeasurable,
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [J]; split_ifs <;> constructor <;> norm_num,
    hceJ.mono fun _ h _ ↦ by rw [h], ?_⟩
  intro hle
  have hpt : twoBitProb[A.indicator (fun ω ↦ Real.exp (-(1 : ℝ) * J ω)) | ⊥]
      (twoBit false true) = 1 / 2 := twoBitProb_forall_of_ae hceA (twoBit false true)
  have hle_pt := twoBitProb_forall_of_ae hle (twoBit false true)
  rw [hpt, Set.indicator_of_notMem (show twoBit false true ∉ A from Bool.false_ne_true)] at hle_pt
  norm_num at hle_pt

end Witnesses

end ProbabilityTheory
