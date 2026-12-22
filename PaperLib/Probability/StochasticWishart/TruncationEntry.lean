module

public import PaperLib.Probability.StochasticWishart.WishartEnsemble

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Entrywise Truncation and Recentering Bounds for Stochastic Wishart Arrays

This module defines the canonical truncation exponent `truncTau`, entrywise truncated arrays
`truncArray`, deterministic mean shifts `truncShift`, and recentered truncated arrays
`recenteredTruncArray`, together with entrywise measurability, independence, tail-probability,
shift-decay, and uniform `L²`/`L⁴`/`Lᵏ` moment bounds under `HasDysonEntryMoments`, as well as
eventual entrywise agreement `ℙ(W_i^{(L)} ≠ W_i^{\mathrm{tr}, (L)}) → 0`.

## Main declarations

- `ProbabilityTheory.truncTau`: canonical truncation exponent `τ = 1/2 - ε / (4 * (4 + ε))` in
  `(1/4, 1/2)`, with `truncTau_gt_one_fourth`, `truncTau_lt_half`,
  `two_sub_truncTau_mul_add_four`, `one_sub_two_add_mul_truncTau_neg`, and
  `half_sub_three_add_mul_truncTau_neg`.
- `ProbabilityTheory.truncArray`, `ProbabilityTheory.truncShift`,
  `ProbabilityTheory.recenteredTruncArray`: truncated entry array `Z^{tr, L}`, deterministic
  mean shift `μ^{(L)} = 𝔼[Z^{tr, L}]`, and recentered truncated array `\widetilde{Z}^{(L)}`,
  together with measurability, independence, uniform boundedness, tail-probability, shift-decay,
  and uniform `L²`/`L⁴`/`Lᵏ` moment bounds.
- `ProbabilityTheory.tendsto_prob_submatrixArray_ne_truncArray`,
  `ProbabilityTheory.tendsto_prob_wishartMatrix_ne_truncArray`,
  `ProbabilityTheory.tendsto_prob_wishartTraceStat_ne_truncArray`: convergence to zero of the
  truncation discrepancy probability `ℙ(W_i^{(L)} ≠ W_i^{\mathrm{tr}, (L)}) → 0`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section TruncTau

/-- Canonical truncation exponent `τ(ε) = 1/2 - ε / (4 * (4 + ε))` in `(1/4, 1/2)`. -/
noncomputable def truncTau (ε : ℝ) : ℝ := 1 / 2 - ε / (4 * (4 + ε))

theorem truncTau_def (ε : ℝ) : truncTau ε = 1 / 2 - ε / (4 * (4 + ε)) := rfl

theorem truncTau_gt_one_fourth {ε : ℝ} (hε : 0 < ε) : 1 / 4 < truncTau ε := by
  rw [truncTau_def]
  have hden : 0 < 4 * (4 + ε) := by positivity
  have h1 : ε / (4 * (4 + ε)) < 1 / 4 := by
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith
  linarith

theorem truncTau_pos {ε : ℝ} (hε : 0 < ε) : 0 < truncTau ε :=
  lt_trans (by norm_num) (truncTau_gt_one_fourth hε)

theorem truncTau_lt_half {ε : ℝ} (hε : 0 < ε) : truncTau ε < 1 / 2 := by
  rw [truncTau_def]
  have hpos : 0 < ε / (4 * (4 + ε)) := by positivity
  linarith

theorem two_sub_truncTau_mul_add_four {ε : ℝ} (hε : 0 < ε) :
    2 - truncTau ε * (4 + ε) = -(ε / 4) := by
  rw [truncTau_def]
  have hne : 4 + ε ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem one_sub_two_add_mul_truncTau_neg {ε : ℝ} (hε : 0 < ε) :
    1 - (2 + ε) * truncTau ε < 0 := by
  rw [truncTau_def]
  have hne : 4 + ε ≠ 0 := by linarith
  have hid : 1 - (2 + ε) * (1 / 2 - ε / (4 * (4 + ε))) =
      -(ε * (6 + ε) / (4 * (4 + ε))) := by
    field_simp [hne]
    ring
  rw [hid]
  have hpos : 0 < ε * (6 + ε) / (4 * (4 + ε)) := by positivity
  linarith

theorem half_sub_three_add_mul_truncTau_neg {ε : ℝ} (hε : 0 < ε) :
    1 / 2 - (3 + ε) * truncTau ε < 0 := by
  have h1 : 1 / 4 < truncTau ε := truncTau_gt_one_fourth hε
  have h2 : 3 < 3 + ε := by linarith
  nlinarith

end TruncTau

section TruncatedArray

/-- Entrywise truncation of `Z` at norm threshold `L ^ τ`: entries with `‖Z a b ω‖ ≤ L ^ τ`
are kept and larger entries are zeroed out. -/
noncomputable def truncArray {Ω 𝔽 : Type*} [Norm 𝔽] [Zero 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (L τ : ℝ) (a b : ℕ) (ω : Ω) : 𝔽 :=
  if ‖Z a b ω‖ ≤ L ^ τ then Z a b ω else 0

theorem truncArray_def {Ω 𝔽 : Type*} [Norm 𝔽] [Zero 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    truncArray Z L τ a b ω = if ‖Z a b ω‖ ≤ L ^ τ then Z a b ω else 0 := rfl

@[simp]
theorem truncArray_of_norm_le {Ω 𝔽 : Type*} [Norm 𝔽] [Zero 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {L τ : ℝ} {a b : ℕ} {ω : Ω} (h : ‖Z a b ω‖ ≤ L ^ τ) :
    truncArray Z L τ a b ω = Z a b ω := by
  simp [truncArray_def, h]

@[simp]
theorem truncArray_of_norm_gt {Ω 𝔽 : Type*} [Norm 𝔽] [Zero 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {L τ : ℝ} {a b : ℕ} {ω : Ω} (h : L ^ τ < ‖Z a b ω‖) :
    truncArray Z L τ a b ω = 0 := by
  simp [truncArray_def, h.not_ge]

theorem sub_truncArray_eq_ite {Ω 𝔽 : Type*} [Norm 𝔽] [AddGroup 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    Z a b ω - truncArray Z L τ a b ω = if L ^ τ < ‖Z a b ω‖ then Z a b ω else 0 := by
  rw [truncArray_def]
  split_ifs with h1 h2 h2
  · exact absurd h1 h2.not_ge
  · exact sub_self _
  · exact sub_zero _
  · exact absurd (le_of_not_gt h2) h1

/-- Pointwise norm of `truncArray` is bounded by `‖Z a b ω‖`. -/
theorem norm_truncArray_le_norm {Ω 𝔽 : Type*} [NormedAddCommGroup 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    ‖truncArray Z L τ a b ω‖ ≤ ‖Z a b ω‖ := by
  rw [truncArray_def]
  split_ifs
  · exact le_rfl
  · simp [norm_nonneg]

/-- Pointwise norm of `truncArray` is bounded by `L ^ τ` whenever `0 ≤ L ^ τ`. -/
theorem norm_truncArray_le {Ω 𝔽 : Type*} [NormedAddCommGroup 𝔽]
    (Z : ℕ → ℕ → Ω → 𝔽) {L τ : ℝ} (hL : 0 ≤ L ^ τ) (a b : ℕ) (ω : Ω) :
    ‖truncArray Z L τ a b ω‖ ≤ L ^ τ := by
  rw [truncArray_def]
  split_ifs with h
  · exact h
  · simpa using hL

/-- Deterministic mean shift `𝔼[Z^{tr, L}_{a, b}]` under probability measure `P`. -/
noncomputable def truncShift {Ω 𝔽 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝔽]
    [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) : 𝔽 :=
  ∫ ω, truncArray Z L τ a b ω ∂P

theorem truncShift_def {Ω 𝔽 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝔽]
    [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) :
    truncShift Z P L τ a b = ∫ ω, truncArray Z L τ a b ω ∂P := rfl

/-- Recentered truncated entry array `\widetilde{Z}^{(L)}_{a, b} = Z^{tr, L}_{a, b} - μ^{(L)}`. -/
noncomputable def recenteredTruncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝔽]
    [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) (ω : Ω) : 𝔽 :=
  truncArray Z L τ a b ω - truncShift Z P L τ a b

theorem recenteredTruncArray_def {Ω 𝔽 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝔽]
    [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    recenteredTruncArray Z P L τ a b ω =
      truncArray Z L τ a b ω - truncShift Z P L τ a b := rfl

@[simp, grind =]
theorem recenteredTruncArray_apply {Ω 𝔽 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝔽]
    [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    recenteredTruncArray Z P L τ a b ω =
      truncArray Z L τ a b ω - truncShift Z P L τ a b := rfl

theorem truncArray_eq_recenteredTruncArray_add {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup 𝔽] [NormedSpace ℝ 𝔽] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω)
    (L τ : ℝ) (a b : ℕ) (ω : Ω) :
    truncArray Z L τ a b ω =
      recenteredTruncArray Z P L τ a b ω + truncShift Z P L τ a b := by
  rw [recenteredTruncArray_def, sub_add_cancel]

theorem measurable_truncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b))
    (L τ : ℝ) (a b : ℕ) : Measurable (truncArray Z L τ a b) := by
  have hset : MeasurableSet {ω | ‖Z a b ω‖ ≤ L ^ τ} :=
    (continuous_norm.measurable.comp (hZ a b)) measurableSet_Iic
  change Measurable fun ω ↦ if ‖Z a b ω‖ ≤ L ^ τ then Z a b ω else 0
  exact (hZ a b).ite hset measurable_const

theorem measurable_recenteredTruncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽}
    (hZ : ∀ a b, Measurable (Z a b)) (P : Measure Ω) (L τ : ℝ) (a b : ℕ) :
    Measurable (recenteredTruncArray Z P L τ a b) := by
  let _ := secondCountableTopology_dyson 𝔽
  exact (measurable_truncArray hZ L τ a b).sub measurable_const

theorem integrable_truncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b)) (L τ : ℝ) (a b : ℕ) :
    Integrable (truncArray Z L τ a b) P := by
  refine Integrable.of_bound (aestronglyMeasurable_dyson (measurable_truncArray hZ L τ a b))
    (max (L ^ τ) 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [truncArray_def]
  split_ifs with h
  · exact h.trans (le_max_left _ _)
  · simp

theorem isBoundedDysonArray_truncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽}
    (hZ : ∀ a b, Measurable (Z a b)) {L τ : ℝ} (hL : 0 ≤ L ^ τ) :
    IsBoundedDysonArray (truncArray Z L τ) (L ^ τ) :=
  ⟨hL, measurable_truncArray hZ L τ, fun a b ω ↦ norm_truncArray_le Z hL a b ω⟩

theorem IsIndependentDysonArray.truncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽}
    {P : Measure Ω} (hZ : IsIndependentDysonArray Z P) (L τ : ℝ) :
    IsIndependentDysonArray (truncArray Z L τ) P := by
  refine ⟨hZ.1, measurable_truncArray hZ.2.1 L τ, ?_⟩
  let f : 𝔽 → 𝔽 := fun x ↦ if ‖x‖ ≤ L ^ τ then x else 0
  have hf : Measurable f :=
    measurable_id.ite (continuous_norm.measurable measurableSet_Iic) measurable_const
  exact hZ.2.2.comp (fun _ ↦ f) (fun _ ↦ hf)

theorem IsIndependentDysonArray.recenteredTruncArray {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽}
    {P : Measure Ω} (hZ : IsIndependentDysonArray Z P) (L τ : ℝ) :
    IsIndependentDysonArray (recenteredTruncArray Z P L τ) P := by
  refine ⟨hZ.1, measurable_recenteredTruncArray hZ.2.1 P L τ, ?_⟩
  let _ := secondCountableTopology_dyson 𝔽
  let f : ℕ × ℕ → 𝔽 → 𝔽 := fun e x ↦
    (if ‖x‖ ≤ L ^ τ then x else 0) - truncShift Z P L τ e.1 e.2
  have hf : ∀ e, Measurable (f e) := fun e ↦
    (measurable_id.ite (continuous_norm.measurable measurableSet_Iic) measurable_const).sub
      measurable_const
  exact hZ.2.2.comp f hf

end TruncatedArray

section EntryBounds

theorem HasDysonEntryMoments.integrable_norm_pow_of_le_four {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    (a b : ℕ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun ω ↦ ‖Z a b ω‖ ^ k) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Z a b ω‖ ^ k) P :=
    ((continuous_norm.pow k).measurable.comp (hZ.2.2.1 a b)).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add (hZ.2.2.2.2.2 a b).1).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  dsimp only [Pi.add_apply]
  by_cases h1 : ‖Z a b ω‖ ≤ 1
  · linarith [pow_le_one₀ (norm_nonneg (Z a b ω)) h1 (n := k),
      Real.rpow_nonneg (norm_nonneg (Z a b ω)) (4 + ε)]
  · push Not at h1
    have hpow : ‖Z a b ω‖ ^ k ≤ ‖Z a b ω‖ ^ (4 + ε) := by
      rw [← Real.rpow_natCast]
      have hk4 : (k : ℝ) ≤ 4 + ε := by
        have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        linarith [hZ.1]
      exact Real.rpow_le_rpow_of_exponent_le h1.le hk4
    linarith

theorem HasDysonEntryMoments.integral_norm_pow_le_of_le_four {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    (a b : ℕ) {k : ℕ} (hk : k ≤ 4) :
    ∫ ω, ‖Z a b ω‖ ^ k ∂P ≤ 1 + M := by
  have hdom : ∀ ω, ‖Z a b ω‖ ^ k ≤ 1 + ‖Z a b ω‖ ^ (4 + ε) := fun ω ↦ by
    by_cases h1 : ‖Z a b ω‖ ≤ 1
    · linarith [pow_le_one₀ (norm_nonneg (Z a b ω)) h1 (n := k),
        Real.rpow_nonneg (norm_nonneg (Z a b ω)) (4 + ε)]
    · push Not at h1
      have hpow : ‖Z a b ω‖ ^ k ≤ ‖Z a b ω‖ ^ (4 + ε) := by
        rw [← Real.rpow_natCast]
        have hk4 : (k : ℝ) ≤ 4 + ε := by
          have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
          linarith [hZ.1]
        exact Real.rpow_le_rpow_of_exponent_le h1.le hk4
      linarith
  calc
    ∫ ω, ‖Z a b ω‖ ^ k ∂P
        ≤ ∫ ω, (1 + ‖Z a b ω‖ ^ (4 + ε)) ∂P :=
          integral_mono (hZ.integrable_norm_pow_of_le_four a b hk)
            ((integrable_const (1 : ℝ)).add (hZ.2.2.2.2.2 a b).1) hdom
    _ = 1 + ∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P := by
          rw [integral_add (integrable_const (1 : ℝ)) (hZ.2.2.2.2.2 a b).1, integral_const,
            smul_eq_mul, probReal_univ, one_mul]
    _ ≤ 1 + M := add_le_add_right (hZ.2.2.2.2.2 a b).2 1

theorem HasDysonEntryMoments.integral_norm_pow_indicator_gt_le {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    {L τ : ℝ} (hL : 0 < L) (a b : ℕ) {k : ℕ} (hk : k ≤ 4) :
    ∫ ω, (if L ^ τ < ‖Z a b ω‖ then ‖Z a b ω‖ ^ k else 0) ∂P ≤
      M * L ^ (-((4 + ε - (k : ℝ)) * τ)) := by
  have hB : 0 < L ^ τ := Real.rpow_pos_of_pos hL τ
  have hq : 0 ≤ 4 + ε - (k : ℝ) := by
    have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    linarith [hZ.1]
  have hmeas : Measurable fun ω ↦ if L ^ τ < ‖Z a b ω‖ then ‖Z a b ω‖ ^ k else 0 :=
    ((continuous_norm.pow k).measurable.comp (hZ.2.2.1 a b)).ite
      ((continuous_norm.measurable.comp (hZ.2.2.1 a b)) measurableSet_Ioi) measurable_const
  have hdom : ∀ ω, (if L ^ τ < ‖Z a b ω‖ then ‖Z a b ω‖ ^ k else 0) ≤
      ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(4 + ε - (k : ℝ))) := fun ω ↦ by
    split_ifs with hgt
    · have hpos : 0 < ‖Z a b ω‖ := lt_trans hB hgt
      have hratio : 1 ≤ (‖Z a b ω‖ / L ^ τ) ^ (4 + ε - (k : ℝ)) :=
        Real.one_le_rpow ((one_le_div hB).mpr hgt.le) hq
      calc
        ‖Z a b ω‖ ^ k = ‖Z a b ω‖ ^ k * 1 := (mul_one _).symm
        _ ≤ ‖Z a b ω‖ ^ k * (‖Z a b ω‖ / L ^ τ) ^ (4 + ε - (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (pow_nonneg (norm_nonneg _) _)
        _ = (‖Z a b ω‖ ^ (k : ℝ) * ‖Z a b ω‖ ^ (4 + ε - (k : ℝ))) *
              (L ^ τ) ^ (-(4 + ε - (k : ℝ))) := by
            rw [Real.div_rpow (norm_nonneg _) hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le,
              Real.rpow_natCast, mul_assoc]
        _ = ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(4 + ε - (k : ℝ))) := by
            rw [← Real.rpow_add hpos, add_sub_cancel]
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hB.le _)
  have hint : Integrable (fun ω ↦ if L ^ τ < ‖Z a b ω‖ then ‖Z a b ω‖ ^ k else 0) P :=
    ((hZ.2.2.2.2.2 a b).1.mul_const _).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        exact hdom ω)
  calc
    ∫ ω, (if L ^ τ < ‖Z a b ω‖ then ‖Z a b ω‖ ^ k else 0) ∂P
        ≤ ∫ ω, ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(4 + ε - (k : ℝ))) ∂P :=
          integral_mono hint ((hZ.2.2.2.2.2 a b).1.mul_const _) hdom
    _ = (∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P) * (L ^ τ) ^ (-(4 + ε - (k : ℝ))) :=
          integral_mul_const _ _
    _ ≤ M * (L ^ τ) ^ (-(4 + ε - (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (hZ.2.2.2.2.2 a b).2 (Real.rpow_nonneg hB.le _)
    _ = M * L ^ (-((4 + ε - (k : ℝ)) * τ)) := by
          rw [← Real.rpow_mul hL.le]; congr 2; ring

theorem HasDysonEntryMoments.integrable_entry {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M) (a b : ℕ) :
    Integrable (Z a b) P := by
  refine ((integrable_const (1 : ℝ)).add (hZ.integrable_norm_sq a b)).mono'
    (aestronglyMeasurable_dyson (hZ.2.2.1 a b)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖Z a b ω‖ - 1)]

theorem HasDysonEntryMoments.prob_norm_gt_le {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    {L : ℝ} (hL : 0 < L) (τ : ℝ) (a b : ℕ) :
    P.real {ω | L ^ τ < ‖Z a b ω‖} ≤ M * L ^ (-(τ * (4 + ε))) := by
  have hB : 0 < L ^ τ := Real.rpow_pos_of_pos hL τ
  let S : Set Ω := {ω | L ^ τ < ‖Z a b ω‖}
  have hS : MeasurableSet S := (continuous_norm.measurable.comp (hZ.2.2.1 a b)) measurableSet_Ioi
  have hq : 0 < 4 + ε := by linarith [hZ.1]
  have hind : ∀ ω, S.indicator (fun _ ↦ (L ^ τ) ^ (4 + ε)) ω ≤ ‖Z a b ω‖ ^ (4 + ε) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [S, mem_ofPred_eq] at hω
      rw [Set.indicator_of_mem hω]
      exact Real.rpow_le_rpow hB.le hω.le hq.le
    · rw [Set.indicator_of_notMem hω]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hmul : (L ^ τ) ^ (4 + ε) * P.real S ≤ M := by
    calc
      (L ^ τ) ^ (4 + ε) * P.real S
          = ∫ ω, S.indicator (fun _ ↦ (L ^ τ) ^ (4 + ε)) ω ∂P := by
            rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ ∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P :=
            integral_mono ((integrable_const _).indicator hS) (hZ.2.2.2.2.2 a b).1 hind
      _ ≤ M := (hZ.2.2.2.2.2 a b).2
  have hBq : 0 < (L ^ τ) ^ (4 + ε) := Real.rpow_pos_of_pos hB _
  calc
    P.real S ≤ M / (L ^ τ) ^ (4 + ε) := (le_div_iff₀' hBq).mpr hmul
    _ = M * ((L ^ τ) ^ (4 + ε))⁻¹ := div_eq_mul_inv _ _
    _ = M * (L ^ τ) ^ (-(4 + ε)) := by rw [Real.rpow_neg hB.le]
    _ = M * L ^ (-(τ * (4 + ε))) := by rw [← Real.rpow_mul hL.le]; ring_nf

theorem HasDysonEntryMoments.norm_truncShift_le_one {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    (L τ : ℝ) (a b : ℕ) :
    ‖truncShift Z P L τ a b‖ ≤ 1 := by
  rw [truncShift_def]
  calc
    ‖∫ ω, truncArray Z L τ a b ω ∂P‖
        ≤ ∫ ω, ‖truncArray Z L τ a b ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ((1 + ‖Z a b ω‖ ^ 2) / 2) ∂P := by
        refine integral_mono (integrable_truncArray (P := P) hZ.2.2.1 L τ a b).norm
          (((integrable_const (1 : ℝ)).add (hZ.integrable_norm_sq a b)).div_const 2) fun ω ↦ ?_
        have htr : ‖truncArray Z L τ a b ω‖ ≤ ‖Z a b ω‖ := norm_truncArray_le_norm Z L τ a b ω
        nlinarith [sq_nonneg (‖Z a b ω‖ - 1)]
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hZ.integrable_norm_sq a b),
          integral_const, smul_eq_mul, probReal_univ, one_mul,
          hZ.integral_norm_sq_eq_one a b]
        norm_num

theorem HasDysonEntryMoments.norm_truncShift_le {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    {L : ℝ} (hL : 0 < L) (τ : ℝ) (a b : ℕ) :
    ‖truncShift Z P L τ a b‖ ≤ M * L ^ (-(τ * (3 + ε))) := by
  have hB : 0 < L ^ τ := Real.rpow_pos_of_pos hL τ
  let S : Set Ω := {ω | L ^ τ < ‖Z a b ω‖}
  have hS : MeasurableSet S := (continuous_norm.measurable.comp (hZ.2.2.1 a b)) measurableSet_Ioi
  have hsplit : (fun ω ↦ Z a b ω) = fun ω ↦ truncArray Z L τ a b ω + S.indicator (Z a b) ω := by
    ext1 ω
    rw [truncArray_def]
    by_cases hω : ω ∈ S
    · have hgt : L ^ τ < ‖Z a b ω‖ := hω
      simp [S, hgt, not_le_of_gt hgt]
    · have hle : ‖Z a b ω‖ ≤ L ^ τ := not_lt.mp hω
      simp [S, hle, not_lt_of_ge hle]
  have hint_tr := integrable_truncArray (P := P) hZ.2.2.1 L τ a b
  have hint_ind : Integrable (S.indicator (Z a b)) P := (hZ.integrable_entry a b).indicator hS
  have hzero : truncShift Z P L τ a b + ∫ ω, S.indicator (Z a b) ω ∂P = 0 := by
    rw [truncShift_def, ← integral_add hint_tr hint_ind]
    simpa only [← hsplit] using hZ.integral_entry_eq_zero a b
  have hneg : truncShift Z P L τ a b = - ∫ ω, S.indicator (Z a b) ω ∂P :=
    eq_neg_of_add_eq_zero_left hzero
  have hdom : ∀ ω, ‖S.indicator (Z a b) ω‖ ≤ ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(3 + ε)) := by
    intro ω
    by_cases hω : ω ∈ S
    · have hgt : L ^ τ < ‖Z a b ω‖ := hω
      rw [Set.indicator_of_mem hω]
      have hpos : 0 < ‖Z a b ω‖ := lt_trans hB hgt
      have hratio : 1 ≤ (‖Z a b ω‖ / L ^ τ) ^ (3 + ε) :=
        Real.one_le_rpow ((one_le_div hB).mpr hgt.le) (by linarith [hZ.1])
      calc
        ‖Z a b ω‖ = ‖Z a b ω‖ * 1 := (mul_one _).symm
        _ ≤ ‖Z a b ω‖ * (‖Z a b ω‖ / L ^ τ) ^ (3 + ε) :=
            mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
        _ = (‖Z a b ω‖ ^ (1 : ℝ) * ‖Z a b ω‖ ^ (3 + ε)) * (L ^ τ) ^ (-(3 + ε)) := by
            rw [Real.div_rpow (norm_nonneg _) hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le,
              Real.rpow_one, mul_assoc]
        _ = ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(3 + ε)) := by
            rw [← Real.rpow_add hpos, show (1 : ℝ) + (3 + ε) = 4 + ε by ring]
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hB.le _)
  calc
    ‖truncShift Z P L τ a b‖ = ‖∫ ω, S.indicator (Z a b) ω ∂P‖ := by rw [hneg, norm_neg]
    _ ≤ ∫ ω, ‖S.indicator (Z a b) ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖Z a b ω‖ ^ (4 + ε) * (L ^ τ) ^ (-(3 + ε)) ∂P :=
        integral_mono hint_ind.norm ((hZ.2.2.2.2.2 a b).1.mul_const _) hdom
    _ = (∫ ω, ‖Z a b ω‖ ^ (4 + ε) ∂P) * (L ^ τ) ^ (-(3 + ε)) := integral_mul_const _ _
    _ ≤ M * (L ^ τ) ^ (-(3 + ε)) :=
        mul_le_mul_of_nonneg_right (hZ.2.2.2.2.2 a b).2 (Real.rpow_nonneg hB.le _)
    _ = M * L ^ (-(τ * (3 + ε))) := by rw [← Real.rpow_mul hL.le]; ring_nf

theorem HasDysonEntryMoments.norm_recenteredTruncArray_le {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 ≤ τ) (a b : ℕ) (ω : Ω) :
    ‖recenteredTruncArray Z P L τ a b ω‖ ≤ 2 * L ^ τ := by
  have h1 : 1 ≤ L ^ τ := Real.one_le_rpow hL hτ
  have htr : ‖truncArray Z L τ a b ω‖ ≤ L ^ τ :=
    norm_truncArray_le Z (zero_le_one.trans h1) a b ω
  have hsh : ‖truncShift Z P L τ a b‖ ≤ 1 := hZ.norm_truncShift_le_one L τ a b
  rw [recenteredTruncArray_def]
  exact (norm_sub_le _ _).trans (by linarith)

theorem HasDysonEntryMoments.isBoundedDysonArray_recenteredTruncArray {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 ≤ τ) :
    IsBoundedDysonArray (recenteredTruncArray Z P L τ) (2 * L ^ τ) :=
  ⟨by positivity, measurable_recenteredTruncArray hZ.2.2.1 P L τ,
    hZ.norm_recenteredTruncArray_le hL hτ⟩

theorem integral_recenteredTruncArray_eq_zero {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} (hZ : ∀ a b, Measurable (Z a b)) (L τ : ℝ) (a b : ℕ) :
    ∫ ω, recenteredTruncArray Z P L τ a b ω ∂P = 0 := by
  let _ := completeSpace_dyson 𝔽
  simp_rw [recenteredTruncArray_def]
  rw [integral_sub (integrable_truncArray (P := P) hZ L τ a b) (integrable_const _),
    integral_const, probReal_univ, one_smul, ← truncShift_def, sub_self]

theorem HasDysonEntryMoments.integral_norm_sq_recenteredTruncArray_le {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) (L τ : ℝ) (a b : ℕ) :
    ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 2 ∂P ≤ 1 := by
  let _ := completeSpace_dyson 𝔽
  let c : 𝔽 := truncShift Z P L τ a b
  have hexp : (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ 2) = fun ω ↦
      (‖truncArray Z L τ a b ω‖ ^ 2 + ‖c‖ ^ 2) - 2 * inner ℝ (truncArray Z L τ a b ω) c := by
    ext1 ω
    rw [recenteredTruncArray_def, norm_sub_sq_real]
    ring
  have hint_tr := integrable_truncArray (P := P) hZ.2.2.1 L τ a b
  have hint_sq : Integrable (fun ω ↦ ‖truncArray Z L τ a b ω‖ ^ 2) P :=
    (hZ.integrable_norm_sq a b).mono'
      ((continuous_norm.pow 2).measurable.comp
        (measurable_truncArray hZ.2.2.1 L τ a b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (truncArray Z L τ a b ω), norm_nonneg (Z a b ω)])
          (norm_truncArray_le_norm Z L τ a b ω))
  have hint_in : Integrable (fun ω ↦ inner ℝ (truncArray Z L τ a b ω) c) P :=
    (hint_tr.norm.mul_const ‖c‖).mono'
      ((continuous_id.inner continuous_const).measurable.comp
        (measurable_truncArray hZ.2.2.1 L τ a b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ abs_real_inner_le_norm _ _)
  have hin_val : ∫ ω, inner ℝ (truncArray Z L τ a b ω) c ∂P = ‖c‖ ^ 2 := by
    have hcomm := integral_inner (𝕜 := ℝ) hint_tr c
    simp_rw [real_inner_comm (truncArray Z L τ a b _) c] at hcomm ⊢
    rw [hcomm, ← truncShift_def, real_inner_self_eq_norm_sq]
  have hint_left : Integrable (fun ω ↦ ‖truncArray Z L τ a b ω‖ ^ 2 + ‖c‖ ^ 2) P :=
    hint_sq.add (integrable_const (‖c‖ ^ 2))
  have hint_right : Integrable (fun ω ↦ 2 * inner ℝ (truncArray Z L τ a b ω) c) P :=
    hint_in.const_mul 2
  rw [hexp, integral_sub hint_left hint_right,
    integral_add hint_sq (integrable_const (‖c‖ ^ 2)), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul, hin_val]
  have htr_le : ∫ ω, ‖truncArray Z L τ a b ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Z a b ω‖ ^ 2 ∂P :=
    integral_mono hint_sq (hZ.integrable_norm_sq a b) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_truncArray_le_norm Z L τ a b ω) 2
  rw [hZ.integral_norm_sq_eq_one a b] at htr_le
  nlinarith [sq_nonneg ‖c‖]

theorem HasDysonEntryMoments.integral_norm_pow_four_recenteredTruncArray_le {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) (L τ : ℝ) (a b : ℕ) :
    ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ∂P ≤ 8 * (2 + M) := by
  have hint4 : Integrable (fun ω ↦ ‖Z a b ω‖ ^ 4) P := hZ.integrable_norm_pow_four a b
  have hmeas_rt : Measurable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4) :=
    (continuous_norm.pow 4).measurable.comp (measurable_recenteredTruncArray hZ.2.2.1 P L τ a b)
  have hsh : ‖truncShift Z P L τ a b‖ ≤ 1 := hZ.norm_truncShift_le_one L τ a b
  have hdom : ∀ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ≤ 8 * (‖Z a b ω‖ ^ 4 + 1) := by
    intro ω
    have hn : ‖recenteredTruncArray Z P L τ a b ω‖ ≤ ‖Z a b ω‖ + 1 := by
      rw [recenteredTruncArray_def]
      exact (norm_sub_le _ _).trans (add_le_add (norm_truncArray_le_norm Z L τ a b ω) hsh)
    have h4 : (‖Z a b ω‖ + 1) ^ 4 ≤ 8 * (‖Z a b ω‖ ^ 4 + 1) := by
      have hsq : 0 ≤ (‖Z a b ω‖ - 1) ^ 2 * (‖Z a b ω‖ + 1) ^ 2 := by positivity
      have hsq2 : 0 ≤ (‖Z a b ω‖ ^ 2 - 1) ^ 2 := sq_nonneg _
      nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans h4
  have hint_rt : Integrable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4) P :=
    ((hint4.add (integrable_const (1 : ℝ))).const_mul 8).mono' hmeas_rt.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        exact hdom ω)
  calc
    ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ∂P
        ≤ ∫ ω, 8 * (‖Z a b ω‖ ^ 4 + 1) ∂P :=
          integral_mono hint_rt ((hint4.add (integrable_const (1 : ℝ))).const_mul 8) hdom
    _ = 8 * (∫ ω, ‖Z a b ω‖ ^ 4 ∂P + 1) := by
          rw [integral_const_mul, integral_add hint4 (integrable_const (1 : ℝ)), integral_const,
            smul_eq_mul, probReal_univ, one_mul]
    _ ≤ 8 * ((1 + M) + 1) := by
          have := hZ.integral_norm_pow_le_of_le_four a b (k := 4) le_rfl
          linarith
    _ = 8 * (2 + M) := by ring

theorem HasDysonEntryMoments.integral_norm_pow_recenteredTruncArray_le {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 ≤ τ)
    (a b : ℕ) (k : ℕ) :
    ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ k ∂P ≤
      (1 + 8 * (2 + M)) * (2 * L ^ τ) ^ (k - 4) := by
  have h1 : 1 ≤ L ^ τ := Real.one_le_rpow hL hτ
  have h2B : 0 ≤ 2 * L ^ τ := by linarith
  have hmeas_rt : Measurable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ k) :=
    (continuous_norm.pow k).measurable.comp (measurable_recenteredTruncArray hZ.2.2.1 P L τ a b)
  have hint4 : Integrable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4) P := by
    have hm4 : Measurable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4) :=
      (continuous_norm.pow 4).measurable.comp (measurable_recenteredTruncArray hZ.2.2.1 P L τ a b)
    exact (integrable_const ((2 * L ^ τ) ^ 4)).mono' hm4.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZ.norm_recenteredTruncArray_le hL hτ a b ω) 4)
  have hintk : Integrable (fun ω ↦ ‖recenteredTruncArray Z P L τ a b ω‖ ^ k) P :=
    (integrable_const ((2 * L ^ τ) ^ k)).mono' hmeas_rt.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hZ.norm_recenteredTruncArray_le hL hτ a b ω) k)
  by_cases hk : k ≤ 4
  · have hksub : k - 4 = 0 := Nat.sub_eq_zero_of_le hk
    rw [hksub, pow_zero, mul_one]
    have hdom : ∀ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ k ≤
        1 + ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 := fun ω ↦ by
      by_cases hn : ‖recenteredTruncArray Z P L τ a b ω‖ ≤ 1
      · linarith [pow_le_one₀ (norm_nonneg (recenteredTruncArray Z P L τ a b ω)) hn (n := k),
          pow_nonneg (norm_nonneg (recenteredTruncArray Z P L τ a b ω)) 4]
      · push Not at hn
        linarith [pow_le_pow_right₀ hn.le hk]
    calc
      ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ k ∂P
          ≤ ∫ ω, (1 + ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4) ∂P :=
            integral_mono hintk ((integrable_const (1 : ℝ)).add hint4) hdom
      _ = 1 + ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ∂P := by
            rw [integral_add (integrable_const (1 : ℝ)) hint4, integral_const, smul_eq_mul,
              probReal_univ, one_mul]
      _ ≤ 1 + 8 * (2 + M) :=
            add_le_add_right (hZ.integral_norm_pow_four_recenteredTruncArray_le L τ a b) 1
  · push Not at hk
    have hsplit : k = (k - 4) + 4 := by omega
    have hdom : ∀ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ k ≤
        (2 * L ^ τ) ^ (k - 4) * ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 := fun ω ↦ by
      conv_lhs => rw [hsplit, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hZ.norm_recenteredTruncArray_le hL hτ a b ω) (k - 4))
        (pow_nonneg (norm_nonneg _) 4)
    calc
      ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ k ∂P
          ≤ ∫ ω, (2 * L ^ τ) ^ (k - 4) * ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ∂P :=
            integral_mono hintk (hint4.const_mul _) hdom
      _ = (2 * L ^ τ) ^ (k - 4) * ∫ ω, ‖recenteredTruncArray Z P L τ a b ω‖ ^ 4 ∂P :=
            integral_const_mul _ _
      _ ≤ (2 * L ^ τ) ^ (k - 4) * (8 * (2 + M)) :=
            mul_le_mul_of_nonneg_left (hZ.integral_norm_pow_four_recenteredTruncArray_le L τ a b)
              (pow_nonneg h2B _)
      _ ≤ (1 + 8 * (2 + M)) * (2 * L ^ τ) ^ (k - 4) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h2B _)

end EntryBounds

section EventualAgreement

theorem prob_submatrixArray_ne_truncArray_le {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ : HasDysonEntryMoments Z P ε M)
    {L : ℝ} (hL : 0 < L) (τ : ℝ) {m n : ℕ} (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) :
    P.real {ω | submatrixArray Z ρ γ ω ≠ submatrixArray (truncArray Z L τ) ρ γ ω} ≤
      (m : ℝ) * n * M * L ^ (-(τ * (4 + ε))) := by
  let S : Finset (Fin m × Fin n) := Finset.univ
  have hsub : {ω | submatrixArray Z ρ γ ω ≠ submatrixArray (truncArray Z L τ) ρ γ ω} ⊆
      ⋃ p ∈ S, {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, ne_eq, mem_iUnion] at hω ⊢
    by_contra hnone
    push Not at hnone
    apply hω
    ext a b
    rw [submatrixArray_apply, submatrixArray_apply]
    exact (truncArray_of_norm_le (hnone (a, b) (Finset.mem_univ _))).symm
  have hunion : P.real (⋃ p ∈ S, {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖}) ≤
      ∑ p ∈ S, P.real {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖} := by
    rw [measureReal_def]
    calc
      (P (⋃ p ∈ S, {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖})).toReal
          ≤ (∑ p ∈ S, P {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖}).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
              (measure_biUnion_finset_le S _)
      _ = ∑ p ∈ S, P.real {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖} :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _
  calc
    P.real {ω | submatrixArray Z ρ γ ω ≠ submatrixArray (truncArray Z L τ) ρ γ ω}
        ≤ P.real (⋃ p ∈ S, {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ S, P.real {ω | L ^ τ < ‖Z (ρ p.1) (γ p.2) ω‖} := hunion
    _ ≤ ∑ _p ∈ S, M * L ^ (-(τ * (4 + ε))) :=
        Finset.sum_le_sum fun p _ ↦ hZ.prob_norm_gt_le hL τ (ρ p.1) (γ p.2)
    _ = (m : ℝ) * n * M * L ^ (-(τ * (4 + ε))) := by
        simp [S, Finset.sum_const, Finset.card_univ, Fintype.card_prod, mul_assoc]

theorem tendsto_prob_submatrixArray_ne_truncArray {ι Ω 𝔽 : Type*} {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) :
    Tendsto (fun i ↦ P.real {ω | submatrixArray Z (ρ i) (γ i) ω ≠
      submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω}) l (𝓝 0) := by
  rcases hm with ⟨C₁, hC₁⟩
  rcases hn with ⟨C₂, hC₂⟩
  have hpow0 : Tendsto (fun i ↦ (max C₁ 0 * max C₂ 0 * M) * (L i) ^ (-(ε / 4))) l (𝓝 0) := by
    have hpos : 0 < ε / 4 := by linarith [hZ.1]
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hpos).comp hL).const_mul (max C₁ 0 * max C₂ 0 * M)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow0
  filter_upwards [hL.eventually_ge_atTop 1, hC₁, hC₂] with i hiL him hin
  have hLpos : 0 < L i := by linarith
  have hmle : (m i : ℝ) ≤ max C₁ 0 * L i :=
    him.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
  have hnle : (n i : ℝ) ≤ max C₂ 0 * L i :=
    hin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
  calc
    P.real {ω | submatrixArray Z (ρ i) (γ i) ω ≠
        submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω}
        ≤ (m i : ℝ) * n i * M * (L i) ^ (-(truncTau ε * (4 + ε))) :=
          prob_submatrixArray_ne_truncArray_le hZ hLpos (truncTau ε) (ρ i) (γ i)
    _ ≤ (max C₁ 0 * L i) * (max C₂ 0 * L i) * M * (L i) ^ (-(truncTau ε * (4 + ε))) := by
          gcongr; exact hZ.2.1
    _ = (max C₁ 0 * max C₂ 0 * M) * ((L i) ^ (2 : ℝ) * (L i) ^ (-(truncTau ε * (4 + ε)))) := by
          rw [Real.rpow_two]; ring
    _ = (max C₁ 0 * max C₂ 0 * M) * (L i) ^ (-(ε / 4)) := by
          rw [← Real.rpow_add hLpos, ← sub_eq_add_neg, two_sub_truncTau_mul_add_four hZ.1]

theorem tendsto_prob_submatrixArray_ne_truncArray_of_tendsto_div {ι Ω 𝔽 : Type*} {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} {μ ν : ℝ}
    (hm : Tendsto (fun i ↦ (m i : ℝ) / L i) l (𝓝 μ))
    (hn : Tendsto (fun i ↦ (n i : ℝ) / L i) l (𝓝 ν))
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) :
    Tendsto (fun i ↦ P.real {ω | submatrixArray Z (ρ i) (γ i) ω ≠
      submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω}) l (𝓝 0) := by
  refine tendsto_prob_submatrixArray_ne_truncArray hZ hL ?_ ?_ ρ γ
  · refine ⟨μ + 1, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0, hm.eventually_lt_const (lt_add_one μ)] with i hiL him
    exact ((div_lt_iff₀ hiL).mp him).le
  · refine ⟨ν + 1, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0, hn.eventually_lt_const (lt_add_one ν)] with i hiL hin
    exact ((div_lt_iff₀ hiL).mp hin).le

theorem tendsto_prob_wishartMatrix_ne_truncArray {ι Ω 𝔽 : Type*} {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) :
    Tendsto (fun i ↦ P.real {ω | wishartMatrix (L i) (submatrixArray Z (ρ i) (γ i) ω) ≠
      wishartMatrix (L i) (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω)})
      l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
    (tendsto_prob_submatrixArray_ne_truncArray hZ hL hm hn ρ γ)
  refine measureReal_mono (fun ω hω heq ↦ hω ?_) (measure_ne_top P _)
  rw [heq]

theorem tendsto_prob_wishartTraceStat_ne_truncArray {ι Ω 𝔽 : Type*} {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) (p : ℕ) :
    Tendsto (fun i ↦ P.real {ω | wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p ≠
      wishartTraceStat (L i)
        (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p})
      l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
    (tendsto_prob_wishartMatrix_ne_truncArray hZ hL hm hn ρ γ)
  refine measureReal_mono (fun ω hω heq ↦ hω ?_) (measure_ne_top P _)
  simp only [wishartTraceStat_def, heq]

end EventualAgreement

end ProbabilityTheory
