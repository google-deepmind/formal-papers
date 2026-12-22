module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Decision.Risk.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Information-Theoretic Minimax Risk Lower Bounds: Le Cam, Fano, and Assouad

Decision-theoretic risk against randomized Markov-kernel estimators (`ProbabilityTheory.avgRisk`,
`ProbabilityTheory.bayesRisk`, `ProbabilityTheory.minimaxRisk`) and the foundational
information-theoretic minimax lower bounds of Le Cam, Fano, and Assouad on measurable spaces.

## Main declarations

- `ProbabilityTheory.estimatorRisk`, `ProbabilityTheory.avgRisk_eq_lintegral_estimatorRisk`,
  `ProbabilityTheory.minimaxRisk_eq_iInf_iSup_estimatorRisk`: parameter risk at `θ : Θ` and
  bridges to `ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`, and
  `ProbabilityTheory.minimaxRisk`.
- `ProbabilityTheory.IsLossSeparated`, `ProbabilityTheory.IsPairwiseLossSeparated`,
  `ProbabilityTheory.isLossSeparated_of_two_mul_le_dist`,
  `ProbabilityTheory.isPairwiseLossSeparated_of_two_mul_le_dist`: loss separation and pseudometric
  $2\delta$-packing reduction.
- `ProbabilityTheory.le_cam_minimaxRisk_lower_bound`: Le Cam's two-point minimax lower bound.
- `InformationTheory.mul_avg_measureReal_sub_log_le_avg_klDiv`,
  `InformationTheory.avg_measureReal_mul_log_sub_binEntropy_le_avg_klDiv`,
  `InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le`: variational multi-event KL bounds.
- `ProbabilityTheory.fano_minimaxRisk_lower_bound`,
  `ProbabilityTheory.fano_minimaxRisk_lower_bound_of_klDiv_le`: generalized Fano minimax bounds.
- `ProbabilityTheory.hypercubeFlip`, `ProbabilityTheory.assouad_minimaxRisk_lower_bound`: Assouad's
  hypercube coordinate-flip involution and minimax lower bound.
- `ProbabilityTheory.boolZeroOneLoss`,
  `ProbabilityTheory.one_half_le_minimaxRisk_const_boolZeroOneLoss`,
  `ProbabilityTheory.minimaxRisk_id_boolZeroOneLoss_eq_zero`: nontrivial binary classification
  separation and minimax risk witnesses.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section MultiEventKL

variable {Y ι : Type*} [MeasurableSpace Y]

/-- Variational multi-event Kullback–Leibler inequality, exponential-tilting form: for `2 ≤ I.card`,
pairwise disjoint measurable events `A i`, probability measures `Q i`, and reference probability
measure `ν` with `klDiv (Q i) ν ≠ ⊤`, every `t ≥ 0` satisfies
`t * p̄ - log (exp t + |I| - 1) + log |I| ≤ d̄`. -/
theorem mul_avg_measureReal_sub_log_le_avg_klDiv {I : Finset ι} (hI : 2 ≤ I.card)
    {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hkl : ∀ i ∈ I, klDiv (Q i) ν ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    t * ((∑ i ∈ I, (Q i).real (A i)) / I.card) -
        Real.log (Real.exp t + I.card - 1) + Real.log I.card ≤
      (∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card := by
  have hM2 : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  have hMpos : (0 : ℝ) < I.card := by linarith
  have het : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht)
  have hstep : ∀ i ∈ I,
      t * (Q i).real (A i) - Real.log (1 + ν.real (A i) * (Real.exp t - 1)) ≤
        (klDiv (Q i) ν).toReal := fun i hi ↦ by
    have : IsProbabilityMeasure (Q i) := hQ i hi
    let f : Y → ℝ := (A i).indicator fun _ ↦ t
    have hexp_eq : (fun y ↦ Real.exp (f y)) =
        fun y ↦ 1 + (A i).indicator (fun _ ↦ Real.exp t - 1) y := by
      ext y; by_cases hy : y ∈ A i <;> simp [f, hy]
    have hexp : Integrable (fun y ↦ Real.exp (f y)) ν := by
      rw [hexp_eq]; exact (integrable_const 1).add ((integrable_const _).indicator (hmeas i hi))
    have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      ((integrable_const (μ := Q i) t).indicator (hmeas i hi)) hexp
    rw [show ∫ y, f y ∂(Q i) = t * (Q i).real (A i) by
          rw [integral_indicator_const _ (hmeas i hi), smul_eq_mul, mul_comm],
      show ∫ y, Real.exp (f y) ∂ν = 1 + ν.real (A i) * (Real.exp t - 1) by
        rw [hexp_eq, integral_add (integrable_const 1)
          ((integrable_const _).indicator (hmeas i hi)), integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_indicator_const _ (hmeas i hi), smul_eq_mul]] at hDV
    exact (ENNReal.ofReal_le_iff_le_toReal (hkl i hi)).1 hDV
  set u : ι → ℝ := fun i ↦ 1 + ν.real (A i) * (Real.exp t - 1)
  set U : ℝ := (Real.exp t + I.card - 1) / I.card
  have hU_pos : 0 < U := div_pos (by linarith [Real.exp_pos t]) hMpos
  have hu_pos : ∀ i ∈ I, 0 < u i := fun i _ ↦ by
    linarith [mul_nonneg (measureReal_nonneg (μ := ν) (s := A i)) het]
  have hlog_le : ∀ i ∈ I, Real.log (u i) ≤ Real.log U + u i / U - 1 := fun i hi ↦ by
    have h := Real.log_le_sub_one_of_pos (div_pos (hu_pos i hi) hU_pos)
    rw [Real.log_div (hu_pos i hi).ne' hU_pos.ne'] at h; linarith
  have hsum_u : ∑ i ∈ I, u i ≤ I.card * U := by
    have hnu : ∑ i ∈ I, ν.real (A i) ≤ 1 :=
      (sum_measureReal_le_measureReal_univ hmeas hdisj).trans_eq probReal_univ
    have h1 : ∑ i ∈ I, u i = I.card + (∑ i ∈ I, ν.real (A i)) * (Real.exp t - 1) := by
      simp [u, Finset.sum_add_distrib, Finset.sum_mul]
    have h2 : (I.card : ℝ) * U = I.card + 1 * (Real.exp t - 1) := by
      dsimp [U]; field_simp [hMpos.ne']; ring
    nlinarith
  have hsum_log : ∑ i ∈ I, Real.log (u i) ≤ I.card * Real.log U := by
    calc ∑ i ∈ I, Real.log (u i)
        ≤ ∑ i ∈ I, (Real.log U + u i / U - 1) := Finset.sum_le_sum hlog_le
      _ = I.card * Real.log U + (∑ i ∈ I, u i) / U - I.card := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      _ ≤ I.card * Real.log U + (I.card * U) / U - I.card := by gcongr
      _ = I.card * Real.log U := by rw [mul_div_cancel_right₀ _ hU_pos.ne']; ring
  have hsum_step := Finset.sum_le_sum hstep
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  rw [le_div_iff₀ hMpos]
  have hmul : (t * ((∑ i ∈ I, (Q i).real (A i)) / I.card) -
      Real.log (Real.exp t + I.card - 1) + Real.log I.card) * I.card =
      t * (∑ i ∈ I, (Q i).real (A i)) - I.card * Real.log U := by
    rw [show Real.log U = Real.log (Real.exp t + I.card - 1) - Real.log I.card from
      Real.log_div (by linarith [Real.exp_pos t]) hMpos.ne']
    field_simp [hMpos.ne']; ring
  linarith

private lemma avg_measureReal_le_one {I : Finset ι} (hI : 2 ≤ I.card) {A : ι → Set Y}
    {Q : ι → Measure Y} (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) :
    (∑ i ∈ I, (Q i).real (A i)) / I.card ≤ 1 := by
  rw [div_le_one (by exact_mod_cast (by omega : 0 < I.card))]
  calc ∑ i ∈ I, (Q i).real (A i)
      ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        have : IsProbabilityMeasure (Q i) := hQ i hi
        exact (measureReal_mono (subset_univ (A i))).trans_eq probReal_univ
    _ = I.card := by simp

/-- Sharper binary-entropy multi-event Kullback–Leibler inequality: whenever
`1 / (I.card + 1) ≤ p̄`, one has `p̄ * log I.card - binEntropy p̄ ≤ d̄`. -/
theorem avg_measureReal_mul_log_sub_binEntropy_le_avg_klDiv {I : Finset ι} (hI : 2 ≤ I.card)
    {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hkl : ∀ i ∈ I, klDiv (Q i) ν ≠ ⊤)
    (hp : 1 / (I.card + 1 : ℝ) ≤ (∑ i ∈ I, (Q i).real (A i)) / I.card) :
    ((∑ i ∈ I, (Q i).real (A i)) / I.card) * Real.log I.card -
        Real.binEntropy ((∑ i ∈ I, (Q i).real (A i)) / I.card) ≤
      (∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card := by
  set p : ℝ := (∑ i ∈ I, (Q i).real (A i)) / I.card
  set d : ℝ := (∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card
  have hM2 : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  have hMpos : (0 : ℝ) < I.card := by linarith
  rcases (avg_measureReal_le_one hI hQ).lt_or_eq with hp_lt | hp_eq
  · have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
    have h1p_pos : 0 < 1 - p := sub_pos.2 hp_lt
    have hr1 : 1 ≤ p * I.card / (1 - p) := by
      rw [le_div_iff₀ h1p_pos]; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < I.card + 1)).1 hp]
    set t : ℝ := Real.log (p * I.card / (1 - p))
    have hexpt : Real.exp t = p * I.card / (1 - p) := Real.exp_log (by linarith)
    have hvar := mul_avg_measureReal_sub_log_le_avg_klDiv (t := t) hI hdisj hmeas hQ ν hkl
      (Real.log_nonneg hr1)
    have hsum_le : Real.exp t + I.card - 1 ≤ I.card / (1 - p) := by
      have : p * I.card / (1 - p) + I.card = I.card / (1 - p) := by field_simp [h1p_pos.ne']; ring
      linarith
    have hlog_le : Real.log (Real.exp t + I.card - 1) ≤ Real.log I.card - Real.log (1 - p) :=
      (Real.log_le_log (by linarith [Real.exp_pos t]) hsum_le).trans_eq
        (Real.log_div hMpos.ne' h1p_pos.ne')
    have htp : t * p = p * Real.log p + p * Real.log I.card - p * Real.log (1 - p) := by
      dsimp [t]
      rw [Real.log_div (mul_pos hp_pos hMpos).ne' h1p_pos.ne', Real.log_mul hp_pos.ne' hMpos.ne']
      ring
    have hbin : Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
      simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring
    linarith
  · have hp_eq' : p = 1 := hp_eq
    change p * Real.log I.card - Real.binEntropy p ≤ d
    rw [hp_eq', Real.binEntropy_one, one_mul, sub_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := max 0 (Real.log (I.card / ε))
    have hvar := mul_avg_measureReal_sub_log_le_avg_klDiv (t := t) hI hdisj hmeas hQ ν hkl
      (le_max_left _ _)
    change t * p - Real.log (Real.exp t + I.card - 1) + Real.log I.card ≤ d at hvar
    rw [hp_eq', mul_one] at hvar
    have hexp_bound : Real.log (Real.exp t + I.card - 1) ≤ t + I.card * Real.exp (-t) := by
      have hle1 : Real.exp t + I.card - 1 ≤ Real.exp t * (1 + I.card * Real.exp (-t)) := by
        rw [mul_add, mul_one, ← mul_comm ((I.card : ℝ) * Real.exp (-t)), mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; linarith
      have hpos2 : 0 < 1 + (I.card : ℝ) * Real.exp (-t) := by positivity
      calc Real.log (Real.exp t + I.card - 1)
          ≤ Real.log (Real.exp t * (1 + I.card * Real.exp (-t))) :=
            Real.log_le_log (by linarith [Real.exp_pos t]) hle1
        _ = t + Real.log (1 + I.card * Real.exp (-t)) := by
            rw [Real.log_mul (Real.exp_pos t).ne' hpos2.ne', Real.log_exp]
        _ ≤ t + I.card * Real.exp (-t) := by linarith [Real.log_le_sub_one_of_pos hpos2]
    have hMeps : (I.card : ℝ) * Real.exp (-t) ≤ ε := by
      rcases le_or_gt ((I.card : ℝ) / ε) 1 with hle | hgt
      · rw [show t = 0 from max_eq_left (Real.log_nonpos (by positivity) hle), neg_zero,
          Real.exp_zero, mul_one]; exact (div_le_one hε).1 hle
      · rw [show t = Real.log (I.card / ε) from max_eq_right (Real.log_pos hgt).le, Real.exp_neg,
          Real.exp_log (by positivity), inv_div, mul_div_cancel₀ _ hMpos.ne']
    linarith

/-- Variational multi-event Kullback–Leibler inequality, unconditional `log 2` Fano form:
`p̄ * log I.card - log 2 ≤ d̄`. -/
theorem avg_measureReal_mul_log_sub_log_two_le_avg_klDiv {I : Finset ι} (hI : 2 ≤ I.card)
    {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hkl : ∀ i ∈ I, klDiv (Q i) ν ≠ ⊤) :
    ((∑ i ∈ I, (Q i).real (A i)) / I.card) * Real.log I.card - Real.log 2 ≤
      (∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card := by
  set p : ℝ := (∑ i ∈ I, (Q i).real (A i)) / I.card
  set d : ℝ := (∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card
  rcases le_or_gt (1 / (I.card + 1 : ℝ)) p with hp | hp
  · linarith [avg_measureReal_mul_log_sub_binEntropy_le_avg_klDiv hI hdisj hmeas hQ ν hkl hp,
      Real.binEntropy_le_log_two (p := p)]
  · have hd0 : 0 ≤ d :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    have hM2 : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
    have hpow : (I.card : ℝ) < (2 : ℝ) ^ (I.card + 1) := by
      exact_mod_cast (I.card.lt_two_pow_self.trans
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self I.card)))
    have hlog_bound : Real.log I.card < (I.card + 1 : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log (by linarith) hpow
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    have hp_mul : p * Real.log I.card ≤ (1 / (I.card + 1 : ℝ)) * Real.log I.card :=
      mul_le_mul_of_nonneg_right hp.le (Real.log_nonneg (by linarith))
    have hM1 : (0 : ℝ) < I.card + 1 := by positivity
    have hdiv_lt : (1 / (I.card + 1 : ℝ)) * Real.log I.card < Real.log 2 :=
      (mul_lt_mul_of_pos_left hlog_bound (by positivity)).trans_eq (by field_simp [hM1.ne'])
    linarith

/-- Variational multi-event Kullback–Leibler inequality, average miss-probability form:
`1 - (d̄ + log 2) / log I.card ≤ 1 - p̄`. -/
theorem one_sub_avg_klDiv_add_log_two_div_log_le {I : Finset ι} (hI : 2 ≤ I.card)
    {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hkl : ∀ i ∈ I, klDiv (Q i) ν ≠ ⊤) :
    1 - (((∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card + Real.log 2) / Real.log I.card) ≤
      1 - (∑ i ∈ I, (Q i).real (A i)) / I.card := by
  have hlog_pos : 0 < Real.log I.card :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  have h := avg_measureReal_mul_log_sub_log_two_le_avg_klDiv hI hdisj hmeas hQ ν hkl
  have hp_le : (∑ i ∈ I, (Q i).real (A i)) / I.card ≤
      ((∑ i ∈ I, (klDiv (Q i) ν).toReal) / I.card + Real.log 2) / Real.log I.card := by
    rw [le_div_iff₀ hlog_pos]; linarith
  linarith

end MultiEventKL
end InformationTheory

namespace ProbabilityTheory

section RiskDefs

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- Parameter risk $R(\theta, \kappa) = \int \ell(\theta, y)\,d(\kappa \circ P)_\theta(y)$ of a
kernel estimator `κ : Kernel X Y` at `θ : Θ` under `P : Kernel Θ X` and `ℓ : Θ → Y → ℝ≥0∞`. -/
noncomputable def estimatorRisk (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y)
    (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ)

/-- Definitional unfolding of `ProbabilityTheory.estimatorRisk`. -/
lemma estimatorRisk_def (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) (θ : Θ) :
    estimatorRisk ℓ P κ θ = ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ) := by rfl

/-- Parameter risk vanishes identically for the zero loss function. -/
@[simp, grind =] lemma estimatorRisk_zero_loss (P : Kernel Θ X) (κ : Kernel X Y) (θ : Θ) :
    estimatorRisk 0 P κ θ = 0 := by simp [estimatorRisk]

/-- Parameter risk vanishes for the zero observation kernel. -/
@[simp, grind =] lemma estimatorRisk_zero_left (ℓ : Θ → Y → ℝ≥0∞) (κ : Kernel X Y)
    (θ : Θ) : estimatorRisk ℓ 0 κ θ = 0 := by simp [estimatorRisk]

/-- Parameter risk vanishes for the zero estimator kernel. -/
@[simp, grind =] lemma estimatorRisk_zero_right (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (θ : Θ) : estimatorRisk ℓ P 0 θ = 0 := by simp [estimatorRisk]

/-- Under the identity estimator kernel, parameter risk integrates `ℓ θ` directly against `P θ`. -/
@[simp, grind =] lemma estimatorRisk_id_right (ℓ : Θ → X → ℝ≥0∞) (P : Kernel Θ X) (θ : Θ) :
    estimatorRisk ℓ P Kernel.id θ = ∫⁻ x, ℓ θ x ∂(P θ) := by simp [estimatorRisk]

/-- Under the identity observation kernel, parameter risk integrates `ℓ θ` against `κ θ`. -/
@[simp, grind =] lemma estimatorRisk_id_left (ℓ : Θ → Y → ℝ≥0∞) (κ : Kernel Θ Y) (θ : Θ) :
    estimatorRisk ℓ Kernel.id κ θ = ∫⁻ y, ℓ θ y ∂(κ θ) := by simp [estimatorRisk]

/-- Parameter risk is monotone in the loss function at a fixed parameter `θ`. -/
lemma estimatorRisk_mono {ℓ₁ ℓ₂ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ : Kernel X Y} {θ : Θ}
    (hℓ : ∀ y, ℓ₁ θ y ≤ ℓ₂ θ y) : estimatorRisk ℓ₁ P κ θ ≤ estimatorRisk ℓ₂ P κ θ :=
  lintegral_mono hℓ

/-- The prior-averaged risk `ProbabilityTheory.avgRisk` equals the `π`-integral of
`ProbabilityTheory.estimatorRisk`. -/
theorem avgRisk_eq_lintegral_estimatorRisk (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (κ : Kernel X Y) (π : Measure Θ) :
    avgRisk ℓ P κ π = ∫⁻ θ, estimatorRisk ℓ P κ θ ∂π := by rfl

/-- Prior-averaged risk vanishes identically for the zero loss function. -/
@[simp, grind =] lemma avgRisk_zero_loss (P : Kernel Θ X) (κ : Kernel X Y) (π : Measure Θ) :
    avgRisk 0 P κ π = 0 := by simp [avgRisk_eq_lintegral_estimatorRisk]

/-- Under a Dirac prior at `θ`, prior-averaged risk equals the parameter risk at `θ`. -/
@[simp, grind =] lemma avgRisk_dirac [MeasurableSingletonClass Θ] (ℓ : Θ → Y → ℝ≥0∞)
    (P : Kernel Θ X) (κ : Kernel X Y) (θ : Θ) :
    avgRisk ℓ P κ (Measure.dirac θ) = estimatorRisk ℓ P κ θ := by
  simp [avgRisk_eq_lintegral_estimatorRisk]

/-- Prior-averaged risk is monotone in the loss function. -/
@[gcongr] lemma avgRisk_mono {ℓ₁ ℓ₂ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {κ : Kernel X Y}
    {π : Measure Θ} (hℓ : ℓ₁ ≤ ℓ₂) : avgRisk ℓ₁ P κ π ≤ avgRisk ℓ₂ P κ π := by
  rw [avgRisk_eq_lintegral_estimatorRisk, avgRisk_eq_lintegral_estimatorRisk]
  exact lintegral_mono fun θ ↦ estimatorRisk_mono fun y ↦ hℓ θ y

/-- Bayes risk vanishes identically for the zero loss function when the action space is nonempty. -/
@[simp, grind =] lemma bayesRisk_zero_loss [Nonempty Y] (P : Kernel Θ X) (π : Measure Θ) :
    bayesRisk (𝓨 := Y) 0 P π = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact nonpos_iff_eq_zero.1 ((bayesRisk_le_avgRisk 0 P
    (Kernel.const X (Measure.dirac y₀)) π).trans_eq (avgRisk_zero_loss P _ π))

/-- Bayes risk is monotone in the loss function. -/
@[gcongr] lemma bayesRisk_mono {ℓ₁ ℓ₂ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {π : Measure Θ}
    (hℓ : ℓ₁ ≤ ℓ₂) : bayesRisk ℓ₁ P π ≤ bayesRisk ℓ₂ P π :=
  iInf₂_mono fun _ _ ↦ avgRisk_mono hℓ

/-- The minimax risk `ProbabilityTheory.minimaxRisk` equals the infimum over Markov kernels
`κ : Kernel X Y` of `⨆ θ, estimatorRisk ℓ P κ θ`. -/
theorem minimaxRisk_eq_iInf_iSup_estimatorRisk (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) :
    minimaxRisk ℓ P =
      ⨅ (κ : Kernel X Y) (_ : IsMarkovKernel κ), ⨆ θ : Θ, estimatorRisk ℓ P κ θ := by rfl

/-- Minimax risk is bounded above by the worst-case risk of any Markov kernel estimator `κ`. -/
lemma minimaxRisk_le_iSup_estimatorRisk (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X)
    (κ : Kernel X Y) [hκ : IsMarkovKernel κ] :
    minimaxRisk ℓ P ≤ ⨆ θ : Θ, estimatorRisk ℓ P κ θ := iInf₂_le κ hκ

/-- Characterization of lower bounds on `ProbabilityTheory.minimaxRisk` via all Markov kernel
estimators. -/
lemma le_minimaxRisk_iff {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} {B : ℝ≥0∞} :
    B ≤ minimaxRisk ℓ P ↔
      ∀ (κ : Kernel X Y), IsMarkovKernel κ → B ≤ ⨆ θ : Θ, estimatorRisk ℓ P κ θ :=
  le_iInf₂_iff

/-- Minimax risk vanishes identically for the zero loss function when the action space is
nonempty. -/
@[simp, grind =] lemma minimaxRisk_zero_loss [Nonempty Y] (P : Kernel Θ X) :
    minimaxRisk (𝓨 := Y) 0 P = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact nonpos_iff_eq_zero.1 ((minimaxRisk_le_iSup_estimatorRisk 0 P
    (Kernel.const X (Measure.dirac y₀))).trans (by simp))

/-- Minimax risk is monotone in the loss function. -/
@[gcongr] lemma minimaxRisk_mono {ℓ₁ ℓ₂ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} (hℓ : ℓ₁ ≤ ℓ₂) :
    minimaxRisk ℓ₁ P ≤ minimaxRisk ℓ₂ P := by
  rw [minimaxRisk_eq_iInf_iSup_estimatorRisk, minimaxRisk_eq_iInf_iSup_estimatorRisk]
  exact iInf₂_mono fun _ _ ↦ iSup_mono fun θ ↦ estimatorRisk_mono fun y ↦ hℓ θ y

end RiskDefs

section LossSeparation

variable {Θ Y : Type*}

/-- Two parameters `θ₀, θ₁ : Θ` are `L`-loss-separated under `ℓ : Θ → Y → ℝ≥0∞` if every action
`y : Y` incurs loss at least `L` under at least one of `θ₀` or `θ₁`. -/
def IsLossSeparated (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) (θ₀ θ₁ : Θ) : Prop :=
  ∀ y : Y, L ≤ max (ℓ θ₀ y) (ℓ θ₁ y)

/-- A subset `S : Set Θ` is `L`-loss-separated under `ℓ` if every pair of distinct elements in
`S` is `L`-loss-separated. -/
def IsPairwiseLossSeparated (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) (S : Set Θ) : Prop :=
  S.Pairwise (IsLossSeparated ℓ L)

section SeparationAPI

variable {ℓ ℓ₁ ℓ₂ : Θ → Y → ℝ≥0∞} {L L₁ L₂ : ℝ≥0∞} {θ₀ θ₁ : Θ} {S S₁ S₂ : Set Θ}

/-- Definitional unfolding of `ProbabilityTheory.IsLossSeparated`. -/
lemma isLossSeparated_def (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) (θ₀ θ₁ : Θ) :
    IsLossSeparated ℓ L θ₀ θ₁ = ∀ y : Y, L ≤ max (ℓ θ₀ y) (ℓ θ₁ y) := by rfl

/-- Characterization of `ProbabilityTheory.IsLossSeparated` as a pointwise maximum lower bound. -/
@[simp, grind =] lemma isLossSeparated_iff :
    IsLossSeparated ℓ L θ₀ θ₁ ↔ ∀ y : Y, L ≤ max (ℓ θ₀ y) (ℓ θ₁ y) := by rfl

/-- Every pair of parameters is trivially `0`-loss-separated. -/
lemma isLossSeparated_zero (ℓ : Θ → Y → ℝ≥0∞) (θ₀ θ₁ : Θ) :
    IsLossSeparated ℓ 0 θ₀ θ₁ := by simp

/-- Symmetry of two-point loss separation in the parameter pair `(θ₀, θ₁)`. -/
lemma IsLossSeparated.symm (h : IsLossSeparated ℓ L θ₀ θ₁) : IsLossSeparated ℓ L θ₁ θ₀ :=
  fun y ↦ by simpa only [max_comm] using h y

/-- Commutativity equivalence for `ProbabilityTheory.IsLossSeparated`. -/
lemma isLossSeparated_comm : IsLossSeparated ℓ L θ₀ θ₁ ↔ IsLossSeparated ℓ L θ₁ θ₀ :=
  ⟨IsLossSeparated.symm, IsLossSeparated.symm⟩

/-- Antitonicity of `ProbabilityTheory.IsLossSeparated` in the separation level `L`. -/
lemma IsLossSeparated.mono_left (hL : L₁ ≤ L₂) (h : IsLossSeparated ℓ L₂ θ₀ θ₁) :
    IsLossSeparated ℓ L₁ θ₀ θ₁ := fun y ↦ hL.trans (h y)

/-- Monotonicity of `ProbabilityTheory.IsLossSeparated` with respect to pointwise larger losses. -/
lemma IsLossSeparated.mono_loss (h₀ : ∀ y, ℓ₁ θ₀ y ≤ ℓ₂ θ₀ y) (h₁ : ∀ y, ℓ₁ θ₁ y ≤ ℓ₂ θ₁ y)
    (h : IsLossSeparated ℓ₁ L θ₀ θ₁) : IsLossSeparated ℓ₂ L θ₀ θ₁ :=
  fun y ↦ (h y).trans (max_le_max (h₀ y) (h₁ y))

/-- Under `L`-loss separation, any action with `ℓ θ₀ y < L` must satisfy `L ≤ ℓ θ₁ y`. -/
lemma IsLossSeparated.le_of_lt_left {y : Y} (h : IsLossSeparated ℓ L θ₀ θ₁) (hy : ℓ θ₀ y < L) :
    L ≤ ℓ θ₁ y := (le_max_iff.1 (h y)).resolve_left hy.not_ge

/-- Under `L`-loss separation, any action with `ℓ θ₁ y < L` must satisfy `L ≤ ℓ θ₀ y`. -/
lemma IsLossSeparated.le_of_lt_right {y : Y} (h : IsLossSeparated ℓ L θ₀ θ₁) (hy : ℓ θ₁ y < L) :
    L ≤ ℓ θ₀ y := h.symm.le_of_lt_left hy

/-- Definitional unfolding of `ProbabilityTheory.IsPairwiseLossSeparated`. -/
lemma isPairwiseLossSeparated_def (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) (S : Set Θ) :
    IsPairwiseLossSeparated ℓ L S = S.Pairwise (IsLossSeparated ℓ L) := by rfl

/-- Characterization of `ProbabilityTheory.IsPairwiseLossSeparated` on distinct pairs in `S`. -/
@[simp, grind =] lemma isPairwiseLossSeparated_iff :
    IsPairwiseLossSeparated ℓ L S ↔
      ∀ ⦃θ₀⦄, θ₀ ∈ S → ∀ ⦃θ₁⦄, θ₁ ∈ S → θ₀ ≠ θ₁ → ∀ y : Y, L ≤ max (ℓ θ₀ y) (ℓ θ₁ y) := by rfl

/-- The empty parameter set is vacuously pairwise `L`-loss-separated. -/
lemma isPairwiseLossSeparated_empty (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) :
    IsPairwiseLossSeparated ℓ L ∅ := pairwise_empty _

/-- Every singleton parameter set is vacuously pairwise `L`-loss-separated. -/
lemma isPairwiseLossSeparated_singleton (ℓ : Θ → Y → ℝ≥0∞) (L : ℝ≥0∞) (θ : Θ) :
    IsPairwiseLossSeparated ℓ L {θ} := pairwise_singleton _ _

/-- Pairwise loss separation is inherited by subsets of the parameter set. -/
lemma IsPairwiseLossSeparated.mono (hS : S₁ ⊆ S₂) (h : IsPairwiseLossSeparated ℓ L S₂) :
    IsPairwiseLossSeparated ℓ L S₁ := Set.Pairwise.mono hS h

/-- Antitonicity of `ProbabilityTheory.IsPairwiseLossSeparated` in the separation level `L`. -/
lemma IsPairwiseLossSeparated.mono_left (hL : L₁ ≤ L₂) (h : IsPairwiseLossSeparated ℓ L₂ S) :
    IsPairwiseLossSeparated ℓ L₁ S := fun _ h0 _ h1 hne ↦ (h h0 h1 hne).mono_left hL

/-- Monotonicity of `ProbabilityTheory.IsPairwiseLossSeparated` in the loss function. -/
lemma IsPairwiseLossSeparated.mono_loss (hℓ : ℓ₁ ≤ ℓ₂) (h : IsPairwiseLossSeparated ℓ₁ L S) :
    IsPairwiseLossSeparated ℓ₂ L S :=
  fun θ₀ h0 θ₁ h1 hne ↦ (h h0 h1 hne).mono_loss (fun y ↦ hℓ θ₀ y) (fun y ↦ hℓ θ₁ y)

/-- Strict sublevel sets `{y | ℓ θ y < L}` for a pairwise `L`-loss-separated set `S` are pairwise
disjoint. -/
lemma IsPairwiseLossSeparated.pairwiseDisjoint_sublevel (h : IsPairwiseLossSeparated ℓ L S) :
    S.PairwiseDisjoint fun θ ↦ {y : Y | ℓ θ y < L} := by
  intro θ₀ h0 θ₁ h1 hne; rw [Function.onFun, Set.disjoint_left]
  exact fun _ hy0 hy1 ↦ not_le_of_gt hy1 ((h h0 h1 hne).le_of_lt_left hy0)

end SeparationAPI

/-- Pseudometric packing reduction: if `ℓ θ y ≥ Φ (nndist (ψ θ) y)` for a nondecreasing profile
`Φ : ℝ≥0 → ℝ≥0∞` on a pseudometric space `Y`, then `2 * δ ≤ dist (ψ θ₀) (ψ θ₁)` implies
`IsLossSeparated ℓ (Φ δ) θ₀ θ₁`. -/
theorem isLossSeparated_of_two_mul_le_dist [PseudoMetricSpace Y] {ℓ : Θ → Y → ℝ≥0∞}
    {ψ : Θ → Y} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ)
    (hℓ : ∀ θ y, Φ (nnDist (ψ θ) y) ≤ ℓ θ y) {δ : ℝ≥0} {θ₀ θ₁ : Θ}
    (hδ : 2 * (δ : ℝ) ≤ dist (ψ θ₀) (ψ θ₁)) : IsLossSeparated ℓ (Φ δ) θ₀ θ₁ := fun y ↦ by
  have htri := hδ.trans (dist_triangle_right (ψ θ₀) (ψ θ₁) y)
  have hor : (δ : ℝ) ≤ dist (ψ θ₀) y ∨ (δ : ℝ) ≤ dist (ψ θ₁) y := by by_contra! h; linarith
  rcases hor with h0 | h1
  · exact (hΦ (by exact_mod_cast h0)).trans ((hℓ θ₀ y).trans (le_max_left _ _))
  · exact (hΦ (by exact_mod_cast h1)).trans ((hℓ θ₁ y).trans (le_max_right _ _))

/-- Setwise pseudometric packing reduction: if distinct elements of `S` have `ψ`-images at
distance at least `2 * δ`, then `S` is `(Φ δ)`-loss-separated under `ℓ`. -/
theorem isPairwiseLossSeparated_of_two_mul_le_dist [PseudoMetricSpace Y] {ℓ : Θ → Y → ℝ≥0∞}
    {ψ : Θ → Y} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ)
    (hℓ : ∀ θ y, Φ (nnDist (ψ θ) y) ≤ ℓ θ y) {δ : ℝ≥0} {S : Set Θ}
    (hS : S.Pairwise fun θ₀ θ₁ ↦ 2 * (δ : ℝ) ≤ dist (ψ θ₀) (ψ θ₁)) :
    IsPairwiseLossSeparated ℓ (Φ δ) S :=
  fun _ h0 _ h1 hne ↦ isLossSeparated_of_two_mul_le_dist hΦ hℓ (hS h0 h1 hne)

end LossSeparation

section LeCam

/-- At infinite divergence `d = ⊤`, `(1 : ℝ≥0∞) - (d / 2) ^ (1 / 2 : ℝ)` evaluates to `0`. -/
theorem one_sub_div_two_rpow_half_top :
    (1 : ℝ≥0∞) - ((⊤ : ℝ≥0∞) / 2) ^ (1 / 2 : ℝ) = 0 := by
  rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, ENNReal.top_rpow_of_pos (by positivity)]
  simp

/-- At any finite divergence `d ≠ ⊤`, `(1 : ℝ≥0∞) - (d / 2) ^ (1 / 2 : ℝ)` equals
`ENNReal.ofReal (max (1 - √(d.toReal / 2)) 0)`. -/
theorem one_sub_div_two_rpow_half_eq_ofReal {d : ℝ≥0∞} (hd : d ≠ ⊤) :
    (1 : ℝ≥0∞) - (d / 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (max (1 - √(d.toReal / 2)) 0) := by
  set x := d.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hdiv : ENNReal.ofReal x / 2 = ENNReal.ofReal (x / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_div_of_pos zero_lt_two]
  rw [(ENNReal.ofReal_toReal hd).symm, hdiv,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.sqrt_nonneg _), ENNReal.ofReal_max,
    ENNReal.ofReal_zero]
  simp

private lemma mul_measure_le_lintegral_of_forall_mem {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {s : Set Y} (hs : MeasurableSet s) {c : ℝ≥0∞} {f : Y → ℝ≥0∞}
    (hf : ∀ y ∈ s, c ≤ f y) : c * μ s ≤ ∫⁻ y, f y ∂μ := by
  rw [← lintegral_indicator_const hs]
  exact lintegral_mono fun y ↦ by
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy]; exact hf y hy
    · simp [hy]

private lemma measure_sublevel_add_compl_ge {Y : Type*} [MeasurableSpace Y]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {A : Set Y} (hA : MeasurableSet A) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal (L * (1 - |Q₀.real A - Q₁.real A|)) ≤
      ENNReal.ofReal L * Q₀ Aᶜ + ENNReal.ofReal L * Q₁ A := by
  rw [← ofReal_measureReal (measure_ne_top Q₀ Aᶜ), ← ofReal_measureReal (measure_ne_top Q₁ A),
    ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul hL,
    ← ENNReal.ofReal_add (mul_nonneg hL measureReal_nonneg) (mul_nonneg hL measureReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [measureReal_compl hA, probReal_univ]; nlinarith [le_abs_self (Q₀.real A - Q₁.real A)]

private lemma pinsker_attenuation_le_tv {Y : Type*} [MeasurableSpace Y]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {A : Set Y} (hA : MeasurableSet A) {L : ℝ} (hL : 0 ≤ L) :
    ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv Q₀ Q₁ / 2) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (L * (1 - |Q₀.real A - Q₁.real A|)) := by
  rcases eq_or_ne (klDiv Q₀ Q₁) ⊤ with htop | hfin
  · rw [htop, one_sub_div_two_rpow_half_top, mul_zero]; exact zero_le
  · rw [one_sub_div_two_rpow_half_eq_ofReal hfin, ← ENNReal.ofReal_mul hL]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL)
    have hpin := (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := Q₀) (ν := Q₁) hA)
    have habs_le_sqrt : |Q₀.real A - Q₁.real A| ≤ √((klDiv Q₀ Q₁).toReal / 2) := by
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
    have habs_le_one : |Q₀.real A - Q₁.real A| ≤ 1 := abs_le.2
      ⟨by linarith [measureReal_nonneg (μ := Q₀) (s := A),
          (measureReal_mono (subset_univ A)).trans_eq (probReal_univ (μ := Q₁))],
       by linarith [measureReal_nonneg (μ := Q₁) (s := A),
          (measureReal_mono (subset_univ A)).trans_eq (probReal_univ (μ := Q₀))]⟩
    exact max_le (by linarith) (by linarith)

section TwoPoint

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Kernel Θ X} [IsMarkovKernel P] {ℓ : Θ → Y → ℝ≥0∞} {L : ℝ} {θ₀ θ₁ : Θ}

/-- Le Cam's two-point testing inequality, event-difference lower bound: for `L`-loss-separated
`θ₀, θ₁` with measurable `ℓ θ₀`, the sum of risks of any Markov estimator `κ` at `θ₀` and `θ₁`
is at least `L * (1 - |Q₀(A) - Q₁(A)|)` where `A = {y | ℓ θ₀ y < L}`. -/
theorem le_cam_estimatorRisk_add_ge_tv {κ : Kernel X Y} [IsMarkovKernel κ] (hL : 0 ≤ L)
    (hsep : IsLossSeparated ℓ (ENNReal.ofReal L) θ₀ θ₁) (hmeas : Measurable (ℓ θ₀)) :
    ENNReal.ofReal
        (L * (1 - |((κ ∘ₖ P) θ₀).real {y | ℓ θ₀ y < ENNReal.ofReal L} -
          ((κ ∘ₖ P) θ₁).real {y | ℓ θ₀ y < ENNReal.ofReal L}|)) ≤
      estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := by
  have hA : MeasurableSet {y | ℓ θ₀ y < ENNReal.ofReal L} :=
    measurableSet_lt hmeas measurable_const
  exact (measure_sublevel_add_compl_ge ((κ ∘ₖ P) θ₀) ((κ ∘ₖ P) θ₁) hA hL).trans
    (add_le_add (mul_measure_le_lintegral_of_forall_mem hA.compl fun _ hy ↦ not_lt.1 hy)
      (mul_measure_le_lintegral_of_forall_mem hA fun _ hy ↦ hsep.le_of_lt_left hy))

/-- Le Cam's two-point testing inequality, Pinsker and Markov-kernel data-processing step: the
observation-level KL attenuation bounds `L * (1 - |Q₀(A) - Q₁(A)|)` from below. -/
theorem le_cam_klDiv_le_tv {κ : Kernel X Y} [IsMarkovKernel κ] (hL : 0 ≤ L) (θ₀ θ₁ : Θ)
    (hmeas : Measurable (ℓ θ₀)) :
    ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal
        (L * (1 - |((κ ∘ₖ P) θ₀).real {y | ℓ θ₀ y < ENNReal.ofReal L} -
          ((κ ∘ₖ P) θ₁).real {y | ℓ θ₀ y < ENNReal.ofReal L}|)) := by
  have hA : MeasurableSet {y | ℓ θ₀ y < ENNReal.ofReal L} :=
    measurableSet_lt hmeas measurable_const
  have hdpi : klDiv ((κ ∘ₖ P) θ₀) ((κ ∘ₖ P) θ₁) ≤ klDiv (P θ₀) (P θ₁) :=
    klDiv_comp_right_le (P θ₀) (P θ₁) κ
  calc ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ))
      ≤ ENNReal.ofReal L *
          ((1 : ℝ≥0∞) - (klDiv ((κ ∘ₖ P) θ₀) ((κ ∘ₖ P) θ₁) / 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ _ := pinsker_attenuation_le_tv ((κ ∘ₖ P) θ₀) ((κ ∘ₖ P) θ₁) hA hL

/-- Le Cam's two-point risk sum lower bound in extended reals (including `klDiv = ⊤`). -/
theorem le_cam_estimatorRisk_add_ge {κ : Kernel X Y} [IsMarkovKernel κ] (hL : 0 ≤ L)
    (hsep : IsLossSeparated ℓ (ENNReal.ofReal L) θ₀ θ₁) (hmeas : Measurable (ℓ θ₀)) :
    ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) ≤
      estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ :=
  (le_cam_klDiv_le_tv hL θ₀ θ₁ hmeas).trans (le_cam_estimatorRisk_add_ge_tv hL hsep hmeas)

/-- Real-bound specialization of Le Cam's two-point risk sum inequality when
`klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal β` with `0 ≤ β`. -/
theorem le_cam_estimatorRisk_add_ge_of_klDiv_le {κ : Kernel X Y} [IsMarkovKernel κ]
    (hL : 0 ≤ L) (hsep : IsLossSeparated ℓ (ENNReal.ofReal L) θ₀ θ₁)
    (hmeas : Measurable (ℓ θ₀)) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (L * max (1 - √(β / 2)) 0) ≤
      estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := by
  calc ENNReal.ofReal (L * max (1 - √(β / 2)) 0)
      = ENNReal.ofReal L * ((1 : ℝ≥0∞) - (ENNReal.ofReal β / 2) ^ (1 / 2 : ℝ)) := by
        rw [one_sub_div_two_rpow_half_eq_ofReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
          ENNReal.ofReal_mul hL]
    _ ≤ ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ :=
        le_cam_estimatorRisk_add_ge hL hsep hmeas

/-- Le Cam's two-point minimax risk lower bound: if `θ₀, θ₁ : Θ` are `L`-loss-separated (`0 ≤ L`)
and `ℓ θ₀` is measurable, then `(L / 2) * (1 - √(KL(P θ₀ ‖ P θ₁) / 2))_+ ≤ minimaxRisk ℓ P`. -/
theorem le_cam_minimaxRisk_lower_bound (hL : 0 ≤ L)
    (hsep : IsLossSeparated ℓ (ENNReal.ofReal L) θ₀ θ₁) (hmeas : Measurable (ℓ θ₀)) :
    ENNReal.ofReal (L / 2) *
        ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ hκ ↦ ?_
  set M := ⨆ θ : Θ, estimatorRisk ℓ P κ θ
  have h2L : 2 * ENNReal.ofReal (L / 2) = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  calc 2 * (ENNReal.ofReal (L / 2) * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)))
      = ENNReal.ofReal L * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) := by
        rw [← mul_assoc, h2L]
    _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ :=
        le_cam_estimatorRisk_add_ge hL hsep hmeas
    _ ≤ M + M := add_le_add (le_iSup _ θ₀) (le_iSup _ θ₁)
    _ = 2 * M := (two_mul M).symm

/-- Real-bound specialization of Le Cam's two-point minimax risk lower bound when
`klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal β` with `0 ≤ β`. -/
theorem le_cam_minimaxRisk_lower_bound_of_klDiv_le (hL : 0 ≤ L)
    (hsep : IsLossSeparated ℓ (ENNReal.ofReal L) θ₀ θ₁) (hmeas : Measurable (ℓ θ₀))
    {β : ℝ} (hβ : 0 ≤ β) (hkl : klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (L / 2 * max (1 - √(β / 2)) 0) ≤ minimaxRisk ℓ P := by
  calc ENNReal.ofReal (L / 2 * max (1 - √(β / 2)) 0)
      = ENNReal.ofReal (L / 2) * ((1 : ℝ≥0∞) - (ENNReal.ofReal β / 2) ^ (1 / 2 : ℝ)) := by
        rw [one_sub_div_two_rpow_half_eq_ofReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ,
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (L / 2) *
          ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ minimaxRisk ℓ P := le_cam_minimaxRisk_lower_bound hL hsep hmeas

end TwoPoint
end LeCam

section Fano

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Kernel Θ X} [IsMarkovKernel P] {ℓ : Θ → Y → ℝ≥0∞} {S : Finset Θ} {L : ℝ}

/-- Generalized Fano minimax risk lower bound against a reference probability measure `Q` on `X`:
for any finite `L`-loss-separated `S : Finset Θ` with `2 ≤ S.card`, `0 ≤ L`, measurable `ℓ θ`
(`θ ∈ S`), and `klDiv (P θ) Q ≠ ⊤` (`θ ∈ S`), the minimax risk is at least
`L * max (1 - (d̄ + log 2) / log S.card) 0`. -/
theorem fano_minimaxRisk_lower_bound (hS : 2 ≤ S.card) (hL : 0 ≤ L)
    (hsep : IsPairwiseLossSeparated ℓ (ENNReal.ofReal L) (S : Set Θ))
    (hmeas : ∀ θ ∈ S, Measurable (ℓ θ)) (Q : Measure X) [IsProbabilityMeasure Q]
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤) :
    ENNReal.ofReal
        (L * max (1 - (((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) /
          Real.log S.card)) 0) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ hκ ↦ ?_
  let Q' : Θ → Measure Y := fun θ ↦ (κ ∘ₖ P) θ
  let ν : Measure Y := κ ∘ₘ Q
  let A : Θ → Set Y := fun θ ↦ {y : Y | ℓ θ y < ENNReal.ofReal L}
  have hA_meas : ∀ θ ∈ S, MeasurableSet (A θ) :=
    fun θ hθ ↦ measurableSet_lt (hmeas θ hθ) measurable_const
  have hkl_le : ∀ θ ∈ S, klDiv (Q' θ) ν ≤ klDiv (P θ) Q := fun θ _ ↦ klDiv_comp_right_le (P θ) Q κ
  have hkl'_fin : ∀ θ ∈ S, klDiv (Q' θ) ν ≠ ⊤ :=
    fun θ hθ ↦ ne_top_of_le_ne_top (hkl θ hθ) (hkl_le θ hθ)
  have hd_le : (∑ θ ∈ S, (klDiv (Q' θ) ν).toReal) / S.card ≤
      (∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun θ hθ ↦ ENNReal.toReal_mono (hkl θ hθ) (hkl_le θ hθ))
      (Nat.cast_nonneg _)
  have hS1 : (1 : ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have hSpos : (0 : ℝ) < S.card := by linarith
  have hlog_pos : 0 < Real.log S.card := Real.log_pos hS1
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le
    hS hsep.pairwiseDisjoint_sublevel hA_meas (fun _ _ ↦ inferInstance) ν hkl'_fin
  set pBar : ℝ := (∑ θ ∈ S, (Q' θ).real (A θ)) / S.card
  have hpBar_le_one : pBar ≤ 1 := by
    rw [div_le_one hSpos]
    exact (Finset.sum_le_sum fun θ _ ↦
      (measureReal_mono (subset_univ (A θ))).trans_eq probReal_univ).trans_eq (by simp)
  have hmax_le : max (1 - (((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) /
      Real.log S.card)) 0 ≤ 1 - pBar := by
    refine max_le ?_ (sub_nonneg.2 hpBar_le_one)
    have : ((∑ θ ∈ S, (klDiv (Q' θ) ν).toReal) / S.card + Real.log 2) / Real.log S.card ≤
        ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) / Real.log S.card := by gcongr
    linarith
  set M := ⨆ θ : Θ, estimatorRisk ℓ P κ θ
  have hterm : ∀ θ ∈ S, ENNReal.ofReal (L * (1 - (Q' θ).real (A θ))) ≤ M := fun θ hθ ↦ by
    have heq : ENNReal.ofReal (L * (1 - (Q' θ).real (A θ))) =
        ENNReal.ofReal L * (Q' θ) (A θ)ᶜ := by
      rw [← ofReal_measureReal (measure_ne_top (Q' θ) (A θ)ᶜ), ← ENNReal.ofReal_mul hL,
        measureReal_compl (hA_meas θ hθ), probReal_univ]
    have hmk : ENNReal.ofReal L * (Q' θ) (A θ)ᶜ ≤ estimatorRisk ℓ P κ θ :=
      mul_measure_le_lintegral_of_forall_mem (hA_meas θ hθ).compl fun _ hy ↦ not_lt.1 hy
    exact (heq.trans_le hmk).trans (le_iSup (estimatorRisk ℓ P κ) θ)
  have hnonneg : ∀ θ ∈ S, 0 ≤ L * (1 - (Q' θ).real (A θ)) := fun θ _ ↦
    mul_nonneg hL (sub_nonneg.2 ((measureReal_mono (subset_univ (A θ))).trans_eq probReal_univ))
  have hsum_eq : (S.card : ℝ) * (L * (1 - pBar)) = ∑ θ ∈ S, L * (1 - (Q' θ).real (A θ)) := by
    dsimp [pBar]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hSpos.ne']
  have hScard_ne_zero : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : S.card ≠ 0)
  have havg_le : ENNReal.ofReal (L * (1 - pBar)) ≤ M := by
    refine (ENNReal.mul_le_mul_iff_right hScard_ne_zero (ENNReal.natCast_ne_top S.card)).1 ?_
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (L * (1 - pBar))
        = ENNReal.ofReal ((S.card : ℝ) * (L * (1 - pBar))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ θ ∈ S, ENNReal.ofReal (L * (1 - (Q' θ).real (A θ))) := by
          rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg hnonneg]
      _ ≤ ∑ _θ ∈ S, M := Finset.sum_le_sum hterm
      _ = (S.card : ℝ≥0∞) * M := by simp
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmax_le hL)).trans havg_le

/-- Anchor-measure specialization of Fano's minimax risk lower bound: if `θ₀ : Θ` and `0 ≤ β`
satisfy `klDiv (P θ) (P θ₀) ≤ ENNReal.ofReal β` for all `θ ∈ S`, then
`L * max (1 - (β + log 2) / log S.card) 0 ≤ minimaxRisk ℓ P`. -/
theorem fano_minimaxRisk_lower_bound_of_klDiv_le (hS : 2 ≤ S.card) (hL : 0 ≤ L)
    (hsep : IsPairwiseLossSeparated ℓ (ENNReal.ofReal L) (S : Set Θ))
    (hmeas : ∀ θ ∈ S, Measurable (ℓ θ)) (θ₀ : Θ) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ θ ∈ S, klDiv (P θ) (P θ₀) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (L * max (1 - (β + Real.log 2) / Real.log S.card) 0) ≤ minimaxRisk ℓ P := by
  have hkl_fin : ∀ θ ∈ S, klDiv (P θ) (P θ₀) ≠ ⊤ :=
    fun θ hθ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl θ hθ)
  have hS1 : (1 : ℝ) < S.card := by exact_mod_cast (by omega : 1 < S.card)
  have hSpos : (0 : ℝ) < S.card := by linarith
  have hlog_pos : 0 < Real.log S.card := Real.log_pos hS1
  have hd_le : (∑ θ ∈ S, (klDiv (P θ) (P θ₀)).toReal) / S.card ≤ β := by
    rw [div_le_iff₀ hSpos]
    calc ∑ θ ∈ S, (klDiv (P θ) (P θ₀)).toReal
        ≤ ∑ _θ ∈ S, β := Finset.sum_le_sum fun θ hθ ↦ by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl θ hθ)
          rwa [ENNReal.toReal_ofReal hβ] at this
      _ = β * S.card := by simp [mul_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL)).trans
    (fano_minimaxRisk_lower_bound hS hL hsep hmeas (P θ₀) hkl_fin)
  gcongr

end Fano

section Assouad

/-- Coordinate-flip involution on `Fin d → Bool`, flipping coordinate `j`. -/
def hypercubeFlip {d : ℕ} (u : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update u j (!u j)

/-- Definitional unfolding of `ProbabilityTheory.hypercubeFlip`. -/
lemma hypercubeFlip_def {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    hypercubeFlip u j = Function.update u j (!u j) := by rfl

/-- Evaluating `hypercubeFlip u j` at the flipped coordinate `j` negates `u j`. -/
@[simp, grind =] lemma hypercubeFlip_self {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    hypercubeFlip u j j = !u j := by simp [hypercubeFlip]

/-- Evaluating `hypercubeFlip u j` at any coordinate `k ≠ j` leaves `u k` unchanged. -/
@[grind =] lemma hypercubeFlip_of_ne {d : ℕ} (u : Fin d → Bool) {j k : Fin d} (h : k ≠ j) :
    hypercubeFlip u j k = u k := by simp [hypercubeFlip, h]

/-- Flipping the same coordinate `j` twice restores the original Boolean vector `u`. -/
@[simp, grind =] lemma hypercubeFlip_hypercubeFlip {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    hypercubeFlip (hypercubeFlip u j) j = u := by
  ext k; by_cases hk : k = j
  · subst hk; simp
  · simp [hypercubeFlip_of_ne, hk]

/-- Flipping coordinate `j` on `Fin d → Bool` is an involution. -/
theorem hypercubeFlip_involutive {d : ℕ} (j : Fin d) :
    Function.Involutive (fun u : Fin d → Bool ↦ hypercubeFlip u j) :=
  fun u ↦ hypercubeFlip_hypercubeFlip u j

/-- Flipping coordinate `j` on `Fin d → Bool` is a bijection. -/
theorem hypercubeFlip_bijective {d : ℕ} (j : Fin d) :
    Function.Bijective (fun u : Fin d → Bool ↦ hypercubeFlip u j) :=
  (hypercubeFlip_involutive j).bijective

private lemma sum_hypercube_eq_sum_filter_false {d : ℕ} (j : Fin d)
    (f : (Fin d → Bool) → ℝ≥0∞) :
    (∑ u : Fin d → Bool, f u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
        (f u + f (hypercubeFlip u j)) := by
  set H₀ := Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)
  set H₁ := Finset.univ.filter (fun u : Fin d → Bool ↦ ¬ u j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin d → Bool ↦ u j = false) f).symm
  have hbij : ∑ v ∈ H₁, f v = ∑ u ∈ H₀, f (hypercubeFlip u j) := by
    refine (Finset.sum_nbij' (fun u ↦ hypercubeFlip u j) (fun v ↦ hypercubeFlip v j)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro u hu
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simp [hu]
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Bool.not_eq_false] at hv; simp [hv]
    · exact fun u _ ↦ hypercubeFlip_hypercubeFlip u j
    · exact fun v _ ↦ hypercubeFlip_hypercubeFlip v j
    · exact fun _ _ ↦ rfl
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma two_mul_card_filter_false_eq {d : ℕ} (j : Fin d) :
    2 * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card = 2 ^ d := by
  have h := sum_hypercube_eq_sum_filter_false j (fun _ ↦ (1 : ℝ≥0∞))
  have hrhs : (∑ _u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
      ((1 : ℝ≥0∞) + 1)) =
      ((2 * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card : ℕ) : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_add_one_eq_two, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ _u : Fin d → Bool, (1 : ℝ≥0∞)) = ((2 ^ d : ℕ) : ℝ≥0∞) by simp, hrhs] at h
  exact_mod_cast h.symm

section HypercubeBound

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {d : ℕ} {P : Kernel Θ X} [IsMarkovKernel P] {θ : (Fin d → Bool) → Θ} {ℓ : Θ → Y → ℝ≥0∞}
  {ℓCoord : Fin d → Bool → Y → ℝ≥0∞} {L : ℝ}

/-- Assouad's hypercube minimax risk lower bound: if `θ : (Fin d → Bool) → Θ` decomposes `ℓ`
across `d` coordinate losses `ℓCoord j` that are `L`-separated (`0 ≤ L`) with `ℓCoord j false`
measurable and coordinate-flip observation divergences bounded by `β : ℝ≥0∞`, then
`(d * L / 2) * (1 - √(β / 2))_+ ≤ minimaxRisk ℓ P`. -/
theorem assouad_minimaxRisk_lower_bound (hL : 0 ≤ L) {β : ℝ≥0∞}
    (hdecomp : ∀ u y, ∑ j : Fin d, ℓCoord j (u j) y ≤ ℓ (θ u) y)
    (hmeas : ∀ j, Measurable (ℓCoord j false))
    (hsep : ∀ j y, ENNReal.ofReal L ≤ max (ℓCoord j false y) (ℓCoord j true y))
    (hkl : ∀ j u, u j = false → klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ β) :
    ENNReal.ofReal (d * L / 2) * ((1 : ℝ≥0∞) - (β / 2) ^ (1 / 2 : ℝ)) ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ hκ ↦ ?_
  let Q : (Fin d → Bool) → Measure Y := fun u ↦ (κ ∘ₖ P) (θ u)
  let B : Fin d → Set Y := fun j ↦ {y : Y | ℓCoord j false y < ENNReal.ofReal L}
  have hB : ∀ j, MeasurableSet (B j) := fun j ↦ measurableSet_lt (hmeas j) measurable_const
  let mCoord : Fin d → Bool → Y → ℝ≥0∞ := fun j b ↦
    if b then (B j).indicator fun _ ↦ ENNReal.ofReal L
    else (B j)ᶜ.indicator fun _ ↦ ENNReal.ofReal L
  have hm_meas : ∀ j b, Measurable (mCoord j b) := fun j b ↦ by
    cases b <;> exact measurable_const.indicator (by simp [hB j])
  have hm_le : ∀ j b y, mCoord j b y ≤ ℓCoord j b y := fun j b y ↦ by
    cases b
    · by_cases hy : y ∈ (B j)ᶜ
      · simp only [mCoord, Bool.false_eq_true, ↓reduceIte, Set.indicator_of_mem hy]
        exact not_lt.1 hy
      · simp [mCoord, hy]
    · by_cases hy : y ∈ B j
      · simp only [mCoord, ↓reduceIte, Set.indicator_of_mem hy]
        exact IsLossSeparated.le_of_lt_left (hsep j) hy
      · simp [mCoord, hy]
  set γ : ℝ≥0∞ := (1 : ℝ≥0∞) - (β / 2) ^ (1 / 2 : ℝ)
  have hpair : ∀ j (u : Fin d → Bool), u j = false →
      ENNReal.ofReal L * γ ≤
        (∫⁻ y, mCoord j (u j) y ∂(Q u)) +
          ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j)) := by
    intro j u huj
    rw [huj, hypercubeFlip_self, huj, Bool.not_false]; simp only [mCoord, Bool.false_eq_true,
      ↓reduceIte, lintegral_indicator_const (hB j).compl, lintegral_indicator_const (hB j)]
    have hdpi : klDiv (Q u) (Q (hypercubeFlip u j)) ≤ β :=
      (klDiv_comp_right_le (P (θ u)) (P (θ (hypercubeFlip u j))) κ).trans (hkl j u huj)
    calc ENNReal.ofReal L * γ
        ≤ ENNReal.ofReal L *
            ((1 : ℝ≥0∞) - (klDiv (Q u) (Q (hypercubeFlip u j)) / 2) ^ (1 / 2 : ℝ)) := by
          dsimp only [γ]; gcongr
      _ ≤ ENNReal.ofReal (L * (1 - |(Q u).real (B j) - (Q (hypercubeFlip u j)).real (B j)|)) :=
          pinsker_attenuation_le_tv (Q u) (Q (hypercubeFlip u j)) (hB j) hL
      _ ≤ ENNReal.ofReal L * (Q u) (B j)ᶜ + ENNReal.ofReal L * (Q (hypercubeFlip u j)) (B j) :=
          measure_sublevel_add_compl_ge (Q u) (Q (hypercubeFlip u j)) (hB j) hL
  have h2L : 2 * ENNReal.ofReal (L / 2) = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  have hcoord : ∀ j : Fin d,
      ((2 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (L / 2) * γ) ≤
        ∑ u : Fin d → Bool, ∫⁻ y, mCoord j (u j) y ∂(Q u) := fun j ↦ by
    set H₀ := Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)
    rw [sum_hypercube_eq_sum_filter_false j, ← two_mul_card_filter_false_eq j, Nat.cast_mul,
      Nat.cast_ofNat]
    calc (2 : ℝ≥0∞) * H₀.card * (ENNReal.ofReal (L / 2) * γ)
        = ∑ _u ∈ H₀, (ENNReal.ofReal L * γ) := by simp [← h2L]; ring
      _ ≤ ∑ u ∈ H₀, ((∫⁻ y, mCoord j (u j) y ∂(Q u)) +
            ∫⁻ y, mCoord j (hypercubeFlip u j j) y ∂(Q (hypercubeFlip u j))) :=
          Finset.sum_le_sum fun u hu ↦ hpair j u (Finset.mem_filter.1 hu).2
  set M := ⨆ θ' : Θ, estimatorRisk ℓ P κ θ'
  have hdL : (d : ℝ≥0∞) * ENNReal.ofReal (L / 2) = ENNReal.ofReal (d * L / 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).1 ?_
  calc ((2 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (d * L / 2) * γ)
      = ∑ _j : Fin d, ((2 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (L / 2) * γ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hdL]; ring
    _ ≤ ∑ j : Fin d, ∑ u : Fin d → Bool, ∫⁻ y, mCoord j (u j) y ∂(Q u) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ∑ u : Fin d → Bool, ∑ j : Fin d, ∫⁻ y, mCoord j (u j) y ∂(Q u) := Finset.sum_comm
    _ ≤ ∑ u : Fin d → Bool, estimatorRisk ℓ P κ (θ u) := Finset.sum_le_sum fun u _ ↦ by
        rw [← lintegral_finsetSum _ fun j _ ↦ hm_meas j (u j)]
        exact lintegral_mono fun y ↦
          (Finset.sum_le_sum fun j _ ↦ hm_le j (u j) y).trans (hdecomp u y)
    _ ≤ ∑ _u : Fin d → Bool, M := Finset.sum_le_sum fun u _ ↦ le_iSup _ (θ u)
    _ = ((2 ^ d : ℕ) : ℝ≥0∞) * M := by simp

/-- Real-bound specialization of Assouad's hypercube minimax risk lower bound when
`klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ ENNReal.ofReal b` with `0 ≤ b`. -/
theorem assouad_minimaxRisk_lower_bound_of_klDiv_le (hL : 0 ≤ L) {b : ℝ} (hb : 0 ≤ b)
    (hdecomp : ∀ u y, ∑ j : Fin d, ℓCoord j (u j) y ≤ ℓ (θ u) y)
    (hmeas : ∀ j, Measurable (ℓCoord j false))
    (hsep : ∀ j y, ENNReal.ofReal L ≤ max (ℓCoord j false y) (ℓCoord j true y))
    (hkl : ∀ j u, u j = false →
      klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ ENNReal.ofReal b) :
    ENNReal.ofReal (d * L / 2 * max (1 - √(b / 2)) 0) ≤ minimaxRisk ℓ P := by
  calc ENNReal.ofReal (d * L / 2 * max (1 - √(b / 2)) 0)
      = ENNReal.ofReal (d * L / 2) * ((1 : ℝ≥0∞) - (ENNReal.ofReal b / 2) ^ (1 / 2 : ℝ)) := by
        rw [one_sub_div_two_rpow_half_eq_ofReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb,
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ minimaxRisk ℓ P := assouad_minimaxRisk_lower_bound hL hdecomp hmeas hsep hkl

end HypercubeBound
end Assouad

section Witnesses

/-- Binary `0`–`1` classification loss on `Bool` (`0` on agreement, `1` on disagreement). -/
def boolZeroOneLoss (θ y : Bool) : ℝ≥0∞ := if θ = y then 0 else 1

/-- Definitional unfolding of `ProbabilityTheory.boolZeroOneLoss`. -/
lemma boolZeroOneLoss_def (θ y : Bool) :
    boolZeroOneLoss θ y = if θ = y then 0 else 1 := by rfl

/-- Binary `0`–`1` loss vanishes when prediction and true label coincide. -/
@[simp, grind =] lemma boolZeroOneLoss_self (b : Bool) : boolZeroOneLoss b b = 0 := by
  simp [boolZeroOneLoss]

/-- Binary `0`–`1` loss equals `1` when prediction and true label disagree. -/
@[simp, grind =] lemma boolZeroOneLoss_not_right (b : Bool) : boolZeroOneLoss b (!b) = 1 := by
  cases b <;> simp [boolZeroOneLoss]

/-- Under `boolZeroOneLoss`, the distinct parameters `false` and `true` are `1`-loss-separated. -/
theorem isLossSeparated_boolZeroOneLoss :
    IsLossSeparated boolZeroOneLoss 1 false true := fun y ↦ by cases y <;> simp [boolZeroOneLoss]

/-- Positive nontriviality witness: there exist a loss on `Bool` and distinct parameters that are
`1`-loss-separated. -/
theorem exists_nontrivial_isLossSeparated :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (θ₀ θ₁ : Bool), θ₀ ≠ θ₁ ∧ IsLossSeparated ℓ 1 θ₀ θ₁ :=
  ⟨boolZeroOneLoss, false, true, Bool.false_ne_true, isLossSeparated_boolZeroOneLoss⟩

/-- Negative nontriviality witness: there exist a loss on `Bool` and distinct parameters that are
not `1`-loss-separated. -/
theorem exists_nontrivial_not_isLossSeparated :
    ∃ (ℓ : Bool → Bool → ℝ≥0∞) (θ₀ θ₁ : Bool), θ₀ ≠ θ₁ ∧ ¬ IsLossSeparated ℓ 1 θ₀ θ₁ :=
  ⟨0, false, true, Bool.false_ne_true, by simp⟩

/-- Positive nontriviality witness: there exists a loss on `Bool` under which `Set.univ` is
pairwise `1`-loss-separated. -/
theorem exists_nontrivial_isPairwiseLossSeparated :
    ∃ ℓ : Bool → Bool → ℝ≥0∞, IsPairwiseLossSeparated ℓ 1 (Set.univ : Set Bool) :=
  ⟨boolZeroOneLoss, fun θ₀ _ θ₁ _ hne y ↦ by
    cases θ₀ <;> cases θ₁ <;> cases y <;> simp_all [boolZeroOneLoss]⟩

/-- Negative nontriviality witness: there exists a loss on `Bool` under which `Set.univ` is not
pairwise `1`-loss-separated. -/
theorem exists_nontrivial_not_isPairwiseLossSeparated :
    ∃ ℓ : Bool → Bool → ℝ≥0∞, ¬ IsPairwiseLossSeparated ℓ 1 (Set.univ : Set Bool) :=
  ⟨0, fun h ↦ by simpa using h (mem_univ false) (mem_univ true) Bool.false_ne_true false⟩

/-- On an uninformative constant observation kernel `Kernel.const Bool (Measure.dirac false)`,
Le Cam's bound certifies `1 / 2 ≤ minimaxRisk boolZeroOneLoss P` (hence strictly positive risk). -/
theorem one_half_le_minimaxRisk_const_boolZeroOneLoss :
    (1 / 2 : ℝ≥0∞) ≤
      minimaxRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false)) := by
  have hsep : IsLossSeparated boolZeroOneLoss (ENNReal.ofReal 1) false true := by
    simpa using isLossSeparated_boolZeroOneLoss
  have h := le_cam_minimaxRisk_lower_bound (P := Kernel.const Bool (Measure.dirac false))
    zero_le_one hsep .of_discrete
  simpa [ENNReal.ofReal_div_of_pos zero_lt_two] using h

/-- Under `boolZeroOneLoss` and the uninformative constant channel
`Kernel.const Bool (Measure.dirac false)`, the minimax risk is strictly positive. -/
theorem minimaxRisk_const_boolZeroOneLoss_pos :
    0 < minimaxRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false)) :=
  lt_of_lt_of_le (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top)
    one_half_le_minimaxRisk_const_boolZeroOneLoss

/-- On the noiseless identity channel `Kernel.id : Kernel Bool Bool`, `κ = Kernel.id` achieves
zero risk everywhere, so `minimaxRisk boolZeroOneLoss Kernel.id = 0`. -/
@[simp, grind =] theorem minimaxRisk_id_boolZeroOneLoss_eq_zero :
    minimaxRisk boolZeroOneLoss (Kernel.id : Kernel Bool Bool) = 0 := by
  refine nonpos_iff_eq_zero.1 ((minimaxRisk_le_iSup_estimatorRisk boolZeroOneLoss
    (Kernel.id : Kernel Bool Bool) Kernel.id).trans ?_)
  simp [Kernel.id_apply]

end Witnesses
end ProbabilityTheory
