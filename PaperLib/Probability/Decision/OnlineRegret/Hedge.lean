module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expert Prediction, External Regret, and Exponentially Weighted (Hedge) Forecasters

This module develops sequential prediction with expert advice, external regret, uniform priors on
finite expert sets, exponentially weighted (Hedge) forecasters, and relative-entropy and
horizon-tuned Hedge regret bounds.

## Main declarations

- `ProbabilityTheory.cumExpertLoss`, `ProbabilityTheory.cumLearnerLoss`,
  `ProbabilityTheory.externalRegret`: cumulative expert/learner losses and external regret.
- `ProbabilityTheory.uniformPMF`, `ProbabilityTheory.hedgeWeight`,
  `ProbabilityTheory.hedgeForecaster`, `ProbabilityTheory.optimalHedgeRate`: uniform `PMF` prior,
  exponentially weighted forecaster, and horizon-tuned learning rate.
- `ProbabilityTheory.cumLearnerLoss_hedgeForecaster_sub_le`,
  `ProbabilityTheory.externalRegret_hedgeForecaster_uniformPMF_le`,
  `ProbabilityTheory.optimalHedgeRate_pos`,
  `ProbabilityTheory.externalRegret_hedgeForecaster_optimalHedgeRate_le`: relative-entropy and
  optimal-rate Hedge regret bounds.

## References

* Ke Shi, Chao Xu, *Almost optimum $\ell$-covering of $\mathbb{Z}_n$*, arXiv:2207.05017 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace ProbabilityTheory

/-! ### Expert Prediction, External Regret, and Exponentially Weighted Forecasters -/

section ExpertPrediction

variable {E : Type*}

/-- Cumulative loss $\sum_{t = 0}^{T - 1} \ell_t(e)$ of expert $e \in E$ over horizon
$T \in \mathbb{N}$. -/
def cumExpertLoss (ℓ : ℕ → E → ℝ) (T : ℕ) (e : E) : ℝ := ∑ t ∈ Finset.range T, ℓ t e

/-- Definitional unfolding of `ProbabilityTheory.cumExpertLoss`. -/
lemma cumExpertLoss_def (ℓ : ℕ → E → ℝ) (T : ℕ) (e : E) :
    cumExpertLoss ℓ T e = ∑ t ∈ Finset.range T, ℓ t e := by rfl

/-- Over horizon $0$, every expert has zero cumulative loss. -/
@[simp, grind =]
lemma cumExpertLoss_zero (ℓ : ℕ → E → ℝ) (e : E) : cumExpertLoss ℓ 0 e = 0 := by
  simp [cumExpertLoss_def]

/-- One-step recursion for `ProbabilityTheory.cumExpertLoss`. -/
@[simp, grind =]
lemma cumExpertLoss_succ (ℓ : ℕ → E → ℝ) (T : ℕ) (e : E) :
    cumExpertLoss ℓ (T + 1) e = cumExpertLoss ℓ T e + ℓ T e := by
  rw [cumExpertLoss_def, Finset.sum_range_succ, cumExpertLoss_def]

/-- Over horizon $1$, `cumExpertLoss ℓ 1 e` equals the round-zero loss `ℓ 0 e`. -/
lemma cumExpertLoss_one (ℓ : ℕ → E → ℝ) (e : E) : cumExpertLoss ℓ 1 e = ℓ 0 e := by simp

/-- Cumulative expected loss $\sum_{t = 0}^{T - 1} \sum_{e \in E} p_t(e)\,\ell_t(e)$ of learner
distributions $p_t : \mathrm{PMF}\,E$ over horizon $T \in \mathbb{N}$. -/
noncomputable def cumLearnerLoss [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ e : E, (p t e).toReal * ℓ t e

/-- Definitional unfolding of `ProbabilityTheory.cumLearnerLoss`. -/
lemma cumLearnerLoss_def [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    cumLearnerLoss ℓ p T = ∑ t ∈ Finset.range T, ∑ e : E, (p t e).toReal * ℓ t e := by rfl

/-- Over horizon $0$, every learner sequence has zero cumulative loss. -/
@[simp, grind =]
lemma cumLearnerLoss_zero [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) :
    cumLearnerLoss ℓ p 0 = 0 := by simp [cumLearnerLoss_def]

/-- One-step recursion for `ProbabilityTheory.cumLearnerLoss`. -/
@[simp, grind =]
lemma cumLearnerLoss_succ [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    cumLearnerLoss ℓ p (T + 1) = cumLearnerLoss ℓ p T + ∑ e : E, (p T e).toReal * ℓ T e := by
  rw [cumLearnerLoss_def, Finset.sum_range_succ, cumLearnerLoss_def]

/-- Cumulative loss of a constant strategy `fun _ ↦ q` equals the `q`-expected cumulative expert
loss. -/
lemma cumLearnerLoss_const [Fintype E] (ℓ : ℕ → E → ℝ) (q : PMF E) (T : ℕ) :
    cumLearnerLoss ℓ (fun _ ↦ q) T = ∑ e : E, (q e).toReal * cumExpertLoss ℓ T e := by
  rw [cumLearnerLoss_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.mul_sum, cumExpertLoss_def]

/-- Cumulative loss of always selecting expert `e₀` equals `cumExpertLoss ℓ T e₀`. -/
@[simp]
lemma cumLearnerLoss_const_pure [Fintype E] (ℓ : ℕ → E → ℝ) (e₀ : E) (T : ℕ) :
    cumLearnerLoss ℓ (fun _ ↦ PMF.pure e₀) T = cumExpertLoss ℓ T e₀ := by
  classical
  rw [cumLearnerLoss_const, Finset.sum_eq_single e₀]
  · simp
  · intro e _ hne; simp [PMF.pure_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ e₀) hmem

/-- External regret $\widehat{L}_T - \min_{e \in E} L_T(e)$ of a learner sequence
$p : \mathbb{N} \to \mathrm{PMF}\,E$ over horizon $T \in \mathbb{N}$. -/
noncomputable def externalRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) : ℝ :=
  cumLearnerLoss ℓ p T - Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T)

/-- Definitional unfolding of `ProbabilityTheory.externalRegret`. -/
lemma externalRegret_def [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    externalRegret ℓ p T =
      cumLearnerLoss ℓ p T - Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) := by rfl

/-- Over horizon $0$, external regret vanishes. -/
@[simp, grind =]
lemma externalRegret_zero [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) :
    externalRegret ℓ p 0 = 0 := by simp [externalRegret_def]

/-- External regret dominates the excess loss relative to any single expert `e : E`. -/
lemma sub_cumExpertLoss_le_externalRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ)
    (p : ℕ → PMF E) (T : ℕ) (e : E) :
    cumLearnerLoss ℓ p T - cumExpertLoss ℓ T e ≤ externalRegret ℓ p T := by
  rw [externalRegret_def]
  exact sub_le_sub_left (Finset.inf'_le (cumExpertLoss ℓ T) (Finset.mem_univ e)) _

/-- Some expert `e : E` attains the exact external regret
`cumLearnerLoss ℓ p T - cumExpertLoss ℓ T e`. -/
lemma exists_expert_externalRegret_eq [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ)
    (p : ℕ → PMF E) (T : ℕ) :
    ∃ e : E, externalRegret ℓ p T = cumLearnerLoss ℓ p T - cumExpertLoss ℓ T e := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cumExpertLoss ℓ T)
  exact ⟨e, by rw [externalRegret_def, he]⟩

/-- Universal upper-bound characterization of `ProbabilityTheory.externalRegret`. -/
lemma externalRegret_le_iff [Fintype E] [Nonempty E] {ℓ : ℕ → E → ℝ} {p : ℕ → PMF E}
    {T : ℕ} {B : ℝ} :
    externalRegret ℓ p T ≤ B ↔ ∀ e : E, cumLearnerLoss ℓ p T - cumExpertLoss ℓ T e ≤ B := by
  refine ⟨fun h e ↦ (sub_cumExpertLoss_le_externalRegret ℓ p T e).trans h, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_expert_externalRegret_eq ℓ p T; exact he ▸ h e

/-- Any constant strategy `fun _ ↦ q` has nonnegative external regret. -/
lemma externalRegret_const_nonneg [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (q : PMF E) (T : ℕ) :
    0 ≤ externalRegret ℓ (fun _ ↦ q) T := by
  rw [externalRegret_def, cumLearnerLoss_const, sub_nonneg]
  set m := Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T)
  calc
    m = ∑ e : E, (q e).toReal * m := by rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ e : E, (q e).toReal * cumExpertLoss ℓ T e :=
      Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ e)) ENNReal.toReal_nonneg

/-- Uniform probability mass function on a finite nonempty type $E$, assigning mass $|E|^{-1}$ to
each element. -/
noncomputable def uniformPMF (E : Type*) [Fintype E] [Nonempty E] : PMF E :=
  PMF.ofFintype (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `ProbabilityTheory.uniformPMF`. -/
lemma uniformPMF_def (E : Type*) [Fintype E] [Nonempty E] :
    uniformPMF E = PMF.ofFintype (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)]) := by rfl

/-- Evaluation formula for `ProbabilityTheory.uniformPMF` at any element `e : E`. -/
@[simp, grind =]
lemma uniformPMF_apply [Fintype E] [Nonempty E] (e : E) :
    uniformPMF E e = (Fintype.card E : ℝ≥0∞)⁻¹ := by rw [uniformPMF_def, PMF.ofFintype_apply]

/-- Real-valued probability mass of any element under `ProbabilityTheory.uniformPMF`. -/
@[grind =]
lemma toReal_uniformPMF_apply [Fintype E] [Nonempty E] (e : E) :
    (uniformPMF E e).toReal = (Fintype.card E : ℝ)⁻¹ := by
  rw [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The support of `ProbabilityTheory.uniformPMF E` is the entire type `Set.univ`. -/
@[simp]
lemma support_uniformPMF [Fintype E] [Nonempty E] : (uniformPMF E).support = Set.univ := by
  ext e; simp

private lemma hedgePartition_pos [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) :
    0 < ∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e) := by
  obtain ⟨e₀, he₀⟩ := π₀.support_nonempty
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff π₀ e₀).mp he₀) (π₀.apply_ne_top e₀))
      (Real.exp_pos _)⟩

/-- Exponentially weighted (Hedge) probability weight assigned to expert $e \in E$ at round
$t \in \mathbb{N}$ under initial prior $\pi_0 : \mathrm{PMF}\,E$ and learning rate
$\eta \in \mathbb{R}$. -/
noncomputable def hedgeWeight [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ)
    (e : E) : ℝ :=
  (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e) /
    ∑ e' : E, (π₀ e').toReal * Real.exp (-η * cumExpertLoss ℓ t e')

/-- Definitional unfolding of `ProbabilityTheory.hedgeWeight`. -/
lemma hedgeWeight_def [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) (e : E) :
    hedgeWeight π₀ ℓ η t e = (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e) /
      ∑ e' : E, (π₀ e').toReal * Real.exp (-η * cumExpertLoss ℓ t e') := by rfl

/-- Every Hedge weight is nonnegative. -/
lemma hedgeWeight_nonneg [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) (e : E) :
    0 ≤ hedgeWeight π₀ ℓ η t e :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (hedgePartition_pos π₀ ℓ η t).le

/-- Hedge weights sum to $1$ across all experts at every round `t`. -/
@[simp, grind =]
lemma sum_hedgeWeight_eq_one [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) :
    ∑ e : E, hedgeWeight π₀ ℓ η t e = 1 := by
  simp only [hedgeWeight_def, ← Finset.sum_div]; exact div_self (hedgePartition_pos π₀ ℓ η t).ne'

/-- At round $0$, the Hedge weight of expert `e` equals the prior weight `(π₀ e).toReal`. -/
@[simp]
lemma hedgeWeight_zero_round [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (e : E) :
    hedgeWeight π₀ ℓ η 0 e = (π₀ e).toReal := by simp [hedgeWeight_def, π₀.sum_toReal_eq_one]

/-- At learning rate $\eta = 0$, the Hedge weight of expert `e` equals `(π₀ e).toReal`. -/
@[simp]
lemma hedgeWeight_zero_rate [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) (e : E) :
    hedgeWeight π₀ ℓ 0 t e = (π₀ e).toReal := by simp [hedgeWeight_def, π₀.sum_toReal_eq_one]

/-- The `ENNReal.ofReal`-lifted Hedge weights sum to $1$. -/
lemma sum_ofReal_hedgeWeight [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) :
    ∑ e : E, ENNReal.ofReal (hedgeWeight π₀ ℓ η t e) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hedgeWeight_nonneg π₀ ℓ η t e,
    sum_hedgeWeight_eq_one, ENNReal.ofReal_one]

/-- Exponentially weighted (Hedge) forecaster $\mathbb{N} \to \mathrm{PMF}\,E$ with initial prior
$\pi_0 : \mathrm{PMF}\,E$ and learning rate $\eta \in \mathbb{R}$. -/
noncomputable def hedgeForecaster [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) :
    PMF E :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (hedgeWeight π₀ ℓ η t e)) (sum_ofReal_hedgeWeight π₀ ℓ η t)

/-- Definitional unfolding of `ProbabilityTheory.hedgeForecaster`. -/
lemma hedgeForecaster_def [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) :
    hedgeForecaster π₀ ℓ η t = PMF.ofFintype (fun e ↦ ENNReal.ofReal (hedgeWeight π₀ ℓ η t e))
      (sum_ofReal_hedgeWeight π₀ ℓ η t) := by rfl

/-- Evaluation formula for `ProbabilityTheory.hedgeForecaster` at an expert `e : E`. -/
@[simp, grind =]
lemma hedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ) (e : E) :
    hedgeForecaster π₀ ℓ η t e = ENNReal.ofReal (hedgeWeight π₀ ℓ η t e) := by
  rw [hedgeForecaster_def, PMF.ofFintype_apply]

/-- Converting `hedgeForecaster π₀ ℓ η t e` to `ℝ` recovers `hedgeWeight π₀ ℓ η t e`. -/
@[grind =]
lemma toReal_hedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) (t : ℕ)
    (e : E) : (hedgeForecaster π₀ ℓ η t e).toReal = hedgeWeight π₀ ℓ η t e := by
  rw [hedgeForecaster_apply, ENNReal.toReal_ofReal (hedgeWeight_nonneg π₀ ℓ η t e)]

/-- At round $0$, `hedgeForecaster π₀ ℓ η 0` equals the initial prior `π₀`. -/
@[simp]
lemma hedgeForecaster_zero_round [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (η : ℝ) :
    hedgeForecaster π₀ ℓ η 0 = π₀ := by
  ext e
  rw [hedgeForecaster_apply, hedgeWeight_zero_round, ENNReal.ofReal_toReal (π₀.apply_ne_top e)]

/-- At learning rate $\eta = 0$, `hedgeForecaster π₀ ℓ 0 t` equals the initial prior `π₀`. -/
@[simp]
lemma hedgeForecaster_zero_rate [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    hedgeForecaster π₀ ℓ 0 t = π₀ := by
  ext e
  rw [hedgeForecaster_apply, hedgeWeight_zero_rate, ENNReal.ofReal_toReal (π₀.apply_ne_top e)]

end ExpertPrediction

/-! ### Relative-Entropy and Optimal-Rate Regret Bounds for Hedge Forecasters -/

section HedgeRegret

variable {E : Type*}

private lemma pmf_log_sum_exp_le [Fintype E] (p : PMF E) {a b : ℝ} (hab : a ≤ b)
    (g : E → ℝ) (hg : ∀ e, g e ∈ Set.Icc a b) (s : ℝ) :
    Real.log (∑ e : E, (p e).toReal * Real.exp (s * g e)) ≤
      s * (∑ e : E, (p e).toReal * g e) + s ^ 2 * (b - a) ^ 2 / 8 := by
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
  have hm : AEMeasurable g p.toMeasure := Measurable.aemeasurable fun _ _ ↦ trivial
  have hmgf := (hasSubgaussianMGF_of_mem_Icc hm (ae_of_all _ hg)).mgf_le s
  have hmean : ∫ e, g e ∂p.toMeasure = ∑ e : E, (p e).toReal * g e := by
    simpa [smul_eq_mul] using PMF.integral_eq_sum p g
  have hexp_sum : mgf g p.toMeasure s = ∑ e : E, (p e).toReal * Real.exp (s * g e) := by
    simpa [mgf, smul_eq_mul] using PMF.integral_eq_sum p (fun e ↦ Real.exp (s * g e))
  have hshift : mgf (fun e ↦ g e - ∫ x, g x ∂p.toMeasure) p.toMeasure s =
      mgf g p.toMeasure s * Real.exp (s * -(∫ x, g x ∂p.toMeasure)) := by
    simpa [sub_eq_add_neg] using
      mgf_add_const (X := g) (μ := p.toMeasure) (t := s) (-(∫ x, g x ∂p.toMeasure))
  rw [hshift, hexp_sum, hmean] at hmgf
  obtain ⟨e₀, he₀⟩ := p.support_nonempty
  have hpos : 0 < ∑ e : E, (p e).toReal * Real.exp (s * g e) :=
    Finset.sum_pos' (fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨e₀, Finset.mem_univ e₀, mul_pos
        (ENNReal.toReal_pos ((PMF.mem_support_iff p e₀).mp he₀) (p.apply_ne_top e₀))
        (Real.exp_pos _)⟩
  have hlog := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hmgf
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hba : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * s ^ 2 / 2 = s ^ 2 * (b - a) ^ 2 / 8 := by
    push_cast; rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]; ring
  linarith

private lemma hedge_log_partition_le [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    {a b : ℝ} (hab : a ≤ b) (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) (η : ℝ) :
    Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ T e)) ≤
      -η * cumLearnerLoss ℓ (hedgeForecaster π₀ ℓ η) T + η ^ 2 * T * (b - a) ^ 2 / 8 := by
  let Φ : ℕ → ℝ := fun t ↦ Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e))
  have hΦ0 : Φ 0 = 0 := by simp [Φ, π₀.sum_toReal_eq_one]
  have hstep : ∀ t < T, Φ (t + 1) - Φ t ≤
      -η * (∑ e : E, (hedgeForecaster π₀ ℓ η t e).toReal * ℓ t e) + η ^ 2 * (b - a) ^ 2 / 8 := by
    intro t ht
    have hratio : (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ (t + 1) e)) /
        (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ t e)) =
        ∑ e : E, (hedgeForecaster π₀ ℓ η t e).toReal * Real.exp (-η * ℓ t e) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [toReal_hedgeForecaster_apply, hedgeWeight_def, cumExpertLoss_succ, mul_add, Real.exp_add]
      ring
    have hdiff : Φ (t + 1) - Φ t =
        Real.log (∑ e : E, (hedgeForecaster π₀ ℓ η t e).toReal * Real.exp (-η * ℓ t e)) := by
      rw [← hratio,
        Real.log_div (hedgePartition_pos π₀ ℓ η (t + 1)).ne' (hedgePartition_pos π₀ ℓ η t).ne']
    rw [hdiff]
    simpa [neg_sq] using pmf_log_sum_exp_le (hedgeForecaster π₀ ℓ η t) hab (ℓ t) (hℓ t ht) (-η)
  have htel : Φ T - Φ 0 = ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) :=
    (Finset.sum_range_sub Φ T).symm
  have hsum_le := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← cumLearnerLoss_def] at hsum_le
  change Φ T ≤ _; linarith

private lemma gibbs_le_hedge_log_partition [Fintype E] (π₀ q : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℝ) (T : ℕ) (hq : ∀ e, 0 < (q e).toReal → 0 < (π₀ e).toReal) :
    -(∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) -
        η * (∑ e : E, (q e).toReal * cumExpertLoss ℓ T e) ≤
      Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ T e)) := by
  set Z := ∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ T e)
  have hZ_pos : 0 < Z := hedgePartition_pos π₀ ℓ η T
  have hterm : ∀ e : E, (q e).toReal - hedgeWeight π₀ ℓ η T e ≤
      (q e).toReal *
        (Real.log ((q e).toReal / (π₀ e).toReal) + η * cumExpertLoss ℓ T e + Real.log Z) := by
    intro e
    rcases (ENNReal.toReal_nonneg : 0 ≤ (q e).toReal).eq_or_lt with hqe0 | hqe_pos
    · rw [← hqe0]; linarith [hedgeWeight_nonneg π₀ ℓ η T e]
    · have hπ_pos : 0 < (π₀ e).toReal := hq e hqe_pos
      have hw_pos : 0 < hedgeWeight π₀ ℓ η T e := div_pos (mul_pos hπ_pos (Real.exp_pos _)) hZ_pos
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hw_pos hqe_pos)) hqe_pos.le
      have hsimpl : (q e).toReal * (hedgeWeight π₀ ℓ η T e / (q e).toReal - 1) =
          hedgeWeight π₀ ℓ η T e - (q e).toReal := by field_simp [hqe_pos.ne']
      have hlog_id : Real.log (hedgeWeight π₀ ℓ η T e / (q e).toReal) =
          -(Real.log ((q e).toReal / (π₀ e).toReal) + η * cumExpertLoss ℓ T e + Real.log Z) := by
        rw [hedgeWeight_def, div_div, Real.log_div (mul_pos hπ_pos (Real.exp_pos _)).ne'
          (mul_pos hZ_pos hqe_pos).ne', Real.log_mul hπ_pos.ne' (Real.exp_pos _).ne',
          Real.log_mul hZ_pos.ne' hqe_pos.ne', Real.log_div hqe_pos.ne' hπ_pos.ne', Real.log_exp]
        ring
      rw [hsimpl, hlog_id, mul_neg] at hmul; linarith
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hterm e
  rw [Finset.sum_sub_distrib, q.sum_toReal_eq_one, sum_hedgeWeight_eq_one, sub_self] at hsum
  have hrhs : (∑ e : E, (q e).toReal *
      (Real.log ((q e).toReal / (π₀ e).toReal) + η * cumExpertLoss ℓ T e + Real.log Z)) =
      (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
        η * (∑ e : E, (q e).toReal * cumExpertLoss ℓ T e) + Real.log Z := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul,
      Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
  linarith

/-- **Relative-entropy regret bound for exponentially weighted forecasters**: for losses bounded in
$[a, b]$ over rounds $t < T$, learning rate $\eta > 0$, and any comparator $q : \mathrm{PMF}\,E$
supported inside the support of $\pi_0$, cumulative Hedge learner loss exceeds comparator loss by at
most $\eta^{-1} \sum_e q(e) \log(q(e) / \pi_0(e)) + \eta T (b - a)^2 / 8$. -/
theorem cumLearnerLoss_hedgeForecaster_sub_le [Fintype E] (π₀ : PMF E) {T : ℕ}
    {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b)
    {η : ℝ} (hη : 0 < η) (q : PMF E) (hq : ∀ e, 0 < (q e).toReal → 0 < (π₀ e).toReal) :
    cumLearnerLoss ℓ (hedgeForecaster π₀ ℓ η) T -
        ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e ≤
      η⁻¹ * (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
        η * T * (b - a) ^ 2 / 8 := by
  have hup := hedge_log_partition_le π₀ hab hℓ η
  have hlow := gibbs_le_hedge_log_partition π₀ q ℓ η T hq
  have hq_comm : ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e =
      ∑ e : E, (q e).toReal * cumExpertLoss ℓ T e := by
    rw [← cumLearnerLoss_def, cumLearnerLoss_const]
  have hcomb : η * (cumLearnerLoss ℓ (hedgeForecaster π₀ ℓ η) T -
      ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e) ≤
      (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
        η ^ 2 * T * (b - a) ^ 2 / 8 := by rw [hq_comm]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hη).le
  have hleft : η⁻¹ * (η * (cumLearnerLoss ℓ (hedgeForecaster π₀ ℓ η) T -
      ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e)) =
      cumLearnerLoss ℓ (hedgeForecaster π₀ ℓ η) T -
        ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e := by field_simp [hη.ne']
  have hright : η⁻¹ * ((∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
      η ^ 2 * T * (b - a) ^ 2 / 8) =
      η⁻¹ * (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
        η * T * (b - a) ^ 2 / 8 := by field_simp [hη.ne']
  linarith

/-- **Uniform-prior external regret bound for Hedge**: initializing Hedge at
`ProbabilityTheory.uniformPMF E` yields external regret at most
$\frac{\log |E|}{\eta} + \frac{\eta T (b - a)^2}{8}$ for all $\eta > 0$. -/
theorem externalRegret_hedgeForecaster_uniformPMF_le [Fintype E] [Nonempty E] {T : ℕ}
    {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b)
    {η : ℝ} (hη : 0 < η) :
    externalRegret ℓ (hedgeForecaster (uniformPMF E) ℓ η) T ≤
      Real.log (Fintype.card E) / η + η * T * (b - a) ^ 2 / 8 := by
  classical
  rw [externalRegret_le_iff]; intro e₀
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hbound := cumLearnerLoss_hedgeForecaster_sub_le (uniformPMF E) hab hℓ hη (PMF.pure e₀)
    (fun e _ ↦ by rw [toReal_uniformPMF_apply]; exact inv_pos.mpr hcard_pos)
  have hloss : (∑ t ∈ Finset.range T, ∑ e : E, (PMF.pure e₀ e).toReal * ℓ t e) =
      cumExpertLoss ℓ T e₀ := by rw [← cumLearnerLoss_def, cumLearnerLoss_const_pure]
  have hkl : (∑ e : E, (PMF.pure e₀ e).toReal *
      Real.log ((PMF.pure e₀ e).toReal / (uniformPMF E e).toReal)) = Real.log (Fintype.card E) := by
    rw [Finset.sum_eq_single e₀]
    · simp [div_inv_eq_mul]
    · intro e _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  rw [hloss, hkl] at hbound
  linarith [show η⁻¹ * Real.log (Fintype.card E) = Real.log (Fintype.card E) / η by ring]

/-- Horizon-tuned optimal learning rate $\eta^* = \sqrt{\frac{8 \log N}{T (b - a)^2}}$ for
exponentially weighted forecasters on $N$ experts over horizon $T$ with losses in $[a, b]$. -/
noncomputable def optimalHedgeRate (numExperts T : ℕ) (a b : ℝ) : ℝ :=
  Real.sqrt (8 * Real.log numExperts / (T * (b - a) ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.optimalHedgeRate`. -/
lemma optimalHedgeRate_def (numExperts T : ℕ) (a b : ℝ) :
    optimalHedgeRate numExperts T a b =
      Real.sqrt (8 * Real.log numExperts / (T * (b - a) ^ 2)) := by rfl

/-- Strict positivity of the tuned Hedge learning rate when $N \ge 2$, $T \ge 1$, and $a < b$. -/
theorem optimalHedgeRate_pos {numExperts T : ℕ} {a b : ℝ} (hN : 2 ≤ numExperts) (hT : 1 ≤ T)
    (hab : a < b) : 0 < optimalHedgeRate numExperts T a b := by
  rw [optimalHedgeRate_def]
  have hlog : 0 < Real.log numExperts :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < numExperts))
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Optimal-rate Hedge regret bound**: when $T \ge 1$, $|E| \ge 2$, and $a < b$, the tuned
learning rate $\eta^* = \sqrt{\frac{8 \log |E|}{T (b - a)^2}}$ achieves external regret at most
$(b - a)\sqrt{\frac{T \log |E|}{2}}$. -/
theorem externalRegret_hedgeForecaster_optimalHedgeRate_le [Fintype E] [Nonempty E] {T : ℕ}
    (hT : 1 ≤ T) (hE : 2 ≤ Fintype.card E) {a b : ℝ} (hab : a < b)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) :
    externalRegret ℓ
        (hedgeForecaster (uniformPMF E) ℓ (optimalHedgeRate (Fintype.card E) T a b)) T ≤
      (b - a) * Real.sqrt (T * Real.log (Fintype.card E) / 2) := by
  set η := optimalHedgeRate (Fintype.card E) T a b
  have hη : 0 < η := optimalHedgeRate_pos hE hT hab
  have hbase := externalRegret_hedgeForecaster_uniformPMF_le hab.le hℓ hη
  have hL_pos : 0 < Real.log (Fintype.card E) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card E))
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set L := Real.log (Fintype.card E)
  set V := (T : ℝ) * (b - a) ^ 2 / 8
  have hV_pos : 0 < V := by positivity
  have hη_sq : η ^ 2 = L / V := by
    rw [show η = optimalHedgeRate (Fintype.card E) T a b from rfl, optimalHedgeRate_def,
      Real.sq_sqrt (by positivity)]
    dsimp only [L, V]; field_simp
  have hsum_eq : L / η + η * V = (b - a) * Real.sqrt ((T : ℝ) * L / 2) := by
    have h1 : (L / η + η * V) ^ 2 = ((b - a) * Real.sqrt ((T : ℝ) * L / 2)) ^ 2 := by
      have h2 : (L / η + η * V) ^ 2 = L ^ 2 / η ^ 2 + 2 * L * V + η ^ 2 * V ^ 2 := by
        field_simp [hη.ne']; ring
      rw [h2, hη_sq, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [V]; field_simp [hL_pos.ne']; ring
    have hlhs_nonneg : 0 ≤ L / η + η * V := by positivity
    have hrhs_nonneg : 0 ≤ (b - a) * Real.sqrt ((T : ℝ) * L / 2) := by positivity
    nlinarith [sq_nonneg (L / η + η * V - (b - a) * Real.sqrt ((T : ℝ) * L / 2))]
  calc
    externalRegret ℓ (hedgeForecaster (uniformPMF E) ℓ η) T ≤ L / η + η * V := by
      simpa [L, V, mul_div_assoc, mul_assoc] using hbase
    _ = (b - a) * Real.sqrt (T * Real.log (Fintype.card E) / 2) := hsum_eq

end HedgeRegret

end ProbabilityTheory
