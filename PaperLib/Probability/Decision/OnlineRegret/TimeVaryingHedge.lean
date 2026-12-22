module

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Self-Confident Time-Varying Exponentially Weighted Forecasters and First-Order Regret

This module develops self-confident time-varying exponentially weighted (Hedge) forecasters with
cumulative-loss-adaptive learning rates
$\eta_t = \min\!\bigl(1, \sqrt{\frac{\log |E|}{\widehat{L}_t + 1}}\bigr)$, proves their causality
and monotonicity properties, establishes the time-varying potential inequality for decreasing
learning-rate schedules, and derives horizon-free first-order ($L^*$-small-loss) external regret
bounds under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.selfConfidentCumLoss`, `ProbabilityTheory.timeVaryingHedgeRate`,
  `ProbabilityTheory.timeVaryingHedgeForecaster`: recursive cumulative learner loss state,
  self-confident learning-rate schedule, and adaptive exponentially weighted forecaster.
- `ProbabilityTheory.cumLearnerLoss_timeVaryingHedgeForecaster_eq`,
  `ProbabilityTheory.selfConfidentCumLoss_congr`, `ProbabilityTheory.timeVaryingHedgeRate_congr`,
  `ProbabilityTheory.timeVaryingHedgeForecaster_congr`,
  `ProbabilityTheory.isCausalSchedule_timeVaryingHedgeForecaster`: exact cumulative-loss identity
  and strict predictability (causality) of the adaptive forecaster.
- `ProbabilityTheory.selfConfidentCumLoss_nonneg`,
  `ProbabilityTheory.selfConfidentCumLoss_le_succ`,
  `ProbabilityTheory.selfConfidentCumLoss_succ_sub_le_one`,
  `ProbabilityTheory.timeVaryingHedgeRate_pos`, `ProbabilityTheory.timeVaryingHedgeRate_le_one`,
  `ProbabilityTheory.timeVaryingHedgeRate_succ_le`: boundedness, positivity, and antitone
  properties on $[0, 1]$-valued loss streams.
- `ProbabilityTheory.cumLearnerLoss_timeVaryingRate_uniformPMF_le`: general time-varying potential
  regret bound for positive nonincreasing learning-rate schedules.
- `ProbabilityTheory.externalRegret_timeVaryingHedgeForecaster_uniformPMF_le`,
  `ProbabilityTheory.externalRegret_timeVaryingHedgeForecaster_le_two_sqrt_two`,
  `ProbabilityTheory.externalRegret_timeVaryingHedgeForecaster_of_zero_loss_le`,
  `ProbabilityTheory.externalRegret_timeVaryingHedgeForecaster_fin2_zero_loss`: first-order
  small-loss regret bounds $2\sqrt{L_T^* \log |E|} + 9 \log |E|$ and uniform $O(\log |E|)$
  regret in the realizable setting.

## References

- P. Auer, N. Cesa-Bianchi, and C. Gentile (2002), *Adaptive and self-confident on-line learning
  algorithms*, J. Comput. System Sci. 64(1):48--75.
- N. Cesa-Bianchi and G. Lugosi (2006), *Prediction, Learning, and Games*, Cambridge University
  Press, Section 2.3.
* Siddhartha Banerjee, Alankrita Bhatt, Christina Lee Yu, *The SMART approach to
  instance-optimal online learning*, arXiv:2402.17720 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Self-Confident Time-Varying Exponentially Weighted Forecaster -/

section SelfConfidentForecaster

variable {E : Type*}

/-- Recursive cumulative expected learner loss $\widehat{L}_t$ of the self-confident exponentially
weighted forecaster on a finite expert set $E$ initialized at prior $\pi_0 : \mathrm{PMF}\,E$,
using at round $t$ the past-loss-adaptive learning rate
$\eta_t = \min\!\bigl(1, \sqrt{\frac{\log |E|}{\widehat{L}_t + 1}}\bigr)$. -/
noncomputable def selfConfidentCumLoss [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    let Lhat := selfConfidentCumLoss π₀ ℓ t
    let η := min 1 (Real.sqrt (Real.log (Fintype.card E) / (Lhat + 1)))
    Lhat + ∑ e : E, hedgeWeight π₀ ℓ η t e * ℓ t e

/-- At round $0$, the self-confident cumulative learner loss vanishes. -/
@[simp, grind =]
lemma selfConfidentCumLoss_zero [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) :
    selfConfidentCumLoss π₀ ℓ 0 = 0 := by rfl

/-- Self-confident time-varying learning rate
$\eta_t = \min\!\bigl(1, \sqrt{\frac{\log |E|}{\widehat{L}_t + 1}}\bigr)$ at round
$t \in \mathbb{N}$ under prior $\pi_0 : \mathrm{PMF}\,E$ and loss sequence
$\ell : \mathbb{N} \to E \to \mathbb{R}$. -/
noncomputable def timeVaryingHedgeRate [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) : ℝ :=
  min 1 (Real.sqrt (Real.log (Fintype.card E) / (selfConfidentCumLoss π₀ ℓ t + 1)))

/-- Definitional unfolding of `ProbabilityTheory.timeVaryingHedgeRate`. -/
lemma timeVaryingHedgeRate_def [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    timeVaryingHedgeRate π₀ ℓ t =
      min 1 (Real.sqrt (Real.log (Fintype.card E) / (selfConfidentCumLoss π₀ ℓ t + 1))) := by rfl

/-- One-step recursion for `ProbabilityTheory.selfConfidentCumLoss` in terms of
`ProbabilityTheory.timeVaryingHedgeRate`. -/
@[simp, grind =]
lemma selfConfidentCumLoss_succ [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    selfConfidentCumLoss π₀ ℓ (t + 1) =
      selfConfidentCumLoss π₀ ℓ t +
        ∑ e : E, hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e * ℓ t e := by rfl

/-- Self-confident time-varying exponentially weighted (Hedge) forecaster
$t \mapsto \mathrm{hedgeForecaster}\,\pi_0\,\ell\,\eta_t\,t$ on a finite expert set $E$. -/
noncomputable def timeVaryingHedgeForecaster [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    PMF E :=
  hedgeForecaster π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t

/-- Definitional unfolding of `ProbabilityTheory.timeVaryingHedgeForecaster`. -/
lemma timeVaryingHedgeForecaster_def [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    timeVaryingHedgeForecaster π₀ ℓ t =
      hedgeForecaster π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t := by rfl

/-- Evaluation formula for `ProbabilityTheory.timeVaryingHedgeForecaster` at an expert `e : E`. -/
@[simp, grind =]
lemma timeVaryingHedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) (e : E) :
    timeVaryingHedgeForecaster π₀ ℓ t e =
      ENNReal.ofReal (hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e) := by
  rw [timeVaryingHedgeForecaster_def, hedgeForecaster_apply]

/-- Real-valued probability mass assigned to expert `e : E` by
`ProbabilityTheory.timeVaryingHedgeForecaster` at round `t`. -/
@[grind =]
lemma toReal_timeVaryingHedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ)
    (e : E) :
    (timeVaryingHedgeForecaster π₀ ℓ t e).toReal =
      hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e := by
  rw [timeVaryingHedgeForecaster_def, toReal_hedgeForecaster_apply]

/-- At round $0$, `timeVaryingHedgeForecaster π₀ ℓ 0` coincides with the initial prior `π₀`. -/
@[simp]
lemma timeVaryingHedgeForecaster_zero_round [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) :
    timeVaryingHedgeForecaster π₀ ℓ 0 = π₀ := by
  rw [timeVaryingHedgeForecaster_def, hedgeForecaster_zero_round]

/-- Over every horizon $T \in \mathbb{N}$, the cumulative expected learner loss of
`timeVaryingHedgeForecaster π₀ ℓ` equals `selfConfidentCumLoss π₀ ℓ T`. -/
@[simp, grind =]
theorem cumLearnerLoss_timeVaryingHedgeForecaster_eq [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (T : ℕ) :
    cumLearnerLoss ℓ (timeVaryingHedgeForecaster π₀ ℓ) T = selfConfidentCumLoss π₀ ℓ T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [cumLearnerLoss_succ, ih, selfConfidentCumLoss_succ]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by rw [toReal_timeVaryingHedgeForecaster_apply]

/-- Cumulative expert loss up to round `t` depends only on losses at strictly earlier rounds
`s < t`. -/
lemma cumExpertLoss_congr {ℓ₁ ℓ₂ : ℕ → E → ℝ} {t : ℕ} (h : ∀ s < t, ℓ₁ s = ℓ₂ s) (e : E) :
    cumExpertLoss ℓ₁ t e = cumExpertLoss ℓ₂ t e := by
  rw [cumExpertLoss_def, cumExpertLoss_def]
  exact Finset.sum_congr rfl fun s hs ↦ congrFun (h s (Finset.mem_range.mp hs)) e

/-- Exponentially weighted probability mass at round `t` depends only on losses at strictly
earlier rounds `s < t`. -/
lemma hedgeWeight_congr [Fintype E] (π₀ : PMF E) {ℓ₁ ℓ₂ : ℕ → E → ℝ} (η : ℝ) {t : ℕ}
    (h : ∀ s < t, ℓ₁ s = ℓ₂ s) (e : E) :
    hedgeWeight π₀ ℓ₁ η t e = hedgeWeight π₀ ℓ₂ η t e := by
  simp only [hedgeWeight_def, cumExpertLoss_congr h]

/-- Fixed-rate `hedgeForecaster` at round `t` depends only on losses at strictly earlier rounds
`s < t`. -/
lemma hedgeForecaster_congr [Fintype E] (π₀ : PMF E) {ℓ₁ ℓ₂ : ℕ → E → ℝ} (η : ℝ) {t : ℕ}
    (h : ∀ s < t, ℓ₁ s = ℓ₂ s) :
    hedgeForecaster π₀ ℓ₁ η t = hedgeForecaster π₀ ℓ₂ η t := by
  ext e
  simp only [hedgeForecaster_apply, hedgeWeight_congr π₀ η h]

/-- Causality of `selfConfidentCumLoss`: the cumulative learner loss state at round `t` depends
only on losses at strictly earlier rounds `s < t`. -/
theorem selfConfidentCumLoss_congr [Fintype E] (π₀ : PMF E) {ℓ₁ ℓ₂ : ℕ → E → ℝ} {t : ℕ}
    (h : ∀ s < t, ℓ₁ s = ℓ₂ s) :
    selfConfidentCumLoss π₀ ℓ₁ t = selfConfidentCumLoss π₀ ℓ₂ t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hs : ∀ u < s, ℓ₁ u = ℓ₂ u := fun u hu ↦ h u (Nat.lt_succ_of_lt hu)
    have hL : selfConfidentCumLoss π₀ ℓ₁ s = selfConfidentCumLoss π₀ ℓ₂ s := ih hs
    have hη : timeVaryingHedgeRate π₀ ℓ₁ s = timeVaryingHedgeRate π₀ ℓ₂ s := by
      rw [timeVaryingHedgeRate_def, timeVaryingHedgeRate_def, hL]
    rw [selfConfidentCumLoss_succ, selfConfidentCumLoss_succ, hL, hη]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hedgeWeight_congr π₀ _ hs, h s (Nat.lt_succ_self s)]

/-- Causality of `timeVaryingHedgeRate`: the self-confident learning rate at round `t` depends
only on losses at strictly earlier rounds `s < t`. -/
theorem timeVaryingHedgeRate_congr [Fintype E] (π₀ : PMF E) {ℓ₁ ℓ₂ : ℕ → E → ℝ} {t : ℕ}
    (h : ∀ s < t, ℓ₁ s = ℓ₂ s) :
    timeVaryingHedgeRate π₀ ℓ₁ t = timeVaryingHedgeRate π₀ ℓ₂ t := by
  rw [timeVaryingHedgeRate_def, timeVaryingHedgeRate_def, selfConfidentCumLoss_congr π₀ h]

/-- Causality of `timeVaryingHedgeForecaster`: the forecaster distribution at round `t` depends
only on losses at strictly earlier rounds `s < t`. -/
theorem timeVaryingHedgeForecaster_congr [Fintype E] (π₀ : PMF E) {ℓ₁ ℓ₂ : ℕ → E → ℝ} {t : ℕ}
    (h : ∀ s < t, ℓ₁ s = ℓ₂ s) :
    timeVaryingHedgeForecaster π₀ ℓ₁ t = timeVaryingHedgeForecaster π₀ ℓ₂ t := by
  rw [timeVaryingHedgeForecaster_def, timeVaryingHedgeForecaster_def,
    timeVaryingHedgeRate_congr π₀ h, hedgeForecaster_congr π₀ _ h]

/-- Finite-horizon predictability bridge: for any observation-driven per-round loss family
`loss : Fin T → Z → E → ℝ`, the induced `timeVaryingHedgeForecaster` decision schedule satisfies
`ProbabilityTheory.IsCausalSchedule`. -/
theorem isCausalSchedule_timeVaryingHedgeForecaster [Fintype E] (π₀ : PMF E) {Z : Type*} {T : ℕ}
    (loss : Fin T → Z → E → ℝ) :
    IsCausalSchedule (fun (t : Fin T) (z : Fin T → Z) ↦
      timeVaryingHedgeForecaster π₀
        (fun s e ↦ if hs : s < T then loss ⟨s, hs⟩ (z ⟨s, hs⟩) e else 0) t) := by
  rw [isCausalSchedule_iff]
  intro t z z' h
  refine timeVaryingHedgeForecaster_congr π₀ fun s hs ↦ ?_
  have hsT : s < T := hs.trans t.isLt
  ext e
  simp only [hsT, ↓reduceDIte]
  rw [h ⟨s, hsT⟩ hs]

/-- When losses lie in $[0, 1]$ up to horizon `T`, `selfConfidentCumLoss π₀ ℓ t` is nonnegative
for every `t ≤ T`. -/
theorem selfConfidentCumLoss_nonneg [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {t : ℕ} (ht : t ≤ T) :
    0 ≤ selfConfidentCumLoss π₀ ℓ t := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hsT : s < T := Nat.lt_of_succ_le ht
    rw [selfConfidentCumLoss_succ]
    exact add_nonneg (ih hsT.le) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hedgeWeight_nonneg π₀ ℓ _ s e) (hℓ s hsT e).1)

/-- When losses lie in $[0, 1]$ up to horizon `T`, `selfConfidentCumLoss π₀ ℓ` is nondecreasing
across each step `t < T`. -/
theorem selfConfidentCumLoss_le_succ [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {t : ℕ} (ht : t < T) :
    selfConfidentCumLoss π₀ ℓ t ≤ selfConfidentCumLoss π₀ ℓ (t + 1) := by
  rw [selfConfidentCumLoss_succ, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hedgeWeight_nonneg π₀ ℓ _ t e) (hℓ t ht e).1

/-- Monotonicity of `selfConfidentCumLoss` over `{0, ..., T}` when losses lie in $[0, 1]$. -/
theorem selfConfidentCumLoss_mono_on [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) :
    selfConfidentCumLoss π₀ ℓ s ≤ selfConfidentCumLoss π₀ ℓ t := by
  induction hst with
  | refl => exact le_rfl
  | @step u hsu ih =>
    exact (ih (Nat.le_of_succ_le ht)).trans (selfConfidentCumLoss_le_succ π₀ hℓ ht)

/-- When losses lie in $[0, 1]$ up to horizon `T`, each single-round increment of
`selfConfidentCumLoss` is at most $1$. -/
theorem selfConfidentCumLoss_succ_sub_le_one [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {t : ℕ} (ht : t < T) :
    selfConfidentCumLoss π₀ ℓ (t + 1) - selfConfidentCumLoss π₀ ℓ t ≤ 1 := by
  rw [selfConfidentCumLoss_succ, add_sub_cancel_left]
  calc
    ∑ e : E, hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e * ℓ t e
      ≤ ∑ e : E, hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e * 1 :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left (hℓ t ht e).2 (hedgeWeight_nonneg π₀ ℓ _ t e)
    _ = 1 := by simp [sum_hedgeWeight_eq_one]

/-- The self-confident learning rate `timeVaryingHedgeRate` is always nonnegative. -/
theorem timeVaryingHedgeRate_nonneg [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    0 ≤ timeVaryingHedgeRate π₀ ℓ t :=
  le_min zero_le_one (Real.sqrt_nonneg _)

/-- The self-confident learning rate `timeVaryingHedgeRate` never exceeds $1$. -/
theorem timeVaryingHedgeRate_le_one [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    timeVaryingHedgeRate π₀ ℓ t ≤ 1 :=
  min_le_left 1 _

/-- Strict positivity of `timeVaryingHedgeRate π₀ ℓ t` when $|E| \ge 2$ and losses lie in $[0, 1]$
up to horizon `T` (`t ≤ T`). -/
theorem timeVaryingHedgeRate_pos [Fintype E] (π₀ : PMF E) (hE : 2 ≤ Fintype.card E)
    {ℓ : ℕ → E → ℝ} {T : ℕ} (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {t : ℕ} (ht : t ≤ T) :
    0 < timeVaryingHedgeRate π₀ ℓ t := by
  rw [timeVaryingHedgeRate_def, lt_min_iff]
  have hlog : 0 < Real.log (Fintype.card E) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card E))
  have hden : 0 < selfConfidentCumLoss π₀ ℓ t + 1 := by
    linarith [selfConfidentCumLoss_nonneg π₀ hℓ ht]
  exact ⟨ zero_lt_one, Real.sqrt_pos.mpr (div_pos hlog hden) ⟩

private lemma log_card_nonneg (E : Type*) [Fintype E] : 0 ≤ Real.log (Fintype.card E) := by
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- When losses lie in $[0, 1]$ up to horizon `T`, `timeVaryingHedgeRate π₀ ℓ` is nonincreasing
across each step `t < T`. -/
theorem timeVaryingHedgeRate_succ_le [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {t : ℕ} (ht : t < T) :
    timeVaryingHedgeRate π₀ ℓ (t + 1) ≤ timeVaryingHedgeRate π₀ ℓ t := by
  rw [timeVaryingHedgeRate_def, timeVaryingHedgeRate_def]
  refine min_le_min_left 1 (Real.sqrt_le_sqrt ?_)
  have hden_pos : 0 < selfConfidentCumLoss π₀ ℓ t + 1 := by
    linarith [selfConfidentCumLoss_nonneg π₀ hℓ ht.le]
  have hden_le : selfConfidentCumLoss π₀ ℓ t + 1 ≤ selfConfidentCumLoss π₀ ℓ (t + 1) + 1 := by
    linarith [selfConfidentCumLoss_le_succ π₀ hℓ ht]
  exact div_le_div_of_nonneg_left (log_card_nonneg E) hden_pos hden_le

/-- Antitone property of `timeVaryingHedgeRate π₀ ℓ` on `{0, ..., T}` when losses lie in
$[0, 1]$. -/
theorem timeVaryingHedgeRate_anti_on [Fintype E] (π₀ : PMF E) {ℓ : ℕ → E → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ e, ℓ s e ∈ Set.Icc 0 1) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) :
    timeVaryingHedgeRate π₀ ℓ t ≤ timeVaryingHedgeRate π₀ ℓ s := by
  induction hst with
  | refl => exact le_rfl
  | @step u hsu ih =>
    exact (timeVaryingHedgeRate_succ_le π₀ hℓ ht).trans (ih (Nat.le_of_succ_le ht))

end SelfConfidentForecaster

/-! ### Time-Varying Potential Inequality and First-Order Small-Loss Regret Bounds -/

section SmallLossRegret

variable {E : Type*}

private lemma exp_neg_le_quadratic {η : ℝ} (hη : 0 ≤ η) :
    Real.exp (-η) ≤ 1 - η + η ^ 2 / 2 := by
  have hpos : 0 < 1 + η + η ^ 2 / 2 := by positivity
  have hmul : Real.exp (-η) * (1 + η + η ^ 2 / 2) ≤ 1 := by
    calc
      Real.exp (-η) * (1 + η + η ^ 2 / 2) ≤ Real.exp (-η) * Real.exp η :=
        mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hη) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) = 1 + (η ^ 2) ^ 2 / 4 := by ring
  have hle : Real.exp (-η) * (1 + η + η ^ 2 / 2) ≤
      (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) := by
    nlinarith [sq_nonneg (η ^ 2)]
  exact le_of_mul_le_mul_right hle hpos

private lemma exp_neg_mul_le_bernoulli_quad {η x : ℝ} (hη : 0 ≤ η) (hx : x ∈ Set.Icc 0 1) :
    Real.exp (-η * x) ≤ 1 - η * x + (η ^ 2 / 2) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
    (sub_nonneg.mpr hx.2) hx.1 (by ring)
  have harg : (1 - x) • (0 : ℝ) + x • (-η) = -η * x := by simp [smul_eq_mul]; ring
  rw [harg, Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hquad := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hη) hx.1
  linarith

private noncomputable def hedgePotential [Fintype E] (L : E → ℝ) (η : ℝ) : ℝ :=
  -(1 / η) * Real.log ((Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * L e))

private lemma uniformExpAvg_pos [Fintype E] [Nonempty E] (L : E → ℝ) (η : ℝ) :
    0 < (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * L e) := by
  have hcard : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ e : E, Real.exp (-η * L e) :=
    Finset.sum_pos (fun e _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

private lemma hedgePotential_zero_round [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (η : ℝ) :
    hedgePotential (cumExpertLoss ℓ 0) η = 0 := by
  simp [hedgePotential, Finset.sum_const, nsmul_eq_mul]

private lemma hedgePotential_step [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) {t : ℕ}
    (ht : ∀ e, ℓ t e ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) :
    (∑ e : E, hedgeWeight (uniformPMF E) ℓ η t e * ℓ t e) -
        (η / 2) * (∑ e : E, hedgeWeight (uniformPMF E) ℓ η t e * ℓ t e) ≤
      hedgePotential (cumExpertLoss ℓ (t + 1)) η - hedgePotential (cumExpertLoss ℓ t) η := by
  set w : E → ℝ := hedgeWeight (uniformPMF E) ℓ η t
  set lhat : ℝ := ∑ e : E, w e * ℓ t e
  set S₀ : ℝ := (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * cumExpertLoss ℓ t e)
  set S₁ : ℝ := (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * cumExpertLoss ℓ (t + 1) e)
  have hS₀ : 0 < S₀ := uniformExpAvg_pos _ η
  have hS₁ : 0 < S₁ := uniformExpAvg_pos _ η
  have hcard : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw_eq : ∀ e : E, w e =
      Real.exp (-η * cumExpertLoss ℓ t e) / ∑ e' : E, Real.exp (-η * cumExpertLoss ℓ t e') := by
    intro e
    simp only [w, hedgeWeight_def, toReal_uniformPMF_apply, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (inv_ne_zero hcard)
  have hratio : S₁ / S₀ = ∑ e : E, w e * Real.exp (-η * ℓ t e) := by
    dsimp only [S₀, S₁]
    rw [mul_div_mul_left _ _ (inv_ne_zero hcard), Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hw_eq e, cumExpertLoss_succ, mul_add, Real.exp_add]
    ring
  have hmgf : ∑ e : E, w e * Real.exp (-η * ℓ t e) ≤ 1 - η * lhat + (η ^ 2 / 2) * lhat := by
    calc
      ∑ e : E, w e * Real.exp (-η * ℓ t e)
        ≤ ∑ e : E, w e * (1 - η * ℓ t e + (η ^ 2 / 2) * ℓ t e) :=
          Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (exp_neg_mul_le_bernoulli_quad hη.le (ht e))
              (hedgeWeight_nonneg _ ℓ η t e)
      _ = (∑ e : E, w e) - η * (∑ e : E, w e * ℓ t e) +
            (η ^ 2 / 2) * (∑ e : E, w e * ℓ t e) := by
          simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun e _ ↦ by ring
          · exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = 1 - η * lhat + (η ^ 2 / 2) * lhat := by
          rw [show ∑ e : E, w e = 1 from sum_hedgeWeight_eq_one _ ℓ η t]
  have hlog : Real.log (S₁ / S₀) ≤ -η * lhat + (η ^ 2 / 2) * lhat := by
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hS₁ hS₀)
    rw [hratio] at hlog1 ⊢
    linarith
  have hdiff : hedgePotential (cumExpertLoss ℓ (t + 1)) η - hedgePotential (cumExpertLoss ℓ t) η =
      -(1 / η) * Real.log (S₁ / S₀) := by
    dsimp only [hedgePotential]
    rw [Real.log_div hS₁.ne' hS₀.ne']
    ring
  rw [hdiff]
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hη.le))
  have hrhs : -(1 / η) * (-η * lhat + (η ^ 2 / 2) * lhat) = lhat - (η / 2) * lhat := by
    field_simp [hη.ne']; ring
  linarith

private lemma hedgePotential_anti [Fintype E] [Nonempty E] (L : E → ℝ) {η' η : ℝ}
    (hη' : 0 < η') (hlean : η' ≤ η) :
    hedgePotential L η ≤ hedgePotential L η' := by
  have hη : 0 < η := hη'.trans_le hlean
  have hp0 : 0 ≤ η' / η := div_nonneg hη'.le hη.le
  have hp1 : η' / η ≤ 1 := (div_le_one hη).mpr hlean
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hw_sum : ∑ _ : E, (Fintype.card E : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hjensen := (Real.concaveOn_rpow hp0 hp1).le_map_sum (t := Finset.univ)
    (w := fun _ : E ↦ (Fintype.card E : ℝ)⁻¹) (p := fun e ↦ Real.exp (-η * L e))
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) hw_sum (fun e _ ↦ (Real.exp_pos _).le)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hpow_eq : ∑ e : E, Real.exp (-η * L e) ^ (η' / η) = ∑ e : E, Real.exp (-η' * L e) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Real.exp_mul]
    congr 1
    field_simp [hη.ne']
  rw [hpow_eq] at hjensen
  have hS_η' : 0 < (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η' * L e) :=
    uniformExpAvg_pos L η'
  have hS_η : 0 < (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * L e) := uniformExpAvg_pos L η
  have hlog := Real.log_le_log hS_η' hjensen
  rw [Real.log_rpow hS_η] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hη'.le))
  dsimp only [hedgePotential]
  have hsimpl : -(1 / η') * (η' / η * Real.log ((Fintype.card E : ℝ)⁻¹ *
      ∑ e : E, Real.exp (-η * L e))) =
      -(1 / η) * Real.log ((Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * L e)) := by
    field_simp [hη'.ne', hη.ne']
  linarith

private lemma hedgePotential_le_expert [Fintype E] [Nonempty E] (L : E → ℝ) {η : ℝ} (hη : 0 < η)
    (e₀ : E) :
    hedgePotential L η ≤ L e₀ + Real.log (Fintype.card E) / η := by
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_le : Real.exp (-η * L e₀) ≤ ∑ e : E, Real.exp (-η * L e) :=
    Finset.single_le_sum (fun e _ ↦ (Real.exp_pos (-η * L e)).le) (Finset.mem_univ e₀)
  have hmul_le : (Fintype.card E : ℝ)⁻¹ * Real.exp (-η * L e₀) ≤
      (Fintype.card E : ℝ)⁻¹ * ∑ e : E, Real.exp (-η * L e) :=
    mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr hcard_pos.le)
  have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hcard_pos) (Real.exp_pos _)) hmul_le
  rw [Real.log_mul (inv_ne_zero hcard_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hη.le))
  dsimp only [hedgePotential]
  have hrhs : -(1 / η) * (-Real.log (Fintype.card E) + -η * L e₀) =
      L e₀ + Real.log (Fintype.card E) / η := by
    field_simp [hη.ne']; ring
  linarith

private lemma sum_step_le_hedgePotential [Fintype E] [Nonempty E] {ℓ : ℕ → E → ℝ} {η : ℕ → ℝ} :
    ∀ k : ℕ, (∀ t < k + 1, ∀ e, ℓ t e ∈ Set.Icc 0 1) → (∀ t < k + 1, 0 < η t) →
      (∀ t, t + 1 < k + 1 → η (t + 1) ≤ η t) →
      ∑ t ∈ Finset.range (k + 1),
          ((∑ e : E, hedgeWeight (uniformPMF E) ℓ (η t) t e * ℓ t e) -
            (η t / 2) * (∑ e : E, hedgeWeight (uniformPMF E) ℓ (η t) t e * ℓ t e)) ≤
        hedgePotential (cumExpertLoss ℓ (k + 1)) (η k)
  | 0, hℓ, hη_pos, _ => by
    rw [Finset.sum_range_one]
    have h0 := hedgePotential_step ℓ (hℓ 0 Nat.zero_lt_one) (hη_pos 0 Nat.zero_lt_one)
    rw [hedgePotential_zero_round] at h0
    linarith
  | k + 1, hℓ, hη_pos, hη_anti => by
    have ih := sum_step_le_hedgePotential k
      (fun t ht ↦ hℓ t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hη_pos t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hη_anti t (Nat.lt_succ_of_lt ht))
    have hshift := hedgePotential_anti (cumExpertLoss ℓ (k + 1))
      (hη_pos (k + 1) (Nat.lt_succ_self _)) (hη_anti k (Nat.lt_succ_self _))
    have hstep := hedgePotential_step ℓ (hℓ (k + 1) (Nat.lt_succ_self _))
      (hη_pos (k + 1) (Nat.lt_succ_self _))
    rw [Finset.sum_range_succ]
    linarith

/-- **Time-varying potential regret bound**: for any positive nonincreasing learning-rate schedule
$(\eta_t)_{t \in \mathbb{N}}$ over horizon $T \ge 1$ and losses in $[0, 1]$, the excess cumulative
loss of the uniform-prior exponentially weighted forecaster relative to any expert $e \in E$ is at
most $\frac{\log |E|}{\eta_{T - 1}} + \frac{1}{2} \sum_{t = 0}^{T - 1} \eta_t \widehat{\ell}_t$.
-/
theorem cumLearnerLoss_timeVaryingRate_uniformPMF_le [Fintype E] [Nonempty E] {T : ℕ}
    (hT : 1 ≤ T) {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc 0 1) {η : ℕ → ℝ}
    (hη_pos : ∀ t < T, 0 < η t) (hη_anti : ∀ t, t + 1 < T → η (t + 1) ≤ η t) (e : E) :
    cumLearnerLoss ℓ (fun t ↦ hedgeForecaster (uniformPMF E) ℓ (η t) t) T -
        cumExpertLoss ℓ T e ≤
      Real.log (Fintype.card E) / η (T - 1) +
        (1 / 2) * ∑ t ∈ Finset.range T,
          η t * ∑ e' : E, hedgeWeight (uniformPMF E) ℓ (η t) t e' * ℓ t e' := by
  rcases T with _ | k
  · omega
  rw [Nat.add_sub_cancel]
  have hpot := sum_step_le_hedgePotential k hℓ hη_pos hη_anti
  have hexp := hedgePotential_le_expert (cumExpertLoss ℓ (k + 1))
    (hη_pos k (Nat.lt_succ_self k)) e
  have hlhs : cumLearnerLoss ℓ (fun t ↦ hedgeForecaster (uniformPMF E) ℓ (η t) t) (k + 1) =
      ∑ t ∈ Finset.range (k + 1),
        ∑ e' : E, hedgeWeight (uniformPMF E) ℓ (η t) t e' * ℓ t e' := by
    rw [cumLearnerLoss_def]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [toReal_hedgeForecaster_apply]
  rw [Finset.sum_sub_distrib] at hpot
  have hhalf : ∑ t ∈ Finset.range (k + 1),
      (η t / 2) * (∑ e' : E, hedgeWeight (uniformPMF E) ℓ (η t) t e' * ℓ t e') =
      (1 / 2) * ∑ t ∈ Finset.range (k + 1),
        η t * ∑ e' : E, hedgeWeight (uniformPMF E) ℓ (η t) t e' * ℓ t e' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

private lemma half_sum_rate_mul_step_le [Fintype E] (π₀ : PMF E) {T : ℕ} {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc 0 1) :
    (1 / 2) * ∑ t ∈ Finset.range T,
        timeVaryingHedgeRate π₀ ℓ t *
          (∑ e : E, hedgeWeight π₀ ℓ (timeVaryingHedgeRate π₀ ℓ t) t e * ℓ t e) ≤
      Real.sqrt (selfConfidentCumLoss π₀ ℓ T * Real.log (Fintype.card E)) := by
  set Lhat : ℕ → ℝ := selfConfidentCumLoss π₀ ℓ
  set η : ℕ → ℝ := timeVaryingHedgeRate π₀ ℓ
  set B : ℝ := Real.log (Fintype.card E)
  have hB : 0 ≤ B := log_card_nonneg E
  have hterm : ∀ t < T,
      η t * (∑ e : E, hedgeWeight π₀ ℓ (η t) t e * ℓ t e) ≤
        Real.sqrt B * (2 * (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t))) := by
    intro t ht
    set lhat := ∑ e : E, hedgeWeight π₀ ℓ (η t) t e * ℓ t e
    have hL₀ : 0 ≤ Lhat t := selfConfidentCumLoss_nonneg π₀ hℓ ht.le
    have hlhat_nonneg : 0 ≤ lhat :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (hedgeWeight_nonneg π₀ ℓ _ t e) (hℓ t ht e).1
    have hlhat_le_one : lhat ≤ 1 := by
      have hsub := selfConfidentCumLoss_succ_sub_le_one π₀ hℓ ht
      rwa [selfConfidentCumLoss_succ, add_sub_cancel_left] at hsub
    have hL₁_eq : Lhat (t + 1) = Lhat t + lhat := selfConfidentCumLoss_succ π₀ ℓ t
    have hη_le : η t ≤ Real.sqrt B / Real.sqrt (Lhat t + 1) := by
      rw [← Real.sqrt_div hB]
      exact min_le_right 1 _
    have hdiv_le : lhat / Real.sqrt (Lhat t + 1) ≤
        2 * (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) := by
      rcases hlhat_nonneg.eq_or_lt with hl0 | hl_pos
      · rw [← hl0, hL₁_eq, ← hl0]; simp
      · have hL₁_pos : 0 < Lhat (t + 1) := by linarith
        have hsqrt_pos : 0 < Real.sqrt (Lhat (t + 1)) := Real.sqrt_pos.mpr hL₁_pos
        have hsqrt_le : Real.sqrt (Lhat (t + 1)) ≤ Real.sqrt (Lhat t + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        have hstep1 : lhat / Real.sqrt (Lhat t + 1) ≤ lhat / Real.sqrt (Lhat (t + 1)) :=
          div_le_div_of_nonneg_left hlhat_nonneg hsqrt_pos hsqrt_le
        have hdiff_sq : (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) *
            (Real.sqrt (Lhat (t + 1)) + Real.sqrt (Lhat t)) = lhat := by
          have hsq : (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) *
              (Real.sqrt (Lhat (t + 1)) + Real.sqrt (Lhat t)) =
              Real.sqrt (Lhat (t + 1)) ^ 2 - Real.sqrt (Lhat t) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt hL₁_pos.le, Real.sq_sqrt hL₀, hL₁_eq]
          ring
        have hsum_sqrt : Real.sqrt (Lhat (t + 1)) + Real.sqrt (Lhat t) ≤
            2 * Real.sqrt (Lhat (t + 1)) := by
          linarith [Real.sqrt_le_sqrt (by linarith : Lhat t ≤ Lhat (t + 1))]
        have hdiff_nonneg : 0 ≤ Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t) := by
          linarith [Real.sqrt_le_sqrt (by linarith : Lhat t ≤ Lhat (t + 1))]
        have hmul_le : lhat ≤
            2 * (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) * Real.sqrt (Lhat (t + 1)) := by
          calc
            lhat = (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) *
                (Real.sqrt (Lhat (t + 1)) + Real.sqrt (Lhat t)) := hdiff_sq.symm
            _ ≤ (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) *
                (2 * Real.sqrt (Lhat (t + 1))) :=
              mul_le_mul_of_nonneg_left hsum_sqrt hdiff_nonneg
            _ = 2 * (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t)) *
                Real.sqrt (Lhat (t + 1)) := by ring
        exact hstep1.trans ((div_le_iff₀ hsqrt_pos).mpr hmul_le)
    calc
      η t * lhat ≤ (Real.sqrt B / Real.sqrt (Lhat t + 1)) * lhat :=
        mul_le_mul_of_nonneg_right hη_le hlhat_nonneg
      _ = Real.sqrt B * (lhat / Real.sqrt (Lhat t + 1)) := by ring
      _ ≤ Real.sqrt B * (2 * (Real.sqrt (Lhat (t + 1)) - Real.sqrt (Lhat t))) :=
        mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg B)
  have hsum := Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun t ↦ Real.sqrt (Lhat t)) T] at hsum
  have hL0 : Real.sqrt (Lhat 0) = 0 := by simp [Lhat]
  rw [hL0, sub_zero] at hsum
  have hLT : 0 ≤ Lhat T := selfConfidentCumLoss_nonneg π₀ hℓ le_rfl
  calc
    (1 / 2) * ∑ t ∈ Finset.range T, η t * (∑ e : E, hedgeWeight π₀ ℓ (η t) t e * ℓ t e)
      ≤ (1 / 2) * (Real.sqrt B * (2 * Real.sqrt (Lhat T))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.sqrt (Lhat T) * Real.sqrt B := by ring
    _ = Real.sqrt (Lhat T * B) := (Real.sqrt_mul hLT B).symm

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hnonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * Real.sqrt a * Real.sqrt b := by ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma half_le_log_card [Fintype E] (hE : 2 ≤ Fintype.card E) :
    (1 / 2 : ℝ) ≤ Real.log (Fintype.card E) := by
  have hexp_neg := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hcard : (2 : ℝ) ≤ Fintype.card E := by exact_mod_cast hE
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) (hexp_half.trans hcard)
  rwa [Real.log_exp] at hlog

private lemma log_div_timeVaryingHedgeRate_le [Fintype E] (π₀ : PMF E) (hE : 2 ≤ Fintype.card E)
    {k : ℕ} {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < k + 1, ∀ e, ℓ t e ∈ Set.Icc 0 1) :
    Real.log (Fintype.card E) / timeVaryingHedgeRate π₀ ℓ k ≤
      3 * Real.log (Fintype.card E) +
        Real.sqrt (selfConfidentCumLoss π₀ ℓ (k + 1) * Real.log (Fintype.card E)) := by
  set B : ℝ := Real.log (Fintype.card E)
  set Lhat : ℕ → ℝ := selfConfidentCumLoss π₀ ℓ
  have hB_half : (1 / 2 : ℝ) ≤ B := half_le_log_card hE
  have hB_pos : 0 < B := by linarith
  have hLk_nonneg : 0 ≤ Lhat k := selfConfidentCumLoss_nonneg π₀ hℓ (Nat.le_succ k)
  have hLk1_nonneg : 0 ≤ Lhat (k + 1) := selfConfidentCumLoss_nonneg π₀ hℓ le_rfl
  have hLk_le : Lhat k ≤ Lhat (k + 1) := selfConfidentCumLoss_le_succ π₀ hℓ (Nat.lt_succ_self k)
  have hstep1 : B / timeVaryingHedgeRate π₀ ℓ k ≤ B + Real.sqrt ((Lhat (k + 1) + 1) * B) := by
    rw [timeVaryingHedgeRate_def]
    rcases le_total 1 (Real.sqrt (B / (Lhat k + 1))) with hmin | hmin
    · rw [min_eq_left hmin, div_one]
      linarith [Real.sqrt_nonneg ((Lhat (k + 1) + 1) * B)]
    · rw [min_eq_right hmin, Real.sqrt_div hB_pos.le]
      have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have hsqrtD_pos : 0 < Real.sqrt (Lhat k + 1) := Real.sqrt_pos.mpr (by linarith)
      have hdiv_eq : B / (Real.sqrt B / Real.sqrt (Lhat k + 1)) =
          Real.sqrt ((Lhat k + 1) * B) := by
        have hB_sq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB_pos.le).symm
        calc
          B / (Real.sqrt B / Real.sqrt (Lhat k + 1))
            = (Real.sqrt B * Real.sqrt B) * Real.sqrt (Lhat k + 1) / Real.sqrt B := by
              rw [← hB_sq, div_div_eq_mul_div]
          _ = Real.sqrt (Lhat k + 1) * Real.sqrt B := by field_simp [hsqrtB_pos.ne']
          _ = Real.sqrt ((Lhat k + 1) * B) := (Real.sqrt_mul (by linarith) B).symm
      rw [hdiv_eq]
      have hmono : Real.sqrt ((Lhat k + 1) * B) ≤ Real.sqrt ((Lhat (k + 1) + 1) * B) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hB_pos.le)
      linarith
  have hsqrtB_le : Real.sqrt B ≤ 2 * B := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * B)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsplit : Real.sqrt ((Lhat (k + 1) + 1) * B) ≤ Real.sqrt (Lhat (k + 1) * B) + 2 * B := by
    rw [show (Lhat (k + 1) + 1) * B = Lhat (k + 1) * B + B by ring]
    exact (sqrt_add_le_sqrt_add_sqrt (mul_nonneg hLk1_nonneg hB_pos.le) hB_pos.le).trans
      (by linarith)
  linarith

private lemma regret_quadratic_solve {Lhat Lstar B : ℝ} (hLhat : 0 ≤ Lhat) (hLstar : 0 ≤ Lstar)
    (hB : 0 ≤ B) (hreg : Lhat - Lstar ≤ 3 * B + 2 * Real.sqrt (Lhat * B)) :
    Lhat - Lstar ≤ 2 * Real.sqrt (Lstar * B) + 9 * B := by
  set R : ℝ := Lhat - Lstar
  rcases lt_or_ge R (3 * B) with hlt | hge
  · linarith [Real.sqrt_nonneg (Lstar * B)]
  · have hsub_nonneg : 0 ≤ R - 3 * B := by linarith
    have hsub_le : R - 3 * B ≤ 2 * Real.sqrt (Lhat * B) := by linarith
    have hsq1 : (R - 3 * B) ^ 2 ≤ (2 * Real.sqrt (Lhat * B)) ^ 2 :=
      pow_le_pow_left₀ hsub_nonneg hsub_le 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hLhat hB)] at hsq1
    have hLhat_eq : Lhat = Lstar + R := by dsimp only [R]; ring
    rw [hLhat_eq] at hsq1
    have hcomp_sq : (R - 5 * B) ^ 2 ≤ 4 * Lstar * B + 16 * B ^ 2 := by nlinarith
    set M : ℝ := 2 * Real.sqrt (Lstar * B) + 4 * B
    have hM_nonneg : 0 ≤ M := by positivity
    have hM_sq : 4 * Lstar * B + 16 * B ^ 2 ≤ M ^ 2 := by
      have hexp : M ^ 2 = 4 * Real.sqrt (Lstar * B) ^ 2 +
          16 * Real.sqrt (Lstar * B) * B + 16 * B ^ 2 := by dsimp only [M]; ring
      rw [hexp, Real.sq_sqrt (mul_nonneg hLstar hB)]
      linarith [mul_nonneg (Real.sqrt_nonneg (Lstar * B)) hB]
    have hsq_le : (R - 5 * B) ^ 2 ≤ M ^ 2 := hcomp_sq.trans hM_sq
    have hle_M : R - 5 * B ≤ M := by
      by_contra hgt
      push Not at hgt
      have hlt_sq : M ^ 2 < (R - 5 * B) ^ 2 := by nlinarith
      linarith
    dsimp only [R, M] at hle_M ⊢
    linarith

/-- **First-order small-loss external regret bound for self-confident Hedge**: for any finite
nonempty expert set $E$, horizon $T \in \mathbb{N}$, and $[0, 1]$-valued loss sequence $\ell$, the
external regret of `timeVaryingHedgeForecaster (uniformPMF E) ℓ` is at most
$2\sqrt{L_T^* \log |E|} + 9 \log |E|$, where $L_T^* = \min_{e \in E} L_T(e)$. -/
theorem externalRegret_timeVaryingHedgeForecaster_uniformPMF_le [Fintype E] [Nonempty E] {T : ℕ}
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc 0 1) :
    externalRegret ℓ (timeVaryingHedgeForecaster (uniformPMF E) ℓ) T ≤
      2 * Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) *
        Real.log (Fintype.card E)) + 9 * Real.log (Fintype.card E) := by
  rcases T with _ | k
  · simp only [externalRegret_zero]
    have hB : 0 ≤ Real.log (Fintype.card E) := log_card_nonneg E
    positivity
  · have hcard_pos : 1 ≤ Fintype.card E := Fintype.card_pos
    rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard_gt1
    · have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
      obtain ⟨e₀⟩ := ‹Nonempty E›
      have huniv : (Finset.univ : Finset E) = {e₀} := by
        ext e; simp [Subsingleton.elim e e₀]
      rw [externalRegret_le_iff]
      intro e
      rw [Subsingleton.elim e e₀, ← hcard1]
      simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, add_zero]
      have hcum : cumLearnerLoss ℓ (timeVaryingHedgeForecaster (uniformPMF E) ℓ) (k + 1) =
          cumExpertLoss ℓ (k + 1) e₀ := by
        rw [cumLearnerLoss_def, cumExpertLoss_def]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [huniv, Finset.sum_singleton, toReal_timeVaryingHedgeForecaster_apply]
        have hw1 := sum_hedgeWeight_eq_one (uniformPMF E) ℓ
          (timeVaryingHedgeRate (uniformPMF E) ℓ t) t
        rw [huniv, Finset.sum_singleton] at hw1
        rw [hw1, one_mul]
      linarith
    · have hE : 2 ≤ Fintype.card E := hcard_gt1
      obtain ⟨e_star, he_star⟩ :=
        exists_expert_externalRegret_eq ℓ (timeVaryingHedgeForecaster (uniformPMF E) ℓ) (k + 1)
      have he_inf : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ (k + 1)) =
          cumExpertLoss ℓ (k + 1) e_star := by
        rw [externalRegret_def] at he_star
        linarith
      rw [he_star, he_inf, cumLearnerLoss_timeVaryingHedgeForecaster_eq]
      have hpot := cumLearnerLoss_timeVaryingRate_uniformPMF_le (by omega : 1 ≤ k + 1) hℓ
        (fun t ht ↦ timeVaryingHedgeRate_pos (uniformPMF E) hE hℓ ht.le)
        (fun t ht ↦ timeVaryingHedgeRate_succ_le (uniformPMF E) hℓ (Nat.lt_of_succ_lt ht)) e_star
      rw [Nat.add_sub_cancel] at hpot
      have heq_fore : (fun t ↦ hedgeForecaster (uniformPMF E) ℓ
          (timeVaryingHedgeRate (uniformPMF E) ℓ t) t) =
          timeVaryingHedgeForecaster (uniformPMF E) ℓ := by
        ext t e; rw [timeVaryingHedgeForecaster_def]
      rw [heq_fore, cumLearnerLoss_timeVaryingHedgeForecaster_eq] at hpot
      have hstepC := half_sum_rate_mul_step_le (uniformPMF E) hℓ
      have hstepD := log_div_timeVaryingHedgeRate_le (uniformPMF E) hE hℓ
      have hcomb : selfConfidentCumLoss (uniformPMF E) ℓ (k + 1) -
          cumExpertLoss ℓ (k + 1) e_star ≤
          3 * Real.log (Fintype.card E) +
            2 * Real.sqrt (selfConfidentCumLoss (uniformPMF E) ℓ (k + 1) *
              Real.log (Fintype.card E)) := by linarith
      have hLstar_nonneg : 0 ≤ cumExpertLoss ℓ (k + 1) e_star := by
        rw [cumExpertLoss_def]
        exact Finset.sum_nonneg fun t ht ↦ (hℓ t (Finset.mem_range.mp ht) e_star).1
      exact regret_quadratic_solve
        (selfConfidentCumLoss_nonneg (uniformPMF E) hℓ le_rfl)
        hLstar_nonneg (log_card_nonneg E) hcomb

/-- Weakened classical $2\sqrt{2 L_T^* \log |E|} + 9 \log |E|$ form of the self-confident
time-varying Hedge external regret bound. -/
theorem externalRegret_timeVaryingHedgeForecaster_le_two_sqrt_two [Fintype E] [Nonempty E] {T : ℕ}
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc 0 1) :
    externalRegret ℓ (timeVaryingHedgeForecaster (uniformPMF E) ℓ) T ≤
      2 * Real.sqrt (2 * Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) *
        Real.log (Fintype.card E)) + 9 * Real.log (Fintype.card E) := by
  have hmain := externalRegret_timeVaryingHedgeForecaster_uniformPMF_le hℓ
  have hLstar_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) := by
    rw [Finset.le_inf'_iff]
    intro e _
    rw [cumExpertLoss_def]
    exact Finset.sum_nonneg fun t ht ↦ (hℓ t (Finset.mem_range.mp ht) e).1
  have hB_nonneg : 0 ≤ Real.log (Fintype.card E) := log_card_nonneg E
  have hsqrt : Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) *
      Real.log (Fintype.card E)) ≤
      Real.sqrt (2 * Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) *
        Real.log (Fintype.card E)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- **Horizon-free realizable regret bound**: whenever some expert $e_0 \in E$ incurs zero
cumulative loss over horizon $T$ (`cumExpertLoss ℓ T e₀ = 0`), the external regret of
`timeVaryingHedgeForecaster (uniformPMF E) ℓ` is bounded by $9 \log |E|$ uniformly in $T$. -/
theorem externalRegret_timeVaryingHedgeForecaster_of_zero_loss_le [Fintype E] [Nonempty E] {T : ℕ}
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc 0 1) {e₀ : E}
    (he₀ : cumExpertLoss ℓ T e₀ = 0) :
    externalRegret ℓ (timeVaryingHedgeForecaster (uniformPMF E) ℓ) T ≤
      9 * Real.log (Fintype.card E) := by
  have hmain := externalRegret_timeVaryingHedgeForecaster_uniformPMF_le hℓ
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) ≤ 0 :=
    he₀ ▸ Finset.inf'_le (cumExpertLoss ℓ T) (Finset.mem_univ e₀)
  have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) := by
    rw [Finset.le_inf'_iff]
    intro e _
    rw [cumExpertLoss_def]
    exact Finset.sum_nonneg fun t ht ↦ (hℓ t (Finset.mem_range.mp ht) e).1
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) = 0 :=
    le_antisymm hinf_le hinf_nonneg
  rw [hinf_eq, zero_mul, Real.sqrt_zero, mul_zero, zero_add] at hmain
  exact hmain

/-- **Concrete two-expert zero-loss witness on `Fin 2`**: under the deterministic loss stream
assigning loss $0$ to expert $0$ and loss $1$ to expert $1$ at every round, expert $1$ incurs
cumulative loss $T$, external regret is at least $1/2$ for every $T \ge 1$, and yet external
regret remains uniformly bounded by $9 \log 2$ across all horizons $T \in \mathbb{N}$. -/
theorem externalRegret_timeVaryingHedgeForecaster_fin2_zero_loss :
    let ℓ : ℕ → Fin 2 → ℝ := fun _ e ↦ if e = 0 then 0 else 1
    (∀ t e, ℓ t e ∈ Set.Icc 0 1) ∧
      (∀ T : ℕ, cumExpertLoss ℓ T 0 = 0 ∧ cumExpertLoss ℓ T 1 = T) ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / 2 : ℝ) ≤ externalRegret ℓ (timeVaryingHedgeForecaster (uniformPMF (Fin 2)) ℓ) T) ∧
      (∀ T : ℕ,
        externalRegret ℓ (timeVaryingHedgeForecaster (uniformPMF (Fin 2)) ℓ) T ≤
          9 * Real.log 2) := by
  intro ℓ
  have hℓ : ∀ t e, ℓ t e ∈ Set.Icc 0 1 := by
    intro t e; fin_cases e <;> simp [ℓ]
  have hcum0 : ∀ T : ℕ, cumExpertLoss ℓ T 0 = 0 := fun T ↦ by simp [cumExpertLoss_def, ℓ]
  have hcum1 : ∀ T : ℕ, cumExpertLoss ℓ T 1 = T := fun T ↦ by simp [cumExpertLoss_def, ℓ]
  refine ⟨hℓ, fun T ↦ ⟨hcum0 T, hcum1 T⟩, ?_, ?_⟩
  · intro T hT
    have hinf : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T) = 0 := by
      refine le_antisymm (hcum0 T ▸ Finset.inf'_le (cumExpertLoss ℓ T) (Finset.mem_univ 0)) ?_
      rw [Finset.le_inf'_iff]
      intro e _; fin_cases e <;> simp [hcum0, hcum1]
    rw [externalRegret_def, hinf, sub_zero, cumLearnerLoss_timeVaryingHedgeForecaster_eq]
    have h1 : selfConfidentCumLoss (uniformPMF (Fin 2)) ℓ 1 = 1 / 2 := by
      rw [selfConfidentCumLoss_succ, selfConfidentCumLoss_zero, zero_add, Fin.sum_univ_two]
      simp [ℓ, hedgeWeight_zero_round]
    have hmono := selfConfidentCumLoss_mono_on (uniformPMF (Fin 2))
      (fun s _ e ↦ hℓ s e) hT le_rfl
    linarith
  · intro T
    have hbound := externalRegret_timeVaryingHedgeForecaster_of_zero_loss_le
      (fun t _ e ↦ hℓ t e) (hcum0 T)
    simpa using hbound

end SmallLossRegret

end ProbabilityTheory
