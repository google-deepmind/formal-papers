module

public import PaperLib.Probability.Decision.OnlineRegret.Hedge

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Anytime (Decreasing-Rate) Exponentially Weighted Forecasters

This module develops scheduled (time-varying) exponentially weighted (Hedge) forecasters, the
Jensen/power-mean potential monotonicity inequality for exponential weights, relative-entropy and
external regret bounds for general nonincreasing learning-rate schedules, and the anytime
$\eta_t = \frac{\sqrt{\log |E|}}{B \sqrt{t + 1}}$ Hedge regret bounds for bounded and symmetric
losses.

## Main declarations

- `ProbabilityTheory.anytimeHedgeRate`, `ProbabilityTheory.anytimeHedgeRate_def`,
  `ProbabilityTheory.anytimeHedgeRate_pos`, `ProbabilityTheory.anytimeHedgeRate_antitone`:
  horizon-free $O((t + 1)^{-1/2})$ anytime Hedge learning-rate schedule and its positivity and
  monotonicity.
- `ProbabilityTheory.scheduledHedgeForecaster`,
  `ProbabilityTheory.scheduledHedgeForecaster_def`,
  `ProbabilityTheory.scheduledHedgeForecaster_apply`,
  `ProbabilityTheory.toReal_scheduledHedgeForecaster_apply`,
  `ProbabilityTheory.scheduledHedgeForecaster_zero_round`: exponentially weighted forecaster with
  a round-dependent learning-rate schedule $\eta : \mathbb{N} \to \mathbb{R}$.
- `ProbabilityTheory.inv_mul_log_sum_exp_le_of_le`: Jensen/power-mean monotonicity of the scaled
  log-partition potential $\eta \mapsto \eta^{-1} \log \sum_e \pi_0(e) e^{-\eta L(e)}$.
- `ProbabilityTheory.cumLearnerLoss_scheduledHedgeForecaster_sub_le`,
  `ProbabilityTheory.externalRegret_scheduledHedgeForecaster_uniformPMF_le`: general
  nonincreasing-rate relative-entropy and uniform-prior external regret bounds.
- `ProbabilityTheory.sum_range_inv_sqrt_add_one_le`,
  `ProbabilityTheory.externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le_of_mem_Icc`,
  `ProbabilityTheory.externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le`,
  `ProbabilityTheory.cumLearnerLoss_div_le_cumExpertLoss_div_add_anytimeHedgeRate`: discrete
  square-root sum bound and anytime $O(\sqrt{T \log |E|})$ / $O(\sqrt{\log |E| / T})$ regret bounds.

## References

* Xilin Zhang, Wang Chi Cheung, *Online Resource Allocation for Reusable Resources*,
  arXiv:2212.02855 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace ProbabilityTheory

/-! ### Anytime Learning-Rate Schedule and Scheduled Hedge Forecasters -/

section AnytimeSchedule

/-- Anytime learning rate $\eta_t = \frac{\sqrt{\log N}}{B \sqrt{t + 1}}$ at round
$t \in \mathbb{N}$ for exponentially weighted forecasters on $N$ experts with scale $B > 0$. -/
noncomputable def anytimeHedgeRate (numExperts : ℕ) (B : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (Real.log numExperts) / (B * Real.sqrt ((t : ℝ) + 1))

/-- Definitional unfolding of `ProbabilityTheory.anytimeHedgeRate`. -/
lemma anytimeHedgeRate_def (numExperts : ℕ) (B : ℝ) (t : ℕ) :
    anytimeHedgeRate numExperts B t =
      Real.sqrt (Real.log numExperts) / (B * Real.sqrt ((t : ℝ) + 1)) := by rfl

/-- Strict positivity of `ProbabilityTheory.anytimeHedgeRate` when $N \ge 2$ and $B > 0$. -/
theorem anytimeHedgeRate_pos {numExperts : ℕ} {B : ℝ} (hN : 2 ≤ numExperts) (hB : 0 < B)
    (t : ℕ) : 0 < anytimeHedgeRate numExperts B t := by
  rw [anytimeHedgeRate_def]
  have hlog : 0 < Real.log numExperts :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < numExperts))
  exact div_pos (Real.sqrt_pos.mpr hlog) (by positivity)

/-- Monotonicity (antitonicity in round index $t$) of `ProbabilityTheory.anytimeHedgeRate` when
$N \ge 1$ and $B > 0$. -/
theorem anytimeHedgeRate_antitone {numExperts : ℕ} {B : ℝ} (hN : 1 ≤ numExperts)
    (hB : 0 < B) : Antitone (anytimeHedgeRate numExperts B) := by
  intro s t hst
  rw [anytimeHedgeRate_def, anytimeHedgeRate_def]
  rcases eq_or_lt_of_le hN with rfl | hN1
  · simp
  · have hnum : 0 ≤ Real.sqrt (Real.log numExperts) :=
      (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hN1))).le
    have hden_pos : 0 < B * Real.sqrt ((s : ℝ) + 1) := by positivity
    have hden_le : B * Real.sqrt ((s : ℝ) + 1) ≤ B * Real.sqrt ((t : ℝ) + 1) := by gcongr
    exact div_le_div_of_nonneg_left hnum hden_pos hden_le

end AnytimeSchedule

section ScheduledForecaster

variable {E : Type*}

/-- Scheduled exponentially weighted (Hedge) forecaster $\mathbb{N} \to \mathrm{PMF}\,E$ with
initial prior $\pi_0 : \mathrm{PMF}\,E$ and time-varying learning-rate schedule
$\eta : \mathbb{N} \to \mathbb{R}$, using rate $\eta_t$ at round $t$. -/
noncomputable def scheduledHedgeForecaster [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℕ → ℝ) (t : ℕ) : PMF E :=
  hedgeForecaster π₀ ℓ (η t) t

/-- Definitional unfolding of `ProbabilityTheory.scheduledHedgeForecaster`. -/
lemma scheduledHedgeForecaster_def [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℕ → ℝ) (t : ℕ) :
    scheduledHedgeForecaster π₀ ℓ η t = hedgeForecaster π₀ ℓ (η t) t := by rfl

/-- Evaluation formula for `ProbabilityTheory.scheduledHedgeForecaster` at an expert `e : E`. -/
@[simp, grind =]
lemma scheduledHedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℕ → ℝ) (t : ℕ) (e : E) :
    scheduledHedgeForecaster π₀ ℓ η t e = ENNReal.ofReal (hedgeWeight π₀ ℓ (η t) t e) := by
  rw [scheduledHedgeForecaster_def, hedgeForecaster_apply]

/-- Converting `scheduledHedgeForecaster π₀ ℓ η t e` to `ℝ` recovers
`hedgeWeight π₀ ℓ (η t) t e`. -/
@[grind =]
lemma toReal_scheduledHedgeForecaster_apply [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℕ → ℝ) (t : ℕ) (e : E) :
    (scheduledHedgeForecaster π₀ ℓ η t e).toReal = hedgeWeight π₀ ℓ (η t) t e := by
  rw [scheduledHedgeForecaster_def, toReal_hedgeForecaster_apply]

/-- At round $0$, `scheduledHedgeForecaster π₀ ℓ η 0` equals the initial prior `π₀`. -/
@[simp]
lemma scheduledHedgeForecaster_zero_round [Fintype E] (π₀ : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℕ → ℝ) :
    scheduledHedgeForecaster π₀ ℓ η 0 = π₀ := by
  rw [scheduledHedgeForecaster_def, hedgeForecaster_zero_round]

end ScheduledForecaster

/-! ### Potential Monotonicity and Decreasing-Rate Hedge Regret Bounds -/

section AnytimeHedgeRegret

variable {E : Type*}

private lemma sum_toReal_mul_exp_pos [Fintype E] (π₀ : PMF E) (f : E → ℝ) :
    0 < ∑ e : E, (π₀ e).toReal * Real.exp (f e) := by
  obtain ⟨e₀, he₀⟩ := π₀.support_nonempty
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff π₀ e₀).mp he₀) (π₀.apply_ne_top e₀))
      (Real.exp_pos _)⟩

private lemma pmf_log_sum_exp_le [Fintype E] (p : PMF E) {a b : ℝ} (hab : a ≤ b)
    (g : E → ℝ) (hg : ∀ e, g e ∈ Set.Icc a b) (s : ℝ) :
    Real.log (∑ e : E, (p e).toReal * Real.exp (s * g e)) ≤
      s * (∑ e : E, (p e).toReal * g e) + s ^ 2 * (b - a) ^ 2 / 8 := by
  let _ : MeasurableSpace E := ⊤
  have hms : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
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
  have hpos : 0 < ∑ e : E, (p e).toReal * Real.exp (s * g e) :=
    sum_toReal_mul_exp_pos p (fun e ↦ s * g e)
  have hlog := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) hmgf
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hba : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * s ^ 2 / 2 = s ^ 2 * (b - a) ^ 2 / 8 := by
    push_cast; rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]; ring
  linarith

private lemma gibbs_le_hedge_log_partition [Fintype E] (π₀ q : PMF E) (ℓ : ℕ → E → ℝ)
    (η : ℝ) (T : ℕ) (hq : ∀ e, 0 < (q e).toReal → 0 < (π₀ e).toReal) :
    -(∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) -
        η * (∑ e : E, (q e).toReal * cumExpertLoss ℓ T e) ≤
      Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ T e)) := by
  set Z := ∑ e : E, (π₀ e).toReal * Real.exp (-η * cumExpertLoss ℓ T e)
  have hZ_pos : 0 < Z := sum_toReal_mul_exp_pos π₀ (fun e ↦ -η * cumExpertLoss ℓ T e)
  have hterm : ∀ e : E, (q e).toReal - hedgeWeight π₀ ℓ η T e ≤
      (q e).toReal *
        (Real.log ((q e).toReal / (π₀ e).toReal) + η * cumExpertLoss ℓ T e + Real.log Z) := by
    intro e
    rcases (ENNReal.toReal_nonneg : 0 ≤ (q e).toReal).eq_or_lt with hqe0 | hqe_pos
    · rw [← hqe0]; linarith [hedgeWeight_nonneg π₀ ℓ η T e]
    · have hπ_pos : 0 < (π₀ e).toReal := hq e hqe_pos
      have hw_pos : 0 < hedgeWeight π₀ ℓ η T e := by
        rw [hedgeWeight_def]
        exact div_pos (mul_pos hπ_pos (Real.exp_pos _)) hZ_pos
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

/-- **Potential monotonicity for exponential weights (power-mean / Jensen's inequality)**: for any
initial prior $\pi_0 : \mathrm{PMF}\,E$, function $L : E \to \mathbb{R}$, and learning rates
$0 < \eta_1 \le \eta_0$,
$$\eta_1^{-1} \log \sum_{e \in E} \pi_0(e)\,e^{-\eta_1 L(e)} \le
  \eta_0^{-1} \log \sum_{e \in E} \pi_0(e)\,e^{-\eta_0 L(e)}.$$ -/
theorem inv_mul_log_sum_exp_le_of_le [Fintype E] (π₀ : PMF E) (L : E → ℝ)
    {η₁ η₀ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₀) :
    η₁⁻¹ * Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η₁ * L e)) ≤
      η₀⁻¹ * Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η₀ * L e)) := by
  have hη₀ : 0 < η₀ := hη₁.trans_le hle
  have hr : 1 ≤ η₀ / η₁ := (le_div_iff₀ hη₁).mpr (by linarith)
  have hjensen := (convexOn_rpow hr).map_sum_le
    (t := Finset.univ) (w := fun e : E ↦ (π₀ e).toReal)
    (p := fun e : E ↦ Real.exp (-η₁ * L e))
    (fun _ _ ↦ ENNReal.toReal_nonneg) π₀.sum_toReal_eq_one (fun _ _ ↦ (Real.exp_pos _).le)
  have hjensen' : (∑ e : E, (π₀ e).toReal * Real.exp (-η₁ * L e)) ^ (η₀ / η₁) ≤
      ∑ e : E, (π₀ e).toReal * Real.exp (-η₀ * L e) := by
    simpa only [smul_eq_mul, ← Real.exp_mul,
      show ∀ e : E, (-η₁ * L e) * (η₀ / η₁) = -η₀ * L e from
        fun e ↦ by field_simp [hη₁.ne']] using hjensen
  have hS₁ : 0 < ∑ e : E, (π₀ e).toReal * Real.exp (-η₁ * L e) :=
    sum_toReal_mul_exp_pos π₀ (fun e ↦ -η₁ * L e)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hS₁ _) hjensen'
  rw [Real.log_rpow hS₁] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hη₀).le
  have hleft : η₀⁻¹ * (η₀ / η₁ * Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η₁ * L e))) =
      η₁⁻¹ * Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η₁ * L e)) := by
    field_simp [hη₀.ne']
  linarith

/-- **Relative-entropy regret bound for decreasing-rate Hedge forecasters**: for horizon $T \ge 1$,
losses bounded in $[a, b]$ over rounds $t < T$, a positive nonincreasing learning-rate schedule
$\eta : \mathbb{N} \to \mathbb{R}$ on $\{0, \dots, T - 1\}$, and any comparator
$q : \mathrm{PMF}\,E$ supported inside the support of $\pi_0$, cumulative scheduled Hedge learner
loss exceeds comparator loss by at most
$\eta_{T - 1}^{-1} \sum_e q(e) \log(q(e) / \pi_0(e)) + \frac{(b - a)^2}{8} \sum_{t < T} \eta_t$. -/
theorem cumLearnerLoss_scheduledHedgeForecaster_sub_le [Fintype E] (π₀ : PMF E) {T : ℕ}
    (hT : 1 ≤ T) {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) {η : ℕ → ℝ} (hη_pos : ∀ t < T, 0 < η t)
    (hη_anti : ∀ t, t + 1 < T → η (t + 1) ≤ η t) (q : PMF E)
    (hq : ∀ e, 0 < (q e).toReal → 0 < (π₀ e).toReal) :
    cumLearnerLoss ℓ (scheduledHedgeForecaster π₀ ℓ η) T -
        ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e ≤
      (η (T - 1))⁻¹ * (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) +
        ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, η t := by
  let η' : ℕ → ℝ := fun t ↦ η (min t (T - 1))
  have hη'_pos : ∀ t ≤ T, 0 < η' t := fun t _ ↦ hη_pos (min t (T - 1)) (by omega)
  have hη'_step : ∀ t < T, η' (t + 1) ≤ η' t := by
    intro t ht
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with ht1 | ht1
    · have h1 : min (t + 1) (T - 1) = t + 1 := Nat.min_eq_left (by omega)
      have h2 : min t (T - 1) = t := Nat.min_eq_left (by omega)
      simpa [η', h1, h2] using hη_anti t ht1
    · have h1 : min (t + 1) (T - 1) = T - 1 := Nat.min_eq_right (by omega)
      have h2 : min t (T - 1) = T - 1 := Nat.min_eq_right (by omega)
      simp [η', h1, h2]
  let Φ : ℕ → ℝ := fun t ↦
    (η' t)⁻¹ * Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η' t * cumExpertLoss ℓ t e))
  have hΦ0 : Φ 0 = 0 := by simp [Φ, π₀.sum_toReal_eq_one]
  have hstep : ∀ t < T, Φ (t + 1) - Φ t ≤
      -(∑ e : E, (scheduledHedgeForecaster π₀ ℓ η t e).toReal * ℓ t e) +
        ((b - a) ^ 2 / 8) * η t := by
    intro t ht
    have hηt_eq : η' t = η t := by simp [η', Nat.min_eq_left (by omega : t ≤ T - 1)]
    have hηt_pos : 0 < η t := hη_pos t ht
    have hmono : Φ (t + 1) ≤ (η t)⁻¹ *
        Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ (t + 1) e)) := by
      simpa [Φ, hηt_eq] using inv_mul_log_sum_exp_le_of_le π₀ (cumExpertLoss ℓ (t + 1))
        (hη'_pos (t + 1) (by omega)) (hηt_eq ▸ hη'_step t ht)
    have hratio : (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ (t + 1) e)) /
        (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ t e)) =
        ∑ e : E, (scheduledHedgeForecaster π₀ ℓ η t e).toReal * Real.exp (-η t * ℓ t e) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [toReal_scheduledHedgeForecaster_apply, hedgeWeight_def, cumExpertLoss_succ, mul_add,
        Real.exp_add]
      ring
    have hdiff : Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ (t + 1) e)) -
        Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ t e)) =
        Real.log (∑ e : E,
          (scheduledHedgeForecaster π₀ ℓ η t e).toReal * Real.exp (-η t * ℓ t e)) := by
      rw [← hratio, Real.log_div
        (sum_toReal_mul_exp_pos π₀ (fun e ↦ -η t * cumExpertLoss ℓ (t + 1) e)).ne'
        (sum_toReal_mul_exp_pos π₀ (fun e ↦ -η t * cumExpertLoss ℓ t e)).ne']
    have hcgf := pmf_log_sum_exp_le (scheduledHedgeForecaster π₀ ℓ η t) hab (ℓ t) (hℓ t ht)
      (-η t)
    rw [neg_sq, ← hdiff] at hcgf
    have hdiv := mul_le_mul_of_nonneg_left hcgf (inv_pos.mpr hηt_pos).le
    have hleft : (η t)⁻¹ * (Real.log (∑ e : E,
        (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ (t + 1) e)) -
        Real.log (∑ e : E, (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ t e))) =
        (η t)⁻¹ * Real.log (∑ e : E,
          (π₀ e).toReal * Real.exp (-η t * cumExpertLoss ℓ (t + 1) e)) - Φ t := by
      dsimp only [Φ]; rw [hηt_eq]; ring
    have hright : (η t)⁻¹ * (-η t * (∑ e : E,
        (scheduledHedgeForecaster π₀ ℓ η t e).toReal * ℓ t e) +
        (η t) ^ 2 * (b - a) ^ 2 / 8) =
        -(∑ e : E, (scheduledHedgeForecaster π₀ ℓ η t e).toReal * ℓ t e) +
          ((b - a) ^ 2 / 8) * η t := by
      field_simp [hηt_pos.ne']
    linarith
  have htel : Φ T - Φ 0 = ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) :=
    (Finset.sum_range_sub Φ T).symm
  have hsum_le := Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← cumLearnerLoss_def]
    at hsum_le
  have hηT_eq : η' T = η (T - 1) := by simp [η']
  have hup : (η (T - 1))⁻¹ * Real.log (∑ e : E,
      (π₀ e).toReal * Real.exp (-η (T - 1) * cumExpertLoss ℓ T e)) ≤
      -cumLearnerLoss ℓ (scheduledHedgeForecaster π₀ ℓ η) T +
        ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, η t := by
    have hΦT_eq : Φ T = (η (T - 1))⁻¹ * Real.log (∑ e : E,
        (π₀ e).toReal * Real.exp (-η (T - 1) * cumExpertLoss ℓ T e)) := by
      dsimp only [Φ]; rw [hηT_eq]
    linarith
  have hη_last_pos : 0 < η (T - 1) := hη_pos (T - 1) (by omega)
  have hlow := mul_le_mul_of_nonneg_left
    (gibbs_le_hedge_log_partition π₀ q ℓ (η (T - 1)) T hq) (inv_pos.mpr hη_last_pos).le
  have hlow_simp : (η (T - 1))⁻¹ *
      (-(∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) -
        η (T - 1) * (∑ e : E, (q e).toReal * cumExpertLoss ℓ T e)) =
      -(η (T - 1))⁻¹ * (∑ e : E, (q e).toReal * Real.log ((q e).toReal / (π₀ e).toReal)) -
        (∑ e : E, (q e).toReal * cumExpertLoss ℓ T e) := by
    field_simp [hη_last_pos.ne']
  have hq_comm : ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e =
      ∑ e : E, (q e).toReal * cumExpertLoss ℓ T e := by
    rw [← cumLearnerLoss_def, cumLearnerLoss_const]
  rw [hq_comm]
  linarith

/-- **Uniform-prior external regret bound for decreasing-rate Hedge**: initializing scheduled Hedge
at `ProbabilityTheory.uniformPMF E` with a positive nonincreasing learning-rate schedule $\eta$
yields external regret at most
$\frac{\log |E|}{\eta_{T - 1}} + \frac{(b - a)^2}{8} \sum_{t < T} \eta_t$ for $T \ge 1$. -/
theorem externalRegret_scheduledHedgeForecaster_uniformPMF_le [Fintype E] [Nonempty E] {T : ℕ}
    (hT : 1 ≤ T) {a b : ℝ} (hab : a ≤ b) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) {η : ℕ → ℝ} (hη_pos : ∀ t < T, 0 < η t)
    (hη_anti : ∀ t, t + 1 < T → η (t + 1) ≤ η t) :
    externalRegret ℓ (scheduledHedgeForecaster (uniformPMF E) ℓ η) T ≤
      Real.log (Fintype.card E) / η (T - 1) + ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, η t := by
  classical
  rw [externalRegret_le_iff]; intro e₀
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hbound := cumLearnerLoss_scheduledHedgeForecaster_sub_le (uniformPMF E) hT hab hℓ hη_pos
    hη_anti (PMF.pure e₀) (fun e _ ↦ by
      rw [toReal_uniformPMF_apply]; exact inv_pos.mpr hcard_pos)
  have hloss : (∑ t ∈ Finset.range T, ∑ e : E, (PMF.pure e₀ e).toReal * ℓ t e) =
      cumExpertLoss ℓ T e₀ := by rw [← cumLearnerLoss_def, cumLearnerLoss_const_pure]
  have hkl : (∑ e : E, (PMF.pure e₀ e).toReal *
      Real.log ((PMF.pure e₀ e).toReal / (uniformPMF E e).toReal)) =
      Real.log (Fintype.card E) := by
    rw [Finset.sum_eq_single e₀]
    · simp [div_inv_eq_mul]
    · intro e _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
  rw [hloss, hkl] at hbound
  linarith [show (η (T - 1))⁻¹ * Real.log (Fintype.card E) =
    Real.log (Fintype.card E) / η (T - 1) by ring]

/-- Telescoping upper bound $\sum_{t = 0}^{T - 1} (\sqrt{t + 1})^{-1} \le 2\sqrt{T}$ for every
$T \in \mathbb{N}$. -/
theorem sum_range_inv_sqrt_add_one_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
      have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have h1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have heq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [heq, ← one_div, div_le_iff₀ hpos]
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)]
    linarith

/-- **Anytime Hedge external regret bound on an arbitrary bounded interval $[a, b]$**: when
$T \ge 1$, $|E| \ge 2$, $a \le b$ with $b - a \le W$, and $B > 0$, the anytime learning rate
$\eta_t = \frac{\sqrt{\log |E|}}{B\sqrt{t + 1}}$ achieves external regret at most
$(B + \frac{W^2}{4B})\sqrt{T \log |E|}$. -/
theorem externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le_of_mem_Icc
    [Fintype E] [Nonempty E] {T : ℕ} (hT : 1 ≤ T) (hE : 2 ≤ Fintype.card E) {a b W B : ℝ}
    (hab : a ≤ b) (hW : b - a ≤ W) (hB : 0 < B) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc a b) :
    externalRegret ℓ
        (scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)) T ≤
      (B + W ^ 2 / (4 * B)) * Real.sqrt (T * Real.log (Fintype.card E)) := by
  set L : ℝ := Real.log (Fintype.card E)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card E))
  have hbase := externalRegret_scheduledHedgeForecaster_uniformPMF_le hT hab hℓ
    (fun t _ ↦ anytimeHedgeRate_pos hE hB t)
    (fun t _ ↦ anytimeHedgeRate_antitone (by omega : 1 ≤ Fintype.card E) hB (Nat.le_succ t))
  have hpred : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast Nat.sub_add_cancel hT
  have hlast : L / anytimeHedgeRate (Fintype.card E) B (T - 1) =
      B * Real.sqrt (T * L) := by
    rw [anytimeHedgeRate_def, hpred]
    change L / (Real.sqrt L / (B * Real.sqrt (T : ℝ))) = B * Real.sqrt (T * L)
    have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hdiv : L / Real.sqrt L = Real.sqrt L :=
      div_eq_of_eq_mul hsqL_ne (Real.mul_self_sqrt hL_pos.le).symm
    rw [div_div_eq_mul_div, mul_div_right_comm, hdiv, Real.sqrt_mul (Nat.cast_nonneg T)]
    ring
  have hsum_rate : ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t ≤
      (2 / B) * Real.sqrt (T * L) := by
    have hfactor : ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t =
        (Real.sqrt L / B) * ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [anytimeHedgeRate_def]
      ring
    rw [hfactor]
    have hbound := mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_add_one_le T)
      (div_nonneg (Real.sqrt_nonneg L) hB.le)
    refine hbound.trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg T)]
    ring
  have hba_sq : (b - a) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hab) hW 2
  have hvar : ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t ≤
      (W ^ 2 / (4 * B)) * Real.sqrt (T * L) := by
    have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t :=
      Finset.sum_nonneg fun t _ ↦ (anytimeHedgeRate_pos hE hB t).le
    calc
      ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t
          ≤ (W ^ 2 / 8) * ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
      _ ≤ (W ^ 2 / 8) * ((2 / B) * Real.sqrt (T * L)) :=
        mul_le_mul_of_nonneg_left hsum_rate (by positivity)
      _ = (W ^ 2 / (4 * B)) * Real.sqrt (T * L) := by ring
  calc
    externalRegret ℓ
        (scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)) T
        ≤ L / anytimeHedgeRate (Fintype.card E) B (T - 1) +
            ((b - a) ^ 2 / 8) * ∑ t ∈ Finset.range T, anytimeHedgeRate (Fintype.card E) B t :=
          hbase
    _ ≤ B * Real.sqrt (T * L) + (W ^ 2 / (4 * B)) * Real.sqrt (T * L) := by linarith
    _ = (B + W ^ 2 / (4 * B)) * Real.sqrt (T * L) := by ring

/-- **Symmetric `[-B, B]` anytime Hedge external regret bound**: when $T \ge 1$, $|E| \ge 2$,
$B > 0$, and all losses satisfy $\ell_t(e) \in [-B, B]$ for $t < T$, the anytime learning rate
$\eta_t = \frac{\sqrt{\log |E|}}{B\sqrt{t + 1}}$ achieves external regret at most
$2 B \sqrt{T \log |E|}$. -/
theorem externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le [Fintype E] [Nonempty E]
    {T : ℕ} (hT : 1 ≤ T) (hE : 2 ≤ Fintype.card E) {B : ℝ} (hB : 0 < B)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (-B) B) :
    externalRegret ℓ
        (scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)) T ≤
      2 * B * Real.sqrt (T * Real.log (Fintype.card E)) := by
  have h := externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le_of_mem_Icc hT hE
    (a := -B) (b := B) (W := 2 * B) (by linarith) (by linarith) hB hℓ
  refine h.trans_eq ?_
  have hcoeff : B + (2 * B) ^ 2 / (4 * B) = 2 * B := by field_simp [hB.ne']; ring
  rw [hcoeff]

/-- **Per-round average excess loss bound for symmetric `[-B, B]` anytime Hedge**: under the
hypotheses of `externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le`, for every expert
`e : E`, the average cumulative learner loss satisfies
$$\frac{1}{T} \widehat{L}_T \le \frac{1}{T} L_T(e) + 2 B \sqrt{\frac{\log |E|}{T}}.$$ -/
theorem cumLearnerLoss_div_le_cumExpertLoss_div_add_anytimeHedgeRate [Fintype E] [Nonempty E]
    {T : ℕ} (hT : 1 ≤ T) (hE : 2 ≤ Fintype.card E) {B : ℝ} (hB : 0 < B)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ t < T, ∀ e, ℓ t e ∈ Set.Icc (-B) B) (e : E) :
    cumLearnerLoss ℓ
        (scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)) T / T ≤
      cumExpertLoss ℓ T e / T + 2 * B * Real.sqrt (Real.log (Fintype.card E) / T) := by
  have hreg := externalRegret_le_iff.mp
    (externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le hT hE hB hℓ) e
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL_nonneg : 0 ≤ Real.log (Fintype.card E) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card E))
  have hdiv : (cumLearnerLoss ℓ
      (scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)) T -
      cumExpertLoss ℓ T e) / T ≤
      (2 * B * Real.sqrt (T * Real.log (Fintype.card E))) / T :=
    div_le_div_of_nonneg_right hreg hT_pos.le
  have hsqrt_eq : (2 * B * Real.sqrt (T * Real.log (Fintype.card E))) / T =
      2 * B * Real.sqrt (Real.log (Fintype.card E) / T) := by
    rw [Real.sqrt_mul hT_pos.le, Real.sqrt_div hL_nonneg]
    have hT_sqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hT_sq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
    calc
      (2 * B * (Real.sqrt T * Real.sqrt (Real.log (Fintype.card E)))) / T
          = (2 * B * (Real.sqrt T * Real.sqrt (Real.log (Fintype.card E)))) /
              (Real.sqrt T * Real.sqrt T) := by rw [hT_sq]
      _ = 2 * B * (Real.sqrt (Real.log (Fintype.card E)) / Real.sqrt T) := by
        field_simp [hT_sqrt_ne]
  rw [sub_div, hsqrt_eq] at hdiv
  linarith

end AnytimeHedgeRegret

end ProbabilityTheory
