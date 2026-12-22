module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimistic Hedge (Optimistic Multiplicative Weights) and KL Three-Point Regret Bounds

This module formalizes the one-step Gibbs / multiplicative-weights update, the Optimistic Hedge
forecaster with predictable loss guesses $M_t$, the exact Kullback–Leibler three-point identity
for Gibbs updates, discrete Pinsker's inequality for probability mass functions, and regret bounds
for Optimistic Hedge in both scalar expert-loss and inner-product settings.

## Main declarations

- `ProbabilityTheory.gibbsUpdateWeight`, `ProbabilityTheory.gibbsUpdate`,
  `ProbabilityTheory.gibbsUpdate_hedgeForecaster_eq_succ`: one-step Gibbs update and Hedge
  equivalence.
- `ProbabilityTheory.optimisticHedgeForecaster`: Optimistic Hedge forecaster with hints $M_t$.
- `ProbabilityTheory.discreteKLDiv_pmf_nonneg`, `ProbabilityTheory.gibbsUpdate_three_point_kl`,
  `ProbabilityTheory.klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv`,
  `ProbabilityTheory.pmf_l1_sq_le_two_mul_discreteKLDiv`: discrete KL three-point identity and
  discrete $L^1$ Pinsker bound.
- `ProbabilityTheory.optimistic_hedge_regret_le`,
  `ProbabilityTheory.optimistic_hedge_regret_pure_le`,
  `ProbabilityTheory.externalRegret_optimisticHedgeForecaster_uniformPMF_le`,
  `ProbabilityTheory.sum_optimisticHedge_inner_sub_le`: Optimistic Hedge regret bounds.
- `ProbabilityTheory.optimistic_hedge_regret_exact_prediction_le`: exact-prediction variance
  elimination.

## References

* Shuche Wang, Adarsh Barik, Vincent Y. F. Tan, *Bandit Convex Optimization with Gradient
  Prediction Adaptivity*, arXiv:2605.22191 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory InformationTheory

namespace ProbabilityTheory

/-! ### One-Step Gibbs Update and Optimistic Hedge Forecaster -/

section GibbsAndOptimistic

variable {E : Type*}

private lemma pmf_exp_sum_pos [Fintype E] (w : PMF E) (f : E → ℝ) :
    0 < ∑ e : E, (w e).toReal * Real.exp (f e) := by
  obtain ⟨e₀, he₀⟩ := w.support_nonempty
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff w e₀).mp he₀) (w.apply_ne_top e₀))
      (Real.exp_pos _)⟩

/-- Normalized one-step Gibbs / multiplicative-weights probability weight assigned to expert
$e \in E$ from prior $w : \mathrm{PMF}\,E$, loss vector $g : E \to \mathbb{R}$, and step size
$\varepsilon \in \mathbb{R}$. -/
noncomputable def gibbsUpdateWeight [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) (e : E) : ℝ :=
  (w e).toReal * Real.exp (-ε * g e) / ∑ e' : E, (w e').toReal * Real.exp (-ε * g e')

/-- Definitional unfolding of `ProbabilityTheory.gibbsUpdateWeight`. -/
lemma gibbsUpdateWeight_def [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) (e : E) :
    gibbsUpdateWeight w g ε e = (w e).toReal * Real.exp (-ε * g e) /
      ∑ e' : E, (w e').toReal * Real.exp (-ε * g e') := by rfl

/-- Every one-step Gibbs weight is nonnegative. -/
lemma gibbsUpdateWeight_nonneg [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) (e : E) :
    0 ≤ gibbsUpdateWeight w g ε e :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (pmf_exp_sum_pos w fun e' ↦ -ε * g e').le

/-- One-step Gibbs weights sum to $1$ across all experts. -/
@[simp, grind =]
lemma sum_gibbsUpdateWeight_eq_one [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) :
    ∑ e : E, gibbsUpdateWeight w g ε e = 1 := by
  simp only [gibbsUpdateWeight_def, ← Finset.sum_div]
  exact div_self (pmf_exp_sum_pos w fun e' ↦ -ε * g e').ne'

/-- At step size $\varepsilon = 0$, the Gibbs weight of expert `e` equals `(w e).toReal`. -/
@[simp]
lemma gibbsUpdateWeight_zero_rate [Fintype E] (w : PMF E) (g : E → ℝ) (e : E) :
    gibbsUpdateWeight w g 0 e = (w e).toReal := by
  simp [gibbsUpdateWeight_def, w.sum_toReal_eq_one]

/-- The `ENNReal.ofReal`-lifted Gibbs weights sum to $1$. -/
lemma sum_ofReal_gibbsUpdateWeight [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) :
    ∑ e : E, ENNReal.ofReal (gibbsUpdateWeight w g ε e) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ gibbsUpdateWeight_nonneg w g ε e,
    sum_gibbsUpdateWeight_eq_one, ENNReal.ofReal_one]

/-- One-step Gibbs / multiplicative-weights update `gibbsUpdate w g ε : PMF E` normalizing
$w(e)\exp(-\varepsilon g(e))$ over a finite type $E$. -/
noncomputable def gibbsUpdate [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) : PMF E :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (gibbsUpdateWeight w g ε e))
    (sum_ofReal_gibbsUpdateWeight w g ε)

/-- Definitional unfolding of `ProbabilityTheory.gibbsUpdate`. -/
lemma gibbsUpdate_def [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) :
    gibbsUpdate w g ε = PMF.ofFintype (fun e ↦ ENNReal.ofReal (gibbsUpdateWeight w g ε e))
      (sum_ofReal_gibbsUpdateWeight w g ε) := by rfl

/-- Evaluation formula for `ProbabilityTheory.gibbsUpdate` at an expert `e : E`. -/
@[simp, grind =]
lemma gibbsUpdate_apply [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) (e : E) :
    gibbsUpdate w g ε e = ENNReal.ofReal (gibbsUpdateWeight w g ε e) := by
  rw [gibbsUpdate_def, PMF.ofFintype_apply]

/-- Converting `gibbsUpdate w g ε e` to `ℝ` recovers `gibbsUpdateWeight w g ε e`. -/
@[grind =]
lemma toReal_gibbsUpdate_apply [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) (e : E) :
    (gibbsUpdate w g ε e).toReal = gibbsUpdateWeight w g ε e := by
  rw [gibbsUpdate_apply, ENNReal.toReal_ofReal (gibbsUpdateWeight_nonneg w g ε e)]

private lemma support_pmf_of_exp_weight [Fintype E] (p w : PMF E) (f : E → ℝ)
    (hp : ∀ e, p e = ENNReal.ofReal ((w e).toReal * Real.exp (f e) /
      ∑ e' : E, (w e').toReal * Real.exp (f e'))) : p.support = w.support := by
  ext e
  rw [PMF.mem_support_iff, hp e, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right (pmf_exp_sum_pos w f),
    mul_pos_iff_of_pos_right (Real.exp_pos _), ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ (PMF.mem_support_iff w e).mpr h.1.ne', fun h ↦
    ⟨pos_iff_ne_zero.mpr ((PMF.mem_support_iff w e).mp h),
      lt_top_iff_ne_top.mpr (w.apply_ne_top e)⟩⟩

/-- The support of `gibbsUpdate w g ε` coincides with `w.support`. -/
@[simp]
lemma support_gibbsUpdate [Fintype E] (w : PMF E) (g : E → ℝ) (ε : ℝ) :
    (gibbsUpdate w g ε).support = w.support :=
  support_pmf_of_exp_weight _ w (fun e ↦ -ε * g e) fun e ↦ by
    rw [gibbsUpdate_apply, gibbsUpdateWeight_def]

/-- At step size $\varepsilon = 0$, `gibbsUpdate w g 0` equals `w`. -/
@[simp]
lemma gibbsUpdate_zero_rate [Fintype E] (w : PMF E) (g : E → ℝ) : gibbsUpdate w g 0 = w := by
  ext e
  rw [gibbsUpdate_apply, gibbsUpdateWeight_zero_rate, ENNReal.ofReal_toReal (w.apply_ne_top e)]

/-- The support of `ProbabilityTheory.hedgeForecaster` coincides with `w₀.support`. -/
@[simp]
lemma support_hedgeForecaster [Fintype E] (w₀ : PMF E) (ℓ : ℕ → E → ℝ) (ε : ℝ) (t : ℕ) :
    (hedgeForecaster w₀ ℓ ε t).support = w₀.support :=
  support_pmf_of_exp_weight _ w₀ (fun e ↦ -ε * cumExpertLoss ℓ t e) fun e ↦ by
    rw [hedgeForecaster_apply, hedgeWeight_def]

/-- One step of `gibbsUpdate` on `hedgeForecaster w₀ ℓ ε t` with loss `ℓ t` equals
`hedgeForecaster w₀ ℓ ε (t + 1)`. -/
theorem gibbsUpdate_hedgeForecaster_eq_succ [Fintype E] (w₀ : PMF E) (ℓ : ℕ → E → ℝ) (ε : ℝ)
    (t : ℕ) :
    gibbsUpdate (hedgeForecaster w₀ ℓ ε t) (ℓ t) ε = hedgeForecaster w₀ ℓ ε (t + 1) := by
  ext e; rw [gibbsUpdate_apply, hedgeForecaster_apply]; congr 1
  set Zt : ℝ := ∑ e' : E, (w₀ e').toReal * Real.exp (-ε * cumExpertLoss ℓ t e')
  have hZt : 0 < Zt := pmf_exp_sum_pos w₀ fun e' ↦ -ε * cumExpertLoss ℓ t e'
  have hterm : ∀ x : E, (hedgeForecaster w₀ ℓ ε t x).toReal * Real.exp (-ε * ℓ t x) =
      (w₀ x).toReal * Real.exp (-ε * cumExpertLoss ℓ (t + 1) x) / Zt := fun x ↦ by
    rw [toReal_hedgeForecaster_apply, hedgeWeight_def, cumExpertLoss_succ, mul_add, Real.exp_add]
    change (w₀ x).toReal * Real.exp (-ε * cumExpertLoss ℓ t x) / Zt * Real.exp (-ε * ℓ t x) = _
    ring
  rw [gibbsUpdateWeight_def, hedgeWeight_def, hterm e,
    show (∑ x : E, (hedgeForecaster w₀ ℓ ε t x).toReal * Real.exp (-ε * ℓ t x)) =
      (∑ x : E, (w₀ x).toReal * Real.exp (-ε * cumExpertLoss ℓ (t + 1) x)) / Zt by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ hterm x,
    div_div_div_cancel_right₀ hZt.ne']

/-- Optimistic Hedge forecaster $\mathbb{N} \to \mathrm{PMF}\,E$ with prior $w_0$, realized
losses $\ell$, hints $M$, and rate $\varepsilon$, defined at round $t$ as
$\mathrm{gibbsUpdate}(\mathrm{hedgeForecaster}(w_0, \ell, \varepsilon, t), M_t, \varepsilon)$. -/
noncomputable def optimisticHedgeForecaster [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ)
    (t : ℕ) : PMF E :=
  gibbsUpdate (hedgeForecaster w₀ ℓ ε t) (M t) ε

/-- Definitional unfolding of `ProbabilityTheory.optimisticHedgeForecaster`. -/
lemma optimisticHedgeForecaster_def [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ) (t : ℕ) :
    optimisticHedgeForecaster w₀ ℓ M ε t =
      gibbsUpdate (hedgeForecaster w₀ ℓ ε t) (M t) ε := by rfl

/-- Evaluation formula for `ProbabilityTheory.optimisticHedgeForecaster` at `e : E`. -/
@[simp, grind =]
lemma optimisticHedgeForecaster_apply [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ)
    (t : ℕ) (e : E) : optimisticHedgeForecaster w₀ ℓ M ε t e =
      ENNReal.ofReal (gibbsUpdateWeight (hedgeForecaster w₀ ℓ ε t) (M t) ε e) := by
  rw [optimisticHedgeForecaster_def, gibbsUpdate_apply]

/-- Real-valued probability mass of `optimisticHedgeForecaster w₀ ℓ M ε t e`. -/
@[grind =]
lemma toReal_optimisticHedgeForecaster_apply [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ)
    (t : ℕ) (e : E) : (optimisticHedgeForecaster w₀ ℓ M ε t e).toReal =
      gibbsUpdateWeight (hedgeForecaster w₀ ℓ ε t) (M t) ε e := by
  rw [optimisticHedgeForecaster_def, toReal_gibbsUpdate_apply]

/-- The support of `ProbabilityTheory.optimisticHedgeForecaster` equals `w₀.support`. -/
@[simp]
lemma support_optimisticHedgeForecaster [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ)
    (t : ℕ) : (optimisticHedgeForecaster w₀ ℓ M ε t).support = w₀.support := by
  rw [optimisticHedgeForecaster_def, support_gibbsUpdate, support_hedgeForecaster]

/-- At round $0$, `optimisticHedgeForecaster w₀ ℓ M ε 0` equals `gibbsUpdate w₀ (M 0) ε`. -/
@[simp]
lemma optimisticHedgeForecaster_zero_round [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (ε : ℝ) :
    optimisticHedgeForecaster w₀ ℓ M ε 0 = gibbsUpdate w₀ (M 0) ε := by
  rw [optimisticHedgeForecaster_def, hedgeForecaster_zero_round]

/-- At learning rate $\varepsilon = 0$, `optimisticHedgeForecaster w₀ ℓ M 0 t` equals `w₀`. -/
@[simp]
lemma optimisticHedgeForecaster_zero_rate [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ) (t : ℕ) :
    optimisticHedgeForecaster w₀ ℓ M 0 t = w₀ := by
  rw [optimisticHedgeForecaster_def, hedgeForecaster_zero_rate, gibbsUpdate_zero_rate]

end GibbsAndOptimistic

/-! ### Discrete KL Three-Point Identity and Discrete Pinsker's Inequality -/

section DiscreteKLAndPinsker

variable {E : Type*}

/-- Nonnegativity of `InformationTheory.discreteKLDiv` on probability mass functions when
`p.support ⊆ q.support`. -/
theorem discreteKLDiv_pmf_nonneg [Fintype E] {p q : PMF E} (hsub : p.support ⊆ q.support) :
    0 ≤ discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (q e).toReal) := by
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun e hqe ↦ ?_
  have hq0 : q e = 0 :=
    ((ENNReal.toReal_eq_zero_iff (q e)).mp hqe).resolve_right (q.apply_ne_top e)
  have hp0 : p e = 0 := by
    by_contra hpne
    exact absurd (hsub ((p.mem_support_iff e).mpr hpne)) ((q.apply_eq_zero_iff e).mp hq0)
  simp [hp0]

/-- **Three-point Kullback–Leibler identity for one-step Gibbs updates**: for $\varepsilon > 0$
and any comparator $q : \mathrm{PMF}\,E$ with $\mathrm{supp}(q) \subseteq \mathrm{supp}(w)$,
letting $p = \mathrm{gibbsUpdate}(w, g, \varepsilon)$,
$$\sum_{e \in E} \bigl(p(e) - q(e)\bigr)\,g(e)
  = \varepsilon^{-1}\bigl(D(q \Vert w) - D(q \Vert p) - D(p \Vert w)\bigr).$$ -/
theorem gibbsUpdate_three_point_kl [Fintype E] (w q : PMF E) (g : E → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hq : q.support ⊆ w.support) :
    ∑ e : E, ((gibbsUpdate w g ε e).toReal - (q e).toReal) * g e =
      ε⁻¹ * (discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (w e).toReal) -
        discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (gibbsUpdate w g ε e).toReal) -
        discreteKLDiv (fun e ↦ (gibbsUpdate w g ε e).toReal) (fun e ↦ (w e).toReal)) := by
  set p := gibbsUpdate w g ε
  set Z : ℝ := ∑ e' : E, (w e').toReal * Real.exp (-ε * g e')
  have hZ : 0 < Z := pmf_exp_sum_pos w fun e' ↦ -ε * g e'
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ e : E, (q e).toReal * Real.log ((q e).toReal / (w e).toReal) -
        (q e).toReal * Real.log ((q e).toReal / (p e).toReal) -
        (p e).toReal * Real.log ((p e).toReal / (w e).toReal) =
      ε * (((p e).toReal - (q e).toReal) * g e) +
        ((p e).toReal - (q e).toReal) * Real.log Z := fun e ↦ by
    by_cases hwe : w e = 0
    · have hqe : q e = 0 :=
        (q.apply_eq_zero_iff e).mpr fun hm ↦ (w.apply_eq_zero_iff e).mp hwe (hq hm)
      have hpe : p e = 0 := (p.apply_eq_zero_iff e).mpr
        fun hm ↦ (w.apply_eq_zero_iff e).mp hwe (support_gibbsUpdate w g ε ▸ hm)
      simp [hqe, hpe]
    · have hw_pos : 0 < (w e).toReal := ENNReal.toReal_pos hwe (w.apply_ne_top e)
      have hp_eq : (p e).toReal = (w e).toReal * Real.exp (-ε * g e) / Z := by
        rw [show p = gibbsUpdate w g ε from rfl, toReal_gibbsUpdate_apply, gibbsUpdateWeight_def]
      have hp_pos : 0 < (p e).toReal := hp_eq ▸ div_pos (mul_pos hw_pos (Real.exp_pos _)) hZ
      have hlog_pw : Real.log ((p e).toReal / (w e).toReal) = -ε * g e - Real.log Z := by
        rw [show (p e).toReal / (w e).toReal = Real.exp (-ε * g e) / Z by
          rw [hp_eq]; field_simp [hw_pos.ne'],
          Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      by_cases hqe0 : (q e).toReal = 0
      · rw [hqe0, zero_mul, zero_mul, sub_zero, zero_sub, hlog_pw]; ring
      · rw [Real.log_div hqe0 hw_pos.ne', Real.log_div hqe0 hp_pos.ne',
          show (q e).toReal * (Real.log (q e).toReal - Real.log (w e).toReal) -
              (q e).toReal * (Real.log (q e).toReal - Real.log (p e).toReal) =
            (q e).toReal * Real.log ((p e).toReal / (w e).toReal) by
            rw [Real.log_div hp_pos.ne' hw_pos.ne']; ring, hlog_pw]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self, zero_mul,
    add_zero, inv_mul_cancel_left₀ hε.ne']

/-- On a finite measurable singleton space, `klDiv p.toMeasure q.toMeasure` equals
`ENNReal.ofReal (discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (q e).toReal))` whenever
`p.support ⊆ q.support`. -/
theorem klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {p q : PMF E} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (q e).toReal)) := by
  have hac : p.toMeasure ≪ q.toMeasure := Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ by
    rw [p.toMeasure_apply hs, tsum_fintype]
    rw [q.toMeasure_apply hs, tsum_fintype, Finset.sum_eq_zero_iff] at hqs
    refine Finset.sum_eq_zero fun e he ↦ ?_
    by_cases hes : e ∈ s
    · have hqe : q e = 0 := by simpa [hes] using hqs e he
      simp [hes, (p.apply_eq_zero_iff e).mpr fun hm ↦ (q.apply_eq_zero_iff e).mp hqe (hsub hm)]
    · simp [hes]
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, PMF.integral_eq_sum, discreteKLDiv_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [smul_eq_mul]
  by_cases hpe : p e = 0
  · simp [hpe]
  · have hq_meas : q.toMeasure {e} ≠ 0 := by
      rw [q.toMeasure_apply_singleton e (measurableSet_singleton e)]
      exact (q.mem_support_iff e).mp (hsub ((p.mem_support_iff e).mpr hpe))
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure e hq_meas
      (measure_ne_top _ _), Measure.real, Measure.real,
      p.toMeasure_apply_singleton e (measurableSet_singleton e),
      q.toMeasure_apply_singleton e (measurableSet_singleton e)]

/-- **Discrete Pinsker's inequality**: for probability mass functions $p, q : \mathrm{PMF}\,E$ on
a finite type $E$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$,
$$\Bigl(\sum_{e \in E} |p(e) - q(e)|\Bigr)^2 \le 2\,D(p \Vert q).$$ -/
theorem pmf_l1_sq_le_two_mul_discreteKLDiv [Fintype E] {p q : PMF E}
    (hsub : p.support ⊆ q.support) :
    (∑ e : E, |(p e).toReal - (q e).toReal|) ^ 2 ≤
      2 * discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (q e).toReal) := by
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
  let A : Set E := {e | (q e).toReal ≤ (p e).toReal}
  have hm_real : ∀ (r : PMF E), r.toMeasure.real A =
      ∑ e : E, if e ∈ A then (r e).toReal else 0 := fun r ↦ by
    rw [Measure.real, r.toMeasure_apply trivial, tsum_fintype, ENNReal.toReal_sum fun e _ ↦ by
      by_cases he : e ∈ A <;> simp [he, r.apply_ne_top e]]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ A <;> simp [he]
  have hl1 : ∑ e : E, |(p e).toReal - (q e).toReal| =
      2 * (p.toMeasure.real A - q.toMeasure.real A) := by
    have hpt : ∀ e : E, |(p e).toReal - (q e).toReal| =
        2 * (if e ∈ A then (p e).toReal - (q e).toReal else 0) -
          ((p e).toReal - (q e).toReal) := fun e ↦ by
      by_cases he : e ∈ A
      · have hle : (q e).toReal ≤ (p e).toReal := he
        simp [he, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · have hlt : (p e).toReal < (q e).toReal := lt_of_not_ge (by simpa [A] using he)
        simp [he, abs_of_neg (sub_neg.mpr hlt)]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_toReal_eq_one,
      q.sum_toReal_eq_one, sub_self, sub_zero, hm_real p, hm_real q, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  have hpinsker : ENNReal.ofReal (2 * (p.toMeasure.real A - q.toMeasure.real A) ^ 2) ≤
      ENNReal.ofReal (discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (q e).toReal)) := by
    rw [← klDiv_pmf_toMeasure_eq_ofReal_discreteKLDiv hsub]
    exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := p.toMeasure) (ν := q.toMeasure) trivial
  have hreal := (ENNReal.ofReal_le_ofReal_iff (discreteKLDiv_pmf_nonneg hsub)).mp hpinsker
  rw [hl1]
  linarith [show (2 * (p.toMeasure.real A - q.toMeasure.real A)) ^ 2 =
    2 * (2 * (p.toMeasure.real A - q.toMeasure.real A) ^ 2) by ring]

end DiscreteKLAndPinsker

/-! ### Optimistic Hedge Regret Bounds -/

section OptimisticHedgeRegret

variable {E : Type*}

private lemma optim_one_step_regret_le [Fintype E] [Nonempty E] (w₀ : PMF E)
    (ℓ M : ℕ → E → ℝ) {ε : ℝ} (hε : 0 < ε) (q : PMF E) (hq : q.support ⊆ w₀.support) (t : ℕ) :
    ∑ e : E, ((optimisticHedgeForecaster w₀ ℓ M ε t e).toReal - (q e).toReal) * ℓ t e ≤
      ε⁻¹ * (discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (hedgeForecaster w₀ ℓ ε t e).toReal) -
          discreteKLDiv (fun e ↦ (q e).toReal)
            (fun e ↦ (hedgeForecaster w₀ ℓ ε (t + 1) e).toReal)) +
        (ε / 2) * (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 := by
  set w := hedgeForecaster w₀ ℓ ε t; set wNext := hedgeForecaster w₀ ℓ ε (t + 1)
  set p := optimisticHedgeForecaster w₀ ℓ M ε t
  have hw_supp : w.support = w₀.support := support_hedgeForecaster w₀ ℓ ε t
  have hp_supp : p.support = w₀.support := support_optimisticHedgeForecaster w₀ ℓ M ε t
  have hwNext_supp : wNext.support = w₀.support := support_hedgeForecaster w₀ ℓ ε (t + 1)
  have hsplit : ∑ e : E, ((p e).toReal - (q e).toReal) * ℓ t e =
      (∑ e : E, ((p e).toReal - (wNext e).toReal) * (ℓ t e - M t e)) +
        (∑ e : E, ((p e).toReal - (wNext e).toReal) * M t e) +
        (∑ e : E, ((wNext e).toReal - (q e).toReal) * ℓ t e) := by
    simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  have h3_p := gibbsUpdate_three_point_kl w wNext (M t) hε (by rw [hwNext_supp, hw_supp])
  rw [← optimisticHedgeForecaster_def w₀ ℓ M ε t] at h3_p
  have h3_w := gibbsUpdate_three_point_kl w q (ℓ t) hε (hw_supp.symm ▸ hq)
  rw [gibbsUpdate_hedgeForecaster_eq_succ w₀ ℓ ε t] at h3_w
  set Δ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)
  set L : ℝ := ∑ e : E, |(p e).toReal - (wNext e).toReal|
  have hholder : ∑ e : E, ((p e).toReal - (wNext e).toReal) * (ℓ t e - M t e) ≤ L * Δ := calc
    _ ≤ ∑ e : E, |(p e).toReal - (wNext e).toReal| * |ℓ t e - M t e| :=
        Finset.sum_le_sum fun e _ ↦ by rw [← abs_mul]; exact le_abs_self _
    _ ≤ ∑ e : E, |(p e).toReal - (wNext e).toReal| * Δ := Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun e' ↦ |ℓ t e' - M t e'|)
          (Finset.mem_univ e)) (abs_nonneg _)
    _ = L * Δ := (Finset.sum_mul _ _ _).symm
  have hpinsker : L ^ 2 ≤
      2 * discreteKLDiv (fun e ↦ (wNext e).toReal) (fun e ↦ (p e).toReal) := by
    rw [show L = ∑ e : E, |(wNext e).toReal - (p e).toReal| from
      Finset.sum_congr rfl fun e _ ↦ abs_sub_comm _ _]
    exact pmf_l1_sq_le_two_mul_discreteKLDiv (by rw [hwNext_supp, hp_supp])
  have hquad : L * Δ - ε⁻¹ * (L ^ 2 / 2) ≤ (ε / 2) * Δ ^ 2 := by
    have hsq : 0 ≤ (2 * ε)⁻¹ * (ε * Δ - L) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (ε / 2) * Δ ^ 2 - (L * Δ - ε⁻¹ * (L ^ 2 / 2)) = (2 * ε)⁻¹ * (ε * Δ - L) ^ 2 := by
      field_simp [hε.ne']; ring
    linarith
  have hkl_comb := mul_le_mul_of_nonneg_left
    (show L ^ 2 / 2 ≤ discreteKLDiv (fun e ↦ (wNext e).toReal) (fun e ↦ (p e).toReal) by linarith)
    (inv_pos.mpr hε).le
  have hkl_pw : 0 ≤ ε⁻¹ * discreteKLDiv (fun e ↦ (p e).toReal) (fun e ↦ (w e).toReal) :=
    mul_nonneg (inv_pos.mpr hε).le (discreteKLDiv_pmf_nonneg (by rw [hp_supp, hw_supp]))
  rw [hsplit, h3_p, h3_w]; linarith

/-- **Optimistic Hedge relative-entropy regret bound**: for any learning rate $\varepsilon > 0$,
horizon $T \in \mathbb{N}$, and comparator $q : \mathrm{PMF}\,E$ supported inside $w_0$,
$$\widehat{L}_T - \sum_{t = 0}^{T - 1} \sum_{e \in E} q(e)\,\ell_t(e)
  \le \frac{D(q \Vert w_0)}{\varepsilon}
    + \frac{\varepsilon}{2} \sum_{t = 0}^{T - 1} \|\ell_t - M_t\|_\infty^2.$$ -/
theorem optimistic_hedge_regret_le [Fintype E] [Nonempty E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) (q : PMF E) (hq : q.support ⊆ w₀.support) :
    cumLearnerLoss ℓ (optimisticHedgeForecaster w₀ ℓ M ε) T -
        ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e ≤
      ε⁻¹ * discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (w₀ e).toReal) +
        (ε / 2) * ∑ t ∈ Finset.range T,
          (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 := by
  rw [cumLearnerLoss_def, ← Finset.sum_sub_distrib]
  have hstep : ∀ t ∈ Finset.range T,
      (∑ e : E, (optimisticHedgeForecaster w₀ ℓ M ε t e).toReal * ℓ t e) -
          (∑ e : E, (q e).toReal * ℓ t e) ≤
        ε⁻¹ * (discreteKLDiv (fun e ↦ (q e).toReal)
            (fun e ↦ (hedgeForecaster w₀ ℓ ε t e).toReal) -
            discreteKLDiv (fun e ↦ (q e).toReal)
              (fun e ↦ (hedgeForecaster w₀ ℓ ε (t + 1) e).toReal)) +
          (ε / 2) * (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 :=
    fun t _ ↦ by
      rw [← Finset.sum_sub_distrib]
      simpa [sub_mul] using optim_one_step_regret_le w₀ ℓ M hε q hq t
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub'
      (fun t ↦ discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (hedgeForecaster w₀ ℓ ε t e).toReal))
      T, hedgeForecaster_zero_round] at hsum
  have hkl_T : 0 ≤ discreteKLDiv (fun e ↦ (q e).toReal)
      (fun e ↦ (hedgeForecaster w₀ ℓ ε T e).toReal) :=
    discreteKLDiv_pmf_nonneg (by rw [support_hedgeForecaster]; exact hq)
  have hdrop := mul_le_mul_of_nonneg_left
    (sub_le_self (discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (w₀ e).toReal)) hkl_T)
    (inv_pos.mpr hε).le
  linarith

/-- **Pure-expert Optimistic Hedge regret bound**: comparing against a fixed expert
$e^* \in \mathrm{supp}(w_0)$ specializes the relative-entropy term to
$\frac{\log(1 / w_0(e^*))}{\varepsilon}$. -/
theorem optimistic_hedge_regret_pure_le [Fintype E] [Nonempty E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) {eStar : E} (heStar : eStar ∈ w₀.support) :
    cumLearnerLoss ℓ (optimisticHedgeForecaster w₀ ℓ M ε) T - cumExpertLoss ℓ T eStar ≤
      Real.log (1 / (w₀ eStar).toReal) / ε +
        (ε / 2) * ∑ t ∈ Finset.range T,
          (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 := by
  classical
  have hbase := optimistic_hedge_regret_le w₀ ℓ M hε T (PMF.pure eStar)
    (by rw [PMF.support_pure]; exact Set.singleton_subset_iff.mpr heStar)
  have hloss : (∑ t ∈ Finset.range T, ∑ e : E, (PMF.pure eStar e).toReal * ℓ t e) =
      cumExpertLoss ℓ T eStar := by rw [← cumLearnerLoss_def, cumLearnerLoss_const_pure]
  have hkl : discreteKLDiv (fun e ↦ (PMF.pure eStar e).toReal) (fun e ↦ (w₀ e).toReal) =
      Real.log (1 / (w₀ eStar).toReal) := by
    rw [discreteKLDiv_eq_sum, Finset.sum_eq_single eStar]
    · simp [one_div]
    · intro e _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ eStar) hmem
  rw [hloss, hkl] at hbase
  linarith [show ε⁻¹ * Real.log (1 / (w₀ eStar).toReal) = Real.log (1 / (w₀ eStar).toReal) / ε by
    ring]

/-- **Uniform-prior external regret bound for Optimistic Hedge**: initializing at
`ProbabilityTheory.uniformPMF E` yields external regret at most
$\frac{\log |E|}{\varepsilon} +
\frac{\varepsilon}{2} \sum_{t = 0}^{T - 1} \|\ell_t - M_t\|_\infty^2$. -/
theorem externalRegret_optimisticHedgeForecaster_uniformPMF_le [Fintype E] [Nonempty E]
    (ℓ M : ℕ → E → ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    externalRegret ℓ (optimisticHedgeForecaster (uniformPMF E) ℓ M ε) T ≤
      Real.log (Fintype.card E) / ε +
        (ε / 2) * ∑ t ∈ Finset.range T,
          (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 := by
  rw [externalRegret_le_iff]; intro eStar
  have hbound := optimistic_hedge_regret_pure_le (uniformPMF E) ℓ M hε T
    (by rw [support_uniformPMF]; exact Set.mem_univ eStar)
  rwa [show 1 / (uniformPMF E eStar).toReal = (Fintype.card E : ℝ) by
    rw [toReal_uniformPMF_apply, one_div, inv_inv]] at hbound

/-- **Inner-product Optimistic Hedge regret bound**: in a real inner-product space $H$, running
Optimistic Hedge on linear losses $\ell_t(e) = \langle \hat{g}_t, y_t(e) \rangle$ and hints
$M_t(e) = \langle m_t, y_t(e) \rangle$ with $\|y_t(e)\| \le D$ for all $t < T$ bounds the
cumulative inner-product regret relative to any $e^* \in \mathrm{supp}(w_0)$ by
$\frac{\log(1 / w_0(e^*))}{\varepsilon}
+ \frac{\varepsilon}{2} D^2 \sum_{t < T} \|\hat{g}_t - m_t\|^2$. -/
theorem sum_optimisticHedge_inner_sub_le [Fintype E] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w₀ : PMF E) (gHat m : ℕ → H) (y : ℕ → E → H) {ε : ℝ} (hε : 0 < ε)
    (T : ℕ) {D : ℝ} (hy : ∀ t < T, ∀ e, ‖y t e‖ ≤ D) {eStar : E} (heStar : eStar ∈ w₀.support) :
    ∑ t ∈ Finset.range T,
        ⟪gHat t, (∑ e : E,
            (optimisticHedgeForecaster w₀ (fun s e' ↦ ⟪gHat s, y s e'⟫_ℝ)
              (fun s e' ↦ ⟪m s, y s e'⟫_ℝ) ε t e).toReal • y t e) - y t eStar⟫_ℝ ≤
      Real.log (1 / (w₀ eStar).toReal) / ε +
        (ε / 2) * D ^ 2 * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
  have _ : Nonempty E := ⟨eStar⟩
  let ℓ : ℕ → E → ℝ := fun s e ↦ ⟪gHat s, y s e⟫_ℝ
  let M : ℕ → E → ℝ := fun s e ↦ ⟪m s, y s e⟫_ℝ
  have hbase := optimistic_hedge_regret_pure_le w₀ ℓ M hε T heStar
  have hlhs : (∑ t ∈ Finset.range T,
      ⟪gHat t, (∑ e : E, (optimisticHedgeForecaster w₀ ℓ M ε t e).toReal • y t e) -
        y t eStar⟫_ℝ) =
      cumLearnerLoss ℓ (optimisticHedgeForecaster w₀ ℓ M ε) T - cumExpertLoss ℓ T eStar := by
    rw [cumLearnerLoss_def, cumExpertLoss_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_sub_right, inner_sum]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by rw [real_inner_smul_right]
  have hrhs : ∑ t ∈ Finset.range T,
        (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 ≤
      D ^ 2 * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|) ≤
        ‖gHat t - m t‖ * D := Finset.sup'_le _ _ fun e _ ↦ by
      dsimp only [ℓ, M]; rw [← inner_sub_left]
      exact (abs_real_inner_le_norm (gHat t - m t) (y t e)).trans
        (mul_le_mul_of_nonneg_left (hy t (Finset.mem_range.mp ht) e) (norm_nonneg _))
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun e ↦ |ℓ t e - M t e|) (Finset.mem_univ eStar))
    calc (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2
        ≤ (‖gHat t - m t‖ * D) ^ 2 := sq_le_sq' (by linarith) hsup_le
      _ = D ^ 2 * ‖gHat t - m t‖ ^ 2 := by ring
  linarith [show (ε / 2) * ∑ t ∈ Finset.range T,
      (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 ≤
      (ε / 2) * D ^ 2 * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhs (by positivity)]

end OptimisticHedgeRegret

/-! ### Exact Prediction -/

section ExactPrediction

variable {E : Type*}

/-- **Exact-prediction variance elimination**: when $M_t = \ell_t$ for all $t < T$, the quadratic
penalty vanishes and Optimistic Hedge achieves purely $\varepsilon^{-1} D(q \Vert w_0)$ regret. -/
theorem optimistic_hedge_regret_exact_prediction_le [Fintype E] (w₀ : PMF E) (ℓ M : ℕ → E → ℝ)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) (q : PMF E) (hq : q.support ⊆ w₀.support)
    (hM : ∀ t < T, ∀ e, M t e = ℓ t e) :
    cumLearnerLoss ℓ (optimisticHedgeForecaster w₀ ℓ M ε) T -
        ∑ t ∈ Finset.range T, ∑ e : E, (q e).toReal * ℓ t e ≤
      ε⁻¹ * discreteKLDiv (fun e ↦ (q e).toReal) (fun e ↦ (w₀ e).toReal) := by
  have _ : Nonempty E := w₀.support_nonempty.nonempty
  obtain ⟨e₀, _⟩ := w₀.support_nonempty
  have hbase := optimistic_hedge_regret_le w₀ ℓ M hε T q hq
  have hzero : ∑ t ∈ Finset.range T,
      (Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun e ↦ |ℓ t e - M t e|) = 0 :=
        le_antisymm (Finset.sup'_le _ _ fun e _ ↦ by
          rw [hM t (Finset.mem_range.mp ht) e, sub_self, abs_zero])
          (le_trans (abs_nonneg _)
            (Finset.le_sup' (fun e ↦ |ℓ t e - M t e|) (Finset.mem_univ e₀)))
      rw [hsup, sq, mul_zero]
  rwa [hzero, mul_zero, add_zero] at hbase

end ExactPrediction

end ProbabilityTheory
