module

public import PaperLib.Probability.Finance.KellyPortfolio.Optimality
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.Finance.FundamentalTheorem
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Closed-Form Kelly Portfolios: Horse-Race KL Identity and Binary Kelly Formula

This module establishes the two canonical closed-form solutions for log-optimal (Kelly) portfolios
along with nontrivial separation witnesses:

1. **Arrow–Debreu horse-race market and Kullback–Leibler suboptimality
**:
   - `ProbabilityTheory.horseRaceReturn`: diagonal Arrow–Debreu / horse-race payoff matrix,
     admissible domain characterization
     (`ProbabilityTheory.isAdmissibleKellyPortfolio_horseRaceReturn_iff`), log-optimality
     (`ProbabilityTheory.isLogOptimalPortfolio_horseRaceReturn`,
     `ProbabilityTheory.expectedLogGrowth_horseRaceReturn_le`) and strict uniqueness
     (`ProbabilityTheory.expectedLogGrowth_horseRaceReturn_eq_iff`) of proportional betting, and the
     exact Kullback–Leibler suboptimality identity
     (`ProbabilityTheory.ofReal_expectedLogGrowth_horseRaceReturn_sub_eq_klDiv`) against
     `InformationTheory.klDiv`.

2. **Closed-form binary Kelly formula and `[Nontrivial]` separation witnesses
**:
   - `ProbabilityTheory.binaryKellyFraction`, `ProbabilityTheory.binaryKellyPortfolio`,
     `ProbabilityTheory.binaryBetReturn`: closed-form binary Kelly fraction
     $f^* = (p b - (1 - p) a) / (a b)$ on `Bool`, log-admissible domain characterization, sharp
     optimality and uniqueness including full loss $a = 1$
     (`ProbabilityTheory.admissible_expectedLogGrowth_binaryBetReturn_le_and_eq_iff`,
     `ProbabilityTheory.isLogOptimalPortfolio_binaryKellyPortfolio`), strict suboptimality of pure
     cash (`ProbabilityTheory.not_isLogOptimalPortfolio_cash_binaryBetReturn`), and `[Nontrivial]`
     positive and negative separation witnesses for `ProbabilityTheory.IsLogOptimalPortfolio`.

## Main declarations

* `ProbabilityTheory.horseRaceReturn`,
  `ProbabilityTheory.isAdmissibleKellyPortfolio_horseRaceReturn_iff`,
  `ProbabilityTheory.ofReal_expectedLogGrowth_horseRaceReturn_sub_eq_klDiv`,
  `ProbabilityTheory.expectedLogGrowth_horseRaceReturn_le`,
  `ProbabilityTheory.expectedLogGrowth_horseRaceReturn_eq_iff`,
  `ProbabilityTheory.isLogOptimalPortfolio_horseRaceReturn`
* `ProbabilityTheory.binaryKellyFraction`, `ProbabilityTheory.binaryKellyPortfolio`,
  `ProbabilityTheory.binaryBetReturn`,
  `ProbabilityTheory.isAdmissibleKellyPortfolio_binaryBetReturn_iff`,
  `ProbabilityTheory.admissible_expectedLogGrowth_binaryBetReturn_le_and_eq_iff`,
  `ProbabilityTheory.isLogOptimalPortfolio_binaryKellyPortfolio`,
  `ProbabilityTheory.not_isLogOptimalPortfolio_cash_binaryBetReturn`,
  `ProbabilityTheory.exists_nontrivial_isLogOptimalPortfolio`,
  `ProbabilityTheory.exists_nontrivial_not_isLogOptimalPortfolio`

## References

* Salvatore Tirone, Maddalena Ghio, Giulia Livieri, Vittorio Giovannetti, Stefano Marmi, *Kelly
  Betting with Quantum Payoff: a continuous variable approach*, arXiv:2001.11395 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Arrow–Debreu horse-race market and Kullback–Leibler suboptimality identity -/

section HorseRaceKL

/-- Diagonal Arrow–Debreu (horse-race) gross return matrix on state space $\Omega$: betting on
outcome $i \in \Omega$ pays gross odds $o(\omega)$ when $i = \omega$ and $0$ otherwise. -/
def horseRaceReturn {Ω : Type*} [DecidableEq Ω] (o : Ω → ℝ) (i ω : Ω) : ℝ :=
  if i = ω then o ω else 0

/-- Functional definitional identity for `horseRaceReturn`. -/
lemma horseRaceReturn_def {Ω : Type*} [DecidableEq Ω] (o : Ω → ℝ) :
    horseRaceReturn o = fun i ω ↦ if i = ω then o ω else 0 := rfl

/-- Pointwise evaluation formula for `horseRaceReturn`. -/
@[simp, grind =]
lemma horseRaceReturn_apply {Ω : Type*} [DecidableEq Ω] (o : Ω → ℝ) (i ω : Ω) :
    horseRaceReturn o i ω = if i = ω then o ω else 0 := rfl

/-- In a horse-race market with odds $o$, the gross return of portfolio $w$ in state $\omega$ is
$w(\omega) \, o(\omega)$. -/
@[grind =]
lemma portfolioGrossReturn_horseRaceReturn {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w o : Ω → ℝ) (ω : Ω) :
    portfolioGrossReturn w (horseRaceReturn o) ω = w ω * o ω := by
  simp [portfolioGrossReturn_apply, horseRaceReturn_apply]

/-- In the diagonal horse-race market with strictly positive physical outcome probabilities
$p(\omega) > 0$ and strictly positive odds $o(\omega) > 0$, the log-admissible simplex domain
$\Delta_+(\Omega, R, P)$ consists strictly of interior probability vectors $w(\omega) > 0$. -/
theorem isAdmissibleKellyPortfolio_horseRaceReturn_iff
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p o w : Ω → ℝ} (hp_pos : ∀ ω, 0 < p ω) (ho_pos : ∀ ω, 0 < o ω) :
    IsAdmissibleKellyPortfolio (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω)
      (horseRaceReturn o) w ↔ IsProbDist w ∧ ∀ ω, 0 < w ω := by
  rw [← finiteWeightMeasure_def, isAdmissibleKellyPortfolio_iff]
  refine ⟨fun ⟨hw, hae, _⟩ ↦ ⟨hw, fun ω ↦ ?_⟩,
    fun ⟨hw, hw_pos⟩ ↦ ⟨hw, ae_of_all _ fun ω ↦ ?_, integrableLogGrowth_of_finite _ _⟩⟩
  · by_contra hle; push Not at hle
    have h0 : w ω = 0 := le_antisymm hle (hw.nonneg ω)
    have hP_ne : finiteWeightMeasure p {ω} ≠ 0 := by
      rw [finiteWeightMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr (hp_pos ω)).ne'
    refine hP_ne (measure_mono_null (Set.singleton_subset_iff.mpr ?_) (ae_iff.mp hae))
    change ¬ 0 < portfolioGrossReturn w (horseRaceReturn o) ω
    rw [portfolioGrossReturn_horseRaceReturn, h0, zero_mul]; exact lt_irrefl 0
  · rw [portfolioGrossReturn_horseRaceReturn]; exact mul_pos (hw_pos ω) (ho_pos ω)

/-- **Horse-Race KL Divergence Suboptimality Identity**: on a finite outcome space $\Omega$ with
strictly positive true outcome probabilities $p$, positive odds $o$, and strictly positive portfolio
weights $w$, the expected log-growth shortfall $g(p) - g(w)$ under
$P = \sum_\omega p(\omega) \delta_\omega$ equals the Kullback–Leibler divergence
`InformationTheory.klDiv P Q` against $Q = \sum_\omega w(\omega) \delta_\omega$, independent of the
payoff odds $o$. -/
theorem ofReal_expectedLogGrowth_horseRaceReturn_sub_eq_klDiv
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p w o : Ω → ℝ} (hp : IsProbDist p) (hw : IsProbDist w)
    (hp_pos : ∀ ω, 0 < p ω) (hw_pos : ∀ ω, 0 < w ω) (ho_pos : ∀ ω, 0 < o ω) :
    ENNReal.ofReal
      (expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω) (horseRaceReturn o) p -
        expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω) (horseRaceReturn o) w) =
      klDiv (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω)
        (∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω) := by
  rw [← finiteWeightMeasure_def p, ← finiteWeightMeasure_def w]
  have hP_prob : IsProbabilityMeasure (finiteWeightMeasure p) :=
    isProbabilityMeasure_finiteWeightMeasure hp.nonneg hp.sum_eq_one
  have hQ_prob : IsProbabilityMeasure (finiteWeightMeasure w) :=
    isProbabilityMeasure_finiteWeightMeasure hw.nonneg hw.sum_eq_one
  have hQ_ne : ∀ ω : Ω, finiteWeightMeasure w {ω} ≠ 0 := fun ω ↦ by
    rw [finiteWeightMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr (hw_pos ω)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne]
  congr 1
  simp only [probReal_univ, add_sub_cancel_right]
  rw [expectedLogGrowth_def, expectedLogGrowth_def, integral_finiteWeightMeasure hp.nonneg,
    integral_finiteWeightMeasure hp.nonneg, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [portfolioLogGrowth_apply, portfolioLogGrowth_apply,
    finiteWeightMeasure_real_singleton ω (hp.nonneg ω),
    finiteWeightMeasure_real_singleton ω (hw.nonneg ω),
    portfolioGrossReturn_horseRaceReturn, portfolioGrossReturn_horseRaceReturn, ← mul_sub,
    ← Real.log_div (mul_pos (hp_pos ω) (ho_pos ω)).ne' (mul_pos (hw_pos ω) (ho_pos ω)).ne',
    mul_div_mul_right _ _ (ho_pos ω).ne']

/-- **Optimality of Kelly Proportional Betting in Horse Races**: for strictly positive outcome
probabilities $p$ and strictly positive odds $o$, proportional betting $w = p$ maximizes
`expectedLogGrowth` over all strictly positive simplex portfolios $w$. -/
theorem expectedLogGrowth_horseRaceReturn_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p w o : Ω → ℝ} (hp : IsProbDist p) (hw : IsProbDist w)
    (hp_pos : ∀ ω, 0 < p ω) (hw_pos : ∀ ω, 0 < w ω) (ho_pos : ∀ ω, 0 < o ω) :
    expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω) (horseRaceReturn o) w ≤
      expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω)
        (horseRaceReturn o) p := by
  rw [← finiteWeightMeasure_def p]
  let P : Measure Ω := finiteWeightMeasure p
  have h_ae :
      (fun ω ↦ portfolioLogGrowth w (horseRaceReturn o) ω -
          portfolioLogGrowth p (horseRaceReturn o) ω) ≤ᵐ[P]
        fun ω ↦ w ω / p ω - 1 := by
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [portfolioLogGrowth_apply, portfolioLogGrowth_apply,
      portfolioGrossReturn_horseRaceReturn, portfolioGrossReturn_horseRaceReturn,
      ← Real.log_div (mul_pos (hw_pos ω) (ho_pos ω)).ne' (mul_pos (hp_pos ω) (ho_pos ω)).ne',
      mul_div_mul_right _ _ (ho_pos ω).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hw_pos ω) (hp_pos ω))
  have h_int_le :
      expectedLogGrowth P (horseRaceReturn o) w - expectedLogGrowth P (horseRaceReturn o) p ≤
        ∫ ω, (w ω / p ω - 1) ∂P := by
    rw [expectedLogGrowth_def, expectedLogGrowth_def,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite h_ae
  have h_rhs_zero : ∫ ω, (w ω / p ω - 1) ∂P = 0 := by
    rw [integral_finiteWeightMeasure hp.nonneg, dotProduct]
    have h_term : ∀ ω : Ω, p ω * (w ω / p ω - 1) = w ω - p ω := fun ω ↦ by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp_pos ω).ne']
    simp_rw [h_term]
    rw [Finset.sum_sub_distrib, hw.sum_eq_one, hp.sum_eq_one, sub_self]
  linarith

/-- Strict uniqueness of Kelly proportional betting in horse races: among strictly positive simplex
portfolios $w$, `expectedLogGrowth` matches proportional betting $p$ if and only if $w = p$. -/
theorem expectedLogGrowth_horseRaceReturn_eq_iff
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p w o : Ω → ℝ} (hp : IsProbDist p) (hw : IsProbDist w)
    (hp_pos : ∀ ω, 0 < p ω) (hw_pos : ∀ ω, 0 < w ω) (ho_pos : ∀ ω, 0 < o ω) :
    expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω) (horseRaceReturn o) w =
      expectedLogGrowth (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω) (horseRaceReturn o) p ↔
        w = p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let P : Measure Ω := finiteWeightMeasure p
  let Q : Measure Ω := finiteWeightMeasure w
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteWeightMeasure hp.nonneg hp.sum_eq_one
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_finiteWeightMeasure hw.nonneg hw.sum_eq_one
  have hkl : klDiv P Q = 0 := by
    rw [show P = ∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω from finiteWeightMeasure_def p,
      show Q = ∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω from finiteWeightMeasure_def w,
      ← ofReal_expectedLogGrowth_horseRaceReturn_sub_eq_klDiv hp hw hp_pos hw_pos ho_pos, heq,
      sub_self, ENNReal.ofReal_zero]
  have hPQ : P = Q := (klDiv_eq_zero_iff (μ := P) (ν := Q)).mp hkl
  ext ω
  calc
    w ω = Q.real {ω} := (finiteWeightMeasure_real_singleton ω (hw.nonneg ω)).symm
    _ = P.real {ω} := by rw [hPQ]
    _ = p ω := finiteWeightMeasure_real_singleton ω (hp.nonneg ω)

/-- **Kelly Proportional Betting in Horse Races**: for strictly positive physical probabilities
$p(\omega) > 0$ and arbitrary strictly positive odds $o(\omega) > 0$, proportional betting $w^* = p$
is a log-optimal portfolio (`ProbabilityTheory.IsLogOptimalPortfolio`) for `horseRaceReturn o`,
regardless of the posted odds $o$. -/
theorem isLogOptimalPortfolio_horseRaceReturn
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {p o : Ω → ℝ} (hp : IsProbDist p) (hp_pos : ∀ ω, 0 < p ω) (ho_pos : ∀ ω, 0 < o ω) :
    IsLogOptimalPortfolio (∑ ω : Ω, ENNReal.ofReal (p ω) • Measure.dirac ω)
      (horseRaceReturn o) p := by
  rw [isLogOptimalPortfolio_iff]
  refine ⟨(isAdmissibleKellyPortfolio_horseRaceReturn_iff hp_pos ho_pos).mpr ⟨hp, hp_pos⟩,
    fun w hw ↦ ?_⟩
  obtain ⟨hw_prob, hw_pos⟩ := (isAdmissibleKellyPortfolio_horseRaceReturn_iff hp_pos ho_pos).mp hw
  exact expectedLogGrowth_horseRaceReturn_le hp hw_prob hp_pos hw_pos ho_pos

end HorseRaceKL

/-! ### Closed-form binary Kelly formula and `[Nontrivial]` separation witnesses on `Bool` -/

section BinaryKelly

/-- Closed-form **binary Kelly fraction**
$f^*(p, a, b) = \frac{p b - (1 - p) a}{a b}$ for a risky wager that wins net return $+b$ with
probability $p$ and loses fraction $a \in (0, 1]$ with probability $1 - p$ against risk-free cash
(gross return $1$). -/
noncomputable def binaryKellyFraction (p a b : ℝ) : ℝ := (p * b - (1 - p) * a) / (a * b)

/-- Definitional formula for `binaryKellyFraction`. -/
lemma binaryKellyFraction_def (p a b : ℝ) :
    binaryKellyFraction p a b = (p * b - (1 - p) * a) / (a * b) := rfl

/-- Two-asset portfolio on `Bool` investing fraction `binaryKellyFraction p a b` in the risky asset
(`true`) and the complementary fraction `1 - binaryKellyFraction p a b` in risk-free cash
(`false`). -/
noncomputable def binaryKellyPortfolio (p a b : ℝ) (j : Bool) : ℝ :=
  if j then binaryKellyFraction p a b else 1 - binaryKellyFraction p a b

/-- Functional definitional identity for `binaryKellyPortfolio`. -/
lemma binaryKellyPortfolio_def (p a b : ℝ) :
    binaryKellyPortfolio p a b =
      fun j ↦ if j then binaryKellyFraction p a b else 1 - binaryKellyFraction p a b := rfl

/-- Pointwise evaluation formula for `binaryKellyPortfolio`. -/
lemma binaryKellyPortfolio_apply (p a b : ℝ) (j : Bool) :
    binaryKellyPortfolio p a b j =
      if j then binaryKellyFraction p a b else 1 - binaryKellyFraction p a b := rfl

/-- Risky-asset (`true`) weight of `binaryKellyPortfolio p a b`. -/
@[simp, grind =]
lemma binaryKellyPortfolio_true (p a b : ℝ) :
    binaryKellyPortfolio p a b true = binaryKellyFraction p a b := rfl

/-- Risk-free cash (`false`) weight of `binaryKellyPortfolio p a b`. -/
@[simp, grind =]
lemma binaryKellyPortfolio_false (p a b : ℝ) :
    binaryKellyPortfolio p a b false = 1 - binaryKellyFraction p a b := rfl

/-- When $a, b > 0$ and $0 \le p b - (1 - p) a \le a b$, `binaryKellyPortfolio p a b` belongs to
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_binaryKellyPortfolio {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h_edge_nonneg : 0 ≤ p * b - (1 - p) * a)
    (h_edge_le : p * b - (1 - p) * a ≤ a * b) :
    IsProbDist (binaryKellyPortfolio p a b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hf0 : 0 ≤ binaryKellyFraction p a b := div_nonneg h_edge_nonneg hab.le
  have hf1 : binaryKellyFraction p a b ≤ 1 := (div_le_one hab).mpr h_edge_le
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  cases j
  · simp [sub_nonneg.mpr hf1]
  · simp [hf0]

/-- Membership of `binaryKellyPortfolio p a b` in the weight range of
`Convexity.StdSimplex ℝ Bool`. -/
theorem mem_stdSimplex_binaryKellyPortfolio {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h_edge_nonneg : 0 ≤ p * b - (1 - p) * a)
    (h_edge_le : p * b - (1 - p) * a ≤ a * b) :
    binaryKellyPortfolio p a b ∈ Set.range (fun s : Convexity.StdSimplex ℝ Bool ↦ ⇑s.weights) :=
  isProbDist_iff_mem_stdSimplex.mp
    (isProbDist_binaryKellyPortfolio ha hb h_edge_nonneg h_edge_le)

/-- Gross return matrix on `Bool` for a binary Kelly market: asset `false` is risk-free cash with
gross return $1$, while asset `true` has gross return $1 + b$ on outcome `true` and $1 - a$ on
outcome `false`. -/
def binaryBetReturn (a b : ℝ) (j ω : Bool) : ℝ := if j then (if ω then 1 + b else 1 - a) else 1

/-- Functional definitional identity for `binaryBetReturn`. -/
lemma binaryBetReturn_def (a b : ℝ) :
    binaryBetReturn a b = fun j ω ↦ if j then (if ω then 1 + b else 1 - a) else 1 := rfl

/-- Pointwise evaluation formula for `binaryBetReturn`. -/
@[simp, grind =]
lemma binaryBetReturn_apply (a b : ℝ) (j ω : Bool) :
    binaryBetReturn a b j ω = if j then (if ω then 1 + b else 1 - a) else 1 := rfl

private lemma bernoulliBool_eq_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false =
      bernoulliMeasure true false ⟨p, hp0, hp1⟩ := by
  rw [bernoulliMeasure_def, ENNReal.ofReal_eq_coe_nnreal hp0,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
  rfl

/-- Characterization of `IsAdmissibleKellyPortfolio` in the binary wager market (`0 < p < 1`,
`b > 0`, including full loss `a = 1`): a portfolio `w : Bool → ℝ` is log-admissible if and only if
`IsProbDist w` and `w true * a < 1`. -/
theorem isAdmissibleKellyPortfolio_binaryBetReturn_iff {p a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) {w : Bool → ℝ} :
    IsAdmissibleKellyPortfolio
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false)
      (binaryBetReturn a b) w ↔ IsProbDist w ∧ w true * a < 1 := by
  rw [bernoulliBool_eq_bernoulliMeasure hp0.le hp1.le, isAdmissibleKellyPortfolio_iff]
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  have hG_t : ∀ u : Bool → ℝ, IsProbDist u →
      portfolioGrossReturn u (binaryBetReturn a b) true = 1 + u true * b := fun u hu ↦ by
    have hsum : u true + u false = 1 := by simpa [Fintype.sum_bool] using hu.sum_eq_one
    rw [portfolioGrossReturn_apply, Fintype.sum_bool]; dsimp [binaryBetReturn]; linarith
  have hG_f : ∀ u : Bool → ℝ, IsProbDist u →
      portfolioGrossReturn u (binaryBetReturn a b) false = 1 - u true * a := fun u hu ↦ by
    have hsum : u true + u false = 1 := by simpa [Fintype.sum_bool] using hu.sum_eq_one
    rw [portfolioGrossReturn_apply, Fintype.sum_bool]; dsimp [binaryBetReturn]; linarith
  refine ⟨fun ⟨hw, hae, _⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_, integrableLogGrowth_of_finite _ _⟩⟩
  · by_contra hge; push Not at hge
    have hP_false_ne : P {false} ≠ 0 := by
      rw [show P = ENNReal.ofReal p • Measure.dirac true +
        ENNReal.ofReal (1 - p) • Measure.dirac false from
          (bernoulliBool_eq_bernoulliMeasure hp0.le hp1.le).symm]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton false),
        Set.indicator_apply, Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, smul_eq_mul,
        mul_zero, zero_add, Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'
    refine hP_false_ne (measure_mono_null (Set.singleton_subset_iff.mpr ?_) (ae_iff.mp hae))
    change ¬ 0 < portfolioGrossReturn w (binaryBetReturn a b) false; rw [hG_f w hw]; linarith
  · refine ae_of_all P fun ω ↦ by
      cases ω
      · rw [hG_f w hw]; linarith
      · rw [hG_t w hw]; nlinarith [hw.nonneg true, hp0]

/-- **Sharp Optimality and Uniqueness of the Binary Kelly Portfolio on `IsAdmissibleKellyPortfolio`
(including `a = 1`)**: for `0 < p < 1`, `0 < a ≤ 1`, `b > 0`, and `0 < p * b - (1 - p) * a < a * b`,
`binaryKellyPortfolio p a b` is the unique log-optimal portfolio across all log-admissible
portfolios. -/
theorem admissible_expectedLogGrowth_binaryBetReturn_le_and_eq_iff {p a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (h_edge_pos : 0 < p * b - (1 - p) * a) (h_edge_lt : p * b - (1 - p) * a < a * b) :
    let P : Measure Bool :=
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
    IsAdmissibleKellyPortfolio P (binaryBetReturn a b) (binaryKellyPortfolio p a b) ∧
      (∀ w, IsAdmissibleKellyPortfolio P (binaryBetReturn a b) w →
        expectedLogGrowth P (binaryBetReturn a b) w ≤
          expectedLogGrowth P (binaryBetReturn a b) (binaryKellyPortfolio p a b)) ∧
      ∀ w, IsAdmissibleKellyPortfolio P (binaryBetReturn a b) w →
        (expectedLogGrowth P (binaryBetReturn a b) w =
          expectedLogGrowth P (binaryBetReturn a b) (binaryKellyPortfolio p a b) ↔
            w = binaryKellyPortfolio p a b) := by
  intro P
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hab_pos : 0 < a + b := add_pos ha0 hb
  have hwStar_prob : IsProbDist (binaryKellyPortfolio p a b) :=
    isProbDist_binaryKellyPortfolio ha0 hb h_edge_pos.le h_edge_lt.le
  have hf_lt1 : binaryKellyFraction p a b < 1 := (div_lt_one (mul_pos ha0 hb)).mpr h_edge_lt
  have hwStar_adm :
      IsAdmissibleKellyPortfolio P (binaryBetReturn a b) (binaryKellyPortfolio p a b) :=
    (isAdmissibleKellyPortfolio_binaryBetReturn_iff hp0 hp1 hb).mpr
      ⟨hwStar_prob, by rw [binaryKellyPortfolio_true]; nlinarith [ha1]⟩
  have hP_eq : P = bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩ :=
    bernoulliBool_eq_bernoulliMeasure hp0.le hp1.le
  have h_diff : ∀ w, IsAdmissibleKellyPortfolio P (binaryBetReturn a b) w →
      expectedLogGrowth P (binaryBetReturn a b) w -
        expectedLogGrowth P (binaryBetReturn a b) (binaryKellyPortfolio p a b) =
        p * Real.log (a * (1 + w true * b) / (p * (a + b))) +
          (1 - p) * Real.log (b * (1 - w true * a) / ((1 - p) * (a + b))) := fun w hw ↦ by
    obtain ⟨hw_prob, hw_lt⟩ := (isAdmissibleKellyPortfolio_binaryBetReturn_iff hp0 hp1 hb).mp hw
    have hw_sum : w true + w false = 1 := by simpa [Fintype.sum_bool] using hw_prob.sum_eq_one
    have hGw_t : portfolioGrossReturn w (binaryBetReturn a b) true = 1 + w true * b := by
      rw [portfolioGrossReturn_apply, Fintype.sum_bool]; dsimp [binaryBetReturn]; linarith
    have hGw_f : portfolioGrossReturn w (binaryBetReturn a b) false = 1 - w true * a := by
      rw [portfolioGrossReturn_apply, Fintype.sum_bool]; dsimp [binaryBetReturn]; linarith
    have hGs_t : portfolioGrossReturn (binaryKellyPortfolio p a b) (binaryBetReturn a b) true =
        p * (a + b) / a := by
      rw [portfolioGrossReturn_apply, Fintype.sum_bool]
      dsimp [binaryKellyPortfolio, binaryBetReturn, binaryKellyFraction]
      field_simp [ha0.ne', hb.ne']; ring
    have hGs_f : portfolioGrossReturn (binaryKellyPortfolio p a b) (binaryBetReturn a b) false =
        (1 - p) * (a + b) / b := by
      rw [portfolioGrossReturn_apply, Fintype.sum_bool]
      dsimp [binaryKellyPortfolio, binaryBetReturn, binaryKellyFraction]
      field_simp [ha0.ne', hb.ne']; ring
    have hwt_pos : 0 < 1 + w true * b := by nlinarith [hw_prob.nonneg true]
    have hwf_pos : 0 < 1 - w true * a := by linarith
    have hst_pos : 0 < p * (a + b) / a := div_pos (mul_pos hp0 hab_pos) ha0
    have hsf_pos : 0 < (1 - p) * (a + b) / b := div_pos (mul_pos hp1_pos hab_pos) hb
    rw [expectedLogGrowth_def, expectedLogGrowth_def, hP_eq,
      integral_bernoulliMeasure, integral_bernoulliMeasure]
    simp only [portfolioLogGrowth_apply]
    rw [hGw_t, hGw_f, hGs_t, hGs_f, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hl1 : Real.log (1 + w true * b) - Real.log (p * (a + b) / a) =
        Real.log (a * (1 + w true * b) / (p * (a + b))) := by
      rw [← Real.log_div hwt_pos.ne' hst_pos.ne']; congr 1
      field_simp [ha0.ne', hp0.ne', hab_pos.ne']
    have hl2 : Real.log (1 - w true * a) - Real.log ((1 - p) * (a + b) / b) =
        Real.log (b * (1 - w true * a) / ((1 - p) * (a + b))) := by
      rw [← Real.log_div hwf_pos.ne' hsf_pos.ne']; congr 1
      field_simp [hb.ne', hp1_pos.ne', hab_pos.ne']
    calc p * Real.log (1 + w true * b) + (1 - p) * Real.log (1 - w true * a) -
            (p * Real.log (p * (a + b) / a) + (1 - p) * Real.log ((1 - p) * (a + b) / b))
        = p * (Real.log (1 + w true * b) - Real.log (p * (a + b) / a)) +
            (1 - p) * (Real.log (1 - w true * a) - Real.log ((1 - p) * (a + b) / b)) := by ring
      _ = p * Real.log (a * (1 + w true * b) / (p * (a + b))) +
            (1 - p) * Real.log (b * (1 - w true * a) / ((1 - p) * (a + b))) := by rw [hl1, hl2]
  refine ⟨hwStar_adm, fun w hw ↦ ?_, fun w hw ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  · obtain ⟨hw_prob, hw_lt⟩ := (isAdmissibleKellyPortfolio_binaryBetReturn_iff hp0 hp1 hb).mp hw
    let u₁ := a * (1 + w true * b) / (p * (a + b))
    let u₀ := b * (1 - w true * a) / ((1 - p) * (a + b))
    have hu₁_pos : 0 < u₁ :=
      div_pos (mul_pos ha0 (by nlinarith [hw_prob.nonneg true])) (mul_pos hp0 hab_pos)
    have hu₀_pos : 0 < u₀ := div_pos (mul_pos hb (by linarith)) (mul_pos hp1_pos hab_pos)
    have h_ub : p * Real.log u₁ + (1 - p) * Real.log u₀ ≤ p * (u₁ - 1) + (1 - p) * (u₀ - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₁_pos) hp0.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₀_pos) hp1_pos.le)
    have h_zero : p * (u₁ - 1) + (1 - p) * (u₀ - 1) = 0 := by
      dsimp [u₁, u₀]; field_simp [hp0.ne', hp1_pos.ne', hab_pos.ne']; ring
    linarith [h_diff w hw]
  · obtain ⟨hw_prob, hw_lt⟩ := (isAdmissibleKellyPortfolio_binaryBetReturn_iff hp0 hp1 hb).mp hw
    let u₁ := a * (1 + w true * b) / (p * (a + b))
    let u₀ := b * (1 - w true * a) / ((1 - p) * (a + b))
    have hu₁_pos : 0 < u₁ :=
      div_pos (mul_pos ha0 (by nlinarith [hw_prob.nonneg true])) (mul_pos hp0 hab_pos)
    have hu₀_pos : 0 < u₀ := div_pos (mul_pos hb (by linarith)) (mul_pos hp1_pos hab_pos)
    have h_eq0 : p * Real.log u₁ + (1 - p) * Real.log u₀ = 0 := by linarith [h_diff w hw]
    have h_zero : p * (u₁ - 1) + (1 - p) * (u₀ - 1) = 0 := by
      dsimp [u₁, u₀]; field_simp [hp0.ne', hp1_pos.ne', hab_pos.ne']; ring
    have hu₁_eq1 : u₁ = 1 := by
      by_contra hne
      have hlt_sum : p * Real.log u₁ + (1 - p) * Real.log u₀ <
          p * (u₁ - 1) + (1 - p) * (u₀ - 1) :=
        add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hu₁_pos hne) hp0)
          (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₀_pos) hp1_pos.le); linarith
    have hw_true : w true = binaryKellyFraction p a b := by
      dsimp [u₁, binaryKellyFraction] at hu₁_eq1 ⊢
      have h1 : a * (1 + w true * b) = p * (a + b) :=
        (div_eq_one_iff_eq (mul_pos hp0 hab_pos).ne').mp hu₁_eq1
      field_simp [ha0.ne', hb.ne']; linarith
    have hw_sum : w true + w false = 1 := by simpa [Fintype.sum_bool] using hw_prob.sum_eq_one
    ext j; cases j
    · simp [binaryKellyPortfolio_false]; linarith
    · simp [binaryKellyPortfolio_true, hw_true]

/-- **Optimality of the Binary Kelly Portfolio**: on `Bool` under Bernoulli probability
$p \in (0, 1)$ with loss fraction $a \in (0, 1]$ (including full loss $a = 1$), gain $b > 0$, and
strictly interior positive edge $0 < p b - (1 - p) a < a b$, `binaryKellyPortfolio p a b` is a
log-optimal portfolio for `binaryBetReturn a b`. -/
theorem isLogOptimalPortfolio_binaryKellyPortfolio {p a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (h_edge_pos : 0 < p * b - (1 - p) * a) (h_edge_lt : p * b - (1 - p) * a < a * b) :
    IsLogOptimalPortfolio
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false)
      (binaryBetReturn a b) (binaryKellyPortfolio p a b) := by
  have hadm := admissible_expectedLogGrowth_binaryBetReturn_le_and_eq_iff hp0 hp1 ha0 ha1 hb
    h_edge_pos h_edge_lt
  exact isLogOptimalPortfolio_iff.mpr ⟨hadm.1, hadm.2.1⟩

/-- **Strict Suboptimality of Pure Cash under Positive Edge**: when $0 < p < 1$, $a \le 1$,
$b \ge -1$, and $p b - (1 - p) a > 0$, pure cash (`fun j : Bool ↦ if j then 0 else 1`) is **not**
a log-optimal portfolio for `binaryBetReturn a b`. -/
theorem not_isLogOptimalPortfolio_cash_binaryBetReturn {p a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha1 : a ≤ 1) (hb : -1 ≤ b)
    (h_edge_pos : 0 < p * b - (1 - p) * a) :
    ¬ IsLogOptimalPortfolio
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false)
      (binaryBetReturn a b) (fun j : Bool ↦ if j then 0 else 1) := by
  rw [bernoulliBool_eq_bernoulliMeasure hp0.le hp1.le]
  let P : Measure Bool := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  let wCash : Bool → ℝ := fun j ↦ if j then 0 else 1
  have hG_cash : ∀ ω : Bool, portfolioGrossReturn wCash (binaryBetReturn a b) ω = 1 :=
    fun ω ↦ by simp [portfolioGrossReturn_apply, wCash]
  have hwCash : IsAdmissibleKellyPortfolio P (binaryBetReturn a b) wCash :=
    isAdmissibleKellyPortfolio_iff.mpr
      ⟨isProbDist_iff.mpr ⟨fun j ↦ by cases j <;> simp [wCash], by simp [wCash]⟩,
        ae_of_all _ fun ω ↦ by rw [hG_cash ω]; exact zero_lt_one,
        integrableLogGrowth_of_finite (binaryBetReturn a b) wCash⟩
  have hR_nonneg : ∀ j : Bool, 0 ≤ᵐ[P] binaryBetReturn a b j := fun j ↦
    ae_of_all _ fun ω ↦ by cases j <;> cases ω <;> simp [binaryBetReturn] <;> linarith
  intro hopt
  have hkt := (isLogOptimalPortfolio_iff_integral_div_le_one hwCash hR_nonneg
    (fun _ ↦ Integrable.of_finite)).mp hopt true
  rw [integral_bernoulliMeasure, hG_cash true, hG_cash false, smul_eq_mul, smul_eq_mul] at hkt
  dsimp [binaryBetReturn] at hkt; linarith

/-- Positive `[Nontrivial]` witness for `ProbabilityTheory.IsLogOptimalPortfolio` on `Bool`. -/
theorem exists_nontrivial_isLogOptimalPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (wStar : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsLogOptimalPortfolio P R wStar :=
  ⟨_, binaryBetReturn (1 / 2) 1, binaryKellyPortfolio (3 / 5) (1 / 2) 1,
    bernoulliBool_eq_bernoulliMeasure (p := 3 / 5) (by norm_num) (by norm_num) ▸ inferInstance,
    inferInstance,
    isLogOptimalPortfolio_binaryKellyPortfolio (p := 3 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative `[Nontrivial]` witness for `ProbabilityTheory.IsLogOptimalPortfolio` on `Bool`
exhibiting a genuine log-admissible portfolio (`IsAdmissibleKellyPortfolio P R w`) that fails
log-optimality. -/
theorem exists_nontrivial_not_isLogOptimalPortfolio :
    ∃ (P : Measure Bool) (R : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ Nontrivial Bool ∧ IsAdmissibleKellyPortfolio P R w ∧
        ¬ IsLogOptimalPortfolio P R w :=
  ⟨_, binaryBetReturn (1 / 2) 1, fun j ↦ if j then 0 else 1,
    bernoulliBool_eq_bernoulliMeasure (p := 3 / 5) (by norm_num) (by norm_num) ▸ inferInstance,
    inferInstance,
    (isAdmissibleKellyPortfolio_binaryBetReturn_iff (p := 3 / 5) (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)).mpr
      ⟨isProbDist_iff.mpr ⟨fun j ↦ by cases j <;> simp, by simp⟩, by norm_num⟩,
    not_isLogOptimalPortfolio_cash_binaryBetReturn (p := 3 / 5) (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end BinaryKelly
end ProbabilityTheory
