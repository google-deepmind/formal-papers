module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.MarkovKernelIteration
public import PaperLib.Probability.Decision.MarkovDecisionProcess.TemporalDifferenceIterates

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Lagged Martingale Residual and Bellman Drift Decomposition for Aggregated TD(0)

This module develops the $k_0$-step lagged martingale residual decomposition and Bellman drift
bounds for asynchronous tabular TD(0) stochastic approximation with state aggregation
$\phi : X \to Y$:

1. **Multi-step fiber visitation probability (`ProbabilityTheory.fiberHitProb`)**:
   - Probability $\bar{p}_{k_0}(x_0, y) = \sum_{\phi(x') = y} K^{k_0}(x_0, x')$ of hitting the
     fiber $\phi^{-1}(\{y\})$ after $k_0$ Markov transitions, bounded in $[0, 1]$.
2. **Lagged stochastic update, conditional expectation, and martingale residual**:
   - `ProbabilityTheory.tdLagUpdate`: $k_0$-lagged indicator-gated TD(0) increment evaluating the
     value table at step $s = t - k_0$ along $(Z_t, Z_{t+1})$.
   - `ProbabilityTheory.tdLagCondExp`: explicit $\mathcal{F}_s$-measurable conditional expectation
     of `tdLagUpdate` under $K^{k_0}$ and $K$.
   - `ProbabilityTheory.tdLagResidual`: zero-mean lagged martingale residual `tdLagUpdate -
     tdLagCondExp`, proved strongly $\mathcal{F}_{t+1}$-measurable
     (`ProbabilityTheory.stronglyMeasurable_tdLagResidual`), uniformly bounded by $4 M_r / (1 -
     \gamma)$ (`ProbabilityTheory.abs_tdLagResidual_le`), and conditionally centered given
     $\mathcal{F}_{t - k_0}$ for $t \ge k_0$ (`ProbabilityTheory.condExp_tdLagResidual_eq_zero`).
3. **One-step contraction-drift inequality (`ProbabilityTheory.tdLag_drift_bound`)**:
   - Deterministic pointwise drift comparison expressing $e_{t+1}(y) - (1 - \eta_t \bar{p}_t)
     e_t(y) - \eta_t m_{t, y}$ in terms of Bellman contraction $\gamma E_t$, fiber oscillation
     $(1 + \gamma) \varepsilon_{\mathrm{osc}}$, and $k_0$-lag table drift $4 \eta_t D_t$.

## Main declarations

* `ProbabilityTheory.fiberHitProb`, `ProbabilityTheory.fiberHitProb_def`,
  `ProbabilityTheory.fiberHitProb_zero`, `ProbabilityTheory.fiberHitProb_nonneg`,
  `ProbabilityTheory.fiberHitProb_le_one`
* `ProbabilityTheory.tdLagUpdate`, `ProbabilityTheory.tdLagUpdate_def`,
  `ProbabilityTheory.tdLagCondExp`, `ProbabilityTheory.tdLagCondExp_def`,
  `ProbabilityTheory.tdLagResidual`, `ProbabilityTheory.tdLagResidual_def`,
  `ProbabilityTheory.tdLagResidual_apply`
* `ProbabilityTheory.stronglyMeasurable_tdLagResidual`,
  `ProbabilityTheory.abs_tdLagResidual_le`,
  `ProbabilityTheory.condExp_tdLagResidual_eq_zero`
* `ProbabilityTheory.tdLag_drift_bound`

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measurable_of_discrete {X α : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace α] (f : X → α) : Measurable f :=
  fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _

private lemma integrable_comp_finite {Ω X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    {Z : Ω → X} (hZ : Measurable Z) (f : X → ℝ) :
    Integrable (fun ω ↦ f (Z ω)) P := by
  cases nonempty_fintype X
  have hmeas : StronglyMeasurable (fun ω ↦ f (Z ω)) :=
    ((measurable_of_discrete f).comp hZ).stronglyMeasurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ x : X, |f x|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ (Z ω))

private lemma condExp_finset_sum_ae {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change P[(0 : Ω → ℝ) | m] =ᵐ[P] (0 : Ω → ℝ)
    exact Filter.EventuallyEq.of_eq condExp_zero
  | @insert a s has ih =>
    have ha : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
      have hfn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
      rw [hfn]
      exact integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert has]
    rw [hfn]
    have hadd := condExp_add ha hs m
    filter_upwards [hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))] with ω h1 h2
    simp only [Pi.add_apply, Finset.sum_insert has] at h1 ⊢
    rw [h1, h2]

/-- Multi-step fiber visitation probability
$\bar{p}_{k_0}(x_0, y) = \sum_{x' \in X} \mathbf{1}_{\{\phi(x') = y\}} K^{k_0}(x_0, x')$. -/
def fiberHitProb {X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (k₀ : ℕ) (x₀ : X) (y : Y) : ℝ :=
  ∑ x' : X, if φ x' = y then (markovPow K k₀ x₀ x').toReal else 0

/-- Definitional unfolding of `ProbabilityTheory.fiberHitProb`. -/
lemma fiberHitProb_def {X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (k₀ : ℕ) (x₀ : X) (y : Y) :
    fiberHitProb K φ k₀ x₀ y =
      ∑ x' : X, if φ x' = y then (markovPow K k₀ x₀ x').toReal else 0 := by rfl

/-- Zero-lag evaluation `fiberHitProb K φ 0 x₀ y`. -/
@[simp]
lemma fiberHitProb_zero {X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (x₀ : X) (y : Y) :
    fiberHitProb K φ 0 x₀ y = if φ x₀ = y then 1 else 0 := by
  classical
  simp only [fiberHitProb, markovPow_zero, PMF.pure_apply]
  have hterm : ∀ x' : X,
      (if φ x' = y then (if x' = x₀ then (1 : ℝ≥0∞) else 0).toReal else 0) =
        if x' = x₀ then (if φ x₀ = y then 1 else 0) else 0 := fun x' ↦ by
    by_cases hxx : x' = x₀
    · subst hxx; simp
    · simp [hxx]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Nonnegativity of `ProbabilityTheory.fiberHitProb`. -/
lemma fiberHitProb_nonneg {X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (k₀ : ℕ) (x₀ : X) (y : Y) :
    0 ≤ fiberHitProb K φ k₀ x₀ y :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Upper bound `fiberHitProb K φ k₀ x₀ y ≤ 1`. -/
lemma fiberHitProb_le_one {X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (k₀ : ℕ) (x₀ : X) (y : Y) :
    fiberHitProb K φ k₀ x₀ y ≤ 1 := by
  calc
    fiberHitProb K φ k₀ x₀ y ≤ ∑ x' : X, (markovPow K k₀ x₀ x').toReal := by
      refine Finset.sum_le_sum fun x' _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal_eq_one (markovPow K k₀ x₀)

/-- Lagged stochastic TD(0) update increment evaluating the iterate table at time $s = t - k_0$
along the transition $(Z_t, Z_{t+1})$. -/
def tdLagUpdate {Ω X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ : ℝ)
    (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) : ℝ :=
  let Qs := tdIterates φ r γ η 0 (fun n ↦ Z n ω) (t - k₀)
  (if φ (Z t ω) = y then (1 : ℝ) else 0) * (r (Z t ω) + γ * Qs (φ (Z (t + 1) ω)) - Qs y)

/-- Definitional unfolding of `ProbabilityTheory.tdLagUpdate`. -/
lemma tdLagUpdate_def {Ω X Y : Type*} [DecidableEq Y] (φ : X → Y) (r : X → ℝ) (γ : ℝ)
    (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    tdLagUpdate φ r γ η Z k₀ t y ω =
      let Qs := tdIterates φ r γ η 0 (fun n ↦ Z n ω) (t - k₀)
      (if φ (Z t ω) = y then (1 : ℝ) else 0) * (r (Z t ω) + γ * Qs (φ (Z (t + 1) ω)) - Qs y) := by
  rfl

/-- Explicit $\mathcal{F}_{t - k_0}$-measurable conditional expectation of `tdLagUpdate` across a
$k_0$-step Markov lag. -/
def tdLagCondExp {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) : ℝ :=
  let Qs := tdIterates φ r γ η 0 (fun n ↦ Z n ω) (t - k₀)
  ∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z (t - k₀) ω) x').toReal else 0) *
    (r x' + γ * (∑ x'' : X, (K x' x'').toReal * Qs (φ x'')) - Qs y)

/-- Definitional unfolding of `ProbabilityTheory.tdLagCondExp`. -/
lemma tdLagCondExp_def {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    tdLagCondExp K φ r γ η Z k₀ t y ω =
      let Qs := tdIterates φ r γ η 0 (fun n ↦ Z n ω) (t - k₀)
      ∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z (t - k₀) ω) x').toReal else 0) *
        (r x' + γ * (∑ x'' : X, (K x' x'').toReal * Qs (φ x'')) - Qs y) := by
  rfl

/-- Zero-mean $k_0$-lagged TD(0) martingale residual `tdLagUpdate - tdLagCondExp`. -/
def tdLagResidual {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X) (φ : X → Y)
    (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) : ℝ :=
  tdLagUpdate φ r γ η Z k₀ t y ω - tdLagCondExp K φ r γ η Z k₀ t y ω

/-- Definitional unfolding of `ProbabilityTheory.tdLagResidual`. -/
lemma tdLagResidual_def {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X)
    (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) :
    tdLagResidual K φ r γ η Z k₀ t y = fun ω ↦
      tdLagUpdate φ r γ η Z k₀ t y ω - tdLagCondExp K φ r γ η Z k₀ t y ω := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.tdLagResidual`. -/
@[simp]
lemma tdLagResidual_apply {Ω X Y : Type*} [Fintype X] [DecidableEq Y] (K : X → PMF X)
    (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (Z : ℕ → Ω → X) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    tdLagResidual K φ r γ η Z k₀ t y ω =
      tdLagUpdate φ r γ η Z k₀ t y ω - tdLagCondExp K φ r γ η Z k₀ t y ω := by
  rfl

private lemma measurable_tdLagUpdate {Ω X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite Y] [DecidableEq Y]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (k₀ t : ℕ) (y : Y) :
    Measurable[ℱ (t + 1)] (tdLagUpdate φ r γ η Z k₀ t y) := by
  cases nonempty_fintype Y
  set s : ℕ := t - k₀
  have hZt : Measurable[ℱ (t + 1)] (Z t) := (hZ t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hZt1 : Measurable[ℱ (t + 1)] (Z (t + 1)) := hZ (t + 1)
  have hQs_t1 : ∀ y', Measurable[ℱ (t + 1)]
      (fun ω ↦ tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y') :=
    fun y' ↦ (measurable_tdIterates hZ φ r γ η 0 s y').mono
      (ℱ.mono (by omega : s ≤ t + 1)) le_rfl
  have hind : Measurable[ℱ (t + 1)] (fun ω ↦ if φ (Z t ω) = y then (1 : ℝ) else 0) :=
    (measurable_of_discrete (fun x : X ↦ if φ x = y then (1 : ℝ) else 0)).comp hZt
  have hr_m : Measurable[ℱ (t + 1)] (fun ω ↦ r (Z t ω)) := (measurable_of_discrete r).comp hZt
  have hQnext : Measurable[ℱ (t + 1)]
      (fun ω ↦ tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ (Z (t + 1) ω))) := by
    have heq : (fun ω ↦ tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ (Z (t + 1) ω))) =
        fun ω ↦ ∑ y' : Y, (if φ (Z (t + 1) ω) = y' then (1 : ℝ) else 0) *
          tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y' := by
      ext ω; simp [ite_mul, Finset.sum_ite_eq]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun y' _ ↦ ?_
    exact ((measurable_of_discrete (fun x : X ↦ if φ x = y' then (1 : ℝ) else 0)).comp
      hZt1).mul (hQs_t1 y')
  exact hind.mul ((hr_m.add (measurable_const.mul hQnext)).sub (hQs_t1 y))

private lemma measurable_tdLagCondExp {Ω X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X] [Finite Y] [DecidableEq Y]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (k₀ t : ℕ) (y : Y) :
    Measurable[ℱ (t - k₀)] (tdLagCondExp K φ r γ η Z k₀ t y) := by
  set s : ℕ := t - k₀
  have hQs_meas : ∀ y' : Y, Measurable[ℱ s]
      (fun ω ↦ tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y') :=
    fun y' ↦ measurable_tdIterates hZ φ r γ η 0 s y'
  refine Finset.measurable_sum Finset.univ fun x' _ ↦ ?_
  have hw : Measurable[ℱ s]
      (fun ω ↦ if φ x' = y then (markovPow K k₀ (Z s ω) x').toReal else 0) :=
    (measurable_of_discrete fun x : X ↦
      if φ x' = y then (markovPow K k₀ x x').toReal else 0).comp (hZ s)
  have hsum : Measurable[ℱ s] (fun ω ↦ ∑ x'' : X, (K x' x'').toReal *
      tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')) :=
    Finset.measurable_sum Finset.univ fun x'' _ ↦ measurable_const.mul (hQs_meas (φ x''))
  exact hw.mul ((measurable_const.add (measurable_const.mul hsum)).sub (hQs_meas y))

private lemma abs_tdLagUpdate_le {Ω X Y : Type*} [DecidableEq Y]
    (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ} {η : ℕ → ℝ} (Z : ℕ → Ω → X)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    |tdLagUpdate φ r γ η Z k₀ t y ω| ≤ 2 * M_r / (1 - γ) := by
  set s : ℕ := t - k₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hQ0 : ∀ y' : Y, |(0 : Y → ℝ) y'| ≤ M_r / (1 - γ) := fun _ ↦ by
    simp [div_nonneg hMr0 h1γ.le]
  have hQs_bdd : ∀ y', |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y'| ≤ M_r / (1 - γ) :=
    fun y' ↦ abs_tdIterates_le hγ0 hγ1 hMr0 hr hQ0 hη _ s y'
  dsimp only [tdLagUpdate]
  split_ifs
  · rw [one_mul]
    calc
      |r (Z t ω) + γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ (Z (t + 1) ω)) -
          tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y| ≤
          |r (Z t ω)| + γ * |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ (Z (t + 1) ω))| +
            |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y| :=
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_of_nonneg hγ0])) le_rfl)
      _ ≤ M_r + γ * (M_r / (1 - γ)) + M_r / (1 - γ) :=
        add_le_add (add_le_add (hr _) (mul_le_mul_of_nonneg_left (hQs_bdd _) hγ0)) (hQs_bdd y)
      _ = 2 * M_r / (1 - γ) := by field_simp [h1γ.ne']; ring
  · rw [zero_mul, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hMr0) h1γ.le

private lemma abs_tdLagCondExp_le {Ω X Y : Type*} [Fintype X] [DecidableEq Y]
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ} {η : ℕ → ℝ} (Z : ℕ → Ω → X)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    |tdLagCondExp K φ r γ η Z k₀ t y ω| ≤ 2 * M_r / (1 - γ) := by
  set s : ℕ := t - k₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hQ0 : ∀ y' : Y, |(0 : Y → ℝ) y'| ≤ M_r / (1 - γ) := fun _ ↦ by
    simp [div_nonneg hMr0 h1γ.le]
  have hQs_bdd : ∀ y', |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y'| ≤ M_r / (1 - γ) :=
    fun y' ↦ abs_tdIterates_le hγ0 hγ1 hMr0 hr hQ0 hη _ s y'
  dsimp only [tdLagCondExp]
  calc
    |∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z s ω) x').toReal else 0) *
        (r x' + γ * (∑ x'' : X, (K x' x'').toReal *
          tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')) -
          tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y)| ≤
        ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal * (2 * M_r / (1 - γ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ ?_)
      split_ifs
      · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsum_K : |∑ x'' : X, (K x' x'').toReal *
            tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')| ≤ M_r / (1 - γ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have heq_abs : ∑ x'' : X, |(K x' x'').toReal *
              tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')| =
              ∑ x'' : X, (K x' x'').toReal *
                |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')| :=
            Finset.sum_congr rfl fun x'' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          rw [heq_abs]
          exact PMF.sum_toReal_mul_le (K x') Finset.univ (div_nonneg hMr0 h1γ.le)
            fun x'' _ ↦ hQs_bdd (φ x'')
        calc
          |r x' + γ * (∑ x'' : X, (K x' x'').toReal *
              tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')) -
              tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y| ≤
              M_r + γ * (M_r / (1 - γ)) + M_r / (1 - γ) := by
            refine (abs_sub _ _).trans (add_le_add ?_ (hQs_bdd y))
            refine (abs_add_le _ _).trans (add_le_add (hr x') ?_)
            rw [abs_mul, abs_of_nonneg hγ0]
            exact mul_le_mul_of_nonneg_left hsum_K hγ0
          _ = 2 * M_r / (1 - γ) := by field_simp [h1γ.ne']; ring
      · rw [zero_mul, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg (mul_nonneg (by norm_num) hMr0) h1γ.le)
    _ = 2 * M_r / (1 - γ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The $k_0$-lagged TD(0) residual `tdLagResidual K φ r γ η Z k₀ t y` is strongly
$\mathcal{F}_{t+1}$-measurable. -/
theorem stronglyMeasurable_tdLagResidual {Ω X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X] [Finite Y] [DecidableEq Y]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) (γ : ℝ) (η : ℕ → ℝ) (k₀ t : ℕ) (y : Y) :
    StronglyMeasurable[ℱ (t + 1)] (tdLagResidual K φ r γ η Z k₀ t y) :=
  ((measurable_tdLagUpdate hZ φ r γ η k₀ t y).sub
    ((measurable_tdLagCondExp hZ K φ r γ η k₀ t y).mono
      (ℱ.mono (by omega : t - k₀ ≤ t + 1)) le_rfl)).stronglyMeasurable

/-- Uniform deterministic bound `|tdLagResidual K φ r γ η Z k₀ t y ω| ≤ 4 * M_r / (1 - γ)`. -/
theorem abs_tdLagResidual_le {Ω X Y : Type*} [Fintype X] [DecidableEq Y]
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ} {η : ℕ → ℝ} (Z : ℕ → Ω → X)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (k₀ t : ℕ) (y : Y) (ω : Ω) :
    |tdLagResidual K φ r γ η Z k₀ t y ω| ≤ 4 * M_r / (1 - γ) :=
  (abs_sub _ _).trans ((add_le_add
    (abs_tdLagUpdate_le φ r Z hγ0 hγ1 hMr0 hr hη k₀ t y ω)
    (abs_tdLagCondExp_le K φ r Z hγ0 hγ1 hMr0 hr hη k₀ t y ω)).trans_eq (by ring))

/-- **Zero-mean $k_0$-lagged TD(0) residual**: for every $t \ge k_0$, the conditional expectation
of `tdLagResidual K φ r γ η Z k₀ t y` given $\mathcal{F}_{t - k_0}$ vanishes almost surely. -/
theorem condExp_tdLagResidual_eq_zero {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    [Finite Y] [DecidableEq Y] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (K : X → PMF X)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (φ : X → Y) (r : X → ℝ) {γ M_r : ℝ} {η : ℕ → ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hMr0 : 0 ≤ M_r) (hr : ∀ x, |r x| ≤ M_r)
    (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) {k₀ t : ℕ} (htk : k₀ ≤ t) (y : Y) :
    P[tdLagResidual K φ r γ η Z k₀ t y | ℱ (t - k₀)] =ᵐ[P] 0 := by
  cases nonempty_fintype Y
  set s : ℕ := t - k₀
  have hts : s + k₀ = t := Nat.sub_add_cancel htk
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hQ0 : ∀ y' : Y, |(0 : Y → ℝ) y'| ≤ M_r / (1 - γ) := fun _ ↦ by
    simp [div_nonneg hMr0 h1γ.le]
  have hQs_bdd : ∀ ω y', |tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y'| ≤ M_r / (1 - γ) :=
    fun ω y' ↦ abs_tdIterates_le hγ0 hγ1 hMr0 hr hQ0 hη _ s y'
  have hQs_meas : ∀ y' : Y, Measurable[ℱ s]
      (fun ω ↦ tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y') :=
    fun y' ↦ measurable_tdIterates hZ φ r γ η 0 s y'
  let gInd : Y → X → ℝ := fun y' x ↦ if φ x = y' then 1 else 0
  let gR : X → ℝ := fun x ↦ if φ x = y then r x else 0
  let f1 : Ω → ℝ := fun ω ↦ 1 * (gR (Z (s + k₀) ω) * 1)
  let f2 : Ω → ℝ := fun ω ↦ (-tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y) *
    (gInd y (Z (s + k₀) ω) * 1)
  let f3 : Y → Ω → ℝ := fun y' ω ↦ (γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y') *
    (gInd y (Z (s + k₀) ω) * gInd y' (Z (s + k₀ + 1) ω))
  have hx_exp : tdLagUpdate φ r γ η Z k₀ t y = f1 + f2 + ∑ y' : Y, f3 y' := by
    ext ω
    simp only [Pi.add_apply, Finset.sum_apply]
    dsimp only [tdLagUpdate, f1, f2, f3, gInd, gR]
    rw [hts]
    have hQ_sum : tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ (Z (t + 1) ω)) =
        ∑ y' : Y, tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y' *
          (if φ (Z (t + 1) ω) = y' then (1 : ℝ) else 0) := by
      simp [mul_ite, Finset.sum_ite_eq]
    rw [hQ_sum]
    by_cases hy : φ (Z t ω) = y
    · simp only [hy, ↓reduceIte, one_mul, mul_one]
      rw [Finset.mul_sum]
      have hsum_eq : ∑ i : Y, γ * (tdIterates φ r γ η 0 (fun n ↦ Z n ω) s i *
          (if φ (Z (t + 1) ω) = i then 1 else 0)) =
          ∑ y' : Y, γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y' *
            (if φ (Z (t + 1) ω) = y' then 1 else 0) :=
        Finset.sum_congr rfl fun y' _ ↦ by ring
      rw [hsum_eq]; ring
    · simp [hy]
  have hce1 := condExp_mul_two_step_markovPow K hZ hMarkov s k₀
    (F := fun _ : Ω ↦ (1 : ℝ)) stronglyMeasurable_const (c := 1) (fun _ ↦ by norm_num)
    gR (fun _ ↦ 1)
  have hce2 := condExp_mul_two_step_markovPow K hZ hMarkov s k₀
    (F := fun ω ↦ -tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y)
    (hQs_meas y).neg.stronglyMeasurable (c := M_r / (1 - γ))
    (fun ω ↦ by rw [abs_neg]; exact hQs_bdd ω y) (gInd y) (fun _ ↦ 1)
  have hce3 : ∀ y' : Y, P[f3 y' | ℱ s] =ᵐ[P] fun ω ↦
      (γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y') *
        ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal *
          (gInd y x' * ∑ x'' : X, (K x' x'').toReal * gInd y' x'') := fun y' ↦
    condExp_mul_two_step_markovPow K hZ hMarkov s k₀
      (F := fun ω ↦ γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s y')
      (measurable_const.mul (hQs_meas y')).stronglyMeasurable
      (c := γ * (M_r / (1 - γ)))
      (fun ω ↦ by
        rw [abs_mul, abs_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left (hQs_bdd ω y') hγ0)
      (gInd y) (gInd y')
  have hint1 : Integrable f1 P := by
    simpa [f1] using integrable_comp_finite ((hZ (s + k₀)).mono (ℱ.le _) le_rfl) gR
  have hint2 : Integrable f2 P := by
    have hm2 : StronglyMeasurable f2 := (((hQs_meas y).neg.mono (ℱ.le s) le_rfl).mul
      (((measurable_of_discrete (gInd y)).comp
        ((hZ (s + k₀)).mono (ℱ.le _) le_rfl)).mul measurable_const)).stronglyMeasurable
    refine Integrable.of_bound hm2.aestronglyMeasurable (M_r / (1 - γ)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [f2]
    rw [abs_mul, _root_.abs_neg]
    have hg1 : |gInd y (Z (s + k₀) ω) * (1 : ℝ)| ≤ 1 := by
      dsimp [gInd]; split_ifs <;> norm_num
    exact (mul_le_mul (hQs_bdd ω y) hg1 (abs_nonneg _)
      (div_nonneg hMr0 h1γ.le)).trans_eq (mul_one _)
  have hint3 : ∀ y' ∈ (Finset.univ : Finset Y), Integrable (f3 y') P := fun y' _ ↦ by
    have hm3 : StronglyMeasurable (f3 y') :=
      ((measurable_const.mul ((hQs_meas y').mono (ℱ.le s) le_rfl)).mul
        (((measurable_of_discrete (gInd y)).comp ((hZ (s + k₀)).mono (ℱ.le _) le_rfl)).mul
          ((measurable_of_discrete (gInd y')).comp
            ((hZ (s + k₀ + 1)).mono (ℱ.le _) le_rfl)))).stronglyMeasurable
    refine Integrable.of_bound hm3.aestronglyMeasurable (γ * (M_r / (1 - γ)))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [f3]
    rw [abs_mul, abs_mul, abs_of_nonneg hγ0]
    have hg12 : |gInd y (Z (s + k₀) ω) * gInd y' (Z (s + k₀ + 1) ω)| ≤ 1 := by
      dsimp [gInd]; split_ifs <;> norm_num
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hQs_bdd ω y') hγ0) hg12 (abs_nonneg _)
      (mul_nonneg hγ0 (div_nonneg hMr0 h1γ.le))).trans_eq (mul_one _)
  have hx_ce : P[tdLagUpdate φ r γ η Z k₀ t y | ℱ s] =ᵐ[P] tdLagCondExp K φ r γ η Z k₀ t y := by
    rw [hx_exp]
    have hsum3_int : Integrable (∑ y' : Y, f3 y') P := integrable_finsetSum' Finset.univ hint3
    have hadd12 := condExp_add hint1 hint2 (ℱ s)
    have hadd123 := condExp_add (hint1.add hint2) hsum3_int (ℱ s)
    have hsum3_ce : P[∑ y' : Y, f3 y' | ℱ s] =ᵐ[P] fun ω ↦ ∑ y' : Y, P[f3 y' | ℱ s] ω := by
      have hfn : (∑ y' : Y, f3 y') = fun ω ↦ ∑ y' : Y, f3 y' ω := by ext ω; simp
      rw [hfn]
      exact condExp_finset_sum_ae (m := ℱ s) Finset.univ hint3
    have hae3 := ae_all_iff.mpr hce3
    filter_upwards [hadd123, hadd12, hce1, hce2, hsum3_ce, hae3] with
        ω ha123 ha12 hc1 hc2 hs3 ha3
    change P[_ | ℱ s] ω = _ at ha123 ha12 hc1 hc2 hs3
    rw [ha123, Pi.add_apply, ha12, Pi.add_apply, hc1, hc2, hs3]
    have hs3_eq : (∑ i : Y, P[f3 i | ℱ s] ω) =
        ∑ i : Y, (γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s i) *
          ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal *
            (gInd y x' * ∑ x'' : X, (K x' x'').toReal * gInd i x'') :=
      Finset.sum_congr rfl fun i _ ↦ ha3 i
    rw [hs3_eq]
    dsimp only [tdLagCondExp, gR, gInd]
    simp only [mul_one, one_mul, PMF.sum_toReal_eq_one]
    have hswap : (∑ i : Y, (γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s i) *
        ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal *
          ((if φ x' = y then 1 else 0) * ∑ x'' : X, (K x' x'').toReal *
            (if φ x'' = i then 1 else 0))) =
        ∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z s ω) x').toReal else 0) *
          (γ * ∑ x'' : X, (K x' x'').toReal *
            tdIterates φ r γ η 0 (fun n ↦ Z n ω) s (φ x'')) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hx' : φ x' = y
      · simp only [hx', ↓reduceIte, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ ↦ ?_
        have hite : (∑ i : Y, γ * tdIterates φ r γ η 0 (fun n ↦ Z n ω) s i *
            ((markovPow K k₀ (Z s ω) x').toReal *
              ((K x' x'').toReal * if φ x'' = i then 1 else 0))) =
            ∑ i : Y, if φ x'' = i then
              γ * (markovPow K k₀ (Z s ω) x').toReal * (K x' x'').toReal *
                tdIterates φ r γ η 0 (fun n ↦ Z n ω) s i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hite, Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h)]
        ring
      · simp [hx']
    rw [hswap]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    by_cases hx' : φ x' = y
    · simp only [eq_true hx', ite_true]; ring
    · simp [hx']
  have heLag_meas := measurable_tdLagCondExp hZ K φ r γ η k₀ t y
  have he_int : Integrable (tdLagCondExp K φ r γ η Z k₀ t y) P :=
    Integrable.of_bound ((heLag_meas.mono (ℱ.le s) le_rfl).stronglyMeasurable).aestronglyMeasurable
      (2 * M_r / (1 - γ)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_tdLagCondExp_le K φ r Z hγ0 hγ1 hMr0 hr hη k₀ t y ω)
  have he_ce : P[tdLagCondExp K φ r γ η Z k₀ t y | ℱ s] = tdLagCondExp K φ r γ η Z k₀ t y :=
    condExp_of_stronglyMeasurable (ℱ.le s) heLag_meas.stronglyMeasurable he_int
  have hxLag_meas := measurable_tdLagUpdate hZ φ r γ η k₀ t y
  have hx_int : Integrable (tdLagUpdate φ r γ η Z k₀ t y) P :=
    Integrable.of_bound ((hxLag_meas.mono (ℱ.le _) le_rfl).stronglyMeasurable).aestronglyMeasurable
      (2 * M_r / (1 - γ)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_tdLagUpdate_le φ r Z hγ0 hγ1 hMr0 hr hη k₀ t y ω)
  have hsub_ce := condExp_sub hx_int he_int (ℱ s)
  filter_upwards [hsub_ce, hx_ce] with ω h1 h2
  change P[tdLagResidual K φ r γ η Z k₀ t y | ℱ s] ω = 0
  change P[tdLagUpdate φ r γ η Z k₀ t y - tdLagCondExp K φ r γ η Z k₀ t y | ℱ s] ω =
    P[tdLagUpdate φ r γ η Z k₀ t y | ℱ s] ω - P[tdLagCondExp K φ r γ η Z k₀ t y | ℱ s] ω at h1
  have hres_eq : tdLagResidual K φ r γ η Z k₀ t y =
      tdLagUpdate φ r γ η Z k₀ t y - tdLagCondExp K φ r γ η Z k₀ t y := rfl
  rw [hres_eq, h1, h2, he_ce, sub_self]

/-- **One-step lagged TD(0) drift inequality**: decomposes the error evolution
`e_{t+1}(y) - (1 - η_t p̄_t) e_t(y) - η_t m_{t, y}` against Bellman contraction `γ E_t`, fiber
oscillation `(1 + γ) ε_osc`, and lagged parameter drift `4 η_t D_t`. -/
theorem tdLag_drift_bound {Ω X Y : Type*} [Fintype X] [DecidableEq Y]
    (K : X → PMF X) (φ : X → Y) (r : X → ℝ) {γ ε_osc : ℝ} (η : ℕ → ℝ) (Z : ℕ → Ω → X)
    {Qstar : X → ℝ} {Qhat : Y → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε_osc)
    (hQstar : ∀ x, Qstar x = r x + γ * ∑ x', (K x x').toReal * Qstar x')
    (hosc : ∀ x, |Qhat (φ x) - Qstar x| ≤ ε_osc)
    (k₀ t : ℕ) (hη0 : 0 ≤ η t) (y : Y) (ω : Ω) {E_t D_t : ℝ} (hE0 : 0 ≤ E_t) (hD0 : 0 ≤ D_t)
    (hE : ∀ y', |tdIterates φ r γ η 0 (fun n ↦ Z n ω) t y' - Qhat y'| ≤ E_t)
    (hD : ∀ y', |tdIterates φ r γ η 0 (fun n ↦ Z n ω) t y' -
      tdIterates φ r γ η 0 (fun n ↦ Z n ω) (t - k₀) y'| ≤ D_t) :
    let eIt : ℕ → Y → ℝ := fun n y' ↦ tdIterates φ r γ η 0 (fun m ↦ Z m ω) n y' - Qhat y'
    let pb : ℝ := fiberHitProb K φ k₀ (Z (t - k₀) ω) y
    |(eIt (t + 1) y - (1 - η t * pb) * eIt t y) - η t * tdLagResidual K φ r γ η Z k₀ t y ω| ≤
      η t * pb * (γ * E_t + (1 + γ) * ε_osc) + 4 * η t * D_t := by
  intro eIt pb
  set Qtp1 := tdIterates φ r γ η 0 (fun m ↦ Z m ω) (t + 1)
  set Qt := tdIterates φ r γ η 0 (fun m ↦ Z m ω) t
  set Qs := tdIterates φ r γ η 0 (fun m ↦ Z m ω) (t - k₀)
  have hpb0 : 0 ≤ pb := fiberHitProb_nonneg K φ k₀ (Z (t - k₀) ω) y
  have hpb1 : pb ≤ 1 := fiberHitProb_le_one K φ k₀ (Z (t - k₀) ω) y
  have hes_bdd : ∀ y', |eIt (t - k₀) y'| ≤ E_t + D_t := fun y' ↦ by
    rw [show eIt (t - k₀) y' = eIt t y' - (Qt y' - Qs y') from by dsimp [eIt, Qt, Qs]; ring]
    exact (abs_sub _ _).trans (add_le_add (hE y') (hD y'))
  have hdecomp : (eIt (t + 1) y - (1 - η t * pb) * eIt t y) -
      η t * tdLagResidual K φ r γ η Z k₀ t y ω =
      ((Qtp1 y - Qt y) - η t * tdLagUpdate φ r γ η Z k₀ t y ω) +
        η t * (tdLagCondExp K φ r γ η Z k₀ t y ω + pb * eIt (t - k₀) y) +
        η t * pb * (Qt y - Qs y) := by
    dsimp [eIt, Qtp1, Qt, Qs, tdLagResidual]; ring
  rw [hdecomp]
  have hterm1 : |(Qtp1 y - Qt y) - η t * tdLagUpdate φ r γ η Z k₀ t y ω| ≤
      η t * (1 + γ) * D_t := by
    dsimp only [Qtp1, tdLagUpdate]
    rw [tdIterates_succ, tdStep_apply]
    by_cases hy : y = φ (Z t ω)
    · have hy' : φ (Z t ω) = y := hy.symm
      simp only [eq_true hy, eq_true hy', ite_true, one_mul]
      change |(Qt y + η t * (r (Z t ω) + γ * Qt (φ (Z (t + 1) ω)) - Qt y) - Qt y) -
          η t * (r (Z t ω) + γ * Qs (φ (Z (t + 1) ω)) - Qs y)| ≤ _
      have hid : (Qt y + η t * (r (Z t ω) + γ * Qt (φ (Z (t + 1) ω)) - Qt y) - Qt y) -
          η t * (r (Z t ω) + γ * Qs (φ (Z (t + 1) ω)) - Qs y) =
          η t * (γ * (Qt (φ (Z (t + 1) ω)) - Qs (φ (Z (t + 1) ω))) - (Qt y - Qs y)) := by ring
      rw [hid, abs_mul, abs_of_nonneg hη0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hη0
      calc
        |γ * (Qt (φ (Z (t + 1) ω)) - Qs (φ (Z (t + 1) ω))) - (Qt y - Qs y)| ≤
            γ * |Qt (φ (Z (t + 1) ω)) - Qs (φ (Z (t + 1) ω))| + |Qt y - Qs y| :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg hγ0]) le_rfl)
        _ ≤ γ * D_t + D_t := add_le_add (mul_le_mul_of_nonneg_left (hD _) hγ0) (hD _)
        _ = (1 + γ) * D_t := by ring
    · have hy' : φ (Z t ω) ≠ y := fun h ↦ hy h.symm
      simp only [eq_false hy, eq_false hy', ite_false, zero_mul, mul_zero, sub_zero]
      change |Qt y - Qt y| ≤ _
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hη0 (add_nonneg zero_le_one hγ0)) hD0
  have hterm2 : |tdLagCondExp K φ r γ η Z k₀ t y ω + pb * eIt (t - k₀) y| ≤
      pb * (γ * E_t + (1 + γ) * ε_osc + γ * D_t) := by
    have hsum_eq : tdLagCondExp K φ r γ η Z k₀ t y ω + pb * eIt (t - k₀) y =
        ∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z (t - k₀) ω) x').toReal else 0) *
          ((Qstar x' - Qhat (φ x')) + γ * ∑ x'' : X, (K x' x'').toReal *
            ((Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x''))) := by
      dsimp only [tdLagCondExp, pb, fiberHitProb, eIt]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      split_ifs with hx'
      · rw [← mul_add]; congr 1
        rw [hx', hQstar x']
        have hK1 : ∑ x'' : X, (K x' x'').toReal * Qs (φ x'') -
            ∑ x'' : X, (K x' x'').toReal * Qstar x'' =
            ∑ x'' : X, (K x' x'').toReal *
              ((Qhat (φ x'') - Qstar x'') + (Qs (φ x'') - Qhat (φ x''))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x'' _ ↦ by ring
        calc
          r x' + γ * ∑ x'' : X, (K x' x'').toReal * Qs (φ x'') - Qs y + (Qs y - Qhat y) =
              r x' + γ * ∑ x'' : X, (K x' x'').toReal * Qs (φ x'') - Qhat y := by ring
          _ = (r x' + γ * ∑ x'' : X, (K x' x'').toReal * Qstar x'' - Qhat y) +
              γ * (∑ x'' : X, (K x' x'').toReal * Qs (φ x'') -
                ∑ x'' : X, (K x' x'').toReal * Qstar x'') := by ring
          _ = (r x' + γ * ∑ x'' : X, (K x' x'').toReal * Qstar x'' - Qhat y) +
              γ * ∑ x'' : X, (K x' x'').toReal *
                ((Qhat (φ x'') - Qstar x'') + (Qs (φ x'') - Qhat (φ x''))) := by rw [hK1]
      · ring
    rw [hsum_eq]
    calc
      |∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z (t - k₀) ω) x').toReal else 0) *
          ((Qstar x' - Qhat (φ x')) + γ * ∑ x'' : X, (K x' x'').toReal *
            ((Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x'')))| ≤
          ∑ x' : X, (if φ x' = y then (markovPow K k₀ (Z (t - k₀) ω) x').toReal else 0) *
            (γ * E_t + (1 + γ) * ε_osc + γ * D_t) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hq1 : |Qstar x' - Qhat (φ x')| ≤ ε_osc := by rw [abs_sub_comm]; exact hosc x'
          have hq2 : |∑ x'' : X, (K x' x'').toReal *
              ((Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x''))| ≤ ε_osc + (E_t + D_t) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have habs : ∑ x'' : X, |(K x' x'').toReal *
                ((Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x''))| =
                ∑ x'' : X, (K x' x'').toReal *
                  |(Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x'')| :=
              Finset.sum_congr rfl fun x'' _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            rw [habs]
            exact PMF.sum_toReal_mul_le (K x') Finset.univ (by positivity) fun x'' _ ↦
              (abs_add_le _ _).trans (add_le_add (hosc x'') (hes_bdd (φ x'')))
          calc
            |(Qstar x' - Qhat (φ x')) + γ * ∑ x'' : X, (K x' x'').toReal *
                ((Qhat (φ x'') - Qstar x'') + eIt (t - k₀) (φ x''))| ≤
                ε_osc + γ * (ε_osc + (E_t + D_t)) :=
              (abs_add_le _ _).trans (add_le_add hq1
                (by rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_mul_of_nonneg_left hq2 hγ0))
            _ = γ * E_t + (1 + γ) * ε_osc + γ * D_t := by ring
        · rw [zero_mul, abs_zero, zero_mul]
      _ = pb * (γ * E_t + (1 + γ) * ε_osc + γ * D_t) := by
        rw [← Finset.sum_mul]; dsimp only [pb, fiberHitProb]
  have hterm3 : |η t * pb * (Qt y - Qs y)| ≤ η t * pb * D_t := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hη0 hpb0)]
    exact mul_le_mul_of_nonneg_left (hD y) (mul_nonneg hη0 hpb0)
  calc
    |((Qtp1 y - Qt y) - η t * tdLagUpdate φ r γ η Z k₀ t y ω) +
        η t * (tdLagCondExp K φ r γ η Z k₀ t y ω + pb * eIt (t - k₀) y) +
        η t * pb * (Qt y - Qs y)| ≤
        η t * (1 + γ) * D_t +
          η t * (pb * (γ * E_t + (1 + γ) * ε_osc + γ * D_t)) +
          η t * pb * D_t :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hterm1
          (by rw [abs_mul, abs_of_nonneg hη0]; exact mul_le_mul_of_nonneg_left hterm2 hη0)))
        hterm3)
    _ ≤ η t * pb * (γ * E_t + (1 + γ) * ε_osc) + 4 * η t * D_t := by
      have hpbd : η t * pb * D_t ≤ η t * D_t := by
        calc
          η t * pb * D_t = (η t * D_t) * pb := by ring
          _ ≤ (η t * D_t) * 1 := mul_le_mul_of_nonneg_left hpb1 (mul_nonneg hη0 hD0)
          _ = η t * D_t := mul_one _
      have hpbgd : η t * pb * (γ * D_t) ≤ η t * (γ * D_t) := by
        calc
          η t * pb * (γ * D_t) = (η t * (γ * D_t)) * pb := by ring
          _ ≤ (η t * (γ * D_t)) * 1 :=
            mul_le_mul_of_nonneg_left hpb1 (mul_nonneg hη0 (mul_nonneg hγ0 hD0))
          _ = η t * (γ * D_t) := mul_one _
      have hγ_dt : η t * (γ * D_t) ≤ η t * D_t := by
        calc
          η t * (γ * D_t) = (η t * D_t) * γ := by ring
          _ ≤ (η t * D_t) * 1 := mul_le_mul_of_nonneg_left hγ1.le (mul_nonneg hη0 hD0)
          _ = η t * D_t := mul_one _
      nlinarith

end ProbabilityTheory

end
end
