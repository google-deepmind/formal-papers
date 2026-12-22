module

public import PaperLib.Statistics.Nonparametric.Regression

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pointwise and Uniform Almost-Sure Consistency of Shrinking-Ball Nonparametric Regression

Pointwise and uniform sample-point almost-sure consistency of shrinking-ball (moving-window)
local-average nonparametric regression estimators on general pseudo-metric spaces under bounded
centered observation noise and Borel--Cantelli ball-count growth, proved under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.openBallKernel`, `ProbabilityTheory.shrinkingBallCount`,
  `ProbabilityTheory.shrinkingBallEstimator`.
- `ProbabilityTheory.cast_shrinkingBallCount_eq_nadarayaWatsonDenom`,
  `ProbabilityTheory.shrinkingBallEstimator_eq_nadarayaWatsonEstimator`.
- `ProbabilityTheory.tendsto_shrinkingBallEstimator_of_continuousWithinAt`,
  `ProbabilityTheory.eventually_abs_shrinkingBallEstimator_sub_lt_of_isCompact`,
  `ProbabilityTheory.eventually_abs_shrinkingBallEstimator_self_sub_lt_of_isCompact`.
- `ProbabilityTheory.measureReal_abs_shrinkingBallEstimator_sub_bias_ge_le`,
  `ProbabilityTheory.measureReal_shrinkingBallCount_le_half_mean`.
- `ProbabilityTheory.ae_eventually_le_shrinkingBallCount_of_iIndepFun`,
  `ProbabilityTheory.tendsto_shrinkingBallEstimator_ae`,
  `ProbabilityTheory.tendsto_shrinkingBallEstimator_ae_of_iIndepFun`,
  `ProbabilityTheory.tendsto_sup_abs_shrinkingBallEstimator_sub_ae`.
- `ProbabilityTheory.not_tendsto_shrinkingBallEstimator_const_radius`,
  `ProbabilityTheory.not_ae_tendsto_shrinkingBallEstimator_const_count`,
  `ProbabilityTheory.exists_shrinkingBallConsistency_witness_Icc`.

## References

* Hao Huang, Zelda B. Zabinsky, *Non-linear Multi-objective Optimization with Probabilistic
  Branch and Bound*, arXiv:2506.04554 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section ShrinkingBallDefs

/-- Open unit-interval boxcar kernel $K_{\mathrm{ball}}(u) = \mathbf{1}_{(-\infty, 1)}(u)$. -/
noncomputable def openBallKernel : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator 1

/-- Unfolding lemma for `ProbabilityTheory.openBallKernel`. -/
lemma openBallKernel_def : openBallKernel = (Set.Iio (1 : ℝ)).indicator 1 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.openBallKernel`. -/
@[simp, grind =]
lemma openBallKernel_apply (u : ℝ) : openBallKernel u = if u < 1 then 1 else 0 := by
  rw [openBallKernel_def]; by_cases hu : u < 1 <;> simp [hu]

/-- Nonnegativity of `ProbabilityTheory.openBallKernel`. -/
lemma openBallKernel_nonneg (u : ℝ) : 0 ≤ openBallKernel u := by
  rw [openBallKernel_apply]; split_ifs <;> norm_num

/-- Borel measurability of `ProbabilityTheory.openBallKernel`. -/
lemma measurable_openBallKernel : Measurable openBallKernel := by
  rw [openBallKernel_def]; exact measurable_const.indicator measurableSet_Iio

variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Local sample count $N_r(x; z) = \sum_{i \in \kappa} \mathbf{1}_{B(z, r)}(x_i)$ inside the open
metric ball $B(z, r)$. -/
noncomputable def shrinkingBallCount (r : ℝ) (x : κ → α) (z : α) : ℕ :=
  ∑ i : κ, (Metric.ball z r).indicator 1 (x i)

/-- Unfolding lemma for `ProbabilityTheory.shrinkingBallCount`. -/
lemma shrinkingBallCount_def (r : ℝ) (x : κ → α) :
    shrinkingBallCount r x = fun z ↦ ∑ i : κ, (Metric.ball z r).indicator 1 (x i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.shrinkingBallCount`. -/
@[simp, grind =]
lemma shrinkingBallCount_apply (r : ℝ) (x : κ → α) (z : α) :
    shrinkingBallCount r x z = ∑ i : κ, (Metric.ball z r).indicator 1 (x i) := by rfl

/-- Expresses `ProbabilityTheory.shrinkingBallCount` as `ProbabilityTheory.eventCount` of open
ball coordinate preimages. -/
lemma shrinkingBallCount_eq_eventCount (r : ℝ) (x : κ → α) (z : α) :
    shrinkingBallCount r x z =
      eventCount (fun i : κ ↦ (Function.eval i : (κ → α) → α) ⁻¹' Metric.ball z r) x := by
  simp only [shrinkingBallCount_apply, eventCount_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]

/-- For $r \le 0$, the open ball $B(z, r)$ is empty and `shrinkingBallCount r x z = 0`. -/
lemma shrinkingBallCount_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : κ → α) (z : α) :
    shrinkingBallCount r x z = 0 := by simp [Metric.ball_eq_empty.mpr hr]

/-- Positivity of `shrinkingBallCount r x z` implies $r > 0$. -/
lemma pos_of_shrinkingBallCount_pos {r : ℝ} {x : κ → α} {z : α}
    (hpos : 0 < shrinkingBallCount r x z) : 0 < r := by
  by_contra! hr; exact absurd (shrinkingBallCount_of_nonpos hr x z) hpos.ne'

/-- Self-inclusion: for $r > 0$, evaluating at any sample point $x_{i_0}$ yields a strictly
positive ball count $N_r(x; x_{i_0}) \ge 1$. -/
theorem shrinkingBallCount_self_pos {r : ℝ} (hr : 0 < r) (x : κ → α) (i₀ : κ) :
    0 < shrinkingBallCount r x (x i₀) := by
  rw [shrinkingBallCount_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  rw [Set.indicator_of_mem (Metric.mem_ball_self hr), Pi.one_apply]; exact Nat.zero_lt_one

/-- For $r > 0$, `(shrinkingBallCount r x z : ℝ)` coincides with the Nadaraya--Watson denominator
`nadarayaWatsonDenom openBallKernel r x z`. -/
theorem cast_shrinkingBallCount_eq_nadarayaWatsonDenom {r : ℝ} (hr : 0 < r) (x : κ → α) (z : α) :
    (shrinkingBallCount r x z : ℝ) = nadarayaWatsonDenom openBallKernel r x z := by
  rw [shrinkingBallCount_apply, Nat.cast_sum, nadarayaWatsonDenom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : dist z (x i) / r < 1 ↔ x i ∈ Metric.ball z r := by
    rw [div_lt_one hr, dist_comm, Metric.mem_ball]
  rw [openBallKernel_apply]
  by_cases hx : x i ∈ Metric.ball z r <;> simp [hx, hiff.mpr, (mt hiff.mp)]

/-- Shrinking-ball local-average regression estimator at query point $z \in \alpha$, guarded to
$0$ when $N_r(x; z) = 0$. -/
noncomputable def shrinkingBallEstimator (r : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) : ℝ :=
  if shrinkingBallCount r x z = 0 then 0
  else (∑ i : κ, (Metric.ball z r).indicator (fun _ ↦ y i) (x i)) / (shrinkingBallCount r x z : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.shrinkingBallEstimator`. -/
lemma shrinkingBallEstimator_def (r : ℝ) (x : κ → α) (y : κ → ℝ) :
    shrinkingBallEstimator r x y = fun z ↦
      if shrinkingBallCount r x z = 0 then 0
      else (∑ i : κ, (Metric.ball z r).indicator (fun _ ↦ y i) (x i)) /
        (shrinkingBallCount r x z : ℝ) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.shrinkingBallEstimator`. -/
@[grind =]
lemma shrinkingBallEstimator_apply (r : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) :
    shrinkingBallEstimator r x y z =
      if shrinkingBallCount r x z = 0 then 0
      else (∑ i : κ, (Metric.ball z r).indicator (fun _ ↦ y i) (x i)) /
        (shrinkingBallCount r x z : ℝ) := by rfl

/-- Decision-predicate `if`-`then`-`else` form of `ProbabilityTheory.shrinkingBallEstimator`. -/
lemma shrinkingBallEstimator_eq_ite (r : ℝ) (x : κ → α) (y : κ → ℝ) (z : α)
    [DecidablePred (· ∈ Metric.ball z r)] :
    shrinkingBallEstimator r x y z =
      if shrinkingBallCount r x z = 0 then 0
      else (∑ i : κ, if x i ∈ Metric.ball z r then y i else 0) /
        (shrinkingBallCount r x z : ℝ) := by
  rw [shrinkingBallEstimator_apply]
  split_ifs with h0
  · rfl
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]

/-- When `shrinkingBallCount r x z = 0`, `shrinkingBallEstimator r x y z = 0`. -/
lemma shrinkingBallEstimator_of_count_eq_zero {r : ℝ} {x : κ → α} {z : α} (y : κ → ℝ)
    (h0 : shrinkingBallCount r x z = 0) :
    shrinkingBallEstimator r x y z = 0 := by rw [shrinkingBallEstimator_apply, h0]; simp

/-- When `shrinkingBallCount r x z ≠ 0`, `shrinkingBallEstimator` equals the local sample mean. -/
lemma shrinkingBallEstimator_of_count_ne_zero {r : ℝ} {x : κ → α} {z : α} (y : κ → ℝ)
    (hne : shrinkingBallCount r x z ≠ 0) :
    shrinkingBallEstimator r x y z =
      (∑ i : κ, (Metric.ball z r).indicator (fun _ ↦ y i) (x i)) /
        (shrinkingBallCount r x z : ℝ) := by
  rw [shrinkingBallEstimator_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

/-- For $r > 0$, `shrinkingBallEstimator r x y z` coincides with the Nadaraya--Watson estimator
`nadarayaWatsonEstimator openBallKernel r x y z`. -/
theorem shrinkingBallEstimator_eq_nadarayaWatsonEstimator {r : ℝ} (hr : 0 < r)
    (x : κ → α) (y : κ → ℝ) (z : α) :
    shrinkingBallEstimator r x y z = nadarayaWatsonEstimator openBallKernel r x y z := by
  by_cases h0 : shrinkingBallCount r x z = 0
  · have hd0 : nadarayaWatsonDenom openBallKernel r x z = 0 := by
      rw [← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr, h0, Nat.cast_zero]
    rw [shrinkingBallEstimator_of_count_eq_zero y h0,
      nadarayaWatsonEstimator_of_denom_eq_zero y hd0]
  · have hdne : nadarayaWatsonDenom openBallKernel r x z ≠ 0 := by
      rw [← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr]; exact Nat.cast_ne_zero.mpr h0
    rw [shrinkingBallEstimator_of_count_ne_zero y h0,
      nadarayaWatsonEstimator_of_denom_ne_zero y hdne,
      ← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : dist z (x i) / r < 1 ↔ x i ∈ Metric.ball z r := by
      rw [div_lt_one hr, dist_comm, Metric.mem_ball]
    rw [openBallKernel_apply]
    by_cases hx : x i ∈ Metric.ball z r <;> simp [hx, hiff.mpr, (mt hiff.mp)]

/-- Additivity of `ProbabilityTheory.shrinkingBallEstimator` in the response vector. -/
theorem shrinkingBallEstimator_add (r : ℝ) (x : κ → α) (y₁ y₂ : κ → ℝ) (z : α) :
    shrinkingBallEstimator r x (fun i ↦ y₁ i + y₂ i) z =
      shrinkingBallEstimator r x y₁ z + shrinkingBallEstimator r x y₂ z := by
  rw [shrinkingBallEstimator_apply, shrinkingBallEstimator_apply, shrinkingBallEstimator_apply]
  split_ifs with h0
  · simp
  · rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]

/-- Subtraction linearity of `ProbabilityTheory.shrinkingBallEstimator` in the response vector. -/
theorem shrinkingBallEstimator_sub (r : ℝ) (x : κ → α) (y₁ y₂ : κ → ℝ) (z : α) :
    shrinkingBallEstimator r x (fun i ↦ y₁ i - y₂ i) z =
      shrinkingBallEstimator r x y₁ z - shrinkingBallEstimator r x y₂ z := by
  rw [shrinkingBallEstimator_apply, shrinkingBallEstimator_apply, shrinkingBallEstimator_apply]
  split_ifs with h0
  · simp
  · rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]

/-- Constant-shift equivariance of `ProbabilityTheory.shrinkingBallEstimator` when the local ball
count is positive. -/
theorem shrinkingBallEstimator_add_const {r : ℝ} {x : κ → α} {z : α}
    (hpos : 0 < shrinkingBallCount r x z) (y : κ → ℝ) (c : ℝ) :
    shrinkingBallEstimator r x (fun i ↦ y i + c) z = shrinkingBallEstimator r x y z + c := by
  have hr : 0 < r := pos_of_shrinkingBallCount_pos hpos
  have hne : nadarayaWatsonDenom openBallKernel r x z ≠ 0 := by
    rw [← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr]; exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [shrinkingBallEstimator_eq_nadarayaWatsonEstimator hr,
    shrinkingBallEstimator_eq_nadarayaWatsonEstimator hr]
  exact nadarayaWatsonEstimator_add_const hne y c

/-- Convex-hull lower bound for `ProbabilityTheory.shrinkingBallEstimator` when the local ball
count is positive. -/
theorem le_shrinkingBallEstimator {r : ℝ} {x : κ → α} {y : κ → ℝ} {z : α} {a : ℝ}
    (hpos : 0 < shrinkingBallCount r x z) (ha : ∀ i, a ≤ y i) :
    a ≤ shrinkingBallEstimator r x y z := by
  have hr : 0 < r := pos_of_shrinkingBallCount_pos hpos
  have hne : nadarayaWatsonDenom openBallKernel r x z ≠ 0 := by
    rw [← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr]; exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [shrinkingBallEstimator_eq_nadarayaWatsonEstimator hr]
  exact le_nadarayaWatsonEstimator hne openBallKernel_nonneg ha

/-- Convex-hull upper bound for `ProbabilityTheory.shrinkingBallEstimator` when the local ball
count is positive. -/
theorem shrinkingBallEstimator_le {r : ℝ} {x : κ → α} {y : κ → ℝ} {z : α} {b : ℝ}
    (hpos : 0 < shrinkingBallCount r x z) (hb : ∀ i, y i ≤ b) :
    shrinkingBallEstimator r x y z ≤ b := by
  have hr : 0 < r := pos_of_shrinkingBallCount_pos hpos
  have hne : nadarayaWatsonDenom openBallKernel r x z ≠ 0 := by
    rw [← cast_shrinkingBallCount_eq_nadarayaWatsonDenom hr]; exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [shrinkingBallEstimator_eq_nadarayaWatsonEstimator hr]
  exact nadarayaWatsonEstimator_le hne openBallKernel_nonneg hb

private lemma shrinkingBallCount_eq_card_filter (r : ℝ) (x : κ → α) (z : α)
    [DecidablePred (· ∈ Metric.ball z r)] :
    shrinkingBallCount r x z = (Finset.univ.filter fun i : κ ↦ x i ∈ Metric.ball z r).card := by
  rw [shrinkingBallCount_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]

/-- Local strict oscillation bound: if $N_r(x; z) > 0$ and $|y_i - c| < \varepsilon$ for every
sample $x_i \in B(z, r)$, then $|\hat{m}_r(x, y; z) - c| < \varepsilon$. -/
theorem abs_shrinkingBallEstimator_sub_lt {r : ℝ} {x : κ → α} {y : κ → ℝ} {z : α} {c ε : ℝ}
    (hpos : 0 < shrinkingBallCount r x z) (hosc : ∀ i, x i ∈ Metric.ball z r → |y i - c| < ε) :
    |shrinkingBallEstimator r x y z - c| < ε := by
  have hshift := shrinkingBallEstimator_add_const hpos y (-c)
  simp only [← sub_eq_add_neg] at hshift
  have hd_pos : (0 : ℝ) < (shrinkingBallCount r x z : ℝ) := Nat.cast_pos.mpr hpos
  have ⟨i₀, hi₀_mem⟩ : ∃ i₀ : κ, x i₀ ∈ Metric.ball z r := by
    by_contra! h; simp [h, shrinkingBallCount_apply] at hpos
  rw [← hshift, shrinkingBallEstimator_of_count_ne_zero _ hpos.ne', abs_div, abs_of_pos hd_pos,
    div_lt_iff₀ hd_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hle : ∀ i ∈ Finset.univ, |(Metric.ball z r).indicator (fun _ ↦ y i - c) (x i)| ≤
      ε * (((Metric.ball z r).indicator 1 (x i) : ℕ) : ℝ) := fun i _ ↦ by
    by_cases hx : x i ∈ Metric.ball z r
    · simp [hx, (hosc i hx).le]
    · simp [hx]
  have hlt : |(Metric.ball z r).indicator (fun _ ↦ y i₀ - c) (x i₀)| <
      ε * (((Metric.ball z r).indicator 1 (x i₀) : ℕ) : ℝ) := by simp [hi₀_mem, hosc i₀ hi₀_mem]
  refine (Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩).trans_eq ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← shrinkingBallCount_apply]

end ShrinkingBallDefs

section DeterministicBias

/-- Pointwise deterministic consistency of `ProbabilityTheory.shrinkingBallEstimator` under
`ContinuousWithinAt` when $r_k \to 0$ and the local ball count is eventually positive. -/
theorem tendsto_shrinkingBallEstimator_of_continuousWithinAt {α : Type*} [PseudoMetricSpace α]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {S : Set α} {m : α → ℝ} {z : α}
    (hm : ContinuousWithinAt m S z) {r : ℕ → ℝ} {x : ∀ k, κ k → α}
    (hxS : ∀ k i, x k i ∈ S) (hr : Tendsto r atTop (𝓝 0))
    (hcount : ∀ᶠ k in atTop, 0 < shrinkingBallCount (r k) (x k) z) :
    Tendsto (fun k ↦ shrinkingBallEstimator (r k) (x k) (fun i ↦ m (x k i)) z)
      atTop (𝓝 (m z)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.mp hm ε hε
  filter_upwards [hcount, hr.eventually (gt_mem_nhds hδ)] with k hk_pos hr_lt
  rw [Real.dist_eq]; refine abs_shrinkingBallEstimator_sub_lt hk_pos fun i hi ↦ ?_
  rw [← Real.dist_eq]; exact hosc (hxS k i) ((Metric.mem_ball.mp hi).trans hr_lt)

/-- Uniform deterministic bias bound on compact sets $S$: as $r_k \to 0$, the noiseless
shrinking-ball estimator converges uniformly over all finite designs in $S$ and query points
$z \in S$ with positive local ball count. -/
theorem eventually_abs_shrinkingBallEstimator_sub_lt_of_isCompact.{u} {α : Type*}
    [PseudoMetricSpace α] {S : Set α} {m : α → ℝ} (hS : IsCompact S) (hm : ContinuousOn m S)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (κ_k : Type u) [Fintype κ_k] (x : κ_k → α) (z : α),
      (∀ i, x i ∈ S) → z ∈ S → 0 < shrinkingBallCount (r k) x z →
        |shrinkingBallEstimator (r k) x (fun i ↦ m (x i)) z - m z| < ε := by
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hm) ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with k hr_lt κ_k _ x z hxS hzS hpos
  refine abs_shrinkingBallEstimator_sub_lt hpos fun i hi ↦ ?_
  rw [← Real.dist_eq]; exact huc (x i) (hxS i) z hzS ((Metric.mem_ball.mp hi).trans hr_lt)

/-- Uniform deterministic bias bound at sample points on compact sets $S$ when $r_k > 0$ and
$r_k \to 0$. -/
theorem eventually_abs_shrinkingBallEstimator_self_sub_lt_of_isCompact.{u} {α : Type*}
    [PseudoMetricSpace α] {S : Set α} {m : α → ℝ} (hS : IsCompact S) (hm : ContinuousOn m S)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (κ_k : Type u) [Fintype κ_k] (x : κ_k → α) (j : κ_k),
      (∀ i, x i ∈ S) →
        |shrinkingBallEstimator (r k) x (fun i ↦ m (x i)) (x j) - m (x j)| < ε := by
  filter_upwards [eventually_abs_shrinkingBallEstimator_sub_lt_of_isCompact hS hm hr hε] with k hk
    κ_k _ x j hxS
  exact hk κ_k x (x j) hxS (hxS j) (shrinkingBallCount_self_pos (hr_pos k) x j)

end DeterministicBias

section FiniteSampleTails

private lemma measureReal_abs_shrinkingBallEstimator_noise_ge_le {α Ω κ : Type*}
    [PseudoMetricSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ]
    {r B η : ℝ} {m₀ : ℕ} (x : κ → α) (z : α) {ε : κ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, AEMeasurable (ε i) P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hε_bdd : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ B)
    (hB : 0 < B) (hm₀ : 0 < m₀) (hcount : m₀ ≤ shrinkingBallCount r x z) (hη : 0 ≤ η) :
    P.real {ω | η ≤ |shrinkingBallEstimator r x (fun i ↦ ε i ω) z|} ≤
      2 * Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2)) := by
  classical
  let s : Finset κ := Finset.univ.filter fun i ↦ x i ∈ Metric.ball z r
  let N : ℕ := shrinkingBallCount r x z
  have hN_pos : 0 < N := lt_of_lt_of_le hm₀ hcount
  have hN_card : s.card = N := (shrinkingBallCount_eq_card_filter r x z).symm
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let c₀ : ℝ≥0 := (‖B - -B‖₊ / 2) ^ 2
  have hc₀_val : (c₀ : ℝ) = B ^ 2 := by
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * B)]; ring
  have hsubG_sum : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, ε i ω) (∑ _ ∈ s, c₀) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hε_indep fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hε_meas i)
        ((hε_bdd i).mono fun _ hω ↦ abs_le.mp hω) (hε_mean i)
  have hexp_le : Real.exp (-((N : ℝ) * η) ^ 2 / (2 * ((∑ _ ∈ s, c₀ : ℝ≥0) : ℝ))) ≤
      Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2)) := by
    rw [Finset.sum_const, hN_card, NNReal.coe_nsmul, nsmul_eq_mul, hc₀_val, Real.exp_le_exp,
      show -((N : ℝ) * η) ^ 2 / (2 * ((N : ℝ) * B ^ 2)) = -(N : ℝ) * η ^ 2 / (2 * B ^ 2) by
        field_simp [hN_real_pos.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hcount)) (sq_nonneg η))
      (by positivity)
  have hsub : {ω | η ≤ |shrinkingBallEstimator r x (fun i ↦ ε i ω) z|} ⊆
      {ω | (N : ℝ) * η ≤ ∑ i ∈ s, ε i ω} ∪ {ω | (N : ℝ) * η ≤ -(∑ i ∈ s, ε i ω)} := by
    intro ω hω
    change η ≤ |shrinkingBallEstimator r x (fun i ↦ ε i ω) z| at hω
    have hsum_eq : (∑ i : κ, (Metric.ball z r).indicator (fun _ ↦ ε i ω) (x i)) =
        ∑ i ∈ s, ε i ω := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ Metric.ball z r <;> simp [hx]
    rw [shrinkingBallEstimator_of_count_ne_zero _ hN_pos.ne', hsum_eq, abs_div,
      abs_of_pos hN_real_pos, le_div_iff₀ hN_real_pos] at hω
    exact le_abs.mp (by linarith : (N : ℝ) * η ≤ |∑ i ∈ s, ε i ω|)
  have hp := (hsubG_sum.measure_ge_le (mul_nonneg (Nat.cast_nonneg N) hη)).trans hexp_le
  have hn := (hsubG_sum.neg.measure_ge_le (mul_nonneg (Nat.cast_nonneg N) hη)).trans hexp_le
  simp only [Pi.neg_apply] at hn
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Fixed-design two-sided Hoeffding tail bound for `ProbabilityTheory.shrinkingBallEstimator`
around its conditional expectation under bounded centered independent observation noise. -/
theorem measureReal_abs_shrinkingBallEstimator_sub_bias_ge_le {α Ω κ : Type*}
    [PseudoMetricSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ]
    {r B η : ℝ} {m₀ : ℕ} (m : α → ℝ) (x : κ → α) (z : α) {ε : κ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, AEMeasurable (ε i) P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hε_bdd : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ B)
    (hB : 0 < B) (hm₀ : 0 < m₀) (hcount : m₀ ≤ shrinkingBallCount r x z) (hη : 0 ≤ η) :
    P.real {ω | η ≤ |shrinkingBallEstimator r x (fun i ↦ m (x i) + ε i ω) z -
        shrinkingBallEstimator r x (fun i ↦ m (x i)) z|} ≤
      2 * Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2)) := by
  have heq : ∀ ω, shrinkingBallEstimator r x (fun i ↦ m (x i) + ε i ω) z -
      shrinkingBallEstimator r x (fun i ↦ m (x i)) z =
      shrinkingBallEstimator r x (fun i ↦ ε i ω) z := fun _ ↦ by
    rw [shrinkingBallEstimator_add, add_sub_cancel_left]
  simp_rw [heq]
  exact measureReal_abs_shrinkingBallEstimator_noise_ge_le x z hε_indep hε_meas hε_mean hε_bdd
    hB hm₀ hcount hη

/-- Random-design multiplicative Chernoff lower-tail bound for independent covariates: if
$\mu = \sum_{i \in \kappa} \mathbb{P}(X_i \in B(z, r))$, then
$\mathbb{P}(N_r(X; z) \le \mu / 2) \le \exp(-\mu / 8)$. -/
theorem measureReal_shrinkingBallCount_le_half_mean {α Ω κ : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ]
    (r : ℝ) (z : α) {X : κ → Ω → α} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i)) :
    P.real {ω | (shrinkingBallCount r (fun i ↦ X i ω) z : ℝ) ≤
        (∑ i : κ, P.real {ω | X i ω ∈ Metric.ball z r}) / 2} ≤
      Real.exp (-(∑ i : κ, P.real {ω | X i ω ∈ Metric.ball z r}) / 8) := by
  let B_set : Set α := Metric.ball z r
  have hB_meas : MeasurableSet B_set := Metric.isOpen_ball.measurableSet
  let μ_sum : ℝ := ∑ i : κ, P.real {ω | X i ω ∈ B_set}
  have hμ_nonneg : 0 ≤ μ_sum := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos one_lt_two
  let g : α → ℝ := fun u ↦ Real.exp (-t * B_set.indicator 1 u)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.indicator hB_meas))
  let F : Ω → ℝ := fun ω ↦ ∏ i : κ, g (X i ω)
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hg_meas.comp (hX_meas i)
  have hF_eq : ∀ ω, F ω = Real.exp (-t * (shrinkingBallCount r (fun i ↦ X i ω) z : ℝ)) := by
    intro ω; dsimp only [F, g]
    rw [← Real.exp_sum, shrinkingBallCount_apply, Nat.cast_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hx : X i ω ∈ B_set <;> simp [B_set, hx]
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hF_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) (Nat.cast_nonneg _)
  let E : Set Ω := {ω | (shrinkingBallCount r (fun i ↦ X i ω) z : ℝ) ≤ μ_sum / 2}
  have hE_meas : MeasurableSet E := measurableSet_Iic.preimage <|
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp <|
      Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.indicator hB_meas).comp (hX_meas i)
  have hmarkov : Real.exp (-t * (μ_sum / 2)) * P.real E ≤ ∫ ω, F ω ∂P := by
    rw [← integral_indicator_one hE_meas, ← integral_const_mul]
    refine integral_mono (((integrable_const 1).indicator hE_meas).const_mul _) hF_int fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, hF_eq, Real.exp_le_exp]
      have hle : (shrinkingBallCount r (fun i ↦ X i ω) z : ℝ) ≤ μ_sum / 2 := hω
      nlinarith
    · rw [Set.indicator_of_notMem hω, mul_zero, hF_eq]; exact (Real.exp_pos _).le
  have hcoord_le : ∀ i : κ,
      ∫ ω, g (X i ω) ∂P ≤ Real.exp (-(P.real {ω | X i ω ∈ B_set}) / 2) := fun i ↦ by
    let A_i : Set Ω := {ω | X i ω ∈ B_set}
    have hAi_meas : MeasurableSet A_i := hB_meas.preimage (hX_meas i)
    have hgi_eq : (fun ω ↦ g (X i ω)) = fun ω ↦ (1 : ℝ) + (-(1 / 2 : ℝ)) * A_i.indicator 1 ω := by
      ext ω; dsimp only [g, t]
      by_cases hω : ω ∈ A_i
      · have hx : X i ω ∈ B_set := hω
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hω, Pi.one_apply, mul_one,
          Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
      · have hx : X i ω ∉ B_set := hω
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hω]
    rw [hgi_eq, integral_add (integrable_const _)
      (((integrable_const 1).indicator hAi_meas).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator_one hAi_meas]
    dsimp only [A_i]; linarith [Real.add_one_le_exp (-(P.real {ω | X i ω ∈ B_set}) / 2)]
  have hmgf_le : ∫ ω, F ω ∂P ≤ Real.exp (-μ_sum / 2) := by
    rw [hX_indep.integral_fun_prod_comp (fun i ↦ (hX_meas i).aemeasurable)
      (fun _ ↦ hg_meas.aestronglyMeasurable)]
    have hprod_le : (∏ i : κ, ∫ ω, g (X i ω) ∂P) ≤
        ∏ i : κ, Real.exp (-(P.real {ω | X i ω ∈ B_set}) / 2) := by
      gcongr with i _; exact hcoord_le i
    refine hprod_le.trans_eq ?_
    rw [← Real.exp_sum]; congr 1
    dsimp only [μ_sum]; rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hPE_le : P.real E ≤ Real.exp (-((1 - t) / 2) * μ_sum) :=
    ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf_le)).trans_eq
      (by rw [← Real.exp_sub]; congr 1; ring)
  refine hPE_le.trans (Real.exp_le_exp.mpr ?_)
  have hlog : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  nlinarith

end FiniteSampleTails

section AlmostSureConsistency

private lemma summable_exp_tendsto_atTop {m_seq : ℕ → ℕ}
    (hm_sum : ∀ γ > 0, Summable (fun k ↦ Real.exp (-γ * (m_seq k : ℝ)))) :
    ∀ᶠ k in atTop, 0 < m_seq k := by
  filter_upwards [(hm_sum 1 zero_lt_one).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)] with k hk
  by_contra! hm0; simp [Nat.le_zero.mp hm0] at hk

private lemma indep_slice_noise_tail_le {α β Ω κ : Type*}
    [PseudoMetricSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ]
    {r B η : ℝ} {m₀ : ℕ} {Z : Ω → β} {ε : κ → Ω → ℝ}
    (x_fn : β → κ → α) (z_fn : β → α)
    (hZ_meas : Measurable Z) (hε_meas : ∀ i, Measurable (ε i))
    (hindep : IndepFun Z (fun ω i ↦ ε i ω) P)
    (hε_indep : iIndepFun ε P) (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hε_bdd : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ B)
    (hball_meas : ∀ i : κ, MeasurableSet {b : β | x_fn b i ∈ Metric.ball (z_fn b) r})
    (hB : 0 < B) (hm₀ : 0 < m₀) (hη : 0 ≤ η) :
    P {ω | m₀ ≤ shrinkingBallCount r (x_fn (Z ω)) (z_fn (Z ω)) ∧
        η ≤ |shrinkingBallEstimator r (x_fn (Z ω)) (fun i ↦ ε i ω) (z_fn (Z ω))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2))) := by
  let ε_vec : Ω → κ → ℝ := fun ω i ↦ ε i ω
  have hεv_meas : Measurable ε_vec := Measurable.of_eval hε_meas
  let P_Z : Measure β := P.map Z
  let P_ε : Measure (κ → ℝ) := P.map ε_vec
  have hcoord_indep : iIndepFun (fun i (e : κ → ℝ) ↦ e i) P_ε := by
    rw [show P_ε = Measure.pi (fun i ↦ P.map (ε i)) from
      hε_indep.map_fun_eq_pi_map fun i ↦ (hε_meas i).aemeasurable]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have : IsProbabilityMeasure P_ε := hcoord_indep.isProbabilityMeasure
  have hPZ_univ : P_Z Set.univ = 1 := by
    rw [Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : IsProbabilityMeasure P_Z := ⟨hPZ_univ⟩
  have hcnt_meas : Measurable (fun b : β ↦ shrinkingBallCount r (x_fn b) (z_fn b)) := by
    have heq : (fun b : β ↦ shrinkingBallCount r (x_fn b) (z_fn b)) =
        fun b ↦ ∑ i : κ, {b' : β | x_fn b' i ∈ Metric.ball (z_fn b') r}.indicator 1 b := by
      ext b; rw [shrinkingBallCount_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hb : x_fn b i ∈ Metric.ball (z_fn b) r
        · have hb' : b ∈ {b' : β | x_fn b' i ∈ Metric.ball (z_fn b') r} := hb
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb']; rfl
        · have hb' : b ∉ {b' : β | x_fn b' i ∈ Metric.ball (z_fn b') r} := hb
          rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb']
    rw [heq]; exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (hball_meas i)
  have hest_meas : Measurable (fun p : β × (κ → ℝ) ↦
      shrinkingBallEstimator r (x_fn p.1) p.2 (z_fn p.1)) := by
    have hnum_meas : Measurable (fun p : β × (κ → ℝ) ↦
        ∑ i : κ, (Metric.ball (z_fn p.1) r).indicator (fun _ ↦ p.2 i) (x_fn p.1 i)) := by
      have heq : (fun p : β × (κ → ℝ) ↦
          ∑ i : κ, (Metric.ball (z_fn p.1) r).indicator (fun _ ↦ p.2 i) (x_fn p.1 i)) =
          fun p ↦ ∑ i : κ, ({b : β | x_fn b i ∈ Metric.ball (z_fn b) r} ×ˢ Set.univ).indicator
            (fun q : β × (κ → ℝ) ↦ q.2 i) p := by
        ext p; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hb : x_fn p.1 i ∈ Metric.ball (z_fn p.1) r
          · have hp_mem : p ∈ {b : β | x_fn b i ∈ Metric.ball (z_fn b) r} ×ˢ Set.univ :=
              ⟨hb, trivial⟩
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hp_mem]
          · have hp_nmem : p ∉ {b : β | x_fn b i ∈ Metric.ball (z_fn b) r} ×ˢ Set.univ :=
              fun h ↦ hb h.1
            rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hp_nmem]
      rw [heq]; exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).indicator
          ((hball_meas i).prod MeasurableSet.univ)
    exact Measurable.ite ((measurableSet_singleton 0).preimage (hcnt_meas.comp measurable_fst))
      measurable_const <| hnum_meas.div
        ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
          (hcnt_meas.comp measurable_fst))
  let E : Set (β × (κ → ℝ)) :=
    {p | m₀ ≤ shrinkingBallCount r (x_fn p.1) (z_fn p.1) ∧
      η ≤ |shrinkingBallEstimator r (x_fn p.1) p.2 (z_fn p.1)|}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Ici.preimage (hcnt_meas.comp measurable_fst)).inter
      (measurableSet_Ici.preimage (continuous_abs.measurable.comp hest_meas))
  rw [show {ω | m₀ ≤ shrinkingBallCount r (x_fn (Z ω)) (z_fn (Z ω)) ∧
      η ≤ |shrinkingBallEstimator r (x_fn (Z ω)) (fun i ↦ ε i ω) (z_fn (Z ω))|} =
      (fun ω ↦ (Z ω, ε_vec ω)) ⁻¹' E from rfl,
    ← Measure.map_apply (hZ_meas.prodMk hεv_meas) hE_meas,
    hindep.map_prod_eq_prod_map_map hZ_meas.aemeasurable hεv_meas.aemeasurable,
    Measure.prod_apply hE_meas]
  have hcoord_mean : ∀ i : κ, ∫ e, e i ∂P_ε = 0 := fun i ↦ by
    rw [integral_map hεv_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hε_mean i
  have hcoord_bdd : ∀ i : κ, ∀ᵐ e ∂P_ε, |e i| ≤ B := fun i ↦
    (ae_map_iff hεv_meas.aemeasurable
      (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet).mpr
      (hε_bdd i)
  let C : ℝ := 2 * Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2))
  have hslice : ∀ b : β, P_ε (Prod.mk b ⁻¹' E) ≤ ENNReal.ofReal C := fun b ↦ by
    by_cases hb : m₀ ≤ shrinkingBallCount r (x_fn b) (z_fn b)
    · rw [show Prod.mk b ⁻¹' E =
          {e | η ≤ |shrinkingBallEstimator r (x_fn b) e (z_fn b)|} by
        ext e; exact and_iff_right hb, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (measureReal_abs_shrinkingBallEstimator_noise_ge_le
        (x_fn b) (z_fn b) hcoord_indep (fun i ↦ (measurable_pi_apply i).aemeasurable)
        hcoord_mean hcoord_bdd hB hm₀ hb hη)
    · rw [show Prod.mk b ⁻¹' E = ∅ by
        ext e; exact iff_false_intro fun h ↦ hb h.1, measure_empty]
      exact bot_le
  refine (lintegral_mono hslice).trans ?_
  simp only [lintegral_const, measure_univ, mul_one]; exact le_rfl

private lemma ae_eventually_notMem_of_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable f)
    (hle : ∀ᶠ k in atTop, P (E k) ≤ ENNReal.ofReal (f k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ E k := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hle
  have htsum : (∑' k, P (E (k + K₀))) ≠ ∞ := by
    have hshift : Summable (fun k ↦ f (k + K₀)) :=
      hf_sum.comp_injective (add_left_injective K₀)
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun k ↦ hK₀ (k + K₀) (Nat.le_add_left _ _))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf_nn (k + K₀)) hshift]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨N₁ + K₀, fun k hk ↦ ?_⟩
  rw [show k = (k - K₀) + K₀ from (Nat.sub_add_cancel (by omega)).symm]
  exact hN₁ (k - K₀) (by omega)

/-- First Borel--Cantelli lower-tail bound for independent random covariates: if
$\sum_k \exp(-\mu_k / 8) < \infty$ where $\mu_k = \sum_{i \in \kappa_k} \mathbb{P}(X_{k, i} \in
B(z, r_k))$, then almost surely $N_{r_k}(X_k; z) \ge \lfloor \mu_k / 2 \rfloor + 1$ eventually. -/
theorem ae_eventually_le_shrinkingBallCount_of_iIndepFun {α Ω : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] (r : ℕ → ℝ) (z : α) {X : ∀ k, κ k → Ω → α}
    (hX_indep : ∀ k, iIndepFun (X k) P) (hX_meas : ∀ k i, Measurable (X k i))
    (hsum : Summable (fun k ↦
      Real.exp (-(∑ i : κ k, P.real {ω | X k i ω ∈ Metric.ball z (r k)}) / 8))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ⌊(∑ i : κ k, P.real {ω | X k i ω ∈ Metric.ball z (r k)}) / 2⌋₊ + 1 ≤
        shrinkingBallCount (r k) (fun i ↦ X k i ω) z := by
  let μ_k : ℕ → ℝ := fun k ↦ ∑ i : κ k, P.real {ω | X k i ω ∈ Metric.ball z (r k)}
  have hae := ae_eventually_notMem_of_eventually_le P
    (E := fun k ↦ {ω | (shrinkingBallCount (r k) (fun i ↦ X k i ω) z : ℝ) ≤ μ_k k / 2})
    (fun _ ↦ (Real.exp_pos _).le) hsum (Filter.Eventually.of_forall fun k ↦ by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_shrinkingBallCount_le_half_mean (r k) z (hX_indep k) (hX_meas k)))
  filter_upwards [hae] with ω hω
  refine hω.mono fun k hk ↦ ?_
  have hμ_nn : 0 ≤ μ_k k / 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) zero_le_two
  exact Nat.succ_le_of_lt ((Nat.floor_lt hμ_nn).mpr (not_le.mp hk))

/-- Pointwise almost-sure consistency of `ProbabilityTheory.shrinkingBallEstimator` under
stagewise covariate-noise independence, bounded centered independent noise, `ContinuousWithinAt`
at $z$, $r_k \to 0$, and deterministic ball-count lower bound $m_k$ with
$\sum_k e^{-\gamma m_k} < \infty$ for all $\gamma > 0$. -/
theorem tendsto_shrinkingBallEstimator_ae {α Ω : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {S : Set α} {m : α → ℝ} {z : α}
    (hm : ContinuousWithinAt m S z) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {X : ∀ k, κ k → Ω → α} {ε : ∀ k, κ k → Ω → ℝ} {B : ℝ} {m_seq : ℕ → ℕ}
    (hX_meas : ∀ k i, Measurable (X k i)) (hε_meas : ∀ k i, Measurable (ε k i))
    (hindep_Xε : ∀ k, IndepFun (fun ω i ↦ X k i ω) (fun ω i ↦ ε k i ω) P)
    (hε_indep : ∀ k, iIndepFun (ε k) P) (hε_mean : ∀ k i, ∫ ω, ε k i ω ∂P = 0)
    (hε_bdd : ∀ k i, ∀ᵐ ω ∂P, |ε k i ω| ≤ B) (hX_mem : ∀ k i, ∀ᵐ ω ∂P, X k i ω ∈ S)
    (hcount : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) z)
    (hm_sum : ∀ γ > 0, Summable (fun k ↦ Real.exp (-γ * (m_seq k : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ m (X k i ω) + ε k i ω) z)
      atTop (𝓝 (m z)) := by
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε_bdd' : ∀ k i, ∀ᵐ ω ∂P, |ε k i ω| ≤ B' := fun k i ↦
    (hε_bdd k i).mono fun _ hω ↦ hω.trans (le_max_left B 1)
  have hm_pos : ∀ᶠ k in atTop, 0 < m_seq k := summable_exp_tendsto_atTop hm_sum
  have hnoise_rat : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ¬ (m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) z ∧
        (1 / ((n : ℝ) + 1)) ≤
          |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) z|) := fun n ↦ by
    let η : ℝ := 1 / ((n : ℝ) + 1)
    let γ : ℝ := η ^ 2 / (2 * B' ^ 2)
    refine ae_eventually_notMem_of_eventually_le P
      (E := fun k ↦ {ω | m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) z ∧
        η ≤ |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) z|})
      (fun _ ↦ by positivity)
      ((hm_sum γ (by positivity)).mul_left 2) (hm_pos.mono fun k hk ↦ ?_)
    refine (indep_slice_noise_tail_le id (fun _ ↦ z) (Measurable.of_eval (hX_meas k))
      (hε_meas k) (hindep_Xε k) (hε_indep k) (hε_mean k) (hε_bdd' k)
      (fun i ↦ Metric.isOpen_ball.measurableSet.preimage (measurable_pi_apply i))
      hB'_pos hk (by positivity)).trans_eq ?_
    rw [show -(m_seq k : ℝ) * η ^ 2 / (2 * B' ^ 2) = -γ * (m_seq k : ℝ) by dsimp [γ]; ring]
  have hX_all : ∀ᵐ ω ∂P, ∀ k i, X k i ω ∈ S :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hX_mem k i
  filter_upwards [hX_all, hcount, ae_all_iff.mpr hnoise_rat] with ω hωS hω_cnt hω_noise
  have hbias := tendsto_shrinkingBallEstimator_of_continuousWithinAt hm hωS hr
    (hm_pos.mp (hω_cnt.mono fun _ h1 h2 ↦ lt_of_lt_of_le h2 h1))
  have hnoise_zero : Tendsto (fun k ↦
      shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) z) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn_lt : 1 / ((n : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ).mp hn; nlinarith)
    filter_upwards [hω_cnt, hω_noise n] with k hk_cnt hk_not
    rw [Real.dist_eq, sub_zero]
    exact (not_le.mp fun hge ↦ hk_not ⟨hk_cnt, hge⟩).trans hn_lt
  simpa [shrinkingBallEstimator_add] using hbias.add hnoise_zero

/-- Pointwise almost-sure consistency for stagewise independent covariates: combines the
multiplicative Chernoff ball-count lower tail directly with `tendsto_shrinkingBallEstimator_ae`
whenever $\sum_k \exp(-\gamma \mu_k) < \infty$ for all $\gamma > 0$. -/
theorem tendsto_shrinkingBallEstimator_ae_of_iIndepFun {α Ω : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {S : Set α} {m : α → ℝ} {z : α}
    (hm : ContinuousWithinAt m S z) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {X : ∀ k, κ k → Ω → α} {ε : ∀ k, κ k → Ω → ℝ} {B : ℝ}
    (hX_indep : ∀ k, iIndepFun (X k) P)
    (hX_meas : ∀ k i, Measurable (X k i)) (hε_meas : ∀ k i, Measurable (ε k i))
    (hindep_Xε : ∀ k, IndepFun (fun ω i ↦ X k i ω) (fun ω i ↦ ε k i ω) P)
    (hε_indep : ∀ k, iIndepFun (ε k) P) (hε_mean : ∀ k i, ∫ ω, ε k i ω ∂P = 0)
    (hε_bdd : ∀ k i, ∀ᵐ ω ∂P, |ε k i ω| ≤ B) (hX_mem : ∀ k i, ∀ᵐ ω ∂P, X k i ω ∈ S)
    (hμ_sum : ∀ γ > 0, Summable (fun k ↦
      Real.exp (-γ * (∑ i : κ k, P.real {ω | X k i ω ∈ Metric.ball z (r k)})))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ m (X k i ω) + ε k i ω) z)
      atTop (𝓝 (m z)) := by
  let μ_k : ℕ → ℝ := fun k ↦ ∑ i : κ k, P.real {ω | X k i ω ∈ Metric.ball z (r k)}
  let m_seq : ℕ → ℕ := fun k ↦ ⌊μ_k k / 2⌋₊ + 1
  have hsum8 : Summable (fun k ↦ Real.exp (-μ_k k / 8)) :=
    (hμ_sum (1 / 8) (by positivity)).congr fun k ↦ by dsimp only [μ_k]; congr 1; ring
  have hcount := ae_eventually_le_shrinkingBallCount_of_iIndepFun r z hX_indep hX_meas hsum8
  refine tendsto_shrinkingBallEstimator_ae hm hr hX_meas hε_meas hindep_Xε hε_indep hε_mean
    hε_bdd hX_mem hcount fun γ hγ ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    (hμ_sum (γ / 2) (half_pos hγ))
  rw [Real.exp_le_exp]
  have hlt : μ_k k / 2 < (m_seq k : ℝ) := by
    dsimp [m_seq]; exact_mod_cast Nat.lt_floor_add_one (μ_k k / 2)
  nlinarith

private lemma measurableSet_mem_ball_compact {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {K : Set α} (hK : IsCompact K) (r : ℝ) :
    MeasurableSet {p : ↥K × ↥K | (p.1 : α) ∈ Metric.ball (p.2 : α) r} := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let U : Set (↥K × ↥K) := {p | (p.1 : α) ∈ Metric.ball (p.2 : α) r}
  have hex_fin : ∀ m : ℕ, ∃ t : Finset (↥K × ↥K),
      {p : ↥K × ↥K | dist (p.1 : α) (p.2 : α) ≤ r - 1 / ((m : ℝ) + 1)} ⊆
        ⋃ q ∈ t, Metric.ball q.1 (1 / (2 * ((m : ℝ) + 1))) ×ˢ
          Metric.ball q.2 (1 / (2 * ((m : ℝ) + 1))) ∧
        (⋃ q ∈ t, Metric.ball q.1 (1 / (2 * ((m : ℝ) + 1))) ×ˢ
          Metric.ball q.2 (1 / (2 * ((m : ℝ) + 1)))) ⊆ U := fun m ↦ by
    let δ : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    let Km : Set (↥K × ↥K) := {p | dist (p.1 : α) (p.2 : α) ≤ r - 1 / ((m : ℝ) + 1)}
    have hKm : IsCompact Km := IsCompact.of_isClosed_subset isCompact_univ
      (isClosed_le (continuous_subtypeVal.fst'.dist continuous_subtypeVal.snd')
        continuous_const)
      (Set.subset_univ _)
    obtain ⟨t, htKm, htfin, htcov⟩ := hKm.elim_finite_subcover_image
      (b := Km) (c := fun q ↦ Metric.ball q.1 δ ×ˢ Metric.ball q.2 δ)
      (fun _ _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
      (fun p hp ↦ Set.mem_biUnion hp ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩)
    refine ⟨htfin.toFinset, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (htcov hp)
      exact Set.mem_iUnion₂.mpr ⟨q, htfin.mem_toFinset.mpr hqt, hpq⟩
    · obtain ⟨q, hqt, hp1, hp2⟩ := Set.mem_iUnion₂.mp hp
      have hqK : dist (q.1 : α) (q.2 : α) ≤ r - 1 / ((m : ℝ) + 1) :=
        htKm (htfin.mem_toFinset.mp hqt)
      have hd1 : dist (p.1 : α) (q.1 : α) < δ := Metric.mem_ball.mp hp1
      have hd2 : dist (p.2 : α) (q.2 : α) < δ := Metric.mem_ball.mp hp2
      have h2δ : 2 * δ = 1 / ((m : ℝ) + 1) := by dsimp [δ]; field_simp
      have htri := dist_triangle4 (p.1 : α) (q.1 : α) (q.2 : α) (p.2 : α)
      rw [dist_comm (q.2 : α) (p.2 : α)] at htri
      change (p.1 : α) ∈ Metric.ball (p.2 : α) r
      rw [Metric.mem_ball]; linarith
  choose F hF_cov hF_sub using hex_fin
  have hU_eq : U = ⋃ m : ℕ, ⋃ q ∈ F m,
      Metric.ball q.1 (1 / (2 * ((m : ℝ) + 1))) ×ˢ
        Metric.ball q.2 (1 / (2 * ((m : ℝ) + 1))) := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (Set.iUnion_subset fun m ↦ hF_sub m)
    have hp_dist : dist (p.1 : α) (p.2 : α) < r := Metric.mem_ball.mp hp
    have hpos : 0 < r - dist (p.1 : α) (p.2 : α) := sub_pos.mpr hp_dist
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - dist (p.1 : α) (p.2 : α)))
    have hm_le : 1 / ((m : ℝ) + 1) ≤ r - dist (p.1 : α) (p.2 : α) :=
      (div_le_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hpos).mp hm; nlinarith)
    exact Set.mem_iUnion.mpr ⟨m, hF_cov m (by change dist _ _ ≤ _; linarith)⟩
  change MeasurableSet U; rw [hU_eq]
  exact MeasurableSet.iUnion fun m ↦ Finset.measurableSet_biUnion (F m) fun _ _ ↦
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet

private lemma uniform_sample_slice_tail_aux {α Ω κ : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ]
    {K : Set α} (hK : IsCompact K) (hK_meas : MeasurableSet K) (k₀ : ↥K)
    {r B η : ℝ} {m₀ : ℕ} {X : κ → Ω → α} {ε : κ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hindep_Xε : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hε_indep : iIndepFun ε P) (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hε_bdd : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ B)
    (hB : 0 < B) (hm₀ : 0 < m₀) (hη : 0 ≤ η) (j : κ) :
    P {ω | (∀ i, X i ω ∈ K) ∧
        m₀ ≤ shrinkingBallCount r (fun i ↦ X i ω) (X j ω) ∧
        η ≤ |shrinkingBallEstimator r (fun i ↦ X i ω) (fun i ↦ ε i ω) (X j ω)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m₀ : ℝ) * η ^ 2 / (2 * B ^ 2))) := by
  obtain ⟨π, hπ_meas, hπ_id⟩ : ∃ π : α → ↥K, Measurable π ∧ ∀ u ∈ K, (π u : α) = u := by
    classical
    let g : α → α := fun u ↦ if u ∈ K then u else (k₀ : α)
    have hg_meas : Measurable g := Measurable.ite hK_meas measurable_id measurable_const
    have hg_mem : ∀ u, g u ∈ K := fun u ↦ by dsimp [g]; split_ifs with hu; exacts [hu, k₀.property]
    refine ⟨fun u ↦ ⟨g u, hg_mem u⟩, hg_meas.subtype_mk, fun u hu ↦ ?_⟩
    exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hsub : {ω | (∀ i, X i ω ∈ K) ∧
      m₀ ≤ shrinkingBallCount r (fun i ↦ X i ω) (X j ω) ∧
      η ≤ |shrinkingBallEstimator r (fun i ↦ X i ω) (fun i ↦ ε i ω) (X j ω)|} ⊆
      {ω | m₀ ≤ shrinkingBallCount r (fun i ↦ (π (X i ω) : α)) (π (X j ω) : α) ∧
        η ≤ |shrinkingBallEstimator r (fun i ↦ (π (X i ω) : α))
          (fun i ↦ ε i ω) (π (X j ω) : α)|} := by
    intro ω ⟨hωK, h1, h2⟩
    have hπ_eq : ∀ i, (π (X i ω) : α) = X i ω := fun i ↦ hπ_id (X i ω) (hωK i)
    change m₀ ≤ _ ∧ η ≤ _
    simpa only [hπ_eq] using ⟨h1, h2⟩
  have hpair : ∀ i : κ, Measurable (fun y : κ → ↥K ↦ (y i, y j)) :=
    fun i ↦ (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine (measure_mono hsub).trans ?_
  exact indep_slice_noise_tail_le (Z := fun ω i ↦ π (X i ω))
    (fun y i ↦ (y i : α)) (fun y ↦ (y j : α))
    (Measurable.of_eval fun i ↦ hπ_meas.comp (hX_meas i)) hε_meas
    (hindep_Xε.comp (Measurable.of_eval fun i ↦ hπ_meas.comp (measurable_pi_apply i))
      measurable_id)
    hε_indep hε_mean hε_bdd
    (fun i ↦ (measurableSet_mem_ball_compact hK r).preimage (hpair i))
    hB hm₀ hη

/-- Uniform sample-point almost-sure consistency on compact domains $S$: when
$N_{r_k}(X_k; X_{k, j}) \ge m_k$ eventually for all $j \in \kappa_k$ almost surely and
$\sum_k |\kappa_k| e^{-\gamma m_k} < \infty$ for all $\gamma > 0$,
$\max_{j \in \kappa_k} |\hat{m}_{r_k}(X_k, Y_k; X_{k, j}) - m(X_{k, j})| \to 0$ almost surely. -/
theorem tendsto_sup_abs_shrinkingBallEstimator_sub_ae {α Ω : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    {S : Set α} (hS : IsCompact S) {m : α → ℝ} (hm : ContinuousOn m S)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {X : ∀ k, κ k → Ω → α} {ε : ∀ k, κ k → Ω → ℝ} {B : ℝ} {m_seq : ℕ → ℕ}
    (hX_meas : ∀ k i, Measurable (X k i)) (hε_meas : ∀ k i, Measurable (ε k i))
    (hindep_Xε : ∀ k, IndepFun (fun ω i ↦ X k i ω) (fun ω i ↦ ε k i ω) P)
    (hε_indep : ∀ k, iIndepFun (ε k) P) (hε_mean : ∀ k i, ∫ ω, ε k i ω ∂P = 0)
    (hε_bdd : ∀ k i, ∀ᵐ ω ∂P, |ε k i ω| ≤ B) (hX_mem : ∀ k i, ∀ᵐ ω ∂P, X k i ω ∈ S)
    (hcount : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j : κ k,
      m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) (X k j ω))
    (hm_sum : ∀ γ > 0,
      Summable (fun k ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (m_seq k : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
      |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ m (X k i ω) + ε k i ω) (X k j ω) -
        m (X k j ω)|) atTop (𝓝 0) := by
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε_bdd' : ∀ k i, ∀ᵐ ω ∂P, |ε k i ω| ≤ B' := fun k i ↦
    (hε_bdd k i).mono fun _ hω ↦ hω.trans (le_max_left B 1)
  have hm_pos : ∀ᶠ k in atTop, 0 < m_seq k := summable_exp_tendsto_atTop fun γ hγ ↦
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun k ↦ le_mul_of_one_le_left (Real.exp_pos _).le
        (Nat.one_le_cast.mpr Fintype.card_pos)) (hm_sum γ hγ)
  obtain ⟨ω₀, hω₀⟩ := (hX_mem 0 (Classical.arbitrary (κ 0))).exists
  let k₀ : ↥(closure S) := ⟨X 0 (Classical.arbitrary (κ 0)) ω₀, subset_closure hω₀⟩
  have hnoise_rat : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ¬ ((∀ i, X k i ω ∈ closure S) ∧
        (∀ j : κ k, m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) (X k j ω)) ∧
        ∃ j : κ k, (1 / ((n : ℝ) + 1)) ≤
          |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) (X k j ω)|) := by
    intro n
    let η : ℝ := 1 / ((n : ℝ) + 1)
    let γ : ℝ := η ^ 2 / (2 * B' ^ 2)
    refine ae_eventually_notMem_of_eventually_le P
      (E := fun k ↦ {ω | (∀ i, X k i ω ∈ closure S) ∧
        (∀ j : κ k, m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) (X k j ω)) ∧
        ∃ j : κ k, η ≤
          |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) (X k j ω)|})
      (fun _ ↦ by positivity)
      ((hm_sum γ (by positivity)).mul_left 2) (hm_pos.mono fun k hk ↦ ?_)
    have hsub : {ω | (∀ i, X k i ω ∈ closure S) ∧
        (∀ j : κ k, m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) (X k j ω)) ∧
        ∃ j : κ k, η ≤
          |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) (X k j ω)|} ⊆
        ⋃ j : κ k, {ω | (∀ i, X k i ω ∈ closure S) ∧
          m_seq k ≤ shrinkingBallCount (r k) (fun i ↦ X k i ω) (X k j ω) ∧
          η ≤ |shrinkingBallEstimator (r k) (fun i ↦ X k i ω)
            (fun i ↦ ε k i ω) (X k j ω)|} := fun _ ⟨h1, h2, j, h3⟩ ↦
      Set.mem_iUnion.mpr ⟨j, h1, h2 j, h3⟩
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ uniform_sample_slice_tail_aux hS.closure
      isClosed_closure.measurableSet k₀ (hX_meas k) (hε_meas k) (hindep_Xε k) (hε_indep k)
      (hε_mean k) (hε_bdd' k) hB'_pos hk (by positivity) j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -(m_seq k : ℝ) * η ^ 2 / (2 * B' ^ 2) = -γ * (m_seq k : ℝ) by dsimp [γ]; ring]
    ring
  have hX_all : ∀ᵐ ω ∂P, ∀ k i, X k i ω ∈ S :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hX_mem k i
  filter_upwards [hX_all, hcount, ae_all_iff.mpr hnoise_rat] with ω hωS hω_cnt hω_noise
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hbias_ev :=
    eventually_abs_shrinkingBallEstimator_sub_lt_of_isCompact hS hm hr (half_pos hδ)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hn_lt : 1 / ((n : ℝ) + 1) < δ / 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ).mp hn; nlinarith)
  filter_upwards [hm_pos, hω_cnt, hbias_ev, hω_noise n] with k hk_mpos hk_cnt hk_bias hk_not
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _)
    (Finset.le_sup' (fun j ↦ |shrinkingBallEstimator (r k) (fun i ↦ X k i ω)
      (fun i ↦ m (X k i ω) + ε k i ω) (X k j ω) - m (X k j ω)|)
      (Finset.mem_univ (Classical.arbitrary (κ k)))))]
  refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ ?_
  have hbias_j := hk_bias (κ k) (fun i ↦ X k i ω) (X k j ω) (hωS k) (hωS k j)
    (lt_of_lt_of_le hk_mpos (hk_cnt j))
  have hnoise_j : |shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) (X k j ω)| <
      1 / ((n : ℝ) + 1) :=
    not_le.mp fun hge ↦ hk_not ⟨fun i ↦ subset_closure (hωS k i), hk_cnt, j, hge⟩
  rw [shrinkingBallEstimator_add, add_sub_right_comm]
  linarith [abs_add_le
    (shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ m (X k i ω)) (X k j ω) - m (X k j ω))
    (shrinkingBallEstimator (r k) (fun i ↦ X k i ω) (fun i ↦ ε k i ω) (X k j ω))]

end AlmostSureConsistency

section Witnesses

private noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure where
  measure_univ := by
    simp only [coinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

private lemma integral_rademacher_coinMeasure :
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂coinMeasure = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [coinMeasure, measureReal_def]

/-- Sharpness of $r_k \to 0$: for a constant radius $r_k = 1$ on $[-1/2, 1/2]$ with symmetric
designs of growing size $2(k + 1)$ and smooth regression function $m(u) = u^2$, the local ball
count diverges ($N_1(x_k; 0) = 2(k + 1)$) yet
$\hat{m}_1(x_k, m(x_k); 0) = 1/4 \not\to m(0) = 0$. -/
theorem not_tendsto_shrinkingBallEstimator_const_radius :
    ∃ x : ∀ k : ℕ, Fin (2 * (k + 1)) → ℝ,
      (∀ k i, x k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ k, shrinkingBallCount 1 (x k) 0 = 2 * (k + 1)) ∧
      ¬ Tendsto (fun k ↦ shrinkingBallEstimator 1 (x k) (fun i ↦ (x k i) ^ 2) 0)
          atTop (𝓝 ((0 : ℝ) ^ 2)) := by
  let x : ∀ k : ℕ, Fin (2 * (k + 1)) → ℝ := fun k i ↦ if (i : ℕ) < k + 1 then -(1 / 2) else 1 / 2
  have hmem : ∀ k (i : Fin (2 * (k + 1))), x k i ∈ Metric.ball (0 : ℝ) 1 := fun k i ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [x]; split_ifs <;> norm_num
  have hcnt : ∀ k, shrinkingBallCount 1 (x k) 0 = 2 * (k + 1) := fun k ↦ by
    rw [shrinkingBallCount_apply]; simp [hmem k]
  refine ⟨x, fun k i ↦ by dsimp [x]; split_ifs <;> constructor <;> norm_num, hcnt, ?_⟩
  have hval : ∀ k : ℕ,
      shrinkingBallEstimator 1 (x k) (fun i ↦ (x k i) ^ 2) 0 = 1 / 4 := fun k ↦ by
    rw [shrinkingBallEstimator_of_count_ne_zero _ (by rw [hcnt k]; omega), hcnt k]
    have hsq : ∀ i : Fin (2 * (k + 1)),
        (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (x k i) ^ 2) (x k i) = 1 / 4 := fun i ↦ by
      rw [Set.indicator_of_mem (hmem k i)]; dsimp [x]; split_ifs <;> norm_num
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    push_cast; field_simp [hk_ne]
  intro htend; simp_rw [hval, zero_pow two_ne_zero] at htend
  have heq := tendsto_nhds_unique tendsto_const_nhds htend; norm_num at heq

/-- Sharpness of diverging ball count: with $r_k = (k + 1)^{-1} \to 0$, singleton design
$X_k \equiv 0$, $m \equiv 0$, and centered Rademacher $\pm 1$ noise, every hypothesis of
`tendsto_shrinkingBallEstimator_ae` holds except $m_k \to \infty$, and almost-sure consistency
fails. -/
theorem not_ae_tendsto_shrinkingBallEstimator_const_count :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ε : ℕ → Unit → Bool → ℝ),
      (∀ k, IndepFun (fun (_ : Bool) (_ : Unit) ↦ (0 : ℝ)) (fun b i ↦ ε k i b) P) ∧
      (∀ k, iIndepFun (ε k) P) ∧
      (∀ k i, ∫ b, ε k i b ∂P = 0) ∧
      (∀ k i, ∀ᵐ b ∂P, |ε k i b| ≤ 1) ∧
      (∀ k : ℕ, shrinkingBallCount (1 / ((k : ℝ) + 1)) (fun _ : Unit ↦ (0 : ℝ)) 0 = 1) ∧
      ¬ (∀ᵐ b ∂P, Tendsto (fun k : ℕ ↦ shrinkingBallEstimator (1 / ((k : ℝ) + 1))
          (fun _ : Unit ↦ (0 : ℝ)) (fun i ↦ ε k i b) 0) atTop (𝓝 0)) := by
  let ε : ℕ → Unit → Bool → ℝ := fun _ _ b ↦ if b then 1 else -1
  have hcnt : ∀ k : ℕ, shrinkingBallCount (1 / ((k : ℝ) + 1)) (fun _ : Unit ↦ (0 : ℝ)) 0 = 1 :=
    fun _ ↦ by
      rw [shrinkingBallCount_apply, Fintype.sum_unique,
        Set.indicator_of_mem (Metric.mem_ball_self (by positivity)), Pi.one_apply]
  refine ⟨coinMeasure, inferInstance, ε, fun _ ↦ indepFun_const_left _ _,
    fun _ ↦ iIndepFun.of_subsingleton, fun _ _ ↦ integral_rademacher_coinMeasure,
    fun _ _ ↦ Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [ε], hcnt, ?_⟩
  intro hae; obtain ⟨b, hb⟩ := hae.exists
  have hval : ∀ k : ℕ, shrinkingBallEstimator (1 / ((k : ℝ) + 1))
      (fun _ : Unit ↦ (0 : ℝ)) (fun i ↦ ε k i b) 0 = if b then 1 else -1 := fun k ↦ by
    rw [shrinkingBallEstimator_of_count_ne_zero _ (by rw [hcnt k]; exact one_ne_zero), hcnt k,
      Fintype.sum_unique, Set.indicator_of_mem (Metric.mem_ball_self (by positivity)),
      Nat.cast_one, div_one]
  simp_rw [hval] at hb
  have heq := tendsto_nhds_unique tendsto_const_nhds hb
  cases b <;> norm_num at heq

/-- Concrete non-vacuity witness on $S = [0, 1]$ with distinct covariates in $[0, 1]$, independent
unit-variance Rademacher noise, nonlinear regression function $m(u) = u^2 + 1$, and shrinking
radii $r_k = (k + 2)^{-1}$ satisfying both pointwise and uniform sample-point almost-sure
consistency. -/
theorem exists_shrinkingBallConsistency_witness_Icc :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ k : ℕ, Fin ((k + 1) ^ 2) → Ω → ℝ)
      (ε : ∀ k : ℕ, Fin ((k + 1) ^ 2) → Ω → ℝ),
      (∀ k, iIndepFun (X k) P) ∧
      (∀ k, iIndepFun (ε k) P) ∧
      (∀ k, IndepFun (fun ω i ↦ X k i ω) (fun ω i ↦ ε k i ω) P) ∧
      (∀ k i, ∫ ω, ε k i ω ∂P = 0) ∧
      (∀ k i ω, |ε k i ω| = 1) ∧
      (∀ k i ω, X k i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ shrinkingBallEstimator (1 / ((k : ℝ) + 2))
        (fun i ↦ X k i ω) (fun i ↦ ((X k i ω) ^ 2 + 1) + ε k i ω) 0) atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        |shrinkingBallEstimator (1 / ((k : ℝ) + 2)) (fun i ↦ X k i ω)
          (fun i ↦ ((X k i ω) ^ 2 + 1) + ε k i ω) (X k j ω) -
          ((X k j ω) ^ 2 + 1)|) atTop (𝓝 0)) := by
  let κ : ℕ → Type := fun k ↦ Fin ((k + 1) ^ 2)
  let μ_stage : ∀ k : ℕ, Measure (κ k → Bool) := fun k ↦ Measure.pi fun _ ↦ coinMeasure
  let Ω : Type := ∀ k : ℕ, κ k → Bool
  obtain ⟨P, _, hmp⟩ : ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P),
      ∀ k, MeasurePreserving (fun ω : Ω ↦ ω k) P (μ_stage k) :=
    ⟨Measure.infinitePi μ_stage, inferInstance,
      fun k ↦ measurePreserving_eval_infinitePi μ_stage k⟩
  let ψ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let x_det : ∀ k : ℕ, κ k → ℝ :=
    fun k i ↦ (i : ℝ) / (((k + 1 : ℕ) ^ 2 : ℝ) * ((k : ℝ) + 2))
  let X : ∀ k, κ k → Ω → ℝ := fun k i _ ↦ x_det k i
  let ε : ∀ k, κ k → Ω → ℝ := fun k i ω ↦ ψ (ω k i)
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hX_meas : ∀ k i, Measurable (X k i) := fun _ _ ↦ measurable_const
  have hε_meas : ∀ k i, Measurable (ε k i) := fun k i ↦
    (Measurable.of_discrete : Measurable ψ).comp ((measurable_pi_apply i).comp (hmp k).measurable)
  have hX_indep : ∀ k, iIndepFun (X k) P := fun k ↦ by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s _
    by_cases hall : ∀ i ∈ S, x_det k i ∈ s i
    · have hpre : ∀ i ∈ S, X k i ⁻¹' s i = Set.univ := fun i hi ↦
        Set.eq_univ_of_forall fun _ ↦ hall i hi
      rw [Set.iInter₂_congr hpre, Finset.prod_congr rfl fun i hi ↦ by rw [hpre i hi]]
      simp
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      have h0 : X k i₀ ⁻¹' s i₀ = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hnot
      have hinter0 : (⋂ i ∈ S, X k i ⁻¹' s i) = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ hnot (Set.mem_iInter₂.mp hω i₀ hi₀)
      rw [hinter0, measure_empty]
      exact (Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])).symm
  have hε_indep : ∀ k, iIndepFun (ε k) P := fun k ↦ by
    have hψ : Measurable ψ := Measurable.of_discrete
    have hpi : iIndepFun (fun i (b : κ k → Bool) ↦ ψ (b i)) (μ_stage k) :=
      iIndepFun_pi fun _ ↦ hψ.aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hε_meas k i).aemeasurable]
    have hvec : P.map (fun ω i ↦ ε k i ω) = (μ_stage k).map (fun b i ↦ ψ (b i)) := by
      have hm1 : Measurable (fun b : κ k → Bool ↦ fun i ↦ ψ (b i)) :=
        Measurable.of_eval fun i ↦ hψ.comp (measurable_pi_apply i)
      rw [← (hmp k).map_eq, Measure.map_map hm1 (hmp k).measurable]; rfl
    have hcoord : ∀ i : κ k, P.map (ε k i) = (μ_stage k).map (fun b ↦ ψ (b i)) := fun i ↦ by
      have hm2 : Measurable (fun b : κ k → Bool ↦ ψ (b i)) := hψ.comp (measurable_pi_apply i)
      rw [← (hmp k).map_eq, Measure.map_map hm2 (hmp k).measurable]; rfl
    simp_rw [hvec, hcoord]
    exact hpi.map_fun_eq_pi_map fun i ↦ (hψ.comp (measurable_pi_apply i)).aemeasurable
  have hindep_Xε : ∀ k, IndepFun (fun ω i ↦ X k i ω) (fun ω i ↦ ε k i ω) P :=
    fun k ↦ indepFun_const_left (fun i ↦ x_det k i) (fun ω i ↦ ε k i ω)
  have hε_mean : ∀ k i, ∫ ω, ε k i ω ∂P = 0 := fun k i ↦ by
    have hmp_c : MeasurePreserving (fun ω : Ω ↦ ω k i) P coinMeasure :=
      (measurePreserving_eval (fun _ : κ k ↦ coinMeasure) i).comp (hmp k)
    have hint := integral_map hmp_c.aemeasurable
      (Measurable.of_discrete : Measurable ψ).aestronglyMeasurable
    rw [hmp_c.map_eq] at hint
    exact hint.symm.trans integral_rademacher_coinMeasure
  have hx_lt_r : ∀ k (i : κ k), 0 ≤ x_det k i ∧ x_det k i < r k := fun k i ↦ by
    refine ⟨by dsimp [x_det]; positivity, ?_⟩
    dsimp [x_det, r]
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hi : ((i : ℕ) : ℝ) < ((k + 1 : ℕ) ^ 2 : ℝ) := by exact_mod_cast i.isLt
    nlinarith [show (0 : ℝ) < (k : ℝ) + 2 by positivity]
  have hx_Icc : ∀ k i, x_det k i ∈ Set.Icc (0 : ℝ) 1 := fun k i ↦
    ⟨(hx_lt_r k i).1, ((hx_lt_r k i).2.trans (by
      dsimp [r]; rw [div_lt_one (by positivity)]; linarith)).le⟩
  have hcnt_zero : ∀ k, shrinkingBallCount (r k) (x_det k) 0 = (k + 1) ^ 2 := fun k ↦ by
    have hmem : ∀ i : κ k, x_det k i ∈ Metric.ball (0 : ℝ) (r k) := fun i ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hx_lt_r k i).1]
      exact (hx_lt_r k i).2
    rw [shrinkingBallCount_apply]; simp [hmem, κ]
  have hcnt_self : ∀ k (j : κ k), shrinkingBallCount (r k) (x_det k) (x_det k j) = (k + 1) ^ 2 :=
    fun k j ↦ by
      have hmem : ∀ i : κ k, x_det k i ∈ Metric.ball (x_det k j) (r k) := fun i ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx_lt_r k i, hx_lt_r k j], by linarith [hx_lt_r k i, hx_lt_r k j]⟩
      rw [shrinkingBallCount_apply]; simp [hmem, κ]
  let m_seq : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
  have hsum_quad : ∀ γ > 0,
      Summable (fun k : ℕ ↦ (m_seq k : ℝ) * Real.exp (-γ * (m_seq k : ℝ))) := by
    intro γ hγ
    have hp2 : Summable (fun k : ℕ ↦ (4 / γ ^ 2) * (1 / ((k + 1 : ℕ) ^ 2 : ℝ))) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hp2
    let N : ℝ := (m_seq k : ℝ)
    have hN_eq : N = ((k + 1 : ℕ) ^ 2 : ℝ) := by dsimp [N, m_seq]; push_cast; rfl
    have hN_pos : 0 < N := by rw [hN_eq]; positivity
    have hexp_ge : (γ * N) ^ 2 / 4 ≤ Real.exp (γ * N) := by
      have hsq : (γ * N / 2 + 1) ^ 2 ≤ Real.exp (γ * N / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (γ * N / 2)) 2
      rw [← Real.exp_natCast_mul, show (2 : ℕ) * (γ * N / 2) = γ * N by push_cast; ring] at hsq
      nlinarith
    rw [← hN_eq]
    change N * Real.exp (-γ * N) ≤ (4 / γ ^ 2) * (1 / N)
    rw [show -γ * N = -(γ * N) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have hprod : ((4 / γ ^ 2) * (1 / N)) * ((γ * N) ^ 2 / 4) = N := by
      field_simp [hγ.ne', hN_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hexp_ge
      (show 0 ≤ (4 / γ ^ 2) * (1 / N) by positivity)]
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp [r]; push_cast; ring
  have hm_cont : ContinuousOn (fun u : ℝ ↦ u ^ 2 + 1) (Set.Icc 0 1) :=
    ((continuous_pow 2).add continuous_const).continuousOn
  have hε_abs : ∀ k i ω, |ε k i ω| = 1 := fun _ _ ω ↦ by dsimp [ε, ψ]; split_ifs <;> norm_num
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ shrinkingBallEstimator (r k)
      (fun i ↦ X k i ω) (fun i ↦ ((X k i ω) ^ 2 + 1) + ε k i ω) 0) atTop (𝓝 1) := by
    rw [show 𝓝 (1 : ℝ) = 𝓝 ((0 : ℝ) ^ 2 + 1) by norm_num]
    refine tendsto_shrinkingBallEstimator_ae (S := Set.Icc 0 1) (m := fun u : ℝ ↦ u ^ 2 + 1)
      (z := 0) (X := X) (ε := ε) (B := 1) (m_seq := m_seq)
      (hm_cont 0 (by norm_num)) hr_tendsto hX_meas hε_meas hindep_Xε hε_indep hε_mean
      (fun k i ↦ Filter.Eventually.of_forall fun ω ↦ (hε_abs k i ω).le)
      (fun k i ↦ Filter.Eventually.of_forall fun _ ↦ hx_Icc k i)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun k ↦ (hcnt_zero k).ge)
      fun γ hγ ↦ Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
        (fun k ↦ le_mul_of_one_le_left (Real.exp_pos _).le
          (Nat.one_le_cast.mpr (Nat.pow_pos (Nat.succ_pos k))))
        (hsum_quad γ hγ)
  have hunif : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
      |shrinkingBallEstimator (r k) (fun i ↦ X k i ω)
        (fun i ↦ ((X k i ω) ^ 2 + 1) + ε k i ω) (X k j ω) - ((X k j ω) ^ 2 + 1)|) atTop (𝓝 0) :=
    tendsto_sup_abs_shrinkingBallEstimator_sub_ae (S := Set.Icc 0 1) (m := fun u : ℝ ↦ u ^ 2 + 1)
      (X := X) (ε := ε) (B := 1) (m_seq := m_seq)
      isCompact_Icc hm_cont hr_tendsto hX_meas hε_meas hindep_Xε hε_indep hε_mean
      (fun k i ↦ Filter.Eventually.of_forall fun ω ↦ (hε_abs k i ω).le)
      (fun k i ↦ Filter.Eventually.of_forall fun _ ↦ hx_Icc k i)
      (Filter.Eventually.of_forall fun _ ↦
        Filter.Eventually.of_forall fun k j ↦ (hcnt_self k j).ge)
      fun γ hγ ↦ (hsum_quad γ hγ).congr fun k ↦ by simp [κ, m_seq]
  exact ⟨Ω, inferInstance, P, inferInstance, X, ε, hX_indep, hε_indep, hindep_Xε, hε_mean,
    hε_abs, fun k i _ ↦ hx_Icc k i, hpt, hunif⟩

end Witnesses

end ProbabilityTheory
