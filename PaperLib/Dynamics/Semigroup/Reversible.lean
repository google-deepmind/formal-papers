module

public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Reversible Continuous Dynamical Semigroups and Concentration on Stationary Points

This module introduces measure-theoretic reversibility for continuous-time dynamical semigroups
$(S_t, E)$ with respect to a Borel measure $\mu$ on $E$, establishes concentration of reversible
probability measures on the stationary set $\mathcal{N}(S)$, and records positive, negative, and
invariance-versus-reversibility sharpness witnesses.

## Main declarations

- `Dynamics.Semigroup.IsReversibleSemigroup`, `Dynamics.Semigroup.isReversibleSemigroup_def`,
  `Dynamics.Semigroup.isReversibleSemigroup_iff`,
  `Dynamics.Semigroup.IsReversibleSemigroup.integral_eq`,
  `Dynamics.Semigroup.IsReversibleSemigroup.integral_comp_eq`: reversibility of a dynamical
  semigroup with respect to a measure $\mu$ and preservation of bounded continuous observables.
- `Dynamics.Semigroup.measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup`,
  `Dynamics.Semigroup.measure_stationarySet_eq_one_of_isReversibleSemigroup`,
  `Dynamics.Semigroup.measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup_polish`,
  `Dynamics.Semigroup.measure_stationarySet_eq_one_of_isReversibleSemigroup_polish`,
  `Dynamics.Semigroup.not_isReversibleSemigroup_of_stationarySet_empty`,
  `Dynamics.Semigroup.not_isReversibleSemigroup_of_stationarySet_empty_polish`: concentration of
  every reversible probability measure for a continuous dynamical semigroup on the stationary set
  $\mathcal{N}(S)$ on second-countable Borel metric spaces and Polish Borel spaces, and the
  empty-stationary-set obstruction.
- `Dynamics.Semigroup.isReversibleSemigroup_dirac_of_isStationaryPoint`,
  `Dynamics.Semigroup.isReversibleSemigroup_expContractionFlow_dirac_zero`,
  `Dynamics.Semigroup.stationarySet_add_right`,
  `Dynamics.Semigroup.not_isReversibleSemigroup_add_right`,
  `Dynamics.Semigroup.circleUniformMeasure`,
  `Dynamics.Semigroup.integral_planarRotationFlow_circleUniformMeasure`,
  `Dynamics.Semigroup.stationarySet_planarRotationFlow`,
  `Dynamics.Semigroup.circleUniformMeasure_stationarySet_planarRotationFlow`,
  `Dynamics.Semigroup.not_isReversibleSemigroup_planarRotationFlow_circleUniformMeasure`: positive,
  negative, and invariant-nonreversible sharpness witnesses.

## References

* Jean-Yves Le Boudec, *The Stationary Behaviour of Fluid Limits of Reversible Processes is
  Concentrated on Stationary Points*, arXiv:1009.5021 (2010) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Reversible semigroups and invariance of bounded continuous observables -/

section ReversibleDef

open MeasureTheory
open scoped BoundedContinuousFunction

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A one-parameter family of maps $S : \mathbb{R} \to E \to E$ is reversible with respect to a
measure $\mu$ on $E$ if for every $t \ge 0$ and every bounded continuous function
$h : E \times E \to \mathbb{R}$,
$\int h(y, S_t(y))\,d\mu(y) = \int h(S_t(y), y)\,d\mu(y)$. -/
def IsReversibleSemigroup (S : ℝ → E → E) (μ : Measure E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ h : (E × E) →ᵇ ℝ,
    ∫ y, h (y, S t y) ∂μ = ∫ y, h (S t y, y) ∂μ

/-- Function-level definitional equality for `Dynamics.Semigroup.IsReversibleSemigroup`. -/
lemma isReversibleSemigroup_def :
    IsReversibleSemigroup (E := E) =
      fun S μ ↦ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ h : (E × E) →ᵇ ℝ,
        ∫ y, h (y, S t y) ∂μ = ∫ y, h (S t y, y) ∂μ :=
  rfl

/-- A family $S : \mathbb{R} \to E \to E$ is reversible with respect to $\mu$ if and only if
$\int h(y, S_t(y))\,d\mu(y) = \int h(S_t(y), y)\,d\mu(y)$ for all $t \ge 0$ and
$h \in C_b(E \times E, \mathbb{R})$. -/
@[simp, grind =]
lemma isReversibleSemigroup_iff {S : ℝ → E → E} {μ : Measure E} :
    IsReversibleSemigroup S μ ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ h : (E × E) →ᵇ ℝ,
        ∫ y, h (y, S t y) ∂μ = ∫ y, h (S t y, y) ∂μ :=
  Iff.rfl

/-- Pair-observable integral symmetry for a reversible semigroup $S$ with respect to $\mu$. -/
lemma IsReversibleSemigroup.integral_eq {S : ℝ → E → E} {μ : Measure E}
    (hrev : IsReversibleSemigroup S μ) {t : ℝ} (ht : 0 ≤ t) (h : (E × E) →ᵇ ℝ) :
    ∫ y, h (y, S t y) ∂μ = ∫ y, h (S t y, y) ∂μ :=
  hrev ht h

/-- Every reversible semigroup $S$ with respect to $\mu$ preserves the $\mu$-integral of every
bounded continuous observable $g : E \to \mathbb{R}$ at all times $t \ge 0$. -/
lemma IsReversibleSemigroup.integral_comp_eq {S : ℝ → E → E} {μ : Measure E}
    (hrev : IsReversibleSemigroup S μ) {t : ℝ} (ht : 0 ≤ t) (g : E →ᵇ ℝ) :
    ∫ y, g (S t y) ∂μ = ∫ y, g y ∂μ :=
  hrev.integral_eq ht (g.compContinuous ContinuousMap.snd)

/-- Any Dirac measure concentrated at a stationary point $z \in \mathcal{N}(S)$ makes $S$
reversible. -/
theorem isReversibleSemigroup_dirac_of_isStationaryPoint [MeasurableSingletonClass E]
    {S : ℝ → E → E} {z : E} (hz : IsStationaryPoint S z) :
    IsReversibleSemigroup S (Measure.dirac z) := by
  intro t ht h
  rw [integral_dirac, integral_dirac, hz ht]

end ReversibleDef

/-! ### Concentration of reversible probability measures on the stationary set -/

section StationaryConcentration

open MeasureTheory
open scoped BoundedContinuousFunction

private def revCutoff (u : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * u))

private lemma continuous_revCutoff : Continuous revCutoff := by
  unfold revCutoff
  fun_prop

private lemma revCutoff_nonneg (u : ℝ) : 0 ≤ revCutoff u :=
  le_max_left _ _

private lemma revCutoff_le_one (u : ℝ) : revCutoff u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma revCutoff_eq_one_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : revCutoff u = 1 := by
  unfold revCutoff
  have h1 : 1 ≤ 2 - 2 * u := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma revCutoff_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : revCutoff u = 0 := by
  unfold revCutoff
  have h0 : 2 - 2 * u ≤ 0 := by linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private noncomputable def revRadialCutoff {E : Type*} [MetricSpace E]
    (c : E) (α : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ revCutoff (dist c y / α))
    (continuous_revCutoff.comp ((continuous_const.dist continuous_id).div_const α))
    1
    (fun y ↦ by
      rw [Real.norm_of_nonneg (revCutoff_nonneg _)]
      exact revCutoff_le_one _)

private noncomputable def revTestFn {E : Type*} [MetricSpace E]
    (y₀ y₁ : E) (α₀ α₁ : ℝ) : (E × E) →ᵇ ℝ :=
  (revRadialCutoff y₀ α₀).compContinuous ContinuousMap.fst *
    (revRadialCutoff y₁ α₁).compContinuous ContinuousMap.snd

private lemma revTestFn_apply {E : Type*} [MetricSpace E] (y₀ y₁ : E) (α₀ α₁ : ℝ) (y z : E) :
    revTestFn y₀ y₁ α₀ α₁ (y, z) = revCutoff (dist y₀ y / α₀) * revCutoff (dist y₁ z / α₁) :=
  rfl

private lemma revTestFn_nonneg {E : Type*} [MetricSpace E] (y₀ y₁ : E) (α₀ α₁ : ℝ) (y z : E) :
    0 ≤ revTestFn y₀ y₁ α₀ α₁ (y, z) :=
  mul_nonneg (revCutoff_nonneg _) (revCutoff_nonneg _)

private lemma measure_ball_eq_zero_of_notMem_stationarySet
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    {μ : Measure E} [IsProbabilityMeasure μ] (hrev : IsReversibleSemigroup S μ)
    {y₀ : E} (hy₀ : y₀ ∈ (stationarySet S)ᶜ) :
    ∃ r > 0, μ (Metric.ball y₀ r) = 0 := by
  rw [Set.mem_compl_iff, mem_stationarySet_iff, isStationaryPoint_iff] at hy₀
  push Not at hy₀
  rcases hy₀ with ⟨t, ht_nonneg, ht_ne⟩
  have ht_pos : 0 < t :=
    lt_of_le_of_ne ht_nonneg fun h_eq ↦ ht_ne (h_eq ▸ hS.map_zero y₀)
  let τ : ℝ := t / 2
  have hτ : 0 < τ := half_pos ht_pos
  let y₁ : E := S τ y₀
  let y₂ : E := S τ y₁
  have hy₂_eq : y₂ = S t y₀ := by
    dsimp only [y₂, y₁, τ]
    rw [← hS.map_add hτ.le hτ.le y₀, add_halves]
  have hy₂_ne : y₂ ≠ y₀ := hy₂_eq ▸ ht_ne
  let ε : ℝ := dist y₀ y₂
  have hε : 0 < ε := dist_pos.mpr hy₂_ne.symm
  have hcont_τ : Continuous (S τ) := hS.continuous_map hτ.le
  obtain ⟨α₁, hα₁_pos, hα₁⟩ :=
    Metric.continuousAt_iff.mp (hcont_τ.continuousAt (x := y₁)) (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp (hcont_τ.continuousAt (x := y₀)) (α₁ / 2) (half_pos hα₁_pos)
  let α₀ : ℝ := min δ₀ (ε / 3)
  have hα₀_pos : 0 < α₀ := lt_min hδ₀_pos (div_pos hε (by norm_num))
  have hα₀_le_δ₀ : α₀ ≤ δ₀ := min_le_left _ _
  have hα₀_lt_half : α₀ < ε / 2 := (min_le_right _ _).trans_lt (by linarith)
  let h : (E × E) →ᵇ ℝ := revTestFn y₀ y₁ α₀ α₁
  have h_zero : ∀ z : E, h (S τ z, z) = 0 := by
    intro z
    rw [revTestFn_apply]
    by_cases hz : dist z y₁ < α₁
    · have hSz : dist (S τ z) y₂ < ε / 2 := hα₁ hz
      have htri : ε ≤ dist y₀ (S τ z) + dist (S τ z) y₂ := dist_triangle y₀ (S τ z) y₂
      have hdist_gt : α₀ < dist y₀ (S τ z) := by linarith
      have hdiv : 1 ≤ dist y₀ (S τ z) / α₀ := (one_le_div hα₀_pos).mpr hdist_gt.le
      rw [revCutoff_eq_zero_of_one_le hdiv, zero_mul]
    · have hge : α₁ ≤ dist y₁ z := by
        rw [dist_comm]
        exact le_of_not_gt hz
      have hdiv : 1 ≤ dist y₁ z / α₁ := (one_le_div hα₁_pos).mpr hge
      rw [revCutoff_eq_zero_of_one_le hdiv, mul_zero]
  have h_one : ∀ y ∈ Metric.ball y₀ (α₀ / 2), h (y, S τ y) = 1 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy_lt_δ₀ : dist y y₀ < δ₀ := (hy.trans (half_lt_self hα₀_pos)).trans_le hα₀_le_δ₀
    have hSy : dist (S τ y) y₁ < α₁ / 2 := hδ₀ hy_lt_δ₀
    have hdiv₀ : dist y₀ y / α₀ ≤ 1 / 2 := by
      rw [dist_comm, div_le_iff₀ hα₀_pos]
      linarith
    have hdiv₁ : dist y₁ (S τ y) / α₁ ≤ 1 / 2 := by
      rw [dist_comm, div_le_iff₀ hα₁_pos]
      linarith
    rw [revTestFn_apply, revCutoff_eq_one_of_le_half hdiv₀, revCutoff_eq_one_of_le_half hdiv₁,
      mul_one]
  have h_int_zero : ∫ y, h (y, S τ y) ∂μ = 0 := by
    rw [hrev.integral_eq hτ.le h]
    simp_rw [h_zero]
    exact integral_zero _ _
  let f : E →ᵇ ℝ := h.compContinuous ⟨fun y ↦ (y, S τ y), continuous_id.prodMk hcont_τ⟩
  have hf_int : Integrable (fun y ↦ h (y, S τ y)) μ := f.integrable μ
  let B : Set E := Metric.ball y₀ (α₀ / 2)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hg_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hg_le : ∀ y : E, B.indicator (fun _ ↦ (1 : ℝ)) y ≤ h (y, S τ y) := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, h_one y hy]
    · rw [Set.indicator_of_notMem hy]
      exact revTestFn_nonneg y₀ y₁ α₀ α₁ y (S τ y)
  have hle_zero : μ.real B ≤ 0 := by
    calc
      μ.real B = ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ :=
        (integral_indicator_one hB_meas).symm
      _ ≤ ∫ y, h (y, S τ y) ∂μ := integral_mono hg_int hf_int hg_le
      _ = 0 := h_int_zero
  have hB_zero : μ B = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ B)).mp (le_antisymm hle_zero measureReal_nonneg)
  exact ⟨α₀ / 2, half_pos hα₀_pos, hB_zero⟩

/-- On a second-countable Borel metric space $E$, any probability measure $\mu$ making a
continuous dynamical semigroup $S$ reversible assigns measure zero to the complement of the
stationary set $\mathcal{N}(S)$. -/
theorem measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {μ : Measure E} [IsProbabilityMeasure μ]
    (hrev : IsReversibleSemigroup S μ) :
    μ (stationarySet S)ᶜ = 0 := by
  choose r hr_pos hr_zero using
    fun y : {y : E // y ∈ (stationarySet S)ᶜ} ↦
      measure_ball_eq_zero_of_notMem_stationarySet hS hrev y.property
  have h_open : ∀ y : {y : E // y ∈ (stationarySet S)ᶜ}, IsOpen (Metric.ball y.val (r y)) :=
    fun _ ↦ Metric.isOpen_ball
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun y : {y : E // y ∈ (stationarySet S)ᶜ} ↦ Metric.ball y.val (r y)) h_open
  have h_sub : (stationarySet S)ᶜ ⊆ ⋃ y ∈ T, Metric.ball y.val (r y) := by
    intro x hx
    rw [hT_eq, Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  have h_null : μ (⋃ y ∈ T, Metric.ball y.val (r y)) = 0 :=
    (measure_biUnion_null_iff hT_count).mpr fun y _ ↦ hr_zero y
  exact measure_mono_null h_sub h_null

/-- On a second-countable Borel metric space $E$, every probability measure $\mu$ making a
continuous dynamical semigroup $S$ reversible concentrates full mass on the stationary set:
$\mu(\mathcal{N}(S)) = 1$. -/
theorem measure_stationarySet_eq_one_of_isReversibleSemigroup
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {μ : Measure E} [IsProbabilityMeasure μ]
    (hrev : IsReversibleSemigroup S μ) :
    μ (stationarySet S) = 1 :=
  (prob_compl_eq_zero_iff (isClosed_stationarySet hS).measurableSet).mp
    (measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup hS hrev)

/-- On a Polish Borel space $E$, any probability measure $\mu$ making a continuous dynamical
semigroup $S$ reversible assigns measure zero to the complement of the stationary set
$\mathcal{N}(S)$. -/
theorem measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup_polish
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {μ : Measure E} [IsProbabilityMeasure μ]
    (hrev : IsReversibleSemigroup S μ) :
    μ (stationarySet S)ᶜ = 0 := by
  let := TopologicalSpace.completelyMetrizableMetric E
  exact measure_compl_stationarySet_eq_zero_of_isReversibleSemigroup hS hrev

/-- On a Polish Borel space $E$, every probability measure $\mu$ making a continuous dynamical
semigroup $S$ reversible concentrates full mass on the stationary set:
$\mu(\mathcal{N}(S)) = 1$. -/
theorem measure_stationarySet_eq_one_of_isReversibleSemigroup_polish
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) {μ : Measure E} [IsProbabilityMeasure μ]
    (hrev : IsReversibleSemigroup S μ) :
    μ (stationarySet S) = 1 := by
  let := TopologicalSpace.completelyMetrizableMetric E
  exact measure_stationarySet_eq_one_of_isReversibleSemigroup hS hrev

/-- If a continuous dynamical semigroup $S$ on a second-countable Borel metric space $E$ has empty
stationary set ($\mathcal{N}(S) = \emptyset$), then $S$ cannot be reversible with respect to any
probability measure $\mu$ on $E$. -/
theorem not_isReversibleSemigroup_of_stationarySet_empty
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) (h_empty : stationarySet S = ∅)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ¬ IsReversibleSemigroup S μ := by
  intro hrev
  have h1 : μ (stationarySet S) = 1 :=
    measure_stationarySet_eq_one_of_isReversibleSemigroup hS hrev
  rw [h_empty, measure_empty] at h1
  exact zero_ne_one h1

/-- Polish-space variant of `not_isReversibleSemigroup_of_stationarySet_empty`: if a continuous
dynamical semigroup $S$ on a Polish Borel space $E$ has empty stationary set, then $S$ cannot be
reversible with respect to any probability measure $\mu$ on $E$. -/
theorem not_isReversibleSemigroup_of_stationarySet_empty_polish
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E → E} (hS : IsContinuousSemigroup S) (h_empty : stationarySet S = ∅)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ¬ IsReversibleSemigroup S μ := by
  let := TopologicalSpace.completelyMetrizableMetric E
  exact not_isReversibleSemigroup_of_stationarySet_empty hS h_empty μ

end StationaryConcentration

/-! ### Positive, negative, and invariant-nonreversible sharpness witnesses -/

section ReversibleWitnesses

open MeasureTheory
open scoped BoundedContinuousFunction

/-- Positive witness: the linear exponential contraction flow with rate $\gamma = 1$ on
$\mathbb{R}$ is reversible with respect to the Dirac probability measure $\delta_0$. -/
theorem isReversibleSemigroup_expContractionFlow_dirac_zero :
    IsReversibleSemigroup (expContractionFlow (E := ℝ) 1) (Measure.dirac (0 : ℝ)) := by
  refine isReversibleSemigroup_dirac_of_isStationaryPoint ?_
  rw [← mem_stationarySet_iff, stationarySet_expContractionFlow one_ne_zero]
  rfl

private lemma isContinuousSemigroup_add_right :
    IsContinuousSemigroup (fun (t : ℝ) (x : ℝ) ↦ x + t) := by
  refine ⟨fun x ↦ add_zero x, fun t s _ _ x ↦ by dsimp only; ring, fun t _ ↦ ?_⟩
  fun_prop

/-- The translation semigroup $T_t(x) = x + t$ on $\mathbb{R}$ has empty stationary set. -/
theorem stationarySet_add_right :
    stationarySet (fun (t : ℝ) (x : ℝ) ↦ x + t) = ∅ := by
  ext x
  simp only [mem_stationarySet_iff, isStationaryPoint_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 := hx zero_le_one
  linarith

/-- Negative witness: the translation semigroup $T_t(x) = x + t$ on $\mathbb{R}$ is not
reversible with respect to any probability measure $\mu$ on $\mathbb{R}$. -/
theorem not_isReversibleSemigroup_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ IsReversibleSemigroup (fun (t : ℝ) (x : ℝ) ↦ x + t) μ :=
  not_isReversibleSemigroup_of_stationarySet_empty
    isContinuousSemigroup_add_right stationarySet_add_right μ

/-- Normalized uniform probability measure on the unit circle $S^1 \subseteq \mathbb{R}^2$,
obtained by pushing forward $(2\pi)^{-1} \, d\theta|_{[0, 2\pi]}$ along
$\theta \mapsto (\cos \theta, \sin \theta)$. -/
noncomputable def circleUniformMeasure : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ •
    ((volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).map fun θ ↦ (Real.cos θ, Real.sin θ))

/-- Function-level definitional equality for `Dynamics.Semigroup.circleUniformMeasure`. -/
lemma circleUniformMeasure_def :
    circleUniformMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ •
        ((volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).map
          fun θ ↦ (Real.cos θ, Real.sin θ)) :=
  rfl

/-- The normalized uniform circle measure `Dynamics.Semigroup.circleUniformMeasure` is a
probability measure on $\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureCircleUniformMeasure :
    IsProbabilityMeasure circleUniformMeasure := by
  constructor
  rw [circleUniformMeasure_def, smul_apply, smul_eq_mul]
  have hγ_meas : Measurable (fun θ : ℝ ↦ (Real.cos θ, Real.sin θ)) := by
    fun_prop
  rw [Measure.map_apply hγ_meas MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- Invariance of `Dynamics.Semigroup.circleUniformMeasure` under `planarRotationFlow`:
for every $t \in \mathbb{R}$ and bounded continuous $g : \mathbb{R}^2 \to \mathbb{R}$,
$\int g(R_t p)\,d\mu_{\mathrm{circ}}(p) = \int g(p)\,d\mu_{\mathrm{circ}}(p)$. -/
theorem integral_planarRotationFlow_circleUniformMeasure (t : ℝ) (g : (ℝ × ℝ) →ᵇ ℝ) :
    ∫ p, g (planarRotationFlow t p) ∂circleUniformMeasure =
      ∫ p, g p ∂circleUniformMeasure := by
  let γ : ℝ → ℝ × ℝ := fun θ ↦ (Real.cos θ, Real.sin θ)
  have hγ_meas : Measurable γ := by
    fun_prop
  have h_int_formula : ∀ φ : (ℝ × ℝ) →ᵇ ℝ,
      ∫ p, φ p ∂circleUniformMeasure =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (γ θ) := by
    intro φ
    rw [circleUniformMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le), smul_eq_mul,
      integral_map hγ_meas.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hrot_cont : Continuous (planarRotationFlow t) := by
    rw [funext (planarRotationFlow_apply t)]
    fun_prop
  let gRot : (ℝ × ℝ) →ᵇ ℝ := g.compContinuous ⟨planarRotationFlow t, hrot_cont⟩
  have hrot_eq : ∀ θ : ℝ, planarRotationFlow t (γ θ) = γ (θ + t) := by
    intro θ
    refine Prod.ext ?_ ?_
    · simp only [γ, planarRotationFlow_fst, Real.cos_add]
    · simp only [γ, planarRotationFlow_snd, Real.sin_add]
      ring
  have hper : Function.Periodic (fun θ : ℝ ↦ g (γ θ)) (2 * Real.pi) := by
    intro θ
    simp only [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h_lhs : ∫ p, g (planarRotationFlow t p) ∂circleUniformMeasure =
      ∫ p, gRot p ∂circleUniformMeasure := rfl
  rw [h_lhs, h_int_formula gRot, h_int_formula g]
  congr 1
  calc
    ∫ θ in (0 : ℝ)..(2 * Real.pi), gRot (γ θ)
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ (θ + t)) := by
          simp only [gRot, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
            hrot_eq]
    _ = ∫ θ in (0 + t)..(2 * Real.pi + t), g (γ θ) :=
          intervalIntegral.integral_comp_add_right (fun θ ↦ g (γ θ)) t
    _ = ∫ θ in t..(t + 2 * Real.pi), g (γ θ) := by
          rw [zero_add, add_comm (2 * Real.pi) t]
    _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), g (γ θ) :=
          hper.intervalIntegral_add_eq t 0
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (γ θ) := by
          rw [zero_add]

/-- The stationary set of `planarRotationFlow` on $\mathbb{R} \times \mathbb{R}$ is the
singleton $\{(0, 0)\}$. -/
theorem stationarySet_planarRotationFlow :
    stationarySet planarRotationFlow = {(0, 0)} := by
  ext p
  simp only [mem_stationarySet_iff, isStationaryPoint_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    have hpi := hp Real.pi_pos.le
    have h1 := congr_arg Prod.fst hpi
    have h2 := congr_arg Prod.snd hpi
    simp only [planarRotationFlow_fst, planarRotationFlow_snd, Real.cos_pi, Real.sin_pi, mul_neg,
      mul_one, mul_zero, sub_zero, zero_add] at h1 h2
    ext <;> linarith
  · rintro rfl t _
    exact Prod.ext
      (by simp only [planarRotationFlow_fst, zero_mul, sub_self])
      (by simp only [planarRotationFlow_snd, zero_mul, add_zero])

/-- The uniform circle measure `Dynamics.Semigroup.circleUniformMeasure` assigns measure zero to
the stationary set of `planarRotationFlow`. -/
theorem circleUniformMeasure_stationarySet_planarRotationFlow :
    circleUniformMeasure (stationarySet planarRotationFlow) = 0 := by
  rw [stationarySet_planarRotationFlow, circleUniformMeasure_def, smul_apply, smul_eq_mul]
  have hγ_meas : Measurable (fun θ : ℝ ↦ (Real.cos θ, Real.sin θ)) := by
    fun_prop
  have hpre : (fun θ : ℝ ↦ (Real.cos θ, Real.sin θ)) ⁻¹' {(0, 0)} = ∅ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hc hs
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hc, hs] at h1
    norm_num at h1
  rw [Measure.map_apply hγ_meas (measurableSet_singleton _), hpre, measure_empty, mul_zero]

/-- Sharpness witness: although `circleUniformMeasure` is invariant under `planarRotationFlow`,
`planarRotationFlow` is not reversible with respect to `circleUniformMeasure`. -/
theorem not_isReversibleSemigroup_planarRotationFlow_circleUniformMeasure :
    ¬ IsReversibleSemigroup planarRotationFlow circleUniformMeasure := by
  intro hrev
  have h1 : circleUniformMeasure (stationarySet planarRotationFlow) = 1 :=
    measure_stationarySet_eq_one_of_isReversibleSemigroup
      isContinuousSemigroup_planarRotationFlow hrev
  rw [circleUniformMeasure_stationarySet_planarRotationFlow] at h1
  exact zero_ne_one h1

end ReversibleWitnesses

end Dynamics.Semigroup
