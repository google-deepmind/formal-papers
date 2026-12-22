module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Little's Law: Finite-Horizon, Boundary-Corrected, and Asymptotic Sample-Path Identities

This module develops sample-path Little's Law $L = \lambda W$ across three levels of generality:

1. **Window sojourn geometry**: `ProbabilityTheory.sojournInWindow`, nonnegativity, monotonicity,
   exact reduction on subintervals of $[0, T]$, exact boundary decomposition
   `sojournInWindow_eq_sub_add_boundary`, and Lebesgue interval-integral representations over
   open (`Set.Ioo`) and half-open (`Set.Ico`) sojourn intervals.
2. **Finite-horizon queueing observables**: `ProbabilityTheory.windowQueueLength`,
   `ProbabilityTheory.timeAvgQueueLength`, `ProbabilityTheory.empiricalArrivalRate`,
   `ProbabilityTheory.meanResponseTime`, the empty-boundary finite-horizon identity
   `timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime`, and the general non-zero
   boundary decomposition `timeAvgQueueLength_general_boundary`.
3. **Asymptotic sample-path Little's Law and PASTA**: `ProbabilityTheory.arrivalCount`,
   `ProbabilityTheory.pathQueueLength`, `ProbabilityTheory.timeAvgPathQueueLength`,
   `ProbabilityTheory.arrivalAvgQueueLength`, Stidham's deterministic sample-path theorem
   `tendsto_timeAvgPathQueueLength_eq_mul` allowing arbitrary finite initial customers, the PASTA
   arrival-average bridge `tendsto_arrivalAvg_eq_mul_of_pasta`, and concrete $N \ge 2$ finite- and
   infinite-horizon benchmark witnesses.

## Main declarations

* `ProbabilityTheory.sojournInWindow`, `ProbabilityTheory.sojournInWindow_eq_sub_of_mem_Icc`,
  `ProbabilityTheory.sojournInWindow_eq_sub_add_boundary`,
  `ProbabilityTheory.integral_indicator_Ioo_eq_sojournInWindow`,
  `ProbabilityTheory.integral_indicator_Ico_eq_sojournInWindow`.
* `ProbabilityTheory.windowQueueLength`, `ProbabilityTheory.timeAvgQueueLength`,
  `ProbabilityTheory.empiricalArrivalRate`, `ProbabilityTheory.meanResponseTime`,
  `ProbabilityTheory.timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime`,
  `ProbabilityTheory.timeAvgQueueLength_general_boundary`.
* `ProbabilityTheory.arrivalCount`, `ProbabilityTheory.pathQueueLength`,
  `ProbabilityTheory.timeAvgPathQueueLength`, `ProbabilityTheory.arrivalAvgQueueLength`,
  `ProbabilityTheory.tendsto_timeAvgPathQueueLength_eq_mul`,
  `ProbabilityTheory.tendsto_arrivalAvg_eq_mul_of_pasta`.

## References

* Nanshan Jia, Ramesh Johari, Nian Si, Zeyu Zheng, *Experimentation for Different Scheduling
  Policies on Queues: Mixed Differences-in-Q Estimators Based on Little's Law*, arXiv:2605.29641
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Window Sojourn Time and Interval Integrals -/

section WindowSojourn

/-- Length of the overlap $[a, b] \cap [0, T]$ of a customer's sojourn interval $[a, b]$ with
the observation window $[0, T]$, equal to $\max(0, \min(b, T) - \max(a, 0))$. -/
def sojournInWindow (a b T : ℝ) : ℝ :=
  max 0 (min b T - max a 0)

/-- Definitional formula for `ProbabilityTheory.sojournInWindow`. -/
lemma sojournInWindow_def (a b T : ℝ) :
    sojournInWindow a b T = max 0 (min b T - max a 0) := by rfl

/-- Zero-length intervals have zero sojourn in any window. -/
@[simp, grind =]
lemma sojournInWindow_self (a T : ℝ) : sojournInWindow a a T = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_left a T).trans (le_max_left a 0)

/-- Sojourn in a zero-horizon window `[0, 0]` vanishes identically. -/
@[simp, grind =]
lemma sojournInWindow_zero_right (a b : ℝ) : sojournInWindow a b 0 = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_right b 0).trans (le_max_right a 0)

/-- Sojourn vanishes when `b ≤ a`. -/
lemma sojournInWindow_of_le {a b : ℝ} (hab : b ≤ a) (T : ℝ) :
    sojournInWindow a b T = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_left b T).trans (hab.trans (le_max_left a 0))

/-- Sojourn vanishes when `T ≤ 0`. -/
lemma sojournInWindow_of_nonpos {a b T : ℝ} (hT : T ≤ 0) :
    sojournInWindow a b T = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_right b T).trans (hT.trans (le_max_right a 0))

/-- Sojourn vanishes when departure occurs at or before time `0`. -/
lemma sojournInWindow_of_nonpos_right {a b : ℝ} (hb : b ≤ 0) (T : ℝ) :
    sojournInWindow a b T = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_left b T).trans (hb.trans (le_max_right a 0))

/-- Sojourn vanishes when arrival occurs at or after time `T`. -/
lemma sojournInWindow_of_le_left {a b T : ℝ} (ha : T ≤ a) :
    sojournInWindow a b T = 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]
  exact (min_le_right b T).trans (ha.trans (le_max_left a 0))

/-- Unconditional nonnegativity of `ProbabilityTheory.sojournInWindow`. -/
lemma sojournInWindow_nonneg (a b T : ℝ) : 0 ≤ sojournInWindow a b T :=
  le_max_left 0 _

/-- Characterization of when `sojournInWindow a b T` vanishes. -/
lemma sojournInWindow_eq_zero_iff (a b T : ℝ) :
    sojournInWindow a b T = 0 ↔ min b T ≤ max a 0 := by
  rw [sojournInWindow_def, max_eq_left_iff, sub_nonpos]

/-- Characterization of strict positivity of `sojournInWindow a b T`. -/
lemma sojournInWindow_pos_iff (a b T : ℝ) :
    0 < sojournInWindow a b T ↔ max a 0 < min b T := by
  rw [sojournInWindow_def, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- Window sojourn never exceeds the full sojourn length `b - a` when `a ≤ b`. -/
lemma sojournInWindow_le_sub {a b : ℝ} (hab : a ≤ b) (T : ℝ) :
    sojournInWindow a b T ≤ b - a := by
  rw [sojournInWindow_def, max_le_iff]
  refine ⟨sub_nonneg.mpr hab, ?_⟩
  linarith [min_le_left b T, le_max_left a 0]

/-- Window sojourn never exceeds the horizon `T` when `0 ≤ T`. -/
lemma sojournInWindow_le_self {a b T : ℝ} (hT : 0 ≤ T) :
    sojournInWindow a b T ≤ T := by
  rw [sojournInWindow_def, max_le_iff]
  refine ⟨hT, ?_⟩
  linarith [min_le_right b T, le_max_right a 0]

/-- Monotonicity of `sojournInWindow` in the right horizon endpoint `T`. -/
lemma sojournInWindow_mono_right {a b T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    sojournInWindow a b T₁ ≤ sojournInWindow a b T₂ := by
  rw [sojournInWindow_def, sojournInWindow_def]
  exact max_le_max_left 0 (sub_le_sub_right (min_le_min_left b hT) _)

/-- When `0 ≤ a ≤ b ≤ T`, the window sojourn equals the full sojourn `b - a`. -/
lemma sojournInWindow_eq_sub {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    sojournInWindow a b T = b - a := by
  rw [sojournInWindow_def, min_eq_left hb, max_eq_left ha,
    max_eq_right (sub_nonneg.mpr hab)]

/-- When both endpoints `a` and `b` lie in `[0, T]` with `a ≤ b`,
`sojournInWindow a b T = b - a`. -/
lemma sojournInWindow_eq_sub_of_mem_Icc {a b T : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    sojournInWindow a b T = b - a :=
  sojournInWindow_eq_sub ha.1 hab hb.2

/-- For an arrival in `[0, T]` (`0 ≤ a ≤ T`, `a ≤ b`), `sojournInWindow a b T` equals the total
sojourn `b - a` minus the remaining sojourn `max 0 (b - T)` past `T`. -/
lemma sojournInWindow_eq_sub_of_le_left {a b T : ℝ}
    (ha0 : 0 ≤ a) (haT : a ≤ T) (hab : a ≤ b) :
    sojournInWindow a b T = (b - a) - max 0 (b - T) := by
  rw [sojournInWindow_def, max_eq_left ha0]
  rcases le_total b T with hbT | hTb
  · rw [min_eq_left hbT, max_eq_right (sub_nonneg.mpr hab),
      max_eq_left (sub_nonpos.mpr hbT), sub_zero]
  · rw [min_eq_right hTb, max_eq_right (sub_nonneg.mpr haT),
      max_eq_right (sub_nonneg.mpr hTb)]
    ring

/-- For an initial customer (`a ≤ 0`), `sojournInWindow a b T` equals `max 0 (min b T)`. -/
lemma sojournInWindow_of_nonpos_left {a b T : ℝ} (ha : a ≤ 0) :
    sojournInWindow a b T = max 0 (min b T) := by
  rw [sojournInWindow_def, max_eq_right ha, sub_zero]

/-- Exact single-customer boundary identity decomposing `sojournInWindow a b T` into total
sojourn `b - a`, boundary overshoots `max 0 (-a) + max 0 (b - T)`, and the out-of-window
disjointness correction `max 0 (-b) + max 0 (a - T)` for `a ≤ b` and `0 ≤ T`. -/
theorem sojournInWindow_eq_sub_add_boundary {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    sojournInWindow a b T =
      (b - a) - (max 0 (-a) + max 0 (b - T)) + (max 0 (-b) + max 0 (a - T)) := by
  rw [sojournInWindow_def]
  rcases le_total a 0 with ha0 | h0a <;> rcases le_total b 0 with hb0 | h0b <;>
    rcases le_total a T with haT | hTa <;> rcases le_total b T with hbT | hTb <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      neg_nonneg, neg_nonpos, sub_nonneg, sub_nonpos, *] <;> linarith

/-- Partition-of-sojourn identity: for `a ≤ b` and `0 ≤ T`, the full sojourn `b - a` is the sum
of `sojournInWindow a b T`, pre-horizon sojourn `max 0 (min b 0 - a)`, and post-horizon sojourn
`max 0 (b - max a T)`. -/
theorem sojournInWindow_add_outside_eq_sub {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    sojournInWindow a b T + max 0 (min b 0 - a) + max 0 (b - max a T) = b - a := by
  rw [sojournInWindow_def]
  rcases le_total a 0 with ha0 | h0a <;> rcases le_total b 0 with hb0 | h0b <;>
    rcases le_total a T with haT | hTa <;> rcases le_total b T with hbT | hTb <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      sub_nonneg, sub_nonpos, *] <;> linarith

private lemma volume_Ioo_inter_Ioc_eq (a b T : ℝ) :
    volume (Set.Ioo a b ∩ Set.Ioc 0 T) = ENNReal.ofReal (sojournInWindow a b T) := by
  have hsub : Set.Ioo (max a 0) (min b T) ⊆ Set.Ioo a b ∩ Set.Ioc 0 T := by
    intro u hu
    rcases hu with ⟨hu1, hu2⟩
    exact ⟨⟨(le_max_left a 0).trans_lt hu1, hu2.trans_le (min_le_left b T)⟩,
      (le_max_right a 0).trans_lt hu1, (hu2.trans_le (min_le_right b T)).le⟩
  have hdiff : Set.Ioo a b ∩ Set.Ioc 0 T ⊆ Set.Ioo (max a 0) (min b T) ∪ {T} := by
    intro u hu
    rcases hu with ⟨⟨hua, hub⟩, hu0, huT⟩
    by_cases hEq : u = T
    · exact Or.inr hEq
    · exact Or.inl ⟨max_lt hua hu0, lt_min hub (lt_of_le_of_ne huT hEq)⟩
  have hle₁ : volume (Set.Ioo a b ∩ Set.Ioc 0 T) ≤ volume (Set.Ioo (max a 0) (min b T)) := by
    calc
      volume (Set.Ioo a b ∩ Set.Ioc 0 T)
          ≤ volume (Set.Ioo (max a 0) (min b T) ∪ {T}) := measure_mono hdiff
      _ ≤ volume (Set.Ioo (max a 0) (min b T)) + volume ({T} : Set ℝ) :=
        measure_union_le _ _
      _ = volume (Set.Ioo (max a 0) (min b T)) := by simp
  have hvol : volume (Set.Ioo a b ∩ Set.Ioc 0 T) = volume (Set.Ioo (max a 0) (min b T)) :=
    le_antisymm hle₁ (measure_mono hsub)
  rw [hvol, Real.volume_Ioo, sojournInWindow_def]
  rcases le_total 0 (min b T - max a 0) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

private lemma volume_Ico_inter_Ioc_eq (a b T : ℝ) :
    volume (Set.Ico a b ∩ Set.Ioc 0 T) = ENNReal.ofReal (sojournInWindow a b T) := by
  have hsub : Set.Ioo (max a 0) (min b T) ⊆ Set.Ico a b ∩ Set.Ioc 0 T := by
    intro u hu
    rcases hu with ⟨hu1, hu2⟩
    exact ⟨⟨(le_max_left a 0).trans hu1.le, hu2.trans_le (min_le_left b T)⟩,
      (le_max_right a 0).trans_lt hu1, (hu2.trans_le (min_le_right b T)).le⟩
  have hdiff : Set.Ico a b ∩ Set.Ioc 0 T ⊆ Set.Ioo (max a 0) (min b T) ∪ {a, T} := by
    intro u hu
    rcases hu with ⟨⟨hua, hub⟩, hu0, huT⟩
    by_cases hEqA : u = a
    · exact Or.inr (Or.inl hEqA)
    · by_cases hEqT : u = T
      · exact Or.inr (Or.inr hEqT)
      · exact Or.inl ⟨max_lt (lt_of_le_of_ne hua (Ne.symm hEqA)) hu0,
          lt_min hub (lt_of_le_of_ne huT hEqT)⟩
  have hnull : volume ({a, T} : Set ℝ) = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc
      volume ({a, T} : Set ℝ) = volume ({a} ∪ {T} : Set ℝ) := rfl
      _ ≤ volume ({a} : Set ℝ) + volume ({T} : Set ℝ) := measure_union_le _ _
      _ = 0 := by simp
  have hle₁ : volume (Set.Ico a b ∩ Set.Ioc 0 T) ≤ volume (Set.Ioo (max a 0) (min b T)) := by
    calc
      volume (Set.Ico a b ∩ Set.Ioc 0 T)
          ≤ volume (Set.Ioo (max a 0) (min b T) ∪ {a, T}) := measure_mono hdiff
      _ ≤ volume (Set.Ioo (max a 0) (min b T)) + volume ({a, T} : Set ℝ) :=
        measure_union_le _ _
      _ = volume (Set.Ioo (max a 0) (min b T)) := by rw [hnull, add_zero]
  have hvol : volume (Set.Ico a b ∩ Set.Ioc 0 T) = volume (Set.Ioo (max a 0) (min b T)) :=
    le_antisymm hle₁ (measure_mono hsub)
  rw [hvol, Real.volume_Ioo, sojournInWindow_def]
  rcases le_total 0 (min b T - max a 0) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-- The Lebesgue interval integral of the indicator of an open sojourn interval `(a, b)` over
`[0, T]` (`0 ≤ T`) equals `sojournInWindow a b T`. -/
theorem integral_indicator_Ioo_eq_sojournInWindow (a b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) u =
      sojournInWindow a b T := by
  rw [intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply measurableSet_Ioo,
    volume_Ioo_inter_Ioc_eq a b T, ENNReal.toReal_ofReal (sojournInWindow_nonneg a b T)]

/-- The Lebesgue interval integral of the indicator of a half-open sojourn interval `[a, b)` over
`[0, T]` (`0 ≤ T`) equals `sojournInWindow a b T`. -/
theorem integral_indicator_Ico_eq_sojournInWindow (a b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) u =
      sojournInWindow a b T := by
  rw [intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply measurableSet_Ico,
    volume_Ico_inter_Ioc_eq a b T, ENNReal.toReal_ofReal (sojournInWindow_nonneg a b T)]

end WindowSojourn

/-! ### 2. Finite-Horizon Queueing Observables and Boundary Decomposition -/

section FiniteHorizon

/-- Instantaneous queue length at time `u` induced by a finite customer index set `s` with
arrival times `t` and departure times `d`. -/
def windowQueueLength {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ s, if t i < u ∧ u < d i then 1 else 0

/-- Definitional formula for `ProbabilityTheory.windowQueueLength`. -/
lemma windowQueueLength_def {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (u : ℝ) :
    windowQueueLength s t d u = ∑ i ∈ s, if t i < u ∧ u < d i then 1 else 0 := by rfl

/-- An empty customer set produces zero queue length at all times. -/
@[simp, grind =]
lemma windowQueueLength_empty {ι : Type*} (t d : ι → ℝ) (u : ℝ) :
    windowQueueLength (∅ : Finset ι) t d u = 0 := by
  simp [windowQueueLength_def]

/-- Nonnegativity of `ProbabilityTheory.windowQueueLength`. -/
lemma windowQueueLength_nonneg {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (u : ℝ) :
    0 ≤ windowQueueLength s t d u := by
  rw [windowQueueLength_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Pointwise upper bound `windowQueueLength s t d u ≤ s.card`. -/
lemma windowQueueLength_le_card {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (u : ℝ) :
    windowQueueLength s t d u ≤ s.card := by
  rw [windowQueueLength_def]
  calc
    (∑ i ∈ s, if t i < u ∧ u < d i then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = s.card := by simp

/-- Additivity of `windowQueueLength` over disjoint finite customer sets. -/
lemma windowQueueLength_union {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂)
    (t d : ι → ℝ) (u : ℝ) :
    windowQueueLength (s₁ ∪ s₂) t d u =
      windowQueueLength s₁ t d u + windowQueueLength s₂ t d u := by
  simp only [windowQueueLength_def, Finset.sum_union h]

/-- Interval integrability of `windowQueueLength s t d` on any bounded interval `[a, b]`. -/
lemma intervalIntegrable_windowQueueLength {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    (a b : ℝ) :
    IntervalIntegrable (windowQueueLength s t d) volume a b := by
  classical
  have hfun : windowQueueLength s t d =
      ∑ i ∈ s, (Set.Ioo (t i) (d i)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    simp only [windowQueueLength_def, Finset.sum_apply, Set.indicator_apply, Set.mem_Ioo]
  rw [hfun]
  refine IntervalIntegrable.sum s fun i _ ↦ ?_
  exact ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
    measurableSet_Ioo,
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
    measurableSet_Ioo⟩

/-- Total customer-time integral on `[0, T]` (`0 ≤ T`) equals the sum of window sojourns. -/
theorem integral_windowQueueLength_eq_sum {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, windowQueueLength s t d u =
      ∑ i ∈ s, sojournInWindow (t i) (d i) T := by
  have hint : ∀ i ∈ s,
      IntegrableOn (fun u ↦ if t i < u ∧ u < d i then (1 : ℝ) else 0) (Set.Ioc 0 T) volume := by
    intro i _
    have hind : (fun u ↦ if t i < u ∧ u < d i then (1 : ℝ) else 0) =
        (Set.Ioo (t i) (d i)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      simp [Set.indicator_apply, Set.mem_Ioo]
    rw [hind]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Ioo
  simp_rw [windowQueueLength_def]
  rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hind : (fun u ↦ if t i < u ∧ u < d i then (1 : ℝ) else 0) =
      (Set.Ioo (t i) (d i)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    simp [Set.indicator_apply, Set.mem_Ioo]
  rw [hind, ← intervalIntegral.integral_of_le hT,
    integral_indicator_Ioo_eq_sojournInWindow (t i) (d i) hT]

/-- Finite-horizon time-average queue length over `[0, T]`. -/
def timeAvgQueueLength {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ u in (0 : ℝ)..T, windowQueueLength s t d u

/-- Definitional formula for `ProbabilityTheory.timeAvgQueueLength`. -/
lemma timeAvgQueueLength_def {ι : Type*} (s : Finset ι) (t d : ι → ℝ) (T : ℝ) :
    timeAvgQueueLength s t d T =
      (1 / T) * ∫ u in (0 : ℝ)..T, windowQueueLength s t d u := by rfl

/-- Time-average queue length over `[0, 0]` vanishes. -/
@[simp, grind =]
lemma timeAvgQueueLength_zero {ι : Type*} (s : Finset ι) (t d : ι → ℝ) :
    timeAvgQueueLength s t d 0 = 0 := by
  simp [timeAvgQueueLength_def]

/-- Time-average queue length of an empty customer set vanishes. -/
@[simp, grind =]
lemma timeAvgQueueLength_empty {ι : Type*} (t d : ι → ℝ) (T : ℝ) :
    timeAvgQueueLength (∅ : Finset ι) t d T = 0 := by
  simp [timeAvgQueueLength_def]

/-- Nonnegativity of `timeAvgQueueLength` for `0 ≤ T`. -/
lemma timeAvgQueueLength_nonneg {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ timeAvgQueueLength s t d T := by
  rw [timeAvgQueueLength_def, integral_windowQueueLength_eq_sum s t d hT]
  exact mul_nonneg (one_div_nonneg.mpr hT)
    (Finset.sum_nonneg fun i _ ↦ sojournInWindow_nonneg (t i) (d i) T)

/-- Sojourn-sum representation of `timeAvgQueueLength` for `0 ≤ T`. -/
lemma timeAvgQueueLength_eq_div_sum {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    timeAvgQueueLength s t d T = (1 / T) * ∑ i ∈ s, sojournInWindow (t i) (d i) T := by
  rw [timeAvgQueueLength_def, integral_windowQueueLength_eq_sum s t d hT]

/-- Empirical arrival rate `s.card / T` over horizon `T`. -/
def empiricalArrivalRate {ι : Type*} (s : Finset ι) (T : ℝ) : ℝ :=
  (s.card : ℝ) / T

/-- Definitional formula for `ProbabilityTheory.empiricalArrivalRate`. -/
lemma empiricalArrivalRate_def {ι : Type*} (s : Finset ι) (T : ℝ) :
    empiricalArrivalRate s T = (s.card : ℝ) / T := by rfl

/-- Empirical arrival rate of an empty customer set vanishes. -/
@[simp, grind =]
lemma empiricalArrivalRate_empty {ι : Type*} (T : ℝ) :
    empiricalArrivalRate (∅ : Finset ι) T = 0 := by
  simp [empiricalArrivalRate_def]

/-- Empirical arrival rate at horizon `0` vanishes by totalized division. -/
@[simp, grind =]
lemma empiricalArrivalRate_zero {ι : Type*} (s : Finset ι) :
    empiricalArrivalRate s 0 = 0 := by
  simp [empiricalArrivalRate_def]

/-- Empirical mean response (sojourn) time `(1 / s.card) * ∑ i ∈ s, (d i - t i)`. -/
def meanResponseTime {ι : Type*} (s : Finset ι) (t d : ι → ℝ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, (d i - t i)

/-- Definitional formula for `ProbabilityTheory.meanResponseTime`. -/
lemma meanResponseTime_def {ι : Type*} (s : Finset ι) (t d : ι → ℝ) :
    meanResponseTime s t d = (1 / (s.card : ℝ)) * ∑ i ∈ s, (d i - t i) := by rfl

/-- Mean response time of an empty customer set vanishes. -/
@[simp, grind =]
lemma meanResponseTime_empty {ι : Type*} (t d : ι → ℝ) :
    meanResponseTime (∅ : Finset ι) t d = 0 := by
  simp [meanResponseTime_def]

/-- Nonnegativity of `meanResponseTime` when `t i ≤ d i` for all `i ∈ s`. -/
lemma meanResponseTime_nonneg {ι : Type*} {s : Finset ι} {t d : ι → ℝ}
    (htd : ∀ i ∈ s, t i ≤ d i) :
    0 ≤ meanResponseTime s t d := by
  rw [meanResponseTime_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (htd i hi))

/-- **Empty-Boundary Finite-Horizon Little's Law ($L = \lambda W$)**: when every customer in a
nonempty finite set `s` arrives and departs within `[0, T]` (`0 < T`), the time-average queue
length equals the product of the empirical arrival rate and the mean response time. -/
theorem timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime {ι : Type*}
    (s : Finset ι) (t d : ι → ℝ) {T : ℝ} (hT : 0 < T) (hs : s.Nonempty)
    (hmem : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ d i ∧ d i ≤ T) :
    timeAvgQueueLength s t d T = empiricalArrivalRate s T * meanResponseTime s t d := by
  rw [timeAvgQueueLength_eq_div_sum s t d hT.le, empiricalArrivalRate_def, meanResponseTime_def]
  have hsum : ∑ i ∈ s, sojournInWindow (t i) (d i) T = ∑ i ∈ s, (d i - t i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hmem i hi
    exact sojournInWindow_eq_sub h1 h2 h3
  rw [hsum]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  field_simp [hT.ne', hcard]

/-- **General Finite-Horizon Boundary Decomposition**: for arbitrary customer intervals
`t i ≤ d i` and horizon `0 < T`, `timeAvgQueueLength s t d T` decomposes into `1 / T` times
(arrival-window sojourn + initial customer sojourn in `[0, T]` minus terminal remaining sojourn
past `T`). -/
theorem timeAvgQueueLength_general_boundary {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    (htd : ∀ i ∈ s, t i ≤ d i) {T : ℝ} (hT : 0 < T) :
    timeAvgQueueLength s t d T =
      (1 / T) *
        ((∑ i ∈ s.filter (fun i ↦ 0 ≤ t i ∧ t i ≤ T), (d i - t i)) +
          (∑ i ∈ s.filter (fun i ↦ t i < 0), max 0 (min (d i) T)) -
          (∑ i ∈ s.filter (fun i ↦ 0 ≤ t i ∧ t i ≤ T), max 0 (d i - T))) := by
  rw [timeAvgQueueLength_eq_div_sum s t d hT.le]
  congr 1
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : t i ≤ d i := htd i hi
  rcases lt_trichotomy (t i) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 ≤ t i ∧ t i ≤ T) := fun h ↦ not_le_of_gt hneg h.1
    rw [sojournInWindow_of_nonpos_left hneg.le, ite_eq_right hnot, ite_eq_left hneg,
      ite_eq_right hnot, zero_add, sub_zero]
  · have hin : 0 ≤ t i ∧ t i ≤ T := ⟨hzero.ge, hzero.le.trans hT.le⟩
    have hnot : ¬ (t i < 0) := not_lt_of_ge hzero.ge
    rw [sojournInWindow_eq_sub_of_le_left hin.1 hin.2 hle, ite_eq_left hin, ite_eq_right hnot,
      ite_eq_left hin, add_zero]
  · rcases le_or_gt (t i) T with hiT | hTi
    · have hin : 0 ≤ t i ∧ t i ≤ T := ⟨hpos.le, hiT⟩
      have hnot : ¬ (t i < 0) := not_lt_of_ge hpos.le
      rw [sojournInWindow_eq_sub_of_le_left hin.1 hin.2 hle, ite_eq_left hin, ite_eq_right hnot,
        ite_eq_left hin, add_zero]
    · have hnot1 : ¬ (0 ≤ t i ∧ t i ≤ T) := fun h ↦ not_le_of_gt hTi h.2
      have hnot2 : ¬ (t i < 0) := not_lt_of_ge (hT.trans hTi).le
      rw [sojournInWindow_of_le_left hTi.le, ite_eq_right hnot1, ite_eq_right hnot2,
        ite_eq_right hnot1, add_zero, sub_zero]

/-- Strict-arrival-window variant of `timeAvgQueueLength_general_boundary` splitting arrivals at
`0 ≤ t i < T` rather than `0 ≤ t i ≤ T`. -/
theorem timeAvgQueueLength_general_boundary_lt {ι : Type*} (s : Finset ι) (t d : ι → ℝ)
    (htd : ∀ i ∈ s, t i ≤ d i) {T : ℝ} (hT : 0 < T) :
    timeAvgQueueLength s t d T =
      (1 / T) *
        ((∑ i ∈ s.filter (fun i ↦ 0 ≤ t i ∧ t i < T), (d i - t i)) +
          (∑ i ∈ s.filter (fun i ↦ t i < 0), max 0 (min (d i) T)) -
          (∑ i ∈ s.filter (fun i ↦ 0 ≤ t i ∧ t i < T), max 0 (d i - T))) := by
  rw [timeAvgQueueLength_eq_div_sum s t d hT.le]
  congr 1
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : t i ≤ d i := htd i hi
  rcases lt_trichotomy (t i) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 ≤ t i ∧ t i < T) := fun h ↦ not_le_of_gt hneg h.1
    rw [sojournInWindow_of_nonpos_left hneg.le, ite_eq_right hnot, ite_eq_left hneg,
      ite_eq_right hnot, zero_add, sub_zero]
  · have hin : 0 ≤ t i ∧ t i < T := ⟨hzero.ge, hzero.symm ▸ hT⟩
    have hnot : ¬ (t i < 0) := not_lt_of_ge hzero.ge
    rw [sojournInWindow_eq_sub_of_le_left hin.1 hin.2.le hle, ite_eq_left hin, ite_eq_right hnot,
      ite_eq_left hin, add_zero]
  · rcases lt_or_ge (t i) T with hiT | hTi
    · have hin : 0 ≤ t i ∧ t i < T := ⟨hpos.le, hiT⟩
      have hnot : ¬ (t i < 0) := not_lt_of_ge hpos.le
      rw [sojournInWindow_eq_sub_of_le_left hin.1 hin.2.le hle, ite_eq_left hin, ite_eq_right hnot,
        ite_eq_left hin, add_zero]
    · have hnot1 : ¬ (0 ≤ t i ∧ t i < T) := fun h ↦ not_lt_of_ge hTi h.2
      have hnot2 : ¬ (t i < 0) := not_lt_of_ge (hT.le.trans hTi)
      rw [sojournInWindow_of_le_left hTi, ite_eq_right hnot1, ite_eq_right hnot2,
        ite_eq_right hnot1, add_zero, sub_zero]

end FiniteHorizon

/-! ### 3. Infinite-Horizon Sample-Path Little's Law and PASTA -/

section InfiniteHorizon

/-- Number of arriving customers with arrival time strictly less than `T`. -/
def arrivalCount (t : ℕ → ℝ) (T : ℝ) : ℕ :=
  Set.ncard {n : ℕ | t n < T}

/-- Definitional formula for `ProbabilityTheory.arrivalCount`. -/
lemma arrivalCount_def (t : ℕ → ℝ) (T : ℝ) :
    arrivalCount t T = Set.ncard {n : ℕ | t n < T} := by rfl

/-- When all arrival times are nonnegative, `arrivalCount t T = 0` for `T ≤ 0`. -/
lemma arrivalCount_zero_of_nonneg {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) {T : ℝ} (hT : T ≤ 0) :
    arrivalCount t T = 0 := by
  have hempty : {n : ℕ | t n < T} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hT.trans (ht n)
  rw [arrivalCount_def, hempty, Set.ncard_empty]

/-- For a monotone sequence tending to infinity, `{n : ℕ | t n < T}` is the initial segment
`Finset.range (arrivalCount t T)`. -/
lemma setOf_lt_eq_range_arrivalCount {t : ℕ → ℝ} (ht_mono : Monotone t)
    (ht_top : Tendsto t atTop atTop) (T : ℝ) :
    {n : ℕ | t n < T} = ↑(Finset.range (arrivalCount t T)) := by
  have hne : {n : ℕ | T ≤ t n}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht_top.eventually_ge_atTop T)
    exact ⟨M, hM M le_rfl⟩
  set N : ℕ := sInf {n : ℕ | T ≤ t n}
  have hTN : T ≤ t N := Nat.sInf_mem hne
  have hset : {n : ℕ | t n < T} = ↑(Finset.range N) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hk
      by_contra hNk
      exact not_le_of_gt hk (hTN.trans (ht_mono (not_lt.mp hNk)))
    · intro hk
      by_contra hTk
      exact Nat.notMem_of_lt_sInf hk (not_lt.mp hTk)
  have hcard : arrivalCount t T = N := by
    rw [arrivalCount_def, hset, Set.ncard_coe_finset, Finset.card_range]
  rw [hcard, hset]

/-- Equivalence `n < arrivalCount t T ↔ t n < T` for monotone divergent arrivals. -/
lemma lt_arrivalCount_iff {t : ℕ → ℝ} (ht_mono : Monotone t)
    (ht_top : Tendsto t atTop atTop) {T : ℝ} {n : ℕ} :
    n < arrivalCount t T ↔ t n < T := by
  have hmem : n ∈ ({k : ℕ | t k < T} : Set ℕ) ↔
      n ∈ (↑(Finset.range (arrivalCount t T)) : Set ℕ) := by
    rw [setOf_lt_eq_range_arrivalCount ht_mono ht_top T]
  simpa only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] using hmem.symm

/-- Equivalence `arrivalCount t T ≤ n ↔ T ≤ t n` for monotone divergent arrivals. -/
lemma arrivalCount_le_iff {t : ℕ → ℝ} (ht_mono : Monotone t)
    (ht_top : Tendsto t atTop atTop) {T : ℝ} {n : ℕ} :
    arrivalCount t T ≤ n ↔ T ≤ t n := by
  rw [← not_lt, lt_arrivalCount_iff ht_mono ht_top, not_lt]

/-- Monotonicity of `arrivalCount t` in the horizon `T`. -/
lemma arrivalCount_mono {t : ℕ → ℝ} (ht_mono : Monotone t)
    (ht_top : Tendsto t atTop atTop) :
    Monotone (arrivalCount t) := by
  intro T₁ T₂ hT
  by_contra hlt
  rw [not_le] at hlt
  have h1 : t (arrivalCount t T₂) < T₁ := (lt_arrivalCount_iff ht_mono ht_top).mp hlt
  have h2 : T₂ ≤ t (arrivalCount t T₂) := (arrivalCount_le_iff ht_mono ht_top).mp le_rfl
  exact not_le_of_gt (h2.trans_lt h1) hT

/-- Divergence of `arrivalCount t T` to `+∞` as `T → +∞`. -/
lemma tendsto_arrivalCount_atTop {t : ℕ → ℝ} (ht_mono : Monotone t)
    (ht_top : Tendsto t atTop atTop) :
    Tendsto (arrivalCount t) atTop atTop := by
  refine tendsto_atTop.mpr fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (t n + 1)] with T hT
  have hlt : t n < T := by linarith
  exact ((lt_arrivalCount_iff ht_mono ht_top).mpr hlt).le

/-- Instantaneous queue length at time `u` along a sample path with finite initial customer set
`s₀` (arrival/departure times `t₀, d₀`) and infinite arriving customer sequence `ℕ`
(arrival/departure times `t, d`). -/
def pathQueueLength {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (u : ℝ) : ℝ :=
  windowQueueLength s₀ t₀ d₀ u + ∑' n : ℕ, if t n < u ∧ u < d n then 1 else 0

/-- Definitional formula for `ProbabilityTheory.pathQueueLength`. -/
lemma pathQueueLength_def {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (u : ℝ) :
    pathQueueLength s₀ t₀ d₀ t d u =
      windowQueueLength s₀ t₀ d₀ u + ∑' n : ℕ, if t n < u ∧ u < d n then 1 else 0 := by rfl

/-- On `u ≤ T`, `pathQueueLength` reduces to the finite sum over `s₀` and
`Finset.range (arrivalCount t T)`. -/
lemma pathQueueLength_eq_windowQueueLength_add {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    {t d : ℕ → ℝ} (ht_mono : Monotone t) (ht_top : Tendsto t atTop atTop)
    {u T : ℝ} (huT : u ≤ T) :
    pathQueueLength s₀ t₀ d₀ t d u =
      windowQueueLength s₀ t₀ d₀ u +
        windowQueueLength (Finset.range (arrivalCount t T)) t d u := by
  rw [pathQueueLength_def, windowQueueLength_def]
  congr 1
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt, arrivalCount_le_iff ht_mono ht_top] at hn
  rw [ite_eq_right (not_and.mpr fun htu _ ↦ not_lt_of_ge (huT.trans hn) htu)]

/-- Exact finite-horizon integral of `pathQueueLength` on `[0, T]` (`0 ≤ T`). -/
theorem integral_pathQueueLength_eq_sum {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    {t d : ℕ → ℝ} (ht_mono : Monotone t) (ht_top : Tendsto t atTop atTop)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, pathQueueLength s₀ t₀ d₀ t d u =
      (∑ j ∈ s₀, sojournInWindow (t₀ j) (d₀ j) T) +
        ∑ k ∈ Finset.range (arrivalCount t T), sojournInWindow (t k) (d k) T := by
  have hcongr : Set.EqOn (pathQueueLength s₀ t₀ d₀ t d)
      (fun u ↦ windowQueueLength s₀ t₀ d₀ u +
        windowQueueLength (Finset.range (arrivalCount t T)) t d u)
      (Set.uIcc 0 T) := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    exact pathQueueLength_eq_windowQueueLength_add s₀ t₀ d₀ ht_mono ht_top hu.2
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add
      (intervalIntegrable_windowQueueLength s₀ t₀ d₀ 0 T)
      (intervalIntegrable_windowQueueLength (Finset.range (arrivalCount t T)) t d 0 T),
    integral_windowQueueLength_eq_sum s₀ t₀ d₀ hT,
    integral_windowQueueLength_eq_sum (Finset.range (arrivalCount t T)) t d hT]

/-- Finite-horizon time-average queue length `(1 / T) * ∫ u in 0..T, pathQueueLength ... u`. -/
def timeAvgPathQueueLength {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ u in (0 : ℝ)..T, pathQueueLength s₀ t₀ d₀ t d u

/-- Definitional formula for `ProbabilityTheory.timeAvgPathQueueLength`. -/
lemma timeAvgPathQueueLength_def {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (T : ℝ) :
    timeAvgPathQueueLength s₀ t₀ d₀ t d T =
      (1 / T) * ∫ u in (0 : ℝ)..T, pathQueueLength s₀ t₀ d₀ t d u := by rfl

private lemma tendsto_terminal_sojourn_div_atTop {t d : ℕ → ℝ}
    (ht_mono : Monotone t) (ht_top : Tendsto t atTop atTop) (htd : ∀ n, t n ≤ d n)
    {Λ W : ℝ} (hΛ0 : 0 ≤ Λ) (hW0 : 0 ≤ W)
    (hΛ : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds Λ))
    (hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
      atTop (nhds W)) :
    Tendsto (fun T ↦ (1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), max 0 (d k - T))
      atTop (nhds 0) := by
  let Wseq : ℕ → ℝ := fun k ↦ d k - t k
  let Wbar : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Wseq k
  let F : ℝ → ℝ := fun T ↦ (1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), Wseq k
  let R : ℝ → ℝ := fun T ↦ (1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), max 0 (d k - T)
  have hWseq_nonneg : ∀ k, 0 ≤ Wseq k := fun k ↦ sub_nonneg.mpr (htd k)
  have hW_succ : Tendsto (fun k : ℕ ↦ Wbar (k + 1)) atTop (nhds W) :=
    hW.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 1) := by
    have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk0]
  have hWseq_div : Tendsto (fun k : ℕ ↦ Wseq k / (k : ℝ)) atTop (nhds 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * Wbar (k + 1) - Wbar k)
        atTop (nhds (1 * W - W)) := (hratio.mul hW_succ).sub hW
    rw [one_mul, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Wbar, Wseq, Finset.sum_range_succ]
    field_simp [hk0, hk1]
    ring
  have hN : Tendsto (arrivalCount t) atTop atTop := tendsto_arrivalCount_atTop ht_mono ht_top
  have hF : Tendsto F atTop (nhds (Λ * W)) := by
    have hprod : Tendsto (fun T ↦ ((arrivalCount t T : ℝ) / T) * Wbar (arrivalCount t T))
        atTop (nhds (Λ * W)) := hΛ.mul (hW.comp hN)
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN.eventually_ge_atTop 1] with T hT hNT
    have hNT0 : (arrivalCount t T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [F, Wbar, Wseq]
    field_simp [hT.ne', hNT0]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hR0 : 0 ≤ R T := mul_nonneg (one_div_nonneg.mpr hT.le)
      (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
    exact ha.trans_le hR0
  · set B : ℝ := (Λ + 1) * (W + 1)
    have hB_pos : 0 < B := by positivity
    set δ : ℝ := min (1 / 2) (ε / (2 * B))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε / (2 * B) := min_le_right _ _
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δ_le : 1 - δ ≤ 1 := by linarith
    set η : ℝ := δ / (Λ + 1)
    have hη_pos : 0 < η := div_pos hδ_pos (by positivity)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.1 hWseq_div).2 η hη_pos)
    obtain ⟨Ta, hTa⟩ := eventually_atTop.mp ((tendsto_order.1 hΛ).2 (Λ + 1) (by linarith))
    set M₀ : ℝ := ∑ k ∈ Finset.range (K₀ + 1), Wseq k
    have hScale : Tendsto (fun T : ℝ ↦ (1 - δ) * T) atTop atTop :=
      tendsto_id.const_mul_atTop h1δ_pos
    have hDiff : Tendsto (fun T ↦ F T - (1 - δ) * F ((1 - δ) * T))
        atTop (nhds (Λ * W - (1 - δ) * (Λ * W))) :=
      hF.sub (tendsto_const_nhds.mul (hF.comp hScale))
    have hDiff_lt : Λ * W - (1 - δ) * (Λ * W) < ε := by
      have hLW_le : Λ * W ≤ B :=
        mul_le_mul (by linarith) (by linarith) hW0 (by positivity)
      calc
        Λ * W - (1 - δ) * (Λ * W) = δ * (Λ * W) := by ring
        _ ≤ δ * B := mul_le_mul_of_nonneg_left hLW_le hδ_pos.le
        _ ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right hδ_eps hB_pos.le
        _ = ε / 2 := by field_simp [hB_pos.ne']
        _ < ε := half_lt_self hε
    obtain ⟨Td, hTd⟩ := eventually_atTop.mp ((tendsto_order.1 hDiff).2 ε hDiff_lt)
    refine eventually_atTop.mpr ⟨max (max Ta 1) (max (M₀ / δ) Td), fun T hT ↦ ?_⟩
    have hTaT : Ta ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
    have h1T : 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    have hMT : M₀ / δ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have hTdT : Td ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one h1T
    have hWbound : ∀ k < arrivalCount t T, Wseq k ≤ δ * T := by
      intro k hk
      rcases lt_or_ge k (K₀ + 1) with hkK | hKk
      · have hleM : Wseq k ≤ M₀ :=
          Finset.single_le_sum (fun j _ ↦ hWseq_nonneg j) (Finset.mem_range.mpr hkK)
        have hMδ : M₀ ≤ T * δ := (div_le_iff₀ hδ_pos).mp hMT
        linarith
      · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Wseq k ≤ η * (k : ℝ) :=
          ((div_lt_iff₀ hkR).mp (hK₀ k (by omega))).le
        have h2 : (k : ℝ) ≤ (arrivalCount t T : ℝ) := Nat.cast_le.mpr hk.le
        have h3 : (arrivalCount t T : ℝ) ≤ (Λ + 1) * T :=
          ((div_lt_iff₀ hTpos).mp (hTa T hTaT)).le
        calc
          Wseq k ≤ η * (k : ℝ) := h1
          _ ≤ η * (arrivalCount t T : ℝ) := mul_le_mul_of_nonneg_left h2 hη_pos.le
          _ ≤ η * ((Λ + 1) * T) := mul_le_mul_of_nonneg_left h3 hη_pos.le
          _ = δ * T := by
            have hΛ1 : Λ + 1 ≠ 0 := by positivity
            simp only [η]
            field_simp [hΛ1]
    set N₁ : ℕ := arrivalCount t ((1 - δ) * T)
    set N₂ : ℕ := arrivalCount t T
    have hN₁₂ : N₁ ≤ N₂ :=
      arrivalCount_mono ht_mono ht_top (mul_le_of_le_one_left hTpos.le h1δ_le)
    have hsum_eq : ∑ k ∈ Finset.range N₂, max 0 (d k - T) =
        ∑ k ∈ Finset.Ico N₁ N₂, max 0 (d k - T) := by
      rw [← Finset.sum_range_add_sum_Ico _ hN₁₂]
      have hzero : ∑ k ∈ Finset.range N₁, max 0 (d k - T) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkN₁ : k < N₁ := Finset.mem_range.mp hk
        have htk : t k < (1 - δ) * T := (lt_arrivalCount_iff ht_mono ht_top).mp hkN₁
        have hdk : d k - t k ≤ δ * T := hWbound k (hkN₁.trans_le hN₁₂)
        exact max_eq_left (by linarith)
      rw [hzero, zero_add]
    have hsum_le : ∑ k ∈ Finset.Ico N₁ N₂, max 0 (d k - T) ≤
        ∑ k ∈ Finset.Ico N₁ N₂, Wseq k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN₂ : k < N₂ := (Finset.mem_Ico.mp hk).2
      have htkT : t k < T := (lt_arrivalCount_iff ht_mono ht_top).mp hkN₂
      exact max_le (hWseq_nonneg k) (by dsimp only [Wseq]; linarith)
    have hR_le : R T ≤ F T - (1 - δ) * F ((1 - δ) * T) := by
      have hsub_sum : ∑ k ∈ Finset.Ico N₁ N₂, Wseq k =
          (∑ k ∈ Finset.range N₂, Wseq k) - (∑ k ∈ Finset.range N₁, Wseq k) :=
        Finset.sum_Ico_eq_sub Wseq hN₁₂
      have hR_num : ∑ k ∈ Finset.range N₂, max 0 (d k - T) ≤
          (∑ k ∈ Finset.range N₂, Wseq k) - (∑ k ∈ Finset.range N₁, Wseq k) :=
        hsum_eq ▸ hsum_le.trans_eq hsub_sum
      calc
        R T = (1 / T) * ∑ k ∈ Finset.range N₂, max 0 (d k - T) := rfl
        _ ≤ (1 / T) * ((∑ k ∈ Finset.range N₂, Wseq k) -
              (∑ k ∈ Finset.range N₁, Wseq k)) :=
          mul_le_mul_of_nonneg_left hR_num (one_div_nonneg.mpr hTpos.le)
        _ = F T - (1 - δ) * F ((1 - δ) * T) := by
          simp only [F, N₁, N₂]
          field_simp [hTpos.ne', h1δ_pos.ne']
    exact hR_le.trans_lt (hTd T hTdT)

/-- **Infinite-Horizon Sample-Path Little's Law (Stidham's Theorem)**: given a monotone
divergent sequence of nonnegative arrival times `t`, departure times `d` with `t n ≤ d n`, and
arbitrary finite initial customers `(s₀, t₀, d₀)` (`t₀ j ≤ d₀ j`), if the empirical arrival rate
`(arrivalCount t T : ℝ) / T` converges to `Λ` and the empirical mean response time
`(1 / n) * ∑ k < n, (d k - t k)` converges to `W`, then the time-average queue length
`(1 / T) * ∫ u in 0..T, pathQueueLength s₀ t₀ d₀ t d u` converges to `Λ * W`. -/
theorem tendsto_timeAvgPathQueueLength_eq_mul {ι₀ : Type*}
    (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ) (t d : ℕ → ℝ)
    (htd₀ : ∀ j ∈ s₀, t₀ j ≤ d₀ j) (ht_mono : Monotone t)
    (ht_nonneg : ∀ n, 0 ≤ t n) (ht_top : Tendsto t atTop atTop)
    (htd : ∀ n, t n ≤ d n) {Λ W : ℝ}
    (hΛ : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds Λ))
    (hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
      atTop (nhds W)) :
    Tendsto (fun T ↦ (1 / T) * ∫ u in (0 : ℝ)..T, pathQueueLength s₀ t₀ d₀ t d u)
      atTop (nhds (Λ * W)) := by
  have hΛ0 : 0 ≤ Λ := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hΛ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (Nat.cast_nonneg _) hT.le
  have hW0 : 0 ≤ W :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hW fun n ↦
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (htd k))
  have hN : Tendsto (arrivalCount t) atTop atTop := tendsto_arrivalCount_atTop ht_mono ht_top
  have hMain : Tendsto (fun T ↦ (1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), (d k - t k))
      atTop (nhds (Λ * W)) := by
    have hprod := hΛ.mul (hW.comp hN)
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN.eventually_ge_atTop 1] with T hT hNT
    have hNT0 : (arrivalCount t T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply]
    field_simp [hT.ne', hNT0]
  have hInit : Tendsto (fun T ↦ (1 / T) * ∑ j ∈ s₀, sojournInWindow (t₀ j) (d₀ j) T)
      atTop (nhds 0) := by
    set C₀ : ℝ := ∑ j ∈ s₀, (d₀ j - t₀ j)
    have hC₀ : Tendsto (fun T : ℝ ↦ C₀ / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC₀ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (one_div_nonneg.mpr hT.le)
        (Finset.sum_nonneg fun j _ ↦ sojournInWindow_nonneg (t₀ j) (d₀ j) T)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hsum : ∑ j ∈ s₀, sojournInWindow (t₀ j) (d₀ j) T ≤ C₀ :=
        Finset.sum_le_sum fun j hj ↦ sojournInWindow_le_sub (htd₀ j hj) T
      calc
        (1 / T) * ∑ j ∈ s₀, sojournInWindow (t₀ j) (d₀ j) T
            ≤ (1 / T) * C₀ := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hT.le)
        _ = C₀ / T := one_div_mul_eq_div T C₀
  have hTerm := tendsto_terminal_sojourn_div_atTop ht_mono ht_top htd hΛ0 hW0 hΛ hW
  have hComb : Tendsto (fun T ↦
      ((1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), (d k - t k)) +
      ((1 / T) * ∑ j ∈ s₀, sojournInWindow (t₀ j) (d₀ j) T) -
      ((1 / T) * ∑ k ∈ Finset.range (arrivalCount t T), max 0 (d k - T)))
      atTop (nhds (Λ * W + 0 - 0)) := (hMain.add hInit).sub hTerm
  rw [add_zero, sub_zero] at hComb
  refine hComb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [integral_pathQueueLength_eq_sum s₀ t₀ d₀ ht_mono ht_top hT.le]
  have hsplit : ∑ k ∈ Finset.range (arrivalCount t T), sojournInWindow (t k) (d k) T =
      (∑ k ∈ Finset.range (arrivalCount t T), (d k - t k)) -
        (∑ k ∈ Finset.range (arrivalCount t T), max 0 (d k - T)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have htkT : t k < T := (lt_arrivalCount_iff ht_mono ht_top).mp (Finset.mem_range.mp hk)
    exact sojournInWindow_eq_sub_of_le_left (ht_nonneg k) htkT.le (htd k)
  rw [hsplit]
  ring

/-- Empirical arrival-average queue length seen by the first `n` arrivals at times
`t 0, ..., t (n - 1)`. -/
def arrivalAvgQueueLength {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, pathQueueLength s₀ t₀ d₀ t d (t k)

/-- Definitional formula for `ProbabilityTheory.arrivalAvgQueueLength`. -/
lemma arrivalAvgQueueLength_def {ι₀ : Type*} (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ)
    (t d : ℕ → ℝ) (n : ℕ) :
    arrivalAvgQueueLength s₀ t₀ d₀ t d n =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, pathQueueLength s₀ t₀ d₀ t d (t k) := by rfl

/-- **PASTA Arrival-Average Little's Law**: under the sample-path PASTA asymptotic equivalence
between arrival-average queue length and time-average queue length at arrival instants,
`arrivalAvgQueueLength s₀ t₀ d₀ t d n` converges to `Λ * W` as `n → ∞`. -/
theorem tendsto_arrivalAvg_eq_mul_of_pasta {ι₀ : Type*}
    (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ) (t d : ℕ → ℝ)
    (htd₀ : ∀ j ∈ s₀, t₀ j ≤ d₀ j) (ht_mono : Monotone t)
    (ht_nonneg : ∀ n, 0 ≤ t n) (ht_top : Tendsto t atTop atTop)
    (htd : ∀ n, t n ≤ d n) {Λ W : ℝ}
    (hΛ : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds Λ))
    (hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
      atTop (nhds W))
    (hpasta : Tendsto (fun n ↦
      arrivalAvgQueueLength s₀ t₀ d₀ t d n - timeAvgPathQueueLength s₀ t₀ d₀ t d (t n))
      atTop (nhds 0)) :
    Tendsto (arrivalAvgQueueLength s₀ t₀ d₀ t d) atTop (nhds (Λ * W)) := by
  have hTime : Tendsto (timeAvgPathQueueLength s₀ t₀ d₀ t d) atTop (nhds (Λ * W)) :=
    tendsto_timeAvgPathQueueLength_eq_mul s₀ t₀ d₀ t d htd₀ ht_mono ht_nonneg ht_top htd hΛ hW
  have hTimeArr : Tendsto (fun n ↦ timeAvgPathQueueLength s₀ t₀ d₀ t d (t n))
      atTop (nhds (Λ * W)) := hTime.comp ht_top
  have hSum := hpasta.add hTimeArr
  rw [zero_add] at hSum
  refine hSum.congr fun n ↦ ?_
  ring

/-- Continuous-horizon PASTA variant: when arrivals are strictly increasing (`StrictMono t`) and
the continuous-horizon difference between `arrivalAvgQueueLength` at `arrivalCount t T` and
`timeAvgPathQueueLength` at `T` vanishes as `T → ∞`, `arrivalAvgQueueLength` converges to
`Λ * W`. -/
theorem tendsto_arrivalAvg_eq_mul_of_pasta_atTop {ι₀ : Type*}
    (s₀ : Finset ι₀) (t₀ d₀ : ι₀ → ℝ) (t d : ℕ → ℝ)
    (htd₀ : ∀ j ∈ s₀, t₀ j ≤ d₀ j) (ht_strict : StrictMono t)
    (ht_nonneg : ∀ n, 0 ≤ t n) (ht_top : Tendsto t atTop atTop)
    (htd : ∀ n, t n ≤ d n) {Λ W : ℝ}
    (hΛ : Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds Λ))
    (hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
      atTop (nhds W))
    (hpasta : Tendsto (fun T ↦
      arrivalAvgQueueLength s₀ t₀ d₀ t d (arrivalCount t T) -
        timeAvgPathQueueLength s₀ t₀ d₀ t d T) atTop (nhds 0)) :
    Tendsto (arrivalAvgQueueLength s₀ t₀ d₀ t d) atTop (nhds (Λ * W)) := by
  have hTime : Tendsto (timeAvgPathQueueLength s₀ t₀ d₀ t d) atTop (nhds (Λ * W)) :=
    tendsto_timeAvgPathQueueLength_eq_mul s₀ t₀ d₀ t d htd₀ ht_strict.monotone
      ht_nonneg ht_top htd hΛ hW
  have hArrCount : Tendsto (fun T ↦ arrivalAvgQueueLength s₀ t₀ d₀ t d (arrivalCount t T))
      atTop (nhds (Λ * W)) := by
    have hsum := hpasta.add hTime
    rw [zero_add] at hsum
    exact hsum.congr fun T ↦ sub_add_cancel _ _
  let mid : ℕ → ℝ := fun n ↦ (t n + t (n + 1)) / 2
  have hmid_top : Tendsto mid atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) ht_top
    have hlt : t n < t (n + 1) := ht_strict (Nat.lt_succ_self n)
    dsimp only [mid]
    linarith
  have hcount_mid : ∀ n : ℕ, arrivalCount t (mid n) = n + 1 := by
    intro n
    have hlt : t n < t (n + 1) := ht_strict (Nat.lt_succ_self n)
    have h1 : n < arrivalCount t (mid n) :=
      (lt_arrivalCount_iff ht_strict.monotone ht_top).mpr (by dsimp only [mid]; linarith)
    have h2 : arrivalCount t (mid n) ≤ n + 1 :=
      (arrivalCount_le_iff ht_strict.monotone ht_top).mpr (by dsimp only [mid]; linarith)
    omega
  have hSucc : Tendsto (fun n ↦ arrivalAvgQueueLength s₀ t₀ d₀ t d (n + 1))
      atTop (nhds (Λ * W)) := by
    refine (hArrCount.comp hmid_top).congr fun n ↦ ?_
    simp only [Function.comp_apply, hcount_mid n]
  exact (tendsto_add_atTop_iff_nat 1).mp hSucc

end InfiniteHorizon

/-! ### 4. Concrete Non-Degenerate N ≥ 2 Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Concrete finite-horizon $N = 3 \ge 2$ benchmark witness on `[0, 10]` with overlapping
intervals `[1, 4]`, `[2, 6]`, `[5, 8]`, verifying `empiricalArrivalRate = 3 / 10`,
`meanResponseTime = 10 / 3`, and `timeAvgQueueLength = 1`, alongside a non-zero boundary witness
on `[0, 5]` with initial customer `[-1, 2]` and straddling terminal customer `[3, 7]`. -/
theorem finiteHorizon_threeCustomer_benchmark :
    let s : Finset (Fin 3) := Finset.univ
    let t : Fin 3 → ℝ := ![1, 2, 5]
    let d : Fin 3 → ℝ := ![4, 6, 8]
    let tb : Fin 3 → ℝ := ![-1, 1, 3]
    let db : Fin 3 → ℝ := ![2, 3, 7]
    (empiricalArrivalRate s 10 = 3 / 10 ∧ meanResponseTime s t d = 10 / 3 ∧
      timeAvgQueueLength s t d 10 = 1) ∧
    timeAvgQueueLength s tb db 5 = 6 / 5 := by
  intro s t d tb db
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [s, empiricalArrivalRate_def]
  · simp [s, t, d, meanResponseTime_def, Fin.sum_univ_three]
    norm_num
  · have hmem : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ d i ∧ d i ≤ (10 : ℝ) := by
      intro i hi
      fin_cases hi <;> simp [t, d] <;> norm_num
    rw [timeAvgQueueLength_eq_empiricalArrivalRate_mul_meanResponseTime s t d
      (by norm_num) ⟨0, by simp [s]⟩ hmem]
    simp [s, t, d, empiricalArrivalRate_def, meanResponseTime_def, Fin.sum_univ_three]
    norm_num
  · have htd : ∀ i ∈ s, tb i ≤ db i := by
      intro i hi
      fin_cases hi <;> simp [tb, db] <;> norm_num
    rw [timeAvgQueueLength_general_boundary s tb db htd (by norm_num : (0 : ℝ) < 5)]
    simp [s, tb, db, Finset.sum_filter, Fin.sum_univ_three]
    norm_num

private def twoPhaseArrival (n : ℕ) : ℝ :=
  if n % 2 = 0 then 2 * (n : ℝ) else 2 * ((n - 1 : ℕ) : ℝ) + 1

private def twoPhaseDeparture (n : ℕ) : ℝ :=
  2 * (((n - n % 2 : ℕ) : ℝ)) + 3 / 2

private lemma twoPhaseArrival_even (m : ℕ) : twoPhaseArrival (2 * m) = 4 * (m : ℝ) := by
  simp only [twoPhaseArrival, Nat.mul_mod_right, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma twoPhaseArrival_odd (m : ℕ) : twoPhaseArrival (2 * m + 1) = 4 * (m : ℝ) + 1 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp only [twoPhaseArrival, hmod, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma twoPhaseDeparture_even (m : ℕ) :
    twoPhaseDeparture (2 * m) = 4 * (m : ℝ) + 3 / 2 := by
  simp only [twoPhaseDeparture, Nat.mul_mod_right, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma twoPhaseDeparture_odd (m : ℕ) :
    twoPhaseDeparture (2 * m + 1) = 4 * (m : ℝ) + 3 / 2 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp only [twoPhaseDeparture, hmod, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma strictMono_twoPhaseArrival : StrictMono twoPhaseArrival := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [twoPhaseArrival_even, twoPhaseArrival_odd]
    linarith
  · rw [twoPhaseArrival_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      twoPhaseArrival_even, Nat.cast_add, Nat.cast_one]
    linarith

private lemma natCast_le_twoPhaseArrival (n : ℕ) : (n : ℝ) ≤ twoPhaseArrival n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [twoPhaseArrival_even, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · rw [twoPhaseArrival_odd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith

private lemma twoPhaseArrival_bounds (n : ℕ) :
    2 * (n : ℝ) - 1 ≤ twoPhaseArrival n ∧ twoPhaseArrival n ≤ 2 * (n : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [twoPhaseArrival_even]
    push_cast
    constructor <;> linarith
  · rw [twoPhaseArrival_odd]
    push_cast
    constructor <;> linarith

private lemma twoPhaseArrival_le_departure (n : ℕ) :
    twoPhaseArrival n ≤ twoPhaseDeparture n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [twoPhaseArrival_even, twoPhaseDeparture_even]; linarith
  · rw [twoPhaseArrival_odd, twoPhaseDeparture_odd]; linarith

private lemma twoPhaseDeparture_sub_arrival_pair (m : ℕ) :
    (twoPhaseDeparture (2 * m) - twoPhaseArrival (2 * m)) +
      (twoPhaseDeparture (2 * m + 1) - twoPhaseArrival (2 * m + 1)) = 2 := by
  rw [twoPhaseArrival_even, twoPhaseDeparture_even,
    twoPhaseArrival_odd, twoPhaseDeparture_odd]
  ring

private lemma sum_twoPhase_sojourn (n : ℕ) :
    ∑ k ∈ Finset.range n, (twoPhaseDeparture k - twoPhaseArrival k) =
      (n : ℝ) + if n % 2 = 0 then 0 else 1 / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [twoPhaseArrival_even 0, twoPhaseDeparture_even 0]
      norm_num
    · have hk : k < k + 2 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih k hk]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hmod0 : (2 * m) % 2 = 0 := by omega
        have hmod2 : (2 * m + 2) % 2 = 0 := by omega
        rw [ite_eq_left hmod0, ite_eq_left hmod2, add_zero, add_zero]
        have hpair := twoPhaseDeparture_sub_arrival_pair m
        push_cast
        linarith
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          twoPhaseArrival_odd, twoPhaseDeparture_odd,
          twoPhaseArrival_even, twoPhaseDeparture_even]
        push_cast
        ring

private lemma twoPhase_pathQueueLength_even (m : ℕ) (hm : 1 ≤ m) :
    pathQueueLength ({0} : Finset ℕ) (fun _ ↦ -1) (fun _ ↦ 2)
      twoPhaseArrival twoPhaseDeparture (twoPhaseArrival (2 * m)) = 0 := by
  have ht_top : Tendsto twoPhaseArrival atTop atTop :=
    tendsto_atTop_mono natCast_le_twoPhaseArrival tendsto_natCast_atTop_atTop
  have hle : twoPhaseArrival (2 * m) ≤ twoPhaseArrival (2 * m) := le_rfl
  rw [pathQueueLength_eq_windowQueueLength_add ({0} : Finset ℕ) _ _
    strictMono_twoPhaseArrival.monotone ht_top hle]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hinit : windowQueueLength ({0} : Finset ℕ) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 2)
      (twoPhaseArrival (2 * m)) = 0 := by
    rw [windowQueueLength_def, Finset.sum_singleton, twoPhaseArrival_even]
    rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
  have harr : windowQueueLength (Finset.range (arrivalCount twoPhaseArrival
      (twoPhaseArrival (2 * m)))) twoPhaseArrival twoPhaseDeparture
      (twoPhaseArrival (2 * m)) = 0 := by
    rw [windowQueueLength_def]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < 2 * m := by
      have h1 := (lt_arrivalCount_iff strictMono_twoPhaseArrival.monotone ht_top).mp
        (Finset.mem_range.mp hk)
      exact strictMono_twoPhaseArrival.lt_iff_lt.mp h1
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j + 1 ≤ m := by omega
      have hjR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
      rw [twoPhaseArrival_even, twoPhaseDeparture_even, twoPhaseArrival_even]
      rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
    · have hj : j + 1 ≤ m := by omega
      have hjR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
      rw [twoPhaseArrival_odd, twoPhaseDeparture_odd, twoPhaseArrival_even]
      rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
  rw [hinit, harr, add_zero]

private lemma twoPhase_pathQueueLength_odd (m : ℕ) (hm : 1 ≤ m) :
    pathQueueLength ({0} : Finset ℕ) (fun _ ↦ -1) (fun _ ↦ 2)
      twoPhaseArrival twoPhaseDeparture (twoPhaseArrival (2 * m + 1)) = 1 := by
  have ht_top : Tendsto twoPhaseArrival atTop atTop :=
    tendsto_atTop_mono natCast_le_twoPhaseArrival tendsto_natCast_atTop_atTop
  have hle : twoPhaseArrival (2 * m + 1) ≤ twoPhaseArrival (2 * m + 1) := le_rfl
  rw [pathQueueLength_eq_windowQueueLength_add ({0} : Finset ℕ) _ _
    strictMono_twoPhaseArrival.monotone ht_top hle]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hinit : windowQueueLength ({0} : Finset ℕ) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 2)
      (twoPhaseArrival (2 * m + 1)) = 0 := by
    rw [windowQueueLength_def, Finset.sum_singleton, twoPhaseArrival_odd]
    rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
  have harr : windowQueueLength (Finset.range (arrivalCount twoPhaseArrival
      (twoPhaseArrival (2 * m + 1)))) twoPhaseArrival twoPhaseDeparture
      (twoPhaseArrival (2 * m + 1)) = 1 := by
    have hcount : arrivalCount twoPhaseArrival (twoPhaseArrival (2 * m + 1)) = 2 * m + 1 := by
      apply le_antisymm
      · exact (arrivalCount_le_iff strictMono_twoPhaseArrival.monotone ht_top).mpr le_rfl
      · exact Nat.succ_le_of_lt ((lt_arrivalCount_iff strictMono_twoPhaseArrival.monotone
          ht_top).mpr (strictMono_twoPhaseArrival (by omega)))
    rw [hcount, windowQueueLength_def, Finset.sum_range_succ]
    have hprev : (if twoPhaseArrival (2 * m) < twoPhaseArrival (2 * m + 1) ∧
        twoPhaseArrival (2 * m + 1) < twoPhaseDeparture (2 * m) then (1 : ℝ) else 0) = 1 := by
      rw [twoPhaseArrival_even, twoPhaseArrival_odd, twoPhaseDeparture_even]
      rw [ite_eq_left (by constructor <;> linarith)]
    have hearlier : ∑ k ∈ Finset.range (2 * m),
        (if twoPhaseArrival k < twoPhaseArrival (2 * m + 1) ∧
          twoPhaseArrival (2 * m + 1) < twoPhaseDeparture k then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < 2 * m := Finset.mem_range.mp hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hj : j + 1 ≤ m := by omega
        have hjR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
        rw [twoPhaseArrival_even, twoPhaseDeparture_even, twoPhaseArrival_odd]
        rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
      · have hj : j + 1 ≤ m := by omega
        have hjR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
        rw [twoPhaseArrival_odd, twoPhaseDeparture_odd, twoPhaseArrival_odd]
        rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
    rw [hearlier, zero_add, hprev]
  rw [hinit, harr, zero_add]

/-- Concrete non-degenerate $N = 2 \ge 2$ periodic infinite-horizon sample-path benchmark with
non-empty initial customer set `s₀ = {0}` (`t₀ 0 = -1`, `d₀ 0 = 2`), arrival rate `Λ = 1 / 2`,
mean response time `W = 1`, time-average queue length `L = 1 / 2`, and PASTA arrival-average
queue length `L_a = 1 / 2`. -/
theorem infiniteHorizon_twoPhase_benchmark :
    ∃ t d : ℕ → ℝ,
      StrictMono t ∧ (∀ n, 0 ≤ t n) ∧ (∀ n, t n ≤ d n) ∧
      let s₀ : Finset ℕ := {0}
      let t₀ : ℕ → ℝ := fun _ ↦ -1
      let d₀ : ℕ → ℝ := fun _ ↦ 2
      Tendsto (fun T ↦ (arrivalCount t T : ℝ) / T) atTop (nhds (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (d k - t k))
        atTop (nhds 1) ∧
      Tendsto (timeAvgPathQueueLength s₀ t₀ d₀ t d) atTop (nhds (1 / 2)) ∧
      Tendsto (arrivalAvgQueueLength s₀ t₀ d₀ t d) atTop (nhds (1 / 2)) := by
  have ht_mono : Monotone twoPhaseArrival := strictMono_twoPhaseArrival.monotone
  have ht_nonneg : ∀ n, 0 ≤ twoPhaseArrival n := fun n ↦
    (Nat.cast_nonneg n).trans (natCast_le_twoPhaseArrival n)
  have ht_top : Tendsto twoPhaseArrival atTop atTop :=
    tendsto_atTop_mono natCast_le_twoPhaseArrival tendsto_natCast_atTop_atTop
  refine ⟨twoPhaseArrival, twoPhaseDeparture, strictMono_twoPhaseArrival, ht_nonneg,
    twoPhaseArrival_le_departure, ?_⟩
  intro s₀ t₀ d₀
  have htd₀ : ∀ j ∈ s₀, t₀ j ≤ d₀ j := fun j _ ↦ by norm_num [t₀, d₀]
  have hΛ : Tendsto (fun T ↦ (arrivalCount twoPhaseArrival T : ℝ) / T)
      atTop (nhds (1 / 2)) := by
    have hhi : Tendsto (fun T : ℝ ↦ (1 : ℝ) / 2 + (3 / 2) / T) atTop (nhds (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      set N : ℕ := arrivalCount twoPhaseArrival T
      have hTN : T ≤ twoPhaseArrival N := (arrivalCount_le_iff ht_mono ht_top).mp le_rfl
      have hN_hi : twoPhaseArrival N ≤ 2 * (N : ℝ) := (twoPhaseArrival_bounds N).2
      rw [le_div_iff₀ hT]
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      set N : ℕ := arrivalCount twoPhaseArrival T
      have hN_bound : (N : ℝ) ≤ T / 2 + 3 / 2 := by
        rcases Nat.eq_zero_or_pos N with hN0 | hNpos
        · simp [hN0]
          linarith
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
          have hk_lt : k < arrivalCount twoPhaseArrival T := by omega
          have htk : twoPhaseArrival k < T := (lt_arrivalCount_iff ht_mono ht_top).mp hk_lt
          have hlo_k : 2 * (k : ℝ) - 1 ≤ twoPhaseArrival k := (twoPhaseArrival_bounds k).1
          have hNk : (N : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
          linarith
      have hmul : ((1 : ℝ) / 2 + (3 / 2) / T) * T = T / 2 + 3 / 2 := by field_simp [hT.ne']
      rw [div_le_iff₀ hT, hmul]
      exact hN_bound
  have hW : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
      (twoPhaseDeparture k - twoPhaseArrival k)) atTop (nhds 1) := by
    have hhi : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ))) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [sum_twoPhase_sojourn]
      have hif : (0 : ℝ) ≤ if n % 2 = 0 then 0 else 1 / 2 := by split_ifs <;> norm_num
      calc
        (1 : ℝ) = (1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn0.ne']
        _ ≤ (1 / (n : ℝ)) * ((n : ℝ) + if n % 2 = 0 then 0 else 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hn0.le)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [sum_twoPhase_sojourn]
      have hif : (if n % 2 = 0 then (0 : ℝ) else 1 / 2) ≤ 1 / 2 := by split_ifs <;> norm_num
      calc
        (1 / (n : ℝ)) * ((n : ℝ) + if n % 2 = 0 then 0 else 1 / 2)
            ≤ (1 / (n : ℝ)) * ((n : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hn0.le)
        _ = 1 + 1 / (2 * (n : ℝ)) := by field_simp [hn0.ne']
  have hTime : Tendsto (timeAvgPathQueueLength s₀ t₀ d₀ twoPhaseArrival twoPhaseDeparture)
      atTop (nhds (1 / 2)) := by
    have hmul := tendsto_timeAvgPathQueueLength_eq_mul s₀ t₀ d₀
      twoPhaseArrival twoPhaseDeparture htd₀ ht_mono ht_nonneg ht_top
      twoPhaseArrival_le_departure hΛ hW
    rw [mul_one] at hmul
    exact hmul.congr fun T ↦ (timeAvgPathQueueLength_def s₀ t₀ d₀
      twoPhaseArrival twoPhaseDeparture T).symm
  refine ⟨hΛ, hW, hTime, ?_⟩
  have hArr : Tendsto (arrivalAvgQueueLength s₀ t₀ d₀ twoPhaseArrival twoPhaseDeparture)
      atTop (nhds (1 / 2)) := by
    let f : ℕ → ℝ := fun k ↦
      pathQueueLength s₀ t₀ d₀ twoPhaseArrival twoPhaseDeparture (twoPhaseArrival k)
    have hf_step : ∀ m : ℕ, 1 ≤ m → f (2 * m) + f (2 * m + 1) = 1 := by
      intro m hm
      dsimp only [f]
      rw [twoPhase_pathQueueLength_even m hm, twoPhase_pathQueueLength_odd m hm, zero_add]
    have hf0 : 0 ≤ f 0 := by
      dsimp only [f]
      rw [pathQueueLength_eq_windowQueueLength_add s₀ t₀ d₀ ht_mono ht_top le_rfl]
      exact add_nonneg (windowQueueLength_nonneg _ _ _ _) (windowQueueLength_nonneg _ _ _ _)
    have hf1 : 0 ≤ f 1 := by
      dsimp only [f]
      rw [pathQueueLength_eq_windowQueueLength_add s₀ t₀ d₀ ht_mono ht_top le_rfl]
      exact add_nonneg (windowQueueLength_nonneg _ _ _ _) (windowQueueLength_nonneg _ _ _ _)
    have hf0_le : f 0 ≤ 1 := by
      dsimp only [f]
      rw [pathQueueLength_eq_windowQueueLength_add s₀ t₀ d₀ ht_mono ht_top le_rfl]
      have h1 : windowQueueLength s₀ t₀ d₀ (twoPhaseArrival 0) ≤ 1 := by
        simpa [s₀] using windowQueueLength_le_card s₀ t₀ d₀ (twoPhaseArrival 0)
      have h2 : windowQueueLength (Finset.range (arrivalCount twoPhaseArrival
          (twoPhaseArrival 0))) twoPhaseArrival twoPhaseDeparture
          (twoPhaseArrival 0) = 0 := by
        have hc : arrivalCount twoPhaseArrival (twoPhaseArrival 0) = 0 :=
          Nat.eq_zero_of_le_zero ((arrivalCount_le_iff ht_mono ht_top).mpr le_rfl)
        simp [hc]
      linarith
    have hf1_le : f 1 ≤ 2 := by
      dsimp only [f]
      rw [pathQueueLength_eq_windowQueueLength_add s₀ t₀ d₀ ht_mono ht_top le_rfl]
      have h1 : windowQueueLength s₀ t₀ d₀ (twoPhaseArrival 1) ≤ 1 := by
        simpa [s₀] using windowQueueLength_le_card s₀ t₀ d₀ (twoPhaseArrival 1)
      have h2 : windowQueueLength (Finset.range (arrivalCount twoPhaseArrival
          (twoPhaseArrival 1))) twoPhaseArrival twoPhaseDeparture
          (twoPhaseArrival 1) ≤ 1 := by
        have hc : arrivalCount twoPhaseArrival (twoPhaseArrival 1) ≤ 1 :=
          (arrivalCount_le_iff ht_mono ht_top).mpr le_rfl
        exact (windowQueueLength_le_card _ _ _ _).trans (by simpa using hc)
      linarith
    have heven_bound : ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) - 1 ≤ ∑ k ∈ Finset.range (2 * m), f k ∧
          ∑ k ∈ Finset.range (2 * m), f k ≤ (m : ℝ) + 2 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [show 2 * (0 + 1) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
          push_cast
          constructor <;> linarith
        · have hprev := ih hmpos
          rw [show 2 * (m + 1) = 2 * m + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
          have hstep := hf_step m hmpos
          push_cast
          constructor <;> linarith
    have hsum_bound : ∀ n : ℕ, 2 ≤ n →
        (n : ℝ) / 2 - 3 / 2 ≤ ∑ k ∈ Finset.range n, f k ∧
          ∑ k ∈ Finset.range n, f k ≤ (n : ℝ) / 2 + 2 := by
      intro n hn
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have hprev := heven_bound m hm1
        push_cast
        constructor <;> linarith
      · have hm1 : 1 ≤ m := by omega
        have hprev := heven_bound m hm1
        have hlast : f (2 * m) = 0 := twoPhase_pathQueueLength_even m hm1
        rw [Finset.sum_range_succ, hlast, add_zero]
        push_cast
        constructor <;> linarith
    have hlo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (3 / 2) / (n : ℝ)) atTop (nhds (1 / 2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hhi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 + 2 / (n : ℝ)) atTop (nhds (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb := (hsum_bound n hn).1
      rw [arrivalAvgQueueLength_def]
      calc
        (1 : ℝ) / 2 - (3 / 2) / (n : ℝ) = (1 / (n : ℝ)) * ((n : ℝ) / 2 - 3 / 2) := by
          field_simp [hn0.ne']
        _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f k :=
          mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hn0.le)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb := (hsum_bound n hn).2
      rw [arrivalAvgQueueLength_def]
      calc
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f k
            ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2 + 2) :=
          mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hn0.le)
        _ = 1 / 2 + 2 / (n : ℝ) := by field_simp [hn0.ne']
  have hpasta : Tendsto (fun n ↦
      arrivalAvgQueueLength s₀ t₀ d₀ twoPhaseArrival twoPhaseDeparture n -
        timeAvgPathQueueLength s₀ t₀ d₀ twoPhaseArrival twoPhaseDeparture (twoPhaseArrival n))
      atTop (nhds 0) := by
    have hsub := hArr.sub (hTime.comp ht_top)
    rwa [sub_self] at hsub
  have hres := tendsto_arrivalAvg_eq_mul_of_pasta s₀ t₀ d₀
    twoPhaseArrival twoPhaseDeparture htd₀ ht_mono ht_nonneg ht_top
    twoPhaseArrival_le_departure hΛ hW hpasta
  rwa [mul_one] at hres

end BenchmarkWitnesses

end ProbabilityTheory
