module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.List.Sort

/-!
# Time-Window Discretization, Big-$M$ Timing Constraints, and Transition Feasibility

Reusable Layer 3 optimization and scheduling infrastructure over `ℝ` for continuous time-window
feasibility, Big-$M$ versus variable-upper-bound (VUB) mixed-integer linearizations, active
variable-duration imaging windows, local pairwise transition compatibility with sorted chain
extraction and triangle-subadditive equivalence, and global uniform time-grid discretization.

## Main declarations

- **Continuous time windows, Big-$M$, and VUB formulations**:
  `Scheduling.IsInTimeWindow`, `Scheduling.isInTimeWindow_iff_mem_Icc`,
  `Scheduling.IsInTimeWindow.nonneg_of_nonneg`, `Scheduling.exists_isInTimeWindow_iff`,
  `Scheduling.SatisfiesWindowBigM`, `Scheduling.SatisfiesWindowVUB`,
  `Scheduling.satisfiesWindowVUB_iff_of_isBinary`,
  `Scheduling.satisfiesWindowBigM_sub_iff_satisfiesWindowVUB`,
  `Scheduling.SatisfiesWindowVUB.toBigM`, `Scheduling.SatisfiesWindowBigM.mul_toVUB`,
  `Scheduling.exists_satisfiesWindowVUB_iff_exists_satisfiesWindowBigM`,
  `Scheduling.exists_nonneg_satisfiesWindowVUB_iff_exists_nonneg_satisfiesWindowBigM`, and the
  unconditional strict LP relaxation gap theorem `Scheduling.exists_windowBigM_lp_gap`.
- **Variable-duration active window linearizations**:
  `Scheduling.SatisfiesDurationBounds`, `Scheduling.SatisfiesDurationBounds.mul_self_eq`,
  `Scheduling.SatisfiesDurationBounds.self_mul_eq`, `Scheduling.SatisfiesActiveWindowBigM`,
  `Scheduling.SatisfiesActiveWindowVUB`,
  `Scheduling.satisfiesActiveWindowVUB_iff_of_isBinary`,
  `Scheduling.satisfiesActiveWindowVUB_iff_bilinear_of_isBinary`,
  `Scheduling.SatisfiesActiveWindowVUB.toBilinear`,
  `Scheduling.SatisfiesActiveWindowVUB.toBigM`,
  `Scheduling.SatisfiesActiveWindowBigM.mul_toVUB`,
  `Scheduling.exists_activeWindowVUB_iff_activeWindowBigM`,
  `Scheduling.exists_nonneg_activeWindowVUB_iff_activeWindowBigM`, and
  `Scheduling.exists_activeWindowBigM_lp_gap`.
- **Pairwise transition compatibility, sorted chain extraction, and triangle subadditivity**:
  `Scheduling.IsCompatibleOrder`, `Scheduling.IsPairwiseTransitionFeasible`,
  `Scheduling.IsTemporalOrderFeasible`, `Scheduling.IsTriangleTransition`,
  `Scheduling.isPairwiseTransitionFeasible_iff_isTemporalOrderFeasible`,
  `Scheduling.not_isPairwiseTransitionFeasible_of_eq_start`,
  `Scheduling.exists_sorted_chain_of_pairwiseTransitionFeasible`,
  `Scheduling.IsTriangleTransition.trans`,
  `Scheduling.IsTriangleTransition.pairwise_of_consecutive`, and
  `Scheduling.pairwiseTransitionFeasible_iff_exists_compatible_chain`.
- **Global time discretization grid**: `Scheduling.gridTime`,
  `Scheduling.gridTime_strictMono`, `Scheduling.isInTimeWindow_gridTime_iff`,
  `Scheduling.exists_isInTimeWindow_gridTime_iff`,
  `Scheduling.exists_isInTimeWindow_gridTime_iff_of_le`, and
  `Scheduling.exists_isInTimeWindow_gridTime_of_slack`.
- **Non-vacuity and sharpness witnesses**: concrete positive and negative witnesses on `ℝ`,
  `Fin 2`, and `Fin 3` for all predicates, explicit LP relaxation gap witnesses, the
  `ows m = ows m'` zero-width tie-breaking counterexample, the 3-task non-triangle sharpness
  counterexample, and a nonempty window missing every unit-grid point.

## References

* R.N. van Lieshout, D.T.J. van der Schaft, *Dynamic Discretization Discovery for the
  Multi-Depot Vehicle Scheduling Problem with Trip Shifting*, arXiv:2304.05665 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

open Optimization (IsBinary)

/-! ### Continuous time windows, Big-$M$, and variable-upper-bound formulations -/

section WindowFormulations

/-- A task of duration `dur` starting at time `t` executes within the closed time window
`[ws, we]`: `ws ≤ t` and `t + dur ≤ we`. -/
def IsInTimeWindow (ws we dur t : ℝ) : Prop :=
  ws ≤ t ∧ t + dur ≤ we

lemma isInTimeWindow_def (ws we dur t : ℝ) :
    IsInTimeWindow ws we dur t = (ws ≤ t ∧ t + dur ≤ we) := rfl

@[simp, grind =]
lemma isInTimeWindow_iff (ws we dur t : ℝ) :
    IsInTimeWindow ws we dur t ↔ ws ≤ t ∧ t + dur ≤ we := Iff.rfl

/-- Time-window feasibility is equivalent to membership of the start time `t` in
`Set.Icc ws (we - dur)`. -/
theorem isInTimeWindow_iff_mem_Icc (ws we dur t : ℝ) :
    IsInTimeWindow ws we dur t ↔ t ∈ Set.Icc ws (we - dur) := by
  simp only [isInTimeWindow_iff, Set.mem_Icc, le_sub_iff_add_le]

/-- If the window start `ws` is nonnegative, any feasible start time `t` is nonnegative. -/
theorem IsInTimeWindow.nonneg_of_nonneg {ws we dur t : ℝ}
    (hws : 0 ≤ ws) (h : IsInTimeWindow ws we dur t) : 0 ≤ t :=
  hws.trans h.1

/-- Monotonicity of time-window feasibility under widening the window or shrinking the duration. -/
theorem IsInTimeWindow.mono {ws ws' we we' dur dur' t : ℝ}
    (hws : ws' ≤ ws) (hwe : we ≤ we') (hdur : dur' ≤ dur) (h : IsInTimeWindow ws we dur t) :
    IsInTimeWindow ws' we' dur' t :=
  ⟨hws.trans h.1, by linarith [h.2]⟩

/-- A time window `[ws, we]` admits a feasible start time for duration `dur` if and only if
`ws + dur ≤ we`. -/
theorem exists_isInTimeWindow_iff (ws we dur : ℝ) :
    (∃ t : ℝ, IsInTimeWindow ws we dur t) ↔ ws + dur ≤ we := by
  refine ⟨fun ⟨t, h1, h2⟩ ↦ by linarith, fun h ↦ ⟨ws, le_rfl, h⟩⟩

/-- Big-$M$ linearization of conditional time-window feasibility controlled by a selection scalar
`x`: `ws * x ≤ t` and `t + dur ≤ we + M * (1 - x)`. -/
def SatisfiesWindowBigM (ws we dur M x t : ℝ) : Prop :=
  ws * x ≤ t ∧ t + dur ≤ we + M * (1 - x)

lemma satisfiesWindowBigM_def (ws we dur M x t : ℝ) :
    SatisfiesWindowBigM ws we dur M x t = (ws * x ≤ t ∧ t + dur ≤ we + M * (1 - x)) := rfl

@[simp, grind =]
lemma satisfiesWindowBigM_iff (ws we dur M x t : ℝ) :
    SatisfiesWindowBigM ws we dur M x t ↔ ws * x ≤ t ∧ t + dur ≤ we + M * (1 - x) := Iff.rfl

lemma satisfiesWindowBigM_one_iff (ws we dur M t : ℝ) :
    SatisfiesWindowBigM ws we dur M 1 t ↔ IsInTimeWindow ws we dur t := by
  simp only [satisfiesWindowBigM_iff, isInTimeWindow_iff, mul_one, sub_self, mul_zero, add_zero]

lemma satisfiesWindowBigM_zero_iff (ws we dur M t : ℝ) :
    SatisfiesWindowBigM ws we dur M 0 t ↔ 0 ≤ t ∧ t + dur ≤ we + M := by
  simp only [satisfiesWindowBigM_iff, mul_zero, sub_zero, mul_one]

/-- Increasing the Big-$M$ constant preserves `SatisfiesWindowBigM` whenever `x ≤ 1`. -/
theorem SatisfiesWindowBigM.mono_M {ws we dur M M' x t : ℝ}
    (hx : x ≤ 1) (hM : M ≤ M') (h : SatisfiesWindowBigM ws we dur M x t) :
    SatisfiesWindowBigM ws we dur M' x t :=
  ⟨h.1, h.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hx)) we)⟩

/-- Variable-upper-bound (VUB) linearization of conditional time-window feasibility controlled by
a selection scalar `x`: `ws * x ≤ t` and `t ≤ (we - dur) * x`. -/
def SatisfiesWindowVUB (ws we dur x t : ℝ) : Prop :=
  ws * x ≤ t ∧ t ≤ (we - dur) * x

lemma satisfiesWindowVUB_def (ws we dur x t : ℝ) :
    SatisfiesWindowVUB ws we dur x t = (ws * x ≤ t ∧ t ≤ (we - dur) * x) := rfl

@[simp, grind =]
lemma satisfiesWindowVUB_iff (ws we dur x t : ℝ) :
    SatisfiesWindowVUB ws we dur x t ↔ ws * x ≤ t ∧ t ≤ (we - dur) * x := Iff.rfl

lemma satisfiesWindowVUB_one_iff (ws we dur t : ℝ) :
    SatisfiesWindowVUB ws we dur 1 t ↔ IsInTimeWindow ws we dur t := by
  simp only [satisfiesWindowVUB_iff, isInTimeWindow_iff, mul_one, le_sub_iff_add_le]

lemma satisfiesWindowVUB_zero_iff (ws we dur t : ℝ) :
    SatisfiesWindowVUB ws we dur 0 t ↔ t = 0 := by
  simp only [satisfiesWindowVUB_iff, mul_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- If `0 ≤ ws` and `0 ≤ x`, any start time satisfying `SatisfiesWindowVUB` is nonnegative. -/
theorem SatisfiesWindowVUB.nonneg_of_nonneg {ws we dur x t : ℝ}
    (hws : 0 ≤ ws) (hx : 0 ≤ x) (h : SatisfiesWindowVUB ws we dur x t) : 0 ≤ t :=
  (mul_nonneg hws hx).trans h.1

/-- Under `SatisfiesWindowVUB`, `x = 0` forces `t = 0`. -/
theorem SatisfiesWindowVUB.eq_zero_of_eq_zero {ws we dur x t : ℝ}
    (h : SatisfiesWindowVUB ws we dur x t) (hx : x = 0) : t = 0 := by
  subst hx
  exact (satisfiesWindowVUB_zero_iff ws we dur t).mp h

/-- For binary `x`, `SatisfiesWindowVUB` implies the bilinear collapse `t * x = t`. -/
theorem SatisfiesWindowVUB.mul_self_eq {ws we dur x t : ℝ}
    (hx : IsBinary x) (h : SatisfiesWindowVUB ws we dur x t) : t * x = t := by
  rcases hx with rfl | rfl
  · rw [h.eq_zero_of_eq_zero rfl, zero_mul]
  · rw [mul_one]

/-- Binary exactness of the variable-upper-bound formulation: for `IsBinary x`,
`SatisfiesWindowVUB ws we dur x t` holds if and only if `x = 1` implies `IsInTimeWindow ws we dur t`
and `x = 0` implies `t = 0`. -/
theorem satisfiesWindowVUB_iff_of_isBinary {ws we dur x t : ℝ} (hx : IsBinary x) :
    SatisfiesWindowVUB ws we dur x t ↔
      (x = 1 → IsInTimeWindow ws we dur t) ∧ (x = 0 → t = 0) := by
  rcases hx with rfl | rfl
  · rw [satisfiesWindowVUB_zero_iff]
    norm_num
  · rw [satisfiesWindowVUB_one_iff]
    norm_num

/-- At the sharpest possible Big-$M$ threshold `M = dur - we`, the Big-$M$ and VUB constraints are
algebraically identical for all `x, t : ℝ`. -/
theorem satisfiesWindowBigM_sub_iff_satisfiesWindowVUB (ws we dur x t : ℝ) :
    SatisfiesWindowBigM ws we dur (dur - we) x t ↔ SatisfiesWindowVUB ws we dur x t := by
  simp only [satisfiesWindowBigM_iff, satisfiesWindowVUB_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- LP relaxation tightening: for any `x ≤ 1` and `dur - we ≤ M`, the VUB formulation implies the
Big-$M$ formulation. -/
theorem SatisfiesWindowVUB.toBigM {ws we dur M x t : ℝ}
    (hx : x ≤ 1) (hM : dur - we ≤ M) (h : SatisfiesWindowVUB ws we dur x t) :
    SatisfiesWindowBigM ws we dur M x t :=
  ((satisfiesWindowBigM_sub_iff_satisfiesWindowVUB ws we dur x t).mpr h).mono_M hx hM

/-- On binary `x`, `SatisfiesWindowVUB` implies `SatisfiesWindowBigM` whenever `dur - we ≤ M`. -/
theorem SatisfiesWindowVUB.toBigM_of_isBinary {ws we dur M x t : ℝ}
    (hx : IsBinary x) (hM : dur - we ≤ M) (h : SatisfiesWindowVUB ws we dur x t) :
    SatisfiesWindowBigM ws we dur M x t :=
  h.toBigM hx.le_one hM

/-- Projection from Big-$M$ to VUB on binary `x`: multiplying any Big-$M$-feasible start time `t`
by `x` yields a VUB-feasible start time `x * t`. -/
theorem SatisfiesWindowBigM.mul_toVUB {ws we dur M x t : ℝ}
    (hx : IsBinary x) (h : SatisfiesWindowBigM ws we dur M x t) :
    SatisfiesWindowVUB ws we dur x (x * t) := by
  rcases hx with rfl | rfl
  · rw [zero_mul, satisfiesWindowVUB_zero_iff]
  · rw [one_mul, satisfiesWindowVUB_one_iff]
    exact (satisfiesWindowBigM_one_iff ws we dur M t).mp h

/-- Binary existence equivalence between VUB and Big-$M$ time-window formulations whenever
`dur - we ≤ M`. -/
theorem exists_satisfiesWindowVUB_iff_exists_satisfiesWindowBigM {ws we dur M x : ℝ}
    (hx : IsBinary x) (hM : dur - we ≤ M) :
    (∃ t : ℝ, SatisfiesWindowVUB ws we dur x t) ↔
      (∃ t : ℝ, SatisfiesWindowBigM ws we dur M x t) :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.toBigM_of_isBinary hx hM⟩,
   fun ⟨t, ht⟩ ↦ ⟨x * t, ht.mul_toVUB hx⟩⟩

/-- Nonnegative binary existence equivalence between VUB and Big-$M$ formulations via the
projection `t ↦ x * t` whenever `dur - we ≤ M`. -/
theorem exists_nonneg_satisfiesWindowVUB_iff_exists_nonneg_satisfiesWindowBigM {ws we dur M x : ℝ}
    (hx : IsBinary x) (hM : dur - we ≤ M) :
    (∃ t : ℝ, 0 ≤ t ∧ SatisfiesWindowVUB ws we dur x t) ↔
      (∃ t : ℝ, 0 ≤ t ∧ SatisfiesWindowBigM ws we dur M x t) :=
  ⟨fun ⟨t, ht0, ht⟩ ↦ ⟨t, ht0, ht.toBigM_of_isBinary hx hM⟩,
   fun ⟨t, ht0, ht⟩ ↦ ⟨x * t, mul_nonneg hx.nonneg ht0, ht.mul_toVUB hx⟩⟩

private lemma exists_strict_lp_pair {a b δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ a * x < δ * (1 - x) ∧ b * x < δ * (1 - x) := by
  let C : ℝ := max (max a b) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have haC : a ≤ C := (le_max_left a b).trans (le_max_left _ 0)
  have hbC : b ≤ C := (le_max_right a b).trans (le_max_left _ 0)
  have hden : 0 < δ + C + 1 := by linarith
  let x : ℝ := δ / (δ + C + 1)
  have hx0 : 0 < x := div_pos hδ hden
  have hx1 : x < 1 := (div_lt_one hden).mpr (by linarith)
  have hkey : δ * (1 - x) = (C + 1) * x := by
    have hne : δ + C + 1 ≠ 0 := ne_of_gt hden
    dsimp only [x]
    field_simp
    ring
  refine ⟨x, hx0, hx1, ?_, ?_⟩
  · have h1 : a * x ≤ C * x := mul_le_mul_of_nonneg_right haC hx0.le
    linarith
  · have h1 : b * x ≤ C * x := mul_le_mul_of_nonneg_right hbC hx0.le
    linarith

/-- Strict LP relaxation gap: whenever `dur - we < M`, there exist fractional `x ∈ (0, 1)` and
nonnegative `t ≥ 0` satisfying `SatisfiesWindowBigM` while violating `SatisfiesWindowVUB`. -/
theorem exists_windowBigM_lp_gap {ws we dur M : ℝ} (hM : dur - we < M) :
    ∃ x t : ℝ, 0 < x ∧ x < 1 ∧ 0 ≤ t ∧
      SatisfiesWindowBigM ws we dur M x t ∧ ¬ SatisfiesWindowVUB ws we dur x t := by
  let δ : ℝ := M - (dur - we)
  have hδ : 0 < δ := sub_pos.mpr hM
  obtain ⟨x, hx0, hx1, h1, h2⟩ :=
    exists_strict_lp_pair (a := ws - (we - dur)) (b := dur - we) hδ
  let t : ℝ := (we - dur) * x + δ * (1 - x)
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hws : ws * x ≤ t := by dsimp only [t]; linarith
  have hbig : t + dur ≤ we + M * (1 - x) := by
    have heq : t + dur = we + M * (1 - x) := by dsimp only [t, δ]; ring
    exact heq.le
  have hnotvub : ¬ SatisfiesWindowVUB ws we dur x t := by
    intro hvub
    have hpos : 0 < δ * (1 - x) := mul_pos hδ (sub_pos.mpr hx1)
    linarith [hvub.2]
  exact ⟨x, t, hx0, hx1, ht0, ⟨hws, hbig⟩, hnotvub⟩

end WindowFormulations

/-! ### Variable-duration active imaging window linearization -/

section ActiveWindow

/-- Conditional bounds on a variable task duration `d` controlled by a selection scalar `x`:
`dmin * x ≤ d` and `d ≤ dmax * x`. -/
def SatisfiesDurationBounds (dmin dmax x d : ℝ) : Prop :=
  dmin * x ≤ d ∧ d ≤ dmax * x

lemma satisfiesDurationBounds_def (dmin dmax x d : ℝ) :
    SatisfiesDurationBounds dmin dmax x d = (dmin * x ≤ d ∧ d ≤ dmax * x) := rfl

@[simp, grind =]
lemma satisfiesDurationBounds_iff (dmin dmax x d : ℝ) :
    SatisfiesDurationBounds dmin dmax x d ↔ dmin * x ≤ d ∧ d ≤ dmax * x := Iff.rfl

lemma satisfiesDurationBounds_zero_iff (dmin dmax d : ℝ) :
    SatisfiesDurationBounds dmin dmax 0 d ↔ d = 0 := by
  simp only [satisfiesDurationBounds_iff, mul_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

lemma satisfiesDurationBounds_one_iff (dmin dmax d : ℝ) :
    SatisfiesDurationBounds dmin dmax 1 d ↔ d ∈ Set.Icc dmin dmax := by
  simp only [satisfiesDurationBounds_iff, Set.mem_Icc, mul_one]

/-- If `0 ≤ dmin` and `0 ≤ x`, any duration satisfying `SatisfiesDurationBounds` is nonnegative. -/
theorem SatisfiesDurationBounds.nonneg_of_nonneg {dmin dmax x d : ℝ}
    (hdmin : 0 ≤ dmin) (hx : 0 ≤ x) (h : SatisfiesDurationBounds dmin dmax x d) : 0 ≤ d :=
  (mul_nonneg hdmin hx).trans h.1

/-- Under `SatisfiesDurationBounds`, `x = 0` forces `d = 0`. -/
theorem SatisfiesDurationBounds.eq_zero_of_eq_zero {dmin dmax x d : ℝ}
    (h : SatisfiesDurationBounds dmin dmax x d) (hx : x = 0) : d = 0 := by
  subst hx
  exact (satisfiesDurationBounds_zero_iff dmin dmax d).mp h

/-- Exact bilinear collapse (right): for binary `x` and `SatisfiesDurationBounds dmin dmax x d`,
the product `d * x` collapses to `d`. -/
theorem SatisfiesDurationBounds.mul_self_eq {dmin dmax x d : ℝ}
    (hx : IsBinary x) (h : SatisfiesDurationBounds dmin dmax x d) : d * x = d := by
  rcases hx with rfl | rfl
  · rw [h.eq_zero_of_eq_zero rfl, zero_mul]
  · rw [mul_one]

/-- Exact bilinear collapse (left): for binary `x` and `SatisfiesDurationBounds dmin dmax x d`,
the product `x * d` collapses to `d`. -/
theorem SatisfiesDurationBounds.self_mul_eq {dmin dmax x d : ℝ}
    (hx : IsBinary x) (h : SatisfiesDurationBounds dmin dmax x d) : x * d = d := by
  rw [mul_comm, h.mul_self_eq hx]

/-- Binary characterization of variable duration bounds. -/
theorem satisfiesDurationBounds_iff_of_isBinary {dmin dmax x d : ℝ} (hx : IsBinary x) :
    SatisfiesDurationBounds dmin dmax x d ↔
      (x = 1 → d ∈ Set.Icc dmin dmax) ∧ (x = 0 → d = 0) := by
  rcases hx with rfl | rfl
  · rw [satisfiesDurationBounds_zero_iff]
    norm_num
  · rw [satisfiesDurationBounds_one_iff]
    norm_num

/-- Big-$M$ active variable-duration time-window formulation: `SatisfiesDurationBounds` together
with `SatisfiesWindowBigM ws we d M x t`. -/
def SatisfiesActiveWindowBigM (ws we dmin dmax M x t d : ℝ) : Prop :=
  SatisfiesDurationBounds dmin dmax x d ∧ SatisfiesWindowBigM ws we d M x t

lemma satisfiesActiveWindowBigM_def (ws we dmin dmax M x t d : ℝ) :
    SatisfiesActiveWindowBigM ws we dmin dmax M x t d =
      (SatisfiesDurationBounds dmin dmax x d ∧ SatisfiesWindowBigM ws we d M x t) := rfl

@[simp, grind =]
lemma satisfiesActiveWindowBigM_iff (ws we dmin dmax M x t d : ℝ) :
    SatisfiesActiveWindowBigM ws we dmin dmax M x t d ↔
      SatisfiesDurationBounds dmin dmax x d ∧ SatisfiesWindowBigM ws we d M x t := Iff.rfl

lemma satisfiesActiveWindowBigM_one_iff (ws we dmin dmax M t d : ℝ) :
    SatisfiesActiveWindowBigM ws we dmin dmax M 1 t d ↔
      d ∈ Set.Icc dmin dmax ∧ IsInTimeWindow ws we d t := by
  rw [satisfiesActiveWindowBigM_iff, satisfiesDurationBounds_one_iff, satisfiesWindowBigM_one_iff]

lemma satisfiesActiveWindowBigM_zero_iff (ws we dmin dmax M t d : ℝ) :
    SatisfiesActiveWindowBigM ws we dmin dmax M 0 t d ↔
      d = 0 ∧ 0 ≤ t ∧ t ≤ we + M := by
  rw [satisfiesActiveWindowBigM_iff, satisfiesDurationBounds_zero_iff, satisfiesWindowBigM_zero_iff]
  constructor
  · rintro ⟨rfl, ht0, htM⟩
    exact ⟨rfl, ht0, by linarith⟩
  · rintro ⟨rfl, ht0, htM⟩
    exact ⟨rfl, ht0, by linarith⟩

/-- Linearized VUB active variable-duration time-window formulation: `SatisfiesDurationBounds`,
`ws * x ≤ t`, and `t + d ≤ we * x`. -/
def SatisfiesActiveWindowVUB (ws we dmin dmax x t d : ℝ) : Prop :=
  SatisfiesDurationBounds dmin dmax x d ∧ ws * x ≤ t ∧ t + d ≤ we * x

lemma satisfiesActiveWindowVUB_def (ws we dmin dmax x t d : ℝ) :
    SatisfiesActiveWindowVUB ws we dmin dmax x t d =
      (SatisfiesDurationBounds dmin dmax x d ∧ ws * x ≤ t ∧ t + d ≤ we * x) := rfl

@[simp, grind =]
lemma satisfiesActiveWindowVUB_iff (ws we dmin dmax x t d : ℝ) :
    SatisfiesActiveWindowVUB ws we dmin dmax x t d ↔
      SatisfiesDurationBounds dmin dmax x d ∧ ws * x ≤ t ∧ t + d ≤ we * x := Iff.rfl

lemma satisfiesActiveWindowVUB_one_iff (ws we dmin dmax t d : ℝ) :
    SatisfiesActiveWindowVUB ws we dmin dmax 1 t d ↔
      d ∈ Set.Icc dmin dmax ∧ IsInTimeWindow ws we d t := by
  simp only [satisfiesActiveWindowVUB_iff, satisfiesDurationBounds_one_iff, isInTimeWindow_iff,
    mul_one]

lemma satisfiesActiveWindowVUB_zero_iff (ws we dmin dmax t d : ℝ) :
    SatisfiesActiveWindowVUB ws we dmin dmax 0 t d ↔ t = 0 ∧ d = 0 := by
  rw [satisfiesActiveWindowVUB_iff, satisfiesDurationBounds_zero_iff]
  simp only [mul_zero]
  constructor
  · rintro ⟨rfl, ht0, htd⟩
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, le_rfl, by norm_num⟩

/-- Binary exactness of `SatisfiesActiveWindowVUB`: for `IsBinary x`, it holds if and only if
`x = 1` enforces `d ∈ [dmin, dmax]` and `IsInTimeWindow ws we d t`, while `x = 0` forces
`t = 0 ∧ d = 0`. -/
theorem satisfiesActiveWindowVUB_iff_of_isBinary {ws we dmin dmax x t d : ℝ} (hx : IsBinary x) :
    SatisfiesActiveWindowVUB ws we dmin dmax x t d ↔
      (x = 1 → d ∈ Set.Icc dmin dmax ∧ IsInTimeWindow ws we d t) ∧
        (x = 0 → t = 0 ∧ d = 0) := by
  rcases hx with rfl | rfl
  · rw [satisfiesActiveWindowVUB_zero_iff]
    norm_num
  · rw [satisfiesActiveWindowVUB_one_iff]
    norm_num

/-- Exact linearization of the bilinear active-window VUB constraint on binary `x`: because
`d * x = d` under `SatisfiesDurationBounds`, `t + d ≤ we * x` is equivalent to `t ≤ (we - d) * x`.
-/
theorem satisfiesActiveWindowVUB_iff_bilinear_of_isBinary {ws we dmin dmax x t d : ℝ}
    (hx : IsBinary x) :
    SatisfiesActiveWindowVUB ws we dmin dmax x t d ↔
      SatisfiesDurationBounds dmin dmax x d ∧ SatisfiesWindowVUB ws we d x t := by
  simp only [satisfiesActiveWindowVUB_iff, satisfiesWindowVUB_iff]
  refine and_congr_right fun hdur ↦ and_congr_right fun _ ↦ ?_
  have hdx : d * x = d := hdur.mul_self_eq hx
  constructor <;> intro h <;> linarith

/-- Over the LP relaxation `x ≤ 1` with `0 ≤ d`, the linear active VUB constraint `t + d ≤ we * x`
is at least as tight as the bilinear VUB constraint `t ≤ (we - d) * x`. -/
theorem SatisfiesActiveWindowVUB.toBilinear {ws we dmin dmax x t d : ℝ}
    (hd : 0 ≤ d) (hx : x ≤ 1) (h : SatisfiesActiveWindowVUB ws we dmin dmax x t d) :
    SatisfiesWindowVUB ws we d x t := by
  have hdx : d * x ≤ d := mul_le_of_le_one_right hd hx
  exact ⟨h.2.1, by linarith [h.2.2]⟩

/-- At the threshold `M = -we`, `SatisfiesActiveWindowBigM` and `SatisfiesActiveWindowVUB` are
algebraically identical for all `x, t, d : ℝ`. -/
theorem satisfiesActiveWindowBigM_neg_iff_satisfiesActiveWindowVUB (ws we dmin dmax x t d : ℝ) :
    SatisfiesActiveWindowBigM ws we dmin dmax (-we) x t d ↔
      SatisfiesActiveWindowVUB ws we dmin dmax x t d := by
  simp only [satisfiesActiveWindowBigM_iff, satisfiesWindowBigM_iff, satisfiesActiveWindowVUB_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- LP relaxation tightening for active variable-duration windows: for any `x ≤ 1` and `-we ≤ M`,
`SatisfiesActiveWindowVUB` implies `SatisfiesActiveWindowBigM`. -/
theorem SatisfiesActiveWindowVUB.toBigM {ws we dmin dmax M x t d : ℝ}
    (hx : x ≤ 1) (hM : -we ≤ M) (h : SatisfiesActiveWindowVUB ws we dmin dmax x t d) :
    SatisfiesActiveWindowBigM ws we dmin dmax M x t d := by
  have hneg :=
    (satisfiesActiveWindowBigM_neg_iff_satisfiesActiveWindowVUB ws we dmin dmax x t d).mpr h
  exact ⟨hneg.1, hneg.2.mono_M hx hM⟩

/-- Projection from active Big-$M$ to active VUB on binary `x` via `(t, d) ↦ (x * t, d)`. -/
theorem SatisfiesActiveWindowBigM.mul_toVUB {ws we dmin dmax M x t d : ℝ}
    (hx : IsBinary x) (h : SatisfiesActiveWindowBigM ws we dmin dmax M x t d) :
    SatisfiesActiveWindowVUB ws we dmin dmax x (x * t) d := by
  rcases hx with rfl | rfl
  · rw [satisfiesActiveWindowBigM_zero_iff] at h
    rw [zero_mul, satisfiesActiveWindowVUB_zero_iff]
    exact ⟨rfl, h.1⟩
  · rw [satisfiesActiveWindowBigM_one_iff] at h
    rw [one_mul, satisfiesActiveWindowVUB_one_iff]
    exact h

/-- Binary existence equivalence between active VUB and active Big-$M$ formulations whenever
`-we ≤ M`. -/
theorem exists_activeWindowVUB_iff_activeWindowBigM {ws we dmin dmax M x : ℝ}
    (hx : IsBinary x) (hM : -we ≤ M) :
    (∃ t d : ℝ, SatisfiesActiveWindowVUB ws we dmin dmax x t d) ↔
      (∃ t d : ℝ, SatisfiesActiveWindowBigM ws we dmin dmax M x t d) :=
  ⟨fun ⟨t, d, h⟩ ↦ ⟨t, d, h.toBigM hx.le_one hM⟩,
   fun ⟨t, d, h⟩ ↦ ⟨x * t, d, h.mul_toVUB hx⟩⟩

/-- Nonnegative binary existence equivalence between active VUB and active Big-$M$ formulations
whenever `-we ≤ M`. -/
theorem exists_nonneg_activeWindowVUB_iff_activeWindowBigM {ws we dmin dmax M x : ℝ}
    (hx : IsBinary x) (hM : -we ≤ M) :
    (∃ t d : ℝ, 0 ≤ t ∧ SatisfiesActiveWindowVUB ws we dmin dmax x t d) ↔
      (∃ t d : ℝ, 0 ≤ t ∧ SatisfiesActiveWindowBigM ws we dmin dmax M x t d) :=
  ⟨fun ⟨t, d, ht0, h⟩ ↦ ⟨t, d, ht0, h.toBigM hx.le_one hM⟩,
   fun ⟨t, d, ht0, h⟩ ↦ ⟨x * t, d, mul_nonneg hx.nonneg ht0, h.mul_toVUB hx⟩⟩

/-- Strict LP relaxation gap for active variable-duration windows: whenever `dmin ≤ dmax` and
`-we < M`, there exist fractional `x ∈ (0, 1)`, nonnegative `t ≥ 0`, and `d` satisfying
`SatisfiesActiveWindowBigM` while violating `SatisfiesActiveWindowVUB`. -/
theorem exists_activeWindowBigM_lp_gap {ws we dmin dmax M : ℝ}
    (hd : dmin ≤ dmax) (hM : -we < M) :
    ∃ x t d : ℝ, 0 < x ∧ x < 1 ∧ 0 ≤ t ∧
      SatisfiesActiveWindowBigM ws we dmin dmax M x t d ∧
      ¬ SatisfiesActiveWindowVUB ws we dmin dmax x t d := by
  let δ : ℝ := M - (-we)
  have hδ : 0 < δ := sub_pos.mpr hM
  obtain ⟨x, hx0, hx1, h1, h2⟩ :=
    exists_strict_lp_pair (a := ws - (we - dmin)) (b := dmin - we) hδ
  let d : ℝ := dmin * x
  let t : ℝ := (we - dmin) * x + δ * (1 - x)
  have hdur : SatisfiesDurationBounds dmin dmax x d :=
    ⟨le_rfl, mul_le_mul_of_nonneg_right hd hx0.le⟩
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hws : ws * x ≤ t := by dsimp only [t]; linarith
  have hbig : t + d ≤ we + M * (1 - x) := by
    have heq : t + d = we + M * (1 - x) := by dsimp only [t, d, δ]; ring
    exact heq.le
  have hnotvub : ¬ SatisfiesActiveWindowVUB ws we dmin dmax x t d := by
    intro hvub
    have hpos : 0 < δ * (1 - x) := mul_pos hδ (sub_pos.mpr hx1)
    have htd : t + d = we * x + δ * (1 - x) := by dsimp only [t, d]; ring
    linarith [hvub.2.2]
  exact ⟨x, t, d, hx0, hx1, ht0, ⟨hdur, hws, hbig⟩, hnotvub⟩

end ActiveWindow

/-! ### Pairwise transition compatibility, sorted chain extraction, and triangle subadditivity -/

section TransitionCompatibility

variable {α : Type*}

/-- Ordered transition compatibility from observation `m` to observation `m'`: finishing `m` at
`owe m` and transitioning in time `trans m m'` arrives no later than `ows m'`. -/
def IsCompatibleOrder (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) : Prop :=
  owe m + trans m m' ≤ ows m'

lemma isCompatibleOrder_def (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsCompatibleOrder ows owe trans m m' = (owe m + trans m m' ≤ ows m') := rfl

@[simp, grind =]
lemma isCompatibleOrder_iff (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsCompatibleOrder ows owe trans m m' ↔ owe m + trans m m' ≤ ows m' := Iff.rfl

/-- Unordered pairwise transition feasibility between `m` and `m'`: at least one of the two
directed transitions `m → m'` or `m' → m` is feasible. -/
def IsPairwiseTransitionFeasible (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) : Prop :=
  IsCompatibleOrder ows owe trans m m' ∨ IsCompatibleOrder ows owe trans m' m

lemma isPairwiseTransitionFeasible_def (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsPairwiseTransitionFeasible ows owe trans m m' =
      (IsCompatibleOrder ows owe trans m m' ∨ IsCompatibleOrder ows owe trans m' m) := rfl

@[simp, grind =]
lemma isPairwiseTransitionFeasible_iff (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsPairwiseTransitionFeasible ows owe trans m m' ↔
      IsCompatibleOrder ows owe trans m m' ∨ IsCompatibleOrder ows owe trans m' m := Iff.rfl

/-- `IsPairwiseTransitionFeasible` is symmetric in `(m, m')`. -/
theorem isPairwiseTransitionFeasible_comm (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsPairwiseTransitionFeasible ows owe trans m m' ↔
      IsPairwiseTransitionFeasible ows owe trans m' m :=
  or_comm

/-- Temporally directed transition feasibility between `m` and `m'`: checks `m → m'` when
`ows m ≤ ows m'`, and `m' → m` when `ows m' < ows m`. -/
def IsTemporalOrderFeasible (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) : Prop :=
  if ows m ≤ ows m' then owe m + trans m m' ≤ ows m' else owe m' + trans m' m ≤ ows m

lemma isTemporalOrderFeasible_def (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsTemporalOrderFeasible ows owe trans m m' =
      (if ows m ≤ ows m' then owe m + trans m m' ≤ ows m' else owe m' + trans m' m ≤ ows m) := rfl

@[simp, grind =]
lemma isTemporalOrderFeasible_iff (ows owe : α → ℝ) (trans : α → α → ℝ) (m m' : α) :
    IsTemporalOrderFeasible ows owe trans m m' ↔
      if ows m ≤ ows m' then owe m + trans m m' ≤ ows m' else owe m' + trans m' m ≤ ows m :=
  Iff.rfl

/-- Triangle-subadditivity of transition times with intermediate dwell time: transitioning directly
from `a` to `c` takes no longer than transitioning `a → b`, dwelling across `[ows b, owe b]`, and
transitioning `b → c`. -/
def IsTriangleTransition (ows owe : α → ℝ) (trans : α → α → ℝ) : Prop :=
  ∀ a b c : α, trans a c ≤ trans a b + (owe b - ows b) + trans b c

lemma isTriangleTransition_def (ows owe : α → ℝ) (trans : α → α → ℝ) :
    IsTriangleTransition ows owe trans =
      (∀ a b c : α, trans a c ≤ trans a b + (owe b - ows b) + trans b c) := rfl

@[simp, grind =]
lemma isTriangleTransition_iff (ows owe : α → ℝ) (trans : α → α → ℝ) :
    IsTriangleTransition ows owe trans ↔
      ∀ a b c : α, trans a c ≤ trans a b + (owe b - ows b) + trans b c := Iff.rfl

/-- Under strict positive duration-plus-transition slack `0 < (owe m - ows m) + trans m m'`,
directed compatibility `m → m'` forces strict start-time increase `ows m < ows m'`. -/
theorem IsCompatibleOrder.start_lt {ows owe : α → ℝ} {trans : α → α → ℝ} {m m' : α}
    (hpos : 0 < (owe m - ows m) + trans m m') (h : IsCompatibleOrder ows owe trans m m') :
    ows m < ows m' := by
  rw [isCompatibleOrder_iff] at h
  linarith

/-- Temporally directed transition feasibility always implies unordered pairwise transition
feasibility. -/
theorem IsTemporalOrderFeasible.toPairwise {ows owe : α → ℝ} {trans : α → α → ℝ} {m m' : α}
    (h : IsTemporalOrderFeasible ows owe trans m m') :
    IsPairwiseTransitionFeasible ows owe trans m m' := by
  rw [isTemporalOrderFeasible_iff] at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

/-- Equality edge case under strict positivity: when `ows m = ows m'` and both directed
duration-plus-transition slacks are strictly positive, `m` and `m'` cannot be pairwise
transition-feasible. -/
theorem not_isPairwiseTransitionFeasible_of_eq_start {ows owe : α → ℝ} {trans : α → α → ℝ}
    {m m' : α}
    (hpos₁ : 0 < (owe m - ows m) + trans m m') (hpos₂ : 0 < (owe m' - ows m') + trans m' m)
    (heq : ows m = ows m') :
    ¬ IsPairwiseTransitionFeasible ows owe trans m m' := by
  rintro (h | h)
  · exact absurd heq (ne_of_lt (h.start_lt hpos₁))
  · exact absurd heq.symm (ne_of_lt (h.start_lt hpos₂))

/-- Equivalence between unordered pairwise transition feasibility and temporally directed transition
feasibility whenever every pair has strictly positive duration-plus-transition slack
`0 < (owe a - ows a) + trans a b`. -/
theorem isPairwiseTransitionFeasible_iff_isTemporalOrderFeasible {ows owe : α → ℝ}
    {trans : α → α → ℝ} {m m' : α}
    (hpos₁ : 0 < (owe m - ows m) + trans m m') (hpos₂ : 0 < (owe m' - ows m') + trans m' m) :
    IsPairwiseTransitionFeasible ows owe trans m m' ↔
      IsTemporalOrderFeasible ows owe trans m m' := by
  refine ⟨fun h ↦ ?_, IsTemporalOrderFeasible.toPairwise⟩
  rw [isTemporalOrderFeasible_iff]
  split_ifs with hle
  · rcases h with h1 | h2
    · exact h1
    · exact absurd hle (not_le.mpr (h2.start_lt hpos₂))
  · rcases h with h1 | h2
    · exact absurd (h1.start_lt hpos₁).le hle
    · exact h2

/-- Sorted chain extraction theorem: any finite set `S` whose distinct elements are pairwise
transition-feasible and have strictly positive duration-plus-transition slack can be ordered into
a duplicate-free list `L` with `L.toFinset = S`, strictly increasing start times `ows`, all-pairs
directed compatibility `IsCompatibleOrder`, and in particular consecutive directed compatibility. -/
theorem exists_sorted_chain_of_pairwiseTransitionFeasible [DecidableEq α] {S : Finset α}
    {ows owe : α → ℝ} {trans : α → α → ℝ}
    (hpos : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < (owe a - ows a) + trans a b)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsPairwiseTransitionFeasible ows owe trans a b) :
    ∃ L : List α,
      L.Nodup ∧
      L.toFinset = S ∧
      L.Pairwise (fun a b ↦ ows a < ows b) ∧
      L.Pairwise (IsCompatibleOrder ows owe trans) ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), IsCompatibleOrder ows owe trans L[i] L[i + 1] := by
  classical
  let leKey : α → α → Bool := fun a b ↦ decide (ows a ≤ ows b)
  let L : List α := S.toList.mergeSort leKey
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList leKey
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hmem : ∀ x, x ∈ L ↔ x ∈ S := fun x ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have htoFinset : L.toFinset = S := by
    ext x
    rw [List.mem_toFinset, hmem]
  have hsorted : L.Pairwise (fun a b ↦ ows a ≤ ows b) := by
    have hp := List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc ↦ by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (ows a) (ows b))
      S.toList
    exact hp.imp (by simp only [leKey, decide_eq_true_eq]; exact fun h ↦ h)
  have hcompat : L.Pairwise (IsCompatibleOrder ows owe trans) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle : ows L[i] ≤ ows L[j] := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq ↦ (ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    have hiS : L[i] ∈ S := (hmem _).mp (List.getElem_mem hi)
    have hjS : L[j] ∈ S := (hmem _).mp (List.getElem_mem hj)
    rcases hpair L[i] hiS L[j] hjS hne with h1 | h2
    · exact h1
    · have hlt : ows L[j] < ows L[i] := h2.start_lt (hpos L[j] hjS L[i] hiS hne.symm)
      exact absurd hle (not_le.mpr hlt)
  have hstrict : L.Pairwise (fun a b ↦ ows a < ows b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq ↦ (ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    have hiS : L[i] ∈ S := (hmem _).mp (List.getElem_mem hi)
    have hjS : L[j] ∈ S := (hmem _).mp (List.getElem_mem hj)
    exact ((List.pairwise_iff_getElem.mp hcompat) i j hi hj hij).start_lt
      (hpos L[i] hiS L[j] hjS hne)
  have hconsec : ∀ (i : ℕ) (hi : i + 1 < L.length),
      IsCompatibleOrder ows owe trans L[i] L[i + 1] := fun i hi ↦
    (List.pairwise_iff_getElem.mp hcompat) i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
  exact ⟨L, hnodup, htoFinset, hstrict, hcompat, hconsec⟩

/-- Transitivity of `IsCompatibleOrder` under `IsTriangleTransition`. -/
theorem IsTriangleTransition.trans {ows owe : α → ℝ} {trans : α → α → ℝ}
    (htri : IsTriangleTransition ows owe trans) {a b c : α}
    (hab : IsCompatibleOrder ows owe trans a b) (hbc : IsCompatibleOrder ows owe trans b c) :
    IsCompatibleOrder ows owe trans a c := by
  have h := htri a b c
  rw [isCompatibleOrder_iff] at hab hbc ⊢
  linarith

/-- Under `IsTriangleTransition`, consecutive directed compatibility along a list `L` implies
all-pairs directed compatibility `IsCompatibleOrder ows owe trans L[i] L[j]` for every `i < j`. -/
theorem IsTriangleTransition.getElem_compatible_of_consecutive {ows owe : α → ℝ}
    {trans : α → α → ℝ} (htri : IsTriangleTransition ows owe trans) {L : List α}
    (hconsec : ∀ (i : ℕ) (hi : i + 1 < L.length), IsCompatibleOrder ows owe trans L[i] L[i + 1])
    {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    IsCompatibleOrder ows owe trans L[i] L[j] := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hik | rfl
    · exact htri.trans (ih hik (Nat.lt_of_succ_lt hj)) (hconsec k hj)
    · exact hconsec i hj

/-- Under `IsTriangleTransition`, consecutive directed compatibility along a list `L` implies
`L.Pairwise (IsCompatibleOrder ows owe trans)`. -/
theorem IsTriangleTransition.pairwise_of_consecutive {ows owe : α → ℝ} {trans : α → α → ℝ}
    (htri : IsTriangleTransition ows owe trans) {L : List α}
    (hconsec : ∀ (i : ℕ) (hi : i + 1 < L.length), IsCompatibleOrder ows owe trans L[i] L[i + 1]) :
    L.Pairwise (IsCompatibleOrder ows owe trans) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ hj hij
  exact htri.getElem_compatible_of_consecutive hconsec hij hj

/-- Triangle-subadditive equivalence theorem: under `IsTriangleTransition` and strictly positive
duration-plus-transition slack on distinct elements of `S`, all-pairs transition feasibility on `S`
is equivalent to the existence of a duplicate-free list `L` covering `S`, sorted by `ows`, whose
consecutive elements satisfy `IsCompatibleOrder`. -/
theorem pairwiseTransitionFeasible_iff_exists_compatible_chain [DecidableEq α] {S : Finset α}
    {ows owe : α → ℝ} {trans : α → α → ℝ}
    (htri : IsTriangleTransition ows owe trans)
    (hpos : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < (owe a - ows a) + trans a b) :
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsPairwiseTransitionFeasible ows owe trans a b) ↔
      ∃ L : List α,
        L.Nodup ∧
        L.toFinset = S ∧
        L.Pairwise (fun a b ↦ ows a ≤ ows b) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), IsCompatibleOrder ows owe trans L[i] L[i + 1] := by
  constructor
  · intro hpair
    obtain ⟨L, hnodup, htoFinset, hstrict, _, hconsec⟩ :=
      exists_sorted_chain_of_pairwiseTransitionFeasible hpos hpair
    exact ⟨L, hnodup, htoFinset, hstrict.imp (fun h ↦ h.le), hconsec⟩
  · rintro ⟨L, _, htoFinset, _, hconsec⟩ a ha b hb hne
    have haL : a ∈ L := List.mem_toFinset.mp (htoFinset ▸ ha)
    have hbL : b ∈ L := List.mem_toFinset.mp (htoFinset ▸ hb)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haL
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbL
    have hij_ne : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact Or.inl (htri.getElem_compatible_of_consecutive hconsec hij hj)
    · exact Or.inr (htri.getElem_compatible_of_consecutive hconsec hji hi)

end TransitionCompatibility

/-! ### Global uniform time discretization grid -/

section GlobalTimeGrid

/-- Uniform time grid point `t₀ + k * Δ` indexed by `k : ℕ`. -/
def gridTime (t₀ Δ : ℝ) (k : ℕ) : ℝ := t₀ + (k : ℝ) * Δ

lemma gridTime_def (t₀ Δ : ℝ) (k : ℕ) : gridTime t₀ Δ k = t₀ + (k : ℝ) * Δ := rfl

@[simp, grind =]
lemma gridTime_zero (t₀ Δ : ℝ) : gridTime t₀ Δ 0 = t₀ := by
  rw [gridTime_def, Nat.cast_zero, zero_mul, add_zero]

lemma gridTime_succ (t₀ Δ : ℝ) (k : ℕ) : gridTime t₀ Δ (k + 1) = gridTime t₀ Δ k + Δ := by
  rw [gridTime_def, gridTime_def, Nat.cast_add, Nat.cast_one]; ring

lemma gridTime_add (t₀ Δ : ℝ) (j k : ℕ) :
    gridTime t₀ Δ (j + k) = gridTime t₀ Δ j + (k : ℝ) * Δ := by
  rw [gridTime_def, gridTime_def, Nat.cast_add]; ring

/-- Difference between two uniform grid points `k` and `j`. -/
theorem gridTime_sub_gridTime (t₀ Δ : ℝ) (k j : ℕ) :
    gridTime t₀ Δ k - gridTime t₀ Δ j = ((k : ℝ) - j) * Δ := by
  rw [gridTime_def, gridTime_def]; ring

/-- For a strictly positive step size `0 < Δ`, `gridTime t₀ Δ` is strictly increasing. -/
theorem gridTime_strictMono {t₀ Δ : ℝ} (hΔ : 0 < Δ) : StrictMono (gridTime t₀ Δ) :=
  fun _ _ hjk ↦ by
    rw [gridTime_def, gridTime_def]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk : (_ : ℝ) < _) hΔ]

/-- For a nonnegative step size `0 ≤ Δ`, `gridTime t₀ Δ` is monotone nondecreasing. -/
theorem gridTime_mono {t₀ Δ : ℝ} (hΔ : 0 ≤ Δ) : Monotone (gridTime t₀ Δ) :=
  fun _ _ hjk ↦ by
    rw [gridTime_def, gridTime_def]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk : (_ : ℝ) ≤ _) hΔ]

/-- Integer ceiling/floor characterization of uniform grid points lying in a time window:
for `0 < Δ`, `gridTime t₀ Δ k` satisfies `IsInTimeWindow ws we dur` if and only if
`⌈(ws - t₀) / Δ⌉ ≤ (k : ℤ) ≤ ⌊(we - dur - t₀) / Δ⌋`. -/
theorem isInTimeWindow_gridTime_iff {ws we dur t₀ Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) :
    IsInTimeWindow ws we dur (gridTime t₀ Δ k) ↔
      ⌈(ws - t₀) / Δ⌉ ≤ (k : ℤ) ∧ (k : ℤ) ≤ ⌊(we - dur - t₀) / Δ⌋ := by
  rw [isInTimeWindow_iff, gridTime_def, Int.ceil_le, Int.le_floor]
  simp only [Int.cast_natCast]
  rw [div_le_iff₀ hΔ, le_div_iff₀ hΔ]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Existence of a feasible nonnegative integer grid index `k : ℕ` for `[ws, we]` with duration
`dur` and grid step `0 < Δ`. -/
theorem exists_isInTimeWindow_gridTime_iff {ws we dur t₀ Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ k : ℕ, IsInTimeWindow ws we dur (gridTime t₀ Δ k)) ↔
      max 0 ⌈(ws - t₀) / Δ⌉ ≤ ⌊(we - dur - t₀) / Δ⌋ := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hlo, hhi⟩ := (isInTimeWindow_gridTime_iff hΔ k).mp hk
    exact (max_le (Int.natCast_nonneg k) hlo).trans hhi
  · intro hle
    let m : ℤ := max 0 ⌈(ws - t₀) / Δ⌉
    have hm0 : 0 ≤ m := le_max_left 0 _
    refine ⟨m.toNat, (isInTimeWindow_gridTime_iff hΔ m.toNat).mpr ?_⟩
    rw [Int.toNat_of_nonneg hm0]
    exact ⟨le_max_right 0 _, hle⟩

/-- When `t₀ ≤ ws` and `0 < Δ`, a feasible grid point `k : ℕ` exists if and only if
`⌈(ws - t₀) / Δ⌉ ≤ ⌊(we - dur - t₀) / Δ⌋`. -/
theorem exists_isInTimeWindow_gridTime_iff_of_le {ws we dur t₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hws : t₀ ≤ ws) :
    (∃ k : ℕ, IsInTimeWindow ws we dur (gridTime t₀ Δ k)) ↔
      ⌈(ws - t₀) / Δ⌉ ≤ ⌊(we - dur - t₀) / Δ⌋ := by
  rw [exists_isInTimeWindow_gridTime_iff hΔ]
  have hceil : (0 : ℤ) ≤ ⌈(ws - t₀) / Δ⌉ := Int.ceil_nonneg (div_nonneg (sub_nonneg.mpr hws) hΔ.le)
  rw [max_eq_right hceil]

/-- Sufficient slack condition for grid feasibility: if `0 < Δ`, `t₀ ≤ ws`, and the feasible start
interval has width at least `Δ` (`ws + dur + Δ ≤ we`), then at least one grid point `k : ℕ`
satisfies `IsInTimeWindow ws we dur (gridTime t₀ Δ k)`. -/
theorem exists_isInTimeWindow_gridTime_of_slack {ws we dur t₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hws : t₀ ≤ ws) (hslack : ws + dur + Δ ≤ we) :
    ∃ k : ℕ, IsInTimeWindow ws we dur (gridTime t₀ Δ k) := by
  rw [exists_isInTimeWindow_gridTime_iff_of_le hΔ hws, Int.le_floor]
  have hlt : (⌈(ws - t₀) / Δ⌉ : ℝ) < (ws - t₀) / Δ + 1 := Int.ceil_lt_add_one _
  have hstep : (ws - t₀) / Δ + 1 ≤ (we - dur - t₀) / Δ := by
    rw [div_add_one (ne_of_gt hΔ)]
    exact div_le_div_of_nonneg_right (by linarith) hΔ.le
  exact (hlt.trans_le hstep).le

end GlobalTimeGrid

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsInTimeWindow`, `SatisfiesWindowBigM`, and
`SatisfiesWindowVUB`, together with a concrete fractional LP relaxation gap witness at `x = 1 / 2`.
-/
theorem window_formulation_witnesses :
    IsInTimeWindow 2 10 3 5 ∧
      ¬ IsInTimeWindow 2 10 3 8 ∧
      SatisfiesWindowBigM 2 10 3 5 1 5 ∧
      ¬ SatisfiesWindowBigM 2 10 3 5 1 8 ∧
      SatisfiesWindowVUB 2 10 3 1 5 ∧
      ¬ SatisfiesWindowVUB 2 10 3 0 1 ∧
      (SatisfiesWindowBigM 2 10 3 5 (1 / 2) 5 ∧ ¬ SatisfiesWindowVUB 2 10 3 (1 / 2) 5) := by
  simp only [isInTimeWindow_iff, satisfiesWindowBigM_iff, satisfiesWindowVUB_iff]
  norm_num

/-- Positive and negative witnesses for `SatisfiesDurationBounds`, `SatisfiesActiveWindowBigM`,
and `SatisfiesActiveWindowVUB`, together with a concrete fractional LP relaxation gap witness at
`x = 1 / 2`. -/
theorem active_window_witnesses :
    SatisfiesDurationBounds 2 5 1 3 ∧
      ¬ SatisfiesDurationBounds 2 5 1 6 ∧
      SatisfiesActiveWindowBigM 2 10 2 5 5 1 5 3 ∧
      ¬ SatisfiesActiveWindowBigM 2 10 2 5 5 1 8 3 ∧
      SatisfiesActiveWindowVUB 2 10 2 5 1 5 3 ∧
      ¬ SatisfiesActiveWindowVUB 2 10 2 5 0 1 0 ∧
      (SatisfiesActiveWindowBigM 2 10 2 5 5 (1 / 2) 5 1 ∧
        ¬ SatisfiesActiveWindowVUB 2 10 2 5 (1 / 2) 5 1) := by
  simp only [satisfiesDurationBounds_iff, satisfiesActiveWindowBigM_iff,
    satisfiesWindowBigM_iff, satisfiesActiveWindowVUB_iff]
  norm_num

/-- Positive and negative witnesses on `Fin 2` for `IsCompatibleOrder`,
`IsPairwiseTransitionFeasible`, and `IsTemporalOrderFeasible`. -/
theorem transition_compatibility_witnesses :
    let ows : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 4
    let owe : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 6
    let trans : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    IsCompatibleOrder ows owe trans 0 1 ∧
      ¬ IsCompatibleOrder ows owe trans 1 0 ∧
      IsPairwiseTransitionFeasible ows owe trans 0 1 ∧
      IsTemporalOrderFeasible ows owe trans 0 1 ∧
      ¬ IsPairwiseTransitionFeasible ows owe (fun _ _ ↦ 3) 0 1 ∧
      ¬ IsTemporalOrderFeasible ows owe (fun _ _ ↦ 3) 0 1 := by
  intro ows owe trans
  simp only [isCompatibleOrder_iff, isPairwiseTransitionFeasible_iff,
    isTemporalOrderFeasible_iff, ows, owe, trans]
  norm_num

/-- Equality edge-case sharpness witness (`ows 0 = ows 1`): relaxing strict positivity to
`0 ≤ (owe a - ows a) + trans a b` breaks the equivalence between `IsPairwiseTransitionFeasible` and
`IsTemporalOrderFeasible` because tie-breaking at `ows 0 = ows 1` is asymmetric. -/
theorem equal_start_temporal_order_sharpness_witness :
    let ows : Fin 2 → ℝ := fun _ ↦ 0
    let owe : Fin 2 → ℝ := fun _ ↦ 0
    let trans : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    (∀ a, ows a ≤ owe a) ∧
      (∀ a b, 0 ≤ trans a b) ∧
      ows 0 = ows 1 ∧
      IsPairwiseTransitionFeasible ows owe trans 0 1 ∧
      ¬ IsTemporalOrderFeasible ows owe trans 0 1 := by
  intro ows owe trans
  refine ⟨fun _ ↦ le_rfl, fun i j ↦ ?_, rfl, ?_, ?_⟩
  · dsimp only [trans]; split_ifs <;> norm_num
  · rw [isPairwiseTransitionFeasible_iff]
    right
    simp [isCompatibleOrder_iff, ows, owe, trans]
  · simp [isTemporalOrderFeasible_iff, ows, owe, trans]

/-- Positive witness for `IsTriangleTransition` on `Fin 3` with unit-length windows and unit
constant transition times. -/
theorem isTriangleTransition_positive_witness :
    let ows : Fin 3 → ℝ := fun i ↦ 2 * (i.val : ℝ)
    let owe : Fin 3 → ℝ := fun i ↦ 2 * (i.val : ℝ) + 1
    let trans : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    IsTriangleTransition ows owe trans := by
  intro ows owe trans a b c
  dsimp only [ows, owe, trans]
  linarith

/-- Three-task sharpness counterexample when `IsTriangleTransition` fails: on `Fin 3` with strictly
positive window widths and strictly positive transition times, the sorted chain `[0, 1, 2]`
satisfies consecutive `IsCompatibleOrder`, yet `(0, 2)` is neither `IsCompatibleOrder` nor
`IsPairwiseTransitionFeasible`. -/
theorem non_triangle_chain_sharpness_witness :
    let ows : Fin 3 → ℝ := fun i ↦ 2 * (i.val : ℝ)
    let owe : Fin 3 → ℝ := fun i ↦ 2 * (i.val : ℝ) + 1
    let trans : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 0 ∧ j = 2 then 4 else 1
    (∀ i, ows i < owe i) ∧
      (∀ i j, 0 < trans i j) ∧
      ¬ IsTriangleTransition ows owe trans ∧
      IsCompatibleOrder ows owe trans 0 1 ∧
      IsCompatibleOrder ows owe trans 1 2 ∧
      ¬ IsCompatibleOrder ows owe trans 0 2 ∧
      ¬ IsPairwiseTransitionFeasible ows owe trans 0 2 := by
  intro ows owe trans
  refine ⟨fun i ↦ by dsimp only [ows, owe]; linarith,
    fun i j ↦ by dsimp only [trans]; split_ifs <;> norm_num, fun htri ↦ ?_, ?_⟩
  · have h012 := htri 0 1 2
    dsimp only [ows, owe, trans] at h012
    norm_num at h012
  · simp only [isPairwiseTransitionFeasible_iff, isCompatibleOrder_iff, ows, owe, trans]
    norm_num

/-- Grid discretization positive, negative, and sharpness witnesses: on the unit grid
`gridTime 0 1`, `k = 2` is feasible for `[3 / 2, 7 / 2]` with duration `1` while `k = 1` is not,
and the nonempty window `[1 / 4, 3 / 4]` with duration `0` contains no unit-grid point. -/
theorem gridTime_witnesses :
    IsInTimeWindow (3 / 2) (7 / 2) 1 (gridTime 0 1 2) ∧
      ¬ IsInTimeWindow (3 / 2) (7 / 2) 1 (gridTime 0 1 1) ∧
      (∃ t : ℝ, IsInTimeWindow (1 / 4) (3 / 4) 0 t) ∧
      ¬ (∃ k : ℕ, IsInTimeWindow (1 / 4) (3 / 4) 0 (gridTime 0 1 k)) := by
  refine ⟨by simp only [isInTimeWindow_iff, gridTime_def]; norm_num,
    by simp only [isInTimeWindow_iff, gridTime_def]; norm_num,
    (exists_isInTimeWindow_iff _ _ _).mpr (by norm_num), ?_⟩
  rintro ⟨k, hk⟩
  simp only [isInTimeWindow_iff, gridTime_def, zero_add, mul_one, add_zero] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · norm_num at hk
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
    linarith

end Witnesses

end Scheduling
