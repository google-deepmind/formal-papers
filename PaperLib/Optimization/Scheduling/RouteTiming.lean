module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Fixed-Sequence Route Timing and Prefix-Bounded Waiting-Time Minimization

Reusable optimization and scheduling theory on `Fin (m + 1)` for fixed-sequence route timing with
node time windows, waiting-time reparameterization, Abel-summation primal-dual weak duality, and
a constructive primal-dual greedy algorithm for prefix-bounded linear waiting-time minimization:

1. **Consecutive timing feasibility and time-window tightening**: given arrival lower bounds
   `arr : Fin (m + 1) → ℝ`, departure upper bounds `dep : Fin (m + 1) → ℝ`, and consecutive step
   durations `step : Fin m → ℝ`, we define `IsRouteTimeFeasible` together with forward earliest
   starts (`earliestStart`) and backward latest starts (`latestStart`), proving tightened-window
   equivalence (`isRouteTimeFeasible_iff_tightened`) and exact feasibility characterization
   (`exists_isRouteTimeFeasible_iff`).
2. **Waiting-time parameterization and cumulative bounds**: we define cumulative step durations
   `cumStep`, cumulative waiting times `cumWait`, and the explicit affine bijection
   `scheduleWaitEquiv` between waiting-time vectors `w` and start-time vectors `T`
   (`scheduleOfWait` / `waitOfSchedule`). Tightened time windows translate equivalently to
   monotone cumulative waiting-time bounds `minCumWait` and `maxCumWait` via
   `IsPrefixWaitFeasible` (`isRouteTimeFeasible_scheduleOfWait_iff`,
   `isPrefixWaitFeasible_waitOfSchedule_iff`).
3. **Primal-dual duality and greedy chain-polymatroid optimization**: via discrete Abel summation
   (`sum_mul_eq_sum_sub_mul_cumWait`), we establish LP weak duality (`dualBound_le_sum_mul`) and
   complementary-slackness optimality (`sum_mul_le_of_complementary_slackness`). We then construct
   the prefix-scanning greedy algorithm (`greedyPrefixWait`, `greedyPrefixWaitDual`,
   `greedyPrefixWaitSteps`) and prove feasibility (`isPrefixWaitFeasible_greedyPrefixWait`), exact
   total wait (`sum_greedyPrefixWait_eq`), global optimality for nonnegative linear waiting costs
   (`greedyPrefixWait_optimal`), and the unconditional `2 * (m + 1)` inner-step bound
   (`greedyPrefixWaitSteps_le`).
4. **Concrete non-vacuity and sharpness witnesses**: explicit `Fin 3` witnesses demonstrating
   strict-slack feasible route timing with non-trivial backward tightening, a non-monotone cost
   instance achieving exact optimal cost `26`, and an infeasible instance with nonempty local
   windows where `earliestStart i > latestStart i`.

## Main declarations

- **Fixed-sequence timing & tightening**: `Scheduling.IsRouteTimeFeasible`,
  `Scheduling.earliestStart`, `Scheduling.latestStart`, `Scheduling.le_earliestStart`,
  `Scheduling.earliestStart_step_le`, `Scheduling.earliestStart_le_of_feasible`,
  `Scheduling.latestStart_le`, `Scheduling.latestStart_step_le`,
  `Scheduling.le_latestStart_of_feasible`, `Scheduling.isRouteTimeFeasible_iff_tightened`,
  `Scheduling.isRouteTimeFeasible_earliestStart_of_le`,
  `Scheduling.isRouteTimeFeasible_latestStart_of_le`, `Scheduling.exists_isRouteTimeFeasible_iff`.
- **Waiting-time parameterization**: `Scheduling.cumStep`, `Scheduling.cumStep_sub_eq_sum`,
  `Scheduling.cumWait`, `Scheduling.cumWait_last`, `Scheduling.cumWait_mono`,
  `Scheduling.cumWait_sub_eq_sum`, `Scheduling.cumWait_update_add`, `Scheduling.scheduleOfWait`,
  `Scheduling.waitOfSchedule`, `Scheduling.scheduleWaitEquiv`,
  `Scheduling.scheduleOfWait_waitOfSchedule`, `Scheduling.waitOfSchedule_scheduleOfWait`,
  `Scheduling.waitOfSchedule_nonneg_iff`, `Scheduling.minCumWait`, `Scheduling.maxCumWait`,
  `Scheduling.minCumWait_mono`, `Scheduling.minCumWait_nonneg`, `Scheduling.maxCumWait_mono`,
  `Scheduling.minCumWait_le_maxCumWait_iff`, `Scheduling.IsPrefixWaitFeasible`,
  `Scheduling.isRouteTimeFeasible_scheduleOfWait_iff`,
  `Scheduling.isPrefixWaitFeasible_waitOfSchedule_iff`, `Scheduling.minCumWait_last_le_sum`.
- **Primal-dual duality & greedy optimization**: `Scheduling.dualPotentialNext`,
  `Scheduling.sum_mul_eq_sum_sub_mul_cumWait`, `Scheduling.dualBound_le_sum_mul`,
  `Scheduling.sum_mul_le_of_complementary_slackness`, `Scheduling.greedyUnsatIndices`,
  `Scheduling.greedyFillPrefix`, `Scheduling.greedyPrefixWaitState`,
  `Scheduling.greedyPrefixWait`, `Scheduling.greedyPrefixWaitDual`,
  `Scheduling.greedyPrefixWaitSteps`, `Scheduling.isPrefixWaitFeasible_greedyPrefixWait`,
  `Scheduling.sum_greedyPrefixWait_eq`, `Scheduling.greedyPrefixWait_optimal`,
  `Scheduling.greedyPrefixWaitSteps_le`.
- **Witnesses**: `Scheduling.routeTiming_feasible_witness_fin3`,
  `Scheduling.greedyPrefixWait_nonmonotone_witness_fin3`,
  `Scheduling.routeTiming_infeasible_witness_fin3`.

## References

* Claudia Bongiovanni, Nikolas Geroliminis, Mor Kaspi, *A ride time-oriented scheduling
  algorithm for dial-a-ride problems*, arXiv:2211.07347 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Scheduling

private lemma monotone_fin_of_le_succ {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) : Monotone f := by
  intro a b hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  induction k generalizing b with
  | zero =>
    have hEq : a = b := Fin.ext (by omega)
    subst hEq; exact le_rfl
  | succ k ih =>
    let j : Fin m := ⟨b.val - 1, by omega⟩
    have hj_succ : j.succ = b := Fin.ext (by simp [j]; omega)
    have ha_le : a ≤ j.castSucc := by change a.val ≤ b.val - 1; omega
    exact le_trans (ih ha_le (by simp [j]; omega)) (hj_succ ▸ hf j)

/-! ### Fixed-sequence consecutive timing and time-window tightening -/

section RouteTimeTightening

variable {m : ℕ}

/-- A start-time vector `T : Fin (m + 1) → ℝ` is feasible along a fixed route with arrival lower
bounds `arr`, departure upper bounds `dep`, and consecutive step durations `step` if consecutive
steps satisfy `T i.castSucc + step i ≤ T i.succ` and every `T i` lies in `[arr i, dep i]`. -/
def IsRouteTimeFeasible (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) : Prop :=
  (∀ i : Fin m, T i.castSucc + step i ≤ T i.succ) ∧ (∀ i, arr i ≤ T i ∧ T i ≤ dep i)

lemma isRouteTimeFeasible_def (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsRouteTimeFeasible arr dep step T =
      ((∀ i : Fin m, T i.castSucc + step i ≤ T i.succ) ∧ (∀ i, arr i ≤ T i ∧ T i ≤ dep i)) :=
  rfl

@[simp, grind =]
lemma isRouteTimeFeasible_iff (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsRouteTimeFeasible arr dep step T ↔
      (∀ i : Fin m, T i.castSucc + step i ≤ T i.succ) ∧ (∀ i, arr i ≤ T i ∧ T i ≤ dep i) :=
  Iff.rfl

/-- Forward-propagated earliest feasible start times along a fixed route, starting at `arr 0` and
updating recursively by `max (arr i.succ) (prev + step i)`. -/
def earliestStart (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.induction (arr 0) (fun i prev ↦ max (arr i.succ) (prev + step i))

lemma earliestStart_def (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    earliestStart arr step i =
      Fin.induction (arr 0) (fun j prev ↦ max (arr j.succ) (prev + step j)) i := rfl

@[simp]
lemma earliestStart_zero (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    earliestStart arr step 0 = arr 0 := Fin.induction_zero _ _

lemma earliestStart_succ (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin m) :
    earliestStart arr step i.succ =
      max (arr i.succ) (earliestStart arr step i.castSucc + step i) := Fin.induction_succ _ _ i

/-- Every arrival lower bound is dominated by `earliestStart`. -/
theorem le_earliestStart (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    arr i ≤ earliestStart arr step i := by
  cases i using Fin.cases with
  | zero => simp
  | succ j => rw [earliestStart_succ]; exact le_max_left _ _

/-- `earliestStart` satisfies every consecutive step-duration inequality. -/
theorem earliestStart_step_le (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin m) :
    earliestStart arr step i.castSucc + step i ≤ earliestStart arr step i.succ := by
  rw [earliestStart_succ]; exact le_max_right _ _

/-- Every feasible route start-time vector is pointwise bounded below by `earliestStart`. -/
theorem earliestStart_le_of_feasible {arr dep : Fin (m + 1) → ℝ} {step : Fin m → ℝ}
    {T : Fin (m + 1) → ℝ} (hT : IsRouteTimeFeasible arr dep step T) (i : Fin (m + 1)) :
    earliestStart arr step i ≤ T i := by
  induction i using Fin.induction with
  | zero => rw [earliestStart_zero]; exact (hT.2 0).1
  | succ j ih =>
    rw [earliestStart_succ]
    exact max_le (hT.2 j.succ).1 (le_trans (add_le_add_left ih (step j)) (hT.1 j))

/-- Backward-propagated latest feasible start times along a fixed route, anchored at
`dep (Fin.last m)` and updating recursively by `min (dep i.castSucc) (next - step i)`. -/
def latestStart (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.reverseInduction (dep (Fin.last m)) (fun i next ↦ min (dep i.castSucc) (next - step i))

lemma latestStart_def (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    latestStart dep step i =
      Fin.reverseInduction (dep (Fin.last m))
        (fun j next ↦ min (dep j.castSucc) (next - step j)) i := rfl

@[simp]
lemma latestStart_last (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    latestStart dep step (Fin.last m) = dep (Fin.last m) := Fin.reverseInduction_last

lemma latestStart_castSucc (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin m) :
    latestStart dep step i.castSucc =
      min (dep i.castSucc) (latestStart dep step i.succ - step i) := Fin.reverseInduction_castSucc i

/-- `latestStart` never exceeds the original departure upper bound. -/
theorem latestStart_le (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    latestStart dep step i ≤ dep i := by
  cases i using Fin.lastCases with
  | last => simp
  | cast j => rw [latestStart_castSucc]; exact min_le_left _ _

/-- `latestStart` satisfies every consecutive step-duration inequality. -/
theorem latestStart_step_le (dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin m) :
    latestStart dep step i.castSucc + step i ≤ latestStart dep step i.succ := by
  have h : latestStart dep step i.castSucc ≤ latestStart dep step i.succ - step i := by
    rw [latestStart_castSucc]; exact min_le_right _ _
  linarith

/-- Every feasible route start-time vector is pointwise bounded above by `latestStart`. -/
theorem le_latestStart_of_feasible {arr dep : Fin (m + 1) → ℝ} {step : Fin m → ℝ}
    {T : Fin (m + 1) → ℝ} (hT : IsRouteTimeFeasible arr dep step T) (i : Fin (m + 1)) :
    T i ≤ latestStart dep step i := by
  induction i using Fin.reverseInduction with
  | last => rw [latestStart_last]; exact (hT.2 (Fin.last m)).2
  | cast j ih =>
    rw [latestStart_castSucc]
    exact le_min (hT.2 j.castSucc).2 (by linarith [hT.1 j])

/-- Replacing `[arr i, dep i]` by the forward/backward tightened windows
`[earliestStart arr step i, latestStart dep step i]` preserves the feasible schedule set. -/
theorem isRouteTimeFeasible_iff_tightened (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsRouteTimeFeasible arr dep step T ↔
      (∀ i : Fin m, T i.castSucc + step i ≤ T i.succ) ∧
        (∀ i, earliestStart arr step i ≤ T i ∧ T i ≤ latestStart dep step i) := by
  constructor
  · intro hT
    exact ⟨hT.1, fun i ↦ ⟨earliestStart_le_of_feasible hT i, le_latestStart_of_feasible hT i⟩⟩
  · rintro ⟨hstep, hwin⟩
    exact ⟨hstep, fun i ↦ ⟨le_trans (le_earliestStart arr step i) (hwin i).1,
      le_trans (hwin i).2 (latestStart_le dep step i)⟩⟩

/-- When every tightened window is nonempty, `earliestStart` is a feasible route schedule. -/
theorem isRouteTimeFeasible_earliestStart_of_le {arr dep : Fin (m + 1) → ℝ} {step : Fin m → ℝ}
    (h : ∀ i, earliestStart arr step i ≤ latestStart dep step i) :
    IsRouteTimeFeasible arr dep step (earliestStart arr step) :=
  ⟨earliestStart_step_le arr step,
    fun i ↦ ⟨le_earliestStart arr step i, le_trans (h i) (latestStart_le dep step i)⟩⟩

/-- When every tightened window is nonempty, `latestStart` is a feasible route schedule. -/
theorem isRouteTimeFeasible_latestStart_of_le {arr dep : Fin (m + 1) → ℝ} {step : Fin m → ℝ}
    (h : ∀ i, earliestStart arr step i ≤ latestStart dep step i) :
    IsRouteTimeFeasible arr dep step (latestStart dep step) :=
  ⟨latestStart_step_le dep step,
    fun i ↦ ⟨le_trans (le_earliestStart arr step i) (h i), latestStart_le dep step i⟩⟩

/-- A feasible fixed-sequence route schedule exists if and only if every tightened time window
`[earliestStart arr step i, latestStart dep step i]` is nonempty. -/
theorem exists_isRouteTimeFeasible_iff (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    (∃ T, IsRouteTimeFeasible arr dep step T) ↔
      ∀ i, earliestStart arr step i ≤ latestStart dep step i := by
  constructor
  · rintro ⟨T, hT⟩ i
    exact le_trans (earliestStart_le_of_feasible hT i) (le_latestStart_of_feasible hT i)
  · intro h; exact ⟨earliestStart arr step, isRouteTimeFeasible_earliestStart_of_le h⟩

end RouteTimeTightening

/-! ### Waiting-time parameterization and cumulative waiting-time bounds -/

section WaitingParameterization

variable {m : ℕ}

/-- Cumulative step duration prior to node `i`: `∑ j : Fin m with j.1 < i.1, step j`. -/
def cumStep (step : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin m with j.val < i.val, step j

lemma cumStep_def (step : Fin m → ℝ) (i : Fin (m + 1)) :
    cumStep step i = ∑ j : Fin m with j.val < i.val, step j := rfl

@[simp]
lemma cumStep_zero (step : Fin m → ℝ) : cumStep step 0 = 0 := by simp [cumStep]

lemma cumStep_succ (step : Fin m → ℝ) (i : Fin m) :
    cumStep step i.succ = cumStep step i.castSucc + step i := by
  have hset : (Finset.univ.filter fun j : Fin m ↦ j.val < i.succ.val) =
      insert i (Finset.univ.filter fun j : Fin m ↦ j.val < i.castSucc.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [cumStep, hset, Finset.sum_insert (by simp), cumStep, add_comm]

/-- Difference of cumulative step durations between two ordered nodes `a ≤ b`. -/
theorem cumStep_sub_eq_sum (step : Fin m → ℝ) {a b : Fin (m + 1)} (hab : a ≤ b) :
    cumStep step b - cumStep step a =
      ∑ j : Fin m with a.val ≤ j.val ∧ j.val < b.val, step j := by
  have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val < b.val) =
      (Finset.univ.filter fun j : Fin m ↦ j.val < a.val) ∪
        (Finset.univ.filter fun j : Fin m ↦ a.val ≤ j.val ∧ j.val < b.val) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hab' : a.val ≤ b.val := hab; omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < a.val)
      (Finset.univ.filter fun j : Fin m ↦ a.val ≤ j.val ∧ j.val < b.val) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [cumStep, cumStep, hsub, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Cumulative waiting time through node `i`: `∑ j : Fin (m + 1) with j ≤ i, w j`. -/
def cumWait (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (m + 1) with j ≤ i, w j

lemma cumWait_def (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    cumWait w i = ∑ j : Fin (m + 1) with j ≤ i, w j := rfl

@[simp]
lemma cumWait_zero (w : Fin (m + 1) → ℝ) : cumWait w 0 = w 0 := by
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ 0) = {0} := by ext j; simp
  rw [cumWait, hset, Finset.sum_singleton]

lemma cumWait_succ (w : Fin (m + 1) → ℝ) (i : Fin m) :
    cumWait w i.succ = cumWait w i.castSucc + w i.succ := by
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ i.succ) =
      insert i.succ (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ i.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [cumWait, hset, Finset.sum_insert (by simp [Fin.le_def]), cumWait, add_comm]

/-- Cumulative waiting time at the terminal node `Fin.last m` equals the total waiting time. -/
theorem cumWait_last (w : Fin (m + 1) → ℝ) : cumWait w (Fin.last m) = ∑ j, w j := by
  have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ Fin.last m) = Finset.univ := by
    ext j; simp [Fin.le_last]
  rw [cumWait, hset]

/-- Cumulative waiting time is monotone nondecreasing when all node waits are nonnegative. -/
theorem cumWait_mono {w : Fin (m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cumWait w) :=
  monotone_fin_of_le_succ fun i ↦ by rw [cumWait_succ]; linarith [hw i.succ]

/-- Difference of cumulative waiting times between two ordered nodes `a ≤ b`. -/
theorem cumWait_sub_eq_sum (w : Fin (m + 1) → ℝ) {a b : Fin (m + 1)} (hab : a ≤ b) :
    cumWait w b - cumWait w a = ∑ j : Fin (m + 1) with a < j ∧ j ≤ b, w j := by
  have hsub : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ b) =
      (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ a) ∪
        (Finset.univ.filter fun j : Fin (m + 1) ↦ a < j ∧ j ≤ b) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hjb
      by_cases hja : j ≤ a
      · exact Or.inl hja
      · exact Or.inr ⟨lt_of_not_ge hja, hjb⟩
    · rintro (hja | ⟨_, hjb⟩)
      · exact le_trans hja hab
      · exact hjb
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ a)
      (Finset.univ.filter fun j : Fin (m + 1) ↦ a < j ∧ j ≤ b) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  rw [cumWait, cumWait, hsub, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Incrementing `w j` by `δ` shifts `cumWait w r` by `δ` for every `r ≥ j` and leaves
`cumWait w r` unchanged for `r < j`. -/
theorem cumWait_update_add (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (δ : ℝ) (r : Fin (m + 1)) :
    cumWait (Function.update w j (w j + δ)) r = cumWait w r + if j ≤ r then δ else 0 := by
  rw [cumWait, cumWait]
  have hpt : ∀ k : Fin (m + 1),
      Function.update w j (w j + δ) k = w k + if k = j then δ else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Route start-time vector reconstructed from initial reference time `t₀`, step durations `step`,
and node waiting times `w`: `T i = t₀ + cumStep step i + cumWait w i`. -/
def scheduleOfWait (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  t₀ + cumStep step i + cumWait w i

lemma scheduleOfWait_def (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    scheduleOfWait t₀ step w i = t₀ + cumStep step i + cumWait w i := rfl

@[simp, grind =]
lemma scheduleOfWait_apply (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    scheduleOfWait t₀ step w i = t₀ + cumStep step i + cumWait w i := rfl

lemma scheduleOfWait_zero (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) :
    scheduleOfWait t₀ step w 0 = t₀ + w 0 := by simp [scheduleOfWait]

lemma scheduleOfWait_succ (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin m) :
    scheduleOfWait t₀ step w i.succ =
      scheduleOfWait t₀ step w i.castSucc + step i + w i.succ := by
  simp only [scheduleOfWait, cumStep_succ, cumWait_succ]; ring

lemma scheduleOfWait_sub (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ)
    (a b : Fin (m + 1)) :
    scheduleOfWait t₀ step w b - scheduleOfWait t₀ step w a =
      (cumStep step b - cumStep step a) + (cumWait w b - cumWait w a) := by
  simp only [scheduleOfWait]; ring

/-- Node waiting-time vector extracted from a route start-time vector `T` relative to initial
reference time `t₀` and step durations `step`. -/
def waitOfSchedule (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  Fin.cases (T 0 - t₀) (fun j ↦ T j.succ - T j.castSucc - step j) i

lemma waitOfSchedule_def (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    waitOfSchedule t₀ step T i =
      Fin.cases (T 0 - t₀) (fun j ↦ T j.succ - T j.castSucc - step j) i := rfl

@[simp]
lemma waitOfSchedule_zero (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    waitOfSchedule t₀ step T 0 = T 0 - t₀ := Fin.cases_zero

@[simp]
lemma waitOfSchedule_succ (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) (i : Fin m) :
    waitOfSchedule t₀ step T i.succ = T i.succ - T i.castSucc - step i := Fin.cases_succ i

/-- Reconstructing a schedule from its extracted waiting times recovers the original schedule. -/
theorem scheduleOfWait_waitOfSchedule (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    scheduleOfWait t₀ step (waitOfSchedule t₀ step T) = T := by
  funext i
  induction i using Fin.induction with
  | zero => rw [scheduleOfWait_zero, waitOfSchedule_zero]; ring
  | succ j ih => rw [scheduleOfWait_succ, ih, waitOfSchedule_succ]; ring

/-- Extracting waiting times from a reconstructed schedule recovers the original waiting times. -/
theorem waitOfSchedule_scheduleOfWait (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) :
    waitOfSchedule t₀ step (scheduleOfWait t₀ step w) = w := by
  funext i
  cases i using Fin.cases with
  | zero => rw [waitOfSchedule_zero, scheduleOfWait_zero]; ring
  | succ j => rw [waitOfSchedule_succ, scheduleOfWait_succ]; ring

/-- The affine equivalence between waiting-time vectors and fixed-sequence route start-time
vectors anchored at initial time `t₀` with step durations `step`. -/
def scheduleWaitEquiv (t₀ : ℝ) (step : Fin m → ℝ) :
    (Fin (m + 1) → ℝ) ≃ (Fin (m + 1) → ℝ) where
  toFun := scheduleOfWait t₀ step
  invFun := waitOfSchedule t₀ step
  left_inv := waitOfSchedule_scheduleOfWait t₀ step
  right_inv := scheduleOfWait_waitOfSchedule t₀ step

@[simp]
lemma scheduleWaitEquiv_apply (t₀ : ℝ) (step : Fin m → ℝ) (w : Fin (m + 1) → ℝ) :
    scheduleWaitEquiv t₀ step w = scheduleOfWait t₀ step w := rfl

@[simp]
lemma scheduleWaitEquiv_symm_apply (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    (scheduleWaitEquiv t₀ step).symm T = waitOfSchedule t₀ step T := rfl

/-- All extracted waiting times are nonnegative if and only if `t₀ ≤ T 0` and every consecutive
step constraint holds. -/
theorem waitOfSchedule_nonneg_iff (t₀ : ℝ) (step : Fin m → ℝ) (T : Fin (m + 1) → ℝ) :
    (∀ i, 0 ≤ waitOfSchedule t₀ step T i) ↔
      t₀ ≤ T 0 ∧ ∀ i : Fin m, T i.castSucc + step i ≤ T i.succ := by
  constructor
  · intro h
    refine ⟨by linarith [show 0 ≤ T 0 - t₀ by simpa using h 0], fun i ↦ ?_⟩
    linarith [show 0 ≤ T i.succ - T i.castSucc - step i by simpa using h i.succ]
  · rintro ⟨h0, hstep⟩ i
    cases i using Fin.cases with
    | zero => rw [waitOfSchedule_zero]; linarith
    | succ j => rw [waitOfSchedule_succ]; linarith [hstep j]

/-- Minimum cumulative waiting time required by node `i` from the forward earliest start times:
`earliestStart arr step i - cumStep step i - arr 0`. -/
def minCumWait (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  earliestStart arr step i - cumStep step i - arr 0

lemma minCumWait_def (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    minCumWait arr step i = earliestStart arr step i - cumStep step i - arr 0 := rfl

@[grind =]
lemma minCumWait_apply (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    minCumWait arr step i = earliestStart arr step i - cumStep step i - arr 0 := rfl

@[simp]
lemma minCumWait_zero (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    minCumWait arr step 0 = 0 := by simp [minCumWait]

/-- The minimum cumulative waiting-time lower bound is monotone nondecreasing along the route. -/
theorem minCumWait_mono (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    Monotone (minCumWait arr step) :=
  monotone_fin_of_le_succ fun i ↦ by
    simp only [minCumWait, cumStep_succ]; linarith [earliestStart_step_le arr step i]

/-- The minimum cumulative waiting-time lower bound is everywhere nonnegative. -/
theorem minCumWait_nonneg (arr : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    0 ≤ minCumWait arr step i := by simpa using minCumWait_mono arr step (Fin.zero_le i)

/-- Maximum cumulative waiting time permitted through node `i` from the backward latest start
times: `latestStart dep step i - cumStep step i - arr 0`. -/
def maxCumWait (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  latestStart dep step i - cumStep step i - arr 0

lemma maxCumWait_def (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    maxCumWait arr dep step i = latestStart dep step i - cumStep step i - arr 0 := rfl

@[simp, grind =]
lemma maxCumWait_apply (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) (i : Fin (m + 1)) :
    maxCumWait arr dep step i = latestStart dep step i - cumStep step i - arr 0 := rfl

/-- The maximum cumulative waiting-time upper bound is monotone nondecreasing along the route. -/
theorem maxCumWait_mono (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ) :
    Monotone (maxCumWait arr dep step) :=
  monotone_fin_of_le_succ fun i ↦ by
    simp only [maxCumWait, cumStep_succ]; linarith [latestStart_step_le dep step i]

/-- Cumulative waiting-time lower bounds lie below upper bounds if and only if earliest starts lie
below latest starts. -/
theorem minCumWait_le_maxCumWait_iff (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (i : Fin (m + 1)) :
    minCumWait arr step i ≤ maxCumWait arr dep step i ↔
      earliestStart arr step i ≤ latestStart dep step i := by
  simp only [minCumWait, maxCumWait]
  constructor <;> intro h <;> linarith

/-- Prefix-bounded waiting-time feasibility: `w` is nonnegative and every cumulative prefix sum
`cumWait w i` lies in `[Δ i, Θ i]`. -/
def IsPrefixWaitFeasible (Δ Θ w : Fin (m + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, Δ i ≤ cumWait w i ∧ cumWait w i ≤ Θ i

lemma isPrefixWaitFeasible_def (Δ Θ w : Fin (m + 1) → ℝ) :
    IsPrefixWaitFeasible Δ Θ w =
      ((∀ i, 0 ≤ w i) ∧ ∀ i, Δ i ≤ cumWait w i ∧ cumWait w i ≤ Θ i) := rfl

@[simp, grind =]
lemma isPrefixWaitFeasible_iff (Δ Θ w : Fin (m + 1) → ℝ) :
    IsPrefixWaitFeasible Δ Θ w ↔
      (∀ i, 0 ≤ w i) ∧ ∀ i, Δ i ≤ cumWait w i ∧ cumWait w i ≤ Θ i := Iff.rfl

/-- A reconstructed route schedule `scheduleOfWait (arr 0) step w` is time-feasible if and only if
`w` satisfies prefix waiting-time feasibility between `minCumWait` and `maxCumWait`. -/
theorem isRouteTimeFeasible_scheduleOfWait_iff (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (w : Fin (m + 1) → ℝ) :
    IsRouteTimeFeasible arr dep step (scheduleOfWait (arr 0) step w) ↔
      IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step) w := by
  rw [isRouteTimeFeasible_iff_tightened, isPrefixWaitFeasible_iff]
  constructor
  · rintro ⟨hstep, hwin⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · cases i using Fin.cases with
      | zero =>
        have h0 := (hwin 0).1
        rw [earliestStart_zero, scheduleOfWait_zero] at h0; linarith
      | succ j =>
        have hj := hstep j; rw [scheduleOfWait_succ] at hj; linarith
    · have ⟨hlo, hhi⟩ := hwin i
      simp only [minCumWait, maxCumWait, scheduleOfWait] at hlo hhi ⊢
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hw, hcum⟩
    refine ⟨fun i ↦ by rw [scheduleOfWait_succ]; linarith [hw i.succ], fun i ↦ ?_⟩
    have ⟨hlo, hhi⟩ := hcum i
    simp only [minCumWait, maxCumWait, scheduleOfWait] at hlo hhi ⊢
    exact ⟨by linarith, by linarith⟩

/-- The waiting times extracted from a schedule `T` are prefix-wait feasible between `minCumWait`
and `maxCumWait` if and only if `T` is a feasible route schedule. -/
theorem isPrefixWaitFeasible_waitOfSchedule_iff (arr dep : Fin (m + 1) → ℝ) (step : Fin m → ℝ)
    (T : Fin (m + 1) → ℝ) :
    IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step)
      (waitOfSchedule (arr 0) step T) ↔ IsRouteTimeFeasible arr dep step T := by
  rw [← isRouteTimeFeasible_scheduleOfWait_iff, scheduleOfWait_waitOfSchedule]

/-- Every prefix-feasible waiting-time vector for a fixed route has total waiting time at least
`minCumWait arr step (Fin.last m)`. -/
theorem minCumWait_last_le_sum {arr dep : Fin (m + 1) → ℝ} {step : Fin m → ℝ}
    {w : Fin (m + 1) → ℝ}
    (hw : IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step) w) :
    minCumWait arr step (Fin.last m) ≤ ∑ i, w i := by
  rw [← cumWait_last]; exact (hw.2 (Fin.last m)).1

end WaitingParameterization

/-! ### Primal-dual weak duality and chain-polymatroid greedy optimization -/

section PrimalDualGreedy

variable {m : ℕ}

/-- Shifted dual potential `p (i + 1)` for `i < m` and `0` at the terminal index `Fin.last m`. -/
def dualPotentialNext (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if h : i.val + 1 < m + 1 then p ⟨i.val + 1, h⟩ else 0

lemma dualPotentialNext_def (p : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    dualPotentialNext p i = if h : i.val + 1 < m + 1 then p ⟨i.val + 1, h⟩ else 0 := rfl

@[simp]
lemma dualPotentialNext_castSucc (p : Fin (m + 1) → ℝ) (i : Fin m) :
    dualPotentialNext p i.castSucc = p i.succ := by
  have h : i.castSucc.val + 1 < m + 1 := by
    simp only [Fin.val_castSucc]; exact Nat.succ_lt_succ i.isLt
  simp only [dualPotentialNext, h, ↓reduceDIte]
  rfl

@[simp]
lemma dualPotentialNext_last (p : Fin (m + 1) → ℝ) :
    dualPotentialNext p (Fin.last m) = 0 := by
  simp [dualPotentialNext]

private lemma sum_sub_dualPotentialNext_ge (p : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ∑ i : Fin (m + 1) with j ≤ i, (p i - dualPotentialNext p i) = p j := by
  induction j using Fin.reverseInduction with
  | last =>
    have hset : (Finset.univ.filter fun i : Fin (m + 1) ↦ Fin.last m ≤ i) = {Fin.last m} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
    rw [hset, Finset.sum_singleton, dualPotentialNext_last, sub_zero]
  | cast k ih =>
    have hset : (Finset.univ.filter fun i : Fin (m + 1) ↦ k.castSucc ≤ i) =
        insert k.castSucc (Finset.univ.filter fun i : Fin (m + 1) ↦ k.succ ≤ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp [Fin.le_def]), ih, dualPotentialNext_castSucc]; ring

/-- Discrete Abel summation identity pairing a potential vector `p` against a waiting-time vector
`w` via first differences of `p` and cumulative prefix sums `cumWait w`. -/
theorem sum_mul_eq_sum_sub_mul_cumWait (p w : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), p j * w j =
      ∑ i : Fin (m + 1), (p i - dualPotentialNext p i) * cumWait w i := by
  calc
    ∑ j : Fin (m + 1), p j * w j
      = ∑ j : Fin (m + 1),
          (∑ i : Fin (m + 1) with j ≤ i, (p i - dualPotentialNext p i)) * w j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_sub_dualPotentialNext_ge]
    _ = ∑ j : Fin (m + 1),
          ∑ i : Fin (m + 1), if j ≤ i then (p i - dualPotentialNext p i) * w j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ i : Fin (m + 1),
          ∑ j : Fin (m + 1), if j ≤ i then (p i - dualPotentialNext p i) * w j else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin (m + 1), (p i - dualPotentialNext p i) * cumWait w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [cumWait, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring

/-- LP weak duality for prefix-bounded waiting-time minimization: any potential `p ≤ c` gives a
lower bound on `∑ j, c j * w j` over all prefix-wait feasible `w`. -/
theorem dualBound_le_sum_mul {c Δ Θ p w : Fin (m + 1) → ℝ}
    (hp : ∀ j, p j ≤ c j) (hw : IsPrefixWaitFeasible Δ Θ w) :
    ∑ i : Fin (m + 1),
      (p i - dualPotentialNext p i) * (if dualPotentialNext p i ≤ p i then Δ i else Θ i) ≤
        ∑ j : Fin (m + 1), c j * w j := by
  have hstep1 :
      ∑ i : Fin (m + 1),
        (p i - dualPotentialNext p i) * (if dualPotentialNext p i ≤ p i then Δ i else Θ i) ≤
      ∑ i : Fin (m + 1), (p i - dualPotentialNext p i) * cumWait w i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hw.2 i).1 (sub_nonneg.mpr h)
    · exact mul_le_mul_of_nonpos_left (hw.2 i).2 (sub_nonpos.mpr (le_of_not_ge h))
  have hstep2 : ∑ j : Fin (m + 1), p j * w j ≤ ∑ j : Fin (m + 1), c j * w j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hp j) (hw.1 j)
  rw [sum_mul_eq_sum_sub_mul_cumWait] at hstep2
  exact le_trans hstep1 hstep2

/-- Complementary-slackness optimality certificate for prefix-bounded waiting-time minimization. -/
theorem sum_mul_le_of_complementary_slackness {c Δ Θ p wOpt w : Fin (m + 1) → ℝ}
    (hwOpt : IsPrefixWaitFeasible Δ Θ wOpt) (hp : ∀ j, p j ≤ c j)
    (hcsW : ∀ j, 0 < wOpt j → p j = c j)
    (hcsLo : ∀ i, dualPotentialNext p i < p i → cumWait wOpt i = Δ i)
    (hcsHi : ∀ i, p i < dualPotentialNext p i → cumWait wOpt i = Θ i)
    (hw : IsPrefixWaitFeasible Δ Θ w) :
    ∑ j : Fin (m + 1), c j * wOpt j ≤ ∑ j : Fin (m + 1), c j * w j := by
  have hprimal : ∑ j : Fin (m + 1), c j * wOpt j = ∑ j : Fin (m + 1), p j * wOpt j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hwOpt.1 j) with h0 | hpos
    · simp [← h0]
    · rw [hcsW j hpos]
  have hdual :
      ∑ i : Fin (m + 1), (p i - dualPotentialNext p i) * cumWait wOpt i =
        ∑ i : Fin (m + 1),
          (p i - dualPotentialNext p i) *
            (if dualPotentialNext p i ≤ p i then Δ i else Θ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (dualPotentialNext p i) (p i) with hlt | heq | hgt
    · simp only [le_of_lt hlt, ↓reduceIte, hcsLo i hlt]
    · simp [heq]
    · simp only [not_le.mpr hgt, ↓reduceIte, hcsHi i hgt]
  rw [hprimal, sum_mul_eq_sum_sub_mul_cumWait, hdual]
  exact dualBound_le_sum_mul hp hw

/-- The finset of unsaturated indices `j ≤ i` at prefix `i`, meaning every intermediate prefix
`r ∈ [j, i]` satisfies `cumWait w r < Θ r`. -/
noncomputable def greedyUnsatIndices (Θ w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j ↦ j ≤ i ∧ ∀ r : Fin (m + 1), j ≤ r → r ≤ i → cumWait w r < Θ r

lemma greedyUnsatIndices_def (Θ w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    greedyUnsatIndices Θ w i =
      Finset.univ.filter fun j ↦ j ≤ i ∧ ∀ r : Fin (m + 1), j ≤ r → r ≤ i → cumWait w r < Θ r :=
  rfl

@[simp, grind =]
lemma mem_greedyUnsatIndices_iff (Θ w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    j ∈ greedyUnsatIndices Θ w i ↔
      j ≤ i ∧ ∀ r : Fin (m + 1), j ≤ r → r ≤ i → cumWait w r < Θ r := by
  simp [greedyUnsatIndices]

private lemma mem_greedyUnsatIndices_of_le {Θ w : Fin (m + 1) → ℝ} {i a b : Fin (m + 1)}
    (ha : a ∈ greedyUnsatIndices Θ w i) (hab : a ≤ b) (hbi : b ≤ i) :
    b ∈ greedyUnsatIndices Θ w i := by
  rw [mem_greedyUnsatIndices_iff] at ha ⊢
  exact ⟨hbi, fun r hbr hri ↦ ha.2 r (le_trans hab hbr) hri⟩

/-- Any nonempty finite set of route indices contains at least one index minimizing `c`. -/
lemma greedyBestIndex_exists {c : Fin (m + 1) → ℝ} {S : Finset (Fin (m + 1))}
    (hS : S.Nonempty) :
    (S.filter fun j ↦ ∀ k ∈ S, c j ≤ c k).Nonempty := by
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image c hS
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmin⟩⟩

/-- Inner prefix-filling loop of the greedy waiting-time algorithm at prefix `i`, running up to
`fuel` augmentations while maintaining the primal waiting vector `w`, dual potential `p`, and
cumulative step count `steps`. -/
noncomputable def greedyFillPrefix (c Δ Θ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ℕ → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × ℕ →
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × ℕ
  | 0, state => state
  | fuel + 1, (w, p, steps) =>
      let S := greedyUnsatIndices Θ w i
      if h : cumWait w i < Δ i ∧ S.Nonempty then
        let j := (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x).min' (greedyBestIndex_exists h.2)
        have hjS : j ∈ S := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
        have hji : j ≤ i := (mem_greedyUnsatIndices_iff Θ w i j).mp hjS |>.1
        let cap := (Finset.Icc j i).inf' ⟨j, Finset.left_mem_Icc.mpr hji⟩
          (fun r ↦ Θ r - cumWait w r)
        let δ := min (Δ i - cumWait w i) cap
        let w' := Function.update w j (w j + δ)
        let p' := fun k ↦ if k ∈ S then max (p k) (c j) else p k
        greedyFillPrefix c Δ Θ i fuel (w', p', steps + 1)
      else
        (w, p, steps)

/-- Prefix-scanning outer state of the greedy waiting-time algorithm through prefix `i`, returning
`(w, p, steps)` after executing `greedyFillPrefix` sequentially for `0, 1, ..., i`. -/
noncomputable def greedyPrefixWaitState (c Δ Θ : Fin (m + 1) → ℝ) :
    Fin (m + 1) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × ℕ :=
  Fin.induction
    (greedyFillPrefix c Δ Θ 0 (m + 1) (0, 0, 0))
    (fun k prev ↦ greedyFillPrefix c Δ Θ k.succ (m + 1) prev)

lemma greedyPrefixWaitState_zero (c Δ Θ : Fin (m + 1) → ℝ) :
    greedyPrefixWaitState c Δ Θ 0 = greedyFillPrefix c Δ Θ 0 (m + 1) (0, 0, 0) :=
  Fin.induction_zero _ _

lemma greedyPrefixWaitState_succ (c Δ Θ : Fin (m + 1) → ℝ) (k : Fin m) :
    greedyPrefixWaitState c Δ Θ k.succ =
      greedyFillPrefix c Δ Θ k.succ (m + 1) (greedyPrefixWaitState c Δ Θ k.castSucc) :=
  Fin.induction_succ _ _ k

/-- Constructive greedy waiting-time vector minimizing `∑ j, c j * w j` subject to
`IsPrefixWaitFeasible Δ Θ w`. -/
noncomputable def greedyPrefixWait (c Δ Θ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  (greedyPrefixWaitState c Δ Θ (Fin.last m)).1

lemma greedyPrefixWait_def (c Δ Θ : Fin (m + 1) → ℝ) :
    greedyPrefixWait c Δ Θ = (greedyPrefixWaitState c Δ Θ (Fin.last m)).1 := rfl

/-- Dual potential vector constructed alongside `greedyPrefixWait` to certify optimality via
complementary slackness. -/
noncomputable def greedyPrefixWaitDual (c Δ Θ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  (greedyPrefixWaitState c Δ Θ (Fin.last m)).2.1

lemma greedyPrefixWaitDual_def (c Δ Θ : Fin (m + 1) → ℝ) :
    greedyPrefixWaitDual c Δ Θ = (greedyPrefixWaitState c Δ Θ (Fin.last m)).2.1 := rfl

/-- Total number of inner augmentation steps performed by `greedyPrefixWait`. -/
noncomputable def greedyPrefixWaitSteps (c Δ Θ : Fin (m + 1) → ℝ) : ℕ :=
  (greedyPrefixWaitState c Δ Θ (Fin.last m)).2.2

lemma greedyPrefixWaitSteps_def (c Δ Θ : Fin (m + 1) → ℝ) :
    greedyPrefixWaitSteps c Δ Θ = (greedyPrefixWaitState c Δ Θ (Fin.last m)).2.2 := rfl

private noncomputable def unsatPrefixCount (Θ w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ i ∧ cumWait w r < Θ r).card

private lemma unsatPrefixCount_le_card (Θ w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    unsatPrefixCount Θ w i ≤ m + 1 := by
  simpa [unsatPrefixCount] using
    Finset.card_le_univ (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ i ∧ cumWait w r < Θ r)

private lemma unsatPrefixCount_zero_le_one (Θ w : Fin (m + 1) → ℝ) :
    unsatPrefixCount Θ w 0 ≤ 1 := by
  have hsub : (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ 0 ∧ cumWait w r < Θ r) ⊆ {0} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [le_antisymm hr.1 (Fin.zero_le r)]
  simpa [unsatPrefixCount] using Finset.card_le_card hsub

private lemma unsatPrefixCount_succ_le (Θ w : Fin (m + 1) → ℝ) (k : Fin m) :
    unsatPrefixCount Θ w k.succ ≤ unsatPrefixCount Θ w k.castSucc + 1 := by
  have hsub : (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ k.succ ∧ cumWait w r < Θ r) ⊆
      insert k.succ
        (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ k.castSucc ∧ cumWait w r < Θ r) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hr ⊢
    by_cases heq : r = k.succ
    · exact Or.inl heq
    · refine Or.inr ⟨?_, hr.2⟩
      have h1 : r.val ≤ k.val + 1 := hr.1
      have h2 : r.val ≠ k.val + 1 := fun h ↦ heq (Fin.ext h)
      change r.val ≤ k.val; omega
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

private lemma unsatPrefixCount_mono_update {Θ w : Fin (m + 1) → ℝ} {i j : Fin (m + 1)} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    unsatPrefixCount Θ (Function.update w j (w j + δ)) i ≤ unsatPrefixCount Θ w i := by
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  rw [cumWait_update_add] at hr
  have hnonneg : 0 ≤ if j ≤ r then δ else 0 := by split_ifs <;> linarith
  exact ⟨hr.1, by linarith [hr.2]⟩

private lemma unsatPrefixCount_lt_update {Θ w : Fin (m + 1) → ℝ} {i j r₀ : Fin (m + 1)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hr₀i : r₀ ≤ i) (hbefore : cumWait w r₀ < Θ r₀)
    (hafter : Θ r₀ ≤ cumWait (Function.update w j (w j + δ)) r₀) :
    unsatPrefixCount Θ (Function.update w j (w j + δ)) i + 1 ≤ unsatPrefixCount Θ w i := by
  set A := Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ i ∧ cumWait w r < Θ r
  set B := Finset.univ.filter fun r : Fin (m + 1) ↦
    r ≤ i ∧ cumWait (Function.update w j (w j + δ)) r < Θ r
  have hssub : B ⊂ A := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀i, hbefore⟩, by
        simp [B, not_lt.mpr hafter]⟩
    · intro r hr
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [cumWait_update_add] at hr
      have hnonneg : 0 ≤ if j ≤ r then δ else 0 := by split_ifs <;> linarith
      exact ⟨hr.1, by linarith [hr.2]⟩
  exact Finset.card_lt_card hssub

private lemma greedyFillPrefix_of_le {c Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (fuel : ℕ) {w p : Fin (m + 1) → ℝ} {steps : ℕ} (h : Δ i ≤ cumWait w i) :
    greedyFillPrefix c Δ Θ i fuel (w, p, steps) = (w, p, steps) := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [greedyFillPrefix, not_lt.mpr h]

private lemma greedyStep_progress {c Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    {w : Fin (m + 1) → ℝ} (h : cumWait w i < Δ i ∧ (greedyUnsatIndices Θ w i).Nonempty) :
    let S := greedyUnsatIndices Θ w i
    let j := (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x).min' (greedyBestIndex_exists h.2)
    have hjS : j ∈ S := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
    have hji : j ≤ i := ((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).1
    let cap := (Finset.Icc j i).inf' ⟨j, Finset.left_mem_Icc.mpr hji⟩
      (fun r ↦ Θ r - cumWait w r)
    let δ := min (Δ i - cumWait w i) cap
    let w' := Function.update w j (w j + δ)
    0 < δ ∧
      ((cumWait w' i = Δ i ∧ unsatPrefixCount Θ w' i ≤ unsatPrefixCount Θ w i) ∨
        unsatPrefixCount Θ w' i + 1 ≤ unsatPrefixCount Θ w i) := by
  intro S j hjS hji cap δ w'
  have hcap_pos : 0 < cap := by
    have hIcc : (Finset.Icc j i).Nonempty := ⟨j, Finset.left_mem_Icc.mpr hji⟩
    exact (Finset.lt_inf'_iff hIcc).mpr fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      linarith [((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).2 r hr.1 hr.2]
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr h.1) hcap_pos
  refine ⟨hδ_pos, ?_⟩
  by_cases hterm : Δ i - cumWait w i ≤ cap
  · left
    have hwi' : cumWait w' i = Δ i := by
      simp only [w', cumWait_update_add, hji, ↓reduceIte, δ, min_eq_left hterm]; ring
    exact ⟨hwi', unsatPrefixCount_mono_update (le_of_lt hδ_pos)⟩
  · right
    obtain ⟨r₀, hr₀mem, hr₀eq⟩ := Finset.exists_mem_eq_inf'
      (⟨j, Finset.left_mem_Icc.mpr hji⟩ : (Finset.Icc j i).Nonempty) (fun r ↦ Θ r - cumWait w r)
    rw [Finset.mem_Icc] at hr₀mem
    have hbefore : cumWait w r₀ < Θ r₀ :=
      ((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).2 r₀ hr₀mem.1 hr₀mem.2
    have hafter : Θ r₀ ≤ cumWait w' r₀ := by
      simp only [w', cumWait_update_add, hr₀mem.1, ↓reduceIte]
      have hδ_eq : δ = Θ r₀ - cumWait w r₀ := (min_eq_right (le_of_not_ge hterm)).trans hr₀eq
      linarith
    exact unsatPrefixCount_lt_update (le_of_lt hδ_pos) hr₀mem.2 hbefore hafter

private lemma greedyFillPrefix_steps_bound (c Δ Θ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w p : Fin (m + 1) → ℝ) (steps : ℕ),
      let res := greedyFillPrefix c Δ Θ i fuel (w, p, steps)
      res.2.2 + unsatPrefixCount Θ res.1 i ≤ steps + unsatPrefixCount Θ w i + 1 := by
  intro fuel
  induction fuel with
  | zero => intro w p steps; simp [greedyFillPrefix]
  | succ fuel ih =>
    intro w p steps
    dsimp only [greedyFillPrefix]
    split_ifs with h
    · set S := greedyUnsatIndices Θ w i
      set j := (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x).min' (greedyBestIndex_exists h.2)
      have hjS : j ∈ S := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
      have hji : j ≤ i := ((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).1
      set δ := min (Δ i - cumWait w i)
        ((Finset.Icc j i).inf' ⟨j, Finset.left_mem_Icc.mpr hji⟩ (fun r ↦ Θ r - cumWait w r))
      set w' := Function.update w j (w j + δ)
      set p' := fun k ↦ if k ∈ S then max (p k) (c j) else p k
      obtain ⟨_, hprog⟩ := greedyStep_progress (c := c) h
      rcases hprog with ⟨hwi', hcnt⟩ | hcnt
      · rw [greedyFillPrefix_of_le fuel (le_of_eq hwi'.symm)]
        have hcnt' : unsatPrefixCount Θ w' i ≤ unsatPrefixCount Θ w i := hcnt
        dsimp only; omega
      · have hcnt' : unsatPrefixCount Θ w' i + 1 ≤ unsatPrefixCount Θ w i := hcnt
        have hrec := ih w' p' (steps + 1); dsimp only at hrec ⊢; omega
    · dsimp only; omega

/-- The greedy prefix-waiting algorithm performs at most `2 * (m + 1)` inner augmentation steps,
unconditionally for all cost and bound vectors `c`, `Δ`, `Θ`. -/
theorem greedyPrefixWaitSteps_le (c Δ Θ : Fin (m + 1) → ℝ) :
    greedyPrefixWaitSteps c Δ Θ ≤ 2 * (m + 1) := by
  have hmain : ∀ i : Fin (m + 1),
      let res := greedyPrefixWaitState c Δ Θ i
      res.2.2 + unsatPrefixCount Θ res.1 i ≤ 2 * (i.val + 1) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [greedyPrefixWaitState_zero]
      have h1 := greedyFillPrefix_steps_bound c Δ Θ 0 (m + 1) 0 0 0
      have h0 := unsatPrefixCount_zero_le_one Θ (0 : Fin (m + 1) → ℝ)
      dsimp only at h1 ⊢; omega
    | succ k ih =>
      rw [greedyPrefixWaitState_succ]
      rcases hprev : greedyPrefixWaitState c Δ Θ k.castSucc with ⟨w, p, steps⟩
      rw [hprev] at ih
      have h1 := greedyFillPrefix_steps_bound c Δ Θ k.succ (m + 1) w p steps
      have h2 := unsatPrefixCount_succ_le Θ w k
      dsimp only at h1 ih ⊢
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have hlast := hmain (Fin.last m)
  dsimp only at hlast
  rw [greedyPrefixWaitSteps_def]
  simp only [Fin.val_last] at hlast
  omega

private structure GreedyPrimalInv (Δ Θ : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (w : Fin (m + 1) → ℝ) : Prop where
  supp : ∀ k, i < k → w k = 0
  nonneg : ∀ k, 0 ≤ w k
  upper : ∀ r ≤ i, cumWait w r ≤ Θ r
  lower_lt : ∀ r < i, Δ r ≤ cumWait w r
  curr_le : cumWait w i ≤ Δ i

private structure GreedyDualInv (c Δ Θ : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (w p : Fin (m + 1) → ℝ) : Prop where
  supp : ∀ k, i < k → p k = 0
  nonneg : ∀ k, 0 ≤ p k
  le_cost : ∀ k, p k ≤ c k
  cs_w : ∀ k, 0 < w k → p k = c k
  cs_drop : ∀ r : Fin m, r.succ ≤ i → p r.succ < p r.castSucc →
    cumWait w r.castSucc = Δ r.castSucc
  cs_rise : ∀ r : Fin m, r.succ ≤ i → p r.castSucc < p r.succ →
    cumWait w r.castSucc = Θ r.castSucc

private lemma dualInv_antitone_on_unsat {c Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    {w p : Fin (m + 1) → ℝ} (hd : GreedyDualInv c Δ Θ i w p)
    {a b : Fin (m + 1)} (ha : a ∈ greedyUnsatIndices Θ w i)
    (hb : b ∈ greedyUnsatIndices Θ w i) (hab : a ≤ b) :
    p b ≤ p a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact le_rfl
  | succ k ih =>
    let r : Fin m := ⟨b.val - 1, by omega⟩
    have hr_succ : r.succ = b := Fin.ext (by simp [r]; omega)
    have ha_le : a ≤ r.castSucc := by change a.val ≤ b.val - 1; omega
    have hbi : b ≤ i := ((mem_greedyUnsatIndices_iff Θ w i b).mp hb).1
    have hr_mem : r.castSucc ∈ greedyUnsatIndices Θ w i :=
      mem_greedyUnsatIndices_of_le ha ha_le (le_trans (Fin.castSucc_le_succ r) (hr_succ ▸ hbi))
    have hstep : p r.succ ≤ p r.castSucc := by
      by_contra hlt
      push Not at hlt
      have hsat := hd.cs_rise r (hr_succ ▸ hbi) hlt
      have hstrict := ((mem_greedyUnsatIndices_iff Θ w i r.castSucc).mp hr_mem).2
        r.castSucc le_rfl (le_trans (Fin.castSucc_le_succ r) (hr_succ ▸ hbi))
      linarith
    exact le_trans (hr_succ ▸ hstep) (ih hr_mem ha_le (by simp [r]; omega))

private lemma greedyStep_primal_dual {c Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    {w p : Fin (m + 1) → ℝ} (hpInv : GreedyPrimalInv Δ Θ i w)
    (hshort : cumWait w i < Δ i) (hS : (greedyUnsatIndices Θ w i).Nonempty) :
    let S := greedyUnsatIndices Θ w i
    let j := (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x).min' (greedyBestIndex_exists hS)
    have hjS : j ∈ S := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
    have hji : j ≤ i := ((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).1
    let cap := (Finset.Icc j i).inf' ⟨j, Finset.left_mem_Icc.mpr hji⟩
      (fun r ↦ Θ r - cumWait w r)
    let δ := min (Δ i - cumWait w i) cap
    let w' := Function.update w j (w j + δ)
    let p' := fun k ↦ if k ∈ S then max (p k) (c j) else p k
    GreedyPrimalInv Δ Θ i w' ∧
      (GreedyDualInv c Δ Θ i w p → GreedyDualInv c Δ Θ i w' p') := by
  intro S j hjS hji cap δ w' p'
  have hjmin : ∀ k ∈ S, c j ≤ c k :=
    (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x)
      (greedyBestIndex_exists hS))).2
  have hδ_pos : 0 < δ := (greedyStep_progress (c := c) ⟨hshort, hS⟩).1
  have hpInv' : GreedyPrimalInv Δ Θ i w' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      simp only [w', Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hji hk))]
      exact hpInv.supp k hk
    · intro k
      by_cases hkj : k = j
      · subst hkj; simp only [w', Function.update_self]; linarith [hpInv.nonneg j]
      · simp only [w', Function.update_of_ne hkj]; exact hpInv.nonneg k
    · intro r hri
      rw [cumWait_update_add]
      split_ifs with hjr
      · have hle : δ ≤ Θ r - cumWait w r :=
          le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hjr, hri⟩))
        linarith
      · rw [add_zero]; exact hpInv.upper r hri
    · intro r hri
      rw [cumWait_update_add]
      have hnonneg : 0 ≤ if j ≤ r then δ else 0 := by split_ifs <;> linarith
      linarith [hpInv.lower_lt r hri]
    · simp only [w', cumWait_update_add, hji, ↓reduceIte]
      linarith [min_le_left (Δ i - cumWait w i) cap]
  refine ⟨hpInv', fun hdInv ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk
    have hkS : k ∉ S := fun hmem ↦
      not_lt_of_ge ((mem_greedyUnsatIndices_iff Θ w i k).mp hmem).1 hk
    simp [p', hkS, hdInv.supp k hk]
  · intro k
    dsimp only [p']
    split_ifs
    · exact le_trans (hdInv.nonneg k) (le_max_left _ _)
    · exact hdInv.nonneg k
  · intro k
    dsimp only [p']
    split_ifs with hkS
    · exact max_le (hdInv.le_cost k) (hjmin k hkS)
    · exact hdInv.le_cost k
  · intro k hwk'
    by_cases hkj : k = j
    · subst hkj
      simp only [p', hjS, ↓reduceIte]
      exact max_eq_right (hdInv.le_cost j)
    · simp only [w', Function.update_of_ne hkj] at hwk'
      have hpk : p k = c k := hdInv.cs_w k hwk'
      dsimp only [p']
      split_ifs with hkS
      · rw [hpk]; exact max_eq_left (hjmin k hkS)
      · exact hpk
  · intro r hri hdrop
    have hr_le_i : r.castSucc ≤ i := le_trans (Fin.castSucc_le_succ r) hri
    by_cases h1 : r.castSucc ∈ S
    · have h2 : r.succ ∈ S := mem_greedyUnsatIndices_of_le h1 (Fin.castSucc_le_succ r) hri
      simp only [p', h1, h2, ↓reduceIte] at hdrop
      have hlt_orig : p r.succ < p r.castSucc := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (max_le_max_right (c j) hge) hdrop
      have hcj_lt : c j < p r.castSucc := by
        by_contra hge; push Not at hge
        have h1eq : max (p r.castSucc) (c j) = c j := max_eq_right hge
        linarith [le_max_right (p r.succ) (c j)]
      have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        linarith [dualInv_antitone_on_unsat hdInv hjS h1 hge, hdInv.le_cost j]
      simp only [w', cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      exact hdInv.cs_drop r hri hlt_orig
    · have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        exact h1 (mem_greedyUnsatIndices_of_le hjS hge hr_le_i)
      have hlt_orig : p r.succ < p r.castSucc := by
        simp only [p', h1, ↓reduceIte] at hdrop
        split_ifs at hdrop with h2
        · exact lt_of_le_of_lt (le_max_left _ _) hdrop
        · exact hdrop
      simp only [w', cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      exact hdInv.cs_drop r hri hlt_orig
  · intro r hri hrise
    have hr_le_i : r.castSucc ≤ i := le_trans (Fin.castSucc_le_succ r) hri
    by_cases h1 : r.castSucc ∈ S
    · have h2 : r.succ ∈ S := mem_greedyUnsatIndices_of_le h1 (Fin.castSucc_le_succ r) hri
      simp only [p', h1, h2, ↓reduceIte] at hrise
      have hanti := dualInv_antitone_on_unsat hdInv h1 h2 (Fin.castSucc_le_succ r)
      exact absurd hrise (not_lt_of_ge (max_le_max_right (c j) hanti))
    · have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        exact h1 (mem_greedyUnsatIndices_of_le hjS hge hr_le_i)
      simp only [w', cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      by_cases h2 : r.succ ∈ S
      · have hnot : ¬ ∀ t : Fin (m + 1), r.castSucc ≤ t → t ≤ i → cumWait w t < Θ t :=
          fun hall ↦ h1 ((mem_greedyUnsatIndices_iff Θ w i r.castSucc).mpr ⟨hr_le_i, hall⟩)
        push Not at hnot
        obtain ⟨t, hrt, hti, htsat⟩ := hnot
        have hteq : t = r.castSucc := by
          by_contra hne
          have hsucc_le : r.succ ≤ t := by
            have h1' : r.val ≤ t.val := hrt
            have h2' : t.val ≠ r.val := fun h ↦ hne (Fin.ext h)
            change r.val + 1 ≤ t.val; omega
          linarith [((mem_greedyUnsatIndices_iff Θ w i r.succ).mp h2).2 t hsucc_le hti]
        subst hteq
        exact le_antisymm (hpInv.upper r.castSucc hr_le_i) htsat
      · simp only [p', h1, h2, ↓reduceIte] at hrise
        exact hdInv.cs_rise r hri hrise

private lemma greedyFillPrefix_inv {c Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hΔΘi : Δ i ≤ Θ i) :
    ∀ (fuel : ℕ) (w p : Fin (m + 1) → ℝ) (steps : ℕ),
      GreedyPrimalInv Δ Θ i w →
      unsatPrefixCount Θ w i ≤ fuel →
      let res := greedyFillPrefix c Δ Θ i fuel (w, p, steps)
      GreedyPrimalInv Δ Θ i res.1 ∧ cumWait res.1 i = Δ i ∧
        (GreedyDualInv c Δ Θ i w p → GreedyDualInv c Δ Θ i res.1 res.2.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w p steps hpInv hcnt
    have hzero : unsatPrefixCount Θ w i = 0 := Nat.le_zero.mp hcnt
    have hge : Θ i ≤ cumWait w i := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < unsatPrefixCount Θ w i := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩
      omega
    exact ⟨hpInv, le_antisymm hpInv.curr_le (le_trans hΔΘi hge), id⟩
  | succ fuel ih =>
    intro w p steps hpInv hcnt
    dsimp only [greedyFillPrefix]
    split_ifs with h
    · set S := greedyUnsatIndices Θ w i
      set j := (S.filter fun k ↦ ∀ x ∈ S, c k ≤ c x).min' (greedyBestIndex_exists h.2)
      have hjS : j ∈ S := Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
      have hji : j ≤ i := ((mem_greedyUnsatIndices_iff Θ w i j).mp hjS).1
      set δ := min (Δ i - cumWait w i)
        ((Finset.Icc j i).inf' ⟨j, Finset.left_mem_Icc.mpr hji⟩ (fun r ↦ Θ r - cumWait w r))
      set w' := Function.update w j (w j + δ)
      set p' := fun k ↦ if k ∈ S then max (p k) (c j) else p k
      obtain ⟨hpInv', hdStep⟩ := greedyStep_primal_dual (c := c) (p := p) hpInv h.1 h.2
      obtain ⟨_, hprog⟩ := greedyStep_progress (c := c) h
      rcases hprog with ⟨hwi', _⟩ | hcnt_lt
      · rw [greedyFillPrefix_of_le fuel (le_of_eq hwi'.symm)]
        exact ⟨hpInv', hwi', hdStep⟩
      · have hcnt_lt' : unsatPrefixCount Θ w' i + 1 ≤ unsatPrefixCount Θ w i := hcnt_lt
        obtain ⟨hpOut, hEqOut, hdOut⟩ := ih w' p' (steps + 1) hpInv' (by omega)
        exact ⟨hpOut, hEqOut, fun hd ↦ hdOut (hdStep hd)⟩
    · have hge : Δ i ≤ cumWait w i := by
        by_contra hlt; push Not at hlt
        have hiS : i ∈ greedyUnsatIndices Θ w i := (mem_greedyUnsatIndices_iff Θ w i i).mpr
          ⟨le_rfl, fun r h1 h2 ↦ by
            have heq : r = i := le_antisymm h2 h1
            subst heq; exact lt_of_lt_of_le hlt hΔΘi⟩
        exact h ⟨hlt, ⟨i, hiS⟩⟩
      exact ⟨hpInv, le_antisymm hpInv.curr_le hge, id⟩

private lemma greedyPrefixWaitState_inv {c Δ Θ : Fin (m + 1) → ℝ}
    (hΔ_mono : Monotone Δ) (hΔ0 : 0 ≤ Δ 0) (hΔΘ : ∀ i, Δ i ≤ Θ i) :
    ∀ i : Fin (m + 1),
      let res := greedyPrefixWaitState c Δ Θ i
      GreedyPrimalInv Δ Θ i res.1 ∧ cumWait res.1 i = Δ i ∧
        ((∀ j, 0 ≤ c j) → GreedyDualInv c Δ Θ i res.1 res.2.1) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [greedyPrefixWaitState_zero]
    have hp0 : GreedyPrimalInv Δ Θ 0 (0 : Fin (m + 1) → ℝ) :=
      ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl,
        fun r hr ↦ by rw [le_antisymm hr (Fin.zero_le r)]; simpa using le_trans hΔ0 (hΔΘ 0),
        fun r hr ↦ absurd hr (not_lt_of_ge (Fin.zero_le r)), by simpa using hΔ0⟩
    obtain ⟨hpOut, hEqOut, hdOut⟩ :=
      greedyFillPrefix_inv (c := c) (hΔΘ 0) (m + 1) 0 0 0 hp0 (unsatPrefixCount_le_card Θ 0 0)
    refine ⟨hpOut, hEqOut, fun hc ↦ hdOut ?_⟩
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl, hc, fun _ h ↦ absurd h (lt_irrefl _),
      fun r hr ↦ absurd hr (not_le.mpr (Fin.succ_pos r)),
      fun r hr ↦ absurd hr (not_le.mpr (Fin.succ_pos r))⟩
  | succ k ih =>
    rw [greedyPrefixWaitState_succ]
    rcases hprev : greedyPrefixWaitState c Δ Θ k.castSucc with ⟨w, p, steps⟩
    rw [hprev] at ih
    dsimp only at ih
    obtain ⟨hpPrev, hEqPrev, hdPrev⟩ := ih
    have hlt_k : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have hcum_succ : cumWait w k.succ = Δ k.castSucc := by
      rw [cumWait_succ, hEqPrev, hpPrev.supp k.succ hlt_k, add_zero]
    have hpLift : GreedyPrimalInv Δ Θ k.succ w := by
      refine ⟨fun j hj ↦ hpPrev.supp j (lt_trans hlt_k hj), hpPrev.nonneg, ?_, ?_, ?_⟩
      · intro r hr
        by_cases heq : r = k.succ
        · subst heq; rw [hcum_succ]
          exact le_trans (hΔ_mono (Fin.castSucc_le_succ k)) (hΔΘ k.succ)
        · have h1 : r.val ≤ k.val + 1 := hr
          have h2 : r.val ≠ k.val + 1 := fun h ↦ heq (Fin.ext h)
          exact hpPrev.upper r (show r.val ≤ k.val by omega)
      · intro r hr
        by_cases heq : r = k.castSucc
        · subst heq; exact le_of_eq hEqPrev.symm
        · have h1 : r.val < k.val + 1 := hr
          have h2 : r.val ≠ k.val := fun h ↦ heq (Fin.ext h)
          exact hpPrev.lower_lt r (show r.val < k.val by omega)
      · rw [hcum_succ]; exact hΔ_mono (Fin.castSucc_le_succ k)
    obtain ⟨hpOut, hEqOut, hdOut⟩ :=
      greedyFillPrefix_inv (c := c) (hΔΘ k.succ) (m + 1) w p steps hpLift
        (unsatPrefixCount_le_card Θ w k.succ)
    refine ⟨hpOut, hEqOut, fun hc ↦ hdOut ?_⟩
    have hd := hdPrev hc
    refine ⟨fun j hj ↦ hd.supp j (lt_trans hlt_k hj),
      hd.nonneg, hd.le_cost, hd.cs_w, ?_, ?_⟩
    · intro r hr hdrop
      by_cases heq : r = k
      · subst heq; exact hEqPrev
      · have h1 : r.val + 1 ≤ k.val + 1 := hr
        have h2 : r.val ≠ k.val := fun h ↦ heq (Fin.ext h)
        exact hd.cs_drop r (show r.val + 1 ≤ k.val by omega) hdrop
    · intro r hr hrise
      by_cases heq : r = k
      · rw [heq] at hrise
        have hzero : p k.succ = 0 := hd.supp k.succ hlt_k
        linarith [hd.nonneg k.castSucc]
      · have h1 : r.val + 1 ≤ k.val + 1 := hr
        have h2 : r.val ≠ k.val := fun h ↦ heq (Fin.ext h)
        exact hd.cs_rise r (show r.val + 1 ≤ k.val by omega) hrise

/-- Under monotone prefix lower bounds `Δ` with `0 ≤ Δ 0` and `Δ ≤ Θ`, the greedy waiting-time
vector `greedyPrefixWait c Δ Θ` is prefix-wait feasible. -/
theorem isPrefixWaitFeasible_greedyPrefixWait {c Δ Θ : Fin (m + 1) → ℝ}
    (hΔ_mono : Monotone Δ) (hΔ0 : 0 ≤ Δ 0) (hΔΘ : ∀ i, Δ i ≤ Θ i) :
    IsPrefixWaitFeasible Δ Θ (greedyPrefixWait c Δ Θ) := by
  obtain ⟨hp, hEq, _⟩ := greedyPrefixWaitState_inv (c := c) hΔ_mono hΔ0 hΔΘ (Fin.last m)
  refine ⟨hp.nonneg, fun i ↦ ⟨?_, hp.upper i (Fin.le_last i)⟩⟩
  by_cases hlast : i = Fin.last m
  · subst hlast; exact le_of_eq hEq.symm
  · exact hp.lower_lt i (lt_of_le_of_ne (Fin.le_last i) hlast)

/-- Under monotone prefix lower bounds `Δ` with `0 ≤ Δ 0` and `Δ ≤ Θ`, the total waiting time of
`greedyPrefixWait c Δ Θ` equals the terminal lower bound `Δ (Fin.last m)`. -/
theorem sum_greedyPrefixWait_eq {c Δ Θ : Fin (m + 1) → ℝ}
    (hΔ_mono : Monotone Δ) (hΔ0 : 0 ≤ Δ 0) (hΔΘ : ∀ i, Δ i ≤ Θ i) :
    ∑ j : Fin (m + 1), greedyPrefixWait c Δ Θ j = Δ (Fin.last m) := by
  obtain ⟨_, hEq, _⟩ := greedyPrefixWaitState_inv (c := c) hΔ_mono hΔ0 hΔΘ (Fin.last m)
  rw [← cumWait_last]; exact hEq

/-- Global optimality of `greedyPrefixWait c Δ Θ`: for nonnegative costs `c` and monotone lower
bounds `Δ` with `0 ≤ Δ 0` and `Δ ≤ Θ`, `greedyPrefixWait c Δ Θ` minimizes `∑ j, c j * w j` over
all prefix-wait feasible `w`. -/
theorem greedyPrefixWait_optimal {c Δ Θ : Fin (m + 1) → ℝ}
    (hΔ_mono : Monotone Δ) (hΔ0 : 0 ≤ Δ 0) (hΔΘ : ∀ i, Δ i ≤ Θ i)
    (hc : ∀ j, 0 ≤ c j) {w : Fin (m + 1) → ℝ} (hw : IsPrefixWaitFeasible Δ Θ w) :
    ∑ j : Fin (m + 1), c j * greedyPrefixWait c Δ Θ j ≤ ∑ j : Fin (m + 1), c j * w j := by
  obtain ⟨_, hEq, hdFun⟩ := greedyPrefixWaitState_inv (c := c) hΔ_mono hΔ0 hΔΘ (Fin.last m)
  have hd := hdFun hc
  have hfeas := isPrefixWaitFeasible_greedyPrefixWait (c := c) hΔ_mono hΔ0 hΔΘ
  refine sum_mul_le_of_complementary_slackness hfeas hd.le_cost hd.cs_w ?_ ?_ hw
  · intro i hlt
    cases i using Fin.lastCases with
    | last => exact hEq
    | cast r => rw [dualPotentialNext_castSucc] at hlt; exact hd.cs_drop r (Fin.le_last r.succ) hlt
  · intro i hlt
    cases i using Fin.lastCases with
    | last => rw [dualPotentialNext_last] at hlt; linarith [hd.nonneg (Fin.last m)]
    | cast r => rw [dualPotentialNext_castSucc] at hlt; exact hd.cs_rise r (Fin.le_last r.succ) hlt

end PrimalDualGreedy

/-! ### Concrete `Fin 3` non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

/-- Non-degenerate `Fin 3` route timing instance with strictly positive steps, nontrivial backward
tightening (`latestStart 0 = 4 < 5 = dep 0`), strict slack at every node, strictly positive
`minCumWait`, and optimal greedy schedule of cost `6`. -/
theorem routeTiming_feasible_witness_fin3 :
    let arr : Fin 3 → ℝ := ![1, 4, 11]
    let dep : Fin 3 → ℝ := ![5, 6, 16]
    let step : Fin 2 → ℝ := ![2, 4]
    let c : Fin 3 → ℝ := ![5, 1, 3]
    let wOpt := greedyPrefixWait c (minCumWait arr step) (maxCumWait arr dep step)
    (∀ i, 0 < step i) ∧
    (∀ i, earliestStart arr step i < latestStart dep step i) ∧
    latestStart dep step 0 < dep 0 ∧
    0 < minCumWait arr step (Fin.last 2) ∧
    IsRouteTimeFeasible arr dep step (scheduleOfWait (arr 0) step wOpt) ∧
    ∑ j : Fin 3, c j * wOpt j = 6 ∧
    (∀ w, IsRouteTimeFeasible arr dep step (scheduleOfWait (arr 0) step w) →
      6 ≤ ∑ j : Fin 3, c j * w j) := by
  intro arr dep step c wOpt
  have hes0 : earliestStart arr step 0 = 1 := by simp [arr]
  have hes1 : earliestStart arr step 1 = 4 := by
    change earliestStart arr step (0 : Fin 2).succ = 4
    rw [earliestStart_succ, show (0 : Fin 2).castSucc = 0 from rfl, hes0]; norm_num [arr, step]
  have hes2 : earliestStart arr step 2 = 11 := by
    change earliestStart arr step (1 : Fin 2).succ = 11
    rw [earliestStart_succ, show (1 : Fin 2).castSucc = 1 from rfl, hes1]; norm_num [arr, step]
  have hls2 : latestStart dep step 2 = 16 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, latestStart_last]; norm_num [dep]
  have hls1 : latestStart dep step 1 = 6 := by
    change latestStart dep step (1 : Fin 2).castSucc = 6
    rw [latestStart_castSucc, show (1 : Fin 2).succ = 2 from rfl, hls2]; norm_num [dep, step]
  have hls0 : latestStart dep step 0 = 4 := by
    change latestStart dep step (0 : Fin 2).castSucc = 4
    rw [latestStart_castSucc, show (0 : Fin 2).succ = 1 from rfl, hls1]; norm_num [dep, step]
  have hcs0 : cumStep step 0 = 0 := cumStep_zero step
  have hcs1 : cumStep step 1 = 2 := by
    change cumStep step (0 : Fin 2).succ = 2
    rw [cumStep_succ, show (0 : Fin 2).castSucc = 0 from rfl, hcs0]; norm_num [step]
  have hcs2 : cumStep step 2 = 6 := by
    change cumStep step (1 : Fin 2).succ = 6
    rw [cumStep_succ, show (1 : Fin 2).castSucc = 1 from rfl, hcs1]; norm_num [step]
  have hmin0 : minCumWait arr step 0 = 0 := minCumWait_zero arr step
  have hmin1 : minCumWait arr step 1 = 1 := by rw [minCumWait_apply, hes1, hcs1]; norm_num [arr]
  have hmin2 : minCumWait arr step 2 = 4 := by rw [minCumWait_apply, hes2, hcs2]; norm_num [arr]
  have hmax0 : maxCumWait arr dep step 0 = 3 := by rw [maxCumWait_apply, hls0, hcs0]; norm_num [arr]
  have hmax1 : maxCumWait arr dep step 1 = 3 := by rw [maxCumWait_apply, hls1, hcs1]; norm_num [arr]
  have hmax2 : maxCumWait arr dep step 2 = 9 := by rw [maxCumWait_apply, hls2, hcs2]; norm_num [arr]
  have hle : ∀ i : Fin 3, minCumWait arr step i ≤ maxCumWait arr dep step i := by
    intro i; fin_cases i
    · change minCumWait arr step 0 ≤ maxCumWait arr dep step 0; linarith
    · change minCumWait arr step 1 ≤ maxCumWait arr dep step 1; linarith
    · change minCumWait arr step 2 ≤ maxCumWait arr dep step 2; linarith
  have hfeasW : IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step) wOpt :=
    isPrefixWaitFeasible_greedyPrefixWait (minCumWait_mono arr step) (by rw [hmin0]) hle
  have hfeasT : IsRouteTimeFeasible arr dep step (scheduleOfWait (arr 0) step wOpt) :=
    (isRouteTimeFeasible_scheduleOfWait_iff arr dep step wOpt).mpr hfeasW
  have hc_nonneg : ∀ j : Fin 3, 0 ≤ c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hw0_feas :
      IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step) ![0, 3, 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    fin_cases i
    · change minCumWait arr step 0 ≤ cumWait ![0, 3, 1] 0 ∧
        cumWait ![0, 3, 1] 0 ≤ maxCumWait arr dep step 0
      rw [cumWait_zero, hmin0, hmax0]; norm_num
    · change minCumWait arr step 1 ≤ cumWait ![0, 3, 1] (0 : Fin 2).succ ∧
        cumWait ![0, 3, 1] (0 : Fin 2).succ ≤ maxCumWait arr dep step 1
      rw [cumWait_succ, show (0 : Fin 2).castSucc = 0 from rfl, cumWait_zero, hmin1, hmax1]
      norm_num
    · change minCumWait arr step 2 ≤ cumWait ![0, 3, 1] (Fin.last 2) ∧
        cumWait ![0, 3, 1] (Fin.last 2) ≤ maxCumWait arr dep step 2
      rw [cumWait_last, Fin.sum_univ_three, hmin2, hmax2]; norm_num
  have hup : ∑ j : Fin 3, c j * wOpt j ≤ 6 := by
    have hopt := greedyPrefixWait_optimal (minCumWait_mono arr step)
      (by rw [hmin0]) hle hc_nonneg hw0_feas
    have hval : ∑ j : Fin 3, c j * (![0, 3, 1] : Fin 3 → ℝ) j = 6 := by
      rw [Fin.sum_univ_three]; norm_num [c]
    linarith
  have hlo : ∀ w, IsPrefixWaitFeasible (minCumWait arr step) (maxCumWait arr dep step) w →
      6 ≤ ∑ j : Fin 3, c j * w j := by
    intro w hw
    have hp : ∀ j : Fin 3, (![1, 1, 3] : Fin 3 → ℝ) j ≤ c j :=
      fun j ↦ by fin_cases j <;> norm_num [c]
    have hdual := dualBound_le_sum_mul hp hw
    rw [Fin.sum_univ_three] at hdual
    have hd0 : dualPotentialNext (![1, 1, 3] : Fin 3 → ℝ) 0 = 1 :=
      dualPotentialNext_castSucc _ (0 : Fin 2)
    have hd1 : dualPotentialNext (![1, 1, 3] : Fin 3 → ℝ) 1 = 3 :=
      dualPotentialNext_castSucc _ (1 : Fin 2)
    have hd2 : dualPotentialNext (![1, 1, 3] : Fin 3 → ℝ) 2 = 0 := dualPotentialNext_last _
    rw [hd0, hd1, hd2, hmin0, hmax1, hmin2] at hdual
    norm_num at hdual
    linarith
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [step], ?_,
    by rw [hls0]; norm_num [dep], by change 0 < minCumWait arr step 2; linarith,
    hfeasT, le_antisymm hup (hlo wOpt hfeasW),
    fun w hw ↦ hlo w ((isRouteTimeFeasible_scheduleOfWait_iff arr dep step w).mp hw)⟩
  intro i; fin_cases i
  · change earliestStart arr step 0 < latestStart dep step 0; linarith
  · change earliestStart arr step 1 < latestStart dep step 1; linarith
  · change earliestStart arr step 2 < latestStart dep step 2; linarith

/-- Non-monotone cost witness on `Fin 3` (`c = ![5, 1, 3]`, `Δ = ![2, 2, 10]`, `Θ = ![4, 6, 10]`):
`greedyPrefixWait` uniquely equals `![2, 4, 4]` and achieves the exact optimal cost `26`. -/
theorem greedyPrefixWait_nonmonotone_witness_fin3 :
    let c : Fin 3 → ℝ := ![5, 1, 3]
    let Δ : Fin 3 → ℝ := ![2, 2, 10]
    let Θ : Fin 3 → ℝ := ![4, 6, 10]
    IsPrefixWaitFeasible Δ Θ (greedyPrefixWait c Δ Θ) ∧
    greedyPrefixWait c Δ Θ = ![2, 4, 4] ∧
    ∑ j : Fin 3, c j * greedyPrefixWait c Δ Θ j = 26 ∧
    (∀ w, IsPrefixWaitFeasible Δ Θ w → 26 ≤ ∑ j : Fin 3, c j * w j) := by
  intro c Δ Θ
  have hΔ_mono : Monotone Δ := monotone_fin_of_le_succ fun i ↦ by fin_cases i <;> norm_num [Δ]
  have hΔ0 : 0 ≤ Δ 0 := by norm_num [Δ]
  have hΔΘ : ∀ i : Fin 3, Δ i ≤ Θ i := fun i ↦ by fin_cases i <;> norm_num [Δ, Θ]
  have hc : ∀ j : Fin 3, 0 ≤ c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hfeas := isPrefixWaitFeasible_greedyPrefixWait (c := c) hΔ_mono hΔ0 hΔΘ
  have hw0_feas : IsPrefixWaitFeasible Δ Θ ![2, 4, 4] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, cumWait_zero]; norm_num [Δ, Θ]
    · change Δ 1 ≤ cumWait ![2, 4, 4] (0 : Fin 2).succ ∧
        cumWait ![2, 4, 4] (0 : Fin 2).succ ≤ Θ 1
      rw [cumWait_succ, show (0 : Fin 2).castSucc = 0 from rfl, cumWait_zero]; norm_num [Δ, Θ]
    · change Δ 2 ≤ cumWait ![2, 4, 4] (Fin.last 2) ∧
        cumWait ![2, 4, 4] (Fin.last 2) ≤ Θ 2
      rw [cumWait_last, Fin.sum_univ_three]; norm_num [Δ, Θ]
  have hup : ∑ j : Fin 3, c j * greedyPrefixWait c Δ Θ j ≤ 26 := by
    have hopt := greedyPrefixWait_optimal hΔ_mono hΔ0 hΔΘ hc hw0_feas
    have hval : ∑ j : Fin 3, c j * (![2, 4, 4] : Fin 3 → ℝ) j = 26 := by
      rw [Fin.sum_univ_three]; norm_num [c]
    linarith
  have hlo : ∀ w, IsPrefixWaitFeasible Δ Θ w → 26 ≤ ∑ j : Fin 3, c j * w j := by
    intro w hw
    have hp : ∀ j : Fin 3, (![5, 1, 3] : Fin 3 → ℝ) j ≤ c j := fun _ ↦ le_rfl
    have hdual := dualBound_le_sum_mul hp hw
    rw [Fin.sum_univ_three] at hdual
    have hd0 : dualPotentialNext (![5, 1, 3] : Fin 3 → ℝ) 0 = 1 :=
      dualPotentialNext_castSucc _ (0 : Fin 2)
    have hd1 : dualPotentialNext (![5, 1, 3] : Fin 3 → ℝ) 1 = 3 :=
      dualPotentialNext_castSucc _ (1 : Fin 2)
    have hd2 : dualPotentialNext (![5, 1, 3] : Fin 3 → ℝ) 2 = 0 := dualPotentialNext_last _
    rw [hd0, hd1, hd2] at hdual
    norm_num [Δ, Θ] at hdual
    linarith
  have hcost : ∑ j : Fin 3, c j * greedyPrefixWait c Δ Θ j = 26 := le_antisymm hup (hlo _ hfeas)
  have huniq : greedyPrefixWait c Δ Θ = ![2, 4, 4] := by
    set w := greedyPrefixWait c Δ Θ
    have h0 : 2 ≤ w 0 := by simpa [Δ, cumWait_zero] using (hfeas.2 0).1
    have h1 : w 0 + w 1 ≤ 6 := by
      have h := (hfeas.2 (0 : Fin 2).succ).2
      rw [cumWait_succ, show (0 : Fin 2).castSucc = 0 from rfl, cumWait_zero] at h
      simpa [Θ] using h
    have h2 : 10 ≤ w 0 + w 1 + w 2 := by
      have h := (hfeas.2 (Fin.last 2)).1
      rw [cumWait_last, Fin.sum_univ_three] at h
      simpa [Δ] using h
    have hsum : 5 * w 0 + 1 * w 1 + 3 * w 2 = 26 := by
      rw [Fin.sum_univ_three] at hcost; simpa [c] using hcost
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith
  exact ⟨hfeas, huniq, hcost, hlo⟩

/-- Negative feasibility witness on `Fin 3`: every local time window `[arr i, dep i]` is nonempty
(`arr i < dep i`), yet consecutive steps force `earliestStart 1 > latestStart 1` and
`earliestStart 2 > latestStart 2`, ruling out any feasible route schedule. -/
theorem routeTiming_infeasible_witness_fin3 :
    let arr : Fin 3 → ℝ := ![0, 4, 6]
    let dep : Fin 3 → ℝ := ![3, 6, 7]
    let step : Fin 2 → ℝ := ![3, 4]
    (∀ i, arr i < dep i) ∧
    latestStart dep step 1 < earliestStart arr step 1 ∧
    latestStart dep step 2 < earliestStart arr step 2 ∧
    ¬ ∃ T, IsRouteTimeFeasible arr dep step T := by
  intro arr dep step
  have hes0 : earliestStart arr step 0 = 0 := by simp [arr]
  have hes1 : earliestStart arr step 1 = 4 := by
    change earliestStart arr step (0 : Fin 2).succ = 4
    rw [earliestStart_succ, show (0 : Fin 2).castSucc = 0 from rfl, hes0]; norm_num [arr, step]
  have hes2 : earliestStart arr step 2 = 8 := by
    change earliestStart arr step (1 : Fin 2).succ = 8
    rw [earliestStart_succ, show (1 : Fin 2).castSucc = 1 from rfl, hes1]; norm_num [arr, step]
  have hls2 : latestStart dep step 2 = 7 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, latestStart_last]; norm_num [dep]
  have hls1 : latestStart dep step 1 = 3 := by
    change latestStart dep step (1 : Fin 2).castSucc = 3
    rw [latestStart_castSucc, show (1 : Fin 2).succ = 2 from rfl, hls2]; norm_num [dep, step]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [arr, dep], by linarith, by linarith, ?_⟩
  rw [exists_isRouteTimeFeasible_iff]
  intro h; linarith [h 2]

end ConcreteWitnesses

end Scheduling
