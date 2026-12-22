module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Interval-Data Min-Max Regret Combinatorial Optimization

General framework for interval-data min-max regret optimization over any ground type
`E : Type*` and feasible subset family `Φ : Set (Finset E)` with real cost intervals `[l e, u e]`:

1. **Core scenario boxes, costs, regret, worst-case scenarios, robust cost, and midpoints**:
   `intervalScenarioBox`, `detSolutionCost`, `optDetValue`, `scenarioRegret`, `worstCaseScenario`,
   `robustCost`, `optRobustCost`, `midpointScenario` (`_def`, `@[simp, grind =]` `_apply`/`_iff`).
2. **Averbakh (2001) worst-case scenario lemma**: `scenarioRegret_le_worstCaseScenario`,
   `isMaxOn_worstCaseScenario`, `robustCost_eq_sSup_scenarioRegret`,
   `exists_isMaxOn_scenarioRegret_box`.
3. **Deterministic reduction & superset monotonicity**: `robustCost_diag_eq`,
   `isMinOn_robustCost_diag_iff`, `robustCost_mono_of_subset` (`x₁ ⊆ x₂`, `x₁ ∈ Φ`, `0 ≤ l ≤ u`).
4. **Benders cutting-plane reformulation**: `regretCut` and `regretMasterFeasible` bridged to
   `PaperLib.Optimization.IsBendersCut`, `PaperLib.Optimization.BendersMasterFeasible`,
   `PaperLib.Optimization.bendersMasterObj`, `PaperLib.Optimization.bendersMasterLowerBound`,
   `PaperLib.Optimization.benders_exact_of_tight_cut`, and
   `Optimization.cuttingPlane_finite_termination` (`regretBenders_finite_termination`).
5. **Kasperski–Zieliński (2006) 2-approximation**: for arbitrary `l e ≤ u e` (without `0 ≤ l`),
   `robustCost_le_two_mul_of_isMinOn_midpoint`, `robustCost_le_two_mul_opt_of_isMinOn_midpoint`,
   and `robustCost_min_mid_upper_le`.
6. **Witnesses**: factor-`2` tightness on `Fin 4` (`exists_robustCost_midpoint_eq_two_mul_opt`),
   unbounded upper-heuristic ratio on `Fin 2` (`exists_upperHeuristic_unbounded_ratio`), and
   sign sharpness for superset monotonicity (`exists_not_robustCost_mono_of_subset_neg`).

## Main declarations

- `intervalScenarioBox`, `detSolutionCost`, `optDetValue`, `optDetValue_le`, `le_optDetValue`,
  `exists_isMinOn_detSolutionCost_of_finite`, `scenarioRegret`, `worstCaseScenario`,
  `worstCaseScenario_mem_box`, `worstCaseScenario_eq_add_indicator`, `robustCost`,
  `optRobustCost`, `exists_isMinOn_robustCost_of_finite`, `midpointScenario`,
  `midpointScenario_mem_box`.
- `scenarioRegret_le_worstCaseScenario`, `isMaxOn_worstCaseScenario`,
  `robustCost_eq_sSup_scenarioRegret`, `exists_isMaxOn_scenarioRegret_box`.
- `robustCost_diag_eq`, `isMinOn_robustCost_diag_iff`, `robustCost_mono_of_subset_of_nonempty`,
  `robustCost_mono_of_subset`.
- `regretCut`, `isBendersCut_regretCut`, `isBendersCutFamily_regretCut`, `regretMasterFeasible`,
  `regretMasterFeasible_iff_bendersMasterFeasible`, `regretMasterObj`,
  `regretMasterObj_eq_bendersMasterObj`, `regretMasterLowerBound`,
  `regretMasterLowerBound_eq_bendersMasterLowerBound`, `isMinOn_regretMaster_le_robustCost`,
  `regretMasterLowerBound_le_robustCost`, `regretMasterLowerBound_le_optRobustCost`,
  `regretMasterLowerBound_mono`, `regretBenders_exact_of_tight_cut`,
  `sInf_regretMaster_full_eq_optRobustCost`, `not_bddBelow_regretMaster_empty`,
  `regretBenders_finite_termination`, `regretBenders_finite_termination_of_master`.
- `robustCost_le_two_mul_of_isMinOn_midpoint`, `robustCost_le_two_mul_opt_of_isMinOn_midpoint`,
  `robustCost_min_mid_upper_le`, `optRobustCost_le_min_mid_upper`.
- `exists_robustCost_midpoint_eq_two_mul_opt`, `exists_upperHeuristic_unbounded_ratio`,
  `exists_not_robustCost_mono_of_subset_neg`.

## References

* Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, Christophe Duhamel, *A min-max regret
  approach for the Steiner Tree Problem with Interval Costs*, arXiv:2101.03347 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization (IsBendersCut isBendersCut_iff IsBendersCutFamily
  isBendersCutFamily_iff BendersMasterFeasible bendersMasterFeasible_iff bendersMasterFeasibleSet
  mem_bendersMasterFeasibleSet_iff bendersMasterObj bendersMasterObj_apply bendersMasterLowerBound
  bendersMasterLowerBound_apply isMinOn_bendersMaster_le_true_obj
  bendersMasterLowerBound_le_true_obj bendersMasterLowerBound_mono_cuts benders_exact_of_tight_cut
  sInf_eq_value_of_isMinOn)

/-! ### 1. Core definitions and basic API -/

section IntervalRegretBasics
variable {E : Type*}

/-- The Cartesian box of interval cost scenarios `[l e, u e]^E` in `E → ℝ`. -/
def intervalScenarioBox (l u : E → ℝ) : Set (E → ℝ) :=
  Set.pi Set.univ (fun e ↦ Set.Icc (l e) (u e))

lemma intervalScenarioBox_def (l u : E → ℝ) :
    intervalScenarioBox l u = Set.pi Set.univ (fun e ↦ Set.Icc (l e) (u e)) := rfl

@[simp, grind =] lemma mem_intervalScenarioBox_iff {l u c : E → ℝ} :
    c ∈ intervalScenarioBox l u ↔ ∀ e, l e ≤ c e ∧ c e ≤ u e := by
  simp only [intervalScenarioBox_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- When `∀ e, l e ≤ u e`, `l` belongs to `intervalScenarioBox l u`. -/
theorem left_mem_intervalScenarioBox {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) :
    l ∈ intervalScenarioBox l u := mem_intervalScenarioBox_iff.mpr fun e ↦ ⟨le_rfl, hle e⟩

/-- When `∀ e, l e ≤ u e`, `u` belongs to `intervalScenarioBox l u`. -/
theorem right_mem_intervalScenarioBox {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) :
    u ∈ intervalScenarioBox l u := mem_intervalScenarioBox_iff.mpr fun e ↦ ⟨hle e, le_rfl⟩

/-- `intervalScenarioBox l u` is nonempty iff `l e ≤ u e` everywhere. -/
theorem intervalScenarioBox_nonempty_iff {l u : E → ℝ} :
    (intervalScenarioBox l u).Nonempty ↔ ∀ e, l e ≤ u e :=
  ⟨fun ⟨_, hc⟩ e ↦ let h := mem_intervalScenarioBox_iff.mp hc e; le_trans h.1 h.2,
   fun hle ↦ ⟨l, left_mem_intervalScenarioBox hle⟩⟩

/-- When `u = l`, `intervalScenarioBox l l` is the singleton `{l}`. -/
theorem intervalScenarioBox_diag (l : E → ℝ) : intervalScenarioBox l l = {l} := by
  ext c; simp only [mem_intervalScenarioBox_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext fun e ↦ le_antisymm (h e).2 (h e).1, fun h e ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Deterministic cost `∑ e ∈ x, c e` of a finite subset `x : Finset E` under cost vector `c`. -/
def detSolutionCost (c : E → ℝ) (x : Finset E) : ℝ := ∑ e ∈ x, c e

lemma detSolutionCost_def (c : E → ℝ) (x : Finset E) : detSolutionCost c x = ∑ e ∈ x, c e := rfl

@[simp, grind =] lemma detSolutionCost_apply (c : E → ℝ) (x : Finset E) :
    detSolutionCost c x = ∑ e ∈ x, c e := rfl

/-- Additivity of `detSolutionCost` in the cost vector. -/
theorem detSolutionCost_add (c₁ c₂ : E → ℝ) (x : Finset E) :
    detSolutionCost (fun e ↦ c₁ e + c₂ e) x = detSolutionCost c₁ x + detSolutionCost c₂ x :=
  Finset.sum_add_distrib

/-- Subtraction of cost vectors in `detSolutionCost`. -/
theorem detSolutionCost_sub (c₁ c₂ : E → ℝ) (x : Finset E) :
    detSolutionCost (fun e ↦ c₁ e - c₂ e) x = detSolutionCost c₁ x - detSolutionCost c₂ x :=
  Finset.sum_sub_distrib c₁ c₂

/-- Scalar homogeneity of `detSolutionCost` in the cost vector. -/
theorem detSolutionCost_const_mul (r : ℝ) (c : E → ℝ) (x : Finset E) :
    detSolutionCost (fun e ↦ r * c e) x = r * detSolutionCost c x :=
  Finset.mul_sum x c r |>.symm

/-- Monotonicity of `detSolutionCost` in the cost vector on `x`. -/
theorem detSolutionCost_mono_cost {c₁ c₂ : E → ℝ} {x : Finset E} (hle : ∀ e ∈ x, c₁ e ≤ c₂ e) :
    detSolutionCost c₁ x ≤ detSolutionCost c₂ x := Finset.sum_le_sum hle

/-- Nonnegativity of `detSolutionCost c x` when `c` is nonnegative on `x`. -/
theorem detSolutionCost_nonneg {c : E → ℝ} {x : Finset E} (hc : ∀ e ∈ x, 0 ≤ c e) :
    0 ≤ detSolutionCost c x := Finset.sum_nonneg hc

/-- Optimal deterministic cost `sInf (detSolutionCost c '' Φ)` over feasible family `Φ`. -/
noncomputable def optDetValue (Φ : Set (Finset E)) (c : E → ℝ) : ℝ := sInf (detSolutionCost c '' Φ)

lemma optDetValue_def (Φ : Set (Finset E)) (c : E → ℝ) :
    optDetValue Φ c = sInf (detSolutionCost c '' Φ) := rfl

@[simp, grind =] lemma optDetValue_apply (Φ : Set (Finset E)) (c : E → ℝ) :
    optDetValue Φ c = sInf (detSolutionCost c '' Φ) := rfl

/-- When `detSolutionCost c '' Φ` is bounded below, `optDetValue Φ c ≤ detSolutionCost c x` on `Φ`.
-/
theorem optDetValue_le {Φ : Set (Finset E)} {c : E → ℝ} {x : Finset E}
    (hBdd : BddBelow (detSolutionCost c '' Φ)) (hx : x ∈ Φ) :
    optDetValue Φ c ≤ detSolutionCost c x := csInf_le hBdd ⟨x, hx, rfl⟩

/-- When `Φ` is finite, `optDetValue Φ c ≤ detSolutionCost c x` for every `x ∈ Φ`. -/
theorem optDetValue_le_of_finite {Φ : Set (Finset E)} (hΦfin : Φ.Finite) {c : E → ℝ}
    {x : Finset E} (hx : x ∈ Φ) : optDetValue Φ c ≤ detSolutionCost c x :=
  optDetValue_le (hΦfin.image (detSolutionCost c)).bddBelow hx

/-- If `Φ` is nonempty and `m ≤ detSolutionCost c x` on `Φ`, then `m ≤ optDetValue Φ c`. -/
theorem le_optDetValue {Φ : Set (Finset E)} {c : E → ℝ} {m : ℝ}
    (hΦne : Φ.Nonempty) (hle : ∀ x ∈ Φ, m ≤ detSolutionCost c x) : m ≤ optDetValue Φ c :=
  le_csInf (hΦne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)

private lemma exists_isMinOn_of_finite_set {α : Type*} {Φ : Set α}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (f : α → ℝ) : ∃ z ∈ Φ, IsMinOn f Φ z := by
  classical
  have hFinNe : hΦfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hΦne; exact ⟨x, hΦfin.mem_toFinset.mpr hx⟩
  obtain ⟨z, hz, hMin⟩ := hΦfin.toFinset.exists_min_image f hFinNe
  exact ⟨z, hΦfin.mem_toFinset.mp hz, isMinOn_iff.mpr fun y hy ↦ hMin y (hΦfin.mem_toFinset.mpr hy)⟩

/-- Every nonempty finite feasible family `Φ` admits a deterministic minimizer for `c`. -/
theorem exists_isMinOn_detSolutionCost_of_finite {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (c : E → ℝ) :
    ∃ z ∈ Φ, IsMinOn (detSolutionCost c) Φ z :=
  exists_isMinOn_of_finite_set hΦne hΦfin (detSolutionCost c)

/-- If `z ∈ Φ` minimizes `detSolutionCost c` on `Φ`, then `optDetValue Φ c = detSolutionCost c z`.
-/
theorem optDetValue_eq_detSolutionCost_of_isMinOn {Φ : Set (Finset E)} {c : E → ℝ} {z : Finset E}
    (hz : z ∈ Φ) (hMin : IsMinOn (detSolutionCost c) Φ z) :
    optDetValue Φ c = detSolutionCost c z := sInf_eq_value_of_isMinOn hMin hz

/-- Every nonempty finite feasible family `Φ` admits a minimizer attaining `optDetValue Φ c`. -/
theorem exists_optDetValue_eq_detSolutionCost_of_finite {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (c : E → ℝ) :
    ∃ z ∈ Φ, IsMinOn (detSolutionCost c) Φ z ∧ optDetValue Φ c = detSolutionCost c z := by
  obtain ⟨z, hz, hMin⟩ := exists_isMinOn_detSolutionCost_of_finite hΦne hΦfin c
  exact ⟨z, hz, hMin, optDetValue_eq_detSolutionCost_of_isMinOn hz hMin⟩

/-- Regret of `x : Finset E` in scenario `c` relative to `Φ`:
`detSolutionCost c x - optDetValue Φ c`. -/
noncomputable def scenarioRegret (Φ : Set (Finset E)) (c : E → ℝ) (x : Finset E) : ℝ :=
  detSolutionCost c x - optDetValue Φ c

lemma scenarioRegret_def (Φ : Set (Finset E)) (c : E → ℝ) (x : Finset E) :
    scenarioRegret Φ c x = detSolutionCost c x - optDetValue Φ c := rfl

@[simp, grind =] lemma scenarioRegret_apply (Φ : Set (Finset E)) (c : E → ℝ) (x : Finset E) :
    scenarioRegret Φ c x = detSolutionCost c x - optDetValue Φ c := rfl

/-- On a finite feasible family `Φ`, regret of any `x ∈ Φ` is nonnegative. -/
theorem scenarioRegret_nonneg_of_finite {Φ : Set (Finset E)} (hΦfin : Φ.Finite)
    (c : E → ℝ) {x : Finset E} (hx : x ∈ Φ) : 0 ≤ scenarioRegret Φ c x :=
  sub_nonneg.mpr (optDetValue_le_of_finite hΦfin hx)

/-- A deterministic minimizer `z ∈ Φ` in scenario `c` has zero regret in scenario `c`. -/
theorem scenarioRegret_eq_zero_of_isMinOn {Φ : Set (Finset E)} {c : E → ℝ} {z : Finset E}
    (hz : z ∈ Φ) (hMin : IsMinOn (detSolutionCost c) Φ z) : scenarioRegret Φ c z = 0 := by
  rw [scenarioRegret_apply, optDetValue_eq_detSolutionCost_of_isMinOn hz hMin, sub_self]

/-- Worst-case scenario `S^x` for `x : Finset E`: `u e` on `x` and `l e` outside `x`. -/
def worstCaseScenario [DecidableEq E] (l u : E → ℝ) (x : Finset E) : E → ℝ :=
  fun e ↦ if e ∈ x then u e else l e

lemma worstCaseScenario_def [DecidableEq E] (l u : E → ℝ) (x : Finset E) :
    worstCaseScenario l u x = fun e ↦ if e ∈ x then u e else l e := rfl

@[simp, grind =] lemma worstCaseScenario_apply [DecidableEq E] (l u : E → ℝ) (x : Finset E)
    (e : E) : worstCaseScenario l u x e = if e ∈ x then u e else l e := rfl

/-- When `∀ e, l e ≤ u e`, `worstCaseScenario l u x` lies in `intervalScenarioBox l u`. -/
theorem worstCaseScenario_mem_box [DecidableEq E] {l u : E → ℝ} (hle : ∀ e, l e ≤ u e)
    (x : Finset E) : worstCaseScenario l u x ∈ intervalScenarioBox l u := by
  refine mem_intervalScenarioBox_iff.mpr fun e ↦ ?_
  rw [worstCaseScenario_apply]; split_ifs <;> [exact ⟨hle e, le_rfl⟩; exact ⟨le_rfl, hle e⟩]

/-- Indicator form of `worstCaseScenario`:
`worstCaseScenario l u x e = l e + Set.indicator (x : Set E) (fun e' ↦ u e' - l e') e`. -/
theorem worstCaseScenario_eq_add_indicator [DecidableEq E] (l u : E → ℝ) (x : Finset E) (e : E) :
    worstCaseScenario l u x e = l e + Set.indicator (x : Set E) (fun e' ↦ u e' - l e') e := by
  by_cases h : e ∈ x <;> simp [worstCaseScenario_apply, h]

/-- When `u = l`, `worstCaseScenario l l x` collapses to `l`. -/
theorem worstCaseScenario_diag [DecidableEq E] (l : E → ℝ) (x : Finset E) :
    worstCaseScenario l l x = l := by ext e; simp [worstCaseScenario_apply]

/-- Evaluating `worstCaseScenario l u x` on `x` itself recovers `detSolutionCost u x`. -/
theorem detSolutionCost_worstCaseScenario_self [DecidableEq E] (l u : E → ℝ) (x : Finset E) :
    detSolutionCost (worstCaseScenario l u x) x = detSolutionCost u x := by
  rw [detSolutionCost_apply, detSolutionCost_apply]
  exact Finset.sum_congr rfl fun e he ↦ by simp [worstCaseScenario_apply, he]

/-- Robust cost (maximum regret) of `x : Finset E`: regret of `x` in its worst-case scenario. -/
noncomputable def robustCost [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E))
    (x : Finset E) : ℝ := scenarioRegret Φ (worstCaseScenario l u x) x

lemma robustCost_def [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E)) (x : Finset E) :
    robustCost l u Φ x = scenarioRegret Φ (worstCaseScenario l u x) x := rfl

@[simp, grind =] lemma robustCost_apply [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E))
    (x : Finset E) : robustCost l u Φ x = scenarioRegret Φ (worstCaseScenario l u x) x := rfl

/-- Expanded form of `robustCost`:
`robustCost l u Φ x = detSolutionCost u x - optDetValue Φ (worstCaseScenario l u x)`. -/
theorem robustCost_eq_detSolutionCost_sub [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E))
    (x : Finset E) :
    robustCost l u Φ x = detSolutionCost u x - optDetValue Φ (worstCaseScenario l u x) := by
  rw [robustCost_apply, scenarioRegret_apply, detSolutionCost_worstCaseScenario_self]

/-- On a finite feasible family `Φ`, `robustCost l u Φ x` is nonnegative for every `x ∈ Φ`. -/
theorem robustCost_nonneg_of_finite [DecidableEq E] (l u : E → ℝ) {Φ : Set (Finset E)}
    (hΦfin : Φ.Finite) {x : Finset E} (hx : x ∈ Φ) : 0 ≤ robustCost l u Φ x :=
  scenarioRegret_nonneg_of_finite hΦfin _ hx

/-- Optimal min-max regret value `sInf (robustCost l u Φ '' Φ)` over `Φ`. -/
noncomputable def optRobustCost [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E)) : ℝ :=
  sInf (robustCost l u Φ '' Φ)

lemma optRobustCost_def [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E)) :
    optRobustCost l u Φ = sInf (robustCost l u Φ '' Φ) := rfl

@[simp, grind =] lemma optRobustCost_apply [DecidableEq E] (l u : E → ℝ) (Φ : Set (Finset E)) :
    optRobustCost l u Φ = sInf (robustCost l u Φ '' Φ) := rfl

/-- When `Φ` is finite, `optRobustCost l u Φ ≤ robustCost l u Φ x` for every `x ∈ Φ`. -/
theorem optRobustCost_le_of_finite [DecidableEq E] {l u : E → ℝ} {Φ : Set (Finset E)}
    (hΦfin : Φ.Finite) {x : Finset E} (hx : x ∈ Φ) : optRobustCost l u Φ ≤ robustCost l u Φ x :=
  csInf_le (hΦfin.image (robustCost l u Φ)).bddBelow ⟨x, hx, rfl⟩

/-- If `Φ` is nonempty and `m ≤ robustCost l u Φ x` on `Φ`, then `m ≤ optRobustCost l u Φ`. -/
theorem le_optRobustCost [DecidableEq E] {l u : E → ℝ} {Φ : Set (Finset E)} {m : ℝ}
    (hΦne : Φ.Nonempty) (hle : ∀ x ∈ Φ, m ≤ robustCost l u Φ x) : m ≤ optRobustCost l u Φ :=
  le_csInf (hΦne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)

/-- Every nonempty finite feasible family `Φ` admits a min-max regret optimal solution. -/
theorem exists_isMinOn_robustCost_of_finite [DecidableEq E] {l u : E → ℝ} {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) : ∃ x ∈ Φ, IsMinOn (robustCost l u Φ) Φ x :=
  exists_isMinOn_of_finite_set hΦne hΦfin (robustCost l u Φ)

/-- The midpoint cost scenario `e ↦ (l e + u e) / 2`. -/
noncomputable def midpointScenario (l u : E → ℝ) : E → ℝ := fun e ↦ (l e + u e) / 2

lemma midpointScenario_def (l u : E → ℝ) :
    midpointScenario l u = fun e ↦ (l e + u e) / 2 := rfl

@[simp, grind =] lemma midpointScenario_apply (l u : E → ℝ) (e : E) :
    midpointScenario l u e = (l e + u e) / 2 := rfl

/-- When `∀ e, l e ≤ u e`, `midpointScenario l u` belongs to `intervalScenarioBox l u`. -/
theorem midpointScenario_mem_box {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) :
    midpointScenario l u ∈ intervalScenarioBox l u := by
  refine mem_intervalScenarioBox_iff.mpr fun e ↦ ?_
  rw [midpointScenario_apply]; constructor <;> linarith [hle e]

end IntervalRegretBasics

/-! ### 2. Averbakh (2001) worst-case scenario lemma -/

section AverbakhWorstCase

variable {E : Type*}

private lemma detSolutionCost_sub_le_worstCaseScenario [DecidableEq E] {l u c : E → ℝ}
    (hc : c ∈ intervalScenarioBox l u) (x z : Finset E) :
    detSolutionCost c x - detSolutionCost c z ≤
      detSolutionCost (worstCaseScenario l u x) x -
        detSolutionCost (worstCaseScenario l u x) z := by
  have hBox := mem_intervalScenarioBox_iff.mp hc
  let cStar := worstCaseScenario l u x
  let d : E → ℝ := fun e ↦ cStar e - c e
  have hd_eq : (detSolutionCost cStar x - detSolutionCost cStar z) -
      (detSolutionCost c x - detSolutionCost c z) = detSolutionCost d x - detSolutionCost d z := by
    simp only [d, detSolutionCost_apply, Finset.sum_sub_distrib]; ring
  have hx_split : detSolutionCost d x = detSolutionCost d (x \ z) + detSolutionCost d (x ∩ z) := by
    rw [detSolutionCost_apply, detSolutionCost_apply, detSolutionCost_apply]
    simpa [Finset.sdiff_inter_self_right] using
      (Finset.sum_sdiff (f := d) (Finset.inter_subset_left : x ∩ z ⊆ x)).symm
  have hz_split : detSolutionCost d z = detSolutionCost d (z \ x) + detSolutionCost d (x ∩ z) := by
    rw [detSolutionCost_apply, detSolutionCost_apply, detSolutionCost_apply]
    simpa [Finset.sdiff_inter_self_left] using
      (Finset.sum_sdiff (f := d) (Finset.inter_subset_right : x ∩ z ⊆ z)).symm
  have hPos : 0 ≤ detSolutionCost d (x \ z) := detSolutionCost_nonneg fun e he ↦ by
    simp only [d, cStar, worstCaseScenario_apply, (Finset.mem_sdiff.mp he).1, ↓reduceIte]
    exact sub_nonneg.mpr (hBox e).2
  have hNeg : detSolutionCost d (z \ x) ≤ 0 := detSolutionCost_apply d (z \ x) ▸
    Finset.sum_nonpos fun e he ↦ by
      simp only [d, cStar, worstCaseScenario_apply, (Finset.mem_sdiff.mp he).2, ↓reduceIte]
      exact sub_nonpos.mpr (hBox e).1
  linarith [hd_eq, hx_split, hz_split]

/-- Averbakh's worst-case scenario lemma: for any `c ∈ intervalScenarioBox l u` and any
`x : Finset E`, `scenarioRegret Φ c x ≤ robustCost l u Φ x`. -/
theorem scenarioRegret_le_worstCaseScenario [DecidableEq E] {l u c : E → ℝ} {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (hc : c ∈ intervalScenarioBox l u) (x : Finset E) :
    scenarioRegret Φ c x ≤ robustCost l u Φ x := by
  let cStar := worstCaseScenario l u x
  have hOpt : optDetValue Φ cStar + detSolutionCost c x - detSolutionCost cStar x ≤
      optDetValue Φ c := by
    refine le_optDetValue hΦne fun z hz ↦ ?_
    have hOptLe : optDetValue Φ cStar ≤ detSolutionCost cStar z := optDetValue_le_of_finite hΦfin hz
    have hDiff := detSolutionCost_sub_le_worstCaseScenario hc x z
    change detSolutionCost c x - detSolutionCost c z ≤
      detSolutionCost cStar x - detSolutionCost cStar z at hDiff
    linarith
  rw [robustCost_apply, scenarioRegret_apply, scenarioRegret_apply]
  change detSolutionCost c x - optDetValue Φ c ≤ detSolutionCost cStar x - optDetValue Φ cStar
  linarith

/-- For every `x : Finset E`, `worstCaseScenario l u x` maximizes `c ↦ scenarioRegret Φ c x`
over `intervalScenarioBox l u`. -/
theorem isMaxOn_worstCaseScenario [DecidableEq E] (l u : E → ℝ) {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (x : Finset E) :
    IsMaxOn (fun c ↦ scenarioRegret Φ c x) (intervalScenarioBox l u)
      (worstCaseScenario l u x) := fun _ hc ↦
  scenarioRegret_le_worstCaseScenario hΦne hΦfin hc x

/-- Maximum-regret representation: `robustCost l u Φ x` equals the supremum of
`scenarioRegret Φ c x` over `intervalScenarioBox l u`. -/
theorem robustCost_eq_sSup_scenarioRegret [DecidableEq E] {l u : E → ℝ} (hle : ∀ e, l e ≤ u e)
    {Φ : Set (Finset E)} (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (x : Finset E) :
    robustCost l u Φ x = sSup ((fun c ↦ scenarioRegret Φ c x) '' intervalScenarioBox l u) := by
  have hBoxNe : ((fun c ↦ scenarioRegret Φ c x) '' intervalScenarioBox l u).Nonempty :=
    (intervalScenarioBox_nonempty_iff.mpr hle).image _
  have hBdd : BddAbove ((fun c ↦ scenarioRegret Φ c x) '' intervalScenarioBox l u) :=
    ⟨robustCost l u Φ x, by
      rintro _ ⟨c, hc, rfl⟩; exact scenarioRegret_le_worstCaseScenario hΦne hΦfin hc x⟩
  refine le_antisymm
    (le_csSup hBdd ⟨worstCaseScenario l u x, worstCaseScenario_mem_box hle x, rfl⟩)
    (csSup_le hBoxNe (by
      rintro _ ⟨c, hc, rfl⟩; exact scenarioRegret_le_worstCaseScenario hΦne hΦfin hc x))

/-- Existence of a box-maximizing scenario for `c ↦ scenarioRegret Φ c x` whenever
`∀ e, l e ≤ u e`, `Φ.Nonempty`, and `Φ.Finite`. -/
theorem exists_isMaxOn_scenarioRegret_box {l u : E → ℝ} (hle : ∀ e, l e ≤ u e)
    {Φ : Set (Finset E)} (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (x : Finset E) :
    ∃ c ∈ intervalScenarioBox l u,
      IsMaxOn (fun c' ↦ scenarioRegret Φ c' x) (intervalScenarioBox l u) c := by
  classical exact ⟨worstCaseScenario l u x, worstCaseScenario_mem_box hle x,
    isMaxOn_worstCaseScenario l u hΦne hΦfin x⟩

end AverbakhWorstCase

/-! ### 3. Deterministic reduction and superset monotonicity -/

section DeterministicAndMonotonicity
variable {E : Type*} [DecidableEq E]

/-- When `u = l`, `robustCost l l Φ x = detSolutionCost l x - optDetValue Φ l`. -/
theorem robustCost_diag_eq (l : E → ℝ) (Φ : Set (Finset E)) (x : Finset E) :
    robustCost l l Φ x = detSolutionCost l x - optDetValue Φ l := by
  rw [robustCost_apply, worstCaseScenario_diag, scenarioRegret_apply]

/-- When `u = l`, `x` minimizes `robustCost l l Φ` on `Φ` iff it minimizes `detSolutionCost l`. -/
theorem isMinOn_robustCost_diag_iff (l : E → ℝ) (Φ : Set (Finset E)) (x : Finset E) :
    IsMinOn (robustCost l l Φ) Φ x ↔ IsMinOn (detSolutionCost l) Φ x := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, robustCost_diag_eq,
    sub_le_sub_iff_right]

/-- When `u = l` on a nonempty finite feasible family `Φ`, the optimal robust cost vanishes. -/
theorem optRobustCost_diag_eq (l : E → ℝ) {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) : optRobustCost l l Φ = 0 := by
  obtain ⟨z, hz, hMin⟩ := exists_isMinOn_detSolutionCost_of_finite hΦne hΦfin l
  have hMinR : IsMinOn (robustCost l l Φ) Φ z := (isMinOn_robustCost_diag_iff l Φ z).mpr hMin
  rw [optRobustCost_apply, sInf_eq_value_of_isMinOn hMinR hz, robustCost_diag_eq,
    optDetValue_eq_detSolutionCost_of_isMinOn hz hMin, sub_self]

/-- Superset monotonicity of `robustCost` for any nonempty finite `Φ`: if `∀ e, 0 ≤ l e` and
`∀ e, l e ≤ u e`, then `x₁ ⊆ x₂` implies `robustCost l u Φ x₁ ≤ robustCost l u Φ x₂`. -/
theorem robustCost_mono_of_subset_of_nonempty {l u : E → ℝ}
    (hl : ∀ e, 0 ≤ l e) (hlu : ∀ e, l e ≤ u e) {Φ : Set (Finset E)} (hΦne : Φ.Nonempty)
    (hΦfin : Φ.Finite) {x₁ x₂ : Finset E} (hsub : x₁ ⊆ x₂) :
    robustCost l u Φ x₁ ≤ robustCost l u Φ x₂ := by
  let c₁ := worstCaseScenario l u x₁; let c₂ := worstCaseScenario l u x₂
  obtain ⟨z, hz, _, hzOpt⟩ := exists_optDetValue_eq_detSolutionCost_of_finite hΦne hΦfin c₁
  have hOpt₂ : optDetValue Φ c₂ ≤ detSolutionCost c₂ z := optDetValue_le_of_finite hΦfin hz
  have hDiffCost : detSolutionCost c₂ z - detSolutionCost c₁ z ≤ ∑ e ∈ x₂ \ x₁, (u e - l e) := by
    rw [← detSolutionCost_sub]
    have hPoint : ∀ e ∈ z, c₂ e - c₁ e ≤ if e ∈ x₂ \ x₁ then u e - l e else 0 := fun e _ ↦ by
      dsimp [c₁, c₂]
      by_cases h₁ : e ∈ x₁
      · simp [h₁, hsub h₁]
      · by_cases h₂ : e ∈ x₂ <;> simp [h₁, h₂]
    have hLeIte := detSolutionCost_mono_cost hPoint
    rw [detSolutionCost_apply, detSolutionCost_apply, ← Finset.sum_filter] at hLeIte
    exact le_trans hLeIte (Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ (Finset.mem_filter.mp he).2) fun e _ _ ↦ sub_nonneg.mpr (hlu e))
  have hU : detSolutionCost u x₂ = ∑ e ∈ x₂ \ x₁, u e + detSolutionCost u x₁ := by
    rw [detSolutionCost_apply, detSolutionCost_apply, Finset.sum_sdiff hsub]
  have hL : 0 ≤ ∑ e ∈ x₂ \ x₁, l e := Finset.sum_nonneg fun e _ ↦ hl e
  have hUL : ∑ e ∈ x₂ \ x₁, u e - ∑ e ∈ x₂ \ x₁, (u e - l e) = ∑ e ∈ x₂ \ x₁, l e := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [robustCost_eq_detSolutionCost_sub, robustCost_eq_detSolutionCost_sub]
  change detSolutionCost u x₁ - optDetValue Φ c₁ ≤ detSolutionCost u x₂ - optDetValue Φ c₂
  linarith

/-- Superset monotonicity for feasible solutions: when `∀ e, 0 ≤ l e` and `∀ e, l e ≤ u e` on a
finite feasible family `Φ`, extending `x₁ ∈ Φ` to any superset `x₂ ⊇ x₁` never decreases its
robust cost. -/
theorem robustCost_mono_of_subset {l u : E → ℝ} (hl : ∀ e, 0 ≤ l e) (hlu : ∀ e, l e ≤ u e)
    {Φ : Set (Finset E)} (hΦfin : Φ.Finite) {x₁ x₂ : Finset E} (hx₁ : x₁ ∈ Φ) (hsub : x₁ ⊆ x₂) :
    robustCost l u Φ x₁ ≤ robustCost l u Φ x₂ :=
  robustCost_mono_of_subset_of_nonempty hl hlu ⟨x₁, hx₁⟩ hΦfin hsub

end DeterministicAndMonotonicity

/-! ### 4. Benders cutting-plane reformulation -/

section RegretBenders

section RegretMasterObjDef

variable {E : Type*}

/-- Master objective `detSolutionCost u x - θ` in the interval-regret Benders master problem. -/
def regretMasterObj (u : E → ℝ) (x : Finset E) (θ : ℝ) : ℝ := detSolutionCost u x - θ

lemma regretMasterObj_def (u : E → ℝ) (x : Finset E) (θ : ℝ) :
    regretMasterObj u x θ = detSolutionCost u x - θ := rfl

@[simp, grind =] lemma regretMasterObj_apply (u : E → ℝ) (x : Finset E) (θ : ℝ) :
    regretMasterObj u x θ = detSolutionCost u x - θ := rfl

/-- Exact bridge between `regretMasterObj` and `PaperLib.Optimization.bendersMasterObj` at
`α = -θ`. -/
theorem regretMasterObj_eq_bendersMasterObj (u : E → ℝ) (x : Finset E) (θ : ℝ) :
    regretMasterObj u x θ = bendersMasterObj (detSolutionCost u) x (-θ) := by
  rw [regretMasterObj_apply, bendersMasterObj_apply, sub_eq_add_neg]

end RegretMasterObjDef

variable {E : Type*} [DecidableEq E]

/-- Benders optimality cut generated by `z : Finset E`:
`-detSolutionCost (worstCaseScenario l u x) z`. -/
def regretCut (l u : E → ℝ) (z x : Finset E) : ℝ := -detSolutionCost (worstCaseScenario l u x) z

lemma regretCut_def (l u : E → ℝ) (z x : Finset E) :
    regretCut l u z x = -detSolutionCost (worstCaseScenario l u x) z := rfl

@[simp, grind =] lemma regretCut_apply (l u : E → ℝ) (z x : Finset E) :
    regretCut l u z x = -detSolutionCost (worstCaseScenario l u x) z := rfl

/-- Every `z ∈ Φ` (`Φ` finite) induces a valid Benders cut
(`PaperLib.Optimization.IsBendersCut`) for `x ↦ -optDetValue Φ (worstCaseScenario l u x)`
on `Φ`. -/
theorem isBendersCut_regretCut {l u : E → ℝ} {Φ : Set (Finset E)} (hΦfin : Φ.Finite)
    {z : Finset E} (hz : z ∈ Φ) :
    IsBendersCut Φ (fun x ↦ -optDetValue Φ (worstCaseScenario l u x)) (regretCut l u z) := by
  refine isBendersCut_iff.mpr fun x _ ↦ ?_
  rw [regretCut_apply, neg_le_neg_iff]; exact optDetValue_le_of_finite hΦfin hz

/-- Any subset `Γ ⊆ Φ` (`Φ` finite) induces a valid
`PaperLib.Optimization.IsBendersCutFamily` on `Φ`. -/
theorem isBendersCutFamily_regretCut {l u : E → ℝ} {Φ Γ : Set (Finset E)} (hΦfin : Φ.Finite)
    (hSub : Γ ⊆ Φ) :
    IsBendersCutFamily Φ (fun x ↦ -optDetValue Φ (worstCaseScenario l u x))
      (fun z : Γ ↦ regretCut l u z.val) :=
  isBendersCutFamily_iff.mpr fun z ↦ isBendersCut_regretCut hΦfin (hSub z.property)

/-- Feasibility of `(x, θ)` in the interval-regret Benders master relaxation over cut pool `Γ`. -/
def regretMasterFeasible (l u : E → ℝ) (Φ Γ : Set (Finset E)) (x : Finset E) (θ : ℝ) : Prop :=
  x ∈ Φ ∧ ∀ z ∈ Γ, θ ≤ detSolutionCost (worstCaseScenario l u x) z

lemma regretMasterFeasible_def (l u : E → ℝ) (Φ Γ : Set (Finset E)) (x : Finset E) (θ : ℝ) :
    regretMasterFeasible l u Φ Γ x θ =
      (x ∈ Φ ∧ ∀ z ∈ Γ, θ ≤ detSolutionCost (worstCaseScenario l u x) z) := rfl

@[simp, grind =] lemma regretMasterFeasible_iff {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    {x : Finset E} {θ : ℝ} :
    regretMasterFeasible l u Φ Γ x θ ↔
      x ∈ Φ ∧ ∀ z ∈ Γ, θ ≤ detSolutionCost (worstCaseScenario l u x) z := Iff.rfl

/-- Exact bridge between `regretMasterFeasible` and `PaperLib.Optimization.BendersMasterFeasible`
under `α = -θ`. -/
theorem regretMasterFeasible_iff_bendersMasterFeasible {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    {x : Finset E} {θ : ℝ} :
    regretMasterFeasible l u Φ Γ x θ ↔
      BendersMasterFeasible Φ (fun z : Γ ↦ regretCut l u z.val) x (-θ) := by
  rw [regretMasterFeasible_iff, bendersMasterFeasible_iff, Subtype.forall]
  simp only [regretCut_apply, neg_le_neg_iff]

/-- Optimal value (lower bound) of the interval-regret Benders master relaxation over `Γ`. -/
noncomputable def regretMasterLowerBound (l u : E → ℝ) (Φ Γ : Set (Finset E)) : ℝ :=
  sInf {v | ∃ x θ, regretMasterFeasible l u Φ Γ x θ ∧ v = regretMasterObj u x θ}

lemma regretMasterLowerBound_def (l u : E → ℝ) (Φ Γ : Set (Finset E)) :
    regretMasterLowerBound l u Φ Γ =
      sInf {v | ∃ x θ, regretMasterFeasible l u Φ Γ x θ ∧ v = regretMasterObj u x θ} := rfl

@[simp, grind =] lemma regretMasterLowerBound_apply (l u : E → ℝ) (Φ Γ : Set (Finset E)) :
    regretMasterLowerBound l u Φ Γ =
      sInf {v | ∃ x θ, regretMasterFeasible l u Φ Γ x θ ∧ v = regretMasterObj u x θ} := rfl

private lemma regretMaster_values_eq_bendersMaster (l u : E → ℝ) (Φ Γ : Set (Finset E)) :
    {v | ∃ x θ, regretMasterFeasible l u Φ Γ x θ ∧ v = regretMasterObj u x θ} =
      {v | ∃ x α, BendersMasterFeasible Φ (fun z : Γ ↦ regretCut l u z.val) x α ∧
        v = detSolutionCost u x + α} := by
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨x, θ, hFeas, rfl⟩
    exact ⟨x, -θ, regretMasterFeasible_iff_bendersMasterFeasible.mp hFeas,
      by rw [regretMasterObj_apply, sub_eq_add_neg]⟩
  · rintro ⟨x, α, hFeas, rfl⟩
    refine ⟨x, -α, regretMasterFeasible_iff_bendersMasterFeasible.mpr ?_,
      by rw [regretMasterObj_apply, sub_neg_eq_add]⟩
    simpa [neg_neg] using hFeas

/-- Exact bridge between `regretMasterLowerBound` and
`PaperLib.Optimization.bendersMasterLowerBound`. -/
theorem regretMasterLowerBound_eq_bendersMasterLowerBound (l u : E → ℝ) (Φ Γ : Set (Finset E)) :
    regretMasterLowerBound l u Φ Γ =
      bendersMasterLowerBound Φ (detSolutionCost u) (fun z : Γ ↦ regretCut l u z.val) := by
  rw [regretMasterLowerBound_apply, bendersMasterLowerBound_apply,
    regretMaster_values_eq_bendersMaster]

/-- For `Γ ⊆ Φ` (`Φ` finite) and `x ∈ Φ`, `(x, optDetValue Φ (worstCaseScenario l u x))` is
master-feasible. -/
theorem regretMasterFeasible_self_optDetValue {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    (hΦfin : Φ.Finite) (hSub : Γ ⊆ Φ) {x : Finset E} (hx : x ∈ Φ) :
    regretMasterFeasible l u Φ Γ x (optDetValue Φ (worstCaseScenario l u x)) :=
  regretMasterFeasible_iff.mpr ⟨hx, fun _ hz ↦ optDetValue_le_of_finite hΦfin (hSub hz)⟩

private lemma isMinOn_regretMaster_to_benders {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    {xStar : Finset E} {θStar : ℝ}
    (hMin : IsMinOn (fun p : Finset E × ℝ ↦ regretMasterObj u p.1 p.2)
      {p | regretMasterFeasible l u Φ Γ p.1 p.2} (xStar, θStar)) :
    IsMinOn (fun p : Finset E × ℝ ↦ bendersMasterObj (detSolutionCost u) p.1 p.2)
      (bendersMasterFeasibleSet Φ (fun z : Γ ↦ regretCut l u z.val)) (xStar, -θStar) := by
  rintro ⟨y, α⟩ hy; rw [mem_bendersMasterFeasibleSet_iff] at hy
  have hy' : (y, -α) ∈ {p : Finset E × ℝ | regretMasterFeasible l u Φ Γ p.1 p.2} :=
    regretMasterFeasible_iff_bendersMasterFeasible.mpr (by simpa [neg_neg] using hy)
  have hLe := hMin hy'
  change regretMasterObj u xStar θStar ≤ regretMasterObj u y (-α) at hLe
  simpa [regretMasterObj_apply, bendersMasterObj_apply, sub_eq_add_neg] using hLe

/-- Any minimizer `(xStar, θStar)` of the master relaxation with `Γ ⊆ Φ` provides a valid lower
bound on `robustCost l u Φ x` for every `x ∈ Φ`. -/
theorem isMinOn_regretMaster_le_robustCost {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    (hΦfin : Φ.Finite) (hSub : Γ ⊆ Φ) {xStar : Finset E} {θStar : ℝ}
    (hMin : IsMinOn (fun p : Finset E × ℝ ↦ regretMasterObj u p.1 p.2)
      {p | regretMasterFeasible l u Φ Γ p.1 p.2} (xStar, θStar))
    {x : Finset E} (hx : x ∈ Φ) : regretMasterObj u xStar θStar ≤ robustCost l u Φ x := by
  have hBound := isMinOn_bendersMaster_le_true_obj
    (isBendersCutFamily_regretCut hΦfin hSub) (isMinOn_regretMaster_to_benders hMin) hx
  rw [bendersMasterObj_apply, ← sub_eq_add_neg, ← regretMasterObj_apply] at hBound
  rw [robustCost_eq_detSolutionCost_sub]; simpa [sub_eq_add_neg] using hBound

/-- Whenever `Φ` is finite and `Γ` is nonempty, master objective values are bounded below. -/
theorem bddBelow_regretMaster (l u : E → ℝ) {Φ Γ : Set (Finset E)}
    (hΦfin : Φ.Finite) (hΓne : Γ.Nonempty) :
    BddBelow {v | ∃ x θ, regretMasterFeasible l u Φ Γ x θ ∧ v = regretMasterObj u x θ} := by
  obtain ⟨z₀, hz₀⟩ := hΓne
  let g : Finset E → ℝ := fun x ↦ detSolutionCost u x - detSolutionCost (worstCaseScenario l u x) z₀
  obtain ⟨M, hM⟩ := (hΦfin.image g).bddBelow
  refine ⟨M, ?_⟩
  rintro v ⟨x, θ, hFeas, rfl⟩; rw [regretMasterFeasible_iff] at hFeas
  have hθ : θ ≤ detSolutionCost (worstCaseScenario l u x) z₀ := hFeas.2 z₀ hz₀
  have hMLe : M ≤ g x := hM ⟨x, hFeas.1, rfl⟩
  rw [regretMasterObj_apply]
  change M ≤ detSolutionCost u x - detSolutionCost (worstCaseScenario l u x) z₀ at hMLe; linarith

/-- Lower-bound validity: when `Φ` is finite, `Γ ⊆ Φ`, and `Γ` is nonempty,
`regretMasterLowerBound l u Φ Γ ≤ robustCost l u Φ x` for every `x ∈ Φ`. -/
theorem regretMasterLowerBound_le_robustCost {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    (hΦfin : Φ.Finite) (hSub : Γ ⊆ Φ) (hΓne : Γ.Nonempty) {x : Finset E} (hx : x ∈ Φ) :
    regretMasterLowerBound l u Φ Γ ≤ robustCost l u Φ x := by
  rw [regretMasterLowerBound_eq_bendersMasterLowerBound, robustCost_eq_detSolutionCost_sub,
    sub_eq_add_neg]
  have hBdd : BddBelow {z | ∃ y α, BendersMasterFeasible Φ (fun z : Γ ↦ regretCut l u z.val) y α ∧
      z = detSolutionCost u y + α} :=
    regretMaster_values_eq_bendersMaster l u Φ Γ ▸ bddBelow_regretMaster l u hΦfin hΓne
  exact bendersMasterLowerBound_le_true_obj (isBendersCutFamily_regretCut hΦfin hSub) hBdd hx

/-- When `Φ` is nonempty and finite and `∅ ≠ Γ ⊆ Φ`, `regretMasterLowerBound l u Φ Γ`
underestimates `optRobustCost l u Φ`. -/
theorem regretMasterLowerBound_le_optRobustCost {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (hSub : Γ ⊆ Φ) (hΓne : Γ.Nonempty) :
    regretMasterLowerBound l u Φ Γ ≤ optRobustCost l u Φ :=
  le_optRobustCost hΦne fun _ hx ↦ regretMasterLowerBound_le_robustCost hΦfin hSub hΓne hx

/-- Monotone tightening of the Benders lower bound as the cut pool grows (`Γ₁ ⊆ Γ₂`). -/
theorem regretMasterLowerBound_mono (l u : E → ℝ) {Φ Γ₁ Γ₂ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) (hΓ₁ne : Γ₁.Nonempty) (hΓ₂fin : Γ₂.Finite)
    (hSub : Γ₁ ⊆ Γ₂) : regretMasterLowerBound l u Φ Γ₁ ≤ regretMasterLowerBound l u Φ Γ₂ := by
  rw [regretMasterLowerBound_eq_bendersMasterLowerBound,
    regretMasterLowerBound_eq_bendersMasterLowerBound]
  obtain ⟨x₀, hx₀⟩ := hΦne
  let cuts₁ : Γ₁ → Finset E → ℝ := fun z ↦ regretCut l u z.val
  let cuts₂ : Γ₂ → Finset E → ℝ := fun z ↦ regretCut l u z.val
  have hNe₂ : (bendersMasterFeasibleSet Φ cuts₂).Nonempty :=
    ⟨(x₀, -optDetValue Γ₂ (worstCaseScenario l u x₀)), mem_bendersMasterFeasibleSet_iff.mpr
      (regretMasterFeasible_iff_bendersMasterFeasible.mp
        (regretMasterFeasible_iff.mpr ⟨hx₀, fun _ hz ↦ optDetValue_le_of_finite hΓ₂fin hz⟩))⟩
  have hBdd₁ : BddBelow {z | ∃ y α,
      BendersMasterFeasible Φ cuts₁ y α ∧ z = detSolutionCost u y + α} := by
    rw [← regretMaster_values_eq_bendersMaster]; exact bddBelow_regretMaster l u hΦfin hΓ₁ne
  exact bendersMasterLowerBound_mono_cuts (fun z : Γ₁ ↦ ⟨z.val, hSub z.property⟩)
      (fun _ ↦ rfl) hNe₂ hBdd₁

/-- Exactness on a tight cut (via `PaperLib.Optimization.benders_exact_of_tight_cut`): if
`(xStar, θStar)` is feasible and optimal for the master relaxation with `Γ ⊆ Φ` (`Φ` finite) and
some `zStar ∈ Γ` attains `optDetValue Φ (worstCaseScenario l u xStar)`, then `θStar` equals that
value, the master objective equals `robustCost l u Φ xStar`, and `xStar` minimizes
`robustCost l u Φ` on `Φ`. -/
theorem regretBenders_exact_of_tight_cut {l u : E → ℝ} {Φ Γ : Set (Finset E)}
    (hΦfin : Φ.Finite) (hSub : Γ ⊆ Φ) {xStar : Finset E} {θStar : ℝ}
    (hFeas : regretMasterFeasible l u Φ Γ xStar θStar)
    (hMin : IsMinOn (fun p : Finset E × ℝ ↦ regretMasterObj u p.1 p.2)
      {p | regretMasterFeasible l u Φ Γ p.1 p.2} (xStar, θStar))
    (hTight : ∃ zStar ∈ Γ,
      detSolutionCost (worstCaseScenario l u xStar) zStar =
        optDetValue Φ (worstCaseScenario l u xStar)) :
    θStar = optDetValue Φ (worstCaseScenario l u xStar) ∧
      regretMasterObj u xStar θStar = robustCost l u Φ xStar ∧
      IsMinOn (robustCost l u Φ) Φ xStar := by
  let v : Finset E → ℝ := fun x ↦ -optDetValue Φ (worstCaseScenario l u x)
  have hFeasB : BendersMasterFeasible Φ (fun z : Γ ↦ regretCut l u z.val) xStar (-θStar) :=
    regretMasterFeasible_iff_bendersMasterFeasible.mp hFeas
  obtain ⟨zStar, hzStar, hEqZ⟩ := hTight
  have hExact := benders_exact_of_tight_cut (isBendersCutFamily_regretCut hΦfin hSub) hFeasB
    (isMinOn_regretMaster_to_benders hMin)
    ⟨⟨zStar, hzStar⟩, by dsimp only [v]; rw [regretCut_apply, hEqZ]⟩
  have hθEq : θStar = optDetValue Φ (worstCaseScenario l u xStar) :=
    neg_inj.mp (by simpa [v] using hExact.1)
  have hObjEq : regretMasterObj u xStar θStar = robustCost l u Φ xStar := by
    rw [regretMasterObj_apply, robustCost_eq_detSolutionCost_sub, hθEq]
  have hMinRobust : IsMinOn (robustCost l u Φ) Φ xStar := isMinOn_iff.mpr fun y hy ↦ by
    have h := isMinOn_iff.mp hExact.2 y hy
    rw [robustCost_eq_detSolutionCost_sub, robustCost_eq_detSolutionCost_sub]; linarith
  exact ⟨hθEq, hObjEq, hMinRobust⟩

/-- Full equivalence when `Γ = Φ`: on any nonempty finite family `Φ`, the infimum of the full
Benders master relaxation equals `optRobustCost l u Φ`. -/
theorem sInf_regretMaster_full_eq_optRobustCost (l u : E → ℝ) {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite) :
    sInf {v | ∃ x θ, regretMasterFeasible l u Φ Φ x θ ∧ v = regretMasterObj u x θ} =
      optRobustCost l u Φ := by
  refine le_antisymm ?_ ?_
  · rw [← regretMasterLowerBound_apply]
    exact regretMasterLowerBound_le_optRobustCost hΦne hΦfin Set.Subset.rfl hΦne
  obtain ⟨x₀, hx₀⟩ := hΦne
  have hΦne' : Φ.Nonempty := ⟨x₀, hx₀⟩
  have hNe : {v | ∃ x θ, regretMasterFeasible l u Φ Φ x θ ∧ v = regretMasterObj u x θ}.Nonempty :=
    ⟨regretMasterObj u x₀ (optDetValue Φ (worstCaseScenario l u x₀)), x₀,
      optDetValue Φ (worstCaseScenario l u x₀),
      regretMasterFeasible_self_optDetValue hΦfin Set.Subset.rfl hx₀, rfl⟩
  refine le_csInf hNe ?_
  rintro _ ⟨x, θ, hFeas, rfl⟩; rw [regretMasterFeasible_iff] at hFeas
  have hθ : θ ≤ optDetValue Φ (worstCaseScenario l u x) := le_optDetValue hΦne' hFeas.2
  have hOpt : optRobustCost l u Φ ≤ robustCost l u Φ x := optRobustCost_le_of_finite hΦfin hFeas.1
  rw [robustCost_eq_detSolutionCost_sub] at hOpt; rw [regretMasterObj_apply]; linarith

/-- Unboundedness when `Γ = ∅`: if `Φ` is nonempty, the Benders master relaxation with empty
cut pool `Γ = ∅` is not bounded below. -/
theorem not_bddBelow_regretMaster_empty (l u : E → ℝ) {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) :
    ¬ BddBelow {v | ∃ x θ, regretMasterFeasible l u Φ ∅ x θ ∧ v = regretMasterObj u x θ} := by
  rintro ⟨M, hM⟩; obtain ⟨x₀, hx₀⟩ := hΦne
  let θ₀ : ℝ := detSolutionCost u x₀ - M + 1
  have hFeas : regretMasterFeasible l u Φ ∅ x₀ θ₀ :=
    regretMasterFeasible_iff.mpr ⟨hx₀, fun _ hEmpty ↦ False.elim hEmpty⟩
  have hLe : M ≤ regretMasterObj u x₀ θ₀ := hM ⟨x₀, θ₀, hFeas, rfl⟩
  rw [regretMasterObj_apply] at hLe; dsimp [θ₀] at hLe; linarith

/-- Finite termination and global optimality of the Benders cutting-plane loop for interval-data
min-max regret optimization, derived from `Optimization.cuttingPlane_finite_termination`. -/
theorem regretBenders_finite_termination {l u : E → ℝ} {Φ : Set (Finset E)}
    (hΦfin : Φ.Finite) {x : ℕ → Finset E} {θ : ℕ → ℝ} {z : ℕ → Finset E}
    (hxMem : ∀ t, x t ∈ Φ) (hzMem : ∀ t, z t ∈ Φ)
    (hzOpt : ∀ t, IsMinOn (detSolutionCost (worstCaseScenario l u (x t))) Φ (z t))
    (hMasterMin : ∀ t, ∀ y ∈ Φ, regretMasterObj u (x t) (θ t) ≤ robustCost l u Φ y)
    (hCut : ∀ s t, s < t →
      optDetValue Φ (worstCaseScenario l u (x s)) < θ s →
      θ t ≤ detSolutionCost (worstCaseScenario l u (x t)) (z s)) :
    let nonterm : Set ℕ := {t | optDetValue Φ (worstCaseScenario l u (x t)) < θ t}
    Set.InjOn z nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ Φ.ncard ∧
      (∃ T ≤ Φ.ncard, x T ∈ Φ ∧ θ T ≤ optDetValue Φ (worstCaseScenario l u (x T)) ∧
        regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) ∧
        IsMinOn (robustCost l u Φ) Φ (x T)) ∧
      (∀ T, θ T ≤ optDetValue Φ (worstCaseScenario l u (x T)) →
        regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) ∧
        IsMinOn (robustCost l u Φ) Φ (x T)) := by
  intro nonterm
  let done : ℕ → Prop := fun t ↦ θ t ≤ optDetValue Φ (worstCaseScenario l u (x t))
  have hNotDone : ∀ t, ¬ done t ↔ optDetValue Φ (worstCaseScenario l u (x t)) < θ t :=
    fun _ ↦ not_le
  have hCP := cuttingPlane_finite_termination hΦfin (regretCut l u) x (fun t ↦ -θ t) z done
    (fun s t hst hs ↦ by
      rw [regretCut_apply, neg_le_neg_iff]; exact hCut s t hst ((hNotDone s).mp hs))
    (fun t ht ↦ ⟨hzMem t, by
      rw [regretCut_apply, neg_lt_neg_iff,
        ← optDetValue_eq_detSolutionCost_of_isMinOn (hzMem t) (hzOpt t)]
      exact (hNotDone t).mp ht⟩)
  have hNontermEq : nonterm = {t | ¬ done t} := by ext t; exact (hNotDone t).symm
  have hOpt : ∀ T, θ T ≤ optDetValue Φ (worstCaseScenario l u (x T)) →
      regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) ∧
      IsMinOn (robustCost l u Φ) Φ (x T) := by
    intro T hDone
    have hGe : robustCost l u Φ (x T) ≤ regretMasterObj u (x T) (θ T) := by
      rw [robustCost_eq_detSolutionCost_sub, regretMasterObj_apply]; linarith
    have hEq : regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) :=
      le_antisymm (hMasterMin T (x T) (hxMem T)) hGe
    refine ⟨hEq, fun y hy ↦ ?_⟩; rw [← hEq]; exact hMasterMin T y hy
  rcases hCP with ⟨hInj, hFin, hCard, T, hTLe, hDoneT⟩
  rw [← hNontermEq] at hInj hFin hCard
  obtain ⟨hEqT, hMinT⟩ := hOpt T hDoneT
  exact ⟨hInj, hFin, hCard, ⟨T, hTLe, hxMem T, hDoneT, hEqT, hMinT⟩, hOpt⟩

/-- Finite termination and global optimality of the Benders cutting-plane loop driven by an
explicit cut-pool sequence `Γ : ℕ → Set (Finset E)`. -/
theorem regretBenders_finite_termination_of_master {l u : E → ℝ} {Φ : Set (Finset E)}
    (hΦfin : Φ.Finite) {Γ : ℕ → Set (Finset E)} {x : ℕ → Finset E} {θ : ℕ → ℝ} {z : ℕ → Finset E}
    (hΓSub : ∀ t, Γ t ⊆ Φ) (hMasterFeas : ∀ t, regretMasterFeasible l u Φ (Γ t) (x t) (θ t))
    (hMasterIsMin : ∀ t, IsMinOn (fun p : Finset E × ℝ ↦ regretMasterObj u p.1 p.2)
      {p | regretMasterFeasible l u Φ (Γ t) p.1 p.2} (x t, θ t))
    (hzMem : ∀ t, z t ∈ Φ)
    (hzOpt : ∀ t, IsMinOn (detSolutionCost (worstCaseScenario l u (x t))) Φ (z t))
    (hAddCut : ∀ s t, s < t → optDetValue Φ (worstCaseScenario l u (x s)) < θ s → z s ∈ Γ t) :
    let nonterm : Set ℕ := {t | optDetValue Φ (worstCaseScenario l u (x t)) < θ t}
    Set.InjOn z nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ Φ.ncard ∧
      (∃ T ≤ Φ.ncard, x T ∈ Φ ∧ θ T ≤ optDetValue Φ (worstCaseScenario l u (x T)) ∧
        regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) ∧
        IsMinOn (robustCost l u Φ) Φ (x T)) ∧
      (∀ T, θ T ≤ optDetValue Φ (worstCaseScenario l u (x T)) →
        regretMasterObj u (x T) (θ T) = robustCost l u Φ (x T) ∧
        IsMinOn (robustCost l u Φ) Φ (x T)) :=
  regretBenders_finite_termination hΦfin
    (fun t ↦ (regretMasterFeasible_iff.mp (hMasterFeas t)).1) hzMem hzOpt
    (fun t _ hy ↦ isMinOn_regretMaster_le_robustCost hΦfin (hΓSub t) (hMasterIsMin t) hy)
    (fun s t hst hs ↦ (regretMasterFeasible_iff.mp (hMasterFeas t)).2 (z s) (hAddCut s t hst hs))

end RegretBenders

/-! ### 5. Kasperski–Zieliński (2006) 2-approximation theorem -/

section KasperskiZielinski

variable {E : Type*} [DecidableEq E]

private lemma midpoint_elementwise_regret_bound {l u : ℝ} (hle : l ≤ u)
    (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if a then (if a then u else l) else 0) - (if b then (if a then u else l) else 0) ≤
      ((if c then (if c then u else l) else 0) - (if a then (if c then u else l) else 0)) +
      ((if c then (if c then u else l) else 0) - (if b then (if c then u else l) else 0)) -
      ((if c then l + u else 0) - (if a then l + u else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [ha, hb, hc, ↓reduceIte] <;> linarith

/-- Kasperski–Zieliński 2-approximation theorem (for arbitrary `∀ e, l e ≤ u e`, without
requiring `0 ≤ l`): any minimizer `xMid ∈ Φ` of `detSolutionCost (midpointScenario l u)` on `Φ`
has robust cost at most `2 * robustCost l u Φ xOpt` for every `xOpt ∈ Φ`. -/
theorem robustCost_le_two_mul_of_isMinOn_midpoint
    {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) {Φ : Set (Finset E)} (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite)
    {xMid xOpt : Finset E} (hxMid : xMid ∈ Φ)
    (hMidMin : IsMinOn (detSolutionCost (midpointScenario l u)) Φ xMid) (hxOpt : xOpt ∈ Φ) :
    robustCost l u Φ xMid ≤ 2 * robustCost l u Φ xOpt := by
  let c₁ := worstCaseScenario l u xMid; let c₂ := worstCaseScenario l u xOpt
  obtain ⟨z, hz, _, hzOpt⟩ := exists_optDetValue_eq_detSolutionCost_of_finite hΦne hΦfin c₁
  have hRobustMid : robustCost l u Φ xMid = detSolutionCost c₁ xMid - detSolutionCost c₁ z := by
    rw [robustCost_apply, scenarioRegret_apply, hzOpt]
  have hBoundMid : detSolutionCost c₂ xOpt - detSolutionCost c₂ xMid ≤ robustCost l u Φ xOpt := by
    rw [robustCost_apply, scenarioRegret_apply]
    linarith [optDetValue_le_of_finite hΦfin (c := c₂) hxMid]
  have hBoundZ : detSolutionCost c₂ xOpt - detSolutionCost c₂ z ≤ robustCost l u Φ xOpt := by
    rw [robustCost_apply, scenarioRegret_apply]
    linarith [optDetValue_le_of_finite hΦfin (c := c₂) hz]
  have hMidDouble :
      detSolutionCost (fun e ↦ l e + u e) xMid ≤ detSolutionCost (fun e ↦ l e + u e) xOpt := by
    have hMul := mul_le_mul_of_nonneg_left (hMidMin hxOpt) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← detSolutionCost_const_mul, ← detSolutionCost_const_mul] at hMul
    have hEq : (fun e ↦ (2 : ℝ) * midpointScenario l u e) = fun e ↦ l e + u e := by
      ext e; rw [midpointScenario_apply]; ring
    rw [hEq] at hMul; exact hMul
  let S : Finset E := xMid ∪ z ∪ xOpt
  have hSubMid : xMid ⊆ S := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hSubZ : z ⊆ S := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hRewrite (f : E → ℝ) {A : Finset E} (hSub : A ⊆ S) :
      detSolutionCost f A = ∑ e ∈ S, if e ∈ A then f e else 0 := by
    rw [detSolutionCost_apply, ← Finset.sum_filter]
    congr 1; ext e; simp only [Finset.mem_filter]; exact ⟨fun he ↦ ⟨hSub he, he⟩, fun h ↦ h.2⟩
  have hElem :
      (detSolutionCost c₁ xMid - detSolutionCost c₁ z) ≤
        (detSolutionCost c₂ xOpt - detSolutionCost c₂ xMid) +
        (detSolutionCost c₂ xOpt - detSolutionCost c₂ z) -
        (detSolutionCost (fun e ↦ l e + u e) xOpt - detSolutionCost (fun e ↦ l e + u e) xMid) := by
    rw [hRewrite c₁ hSubMid, hRewrite c₁ hSubZ, hRewrite c₂ Finset.subset_union_right,
      hRewrite c₂ hSubMid, hRewrite c₂ hSubZ,
      hRewrite (fun e ↦ l e + u e) Finset.subset_union_right,
      hRewrite (fun e ↦ l e + u e) hSubMid]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ ↦ by
      simpa [c₁, c₂, worstCaseScenario_apply] using
        midpoint_elementwise_regret_bound (hle e) (e ∈ xMid) (e ∈ z) (e ∈ xOpt)
  linarith

/-- Global 2-approximation guarantee for the midpoint heuristic: under `∀ e, l e ≤ u e`,
`Φ.Nonempty`, and `Φ.Finite`, `robustCost l u Φ xMid ≤ 2 * optRobustCost l u Φ`. -/
theorem robustCost_le_two_mul_opt_of_isMinOn_midpoint
    {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) {Φ : Set (Finset E)} (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite)
    {xMid : Finset E} (hxMid : xMid ∈ Φ)
    (hMidMin : IsMinOn (detSolutionCost (midpointScenario l u)) Φ xMid) :
    robustCost l u Φ xMid ≤ 2 * optRobustCost l u Φ := by
  have hDiv : robustCost l u Φ xMid / 2 ≤ optRobustCost l u Φ :=
    le_optRobustCost hΦne fun _ hxOpt ↦ by
      linarith [robustCost_le_two_mul_of_isMinOn_midpoint hle hΦne hΦfin hxMid hMidMin hxOpt]
  linarith

/-- Mean-Upper heuristic 2-approximation bound:
`min (robustCost l u Φ xMid) (robustCost l u Φ xUpper) ≤ 2 * optRobustCost l u Φ`. -/
theorem robustCost_min_mid_upper_le
    {l u : E → ℝ} (hle : ∀ e, l e ≤ u e) {Φ : Set (Finset E)} (hΦne : Φ.Nonempty) (hΦfin : Φ.Finite)
    {xMid : Finset E} (hxMid : xMid ∈ Φ)
    (hMidMin : IsMinOn (detSolutionCost (midpointScenario l u)) Φ xMid) (xUpper : Finset E) :
    min (robustCost l u Φ xMid) (robustCost l u Φ xUpper) ≤ 2 * optRobustCost l u Φ :=
  le_trans (min_le_left _ _)
    (robustCost_le_two_mul_opt_of_isMinOn_midpoint hle hΦne hΦfin hxMid hMidMin)

/-- When `xMid, xUpper ∈ Φ` (`Φ` finite), `optRobustCost l u Φ` bounds their min from below. -/
theorem optRobustCost_le_min_mid_upper
    {l u : E → ℝ} {Φ : Set (Finset E)} (hΦfin : Φ.Finite)
    {xMid xUpper : Finset E} (hxMid : xMid ∈ Φ) (hxUpper : xUpper ∈ Φ) :
    optRobustCost l u Φ ≤ min (robustCost l u Φ xMid) (robustCost l u Φ xUpper) :=
  le_min (optRobustCost_le_of_finite hΦfin hxMid) (optRobustCost_le_of_finite hΦfin hxUpper)

end KasperskiZielinski

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma optDetValue_eq_of_witness {E : Type*} {Φ : Set (Finset E)}
    (hΦne : Φ.Nonempty) {c : E → ℝ} {z : Finset E} {r : ℝ}
    (hΦfin : Φ.Finite) (hz : z ∈ Φ) (hEq : detSolutionCost c z = r)
    (hLe : ∀ y ∈ Φ, r ≤ detSolutionCost c y) : optDetValue Φ c = r :=
  le_antisymm (hEq ▸ optDetValue_le_of_finite hΦfin hz) (le_optDetValue hΦne hLe)

/-- Tightness witness for the factor `2` in `robustCost_le_two_mul_opt_of_isMinOn_midpoint`: on
`Fin 4` with `l ≡ 0`, `u ≡ 2`, and `Φ = {{0, 2}, {1, 3}, {2, 3}}`, the midpoint minimizer
`xMid = {0, 2}` has `robustCost l u Φ xMid = 4 = 2 * sInf (robustCost l u Φ '' Φ) > 0`. -/
theorem exists_robustCost_midpoint_eq_two_mul_opt :
    ∃ (l u : Fin 4 → ℝ) (Φ : Set (Finset (Fin 4))) (xMid : Finset (Fin 4)),
      (∀ e, 0 ≤ l e ∧ l e ≤ u e) ∧ Φ.Nonempty ∧ Φ.Finite ∧ xMid ∈ Φ ∧
      IsMinOn (detSolutionCost (midpointScenario l u)) Φ xMid ∧
      0 < sInf (robustCost l u Φ '' Φ) ∧
      robustCost l u Φ xMid = 2 * sInf (robustCost l u Φ '' Φ) := by
  let l : Fin 4 → ℝ := fun _ ↦ 0; let u : Fin 4 → ℝ := fun _ ↦ 2
  let x₀ : Finset (Fin 4) := {0, 2}; let x₁ : Finset (Fin 4) := {1, 3}
  let x₂ : Finset (Fin 4) := {2, 3}; let Φ : Set (Finset (Fin 4)) := {x₀, x₁, x₂}
  have hBounds : ∀ e, 0 ≤ l e ∧ l e ≤ u e := fun _ ↦ ⟨le_rfl, by norm_num [l, u]⟩
  have hΦne : Φ.Nonempty := ⟨x₀, by simp [Φ]⟩
  have hΦfin : Φ.Finite := ((Set.finite_singleton x₂).insert x₁).insert x₀
  have hMidVal : ∀ y ∈ Φ, detSolutionCost (midpointScenario l u) y = 2 := fun y hy ↦ by
    rcases hy with rfl | rfl | rfl <;>
      simp [detSolutionCost_apply, midpointScenario_apply, l, u, x₀, x₁, x₂]
  have hMidMin : IsMinOn (detSolutionCost (midpointScenario l u)) Φ x₀ :=
    isMinOn_iff.mpr fun y hy ↦ by rw [hMidVal x₀ (by simp [Φ]), hMidVal y hy]
  have hOptX₀ : optDetValue Φ (worstCaseScenario l u x₀) = 0 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₁ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁]) fun y hy ↦ by
        rcases hy with rfl | rfl | rfl <;>
          simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁, x₂]
  have hOptX₁ : optDetValue Φ (worstCaseScenario l u x₁) = 0 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₀ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁]) fun y hy ↦ by
        rcases hy with rfl | rfl | rfl <;>
          simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁, x₂]
  have hOptX₂ : optDetValue Φ (worstCaseScenario l u x₂) = 2 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₀ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₂]) fun y hy ↦ by
        rcases hy with rfl | rfl | rfl <;>
          simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁, x₂]
  have hRob₀ : robustCost l u Φ x₀ = 4 := by
    rw [robustCost_eq_detSolutionCost_sub, hOptX₀]; simp [detSolutionCost_apply, u, x₀]; norm_num
  have hRob₁ : robustCost l u Φ x₁ = 4 := by
    rw [robustCost_eq_detSolutionCost_sub, hOptX₁]; simp [detSolutionCost_apply, u, x₁]; norm_num
  have hRob₂ : robustCost l u Φ x₂ = 2 := by
    rw [robustCost_eq_detSolutionCost_sub, hOptX₂]; simp [detSolutionCost_apply, u, x₂]; norm_num
  have hsInf : sInf (robustCost l u Φ '' Φ) = 2 := by
    refine le_antisymm (hRob₂ ▸ csInf_le (hΦfin.image (robustCost l u Φ)).bddBelow
      ⟨x₂, by simp [Φ], rfl⟩) (le_csInf (hΦne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩; rcases hy with rfl | rfl | rfl <;> linarith [hRob₀, hRob₁, hRob₂]
  exact ⟨l, u, Φ, x₀, hBounds, hΦne, hΦfin, by simp [Φ], hMidMin,
    by rw [hsInf]; norm_num, by rw [hRob₀, hsInf]; norm_num⟩

/-- Unboundedness witness for the upper-scenario heuristic on `Fin 2`: for every `C : ℝ`, there
exists an instance with `0 < l e ≤ u e` whose unique upper-scenario minimizer `xUpper` satisfies
`C * sInf (robustCost l u Φ '' Φ) < robustCost l u Φ xUpper`. -/
theorem exists_upperHeuristic_unbounded_ratio (C : ℝ) :
    ∃ (l u : Fin 2 → ℝ) (Φ : Set (Finset (Fin 2))) (xUpper : Finset (Fin 2)),
      (∀ e, 0 < l e ∧ l e ≤ u e) ∧ Φ.Nonempty ∧ Φ.Finite ∧ xUpper ∈ Φ ∧
      IsMinOn (detSolutionCost u) Φ xUpper ∧
      (∀ y ∈ Φ, IsMinOn (detSolutionCost u) Φ y → y = xUpper) ∧
      0 < sInf (robustCost l u Φ '' Φ) ∧
      C * sInf (robustCost l u Φ '' Φ) < robustCost l u Φ xUpper := by
  let K : ℝ := max C 0 + 2
  have hK2 : 2 ≤ K := by dsimp [K]; linarith [le_max_right C 0]
  have hKC : C + 1 ≤ K - 1 := by dsimp [K]; linarith [le_max_left C 0]
  let l : Fin 2 → ℝ := ![K, 1]; let u : Fin 2 → ℝ := ![K, K + 1]
  let x₀ : Finset (Fin 2) := {0}; let x₁ : Finset (Fin 2) := {1}
  let Φ : Set (Finset (Fin 2)) := {x₀, x₁}
  have hBounds : ∀ e, 0 < l e ∧ l e ≤ u e := fun e ↦ by fin_cases e <;> simp [l, u] <;> linarith
  have hΦne : Φ.Nonempty := ⟨x₀, by simp [Φ]⟩
  have hΦfin : Φ.Finite := (Set.finite_singleton x₁).insert x₀
  have hCostU₀ : detSolutionCost u x₀ = K := by simp [detSolutionCost_apply, u, x₀]
  have hCostU₁ : detSolutionCost u x₁ = K + 1 := by simp [detSolutionCost_apply, u, x₁]
  have hUpperMin : IsMinOn (detSolutionCost u) Φ x₀ := isMinOn_iff.mpr fun y hy ↦ by
    rcases hy with rfl | rfl; exacts [le_rfl, by linarith [hCostU₀, hCostU₁]]
  have hUpperUniq : ∀ y ∈ Φ, IsMinOn (detSolutionCost u) Φ y → y = x₀ := fun y hy hyMin ↦ by
    rcases hy with rfl | rfl
    · rfl
    · have hLe := isMinOn_iff.mp hyMin x₀ (by simp [Φ]); linarith [hCostU₀, hCostU₁]
  have hOpt₀ : optDetValue Φ (worstCaseScenario l u x₀) = 1 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₁ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁]) fun y hy ↦ (by
        rcases hy with rfl | rfl
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀]; linarith
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁])
  have hOpt₁ : optDetValue Φ (worstCaseScenario l u x₁) = K :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₀ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁]) fun y hy ↦ (by
        rcases hy with rfl | rfl
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₀, x₁]
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₁])
  have hRob₀ : robustCost l u Φ x₀ = K - 1 := by
    rw [robustCost_eq_detSolutionCost_sub, hCostU₀, hOpt₀]
  have hRob₁ : robustCost l u Φ x₁ = 1 := by
    rw [robustCost_eq_detSolutionCost_sub, hCostU₁, hOpt₁]; ring
  have hsInf : sInf (robustCost l u Φ '' Φ) = 1 := by
    refine le_antisymm (hRob₁ ▸ csInf_le (hΦfin.image (robustCost l u Φ)).bddBelow
      ⟨x₁, by simp [Φ], rfl⟩) (le_csInf (hΦne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩; rcases hy with rfl | rfl <;> linarith [hRob₀, hRob₁]
  exact ⟨l, u, Φ, x₀, hBounds, hΦne, hΦfin, by simp [Φ], hUpperMin, hUpperUniq,
    by rw [hsInf]; norm_num, by rw [hsInf, hRob₀]; linarith⟩

/-- Sharpness witness for `robustCost_mono_of_subset`: dropping `0 ≤ l` breaks superset
monotonicity on `Fin 2` with `l = ![1, -2]`, `u = ![1, -1]`, `Φ = {{0}, {0, 1}}`. -/
theorem exists_not_robustCost_mono_of_subset_neg :
    ∃ (l u : Fin 2 → ℝ) (Φ : Set (Finset (Fin 2))) (x₁ x₂ : Finset (Fin 2)),
      (∀ e, l e ≤ u e) ∧ Φ.Finite ∧ x₁ ∈ Φ ∧ x₁ ⊆ x₂ ∧
      robustCost l u Φ x₂ < robustCost l u Φ x₁ := by
  let l : Fin 2 → ℝ := ![1, -2]; let u : Fin 2 → ℝ := ![1, -1]
  let x₁ : Finset (Fin 2) := {0}; let x₂ : Finset (Fin 2) := {0, 1}
  let Φ : Set (Finset (Fin 2)) := {x₁, x₂}
  have hlu : ∀ e, l e ≤ u e := fun e ↦ by fin_cases e <;> norm_num [l, u]
  have hΦne : Φ.Nonempty := ⟨x₁, by simp [Φ]⟩
  have hΦfin : Φ.Finite := (Set.finite_singleton x₂).insert x₁
  have hSub : x₁ ⊆ x₂ := fun e he ↦ by
    simp only [x₁, x₂, Finset.mem_singleton, Finset.mem_insert] at he ⊢; exact Or.inl he
  have hOpt₁ : optDetValue Φ (worstCaseScenario l u x₁) = -1 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₂ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₁, x₂]; norm_num)
      fun y hy ↦ (by
        rcases hy with rfl | rfl
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₁]
        · simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₁, x₂]; norm_num)
  have hOpt₂ : optDetValue Φ (worstCaseScenario l u x₂) = 0 :=
    optDetValue_eq_of_witness hΦne hΦfin (show x₂ ∈ Φ by simp [Φ])
      (by simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₂])
      fun y hy ↦ by
        rcases hy with rfl | rfl <;>
          simp [detSolutionCost_apply, worstCaseScenario_apply, l, u, x₁, x₂]
  have hRob₁ : robustCost l u Φ x₁ = 2 := by
    rw [robustCost_eq_detSolutionCost_sub, hOpt₁]; simp [detSolutionCost_apply, u, x₁]; norm_num
  have hRob₂ : robustCost l u Φ x₂ = 0 := by
    rw [robustCost_eq_detSolutionCost_sub, hOpt₂]; simp [detSolutionCost_apply, u, x₂]
  exact ⟨l, u, Φ, x₁, x₂, hlu, hΦfin, by simp [Φ], hSub, by linarith⟩

end Witnesses

end Optimization
