module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Box-Constrained Weighted Logarithmic Water-Filling

Box-constrained weighted logarithmic water-filling over finite index sets `s : Finset ι`:

1. **Allocation and Total Budget Definitions**:
   - `Optimization.boxWaterfillingAlloc` and `Optimization.boxWaterLevelTotal`: closed-form
     box-clamped water-filling policy `min (u k) (max 0 (w k / lam - 1 / g k))` with
     nonnegativity, upper-cap bounds, and budget-set membership.
2. **Saturated-Cap Regime (`∑ k ∈ s, u k ≤ P`)**:
   - `Optimization.isMaxOn_boxWaterfilling_cap_log`,
     `Optimization.eq_on_of_isMaxOn_boxWaterfilling_cap`,
     `Optimization.isMaxOn_boxWaterfilling_cap_logb`, and
     `Optimization.eq_on_of_isMaxOn_boxWaterfilling_cap_logb`: global optimality and uniqueness on
     `s` of the upper-cap vector `u` when the total upper bound fits within the budget `P`.
3. **Water-Filling Regime (`0 < P < ∑ k ∈ s, u k`)**:
   - `Optimization.exists_boxWaterLevel`: Intermediate Value Theorem existence of a positive
     water level `lam > 0` satisfying `boxWaterLevelTotal w g u s lam = P`.
   - `Optimization.isMaxOn_boxWaterfilling_log`, `Optimization.isMaxOn_boxWaterfilling_logb`,
     `Optimization.eq_on_of_isMaxOn_boxWaterfilling`, and
     `Optimization.eq_on_of_isMaxOn_boxWaterfilling_logb`: global optimality and uniqueness on `s`
     over the box-constrained budget-capped orthant `{p | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧
     ∑ k ∈ s, p k ≤ P}`.
   - `Optimization.boxWaterfillingAlloc_eq_on_of_sum_eq`: primal uniqueness on `s` across any two
     positive water levels achieving the same budget total.
   - `Optimization.unique_boxWaterLevel_of_exists_strict`: uniqueness of the positive water level
     whenever at least one coordinate in `s` lies strictly between `0` and `u k₀`.
4. **Concrete `Fin 2` Witnesses**:
   - `Optimization.exists_boxWaterfilling_witness_fin2` and
     `Optimization.exists_nonunique_boxWaterLevel_witness_fin2`.

## Main declarations

- `Optimization.boxWaterfillingAlloc`, `Optimization.boxWaterfillingAlloc_def`,
  `Optimization.boxWaterfillingAlloc_apply`, `Optimization.boxWaterfillingAlloc_nonneg`,
  `Optimization.boxWaterfillingAlloc_le`.
- `Optimization.boxWaterLevelTotal`, `Optimization.boxWaterLevelTotal_def`,
  `Optimization.boxWaterLevelTotal_empty`, `Optimization.sum_boxWaterfillingAlloc`,
  `Optimization.boxWaterfillingAlloc_mem_feasible`.
- `Optimization.isMaxOn_boxWaterfilling_cap_log`,
  `Optimization.eq_on_of_isMaxOn_boxWaterfilling_cap`,
  `Optimization.isMaxOn_boxWaterfilling_cap_logb`,
  `Optimization.eq_on_of_isMaxOn_boxWaterfilling_cap_logb`.
- `Optimization.exists_boxWaterLevel`, `Optimization.isMaxOn_boxWaterfilling_log`,
  `Optimization.isMaxOn_boxWaterfilling_logb`, `Optimization.eq_on_of_isMaxOn_boxWaterfilling`,
  `Optimization.eq_on_of_isMaxOn_boxWaterfilling_logb`,
  `Optimization.boxWaterfillingAlloc_eq_on_of_sum_eq`,
  `Optimization.unique_boxWaterLevel_of_exists_strict`.
- `Optimization.exists_boxWaterfilling_witness_fin2`,
  `Optimization.exists_nonunique_boxWaterLevel_witness_fin2`.

## References

* Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, Qihui Wu, *Mission Efficiency Optimization in
  Low-Altitude Economy: Adaptive Power Allocation for Coordinating Heterogeneous Aircraft
  Swarms*, arXiv:2609.39776 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

section BoxWaterfilling

variable {ι : Type*}

/-- Coordinatewise box-constrained weighted water-filling allocation
`min (u k) (max 0 (w k / lam - 1 / g k))`. -/
noncomputable def boxWaterfillingAlloc (w g u : ι → ℝ) (lam : ℝ) (k : ι) : ℝ :=
  min (u k) (max 0 (w k / lam - 1 / g k))

/-- Definitional unfolding of `Optimization.boxWaterfillingAlloc`. -/
lemma boxWaterfillingAlloc_def (w g u : ι → ℝ) (lam : ℝ) :
    boxWaterfillingAlloc w g u lam = fun k ↦ min (u k) (max 0 (w k / lam - 1 / g k)) := by
  rfl

/-- Coordinate evaluation of `Optimization.boxWaterfillingAlloc`. -/
@[simp, grind =]
lemma boxWaterfillingAlloc_apply (w g u : ι → ℝ) (lam : ℝ) (k : ι) :
    boxWaterfillingAlloc w g u lam k = min (u k) (max 0 (w k / lam - 1 / g k)) := by
  rfl

/-- When `0 ≤ u k`, every coordinate of `Optimization.boxWaterfillingAlloc` is nonnegative. -/
theorem boxWaterfillingAlloc_nonneg (w g : ι → ℝ) {u : ι → ℝ} (lam : ℝ) {k : ι}
    (hu : 0 ≤ u k) :
    0 ≤ boxWaterfillingAlloc w g u lam k :=
  le_min hu (le_max_left _ _)

/-- Every coordinate of `Optimization.boxWaterfillingAlloc` is bounded above by `u k`. -/
theorem boxWaterfillingAlloc_le (w g u : ι → ℝ) (lam : ℝ) (k : ι) :
    boxWaterfillingAlloc w g u lam k ≤ u k :=
  min_le_left _ _

/-- Total box-constrained allocated budget `∑ k ∈ s, boxWaterfillingAlloc w g u lam k`
at water level `lam`. -/
noncomputable def boxWaterLevelTotal (w g u : ι → ℝ) (s : Finset ι) (lam : ℝ) : ℝ :=
  ∑ k ∈ s, boxWaterfillingAlloc w g u lam k

/-- Definitional unfolding of `Optimization.boxWaterLevelTotal`. -/
lemma boxWaterLevelTotal_def (w g u : ι → ℝ) (s : Finset ι) (lam : ℝ) :
    boxWaterLevelTotal w g u s lam = ∑ k ∈ s, boxWaterfillingAlloc w g u lam k := by
  rfl

/-- Box-constrained water-level total over the empty index set vanishes. -/
@[simp, grind =]
lemma boxWaterLevelTotal_empty (w g u : ι → ℝ) (lam : ℝ) :
    boxWaterLevelTotal w g u ∅ lam = 0 := by
  simp [boxWaterLevelTotal_def]

/-- Summing `Optimization.boxWaterfillingAlloc` over `s` recovers
`Optimization.boxWaterLevelTotal`. -/
theorem sum_boxWaterfillingAlloc (w g u : ι → ℝ) (s : Finset ι) (lam : ℝ) :
    ∑ k ∈ s, boxWaterfillingAlloc w g u lam k = boxWaterLevelTotal w g u s lam := by
  rfl

/-- When `0 ≤ u k` on `s` and `boxWaterLevelTotal w g u s lam = P`,
`Optimization.boxWaterfillingAlloc` belongs to the box-constrained budget-capped orthant
`{p | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P}`. -/
theorem boxWaterfillingAlloc_mem_feasible (w g : ι → ℝ) {u : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hu : ∀ k ∈ s, 0 ≤ u k) (htot : boxWaterLevelTotal w g u s lam = P) :
    boxWaterfillingAlloc w g u lam ∈
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P} :=
  ⟨fun k hk ↦ ⟨boxWaterfillingAlloc_nonneg w g lam (hu k hk), boxWaterfillingAlloc_le w g u lam k⟩,
    by rw [sum_boxWaterfillingAlloc, htot]⟩

private lemma sum_mul_logb_two_eq (w g p : ι → ℝ) (s : Finset ι) :
    ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) =
      (∑ k ∈ s, w k * Real.log (1 + g k * p k)) / Real.log 2 := by
  simp only [Real.logb, mul_div_assoc', ← Finset.sum_div]

private lemma cap_pointwise_log_le {wk gk uk pk : ℝ}
    (hwk : 0 < wk) (hgk : 0 < gk) (hpk0 : 0 ≤ pk) (hpku : pk ≤ uk) :
    wk * Real.log (1 + gk * pk) ≤ wk * Real.log (1 + gk * uk) := by
  have ha : 0 < 1 + gk * pk := by positivity
  have hab : 1 + gk * pk ≤ 1 + gk * uk := by
    linarith [mul_le_mul_of_nonneg_left hpku hgk.le]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) hwk.le

private lemma cap_pointwise_log_lt {wk gk uk pk : ℝ}
    (hwk : 0 < wk) (hgk : 0 < gk) (hpk0 : 0 ≤ pk) (hpku : pk ≤ uk) (hne : pk ≠ uk) :
    wk * Real.log (1 + gk * pk) < wk * Real.log (1 + gk * uk) := by
  have ha : 0 < 1 + gk * pk := by positivity
  have hlt : pk < uk := lt_of_le_of_ne hpku hne
  have hab : 1 + gk * pk < 1 + gk * uk := by
    linarith [mul_lt_mul_of_pos_left hlt hgk]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log ha hab) hwk

/-- Global optimality of the upper-cap vector `u` for weighted natural-logarithmic sum utility
over the box-constrained budget-capped orthant. -/
theorem isMaxOn_boxWaterfilling_cap_log {w g u : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P} u := by
  intro p hp
  change ∑ k ∈ s, w k * Real.log (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.log (1 + g k * u k)
  exact Finset.sum_le_sum fun k hk ↦
    cap_pointwise_log_le (hw k hk) (hg k hk) (hp.1 k hk).1 (hp.1 k hk).2

/-- Uniqueness on `s` of the global maximizer `u` for weighted natural-logarithmic sum utility
in the saturated-cap regime `∑ k ∈ s, u k ≤ P`. -/
theorem eq_on_of_isMaxOn_boxWaterfilling_cap {w g u : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hcap : ∑ k ∈ s, u k ≤ P)
    {p : ι → ℝ}
    (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p u s := by
  intro k₀ hk₀
  by_contra hne
  have hlt : ∑ k ∈ s, w k * Real.log (1 + g k * p k) <
      ∑ k ∈ s, w k * Real.log (1 + g k * u k) :=
    Finset.sum_lt_sum
      (fun k hk ↦ cap_pointwise_log_le (hw k hk) (hg k hk) (hp.1 k hk).1 (hp.1 k hk).2)
      ⟨k₀, hk₀, cap_pointwise_log_lt (hw k₀ hk₀) (hg k₀ hk₀)
        (hp.1 k₀ hk₀).1 (hp.1 k₀ hk₀).2 hne⟩
  have hu_mem : u ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P} :=
    ⟨fun k hk ↦ ⟨hu k hk, le_rfl⟩, hcap⟩
  have hopt : ∑ k ∈ s, w k * Real.log (1 + g k * u k) ≤
      ∑ k ∈ s, w k * Real.log (1 + g k * p k) := hmax hu_mem
  linarith

/-- Global optimality of the upper-cap vector `u` for weighted base-2 logarithmic sum utility
over the box-constrained budget-capped orthant. -/
theorem isMaxOn_boxWaterfilling_cap_logb {w g u : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P} u := by
  intro p hp
  change ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.logb 2 (1 + g k * u k)
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq]
  exact div_le_div_of_nonneg_right
    (isMaxOn_boxWaterfilling_cap_log hw hg hp) (Real.log_pos one_lt_two).le

/-- Uniqueness on `s` of the global maximizer `u` for weighted base-2 logarithmic sum utility
in the saturated-cap regime `∑ k ∈ s, u k ≤ P`. -/
theorem eq_on_of_isMaxOn_boxWaterfilling_cap_logb {w g u : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hcap : ∑ k ∈ s, u k ≤ P)
    {p : ι → ℝ}
    (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p u s := by
  refine eq_on_of_isMaxOn_boxWaterfilling_cap hw hg hu hcap hp fun q hq ↦ ?_
  have hq' : ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k) ≤
      ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) := hmax hq
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq] at hq'
  exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hq'

private lemma continuousOn_boxWaterLevelTotal {w g u : ι → ℝ} {s : Finset ι} {a b : ℝ}
    (ha : 0 < a) :
    ContinuousOn (boxWaterLevelTotal w g u s) (Icc a b) := by
  refine continuousOn_finsetSum s fun k _ ↦
    (continuous_const.min (continuous_const.max continuous_id)).comp_continuousOn ?_
  exact (continuousOn_const.div continuousOn_id
    fun x (hx : x ∈ Icc a b) ↦ (lt_of_lt_of_le ha hx.1).ne').sub continuousOn_const

/-- Existence of a positive water level `lam > 0` satisfying
`boxWaterLevelTotal w g u s lam = P` in the interior budget regime `0 < P < ∑ k ∈ s, u k`. -/
theorem exists_boxWaterLevel {w g u : ι → ℝ} {s : Finset ι} {P : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hP : 0 < P) (hcap : P < ∑ k ∈ s, u k) :
    ∃ lam : ℝ, 0 < lam ∧ boxWaterLevelTotal w g u s lam = P := by
  have hs : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hcap
    linarith
  have ⟨k₀, hk₀⟩ := hs
  let lam₁ : ℝ := s.sup' hs fun k ↦ w k * g k
  have hlam₁_pos : 0 < lam₁ :=
    lt_of_lt_of_le (mul_pos (hw k₀ hk₀) (hg k₀ hk₀)) (Finset.le_sup' (fun k ↦ w k * g k) hk₀)
  have htot_lam₁ : boxWaterLevelTotal w g u s lam₁ = 0 := by
    rw [boxWaterLevelTotal_def]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : w k * g k ≤ lam₁ := Finset.le_sup' (fun j ↦ w j * g j) hk
    have hdiv : w k / lam₁ ≤ 1 / g k := by
      rw [div_le_div_iff₀ hlam₁_pos (hg k hk), one_mul]
      exact hle
    have hmax0 : max 0 (w k / lam₁ - 1 / g k) = 0 := max_eq_left (by linarith)
    rw [boxWaterfillingAlloc_apply, hmax0]
    exact min_eq_right (hu k hk)
  let lam₀ : ℝ := s.inf' hs fun k ↦ w k / (u k + 1 / g k)
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ w k / (u k + 1 / g k)
  have hden₁_pos : 0 < u k₁ + 1 / g k₁ :=
    add_pos_of_nonneg_of_pos (hu k₁ hk₁) (one_div_pos.mpr (hg k₁ hk₁))
  have hlam₀_pos : 0 < lam₀ := by
    dsimp only [lam₀]
    rw [hk₁_eq]
    exact div_pos (hw k₁ hk₁) hden₁_pos
  have hlam₀_le : lam₀ ≤ lam₁ := by
    have hden₀_pos : 0 < u k₀ + 1 / g k₀ :=
      add_pos_of_nonneg_of_pos (hu k₀ hk₀) (one_div_pos.mpr (hg k₀ hk₀))
    have hle_wg : w k₀ / (u k₀ + 1 / g k₀) ≤ w k₀ * g k₀ := by
      rw [div_le_iff₀ hden₀_pos]
      have hmul : w k₀ * g k₀ * (u k₀ + 1 / g k₀) = w k₀ * g k₀ * u k₀ + w k₀ := by
        field_simp [(hg k₀ hk₀).ne']
      have hnn : 0 ≤ w k₀ * g k₀ * u k₀ :=
        mul_nonneg (mul_pos (hw k₀ hk₀) (hg k₀ hk₀)).le (hu k₀ hk₀)
      linarith
    exact (Finset.inf'_le (fun k ↦ w k / (u k + 1 / g k)) hk₀).trans
      (hle_wg.trans (Finset.le_sup' (fun k ↦ w k * g k) hk₀))
  have htot_lam₀ : boxWaterLevelTotal w g u s lam₀ = ∑ k ∈ s, u k := by
    rw [boxWaterLevelTotal_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hden_pos : 0 < u k + 1 / g k :=
      add_pos_of_nonneg_of_pos (hu k hk) (one_div_pos.mpr (hg k hk))
    have hle_k : lam₀ ≤ w k / (u k + 1 / g k) :=
      Finset.inf'_le (fun j ↦ w j / (u j + 1 / g j)) hk
    have hmul_le : lam₀ * (u k + 1 / g k) ≤ w k := (le_div_iff₀ hden_pos).mp hle_k
    have hdiv_ge : u k + 1 / g k ≤ w k / lam₀ := (le_div_iff₀' hlam₀_pos).mpr hmul_le
    have hu_le : u k ≤ w k / lam₀ - 1 / g k := by linarith
    have hmax_eq : max 0 (w k / lam₀ - 1 / g k) = w k / lam₀ - 1 / g k :=
      max_eq_right ((hu k hk).trans hu_le)
    rw [boxWaterfillingAlloc_apply, hmax_eq]
    exact min_eq_left hu_le
  have hlow_le : boxWaterLevelTotal w g u s lam₁ ≤ P := by linarith [htot_lam₁]
  have hle_high : P ≤ boxWaterLevelTotal w g u s lam₀ := by linarith [htot_lam₀]
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hlam₀_le (continuousOn_boxWaterLevelTotal hlam₀_pos)
      ⟨hlow_le, hle_high⟩
  exact ⟨lam, lt_of_lt_of_le hlam₀_pos hlam_mem.1, hlam_eq⟩

private lemma boxWaterfilling_pointwise_bound {wk gk uk lam pk : ℝ}
    (hwk : 0 < wk) (hgk : 0 < gk) (huk : 0 ≤ uk) (hlam : 0 < lam)
    (hpk0 : 0 ≤ pk) (hpku : pk ≤ uk) :
    let pStar := min uk (max 0 (wk / lam - 1 / gk))
    wk * Real.log (1 + gk * pk) ≤ wk * Real.log (1 + gk * pStar) + lam * (pk - pStar) ∧
      (pk ≠ pStar →
        wk * Real.log (1 + gk * pk) < wk * Real.log (1 + gk * pStar) + lam * (pk - pStar)) := by
  intro pStar
  have hpStar0 : 0 ≤ pStar := le_min huk (le_max_left _ _)
  have ha : 0 < 1 + gk * pk := by positivity
  have hb : 0 < 1 + gk * pStar := by positivity
  have hlog_le : Real.log (1 + gk * pk) - Real.log (1 + gk * pStar) ≤
      gk * (pk - pStar) / (1 + gk * pStar) := by
    rw [← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : (1 + gk * pk) / (1 + gk * pStar) - 1 = gk * (pk - pStar) / (1 + gk * pStar) := by
      field_simp [hb.ne']
      ring
    linarith
  have hslope_le : (wk * gk / (1 + gk * pStar)) * (pk - pStar) ≤ lam * (pk - pStar) := by
    rcases le_total (wk / lam - 1 / gk) 0 with hle0 | hge0
    · have hp0 : pStar = 0 := by
        dsimp only [pStar]
        rw [max_eq_left hle0]
        exact min_eq_right huk
      have hwg : wk * gk ≤ lam := by
        have hdiv : wk / lam ≤ 1 / gk := by linarith
        rw [div_le_div_iff₀ hlam hgk, one_mul] at hdiv
        exact hdiv
      have hcoeff : wk * gk / (1 + gk * pStar) ≤ lam := by simpa [hp0] using hwg
      exact mul_le_mul_of_nonneg_right hcoeff (by linarith)
    · rcases le_total (wk / lam - 1 / gk) uk with hleu | hgeu
      · have hp_int : pStar = wk / lam - 1 / gk := by
          dsimp only [pStar]
          rw [max_eq_right hge0]
          exact min_eq_right hleu
        have hb_eq : 1 + gk * pStar = wk * gk / lam := by
          rw [hp_int]
          field_simp [hlam.ne', hgk.ne']
          ring
        have hcoeff : wk * gk / (1 + gk * pStar) = lam := by
          rw [hb_eq]
          field_simp [hlam.ne', hgk.ne', hwk.ne']
        rw [hcoeff]
      · have hp_cap : pStar = uk := by
          dsimp only [pStar]
          rw [max_eq_right hge0]
          exact min_eq_left hgeu
        have hlam_le : lam ≤ wk * gk / (1 + gk * pStar) := by
          have hb_cap : 0 < 1 + gk * uk := by positivity
          rw [hp_cap, le_div_iff₀ hb_cap]
          have hdiv : uk + 1 / gk ≤ wk / lam := by linarith
          have hmul : lam * (uk + 1 / gk) ≤ wk := (le_div_iff₀' hlam).mp hdiv
          have hmul' : lam * (1 + gk * uk) ≤ wk * gk := by
            have h1 := mul_le_mul_of_nonneg_right hmul hgk.le
            have h2 : lam * (uk + 1 / gk) * gk = lam * (1 + gk * uk) := by
              field_simp [hgk.ne']
              ring
            linarith
          linarith
        have hdiff_le : pk - pStar ≤ 0 := by linarith
        exact mul_le_mul_of_nonpos_right hlam_le hdiff_le
  have hmain_le : wk * Real.log (1 + gk * pk) ≤
      wk * Real.log (1 + gk * pStar) + lam * (pk - pStar) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hwk.le
    have hrew : wk * (gk * (pk - pStar) / (1 + gk * pStar)) =
        (wk * gk / (1 + gk * pStar)) * (pk - pStar) := by ring
    linarith
  refine ⟨hmain_le, fun hne ↦ ?_⟩
  have hab_ne : (1 + gk * pk) / (1 + gk * pStar) ≠ 1 := by
    intro heq
    have h1 : 1 + gk * pk = 1 + gk * pStar := (div_eq_one_iff_eq hb.ne').mp heq
    exact hne (mul_left_cancel₀ hgk.ne' (by linarith))
  have hlog_lt : Real.log (1 + gk * pk) - Real.log (1 + gk * pStar) <
      gk * (pk - pStar) / (1 + gk * pStar) := by
    rw [← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_lt_sub_one_of_pos (div_pos ha hb) hab_ne
    have h2 : (1 + gk * pk) / (1 + gk * pStar) - 1 = gk * (pk - pStar) / (1 + gk * pStar) := by
      field_simp [hb.ne']
      ring
    linarith
  have hmul_lt := mul_lt_mul_of_pos_left hlog_lt hwk
  have hrew : wk * (gk * (pk - pStar) / (1 + gk * pStar)) =
      (wk * gk / (1 + gk * pStar)) * (pk - pStar) := by ring
  linarith

private lemma boxWaterfilling_lagrangian_split (w g u p : ι → ℝ) (s : Finset ι) {P lam : ℝ}
    (htot : boxWaterLevelTotal w g u s lam = P) :
    ∑ k ∈ s, (w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k) +
        lam * (p k - boxWaterfillingAlloc w g u lam k)) =
      (∑ k ∈ s, w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k)) +
        lam * (∑ k ∈ s, p k - P) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_boxWaterfillingAlloc w g u s lam, htot]

/-- Global optimality of `Optimization.boxWaterfillingAlloc` for weighted natural-logarithmic sum
utility `p ↦ ∑ k ∈ s, w k * Real.log (1 + g k * p k)` on the box-constrained budget-capped
nonnegative orthant. -/
theorem isMaxOn_boxWaterfilling_log {w g u : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hlam : 0 < lam) (htot : boxWaterLevelTotal w g u s lam = P) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P}
      (boxWaterfillingAlloc w g u lam) := by
  intro p hp
  change ∑ k ∈ s, w k * Real.log (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k)
  have hsum_le : ∑ k ∈ s, w k * Real.log (1 + g k * p k) ≤
      ∑ k ∈ s, (w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k) +
        lam * (p k - boxWaterfillingAlloc w g u lam k)) :=
    Finset.sum_le_sum fun k hk ↦
      (boxWaterfilling_pointwise_bound (hw k hk) (hg k hk) (hu k hk) hlam
        (hp.1 k hk).1 (hp.1 k hk).2).1
  rw [boxWaterfilling_lagrangian_split w g u p s htot] at hsum_le
  have hbudget : lam * (∑ k ∈ s, p k - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hp.2)
  linarith

/-- Uniqueness on `s` of the global maximizer for weighted natural-logarithmic sum utility
in the box-constrained water-filling regime. -/
theorem eq_on_of_isMaxOn_boxWaterfilling {w g u : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hlam : 0 < lam) (htot : boxWaterLevelTotal w g u s lam = P)
    {p : ι → ℝ}
    (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.log (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p (boxWaterfillingAlloc w g u lam) s := by
  intro k₀ hk₀
  by_contra hne
  have hsum_lt : ∑ k ∈ s, w k * Real.log (1 + g k * p k) <
      ∑ k ∈ s, (w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k) +
        lam * (p k - boxWaterfillingAlloc w g u lam k)) :=
    Finset.sum_lt_sum
      (fun k hk ↦ (boxWaterfilling_pointwise_bound (hw k hk) (hg k hk) (hu k hk) hlam
        (hp.1 k hk).1 (hp.1 k hk).2).1)
      ⟨k₀, hk₀, (boxWaterfilling_pointwise_bound (hw k₀ hk₀) (hg k₀ hk₀) (hu k₀ hk₀) hlam
        (hp.1 k₀ hk₀).1 (hp.1 k₀ hk₀).2).2 hne⟩
  rw [boxWaterfilling_lagrangian_split w g u p s htot] at hsum_lt
  have hbudget : lam * (∑ k ∈ s, p k - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hp.2)
  have hopt := hmax (boxWaterfillingAlloc_mem_feasible w g hu htot)
  change ∑ k ∈ s, w k * Real.log (1 + g k * boxWaterfillingAlloc w g u lam k) ≤
      ∑ k ∈ s, w k * Real.log (1 + g k * p k) at hopt
  linarith

/-- Global optimality of `Optimization.boxWaterfillingAlloc` for weighted base-2 logarithmic sum
utility `p ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k)` on the box-constrained budget-capped
nonnegative orthant. -/
theorem isMaxOn_boxWaterfilling_logb {w g u : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hlam : 0 < lam) (htot : boxWaterLevelTotal w g u s lam = P) :
    IsMaxOn (fun p : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k))
      {p : ι → ℝ | (∀ k ∈ s, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k ∈ s, p k ≤ P}
      (boxWaterfillingAlloc w g u lam) := by
  intro p hp
  change ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) ≤
    ∑ k ∈ s, w k * Real.logb 2 (1 + g k * boxWaterfillingAlloc w g u lam k)
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq]
  exact div_le_div_of_nonneg_right
    (isMaxOn_boxWaterfilling_log hw hg hu hlam htot hp) (Real.log_pos one_lt_two).le

/-- Uniqueness on `s` of the global maximizer for weighted base-2 logarithmic sum utility
in the box-constrained water-filling regime. -/
theorem eq_on_of_isMaxOn_boxWaterfilling_logb {w g u : ι → ℝ} {s : Finset ι} {P lam : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hg : ∀ k ∈ s, 0 < g k) (hu : ∀ k ∈ s, 0 ≤ u k)
    (hlam : 0 < lam) (htot : boxWaterLevelTotal w g u s lam = P)
    {p : ι → ℝ}
    (hp : p ∈ {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P})
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k))
      {q : ι → ℝ | (∀ k ∈ s, 0 ≤ q k ∧ q k ≤ u k) ∧ ∑ k ∈ s, q k ≤ P} p) :
    Set.EqOn p (boxWaterfillingAlloc w g u lam) s := by
  refine eq_on_of_isMaxOn_boxWaterfilling hw hg hu hlam htot hp fun q hq ↦ ?_
  have hq' : ∑ k ∈ s, w k * Real.logb 2 (1 + g k * q k) ≤
      ∑ k ∈ s, w k * Real.logb 2 (1 + g k * p k) := hmax hq
  rw [sum_mul_logb_two_eq, sum_mul_logb_two_eq] at hq'
  exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hq'

private lemma boxWaterfillingAlloc_antitone_on {w g u : ι → ℝ} {s : Finset ι}
    (hw : ∀ k ∈ s, 0 < w k) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    ∀ k ∈ s, boxWaterfillingAlloc w g u lam₂ k ≤ boxWaterfillingAlloc w g u lam₁ k := by
  intro k hk
  exact min_le_min_left (u k) (max_le_max_left 0
    (sub_le_sub_right (div_le_div_of_nonneg_left (hw k hk).le hlam₁ hle) _))

/-- Primal uniqueness on `s`: any two positive water levels `lam₁, lam₂ > 0` achieving the same
total allocation `boxWaterLevelTotal w g u s lamᵢ = P` induce identical coordinatewise
allocations on `s`. -/
theorem boxWaterfillingAlloc_eq_on_of_sum_eq {w g u : ι → ℝ} {s : Finset ι} {P lam₁ lam₂ : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (htot₁ : boxWaterLevelTotal w g u s lam₁ = P)
    (htot₂ : boxWaterLevelTotal w g u s lam₂ = P) :
    Set.EqOn (boxWaterfillingAlloc w g u lam₁) (boxWaterfillingAlloc w g u lam₂) s := by
  rcases le_total lam₁ lam₂ with hle | hle
  · have hpoint := boxWaterfillingAlloc_antitone_on (g := g) (u := u) hw hlam₁ hle
    have hsum : ∑ k ∈ s, boxWaterfillingAlloc w g u lam₂ k =
        ∑ k ∈ s, boxWaterfillingAlloc w g u lam₁ k := by
      rw [sum_boxWaterfillingAlloc, sum_boxWaterfillingAlloc, htot₁, htot₂]
    intro k hk
    exact ((Finset.sum_eq_sum_iff_of_le hpoint).mp hsum k hk).symm
  · have hpoint := boxWaterfillingAlloc_antitone_on (g := g) (u := u) hw hlam₂ hle
    have hsum : ∑ k ∈ s, boxWaterfillingAlloc w g u lam₁ k =
        ∑ k ∈ s, boxWaterfillingAlloc w g u lam₂ k := by
      rw [sum_boxWaterfillingAlloc, sum_boxWaterfillingAlloc, htot₁, htot₂]
    intro k hk
    exact (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum k hk

private lemma eq_sub_of_boxWaterfillingAlloc_strict {w g u : ι → ℝ} {lam : ℝ} {k : ι}
    (hpos : 0 < boxWaterfillingAlloc w g u lam k)
    (hlt : boxWaterfillingAlloc w g u lam k < u k) :
    boxWaterfillingAlloc w g u lam k = w k / lam - 1 / g k := by
  rw [boxWaterfillingAlloc_apply] at hpos hlt ⊢
  have hmax_lt : max 0 (w k / lam - 1 / g k) < u k := by
    by_contra hle
    push Not at hle
    rw [min_eq_left hle] at hlt
    exact lt_irrefl _ hlt
  rw [min_eq_right hmax_lt.le] at hpos ⊢
  have hsub_pos : 0 < w k / lam - 1 / g k := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hpos
    exact lt_irrefl _ hpos
  exact max_eq_right hsub_pos.le

/-- Uniqueness of the positive water level `lam > 0` whenever at least one coordinate `k₀ ∈ s`
lies strictly in the interior `(0, u k₀)` of its box interval. -/
theorem unique_boxWaterLevel_of_exists_strict {w g u : ι → ℝ} {s : Finset ι}
    {P lam₁ lam₂ : ℝ} (hw : ∀ k ∈ s, 0 < w k)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (htot₁ : boxWaterLevelTotal w g u s lam₁ = P)
    (htot₂ : boxWaterLevelTotal w g u s lam₂ = P)
    {k₀ : ι} (hk₀ : k₀ ∈ s)
    (hpos : 0 < boxWaterfillingAlloc w g u lam₁ k₀)
    (hlt : boxWaterfillingAlloc w g u lam₁ k₀ < u k₀) :
    lam₁ = lam₂ := by
  have heq_alloc : boxWaterfillingAlloc w g u lam₁ k₀ = boxWaterfillingAlloc w g u lam₂ k₀ :=
    boxWaterfillingAlloc_eq_on_of_sum_eq hw hlam₁ hlam₂ htot₁ htot₂ hk₀
  have h1 := eq_sub_of_boxWaterfillingAlloc_strict hpos hlt
  have h2 := eq_sub_of_boxWaterfillingAlloc_strict (heq_alloc ▸ hpos) (heq_alloc ▸ hlt)
  have hdiv : w k₀ / lam₁ = w k₀ / lam₂ := by linarith
  have hwk₀ : w k₀ ≠ 0 := (hw k₀ hk₀).ne'
  field_simp [hwk₀, hlam₁.ne', hlam₂.ne'] at hdiv
  exact hdiv.symm

end BoxWaterfilling

section Witnesses

/-- Concrete `Fin 2` box-constrained water-filling witness with weights `(2, 1)`, unit gains
`(1, 1)`, box caps `(1, 1)`, budget `P = 3 / 2`, unique water level `lam = 2 / 3`, upper-saturated
first coordinate `p* 0 = 1`, strictly interior second coordinate `p* 1 = 1 / 2`, and unique
global optimality for both `Real.log` and `Real.logb 2`. -/
theorem exists_boxWaterfilling_witness_fin2 :
    ∃ (w g u : Fin 2 → ℝ) (P lam : ℝ),
      (∀ k : Fin 2, 0 < w k) ∧ (∀ k : Fin 2, 0 < g k) ∧ (∀ k : Fin 2, 0 ≤ u k) ∧
      0 < P ∧ P < ∑ k : Fin 2, u k ∧ 0 < lam ∧
      boxWaterLevelTotal w g u Finset.univ lam = P ∧
      boxWaterfillingAlloc w g u lam 0 = 1 ∧
      boxWaterfillingAlloc w g u lam 1 = 1 / 2 ∧
      (∀ lam' : ℝ, 0 < lam' → boxWaterLevelTotal w g u Finset.univ lam' = P → lam' = lam) ∧
      IsMaxOn (fun p : Fin 2 → ℝ ↦ ∑ k : Fin 2, w k * Real.log (1 + g k * p k))
        {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k : Fin 2, p k ≤ P}
        (boxWaterfillingAlloc w g u lam) ∧
      IsMaxOn (fun p : Fin 2 → ℝ ↦ ∑ k : Fin 2, w k * Real.logb 2 (1 + g k * p k))
        {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k : Fin 2, p k ≤ P}
        (boxWaterfillingAlloc w g u lam) := by
  let w : Fin 2 → ℝ := ![2, 1]
  let g : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![1, 1]
  have hw : ∀ k : Fin 2, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hg : ∀ k : Fin 2, 0 < g k := fun k ↦ by fin_cases k <;> norm_num [g]
  have hu : ∀ k : Fin 2, 0 ≤ u k := fun k ↦ by fin_cases k <;> norm_num [u]
  have hP_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hcap : (3 / 2 : ℝ) < ∑ k : Fin 2, u k := by
    simp [Fin.sum_univ_two, u]
    norm_num
  have hlam_pos : (0 : ℝ) < 2 / 3 := by norm_num
  have hp0 : boxWaterfillingAlloc w g u (2 / 3) 0 = 1 := by
    simp [w, g, u]
    norm_num
  have hp1 : boxWaterfillingAlloc w g u (2 / 3) 1 = 1 / 2 := by
    simp [w, g, u]
    norm_num
  have htot : boxWaterLevelTotal w g u Finset.univ (2 / 3) = 3 / 2 := by
    simp [boxWaterLevelTotal_def, Fin.sum_univ_two, w, g, u]
    norm_num
  have huniq : ∀ lam' : ℝ, 0 < lam' →
      boxWaterLevelTotal w g u Finset.univ lam' = 3 / 2 → lam' = 2 / 3 := by
    intro lam' hlam' htot'
    refine (unique_boxWaterLevel_of_exists_strict (s := Finset.univ) (fun k _ ↦ hw k)
      hlam_pos hlam' htot htot' (Finset.mem_univ 1) ?_ ?_).symm
    · rw [hp1]; norm_num
    · rw [hp1]; simp [u]; norm_num
  have hset :
      {p : Fin 2 → ℝ | (∀ k ∈ Finset.univ, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k : Fin 2, p k ≤ 3 / 2} =
      {p : Fin 2 → ℝ | (∀ k : Fin 2, 0 ≤ p k ∧ p k ≤ u k) ∧ ∑ k : Fin 2, p k ≤ 3 / 2} := by
    ext p
    simp
  have hlog := isMaxOn_boxWaterfilling_log (fun k _ ↦ hw k) (fun k _ ↦ hg k)
    (fun k _ ↦ hu k) hlam_pos htot
  have hlogb := isMaxOn_boxWaterfilling_logb (fun k _ ↦ hw k) (fun k _ ↦ hg k)
    (fun k _ ↦ hu k) hlam_pos htot
  rw [hset] at hlog hlogb
  exact ⟨w, g, u, 3 / 2, 2 / 3, hw, hg, hu, hP_pos, hcap, hlam_pos, htot, hp0, hp1,
    huniq, hlog, hlogb⟩

/-- Concrete `Fin 2` witness demonstrating non-uniqueness of the dual water level `lam > 0`
in the strict interior-budget regime `0 < P < ∑ k, u k` when no coordinate lies strictly inside
`(0, u k)`: with `w = (4, 1)`, `g = (1, 1)`, `u = (1, 1)`, and `P = 1`, both `lam₁ = 1` and
`lam₂ = 2` satisfy `boxWaterLevelTotal w g u Finset.univ lam = P` with identical primal
allocation `(1, 0)`. -/
theorem exists_nonunique_boxWaterLevel_witness_fin2 :
    ∃ (w g u : Fin 2 → ℝ) (P lam₁ lam₂ : ℝ),
      (∀ k : Fin 2, 0 < w k) ∧ (∀ k : Fin 2, 0 < g k) ∧ (∀ k : Fin 2, 0 ≤ u k) ∧
      0 < P ∧ P < ∑ k : Fin 2, u k ∧
      0 < lam₁ ∧ 0 < lam₂ ∧ lam₁ ≠ lam₂ ∧
      boxWaterLevelTotal w g u Finset.univ lam₁ = P ∧
      boxWaterLevelTotal w g u Finset.univ lam₂ = P ∧
      boxWaterfillingAlloc w g u lam₁ = boxWaterfillingAlloc w g u lam₂ := by
  let w : Fin 2 → ℝ := ![4, 1]
  let g : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![1, 1]
  have hw : ∀ k : Fin 2, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hg : ∀ k : Fin 2, 0 < g k := fun k ↦ by fin_cases k <;> norm_num [g]
  have hu : ∀ k : Fin 2, 0 ≤ u k := fun k ↦ by fin_cases k <;> norm_num [u]
  have hcap : (1 : ℝ) < ∑ k : Fin 2, u k := by
    simp [Fin.sum_univ_two, u]
  have htot₁ : boxWaterLevelTotal w g u Finset.univ 1 = 1 := by
    simp [boxWaterLevelTotal_def, Fin.sum_univ_two, w, g, u]
    norm_num
  have htot₂ : boxWaterLevelTotal w g u Finset.univ 2 = 1 := by
    simp [boxWaterLevelTotal_def, Fin.sum_univ_two, w, g, u]
    norm_num
  have halloc : boxWaterfillingAlloc w g u 1 = boxWaterfillingAlloc w g u 2 := by
    ext k
    fin_cases k <;> simp [w, g, u] <;> norm_num
  exact ⟨w, g, u, 1, 1, 2, hw, hg, hu, one_pos, hcap, one_pos, two_pos,
    by norm_num, htot₁, htot₂, halloc⟩

end Witnesses

end Optimization
