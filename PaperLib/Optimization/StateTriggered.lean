/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Combination

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# State-Triggered Constraints and Sigmoid Homotopy Approximations

Reusable Layer 3 optimization infrastructure for scalar and compound Boolean state-triggered
constraints (STCs), Big-$M$ mixed-integer switching formulations, and smooth RASHS/CSC sigmoid
homotopy approximations over finite index sets:

- **Scalar state-triggered constraints**: trigger-implication (`Optimization.IsTriggeredImplies`),
  slack (`Optimization.IsSlackSTC`), and slack-free minimum (`Optimization.IsMinSTC`)
  formulations, their three-way equivalence, and strict inclusion over the bidirectional
  complementarity constraint (`Optimization.BidirectionalLCP`).
- **Compound Boolean STCs**: exact continuous product, sum, sum-of-squares, slack, and extremal
  characterizations of `Optimization.IsAndAndSTC`, `Optimization.IsOrAndSTC`,
  `Optimization.IsAndOrSTC`, and `Optimization.IsOrOrSTC`.
- **Big-$M$ mixed-integer switching**: `Optimization.IsMipTriggered`, unconditional soundness for
  `AND-AND` switching, exact equivalence under box bounds `|q i| ≤ M` and `|c j| ≤ M`, and
  sharpness counterexamples when either bound fails even for `0 < M`.
- **Smooth sigmoid homotopies and normalized weights**: `Optimization.rashsSigmoid`,
  `Optimization.cscSigmoid`, the doubling identity `cscSigmoid q κ = rashsSigmoid q (2 * κ)`,
  strict `(0, 1)` bounds, zero-boundary evaluations, pointwise limits as `κ → +∞`, and
  convex-combination well-definedness of `Optimization.normalizedSigmoidWeight` in
  `convexHull ℝ (Set.range v)`.

## Main declarations

- `Optimization.IsTriggeredImplies`, `Optimization.IsSlackSTC`, `Optimization.IsMinSTC`,
  `Optimization.BidirectionalLCP`, `Optimization.isTriggeredImplies_iff_isSlackSTC`,
  `Optimization.isTriggeredImplies_iff_isMinSTC`,
  `Optimization.bidirectionalLCP_imp_isTriggeredImplies`,
  `Optimization.exists_isTriggeredImplies_not_bidirectionalLCP`.
- `Optimization.IsAndAndSTC`, `Optimization.IsOrAndSTC`, `Optimization.IsAndOrSTC`,
  `Optimization.IsOrOrSTC`, `Optimization.isAndAndSTC_iff_prod_min_mul`,
  `Optimization.isAndAndSTC_iff_min_sup'_mul`, `Optimization.isOrAndSTC_iff_sum_min_mul`,
  `Optimization.isOrAndSTC_iff_min_inf'_mul`, `Optimization.isAndOrSTC_iff_prod_min_mul_prod`,
  `Optimization.isAndOrSTC_iff_min_sup'_mul_inf'_abs`,
  `Optimization.isOrOrSTC_iff_sum_min_mul_prod`,
  `Optimization.isOrOrSTC_iff_min_inf'_mul_inf'_abs`.
- `Optimization.IsMipTriggered`, `Optimization.IsMipTriggered.isAndAndSTC`,
  `Optimization.IsAndAndSTC.exists_isMipTriggered`,
  `Optimization.isAndAndSTC_iff_exists_isMipTriggered`.
- `Optimization.rashsSigmoid`, `Optimization.cscSigmoid`, `Optimization.normalizedSigmoidWeight`,
  `Optimization.cscSigmoid_eq_rashsSigmoid_two_mul`, `Optimization.rashsSigmoid_pos`,
  `Optimization.rashsSigmoid_lt_one`, `Optimization.rashsSigmoid_at_zeros`,
  `Optimization.tendsto_rashsSigmoid_atTop_of_nonpos`,
  `Optimization.tendsto_rashsSigmoid_atTop_one_of_neg`,
  `Optimization.tendsto_rashsSigmoid_atTop_zero_of_pos`,
  `Optimization.normalizedSigmoidWeight_sum_eq_one`,
  `Optimization.sum_normalizedSigmoidWeight_smul_mem_convexHull`,
  `Optimization.sum_rashsSigmoid_pos`,
  `Optimization.sum_normalizedSigmoidWeight_rashsSigmoid_smul_mem_convexHull`,
  `Optimization.sum_normalizedSigmoidWeight_cscSigmoid_smul_mem_convexHull`.

## References

* Danylo Malyuta, Yue Yu, Purnanand Elango, Behçet Açıkmeşe, *Advances in Trajectory
  Optimization for Space Vehicle Control*, arXiv:2108.02335 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Optimization

/-! ### Scalar state-triggered constraints and bidirectional complementarity -/

section ScalarSTC

/-- Scalar trigger-implication state-triggered constraint: `q < 0 → c = 0`. -/
@[expose]
def IsTriggeredImplies (q c : ℝ) : Prop :=
  q < 0 → c = 0

/-- Definitional unfolding of `IsTriggeredImplies`. -/
lemma isTriggeredImplies_def (q c : ℝ) : IsTriggeredImplies q c = (q < 0 → c = 0) := rfl

@[simp, grind =]
lemma isTriggeredImplies_iff (q c : ℝ) : IsTriggeredImplies q c ↔ (q < 0 → c = 0) := Iff.rfl

/-- Slack formulation of a scalar state-triggered constraint: there exists `σ ≥ 0` such that
`0 ≤ q + σ` and `σ * c = 0`. -/
@[expose]
def IsSlackSTC (q c : ℝ) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ 0 ≤ q + σ ∧ σ * c = 0

/-- Definitional unfolding of `IsSlackSTC`. -/
lemma isSlackSTC_def (q c : ℝ) :
    IsSlackSTC q c = ∃ σ : ℝ, 0 ≤ σ ∧ 0 ≤ q + σ ∧ σ * c = 0 := rfl

@[simp, grind =]
lemma isSlackSTC_iff (q c : ℝ) :
    IsSlackSTC q c ↔ ∃ σ : ℝ, 0 ≤ σ ∧ 0 ≤ q + σ ∧ σ * c = 0 := Iff.rfl

/-- Slack-free minimum formulation of a scalar state-triggered constraint:
`-min 0 q * c = 0`. -/
@[expose]
def IsMinSTC (q c : ℝ) : Prop :=
  -min 0 q * c = 0

/-- Definitional unfolding of `IsMinSTC`. -/
lemma isMinSTC_def (q c : ℝ) : IsMinSTC q c = (-min 0 q * c = 0) := rfl

@[simp, grind =]
lemma isMinSTC_iff (q c : ℝ) : IsMinSTC q c ↔ -min 0 q * c = 0 := Iff.rfl

/-- Bidirectional complementarity constraint `q < 0 ↔ c = 0`, which strictly refines
`IsTriggeredImplies q c`. -/
@[expose]
def BidirectionalLCP (q c : ℝ) : Prop :=
  q < 0 ↔ c = 0

/-- Definitional unfolding of `BidirectionalLCP`. -/
lemma bidirectionalLCP_def (q c : ℝ) : BidirectionalLCP q c = (q < 0 ↔ c = 0) := rfl

@[simp, grind =]
lemma bidirectionalLCP_iff (q c : ℝ) : BidirectionalLCP q c ↔ (q < 0 ↔ c = 0) := Iff.rfl

/-- Equivalence between `IsTriggeredImplies` and the slack formulation `IsSlackSTC`. -/
theorem isTriggeredImplies_iff_isSlackSTC (q c : ℝ) :
    IsTriggeredImplies q c ↔ IsSlackSTC q c := by
  rw [isTriggeredImplies_iff, isSlackSTC_iff]
  constructor
  · intro h
    refine ⟨-min 0 q, neg_nonneg.mpr (min_le_left 0 q), ?_, ?_⟩
    · linarith [min_le_right 0 q]
    · rcases lt_or_ge q 0 with hq | hq
      · rw [h hq, mul_zero]
      · rw [min_eq_left hq, neg_zero, zero_mul]
  · rintro ⟨σ, _, hqσ, hσc⟩ hq
    have hσpos : 0 < σ := by linarith
    exact (mul_eq_zero.mp hσc).resolve_left hσpos.ne'

/-- Equivalence between `IsTriggeredImplies` and the slack-free formulation `IsMinSTC`. -/
theorem isTriggeredImplies_iff_isMinSTC (q c : ℝ) :
    IsTriggeredImplies q c ↔ IsMinSTC q c := by
  rw [isTriggeredImplies_iff, isMinSTC_iff]
  constructor
  · intro h
    rcases lt_or_ge q 0 with hq | hq
    · rw [h hq, mul_zero]
    · rw [min_eq_left hq, neg_zero, zero_mul]
  · intro hmin hq
    rw [min_eq_right hq.le] at hmin
    have hne : -q ≠ 0 := by linarith
    exact (mul_eq_zero.mp hmin).resolve_left hne

/-- Equivalence between the slack formulation `IsSlackSTC` and the slack-free minimum
formulation `IsMinSTC`. -/
theorem isSlackSTC_iff_isMinSTC (q c : ℝ) : IsSlackSTC q c ↔ IsMinSTC q c :=
  (isTriggeredImplies_iff_isSlackSTC q c).symm.trans (isTriggeredImplies_iff_isMinSTC q c)

/-- Bidirectional complementarity `q < 0 ↔ c = 0` implies the scalar STC `q < 0 → c = 0`. -/
theorem bidirectionalLCP_imp_isTriggeredImplies {q c : ℝ} (h : BidirectionalLCP q c) :
    IsTriggeredImplies q c :=
  ((bidirectionalLCP_iff q c).mp h).mp

/-- Strictness of the inclusion: `(q, c) = (1, 0)` satisfies `IsTriggeredImplies` (and hence
`IsSlackSTC` and `IsMinSTC`) while violating `BidirectionalLCP`. -/
theorem exists_isTriggeredImplies_not_bidirectionalLCP :
    ∃ q c : ℝ, IsTriggeredImplies q c ∧ ¬ BidirectionalLCP q c := by
  refine ⟨1, 0, ?_, ?_⟩
  · rw [isTriggeredImplies_iff]
    intro h
    norm_num at h
  · rw [bidirectionalLCP_iff]
    intro h
    have h1 : (1 : ℝ) < 0 := h.mpr rfl
    norm_num at h1

end ScalarSTC

/-! ### Compound Boolean state-triggered constraints -/

section CompoundSTC

variable {ι γ : Type*}

/-- Conjunctive--conjunctive (`AND--AND`) compound STC:
`(∀ i, q i < 0) → ∀ j, c j = 0`. -/
@[expose]
def IsAndAndSTC (q : ι → ℝ) (c : γ → ℝ) : Prop :=
  (∀ i, q i < 0) → ∀ j, c j = 0

/-- Definitional unfolding of `IsAndAndSTC`. -/
lemma isAndAndSTC_def (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c = ((∀ i, q i < 0) → ∀ j, c j = 0) := rfl

@[simp, grind =]
lemma isAndAndSTC_iff (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔ ((∀ i, q i < 0) → ∀ j, c j = 0) := Iff.rfl

/-- Disjunctive--conjunctive (`OR--AND`) compound STC:
`(∃ i, q i < 0) → ∀ j, c j = 0`. -/
@[expose]
def IsOrAndSTC (q : ι → ℝ) (c : γ → ℝ) : Prop :=
  (∃ i, q i < 0) → ∀ j, c j = 0

/-- Definitional unfolding of `IsOrAndSTC`. -/
lemma isOrAndSTC_def (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c = ((∃ i, q i < 0) → ∀ j, c j = 0) := rfl

@[simp, grind =]
lemma isOrAndSTC_iff (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ ((∃ i, q i < 0) → ∀ j, c j = 0) := Iff.rfl

/-- Conjunctive--disjunctive (`AND--OR`) compound STC:
`(∀ i, q i < 0) → ∃ j, c j = 0`. -/
@[expose]
def IsAndOrSTC (q : ι → ℝ) (c : γ → ℝ) : Prop :=
  (∀ i, q i < 0) → ∃ j, c j = 0

/-- Definitional unfolding of `IsAndOrSTC`. -/
lemma isAndOrSTC_def (q : ι → ℝ) (c : γ → ℝ) :
    IsAndOrSTC q c = ((∀ i, q i < 0) → ∃ j, c j = 0) := rfl

@[simp, grind =]
lemma isAndOrSTC_iff (q : ι → ℝ) (c : γ → ℝ) :
    IsAndOrSTC q c ↔ ((∀ i, q i < 0) → ∃ j, c j = 0) := Iff.rfl

/-- Disjunctive--disjunctive (`OR--OR`) compound STC:
`(∃ i, q i < 0) → ∃ j, c j = 0`. -/
@[expose]
def IsOrOrSTC (q : ι → ℝ) (c : γ → ℝ) : Prop :=
  (∃ i, q i < 0) → ∃ j, c j = 0

/-- Definitional unfolding of `IsOrOrSTC`. -/
lemma isOrOrSTC_def (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c = ((∃ i, q i < 0) → ∃ j, c j = 0) := rfl

@[simp, grind =]
lemma isOrOrSTC_iff (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c ↔ ((∃ i, q i < 0) → ∃ j, c j = 0) := Iff.rfl

private lemma neg_min_zero_nonneg (x : ℝ) : 0 ≤ -min 0 x :=
  neg_nonneg.mpr (min_le_left 0 x)

private lemma neg_min_zero_eq_zero_iff (x : ℝ) : -min 0 x = 0 ↔ 0 ≤ x := by
  rw [neg_eq_zero, min_eq_left_iff]

private lemma prod_neg_min_zero_eq_zero_iff [Fintype ι] (q : ι → ℝ) :
    (∏ i : ι, -min 0 (q i)) = 0 ↔ ∃ i, 0 ≤ q i := by
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, neg_min_zero_eq_zero_iff]

private lemma sum_neg_min_zero_eq_zero_iff [Fintype ι] (q : ι → ℝ) :
    (∑ i : ι, -min 0 (q i)) = 0 ↔ ∀ i, 0 ≤ q i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_min_zero_nonneg (q i)]
  simp only [Finset.mem_univ, true_imp_iff, neg_min_zero_eq_zero_iff]

private lemma sum_sq_eq_zero_iff [Fintype γ] (c : γ → ℝ) :
    (∑ j : γ, c j ^ 2) = 0 ↔ ∀ j, c j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff]

private lemma univ_sup'_lt_iff [Fintype ι] [Nonempty ι] (q : ι → ℝ) {b : ℝ} :
    Finset.univ.sup' Finset.univ_nonempty q < b ↔ ∀ i, q i < b := by
  simp only [Finset.sup'_lt_iff, Finset.mem_univ, true_imp_iff]

private lemma univ_inf'_lt_iff [Fintype ι] [Nonempty ι] (q : ι → ℝ) {b : ℝ} :
    Finset.univ.inf' Finset.univ_nonempty q < b ↔ ∃ i, q i < b := by
  simp only [Finset.inf'_lt_iff, Finset.mem_univ, true_and]

private lemma univ_inf'_abs_eq_zero_iff [Fintype γ] [Nonempty γ] (c : γ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |c j|) = 0 ↔ ∃ j, c j = 0 := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ |c j|)
  constructor
  · intro h
    refine ⟨j₀, abs_eq_zero.mp ?_⟩
    linarith
  · rintro ⟨j, hj⟩
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |c k|) ≤ |c j| :=
      Finset.inf'_le (fun k ↦ |c k|) (Finset.mem_univ j)
    have hge : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |c k|) := by
      rw [hmin]
      exact abs_nonneg _
    rw [hj, abs_zero] at hle
    exact le_antisymm hle hge

private lemma univ_inf'_sq_eq_zero_iff [Fintype γ] [Nonempty γ] (c : γ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c j ^ 2) = 0 ↔ ∃ j, c j = 0 := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ c j ^ 2)
  constructor
  · intro h
    refine ⟨j₀, sq_eq_zero_iff.mp ?_⟩
    linarith
  · rintro ⟨j, hj⟩
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ c k ^ 2) ≤ c j ^ 2 :=
      Finset.inf'_le (fun k ↦ c k ^ 2) (Finset.mem_univ j)
    have hge : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ c k ^ 2) := by
      rw [hmin]
      exact sq_nonneg _
    rw [hj, sq, mul_zero] at hle
    exact le_antisymm hle hge

/-- Exact continuous product characterization of `IsAndAndSTC`, valid on arbitrary finite `ι`
(including empty `ι`). -/
theorem isAndAndSTC_iff_prod_min_mul [Fintype ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔ ∀ j, (∏ i : ι, -min 0 (q i)) * c j = 0 := by
  rw [isAndAndSTC_iff]
  constructor
  · intro h j
    by_cases hneg : ∀ i, q i < 0
    · rw [h hneg j, mul_zero]
    · push Not at hneg
      rw [(prod_neg_min_zero_eq_zero_iff q).mpr hneg, zero_mul]
  · intro h hneg j
    have hne : (∏ i : ι, -min 0 (q i)) ≠ 0 := by
      intro hzero
      obtain ⟨i, hi⟩ := (prod_neg_min_zero_eq_zero_iff q).mp hzero
      exact absurd (hneg i) (not_lt_of_ge hi)
    exact (mul_eq_zero.mp (h j)).resolve_left hne

/-- Single-equation sum-of-squares characterization of `IsAndAndSTC` on finite `ι` and `γ`. -/
theorem isAndAndSTC_iff_prod_min_sum_sq [Fintype ι] [Fintype γ] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔ (∏ i : ι, -min 0 (q i)) * ∑ j : γ, c j ^ 2 = 0 := by
  rw [isAndAndSTC_iff_prod_min_mul, mul_eq_zero, sum_sq_eq_zero_iff]
  constructor
  · intro h
    by_cases hprod : (∏ i : ι, -min 0 (q i)) = 0
    · exact Or.inl hprod
    · exact Or.inr fun j ↦ (mul_eq_zero.mp (h j)).resolve_left hprod
  · rintro (hprod | hc) j
    · rw [hprod, zero_mul]
    · rw [hc j, mul_zero]

/-- Extremal `min`/`sup'` characterization of `IsAndAndSTC` when `ι` is nonempty. -/
theorem isAndAndSTC_iff_min_sup'_mul [Fintype ι] [Nonempty ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔
      ∀ j, -min 0 (Finset.univ.sup' Finset.univ_nonempty q) * c j = 0 := by
  rw [isAndAndSTC_iff, ← univ_sup'_lt_iff]
  constructor
  · intro h j
    exact (isTriggeredImplies_iff_isMinSTC _ _).mp (fun hlt ↦ h hlt j)
  · intro h hlt j
    exact (isTriggeredImplies_iff_isMinSTC _ _).mpr (h j) hlt

/-- Single-equation extremal sum-of-squares characterization of `IsAndAndSTC` when `ι` is
nonempty and `γ` is finite. -/
theorem isAndAndSTC_iff_min_sup'_sum_sq [Fintype ι] [Nonempty ι] [Fintype γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔
      -min 0 (Finset.univ.sup' Finset.univ_nonempty q) * ∑ j : γ, c j ^ 2 = 0 := by
  rw [isAndAndSTC_iff, ← univ_sup'_lt_iff, ← sum_sq_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

/-- Slack characterization of `IsAndAndSTC` via `Finset.univ.sup'` when `ι` is nonempty. -/
theorem isAndAndSTC_iff_exists_slack_sup' [Fintype ι] [Nonempty ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndAndSTC q c ↔
      ∃ σ : ℝ, 0 ≤ σ ∧ 0 ≤ Finset.univ.sup' Finset.univ_nonempty q + σ ∧ ∀ j, σ * c j = 0 := by
  rw [isAndAndSTC_iff_min_sup'_mul]
  constructor
  · intro h
    refine ⟨-min 0 (Finset.univ.sup' Finset.univ_nonempty q), neg_min_zero_nonneg _, ?_, h⟩
    linarith [min_le_right 0 (Finset.univ.sup' Finset.univ_nonempty q)]
  · rintro ⟨σ, _, hqσ, hσc⟩ j
    rcases lt_or_ge (Finset.univ.sup' Finset.univ_nonempty q) 0 with hlt | hge
    · have hσpos : 0 < σ := by linarith
      rw [(mul_eq_zero.mp (hσc j)).resolve_left hσpos.ne', mul_zero]
    · rw [min_eq_left hge, neg_zero, zero_mul]

/-- Scalar decomposition of `IsOrAndSTC` into coordinatewise `IsTriggeredImplies` conditions. -/
theorem isOrAndSTC_iff_forall_isTriggeredImplies (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ ∀ i j, IsTriggeredImplies (q i) (c j) := by
  rw [isOrAndSTC_iff]
  constructor
  · intro h i j hq
    exact h ⟨i, hq⟩ j
  · rintro h ⟨i, hq⟩ j
    exact h i j hq

/-- Coordinatewise slack-free minimum characterization of `IsOrAndSTC`. -/
theorem isOrAndSTC_iff_forall_min_mul (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ ∀ i j, -min 0 (q i) * c j = 0 := by
  rw [isOrAndSTC_iff_forall_isTriggeredImplies]
  simp only [isTriggeredImplies_iff_isMinSTC, isMinSTC_iff]

/-- Exact continuous sum characterization of `IsOrAndSTC` on finite `ι`. -/
theorem isOrAndSTC_iff_sum_min_mul [Fintype ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ ∀ j, (∑ i : ι, -min 0 (q i)) * c j = 0 := by
  rw [isOrAndSTC_iff]
  constructor
  · intro h j
    by_cases hex : ∃ i, q i < 0
    · rw [h hex j, mul_zero]
    · push Not at hex
      rw [(sum_neg_min_zero_eq_zero_iff q).mpr hex, zero_mul]
  · rintro h ⟨i, hqi⟩ j
    have hpos : 0 < ∑ k : ι, -min 0 (q k) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ ↦ neg_min_zero_nonneg (q k))
        (Finset.mem_univ i))
      linarith [min_eq_right hqi.le]
    exact (mul_eq_zero.mp (h j)).resolve_left hpos.ne'

/-- Single-equation sum-of-squares characterization of `IsOrAndSTC` on finite `ι` and `γ`. -/
theorem isOrAndSTC_iff_sum_min_sum_sq [Fintype ι] [Fintype γ] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ (∑ i : ι, -min 0 (q i)) * ∑ j : γ, c j ^ 2 = 0 := by
  rw [isOrAndSTC_iff_sum_min_mul, mul_eq_zero, sum_sq_eq_zero_iff]
  constructor
  · intro h
    by_cases hsum : (∑ i : ι, -min 0 (q i)) = 0
    · exact Or.inl hsum
    · exact Or.inr fun j ↦ (mul_eq_zero.mp (h j)).resolve_left hsum
  · rintro (hsum | hc) j
    · rw [hsum, zero_mul]
    · rw [hc j, mul_zero]

/-- Slack characterization of `IsOrAndSTC` on finite `ι` (valid even when `ι` is empty). -/
theorem isOrAndSTC_iff_exists_slack [Finite ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔ ∃ σ : ℝ, 0 ≤ σ ∧ (∀ i, 0 ≤ q i + σ) ∧ ∀ j, σ * c j = 0 := by
  let _instFintype : Fintype ι := Fintype.ofFinite ι
  rw [isOrAndSTC_iff_sum_min_mul]
  constructor
  · intro h
    refine ⟨∑ i : ι, -min 0 (q i), Finset.sum_nonneg fun i _ ↦ neg_min_zero_nonneg (q i), ?_, h⟩
    intro i
    have hle : -min 0 (q i) ≤ ∑ k : ι, -min 0 (q k) :=
      Finset.single_le_sum (fun k _ ↦ neg_min_zero_nonneg (q k)) (Finset.mem_univ i)
    linarith [min_le_right 0 (q i)]
  · rintro ⟨σ, _, hqσ, hσc⟩ j
    by_cases hex : ∃ i, q i < 0
    · obtain ⟨i, hi⟩ := hex
      have hσpos : 0 < σ := by linarith [hqσ i]
      rw [(mul_eq_zero.mp (hσc j)).resolve_left hσpos.ne', mul_zero]
    · push Not at hex
      rw [(sum_neg_min_zero_eq_zero_iff q).mpr hex, zero_mul]

/-- Extremal `min`/`inf'` characterization of `IsOrAndSTC` when `ι` is nonempty. -/
theorem isOrAndSTC_iff_min_inf'_mul [Fintype ι] [Nonempty ι] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔
      ∀ j, -min 0 (Finset.univ.inf' Finset.univ_nonempty q) * c j = 0 := by
  rw [isOrAndSTC_iff, ← univ_inf'_lt_iff]
  constructor
  · intro h j
    exact (isTriggeredImplies_iff_isMinSTC _ _).mp (fun hlt ↦ h hlt j)
  · intro h hlt j
    exact (isTriggeredImplies_iff_isMinSTC _ _).mpr (h j) hlt

/-- Single-equation extremal sum-of-squares characterization of `IsOrAndSTC` when `ι` is
nonempty and `γ` is finite. -/
theorem isOrAndSTC_iff_min_inf'_sum_sq [Fintype ι] [Nonempty ι] [Fintype γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsOrAndSTC q c ↔
      -min 0 (Finset.univ.inf' Finset.univ_nonempty q) * ∑ j : γ, c j ^ 2 = 0 := by
  rw [isOrAndSTC_iff, ← univ_inf'_lt_iff, ← sum_sq_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

/-- Exact continuous product characterization of `IsAndOrSTC` on finite `ι` and `γ`
(valid even when `ι` or `γ` is empty). -/
theorem isAndOrSTC_iff_prod_min_mul_prod [Fintype ι] [Fintype γ] (q : ι → ℝ) (c : γ → ℝ) :
    IsAndOrSTC q c ↔ (∏ i : ι, -min 0 (q i)) * (∏ j : γ, c j) = 0 := by
  rw [isAndOrSTC_iff, mul_eq_zero, prod_neg_min_zero_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hneg : ∀ i, q i < 0
    · exact Or.inr (h hneg)
    · push Not at hneg
      exact Or.inl hneg
  · rintro (⟨i, hi⟩ | hc) hneg
    · exact absurd (hneg i) (not_lt_of_ge hi)
    · exact hc

/-- Extremal `min`/`sup'`/`inf'` characterization of `IsAndOrSTC` via `|c j|` when `ι` and `γ`
are nonempty. -/
theorem isAndOrSTC_iff_min_sup'_mul_inf'_abs [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsAndOrSTC q c ↔
      -min 0 (Finset.univ.sup' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |c j|) = 0 := by
  rw [isAndOrSTC_iff, ← univ_sup'_lt_iff, ← univ_inf'_abs_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

/-- Extremal `min`/`sup'`/`inf'` characterization of `IsAndOrSTC` via `c j ^ 2` when `ι` and `γ`
are nonempty. -/
theorem isAndOrSTC_iff_min_sup'_mul_inf'_sq [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsAndOrSTC q c ↔
      -min 0 (Finset.univ.sup' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c j ^ 2) = 0 := by
  rw [isAndOrSTC_iff, ← univ_sup'_lt_iff, ← univ_inf'_sq_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

/-- Exact continuous sum--product characterization of `IsOrOrSTC` on finite `ι` and `γ`
(valid even when `ι` or `γ` is empty). -/
theorem isOrOrSTC_iff_sum_min_mul_prod [Fintype ι] [Fintype γ] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c ↔ (∑ i : ι, -min 0 (q i)) * (∏ j : γ, c j) = 0 := by
  rw [isOrOrSTC_iff, mul_eq_zero, sum_neg_min_zero_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hex : ∃ i, q i < 0
    · exact Or.inr (h hex)
    · push Not at hex
      exact Or.inl hex
  · rintro (hge | hc) ⟨i, hi⟩
    · exact absurd hi (not_lt_of_ge (hge i))
    · exact hc

/-- Coordinatewise trigger--product characterization of `IsOrOrSTC` on finite `γ`. -/
theorem isOrOrSTC_iff_forall_min_mul_prod [Fintype γ] (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c ↔ ∀ i, -min 0 (q i) * (∏ j : γ, c j) = 0 := by
  rw [isOrOrSTC_iff]
  simp only [mul_eq_zero, neg_min_zero_eq_zero_iff, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and]
  constructor
  · intro h i
    by_cases hi : q i < 0
    · exact Or.inr (h ⟨i, hi⟩)
    · exact Or.inl (not_lt.mp hi)
  · rintro h ⟨i, hi⟩
    exact (h i).resolve_left (not_le.mpr hi)

/-- Extremal `min`/`inf'` characterization of `IsOrOrSTC` via `|c j|` when `ι` and `γ`
are nonempty. -/
theorem isOrOrSTC_iff_min_inf'_mul_inf'_abs [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c ↔
      -min 0 (Finset.univ.inf' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |c j|) = 0 := by
  rw [isOrOrSTC_iff, ← univ_inf'_lt_iff, ← univ_inf'_abs_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

/-- Extremal `min`/`inf'` characterization of `IsOrOrSTC` via `c j ^ 2` when `ι` and `γ`
are nonempty. -/
theorem isOrOrSTC_iff_min_inf'_mul_inf'_sq [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (q : ι → ℝ) (c : γ → ℝ) :
    IsOrOrSTC q c ↔
      -min 0 (Finset.univ.inf' Finset.univ_nonempty q) *
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c j ^ 2) = 0 := by
  rw [isOrOrSTC_iff, ← univ_inf'_lt_iff, ← univ_inf'_sq_eq_zero_iff]
  exact isTriggeredImplies_iff_isMinSTC _ _

end CompoundSTC

/-! ### Big-$M$ mixed-integer switching formulation -/

section MipSwitching

variable {ι γ : Type*}

/-- Big-$M$ mixed-integer switching predicate for `IsAndAndSTC q c`: each `ζ i` is binary
(`IsBinary (ζ i)`, i.e. `ζ i = 0 ∨ ζ i = 1`), `-ζ i * M ≤ q i ≤ (1 - ζ i) * M` for all `i`, and
`-(1 - ∏ i, ζ i) * M ≤ c j ≤ (1 - ∏ i, ζ i) * M` for all `j`. -/
@[expose]
def IsMipTriggered [Fintype ι] (M : ℝ) (q : ι → ℝ) (c : γ → ℝ) (ζ : ι → ℝ) : Prop :=
  (∀ i, IsBinary (ζ i)) ∧
    (∀ i, -ζ i * M ≤ q i ∧ q i ≤ (1 - ζ i) * M) ∧
    ∀ j, -(1 - ∏ i : ι, ζ i) * M ≤ c j ∧ c j ≤ (1 - ∏ i : ι, ζ i) * M

/-- Definitional unfolding of `IsMipTriggered`. -/
lemma isMipTriggered_def [Fintype ι] (M : ℝ) (q : ι → ℝ) (c : γ → ℝ) (ζ : ι → ℝ) :
    IsMipTriggered M q c ζ =
      ((∀ i, IsBinary (ζ i)) ∧
        (∀ i, -ζ i * M ≤ q i ∧ q i ≤ (1 - ζ i) * M) ∧
        ∀ j, -(1 - ∏ i : ι, ζ i) * M ≤ c j ∧ c j ≤ (1 - ∏ i : ι, ζ i) * M) := rfl

@[simp, grind =]
lemma isMipTriggered_iff [Fintype ι] (M : ℝ) (q : ι → ℝ) (c : γ → ℝ) (ζ : ι → ℝ) :
    IsMipTriggered M q c ζ ↔
      (∀ i, IsBinary (ζ i)) ∧
        (∀ i, -ζ i * M ≤ q i ∧ q i ≤ (1 - ζ i) * M) ∧
        ∀ j, -(1 - ∏ i : ι, ζ i) * M ≤ c j ∧ c j ≤ (1 - ∏ i : ι, ζ i) * M := Iff.rfl

/-- Unconditional soundness of Big-$M$ mixed-integer switching: any feasible `ζ` enforces
`IsAndAndSTC q c`, regardless of `M` or bounds on `q` and `c`. -/
theorem IsMipTriggered.isAndAndSTC [Fintype ι] {M : ℝ} {q : ι → ℝ} {c : γ → ℝ} {ζ : ι → ℝ}
    (h : IsMipTriggered M q c ζ) : IsAndAndSTC q c := by
  intro hneg j
  obtain ⟨hbin, hq, hc⟩ := (isMipTriggered_iff M q c ζ).mp h
  have hζ1 : ∀ i, ζ i = 1 := by
    intro i
    rcases hbin i with h0 | h1
    · have hqi : 0 ≤ q i := by simpa [h0] using (hq i).1
      exact absurd (hneg i) (not_lt_of_ge hqi)
    · exact h1
  have hσ : (∏ i : ι, ζ i) = 1 := Finset.prod_eq_one fun i _ ↦ hζ1 i
  have hcj := hc j
  rw [hσ, sub_self, neg_zero, zero_mul] at hcj
  exact le_antisymm hcj.2 hcj.1

/-- Completeness of Big-$M$ mixed-integer switching under box bounds `∀ i, |q i| ≤ M` and
`∀ j, |c j| ≤ M`, constructed via the threshold indicator `ζ i = if q i < 0 then 1 else 0`. -/
theorem IsAndAndSTC.exists_isMipTriggered [Fintype ι] {M : ℝ} {q : ι → ℝ} {c : γ → ℝ}
    (hstc : IsAndAndSTC q c) (hq : ∀ i, |q i| ≤ M) (hc : ∀ j, |c j| ≤ M) :
    ∃ ζ : ι → ℝ, IsMipTriggered M q c ζ := by
  classical
  let ζ : ι → ℝ := fun i ↦ if q i < 0 then 1 else 0
  refine ⟨ζ, (isMipTriggered_iff M q c ζ).mpr ⟨fun i ↦ isBinary_ite (q i < 0), ?_, ?_⟩⟩
  · intro i
    have hqi := abs_le.mp (hq i)
    dsimp only [ζ]
    split_ifs with hlt
    · simp only [neg_mul, one_mul, sub_self, zero_mul]
      exact ⟨hqi.1, hlt.le⟩
    · simp only [neg_zero, zero_mul, sub_zero, one_mul]
      exact ⟨not_lt.mp hlt, hqi.2⟩
  · intro j
    by_cases hneg : ∀ i, q i < 0
    · have hσ : (∏ i : ι, ζ i) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          dsimp only [ζ]; split_ifs with hlt <;> [rfl; exact absurd (hneg i) hlt]
      rw [hσ, sub_self, neg_zero, zero_mul, hstc hneg j]
      exact ⟨le_rfl, le_rfl⟩
    · push Not at hneg
      obtain ⟨i₀, hi₀⟩ := hneg
      have hζ0 : ζ i₀ = 0 := by
        dsimp only [ζ]; split_ifs with hlt <;> [exact absurd hlt (not_lt_of_ge hi₀); rfl]
      have hσ : (∏ i : ι, ζ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hζ0
      rw [hσ, sub_zero, neg_mul, one_mul]
      exact abs_le.mp (hc j)

/-- Exact equivalence between `IsAndAndSTC q c` and feasibility of `IsMipTriggered M q c ζ`
under box bounds `∀ i, |q i| ≤ M` and `∀ j, |c j| ≤ M` (which entail `0 ≤ M` whenever `ι` or `γ`
is nonempty, and `0 < M` whenever `q ≠ 0` or `c ≠ 0`). -/
theorem isAndAndSTC_iff_exists_isMipTriggered [Fintype ι] {M : ℝ} {q : ι → ℝ} {c : γ → ℝ}
    (hq : ∀ i, |q i| ≤ M) (hc : ∀ j, |c j| ≤ M) :
    IsAndAndSTC q c ↔ ∃ ζ : ι → ℝ, IsMipTriggered M q c ζ :=
  ⟨fun h ↦ h.exists_isMipTriggered hq hc, fun ⟨_, h⟩ ↦ h.isAndAndSTC⟩

end MipSwitching

/-! ### Smooth RASHS and CSC sigmoid homotopy functions and convex combinations -/

section SigmoidHomotopy

variable {ι : Type*}

/-- Smooth RASHS sigmoid homotopy function: `∏ i, (1 + Real.exp (κ * q i))⁻¹`. -/
@[expose]
noncomputable def rashsSigmoid [Fintype ι] (q : ι → ℝ) (κ : ℝ) : ℝ :=
  ∏ i : ι, (1 + Real.exp (κ * q i))⁻¹

/-- Definitional unfolding of `rashsSigmoid`. -/
lemma rashsSigmoid_def [Fintype ι] (q : ι → ℝ) (κ : ℝ) :
    rashsSigmoid q κ = ∏ i : ι, (1 + Real.exp (κ * q i))⁻¹ := rfl

/-- Smooth CSC sigmoid homotopy function: `∏ i, (1 / 2) * (1 - Real.tanh (κ * q i))`. -/
@[expose]
noncomputable def cscSigmoid [Fintype ι] (q : ι → ℝ) (κ : ℝ) : ℝ :=
  ∏ i : ι, (1 / 2 : ℝ) * (1 - Real.tanh (κ * q i))

/-- Definitional unfolding of `cscSigmoid`. -/
lemma cscSigmoid_def [Fintype ι] (q : ι → ℝ) (κ : ℝ) :
    cscSigmoid q κ = ∏ i : ι, (1 / 2 : ℝ) * (1 - Real.tanh (κ * q i)) := rfl

private lemma half_one_sub_tanh_eq (x : ℝ) :
    (1 / 2 : ℝ) * (1 - Real.tanh x) = (1 + Real.exp (2 * x))⁻¹ := by
  rw [Real.tanh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) :=
    add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hneg : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1pos : 0 < 1 + Real.exp (2 * x) := by positivity
  field_simp [hpos.ne', h1pos.ne']
  rw [h2x]
  linear_combination 2 * Real.exp x * hneg

/-- Exact doubling identity relating CSC and RASHS sigmoids:
`cscSigmoid q κ = rashsSigmoid q (2 * κ)`. -/
theorem cscSigmoid_eq_rashsSigmoid_two_mul [Fintype ι] (q : ι → ℝ) (κ : ℝ) :
    cscSigmoid q κ = rashsSigmoid q (2 * κ) := by
  rw [cscSigmoid_def, rashsSigmoid_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [half_one_sub_tanh_eq, mul_assoc]

/-- The RASHS sigmoid is strictly positive everywhere. -/
theorem rashsSigmoid_pos [Fintype ι] (q : ι → ℝ) (κ : ℝ) : 0 < rashsSigmoid q κ := by
  rw [rashsSigmoid_def]
  exact Finset.prod_pos fun i _ ↦ inv_pos.mpr (by positivity)

/-- The CSC sigmoid is strictly positive everywhere. -/
theorem cscSigmoid_pos [Fintype ι] (q : ι → ℝ) (κ : ℝ) : 0 < cscSigmoid q κ := by
  rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact rashsSigmoid_pos q (2 * κ)

/-- The RASHS sigmoid is always at most `1`. -/
theorem rashsSigmoid_le_one [Fintype ι] (q : ι → ℝ) (κ : ℝ) : rashsSigmoid q κ ≤ 1 := by
  rw [rashsSigmoid_def]
  refine Finset.prod_le_one₀ (fun i _ ↦ inv_nonneg.mpr (by positivity)) fun i _ ↦ ?_
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (κ * q i)])

/-- The CSC sigmoid is always at most `1`. -/
theorem cscSigmoid_le_one [Fintype ι] (q : ι → ℝ) (κ : ℝ) : cscSigmoid q κ ≤ 1 := by
  rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact rashsSigmoid_le_one q (2 * κ)

/-- On any nonempty index set `ι`, the RASHS sigmoid is strictly less than `1`. -/
theorem rashsSigmoid_lt_one [Fintype ι] [Nonempty ι] (q : ι → ℝ) (κ : ℝ) :
    rashsSigmoid q κ < 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [rashsSigmoid_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hlt : (1 + Real.exp (κ * q i₀))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (κ * q i₀)])
  have hprod : ∏ i ∈ Finset.univ.erase i₀, (1 + Real.exp (κ * q i))⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ inv_nonneg.mpr (by positivity))
      fun i _ ↦ inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (κ * q i)])
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hprod).trans_lt hlt

/-- On any nonempty index set `ι`, the CSC sigmoid is strictly less than `1`. -/
theorem cscSigmoid_lt_one [Fintype ι] [Nonempty ι] (q : ι → ℝ) (κ : ℝ) :
    cscSigmoid q κ < 1 := by
  rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact rashsSigmoid_lt_one q (2 * κ)

/-- Zero-coordinate factorization of `rashsSigmoid`: splitting out `{i | q i = 0}` yields a
factor `2⁻¹ ^ #{i | q i = 0}`. -/
theorem rashsSigmoid_eq_two_pow_neg_card_mul [Fintype ι] (q : ι → ℝ) (κ : ℝ) :
    rashsSigmoid q κ =
      (2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card *
        ∏ i ∈ Finset.univ.filter (fun i ↦ q i ≠ 0), (1 + Real.exp (κ * q i))⁻¹ := by
  classical
  rw [rashsSigmoid_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ q i = 0)]
  congr 1
  calc
    ∏ i ∈ Finset.univ.filter (fun i ↦ q i = 0), (1 + Real.exp (κ * q i))⁻¹
        = ∏ _i ∈ Finset.univ.filter (fun i ↦ q i = 0), (2 : ℝ)⁻¹ := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hqi : q i = 0 := (Finset.mem_filter.mp hi).2
          rw [hqi, mul_zero, Real.exp_zero]
          norm_num
    _ = (2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card := by
          rw [Finset.prod_const]

/-- Exact evaluation of `rashsSigmoid` at the zero trigger vector `0 : ι → ℝ`. -/
@[simp]
theorem rashsSigmoid_at_zeros [Fintype ι] (κ : ℝ) :
    rashsSigmoid (0 : ι → ℝ) κ = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  rw [rashsSigmoid_def]
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, Finset.prod_const, Finset.card_univ]
  norm_num

/-- Exact evaluation of `cscSigmoid` at the zero trigger vector `0 : ι → ℝ`. -/
@[simp]
theorem cscSigmoid_at_zeros [Fintype ι] (κ : ℝ) :
    cscSigmoid (0 : ι → ℝ) κ = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  rw [cscSigmoid_eq_rashsSigmoid_two_mul, rashsSigmoid_at_zeros]

/-- Exact evaluation of `rashsSigmoid` at homotopy parameter `κ = 0`. -/
@[simp]
theorem rashsSigmoid_zero_right [Fintype ι] (q : ι → ℝ) :
    rashsSigmoid q 0 = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  rw [rashsSigmoid_def]
  simp only [zero_mul, Real.exp_zero, Finset.prod_const, Finset.card_univ]
  norm_num

/-- Exact evaluation of `cscSigmoid` at homotopy parameter `κ = 0`. -/
@[simp]
theorem cscSigmoid_zero_right [Fintype ι] (q : ι → ℝ) :
    cscSigmoid q 0 = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  rw [cscSigmoid_eq_rashsSigmoid_two_mul, mul_zero, rashsSigmoid_zero_right]

/-- Pointwise convergence of `rashsSigmoid q κ` as `κ → +∞` on the nonpositive orthant
`∀ i, q i ≤ 0`: the limit equals `2⁻¹ ^ r`, where `r` is the number of zero coordinates. -/
theorem tendsto_rashsSigmoid_atTop_of_nonpos [Fintype ι] {q : ι → ℝ} (hq : ∀ i, q i ≤ 0) :
    Tendsto (fun κ ↦ rashsSigmoid q κ) atTop
      (𝓝 ((2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card)) := by
  classical
  simp_rw [rashsSigmoid_eq_two_pow_neg_card_mul q]
  have hprod : Tendsto (fun κ ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ q i ≠ 0),
      (1 + Real.exp (κ * q i))⁻¹) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _i ∈ Finset.univ.filter (fun i ↦ q i ≠ 0), (1 : ℝ) := by
      simp
    rw [h1]
    refine tendsto_finsetProd _ fun i hi ↦ ?_
    have hqne : q i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hqneg : q i < 0 := lt_of_le_of_ne (hq i) hqne
    have hexp : Tendsto (fun κ ↦ Real.exp (κ * q i)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hqneg)
    have hadd : Tendsto (fun κ ↦ 1 + Real.exp (κ * q i)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp
    simpa using hadd.inv₀ (by norm_num)
  simpa using tendsto_const_nhds.mul hprod

/-- Pointwise convergence of `rashsSigmoid q κ` to `1` as `κ → +∞` when `∀ i, q i < 0`. -/
theorem tendsto_rashsSigmoid_atTop_one_of_neg [Fintype ι] {q : ι → ℝ} (hq : ∀ i, q i < 0) :
    Tendsto (fun κ ↦ rashsSigmoid q κ) atTop (𝓝 1) := by
  have hcard : (Finset.univ.filter fun i ↦ q i = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ (hq i).ne
  simpa [hcard] using tendsto_rashsSigmoid_atTop_of_nonpos fun i ↦ (hq i).le

/-- Pointwise convergence of `rashsSigmoid q κ` to `0` as `κ → +∞` whenever some coordinate is
strictly positive (`∃ i, 0 < q i`). -/
theorem tendsto_rashsSigmoid_atTop_zero_of_pos [Fintype ι] {q : ι → ℝ} (hq : ∃ i, 0 < q i) :
    Tendsto (fun κ ↦ rashsSigmoid q κ) atTop (𝓝 0) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hq
  have hle : ∀ κ : ℝ, rashsSigmoid q κ ≤ (1 + Real.exp (κ * q i₀))⁻¹ := by
    intro κ
    rw [rashsSigmoid_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    refine mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) ?_
    exact Finset.prod_le_one₀ (fun i _ ↦ inv_nonneg.mpr (by positivity))
      fun i _ ↦ inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (κ * q i)])
  have hhi : Tendsto (fun κ ↦ (1 + Real.exp (κ * q i₀))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_const_nhds.add_atTop ?_
    exact Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hi₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (fun κ ↦ (rashsSigmoid_pos q κ).le) hle

/-- Pointwise convergence of `cscSigmoid q κ` as `κ → +∞` on the nonpositive orthant
`∀ i, q i ≤ 0`. -/
theorem tendsto_cscSigmoid_atTop_of_nonpos [Fintype ι] {q : ι → ℝ} (hq : ∀ i, q i ≤ 0) :
    Tendsto (fun κ ↦ cscSigmoid q κ) atTop
      (𝓝 ((2 : ℝ)⁻¹ ^ (Finset.univ.filter fun i ↦ q i = 0).card)) := by
  simp_rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact (tendsto_rashsSigmoid_atTop_of_nonpos hq).comp (tendsto_id.const_mul_atTop zero_lt_two)

/-- Pointwise convergence of `cscSigmoid q κ` to `1` as `κ → +∞` when `∀ i, q i < 0`. -/
theorem tendsto_cscSigmoid_atTop_one_of_neg [Fintype ι] {q : ι → ℝ} (hq : ∀ i, q i < 0) :
    Tendsto (fun κ ↦ cscSigmoid q κ) atTop (𝓝 1) := by
  simp_rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact (tendsto_rashsSigmoid_atTop_one_of_neg hq).comp (tendsto_id.const_mul_atTop zero_lt_two)

/-- Pointwise convergence of `cscSigmoid q κ` to `0` as `κ → +∞` whenever `∃ i, 0 < q i`. -/
theorem tendsto_cscSigmoid_atTop_zero_of_pos [Fintype ι] {q : ι → ℝ} (hq : ∃ i, 0 < q i) :
    Tendsto (fun κ ↦ cscSigmoid q κ) atTop (𝓝 0) := by
  simp_rw [cscSigmoid_eq_rashsSigmoid_two_mul]
  exact (tendsto_rashsSigmoid_atTop_zero_of_pos hq).comp (tendsto_id.const_mul_atTop zero_lt_two)

/-- Normalized weight `w k / ∑ j, w j` associated with a finite family of weights `w : ι → ℝ`. -/
@[expose]
noncomputable def normalizedSigmoidWeight [Fintype ι] (w : ι → ℝ) (k : ι) : ℝ :=
  w k / ∑ j : ι, w j

/-- Definitional unfolding of `normalizedSigmoidWeight`. -/
lemma normalizedSigmoidWeight_def [Fintype ι] (w : ι → ℝ) :
    normalizedSigmoidWeight w = fun k ↦ w k / ∑ j : ι, w j := rfl

/-- Coordinatewise evaluation of `normalizedSigmoidWeight`. -/
@[simp, grind =]
lemma normalizedSigmoidWeight_apply [Fintype ι] (w : ι → ℝ) (k : ι) :
    normalizedSigmoidWeight w k = w k / ∑ j : ι, w j := rfl

/-- Normalized weights of a nonnegative vector are nonnegative. -/
theorem normalizedSigmoidWeight_nonneg [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (k : ι) :
    0 ≤ normalizedSigmoidWeight w k :=
  div_nonneg (hw k) (Finset.sum_nonneg fun j _ ↦ hw j)

/-- A normalized weight at index `k` is strictly positive when `∀ j, 0 ≤ w j` and `0 < w k`. -/
theorem normalizedSigmoidWeight_pos [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {k : ι}
    (hk : 0 < w k) : 0 < normalizedSigmoidWeight w k := by
  have hsum : 0 < ∑ j : ι, w j :=
    lt_of_lt_of_le hk (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ k))
  exact div_pos hk hsum

/-- Normalized weights of a nonnegative vector are at most `1`. -/
theorem normalizedSigmoidWeight_le_one [Fintype ι] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (k : ι) :
    normalizedSigmoidWeight w k ≤ 1 := by
  rw [normalizedSigmoidWeight_apply]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hw j) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · refine (div_le_one hpos).mpr ?_
    exact Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ k)

/-- Normalized weights sum to `1` whenever the total weight `∑ j, w j` is nonzero. -/
theorem normalizedSigmoidWeight_sum_eq_one [Fintype ι] {w : ι → ℝ} (hsum : ∑ j : ι, w j ≠ 0) :
    ∑ k : ι, normalizedSigmoidWeight w k = 1 := by
  simp only [normalizedSigmoidWeight_apply]
  rw [← Finset.sum_div, div_self hsum]

/-- The weighted combination `∑ k, normalizedSigmoidWeight w k • v k` equals Mathlib's
`Finset.univ.centerMass w v`. -/
theorem sum_normalizedSigmoidWeight_smul_eq_centerMass [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (w : ι → ℝ) (v : ι → E) :
    ∑ k : ι, normalizedSigmoidWeight w k • v k = Finset.univ.centerMass w v := by
  rw [Finset.centerMass, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [normalizedSigmoidWeight_apply, div_eq_inv_mul, mul_smul]

/-- For nonnegative weights `w` with `∑ j, w j ≠ 0`, the normalized combination
`∑ k, normalizedSigmoidWeight w k • v k` lies in `convexHull ℝ (Set.range v)`. -/
theorem sum_normalizedSigmoidWeight_smul_mem_convexHull [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j : ι, w j ≠ 0)
    (v : ι → E) :
    ∑ k : ι, normalizedSigmoidWeight w k • v k ∈ convexHull ℝ (Set.range v) := by
  refine (convex_convexHull ℝ (Set.range v)).sum_mem
    (fun k _ ↦ normalizedSigmoidWeight_nonneg hw k) (normalizedSigmoidWeight_sum_eq_one hsum) ?_
  intro k _
  exact subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩

/-- The total RASHS sigmoid weight across a nonempty finite family of modes is strictly
positive, ensuring denominator well-definedness. -/
theorem sum_rashsSigmoid_pos {γ : Type*} [Fintype γ] [Nonempty γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] (q : ∀ k, ι k → ℝ) (κ : ℝ) :
    0 < ∑ k : γ, rashsSigmoid (q k) κ :=
  Finset.sum_pos (fun k _ ↦ rashsSigmoid_pos (q k) κ) Finset.univ_nonempty

/-- The total CSC sigmoid weight across a nonempty finite family of modes is strictly
positive, ensuring denominator well-definedness. -/
theorem sum_cscSigmoid_pos {γ : Type*} [Fintype γ] [Nonempty γ] {ι : γ → Type*}
    [∀ k, Fintype (ι k)] (q : ∀ k, ι k → ℝ) (κ : ℝ) :
    0 < ∑ k : γ, cscSigmoid (q k) κ :=
  Finset.sum_pos (fun k _ ↦ cscSigmoid_pos (q k) κ) Finset.univ_nonempty

/-- Normalized RASHS sigmoid weights across a nonempty finite family of modes sum to `1`. -/
theorem normalizedSigmoidWeight_rashsSigmoid_sum_eq_one {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] (q : ∀ k, ι k → ℝ) (κ : ℝ) :
    ∑ k : γ, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m) κ) k = 1 :=
  normalizedSigmoidWeight_sum_eq_one (sum_rashsSigmoid_pos q κ).ne'

/-- Normalized CSC sigmoid weights across a nonempty finite family of modes sum to `1`. -/
theorem normalizedSigmoidWeight_cscSigmoid_sum_eq_one {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : γ → Type*} [∀ k, Fintype (ι k)] (q : ∀ k, ι k → ℝ) (κ : ℝ) :
    ∑ k : γ, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k = 1 :=
  normalizedSigmoidWeight_sum_eq_one (sum_cscSigmoid_pos q κ).ne'

/-- Any RASHS-blended vector field or control law lies in the convex hull of its mode
constituents `Set.range v`. -/
theorem sum_normalizedSigmoidWeight_rashsSigmoid_smul_mem_convexHull {γ : Type*} [Fintype γ]
    [Nonempty γ] {ι : γ → Type*} [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (κ : ℝ) (v : γ → E) :
    ∑ k : γ, normalizedSigmoidWeight (fun m ↦ rashsSigmoid (q m) κ) k • v k ∈
      convexHull ℝ (Set.range v) :=
  sum_normalizedSigmoidWeight_smul_mem_convexHull
    (fun k ↦ (rashsSigmoid_pos (q k) κ).le) (sum_rashsSigmoid_pos q κ).ne' v

/-- Any CSC-blended vector field or control law lies in the convex hull of its mode
constituents `Set.range v`. -/
theorem sum_normalizedSigmoidWeight_cscSigmoid_smul_mem_convexHull {γ : Type*} [Fintype γ]
    [Nonempty γ] {ι : γ → Type*} [∀ k, Fintype (ι k)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : ∀ k, ι k → ℝ) (κ : ℝ) (v : γ → E) :
    ∑ k : γ, normalizedSigmoidWeight (fun m ↦ cscSigmoid (q m) κ) k • v k ∈
      convexHull ℝ (Set.range v) :=
  sum_normalizedSigmoidWeight_smul_mem_convexHull
    (fun k ↦ (cscSigmoid_pos (q k) κ).le) (sum_cscSigmoid_pos q κ).ne' v

end SigmoidHomotopy

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity, bidirectional complementarity separation, slack non-uniqueness, and negative
trigger witnesses for scalar state-triggered constraints. -/
private theorem scalar_stc_and_bidirectionalLCP_witnesses :
    (IsTriggeredImplies 1 0 ∧ IsSlackSTC 1 0 ∧ IsMinSTC 1 0 ∧ ¬ BidirectionalLCP 1 0) ∧
      ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 + 0 ∧ (0 : ℝ) * 0 = 0) ∧
      ((0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 + 2 ∧ (2 : ℝ) * 0 = 0) ∧
      ¬ IsTriggeredImplies (-1) 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [isTriggeredImplies_iff]; intro h; norm_num at h
  · rw [isSlackSTC_iff]; exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · rw [isMinSTC_iff]; norm_num
  · rw [bidirectionalLCP_iff]; intro h; have h1 : (1 : ℝ) < 0 := h.mpr rfl; norm_num at h1
  · norm_num
  · norm_num
  · rw [isTriggeredImplies_iff]; intro h; have h2 := h (by norm_num); norm_num at h2

/-- Separation witnesses demonstrating that `IsAndAndSTC`, `IsOrAndSTC`, `IsAndOrSTC`, and
`IsOrOrSTC` are pairwise inequivalent on `Fin 2`. -/
private theorem compound_stc_separation_witnesses :
    (IsAndAndSTC ![-1, 1] ![0, 1] ∧ IsAndOrSTC ![-1, 1] ![0, 1] ∧
        IsOrOrSTC ![-1, 1] ![0, 1] ∧ ¬ IsOrAndSTC ![-1, 1] ![0, 1]) ∧
      (IsAndOrSTC ![-1, -1] ![0, 1] ∧ IsOrOrSTC ![-1, -1] ![0, 1] ∧
        ¬ IsAndAndSTC ![-1, -1] ![0, 1] ∧ ¬ IsOrAndSTC ![-1, -1] ![0, 1]) ∧
      (IsAndAndSTC ![-1, 1] ![1, 1] ∧ IsAndOrSTC ![-1, 1] ![1, 1] ∧
        ¬ IsOrOrSTC ![-1, 1] ![1, 1]) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro h; exfalso; have := h 1; norm_num at this
  · intro h; exfalso; have := h 1; norm_num at this
  · intro _; exact ⟨0, by norm_num⟩
  · intro h; have h1 := h ⟨0, by norm_num⟩ 1; norm_num at h1
  · intro _; exact ⟨0, by norm_num⟩
  · intro _; exact ⟨0, by norm_num⟩
  · intro h; have h1 := h (fun i ↦ by fin_cases i <;> norm_num) 1; norm_num at h1
  · intro h; have h1 := h ⟨0, by norm_num⟩ 1; norm_num at h1
  · intro h; exfalso; have := h 1; norm_num at this
  · intro h; exfalso; have := h 1; norm_num at this
  · rintro h; obtain ⟨j, hj⟩ := h ⟨0, by norm_num⟩; fin_cases j <;> norm_num at hj

/-- Positive Big-$M$ switching witness on `Fin 2`, boundary ambiguity at `q = 0` (`c = 0`), and
sharpness counterexamples at `M = 1 > 0` showing that violating `|q i| ≤ M` or `|c j| ≤ M` breaks
feasibility of `IsMipTriggered`. -/
private theorem mip_triggered_exact_and_sharpness_witnesses :
    IsMipTriggered (2 : ℝ) ![-1, 1] ![0, 2] ![1, 0] ∧
      (IsMipTriggered (1 : ℝ) ![0] ![0] ![0] ∧ IsMipTriggered (1 : ℝ) ![0] ![0] ![1]) ∧
      (IsAndAndSTC ![2] ![0] ∧ ¬ ∃ ζ : Fin 1 → ℝ, IsMipTriggered (1 : ℝ) ![2] ![0] ζ) ∧
      (IsAndAndSTC ![1] ![2] ∧ ¬ ∃ ζ : Fin 1 → ℝ, IsMipTriggered (1 : ℝ) ![1] ![2] ζ) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [isMipTriggered_iff]
    refine ⟨fun i ↦ by fin_cases i <;> [exact isBinary_one; exact isBinary_zero], ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro j; fin_cases j <;> simp [Fin.prod_univ_two]
  · rw [isMipTriggered_iff]
    exact ⟨fun i ↦ by fin_cases i; exact isBinary_zero,
      fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j; norm_num⟩
  · rw [isMipTriggered_iff]
    exact ⟨fun i ↦ by fin_cases i; exact isBinary_one,
      fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j; norm_num⟩
  · intro h; exfalso; have := h 0; norm_num at this
  · rintro ⟨ζ, h⟩
    obtain ⟨hbin, hq, _⟩ := (isMipTriggered_iff 1 ![2] ![0] ζ).mp h
    have hq0 := hq 0
    rcases hbin 0 with h0 | h1
    · rw [h0] at hq0; norm_num at hq0
    · rw [h1] at hq0; norm_num at hq0
  · intro h; exfalso; have := h 0; norm_num at this
  · rintro ⟨ζ, h⟩
    obtain ⟨hbin, hq, hc⟩ := (isMipTriggered_iff 1 ![1] ![2] ζ).mp h
    have hq0 := hq 0
    have hc0 := hc 0
    rw [Fin.prod_univ_one] at hc0
    rcases hbin 0 with h0 | h1
    · rw [h0] at hc0; norm_num at hc0
    · rw [h1] at hq0; norm_num at hq0

/-- Concrete `Fin 2` evaluation and convex-hull witnesses for RASHS/CSC sigmoids and normalized
weights. -/
private theorem sigmoid_and_convex_combination_witnesses (κ : ℝ) :
    rashsSigmoid (0 : Fin 2 → ℝ) κ = 1 / 4 ∧
      cscSigmoid (0 : Fin 2 → ℝ) κ = 1 / 4 ∧
      (∑ k : Fin 2, normalizedSigmoidWeight
        (fun m : Fin 2 ↦ rashsSigmoid (fun _ : Fin 1 ↦ ![(-1 : ℝ), 1] m) κ) k •
        (![(0 : ℝ), 1] k)) ∈ convexHull ℝ (Set.range (![(0 : ℝ), 1])) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rashsSigmoid_at_zeros, Fintype.card_fin]; norm_num
  · rw [cscSigmoid_at_zeros, Fintype.card_fin]; norm_num
  · exact sum_normalizedSigmoidWeight_rashsSigmoid_smul_mem_convexHull
      (fun m _ ↦ ![(-1 : ℝ), 1] m) κ ![(0 : ℝ), 1]

end Witnesses

end Optimization
