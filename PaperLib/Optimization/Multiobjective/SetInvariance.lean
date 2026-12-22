/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.SetPreorders

import Mathlib.Tactic.FinCases

/-!
# Singleton Reductions, External-Stability Invariance, and Separation of Set Relations

This module establishes singleton reductions, external-stability congruence theorems, and planar
separation witnesses for Kuroiwa–Eichfelder set-optimization relations.

- **Singleton reductions and counterexamples**: exact singleton collapse for `.upper` and `.lower`
  (`Multiobjective.setUpperLe_singleton_iff`, `Multiobjective.setLowerLe_singleton_iff`,
  `Multiobjective.SetOrderSpec.le_upper_singleton_iff`,
  `Multiobjective.SetOrderSpec.le_lower_singleton_iff`), forward singleton implications under
  nonnegative and semipositive weights (`Multiobjective.setScalarMinLe_singleton_of_le`,
  `Multiobjective.setScalarMinLt_singleton_of_stronglyDominates`), and `Fin 2 → ℝ` converse
  counterexamples (`Multiobjective.setScalarMinLt_singleton_counterexample_fin_two`,
  `Multiobjective.setScalarMinLe_singleton_counterexample_fin_two`).
- **External-stability invariance**: invariance of `Multiobjective.SetLowerLe`,
  `Multiobjective.SetLowerLt`, `Multiobjective.setScalarMinVal`, `Multiobjective.SetScalarMinLe`,
  and `Multiobjective.SetScalarMinLt` when sets are replaced by externally stable subsets (such as
  compact Pareto fronts), contrasted with failure for `Multiobjective.SetUpperLe`
  (`Multiobjective.exists_externalStability_not_setUpperLe_congr`).
- **Planar compact separation witnesses**: nonempty compact `Fin 2 → ℝ` subsets separating
  `Multiobjective.SetUpperLe` and `Multiobjective.SetLowerLe` in both directions
  (`Multiobjective.exists_compact_setUpperLe_not_setLowerLe`,
  `Multiobjective.exists_compact_setLowerLe_not_setUpperLe`).

## Main results

* `Multiobjective.setUpperLe_singleton_iff`, `Multiobjective.setUpperLt_singleton_iff`,
  `Multiobjective.setLowerLe_singleton_iff`, `Multiobjective.setLowerLt_singleton_iff`,
  `Multiobjective.SetOrderSpec.le_upper_singleton_iff`,
  `Multiobjective.SetOrderSpec.lt_upper_singleton_iff`,
  `Multiobjective.SetOrderSpec.le_lower_singleton_iff`,
  `Multiobjective.SetOrderSpec.lt_lower_singleton_iff`,
  `Multiobjective.setMapLe_upper_singleton_iff`,
  `Multiobjective.setMapLe_lower_singleton_iff`: exact singleton collapse for upper and lower
  set relations and scenario-wise map dominance.
* `Multiobjective.setScalarMinLe_singleton_iff`, `Multiobjective.setScalarMinLt_singleton_iff`,
  `Multiobjective.setScalarMinLe_singleton_of_le`,
  `Multiobjective.setScalarMinLe_singleton_of_zero_lt`,
  `Multiobjective.setMapLe_scalarMin_singleton_of_le`,
  `Multiobjective.setScalarMinLt_singleton_of_stronglyDominates`,
  `Multiobjective.setScalarMinLt_singleton_of_ne_zero_of_stronglyDominates`,
  `Multiobjective.setScalarMinLt_singleton_counterexample_fin_two`,
  `Multiobjective.setScalarMinLe_singleton_counterexample_fin_two`,
  `Multiobjective.exists_setScalarMinLt_singleton_not_stronglyDominates`,
  `Multiobjective.exists_setScalarMinLe_singleton_not_le`: scalar-minimum singleton equivalences,
  forward monotonicity implications, and planar irreversibility witnesses.
* `Multiobjective.setLowerLe_congr_of_externalStability`,
  `Multiobjective.setLowerLt_congr_of_externalStability`,
  `Multiobjective.setScalarMinVal_eq_of_externalStability`,
  `Multiobjective.setScalarMinLe_congr_of_externalStability`,
  `Multiobjective.setScalarMinLt_congr_of_externalStability`,
  `Multiobjective.exists_externalStability_not_setUpperLe_congr`: external-stability invariance
  for lower and scalar-minimum relations and failure for the upper set relation.
* `Multiobjective.setUpperLe_not_setLowerLe_fin_two`,
  `Multiobjective.setLowerLe_not_setUpperLe_fin_two`,
  `Multiobjective.exists_compact_setUpperLe_not_setLowerLe`,
  `Multiobjective.exists_compact_setLowerLe_not_setUpperLe`: planar and compact separation
  between `SetUpperLe` and `SetLowerLe`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Ch. 1–2, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 4, Section 4.7, ISBN 978-0-521-83378-3.
* M. Ehrgott, *Multicriteria Optimization*, 2nd ed., Springer, Berlin, 2005, Ch. 2 & Ch. 3.
* A. A. Khan, C. Tammer, and C. Zălinescu, *Set-Valued Optimization: An Introduction with
  Applications*, Springer, Berlin–Heidelberg, 2015, Ch. 2.
* Elisabeth Halser, Elisabeth Finhold, Neele Leithäuser, Jan Schwientek, Katrin Teichert, et
  al., *Multicriteria Adjustable Robustness*, arXiv:2406.07959 (2024) (source licensed under CC
  BY 4.0).

## Tags

multiobjective optimization, set optimization, Kuroiwa-Eichfelder relations, external stability,
singleton reduction
-/

public section

namespace Multiobjective

/-! ### Singletons, external-stability invariance, and separation witnesses -/

section Singletons

/-- Singleton collapse for `SetUpperLe`: `SetUpperLe {a} {b} ↔ a ≤ b`. -/
@[simp, grind =] theorem setUpperLe_singleton_iff {ι α : Type*} [LE α] {a b : ι → α} :
    SetUpperLe {a} {b} ↔ a ≤ b := by
  simp only [setUpperLe_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- Singleton collapse for `SetUpperLt`: `SetUpperLt {a} {b} ↔ StronglyDominates a b`. -/
@[simp, grind =] theorem setUpperLt_singleton_iff {ι α : Type*} [LT α] {a b : ι → α} :
    SetUpperLt {a} {b} ↔ StronglyDominates a b := by
  simp only [setUpperLt_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- Singleton collapse for `SetLowerLe`: `SetLowerLe {a} {b} ↔ a ≤ b`. -/
@[simp, grind =] theorem setLowerLe_singleton_iff {ι α : Type*} [LE α] {a b : ι → α} :
    SetLowerLe {a} {b} ↔ a ≤ b := by
  simp only [setLowerLe_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- Singleton collapse for `SetLowerLt`: `SetLowerLt {a} {b} ↔ StronglyDominates a b`. -/
@[simp, grind =] theorem setLowerLt_singleton_iff {ι α : Type*} [LT α] {a b : ι → α} :
    SetLowerLt {a} {b} ↔ StronglyDominates a b := by
  simp only [setLowerLt_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left]

variable {ι : Type*} [Fintype ι]

/-- Singleton collapse of `SetOrderSpec.le` at `.upper`. -/
theorem SetOrderSpec.le_upper_singleton_iff {a b : ι → ℝ} :
    (SetOrderSpec.upper : SetOrderSpec ι).le {a} {b} ↔ a ≤ b := by
  simp only [SetOrderSpec.le_upper, setUpperLe_singleton_iff]

/-- Singleton collapse of `SetOrderSpec.lt` at `.upper`. -/
theorem SetOrderSpec.lt_upper_singleton_iff {a b : ι → ℝ} :
    (SetOrderSpec.upper : SetOrderSpec ι).lt {a} {b} ↔ StronglyDominates a b := by
  simp only [SetOrderSpec.lt_upper, setUpperLt_singleton_iff]

/-- Singleton collapse of `SetOrderSpec.le` at `.lower`. -/
theorem SetOrderSpec.le_lower_singleton_iff {a b : ι → ℝ} :
    (SetOrderSpec.lower : SetOrderSpec ι).le {a} {b} ↔ a ≤ b := by
  simp only [SetOrderSpec.le_lower, setLowerLe_singleton_iff]

/-- Singleton collapse of `SetOrderSpec.lt` at `.lower`. -/
theorem SetOrderSpec.lt_lower_singleton_iff {a b : ι → ℝ} :
    (SetOrderSpec.lower : SetOrderSpec ι).lt {a} {b} ↔ StronglyDominates a b := by
  simp only [SetOrderSpec.lt_lower, setLowerLt_singleton_iff]

/-- Singleton map-dominance equivalence for `SetOrderSpec.upper`. -/
theorem setMapLe_upper_singleton_iff {α : Type*} {U : Set α} {f g : α → ι → ℝ} :
    SetMapLe .upper U (fun u ↦ {f u}) (fun u ↦ {g u}) ↔ ∀ u ∈ U, f u ≤ g u := by
  simp only [setMapLe_iff, SetOrderSpec.le_upper, setUpperLe_singleton_iff]

/-- Singleton map-dominance equivalence for `SetOrderSpec.lower`. -/
theorem setMapLe_lower_singleton_iff {α : Type*} {U : Set α} {f g : α → ι → ℝ} :
    SetMapLe .lower U (fun u ↦ {f u}) (fun u ↦ {g u}) ↔ ∀ u ∈ U, f u ≤ g u := by
  simp only [setMapLe_iff, SetOrderSpec.le_lower, setLowerLe_singleton_iff]

/-- Singleton scalar-minimum equivalence via `weightedObj w id`. -/
theorem setScalarMinLe_singleton_iff {w a b : ι → ℝ} :
    SetScalarMinLe w {a} {b} ↔ weightedObj w id a ≤ weightedObj w id b := by
  simp only [setScalarMinLe_iff, setScalarMinVal_singleton, EReal.coe_le_coe_iff]

/-- Singleton strict scalar-minimum equivalence via `weightedObj w id`. -/
theorem setScalarMinLt_singleton_iff {w a b : ι → ℝ} :
    SetScalarMinLt w {a} {b} ↔ weightedObj w id a < weightedObj w id b := by
  simp only [setScalarMinLt_iff, setScalarMinVal_singleton, EReal.coe_lt_coe_iff]

/-- Under nonnegative weights `∀ i, 0 ≤ w i`, vector inequality `a ≤ b` implies singleton
scalar-minimum dominance `SetScalarMinLe w {a} {b}`. -/
theorem setScalarMinLe_singleton_of_le {w a b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    SetScalarMinLe w {a} {b} :=
  setScalarMinLe_singleton_iff.mpr (weightedObj_mono hw hab)

/-- Under `0 < w` in the `Pi` order on `ι → ℝ` (`0 ≤ w` and `w ≠ 0`), vector inequality `a ≤ b`
implies `SetScalarMinLe w {a} {b}`. -/
theorem setScalarMinLe_singleton_of_zero_lt {w a b : ι → ℝ} (hw : 0 < w) (hab : a ≤ b) :
    SetScalarMinLe w {a} {b} :=
  setScalarMinLe_singleton_of_le (fun i ↦ hw.le i) hab

/-- Under nonnegative weights `∀ i, 0 ≤ w i`, pointwise vector inequality on `U` implies
`SetMapLe (.scalarMin w) U` on singleton maps. -/
theorem setMapLe_scalarMin_singleton_of_le {α : Type*} {U : Set α} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f g : α → ι → ℝ} (hfg : ∀ u ∈ U, f u ≤ g u) :
    SetMapLe (.scalarMin w) U (fun u ↦ {f u}) (fun u ↦ {g u}) :=
  fun u hu ↦ setScalarMinLe_singleton_of_le hw (hfg u hu)

/-- Under `0 < w` in the `Pi` order on `ι → ℝ` (`∀ i, 0 ≤ w i` and `∃ i₀, 0 < w i₀`), strong
dominance `StronglyDominates a b` implies `SetScalarMinLt w {a} {b}`. -/
theorem setScalarMinLt_singleton_of_stronglyDominates {w a b : ι → ℝ} (hw : 0 < w)
    (hab : StronglyDominates a b) : SetScalarMinLt w {a} {b} := by
  obtain ⟨hw_nonneg, i₀, hi₀⟩ := Pi.lt_def.mp hw
  exact setScalarMinLt_singleton_iff.mpr
    (weightedObj_lt_of_stronglyDominates (J := id) hw_nonneg ⟨i₀, hi₀⟩ hab)

/-- Under `∀ i, 0 ≤ w i` and `w ≠ 0`, strong dominance `StronglyDominates a b` implies
`SetScalarMinLt w {a} {b}`. -/
theorem setScalarMinLt_singleton_of_ne_zero_of_stronglyDominates {w a b : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0) (hab : StronglyDominates a b) :
    SetScalarMinLt w {a} {b} :=
  setScalarMinLt_singleton_of_stronglyDominates (lt_of_le_of_ne hw hne.symm) hab

end Singletons

section SingletonCounterexamples

/-- Concrete `Fin 2 → ℝ` counterexample showing `SetScalarMinLt w {a} {b}` with strictly positive
weights `w = ![1 / 2, 1 / 2]` does not imply `a ≤ b` (nor `StronglyDominates a b`). -/
theorem setScalarMinLt_singleton_counterexample_fin_two :
    (∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
      SetScalarMinLt (![1 / 2, 1 / 2] : Fin 2 → ℝ) {![0, 2]} {![3, 0]} ∧
      ¬ ((![0, 2] : Fin 2 → ℝ) ≤ ![3, 0]) ∧
      ¬ StronglyDominates (![0, 2] : Fin 2 → ℝ) ![3, 0] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, fun hle ↦ ?_, ?_⟩
  · rw [setScalarMinLt_singleton_iff, weightedObj_fin_two, weightedObj_fin_two]
    norm_num
  · have h1 : (2 : ℝ) ≤ 0 := hle 1
    norm_num at h1
  · rw [stronglyDominates_fin_two]
    norm_num

/-- Concrete `Fin 2 → ℝ` counterexample showing `SetScalarMinLe w {a} {b}` with strictly positive
weights `w = ![1 / 2, 1 / 2]` does not imply `a ≤ b`. -/
theorem setScalarMinLe_singleton_counterexample_fin_two :
    (∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
      SetScalarMinLe (![1 / 2, 1 / 2] : Fin 2 → ℝ) {![0, 2]} {![3, 0]} ∧
      ¬ ((![0, 2] : Fin 2 → ℝ) ≤ ![3, 0]) := by
  obtain ⟨hw, hlt, hnle, _⟩ := setScalarMinLt_singleton_counterexample_fin_two
  exact ⟨hw, hlt.setScalarMinLe, hnle⟩

/-- Existential refutation of the converse to `setScalarMinLt_singleton_of_stronglyDominates` on
`Fin 2 → ℝ`. -/
theorem exists_setScalarMinLt_singleton_not_stronglyDominates :
    ∃ w a b : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ SetScalarMinLt w {a} {b} ∧ ¬ StronglyDominates a b := by
  obtain ⟨hw, hlt, _, hndom⟩ := setScalarMinLt_singleton_counterexample_fin_two
  exact ⟨![1 / 2, 1 / 2], ![0, 2], ![3, 0], hw, hlt, hndom⟩

/-- Existential refutation of the converse to `setScalarMinLe_singleton_of_le` on `Fin 2 → ℝ`. -/
theorem exists_setScalarMinLe_singleton_not_le :
    ∃ w a b : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ SetScalarMinLe w {a} {b} ∧ ¬ (a ≤ b) := by
  obtain ⟨hw, hle, hnle⟩ := setScalarMinLe_singleton_counterexample_fin_two
  exact ⟨![1 / 2, 1 / 2], ![0, 2], ![3, 0], hw, hle, hnle⟩

end SingletonCounterexamples

section ExternalStabilityInvariance

/-- External-stability invariance of `SetLowerLe`: replacing `A` and `B` by externally stable
subsets `A₀ ⊆ A` and `B₀ ⊆ B` preserves `SetLowerLe`. -/
theorem setLowerLe_congr_of_externalStability {ι α : Type*} [Preorder α]
    {A₀ A B₀ B : Set (ι → α)} (hA₀ : A₀ ⊆ A) (hA_stab : ∀ a ∈ A, ∃ e ∈ A₀, e ≤ a)
    (hB₀ : B₀ ⊆ B) (hB_stab : ∀ b ∈ B, ∃ e ∈ B₀, e ≤ b) : SetLowerLe A₀ B₀ ↔ SetLowerLe A B :=
  ⟨fun h ↦ ((setLowerLe_of_subset hA₀).trans h).trans hB_stab,
   fun h ↦ (SetLowerLe.trans hA_stab h).trans (setLowerLe_of_subset hB₀)⟩

/-- External-stability invariance of `SetLowerLt`: replacing `A` and `B` by externally stable
subsets `A₀ ⊆ A` and `B₀ ⊆ B` preserves `SetLowerLt`. -/
theorem setLowerLt_congr_of_externalStability {ι α : Type*} [Preorder α]
    {A₀ A B₀ B : Set (ι → α)} (hA₀ : A₀ ⊆ A) (hA_stab : ∀ a ∈ A, ∃ e ∈ A₀, e ≤ a)
    (hB₀ : B₀ ⊆ B) (hB_stab : ∀ b ∈ B, ∃ e ∈ B₀, e ≤ b) : SetLowerLt A₀ B₀ ↔ SetLowerLt A B :=
  ⟨fun h ↦ ((setLowerLe_of_subset hA₀).trans_lt h).trans_le hB_stab,
   fun h ↦ (SetLowerLe.trans_lt hA_stab h).trans_le (setLowerLe_of_subset hB₀)⟩

/-- Under nonnegative weights `∀ i, 0 ≤ w i`, replacing `A` by an externally stable subset
`A₀ ⊆ A` preserves `setScalarMinVal w`. -/
theorem setScalarMinVal_eq_of_externalStability {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {A₀ A : Set (ι → ℝ)} (hw : ∀ i, 0 ≤ w i) (hA₀ : A₀ ⊆ A)
    (hA_stab : ∀ a ∈ A, ∃ e ∈ A₀, e ≤ a) : setScalarMinVal w A₀ = setScalarMinVal w A := by
  refine le_antisymm (le_setScalarMinVal_iff.mpr fun a ha ↦ ?_) (setScalarMinVal_anti w hA₀)
  obtain ⟨e, he, hea⟩ := hA_stab a ha
  exact (setScalarMinVal_le_of_mem he).trans (EReal.coe_le_coe_iff.mpr (weightedObj_mono hw hea))

/-- External-stability invariance of `SetScalarMinLe w` under nonnegative weights `∀ i, 0 ≤ w i`. -/
theorem setScalarMinLe_congr_of_externalStability {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {A₀ A B₀ B : Set (ι → ℝ)} (hw : ∀ i, 0 ≤ w i) (hA₀ : A₀ ⊆ A)
    (hA_stab : ∀ a ∈ A, ∃ e ∈ A₀, e ≤ a) (hB₀ : B₀ ⊆ B) (hB_stab : ∀ b ∈ B, ∃ e ∈ B₀, e ≤ b) :
    SetScalarMinLe w A₀ B₀ ↔ SetScalarMinLe w A B := by
  simp only [setScalarMinLe_iff, setScalarMinVal_eq_of_externalStability hw hA₀ hA_stab,
    setScalarMinVal_eq_of_externalStability hw hB₀ hB_stab]

/-- External-stability invariance of `SetScalarMinLt w` under nonnegative weights `∀ i, 0 ≤ w i`. -/
theorem setScalarMinLt_congr_of_externalStability {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {A₀ A B₀ B : Set (ι → ℝ)} (hw : ∀ i, 0 ≤ w i) (hA₀ : A₀ ⊆ A)
    (hA_stab : ∀ a ∈ A, ∃ e ∈ A₀, e ≤ a) (hB₀ : B₀ ⊆ B) (hB_stab : ∀ b ∈ B, ∃ e ∈ B₀, e ≤ b) :
    SetScalarMinLt w A₀ B₀ ↔ SetScalarMinLt w A B := by
  simp only [setScalarMinLt_iff, setScalarMinVal_eq_of_externalStability hw hA₀ hA_stab,
    setScalarMinVal_eq_of_externalStability hw hB₀ hB_stab]

/-- Sharpness witness showing external-stability invariance fails for `SetUpperLe`: on
`Fin 2 → ℝ`, `A₀ = {![0, 0]}` is externally stable in `A = {![0, 0], ![1, 1]}` and satisfies
`SetUpperLe A₀ B` for `B = {![0, 0]}`, yet `¬ SetUpperLe A B`. -/
theorem exists_externalStability_not_setUpperLe_congr :
    ∃ A₀ A B : Set (Fin 2 → ℝ),
      A₀ ⊆ A ∧ (∀ a ∈ A, ∃ e ∈ A₀, e ≤ a) ∧ SetUpperLe A₀ B ∧ ¬ SetUpperLe A B := by
  refine ⟨{![0, 0]}, {![0, 0], ![1, 1]}, {![0, 0]}, by simp, ?_, by simp, fun h ↦ ?_⟩
  · rintro a (rfl | rfl)
    · exact ⟨![0, 0], rfl, le_rfl⟩
    · exact ⟨![0, 0], rfl, fun i ↦ by fin_cases i <;> norm_num⟩
  · obtain ⟨b, hb, hle⟩ := h ![1, 1] (by simp)
    rw [Set.mem_singleton_iff] at hb
    subst hb
    have h0 : (1 : ℝ) ≤ 0 := hle 0
    norm_num at h0

end ExternalStabilityInvariance

section SeparationWitnesses

/-- Concrete finite subsets `A = {![1, 1]}` and `B = {![2, 2], ![0, 3]}` of `Fin 2 → ℝ` satisfying
`SetUpperLe A B` (in fact `SetUpperLt A B`) while failing `SetLowerLe A B`. -/
theorem setUpperLe_not_setLowerLe_fin_two :
    SetUpperLt ({![1, 1]} : Set (Fin 2 → ℝ)) {![2, 2], ![0, 3]} ∧
      SetUpperLe ({![1, 1]} : Set (Fin 2 → ℝ)) {![2, 2], ![0, 3]} ∧
      ¬ SetLowerLe ({![1, 1]} : Set (Fin 2 → ℝ)) {![2, 2], ![0, 3]} := by
  have hlt : SetUpperLt ({![1, 1]} : Set (Fin 2 → ℝ)) {![2, 2], ![0, 3]} := by
    rintro a rfl
    exact ⟨![2, 2], by simp, by rw [stronglyDominates_fin_two]; norm_num⟩
  refine ⟨hlt, hlt.setUpperLe, fun hlow ↦ ?_⟩
  obtain ⟨a, ha, hle⟩ := hlow ![0, 3] (by simp)
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have h0 : (1 : ℝ) ≤ 0 := hle 0
  norm_num at h0

/-- Concrete finite subsets `A = {![0, 0], ![3, 0]}` and `B = {![1, 1]}` of `Fin 2 → ℝ` satisfying
`SetLowerLe A B` (in fact `SetLowerLt A B`) while failing `SetUpperLe A B`. -/
theorem setLowerLe_not_setUpperLe_fin_two :
    SetLowerLt ({![0, 0], ![3, 0]} : Set (Fin 2 → ℝ)) {![1, 1]} ∧
      SetLowerLe ({![0, 0], ![3, 0]} : Set (Fin 2 → ℝ)) {![1, 1]} ∧
      ¬ SetUpperLe ({![0, 0], ![3, 0]} : Set (Fin 2 → ℝ)) {![1, 1]} := by
  have hlt : SetLowerLt ({![0, 0], ![3, 0]} : Set (Fin 2 → ℝ)) {![1, 1]} := by
    rintro b rfl
    exact ⟨![0, 0], by simp, by rw [stronglyDominates_fin_two]; norm_num⟩
  refine ⟨hlt, hlt.setLowerLe, fun hup ↦ ?_⟩
  obtain ⟨b, hb, hle⟩ := hup ![3, 0] (by simp)
  rw [Set.mem_singleton_iff] at hb
  subst hb
  have h0 : (3 : ℝ) ≤ 1 := hle 0
  norm_num at h0

/-- Existence of nonempty compact subsets `A, B : Set (Fin 2 → ℝ)` with
`SetUpperLe A B ∧ ¬ SetLowerLe A B`. -/
theorem exists_compact_setUpperLe_not_setLowerLe :
    ∃ A B : Set (Fin 2 → ℝ),
      IsCompact A ∧ A.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
        SetUpperLe A B ∧ ¬ SetLowerLe A B := by
  obtain ⟨_, hup, hnlow⟩ := setUpperLe_not_setLowerLe_fin_two
  exact ⟨{![1, 1]}, {![2, 2], ![0, 3]},
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _, hup, hnlow⟩

/-- Existence of nonempty compact subsets `A, B : Set (Fin 2 → ℝ)` with
`SetLowerLe A B ∧ ¬ SetUpperLe A B`. -/
theorem exists_compact_setLowerLe_not_setUpperLe :
    ∃ A B : Set (Fin 2 → ℝ),
      IsCompact A ∧ A.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
        SetLowerLe A B ∧ ¬ SetUpperLe A B := by
  obtain ⟨_, hlow, hnup⟩ := setLowerLe_not_setUpperLe_fin_two
  exact ⟨{![0, 0], ![3, 0]}, {![1, 1]},
    ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _, hlow, hnup⟩

end SeparationWitnesses

end Multiobjective
