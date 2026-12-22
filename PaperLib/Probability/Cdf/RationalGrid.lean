/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational

/-!
# Countable Rational-Grid Extremum Reductions and Measurability on Compact Intervals

This module constructs countable `Option ℚ`-indexed rational grids on compact real intervals
`[lo, hi]` anchored at either endpoint, proves supremum and infimum reductions for one-sided
continuous and continuous functions on `[lo, hi]`, and deduces Borel measurability of
compact-interval suprema and infima for stochastic processes with one-sided continuous sample
paths. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.intervalGridPt`: countable `Option ℚ`-indexed evaluation grid in
  `[lo, hi]` mapping `none` and out-of-interval rationals to the right endpoint `hi`.
* `PaperLib.ProbabilityTheory.intervalGridPtLeft`: countable `Option ℚ`-indexed evaluation grid in
  `[lo, hi]` mapping `none` and out-of-interval rationals to the left endpoint `lo`.

## Main results

* `PaperLib.ProbabilityTheory.sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici`,
  `PaperLib.ProbabilityTheory.sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousWithinAt_Ici`,
  `PaperLib.ProbabilityTheory.sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousOn`,
  `PaperLib.ProbabilityTheory.sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousOn`: countable
  right-anchored rational-grid supremum and infimum reductions for functions right-continuous on
  `[lo, hi)` or continuous on `[lo, hi]`.
* `PaperLib.ProbabilityTheory.sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic`,
  `PaperLib.ProbabilityTheory.sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousWithinAt_Iic`,
  `PaperLib.ProbabilityTheory.sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousOn`,
  `PaperLib.ProbabilityTheory.sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousOn`: countable
  left-anchored rational-grid supremum and infimum reductions for functions left-continuous on
  `(lo, hi]` or continuous on `[lo, hi]`.
* `PaperLib.ProbabilityTheory.measurable_sSup_image_Icc_of_continuousWithinAt_Ici`,
  `PaperLib.ProbabilityTheory.measurable_sInf_image_Icc_of_continuousWithinAt_Ici`,
  `PaperLib.ProbabilityTheory.measurable_sSup_image_Icc_of_continuousWithinAt_Iic`,
  `PaperLib.ProbabilityTheory.measurable_sInf_image_Icc_of_continuousWithinAt_Iic`: Borel
  measurability of compact-interval suprema and infima for one-sided continuous processes.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer, New York, 1996,
  Section 2.3 (DOI: `10.1007/978-1-4757-2545-2`).
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*, Classics
  in Applied Mathematics 59, SIAM, Philadelphia, 2009, Chapter 3
  (DOI: `10.1137/1.9780898719017`).
* Eugenio Clerico, Hamish E Flynn, Patrick Rebeschini, *Uniform mean estimation for monotonic
  processes*, arXiv:2502.01244 (2025) (source licensed under CC BY 4.0).
-/

namespace PaperLib.ProbabilityTheory

public section

open Filter MeasureTheory Set
open scoped Topology

section IntervalGrids

/-- Countable evaluation grid in `[lo, hi]` indexed by `Option ℚ`, mapping `none` and rationals
outside `Set.Icc lo hi` to the right endpoint `hi`, and rationals inside `Set.Icc lo hi` to
themselves. -/
noncomputable def intervalGridPt (lo hi : ℝ) (q : Option ℚ) : ℝ :=
  Option.elim q hi fun (r : ℚ) ↦ if (r : ℝ) ∈ Set.Icc lo hi then (r : ℝ) else hi

/-- Unfolding identity for `PaperLib.ProbabilityTheory.intervalGridPt`. -/
theorem intervalGridPt_def (lo hi : ℝ) :
    intervalGridPt lo hi =
      fun q ↦ Option.elim q hi fun (r : ℚ) ↦ if (r : ℝ) ∈ Set.Icc lo hi then (r : ℝ) else hi :=
  (rfl)

/-- Evaluation of `intervalGridPt lo hi` at `none`. -/
@[simp, grind =]
theorem intervalGridPt_none (lo hi : ℝ) : intervalGridPt lo hi none = hi :=
  (rfl)

/-- Evaluation of `intervalGridPt lo hi` at `some q`. -/
@[simp, grind =]
theorem intervalGridPt_some (lo hi : ℝ) (q : ℚ) :
    intervalGridPt lo hi (some q) = if (q : ℝ) ∈ Set.Icc lo hi then (q : ℝ) else hi :=
  (rfl)

/-- For every rational `(q : ℝ) ∈ Set.Icc lo hi`, `intervalGridPt lo hi (some q)` evaluates to
`(q : ℝ)`. -/
theorem intervalGridPt_eq_of_mem_Icc {lo hi : ℝ} {q : ℚ} (hq : (q : ℝ) ∈ Set.Icc lo hi) :
    intervalGridPt lo hi (some q) = (q : ℝ) := by
  simp only [intervalGridPt_some, hq, ↓reduceIte]

/-- Whenever `lo ≤ hi`, every value of `intervalGridPt lo hi` belongs to `Set.Icc lo hi`. -/
theorem intervalGridPt_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (q : Option ℚ) :
    intervalGridPt lo hi q ∈ Set.Icc lo hi := by
  cases q with
  | none => exact ⟨h, le_rfl⟩
  | some q =>
    rw [intervalGridPt_some]
    split_ifs with hq
    · exact hq
    · exact ⟨h, le_rfl⟩

/-- Whenever `lo ≤ hi`, the range of `intervalGridPt lo hi` is contained in `Set.Icc lo hi`. -/
theorem range_intervalGridPt_subset_Icc {lo hi : ℝ} (h : lo ≤ hi) :
    Set.range (intervalGridPt lo hi) ⊆ Set.Icc lo hi :=
  Set.range_subset_iff.mpr (intervalGridPt_mem_Icc h)

/-- Countable evaluation grid in `[lo, hi]` indexed by `Option ℚ`, mapping `none` and rationals
outside `Set.Icc lo hi` to the left endpoint `lo`, and rationals inside `Set.Icc lo hi` to
themselves. -/
noncomputable def intervalGridPtLeft (lo hi : ℝ) (q : Option ℚ) : ℝ :=
  Option.elim q lo fun (r : ℚ) ↦ if (r : ℝ) ∈ Set.Icc lo hi then (r : ℝ) else lo

/-- Unfolding identity for `PaperLib.ProbabilityTheory.intervalGridPtLeft`. -/
theorem intervalGridPtLeft_def (lo hi : ℝ) :
    intervalGridPtLeft lo hi =
      fun q ↦ Option.elim q lo fun (r : ℚ) ↦ if (r : ℝ) ∈ Set.Icc lo hi then (r : ℝ) else lo :=
  (rfl)

/-- Evaluation of `intervalGridPtLeft lo hi` at `none`. -/
@[simp, grind =]
theorem intervalGridPtLeft_none (lo hi : ℝ) : intervalGridPtLeft lo hi none = lo :=
  (rfl)

/-- Evaluation of `intervalGridPtLeft lo hi` at `some q`. -/
@[simp, grind =]
theorem intervalGridPtLeft_some (lo hi : ℝ) (q : ℚ) :
    intervalGridPtLeft lo hi (some q) = if (q : ℝ) ∈ Set.Icc lo hi then (q : ℝ) else lo :=
  (rfl)

/-- For every rational `(q : ℝ) ∈ Set.Icc lo hi`, `intervalGridPtLeft lo hi (some q)` evaluates to
`(q : ℝ)`. -/
theorem intervalGridPtLeft_eq_of_mem_Icc {lo hi : ℝ} {q : ℚ} (hq : (q : ℝ) ∈ Set.Icc lo hi) :
    intervalGridPtLeft lo hi (some q) = (q : ℝ) := by
  simp only [intervalGridPtLeft_some, hq, ↓reduceIte]

/-- Whenever `lo ≤ hi`, every value of `intervalGridPtLeft lo hi` belongs to `Set.Icc lo hi`. -/
theorem intervalGridPtLeft_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (q : Option ℚ) :
    intervalGridPtLeft lo hi q ∈ Set.Icc lo hi := by
  cases q with
  | none => exact ⟨le_rfl, h⟩
  | some q =>
    rw [intervalGridPtLeft_some]
    split_ifs with hq
    · exact hq
    · exact ⟨le_rfl, h⟩

/-- Whenever `lo ≤ hi`, the range of `intervalGridPtLeft lo hi` is contained in `Set.Icc lo hi`. -/
theorem range_intervalGridPtLeft_subset_Icc {lo hi : ℝ} (h : lo ≤ hi) :
    Set.range (intervalGridPtLeft lo hi) ⊆ Set.Icc lo hi :=
  Set.range_subset_iff.mpr (intervalGridPtLeft_mem_Icc h)

end IntervalGrids

section ReductionHelpers

private lemma bddAbove_neg_image_Icc {lo hi : ℝ} {g : ℝ → ℝ}
    (hbdd : BddBelow (g '' Set.Icc lo hi)) :
    BddAbove ((fun x ↦ -g x) '' Set.Icc lo hi) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨-c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact neg_le_neg (hc (Set.mem_image_of_mem g hx))

private lemma sInf_image_Icc_eq_neg_sSup {lo hi : ℝ} (h_le : lo ≤ hi) {g : ℝ → ℝ}
    (hbdd : BddBelow (g '' Set.Icc lo hi)) :
    sInf (g '' Set.Icc lo hi) = -sSup ((fun x ↦ -g x) '' Set.Icc lo hi) := by
  have hne : (g '' Set.Icc lo hi).Nonempty := (Set.nonempty_Icc.mpr h_le).image g
  have hne_neg : ((fun x ↦ -g x) '' Set.Icc lo hi).Nonempty :=
    (Set.nonempty_Icc.mpr h_le).image _
  have hbdd_neg := bddAbove_neg_image_Icc hbdd
  refine le_antisymm ?_ ?_
  · refine le_neg.mp (csSup_le hne_neg ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (csInf_le hbdd (Set.mem_image_of_mem g hx))
  · refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le.mp (le_csSup hbdd_neg (Set.mem_image_of_mem _ hx))

private lemma iInf_eq_neg_iSup_neg {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbdd : BddBelow (Set.range f)) :
    (⨅ i, f i) = -⨆ i, (-f i) := by
  have hbdd_neg : BddAbove (Set.range fun i ↦ -f i) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨-c, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact neg_le_neg (hc ⟨i, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine le_neg.mp (ciSup_le fun i ↦ neg_le_neg (ciInf_le hbdd i))
  · refine le_ciInf fun i ↦ neg_le.mp (le_ciSup hbdd_neg i)

end ReductionHelpers

section RightContinuousReductions

private lemma continuousWithinAt_Ici_of_continuousOn_Icc {lo hi : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc lo hi)) {x : ℝ} (hx : x ∈ Set.Ico lo hi) :
    ContinuousWithinAt g (Set.Ici x) x :=
  (hg x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsGE hx.2) fun _ hy ↦ ⟨hx.1.trans hy.1, hy.2.le⟩)

/-- Right-continuous supremum reduction on `[lo, hi]`: if `lo ≤ hi`, `g : ℝ → ℝ` is bounded above
on `Set.Icc lo hi`, and `g` is right-continuous at every point of `Set.Ico lo hi`, then
`sSup (g '' Set.Icc lo hi)` equals the countable supremum over `intervalGridPt lo hi`. -/
theorem sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hbdd : BddAbove (g '' Set.Icc lo hi))
    (hrc : ∀ x ∈ Set.Ico lo hi, ContinuousWithinAt g (Set.Ici x) x) :
    sSup (g '' Set.Icc lo hi) = ⨆ q : Option ℚ, g (intervalGridPt lo hi q) := by
  have h_sub : Set.range (fun q : Option ℚ ↦ g (intervalGridPt lo hi q)) ⊆ g '' Set.Icc lo hi := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_image_of_mem g (intervalGridPt_mem_Icc h_le q)
  have hbdd_range : BddAbove (Set.range (fun q : Option ℚ ↦ g (intervalGridPt lo hi q))) :=
    hbdd.mono h_sub
  refine le_antisymm ?_ (ciSup_le fun q ↦
    le_csSup hbdd (Set.mem_image_of_mem g (intervalGridPt_mem_Icc h_le q)))
  refine csSup_le ((Set.nonempty_Icc.mpr h_le).image g) ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact le_ciSup hbdd_range none
  · by_contra! h_gt
    set M := ⨆ q : Option ℚ, g (intervalGridPt lo hi q)
    obtain ⟨u, hxu, hu_sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((hrc x ⟨hx.1, hlt⟩).eventually (Ioi_mem_nhds h_gt))
    obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn (lt_min hxu hlt)
    have hq_Ico : (q : ℝ) ∈ Set.Ico x u := ⟨hxq.le, hqu.trans_le (min_le_left u hi)⟩
    have hq_Icc : (q : ℝ) ∈ Set.Icc lo hi :=
      ⟨hx.1.trans hxq.le, (hqu.trans_le (min_le_right u hi)).le⟩
    have hq_le : g (intervalGridPt lo hi (some q)) ≤ M := le_ciSup hbdd_range (some q)
    rw [intervalGridPt_eq_of_mem_Icc hq_Icc] at hq_le
    exact not_lt_of_ge hq_le (hu_sub hq_Ico)

/-- Right-continuous infimum reduction on `[lo, hi]`: if `lo ≤ hi`, `g : ℝ → ℝ` is bounded below
on `Set.Icc lo hi`, and `g` is right-continuous at every point of `Set.Ico lo hi`, then
`sInf (g '' Set.Icc lo hi)` equals the countable infimum over `intervalGridPt lo hi`. -/
theorem sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousWithinAt_Ici {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hbdd : BddBelow (g '' Set.Icc lo hi))
    (hrc : ∀ x ∈ Set.Ico lo hi, ContinuousWithinAt g (Set.Ici x) x) :
    sInf (g '' Set.Icc lo hi) = ⨅ q : Option ℚ, g (intervalGridPt lo hi q) := by
  have h_sub : Set.range (fun q : Option ℚ ↦ g (intervalGridPt lo hi q)) ⊆ g '' Set.Icc lo hi := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_image_of_mem g (intervalGridPt_mem_Icc h_le q)
  have hsup := sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici
    h_le (bddAbove_neg_image_Icc hbdd) fun x hx ↦ (hrc x hx).neg
  rw [sInf_image_Icc_eq_neg_sSup h_le hbdd, hsup, ← iInf_eq_neg_iSup_neg (hbdd.mono h_sub)]

/-- Continuous supremum reduction onto the right-anchored rational grid: if `lo ≤ hi` and `g` is
continuous on `Set.Icc lo hi`, then `sSup (g '' Set.Icc lo hi)` equals the countable supremum
over `intervalGridPt lo hi`. -/
theorem sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousOn {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc lo hi)) :
    sSup (g '' Set.Icc lo hi) = ⨆ q : Option ℚ, g (intervalGridPt lo hi q) :=
  sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici h_le
    (isCompact_Icc.image_of_continuousOn hg).bddAbove
    fun _ hx ↦ continuousWithinAt_Ici_of_continuousOn_Icc hg hx

/-- Continuous infimum reduction onto the right-anchored rational grid: if `lo ≤ hi` and `g` is
continuous on `Set.Icc lo hi`, then `sInf (g '' Set.Icc lo hi)` equals the countable infimum
over `intervalGridPt lo hi`. -/
theorem sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousOn {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc lo hi)) :
    sInf (g '' Set.Icc lo hi) = ⨅ q : Option ℚ, g (intervalGridPt lo hi q) :=
  sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousWithinAt_Ici h_le
    (isCompact_Icc.image_of_continuousOn hg).bddBelow
    fun _ hx ↦ continuousWithinAt_Ici_of_continuousOn_Icc hg hx

end RightContinuousReductions

section LeftContinuousReductions

private lemma continuousWithinAt_Iic_of_continuousOn_Icc {lo hi : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc lo hi)) {x : ℝ} (hx : x ∈ Set.Ioc lo hi) :
    ContinuousWithinAt g (Set.Iic x) x :=
  (hg x ⟨hx.1.le, hx.2⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ioc_mem_nhdsLE hx.1) fun _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2⟩)

/-- Left-continuous supremum reduction on `[lo, hi]`: if `lo ≤ hi`, `g : ℝ → ℝ` is bounded above
on `Set.Icc lo hi`, and `g` is left-continuous at every point of `Set.Ioc lo hi`, then
`sSup (g '' Set.Icc lo hi)` equals the countable supremum over `intervalGridPtLeft lo hi`. -/
theorem sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hbdd : BddAbove (g '' Set.Icc lo hi))
    (hlc : ∀ x ∈ Set.Ioc lo hi, ContinuousWithinAt g (Set.Iic x) x) :
    sSup (g '' Set.Icc lo hi) = ⨆ q : Option ℚ, g (intervalGridPtLeft lo hi q) := by
  have h_sub :
      Set.range (fun q : Option ℚ ↦ g (intervalGridPtLeft lo hi q)) ⊆ g '' Set.Icc lo hi := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_image_of_mem g (intervalGridPtLeft_mem_Icc h_le q)
  have hbdd_range :
      BddAbove (Set.range (fun q : Option ℚ ↦ g (intervalGridPtLeft lo hi q))) :=
    hbdd.mono h_sub
  refine le_antisymm ?_ (ciSup_le fun q ↦
    le_csSup hbdd (Set.mem_image_of_mem g (intervalGridPtLeft_mem_Icc h_le q)))
  refine csSup_le ((Set.nonempty_Icc.mpr h_le).image g) ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact le_ciSup hbdd_range none
  · by_contra! h_gt
    set M := ⨆ q : Option ℚ, g (intervalGridPtLeft lo hi q)
    obtain ⟨u, hux, hu_sub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp
      ((hlc x ⟨hlt, hx.2⟩).eventually (Ioi_mem_nhds h_gt))
    obtain ⟨q, hqu, hqx⟩ := exists_rat_btwn (max_lt hux hlt)
    have hq_Ioc : (q : ℝ) ∈ Set.Ioc u x := ⟨(le_max_left u lo).trans_lt hqu, hqx.le⟩
    have hq_Icc : (q : ℝ) ∈ Set.Icc lo hi :=
      ⟨(le_max_right u lo).trans hqu.le, hqx.le.trans hx.2⟩
    have hq_le : g (intervalGridPtLeft lo hi (some q)) ≤ M := le_ciSup hbdd_range (some q)
    rw [intervalGridPtLeft_eq_of_mem_Icc hq_Icc] at hq_le
    exact not_lt_of_ge hq_le (hu_sub hq_Ioc)

/-- Left-continuous infimum reduction on `[lo, hi]`: if `lo ≤ hi`, `g : ℝ → ℝ` is bounded below
on `Set.Icc lo hi`, and `g` is left-continuous at every point of `Set.Ioc lo hi`, then
`sInf (g '' Set.Icc lo hi)` equals the countable infimum over `intervalGridPtLeft lo hi`. -/
theorem sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousWithinAt_Iic {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hbdd : BddBelow (g '' Set.Icc lo hi))
    (hlc : ∀ x ∈ Set.Ioc lo hi, ContinuousWithinAt g (Set.Iic x) x) :
    sInf (g '' Set.Icc lo hi) = ⨅ q : Option ℚ, g (intervalGridPtLeft lo hi q) := by
  have h_sub :
      Set.range (fun q : Option ℚ ↦ g (intervalGridPtLeft lo hi q)) ⊆ g '' Set.Icc lo hi := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_image_of_mem g (intervalGridPtLeft_mem_Icc h_le q)
  have hsup := sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic
    h_le (bddAbove_neg_image_Icc hbdd) fun x hx ↦ (hlc x hx).neg
  rw [sInf_image_Icc_eq_neg_sSup h_le hbdd, hsup, ← iInf_eq_neg_iSup_neg (hbdd.mono h_sub)]

/-- Continuous supremum reduction onto the left-anchored rational grid: if `lo ≤ hi` and `g` is
continuous on `Set.Icc lo hi`, then `sSup (g '' Set.Icc lo hi)` equals the countable supremum
over `intervalGridPtLeft lo hi`. -/
theorem sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousOn {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc lo hi)) :
    sSup (g '' Set.Icc lo hi) = ⨆ q : Option ℚ, g (intervalGridPtLeft lo hi q) :=
  sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic h_le
    (isCompact_Icc.image_of_continuousOn hg).bddAbove
    fun _ hx ↦ continuousWithinAt_Iic_of_continuousOn_Icc hg hx

/-- Continuous infimum reduction onto the left-anchored rational grid: if `lo ≤ hi` and `g` is
continuous on `Set.Icc lo hi`, then `sInf (g '' Set.Icc lo hi)` equals the countable infimum
over `intervalGridPtLeft lo hi`. -/
theorem sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousOn {lo hi : ℝ}
    (h_le : lo ≤ hi) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc lo hi)) :
    sInf (g '' Set.Icc lo hi) = ⨅ q : Option ℚ, g (intervalGridPtLeft lo hi q) :=
  sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousWithinAt_Iic h_le
    (isCompact_Icc.image_of_continuousOn hg).bddBelow
    fun _ hx ↦ continuousWithinAt_Iic_of_continuousOn_Icc hg hx

end LeftContinuousReductions

section Measurability

/-- Borel measurability of the compact-interval supremum `ω ↦ sSup (X ω '' Set.Icc lo hi)`
for a family `X : Ω → ℝ → ℝ` whose paths are bounded above on `[lo, hi]` and right-continuous
on `[lo, hi)`, and whose coordinate maps `ω ↦ X ω x` (`x ∈ Set.Icc lo hi`) are measurable. -/
theorem measurable_sSup_image_Icc_of_continuousWithinAt_Ici {Ω : Type*} [MeasurableSpace Ω]
    {lo hi : ℝ} (h_le : lo ≤ hi) {X : Ω → ℝ → ℝ}
    (hmeas : ∀ x ∈ Set.Icc lo hi, Measurable (fun ω ↦ X ω x))
    (hbdd : ∀ ω, BddAbove (X ω '' Set.Icc lo hi))
    (hrc : ∀ ω, ∀ x ∈ Set.Ico lo hi, ContinuousWithinAt (X ω) (Set.Ici x) x) :
    Measurable (fun ω ↦ sSup (X ω '' Set.Icc lo hi)) := by
  have heq : (fun ω ↦ sSup (X ω '' Set.Icc lo hi)) =
      fun ω ↦ ⨆ q : Option ℚ, X ω (intervalGridPt lo hi q) :=
    funext fun ω ↦ sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici
      h_le (hbdd ω) (hrc ω)
  rw [heq]
  exact Measurable.iSup fun q ↦ hmeas _ (intervalGridPt_mem_Icc h_le q)

/-- Borel measurability of the compact-interval infimum `ω ↦ sInf (X ω '' Set.Icc lo hi)`
for a family `X : Ω → ℝ → ℝ` whose paths are bounded below on `[lo, hi]` and right-continuous
on `[lo, hi)`, and whose coordinate maps `ω ↦ X ω x` (`x ∈ Set.Icc lo hi`) are measurable. -/
theorem measurable_sInf_image_Icc_of_continuousWithinAt_Ici {Ω : Type*} [MeasurableSpace Ω]
    {lo hi : ℝ} (h_le : lo ≤ hi) {X : Ω → ℝ → ℝ}
    (hmeas : ∀ x ∈ Set.Icc lo hi, Measurable (fun ω ↦ X ω x))
    (hbdd : ∀ ω, BddBelow (X ω '' Set.Icc lo hi))
    (hrc : ∀ ω, ∀ x ∈ Set.Ico lo hi, ContinuousWithinAt (X ω) (Set.Ici x) x) :
    Measurable (fun ω ↦ sInf (X ω '' Set.Icc lo hi)) := by
  have heq : (fun ω ↦ sInf (X ω '' Set.Icc lo hi)) =
      fun ω ↦ ⨅ q : Option ℚ, X ω (intervalGridPt lo hi q) :=
    funext fun ω ↦ sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousWithinAt_Ici
      h_le (hbdd ω) (hrc ω)
  rw [heq]
  exact Measurable.iInf fun q ↦ hmeas _ (intervalGridPt_mem_Icc h_le q)

/-- Borel measurability of the compact-interval supremum `ω ↦ sSup (X ω '' Set.Icc lo hi)`
for a family `X : Ω → ℝ → ℝ` whose paths are bounded above on `[lo, hi]` and left-continuous
on `(lo, hi]`, and whose coordinate maps `ω ↦ X ω x` (`x ∈ Set.Icc lo hi`) are measurable. -/
theorem measurable_sSup_image_Icc_of_continuousWithinAt_Iic {Ω : Type*} [MeasurableSpace Ω]
    {lo hi : ℝ} (h_le : lo ≤ hi) {X : Ω → ℝ → ℝ}
    (hmeas : ∀ x ∈ Set.Icc lo hi, Measurable (fun ω ↦ X ω x))
    (hbdd : ∀ ω, BddAbove (X ω '' Set.Icc lo hi))
    (hlc : ∀ ω, ∀ x ∈ Set.Ioc lo hi, ContinuousWithinAt (X ω) (Set.Iic x) x) :
    Measurable (fun ω ↦ sSup (X ω '' Set.Icc lo hi)) := by
  have heq : (fun ω ↦ sSup (X ω '' Set.Icc lo hi)) =
      fun ω ↦ ⨆ q : Option ℚ, X ω (intervalGridPtLeft lo hi q) :=
    funext fun ω ↦ sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic
      h_le (hbdd ω) (hlc ω)
  rw [heq]
  exact Measurable.iSup fun q ↦ hmeas _ (intervalGridPtLeft_mem_Icc h_le q)

/-- Borel measurability of the compact-interval infimum `ω ↦ sInf (X ω '' Set.Icc lo hi)`
for a family `X : Ω → ℝ → ℝ` whose paths are bounded below on `[lo, hi]` and left-continuous
on `(lo, hi]`, and whose coordinate maps `ω ↦ X ω x` (`x ∈ Set.Icc lo hi`) are measurable. -/
theorem measurable_sInf_image_Icc_of_continuousWithinAt_Iic {Ω : Type*} [MeasurableSpace Ω]
    {lo hi : ℝ} (h_le : lo ≤ hi) {X : Ω → ℝ → ℝ}
    (hmeas : ∀ x ∈ Set.Icc lo hi, Measurable (fun ω ↦ X ω x))
    (hbdd : ∀ ω, BddBelow (X ω '' Set.Icc lo hi))
    (hlc : ∀ ω, ∀ x ∈ Set.Ioc lo hi, ContinuousWithinAt (X ω) (Set.Iic x) x) :
    Measurable (fun ω ↦ sInf (X ω '' Set.Icc lo hi)) := by
  have heq : (fun ω ↦ sInf (X ω '' Set.Icc lo hi)) =
      fun ω ↦ ⨅ q : Option ℚ, X ω (intervalGridPtLeft lo hi q) :=
    funext fun ω ↦ sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousWithinAt_Iic
      h_le (hbdd ω) (hlc ω)
  rw [heq]
  exact Measurable.iInf fun q ↦ hmeas _ (intervalGridPtLeft_mem_Icc h_le q)

end Measurability

end

section NonVacuityAndSharpness

open Filter MeasureTheory Set
open scoped Topology

private lemma continuousWithinAt_Ici_indicator_Ici (c x : ℝ) :
    ContinuousWithinAt (Set.indicator (Set.Ici c) (fun _ ↦ (1 : ℝ))) (Set.Ici x) x := by
  rcases le_or_gt c x with hcx | hxc
  · have hx_mem : x ∈ Set.Ici c := hcx
    refine (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy ↦ Set.indicator_of_mem (hcx.trans hy) _)
      (Set.indicator_of_mem hx_mem _)
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_
      (Set.indicator_of_notMem (not_le.mpr hxc) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxc)] with y hy
    exact Set.indicator_of_notMem (not_le.mpr hy) _

private lemma continuousWithinAt_Ici_indicator_Iio (c x : ℝ) :
    ContinuousWithinAt (Set.indicator (Set.Iio c) (fun _ ↦ (1 : ℝ))) (Set.Ici x) x := by
  rcases le_or_gt c x with hcx | hxc
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr
      (fun y hy ↦ Set.indicator_of_notMem (not_lt.mpr (hcx.trans hy)) _)
      (Set.indicator_of_notMem (not_lt.mpr hcx) _)
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_
      (Set.indicator_of_mem hxc _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxc)] with y hy
    exact Set.indicator_of_mem hy _

private lemma continuousWithinAt_Iic_indicator_Iic (c x : ℝ) :
    ContinuousWithinAt (Set.indicator (Set.Iic c) (fun _ ↦ (1 : ℝ))) (Set.Iic x) x := by
  rcases le_or_gt x c with hxc | hcx
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy ↦ Set.indicator_of_mem (hy.trans hxc) _)
      (Set.indicator_of_mem hxc _)
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_
      (Set.indicator_of_notMem (not_le.mpr hcx) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcx)] with y hy
    exact Set.indicator_of_notMem (not_le.mpr hy) _

private lemma continuousWithinAt_Iic_indicator_Ioi (c x : ℝ) :
    ContinuousWithinAt (Set.indicator (Set.Ioi c) (fun _ ↦ (1 : ℝ))) (Set.Iic x) x := by
  rcases le_or_gt x c with hxc | hcx
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr
      (fun y hy ↦ Set.indicator_of_notMem (not_lt.mpr (hy.trans hxc)) _)
      (Set.indicator_of_notMem (not_lt.mpr hxc) _)
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_
      (Set.indicator_of_mem hcx _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcx)] with y hy
    exact Set.indicator_of_mem hy _

private lemma indicator_bddAbove (s : Set ℝ) (A : Set ℝ) :
    BddAbove (Set.indicator s (fun _ ↦ (1 : ℝ)) '' A) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

private lemma indicator_bddBelow (s : Set ℝ) (A : Set ℝ) :
    BddBelow (Set.indicator s (fun _ ↦ (1 : ℝ)) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

private lemma sqrt_two_lt_two : √2 < 2 := by
  have hlt : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
  calc
    √2 < √((2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt zero_le_two hlt
    _ = 2 := Real.sqrt_sq zero_le_two

private lemma half_sqrt_two_mem_Ioo : (√2 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  exact ⟨by positivity, (div_lt_one zero_lt_two).mpr sqrt_two_lt_two⟩

private lemma half_sqrt_two_ne_rat (q : ℚ) : (q : ℝ) ≠ √2 / 2 := by
  intro hq
  apply irrational_sqrt_two
  refine ⟨2 * q, ?_⟩
  push_cast
  linarith

-- Non-vacuity: right-continuous indicator on `[0, 1]` with irrational jump `√2 / 2`,
-- plus measurable process `ω ↦ (x ↦ ω * g₊ x)`.
example :
    let g := Set.indicator (Set.Ici (√2 / 2)) (fun _ ↦ (1 : ℝ))
    let X : ℝ → ℝ → ℝ := fun ω x ↦ ω * g x
    (sSup (g '' Set.Icc 0 1) = ⨆ q : Option ℚ, g (intervalGridPt 0 1 q)) ∧
      (sInf (g '' Set.Icc 0 1) = ⨅ q : Option ℚ, g (intervalGridPt 0 1 q)) ∧
      sSup (g '' Set.Icc 0 1) = 1 ∧
      sInf (g '' Set.Icc 0 1) = 0 ∧
      Measurable (fun ω ↦ sSup (X ω '' Set.Icc 0 1)) ∧
      Measurable (fun ω ↦ sInf (X ω '' Set.Icc 0 1)) := by
  intro g X
  have hc := half_sqrt_two_mem_Ioo
  have hrc : ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt g (Set.Ici x) x :=
    fun x _ ↦ continuousWithinAt_Ici_indicator_Ici (√2 / 2) x
  have hsup : sSup (g '' Set.Icc 0 1) = ⨆ q : Option ℚ, g (intervalGridPt 0 1 q) :=
    sSup_image_Icc_eq_iSup_intervalGridPt_of_continuousWithinAt_Ici
      zero_le_one (indicator_bddAbove _ _) hrc
  have hinf : sInf (g '' Set.Icc 0 1) = ⨅ q : Option ℚ, g (intervalGridPt 0 1 q) :=
    sInf_image_Icc_eq_iInf_intervalGridPt_of_continuousWithinAt_Ici
      zero_le_one (indicator_bddBelow _ _) hrc
  have hsup_eq : sSup (g '' Set.Icc 0 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨g 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      by_cases hx : x ∈ Set.Ici (√2 / 2) <;> simp [g, hx]
    · refine le_csSup (indicator_bddAbove _ _) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact Set.indicator_of_mem (hc.2.le : √2 / 2 ≤ 1) _
  have hinf_eq : sInf (g '' Set.Icc 0 1) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_)
    · refine csInf_le (indicator_bddBelow _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      exact Set.indicator_of_notMem (not_le.mpr hc.1) _
    · rintro _ ⟨x, _, rfl⟩
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hX_meas : ∀ x ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ω ↦ X ω x) :=
    fun x _ ↦ measurable_id.mul_const (g x)
  have hX_bdd_above : ∀ ω, BddAbove (X ω '' Set.Icc 0 1) := by
    intro ω
    refine ⟨|ω|, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Set.Ici (√2 / 2)
    · simp [X, g, hx, le_abs_self ω]
    · simp [X, g, hx]
  have hX_bdd_below : ∀ ω, BddBelow (X ω '' Set.Icc 0 1) := by
    intro ω
    refine ⟨-|ω|, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Set.Ici (√2 / 2)
    · simp [X, g, hx, neg_abs_le ω]
    · simp [X, g, hx]
  have hX_rc : ∀ ω, ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt (X ω) (Set.Ici x) x :=
    fun ω x hx ↦ continuousWithinAt_const.mul (hrc x hx)
  exact ⟨hsup, hinf, hsup_eq, hinf_eq,
    measurable_sSup_image_Icc_of_continuousWithinAt_Ici
      zero_le_one hX_meas hX_bdd_above hX_rc,
    measurable_sInf_image_Icc_of_continuousWithinAt_Ici
      zero_le_one hX_meas hX_bdd_below hX_rc⟩

-- Non-vacuity: left-continuous indicator on `[0, 1]` with irrational jump `√2 / 2`,
-- plus measurable process `ω ↦ (x ↦ ω * g₋ x)`.
example :
    let g := Set.indicator (Set.Iic (√2 / 2)) (fun _ ↦ (1 : ℝ))
    let X : ℝ → ℝ → ℝ := fun ω x ↦ ω * g x
    (sSup (g '' Set.Icc 0 1) = ⨆ q : Option ℚ, g (intervalGridPtLeft 0 1 q)) ∧
      (sInf (g '' Set.Icc 0 1) = ⨅ q : Option ℚ, g (intervalGridPtLeft 0 1 q)) ∧
      sSup (g '' Set.Icc 0 1) = 1 ∧
      sInf (g '' Set.Icc 0 1) = 0 ∧
      Measurable (fun ω ↦ sSup (X ω '' Set.Icc 0 1)) ∧
      Measurable (fun ω ↦ sInf (X ω '' Set.Icc 0 1)) := by
  intro g X
  have hc := half_sqrt_two_mem_Ioo
  have hlc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt g (Set.Iic x) x :=
    fun x _ ↦ continuousWithinAt_Iic_indicator_Iic (√2 / 2) x
  have hsup : sSup (g '' Set.Icc 0 1) = ⨆ q : Option ℚ, g (intervalGridPtLeft 0 1 q) :=
    sSup_image_Icc_eq_iSup_intervalGridPtLeft_of_continuousWithinAt_Iic
      zero_le_one (indicator_bddAbove _ _) hlc
  have hinf : sInf (g '' Set.Icc 0 1) = ⨅ q : Option ℚ, g (intervalGridPtLeft 0 1 q) :=
    sInf_image_Icc_eq_iInf_intervalGridPtLeft_of_continuousWithinAt_Iic
      zero_le_one (indicator_bddBelow _ _) hlc
  have hsup_eq : sSup (g '' Set.Icc 0 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨g 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      by_cases hx : x ∈ Set.Iic (√2 / 2) <;> simp [g, hx]
    · refine le_csSup (indicator_bddAbove _ _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      exact Set.indicator_of_mem hc.1.le _
  have hinf_eq : sInf (g '' Set.Icc 0 1) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨g 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ ?_)
    · refine csInf_le (indicator_bddBelow _ _) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact Set.indicator_of_notMem (not_le.mpr hc.2) _
    · rintro _ ⟨x, _, rfl⟩
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hX_meas : ∀ x ∈ Set.Icc (0 : ℝ) 1, Measurable (fun ω ↦ X ω x) :=
    fun x _ ↦ measurable_id.mul_const (g x)
  have hX_bdd_above : ∀ ω, BddAbove (X ω '' Set.Icc 0 1) := by
    intro ω
    refine ⟨|ω|, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Set.Iic (√2 / 2)
    · simp [X, g, hx, le_abs_self ω]
    · simp [X, g, hx]
  have hX_bdd_below : ∀ ω, BddBelow (X ω '' Set.Icc 0 1) := by
    intro ω
    refine ⟨-|ω|, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Set.Iic (√2 / 2)
    · simp [X, g, hx, neg_abs_le ω]
    · simp [X, g, hx]
  have hX_lc : ∀ ω, ∀ x ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt (X ω) (Set.Iic x) x :=
    fun ω x hx ↦ continuousWithinAt_const.mul (hlc x hx)
  exact ⟨hsup, hinf, hsup_eq, hinf_eq,
    measurable_sSup_image_Icc_of_continuousWithinAt_Iic
      zero_le_one hX_meas hX_bdd_above hX_lc,
    measurable_sInf_image_Icc_of_continuousWithinAt_Iic
      zero_le_one hX_meas hX_bdd_below hX_lc⟩

-- Sharpness: `intervalGridPtLeft 0 √2` misses both right-continuous upward and downward jumps at
-- `hi = √2`.
example :
    let hUp := Set.indicator (Set.Ici √2) (fun _ ↦ (1 : ℝ))
    let hDown := Set.indicator (Set.Iio √2) (fun _ ↦ (1 : ℝ))
    (∀ x : ℝ, ContinuousWithinAt hUp (Set.Ici x) x) ∧
      sSup (hUp '' Set.Icc 0 √2) = 1 ∧
      (⨆ q : Option ℚ, hUp (intervalGridPtLeft 0 √2 q)) = 0 ∧
      (∀ x : ℝ, ContinuousWithinAt hDown (Set.Ici x) x) ∧
      sInf (hDown '' Set.Icc 0 √2) = 0 ∧
      (⨅ q : Option ℚ, hDown (intervalGridPtLeft 0 √2 q)) = 1 := by
  intro hUp hDown
  have hs_nonneg : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hs_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hgrid_lt : ∀ q : Option ℚ, intervalGridPtLeft 0 √2 q < √2 := by
    intro q
    have hle := (intervalGridPtLeft_mem_Icc hs_nonneg q).2
    refine lt_of_le_of_ne hle ?_
    cases q with
    | none => simpa using hs_pos.ne
    | some r =>
      rw [intervalGridPtLeft_some]
      split_ifs with hr
      · intro h_eq
        exact irrational_sqrt_two ⟨r, h_eq⟩
      · exact hs_pos.ne
  refine ⟨continuousWithinAt_Ici_indicator_Ici √2, ?_, ?_,
    continuousWithinAt_Ici_indicator_Iio √2, ?_, ?_⟩
  · refine le_antisymm ?_ (le_csSup (indicator_bddAbove _ _)
      ⟨√2, ⟨hs_nonneg, le_rfl⟩, Set.indicator_of_mem le_rfl _⟩)
    refine csSup_le ⟨hUp √2, ⟨√2, ⟨hs_nonneg, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ Set.Ici √2 <;> simp [hUp, hx]
  · have h_zero : ∀ q : Option ℚ, hUp (intervalGridPtLeft 0 √2 q) = 0 := fun q ↦
      Set.indicator_of_notMem (not_le.mpr (hgrid_lt q)) _
    simp [h_zero]
  · refine le_antisymm (csInf_le (indicator_bddBelow _ _)
      ⟨√2, ⟨hs_nonneg, le_rfl⟩, Set.indicator_of_notMem (lt_irrefl √2) _⟩) ?_
    refine le_csInf ⟨hDown √2, ⟨√2, ⟨hs_nonneg, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · have h_one : ∀ q : Option ℚ, hDown (intervalGridPtLeft 0 √2 q) = 1 := fun q ↦
      Set.indicator_of_mem (hgrid_lt q) _
    simp [h_one]

-- Sharpness: `intervalGridPt √2 2` misses both left-continuous downward and upward jumps at
-- `lo = √2`.
example :
    let hDown := Set.indicator (Set.Iic √2) (fun _ ↦ (1 : ℝ))
    let hUp := Set.indicator (Set.Ioi √2) (fun _ ↦ (1 : ℝ))
    (∀ x : ℝ, ContinuousWithinAt hDown (Set.Iic x) x) ∧
      sSup (hDown '' Set.Icc √2 2) = 1 ∧
      (⨆ q : Option ℚ, hDown (intervalGridPt √2 2 q)) = 0 ∧
      (∀ x : ℝ, ContinuousWithinAt hUp (Set.Iic x) x) ∧
      sInf (hUp '' Set.Icc √2 2) = 0 ∧
      (⨅ q : Option ℚ, hUp (intervalGridPt √2 2 q)) = 1 := by
  intro hDown hUp
  have hs_le : √2 ≤ 2 := sqrt_two_lt_two.le
  have hs_lt : √2 < 2 := sqrt_two_lt_two
  have hgrid_gt : ∀ q : Option ℚ, √2 < intervalGridPt √2 2 q := by
    intro q
    have hle := (intervalGridPt_mem_Icc hs_le q).1
    refine lt_of_le_of_ne hle ?_
    cases q with
    | none => simpa using hs_lt.ne
    | some r =>
      rw [intervalGridPt_some]
      split_ifs with hr
      · intro h_eq
        exact irrational_sqrt_two ⟨r, h_eq.symm⟩
      · exact hs_lt.ne
  refine ⟨continuousWithinAt_Iic_indicator_Iic √2, ?_, ?_,
    continuousWithinAt_Iic_indicator_Ioi √2, ?_, ?_⟩
  · refine le_antisymm ?_ (le_csSup (indicator_bddAbove _ _)
      ⟨√2, ⟨le_rfl, hs_le⟩, Set.indicator_of_mem le_rfl _⟩)
    refine csSup_le ⟨hDown √2, ⟨√2, ⟨le_rfl, hs_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ≤ √2 <;> simp [hDown, hx]
  · have h_zero : ∀ q : Option ℚ, hDown (intervalGridPt √2 2 q) = 0 := fun q ↦
      Set.indicator_of_notMem (not_le.mpr (hgrid_gt q)) _
    simp [h_zero]
  · refine le_antisymm (csInf_le (indicator_bddBelow _ _)
      ⟨√2, ⟨le_rfl, hs_le⟩, Set.indicator_of_notMem (lt_irrefl √2) _⟩) ?_
    refine le_csInf ⟨hUp √2, ⟨√2, ⟨le_rfl, hs_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · have h_one : ∀ q : Option ℚ, hUp (intervalGridPt √2 2 q) = 1 := fun q ↦
      Set.indicator_of_mem (hgrid_gt q) _
    simp [h_one]

-- Sharpness: dropping interior one-sided continuity fails for both `intervalGridPt` and
-- `intervalGridPtLeft` at an irrational interior spike `√2 / 2`.
example :
    let h₀ := Set.indicator ({√2 / 2} : Set ℝ) (fun _ ↦ (1 : ℝ))
    sSup (h₀ '' Set.Icc 0 1) = 1 ∧
      (⨆ q : Option ℚ, h₀ (intervalGridPt 0 1 q)) = 0 ∧
      (⨆ q : Option ℚ, h₀ (intervalGridPtLeft 0 1 q)) = 0 := by
  intro h₀
  have hc := half_sqrt_two_mem_Ioo
  have hsup : sSup (h₀ '' Set.Icc 0 1) = 1 := by
    refine le_antisymm ?_ (le_csSup (indicator_bddAbove _ _)
      ⟨√2 / 2, ⟨hc.1.le, hc.2.le⟩, Set.indicator_of_mem rfl _⟩)
    refine csSup_le ⟨h₀ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x = √2 / 2 <;> simp [h₀, hx]
  have h_right : ∀ q : Option ℚ, h₀ (intervalGridPt 0 1 q) = 0 := by
    intro q
    refine Set.indicator_of_notMem ?_ _
    cases q with
    | none => simpa using hc.2.ne'
    | some r =>
      rw [intervalGridPt_some]
      split_ifs with hr
      · exact half_sqrt_two_ne_rat r
      · exact hc.2.ne'
  have h_left : ∀ q : Option ℚ, h₀ (intervalGridPtLeft 0 1 q) = 0 := by
    intro q
    refine Set.indicator_of_notMem ?_ _
    cases q with
    | none => simpa using hc.1.ne
    | some r =>
      rw [intervalGridPtLeft_some]
      split_ifs with hr
      · exact half_sqrt_two_ne_rat r
      · exact hc.1.ne
  exact ⟨hsup, by simp [h_right], by simp [h_left]⟩

end NonVacuityAndSharpness

end PaperLib.ProbabilityTheory
