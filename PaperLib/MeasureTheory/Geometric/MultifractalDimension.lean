/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.MultifractalMeasure

/-!
# Olsen's Multifractal Dimensions and Classical $q = 0$ Bridges

This module defines Olsen's multifractal Hausdorff dimension $\dim_\mu^q(E)$, multifractal
packing dimension $\mathrm{Dim}_\mu^q(E)$, and multifractal pre-packing (upper box-type)
dimension $\Delta_\mu^q(E)$ taking values in $\overline{\mathbb{R}} = [-\infty, \infty]$,
and develops their threshold, union, comparison, and $q = 0$ properties unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.multifractalHausdorffDim`: Olsen's $q$-multifractal Hausdorff dimension
  $\dim_\mu^q(E) = \inf\{t \in \mathbb{R} : \mathcal{H}_\mu^{q,t}(E) = 0\}$.
- `PaperLib.MeasureTheory.multifractalPackingDim`: Olsen's $q$-multifractal packing dimension
  $\mathrm{Dim}_\mu^q(E) = \inf\{t \in \mathbb{R} : \mathcal{P}_\mu^{q,t}(E) = 0\}$.
- `PaperLib.MeasureTheory.multifractalPrePackingDim`: Olsen's $q$-multifractal pre-packing
  dimension $\Delta_\mu^q(E) = \inf\{t \in \mathbb{R} : P_\mu^{q,t}(E) = 0\}$.

## Main results

- `PaperLib.MeasureTheory.multifractalHausdorffDim_eq_iSup_eq_top`,
  `PaperLib.MeasureTheory.multifractalPackingDim_eq_iSup_eq_top`,
  `PaperLib.MeasureTheory.multifractalPrePackingDim_eq_iSup_eq_top`: dual supremum
  characterizations over exponents with infinite measure and associated threshold equivalences.
- `PaperLib.MeasureTheory.multifractalHausdorffDim_eq_iInf_outer_of_measurable`,
  `PaperLib.MeasureTheory.multifractalPackingDim_eq_iInf_outer_of_measurable`: outer-measure
  evaluation on measurable sets.
- `PaperLib.MeasureTheory.multifractalHausdorffDim_empty`,
  `PaperLib.MeasureTheory.multifractalPackingDim_empty`,
  `PaperLib.MeasureTheory.multifractalPrePackingDim_empty`: evaluation on $\emptyset$ as $-\infty$.
- `PaperLib.MeasureTheory.multifractalHausdorffDim_mono`,
  `PaperLib.MeasureTheory.multifractalPackingDim_mono`,
  `PaperLib.MeasureTheory.multifractalPrePackingDim_mono`,
  `PaperLib.MeasureTheory.multifractalHausdorffDim_iUnion`,
  `PaperLib.MeasureTheory.multifractalPackingDim_iUnion`,
  `PaperLib.MeasureTheory.multifractalHausdorffDim_union`,
  `PaperLib.MeasureTheory.multifractalPackingDim_union`,
  `PaperLib.MeasureTheory.multifractalPrePackingDim_union`: subset monotonicity, countable union
  stability for Borel dimensions, and binary union stability.
- `PaperLib.MeasureTheory.multifractalPackingDim_le_prePackingDim`,
  `PaperLib.MeasureTheory.multifractalHausdorffDim_le_packingDim`: comparison chain
  $\dim_\mu^q(E) \le \mathrm{Dim}_\mu^q(E) \le \Delta_\mu^q(E)$ (on measurable sets for the right
  inequality and Besicovitch metric spaces for the left).
- `PaperLib.MeasureTheory.multifractalHausdorffDim_zero_eq_dimH`,
  `PaperLib.MeasureTheory.multifractalPackingDim_zero_eq_packingDim`,
  `PaperLib.MeasureTheory.multifractalPrePackingDim_zero_eq_upperBoxDim`: recovery of classical
  Hausdorff, packing, and upper box-counting dimensions at $q = 0$ on nonempty sets.

## References

- L. Olsen, *A multifractal formalism*, Adv. Math. **116** (1995), 82–196,
  `doi:10.1006/aima.1995.1066`.
- K. J. Falconer, *Techniques in Fractal Geometry*, John Wiley & Sons, 1997.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, `doi:10.1017/CBO9780511623813`,
  `ISBN 0-521-46576-1`.
- Y. B. Pesin, *Dimension Theory in Dynamical Systems*, Univ. of Chicago Press, 1997,
  `doi:10.7208/chicago/9780226662237.001.0001`.
* Bilel Selmi, *Multifractal dimensions for projections of measures*, arXiv:1806.04636 (2018)
  (source licensed under CC BY 4.0).

## Tags

multifractal dimension, multifractal Hausdorff dimension, multifractal packing dimension,
box-counting dimension, Olsen formalism
-/

public section

open Filter Metric Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Private Generic Exponent-Threshold Helpers -/

section ThresholdHelpers

private lemma iInf_eq_zero_le_of_ne_top {f : ℝ → ℝ≥0∞}
    (hdich : ∀ {s t : ℝ}, s < t → f t = 0 ∨ f s = ⊤) {t : ℝ} (h : f t ≠ ⊤) :
    (⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal)) ≤ (t : EReal) := by
  refine le_of_not_gt fun hgt ↦ ?_
  obtain ⟨s, hts, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  have hfs0 : f s = 0 := (hdich (EReal.coe_lt_coe_iff.mp hts)).resolve_right h
  exact hs_lt.not_ge (iInf₂_le s hfs0)

private lemma eq_zero_of_iInf_eq_zero_lt {f : ℝ → ℝ≥0∞}
    (hanti : ∀ {s t : ℝ}, s ≤ t → f t ≤ f s) {t : ℝ}
    (h : (⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal)) < (t : EReal)) : f t = 0 := by
  simp only [iInf_lt_iff, exists_prop] at h
  obtain ⟨r, hr0, hrt⟩ := h
  exact le_antisymm ((hanti (EReal.coe_lt_coe_iff.mp hrt).le).trans_eq hr0) zero_le

private lemma le_iInf_eq_zero_of_ne_zero {f : ℝ → ℝ≥0∞}
    (hanti : ∀ {s t : ℝ}, s ≤ t → f t ≤ f s) {t : ℝ} (h : f t ≠ 0) :
    (t : EReal) ≤ ⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal) :=
  le_of_not_gt (mt (eq_zero_of_iInf_eq_zero_lt hanti) h)

private lemma eq_top_of_lt_iInf_eq_zero {f : ℝ → ℝ≥0∞}
    (hdich : ∀ {s t : ℝ}, s < t → f t = 0 ∨ f s = ⊤) {t : ℝ}
    (h : (t : EReal) < ⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal)) : f t = ⊤ :=
  by_contra fun hne ↦ h.not_ge (iInf_eq_zero_le_of_ne_top hdich hne)

private lemma iInf_eq_zero_eq_iSup_eq_top {f : ℝ → ℝ≥0∞}
    (hanti : ∀ {s t : ℝ}, s ≤ t → f t ≤ f s)
    (hdich : ∀ {s t : ℝ}, s < t → f t = 0 ∨ f s = ⊤) :
    (⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal)) = ⨆ r : ℝ, ⨆ (_ : f r = ⊤), (r : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hgt ↦ ?_
    obtain ⟨s, hs_gt, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    obtain ⟨t, hst, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs_lt
    have hfs : f s ≠ ⊤ := fun htop ↦
      hs_gt.not_ge (le_iSup_of_le s (le_iSup_of_le htop le_rfl))
    have hft : f t = 0 := (hdich (EReal.coe_lt_coe_iff.mp hst)).resolve_right hfs
    exact ht_lt.not_ge (iInf₂_le t hft)
  · refine iSup₂_le fun s hs ↦ le_iInf₂ fun t ht ↦ ?_
    refine EReal.coe_le_coe (le_of_not_gt fun hts ↦ ?_)
    have hfs0 : f s = 0 := le_antisymm ((hanti hts.le).trans_eq ht) zero_le
    exact ENNReal.zero_ne_top (hfs0.symm.trans hs)

private lemma iInf_eq_zero_eq_bot_of_forall_eq_zero {f : ℝ → ℝ≥0∞} (h : ∀ t : ℝ, f t = 0) :
    (⨅ r : ℝ, ⨅ (_ : f r = 0), (r : EReal)) = ⊥ :=
  (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦
    (iInf₂_le (y - 1) (h (y - 1))).trans_lt (EReal.coe_lt_coe (sub_one_lt y))

end ThresholdHelpers

/-! ### Multifractal Hausdorff, Packing, and Pre-Packing Dimensions -/

section Definitions

/-- Olsen's $q$-multifractal Hausdorff dimension $\dim_\mu^q(E) \in [-\infty, \infty]$ of a
subset $E \subseteq X$, defined as $\inf\{t \in \mathbb{R} : \mathcal{H}_\mu^{q,t}(E) = 0\}$. -/
@[expose] noncomputable def multifractalHausdorffDim {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (q : ℝ) (E : Set X) : EReal :=
  ⨅ (t : ℝ) (_ : multifractalHausdorffMeasure μ q t E = 0), (t : EReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.multifractalHausdorffDim`. -/
theorem multifractalHausdorffDim_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalHausdorffDim μ q E =
      ⨅ (t : ℝ) (_ : multifractalHausdorffMeasure μ q t E = 0), (t : EReal) := by rfl

/-- Olsen's $q$-multifractal packing dimension $\mathrm{Dim}_\mu^q(E) \in [-\infty, \infty]$ of
a subset $E \subseteq X$, defined as $\inf\{t \in \mathbb{R} : \mathcal{P}_\mu^{q,t}(E) = 0\}$.
-/
@[expose] noncomputable def multifractalPackingDim {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) (E : Set X) : EReal :=
  ⨅ (t : ℝ) (_ : multifractalPackingMeasure μ q t E = 0), (t : EReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.multifractalPackingDim`. -/
theorem multifractalPackingDim_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalPackingDim μ q E =
      ⨅ (t : ℝ) (_ : multifractalPackingMeasure μ q t E = 0), (t : EReal) := by rfl

/-- Olsen's $q$-multifractal pre-packing dimension $\Delta_\mu^q(E) \in [-\infty, \infty]$ of
a subset $E \subseteq X$, defined as $\inf\{t \in \mathbb{R} : P_\mu^{q,t}(E) = 0\}$. -/
@[expose] noncomputable def multifractalPrePackingDim {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q : ℝ) (E : Set X) : EReal :=
  ⨅ (t : ℝ) (_ : multifractalPackingPreMeasure μ q t E = 0), (t : EReal)

/-- Definitional unfolding of `PaperLib.MeasureTheory.multifractalPrePackingDim`. -/
theorem multifractalPrePackingDim_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalPrePackingDim μ q E =
      ⨅ (t : ℝ) (_ : multifractalPackingPreMeasure μ q t E = 0), (t : EReal) := by rfl

end Definitions

/-! ### Threshold, Supremum Dual, and Measurable-Outer Characterizations -/

section Thresholds

section HausdorffThresholds
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Supremum characterization of `PaperLib.MeasureTheory.multifractalHausdorffDim`:
$\dim_\mu^q(E) = \sup\{t \in \mathbb{R} : \mathcal{H}_\mu^{q,t}(E) = \infty\}$. -/
theorem multifractalHausdorffDim_eq_iSup_eq_top (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalHausdorffDim μ q E =
      ⨆ (t : ℝ) (_ : multifractalHausdorffMeasure μ q t E = ⊤), (t : EReal) := by
  rw [multifractalHausdorffDim_def]
  exact iInf_eq_zero_eq_iSup_eq_top
    (fun h ↦ multifractalHausdorffMeasure_anti_exp μ q h E)
    (fun h ↦ multifractalHausdorffMeasure_zero_or_top h E)

/-- If $\mathcal{H}_\mu^{q,t}(E) = 0$, then $\dim_\mu^q(E) \le t$. -/
theorem multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalHausdorffMeasure μ q t E = 0) :
    multifractalHausdorffDim μ q E ≤ (t : EReal) := by
  rw [multifractalHausdorffDim_def]; exact iInf₂_le t h

/-- If $\mathcal{H}_\mu^{q,t}(E) < \infty$, then $\dim_\mu^q(E) \le t$. -/
theorem multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_ne_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalHausdorffMeasure μ q t E ≠ ⊤) :
    multifractalHausdorffDim μ q E ≤ (t : EReal) := by
  rw [multifractalHausdorffDim_def]
  exact iInf_eq_zero_le_of_ne_top (fun hst ↦ multifractalHausdorffMeasure_zero_or_top hst E) h

/-- If $\mathcal{H}_\mu^{q,t}(E) \ne 0$, then $t \le \dim_\mu^q(E)$. -/
theorem le_multifractalHausdorffDim_of_multifractalHausdorffMeasure_ne_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalHausdorffMeasure μ q t E ≠ 0) :
    (t : EReal) ≤ multifractalHausdorffDim μ q E := by
  rw [multifractalHausdorffDim_def]
  exact le_iInf_eq_zero_of_ne_zero (fun hst ↦ multifractalHausdorffMeasure_anti_exp μ q hst E) h

/-- If $\mathcal{H}_\mu^{q,t}(E) = \infty$, then $t \le \dim_\mu^q(E)$. -/
theorem le_multifractalHausdorffDim_of_multifractalHausdorffMeasure_eq_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalHausdorffMeasure μ q t E = ⊤) :
    (t : EReal) ≤ multifractalHausdorffDim μ q E := by
  rw [multifractalHausdorffDim_eq_iSup_eq_top]; exact le_iSup_of_le t (le_iSup_of_le h le_rfl)

/-- If $\dim_\mu^q(E) < t$, then $\mathcal{H}_\mu^{q,t}(E) = 0$. -/
theorem multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalHausdorffDim μ q E < (t : EReal)) :
    multifractalHausdorffMeasure μ q t E = 0 := by
  rw [multifractalHausdorffDim_def] at h
  exact eq_zero_of_iInf_eq_zero_lt (fun hst ↦ multifractalHausdorffMeasure_anti_exp μ q hst E) h

/-- If $t < \dim_\mu^q(E)$, then $\mathcal{H}_\mu^{q,t}(E) = \infty$. -/
theorem multifractalHausdorffMeasure_eq_top_of_lt_multifractalHausdorffDim {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : (t : EReal) < multifractalHausdorffDim μ q E) :
    multifractalHausdorffMeasure μ q t E = ⊤ := by
  rw [multifractalHausdorffDim_def] at h
  exact eq_top_of_lt_iInf_eq_zero (fun hst ↦ multifractalHausdorffMeasure_zero_or_top hst E) h

/-- On measurable sets, `PaperLib.MeasureTheory.multifractalHausdorffDim` agrees with the infimum
over zeros of `multifractalHausdorffOuterMeasure`. -/
theorem multifractalHausdorffDim_eq_iInf_outer_of_measurable (μ : Measure X) (q : ℝ) {E : Set X}
    (hE : MeasurableSet E) :
    multifractalHausdorffDim μ q E =
      ⨅ (t : ℝ) (_ : multifractalHausdorffOuterMeasure μ q t E = 0), (t : EReal) := by
  simp only [multifractalHausdorffDim_def, multifractalHausdorffMeasure_apply μ q _ hE]

end HausdorffThresholds

section PackingThresholds
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Supremum characterization of `PaperLib.MeasureTheory.multifractalPackingDim`:
$\mathrm{Dim}_\mu^q(E) = \sup\{t \in \mathbb{R} : \mathcal{P}_\mu^{q,t}(E) = \infty\}$. -/
theorem multifractalPackingDim_eq_iSup_eq_top (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalPackingDim μ q E =
      ⨆ (t : ℝ) (_ : multifractalPackingMeasure μ q t E = ⊤), (t : EReal) := by
  rw [multifractalPackingDim_def]
  exact iInf_eq_zero_eq_iSup_eq_top
    (fun h ↦ multifractalPackingMeasure_anti_exp μ q h E)
    (fun h ↦ multifractalPackingMeasure_zero_or_top h E)

/-- If $\mathcal{P}_\mu^{q,t}(E) = 0$, then $\mathrm{Dim}_\mu^q(E) \le t$. -/
theorem multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingMeasure μ q t E = 0) :
    multifractalPackingDim μ q E ≤ (t : EReal) := by
  rw [multifractalPackingDim_def]; exact iInf₂_le t h

/-- If $\mathcal{P}_\mu^{q,t}(E) < \infty$, then $\mathrm{Dim}_\mu^q(E) \le t$. -/
theorem multifractalPackingDim_le_of_multifractalPackingMeasure_ne_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingMeasure μ q t E ≠ ⊤) :
    multifractalPackingDim μ q E ≤ (t : EReal) := by
  rw [multifractalPackingDim_def]
  exact iInf_eq_zero_le_of_ne_top (fun hst ↦ multifractalPackingMeasure_zero_or_top hst E) h

/-- If $\mathcal{P}_\mu^{q,t}(E) \ne 0$, then $t \le \mathrm{Dim}_\mu^q(E)$. -/
theorem le_multifractalPackingDim_of_multifractalPackingMeasure_ne_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingMeasure μ q t E ≠ 0) :
    (t : EReal) ≤ multifractalPackingDim μ q E := by
  rw [multifractalPackingDim_def]
  exact le_iInf_eq_zero_of_ne_zero (fun hst ↦ multifractalPackingMeasure_anti_exp μ q hst E) h

/-- If $\mathcal{P}_\mu^{q,t}(E) = \infty$, then $t \le \mathrm{Dim}_\mu^q(E)$. -/
theorem le_multifractalPackingDim_of_multifractalPackingMeasure_eq_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingMeasure μ q t E = ⊤) :
    (t : EReal) ≤ multifractalPackingDim μ q E := by
  rw [multifractalPackingDim_eq_iSup_eq_top]; exact le_iSup_of_le t (le_iSup_of_le h le_rfl)

/-- If $\mathrm{Dim}_\mu^q(E) < t$, then $\mathcal{P}_\mu^{q,t}(E) = 0$. -/
theorem multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingDim μ q E < (t : EReal)) :
    multifractalPackingMeasure μ q t E = 0 := by
  rw [multifractalPackingDim_def] at h
  exact eq_zero_of_iInf_eq_zero_lt (fun hst ↦ multifractalPackingMeasure_anti_exp μ q hst E) h

/-- If $t < \mathrm{Dim}_\mu^q(E)$, then $\mathcal{P}_\mu^{q,t}(E) = \infty$. -/
theorem multifractalPackingMeasure_eq_top_of_lt_multifractalPackingDim {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : (t : EReal) < multifractalPackingDim μ q E) :
    multifractalPackingMeasure μ q t E = ⊤ := by
  rw [multifractalPackingDim_def] at h
  exact eq_top_of_lt_iInf_eq_zero (fun hst ↦ multifractalPackingMeasure_zero_or_top hst E) h

/-- On measurable sets, `PaperLib.MeasureTheory.multifractalPackingDim` agrees with the infimum
over zeros of `multifractalPackingOuterMeasure`. -/
theorem multifractalPackingDim_eq_iInf_outer_of_measurable (μ : Measure X) (q : ℝ) {E : Set X}
    (hE : MeasurableSet E) :
    multifractalPackingDim μ q E =
      ⨅ (t : ℝ) (_ : multifractalPackingOuterMeasure μ q t E = 0), (t : EReal) := by
  simp only [multifractalPackingDim_def, multifractalPackingMeasure_apply μ q _ hE]

end PackingThresholds

section PrePackingThresholds
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Supremum characterization of `PaperLib.MeasureTheory.multifractalPrePackingDim`:
$\Delta_\mu^q(E) = \sup\{t \in \mathbb{R} : P_\mu^{q,t}(E) = \infty\}$. -/
theorem multifractalPrePackingDim_eq_iSup_eq_top (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalPrePackingDim μ q E =
      ⨆ (t : ℝ) (_ : multifractalPackingPreMeasure μ q t E = ⊤), (t : EReal) := by
  rw [multifractalPrePackingDim_def]
  exact iInf_eq_zero_eq_iSup_eq_top
    (fun h ↦ multifractalPackingPreMeasure_anti_exp μ q h E)
    (fun h ↦ multifractalPackingPreMeasure_zero_or_top h E)

/-- If $P_\mu^{q,t}(E) = 0$, then $\Delta_\mu^q(E) \le t$. -/
theorem multifractalPrePackingDim_le_of_multifractalPackingPreMeasure_eq_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingPreMeasure μ q t E = 0) :
    multifractalPrePackingDim μ q E ≤ (t : EReal) := by
  rw [multifractalPrePackingDim_def]; exact iInf₂_le t h

/-- If $P_\mu^{q,t}(E) < \infty$, then $\Delta_\mu^q(E) \le t$. -/
theorem multifractalPrePackingDim_le_of_multifractalPackingPreMeasure_ne_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingPreMeasure μ q t E ≠ ⊤) :
    multifractalPrePackingDim μ q E ≤ (t : EReal) := by
  rw [multifractalPrePackingDim_def]
  exact iInf_eq_zero_le_of_ne_top (fun hst ↦ multifractalPackingPreMeasure_zero_or_top hst E) h

/-- If $P_\mu^{q,t}(E) \ne 0$, then $t \le \Delta_\mu^q(E)$. -/
theorem le_multifractalPrePackingDim_of_multifractalPackingPreMeasure_ne_zero {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingPreMeasure μ q t E ≠ 0) :
    (t : EReal) ≤ multifractalPrePackingDim μ q E := by
  rw [multifractalPrePackingDim_def]
  exact le_iInf_eq_zero_of_ne_zero (fun hst ↦ multifractalPackingPreMeasure_anti_exp μ q hst E) h

/-- If $P_\mu^{q,t}(E) = \infty$, then $t \le \Delta_\mu^q(E)$. -/
theorem le_multifractalPrePackingDim_of_multifractalPackingPreMeasure_eq_top {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPackingPreMeasure μ q t E = ⊤) :
    (t : EReal) ≤ multifractalPrePackingDim μ q E := by
  rw [multifractalPrePackingDim_eq_iSup_eq_top]; exact le_iSup_of_le t (le_iSup_of_le h le_rfl)

/-- If $\Delta_\mu^q(E) < t$, then $P_\mu^{q,t}(E) = 0$. -/
theorem multifractalPackingPreMeasure_eq_zero_of_multifractalPrePackingDim_lt {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : multifractalPrePackingDim μ q E < (t : EReal)) :
    multifractalPackingPreMeasure μ q t E = 0 := by
  rw [multifractalPrePackingDim_def] at h
  exact eq_zero_of_iInf_eq_zero_lt (fun hst ↦ multifractalPackingPreMeasure_anti_exp μ q hst E) h

/-- If $t < \Delta_\mu^q(E)$, then $P_\mu^{q,t}(E) = \infty$. -/
theorem multifractalPackingPreMeasure_eq_top_of_lt_multifractalPrePackingDim {μ : Measure X}
    {q t : ℝ} {E : Set X} (h : (t : EReal) < multifractalPrePackingDim μ q E) :
    multifractalPackingPreMeasure μ q t E = ⊤ := by
  rw [multifractalPrePackingDim_def] at h
  exact eq_top_of_lt_iInf_eq_zero (fun hst ↦ multifractalPackingPreMeasure_zero_or_top hst E) h

end PrePackingThresholds
end Thresholds

/-! ### Empty Set, Monotonicity, Unions, and Dimension Inequalities -/

section BasicProperties

private lemma dim_iUnion_eq_iSup {X : Type*} {ι : Sort*} (d : Set X → EReal)
    (m : ℝ → Set X → ℝ≥0∞)
    (hmono : ∀ {E F : Set X}, E ⊆ F → d E ≤ d F)
    (hlt : ∀ {t : ℝ} {E : Set X}, d E < (t : EReal) → m t E = 0)
    (hnull_le : ∀ {t : ℝ} {E : Set X}, m t E = 0 → d E ≤ (t : EReal))
    (hUnion_null : ∀ {t : ℝ} (E : ι → Set X), (∀ i, m t (E i) = 0) → m t (⋃ i, E i) = 0)
    (E : ι → Set X) :
    d (⋃ i, E i) = ⨆ i, d (E i) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (iSup_le fun i ↦ hmono (subset_iUnion E i))
  obtain ⟨t, hsup_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  have hnull : m t (⋃ i, E i) = 0 :=
    hUnion_null E fun i ↦ hlt ((le_iSup (fun j ↦ d (E j)) i).trans_lt hsup_lt)
  exact ht_lt.not_ge (hnull_le hnull)

/-- On the empty set, $\dim_\mu^q(\emptyset) = -\infty$. -/
@[simp] theorem multifractalHausdorffDim_empty {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) :
    multifractalHausdorffDim μ q (∅ : Set X) = ⊥ := by
  rw [multifractalHausdorffDim_def]
  exact iInf_eq_zero_eq_bot_of_forall_eq_zero fun _ ↦ measure_empty

/-- On the empty set, $\mathrm{Dim}_\mu^q(\emptyset) = -\infty$. -/
@[simp] theorem multifractalPackingDim_empty {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) :
    multifractalPackingDim μ q (∅ : Set X) = ⊥ := by
  rw [multifractalPackingDim_def]
  exact iInf_eq_zero_eq_bot_of_forall_eq_zero fun _ ↦ measure_empty

/-- On the empty set, $\Delta_\mu^q(\emptyset) = -\infty$. -/
@[simp] theorem multifractalPrePackingDim_empty {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q : ℝ) :
    multifractalPrePackingDim μ q (∅ : Set X) = ⊥ := by
  rw [multifractalPrePackingDim_def]
  exact iInf_eq_zero_eq_bot_of_forall_eq_zero fun t ↦ multifractalPackingPreMeasure_empty μ q t

/-- Subset monotonicity of `PaperLib.MeasureTheory.multifractalHausdorffDim`. -/
@[gcongr] theorem multifractalHausdorffDim_mono {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {q : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    multifractalHausdorffDim μ q E ≤ multifractalHausdorffDim μ q F :=
  le_iInf₂ fun _ ht ↦ multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
    (measure_mono_null hEF ht)

/-- Subset monotonicity of `PaperLib.MeasureTheory.multifractalPackingDim`. -/
@[gcongr] theorem multifractalPackingDim_mono {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {q : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    multifractalPackingDim μ q E ≤ multifractalPackingDim μ q F :=
  le_iInf₂ fun _ ht ↦ multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
    (measure_mono_null hEF ht)

/-- Subset monotonicity of `PaperLib.MeasureTheory.multifractalPrePackingDim`. -/
@[gcongr] theorem multifractalPrePackingDim_mono {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {q : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    multifractalPrePackingDim μ q E ≤ multifractalPrePackingDim μ q F :=
  le_iInf₂ fun _ ht ↦ multifractalPrePackingDim_le_of_multifractalPackingPreMeasure_eq_zero
    (le_antisymm ((multifractalPackingPreMeasure_mono hEF).trans_eq ht) zero_le)

/-- Countable union stability of `PaperLib.MeasureTheory.multifractalHausdorffDim`. -/
@[simp] theorem multifractalHausdorffDim_iUnion {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Sort*} [Countable ι] (μ : Measure X) (q : ℝ) (E : ι → Set X) :
    multifractalHausdorffDim μ q (⋃ i, E i) = ⨆ i, multifractalHausdorffDim μ q (E i) :=
  dim_iUnion_eq_iSup (multifractalHausdorffDim μ q) (fun t E ↦ multifractalHausdorffMeasure μ q t E)
    (fun h ↦ multifractalHausdorffDim_mono h)
    (fun h ↦ multifractalHausdorffMeasure_eq_zero_of_multifractalHausdorffDim_lt h)
    (fun h ↦ multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero h)
    (fun _ h ↦ measure_iUnion_null h) E

/-- Countable union stability of `PaperLib.MeasureTheory.multifractalPackingDim`. -/
@[simp] theorem multifractalPackingDim_iUnion {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Sort*} [Countable ι] (μ : Measure X) (q : ℝ) (E : ι → Set X) :
    multifractalPackingDim μ q (⋃ i, E i) = ⨆ i, multifractalPackingDim μ q (E i) :=
  dim_iUnion_eq_iSup (multifractalPackingDim μ q) (fun t E ↦ multifractalPackingMeasure μ q t E)
    (fun h ↦ multifractalPackingDim_mono h)
    (fun h ↦ multifractalPackingMeasure_eq_zero_of_multifractalPackingDim_lt h)
    (fun h ↦ multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero h)
    (fun _ h ↦ measure_iUnion_null h) E

/-- Binary union formula for `PaperLib.MeasureTheory.multifractalHausdorffDim`. -/
@[simp] theorem multifractalHausdorffDim_union {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) (E F : Set X) :
    multifractalHausdorffDim μ q (E ∪ F) =
      max (multifractalHausdorffDim μ q E) (multifractalHausdorffDim μ q F) := by
  rw [union_eq_iUnion, multifractalHausdorffDim_iUnion, iSup_bool_eq, cond, cond]

/-- Binary union formula for `PaperLib.MeasureTheory.multifractalPackingDim`. -/
@[simp] theorem multifractalPackingDim_union {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) (E F : Set X) :
    multifractalPackingDim μ q (E ∪ F) =
      max (multifractalPackingDim μ q E) (multifractalPackingDim μ q F) := by
  rw [union_eq_iUnion, multifractalPackingDim_iUnion, iSup_bool_eq, cond, cond]

/-- Binary union formula for `PaperLib.MeasureTheory.multifractalPrePackingDim`. -/
@[simp] theorem multifractalPrePackingDim_union {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (q : ℝ) (E F : Set X) :
    multifractalPrePackingDim μ q (E ∪ F) =
      max (multifractalPrePackingDim μ q E) (multifractalPrePackingDim μ q F) := by
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_)
    (max_le (multifractalPrePackingDim_mono subset_union_left)
      (multifractalPrePackingDim_mono subset_union_right))
  obtain ⟨t, hmax_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
  have hE0 : multifractalPackingPreMeasure μ q t E = 0 :=
    multifractalPackingPreMeasure_eq_zero_of_multifractalPrePackingDim_lt
      ((le_max_left _ _).trans_lt hmax_lt)
  have hF0 : multifractalPackingPreMeasure μ q t F = 0 :=
    multifractalPackingPreMeasure_eq_zero_of_multifractalPrePackingDim_lt
      ((le_max_right _ _).trans_lt hmax_lt)
  have hU0 : multifractalPackingPreMeasure μ q t (E ∪ F) = 0 :=
    le_antisymm ((multifractalPackingPreMeasure_union_le μ q t E F).trans
      (by simp [hE0, hF0])) zero_le
  exact ht_lt.not_ge (multifractalPrePackingDim_le_of_multifractalPackingPreMeasure_eq_zero hU0)

/-- On measurable sets, $\mathrm{Dim}_\mu^q(E) \le \Delta_\mu^q(E)$. -/
theorem multifractalPackingDim_le_prePackingDim {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (q : ℝ) {E : Set X} (hE : MeasurableSet E) :
    multifractalPackingDim μ q E ≤ multifractalPrePackingDim μ q E :=
  le_iInf₂ fun _ ht ↦ multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
    (le_antisymm ((multifractalPackingMeasure_le_preMeasure μ q _ hE).trans_eq ht) zero_le)

/-- Besicovitch comparison for multifractal dimensions: on any second-countable Borel metric space
with the Besicovitch covering property, $\dim_\mu^q(E) \le \mathrm{Dim}_\mu^q(E)$. -/
theorem multifractalHausdorffDim_le_packingDim {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (E : Set X) :
    multifractalHausdorffDim μ q E ≤ multifractalPackingDim μ q E := by
  obtain ⟨ξ, _, hle⟩ := exists_nat_multifractalHausdorffMeasure_le_mul_packing (X := X)
  refine le_iInf₂ fun t ht ↦ ?_
  refine multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero ?_
  exact le_antisymm ((hle μ q t E).trans (by simp [ht])) zero_le

end BasicProperties

/-! ### Classical $q = 0$ Dimension Bridges -/

section QZeroBridges

private lemma ennreal_eq_top_of_forall_natCast_le {a : ℝ≥0∞} (h : ∀ n : ℕ, (n : ℝ≥0∞) ≤ a) :
    a = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  exact hn.not_ge (h n)

private lemma natCast_le_ofReal_two_mul_rpow_of_neg {n : ℕ} {t r : ℝ} (ht : t < 0)
    (hr_pos : 0 < r) (hr_le : 2 * r ≤ (max (n : ℝ) 1) ^ t⁻¹) :
    (n : ℝ≥0∞) ≤ ENNReal.ofReal (2 * r) ^ t := by
  have hB_pos : 0 < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr_pos
  have hrpow : max (n : ℝ) 1 ≤ (2 * r) ^ t := by
    have hpow := Real.rpow_le_rpow_of_nonpos h2r_pos hr_le ht.le
    rwa [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ ht.ne, Real.rpow_one] at hpow
  rw [ENNReal.ofReal_rpow_of_pos h2r_pos, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hrpow)

private lemma eq_coe_ennreal_of_pos_thresholds {d : EReal} {c : ℝ≥0∞}
    (h_neg : ∀ {t : ℝ}, t < 0 → (t : EReal) ≤ d)
    (h_lt : ∀ {t : ℝ}, 0 < t → (c : EReal) < (t : EReal) → d ≤ (t : EReal))
    (h_gt : ∀ {t : ℝ}, 0 < t → (t : EReal) < (c : EReal) → (t : EReal) ≤ d) :
    d = (c : EReal) := by
  have hnonneg : (0 : EReal) ≤ d := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨t, hdt, ht0⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact hdt.not_ge (h_neg (EReal.coe_lt_coe_iff.mp ht0))
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨t, hct, htd⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    have ht_pos : 0 < t := EReal.coe_pos.mp ((EReal.coe_ennreal_nonneg _).trans_lt hct)
    exact htd.not_ge (h_lt ht_pos hct)
  · obtain ⟨t, hdt, htc⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have ht_pos : 0 < t := EReal.coe_pos.mp (hnonneg.trans_lt hdt)
    exact hdt.not_ge (h_gt ht_pos htc)

private lemma multifractalHausdorffMeasure_zero_eq_top_of_neg {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {E : Set X} (hE : E.Nonempty)
    {t : ℝ} (ht : t < 0) :
    multifractalHausdorffMeasure μ 0 t E = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hE
  have hpre_top : multifractalHausdorffPreMeasure μ 0 t {x₀} = ⊤ := by
    refine ennreal_eq_top_of_forall_natCast_le fun n ↦ ?_
    let B : ℝ := max (n : ℝ) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := B ^ t⁻¹ / 2
    have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos hB_pos _) zero_lt_two
    refine le_trans ?_ (multifractalHausdorffPreMeasureAux_le_preMeasure μ 0 t hδ_pos {x₀})
    rw [multifractalHausdorffPreMeasureAux_def, iSup_pos (singleton_nonempty x₀)]
    refine le_iInf₂ fun I x ↦ le_iInf₂ fun r hc ↦ ?_
    obtain ⟨i, hiI, _⟩ := mem_iUnion₂.mp (hc.subset_iUnion (mem_singleton x₀))
    have h2r_le : 2 * r i ≤ B ^ t⁻¹ := by have hlt : r i < B ^ t⁻¹ / 2 := hc.radius_lt hiI; linarith
    have hn_le : (n : ℝ≥0∞) ≤ multifractalWeight μ 0 t (x i) (r i) := by
      rw [multifractalWeight_zero_left]
      exact natCast_le_ofReal_two_mul_rpow_of_neg ht (hc.radius_pos hiI) h2r_le
    exact hn_le.trans (le_tsum (fun j : I ↦ multifractalWeight μ 0 t (x j.val) (r j.val)) ⟨i, hiI⟩)
  exact top_le_iff.mp (hpre_top.symm.trans_le
    ((multifractalHausdorffPreMeasure_le_outerMeasure μ 0 t {x₀}).trans
      ((multifractalHausdorffOuterMeasure_le_multifractalHausdorffMeasure μ 0 t {x₀}).trans
        (measure_mono (singleton_subset_iff.mpr hx₀)))))

private lemma packingPreMeasure_eq_top_of_neg {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (hE : E.Nonempty) {t : ℝ} (ht : t < 0) :
    packingPreMeasure t E = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hE
  refine ennreal_eq_top_of_forall_natCast_le fun n ↦ le_packingPreMeasure_iff.mpr fun δ hδ ↦ ?_
  let B : ℝ := max (n : ℝ) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r : ℝ := min δ (B ^ t⁻¹ / 2)
  have hr_pos : 0 < r := lt_min hδ (div_pos (Real.rpow_pos_of_pos hB_pos _) zero_lt_two)
  have hp : IsClosedBallPacking δ E (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ r) :=
    ⟨fun _ ↦ hx₀, fun _ ↦ ⟨hr_pos, min_le_left _ _⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have h2r_le : 2 * r ≤ B ^ t⁻¹ := by linarith [min_le_right δ (B ^ t⁻¹ / 2)]
  have hn_le : (n : ℝ≥0∞) ≤ ∑ _ : Fin 1, ENNReal.ofReal (2 * r) ^ t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    exact natCast_le_ofReal_two_mul_rpow_of_neg ht hr_pos h2r_le
  exact hn_le.trans (le_packingPreMeasureAux_of_isClosedBallPacking hp)

private lemma packingOuterMeasure_eq_top_of_neg {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (hE : E.Nonempty) {t : ℝ} (ht : t < 0) :
    packingOuterMeasure t E = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hE
  rw [packingOuterMeasure_apply]
  refine top_le_iff.mp (le_iInf₂ fun u hu ↦ ?_)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hu hx₀)
  exact (packingPreMeasure_eq_top_of_neg ⟨x₀, hk⟩ ht).symm.trans_le
    (le_tsum (fun n ↦ packingPreMeasure t (u n)) k)

/-- At $q = 0$, the multifractal Hausdorff dimension of any nonempty subset coincides with its
classical Hausdorff dimension: $\dim_\mu^0(E) = \dim_{\mathrm{H}}(E)$. -/
theorem multifractalHausdorffDim_zero_eq_dimH {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {E : Set X} (hE : E.Nonempty) :
    multifractalHausdorffDim μ 0 E = (dimH E : EReal) := by
  refine eq_coe_ennreal_of_pos_thresholds ?_ ?_ ?_
  · intro t ht
    exact le_multifractalHausdorffDim_of_multifractalHausdorffMeasure_eq_top
      (multifractalHausdorffMeasure_zero_eq_top_of_neg μ hE ht)
  · intro t ht_pos hdim_lt
    have hH0 : μH[t] E = 0 :=
      hausdorffMeasure_of_dimH_lt (d := ⟨t, ht_pos.le⟩)
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hdim_lt)
    have hmul0 : ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffMeasure μ 0 t E = 0 :=
      le_antisymm
        ((mul_multifractalHausdorffMeasure_zero_le_hausdorffMeasure μ ht_pos.le E).trans hH0.le)
        zero_le
    have hne0 : ENNReal.ofReal (2 ^ (-t)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two (-t))).ne'
    exact multifractalHausdorffDim_le_of_multifractalHausdorffMeasure_eq_zero
      ((mul_eq_zero.mp hmul0).resolve_left hne0)
  · intro t ht_pos hdim_gt
    let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hHtop : μH[(t₀ : ℝ)] E = ⊤ :=
      hausdorffMeasure_of_lt_dimH (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hdim_gt)
    exact le_multifractalHausdorffDim_of_multifractalHausdorffMeasure_eq_top
      (top_le_iff.mp (hHtop.symm.trans_le
        (hausdorffMeasure_le_multifractalHausdorffMeasure_zero μ ht_pos.le E)))

/-- At $q = 0$, the multifractal packing dimension of any nonempty subset coincides with its
classical packing dimension: $\mathrm{Dim}_\mu^0(E) = \dim_{\mathrm{P}}(E)$. -/
theorem multifractalPackingDim_zero_eq_packingDim {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {E : Set X} (hE : E.Nonempty) :
    multifractalPackingDim μ 0 E = (Metric.packingDim E : EReal) := by
  refine eq_coe_ennreal_of_pos_thresholds ?_ ?_ ?_
  · intro t ht
    exact le_multifractalPackingDim_of_multifractalPackingMeasure_eq_top
      (by rw [multifractalPackingMeasure_zero_eq, packingMeasure_apply]
          exact packingOuterMeasure_eq_top_of_neg hE ht)
  · intro t ht_pos hdim_lt
    let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hP0 : packingOuterMeasure (t₀ : ℝ) E = 0 :=
      packingOuterMeasure_of_packingDim_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hdim_lt)
    exact multifractalPackingDim_le_of_multifractalPackingMeasure_eq_zero
      (by rw [multifractalPackingMeasure_zero_eq, packingMeasure_apply]; exact hP0)
  · intro t ht_pos hdim_gt
    let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hPtop : packingOuterMeasure (t₀ : ℝ) E = ⊤ :=
      packingOuterMeasure_of_lt_packingDim (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hdim_gt)
    exact le_multifractalPackingDim_of_multifractalPackingMeasure_eq_top
      (by rw [multifractalPackingMeasure_zero_eq, packingMeasure_apply]; exact hPtop)

private lemma exists_gt_dist_of_not_isBounded {X : Type*} [PseudoMetricSpace X] {E : Set X}
    (hbdd : ¬ Bornology.IsBounded E) (x₀ : X) (R : ℝ) :
    ∃ y ∈ E, R < dist x₀ y := by
  by_contra! hle
  refine hbdd (Metric.isBounded_iff.mpr ⟨R + R, fun a ha b hb ↦ ?_⟩)
  exact (dist_triangle a x₀ b).trans
    (by rw [dist_comm a x₀]; exact add_le_add (hle a ha) (hle b hb))

private lemma exists_pairwise_disjoint_closedBall_seq_of_not_isBounded {X : Type*}
    [PseudoMetricSpace X] {E : Set X} (hbdd : ¬ Bornology.IsBounded E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x : ℕ → X, (∀ n, x n ∈ E) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ closedBall (x n) r) := by
  have hE : E.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    exact hbdd (hempty ▸ Bornology.isBounded_empty)
  obtain ⟨x₀, hx₀⟩ := hE
  have hstep : ∀ y : X, ∃ z ∈ E, dist x₀ y + 2 * r + 1 < dist x₀ z :=
    fun y ↦ exists_gt_dist_of_not_isBounded hbdd x₀ (dist x₀ y + 2 * r + 1)
  let x : ℕ → X := Nat.rec x₀ fun _ y ↦ (hstep y).choose
  have hx_mem : ∀ n : ℕ, x n ∈ E
    | 0 => hx₀
    | n + 1 => (hstep (x n)).choose_spec.1
  have hx_step : ∀ n : ℕ, dist x₀ (x n) + 2 * r < dist x₀ (x (n + 1)) := fun n ↦
    by linarith [(hstep (x n)).choose_spec.2]
  have hx_lt : ∀ i j : ℕ, i < j → dist x₀ (x i) + 2 * r < dist x₀ (x j) := by
    intro i j hij
    induction j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
      · linarith [ih hij', hx_step j]
      · exact hx_step i
  refine ⟨x, hx_mem, fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have h2r_lt : 2 * r < dist (x i) (x j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hx_lt i j hlt, dist_triangle x₀ (x i) (x j)]
    · linarith [hx_lt j i hgt, dist_triangle x₀ (x j) (x i), dist_comm (x i) (x j)]
  rw [mem_closedBall] at hzi hzj
  have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri
  linarith

private lemma packingPreMeasure_eq_top_of_not_isBounded {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hbdd : ¬ Bornology.IsBounded E) (t : ℝ) :
    packingPreMeasure t E = ⊤ := by
  refine le_antisymm le_top (le_packingPreMeasure_iff.mpr fun δ hδ ↦ ?_)
  let r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hr_le : r ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
  obtain ⟨x, hx_mem, hdisj⟩ :=
    exists_pairwise_disjoint_closedBall_seq_of_not_isBounded hbdd hr_pos.le
  have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr_pos
  have hc_pos : 0 < (2 * r) ^ t := Real.rpow_pos_of_pos h2r_pos t
  refine (ennreal_eq_top_of_forall_natCast_le fun m ↦ ?_).ge
  let N : ℕ := ⌈(m : ℝ) / (2 * r) ^ t⌉₊
  have hp : IsClosedBallPacking δ E (fun k : Fin N ↦ x k.val) (fun _ : Fin N ↦ r) :=
    ⟨fun k ↦ hx_mem k.val, fun _ ↦ ⟨hr_pos, hr_le⟩,
      fun i j hij ↦ hdisj (Fin.val_ne_of_ne hij)⟩
  have hm_le : (m : ℝ) ≤ (N : ℝ) * (2 * r) ^ t := by
    simpa [N] using (div_le_iff₀ hc_pos).mp (Nat.le_ceil ((m : ℝ) / (2 * r) ^ t))
  have hsum : (m : ℝ≥0∞) ≤ ∑ _ : Fin N, ENNReal.ofReal (2 * r) ^ t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_pos h2r_pos, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_natCast m]
    exact ENNReal.ofReal_le_ofReal hm_le
  exact hsum.trans (le_packingPreMeasureAux_of_isClosedBallPacking hp)

private lemma sum_Icc_pow_le_of_lt_one {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (m M : ℕ) :
    (∑ k ∈ Finset.Icc m M, θ ^ k) ≤ θ ^ m / (1 - θ) := by
  rw [le_div_iff₀ (sub_pos.mpr hθ₁)]
  rcases lt_or_ge M m with hlt | hle
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty, zero_mul]; exact pow_nonneg hθ₀ m
  · have htelesc : ∀ d : ℕ, (∑ j ∈ Finset.Icc m (m + d), θ ^ j) * (1 - θ) =
        θ ^ m - θ ^ (m + d + 1) := fun d ↦ by
      induction d with
      | zero => rw [add_zero, Finset.Icc_self, Finset.sum_singleton]; ring
      | succ d ihd =>
        have hins : Finset.Icc m (m + (d + 1)) = insert (m + d + 1) (Finset.Icc m (m + d)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), add_mul, ihd]; ring
    rw [show M = m + (M - m) from (Nat.add_sub_of_le hle).symm, htelesc (M - m)]
    linarith [pow_nonneg hθ₀ (m + (M - m) + 1)]

private lemma card_dyadicShell_le_coveringNumber {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {n : ℕ} {x : Fin n → X} {r : Fin n → ℝ} {δ : ℝ}
    (hp : IsClosedBallPacking δ E x r) {kFn : Fin n → ℕ}
    (hk_gt : ∀ i : Fin n, (1 / 2 : ℝ) ^ (kFn i + 1) < r i) (k : ℕ) :
    ((Finset.univ.filter (fun i : Fin n ↦ kFn i = k)).card : ℕ∞) ≤
      coveringNumber ((1 / 2 : ℝ≥0) ^ (k + 2)) E := by
  let Ik := Finset.univ.filter (fun i : Fin n ↦ kFn i = k)
  let εk : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (k + 2)
  have hinj_Ik : InjOn x (Ik : Set (Fin n)) := fun i _ j _ hxy ↦ by
    by_contra hij
    have hlt_ij := hp.max_radius_lt_dist hij; rw [hxy, dist_self] at hlt_ij
    linarith [hp.radius_pos i, le_max_left (r i) (r j)]
  have hsep_Ik : IsSeparated ((2 * εk : ℝ≥0) : ℝ≥0∞) (x '' (Ik : Set (Fin n))) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ hne
    have hri_strict : (1 / 2 : ℝ) ^ (k + 1) < dist (x i) (x j) :=
      ((Finset.mem_filter.mp hi).2 ▸ hk_gt i).trans_le ((le_max_left _ _).trans
        (hp.max_radius_lt_dist fun h ↦ hne (congrArg x h)).le)
    have h2εk_eq : ((2 * εk : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ (k + 1) := by
      simp only [εk, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]; rw [pow_succ']; ring
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, h2εk_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hri_strict)).mpr hri_strict
  have hIk_sub : x '' (Ik : Set (Fin n)) ⊆ E := by rintro _ ⟨i, _, rfl⟩; exact hp.center_mem i
  calc (Ik.card : ℕ∞) = (x '' (Ik : Set (Fin n))).encard := by
        rw [hinj_Ik.encard_image, Set.encard_coe_eq_coe_finsetCard]
    _ ≤ packingNumber (2 * εk) E := hsep_Ik.encard_le_packingNumber hIk_sub
    _ ≤ coveringNumber εk E := (packingNumber_two_mul_le_externalCoveringNumber εk E).trans
        (externalCoveringNumber_le_coveringNumber εk E)

private lemma dyadicShell_sum_le_of_hasBoxScaling {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {C q s : ℝ≥0} (hC : HasBoxScaling C q E)
    {n : ℕ} {x : Fin n → X} {r : Fin n → ℝ} {δ : ℝ} (hp : IsClosedBallPacking δ E x r)
    {kFn : Fin n → ℕ} (hk_gt : ∀ i : Fin n, (1 / 2 : ℝ) ^ (kFn i + 1) < r i)
    (hk_le : ∀ i : Fin n, r i ≤ (1 / 2 : ℝ) ^ kFn i) (k : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ kFn i = k),
        ENNReal.ofReal (2 * r i) ^ (s : ℝ)) ≤
      ENNReal.ofReal (((C : ℝ) * (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (s : ℝ)) *
        ((1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))) ^ k) := by
  let Ik := Finset.univ.filter (fun i : Fin n ↦ kFn i = k)
  let εk : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (k + 2)
  have hcov := (hasBoxScaling_iff.mp hC).2
  have hcard_ennreal : (Ik.card : ℝ≥0∞) ≤ ↑(C * εk⁻¹ ^ (q : ℝ)) :=
    (ENat.toENNReal_mono (card_dyadicShell_le_coveringNumber hp hk_gt k)).trans
      (hcov (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hcard_real : (Ik.card : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((k + 2 : ℕ) * (q : ℝ)) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcard_ennreal
    have hεk_inv : (εk⁻¹ : ℝ≥0) = (2 : ℝ≥0) ^ (k + 2) := by
      dsimp [εk]; rw [← inv_pow, one_div, inv_inv]
    rw [hεk_inv, ← NNReal.rpow_natCast, ← NNReal.rpow_mul] at hcard_ennreal
    exact_mod_cast hcard_ennreal
  have hsum_Ik : (∑ i ∈ Ik, ENNReal.ofReal (2 * r i) ^ (s : ℝ)) ≤
      (Ik.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ k) ^ (s : ℝ)) := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have hpos : 0 < 2 * r i := by linarith [hp.radius_pos i]
    rw [ENNReal.ofReal_rpow_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpos.le
      (by linarith [(Finset.mem_filter.mp hi).2 ▸ hk_le i]) s.coe_nonneg)
  refine hsum_Ik.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_rad : (2 * (1 / 2 : ℝ) ^ k) ^ (s : ℝ) =
      (2 : ℝ) ^ (s : ℝ) * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k := by
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) k,
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (s : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast ((1 / 2 : ℝ) ^ (s : ℝ)) k]
  have hpow_cov : (2 : ℝ) ^ ((k + 2 : ℕ) * (q : ℝ)) =
      (4 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (q : ℝ)) ^ k := by
    have h4 : (4 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ ((2 : ℝ) * (q : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    rw [Nat.cast_add, Nat.cast_ofNat, add_mul, Real.rpow_add zero_lt_two, ← h4,
      mul_comm _ ((4 : ℝ) ^ (q : ℝ)), mul_comm (k : ℝ) (q : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hθ_pow : ((2 : ℝ) ^ (q : ℝ)) ^ k * ((1 / 2 : ℝ) ^ (s : ℝ)) ^ k =
      ((1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))) ^ k := by
    rw [← mul_pow]; congr 1
    rw [show (2 : ℝ) ^ (q : ℝ) = (1 / 2 : ℝ) ^ (-(q : ℝ)) by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
      ← Real.rpow_add (by norm_num), neg_add_eq_sub]
  rw [hpow_rad]
  refine (mul_le_mul_of_nonneg_right hcard_real (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) k))).trans_eq ?_
  rw [hpow_cov, ← hθ_pow]; ring

private lemma packingPreMeasureAux_dyadic_le_of_hasBoxScaling {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {C q s : ℝ≥0} (hC : HasBoxScaling C q E) (hqs : q < s) {m : ℕ} (hm : 1 ≤ m) :
    packingPreMeasureAux (s : ℝ) ((1 / 2 : ℝ) ^ m) E ≤
      ENNReal.ofReal (((C : ℝ) * (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (s : ℝ)) *
        (((1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))) ^ m /
          (1 - (1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))))) := by
  let θ : ℝ := (1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))
  have hqs_real : (q : ℝ) < (s : ℝ) := by exact_mod_cast hqs
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt_one : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hqs_real)
  let K₀ : ℝ := (C : ℝ) * (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (s : ℝ)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  refine packingPreMeasureAux_le fun n x r hp ↦ ?_
  classical
  have hex_k : ∀ i : Fin n, ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r i := fun i ↦
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (hp.radius_pos i))).exists
  let kFn : Fin n → ℕ := fun i ↦ Nat.find (hex_k i)
  have hk_gt : ∀ i : Fin n, (1 / 2 : ℝ) ^ (kFn i + 1) < r i := fun i ↦ Nat.find_spec (hex_k i)
  have hm_le_k : ∀ i : Fin n, m ≤ kFn i := fun i ↦ by
    by_contra! hkm
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (kFn i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hk_gt i, hp.radius_le i]
  have hk_le : ∀ i : Fin n, r i ≤ (1 / 2 : ℝ) ^ kFn i := fun i ↦ by
    have hk_pos : 1 ≤ kFn i := hm.trans (hm_le_k i)
    have hmin := Nat.find_min (hex_k i) (Nat.sub_lt hk_pos Nat.zero_lt_one)
    rwa [Nat.sub_add_cancel hk_pos, not_lt] at hmin
  let M : ℕ := max m (Finset.univ.sup kFn)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), kFn i ∈ Finset.Icc m M := fun i _ ↦
    Finset.mem_Icc.mpr ⟨hm_le_k i, (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine ((Finset.sum_le_sum fun k _ ↦
      dyadicShell_sum_le_of_hasBoxScaling hC hp hk_gt hk_le k).trans_eq
    (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg hK₀_nonneg (pow_nonneg hθ_pos.le k)).symm).trans ?_
  rw [← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sum_Icc_pow_le_of_lt_one hθ_pos.le hθ_lt_one m M) hK₀_nonneg)

private lemma packingPreMeasure_eq_zero_of_upperBoxDim_lt {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {s : ℝ≥0} (hub_lt : Metric.upperBoxDim E < s) :
    packingPreMeasure (s : ℝ) E = 0 := by
  -- Step 1: Extract a subcritical box-scaling exponent `q < s` and geometric shell ratio `θ < 1`.
  obtain ⟨q, hqs, C, hC⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hub_lt
  have hqs_real : (q : ℝ) < (s : ℝ) := by exact_mod_cast hqs
  let θ : ℝ := (1 / 2 : ℝ) ^ ((s : ℝ) - (q : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt_one : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hqs_real)
  let K₀ : ℝ := (C : ℝ) * (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (s : ℝ)
  -- Step 2: Send `m → ∞` in the dyadic shell bound to force `packingPreMeasure s E = 0`.
  refine le_antisymm ?_ zero_le
  have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (K₀ * (θ ^ (m + 1) / (1 - θ))))
      atTop (𝓝 0) := by
    have hp0 : Tendsto (fun m : ℕ ↦ θ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt_one).comp (tendsto_add_atTop_nat 1)
    have hreal0 : Tendsto (fun m : ℕ ↦ K₀ * (θ ^ (m + 1) / (1 - θ))) atTop (𝓝 0) := by
      simpa using (hp0.div_const (1 - θ)).const_mul K₀
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Eventually.of_forall fun m ↦ ?_)
  exact (packingPreMeasure_le_packingPreMeasureAux (pow_pos (by norm_num) _) E).trans
    (packingPreMeasureAux_dyadic_le_of_hasBoxScaling hC (ENNReal.coe_lt_coe.mp hqs)
      (Nat.succ_pos m))

private lemma finset_card_mul_rpow_le_one_of_packingPreMeasureAux_le_one {X : Type*}
    [PseudoMetricSpace X] {E : Set X} {s : ℝ≥0} {δ : ℝ} {ε : ℝ≥0}
    (hε0 : 0 < ε) (hεδ : (ε : ℝ) ≤ δ / 2) (haux : packingPreMeasureAux (s : ℝ) δ E ≤ 1)
    {F : Finset X} (hFE : (F : Set X) ⊆ E) (hF_sep : IsSeparated (ε : ℝ≥0∞) (F : Set X)) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) ≤ 1 := by
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  let x : Fin F.card → X := fun i ↦ (e i).val
  have hε2_le : (ε : ℝ) / 2 ≤ δ := by linarith [ε.coe_nonneg]
  have hp : IsClosedBallPacking δ E x (fun _ ↦ (ε : ℝ) / 2) := by
    refine ⟨fun i ↦ hFE (e i).property, fun _ ↦ ⟨half_pos hε0, hε2_le⟩,
      fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
    rw [mem_closedBall] at hzi hzj
    have hx_ne : x i ≠ x j := (Subtype.val_injective.comp e.injective).ne hij
    have hsep_ij : (ε : ℝ≥0∞) < edist (x i) (x j) := hF_sep (e i).property (e j).property hx_ne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep_ij
    have hε_lt : (ε : ℝ) < dist (x i) (x j) :=
      lt_of_not_ge fun hle ↦ hsep_ij.not_ge (ENNReal.ofReal_le_ofReal hle)
    have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri; linarith
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) =
      ∑ _ : Fin F.card, ENNReal.ofReal (2 * ((ε : ℝ) / 2)) ^ (s : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ two_ne_zero]
  exact (hsum ▸ le_packingPreMeasureAux_of_isClosedBallPacking hp).trans haux

private lemma coveringNumber_le_rpow_of_packingPreMeasureAux_le_one {X : Type*}
    [PseudoMetricSpace X] {E : Set X} {s : ℝ≥0} {δ : ℝ} {ε : ℝ≥0}
    (hε0 : 0 < ε) (hεδ : (ε : ℝ) ≤ δ / 2)
    (haux : packingPreMeasureAux (s : ℝ) δ E ≤ 1) :
    (coveringNumber ε E : ℝ≥0∞) ≤ ↑(ε⁻¹ ^ (s : ℝ)) := by
  classical
  let B : ℕ := ⌊(ε⁻¹ : ℝ) ^ (s : ℝ)⌋₊
  -- Step 1: Bound `packingNumber ε E` by `B` using the finite separated packing estimate.
  have hpack_le : packingNumber ε E ≤ (B : ℕ∞) := by
    refine iSup₂_le fun S hSE ↦ iSup_le fun hS_sep ↦ ?_
    have hcard_le : ∀ F : Finset X, (F : Set X) ⊆ S → F.card ≤ B := fun F hFS ↦ by
      have hmul := finset_card_mul_rpow_le_one_of_packingPreMeasureAux_le_one hε0 hεδ haux
        (hFS.trans hSE) (hS_sep.subset hFS)
      have hε_pos : (0 : ℝ) < ε := hε0
      rw [ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul
      refine Nat.le_floor ?_
      have hpow_pos : 0 < (ε : ℝ) ^ (s : ℝ) := Real.rpow_pos_of_pos hε_pos _
      rw [Real.inv_rpow hε_pos.le, inv_eq_one_div, le_div_iff₀ hpow_pos]
      exact ENNReal.ofReal_le_one.mp hmul
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact Nat.cast_le.mpr (hcard_le hS_fin.toFinset hS_fin.coe_toFinset.subset)
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (B + 1)
      exact absurd (hFcard ▸ hcard_le F hFS) (by omega)
  -- Step 2: Pass from `packingNumber ε E` to `coveringNumber ε E` and drop the floor.
  have hcov_le : (coveringNumber ε E : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by
    simpa [ENat.toENNReal_coe] using
      ENat.toENNReal_mono ((coveringNumber_le_packingNumber ε E).trans hpack_le)
  refine hcov_le.trans ?_
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_rpow,
    NNReal.coe_inv]
  exact Nat.floor_le (Real.rpow_nonneg (inv_nonneg.mpr ε.coe_nonneg) _)

private lemma upperBoxDim_le_of_packingPreMeasure_eq_zero {X : Type*} [PseudoMetricSpace X]
    {E : Set X} (hbdd : Bornology.IsBounded E) {s : ℝ≥0}
    (h0 : packingPreMeasure (s : ℝ) E = 0) :
    Metric.upperBoxDim E ≤ s := by
  obtain ⟨δ, hδ_pos, haux⟩ := packingPreMeasure_lt_iff.mp (h0 ▸ zero_lt_one)
  let η : ℝ≥0 := Real.toNNReal (min (δ / 2) 1)
  have hη_real_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) zero_lt_one
  have hη_coe : (η : ℝ) = min (δ / 2) 1 := Real.coe_toNNReal _ hη_real_pos.le
  have hη_pos : 0 < η := Real.toNNReal_pos.mpr hη_real_pos
  have hη_le_one : η ≤ 1 := by rw [← NNReal.coe_le_coe, hη_coe]; exact min_le_right _ _
  have hη_le_δ2 : (η : ℝ) ≤ δ / 2 := hη_coe ▸ min_le_left _ _
  let C : ℝ≥0 := η⁻¹ ^ (s : ℝ)
  have hone_le_C : 1 ≤ C :=
    NNReal.one_le_rpow (inv_eq_one_div η ▸ (one_le_div hη_pos).mpr hη_le_one) s.coe_nonneg
  refine upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  rcases le_or_gt ε η with hεη | hηε
  · have hε_le_δ2 : (ε : ℝ) ≤ δ / 2 := (NNReal.coe_le_coe.mpr hεη).trans hη_le_δ2
    exact (coveringNumber_le_rpow_of_packingPreMeasureAux_le_one hε0 hε_le_δ2 haux.le).trans
      (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le hone_le_C))
  · have hη_bd := coveringNumber_le_rpow_of_packingPreMeasureAux_le_one hη_pos hη_le_δ2 haux.le
    have hcov_mono : (coveringNumber ε E : ℝ≥0∞) ≤ (coveringNumber η E : ℝ≥0∞) :=
      ENat.toENNReal_mono (coveringNumber_anti hηε.le)
    have hone_le_ε : 1 ≤ ε⁻¹ ^ (s : ℝ) :=
      NNReal.one_le_rpow (inv_eq_one_div ε ▸ (one_le_div hε0).mpr hε1) s.coe_nonneg
    exact (hcov_mono.trans hη_bd).trans
      (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_right zero_le hone_le_ε))

/-- At $q = 0$, the multifractal pre-packing dimension of any nonempty subset coincides with its
classical upper box-counting dimension: $\Delta_\mu^0(E) = \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem multifractalPrePackingDim_zero_eq_upperBoxDim {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {E : Set X} (hE : E.Nonempty) :
    multifractalPrePackingDim μ 0 E = (Metric.upperBoxDim E : EReal) := by
  by_cases hbdd : Bornology.IsBounded E
  · -- Step 1: On bounded nonempty sets, match exponents against `upperBoxDim E`.
    refine eq_coe_ennreal_of_pos_thresholds ?_ ?_ ?_
    · intro t ht
      exact le_multifractalPrePackingDim_of_multifractalPackingPreMeasure_eq_top
        (by rw [multifractalPackingPreMeasure_zero_eq]; exact packingPreMeasure_eq_top_of_neg hE ht)
    · intro t ht_pos hdim_lt
      let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
      have hP0 : packingPreMeasure (t₀ : ℝ) E = 0 :=
        packingPreMeasure_eq_zero_of_upperBoxDim_lt
          (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hdim_lt)
      exact multifractalPrePackingDim_le_of_multifractalPackingPreMeasure_eq_zero
        (by rw [multifractalPackingPreMeasure_zero_eq]; exact hP0)
    · intro t ht_pos hdim_gt
      let t₀ : ℝ≥0 := ⟨t, ht_pos.le⟩
      refine le_of_not_gt fun hdt ↦ ?_
      have hM0 : multifractalPackingPreMeasure μ 0 t E = 0 :=
        multifractalPackingPreMeasure_eq_zero_of_multifractalPrePackingDim_lt hdt
      rw [multifractalPackingPreMeasure_zero_eq] at hM0
      have hub_le : Metric.upperBoxDim E ≤ (t₀ : ℝ≥0∞) :=
        upperBoxDim_le_of_packingPreMeasure_eq_zero hbdd hM0
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hub_le).not_gt hdim_gt
  · -- Step 2: On unbounded sets, both dimensions equal `⊤`.
    rw [Metric.upperBoxDim_eq_top_of_not_isBounded hbdd, EReal.coe_ennreal_top,
      multifractalPrePackingDim_eq_iSup_eq_top]
    refine (EReal.eq_top_iff_forall_lt _).mpr fun y ↦ ?_
    have htop : multifractalPackingPreMeasure μ 0 (y + 1) E = ⊤ := by
      rw [multifractalPackingPreMeasure_zero_eq]
      exact packingPreMeasure_eq_top_of_not_isBounded hbdd (y + 1)
    exact (EReal.coe_lt_coe (lt_add_one y)).trans_le
      (le_iSup_of_le (y + 1) (le_iSup_of_le htop le_rfl))

end QZeroBridges

section Examples

example (μ : Measure ℝ) (q : ℝ) :
    multifractalHausdorffDim μ q (∅ : Set ℝ) = ⊥ ∧
      multifractalPackingDim μ q (∅ : Set ℝ) = ⊥ ∧
      multifractalPrePackingDim μ q (∅ : Set ℝ) = ⊥ :=
  ⟨multifractalHausdorffDim_empty μ q,
   multifractalPackingDim_empty μ q,
   multifractalPrePackingDim_empty μ q⟩

example (μ : Measure ℝ) :
    multifractalHausdorffDim μ 0 (Icc (0 : ℝ) 1) = (dimH (Icc (0 : ℝ) 1) : EReal) ∧
      multifractalPackingDim μ 0 (Icc (0 : ℝ) 1) = 1 ∧
      multifractalPrePackingDim μ 0 (Icc (0 : ℝ) 1) = 1 := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨multifractalHausdorffDim_zero_eq_dimH μ hne, ?_, ?_⟩
  · rw [multifractalPackingDim_zero_eq_packingDim μ hne, Metric.packingDim_Icc_zero_one]; simp
  · rw [multifractalPrePackingDim_zero_eq_upperBoxDim μ hne, Metric.upperBoxDim_Icc_zero_one]; simp

end Examples

end PaperLib.MeasureTheory

end
