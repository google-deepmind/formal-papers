module

public import PaperLib.Probability.Coupling.OrderedAffinity
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Total Ordered Variation, Kolmogorov Order Distance, and Monotone Markov Chain Contraction

This module develops order-theoretic total variation metrics on probability measures over preordered
measurable spaces and establishes completeness and geometric ergodicity for stochastically monotone
Markov chains on compact metrizable order-closed posets (Kamihigashi and Stachurski, 2019, *Unified
approach to monotone Markov chains*, Lemma 4.1 & Corollary 5.1):

* **Kolmogorov order distance and total ordered variation**: `kolmogorovOrderDist μ ν` is twice the
  supremum of `|(μ : Measure E).real I - (ν : Measure E).real I|` over measurable upper sets `I`,
  while `totalOrderedVariation μ ν := 2 - orderedAffinity μ ν - orderedAffinity ν μ` symmetrizes
  partial stochastic dominance into a `0`–`2` discrepancy functional.
* **Stochastically monotone data processing**: pushing `μ` and `ν` forward through a
  stochastically monotone Markov kernel contracts both `totalOrderedVariation` and
  `kolmogorovOrderDist`.
* **Compact metrizable order-closed poset metric equivalence**: via Kamihigashi–Stachurski strong
  duality (`orderedAffinity_eq_one_sub_sSup`) and Kamae–Krengel antisymmetry
  (`IsStochasticallyDominated.antisymm_of_compactSpace`), `totalOrderedVariation` and
  `kolmogorovOrderDist` are bi-Lipschitz equivalent metrics
  (`totalOrderedVariation ≤ kolmogorovOrderDist ≤ 2 * totalOrderedVariation`) inducing the same
  convergence notion.
* **Sequential Cauchy completeness**: combining weak-$*$ sequential compactness of
  `ProbabilityMeasure E` with outer open-upper and inner compact-upper approximations via
  Portmanteau (`ProbabilityMeasure.le_liminf_measure_open_of_tendsto` and
  `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`), every Cauchy sequence in
  `totalOrderedVariation` converges in `totalOrderedVariation`
  (`tendsto_of_cauchySeq_totalOrderedVariation`).
* **Multi-step minorization contraction and unique invariant law**: a uniform positive lower bound
  `ε ≤ orderedAffinity ((κ ^ n) x) ((κ ^ n) x')` yields `(1 - ε) ^ (t / n)` contraction in
  `totalOrderedVariation` and a unique invariant probability measure with geometric convergence
  (`existsUnique_invariant_of_orderedAffinity_pos`).

## Main declarations

* `ProbabilityTheory.kolmogorovOrderDist`, `ProbabilityTheory.kolmogorovOrderDist_def`,
  `ProbabilityTheory.kolmogorovOrderDist_nonneg`, `ProbabilityTheory.kolmogorovOrderDist_le_two`,
  `ProbabilityTheory.kolmogorovOrderDist_self`, `ProbabilityTheory.kolmogorovOrderDist_comm`,
  `ProbabilityTheory.kolmogorovOrderDist_triangle`,
  `ProbabilityTheory.abs_measureReal_upperSet_sub_le_kolmogorovOrderDist`.
* `ProbabilityTheory.totalOrderedVariation`, `ProbabilityTheory.totalOrderedVariation_def`,
  `ProbabilityTheory.totalOrderedVariation_nonneg`,
  `ProbabilityTheory.totalOrderedVariation_le_two`, `ProbabilityTheory.totalOrderedVariation_self`,
  `ProbabilityTheory.totalOrderedVariation_comm`.
* `ProbabilityTheory.totalOrderedVariation_comp_measure_le`,
  `ProbabilityTheory.kolmogorovOrderDist_comp_measure_le`.
* `ProbabilityTheory.totalOrderedVariation_eq_sSup_add_sSup`,
  `ProbabilityTheory.totalOrderedVariation_le_kolmogorovOrderDist`,
  `ProbabilityTheory.kolmogorovOrderDist_le_two_mul_totalOrderedVariation`,
  `ProbabilityTheory.totalOrderedVariation_triangle`,
  `ProbabilityTheory.eq_of_totalOrderedVariation_eq_zero`,
  `ProbabilityTheory.tendsto_kolmogorovOrderDist_iff_tendsto_totalOrderedVariation`,
  `ProbabilityTheory.tendsto_of_cauchySeq_totalOrderedVariation`.
* `ProbabilityTheory.kernelEval`, `ProbabilityTheory.coe_kernelEval`,
  `ProbabilityTheory.kernelPushforward`, `ProbabilityTheory.coe_kernelPushforward`,
  `ProbabilityTheory.totalOrderedVariation_pow_comp_le`,
  `ProbabilityTheory.totalOrderedVariation_pow_comp_le_div`,
  `ProbabilityTheory.existsUnique_invariant_of_orderedAffinity_pos`.
* `ProbabilityTheory.totalOrderedVariation_diracProba_false_true`,
  `ProbabilityTheory.kolmogorovOrderDist_diracProba_false_true`.

## References

* Takashi Kamihigashi, Qingyin Ma, John Stachurski, *Monotone Mixing and Distribution Dynamics*,
  arXiv:2609.33900 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Kolmogorov Order Distance and Total Ordered Variation -/

section Definitions

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

private def absUpperDiffSet (μ ν : ProbabilityMeasure E) : Set ℝ :=
  {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
    |(μ : Measure E).real I - (ν : Measure E).real I| = r}

private lemma absUpperDiffSet_nonempty (μ ν : ProbabilityMeasure E) :
    (absUpperDiffSet μ ν).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩

private lemma absUpperDiffSet_le_one {μ ν : ProbabilityMeasure E} {r : ℝ}
    (hr : r ∈ absUpperDiffSet μ ν) : r ≤ 1 := by
  rcases hr with ⟨I, _, _, rfl⟩
  have hμ0 : 0 ≤ (μ : Measure E).real I := measureReal_nonneg
  have hν0 : 0 ≤ (ν : Measure E).real I := measureReal_nonneg
  have hμ1 : (μ : Measure E).real I ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (subset_univ I) (measure_ne_top (μ : Measure E) Set.univ)
  have hν1 : (ν : Measure E).real I ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (subset_univ I) (measure_ne_top (ν : Measure E) Set.univ)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma absUpperDiffSet_bddAbove (μ ν : ProbabilityMeasure E) :
    BddAbove (absUpperDiffSet μ ν) := ⟨1, fun _ hr ↦ absUpperDiffSet_le_one hr⟩

private def signedUpperDiffSet (μ ν : ProbabilityMeasure E) : Set ℝ :=
  {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
    (μ : Measure E).real I - (ν : Measure E).real I = r}

private lemma signedUpperDiffSet_nonempty (μ ν : ProbabilityMeasure E) :
    (signedUpperDiffSet μ ν).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩

private lemma signedUpperDiffSet_bddAbove (μ ν : ProbabilityMeasure E) :
    BddAbove (signedUpperDiffSet μ ν) := ⟨1, by
  rintro _ ⟨I, _, _, rfl⟩
  have h1 : (μ : Measure E).real I ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (subset_univ I) (measure_ne_top (μ : Measure E) Set.univ)
  linarith [measureReal_nonneg (μ := (ν : Measure E)) (s := I)]⟩

/-- The **Kolmogorov order distance** (upper-set total variation distance) between two probability
measures `μ` and `ν` on a preordered measurable space `E`: twice the supremum of
`|(μ : Measure E).real I - (ν : Measure E).real I|` over all measurable upper sets `I`. -/
def kolmogorovOrderDist (μ ν : ProbabilityMeasure E) : ℝ :=
  2 * sSup {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
    |(μ : Measure E).real I - (ν : Measure E).real I| = r}

/-- Definitional unfolding of `kolmogorovOrderDist`. -/
theorem kolmogorovOrderDist_def (μ ν : ProbabilityMeasure E) :
    kolmogorovOrderDist μ ν =
      2 * sSup {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
        |(μ : Measure E).real I - (ν : Measure E).real I| = r} := by rfl

/-- `kolmogorovOrderDist μ ν` is nonnegative. -/
theorem kolmogorovOrderDist_nonneg (μ ν : ProbabilityMeasure E) :
    0 ≤ kolmogorovOrderDist μ ν := by
  rw [kolmogorovOrderDist_def]
  have h0 : 0 ≤ sSup (absUpperDiffSet μ ν) :=
    le_csSup (absUpperDiffSet_bddAbove μ ν) ⟨∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
  change 0 ≤ 2 * sSup (absUpperDiffSet μ ν)
  linarith

/-- `kolmogorovOrderDist μ ν` is at most `2`. -/
theorem kolmogorovOrderDist_le_two (μ ν : ProbabilityMeasure E) :
    kolmogorovOrderDist μ ν ≤ 2 := by
  rw [kolmogorovOrderDist_def]
  have h1 : sSup (absUpperDiffSet μ ν) ≤ 1 :=
    csSup_le (absUpperDiffSet_nonempty μ ν) fun _ hr ↦ absUpperDiffSet_le_one hr
  change 2 * sSup (absUpperDiffSet μ ν) ≤ 2
  linarith

/-- The Kolmogorov order distance from a probability measure to itself is `0`. -/
@[simp]
theorem kolmogorovOrderDist_self (μ : ProbabilityMeasure E) :
    kolmogorovOrderDist μ μ = 0 := by
  rw [kolmogorovOrderDist_def]
  have h0 : sSup (absUpperDiffSet μ μ) = 0 :=
    le_antisymm
      (csSup_le (absUpperDiffSet_nonempty μ μ) fun _ ⟨_, _, _, hr⟩ ↦ by simp [← hr])
      (le_csSup (absUpperDiffSet_bddAbove μ μ) ⟨∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩)
  change 2 * sSup (absUpperDiffSet μ μ) = 0
  rw [h0, mul_zero]

/-- `kolmogorovOrderDist` is symmetric. -/
theorem kolmogorovOrderDist_comm (μ ν : ProbabilityMeasure E) :
    kolmogorovOrderDist μ ν = kolmogorovOrderDist ν μ := by
  rw [kolmogorovOrderDist_def, kolmogorovOrderDist_def]
  congr 2
  ext r
  simp only [mem_ofPred_eq, abs_sub_comm]

/-- Triangle inequality for `kolmogorovOrderDist`. -/
theorem kolmogorovOrderDist_triangle (μ ν ρ : ProbabilityMeasure E) :
    kolmogorovOrderDist μ ρ ≤ kolmogorovOrderDist μ ν + kolmogorovOrderDist ν ρ := by
  rw [kolmogorovOrderDist_def, kolmogorovOrderDist_def, kolmogorovOrderDist_def]
  have hle : sSup (absUpperDiffSet μ ρ) ≤
      sSup (absUpperDiffSet μ ν) + sSup (absUpperDiffSet ν ρ) := by
    refine csSup_le (absUpperDiffSet_nonempty μ ρ) ?_
    rintro _ ⟨I, hIm, hIu, rfl⟩
    have h1 : |(μ : Measure E).real I - (ν : Measure E).real I| ≤ sSup (absUpperDiffSet μ ν) :=
      le_csSup (absUpperDiffSet_bddAbove μ ν) ⟨I, hIm, hIu, rfl⟩
    have h2 : |(ν : Measure E).real I - (ρ : Measure E).real I| ≤ sSup (absUpperDiffSet ν ρ) :=
      le_csSup (absUpperDiffSet_bddAbove ν ρ) ⟨I, hIm, hIu, rfl⟩
    linarith [abs_sub_le ((μ : Measure E).real I) ((ν : Measure E).real I) ((ρ : Measure E).real I)]
  change 2 * sSup (absUpperDiffSet μ ρ) ≤
    2 * sSup (absUpperDiffSet μ ν) + 2 * sSup (absUpperDiffSet ν ρ)
  linarith

/-- For every measurable upper set `I`, `|(μ : Measure E).real I - (ν : Measure E).real I|` is at
most `kolmogorovOrderDist μ ν / 2`. -/
theorem abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (μ ν : ProbabilityMeasure E)
    {I : Set E} (hI_meas : MeasurableSet I) (hI_upper : IsUpperSet I) :
    |(μ : Measure E).real I - (ν : Measure E).real I| ≤ kolmogorovOrderDist μ ν / 2 := by
  rw [kolmogorovOrderDist_def]
  have hle : |(μ : Measure E).real I - (ν : Measure E).real I| ≤ sSup (absUpperDiffSet μ ν) :=
    le_csSup (absUpperDiffSet_bddAbove μ ν) ⟨I, hI_meas, hI_upper, rfl⟩
  change |(μ : Measure E).real I - (ν : Measure E).real I| ≤
    (2 * sSup (absUpperDiffSet μ ν)) / 2
  linarith

/-- The **total ordered variation** between two probability measures `μ` and `ν` on a preordered
measurable space `E` (Kamihigashi and Stachurski, 2019, Section 4):
`totalOrderedVariation μ ν = 2 - orderedAffinity μ ν - orderedAffinity ν μ`. -/
def totalOrderedVariation (μ ν : ProbabilityMeasure E) : ℝ :=
  2 - orderedAffinity μ ν - orderedAffinity ν μ

/-- Definitional unfolding of `totalOrderedVariation`. -/
theorem totalOrderedVariation_def (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation μ ν = 2 - orderedAffinity μ ν - orderedAffinity ν μ := by rfl

/-- `totalOrderedVariation μ ν` is nonnegative. -/
theorem totalOrderedVariation_nonneg (μ ν : ProbabilityMeasure E) :
    0 ≤ totalOrderedVariation μ ν := by
  rw [totalOrderedVariation_def]
  linarith [orderedAffinity_le_one μ ν, orderedAffinity_le_one ν μ]

/-- `totalOrderedVariation μ ν` is at most `2`. -/
theorem totalOrderedVariation_le_two (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation μ ν ≤ 2 := by
  rw [totalOrderedVariation_def]
  linarith [orderedAffinity_nonneg μ ν, orderedAffinity_nonneg ν μ]

/-- The total ordered variation from a probability measure to itself is `0`. -/
@[simp]
theorem totalOrderedVariation_self (μ : ProbabilityMeasure E) :
    totalOrderedVariation μ μ = 0 := by
  rw [totalOrderedVariation_def, orderedAffinity_self]
  ring

/-- `totalOrderedVariation` is symmetric. -/
theorem totalOrderedVariation_comm (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation μ ν = totalOrderedVariation ν μ := by
  rw [totalOrderedVariation_def, totalOrderedVariation_def]
  ring

/-- **Data-processing inequality for total ordered variation.** Pushing `μ` and `ν` forward through
a stochastically monotone Markov kernel `κ` cannot increase `totalOrderedVariation`. -/
theorem totalOrderedVariation_comp_measure_le {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩
      ⟨κ ∘ₘ (ν : Measure E), inferInstance⟩ ≤ totalOrderedVariation μ ν := by
  let pμ : ProbabilityMeasure F := ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩
  let pν : ProbabilityMeasure F := ⟨κ ∘ₘ (ν : Measure E), inferInstance⟩
  change totalOrderedVariation pμ pν ≤ totalOrderedVariation μ ν
  rw [totalOrderedVariation_def pμ pν, totalOrderedVariation_def μ ν]
  linarith [orderedAffinity_le_comp_measure hκ μ ν, orderedAffinity_le_comp_measure hκ ν μ]

/-- **Data-processing inequality for Kolmogorov order distance.** Pushing `μ` and `ν` forward
through a stochastically monotone Markov kernel `κ` cannot increase `kolmogorovOrderDist`. -/
theorem kolmogorovOrderDist_comp_measure_le {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) (μ ν : ProbabilityMeasure E) :
    kolmogorovOrderDist ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩
      ⟨κ ∘ₘ (ν : Measure E), inferInstance⟩ ≤ kolmogorovOrderDist μ ν := by
  rw [kolmogorovOrderDist_def]
  let pμ : ProbabilityMeasure F := ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩
  let pν : ProbabilityMeasure F := ⟨κ ∘ₘ (ν : Measure E), inferInstance⟩
  have hsup : sSup (absUpperDiffSet pμ pν) ≤ kolmogorovOrderDist μ ν / 2 := by
    refine csSup_le (absUpperDiffSet_nonempty pμ pν) ?_
    rintro _ ⟨J, hJm, hJu, rfl⟩
    let g : E → ℝ := fun x ↦ (κ x).real J
    have hg_meas : Measurable g := (κ.measurable_coe hJm).ennreal_toReal
    have hg_mono : Monotone g := fun _ _ hxy ↦
      ENNReal.toReal_mono (measure_ne_top (κ _) J)
        (hκ.measure_upperSet_mono hJm hJu hxy)
    have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ measureReal_nonneg
    have hg_le1 : ∀ x, g x ≤ 1 := fun x ↦ by
      simpa only [probReal_univ] using measureReal_mono (subset_univ J) (measure_ne_top (κ x) univ)
    have hg_int : ∀ m : ProbabilityMeasure E, Integrable g (m : Measure E) := fun m ↦
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le1 x)
    have hcomp_real : ∀ m : ProbabilityMeasure E,
        ((⟨κ ∘ₘ (m : Measure E), inferInstance⟩ : ProbabilityMeasure F) : Measure F).real J =
          ∫ x, g x ∂(m : Measure E) := fun m ↦ by
      dsimp only [ProbabilityMeasure.coe_mk]
      rw [measureReal_def, Measure.bind_apply hJm κ.aemeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top (κ x) J)).symm
    have hslice_int : ∀ m : ProbabilityMeasure E,
        IntegrableOn (fun t : ℝ ↦ (m : Measure E).real {x | t ≤ g x}) (Ioc 0 1) volume := fun m ↦ by
      have hanti : Antitone (fun t : ℝ ↦ (m : Measure E).real {x | t ≤ g x}) := fun _ _ hst ↦
        measureReal_mono (fun _ hx ↦ hst.trans hx) (measure_ne_top (m : Measure E) _)
      refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      simpa only [probReal_univ] using
        measureReal_mono (subset_univ _) (measure_ne_top (m : Measure E) univ)
    have hpμJ : (pμ : Measure F).real J = ∫ x, g x ∂(μ : Measure E) := hcomp_real μ
    have hpνJ : (pν : Measure F).real J = ∫ x, g x ∂(ν : Measure E) := hcomp_real ν
    rw [hpμJ, hpνJ,
      (hg_int μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ hg_nn) (ae_of_all _ hg_le1),
      (hg_int ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ hg_nn) (ae_of_all _ hg_le1),
      ← integral_sub (hslice_int μ) (hslice_int ν)]
    calc |∫ t in Ioc (0 : ℝ) 1,
            ((μ : Measure E).real {x | t ≤ g x} - (ν : Measure E).real {x | t ≤ g x})|
        ≤ ∫ t in Ioc (0 : ℝ) 1,
            |(μ : Measure E).real {x | t ≤ g x} - (ν : Measure E).real {x | t ≤ g x}| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ) 1, kolmogorovOrderDist μ ν / 2 := by
          refine setIntegral_mono_on ((hslice_int μ).sub (hslice_int ν)).abs
            (integrableOn_const (by simp) (by simp)) measurableSet_Ioc fun t _ ↦ ?_
          exact abs_measureReal_upperSet_sub_le_kolmogorovOrderDist μ ν
            (hg_meas measurableSet_Ici) fun _ _ hxy hx ↦ hx.trans (hg_mono hxy)
      _ = kolmogorovOrderDist μ ν / 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]
  change 2 * sSup (absUpperDiffSet pμ pν) ≤ kolmogorovOrderDist μ ν
  linarith

end Definitions

/-! ### Compact Metrizable Order-Closed Posets: Metric Equivalence and Completeness -/

section CompactPoset

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [PartialOrder E] [OrderClosedTopology E]

/-- On a compact metrizable order-closed poset, `totalOrderedVariation μ ν` equals the sum of the
two one-sided upper-set suprema `sup_I (μ.real I - ν.real I) + sup_I (ν.real I - μ.real I)`. -/
theorem totalOrderedVariation_eq_sSup_add_sSup (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation μ ν =
      sSup {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
        (μ : Measure E).real I - (ν : Measure E).real I = r} +
      sSup {r : ℝ | ∃ I : Set E, MeasurableSet I ∧ IsUpperSet I ∧
        (ν : Measure E).real I - (μ : Measure E).real I = r} := by
  rw [totalOrderedVariation_def, orderedAffinity_eq_one_sub_sSup μ ν,
    orderedAffinity_eq_one_sub_sSup ν μ]
  ring

/-- `totalOrderedVariation` is bounded above by `kolmogorovOrderDist` on a compact metrizable
order-closed poset. -/
theorem totalOrderedVariation_le_kolmogorovOrderDist (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation μ ν ≤ kolmogorovOrderDist μ ν := by
  rw [totalOrderedVariation_eq_sSup_add_sSup, kolmogorovOrderDist_def]
  have h1 : sSup (signedUpperDiffSet μ ν) ≤ sSup (absUpperDiffSet μ ν) :=
    csSup_le (signedUpperDiffSet_nonempty μ ν) fun _ ⟨I, hIm, hIu, hr⟩ ↦
      hr ▸ (le_abs_self _).trans
        (le_csSup (absUpperDiffSet_bddAbove μ ν) ⟨I, hIm, hIu, rfl⟩)
  have h2 : sSup (signedUpperDiffSet ν μ) ≤ sSup (absUpperDiffSet μ ν) := by
    refine csSup_le (signedUpperDiffSet_nonempty ν μ) ?_
    rintro _ ⟨I, hIm, hIu, rfl⟩
    have hneg : (ν : Measure E).real I - (μ : Measure E).real I =
        -((μ : Measure E).real I - (ν : Measure E).real I) := (neg_sub _ _).symm
    rw [hneg]
    exact (neg_le_abs _).trans (le_csSup (absUpperDiffSet_bddAbove μ ν) ⟨I, hIm, hIu, rfl⟩)
  change sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ) ≤
    2 * sSup (absUpperDiffSet μ ν)
  linarith

/-- `kolmogorovOrderDist` is at most `2 * totalOrderedVariation` on a compact metrizable
order-closed poset. -/
theorem kolmogorovOrderDist_le_two_mul_totalOrderedVariation (μ ν : ProbabilityMeasure E) :
    kolmogorovOrderDist μ ν ≤ 2 * totalOrderedVariation μ ν := by
  rw [kolmogorovOrderDist_def, totalOrderedVariation_eq_sSup_add_sSup]
  have hs1 : 0 ≤ sSup (signedUpperDiffSet μ ν) :=
    le_csSup (signedUpperDiffSet_bddAbove μ ν) ⟨∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
  have hs2 : 0 ≤ sSup (signedUpperDiffSet ν μ) :=
    le_csSup (signedUpperDiffSet_bddAbove ν μ) ⟨∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
  have hsup : sSup (absUpperDiffSet μ ν) ≤
      sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ) := by
    refine csSup_le (absUpperDiffSet_nonempty μ ν) ?_
    rintro _ ⟨I, hIm, hIu, rfl⟩
    have ha : (μ : Measure E).real I - (ν : Measure E).real I ≤ sSup (signedUpperDiffSet μ ν) :=
      le_csSup (signedUpperDiffSet_bddAbove μ ν) ⟨I, hIm, hIu, rfl⟩
    have hb : -((μ : Measure E).real I - (ν : Measure E).real I) ≤
        sSup (signedUpperDiffSet ν μ) := by
      rw [neg_sub]
      exact le_csSup (signedUpperDiffSet_bddAbove ν μ) ⟨I, hIm, hIu, rfl⟩
    have hlo : -(sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ)) ≤
        (μ : Measure E).real I - (ν : Measure E).real I := by linarith
    have hhi : (μ : Measure E).real I - (ν : Measure E).real I ≤
        sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ) := by linarith
    exact abs_le.2 ⟨hlo, hhi⟩
  change 2 * sSup (absUpperDiffSet μ ν) ≤
    2 * (sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ))
  linarith

/-- Triangle inequality for `totalOrderedVariation` on a compact metrizable order-closed poset. -/
theorem totalOrderedVariation_triangle (μ ν ρ : ProbabilityMeasure E) :
    totalOrderedVariation μ ρ ≤ totalOrderedVariation μ ν + totalOrderedVariation ν ρ := by
  rw [totalOrderedVariation_eq_sSup_add_sSup, totalOrderedVariation_eq_sSup_add_sSup,
    totalOrderedVariation_eq_sSup_add_sSup]
  have htri : ∀ a b c : ProbabilityMeasure E,
      sSup (signedUpperDiffSet a c) ≤
        sSup (signedUpperDiffSet a b) + sSup (signedUpperDiffSet b c) := fun a b c ↦ by
    refine csSup_le (signedUpperDiffSet_nonempty a c) ?_
    rintro _ ⟨I, hIm, hIu, rfl⟩
    have h1 := le_csSup (signedUpperDiffSet_bddAbove a b) ⟨I, hIm, hIu, rfl⟩
    have h2 := le_csSup (signedUpperDiffSet_bddAbove b c) ⟨I, hIm, hIu, rfl⟩
    linarith
  change sSup (signedUpperDiffSet μ ρ) + sSup (signedUpperDiffSet ρ μ) ≤
    (sSup (signedUpperDiffSet μ ν) + sSup (signedUpperDiffSet ν μ)) +
      (sSup (signedUpperDiffSet ν ρ) + sSup (signedUpperDiffSet ρ ν))
  linarith [htri μ ν ρ, htri ρ ν μ]

/-- Definiteness of `totalOrderedVariation` on a compact metrizable order-closed poset:
`totalOrderedVariation μ ν = 0` implies `μ = ν`. -/
theorem eq_of_totalOrderedVariation_eq_zero {μ ν : ProbabilityMeasure E}
    (h : totalOrderedVariation μ ν = 0) : μ = ν := by
  rw [totalOrderedVariation_def] at h
  have h1le := orderedAffinity_le_one μ ν
  have h2le := orderedAffinity_le_one ν μ
  have h1 : orderedAffinity μ ν = 1 := by linarith
  have h2 : orderedAffinity ν μ = 1 := by linarith
  have hdom1 := (orderedAffinity_eq_one_iff_isStochasticallyDominated μ ν).1 h1
  have hdom2 := (orderedAffinity_eq_one_iff_isStochasticallyDominated ν μ).1 h2
  exact Subtype.ext (hdom1.antisymm_of_compactSpace hdom2)

/-- Convergence to `0` in `kolmogorovOrderDist` is equivalent to convergence to `0` in
`totalOrderedVariation` on a compact metrizable order-closed poset. -/
theorem tendsto_kolmogorovOrderDist_iff_tendsto_totalOrderedVariation
    {ι : Type*} {l : Filter ι} {u : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} :
    Filter.Tendsto (fun i ↦ kolmogorovOrderDist (u i) μ) l (nhds 0) ↔
      Filter.Tendsto (fun i ↦ totalOrderedVariation (u i) μ) l (nhds 0) := by
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i ↦ totalOrderedVariation_nonneg (u i) μ)
      (fun i ↦ totalOrderedVariation_le_kolmogorovOrderDist (u i) μ),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul (2 : ℝ))
      (fun i ↦ kolmogorovOrderDist_nonneg (u i) μ)
      (fun i ↦ kolmogorovOrderDist_le_two_mul_totalOrderedVariation (u i) μ)⟩

private lemma exists_tendsto_measureReal_of_cauchySeq
    {u : ℕ → ProbabilityMeasure E}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      totalOrderedVariation (u m) (u n) < ε)
    {W : Set E} (hWm : MeasurableSet W) (hWu : IsUpperSet W) :
    ∃ fW : ℝ, Filter.Tendsto (fun k ↦ (u k : Measure E).real W) Filter.atTop (nhds fW) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (u m) (u n) hWm hWu
  have h2 := kolmogorovOrderDist_le_two_mul_totalOrderedVariation (u m) (u n)
  have h3 := hN m n hm hn
  linarith

omit [CompactSpace E] [PartialOrder E] [OrderClosedTopology E] in
private lemma portmanteau_open_measureReal_le
    {u : ℕ → ProbabilityMeasure E} {μStar : ProbabilityMeasure E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds μStar))
    {V : Set E} (hVo : IsOpen V) {fV : ℝ}
    (hfV : Filter.Tendsto (fun k ↦ (u k : Measure E).real V) Filter.atTop (nhds fV)) :
    (μStar : Measure E).real V ≤ fV := by
  have hli := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hVo
  have hsub : Filter.Tendsto (fun j ↦ (u (φ j) : Measure E).real V)
      Filter.atTop (nhds fV) := hfV.comp hφ.tendsto_atTop
  have hfV_nn : 0 ≤ fV := ge_of_tendsto' hfV fun _ ↦ measureReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev1 : ∀ᶠ j in Filter.atTop, (u (φ j) : Measure E).real V < fV + δ :=
    hsub.eventually (gt_mem_nhds (by linarith))
  by_contra hgt
  push Not at hgt
  have hnonneg : 0 ≤ ((μStar : Measure E) V).toReal := ENNReal.toReal_nonneg
  have hgt' : fV + δ < ((μStar : Measure E) V).toReal := hgt
  have hlt_enn : ENNReal.ofReal (fV + δ) < (μStar : Measure E) V := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μStar : Measure E) V)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hgt'
  have hev2 : ∀ᶠ j in Filter.atTop, ENNReal.ofReal (fV + δ) < ((u ∘ φ) j : Measure E) V :=
    eventually_lt_of_lt_liminf (hlt_enn.trans_le hli)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have hle_toReal := ENNReal.toReal_mono (measure_ne_top (u (φ j) : Measure E) V) hj2.le
  have hj_nn : 0 ≤ (u (φ j) : Measure E).real V := measureReal_nonneg
  rw [ENNReal.toReal_ofReal (by linarith)] at hle_toReal
  have heq : fV + δ = (u (φ j) : Measure E).real V := le_antisymm hle_toReal (le_of_lt hj1)
  exact hj2.ne (by rw [heq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl)

omit [CompactSpace E] [PartialOrder E] [OrderClosedTopology E] in
private lemma portmanteau_closed_lim_le
    {u : ℕ → ProbabilityMeasure E} {μStar : ProbabilityMeasure E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds μStar))
    {L : Set E} (hLc : IsClosed L) {fL : ℝ}
    (hfL : Filter.Tendsto (fun k ↦ (u k : Measure E).real L) Filter.atTop (nhds fL)) :
    fL ≤ (μStar : Measure E).real L := by
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hLc
  have hsub : Filter.Tendsto (fun j ↦ (u (φ j) : Measure E).real L)
      Filter.atTop (nhds fL) := hfL.comp hφ.tendsto_atTop
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev1 : ∀ᶠ j in Filter.atTop, fL - δ < (u (φ j) : Measure E).real L :=
    hsub.eventually (lt_mem_nhds (by linarith))
  by_contra hgt
  push Not at hgt
  have hnonneg : 0 ≤ ((μStar : Measure E) L).toReal := ENNReal.toReal_nonneg
  have hgt' : ((μStar : Measure E) L).toReal + δ < fL := hgt
  have hlt_enn : (μStar : Measure E) L < ENNReal.ofReal (fL - δ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μStar : Measure E) L)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hev2 : ∀ᶠ j in Filter.atTop, ((u ∘ φ) j : Measure E) L < ENNReal.ofReal (fL - δ) :=
    eventually_lt_of_limsup_lt (hls.trans_lt hlt_enn)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have hle_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj2.le
  have hj_nn : 0 ≤ (u (φ j) : Measure E).real L := measureReal_nonneg
  rw [ENNReal.toReal_ofReal (by linarith)] at hle_toReal
  have heq : fL - δ = (u (φ j) : Measure E).real L := le_antisymm (le_of_lt hj1) hle_toReal
  exact hj2.ne (by rw [heq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl)

private lemma closed_upperSet_measureReal_le_lim
    {u : ℕ → ProbabilityMeasure E} {μStar : ProbabilityMeasure E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      totalOrderedVariation (u m) (u n) < ε)
    (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds μStar))
    {U : Set E} (hUc : IsClosed U) (hUu : IsUpperSet U) {fU : ℝ}
    (hfU : Filter.Tendsto (fun k ↦ (u k : Measure E).real U) Filter.atTop (nhds fU)) :
    (μStar : Measure E).real U ≤ fU := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have hf0 : fU = 0 := tendsto_nhds_unique hfU (by simp)
    simp [hf0]
  · let C : ℕ → Set E := fun m ↦ {x : E | (1 : ℝ) / (m + 1 : ℝ) ≤ Metric.infDist x U}
    have hC_closed : ∀ m : ℕ, IsClosed (C m) := fun m ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt U)
    have hC_sub_compl : ∀ m : ℕ, C m ⊆ Uᶜ := fun m x hx hxU ↦ by
      have h0 : Metric.infDist x U = 0 := Metric.infDist_zero_of_mem hxU
      have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      dsimp only [C, mem_ofPred_eq] at hx
      linarith
    have hC_union : (⋃ m : ℕ, C m) = Uᶜ := by
      ext x
      simp only [mem_iUnion, mem_compl_iff]
      refine ⟨fun ⟨m, hm⟩ ↦ hC_sub_compl m hm, fun hxU ↦ ?_⟩
      have hpos : 0 < Metric.infDist x U := by
        rw [lt_iff_le_and_ne]
        refine ⟨Metric.infDist_nonneg, fun h0 ↦ hxU ?_⟩
        exact (hUc.mem_iff_infDist_zero hUne).2 h0.symm
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact ⟨m, hm.le⟩
    let L : ℕ → Set E := fun m ↦ Prod.fst '' ((univ ×ˢ C m) ∩ {z : E × E | z.1 ≤ z.2})
    have hL_closed : ∀ m : ℕ, IsClosed (L m) := fun m ↦
      (((isClosed_univ.prod (hC_closed m)).inter isClosed_le_prod).isCompact.image
        continuous_fst).isClosed
    have hL_lower : ∀ m : ℕ, IsLowerSet (L m) := by
      rintro m x₁ x₂ hx ⟨⟨x', y⟩, ⟨⟨_, hyC⟩, hxy⟩, hx'⟩
      dsimp only [mem_ofPred_eq] at hx' hxy
      rw [← hx'] at hx
      exact ⟨(x₂, y), ⟨⟨mem_univ x₂, hyC⟩, show (x₂, y) ∈ {z : E × E | z.1 ≤ z.2} from
        mem_ofPred_eq.mpr (hx.trans hxy)⟩, rfl⟩
    have hC_sub_L : ∀ m : ℕ, C m ⊆ L m := fun m x hx ↦
      ⟨(x, x), ⟨⟨mem_univ x, hx⟩, le_rfl⟩, rfl⟩
    have hL_sub_compl : ∀ m : ℕ, L m ⊆ Uᶜ := by
      rintro m _ ⟨⟨x, y⟩, ⟨⟨_, hyC⟩, hxy⟩, rfl⟩ hxU
      exact hC_sub_compl m hyC (hUu hxy hxU)
    have hL_union : (⋃ m : ℕ, L m) = Uᶜ :=
      Subset.antisymm (iUnion_subset hL_sub_compl) (hC_union ▸ iUnion_mono hC_sub_L)
    let V : ℕ → Set E := fun m ↦ (L m)ᶜ
    have hV_open : ∀ m : ℕ, IsOpen (V m) := fun m ↦ (hL_closed m).isOpen_compl
    have hV_upper : ∀ m : ℕ, IsUpperSet (V m) := fun m ↦ (hL_lower m).compl
    have hV_anti : Antitone V := by
      intro m n hmn
      simp only [V, compl_subset_compl]
      rintro _ ⟨⟨x, y⟩, ⟨⟨_, hyC⟩, hxy⟩, rfl⟩
      refine ⟨(x, y), ⟨⟨mem_univ x, ?_⟩, hxy⟩, rfl⟩
      have hdiv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact hdiv.trans hyC
    have hV_inter : (⋂ m : ℕ, V m) = U := by
      rw [← compl_iUnion, hL_union, compl_compl]
    have hfV_spec : ∀ m : ℕ,
        ∃ fVm : ℝ, Filter.Tendsto (fun k ↦ (u k : Measure E).real (V m)) Filter.atTop (nhds fVm) :=
      fun m ↦ exists_tendsto_measureReal_of_cauchySeq hu (hV_open m).measurableSet (hV_upper m)
    choose fV hfV using hfV_spec
    have hμ_tendsto : Filter.Tendsto (fun m ↦ (μStar : Measure E).real (V m))
        Filter.atTop (nhds ((μStar : Measure E).real U)) := by
      have hlim_enn := tendsto_measure_iInter_atTop
        (fun m ↦ (hV_open m).measurableSet.nullMeasurableSet) hV_anti
        ⟨0, measure_ne_top (μStar : Measure E) (V 0)⟩
      rw [hV_inter] at hlim_enn
      exact (ENNReal.tendsto_toReal (measure_ne_top _ U)).comp hlim_enn
    have hfV_tendsto : Filter.Tendsto fV Filter.atTop (nhds fU) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε / 6) (by linarith)
      have huk_tendsto : Filter.Tendsto (fun m ↦ (u N : Measure E).real (V m))
          Filter.atTop (nhds ((u N : Measure E).real U)) := by
        have hlim_enn := tendsto_measure_iInter_atTop
          (fun m ↦ (hV_open m).measurableSet.nullMeasurableSet) hV_anti
          ⟨0, measure_ne_top (u N : Measure E) (V 0)⟩
        rw [hV_inter] at hlim_enn
        exact (ENNReal.tendsto_toReal (measure_ne_top _ U)).comp hlim_enn
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 huk_tendsto (ε / 4) (by linarith)
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      have hunif : ∀ (W : Set E) (hWm : MeasurableSet W) (hWu : IsUpperSet W) (fW : ℝ),
          Filter.Tendsto (fun k ↦ (u k : Measure E).real W) Filter.atTop (nhds fW) →
          |(u N : Measure E).real W - fW| ≤ ε / 3 := by
        intro W hWm hWu fW hfW
        refine le_of_tendsto ((tendsto_const_nhds.sub hfW).abs) ?_
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (u N) (u n) hWm hWu
        have h2 := kolmogorovOrderDist_le_two_mul_totalOrderedVariation (u N) (u n)
        have h3 := hN N n le_rfl hn
        linarith
      have h_m := hunif (V m) (hV_open m).measurableSet (hV_upper m) (fV m) (hfV m)
      have h_u := hunif U hUc.measurableSet hUu fU hfU
      have h_diff : |(u N : Measure E).real (V m) - (u N : Measure E).real U| < ε / 4 := by
        simpa only [Real.dist_eq] using hM m hm
      have htri1 : |fV m - (u N : Measure E).real U| ≤
          |(u N : Measure E).real (V m) - fV m| +
            |(u N : Measure E).real (V m) - (u N : Measure E).real U| :=
        calc |fV m - (u N : Measure E).real U|
            = |(fV m - (u N : Measure E).real (V m)) +
                ((u N : Measure E).real (V m) - (u N : Measure E).real U)| := by ring_nf
          _ ≤ |fV m - (u N : Measure E).real (V m)| +
                |(u N : Measure E).real (V m) - (u N : Measure E).real U| := abs_add_le _ _
          _ = |(u N : Measure E).real (V m) - fV m| +
                |(u N : Measure E).real (V m) - (u N : Measure E).real U| := by
              rw [abs_sub_comm (fV m)]
      have htri2 : |fV m - fU| ≤
          |fV m - (u N : Measure E).real U| + |(u N : Measure E).real U - fU| :=
        calc |fV m - fU|
            = |(fV m - (u N : Measure E).real U) + ((u N : Measure E).real U - fU)| := by ring_nf
          _ ≤ |fV m - (u N : Measure E).real U| + |(u N : Measure E).real U - fU| :=
              abs_add_le _ _
      linarith
    exact le_of_tendsto_of_tendsto hμ_tendsto hfV_tendsto
      (Eventually.of_forall fun m ↦ portmanteau_open_measureReal_le hφ hlim (hV_open m) (hfV m))

/-- **Sequential Cauchy completeness of `totalOrderedVariation`** (Kamihigashi and Stachurski,
2019, Lemma 4.1). On a compact metrizable order-closed poset, every Cauchy sequence in
`totalOrderedVariation` converges in `totalOrderedVariation` to a probability measure `μStar`. -/
theorem tendsto_of_cauchySeq_totalOrderedVariation {u : ℕ → ProbabilityMeasure E}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      totalOrderedVariation (u m) (u n) < ε) :
    ∃ μStar : ProbabilityMeasure E,
      Filter.Tendsto (fun k ↦ totalOrderedVariation (u k) μStar) Filter.atTop (nhds 0) := by
  obtain ⟨μStar, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (u k))
  refine ⟨μStar, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 4) (by linarith)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (totalOrderedVariation_nonneg (u k) μStar)]
  have hbound : ∀ (I : Set E) (hIm : MeasurableSet I) (hIu : IsUpperSet I),
      |(u k : Measure E).real I - (μStar : Measure E).real I| ≤ ε / 3 := by
    intro I hIm hIu
    obtain ⟨fI, hfI⟩ := exists_tendsto_measureReal_of_cauchySeq hu hIm hIu
    have hμ_le_fI : (μStar : Measure E).real I ≤ fI := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨K, hKI, hKc, hK_meas⟩ := hIm.exists_isCompact_lt_add
        (measure_ne_top (μStar : Measure E) I) (ENNReal.ofReal_pos.2 hδ).ne'
      let U : Set E := Prod.snd '' ((K ×ˢ univ) ∩ {z : E × E | z.1 ≤ z.2})
      have hU_closed : IsClosed U :=
        (((hKc.isClosed.prod isClosed_univ).inter isClosed_le_prod).isCompact.image
          continuous_snd).isClosed
      have hU_upper : IsUpperSet U := by
        rintro y₁ y₂ hy ⟨⟨x, y'⟩, ⟨⟨hxK, _⟩, hxy⟩, rfl⟩
        exact ⟨(x, y₂), ⟨⟨hxK, mem_univ y₂⟩, hxy.trans hy⟩, rfl⟩
      have hK_sub_U : K ⊆ U := fun x hx ↦ ⟨(x, x), ⟨⟨hx, mem_univ x⟩, le_rfl⟩, rfl⟩
      have hU_sub_I : U ⊆ I := by
        rintro _ ⟨⟨x, y⟩, ⟨⟨hxK, _⟩, hxy⟩, rfl⟩
        exact hIu hxy (hKI hxK)
      obtain ⟨fU, hfU⟩ :=
        exists_tendsto_measureReal_of_cauchySeq hu hU_closed.measurableSet hU_upper
      have hfU_le_fI : fU ≤ fI :=
        le_of_tendsto_of_tendsto hfU hfI (Eventually.of_forall fun n ↦
          measureReal_mono hU_sub_I (measure_ne_top (u n : Measure E) I))
      have hμ_lt : (μStar : Measure E).real I ≤ (μStar : Measure E).real K + δ := by
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨measure_ne_top (μStar : Measure E) K, ENNReal.ofReal_ne_top⟩)
          hK_meas.le
        rw [ENNReal.toReal_add (measure_ne_top (μStar : Measure E) K) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at hto
        exact hto
      have hμK_le_U : (μStar : Measure E).real K ≤ (μStar : Measure E).real U :=
        measureReal_mono hK_sub_U (measure_ne_top (μStar : Measure E) U)
      have hU_le := closed_upperSet_measureReal_le_lim hφ hu hlim hU_closed hU_upper hfU
      linarith
    have huk_le_μ : (u k : Measure E).real I ≤ (μStar : Measure E).real I + ε / 4 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨K, hKI, hKc, hK_meas⟩ := hIm.exists_isCompact_lt_add
        (measure_ne_top (u k : Measure E) I) (ENNReal.ofReal_pos.2 hδ).ne'
      let U : Set E := Prod.snd '' ((K ×ˢ univ) ∩ {z : E × E | z.1 ≤ z.2})
      have hU_closed : IsClosed U :=
        (((hKc.isClosed.prod isClosed_univ).inter isClosed_le_prod).isCompact.image
          continuous_snd).isClosed
      have hU_upper : IsUpperSet U := by
        rintro y₁ y₂ hy ⟨⟨x, y'⟩, ⟨⟨hxK, _⟩, hxy⟩, rfl⟩
        exact ⟨(x, y₂), ⟨⟨hxK, mem_univ y₂⟩, hxy.trans hy⟩, rfl⟩
      have hK_sub_U : K ⊆ U := fun x hx ↦ ⟨(x, x), ⟨⟨hx, mem_univ x⟩, le_rfl⟩, rfl⟩
      have hU_sub_I : U ⊆ I := by
        rintro _ ⟨⟨x, y⟩, ⟨⟨hxK, _⟩, hxy⟩, rfl⟩
        exact hIu hxy (hKI hxK)
      obtain ⟨fU, hfU⟩ :=
        exists_tendsto_measureReal_of_cauchySeq hu hU_closed.measurableSet hU_upper
      have huk_lt : (u k : Measure E).real I ≤ (u k : Measure E).real K + δ := by
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨measure_ne_top (u k : Measure E) K, ENNReal.ofReal_ne_top⟩)
          hK_meas.le
        rw [ENNReal.toReal_add (measure_ne_top (u k : Measure E) K) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at hto
        exact hto
      have hukK_le_U : (u k : Measure E).real K ≤ (u k : Measure E).real U :=
        measureReal_mono hK_sub_U (measure_ne_top (u k : Measure E) U)
      have huk_fU : |(u k : Measure E).real U - fU| ≤ ε / 4 := by
        refine le_of_tendsto ((tendsto_const_nhds.sub hfU).abs) ?_
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (u k) (u n)
          hU_closed.measurableSet hU_upper
        have h2 := kolmogorovOrderDist_le_two_mul_totalOrderedVariation (u k) (u n)
        have h3 := hN k n hk hn
        linarith
      have hfU_le_μU : fU ≤ (μStar : Measure E).real U :=
        portmanteau_closed_lim_le hφ hlim hU_closed hfU
      have hμU_le_I : (μStar : Measure E).real U ≤ (μStar : Measure E).real I :=
        measureReal_mono hU_sub_I (measure_ne_top (μStar : Measure E) I)
      have hukU_le : (u k : Measure E).real U ≤ fU + ε / 4 := by
        linarith [(abs_le.1 huk_fU).2]
      linarith
    have huk_fI : |(u k : Measure E).real I - fI| ≤ ε / 4 := by
      refine le_of_tendsto ((tendsto_const_nhds.sub hfI).abs) ?_
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (u k) (u n) hIm hIu
      have h2 := kolmogorovOrderDist_le_two_mul_totalOrderedVariation (u k) (u n)
      have h3 := hN k n hk hn
      linarith
    have hμ_le_uk : (μStar : Measure E).real I ≤ (u k : Measure E).real I + ε / 4 := by
      linarith [(abs_le.1 huk_fI).1]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hkol : kolmogorovOrderDist (u k) μStar ≤ 2 * (ε / 3) := by
    rw [kolmogorovOrderDist_def]
    have hsup : sSup (absUpperDiffSet (u k) μStar) ≤ ε / 3 :=
      csSup_le (absUpperDiffSet_nonempty (u k) μStar) fun _ ⟨I, hIm, hIu, hr⟩ ↦
        hr ▸ hbound I hIm hIu
    change 2 * sSup (absUpperDiffSet (u k) μStar) ≤ 2 * (ε / 3)
    linarith
  have hle_kol := totalOrderedVariation_le_kolmogorovOrderDist (u k) μStar
  linarith

end CompactPoset

/-! ### Multi-Step Contraction and Unique Stationary Distribution -/

section Contraction

/-- Evaluates a Markov kernel `κ` at `x : E` as a `ProbabilityMeasure F`. -/
def kernelEval {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (κ : Kernel E F) [IsMarkovKernel κ] (x : E) : ProbabilityMeasure F :=
  ⟨κ x, inferInstance⟩

/-- Underlying measure of `kernelEval κ x`. -/
@[simp]
theorem coe_kernelEval {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (κ : Kernel E F) [IsMarkovKernel κ] (x : E) :
    (kernelEval κ x : Measure F) = κ x := by
  simp [kernelEval]

/-- Pushes a probability measure `μ` forward along a Markov kernel `κ` as a
`ProbabilityMeasure F`. -/
def kernelPushforward {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (κ : Kernel E F) [IsMarkovKernel κ] (μ : ProbabilityMeasure E) : ProbabilityMeasure F :=
  ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩

/-- Underlying measure of `kernelPushforward κ μ`. -/
@[simp]
theorem coe_kernelPushforward {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (κ : Kernel E F) [IsMarkovKernel κ] (μ : ProbabilityMeasure E) :
    (kernelPushforward κ μ : Measure F) = κ ∘ₘ (μ : Measure E) := by
  simp [kernelPushforward]

private lemma kernelPushforward_pow_add {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (m n : ℕ) (μ : ProbabilityMeasure E) :
    kernelPushforward (κ ^ (m + n)) μ =
      kernelPushforward (κ ^ m) (kernelPushforward (κ ^ n) μ) := by
  ext s _
  simp only [coe_kernelPushforward, pow_add]
  have hbind : ((κ ^ m * κ ^ n : Kernel E E) ∘ₘ (μ : Measure E)) =
      ((κ ^ m : Kernel E E) ∘ₘ ((κ ^ n : Kernel E E) ∘ₘ (μ : Measure E))) :=
    (Measure.bind_bind (Kernel.aemeasurable _) (Kernel.aemeasurable _)).symm
  exact congrFun (congrArg DFunLike.coe hbind) s

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [PartialOrder E] [OrderClosedTopology E]

private lemma upperSet_sub_pow_comp_le {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {n : ℕ} {ε : ℝ}
    (hminor : ∀ x x' : E, ε ≤ orderedAffinity ⟨(κ ^ n) x, inferInstance⟩
      ⟨(κ ^ n) x', inferInstance⟩)
    (μ ν : ProbabilityMeasure E) {I : Set E}
    (hI_meas : MeasurableSet I) (hI_upper : IsUpperSet I) :
    ((κ ^ n : Kernel E E) ∘ₘ (μ : Measure E)).real I -
      ((κ ^ n : Kernel E E) ∘ₘ (ν : Measure E)).real I ≤
        (1 - ε) * (1 - orderedAffinity μ ν) := by
  let P : Kernel E E := κ ^ n
  let h : E → ℝ := fun x ↦ (P x).real I
  have hh_meas : Measurable h := (P.measurable_coe hI_meas).ennreal_toReal
  have hh_mono : Monotone h := fun _ _ hxy ↦
    ENNReal.toReal_mono (measure_ne_top (P _) I)
      ((hκ.pow n).measure_upperSet_mono hI_meas hI_upper hxy)
  have hh_nn : ∀ x, 0 ≤ h x := fun _ ↦ measureReal_nonneg
  have hh_le1 : ∀ x, h x ≤ 1 := fun x ↦ by
    simpa only [probReal_univ] using measureReal_mono (subset_univ I) (measure_ne_top (P x) univ)
  have hh_diff : ∀ x x' : E, h x - h x' ≤ 1 - ε := fun x x' ↦ by
    have h1 := orderedAffinity_le_one_sub_measureReal_upperSet
      ⟨P x, inferInstance⟩ ⟨P x', inferInstance⟩ hI_meas hI_upper
    have h2 := hminor x x'
    dsimp only [ProbabilityMeasure.coe_mk] at h1
    change ε ≤ orderedAffinity ⟨P x, inferInstance⟩ ⟨P x', inferInstance⟩ at h2
    change (P x).real I - (P x').real I ≤ 1 - ε
    linarith
  have hcomp_eq : ∀ m : Measure E, [IsFiniteMeasure m] →
      (P ∘ₘ m).real I = ∫ x, h x ∂m := fun m _ ↦ by
    rw [measureReal_def, Measure.bind_apply hI_meas P.aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nn) hh_meas.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top (P x) I)).symm
  have hh_int : ∀ m : Measure E, [IsFiniteMeasure m] → Integrable h m := fun m _ ↦
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hh_nn x)]; exact hh_le1 x)
  have hpair_int : ∀ m₁ m₂ : Measure E, [IsFiniteMeasure m₁] → [IsFiniteMeasure m₂] →
      m₁.real univ * ∫ x, h x ∂m₂ - m₂.real univ * ∫ x, h x ∂m₁ ≤
        (1 - ε) * (m₁.real univ * m₂.real univ) := by
    intro m₁ m₂ _ _
    have hpt : ∀ x' : E, ∫ x, h x ∂m₂ ≤ m₂.real univ * (h x' + (1 - ε)) := fun x' ↦ by
      calc ∫ x, h x ∂m₂
          ≤ ∫ _, (h x' + (1 - ε)) ∂m₂ :=
            integral_mono (hh_int m₂) (integrable_const _) fun x ↦ by linarith [hh_diff x x']
        _ = m₂.real univ * (h x' + (1 - ε)) := by simp [smul_eq_mul]
    have houter : ∫ x', (∫ x, h x ∂m₂) ∂m₁ ≤
        ∫ x', (m₂.real univ * (h x' + (1 - ε))) ∂m₁ :=
      integral_mono (integrable_const _)
        (((hh_int m₁).add (integrable_const _)).const_mul (m₂.real univ)) hpt
    rw [integral_const, smul_eq_mul, integral_const_mul,
      integral_add (hh_int m₁) (integrable_const _), integral_const, smul_eq_mul] at houter
    linarith
  set α : ℝ := orderedAffinity μ ν
  have hα_nn : 0 ≤ α := orderedAffinity_nonneg μ ν
  have hα_le1 : α ≤ 1 := orderedAffinity_le_one μ ν
  obtain ⟨μ₁, ν₁, hμ₁, hν₁, hμ₁_univ, hν₁_univ, hdom⟩ :=
    isPartiallyDominatedAt_iff.1 (isPartiallyDominatedAt_orderedAffinity μ ν)
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by rw [hν₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hdom_int : ∫ x, h x ∂μ₁ ≤ ∫ x, h x ∂ν₁ :=
    hdom.integral_le_of_monotone hh_mono hh_meas (hh_int μ₁) (hh_int ν₁)
  rcases eq_or_lt_of_le hα_le1 with hα1 | hα_lt1
  · have hα1' : orderedAffinity μ ν = 1 := hα1
    have hμ₁_eq : μ₁ = (μ : Measure E) := by
      refine le_antisymm hμ₁ (Measure.le_iff.2 fun s hs ↦ ?_)
      have hsum : (μ : Measure E) s + μ₁ sᶜ ≤ μ₁ s + μ₁ sᶜ :=
        calc (μ : Measure E) s + μ₁ sᶜ ≤ (μ : Measure E) s + (μ : Measure E) sᶜ :=
              add_le_add_right (hμ₁ sᶜ) _
          _ = (μ : Measure E) univ := measure_add_measure_compl hs
          _ = μ₁ univ := by rw [measure_univ, hμ₁_univ, hα1', ENNReal.ofReal_one]
          _ = μ₁ s + μ₁ sᶜ := (measure_add_measure_compl hs).symm
      exact (ENNReal.add_le_add_iff_right (measure_ne_top μ₁ sᶜ)).1 hsum
    have hν₁_eq : ν₁ = (ν : Measure E) := by
      refine le_antisymm hν₁ (Measure.le_iff.2 fun s hs ↦ ?_)
      have hsum : (ν : Measure E) s + ν₁ sᶜ ≤ ν₁ s + ν₁ sᶜ :=
        calc (ν : Measure E) s + ν₁ sᶜ ≤ (ν : Measure E) s + (ν : Measure E) sᶜ :=
              add_le_add_right (hν₁ sᶜ) _
          _ = (ν : Measure E) univ := measure_add_measure_compl hs
          _ = ν₁ univ := by rw [measure_univ, hν₁_univ, hα1', ENNReal.ofReal_one]
          _ = ν₁ s + ν₁ sᶜ := (measure_add_measure_compl hs).symm
      exact (ENNReal.add_le_add_iff_right (measure_ne_top ν₁ sᶜ)).1 hsum
    change (P ∘ₘ (μ : Measure E)).real I - (P ∘ₘ (ν : Measure E)).real I ≤ (1 - ε) * (1 - α)
    rw [hcomp_eq (μ : Measure E), hcomp_eq (ν : Measure E), ← hμ₁_eq, ← hν₁_eq, hα1]
    linarith
  · let μ₂ : Measure E := (μ : Measure E) - μ₁
    let ν₂ : Measure E := (ν : Measure E) - ν₁
    have hμ₂_fin : IsFiniteMeasure μ₂ :=
      ⟨lt_of_le_of_lt (Measure.sub_le (s := univ)) (measure_lt_top _ _)⟩
    have hν₂_fin : IsFiniteMeasure ν₂ :=
      ⟨lt_of_le_of_lt (Measure.sub_le (s := univ)) (measure_lt_top _ _)⟩
    have hμ_split : μ₁ + μ₂ = (μ : Measure E) := by
      refine Measure.ext fun s hs ↦ ?_
      dsimp only [μ₂]
      rw [add_apply, Measure.sub_apply hs hμ₁]
      exact add_tsub_cancel_of_le (hμ₁ s)
    have hν_split : ν₁ + ν₂ = (ν : Measure E) := by
      refine Measure.ext fun s hs ↦ ?_
      dsimp only [ν₂]
      rw [add_apply, Measure.sub_apply hs hν₁]
      exact add_tsub_cancel_of_le (hν₁ s)
    have hμ₂_real : μ₂.real univ = 1 - α := by
      rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hμ₁,
        ENNReal.toReal_sub_of_le (hμ₁ univ) (measure_ne_top (μ : Measure E) univ),
        ← measureReal_def, probReal_univ, hμ₁_univ, ENNReal.toReal_ofReal hα_nn]
    have hν₂_real : ν₂.real univ = 1 - α := by
      rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hν₁,
        ENNReal.toReal_sub_of_le (hν₁ univ) (measure_ne_top (ν : Measure E) univ),
        ← measureReal_def, probReal_univ, hν₁_univ, ENNReal.toReal_ofReal hα_nn]
    have hint_μ : ∫ x, h x ∂(μ : Measure E) = ∫ x, h x ∂μ₁ + ∫ x, h x ∂μ₂ := by
      rw [← hμ_split]
      exact integral_add_measure (hh_int μ₁) (hh_int μ₂)
    have hint_ν : ∫ x, h x ∂(ν : Measure E) = ∫ x, h x ∂ν₁ + ∫ x, h x ∂ν₂ := by
      rw [← hν_split]
      exact integral_add_measure (hh_int ν₁) (hh_int ν₂)
    have hpair := hpair_int ν₂ μ₂
    rw [hμ₂_real, hν₂_real] at hpair
    have hpos : 0 < 1 - α := by linarith
    have hmul : (1 - α) * (∫ x, h x ∂μ₂ - ∫ x, h x ∂ν₂) ≤
        (1 - α) * ((1 - ε) * (1 - α)) := by linarith
    have hdiff2 : ∫ x, h x ∂μ₂ - ∫ x, h x ∂ν₂ ≤ (1 - ε) * (1 - α) :=
      le_of_mul_le_mul_left hmul hpos
    change (P ∘ₘ (μ : Measure E)).real I - (P ∘ₘ (ν : Measure E)).real I ≤ (1 - ε) * (1 - α)
    rw [hcomp_eq (μ : Measure E), hcomp_eq (ν : Measure E), hint_μ, hint_ν]
    linarith

/-- **`n`-step contraction in `totalOrderedVariation`** (Kamihigashi and Stachurski, 2019,
Section 5). If a stochastically monotone Markov kernel `κ` on a compact metrizable order-closed
poset satisfies `ε ≤ orderedAffinity ((κ ^ n) x) ((κ ^ n) x')` uniformly for all `x, x'`, then
pushing forward along `κ ^ n` contracts `totalOrderedVariation` by a factor of `1 - ε`. -/
theorem totalOrderedVariation_pow_comp_le {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {n : ℕ} {ε : ℝ}
    (hminor : ∀ x x' : E, ε ≤ orderedAffinity ⟨(κ ^ n) x, inferInstance⟩
      ⟨(κ ^ n) x', inferInstance⟩)
    (μ ν : ProbabilityMeasure E) :
    totalOrderedVariation ⟨(κ ^ n : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩
      ⟨(κ ^ n : Kernel E E) ∘ₘ (ν : Measure E), inferInstance⟩ ≤
        (1 - ε) * totalOrderedVariation μ ν := by
  let pμ : ProbabilityMeasure E := ⟨(κ ^ n : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩
  let pν : ProbabilityMeasure E := ⟨(κ ^ n : Kernel E E) ∘ₘ (ν : Measure E), inferInstance⟩
  have hsSup_le : ∀ a b : ProbabilityMeasure E,
      sSup (signedUpperDiffSet ⟨(κ ^ n : Kernel E E) ∘ₘ (a : Measure E), inferInstance⟩
        ⟨(κ ^ n : Kernel E E) ∘ₘ (b : Measure E), inferInstance⟩) ≤
          (1 - ε) * (1 - orderedAffinity a b) := fun a b ↦ by
    refine csSup_le (signedUpperDiffSet_nonempty _ _) ?_
    rintro _ ⟨I, hIm, hIu, rfl⟩
    exact upperSet_sub_pow_comp_le hκ hminor a b hIm hIu
  change totalOrderedVariation pμ pν ≤ (1 - ε) * totalOrderedVariation μ ν
  rw [totalOrderedVariation_eq_sSup_add_sSup pμ pν, totalOrderedVariation_def μ ν]
  have h1 : sSup (signedUpperDiffSet pμ pν) ≤ (1 - ε) * (1 - orderedAffinity μ ν) := hsSup_le μ ν
  have h2 : sSup (signedUpperDiffSet pν pμ) ≤ (1 - ε) * (1 - orderedAffinity ν μ) := hsSup_le ν μ
  change sSup (signedUpperDiffSet pμ pν) + sSup (signedUpperDiffSet pν pμ) ≤
    (1 - ε) * (2 - orderedAffinity μ ν - orderedAffinity ν μ)
  linarith

/-- **`t`-step contraction in `totalOrderedVariation`**. Under the `n`-step minorization
condition of `totalOrderedVariation_pow_comp_le`, after `t` steps `totalOrderedVariation` decays
by `(1 - ε) ^ (t / n)`. -/
theorem totalOrderedVariation_pow_comp_le_div {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {n : ℕ} {ε : ℝ}
    (hminor : ∀ x x' : E, ε ≤ orderedAffinity ⟨(κ ^ n) x, inferInstance⟩
      ⟨(κ ^ n) x', inferInstance⟩)
    (μ ν : ProbabilityMeasure E) (t : ℕ) :
    totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩
      ⟨(κ ^ t : Kernel E E) ∘ₘ (ν : Measure E), inferInstance⟩ ≤
        (1 - ε) ^ (t / n) * totalOrderedVariation μ ν := by
  have h1mε_nn : 0 ≤ 1 - ε := by
    obtain ⟨x₀⟩ := μ.nonempty
    have hle1 : ε ≤ 1 := (hminor x₀ x₀).trans (orderedAffinity_le_one _ _)
    linarith
  have hmul_step : ∀ k : ℕ,
      totalOrderedVariation (kernelPushforward (κ ^ (n * k)) μ)
        (kernelPushforward (κ ^ (n * k)) ν) ≤
          (1 - ε) ^ k * totalOrderedVariation μ ν := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ m : ProbabilityMeasure E, kernelPushforward (κ ^ (n * 0)) m = m := fun m ↦ by
        ext s _
        simp [kernelPushforward, pow_zero, Kernel.one_def]
      rw [h0 μ, h0 ν, pow_zero, one_mul]
    | succ k ih =>
      have hrew : n * (k + 1) = n + n * k := by ring
      rw [hrew, kernelPushforward_pow_add κ n (n * k) μ,
        kernelPushforward_pow_add κ n (n * k) ν, pow_succ' (1 - ε) k]
      calc totalOrderedVariation (kernelPushforward (κ ^ n) (kernelPushforward (κ ^ (n * k)) μ))
            (kernelPushforward (κ ^ n) (kernelPushforward (κ ^ (n * k)) ν))
          ≤ (1 - ε) * totalOrderedVariation (kernelPushforward (κ ^ (n * k)) μ)
              (kernelPushforward (κ ^ (n * k)) ν) :=
            totalOrderedVariation_pow_comp_le hκ hminor _ _
        _ ≤ (1 - ε) * ((1 - ε) ^ k * totalOrderedVariation μ ν) :=
            mul_le_mul_of_nonneg_left ih h1mε_nn
        _ = (1 - ε) * (1 - ε) ^ k * totalOrderedVariation μ ν := by ring
  have hdiv : t = t % n + n * (t / n) := (Nat.mod_add_div t n).symm
  conv_lhs => rw [hdiv]
  change totalOrderedVariation (kernelPushforward (κ ^ (t % n + n * (t / n))) μ)
    (kernelPushforward (κ ^ (t % n + n * (t / n))) ν) ≤
      (1 - ε) ^ (t / n) * totalOrderedVariation μ ν
  rw [kernelPushforward_pow_add κ (t % n) (n * (t / n)) μ,
    kernelPushforward_pow_add κ (t % n) (n * (t / n)) ν]
  exact (totalOrderedVariation_comp_measure_le (hκ.pow (t % n)) _ _).trans (hmul_step (t / n))

private lemma subsingleton_of_orderedAffinity_dirac_pos {ε : ℝ} (hε : 0 < ε)
    (hminor : ∀ x x' : E, ε ≤ orderedAffinity (diracProba x) (diracProba x')) :
    Subsingleton E := by
  refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨δ, hδ, hpd⟩ := (orderedAffinity_pos_iff (diracProba x) (diracProba y)).1
      (hε.trans_le (hminor x y))
    obtain ⟨μ', ν', hμ', hν', hμ'_univ, _, hdom⟩ := isPartiallyDominatedAt_iff.1 hpd
    have hle_y : ENNReal.ofReal δ ≤ Measure.dirac y (Ici x) :=
      calc ENNReal.ofReal δ = μ' univ := hμ'_univ.symm
        _ = μ' (Ici x) + μ' (Ici x)ᶜ :=
            (measure_add_measure_compl isClosed_Ici.measurableSet).symm
        _ = μ' (Ici x) := by
            have hcompl_sub : (Ici x)ᶜ ⊆ ({x} : Set E)ᶜ := fun z hz hzx ↦
              hz (mem_Ici.2 (le_of_eq hzx.symm))
            have hzero : μ' (Ici x)ᶜ = 0 :=
              measure_mono_null hcompl_sub
                (le_antisymm ((hμ' {x}ᶜ).trans (by simp [diracProba])) zero_le)
            rw [hzero, add_zero]
        _ ≤ ν' (Ici x) := hdom.measure_upperSet_le isClosed_Ici.measurableSet (IsUpperSet.Ici x)
        _ ≤ Measure.dirac y (Ici x) := hν' (Ici x)
    by_contra hxy
    have hdir0 : Measure.dirac y (Ici x) = 0 := by
      rw [Measure.dirac_apply' y isClosed_Ici.measurableSet, indicator_of_notMem hxy]
    rw [hdir0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_y
    linarith
  · obtain ⟨δ, hδ, hpd⟩ := (orderedAffinity_pos_iff (diracProba y) (diracProba x)).1
      (hε.trans_le (hminor y x))
    obtain ⟨μ', ν', hμ', hν', hμ'_univ, _, hdom⟩ := isPartiallyDominatedAt_iff.1 hpd
    have hle_x : ENNReal.ofReal δ ≤ Measure.dirac x (Ici y) :=
      calc ENNReal.ofReal δ = μ' univ := hμ'_univ.symm
        _ = μ' (Ici y) + μ' (Ici y)ᶜ :=
            (measure_add_measure_compl isClosed_Ici.measurableSet).symm
        _ = μ' (Ici y) := by
            have hcompl_sub : (Ici y)ᶜ ⊆ ({y} : Set E)ᶜ := fun z hz hzy ↦
              hz (mem_Ici.2 (le_of_eq hzy.symm))
            have hzero : μ' (Ici y)ᶜ = 0 :=
              measure_mono_null hcompl_sub
                (le_antisymm ((hμ' {y}ᶜ).trans (by simp [diracProba])) zero_le)
            rw [hzero, add_zero]
        _ ≤ ν' (Ici y) := hdom.measure_upperSet_le isClosed_Ici.measurableSet (IsUpperSet.Ici y)
        _ ≤ Measure.dirac x (Ici y) := hν' (Ici y)
    by_contra hyx
    have hdir0 : Measure.dirac x (Ici y) = 0 := by
      rw [Measure.dirac_apply' x isClosed_Ici.measurableSet, indicator_of_notMem hyx]
    rw [hdir0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle_x
    linarith

/-- **Existence, uniqueness, and geometric ergodicity of the stationary distribution**
(Kamihigashi and Stachurski, 2019, Corollary 5.1). If `κ` is a stochastically monotone Markov
kernel on a nonempty compact metrizable order-closed poset satisfying
`ε ≤ orderedAffinity ((κ ^ n) x) ((κ ^ n) x')` for some `n : ℕ` and `ε > 0`, then `κ` admits a
unique invariant probability measure `μStar`, and `totalOrderedVariation ((κ ^ t) ∘ₘ μ) μStar`
decays at rate `(1 - ε) ^ (t / n)` for every initial probability measure `μ`. -/
theorem existsUnique_invariant_of_orderedAffinity_pos [Nonempty E]
    {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hminor : ∀ x x' : E, ε ≤ orderedAffinity ⟨(κ ^ n) x, inferInstance⟩
      ⟨(κ ^ n) x', inferInstance⟩) :
    ∃! μStar : ProbabilityMeasure E,
      κ.Invariant (μStar : Measure E) ∧
        ∀ (μ : ProbabilityMeasure E) (t : ℕ),
          totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩ μStar ≤
            (1 - ε) ^ (t / n) * totalOrderedVariation μ μStar := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hε_le1 : ε ≤ 1 := (hminor x₀ x₀).trans (orderedAffinity_le_one _ _)
  have h1mε_nn : 0 ≤ 1 - ε := by linarith
  have h1mε_lt1 : 1 - ε < 1 := by linarith
  have hrate_tendsto : ∀ (hn : 0 < n),
      Filter.Tendsto (fun t : ℕ ↦ (1 - ε) ^ (t / n)) Filter.atTop (nhds 0) := fun hn ↦
    (tendsto_pow_atTop_nhds_zero_of_lt_one h1mε_nn h1mε_lt1).comp
      (Nat.tendsto_div_const_atTop hn.ne')
  have hsubsing_proba : n = 0 → Subsingleton (ProbabilityMeasure E) := by
    rintro rfl
    have hsub : Subsingleton E := subsingleton_of_orderedAffinity_dirac_pos hε fun x x' ↦ by
      have hm := hminor x x'
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply] at hm
      exact hm
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    ext s _
    by_cases hx : x₀ ∈ s
    · have hsu : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀ ▸ hx
      rw [hsu, a.prop.measure_univ, b.prop.measure_univ]
    · have hse : s = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx (Subsingleton.elim x₀ y ▸ hy)
      rw [hse, measure_empty, measure_empty]
  let u : ℕ → ProbabilityMeasure E := fun t ↦ kernelPushforward (κ ^ t) (diracProba x₀)
  have hu_cauchy : ∀ δ > 0, ∃ N : ℕ, ∀ m k : ℕ, N ≤ m → N ≤ k →
      totalOrderedVariation (u m) (u k) < δ := by
    intro δ hδ
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have _ : Subsingleton (ProbabilityMeasure E) := hsubsing_proba rfl
      refine ⟨0, fun m k _ _ ↦ ?_⟩
      rw [Subsingleton.elim (u m) (u k), totalOrderedVariation_self]
      exact hδ
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
        ((hrate_tendsto hn_pos).const_mul (2 : ℝ)) δ hδ
      refine ⟨N, fun m k hm hk ↦ ?_⟩
      have hle_pair : ∀ a b : ℕ, N ≤ a → a ≤ b → totalOrderedVariation (u a) (u b) < δ := by
        intro a b ha hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        have hrew : u (a + d) = kernelPushforward (κ ^ a) (u d) :=
          kernelPushforward_pow_add κ a d (diracProba x₀)
        rw [hrew]
        have hstep := totalOrderedVariation_pow_comp_le_div hκ hminor (diracProba x₀) (u d) a
        have hle2 := totalOrderedVariation_le_two (diracProba x₀) (u d)
        have hnonneg : 0 ≤ (1 - ε) ^ (a / n) := pow_nonneg h1mε_nn _
        have hrate_a : 2 * (1 - ε) ^ (a / n) < δ := by
          have hdist := hN a ha
          rw [mul_zero, Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg zero_le_two hnonneg)] at hdist
          exact hdist
        calc totalOrderedVariation (kernelPushforward (κ ^ a) (diracProba x₀))
              (kernelPushforward (κ ^ a) (u d))
            ≤ (1 - ε) ^ (a / n) * totalOrderedVariation (diracProba x₀) (u d) := hstep
          _ ≤ (1 - ε) ^ (a / n) * 2 := mul_le_mul_of_nonneg_left hle2 hnonneg
          _ = 2 * (1 - ε) ^ (a / n) := by ring
          _ < δ := hrate_a
      rcases le_total m k with hmk | hkm
      · exact hle_pair m k hm hmk
      · rw [totalOrderedVariation_comm]
        exact hle_pair k m hk hkm
  obtain ⟨μStar, hμStar_lim⟩ := tendsto_of_cauchySeq_totalOrderedVariation hu_cauchy
  have hμStar_inv : κ.Invariant (μStar : Measure E) := by
    suffices h0 : totalOrderedVariation (kernelPushforward κ μStar) μStar = 0 by
      exact congrArg Subtype.val (eq_of_totalOrderedVariation_eq_zero h0)
    refine le_antisymm ?_ (totalOrderedVariation_nonneg _ _)
    have hbound_k : ∀ k : ℕ,
        totalOrderedVariation (kernelPushforward κ μStar) μStar ≤
          totalOrderedVariation (u k) μStar + totalOrderedVariation (u (k + 1)) μStar := by
      intro k
      have hu_succ : u (k + 1) = kernelPushforward κ (u k) := by
        have h1 : k + 1 = 1 + k := by ring
        simpa only [u, h1, pow_one] using kernelPushforward_pow_add κ 1 k (diracProba x₀)
      calc totalOrderedVariation (kernelPushforward κ μStar) μStar
          ≤ totalOrderedVariation (kernelPushforward κ μStar) (u (k + 1)) +
              totalOrderedVariation (u (k + 1)) μStar :=
            totalOrderedVariation_triangle _ _ _
        _ = totalOrderedVariation (kernelPushforward κ μStar) (kernelPushforward κ (u k)) +
              totalOrderedVariation (u (k + 1)) μStar := by rw [hu_succ]
        _ ≤ totalOrderedVariation μStar (u k) + totalOrderedVariation (u (k + 1)) μStar :=
            add_le_add (totalOrderedVariation_comp_measure_le hκ μStar (u k)) le_rfl
        _ = totalOrderedVariation (u k) μStar + totalOrderedVariation (u (k + 1)) μStar := by
            rw [totalOrderedVariation_comm]
    have hsum_tendsto : Filter.Tendsto
        (fun k ↦ totalOrderedVariation (u k) μStar + totalOrderedVariation (u (k + 1)) μStar)
        Filter.atTop (nhds 0) := by
      simpa only [add_zero, Function.comp_def] using
        hμStar_lim.add (hμStar_lim.comp (tendsto_add_atTop_nat 1))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tendsto (Eventually.of_forall hbound_k)
  have hμStar_rate : ∀ (μ : ProbabilityMeasure E) (t : ℕ),
      totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩ μStar ≤
        (1 - ε) ^ (t / n) * totalOrderedVariation μ μStar := by
    intro μ t
    have hfix : (⟨(κ ^ t : Kernel E E) ∘ₘ (μStar : Measure E), inferInstance⟩ :
        ProbabilityMeasure E) = μStar := Subtype.ext (hμStar_inv.pow_comp t)
    calc totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩ μStar
        = totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ : Measure E), inferInstance⟩
            ⟨(κ ^ t : Kernel E E) ∘ₘ (μStar : Measure E), inferInstance⟩ := by
          conv_lhs => rw [← hfix]
      _ ≤ (1 - ε) ^ (t / n) * totalOrderedVariation μ μStar :=
          totalOrderedVariation_pow_comp_le_div hκ hminor μ μStar t
  refine ⟨μStar, ⟨hμStar_inv, hμStar_rate⟩, fun μ' ⟨hμ'_inv, _⟩ ↦ ?_⟩
  refine eq_of_totalOrderedVariation_eq_zero (le_antisymm ?_ (totalOrderedVariation_nonneg _ _))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have _ : Subsingleton (ProbabilityMeasure E) := hsubsing_proba rfl
    rw [Subsingleton.elim μ' μStar, totalOrderedVariation_self]
  · have hbound_t : ∀ t : ℕ,
        totalOrderedVariation μ' μStar ≤
          (1 - ε) ^ (t / n) * totalOrderedVariation μ' μStar := fun t ↦ by
      have hfix' : (⟨(κ ^ t : Kernel E E) ∘ₘ (μ' : Measure E), inferInstance⟩ :
          ProbabilityMeasure E) = μ' := Subtype.ext (hμ'_inv.pow_comp t)
      calc totalOrderedVariation μ' μStar
          = totalOrderedVariation ⟨(κ ^ t : Kernel E E) ∘ₘ (μ' : Measure E), inferInstance⟩
              μStar := by
            conv_lhs => rw [← hfix']
        _ ≤ (1 - ε) ^ (t / n) * totalOrderedVariation μ' μStar := hμStar_rate μ' t
    have hlim_rhs : Filter.Tendsto
        (fun t : ℕ ↦ (1 - ε) ^ (t / n) * totalOrderedVariation μ' μStar)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (hrate_tendsto hn_pos).mul_const (totalOrderedVariation μ' μStar)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hbound_t)

end Contraction

/-! ### Concrete Witnesses on `Bool` -/

section BoolWitnesses

/-- On `Bool`, `totalOrderedVariation (diracProba false) (diracProba true) = 1`. -/
@[simp]
theorem totalOrderedVariation_diracProba_false_true :
    totalOrderedVariation (diracProba false) (diracProba true) = 1 := by
  rw [totalOrderedVariation_def, orderedAffinity_diracProba_false_true,
    orderedAffinity_diracProba_true_false]
  ring

/-- On `Bool`, `kolmogorovOrderDist (diracProba false) (diracProba true) = 2`, demonstrating
sharpness of `kolmogorovOrderDist μ ν ≤ 2 * totalOrderedVariation μ ν`. -/
@[simp]
theorem kolmogorovOrderDist_diracProba_false_true :
    kolmogorovOrderDist (diracProba false) (diracProba true) = 2 := by
  refine le_antisymm (kolmogorovOrderDist_le_two _ _) ?_
  have h2 : |(diracProba false : Measure Bool).real {true} -
      (diracProba true : Measure Bool).real {true}| ≤
        kolmogorovOrderDist (diracProba false) (diracProba true) / 2 :=
    abs_measureReal_upperSet_sub_le_kolmogorovOrderDist (diracProba false) (diracProba true)
      MeasurableSet.of_discrete fun x y hxy hx ↦
        mem_singleton_iff.2 (top_le_iff.1 (by rw [mem_singleton_iff.1 hx] at hxy; exact hxy))
  have hfalse : (diracProba false : Measure Bool).real {true} = 0 := by
    simp [diracProba, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have htrue : (diracProba true : Measure Bool).real {true} = 1 := by
    simp [diracProba, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [hfalse, htrue] at h2
  norm_num at h2
  linarith

end BoolWitnesses

end ProbabilityTheory
