module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.NumberTheory.Analytic.LogarithmicMeasure

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Logarithmic Measure, Finite Logarithmic Measure, and Zero Logarithmic Density

Foundational theory of logarithmic outer measure and zero logarithmic density on `[1, ∞)` for
non-measurable sets `E : Set ℝ` in Nevanlinna theory, factored onto the canonical
`MeasureTheory.logMeasure` and predicate `MeasureTheory.HasFiniteLogMeasure`:

1. **Logarithmic measure** (`logMeasure`): defined as
   `MeasureTheory.logMeasure E + ∫⁻ t in E ∩ Ico 1 2, ENNReal.ofReal t⁻¹`
   (matching `∫⁻ t in E ∩ Ici 1, ENNReal.ofReal t⁻¹` without requiring `MeasurableSet E`), with
   monotonicity, finite and countable subadditivity, exact interval evaluation `logMeasure_Icc_eq`
   (`log R` on `[1, R]`), finiteness on `[1, R]`, and simultaneous Borel hull
   (`exists_measurable_superset_volume_and_logMeasure`,
   `exists_measurable_superset_nullMeasurable_volume_and_logMeasure`).
2. **Finite logarithmic measure** (`HasFiniteLogMeasure`): alias for
   `MeasureTheory.HasFiniteLogMeasure`, equivalent to `logMeasure E < ⊤`, closed under subsets and
   finite unions, holding for sets of finite Lebesgue measure, with tail vanishing on `E ∩ Ici K`
   and countable diagonalization (`exists_hasFiniteLogMeasure_diagonal`).
3. **Zero logarithmic density** (`HasZeroLogDensity`):
   `(logMeasure (E ∩ Icc 1 R)).toReal / Real.log R → 0` as `R → +∞`, proved equivalent to
   `HasZeroUpperDensity (Real.exp ⁻¹' E)`
   (`hasZeroLogDensity_iff_hasZeroUpperDensity_preimage_exp`),
   closed under subsets and finite unions, implied by `HasFiniteLogMeasure` and
   `HasZeroUpperDensity`, implying `HasZeroUpperDensity` from `HasFiniteLogMeasure`, admitting
   arbitrarily large complement points (`HasZeroLogDensity.frequently_notMem`), failing on `univ`,
   closed under countable diagonalization (`exists_hasZeroLogDensity_diagonal`), and extending to
   `IsSmallError` exceptional sets (`exists_hasZeroLogDensity_of_isSmallError`).

## Main declarations

* `ValueDistribution.logMeasure`, `ValueDistribution.logMeasure_def`,
  `ValueDistribution.logMeasure_empty`, `ValueDistribution.logMeasure_mono`,
  `ValueDistribution.logMeasure_union_le`, `ValueDistribution.logMeasure_biUnion_finset_le`,
  `ValueDistribution.logMeasure_iUnion_le`, `ValueDistribution.logMeasure_Icc_eq`,
  `ValueDistribution.logMeasure_inter_Icc_le`, `ValueDistribution.logMeasure_inter_Icc_lt_top`,
  `ValueDistribution.logMeasure_inter_Icc_ne_top`,
  `ValueDistribution.exists_measurable_superset_volume_and_logMeasure`,
  `ValueDistribution.exists_measurable_superset_nullMeasurable_volume_and_logMeasure`
* `ValueDistribution.HasFiniteLogMeasure`, `ValueDistribution.hasFiniteLogMeasure_def`,
  `ValueDistribution.hasFiniteLogMeasure_iff_ne_top`,
  `ValueDistribution.hasFiniteLogMeasure_empty`, `ValueDistribution.hasFiniteLogMeasure_subset`,
  `ValueDistribution.hasFiniteLogMeasure_union`,
  `ValueDistribution.hasFiniteLogMeasure_biUnion_finset`,
  `ValueDistribution.hasFiniteLogMeasure_of_measure_ne_top`,
  `ValueDistribution.not_hasFiniteLogMeasure_Ici`,
  `ValueDistribution.HasFiniteLogMeasure.tendsto_logMeasure_inter_Ici`,
  `ValueDistribution.exists_hasFiniteLogMeasure_diagonal`
* `ValueDistribution.HasZeroLogDensity`, `ValueDistribution.hasZeroLogDensity_def`,
  `ValueDistribution.hasZeroLogDensity_iff_hasZeroUpperDensity_preimage_exp`,
  `ValueDistribution.hasZeroLogDensity_empty`, `ValueDistribution.hasZeroLogDensity_subset`,
  `ValueDistribution.hasZeroLogDensity_union`,
  `ValueDistribution.hasZeroLogDensity_biUnion_finset`,
  `ValueDistribution.hasZeroLogDensity_of_measure_ne_top`,
  `ValueDistribution.HasFiniteLogMeasure.hasZeroLogDensity`,
  `ValueDistribution.HasFiniteLogMeasure.hasZeroUpperDensity`,
  `ValueDistribution.HasZeroUpperDensity.hasZeroLogDensity`,
  `ValueDistribution.HasZeroLogDensity.frequently_notMem`,
  `ValueDistribution.not_hasZeroLogDensity_univ`,
  `ValueDistribution.exists_hasZeroLogDensity_diagonal`,
  `ValueDistribution.exists_hasZeroLogDensity_of_isSmallError`

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *A note on Hayman's conjecture*, arXiv:2003.08846 (2020)
  (source licensed under CC0 1.0).
-/

public section

open Filter Real Set Topology
open MeasureTheory hiding logMeasure HasFiniteLogMeasure hasFiniteLogMeasure_def
  hasFiniteLogMeasure_empty not_hasFiniteLogMeasure_Ici
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Logarithmic Measure on `[1, ∞)` -/

section LogMeasure

/-- Logarithmic outer measure `∫⁻ t in E ∩ Ici 1, ENNReal.ofReal t⁻¹` of `E : Set ℝ`,
factored onto `MeasureTheory.logMeasure`. -/
noncomputable def logMeasure (E : Set ℝ) : ℝ≥0∞ :=
  MeasureTheory.logMeasure E + ∫⁻ t in E ∩ Ico 1 2, ENNReal.ofReal t⁻¹

/-- Definitional formula for `ValueDistribution.logMeasure`. -/
theorem logMeasure_def (E : Set ℝ) :
    logMeasure E = ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal t⁻¹ := by
  have hdisj : Disjoint (Ici (2 : ℝ)) (Ico 1 2) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_le_of_gt hx2.2 hx1
  have hunion : Ici (1 : ℝ) = Ici 2 ∪ Ico 1 2 := by
    ext x; simp only [mem_Ici, mem_union, mem_Ico]
    exact ⟨fun h ↦ (le_or_gt 2 x).imp id (fun hlt ↦ ⟨h, hlt⟩),
      fun h ↦ h.elim (fun h2 ↦ (by linarith : (1 : ℝ) ≤ 2).trans h2) And.left⟩
  have hmeas : volume.restrict (E ∩ Ici (1 : ℝ)) =
      volume.restrict (E ∩ Ici 2) + volume.restrict (E ∩ Ico 1 2) := by
    rw [inter_comm E (Ici 1), inter_comm E (Ici 2), inter_comm E (Ico 1 2),
      ← Measure.restrict_restrict measurableSet_Ici,
      ← Measure.restrict_restrict measurableSet_Ici,
      ← Measure.restrict_restrict measurableSet_Ico,
      hunion, Measure.restrict_union hdisj measurableSet_Ico]
  have hmt : MeasureTheory.logMeasure E = ∫⁻ t in E ∩ Ici 2, ENNReal.ofReal t⁻¹ := by
    rw [MeasureTheory.logMeasure_def, MeasureTheory.withDensity_apply',
      Measure.restrict_restrict' measurableSet_Ici]
  rw [logMeasure, hmt, hmeas, lintegral_add_measure]

/-- The empty set has logarithmic measure `0`. -/
@[simp]
theorem logMeasure_empty : logMeasure (∅ : Set ℝ) = 0 := by
  simp [logMeasure_def]

/-- Monotonicity of `ValueDistribution.logMeasure` under arbitrary set inclusion. -/
theorem logMeasure_mono {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) : logMeasure E₁ ≤ logMeasure E₂ := by
  rw [logMeasure_def, logMeasure_def]
  exact lintegral_mono' (Measure.restrict_mono (inter_subset_inter_left (Ici 1) h) le_rfl) le_rfl

/-- Finite subadditivity of `ValueDistribution.logMeasure` for arbitrary sets. -/
theorem logMeasure_union_le (E₁ E₂ : Set ℝ) :
    logMeasure (E₁ ∪ E₂) ≤ logMeasure E₁ + logMeasure E₂ := by
  simp_rw [logMeasure_def]
  rw [union_inter_distrib_right]
  refine (lintegral_mono'
    (Measure.restrict_union_le (E₁ ∩ Ici 1) (E₂ ∩ Ici 1)) le_rfl).trans_eq ?_
  exact lintegral_add_measure _ _ _

/-- Finite indexed union bound for `ValueDistribution.logMeasure`. -/
theorem logMeasure_biUnion_finset_le {ι : Type*} (s : Finset ι) (E : ι → Set ℝ) :
    logMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, logMeasure (E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
    exact (logMeasure_union_le _ _).trans (add_le_add le_rfl ih)

private lemma measure_restrict_iUnion_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) (s : ι → Set α) :
    μ.restrict (⋃ i, s i) ≤ Measure.sum fun i ↦ μ.restrict (s i) :=
  Measure.le_iff.mpr fun t ht ↦ by
    simpa [Measure.restrict_apply ht, inter_iUnion, Measure.sum_apply _ ht] using
      measure_iUnion_le fun i ↦ t ∩ s i

/-- Countable subadditivity of `ValueDistribution.logMeasure` without measurability hypotheses. -/
theorem logMeasure_iUnion_le {ι : Type*} [Countable ι] (E : ι → Set ℝ) :
    logMeasure (⋃ i, E i) ≤ ∑' i, logMeasure (E i) := by
  simp_rw [logMeasure_def]
  rw [iUnion_inter]
  refine (lintegral_mono' (measure_restrict_iUnion_le volume fun i ↦ E i ∩ Ici 1) le_rfl).trans_eq
    ?_
  exact lintegral_sum_measure _ _

/-- Evaluation of `ValueDistribution.logMeasure` on `Icc 1 R` for `1 ≤ R`. -/
theorem logMeasure_Icc_eq {R : ℝ} (hR : 1 ≤ R) :
    logMeasure (Icc 1 R) = ENNReal.ofReal (log R) := by
  have hint_eq : logMeasure (Icc 1 R) = ∫⁻ t in Icc 1 R, ENNReal.ofReal t⁻¹ := by
    rw [logMeasure_def, inter_eq_left.mpr Icc_subset_Ici_self]
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc 1 R) := fun t ht ↦
    (continuousAt_inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc 1 R) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp
      (by rw [← uIcc_of_le hR] at hcont; exact hcont.intervalIntegrable)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 1 R)] fun t : ℝ ↦ t⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦
      inv_nonneg.mpr (zero_le_one.trans ht.1)
  rw [hint_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]

/-- On `E ∩ Icc 1 R`, `ValueDistribution.logMeasure` is bounded by `ENNReal.ofReal (log R)`. -/
theorem logMeasure_inter_Icc_le (E : Set ℝ) (R : ℝ) :
    logMeasure (E ∩ Icc 1 R) ≤ ENNReal.ofReal (log R) := by
  rcases le_or_gt 1 R with hR | hR
  · exact (logMeasure_mono inter_subset_right).trans_eq (logMeasure_Icc_eq hR)
  · simp [Icc_eq_empty_of_lt hR]

/-- For every `E : Set ℝ` and `R : ℝ`, `logMeasure (E ∩ Icc 1 R) < ⊤`. -/
theorem logMeasure_inter_Icc_lt_top (E : Set ℝ) (R : ℝ) :
    logMeasure (E ∩ Icc 1 R) < ⊤ :=
  (logMeasure_inter_Icc_le E R).trans_lt ENNReal.ofReal_lt_top

/-- For every `E : Set ℝ` and `R : ℝ`, `logMeasure (E ∩ Icc 1 R) ≠ ⊤`. -/
theorem logMeasure_inter_Icc_ne_top (E : Set ℝ) (R : ℝ) :
    logMeasure (E ∩ Icc 1 R) ≠ ⊤ :=
  (logMeasure_inter_Icc_lt_top E R).ne

/-- **Simultaneous Borel hull for Lebesgue and logarithmic measures**: every subset `E : Set ℝ`
admits a Borel measurable superset `E' ⊇ E` (`MeasurableSet[borel ℝ] E'` and `MeasurableSet E'`)
such that `volume (E ∩ A) = volume (E' ∩ A)` and `logMeasure (E ∩ A) = logMeasure (E' ∩ A)` for
every measurable set `A : Set ℝ`. -/
theorem exists_measurable_superset_volume_and_logMeasure (E : Set ℝ) :
    ∃ E' : Set ℝ, E ⊆ E' ∧ MeasurableSet[borel ℝ] E' ∧ MeasurableSet E' ∧
      ∀ ⦃A : Set ℝ⦄, MeasurableSet A →
        volume (E ∩ A) = volume (E' ∩ A) ∧ logMeasure (E ∩ A) = logMeasure (E' ∩ A) := by
  refine ⟨toMeasurable volume E, subset_toMeasurable volume E, ?_,
    measurableSet_toMeasurable volume E, fun A hA ↦ ⟨?_, ?_⟩⟩
  · rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurableSet_toMeasurable volume E
  · exact (Measure.measure_toMeasurable_inter_of_sfinite hA E).symm
  · rw [logMeasure_def, logMeasure_def]
    have hAI : MeasurableSet (A ∩ Ici (1 : ℝ)) := hA.inter measurableSet_Ici
    have h1 : (E ∩ A) ∩ Ici (1 : ℝ) = (A ∩ Ici (1 : ℝ)) ∩ E := by
      ext x; simp only [mem_inter_iff]; tauto
    have h2 : (toMeasurable volume E ∩ A) ∩ Ici (1 : ℝ) =
        (A ∩ Ici (1 : ℝ)) ∩ toMeasurable volume E := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [h1, h2, ← Measure.restrict_restrict hAI, ← Measure.restrict_restrict hAI,
      Measure.restrict_toMeasurable_of_sfinite]

/-- **Simultaneous Borel hull for Carathéodory/Lebesgue measurable intersections**: every subset
`E : Set ℝ` admits a Borel measurable superset `E' ⊇ E` such that
`volume (E ∩ A) = volume (E' ∩ A)` and `logMeasure (E ∩ A) = logMeasure (E' ∩ A)` for every
Lebesgue measurable set `A : Set ℝ` (`NullMeasurableSet A volume`). -/
theorem exists_measurable_superset_nullMeasurable_volume_and_logMeasure (E : Set ℝ) :
    ∃ E' : Set ℝ, E ⊆ E' ∧ MeasurableSet[borel ℝ] E' ∧ MeasurableSet E' ∧
      ∀ ⦃A : Set ℝ⦄, NullMeasurableSet A volume →
        volume (E ∩ A) = volume (E' ∩ A) ∧ logMeasure (E ∩ A) = logMeasure (E' ∩ A) := by
  classical
  obtain ⟨E', hsub, hborel, hmeas, h⟩ := exists_measurable_superset_volume_and_logMeasure E
  refine ⟨E', hsub, hborel, hmeas, fun A hA ↦ ?_⟩
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  have hnull : volume (A \ B) = 0 := ae_subset.mp hBae.symm.subset
  have hvol_eq : ∀ S : Set ℝ, volume (S ∩ A) = volume (S ∩ B) := fun S ↦ by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right S hBA))
    have hcov : S ∩ A ⊆ (S ∩ B) ∪ (A \ B) := fun x ⟨hxS, hxA⟩ ↦
      if hxB : x ∈ B then Or.inl ⟨hxS, hxB⟩ else Or.inr ⟨hxA, hxB⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have hlog_eq : ∀ S : Set ℝ, logMeasure (S ∩ A) = logMeasure (S ∩ B) := fun S ↦ by
    refine le_antisymm ?_ (logMeasure_mono (inter_subset_inter_right S hBA))
    have hcov : S ∩ A ⊆ (S ∩ B) ∪ (A \ B) := fun x ⟨hxS, hxA⟩ ↦
      if hxB : x ∈ B then Or.inl ⟨hxS, hxB⟩ else Or.inr ⟨hxA, hxB⟩
    have hlog_null : logMeasure (A \ B) = 0 := by
      rw [logMeasure_def, Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hnull),
        lintegral_zero_measure]
    exact (logMeasure_mono hcov).trans
      ((logMeasure_union_le _ _).trans (by rw [hlog_null, add_zero]))
  obtain ⟨hB_vol, hB_log⟩ := h hBm
  exact ⟨(hvol_eq E).trans (hB_vol.trans (hvol_eq E').symm),
    (hlog_eq E).trans (hB_log.trans (hlog_eq E').symm)⟩

end LogMeasure

/-! ### Section 2: Finite Logarithmic Measure and Countable Diagonalization -/

section FiniteLogMeasure

private lemma lintegral_Ico_one_two_lt_top (E : Set ℝ) :
    (∫⁻ t in E ∩ Ico 1 2, ENNReal.ofReal t⁻¹) < ⊤ := by
  have hle1 : ∫⁻ t in E ∩ Ico 1 2, ENNReal.ofReal t⁻¹ ≤ ∫⁻ t in Ico (1 : ℝ) 2, ENNReal.ofReal t⁻¹ :=
    lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl
  have hle2 : ∫⁻ t in Ico (1 : ℝ) 2, ENNReal.ofReal t⁻¹ ≤ ∫⁻ _ in Ico (1 : ℝ) 2, (1 : ℝ≥0∞) :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦
      ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ ht.1))
  refine (hle1.trans hle2).trans_lt ?_
  rw [setLIntegral_const, one_mul, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

/-- A set `E ⊆ ℝ` has finite logarithmic measure if `MeasureTheory.logMeasure E < ⊤`
(equivalently `logMeasure E < ⊤`). -/
abbrev HasFiniteLogMeasure (E : Set ℝ) : Prop :=
  MeasureTheory.HasFiniteLogMeasure E

/-- Definitional characterization of `ValueDistribution.HasFiniteLogMeasure`. -/
theorem hasFiniteLogMeasure_def (E : Set ℝ) :
    HasFiniteLogMeasure E ↔ logMeasure E < ⊤ := by
  change MeasureTheory.HasFiniteLogMeasure E ↔ _
  rw [MeasureTheory.hasFiniteLogMeasure_def, logMeasure, ENNReal.add_lt_top]
  exact ⟨fun h ↦ ⟨h, lintegral_Ico_one_two_lt_top E⟩, fun h ↦ h.1⟩

/-- Characterization of `HasFiniteLogMeasure` via non-equality with `⊤`. -/
theorem hasFiniteLogMeasure_iff_ne_top (E : Set ℝ) :
    HasFiniteLogMeasure E ↔ logMeasure E ≠ ⊤ :=
  (hasFiniteLogMeasure_def E).trans lt_top_iff_ne_top

/-- The empty set has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_empty : HasFiniteLogMeasure (∅ : Set ℝ) :=
  MeasureTheory.hasFiniteLogMeasure_empty

/-- Every subset of a set of finite logarithmic measure has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_subset {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂)
    (h₂ : HasFiniteLogMeasure E₂) : HasFiniteLogMeasure E₁ :=
  MeasureTheory.HasFiniteLogMeasure.mono h₂ hsub

/-- The union of two sets of finite logarithmic measure has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_union {E₁ E₂ : Set ℝ} (h₁ : HasFiniteLogMeasure E₁)
    (h₂ : HasFiniteLogMeasure E₂) : HasFiniteLogMeasure (E₁ ∪ E₂) :=
  MeasureTheory.HasFiniteLogMeasure.union h₁ h₂

/-- Any finite indexed union of sets of finite logarithmic measure has finite logarithmic
measure. -/
theorem hasFiniteLogMeasure_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasFiniteLogMeasure (E i)) : HasFiniteLogMeasure (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact hasFiniteLogMeasure_union (hE a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

/-- Any set of finite Lebesgue outer measure has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_of_measure_ne_top {E : Set ℝ} (hE : volume E ≠ ⊤) :
    HasFiniteLogMeasure E := by
  rw [hasFiniteLogMeasure_def, logMeasure_def]
  have h1 : (Ici (1 : ℝ)).indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) ≤ fun _ ↦ (1 : ℝ≥0∞) := by
    intro t
    by_cases ht : t ∈ Ici (1 : ℝ)
    · rw [Set.indicator_of_mem ht]
      exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ ht)
    · simp [Set.indicator_of_notMem ht]
  have hle : ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal t⁻¹ ≤ volume E := by
    rw [inter_comm, ← Measure.restrict_restrict measurableSet_Ici,
      ← lintegral_indicator measurableSet_Ici]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact hle.trans_lt (lt_top_iff_ne_top.mpr hE)

/-- A half-line `Ici a` does not have finite logarithmic measure. -/
theorem not_hasFiniteLogMeasure_Ici (a : ℝ) : ¬ HasFiniteLogMeasure (Ici a) :=
  MeasureTheory.not_hasFiniteLogMeasure_Ici a

/-- For a set `E` of finite logarithmic measure, the tail `logMeasure (E ∩ Ici K)` tends to `0`
as `K → +∞`. -/
theorem HasFiniteLogMeasure.tendsto_logMeasure_inter_Ici {E : Set ℝ}
    (hE : HasFiniteLogMeasure E) :
    Tendsto (fun K : ℝ ↦ logMeasure (E ∩ Ici K)) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (E ∩ Ici 1)
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ici ((n : ℝ) + 1)).indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) μ := fun n ↦
    (measurable_id.inv.ennreal_ofReal.indicator measurableSet_Ici).aemeasurable
  have hf_anti : ∀ᵐ t ∂μ, Antitone fun n ↦ f n t := ae_of_all μ fun t m n hmn ↦ by
    dsimp only [f]
    by_cases hn : (n : ℝ) + 1 ≤ t
    · have hm : (m : ℝ) + 1 ≤ t := by
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      simp [Set.indicator_of_mem, mem_Ici, hm, hn]
    · simp [Set.indicator_of_notMem, mem_Ici, hn]
  have hf0 : ∫⁻ t, f 0 t ∂μ ≠ ⊤ := by
    have hle : ∫⁻ t, f 0 t ∂μ ≤ logMeasure E :=
      (lintegral_mono fun t ↦ Set.indicator_le_self _ _ t).trans (logMeasure_def E).ge
    exact (hle.trans_lt ((hasFiniteLogMeasure_def E).mp hE)).ne
  have hf_tendsto : ∀ᵐ t ∂μ, Tendsto (fun n ↦ f n t) atTop (𝓝 (0 : ℝ≥0∞)) :=
    ae_of_all μ fun t ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hn' : ¬ (n : ℝ) + 1 ≤ t := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [f, Set.indicator_of_notMem, mem_Ici, hn']
  have hnat : Tendsto (fun n : ℕ ↦ logMeasure (E ∩ Ici ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have ht := lintegral_tendsto_of_tendsto_of_antitone hf_meas hf_anti hf0 hf_tendsto
    simp only [lintegral_zero, f] at ht
    refine ht.congr fun n ↦ ?_
    have hset : (E ∩ Ici ((n : ℝ) + 1)) ∩ Ici 1 = Ici ((n : ℝ) + 1) ∩ (E ∩ Ici 1) := by
      ext t; simp only [mem_inter_iff, mem_Ici]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩⟩
    rw [logMeasure_def, hset, ← Measure.restrict_restrict measurableSet_Ici,
      lintegral_indicator measurableSet_Ici]
  have hanti : Antitone fun K : ℝ ↦ logMeasure (E ∩ Ici K) := fun K₁ K₂ hK ↦
    logMeasure_mono (inter_subset_inter_right E (Ici_subset_Ici.mpr hK))
  rw [ENNReal.tendsto_nhds_zero] at hnat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat ε hε)
  refine eventually_atTop.mpr ⟨(N : ℝ) + 1, fun K hK ↦ ?_⟩
  exact (hanti hK).trans (hN N le_rfl)

/-- **Countable diagonalization for finite logarithmic measure**: for any sequence
`E : ℕ → Set ℝ` of sets of finite logarithmic measure, there exists `E' : Set ℝ` of finite
logarithmic measure eventually containing every `E n`. -/
theorem exists_hasFiniteLogMeasure_diagonal (E : ℕ → Set ℝ)
    (hE : ∀ n : ℕ, HasFiniteLogMeasure (E n)) :
    ∃ E' : Set ℝ, HasFiniteLogMeasure E' ∧ ∀ n : ℕ, ∃ R₀ : ℝ, ∀ r ≥ R₀, r ∈ E n → r ∈ E' := by
  have hex : ∀ n : ℕ, ∃ R₀ : ℝ,
      logMeasure (E n ∩ Ici R₀) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
    have hlim := (hE n).tendsto_logMeasure_inter_Ici
    rw [ENNReal.tendsto_nhds_zero] at hlim
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim _ hpos)
    exact ⟨R₀, hR₀ R₀ le_rfl⟩
  choose R₀ hR₀ using hex
  refine ⟨⋃ n : ℕ, E n ∩ Ici (R₀ n), ?_, fun n ↦ ⟨R₀ n, fun r hr hmem ↦
    mem_iUnion.mpr ⟨n, hmem, hr⟩⟩⟩
  refine MeasureTheory.HasFiniteLogMeasure.iUnion_of_tsum_lt_top ?_
  have hsum_le : (∑' n : ℕ, MeasureTheory.logMeasure (E n ∩ Ici (R₀ n))) ≤
      ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n :=
    (tsum_le_tsum fun n ↦ (le_self_add : MeasureTheory.logMeasure _ ≤ logMeasure _).trans
      (hR₀ n)).trans
      (tsum_le_tsum fun n ↦ pow_le_pow_right_of_le_one (by norm_num) (Nat.le_succ n))
  have hgeom : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) = 2 := by
    rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      norm_num, inv_inv]
  exact hsum_le.trans_lt (hgeom ▸ by norm_num)

end FiniteLogMeasure

/-! ### Section 3: Zero Logarithmic Density and Comparison with Upper Density -/

section ZeroLogDensity

/-- A set `E ⊆ ℝ` has zero logarithmic density if `(logMeasure (E ∩ Icc 1 R)).toReal / log R → 0`
as `R → +∞`. -/
def HasZeroLogDensity (E : Set ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ (logMeasure (E ∩ Icc 1 R)).toReal / log R) atTop (𝓝 0)

/-- Definitional characterization of `ValueDistribution.HasZeroLogDensity`. -/
theorem hasZeroLogDensity_def (E : Set ℝ) :
    HasZeroLogDensity E ↔
      Tendsto (fun R : ℝ ↦ (logMeasure (E ∩ Icc 1 R)).toReal / log R) atTop (𝓝 0) :=
  Iff.rfl

private lemma measurableEmbedding_exp : MeasurableEmbedding Real.exp := by
  refine ⟨Real.exp_injective, Real.continuous_exp.measurable, fun s hs ↦ ?_⟩
  have h : Real.exp '' s = Ioi (0 : ℝ) ∩ Real.log ⁻¹' s := by
    ext t; simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
    exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ ⟨Real.exp_pos u, by rwa [Real.log_exp]⟩,
      fun ⟨ht, hlog⟩ ↦ ⟨Real.log t, hlog, Real.exp_log ht⟩⟩
  rw [h]; exact measurableSet_Ioi.inter (Real.measurable_log hs)

private lemma logMeasure_eq_volume_preimage_exp (E : Set ℝ) :
    logMeasure E = volume (Real.exp ⁻¹' E ∩ Ici 0) := by
  let ν : Measure ℝ := (volume.restrict (Ici (1 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)
  have hν_eq : ν = Measure.map Real.exp (volume.restrict (Ici (0 : ℝ))) := by
    ext s hs
    rw [Measure.map_apply Real.continuous_exp.measurable hs,
      Measure.restrict_apply (Real.continuous_exp.measurable hs),
      withDensity_apply _ hs, Measure.restrict_restrict hs]
    have himg : Real.exp '' (Real.exp ⁻¹' s ∩ Ici (0 : ℝ)) = s ∩ Ici (1 : ℝ) := by
      ext t; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ici]
      refine ⟨fun ⟨u, ⟨hu1, hu2⟩, htu⟩ ↦ htu ▸ ⟨hu1, Real.one_le_exp hu2⟩, fun ⟨ht1, ht2⟩ ↦ ?_⟩
      have ht_pos : 0 < t := zero_lt_one.trans_le ht2
      exact ⟨Real.log t, ⟨by rwa [Real.exp_log ht_pos], Real.log_nonneg ht2⟩, Real.exp_log ht_pos⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul
      ((Real.continuous_exp.measurable hs).inter measurableSet_Ici)
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    have hconst : ∀ u : ℝ, ENNReal.ofReal |Real.exp u| * ENNReal.ofReal (Real.exp u)⁻¹ = 1 :=
      fun u ↦ by
        rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
          mul_inv_cancel₀ (Real.exp_pos u).ne', ENNReal.ofReal_one]
    simp_rw [hconst]; simp
  calc logMeasure E
      = ∫⁻ t in E ∩ Ici 1, ENNReal.ofReal t⁻¹ := logMeasure_def E
    _ = ∫⁻ t in E, ENNReal.ofReal t⁻¹ ∂(volume.restrict (Ici (1 : ℝ))) := by
        rw [Measure.restrict_restrict' measurableSet_Ici]
    _ = ν E := (MeasureTheory.withDensity_apply' _ E).symm
    _ = volume (Real.exp ⁻¹' E ∩ Ici 0) := by
        rw [hν_eq, measurableEmbedding_exp.map_apply, Measure.restrict_apply' measurableSet_Ici]

private lemma logMeasure_inter_Icc_eq_volume_preimage_exp (E : Set ℝ) {R : ℝ} (hR : 1 ≤ R) :
    logMeasure (E ∩ Icc 1 R) = volume (Real.exp ⁻¹' E ∩ Icc 0 (Real.log R)) := by
  rw [logMeasure_eq_volume_preimage_exp]
  congr 1; ext u
  simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ici]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  refine ⟨fun ⟨⟨hE, _, h2⟩, h0⟩ ↦ ⟨hE, h0, ?_⟩, fun ⟨hE, h0, h2⟩ ↦ ⟨⟨hE, ?_, ?_⟩, h0⟩⟩
  · simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos u) h2
  · exact Real.one_le_exp h0
  · rw [← Real.exp_log hR_pos]; exact Real.exp_le_exp.mpr h2

/-- **Equivalence of zero logarithmic density and zero upper density of `exp⁻¹(E)`**:
a set `E ⊆ ℝ` has zero logarithmic density if and only if `Real.exp ⁻¹' E` has zero upper
linear density on `[0, ∞)`. -/
theorem hasZeroLogDensity_iff_hasZeroUpperDensity_preimage_exp (E : Set ℝ) :
    HasZeroLogDensity E ↔ HasZeroUpperDensity (Real.exp ⁻¹' E) := by
  rw [hasZeroLogDensity_def, hasZeroUpperDensity_def]
  constructor
  · intro h
    refine (h.comp Real.tendsto_exp_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    dsimp only [Function.comp_apply]
    rw [logMeasure_inter_Icc_eq_volume_preimage_exp E (Real.one_le_exp hL), Real.log_exp]
  · intro h
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    dsimp only [Function.comp_apply]
    rw [logMeasure_inter_Icc_eq_volume_preimage_exp E hR]

/-- The empty set has zero logarithmic density. -/
@[simp]
theorem hasZeroLogDensity_empty : HasZeroLogDensity (∅ : Set ℝ) := by
  simp [HasZeroLogDensity]

/-- Every subset of a set of zero logarithmic density has zero logarithmic density. -/
theorem hasZeroLogDensity_subset {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂)
    (h₂ : HasZeroLogDensity E₂) : HasZeroLogDensity E₁ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hR ↦
      div_nonneg ENNReal.toReal_nonneg (log_pos hR).le)
    ((eventually_gt_atTop (1 : ℝ)).mono fun R hR ↦ div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (logMeasure_inter_Icc_ne_top E₂ R)
        (logMeasure_mono (inter_subset_inter_left _ hsub))) (log_pos hR).le)

/-- The union of two sets of zero logarithmic density has zero logarithmic density. -/
theorem hasZeroLogDensity_union {E₁ E₂ : Set ℝ} (h₁ : HasZeroLogDensity E₁)
    (h₂ : HasZeroLogDensity E₂) : HasZeroLogDensity (E₁ ∪ E₂) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h₁.add h₂)
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hR ↦
      div_nonneg ENNReal.toReal_nonneg (log_pos hR).le) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (log_pos hR).le
  rw [union_inter_distrib_right]
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨logMeasure_inter_Icc_ne_top E₁ R, logMeasure_inter_Icc_ne_top E₂ R⟩)
    (logMeasure_union_le _ _)
  rwa [ENNReal.toReal_add (logMeasure_inter_Icc_ne_top E₁ R)
    (logMeasure_inter_Icc_ne_top E₂ R)] at hto

/-- Any finite indexed union of sets of zero logarithmic density has zero logarithmic density. -/
theorem hasZeroLogDensity_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasZeroLogDensity (E i)) : HasZeroLogDensity (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact hasZeroLogDensity_union (hE a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

/-- Every set of finite logarithmic measure has zero logarithmic density. -/
theorem HasFiniteLogMeasure.hasZeroLogDensity {E : Set ℝ} (hE : HasFiniteLogMeasure E) :
    HasZeroLogDensity E :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hR ↦
      div_nonneg ENNReal.toReal_nonneg (log_pos hR).le)
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hR ↦ div_le_div_of_nonneg_right
      (ENNReal.toReal_mono ((hasFiniteLogMeasure_iff_ne_top E).mp hE)
        (logMeasure_mono inter_subset_left)) (log_pos hR).le)

/-- Every set of finite Lebesgue outer measure has zero logarithmic density. -/
theorem hasZeroLogDensity_of_measure_ne_top {E : Set ℝ} (hE : volume E ≠ ⊤) :
    HasZeroLogDensity E :=
  (hasFiniteLogMeasure_of_measure_ne_top hE).hasZeroLogDensity

/-- Every set of finite logarithmic measure has zero upper density. -/
theorem HasFiniteLogMeasure.hasZeroUpperDensity {E : Set ℝ} (hE : HasFiniteLogMeasure E) :
    HasZeroUpperDensity E := by
  rw [hasZeroUpperDensity_def, Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun K : ℝ ↦ (logMeasure (E ∩ Ici K)).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hE.tendsto_logMeasure_inter_Ici
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  set K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have htail_lt : (logMeasure (E ∩ Ici K)).toReal < ε / 2 := by
    have hd := hK₀ K (le_max_left K₀ 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
  set δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨max (K / δ) 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_right (K / δ) 1).trans hR)
  have hKR : K ≤ δ * R :=
    mul_comm R δ ▸ (div_le_iff₀ hδ_pos).mp ((le_max_left (K / δ) 1).trans hR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hR_pos.le)]
  have hsub : E ∩ Icc 0 R ⊆ Icc 0 (δ * R) ∪ (E ∩ Icc (δ * R) R) := fun x ⟨hxE, hx0, hxR⟩ ↦
    (le_total x (δ * R)).imp (fun hle ↦ ⟨hx0, hle⟩) fun hge ↦ ⟨hxE, hge, hxR⟩
  have hfin1 : volume (Icc (0 : ℝ) (δ * R)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
  have hfin2 : volume (E ∩ Icc (δ * R) R) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hvol_le : (volume (E ∩ Icc 0 R)).toReal ≤ δ * R + (volume (E ∩ Icc (δ * R) R)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add hfin1 hfin2, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (mul_nonneg hδ_pos.le hR_pos.le)] at h1
  have hlog_bound : ENNReal.ofReal R⁻¹ * volume (E ∩ Icc (δ * R) R) ≤ logMeasure (E ∩ Ici K) := by
    have hIcc_sub : E ∩ Icc (δ * R) R ⊆ E ∩ Ici K :=
      inter_subset_inter_right E fun _ hx ↦ hKR.trans hx.1
    have hIci1 : (E ∩ Ici K) ∩ Ici 1 = E ∩ Ici K :=
      inter_eq_left.mpr fun _ hx ↦ hK1.trans hx.2
    calc ENNReal.ofReal R⁻¹ * volume (E ∩ Icc (δ * R) R)
        = ∫⁻ _ in Icc (δ * R) R, ENNReal.ofReal R⁻¹ ∂(volume.restrict E) := by
          rw [setLIntegral_const, Measure.restrict_apply measurableSet_Icc, inter_comm]
      _ ≤ ∫⁻ t in Icc (δ * R) R, ENNReal.ofReal t⁻¹ ∂(volume.restrict E) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [hK1, hKR, ht.1]) ht.2)
      _ = ∫⁻ t in E ∩ Icc (δ * R) R, ENNReal.ofReal t⁻¹ := by
          rw [Measure.restrict_restrict measurableSet_Icc, inter_comm]
      _ ≤ ∫⁻ t in (E ∩ Ici K) ∩ Ici 1, ENNReal.ofReal t⁻¹ := by
          rw [hIci1]
          exact lintegral_mono' (Measure.restrict_mono hIcc_sub le_rfl) le_rfl
      _ = logMeasure (E ∩ Ici K) := (logMeasure_def _).symm
  have hlog_real : (volume (E ∩ Icc (δ * R) R)).toReal / R ≤ (logMeasure (E ∩ Ici K)).toReal := by
    have hfin_log : logMeasure (E ∩ Ici K) ≠ ⊤ :=
      ((logMeasure_mono inter_subset_left).trans_lt ((hasFiniteLogMeasure_def E).mp hE)).ne
    have hto := ENNReal.toReal_mono hfin_log hlog_bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hR_pos.le),
      inv_mul_eq_div] at hto
    exact hto
  have htot := (div_le_div_of_nonneg_right hvol_le hR_pos.le).trans_eq (add_div _ _ _)
  rw [mul_div_cancel_right₀ _ hR_pos.ne'] at htot
  linarith

private lemma lintegral_Ioc_inv_sq {t R : ℝ} (ht1 : 1 < t) (htR : t ≤ R) :
    ∫⁻ s in Ioc t R, ENNReal.ofReal (s ^ 2)⁻¹ = ENNReal.ofReal (t⁻¹ - R⁻¹) := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hR0 : 0 < R := ht0.trans_le htR
  have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Icc t R) := fun s hs ↦
    ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (ht0.trans_le hs.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Ioc t R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htR).mp
      (by rw [← uIcc_of_le htR] at hcont; exact hcont.intervalIntegrable)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc t R)] fun s : ℝ ↦ (s ^ 2)⁻¹ :=
    ae_of_all _ fun s ↦ inv_nonneg.mpr (sq_nonneg s)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le htR]
  have hzpow : (fun s : ℝ ↦ (s ^ 2)⁻¹) = fun s : ℝ ↦ s ^ (-2 : ℤ) :=
    funext fun s ↦ by rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hzpow, _root_.integral_zpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ht0 hR0⟩)]
  congr 1
  have hpow : R ^ ((-2 : ℤ) + 1) = R⁻¹ := by
    rw [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
  have hpowt : t ^ ((-2 : ℤ) + 1) = t⁻¹ := by
    rw [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
  rw [hpow, hpowt]
  norm_num; ring

private lemma logMeasure_inter_Icc_le_tonelli (E : Set ℝ) {R : ℝ} (hR : 1 < R) :
    logMeasure (E ∩ Icc 1 R) ≤
      (∫⁻ s in Ioc 1 R, ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s)) +
        ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 0 R) := by
  let μ : Measure ℝ := volume.restrict (E ∩ Icc 1 R)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R}
  have hA : MeasurableSet A := by
    have hA_eq : A = {p : ℝ × ℝ | 1 < p.1} ∩ ({p : ℝ × ℝ | p.1 < p.2} ∩
        {p : ℝ × ℝ | p.2 ≤ R}) := by
      ext p; simp [A]
    rw [hA_eq]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  let f : ℝ × ℝ → ℝ≥0∞ := A.indicator fun p ↦ ENNReal.ofReal (p.2 ^ 2)⁻¹
  have hf_meas : Measurable f := ((measurable_snd.pow_const 2).inv.ennreal_ofReal).indicator hA
  have hIoc_ae : ∀ᵐ t ∂μ, t ∈ Ioc 1 R := by
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    calc μ {t | ¬ t ∈ Ioc 1 R}
        = volume ((Ioc 1 R)ᶜ ∩ (E ∩ Icc 1 R)) :=
          Measure.restrict_apply measurableSet_Ioc.compl
      _ ≤ volume ({1} : Set ℝ) := measure_mono fun t ⟨hnot, _, ht1, htR⟩ ↦ by
          change t ∉ Ioc 1 R at hnot
          exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, htR⟩) ht1)
      _ = 0 := Real.volume_singleton
  have hlhs_eq : logMeasure (E ∩ Icc 1 R) =
      (∫⁻ p, f p ∂(μ.prod volume)) + ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 1 R) := by
    have hset : (E ∩ Icc 1 R) ∩ Ici 1 = E ∩ Icc 1 R :=
      inter_eq_left.mpr (inter_subset_right.trans Icc_subset_Ici_self)
    have hae_eq : (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) =ᵐ[μ]
        fun t : ℝ ↦ ENNReal.ofReal R⁻¹ + ∫⁻ s, f (t, s) ∂volume := by
      filter_upwards [hIoc_ae] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hslice : (fun s : ℝ ↦ f (t, s)) =
          (Ioc t R).indicator fun s : ℝ ↦ ENNReal.ofReal (s ^ 2)⁻¹ := by
        ext s
        by_cases hs : s ∈ Ioc t R
        · simp [f, A, ht.1, hs, hs.1, hs.2]
        · have hnot : (t, s) ∉ A := fun h ↦ hs ⟨h.2.1, h.2.2⟩
          simp [f, Set.indicator_of_notMem, hnot, hs]
      rw [hslice, lintegral_indicator measurableSet_Ioc, lintegral_Ioc_inv_sq ht.1 ht.2,
        ← ENNReal.ofReal_add (inv_nonneg.mpr (zero_lt_one.trans hR).le)
          (sub_nonneg.mpr (inv_anti₀ ht0 ht.2)),
        add_sub_cancel]
    have hmeas_int : ∫⁻ t, ENNReal.ofReal t⁻¹ ∂μ =
        ENNReal.ofReal R⁻¹ * μ univ + ∫⁻ t, ∫⁻ s, f (t, s) ∂volume ∂μ := by
      rw [lintegral_congr_ae hae_eq, lintegral_add_left measurable_const, lintegral_const]
    rw [logMeasure_def, hset]
    change ∫⁻ t, ENNReal.ofReal t⁻¹ ∂μ = _
    rw [hmeas_int, add_comm, lintegral_prod f hf_meas.aemeasurable,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hrhs_le : ∫⁻ p, f p ∂(μ.prod volume) ≤
      ∫⁻ s in Ioc 1 R, ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s) := by
    rw [lintegral_prod_symm' f hf_meas, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Ioc 1 R
    · rw [Set.indicator_of_mem hs]
      have hslice : (fun t : ℝ ↦ f (t, s)) =
          (Ioo 1 s).indicator fun _ ↦ ENNReal.ofReal (s ^ 2)⁻¹ := by
        ext t
        by_cases ht : t ∈ Ioo 1 s
        · simp [f, A, ht, ht.1, ht.2, hs.2]
        · have hnot : (t, s) ∉ A := fun h ↦ ht ⟨h.1, h.2.1⟩
          simp [f, Set.indicator_of_notMem, hnot, ht]
      rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioo]
      refine mul_le_mul' le_rfl (measure_mono fun (t : ℝ) ht ↦ ?_)
      exact ⟨ht.2.1, zero_le_one.trans ht.1.1.le, ht.1.2.le⟩
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ t : ℝ, f (t, s) = 0 := fun t ↦
        Set.indicator_of_notMem (fun (h : (t, s) ∈ A) ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩) _
      simp [hzero]
  have htail_le : ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 1 R) ≤
      ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 0 R) :=
    mul_le_mul' le_rfl (measure_mono (inter_subset_inter_right E (Icc_subset_Icc_left zero_le_one)))
  exact hlhs_eq.le.trans (add_le_add hrhs_le htail_le)

/-- Every set of zero upper density has zero logarithmic density. -/
theorem HasZeroUpperDensity.hasZeroLogDensity {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    HasZeroLogDensity E := by
  rw [hasZeroLogDensity_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hE) (ε / 2) (half_pos hε)
  set K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hvol_le : ∀ s : ℝ, K ≤ s → volume (E ∩ Icc 0 s) ≤ ENNReal.ofReal ((ε / 2) * s) := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans_le (hK1.trans hs)
    have hfin : volume (E ∩ Icc 0 s) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hd := hK₀ s ((le_max_left K₀ 1).trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hs_pos.le)] at hd
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hs_pos).mp hd).le
  have hlim_const : Tendsto (fun R : ℝ ↦ (K * K) / log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim_tail : Tendsto (fun R : ℝ ↦ (volume (E ∩ Icc 0 R)).toReal / R / log R)
      atTop (𝓝 0) := by
    simpa using hE.div_atTop Real.tendsto_log_atTop
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlim_const) (ε / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hlim_tail) (ε / 4) (by positivity)
  refine ⟨max (max K 2) (max R₁ R₂), fun R hR ↦ ?_⟩
  have h2R : 2 ≤ R := (le_max_right K 2).trans ((le_max_left _ _).trans hR)
  have h1R : 1 < R := by linarith
  have hlogR_pos : 0 < log R := log_pos h1R
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hlogR_pos.le)]
  have hpt : ∀ s ∈ Ioc 1 R, ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s) ≤
      (Ioc 1 K).indicator (fun _ ↦ ENNReal.ofReal K) s +
        ENNReal.ofReal (ε / 2) * ENNReal.ofReal s⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans hs.1
    rcases le_or_gt s K with hsK | hKs
    · have h1 : ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s) ≤ ENNReal.ofReal K := by
        calc ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s)
            ≤ 1 * volume (Icc 0 K) := mul_le_mul'
              (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hs.1.le)))
              (measure_mono (inter_subset_right.trans (Icc_subset_Icc_right hsK)))
          _ = ENNReal.ofReal K := by rw [one_mul, Real.volume_Icc, sub_zero]
      exact h1.trans (by
        rw [Set.indicator_of_mem (show s ∈ Ioc 1 K from ⟨hs.1, hsK⟩)]
        exact le_self_add)
    · have h1 : ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s) ≤
          ENNReal.ofReal (ε / 2) * ENNReal.ofReal s⁻¹ := by
        calc ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s)
            ≤ ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal ((ε / 2) * s) := by
              gcongr; exact hvol_le s hKs.le
          _ = ENNReal.ofReal ((s ^ 2)⁻¹ * ((ε / 2) * s)) :=
              (ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s))).symm
          _ = ENNReal.ofReal ((ε / 2) * s⁻¹) := by
              congr 1; field_simp [hs_pos.ne']
          _ = ENNReal.ofReal (ε / 2) * ENNReal.ofReal s⁻¹ := ENNReal.ofReal_mul (by positivity)
      exact h1.trans le_add_self
  have hint_le : ∫⁻ s in Ioc 1 R, ENNReal.ofReal (s ^ 2)⁻¹ * volume (E ∩ Icc 0 s) ≤
      ENNReal.ofReal (K * K) + ENNReal.ofReal ((ε / 2) * log R) := by
    have hmono := lintegral_mono_ae (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc hpt)
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)] at hmono
    refine hmono.trans (add_le_add ?_ ?_)
    · calc ∫⁻ s in Ioc 1 R, (Ioc 1 K).indicator (fun _ ↦ ENNReal.ofReal K) s
          ≤ ∫⁻ s, (Ioc 1 K).indicator (fun _ ↦ ENNReal.ofReal K) s :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal K * ENNReal.ofReal (K - 1) := by
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal K := by
            gcongr; linarith
        _ = ENNReal.ofReal (K * K) := (ENNReal.ofReal_mul (by positivity)).symm
    · calc ∫⁻ s in Ioc 1 R, ENNReal.ofReal (ε / 2) * ENNReal.ofReal s⁻¹
          = ENNReal.ofReal (ε / 2) * ∫⁻ s in Ioc 1 R, ENNReal.ofReal s⁻¹ :=
            lintegral_const_mul _ measurable_id.inv.ennreal_ofReal
        _ ≤ ENNReal.ofReal (ε / 2) * logMeasure (Icc 1 R) := by
            gcongr
            rw [logMeasure_def, inter_eq_left.mpr Icc_subset_Ici_self]
            exact lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
        _ = ENNReal.ofReal ((ε / 2) * log R) := by
            rw [logMeasure_Icc_eq h1R.le, ENNReal.ofReal_mul (by positivity)]
  have hcomb : logMeasure (E ∩ Icc 1 R) ≤
      ENNReal.ofReal (K * K) + ENNReal.ofReal ((ε / 2) * log R) +
        ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 0 R) := by
    refine (logMeasure_inter_Icc_le_tonelli E h1R).trans ?_
    gcongr
  have hfin_vol : volume (E ∩ Icc 0 R) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hfin_rhs : ENNReal.ofReal (K * K) + ENNReal.ofReal ((ε / 2) * log R) +
      ENNReal.ofReal R⁻¹ * volume (E ∩ Icc 0 R) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_vol⟩
  have hto := ENNReal.toReal_mono hfin_rhs hcomb
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_vol),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hlogR_pos.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith)), inv_mul_eq_div]
    at hto
  have hdiv := (div_le_div_of_nonneg_right hto hlogR_pos.le).trans_eq (by
    rw [add_div, add_div, mul_div_cancel_right₀ _ hlogR_pos.ne'])
  have hd1 := hR₁ R ((le_max_left R₁ R₂).trans ((le_max_right _ _).trans hR))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hlogR_pos.le)] at hd1
  have hd2 := hR₂ R ((le_max_right R₁ R₂).trans ((le_max_right _ _).trans hR))
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (div_nonneg ENNReal.toReal_nonneg (by linarith)) hlogR_pos.le)] at hd2
  linarith

/-- If `E` has zero logarithmic density, then arbitrarily large real numbers lie outside `E`. -/
theorem HasZeroLogDensity.frequently_notMem {E : Set ℝ} (hE : HasZeroLogDensity E) :
    ∃ᶠ r : ℝ in atTop, r ∉ E := by
  rw [frequently_atTop]
  intro R₀
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hE) (1 / 4) (by norm_num)
  set M := max R₀ 1
  have hM1 : 1 ≤ M := le_max_right R₀ 1
  set R := max (max (M ^ 2) 4) R₂
  have hR_ge_M2 : M ^ 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_4 : 4 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR1 : 1 < R := by linarith
  have hlogR_pos : 0 < log R := log_pos hR1
  have hdist : (logMeasure (E ∩ Icc 1 R)).toReal / log R < 1 / 4 := by
    have hd := hR₂ R (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hlogR_pos.le)] at hd
  by_contra! hall
  have hsub : Icc 1 R ⊆ Icc 1 M ∪ (E ∩ Icc 1 R) := fun x ⟨hx1, hxR⟩ ↦
    (le_total x M).imp (fun hle ↦ ⟨hx1, hle⟩) fun hge ↦
      ⟨hall x ((le_max_left R₀ 1).trans hge), hx1, hxR⟩
  have hle := (logMeasure_mono hsub).trans (logMeasure_union_le (Icc 1 M) (E ∩ Icc 1 R))
  rw [logMeasure_Icc_eq hR1.le, logMeasure_Icc_eq hM1] at hle
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, logMeasure_inter_Icc_ne_top E R⟩) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (logMeasure_inter_Icc_ne_top E R),
    ENNReal.toReal_ofReal hlogR_pos.le, ENNReal.toReal_ofReal (log_nonneg hM1)] at hto
  have hlogM_le : 2 * log M ≤ log R := by
    simpa [log_pow] using log_le_log (pow_pos (zero_lt_one.trans_le hM1) 2) hR_ge_M2
  have hge_half : log R / 2 ≤ (logMeasure (E ∩ Icc 1 R)).toReal := by linarith
  linarith [(le_div_iff₀ hlogR_pos).mpr
    (by linarith : 1 / 2 * log R ≤ (logMeasure (E ∩ Icc 1 R)).toReal)]

/-- `Set.univ` does not have zero logarithmic density. -/
theorem not_hasZeroLogDensity_univ : ¬ HasZeroLogDensity (univ : Set ℝ) := fun h ↦ by
  obtain ⟨r, hr⟩ := h.frequently_notMem.exists
  exact hr (mem_univ r)

private lemma natFind_bracket {T : ℕ → ℝ} (hT_mono : Monotone T)
    (hT_atTop : Tendsto T atTop atTop) {n : ℕ} {x : ℝ} (hx : T n ≤ x) :
    ∃ k : ℕ, n ≤ k ∧ T k ≤ x ∧ x < T (k + 1) := by
  have hexk : ∃ k : ℕ, x < T (k + 1) := by
    obtain ⟨m, hm⟩ := (hT_atTop.eventually_gt_atTop x).exists
    exact ⟨m, hm.trans_le (hT_mono (Nat.le_succ m))⟩
  let k := Nat.find hexk
  have hk_gt : x < T (k + 1) := Nat.find_spec hexk
  have hk_le : T k ≤ x := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; exact (hT_mono (Nat.zero_le n)).trans hx
    · have hnot : ¬ x < T (k - 1 + 1) := Nat.find_min hexk (Nat.sub_lt hkpos zero_lt_one)
      rw [Nat.sub_add_cancel hkpos] at hnot; exact le_of_not_gt hnot
  exact ⟨k, by by_contra! hlt; linarith [hT_mono hlt], hk_le, hk_gt⟩

/-- **Countable diagonalization for zero logarithmic density**: for `E : ℕ → Set ℝ` of zero
logarithmic density, there exists `E'` of zero logarithmic density eventually containing every
`E n`. -/
theorem exists_hasZeroLogDensity_diagonal (E : ℕ → Set ℝ)
    (hE : ∀ n : ℕ, HasZeroLogDensity (E n)) :
    ∃ E' : Set ℝ, HasZeroLogDensity E' ∧ ∀ n : ℕ, ∃ R₀ : ℝ, ∀ r ≥ R₀, r ∈ E n → r ∈ E' := by
  let U : ℕ → Set ℝ := fun k ↦ ⋃ i ∈ Finset.range (k + 1), E i
  have hU : ∀ k, HasZeroLogDensity (U k) := fun k ↦
    hasZeroLogDensity_biUnion_finset (Finset.range (k + 1)) fun i _ ↦ hE i
  have hex : ∀ k : ℕ, ∃ R : ℝ, 2 ≤ R ∧ ∀ r ≥ R,
      (logMeasure (U k ∩ Icc 1 r)).toReal / log r < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (hU k)) _
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    refine ⟨max R 2, le_max_right R 2, fun r hr ↦ ?_⟩
    have hr1 : 1 < r := by linarith [(le_max_right R 2).trans hr]
    have hd := hR r ((le_max_left R 2).trans hr)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (log_pos hr1).le)] at hd
  choose R₀ hR₀_ge hR₀_bound using hex
  let T : ℕ → ℝ := Nat.rec (R₀ 0) (fun k tk ↦ max (tk + 1) (R₀ (k + 1)))
  have hT_ge_R₀ : ∀ k, R₀ k ≤ T k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hT2 : ∀ k, 2 ≤ T k := fun k ↦ (hR₀_ge k).trans (hT_ge_R₀ k)
  have hT_step : ∀ k, T k + 1 ≤ T (k + 1) := fun k ↦ le_max_left _ _
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun k ↦ by linarith [hT_step k]
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ) + T 0) (fun k ↦ by
      induction k with | zero => simp | succ k ih => push_cast; linarith [hT_step k])
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let E' : Set ℝ := ⋃ k : ℕ, (U k ∩ Ico (T k) (T (k + 1)))
  refine ⟨E', ?_, fun n ↦ ⟨T n, fun r hr hrmem ↦ ?_⟩⟩
  · rw [HasZeroLogDensity, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hN_pos : 0 < (N : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith [(div_lt_iff₀ hε).mp hN]
    have hlog_lim : Tendsto (fun R : ℝ ↦ log (T (N + 1)) / log R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlog_lim) (ε / 2) (half_pos hε)
    refine ⟨max (T N) (max R₁ 2), fun R hR ↦ ?_⟩
    have hR_ge_TN : T N ≤ R := (le_max_left _ _).trans hR
    have hR_ge_2 : 2 ≤ R := (le_max_right R₁ 2).trans ((le_max_right _ _).trans hR)
    have hR1_lt : 1 < R := by linarith
    have hlogR_pos : 0 < log R := log_pos hR1_lt
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hlogR_pos.le)]
    obtain ⟨k, hk_ge_N, hk_le, _⟩ := natFind_bracket hT_mono hT_atTop hR_ge_TN
    have hsub : E' ∩ Icc 1 R ⊆ Icc 1 (T (N + 1)) ∪ (U k ∩ Icc 1 R) := by
      intro x ⟨hxE', hxIcc⟩
      obtain ⟨j, hjU, hjIco⟩ := mem_iUnion.mp hxE'
      rcases le_or_gt j N with hjN | hjN
      · exact Or.inl ⟨hxIcc.1, hjIco.2.le.trans (hT_mono (Nat.succ_le_succ hjN))⟩
      · have hjk : j ≤ k := by by_contra! hgt; linarith [hT_mono hgt, hjIco.1, hxIcc.2]
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hjU
        exact Or.inr ⟨mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
          ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hjk)), hxi⟩, hxIcc⟩
    have hto : (logMeasure (E' ∩ Icc 1 R)).toReal ≤
        log (T (N + 1)) + (logMeasure (U k ∩ Icc 1 R)).toReal := by
      have hlog_le := (logMeasure_mono hsub).trans (logMeasure_union_le _ _)
      rw [logMeasure_Icc_eq (by linarith [hT2 (N + 1)])] at hlog_le
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, logMeasure_inter_Icc_ne_top (U k) R⟩)
        hlog_le
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (logMeasure_inter_Icc_ne_top (U k) R),
        ENNReal.toReal_ofReal (log_nonneg (by linarith [hT2 (N + 1)]))] at h1
    have hdiv1 : log (T (N + 1)) / log R < ε / 2 := by
      have hd := hR₁ R ((le_max_left R₁ 2).trans ((le_max_right _ _).trans hR))
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (log_nonneg (by linarith [hT2 (N + 1)])) hlogR_pos.le)] at hd
    have hdiv2 : (logMeasure (U k ∩ Icc 1 R)).toReal / log R < 1 / ((N : ℝ) + 1) :=
      (hR₀_bound k R ((hT_ge_R₀ k).trans hk_le)).trans_le
        (one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.succ_le_succ hk_ge_N))
    have htot := (div_le_div_of_nonneg_right hto hlogR_pos.le).trans_eq (add_div _ _ _)
    linarith
  · obtain ⟨k, hnk, hk_le, hk_gt⟩ := natFind_bracket hT_mono hT_atTop hr
    exact mem_iUnion.mpr ⟨k,
      mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk), hrmem⟩, hk_le, hk_gt⟩

/-- Any small error term `S(r, f)` (`IsSmallError f S`) admits an exceptional set of zero
logarithmic density. -/
theorem exists_hasZeroLogDensity_of_isSmallError {f : ℂ → ℂ} {S : ℝ → ℝ}
    (h : IsSmallError f S) :
    ∃ E : Set ℝ, HasZeroLogDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r :=
  let ⟨E, hE, hS⟩ := h
  ⟨E, hE.hasZeroLogDensity, hS⟩

end ZeroLogDensity

end ValueDistribution
