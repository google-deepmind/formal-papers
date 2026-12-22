module

public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.Copula.Multivariate.Survival
public import PaperLib.Probability.Copula.Multivariate.SurvivalCoupling
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Order-Statistic Laws and Sklar Joint Laws under Multivariate Copulas

This module develops the quantile-pushforward Sklar joint law `C.jointLaw μ` and survival joint law
`C.survivalJointLaw μ` for a multivariate `d`-copula `C : MultivariateCopula d` (`[NeZero d]`) and
arbitrary univariate probability marginals `μ : Fin d → Measure ℝ` (without atomlessness
assumptions), proves Charles Jordan's cardinality-threshold inclusion–exclusion sieve for finite
measures, and derives exact cumulative distribution and survival formulas for the maximum
(parallel system), minimum (series system), and general `m`-th order statistics under `C.jointLaw μ`
and `C.survivalJointLaw μ`.

## Main declarations

* `ProbabilityTheory.MultivariateCopula.measure_survival`: reflection pushforward law
  `C.survival.measure = C.measure.map (fun x i ↦ 1 - x i)`.
* `ProbabilityTheory.MultivariateCopula.jointLaw`,
  `ProbabilityTheory.MultivariateCopula.survivalJointLaw`,
  `ProbabilityTheory.MultivariateCopula.survivalJointLaw_eq_survivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.map_eval_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.map_eval_survivalJointLaw`,
  `ProbabilityTheory.MultivariateCopula.measureReal_subset_le_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.measureReal_Iic_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.measureReal_subset_lt_survivalJointLaw`,
  `ProbabilityTheory.MultivariateCopula.measureReal_Ioi_survivalJointLaw`:
  Sklar and survival joint laws with exact marginals and atom-free subset CDF/survival evaluations.
* `ProbabilityTheory.measureReal_card_filter_mem_ge_eq_sum_Icc`: Charles Jordan's
  cardinality-threshold inclusion–exclusion identity.
* `ProbabilityTheory.MultivariateCopula.cdf_map_orderStatistic_max_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.cdf_map_orderStatistic_last_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.one_sub_cdf_map_orderStatistic_zero_survivalJointLaw`,
  `ProbabilityTheory.MultivariateCopula.one_sub_cdf_map_orderStatistic_zero_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.cdf_map_orderStatistic_jointLaw`,
  `ProbabilityTheory.MultivariateCopula.cdf_map_orderStatistic_sub_one_jointLaw`:
  parallel, series, and general `m`-th order-statistic CDF and survival formulas.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Function MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

namespace MultivariateCopula

/-! ### 1. Reflection Law of the Multivariate Survival Copula Measure -/

private lemma measureReal_Iic_eq_hyperrectVol_reflection {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.measure.real {y : Fin d → ℝ | ∀ i, 1 - y i ≤ (u i : ℝ)} =
      hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1 := by
  have h1 : {y : Fin d → ℝ | ∀ i, 1 - y i ≤ (u i : ℝ)} =ᵐ[C.measure]
      {y : Fin d → ℝ | ∀ i, (unitInterval.symm (u i) : ℝ) < y i ∧ y i ≤ (1 : unitInterval)} := by
    have hnull : ∀ᵐ y ∂C.measure, ∀ i : Fin d, y i ≠ 1 - (u i : ℝ) :=
      ae_all_iff.mpr fun i ↦ ae_iff.mpr <| by
        convert C.measure_eval_eq_zero i (1 - (u i : ℝ)) using 2; ext; simp
    filter_upwards [C.ae_mem_Ioo_measure, hnull] with y hy hne
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_one]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ⟨lt_of_le_of_ne (by linarith) (hne i).symm, (hy i).2.le⟩,
      fun h ↦ by linarith [h.1]⟩
  rw [measureReal_congr h1]
  have hbox : hyperrectVol (fun w : Fin d → unitInterval ↦
        C.measure.real {y : Fin d → ℝ | ∀ i, y i ≤ (w i : ℝ)})
      (fun i ↦ unitInterval.symm (u i)) 1 =
      C.measure.real {y : Fin d → ℝ |
        ∀ i, (unitInterval.symm (u i) : ℝ) < y i ∧ y i ≤ ((1 : Fin d → unitInterval) i : ℝ)} :=
    hyperrectVol_measureReal_sublevel C.measure (fun i y ↦ y i) (fun i ↦ measurable_pi_apply i)
      (fun i ↦ unitInterval.le_one _)
  simpa only [C.measureReal_forall_le, Pi.one_apply] using hbox.symm

/-- **Reflection pushforward law of `C.survival.measure`**: for `[NeZero d]`, `C.survival.measure`
equals `C.measure.map (fun x i ↦ 1 - x i)`. -/
theorem measure_survival {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    C.survival.measure = C.measure.map (fun x : Fin d → ℝ ↦ fun i : Fin d ↦ 1 - x i) := by
  let ρ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ 1 - x i
  have hρ : Measurable ρ := Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have : IsProbabilityMeasure (C.measure.map ρ) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).mpr inferInstance
  symm
  rw [C.survival.eq_measure_iff_forall_Iic]
  intro x
  have hmeas_Iic : MeasurableSet (Set.Iic x) := by
    rw [show Set.Iic x = ⋂ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Iic (x i) by
      ext y; simp [Pi.le_def]]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Iic
  rw [map_measureReal_apply hρ hmeas_Iic]
  by_cases hneg : ∃ i : Fin d, x i < 0
  · obtain ⟨i, hi⟩ := hneg
    have hae : (ρ ⁻¹' Set.Iic x) =ᵐ[C.measure] (∅ : Set (Fin d → ℝ)) := by
      filter_upwards [C.ae_mem_Ioo_measure] with y hy
      simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, mem_empty_iff_false,
        iff_false, ρ]
      push Not; exact ⟨i, by linarith [(hy i).2]⟩
    rw [measureReal_congr hae, measureReal_empty,
      C.survival.map_eq_zero_of_apply_eq_zero (i := i) (Set.projIcc_of_le_left zero_le_one hi.le)]
  · push Not at hneg
    let u : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (x i)
    have hae : (ρ ⁻¹' Set.Iic x) =ᵐ[C.measure] {y : Fin d → ℝ | ∀ i, 1 - y i ≤ (u i : ℝ)} := by
      filter_upwards [C.ae_mem_Ioo_measure] with y hy
      simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, ρ, u]
      refine forall_congr' fun i ↦ ?_
      rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (hneg i))]
      exact ⟨fun h ↦ le_min (by linarith [(hy i).1]) h, fun h ↦ h.trans (min_le_right _ _)⟩
    rw [measureReal_congr hae, C.measureReal_Iic_eq_hyperrectVol_reflection u, survival_apply]

/-! ### 2. Sklar Joint Law and Survival Joint Law for Arbitrary Univariate Marginals -/

private lemma measurable_quantile_pi {d : ℕ} (μ : Fin d → Measure ℝ) :
    Measurable (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ (μ i).quantile (u i)) :=
  Measurable.of_eval fun i ↦ (μ i).measurable_quantile.comp (measurable_pi_apply i)

private lemma measurable_quantile_one_sub_pi {d : ℕ} (μ : Fin d → Measure ℝ) :
    Measurable (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ (μ i).quantile (1 - u i)) :=
  Measurable.of_eval fun i ↦
    (μ i).measurable_quantile.comp (measurable_const.sub (measurable_pi_apply i))

/-- The **Sklar pushforward joint law** `C.jointLaw μ : Measure (Fin d → ℝ)` (`[NeZero d]`) coupling
univariate real measures `μ : Fin d → Measure ℝ` via `C.measure` and coordinatewise lower quantiles
`u ↦ fun i ↦ (μ i).quantile (u i)`. -/
def jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d) (μ : Fin d → Measure ℝ) :
    Measure (Fin d → ℝ) :=
  C.measure.map (fun u i ↦ (μ i).quantile (u i))

/-- Definitional unfolding of `MultivariateCopula.jointLaw`. -/
theorem jointLaw_def {d : ℕ} [NeZero d] (C : MultivariateCopula d) (μ : Fin d → Measure ℝ) :
    C.jointLaw μ = C.measure.map (fun u i ↦ (μ i).quantile (u i)) := (rfl)

/-- `C.jointLaw μ` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) : IsProbabilityMeasure (C.jointLaw μ) := by
  rw [jointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_quantile_pi μ).aemeasurable).mpr
    inferInstance

/-- The **survival pushforward joint law** `C.survivalJointLaw μ : Measure (Fin d → ℝ)`
(`[NeZero d]`), defined as `C.survival.jointLaw μ`. -/
def survivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d) (μ : Fin d → Measure ℝ) :
    Measure (Fin d → ℝ) :=
  C.survival.jointLaw μ

/-- Definitional unfolding of `MultivariateCopula.survivalJointLaw`. -/
theorem survivalJointLaw_def {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) : C.survivalJointLaw μ = C.survival.jointLaw μ := (rfl)

/-- `C.survivalJointLaw μ` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureSurvivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) : IsProbabilityMeasure (C.survivalJointLaw μ) := by
  rw [survivalJointLaw_def]; infer_instance

/-- Reflection pushforward formula:
`C.survivalJointLaw μ = C.measure.map (fun u i ↦ (μ i).quantile (1 - u i))`. -/
theorem survivalJointLaw_eq_map {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) :
    C.survivalJointLaw μ = C.measure.map (fun u i ↦ (μ i).quantile (1 - u i)) := by
  have hρ : Measurable (fun x : Fin d → ℝ ↦ fun i : Fin d ↦ 1 - x i) :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
  rw [survivalJointLaw_def, jointLaw_def, C.measure_survival,
    Measure.map_map (measurable_quantile_pi μ) hρ]
  rfl

/-- Agreement of `C.survivalJointLaw μ` with the canonical `C.survivalCoupling μ`. -/
theorem survivalJointLaw_eq_survivalCoupling {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) : C.survivalJointLaw μ = C.survivalCoupling μ := by
  rw [C.survivalJointLaw_eq_map, C.survivalCoupling_def]

/-- Duality `C.survival.survivalJointLaw μ = C.jointLaw μ`. -/
@[simp]
theorem survival_survivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) : C.survival.survivalJointLaw μ = C.jointLaw μ := by
  rw [survivalJointLaw_def, C.survival_survival]

/-- **Exact one-dimensional marginals of `C.jointLaw μ`**: for probability measures `μ i`, pushing
`C.jointLaw μ` forward along coordinate `i` recovers `μ i` (with no atomlessness needed). -/
@[simp]
theorem map_eval_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d) (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    (C.jointLaw μ).map (fun x : Fin d → ℝ ↦ x i) = μ i := by
  rw [jointLaw_def, Measure.map_map (measurable_pi_apply i) (measurable_quantile_pi μ)]
  change C.measure.map ((μ i).quantile ∘ (fun u : Fin d → ℝ ↦ u i)) = μ i
  rw [← Measure.map_map (μ i).measurable_quantile (measurable_pi_apply i),
    C.map_eval_measure i, unitUniformMeasure_eq_Ioo, (μ i).map_quantile_volume_Ioo]

/-- Pushing `C.survivalJointLaw μ` forward along coordinate `i` recovers `μ i`. -/
@[simp]
theorem map_eval_survivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    (C.survivalJointLaw μ).map (fun x : Fin d → ℝ ↦ x i) = μ i :=
  C.survival.map_eval_jointLaw μ i

/-- **Atom-free subset CDF of `C.jointLaw μ`**: for arbitrary univariate probability laws `μ i`
(atoms included), every `I : Finset (Fin d)`, and `x : Fin d → ℝ`,
`(C.jointLaw μ).real {y | ∀ i ∈ I, y i ≤ x i}` equals `C` at `cdf (μ i) (x i)` on `I` and `1`
outside `I`. -/
theorem measureReal_subset_le_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (I : Finset (Fin d)) (x : Fin d → ℝ) :
    (C.jointLaw μ).real {y : Fin d → ℝ | ∀ i ∈ I, y i ≤ x i} =
      C (fun i ↦ if i ∈ I then
        ⟨ProbabilityTheory.cdf (μ i) (x i), cdf_nonneg (μ i) (x i), cdf_le_one (μ i) (x i)⟩
        else 1) := by
  have hmeas_ev : MeasurableSet {y : Fin d → ℝ | ∀ i ∈ I, y i ≤ x i} := by
    rw [show {y : Fin d → ℝ | ∀ i ∈ I, y i ≤ x i} =
      ⋂ i ∈ I, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Iic (x i) by ext; simp]
    exact Finset.measurableSet_biInter I fun i _ ↦ (measurable_pi_apply i) measurableSet_Iic
  rw [jointLaw_def, map_measureReal_apply (measurable_quantile_pi μ) hmeas_ev]
  let w : Fin d → unitInterval := fun i ↦
    ⟨ProbabilityTheory.cdf (μ i) (x i), cdf_nonneg (μ i) (x i), cdf_le_one (μ i) (x i)⟩
  have hae : ((fun u : Fin d → ℝ ↦ fun j ↦ (μ j).quantile (u j)) ⁻¹'
        {y : Fin d → ℝ | ∀ i ∈ I, y i ≤ x i}) =ᵐ[C.measure]
      {u : Fin d → ℝ | ∀ i ∈ I, u i ≤ w i} := by
    filter_upwards [C.ae_mem_Ioo_measure] with u hu
    simp only [Set.mem_preimage, w]
    exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ (μ i).quantile_le_iff (hu i).1 (hu i).2
  rw [measureReal_congr hae, C.measureReal_sublevel_le I w]

/-- **Atom-free joint CDF of `C.jointLaw μ` (constructive Sklar representation)**: for arbitrary
univariate probability laws `μ i` (atoms included) and `x : Fin d → ℝ`,
`(C.jointLaw μ).real {y | ∀ i, y i ≤ x i} = C (fun i ↦ ⟨cdf (μ i) (x i), ...⟩)`. -/
@[simp]
theorem measureReal_Iic_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (x : Fin d → ℝ) :
    (C.jointLaw μ).real {y : Fin d → ℝ | ∀ i, y i ≤ x i} =
      C (fun i ↦ ⟨ProbabilityTheory.cdf (μ i) (x i),
        cdf_nonneg (μ i) (x i), cdf_le_one (μ i) (x i)⟩) := by
  simpa using C.measureReal_subset_le_jointLaw μ Finset.univ x

/-- **Atom-free subset strict survival function of `C.survivalJointLaw μ`**: for arbitrary
univariate probability laws `μ i` (atoms included), `I : Finset (Fin d)`, and `x : Fin d → ℝ`,
`(C.survivalJointLaw μ).real {y | ∀ i ∈ I, x i < y i}` equals `C` at `1 - cdf (μ i) (x i)` on `I`
and `1` off `I`. -/
theorem measureReal_subset_lt_survivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (I : Finset (Fin d)) (x : Fin d → ℝ) :
    (C.survivalJointLaw μ).real {y : Fin d → ℝ | ∀ i ∈ I, x i < y i} =
      C (fun i ↦ if i ∈ I then
        ⟨1 - ProbabilityTheory.cdf (μ i) (x i),
          sub_nonneg.mpr (cdf_le_one (μ i) (x i)), sub_le_self 1 (cdf_nonneg (μ i) (x i))⟩
        else 1) := by
  have hmeas_ev : MeasurableSet {y : Fin d → ℝ | ∀ i ∈ I, x i < y i} := by
    rw [show {y : Fin d → ℝ | ∀ i ∈ I, x i < y i} =
      ⋂ i ∈ I, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Ioi (x i) by ext; simp]
    exact Finset.measurableSet_biInter I fun i _ ↦ (measurable_pi_apply i) measurableSet_Ioi
  rw [survivalJointLaw_eq_map, map_measureReal_apply (measurable_quantile_one_sub_pi μ) hmeas_ev]
  let s : Fin d → unitInterval := fun i ↦
    ⟨1 - ProbabilityTheory.cdf (μ i) (x i),
      sub_nonneg.mpr (cdf_le_one (μ i) (x i)), sub_le_self 1 (cdf_nonneg (μ i) (x i))⟩
  have hnull : ∀ᵐ u ∂C.measure, ∀ i : Fin d, u i ≠ (s i : ℝ) :=
    ae_all_iff.mpr fun i ↦ ae_iff.mpr <| by
      convert C.measure_eval_eq_zero i (s i : ℝ) using 2; ext; simp
  have hae : ((fun u : Fin d → ℝ ↦ fun j ↦ (μ j).quantile (1 - u j)) ⁻¹'
        {y : Fin d → ℝ | ∀ i ∈ I, x i < y i}) =ᵐ[C.measure]
      {u : Fin d → ℝ | ∀ i ∈ I, u i ≤ s i} := by
    filter_upwards [C.ae_mem_Ioo_measure, hnull] with u hu hne
    simp only [Set.mem_preimage, s]
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    rw [(μ i).lt_quantile_iff (sub_pos.mpr (hu i).2) (sub_lt_self 1 (hu i).1)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by
      have hlt : u i < 1 - ProbabilityTheory.cdf (μ i) (x i) := lt_of_le_of_ne h (hne i); linarith⟩
  rw [measureReal_congr hae, C.measureReal_sublevel_le I s]

/-- **Atom-free joint strict survival function of `C.survivalJointLaw μ`**: for arbitrary univariate
probability laws `μ i` (atoms included) and `x : Fin d → ℝ`,
`(C.survivalJointLaw μ).real {y | ∀ i, x i < y i} = C (fun i ↦ ⟨1 - cdf (μ i) (x i), ...⟩)`. -/
@[simp]
theorem measureReal_Ioi_survivalJointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (x : Fin d → ℝ) :
    (C.survivalJointLaw μ).real {y : Fin d → ℝ | ∀ i, x i < y i} =
      C (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μ i) (x i),
        sub_nonneg.mpr (cdf_le_one (μ i) (x i)), sub_le_self 1 (cdf_nonneg (μ i) (x i))⟩) := by
  simpa using C.measureReal_subset_lt_survivalJointLaw μ Finset.univ x

/-- **Joint strict survival function of `C.jointLaw μ`**: for arbitrary univariate probability laws
`μ i` and `x : Fin d → ℝ`,
`(C.jointLaw μ).real {y | ∀ i, x i < y i} = C.survival (fun i ↦ ⟨1 - cdf (μ i) (x i), ...⟩)`. -/
theorem measureReal_Ioi_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (x : Fin d → ℝ) :
    (C.jointLaw μ).real {y : Fin d → ℝ | ∀ i, x i < y i} =
      C.survival (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μ i) (x i),
        sub_nonneg.mpr (cdf_le_one (μ i) (x i)), sub_le_self 1 (cdf_nonneg (μ i) (x i))⟩) := by
  rw [← C.survival_survivalJointLaw μ, C.survival.measureReal_Ioi_survivalJointLaw]

end MultivariateCopula

/-! ### 3. Charles Jordan Inclusion–Exclusion and Order-Statistic Laws -/

private lemma integrable_indicator_one_of_measurableSet {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    Integrable (s.indicator (1 : α → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hs

private lemma sum_alternating_choose_prod_eq_one (a n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (Nat.choose (a + k) a : ℝ) * (Nat.choose (a + 1 + n) (a + 1 + k) : ℝ) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpascal (k : ℕ) : (Nat.choose (a + 1 + (n + 1)) (a + 1 + k) : ℝ) =
        (Nat.choose (a + 1 + n) (a + k) : ℝ) + (Nat.choose (a + 1 + n) (a + 1 + k) : ℝ) := by
      rw [show a + 1 + (n + 1) = (a + 1 + n) + 1 by omega,
        show a + 1 + k = (a + k) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    simp_rw [hpascal, mul_add, Finset.sum_add_distrib]
    have hsecond : ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * (Nat.choose (a + k) a : ℝ) * (Nat.choose (a + 1 + n) (a + 1 + k) : ℝ) =
        1 := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : a + 1 + n < a + 1 + (n + 1)),
        Nat.cast_zero, mul_zero, add_zero, ih]
    have hfirst : ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * (Nat.choose (a + k) a : ℝ) * (Nat.choose (a + 1 + n) (a + k) : ℝ) = 0 := by
      have habsorb : ∀ k ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ k * (Nat.choose (a + k) a : ℝ) * (Nat.choose (a + 1 + n) (a + k) : ℝ) =
            (Nat.choose (a + 1 + n) a : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ)) := by
        intro k hk
        have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hmul := Nat.choose_mul (n := a + 1 + n) (k := a + k) (s := a) (by omega)
        rw [show a + 1 + n - a = n + 1 by omega, show a + k - a = k by omega] at hmul
        have hmulR : (Nat.choose (a + 1 + n) (a + k) : ℝ) * (Nat.choose (a + k) a : ℝ) =
            (Nat.choose (a + 1 + n) a : ℝ) * (Nat.choose (n + 1) k : ℝ) := by exact_mod_cast hmul
        linarith [congrArg ((-1 : ℝ) ^ k * ·) hmulR]
      rw [Finset.sum_congr rfl habsorb, ← Finset.mul_sum]
      have hbin := add_pow (-1 : ℝ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hbin
      rw [← hbin, mul_zero]
    rw [hfirst, hsecond, zero_add]

private lemma indicator_card_filter_mem_ge_eq_sum {Ω : Type*} {d m : ℕ} (hm1 : 1 ≤ m)
    (B : Fin d → Set Ω) [∀ i, DecidablePred (· ∈ B i)] (ω : Ω) :
    ({ω' : Ω | m ≤ #{i : Fin d | ω' ∈ B i}} : Set Ω).indicator (1 : Ω → ℝ) ω =
      ∑ j ∈ Finset.Icc m d, (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          (⋂ i ∈ I, B i).indicator (1 : Ω → ℝ) ω := by
  let S : Finset (Fin d) := {i : Fin d | ω ∈ B i}
  let r : ℕ := S.card
  have hr_le : r ≤ d := by simpa [r] using Finset.card_le_univ S
  have hinner (j : ℕ) :
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          (⋂ i ∈ I, B i).indicator (1 : Ω → ℝ) ω = (Nat.choose r j : ℝ) := by
    have hterm (I : Finset (Fin d)) :
        (⋂ i ∈ I, B i).indicator (1 : Ω → ℝ) ω = if I ⊆ S then 1 else 0 := by
      by_cases hIS : I ⊆ S
      · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp (hIS hi)).2),
          Pi.one_apply]; simp [hIS]
      · rw [Set.indicator_of_notMem fun hmem ↦ hIS fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_iInter₂.mp hmem i hi⟩]; simp [hIS]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [show ((Finset.univ : Finset (Fin d)).powersetCard j).filter (· ⊆ S) = S.powersetCard j by
      ext; simp [Finset.mem_powersetCard, and_comm], Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul, mul_one]
  simp_rw [hinner]
  rcases lt_or_ge r m with hrm | hmr
  · rw [Set.indicator_of_notMem (by simpa [S, r] using hrm.not_ge)]
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (hrm.trans_le (Finset.mem_Icc.mp hj).1), Nat.cast_zero, mul_zero]
  · rw [Set.indicator_of_mem (by simpa [S, r] using hmr), Pi.one_apply]
    have hsub : ∑ j ∈ Finset.Icc m d,
          (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) * (Nat.choose r j : ℝ) =
        ∑ j ∈ Finset.Icc m r,
          (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) * (Nat.choose r j : ℝ) := by
      symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hr_le) fun j hj hjnot ↦ ?_
      rw [Finset.mem_Icc] at hj hjnot
      rw [Nat.choose_eq_zero_of_lt (by omega : r < j), Nat.cast_zero, mul_zero]
    rw [hsub]
    let a := m - 1
    let n := r - m
    have hbij : ∑ j ∈ Finset.Icc m r,
          (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) * (Nat.choose r j : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose (a + k) a : ℝ) * (Nat.choose (a + 1 + n) (a + 1 + k) : ℝ) := by
      refine (Finset.sum_bij (fun k _ ↦ m + k)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
        (fun k₁ _ k₂ _ hEq ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨j - m, Finset.mem_range.mpr (by omega), by omega⟩)
        fun k _ ↦ ?_).symm
      rw [show m + k - m = k by omega, show m + k - 1 = a + k by omega,
        show m - 1 = a from rfl, show r = a + 1 + n by omega, show m + k = a + 1 + k by omega]
    rw [hbij, sum_alternating_choose_prod_eq_one a n]

/-- **Charles Jordan cardinality-threshold inclusion–exclusion**: for any finite measure
`P : Measure Ω`, measurable events `B : Fin d → Set Ω`, and `1 ≤ m`,
`P.real {ω | m ≤ #{i : Fin d | ω ∈ B i}}` equals the alternating binomial sum of `j`-fold
intersection probabilities over `j ∈ Finset.Icc m d`. -/
theorem measureReal_card_filter_mem_ge_eq_sum_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set Ω} [∀ i, DecidablePred (· ∈ B i)]
    (hB : ∀ i, MeasurableSet (B i)) {m : ℕ} (hm1 : 1 ≤ m) :
    P.real {ω : Ω | m ≤ #{i : Fin d | ω ∈ B i}} =
      ∑ j ∈ Finset.Icc m d, (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j, P.real (⋂ i ∈ I, B i) := by
  have hmeas_inter (I : Finset (Fin d)) : MeasurableSet (⋂ i ∈ I, B i) :=
    Finset.measurableSet_biInter I fun i _ ↦ hB i
  have hmeas_lhs : MeasurableSet {ω : Ω | m ≤ #{i : Fin d | ω ∈ B i}} := by
    have heq : {ω : Ω | m ≤ #{i : Fin d | ω ∈ B i}} =
        ⋃ I ∈ (Finset.univ : Finset (Fin d)).powersetCard m, ⋂ i ∈ I, B i := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨fun h ↦ ?_, fun ⟨I, hcard, hω⟩ ↦ hcard ▸ Finset.card_le_card fun i hi ↦ ?_⟩
      · obtain ⟨I, hsub, hcard⟩ := Finset.exists_subset_card_eq h
        exact ⟨I, hcard, Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_iInter₂.mp hω i hi⟩
    rw [heq]; exact Finset.measurableSet_biUnion _ fun I _ ↦ hmeas_inter I
  rw [← integral_indicator_one hmeas_lhs]
  simp_rw [indicator_card_filter_mem_ge_eq_sum hm1 B]
  rw [integral_finsetSum _ fun j _ ↦ Integrable.const_mul
    (integrable_finsetSum _ fun I _ ↦ integrable_indicator_one_of_measurableSet (hmeas_inter I)) _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun I _ ↦
    integrable_indicator_one_of_measurableSet (hmeas_inter I)]
  congr 1; exact Finset.sum_congr rfl fun I _ ↦ integral_indicator_one (hmeas_inter I)

namespace MultivariateCopula

/-- **Parallel system (maximum order statistic) CDF**: for `[NeZero d]`, arbitrary probability
marginals `μ : Fin d → Measure ℝ`, and `x : ℝ`, the CDF of the maximum order statistic
`TauCeti.orderStatistic ⟨d - 1, ...⟩` under `C.jointLaw μ` equals `C` at the marginal CDFs. -/
theorem cdf_map_orderStatistic_max_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf
        ((C.jointLaw μ).map
          (TauCeti.orderStatistic ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩)) x =
      C (fun i ↦ ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩) := by
  let kMax : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  have : IsProbabilityMeasure ((C.jointLaw μ).map (TauCeti.orderStatistic kMax)) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic kMax).aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply (TauCeti.measurable_orderStatistic kMax) measurableSet_Iic]
  have hpre : TauCeti.orderStatistic kMax ⁻¹' Set.Iic x = {y : Fin d → ℝ | ∀ i, y i ≤ x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iic, TauCeti.orderStatistic_le_iff, kMax]
    let A : Finset (Fin d) := {i : Fin d | y i ≤ x}
    have hle : A.card ≤ d := by simpa using Finset.card_le_univ A
    have hdpos := NeZero.pos d
    have hiff : d - 1 < A.card ↔ A.card = Fintype.card (Fin d) := by
      rw [Fintype.card_fin]; omega
    change d - 1 < A.card ↔ ∀ i : Fin d, y i ≤ x
    rw [hiff, Finset.card_eq_iff_eq_univ]
    simp [A, Finset.filter_eq_self]
  rw [hpre, C.measureReal_Iic_jointLaw]

/-- **Parallel system (`Fin.last n`) specialization**: on `Fin (n + 1) → ℝ`, the CDF of
`TauCeti.orderStatistic (Fin.last n)` under `C.jointLaw μ` equals `C` at the marginal CDFs. -/
theorem cdf_map_orderStatistic_last_jointLaw {n : ℕ} (C : MultivariateCopula (n + 1))
    (μ : Fin (n + 1) → Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf ((C.jointLaw μ).map (TauCeti.orderStatistic (Fin.last n))) x =
      C (fun i ↦ ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩) :=
  C.cdf_map_orderStatistic_max_jointLaw μ x

/-- **Series system (minimum order statistic) survival function under `C.survivalJointLaw μ`**:
for `[NeZero d]` and arbitrary probability marginals `μ : Fin d → Measure ℝ` (atoms included),
`1 - cdf ((C.survivalJointLaw μ).map (TauCeti.orderStatistic 0)) x =
C (fun i ↦ ⟨1 - cdf (μ i) x, ...⟩)`. -/
theorem one_sub_cdf_map_orderStatistic_zero_survivalJointLaw {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (μ : Fin d → Measure ℝ) (x : ℝ) :
    1 - ProbabilityTheory.cdf ((C.survivalJointLaw μ).map (TauCeti.orderStatistic 0)) x =
      C (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μ i) x,
        sub_nonneg.mpr (cdf_le_one (μ i) x), sub_le_self 1 (cdf_nonneg (μ i) x)⟩) := by
  let ν := (C.survivalJointLaw μ).map (TauCeti.orderStatistic (0 : Fin d))
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic 0).aemeasurable).mpr inferInstance
  have hcompl : 1 - ProbabilityTheory.cdf ν x = ν.real (Set.Ioi x) := by
    rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hcompl, map_measureReal_apply (TauCeti.measurable_orderStatistic 0) measurableSet_Ioi,
    show TauCeti.orderStatistic (0 : Fin d) ⁻¹' Set.Ioi x =
      {y : Fin d → ℝ | ∀ i : Fin d, x < y i} by ext; simp [TauCeti.orderStatistic_zero,
      Finset.lt_inf'_iff], C.measureReal_Ioi_survivalJointLaw]

/-- **Series system (minimum order statistic) survival function under `C.jointLaw μ`**:
`1 - cdf ((C.jointLaw μ).map (TauCeti.orderStatistic 0)) x =
C.survival (fun i ↦ ⟨1 - cdf (μ i) x, ...⟩)`. -/
theorem one_sub_cdf_map_orderStatistic_zero_jointLaw {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (μ : Fin d → Measure ℝ) (x : ℝ) :
    1 - ProbabilityTheory.cdf ((C.jointLaw μ).map (TauCeti.orderStatistic 0)) x =
      C.survival (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μ i) x,
        sub_nonneg.mpr (cdf_le_one (μ i) x), sub_le_self 1 (cdf_nonneg (μ i) x)⟩) := by
  rw [← C.survival_survivalJointLaw μ,
    C.survival.one_sub_cdf_map_orderStatistic_zero_survivalJointLaw]

/-- **General `k`-th zero-based order-statistic CDF under `C.jointLaw μ`**: for `[NeZero d]`,
arbitrary probability marginals `μ : Fin d → Measure ℝ` (atoms included), `k : Fin d`, and `x : ℝ`,
the CDF of `TauCeti.orderStatistic k` under `C.jointLaw μ` is given by the alternating binomial sum
over `j ∈ Finset.Icc (k.val + 1) d` and `I ∈ powersetCard j`. -/
theorem cdf_map_orderStatistic_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) (k : Fin d) (x : ℝ) :
    ProbabilityTheory.cdf ((C.jointLaw μ).map (TauCeti.orderStatistic k)) x =
      ∑ j ∈ Finset.Icc (k.val + 1) d, (-1 : ℝ) ^ (j - (k.val + 1)) *
        (Nat.choose (j - 1) k.val : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          C (fun i ↦ if i ∈ I then
            ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩
            else 1) := by
  have : IsProbabilityMeasure ((C.jointLaw μ).map (TauCeti.orderStatistic k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic k).aemeasurable).mpr inferInstance
  have hcount : (C.jointLaw μ).real {y : Fin d → ℝ | k.val + 1 ≤ #{i : Fin d | y i ≤ x}} =
      ∑ j ∈ Finset.Icc (k.val + 1) d, (-1 : ℝ) ^ (j - (k.val + 1)) *
        (Nat.choose (j - 1) (k.val + 1 - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          (C.jointLaw μ).real (⋂ i ∈ I, {y : Fin d → ℝ | y i ≤ x}) :=
    measureReal_card_filter_mem_ge_eq_sum_Icc (C.jointLaw μ)
      (B := fun i ↦ {y : Fin d → ℝ | y i ≤ x})
      (fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const) (Nat.le_add_left 1 k.val)
  rw [cdf_eq_real, map_measureReal_apply (TauCeti.measurable_orderStatistic k) measurableSet_Iic]
  have hpre : TauCeti.orderStatistic k ⁻¹' Set.Iic x =
      {y : Fin d → ℝ | k.val + 1 ≤ #{i : Fin d | y i ≤ x}} := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iic, TauCeti.orderStatistic_le_iff,
      Set.mem_ofPred_eq]; omega
  rw [hpre, hcount]; simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [show (⋂ i ∈ I, {y : Fin d → ℝ | y i ≤ x}) = {y : Fin d → ℝ | ∀ i ∈ I, y i ≤ x} by ext; simp,
    C.measureReal_subset_le_jointLaw μ I (fun _ ↦ x)]

/-- **General `m`-th one-based order-statistic CDF (`1 ≤ m`, `hm : m - 1 < d`)** under
`C.jointLaw μ`: exact inclusion–exclusion formula for `TauCeti.orderStatistic ⟨m - 1, hm⟩`. -/
theorem cdf_map_orderStatistic_sub_one_jointLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (μ : Fin d → Measure ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hm : m - 1 < d) (x : ℝ) :
    ProbabilityTheory.cdf ((C.jointLaw μ).map (TauCeti.orderStatistic ⟨m - 1, hm⟩)) x =
      ∑ j ∈ Finset.Icc m d, (-1 : ℝ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          C (fun i ↦ if i ∈ I then
            ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩
            else 1) := by
  simpa [Nat.sub_add_cancel hm1] using C.cdf_map_orderStatistic_jointLaw μ ⟨m - 1, hm⟩ x

end MultivariateCopula

end ProbabilityTheory
