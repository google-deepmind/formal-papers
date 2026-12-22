module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling

import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.Probability.Cdf

/-!
# The Kolmogorov Monotone-Observable Metric, Total Variation Domination, and Coupling Bounds

On a preordered measurable space `E`, replacing arbitrary `[0, 1]`-valued measurable test functions
by *monotone* `[0, 1]`-valued measurable test functions defines the **Kolmogorov metric** (or
monotone-observable pseudometric) `ProbabilityTheory.kolmogorovDist μ ν` between measures `μ` and
`ν`. By layer-cake integration, `kolmogorovDist μ ν` coincides on finite measures with the supremum
of `|μ.real U - ν.real U|` over measurable upper sets `U`, vanishes on equal-mass finite measures
precisely under mutual first-order stochastic dominance (`IsStochasticallyDominated`), and reduces
on Borel probability measures on `ℝ` to the classical Kolmogorov–Smirnov uniform distance
`⨆ x : ℝ, |cdf μ x - cdf ν x|`.

This module develops the general pseudometric and cone-algebra API of `kolmogorovDist`, establishes
domination by `tvDist μ ν / 2` via the Jordan–Hahn overlap decomposition of `MaximalCoupling`
(without any diagonal-measurability assumption), proves exact equality
`kolmogorovDist μ ν = tvDist μ ν / 2` when the preorder on `E` is discrete (`x ≤ y ↔ x = y`) along
with automatic stochastic monotonicity of kernels out of discrete preorders and contraction under
stochastically monotone Markov kernels, derives one-sided and two-sided order-violation coupling
bounds for both transport plans (`IsCoupling`) and random variables
(`ProbabilityTheory.HasLaw`), and exhibits concrete attainment and strict-separation witnesses on
`ℝ` and `Bool`.

## Main declarations

* `ProbabilityTheory.kolmogorovDist`, `ProbabilityTheory.kolmogorovDist_def`,
  `ProbabilityTheory.kolmogorovDist_nonneg`, `ProbabilityTheory.kolmogorovDist_self`,
  `ProbabilityTheory.kolmogorovDist_comm`, `ProbabilityTheory.abs_integral_sub_le_kolmogorovDist`,
  `ProbabilityTheory.kolmogorovDist_le_iff`,
  `ProbabilityTheory.kolmogorovDist_le_of_forall_abs_integral_sub_le`,
  `ProbabilityTheory.kolmogorovDist_triangle`, `ProbabilityTheory.kolmogorovDist_le_one`:
  definition and pseudometric API of the Kolmogorov distance on preordered measurable spaces.
* `ProbabilityTheory.abs_measureReal_upperSet_le_kolmogorovDist`,
  `ProbabilityTheory.kolmogorovDist_le_iff_upperSet`,
  `ProbabilityTheory.kolmogorovDist_eq_sSup_upperSet`,
  `ProbabilityTheory.kolmogorovDist_eq_zero_iff_isStochasticallyDominated`,
  `ProbabilityTheory.kolmogorovDist_eq_iSup_abs_cdf_sub`: upper-set layer-cake duality, stochastic
  dominance kernel, and classical Kolmogorov–Smirnov CDF identity on `ℝ`.
* `ProbabilityTheory.kolmogorovDist_le_tvDist_div_two`,
  `ProbabilityTheory.isStochasticallyMonotoneKernel_of_le_iff_eq`,
  `ProbabilityTheory.kolmogorovDist_eq_tvDist_div_two_of_le_iff_eq`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.kolmogorovDist_comp_le`: Jordan–Hahn total
  variation domination, discrete-preorder coincidence without `[MeasurableEq]`, and contraction
  under stochastically monotone Markov kernels.
* `ProbabilityTheory.integral_sub_integral_le_measureReal_not_le`,
  `ProbabilityTheory.kolmogorovDist_le_max_measureReal_not_le`,
  `ProbabilityTheory.integral_sub_integral_le_measureReal_not_le_of_hasLaw`,
  `ProbabilityTheory.kolmogorovDist_le_max_measureReal_not_le_of_hasLaw`: transport-plan and
  random-variable order-violation coupling bounds.
* `ProbabilityTheory.kolmogorovDist_dirac_zero_one_real`,
  `ProbabilityTheory.kolmogorovDist_twoPoint_dirac_one_real`,
  `ProbabilityTheory.tvDist_div_two_twoPoint_dirac_one_real`,
  `ProbabilityTheory.kolmogorovDist_lt_tvDist_div_two_twoPoint_dirac_one_real`,
  `ProbabilityTheory.kolmogorovDist_dirac_false_true_bool`,
  `ProbabilityTheory.kolmogorovDist_eq_tvDist_div_two_bool`: concrete attainment on `ℝ` and `Bool`
  and strict separation `kolmogorovDist μ ν = 1 / 2 < 1 = tvDist μ ν / 2` on `ℝ`.

## References

* Takashi Kamihigashi, John Stachurski, *Quantitative Convergence Rates for Stochastically
  Monotone Markov Chains*, arXiv:2409.19874 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definition and Basic Pseudometric API -/

section DefsUnconditional

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- The **Kolmogorov (monotone-observable) pseudometric** between two measures `μ` and `ν` on a
preordered measurable space `E`, defined as the supremum of `|∫ x, h x ∂μ - ∫ x, h x ∂ν|` over all
monotone measurable `[0, 1]`-valued functions `h : E → ℝ`. -/
def kolmogorovDist (μ ν : Measure E) : ℝ :=
  sSup {r : ℝ | ∃ h : E → ℝ, Monotone h ∧ Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

private def kolmogorovSet (μ ν : Measure E) : Set ℝ :=
  {r : ℝ | ∃ h : E → ℝ, Monotone h ∧ Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

private lemma zero_mem_kolmogorovSet (μ ν : Measure E) : 0 ∈ kolmogorovSet μ ν :=
  ⟨0, monotone_const, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma nonempty_kolmogorovSet (μ ν : Measure E) : (kolmogorovSet μ ν).Nonempty :=
  ⟨0, zero_mem_kolmogorovSet μ ν⟩

/-- Definitional unfolding of `ProbabilityTheory.kolmogorovDist`. -/
theorem kolmogorovDist_def (μ ν : Measure E) :
    kolmogorovDist μ ν =
      sSup {r : ℝ | ∃ h : E → ℝ, Monotone h ∧ Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by rfl

/-- Unconditional nonnegativity of `kolmogorovDist μ ν`. -/
theorem kolmogorovDist_nonneg (μ ν : Measure E) : 0 ≤ kolmogorovDist μ ν := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, rfl⟩
  exact abs_nonneg _

/-- The Kolmogorov distance from any measure `μ` to itself vanishes. -/
@[simp]
theorem kolmogorovDist_self (μ : Measure E) : kolmogorovDist μ μ = 0 := by
  have hset : kolmogorovSet μ μ = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (zero_mem_kolmogorovSet μ μ))
    rintro r ⟨_, _, _, _, rfl⟩
    simp
  change sSup (kolmogorovSet μ μ) = 0
  rw [hset, csSup_singleton]

/-- Symmetry of `kolmogorovDist`. -/
theorem kolmogorovDist_comm (μ ν : Measure E) : kolmogorovDist μ ν = kolmogorovDist ν μ := by
  change sSup (kolmogorovSet μ ν) = sSup (kolmogorovSet ν μ)
  congr 1
  ext r
  simp only [kolmogorovSet, Set.mem_ofPred_eq, abs_sub_comm]

/-- Universal upper-bound introduction rule for `kolmogorovDist`: if every monotone measurable
`[0, 1]`-valued observable `h` satisfies `|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ c`, then
`kolmogorovDist μ ν ≤ c`. -/
theorem kolmogorovDist_le_of_forall_abs_integral_sub_le {μ ν : Measure E} {c : ℝ}
    (hall : ∀ h : E → ℝ, Monotone h → Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ c) :
    kolmogorovDist μ ν ≤ c := by
  refine csSup_le (nonempty_kolmogorovSet μ ν) ?_
  rintro r ⟨h, hh_mono, hh_meas, hh_bdd, rfl⟩
  exact hall h hh_mono hh_meas hh_bdd

end DefsUnconditional

section FiniteMeasureAPI

private lemma integrable_of_unit_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) : Integrable h μ :=
  (integrable_const (1 : ℝ)).mono' hh_meas.aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_bdd x).1]
      exact (hh_bdd x).2)

private lemma integral_nonneg_and_le_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    0 ≤ ∫ x, h x ∂μ ∧ ∫ x, h x ∂μ ≤ μ.real univ := by
  refine ⟨integral_nonneg fun x ↦ (hh_bdd x).1, ?_⟩
  calc ∫ x, h x ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun x ↦ (hh_bdd x).1) (integrable_const (1 : ℝ))
          (.of_forall fun x ↦ (hh_bdd x).2)
    _ = μ.real univ := by simp

private lemma abs_integral_sub_le_max_univ {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : α → ℝ}
    (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ max (μ.real univ) (ν.real univ) := by
  obtain ⟨hμ0, hμ1⟩ := integral_nonneg_and_le_univ (μ := μ) hh_bdd
  obtain ⟨hν0, hν1⟩ := integral_nonneg_and_le_univ (μ := ν) hh_bdd
  have hmax_μ : μ.real univ ≤ max (μ.real univ) (ν.real univ) := le_max_left _ _
  have hmax_ν : ν.real univ ≤ max (μ.real univ) (ν.real univ) := le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

private lemma bddAbove_kolmogorovSet (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (kolmogorovSet μ ν) := by
  refine ⟨max (μ.real univ) (ν.real univ), ?_⟩
  rintro r ⟨_, _, _, hh_bdd, rfl⟩
  exact abs_integral_sub_le_max_univ hh_bdd

/-- For finite measures `μ` and `ν`, every monotone measurable `[0, 1]`-valued observable `h`
satisfies `|∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ kolmogorovDist μ ν`. -/
theorem abs_integral_sub_le_kolmogorovDist {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : E → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ kolmogorovDist μ ν :=
  le_csSup (bddAbove_kolmogorovSet μ ν) ⟨h, hh_mono, hh_meas, hh_bdd, rfl⟩

/-- One-sided integral bound `∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ kolmogorovDist μ ν` for finite measures
and monotone measurable `[0, 1]`-valued observables. -/
theorem integral_sub_le_kolmogorovDist {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : E → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ kolmogorovDist μ ν :=
  (le_abs_self _).trans (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd)

/-- Upper-bound characterization of `kolmogorovDist μ ν` for finite measures `μ, ν` and `0 ≤ c`. -/
theorem kolmogorovDist_le_iff {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) :
    kolmogorovDist μ ν ≤ c ↔
      ∀ h : E → ℝ, Monotone h → Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ c := by
  refine ⟨fun hle h hh_mono hh_meas hh_bdd ↦
    (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd).trans hle, fun hall ↦ ?_⟩
  refine Real.sSup_le ?_ hc
  rintro r ⟨h, hh_mono, hh_meas, hh_bdd, rfl⟩
  exact hall h hh_mono hh_meas hh_bdd

/-- **Triangle inequality** for `kolmogorovDist` on finite measures. -/
theorem kolmogorovDist_triangle (μ ν ρ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    kolmogorovDist μ ρ ≤ kolmogorovDist μ ν + kolmogorovDist ν ρ := by
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  calc |∫ x, h x ∂μ - ∫ x, h x ∂ρ|
      = |(∫ x, h x ∂μ - ∫ x, h x ∂ν) + (∫ x, h x ∂ν - ∫ x, h x ∂ρ)| := by ring_nf
    _ ≤ |∫ x, h x ∂μ - ∫ x, h x ∂ν| + |∫ x, h x ∂ν - ∫ x, h x ∂ρ| := abs_add_le _ _
    _ ≤ kolmogorovDist μ ν + kolmogorovDist ν ρ :=
        add_le_add (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd)
          (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd)

/-- Reverse triangle inequality for `kolmogorovDist` on finite measures. -/
theorem abs_kolmogorovDist_sub_le (μ ν ρ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    |kolmogorovDist μ ρ - kolmogorovDist ν ρ| ≤ kolmogorovDist μ ν :=
  abs_sub_le_iff.mpr ⟨by linarith [kolmogorovDist_triangle μ ν ρ],
    by linarith [kolmogorovDist_triangle ν μ ρ, kolmogorovDist_comm μ ν]⟩

/-- Subadditivity of `kolmogorovDist` under pairwise addition of finite measures. -/
theorem kolmogorovDist_add_le (μ₁ μ₂ ν₁ ν₂ : Measure E)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    kolmogorovDist (μ₁ + μ₂) (ν₁ + ν₂) ≤ kolmogorovDist μ₁ ν₁ + kolmogorovDist μ₂ ν₂ := by
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  rw [integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
      (integrable_of_unit_bdd hh_meas hh_bdd),
    integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
      (integrable_of_unit_bdd hh_meas hh_bdd)]
  calc |(∫ x, h x ∂μ₁ + ∫ x, h x ∂μ₂) - (∫ x, h x ∂ν₁ + ∫ x, h x ∂ν₂)|
      = |(∫ x, h x ∂μ₁ - ∫ x, h x ∂ν₁) + (∫ x, h x ∂μ₂ - ∫ x, h x ∂ν₂)| := by ring_nf
    _ ≤ |∫ x, h x ∂μ₁ - ∫ x, h x ∂ν₁| + |∫ x, h x ∂μ₂ - ∫ x, h x ∂ν₂| := abs_add_le _ _
    _ ≤ kolmogorovDist μ₁ ν₁ + kolmogorovDist μ₂ ν₂ :=
        add_le_add (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd)
          (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd)

/-- Left-additive cancellation of `kolmogorovDist` for finite measures. -/
@[simp]
theorem kolmogorovDist_add_left_cancel (ξ μ ν : Measure E)
    [IsFiniteMeasure ξ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kolmogorovDist (ξ + μ) (ξ + ν) = kolmogorovDist μ ν := by
  refine le_antisymm (by simpa only [kolmogorovDist_self, zero_add] using
    kolmogorovDist_add_le ξ μ ξ ν) ?_
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  have hsub : ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, h x ∂(ξ + μ) - ∫ x, h x ∂(ξ + ν) := by
    rw [integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
        (integrable_of_unit_bdd hh_meas hh_bdd),
      integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
        (integrable_of_unit_bdd hh_meas hh_bdd)]
    ring
  rw [hsub]
  exact abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd

/-- Positive homogeneity of `kolmogorovDist` under finite scalar multiplication `c ≠ ∞`. -/
theorem kolmogorovDist_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kolmogorovDist (c • μ) (c • ν) = c.toReal * kolmogorovDist μ ν := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simpa using ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩
  have : IsFiniteMeasure (c • ν) :=
    ⟨by simpa using ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν univ)⟩
  refine le_antisymm ?_ ?_
  · refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
    rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd) ENNReal.toReal_nonneg
  · rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
      rw [← le_div_iff₀' hpos]
      refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
      rw [le_div_iff₀' hpos]
      have hsc := abs_integral_sub_le_kolmogorovDist (μ := c • μ) (ν := c • ν)
        hh_mono hh_meas hh_bdd
      rwa [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_sub,
        abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at hsc

/-- For finite measures `μ` and `ν`, `kolmogorovDist μ ν ≤ max (μ.real Set.univ) (ν.real Set.univ)`.
-/
theorem kolmogorovDist_le_max_measureReal_univ (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kolmogorovDist μ ν ≤ max (μ.real univ) (ν.real univ) :=
  kolmogorovDist_le_of_forall_abs_integral_sub_le fun _ _ _ hh_bdd ↦
    abs_integral_sub_le_max_univ hh_bdd

/-- For probability measures `μ` and `ν`, `kolmogorovDist μ ν ≤ 1`. -/
theorem kolmogorovDist_le_one (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovDist μ ν ≤ 1 := by
  simpa using kolmogorovDist_le_max_measureReal_univ μ ν

/-- Pushforward non-expansiveness of `kolmogorovDist` along a monotone measurable map `g : E → F`.
-/
theorem kolmogorovDist_map_le {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : E → F} (hg_mono : Monotone g) (hg_meas : Measurable g) :
    kolmogorovDist (μ.map g) (ν.map g) ≤ kolmogorovDist μ ν := by
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  rw [integral_map hg_meas.aemeasurable hh_meas.aestronglyMeasurable,
    integral_map hg_meas.aemeasurable hh_meas.aestronglyMeasurable]
  exact abs_integral_sub_le_kolmogorovDist (hh_mono.comp hg_mono) (hh_meas.comp hg_meas)
    fun x ↦ hh_bdd (g x)

end FiniteMeasureAPI

/-! ### Upper-Set Layer-Cake Characterization, Stochastic Dominance, and CDF Identity -/

section UpperSetAndDominance

private lemma monotone_indicator_one_of_isUpperSet {E : Type*} [Preorder E] {U : Set E}
    (hU : IsUpperSet U) : Monotone (U.indicator (1 : E → ℝ)) := fun x y hxy ↦ by
  by_cases hx : x ∈ U
  · simp [hx, hU hxy hx]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

private lemma bdd_indicator_one {α : Type*} (s : Set α) (x : α) :
    0 ≤ s.indicator (1 : α → ℝ) x ∧ s.indicator (1 : α → ℝ) x ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma lintegral_ofReal_eq_setLIntegral_Ioo_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {h : α → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∫⁻ t in Ioo (0 : ℝ) 1, μ {x | t < h x} := by
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun x ↦ (hh_bdd x).1) hh_meas.aemeasurable]
  have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun ht ↦ lt_or_ge t 1 |>.imp_left (⟨ht, ·⟩),
      fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    disjoint_left.mpr fun _ ht₁ ht₂ ↦ not_lt_of_ge ht₂ ht₁.2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have hzero : ∫⁻ t in Ici (1 : ℝ), μ {x | t < h x} = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_).trans lintegral_zero
    have hemp : {x | t < h x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt_of_ge ((hh_bdd x).2.trans ht) hx
    simp [hemp]
  rw [hzero, add_zero]

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- For finite measures `μ` and `ν`, every measurable upper set `U` satisfies
`|μ.real U - ν.real U| ≤ kolmogorovDist μ ν`. -/
theorem abs_measureReal_upperSet_le_kolmogorovDist {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    |μ.real U - ν.real U| ≤ kolmogorovDist μ ν := by
  have h := abs_integral_sub_le_kolmogorovDist (μ := μ) (ν := ν)
    (monotone_indicator_one_of_isUpperSet hU_upper) (measurable_const.indicator hU_meas)
    (bdd_indicator_one U)
  rwa [integral_indicator_one hU_meas, integral_indicator_one hU_meas] at h

/-- **Upper-set layer-cake characterization of `kolmogorovDist`.** For finite measures `μ` and `ν`
and `0 ≤ c`, `kolmogorovDist μ ν ≤ c` holds if and only if `|μ.real U - ν.real U| ≤ c` for every
measurable upper set `U`. -/
theorem kolmogorovDist_le_iff_upperSet {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    kolmogorovDist μ ν ≤ c ↔
      ∀ U : Set E, MeasurableSet U → IsUpperSet U → |μ.real U - ν.real U| ≤ c := by
  refine ⟨fun hle U hU_meas hU_upper ↦
    (abs_measureReal_upperSet_le_kolmogorovDist hU_meas hU_upper).trans hle, fun hall ↦ ?_⟩
  have h_one_sided : ∀ (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β],
      (∀ U : Set E, MeasurableSet U → IsUpperSet U → α.real U ≤ β.real U + c) →
      ∀ h : E → ℝ, Monotone h → Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
        ∫ x, h x ∂α - ∫ x, h x ∂β ≤ c := by
    intro α β _ _ hU_le h hh_mono hh_meas hh_bdd
    have hα_int : ∫ x, h x ∂α = (∫⁻ x, ENNReal.ofReal (h x) ∂α).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (hh_bdd x).1)
        hh_meas.aestronglyMeasurable
    have hβ_int : ∫ x, h x ∂β = (∫⁻ x, ENNReal.ofReal (h x) ∂β).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (hh_bdd x).1)
        hh_meas.aestronglyMeasurable
    have htail : ∀ t : ℝ, α {x | t < h x} ≤ β {x | t < h x} + ENNReal.ofReal c := fun t ↦ by
      have hmeas_t : MeasurableSet {x | t < h x} := hh_meas measurableSet_Ioi
      have hup_t : IsUpperSet {x | t < h x} := fun _ _ hxy hx ↦ lt_of_lt_of_le hx (hh_mono hxy)
      have hof := ENNReal.ofReal_le_ofReal (hU_le {x | t < h x} hmeas_t hup_t)
      rwa [ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal, ofReal_measureReal] at hof
    have hlint : ∫⁻ x, ENNReal.ofReal (h x) ∂α ≤
        ∫⁻ x, ENNReal.ofReal (h x) ∂β + ENNReal.ofReal c := by
      rw [lintegral_ofReal_eq_setLIntegral_Ioo_one α hh_meas hh_bdd,
        lintegral_ofReal_eq_setLIntegral_Ioo_one β hh_meas hh_bdd]
      calc ∫⁻ t in Ioo (0 : ℝ) 1, α {x | t < h x}
          ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (β {x | t < h x} + ENNReal.ofReal c) :=
            lintegral_mono fun t ↦ htail t
        _ = (∫⁻ t in Ioo (0 : ℝ) 1, β {x | t < h x}) +
              ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal c :=
            lintegral_add_right _ measurable_const
        _ = (∫⁻ t in Ioo (0 : ℝ) 1, β {x | t < h x}) + ENNReal.ofReal c := by
            rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
              mul_one]
    have hβ_fin : ∫⁻ x, ENNReal.ofReal (h x) ∂β ≠ ∞ :=
      ((lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hh_bdd x).2).trans_lt (by simp)).ne
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hβ_fin, ENNReal.ofReal_ne_top⟩) hlint
    rw [ENNReal.toReal_add hβ_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc, ← hα_int,
      ← hβ_int] at htr
    linarith
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦
    abs_sub_le_iff.mpr ⟨h_one_sided μ ν (fun U hUm hUu ↦ by
        linarith [(abs_sub_le_iff.mp (hall U hUm hUu)).1]) h hh_mono hh_meas hh_bdd,
      h_one_sided ν μ (fun U hUm hUu ↦ by
        linarith [(abs_sub_le_iff.mp (hall U hUm hUu)).2]) h hh_mono hh_meas hh_bdd⟩

/-- For finite measures `μ` and `ν`, `kolmogorovDist μ ν` equals the supremum of
`|μ.real U - ν.real U|` over measurable upper sets `U`. -/
theorem kolmogorovDist_eq_sSup_upperSet (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kolmogorovDist μ ν =
      sSup {r : ℝ | ∃ U : Set E, MeasurableSet U ∧ IsUpperSet U ∧ r = |μ.real U - ν.real U|} := by
  set S := {r : ℝ | ∃ U : Set E, MeasurableSet U ∧ IsUpperSet U ∧ r = |μ.real U - ν.real U|}
  have h0 : (0 : ℝ) ∈ S := ⟨∅, .empty, isUpperSet_empty, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨kolmogorovDist μ ν, ?_⟩
    rintro r ⟨U, hU_meas, hU_upper, rfl⟩
    exact abs_measureReal_upperSet_le_kolmogorovDist hU_meas hU_upper
  refine le_antisymm ?_ (csSup_le ⟨0, h0⟩ fun r ⟨U, hU_meas, hU_upper, hr⟩ ↦
    hr ▸ abs_measureReal_upperSet_le_kolmogorovDist hU_meas hU_upper)
  exact (kolmogorovDist_le_iff_upperSet (le_csSup hbdd h0)).mpr fun U hU_meas hU_upper ↦
    le_csSup hbdd ⟨U, hU_meas, hU_upper, rfl⟩

/-- On finite measures of equal total mass, `kolmogorovDist μ ν = 0` holds if and only if `μ` and
`ν` mutually stochastically dominate one another. -/
theorem kolmogorovDist_eq_zero_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    kolmogorovDist μ ν = 0 ↔
      IsStochasticallyDominated μ ν ∧ IsStochasticallyDominated ν μ := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  rw [le_antisymm_iff, and_iff_left (kolmogorovDist_nonneg μ ν),
    kolmogorovDist_le_iff_upperSet le_rfl]
  refine ⟨fun h ↦ ⟨isStochasticallyDominated_iff.mpr ⟨hmass, fun U hUm hUu ↦ ?_⟩,
    isStochasticallyDominated_iff.mpr ⟨hmass.symm, fun U hUm hUu ↦ ?_⟩⟩, ?_⟩
  · have h0 := sub_eq_zero.mp (abs_nonpos_iff.mp (h U hUm hUu))
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ U) (measure_ne_top ν U)).mp h0.le
  · have h0 := sub_eq_zero.mp (abs_nonpos_iff.mp (h U hUm hUu))
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν U) (measure_ne_top μ U)).mp h0.ge
  · rintro ⟨h₁, h₂⟩ U hUm hUu
    have heq : μ U = ν U :=
      le_antisymm (h₁.measure_upperSet_le hUm hUu) (h₂.measure_upperSet_le hUm hUu)
    simp [measureReal_def, heq]

end UpperSetAndDominance

section FinitePartialOrderMetric

variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] [PartialOrder E]

/-- On a finite discrete partial order, `kolmogorovDist μ ν = 0 ↔ μ = ν` for finite measures of
equal total mass. -/
theorem kolmogorovDist_eq_zero_iff_eq_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    kolmogorovDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ kolmogorovDist_self μ⟩
  obtain ⟨h₁, h₂⟩ := (kolmogorovDist_eq_zero_iff_isStochasticallyDominated hmass).mp h0
  exact h₁.antisymm h₂

end FinitePartialOrderMetric

section RealLineCDF

/-- For Borel probability measures `μ` and `ν` on `ℝ` and every threshold `x : ℝ`,
`|cdf μ x - cdf ν x| ≤ kolmogorovDist μ ν`. -/
theorem abs_cdf_sub_le_kolmogorovDist (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : ℝ) :
    |cdf μ x - cdf ν x| ≤ kolmogorovDist μ ν := by
  have hdiff : |cdf μ x - cdf ν x| = |μ.real (Ioi x) - ν.real (Ioi x)| := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf μ x, Measure.measureReal_Ioi_eq_one_sub_cdf ν x,
      show (1 - cdf μ x) - (1 - cdf ν x) = -(cdf μ x - cdf ν x) by ring, abs_neg]
  rw [hdiff]
  exact abs_measureReal_upperSet_le_kolmogorovDist measurableSet_Ioi (IsUpperSet.Ioi x)

/-- **Kolmogorov–Smirnov CDF representation on `ℝ`.** For Borel probability measures `μ` and `ν` on
`ℝ`, `kolmogorovDist μ ν` equals the uniform CDF supremum `⨆ x : ℝ, |cdf μ x - cdf ν x|`. -/
theorem kolmogorovDist_eq_iSup_abs_cdf_sub (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovDist μ ν = ⨆ x : ℝ, |cdf μ x - cdf ν x| := by
  have hbdd : BddAbove (range fun x : ℝ ↦ |cdf μ x - cdf ν x|) :=
    ⟨kolmogorovDist μ ν, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_le_kolmogorovDist μ ν x⟩
  have hle_c : ∀ x : ℝ, |cdf μ x - cdf ν x| ≤ ⨆ y : ℝ, |cdf μ y - cdf ν y| := le_ciSup hbdd
  have hc_nn : 0 ≤ ⨆ x : ℝ, |cdf μ x - cdf ν x| := (abs_nonneg _).trans (hle_c 0)
  refine le_antisymm ((kolmogorovDist_le_iff_upperSet hc_nn).mpr fun U _ hU_upper ↦ ?_)
    (ciSup_le (abs_cdf_sub_le_kolmogorovDist μ ν))
  have hIoi_le : ∀ a : ℝ, |μ.real (Ioi a) - ν.real (Ioi a)| ≤ ⨆ y : ℝ, |cdf μ y - cdf ν y| := by
    intro a
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf μ a, Measure.measureReal_Ioi_eq_one_sub_cdf ν a,
      show (1 - cdf μ a) - (1 - cdf ν a) = -(cdf μ a - cdf ν a) by ring, abs_neg]
    exact hle_c a
  rcases eq_empty_or_nonempty U with rfl | hUne
  · simp [hc_nn]
  · by_cases hU_bdd : BddBelow U
    · set a : ℝ := sInf U
      have hIoi_sub : Ioi a ⊆ U := fun y hy ↦ by
        obtain ⟨z, hzU, hzy⟩ := exists_lt_of_csInf_lt hUne hy
        exact hU_upper hzy.le hzU
      have hU_sub : U ⊆ Ici a := fun y hy ↦ csInf_le hU_bdd hy
      by_cases haU : a ∈ U
      · have hU_eq : U = Ici a :=
          Subset.antisymm hU_sub fun y hy ↦
            (eq_or_lt_of_le hy).elim (fun h ↦ h ▸ haU) (fun h ↦ hIoi_sub h)
        rw [hU_eq]
        let seq : ℕ → Set ℝ := fun n ↦ Ioi (a - 1 / ((n : ℝ) + 1))
        have hanti : Antitone seq := fun m n hmn x hx ↦
          lt_of_le_of_lt (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)) a) hx
        have hinter : (⋂ n : ℕ, seq n) = Ici a := by
          ext x
          simp only [seq, mem_iInter, mem_Ioi, mem_Ici]
          refine ⟨fun hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hx n ↦ by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          linarith [hx n]
        have htend : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
            Tendsto (fun n ↦ ρ.real (seq n)) atTop (𝓝 (ρ.real (Ici a))) := fun ρ _ ↦ by
          simp only [measureReal_def, ← hinter]
          exact (ENNReal.continuousAt_toReal (measure_ne_top ρ _)).tendsto.comp
            (tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) hanti
              ⟨0, measure_ne_top ρ _⟩)
        exact le_of_tendsto ((htend μ).sub (htend ν)).abs (Eventually.of_forall fun _ ↦ hIoi_le _)
      · have hU_eq : U = Ioi a :=
          Subset.antisymm (fun y hy ↦ lt_of_le_of_ne (hU_sub hy) fun h ↦ haU (h ▸ hy)) hIoi_sub
        rw [hU_eq]
        exact hIoi_le a
    · have hU_univ : U = univ := eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hyU, hyx⟩ := not_bddBelow_iff.mp hU_bdd x
        exact hU_upper hyx.le hyU
      simp [hU_univ, hc_nn]

/-- On Borel probability measures on `ℝ`, `kolmogorovDist μ ν = 0` holds if and only if `μ = ν`. -/
theorem kolmogorovDist_eq_zero_iff_eq_real (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ kolmogorovDist_self μ⟩
  obtain ⟨h₁, h₂⟩ := (kolmogorovDist_eq_zero_iff_isStochasticallyDominated (by simp)).mp h0
  apply Measure.eq_of_cdf
  ext x
  exact le_antisymm ((isStochasticallyDominated_iff_cdf_le ν μ).mp h₂ x)
    ((isStochasticallyDominated_iff_cdf_le μ ν).mp h₁ x)

end RealLineCDF

/-! ### Total Variation Domination, Monotone Kernels, and Discrete-Order Coincidence -/

section TotalVariationAndKernels

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- **Total variation domination of `kolmogorovDist`** (requiring no diagonal measurability on `E`):
for any finite measure `μ` and any measure `ν` of equal total mass `μ Set.univ = ν Set.univ`,
`kolmogorovDist μ ν ≤ tvDist μ ν / 2`. Proved via the Jordan–Hahn overlap decomposition
`μ = (μ ⊓ ν) + P`, `ν = (μ ⊓ ν) + N`. -/
theorem kolmogorovDist_le_tvDist_div_two {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    kolmogorovDist μ ν ≤ tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  let σ : Measure E := μ ⊓ ν
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  let P : Measure E := μ - σ
  let N : Measure E := ν - σ
  have : IsFiniteMeasure P := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure N := isFiniteMeasure_of_le ν Measure.sub_le
  have hμ_decomp : σ + P = μ :=
    (add_comm σ P).trans (Measure.sub_add_cancel_of_le inf_le_left)
  have hν_decomp : σ + N = ν :=
    (add_comm σ N).trans (Measure.sub_add_cancel_of_le inf_le_right)
  have hPN_univ : P.real univ = N.real univ := by
    simp only [measureReal_def, P, N, σ, sub_inf_univ_eq hmass]
  have htv : tvDist μ ν / 2 = P.real univ := by
    have h2 := tvDist_eq_two_mul_sub_inf_real_univ hmass
    linarith
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h _ hh_meas hh_bdd ↦ ?_
  have hμ_int : ∫ x, h x ∂μ = ∫ x, h x ∂σ + ∫ x, h x ∂P := by
    conv_lhs => rw [← hμ_decomp]
    exact integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
      (integrable_of_unit_bdd hh_meas hh_bdd)
  have hν_int : ∫ x, h x ∂ν = ∫ x, h x ∂σ + ∫ x, h x ∂N := by
    conv_lhs => rw [← hν_decomp]
    exact integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
      (integrable_of_unit_bdd hh_meas hh_bdd)
  obtain ⟨hP0, hP1⟩ := integral_nonneg_and_le_univ (μ := P) hh_bdd
  obtain ⟨hN0, hN1⟩ := integral_nonneg_and_le_univ (μ := N) hh_bdd
  rw [hμ_int, hν_int, htv]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Contraction of `kolmogorovDist` under stochastically monotone Markov kernels.** If
`κ : Kernel E F` is a stochastically monotone Markov kernel, then pushing finite measures `μ` and
`ν` forward through `κ` does not increase `kolmogorovDist`. -/
theorem IsStochasticallyMonotoneKernel.kolmogorovDist_comp_le {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kolmogorovDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ kolmogorovDist μ ν := by
  refine (kolmogorovDist_le_iff_upperSet (kolmogorovDist_nonneg μ ν)).mpr
    fun V hV_meas hV_upper ↦ ?_
  let g : E → ℝ := fun x ↦ (κ x).real V
  have hg_mono : Monotone g := fun _ _ hxy ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (hκ.measure_upperSet_mono hV_meas hV_upper hxy)
  have hg_meas : Measurable g := (κ.measurable_coe hV_meas).ennreal_toReal
  have hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ V)).trans_eq (probReal_univ (μ := κ x))⟩
  have hbind : ∀ ρ : Measure E, [IsFiniteMeasure ρ] → (κ ∘ₘ ρ).real V = ∫ x, g x ∂ρ := by
    intro ρ _
    rw [measureReal_def, Measure.bind_apply hV_meas κ.aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (hg_bdd x).1)
        hg_meas.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ (ofReal_measureReal (μ := κ x) (s := V)).symm
  rw [hbind μ, hbind ν]
  exact abs_integral_sub_le_kolmogorovDist hg_mono hg_meas hg_bdd

/-- Multi-step contraction of `kolmogorovDist` along natural iterates `κ ^ n` of a stochastically
monotone Markov kernel `κ` on `E`. -/
theorem IsStochasticallyMonotoneKernel.kolmogorovDist_pow_comp_le {κ : Kernel E E}
    [IsMarkovKernel κ] (hκ : IsStochasticallyMonotoneKernel κ) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    kolmogorovDist (((κ ^ n : Kernel E E)) ∘ₘ μ) (((κ ^ n : Kernel E E)) ∘ₘ ν) ≤
      kolmogorovDist μ ν :=
  (hκ.pow n).kolmogorovDist_comp_le μ ν

/-- When the preorder on `E` reduces to equality (`∀ x y : E, x ≤ y ↔ x = y`), every transition
kernel `κ : Kernel E F` is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_of_le_iff_eq {κ : Kernel E F}
    (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    IsStochasticallyMonotoneKernel κ :=
  isStochasticallyMonotoneKernel_iff.mpr fun x y hxy ↦ by
    obtain rfl := (heq x y).mp hxy
    exact IsStochasticallyDominated.refl (κ x)

/-- **Exact coincidence with total variation on discrete preorders** (requiring no `[MeasurableEq]`
on `E`): when `μ` is finite, `μ Set.univ = ν Set.univ`, and `x ≤ y ↔ x = y` holds for all
`x, y : E`, one has `kolmogorovDist μ ν = tvDist μ ν / 2`. -/
theorem kolmogorovDist_eq_tvDist_div_two_of_le_iff_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    kolmogorovDist μ ν = tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine le_antisymm (kolmogorovDist_le_tvDist_div_two hmass) ?_
  refine (tvDist_div_two_le_iff hmass (kolmogorovDist_nonneg μ ν)).mpr fun A hA ↦ ?_
  have hmono : Monotone (A.indicator (1 : E → ℝ)) := fun x y hxy ↦ by rw [(heq x y).mp hxy]
  have hle := abs_integral_sub_le_kolmogorovDist (μ := μ) (ν := ν) hmono
    (measurable_const.indicator hA) (bdd_indicator_one A)
  rwa [integral_indicator_one hA, integral_indicator_one hA] at hle

end TotalVariationAndKernels

/-! ### Transport-Plan and Random-Variable (`HasLaw`) Coupling Bounds -/

private lemma hasLaw_integrable_and_integral {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E} {ρ : Measure E} (hZ : HasLaw Z ρ P)
    {h : E → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    Integrable (fun ω ↦ h (Z ω)) P ∧ ∫ x, h x ∂ρ = ∫ ω, h (Z ω) ∂P := by
  have : IsFiniteMeasure ρ := hZ.isFiniteMeasure_iff.mp ‹_›
  exact ⟨(integrable_map_measure hh_meas.aestronglyMeasurable hZ.aemeasurable).mp
    (hZ.map_eq.symm ▸ integrable_of_unit_bdd hh_meas hh_bdd),
    by rw [← hZ.map_eq, integral_map hZ.aemeasurable hh_meas.aestronglyMeasurable]⟩

section CouplingBounds

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Preorder E]

/-- **One-sided transport-plan coupling bound.** For finite measures `μ` and `ν`, a coupling `π` of
`μ` and `ν`, a measurable order graph `{z : E × E | z.1 ≤ z.2}`, and a monotone measurable
`[0, 1]`-valued observable `h : E → ℝ`, one has
`∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ π.real {z : E × E | ¬ z.1 ≤ z.2}`. -/
theorem integral_sub_integral_le_measureReal_not_le {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hπ : IsCoupling π μ ν)
    (hmeas : MeasurableSet {z : E × E | z.1 ≤ z.2}) {h : E → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ π.real {z : E × E | ¬ z.1 ≤ z.2} := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hint_fst : Integrable (fun z : E × E ↦ h z.1) π :=
    hπ.integrable_comp_fst (integrable_of_unit_bdd hh_meas hh_bdd)
  have hint_snd : Integrable (fun z : E × E ↦ h z.2) π :=
    hπ.integrable_comp_snd (integrable_of_unit_bdd hh_meas hh_bdd)
  have hmeas_compl : MeasurableSet {z : E × E | ¬ z.1 ≤ z.2} := hmeas.compl
  rw [← hπ.integral_comp_fst hh_meas.aestronglyMeasurable,
    ← hπ.integral_comp_snd hh_meas.aestronglyMeasurable,
    ← integral_sub hint_fst hint_snd, ← integral_indicator_one hmeas_compl]
  refine integral_mono (hint_fst.sub hint_snd)
    ((integrable_const (1 : ℝ)).indicator hmeas_compl) fun z ↦ ?_
  change h z.1 - h z.2 ≤ ({z : E × E | ¬ z.1 ≤ z.2}.indicator (1 : E × E → ℝ)) z
  by_cases hz : z.1 ≤ z.2
  · rw [indicator_of_notMem (show z ∉ {z : E × E | ¬ z.1 ≤ z.2} from not_not.mpr hz)]
    linarith [hh_mono hz]
  · rw [indicator_of_mem (show z ∈ {z : E × E | ¬ z.1 ≤ z.2} from hz), Pi.one_apply]
    linarith [(hh_bdd z.1).2, (hh_bdd z.2).1]

/-- **Two-sided transport-plan coupling bound for `kolmogorovDist`.** For finite measures `μ` and
`ν`, a coupling `π` of `μ` and `ν`, and a measurable order graph `{z : E × E | z.1 ≤ z.2}`,
`kolmogorovDist μ ν ≤ max (π.real {z | ¬ z.1 ≤ z.2}) (π.real {z | ¬ z.2 ≤ z.1})`. -/
theorem kolmogorovDist_le_max_measureReal_not_le {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hπ : IsCoupling π μ ν)
    (hmeas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    kolmogorovDist μ ν ≤
      max (π.real {z : E × E | ¬ z.1 ≤ z.2}) (π.real {z : E × E | ¬ z.2 ≤ z.1}) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hmeas_compl : MeasurableSet {z : E × E | ¬ z.1 ≤ z.2} := hmeas.compl
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  have h₁ := integral_sub_integral_le_measureReal_not_le hπ hmeas hh_mono hh_meas hh_bdd
  have h₂ := integral_sub_integral_le_measureReal_not_le hπ.swap hmeas hh_mono hh_meas hh_bdd
  have hswap_eq : (π.map Prod.swap).real {z : E × E | ¬ z.1 ≤ z.2} =
      π.real {z : E × E | ¬ z.2 ≤ z.1} := by
    rw [measureReal_def, Measure.map_apply measurable_swap hmeas_compl, measureReal_def]; rfl
  rw [hswap_eq] at h₂
  exact abs_sub_le_iff.mpr ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_right _ _)⟩

/-- **One-sided random-variable (`HasLaw`) coupling bound.** If `X` and `Y` have laws `μ` and `ν`
under a finite measure `P`, `{ω | ¬ X ω ≤ Y ω}` is measurable, and `h : E → ℝ` is monotone,
measurable, and `[0, 1]`-valued, then `∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ P.real {ω | ¬ X ω ≤ Y ω}`. -/
theorem integral_sub_integral_le_measureReal_not_le_of_hasLaw {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → E} {μ ν : Measure E} (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hmeas : MeasurableSet {ω | ¬ X ω ≤ Y ω}) {h : E → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ P.real {ω | ¬ X ω ≤ Y ω} := by
  obtain ⟨hint_X, heq_X⟩ := hasLaw_integrable_and_integral hX hh_meas hh_bdd
  obtain ⟨hint_Y, heq_Y⟩ := hasLaw_integrable_and_integral hY hh_meas hh_bdd
  rw [heq_X, heq_Y, ← integral_sub hint_X hint_Y, ← integral_indicator_one hmeas]
  refine integral_mono (hint_X.sub hint_Y) ((integrable_const (1 : ℝ)).indicator hmeas) fun ω ↦ ?_
  change h (X ω) - h (Y ω) ≤ ({ω : Ω | ¬ X ω ≤ Y ω}.indicator (1 : Ω → ℝ)) ω
  by_cases hω : X ω ≤ Y ω
  · rw [indicator_of_notMem (show ω ∉ {ω : Ω | ¬ X ω ≤ Y ω} from not_not.mpr hω)]
    linarith [hh_mono hω]
  · rw [indicator_of_mem (show ω ∈ {ω : Ω | ¬ X ω ≤ Y ω} from hω), Pi.one_apply]
    linarith [(hh_bdd (X ω)).2, (hh_bdd (Y ω)).1]

/-- **Two-sided random-variable (`HasLaw`) coupling bound for `kolmogorovDist`.** If `X` and `Y`
have laws `μ` and `ν` under a finite measure `P` and both order-violation events
`{ω | ¬ X ω ≤ Y ω}` and `{ω | ¬ Y ω ≤ X ω}` are measurable, then
`kolmogorovDist μ ν ≤ max (P.real {ω | ¬ X ω ≤ Y ω}) (P.real {ω | ¬ Y ω ≤ X ω})`. -/
theorem kolmogorovDist_le_max_measureReal_not_le_of_hasLaw {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → E} {μ ν : Measure E} (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hXY : MeasurableSet {ω | ¬ X ω ≤ Y ω}) (hYX : MeasurableSet {ω | ¬ Y ω ≤ X ω}) :
    kolmogorovDist μ ν ≤ max (P.real {ω | ¬ X ω ≤ Y ω}) (P.real {ω | ¬ Y ω ≤ X ω}) := by
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  have h₁ := integral_sub_integral_le_measureReal_not_le_of_hasLaw hX hY hXY hh_mono hh_meas hh_bdd
  have h₂ := integral_sub_integral_le_measureReal_not_le_of_hasLaw hY hX hYX hh_mono hh_meas hh_bdd
  exact abs_sub_le_iff.mpr ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_right _ _)⟩

/-- One-sided disordered coupling bound when `X ≤ᵐ[P] Y`: if `X` and `Y` have laws `μ` and `ν`
under a finite measure `P`, `X ω ≤ Y ω` holds `P`-almost everywhere, and `{ω | ¬ Y ω ≤ X ω}` is
measurable, then `kolmogorovDist μ ν ≤ P.real {ω | ¬ Y ω ≤ X ω}`. -/
theorem kolmogorovDist_le_measureReal_not_le_of_ae_le_of_hasLaw {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → E} {μ ν : Measure E}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω)
    (hYX : MeasurableSet {ω | ¬ Y ω ≤ X ω}) :
    kolmogorovDist μ ν ≤ P.real {ω | ¬ Y ω ≤ X ω} := by
  refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
  obtain ⟨hint_X, heq_X⟩ := hasLaw_integrable_and_integral hX hh_meas hh_bdd
  obtain ⟨hint_Y, heq_Y⟩ := hasLaw_integrable_and_integral hY hh_meas hh_bdd
  have h₁ : ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ 0 := by
    rw [heq_X, heq_Y, sub_nonpos]
    exact integral_mono_ae hint_X hint_Y (hXY.mono fun _ hω ↦ hh_mono hω)
  have h₂ := integral_sub_integral_le_measureReal_not_le_of_hasLaw hY hX hYX hh_mono hh_meas hh_bdd
  exact abs_sub_le_iff.mpr ⟨h₁.trans measureReal_nonneg, h₂⟩

end CouplingBounds

/-! ### Concrete Attainment and Strict-Separation Witnesses on `ℝ` and `Bool` -/

section DiracGeneral

/-- Whenever `¬ b ≤ a` and the principal filter `Set.Ici b` is measurable, the Dirac probability
measures `δ_a` and `δ_b` are at maximal Kolmogorov distance `1`. -/
theorem kolmogorovDist_dirac_of_not_le {E : Type*} [MeasurableSpace E] [Preorder E]
    {a b : E} (hnot : ¬ b ≤ a) (hmeas : MeasurableSet (Ici b)) :
    kolmogorovDist (Measure.dirac a) (Measure.dirac b) = 1 := by
  refine le_antisymm (kolmogorovDist_le_one _ _) ?_
  have hle := abs_measureReal_upperSet_le_kolmogorovDist
    (μ := Measure.dirac a) (ν := Measure.dirac b) hmeas (IsUpperSet.Ici b)
  have ha : (Measure.dirac a).real (Ici b) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' a hmeas]
    simp [mem_Ici, hnot]
  have hb : (Measure.dirac b).real (Ici b) = 1 := by
    rw [measureReal_def, Measure.dirac_apply' b hmeas]
    simp
  simpa [ha, hb] using hle

/-- In a partial order where `Set.Ici b` is measurable, `a < b` implies
`kolmogorovDist (Measure.dirac a) (Measure.dirac b) = 1`. -/
theorem kolmogorovDist_dirac_of_lt {E : Type*} [MeasurableSpace E] [PartialOrder E]
    {a b : E} (hab : a < b) (hmeas : MeasurableSet (Ici b)) :
    kolmogorovDist (Measure.dirac a) (Measure.dirac b) = 1 :=
  kolmogorovDist_dirac_of_not_le (not_le_of_gt hab) hmeas

end DiracGeneral

section RealWitnesses

/-- Concrete Dirac attainment on `ℝ`:
`kolmogorovDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 1`. -/
theorem kolmogorovDist_dirac_zero_one_real :
    kolmogorovDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 1 :=
  kolmogorovDist_dirac_of_lt zero_lt_one measurableSet_Ici

/-- Exact Kolmogorov distance `1 / 2` between the symmetric two-point mixture
`μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and the central point mass `ν = δ_1` on `ℝ`. -/
theorem kolmogorovDist_twoPoint_dirac_one_real :
    kolmogorovDist
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      (Measure.dirac (1 : ℝ)) = 1 / 2 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hprob_μ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  refine le_antisymm ?_ ?_
  · refine kolmogorovDist_le_of_forall_abs_integral_sub_le fun h hh_mono hh_meas hh_bdd ↦ ?_
    have hfin₀ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
    have hfin₂ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)) := ⟨by simp⟩
    have hint_μ : ∫ x, h x ∂μ = (1 / 2 : ℝ) * h 0 + (1 / 2 : ℝ) * h 2 := by
      rw [integral_add_measure (integrable_of_unit_bdd hh_meas hh_bdd)
          (integrable_of_unit_bdd hh_meas hh_bdd),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv, one_div]
    rw [hint_μ, integral_dirac]
    have h01 : h 0 ≤ h 1 := hh_mono zero_le_one
    have h12 : h 1 ≤ h 2 := hh_mono one_le_two
    exact abs_le.mpr ⟨by linarith [(hh_bdd 0).1, (hh_bdd 1).2],
      by linarith [(hh_bdd 1).1, (hh_bdd 2).2]⟩
  · have hle := abs_measureReal_upperSet_le_kolmogorovDist (μ := μ) (ν := Measure.dirac (1 : ℝ))
      (measurableSet_Ici (a := (2 : ℝ))) (IsUpperSet.Ici 2)
    have hμ_Ici : μ.real (Ici (2 : ℝ)) = 1 / 2 := by
      have hval : μ (Ici (2 : ℝ)) = 2⁻¹ := by
        simp [μ, Measure.dirac_apply' _ measurableSet_Ici, show ¬ (2 : ℝ) ≤ 0 by norm_num]
      rw [measureReal_def, hval, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have hν_Ici : (Measure.dirac (1 : ℝ)).real (Ici (2 : ℝ)) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' (1 : ℝ) measurableSet_Ici]
      simp [show ¬ (2 : ℝ) ≤ 1 by norm_num]
    rw [hμ_Ici, hν_Ici] at hle; norm_num at hle; exact hle

/-- Probability-scale total variation distance `tvDist μ ν / 2 = 1` between
`μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and `ν = δ_1` on `ℝ`. -/
theorem tvDist_div_two_twoPoint_dirac_one_real :
    tvDist ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      (Measure.dirac (1 : ℝ)) / 2 = 1 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hprob_μ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  refine le_antisymm ((tvDist_div_two_le_iff (by simp) zero_le_one).mpr fun A _ ↦ ?_) ?_
  · have hμA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hμA1 : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have hνA0 : 0 ≤ (Measure.dirac (1 : ℝ)).real A := measureReal_nonneg
    have hνA1 : (Measure.dirac (1 : ℝ)).real A ≤ 1 :=
      (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hle := abs_measureReal_sub_le_tvDist_div_two (μ := μ) (ν := Measure.dirac (1 : ℝ))
      (by simp) (measurableSet_singleton (1 : ℝ))
    have hμ1 : μ.real {(1 : ℝ)} = 0 := by
      have h0 : μ {(1 : ℝ)} = 0 := by
        simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
          show (0 : ℝ) ≠ 1 by norm_num, show (2 : ℝ) ≠ 1 by norm_num]
      simp [measureReal_def, h0]
    have hν1 : (Measure.dirac (1 : ℝ)).real {(1 : ℝ)} = 1 := by
      rw [measureReal_def, Measure.dirac_apply_of_mem (mem_singleton (1 : ℝ))]; simp
    rw [hμ1, hν1] at hle; norm_num at hle; exact hle

/-- **Strict separation of `kolmogorovDist` from `tvDist / 2` on `ℝ`**: for
`μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and `ν = δ_1`, `kolmogorovDist μ ν = 1 / 2 < 1 = tvDist μ ν / 2`. -/
theorem kolmogorovDist_lt_tvDist_div_two_twoPoint_dirac_one_real :
    kolmogorovDist ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      (Measure.dirac (1 : ℝ)) <
    tvDist ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      (Measure.dirac (1 : ℝ)) / 2 := by
  rw [kolmogorovDist_twoPoint_dirac_one_real, tvDist_div_two_twoPoint_dirac_one_real]; norm_num

/-- Existence of Borel probability measures on `ℝ` strictly separating `kolmogorovDist` from
`tvDist / 2`. -/
theorem exists_kolmogorovDist_lt_tvDist_div_two_real :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      kolmogorovDist μ ν = 1 / 2 ∧ tvDist μ ν / 2 = 1 ∧
      kolmogorovDist μ ν < tvDist μ ν / 2 :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2,
    Measure.dirac (1 : ℝ), ⟨by simp [ENNReal.inv_two_add_inv_two]⟩, inferInstance,
    kolmogorovDist_twoPoint_dirac_one_real, tvDist_div_two_twoPoint_dirac_one_real,
    kolmogorovDist_lt_tvDist_div_two_twoPoint_dirac_one_real⟩

end RealWitnesses

section BoolWitnesses

/-- Concrete Dirac attainment on `Bool`:
`kolmogorovDist (Measure.dirac false) (Measure.dirac true) = 1`. -/
theorem kolmogorovDist_dirac_false_true_bool :
    kolmogorovDist (Measure.dirac false) (Measure.dirac true) = 1 :=
  kolmogorovDist_dirac_of_lt Bool.false_lt_true MeasurableSet.of_discrete

/-- On the two-point linearly ordered space `Bool`, the Kolmogorov distance between any finite
measure `μ` and equal-mass measure `ν` equals `|μ.real {true} - ν.real {true}|`. -/
theorem kolmogorovDist_eq_abs_measureReal_true_bool {μ ν : Measure Bool} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    kolmogorovDist μ ν = |μ.real {true} - ν.real {true}| := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have htrue_up : IsUpperSet ({true} : Set Bool) := fun a _ hab ha ↦ by
    subst ha
    exact top_unique hab
  refine le_antisymm ?_
    (abs_measureReal_upperSet_le_kolmogorovDist MeasurableSet.of_discrete htrue_up)
  refine (kolmogorovDist_le_iff_upperSet (abs_nonneg _)).mpr fun U _ hU_up ↦ ?_
  have hreal_univ : μ.real univ = ν.real univ := by rw [measureReal_def, measureReal_def, hmass]
  by_cases hf : false ∈ U
  · have hU_univ : U = univ := eq_univ_of_forall fun b ↦ hU_up (Bool.false_le b) hf
    rw [hU_univ, hreal_univ, sub_self, abs_zero]
    exact abs_nonneg _
  · by_cases ht : true ∈ U
    · have hU_true : U = {true} := by ext b; cases b <;> simp [hf, ht]
      rw [hU_true]
    · have hU_empty : U = ∅ := by ext b; cases b <;> simp [hf, ht]
      simp [hU_empty]

/-- On `Bool`, `kolmogorovDist μ ν` coincides with `tvDist μ ν / 2` for all finite measures of
equal total mass (contrasting with three-point support on `ℝ`). -/
theorem kolmogorovDist_eq_tvDist_div_two_bool {μ ν : Measure Bool} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    kolmogorovDist μ ν = tvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine le_antisymm (kolmogorovDist_le_tvDist_div_two hmass) ?_
  rw [kolmogorovDist_eq_abs_measureReal_true_bool hmass]
  refine (tvDist_div_two_le_iff hmass (abs_nonneg _)).mpr fun A _ ↦ ?_
  have hreal_univ : μ.real univ = ν.real univ := by rw [measureReal_def, measureReal_def, hmass]
  by_cases hf : false ∈ A <;> by_cases ht : true ∈ A
  · have hA : A = univ := by ext b; cases b <;> simp [hf, ht]
    rw [hA, hreal_univ, sub_self, abs_zero]
    exact abs_nonneg _
  · have hA : A = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp [hf, ht]
    rw [hA, measureReal_compl MeasurableSet.of_discrete,
      measureReal_compl MeasurableSet.of_discrete, hreal_univ]
    exact le_of_eq (by rw [show (ν.real univ - μ.real {true}) - (ν.real univ - ν.real {true}) =
      -(μ.real {true} - ν.real {true}) by ring, abs_neg])
  · have hA : A = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hA]
  · have hA : A = ∅ := by ext b; cases b <;> simp [hf, ht]
    simp [hA]

/-- On `Bool`, the uniform Bernoulli law `2⁻¹ • δ_false + 2⁻¹ • δ_true` has Kolmogorov distance
`1 / 2` from `δ_true`. -/
theorem kolmogorovDist_twoPoint_dirac_true_bool :
    kolmogorovDist
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true)
      (Measure.dirac true) = 1 / 2 := by
  set μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hμ_univ : μ univ = 1 := by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, ENNReal.inv_two_add_inv_two]
  have hprob_μ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  rw [kolmogorovDist_eq_abs_measureReal_true_bool (hμ_univ.trans measure_univ.symm)]
  have hμ_true : μ.real {true} = 1 / 2 := by
    have hval : μ {true} = 2⁻¹ := by
      simp [μ, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := {true}))]
    rw [measureReal_def, hval, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hν_true : (Measure.dirac true).real {true} = 1 := by
    rw [measureReal_def, Measure.dirac_apply_of_mem (mem_singleton true)]; simp
  rw [hμ_true, hν_true]; norm_num

end BoolWitnesses

end ProbabilityTheory
