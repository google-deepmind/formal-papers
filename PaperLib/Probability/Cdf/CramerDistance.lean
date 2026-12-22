module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cramér Distance, Hilbert Geometry of Cumulative Distribution Functions, and Cramér Projection

This module develops the `L²` Cramér geometry of Borel probability measures on `ℝ` and the
orthogonal categorical Cramér projection onto finite strictly increasing support grids, proved
entirely under standard Lean axioms (following Harald Cramér, 1928; Gábor J. Székely, 2003;
Mark Rowland, Marc G. Bellemare, Will Dabney, Rémi Munos, and Yee Whye Teh, 2018; and
Marc G. Bellemare, Will Dabney, and Mark Rowland, *Distributional Reinforcement Learning*, 2023).

## Main declarations

* `ProbabilityTheory.centeredCdf`, `ProbabilityTheory.HasFiniteCramerNorm`,
  `ProbabilityTheory.hasFiniteCramerNorm_of_support_Icc`: Heaviside-centered cumulative
  distribution profile and finite `L²` Cramér norm.
* `ProbabilityTheory.cramerDistSq`, `ProbabilityTheory.cramerDist`,
  `ProbabilityTheory.cramerInner`, `ProbabilityTheory.abs_cramerInner_le_mul_cramerDist`,
  `ProbabilityTheory.cramerDist_triangle`, `ProbabilityTheory.cramerDistSq_convexComb`,
  `ProbabilityTheory.cramerDistSq_convexComb_le`, `ProbabilityTheory.cramerDist_eq_zero_iff`:
  Cramér Hilbert geometry, convex-mixture expansion, and probability measure identifiability.
* `ProbabilityTheory.cdf_map_affine`, `ProbabilityTheory.HasFiniteCramerNorm.map_affine`,
  `ProbabilityTheory.cramerDistSq_map_affine`, `ProbabilityTheory.cramerDist_map_affine`: positive
  affine bootstrap pushforward homogeneity.
* `ProbabilityTheory.categoricalSupportMeasure`, `ProbabilityTheory.categoricalCramerCumWeight`,
  `ProbabilityTheory.categoricalCramerWeights`, `ProbabilityTheory.categoricalCramerProj`:
  finite-grid categorical laws and orthogonal Cramér projection.
* `ProbabilityTheory.cdf_categoricalCramerProj_of_mem_Ico`,
  `ProbabilityTheory.categoricalCramerProj_categoricalSupportMeasure`,
  `ProbabilityTheory.categoricalCramerProj_convexComb`,
  `ProbabilityTheory.categoricalCramerProj_sum_smul`,
  `ProbabilityTheory.cramerDistSq_categoricalCramerProj_le`,
  `ProbabilityTheory.cramerDistSq_pythagorean_categoricalCramerProj`,
  `ProbabilityTheory.integral_id_categoricalCramerProj_of_measure_compl_Icc_eq_zero`,
  `ProbabilityTheory.isClosedEmbedding_categoricalCenteredCdfLp`,
  `ProbabilityTheory.exists_tendsto_of_cauchy_cramerDist`,
  `ProbabilityTheory.categoricalCramerProj_dirac_of_mem_Icc`,
  `ProbabilityTheory.integral_id_categoricalCramerProj_dirac_ne_of_last_lt`: exact grid CDF,
  idempotence, mixture affinity, non-expansiveness, Pythagorean optimality, mean preservation,
  `L²` simplex completeness, Dirac linear interpolation, and boundary counterexample.

## References

* Leif Döring, Benedikt Wille, Maximilian Birr, Mihail Bîrsan, Martin Slowik, *ADDQ: Adaptive
  Distributional Double Q-Learning*, arXiv:2506.19478 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Centered cumulative distribution profile and finite Cramér norm -/

/-- Heaviside-centered cumulative distribution profile `cdf μ x - 1_{[0, ∞)}(x)`. -/
def centeredCdf (μ : Measure ℝ) (x : ℝ) : ℝ := cdf μ x - if 0 ≤ x then 1 else 0

/-- Function-level unfolding of `ProbabilityTheory.centeredCdf`. -/
theorem centeredCdf_def (μ : Measure ℝ) :
    centeredCdf μ = fun x ↦ cdf μ x - if 0 ≤ x then 1 else 0 := (rfl)

@[simp, grind =] theorem centeredCdf_apply (μ : Measure ℝ) (x : ℝ) :
    centeredCdf μ x = cdf μ x - if 0 ≤ x then 1 else 0 := (rfl)

/-- Subtracting two centered profiles cancels the reference step and gives `cdf μ x - cdf ν x`. -/
@[grind =] theorem centeredCdf_sub_centeredCdf (μ ν : Measure ℝ) (x : ℝ) :
    centeredCdf μ x - centeredCdf ν x = cdf μ x - cdf ν x := sub_sub_sub_cancel_right _ _ _

/-- For every Borel measure `μ` on `ℝ`, `ProbabilityTheory.centeredCdf μ` is Borel measurable. -/
@[fun_prop] theorem measurable_centeredCdf (μ : Measure ℝ) : Measurable (centeredCdf μ) :=
  (monotone_cdf μ).measurable.sub (Measurable.ite measurableSet_Ici measurable_const
    measurable_const)

/-- Every centered cumulative distribution profile is bounded by `1` in absolute value. -/
theorem abs_centeredCdf_le_one (μ : Measure ℝ) (x : ℝ) : |centeredCdf μ x| ≤ 1 := by
  rw [centeredCdf_apply]; have h0 := cdf_nonneg μ x; have h1 := cdf_le_one μ x
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Predicate asserting that `ProbabilityTheory.centeredCdf μ` belongs to `L²(ℝ, volume)`. -/
def HasFiniteCramerNorm (μ : Measure ℝ) : Prop := MemLp (centeredCdf μ) 2 (volume : Measure ℝ)

/-- Propositional unfolding of `ProbabilityTheory.HasFiniteCramerNorm`. -/
theorem hasFiniteCramerNorm_def (μ : Measure ℝ) :
    HasFiniteCramerNorm μ = MemLp (centeredCdf μ) 2 (volume : Measure ℝ) := (rfl)

@[simp, grind =] theorem hasFiniteCramerNorm_iff (μ : Measure ℝ) :
    HasFiniteCramerNorm μ ↔ MemLp (centeredCdf μ) 2 (volume : Measure ℝ) := Iff.rfl

/-- Characterization of `HasFiniteCramerNorm` by Lebesgue integrability of `centeredCdf μ ^ 2`. -/
theorem hasFiniteCramerNorm_iff_integrable_sq (μ : Measure ℝ) :
    HasFiniteCramerNorm μ ↔ Integrable (fun x ↦ centeredCdf μ x ^ 2) (volume : Measure ℝ) :=
  memLp_two_iff_integrable_sq (measurable_centeredCdf μ).aestronglyMeasurable

private lemma memLp_two_of_support_subset_Icc {f : ℝ → ℝ} (hf : Measurable f) (C a b : ℝ)
    (hC : ∀ x, |f x| ≤ C) (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hdom : Integrable ((Set.Icc a b).indicator fun _ : ℝ ↦ C ^ 2) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrable_const (C ^ 2))
  refine hdom.mono' (hf.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]
    have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hC0] using hC x)
  · simp [hx, hsupp x hx]

private lemma cdf_eq_zero_of_compl_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b x : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hx : x < a) : cdf μ x = 0 :=
  Measure.cdf_eq_zero_of_ae_lt μ ((ae_iff.mpr hμ).mono fun _ hy ↦ hx.trans_le hy.1)

private lemma cdf_eq_one_of_compl_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b x : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hx : b ≤ x) : cdf μ x = 1 :=
  Measure.cdf_eq_one_of_ae_le μ ((ae_iff.mpr hμ).mono fun _ hy ↦ hy.2.trans hx)

/-- Every Borel probability measure carried on `Set.Icc a b` has finite Cramér norm. -/
theorem hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : μ (Set.Icc a b)ᶜ = 0) : HasFiniteCramerNorm μ := by
  refine memLp_two_of_support_subset_Icc (measurable_centeredCdf μ) 1 (min a 0) (max b 0)
    (abs_centeredCdf_le_one μ) fun x hx ↦ ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · simp [centeredCdf_apply, cdf_eq_zero_of_compl_Icc hμ (hlt.trans_le (min_le_left a 0)),
      not_le.mpr (hlt.trans_le (min_le_right a 0))]
  · simp [centeredCdf_apply, cdf_eq_one_of_compl_Icc hμ ((le_max_left b 0).trans hgt.le),
      (le_max_right b 0).trans hgt.le]

/-- A probability measure assigning mass `1` to `Set.Icc a b` has finite Cramér norm. -/
theorem hasFiniteCramerNorm_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : μ (Set.Icc a b) = 1) : HasFiniteCramerNorm μ :=
  hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero
    ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ)

/-- Every Dirac point mass `Measure.dirac y` on `ℝ` has finite Cramér norm. -/
theorem hasFiniteCramerNorm_dirac (y : ℝ) : HasFiniteCramerNorm (Measure.dirac y) :=
  hasFiniteCramerNorm_of_support_Icc (a := y) (b := y) (by simp)

/-! ### Cramér distance, inner product, convexity, and identifiability -/

/-- Squared `L²` Cramér distance `∫ x, (cdf μ x - cdf ν x) ^ 2` between Borel measures on `ℝ`. -/
def cramerDistSq (μ ν : Measure ℝ) : ℝ := ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2

/-- Function-level unfolding of `ProbabilityTheory.cramerDistSq`. -/
theorem cramerDistSq_def (μ ν : Measure ℝ) :
    cramerDistSq μ ν = ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 := (rfl)

/-- Integral evaluation of `ProbabilityTheory.cramerDistSq`. -/
@[grind =] theorem cramerDistSq_apply (μ ν : Measure ℝ) :
    cramerDistSq μ ν = ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 := (rfl)

/-- `L²` Cramér distance `√(∫ x, (cdf μ x - cdf ν x) ^ 2)` between Borel measures on `ℝ`. -/
def cramerDist (μ ν : Measure ℝ) : ℝ := Real.sqrt (cramerDistSq μ ν)

/-- Function-level unfolding of `ProbabilityTheory.cramerDist`. -/
theorem cramerDist_def (μ ν : Measure ℝ) : cramerDist μ ν = Real.sqrt (cramerDistSq μ ν) := (rfl)

/-- Square-root evaluation of `ProbabilityTheory.cramerDist`. -/
@[grind =] theorem cramerDist_apply (μ ν : Measure ℝ) :
    cramerDist μ ν = Real.sqrt (cramerDistSq μ ν) := (rfl)

/-- Cramér inner product `∫ x, (cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x)`. -/
def cramerInner (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) : ℝ :=
  ∫ x : ℝ, (cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x)

/-- Function-level unfolding of `ProbabilityTheory.cramerInner`. -/
theorem cramerInner_def (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) :
    cramerInner μ₁ ν₁ μ₂ ν₂ = ∫ x : ℝ, (cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x) := (rfl)

/-- Integral evaluation of `ProbabilityTheory.cramerInner`. -/
@[grind =] theorem cramerInner_apply (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) :
    cramerInner μ₁ ν₁ μ₂ ν₂ = ∫ x : ℝ, (cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x) := (rfl)

/-- Nonnegativity of `ProbabilityTheory.cramerDistSq`. -/
theorem cramerDistSq_nonneg (μ ν : Measure ℝ) : 0 ≤ cramerDistSq μ ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `ProbabilityTheory.cramerDist`. -/
theorem cramerDist_nonneg (μ ν : Measure ℝ) : 0 ≤ cramerDist μ ν := Real.sqrt_nonneg _

/-- Squaring `ProbabilityTheory.cramerDist` recovers `ProbabilityTheory.cramerDistSq`. -/
@[simp, grind =] theorem sq_cramerDist (μ ν : Measure ℝ) :
    cramerDist μ ν ^ 2 = cramerDistSq μ ν := Real.sq_sqrt (cramerDistSq_nonneg μ ν)

/-- Reflexivity `cramerDistSq μ μ = 0`. -/
@[simp, grind =] theorem cramerDistSq_self (μ : Measure ℝ) : cramerDistSq μ μ = 0 := by
  simp [cramerDistSq_apply]

/-- Reflexivity `cramerDist μ μ = 0`. -/
@[simp, grind =] theorem cramerDist_self (μ : Measure ℝ) : cramerDist μ μ = 0 := by
  simp [cramerDist_apply]

/-- Symmetry of `ProbabilityTheory.cramerDistSq`. -/
theorem cramerDistSq_comm (μ ν : Measure ℝ) : cramerDistSq μ ν = cramerDistSq ν μ := by
  simp only [cramerDistSq_apply]; congr 1; ext x; ring

/-- Symmetry of `ProbabilityTheory.cramerDist`. -/
theorem cramerDist_comm (μ ν : Measure ℝ) : cramerDist μ ν = cramerDist ν μ := by
  rw [cramerDist_apply, cramerDist_apply, cramerDistSq_comm]

/-- Self-inner product `cramerInner μ ν μ ν` equals `cramerDistSq μ ν`. -/
@[simp, grind =] theorem cramerInner_self (μ ν : Measure ℝ) :
    cramerInner μ ν μ ν = cramerDistSq μ ν := by
  simp only [cramerInner_apply, cramerDistSq_apply, sq]

/-- Symmetry of `ProbabilityTheory.cramerInner`. -/
theorem cramerInner_comm (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) :
    cramerInner μ₁ ν₁ μ₂ ν₂ = cramerInner μ₂ ν₂ μ₁ ν₁ := by
  simp only [cramerInner_apply, mul_comm]

/-- For measures of finite Cramér norm, `cdf μ - cdf ν` belongs to `L²(ℝ, volume)`. -/
theorem HasFiniteCramerNorm.memLp_cdf_sub {μ ν : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (hν : HasFiniteCramerNorm ν) : MemLp (fun x ↦ cdf μ x - cdf ν x) 2 (volume : Measure ℝ) := by
  simpa only [Pi.sub_def, centeredCdf_sub_centeredCdf] using MemLp.sub hμ hν

/-- For measures of finite Cramér norm, `(cdf μ x - cdf ν x) ^ 2` is Lebesgue integrable. -/
theorem HasFiniteCramerNorm.integrable_cdf_sub_sq {μ ν : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (hν : HasFiniteCramerNorm ν) :
    Integrable (fun x ↦ (cdf μ x - cdf ν x) ^ 2) (volume : Measure ℝ) :=
  (hμ.memLp_cdf_sub hν).integrable_sq

/-- For measures of finite Cramér norm, `(cdf μ₁ - cdf ν₁) * (cdf μ₂ - cdf ν₂)` is integrable. -/
theorem HasFiniteCramerNorm.integrable_cdf_sub_mul {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (hμ₁ : HasFiniteCramerNorm μ₁) (hν₁ : HasFiniteCramerNorm ν₁)
    (hμ₂ : HasFiniteCramerNorm μ₂) (hν₂ : HasFiniteCramerNorm ν₂) :
    Integrable (fun x ↦ (cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x)) (volume : Measure ℝ) :=
  (hμ₁.memLp_cdf_sub hν₁).integrable_mul (hμ₂.memLp_cdf_sub hν₂)

private lemma inner_toLp_cdf_sub {μ₁ ν₁ μ₂ ν₂ : Measure ℝ} (hμ₁ : HasFiniteCramerNorm μ₁)
    (hν₁ : HasFiniteCramerNorm ν₁) (hμ₂ : HasFiniteCramerNorm μ₂) (hν₂ : HasFiniteCramerNorm ν₂) :
    ⟪(hμ₁.memLp_cdf_sub hν₁).toLp _, (hμ₂.memLp_cdf_sub hν₂).toLp _⟫ =
      cramerInner μ₁ ν₁ μ₂ ν₂ := by
  rw [L2.inner_def, cramerInner_apply]; refine integral_congr_ae ?_
  filter_upwards [(hμ₁.memLp_cdf_sub hν₁).coeFn_toLp, (hμ₂.memLp_cdf_sub hν₂).coeFn_toLp] with
    y hy₁ hy₂
  simp [hy₁, hy₂, mul_comm]

private lemma norm_toLp_cdf_sub {μ ν : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (hν : HasFiniteCramerNorm ν) : ‖(hμ.memLp_cdf_sub hν).toLp _‖ = cramerDist μ ν := by
  have hsq : ‖(hμ.memLp_cdf_sub hν).toLp _‖ ^ 2 = cramerDistSq μ ν := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_cdf_sub hμ hν hμ hν, cramerInner_self]
  rw [cramerDist_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz inequality for `ProbabilityTheory.cramerInner` and `cramerDist`. -/
theorem abs_cramerInner_le_mul_cramerDist {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (hμ₁ : HasFiniteCramerNorm μ₁) (hν₁ : HasFiniteCramerNorm ν₁)
    (hμ₂ : HasFiniteCramerNorm μ₂) (hν₂ : HasFiniteCramerNorm ν₂) :
    |cramerInner μ₁ ν₁ μ₂ ν₂| ≤ cramerDist μ₁ ν₁ * cramerDist μ₂ ν₂ := by
  rw [← inner_toLp_cdf_sub hμ₁ hν₁ hμ₂ hν₂, ← norm_toLp_cdf_sub hμ₁ hν₁,
    ← norm_toLp_cdf_sub hμ₂ hν₂]
  exact abs_real_inner_le_norm _ _

/-- One-sided Cauchy–Schwarz bound for `ProbabilityTheory.cramerInner`. -/
theorem cramerInner_le_mul_cramerDist {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (hμ₁ : HasFiniteCramerNorm μ₁) (hν₁ : HasFiniteCramerNorm ν₁)
    (hμ₂ : HasFiniteCramerNorm μ₂) (hν₂ : HasFiniteCramerNorm ν₂) :
    cramerInner μ₁ ν₁ μ₂ ν₂ ≤ cramerDist μ₁ ν₁ * cramerDist μ₂ ν₂ :=
  (le_abs_self _).trans (abs_cramerInner_le_mul_cramerDist hμ₁ hν₁ hμ₂ hν₂)

/-- Triangle inequality for the `L²` Cramér distance. -/
theorem cramerDist_triangle {μ ν ρ : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (hν : HasFiniteCramerNorm ν) (hρ : HasFiniteCramerNorm ρ) :
    cramerDist μ ρ ≤ cramerDist μ ν + cramerDist ν ρ := by
  rw [← norm_toLp_cdf_sub hμ hρ, ← norm_toLp_cdf_sub hμ hν, ← norm_toLp_cdf_sub hν hρ]
  have hadd : (hμ.memLp_cdf_sub hρ).toLp _ =
      (hμ.memLp_cdf_sub hν).toLp _ + (hν.memLp_cdf_sub hρ).toLp _ := by
    rw [← MemLp.toLp_add (hμ.memLp_cdf_sub hν) (hν.memLp_cdf_sub hρ)]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp)
  exact hadd ▸ norm_add_le _ _

/-- Convex combination `ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂` is a probability
measure for `0 ≤ α ≤ 1`. -/
theorem isProbabilityMeasure_convexComb {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) :=
  ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Cumulative distribution function of a convex combination of probability measures on `ℝ`. -/
theorem cdf_convexComb {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    cdf (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) x =
      (1 - α) * cdf μ₁ x + α * cdf μ₂ x := by
  let _ := isProbabilityMeasure_convexComb (μ₁ := μ₁) (μ₂ := μ₂) hα0 hα1
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₂ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1),
    ENNReal.toReal_ofReal hα0, measureReal_def, measureReal_def]

/-- Closure of `HasFiniteCramerNorm` under convex combinations of probability measures. -/
theorem HasFiniteCramerNorm.convexComb {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hμ₁ : HasFiniteCramerNorm μ₁) (hμ₂ : HasFiniteCramerNorm μ₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    HasFiniteCramerNorm (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) := by
  have hp : centeredCdf (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) =
      fun x ↦ (1 - α) * centeredCdf μ₁ x + α * centeredCdf μ₂ x := by
    ext x
    rw [centeredCdf_apply, cdf_convexComb hα0 hα1, centeredCdf_apply, centeredCdf_apply]; ring
  rw [HasFiniteCramerNorm, hp]; exact (MemLp.const_mul hμ₁ (1 - α)).add (MemLp.const_mul hμ₂ α)

/-- Hilbert bilinear expansion of `cramerDistSq` on synchronized convex combinations. -/
theorem cramerDistSq_convexComb {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ₁ : HasFiniteCramerNorm μ₁) (hμ₂ : HasFiniteCramerNorm μ₂)
    (hν₁ : HasFiniteCramerNorm ν₁) (hν₂ : HasFiniteCramerNorm ν₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    cramerDistSq (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂)
        (ENNReal.ofReal (1 - α) • ν₁ + ENNReal.ofReal α • ν₂) =
      (1 - α) ^ 2 * cramerDistSq μ₁ ν₁ + α ^ 2 * cramerDistSq μ₂ ν₂ +
        2 * (1 - α) * α * cramerInner μ₁ ν₁ μ₂ ν₂ := by
  have h1 := (hμ₁.integrable_cdf_sub_sq hν₁).const_mul ((1 - α) ^ 2)
  have h2 := (hμ₂.integrable_cdf_sub_sq hν₂).const_mul (α ^ 2)
  have h12 := (hμ₁.integrable_cdf_sub_mul hν₁ hμ₂ hν₂).const_mul (2 * (1 - α) * α)
  have h1_2 : Integrable (fun x ↦ (1 - α) ^ 2 * (cdf μ₁ x - cdf ν₁ x) ^ 2 +
      α ^ 2 * (cdf μ₂ x - cdf ν₂ x) ^ 2) volume := h1.add h2
  have hcongr : (fun x ↦ (cdf (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) x -
        cdf (ENNReal.ofReal (1 - α) • ν₁ + ENNReal.ofReal α • ν₂) x) ^ 2) =
      fun x ↦ ((1 - α) ^ 2 * (cdf μ₁ x - cdf ν₁ x) ^ 2 + α ^ 2 * (cdf μ₂ x - cdf ν₂ x) ^ 2) +
        2 * (1 - α) * α * ((cdf μ₁ x - cdf ν₁ x) * (cdf μ₂ x - cdf ν₂ x)) := by
    ext x; rw [cdf_convexComb hα0 hα1, cdf_convexComb hα0 hα1]; ring
  rw [cramerDistSq_apply, hcongr, integral_add h1_2 h12, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, ← cramerDistSq_apply, ← cramerDistSq_apply,
    ← cramerInner_apply]

/-- Joint convexity of `ProbabilityTheory.cramerDistSq` on probability measures. -/
theorem cramerDistSq_convexComb_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ₁ : HasFiniteCramerNorm μ₁) (hμ₂ : HasFiniteCramerNorm μ₂)
    (hν₁ : HasFiniteCramerNorm ν₁) (hν₂ : HasFiniteCramerNorm ν₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    cramerDistSq (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂)
        (ENNReal.ofReal (1 - α) • ν₁ + ENNReal.ofReal α • ν₂) ≤
      (1 - α) * cramerDistSq μ₁ ν₁ + α * cramerDistSq μ₂ ν₂ := by
  rw [cramerDistSq_convexComb hμ₁ hμ₂ hν₁ hν₂ hα0 hα1]
  nlinarith [cramerInner_le_mul_cramerDist hμ₁ hν₁ hμ₂ hν₂, sq_cramerDist μ₁ ν₁,
    sq_cramerDist μ₂ ν₂, sq_nonneg (cramerDist μ₁ ν₁ - cramerDist μ₂ ν₂),
    mul_nonneg (sub_nonneg.mpr hα1) hα0]

private lemma eq_of_ae_eq_of_right_continuous {F G : ℝ → ℝ}
    (hF : ∀ x, ContinuousWithinAt F (Set.Ici x) x) (hG : ∀ x, ContinuousWithinAt G (Set.Ici x) x)
    (hae : F =ᵐ[volume] G) : F = G := by
  ext x₀
  have hex : ∀ n : ℕ, ∃ y ∈ Set.Ioo x₀ (x₀ + 1 / ((n : ℝ) + 1)), F y = G y := fun n ↦ by
    by_contra! hnone
    have hne : (Set.Ioo x₀ (x₀ + 1 / ((n : ℝ) + 1))).Nonempty :=
      ⟨x₀ + 1 / (2 * ((n : ℝ) + 1)), lt_add_of_pos_right x₀ (by positivity), by
        linarith [div_lt_div_of_pos_left zero_lt_one (by positivity : 0 < (n : ℝ) + 1)
          (by linarith : (n : ℝ) + 1 < 2 * ((n : ℝ) + 1))]⟩
    exact isOpen_Ioo.measure_ne_zero volume hne
      (measure_mono_null (fun y hy ↦ hnone y hy) (ae_iff.mp hae))
  choose y hy_mem hy_eq using hex
  have hy_tend : Tendsto y atTop (nhds x₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := x₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hy_mem n).1.le) (fun n ↦ (hy_mem n).2.le)
  have hy_within : Tendsto y atTop (nhdsWithin x₀ (Set.Ici x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
      (Filter.Eventually.of_forall fun n ↦ (hy_mem n).1.le)
  exact tendsto_nhds_unique ((hF x₀).tendsto.comp hy_within)
    (by simpa only [Function.comp_def, hy_eq] using (hG x₀).tendsto.comp hy_within)

/-- Separability of `cramerDistSq` on probability measures of finite Cramér norm. -/
theorem cramerDistSq_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasFiniteCramerNorm μ) (hν : HasFiniteCramerNorm ν) :
    cramerDistSq μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cramerDistSq_self μ⟩
  have hae : (cdf μ : ℝ → ℝ) =ᵐ[volume] (cdf ν : ℝ → ℝ) :=
    ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hμ.integrable_cdf_sub_sq hν)).mp h).mono fun _ hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact Measure.eq_of_cdf μ ν (StieltjesFunction.ext (congrFun (eq_of_ae_eq_of_right_continuous
    (isCdf_cdf μ).continuousWithinAt_Ici (isCdf_cdf ν).continuousWithinAt_Ici hae)))

/-- Separability of `cramerDist` on probability measures of finite Cramér norm. -/
theorem cramerDist_eq_zero_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteCramerNorm μ) (hν : HasFiniteCramerNorm ν) :
    cramerDist μ ν = 0 ↔ μ = ν := by
  rw [cramerDist_apply, Real.sqrt_eq_zero (cramerDistSq_nonneg μ ν),
    cramerDistSq_eq_zero_iff hμ hν]

/-! ### Positive affine bootstrap pushforward homogeneity -/

/-- Cumulative distribution of a positive affine pushforward `z ↦ r + γ * z` (`γ > 0`). -/
theorem cdf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (x : ℝ) : cdf (μ.map (fun z ↦ r + γ * z)) x = cdf μ ((x - r) / γ) := by
  rw [Measure.cdf_map μ (fun z ↦ r + γ * z) (by fun_prop) x, cdf_eq_real]
  congr 1; ext z; simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hγ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive affine pushforwards `z ↦ r + γ * z` (`γ > 0`) preserve `HasFiniteCramerNorm`. -/
theorem HasFiniteCramerNorm.map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : HasFiniteCramerNorm μ) (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasFiniteCramerNorm (μ.map (fun z ↦ r + γ * z)) := by
  have hresc : MemLp (fun x ↦ centeredCdf μ ((x - r) / γ)) 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq
      ((measurable_centeredCdf μ).comp (by fun_prop)).aestronglyMeasurable).mpr
      ((((hasFiniteCramerNorm_iff_integrable_sq μ).mp hμ).comp_div hγ.ne').comp_sub_right r)
  let step : ℝ → ℝ := fun x ↦ (if r ≤ x then (1 : ℝ) else 0) - if 0 ≤ x then 1 else 0
  have hstep : MemLp step 2 (volume : Measure ℝ) := by
    refine memLp_two_of_support_subset_Icc
      ((Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
        (Measurable.ite measurableSet_Ici measurable_const measurable_const))
      1 (min r 0) (max r 0) (fun x ↦ by dsimp [step]; split_ifs <;> norm_num) fun x hx ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · simp [step, not_le.mpr (hlt.trans_le (min_le_left r 0)),
        not_le.mpr (hlt.trans_le (min_le_right r 0))]
    · simp [step, (le_max_left r 0).trans hgt.le, (le_max_right r 0).trans hgt.le]
  have heq : centeredCdf (μ.map (fun z ↦ r + γ * z)) =
      fun x ↦ centeredCdf μ ((x - r) / γ) + step x := by
    ext x
    have hiff : 0 ≤ (x - r) / γ ↔ r ≤ x := by
      rw [div_nonneg_iff]; refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨sub_nonneg.mpr h, hγ.le⟩⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    simp only [centeredCdf_apply, cdf_map_affine μ r hγ x, step, hiff]; ring
  rw [HasFiniteCramerNorm, heq]; exact hresc.add hstep

/-- Exact `γ`-homogeneity of `cramerDistSq` under `z ↦ r + γ * z` (`γ > 0`). -/
theorem cramerDistSq_map_affine {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    cramerDistSq (μ.map (fun z ↦ r + γ * z)) (ν.map (fun z ↦ r + γ * z)) =
      γ * cramerDistSq μ ν := by
  simp only [cramerDistSq_apply, cdf_map_affine _ r hγ]
  let g : ℝ → ℝ := fun u ↦ (cdf μ u - cdf ν u) ^ 2
  change (∫ x : ℝ, g ((x - r) / γ)) = γ * ∫ u : ℝ, g u
  have hsub : (∫ x : ℝ, g ((x - r) / γ)) = ∫ x : ℝ, g (x / γ) := by
    simpa only [sub_div] using integral_sub_right_eq_self (fun x ↦ g (x / γ)) r
  rw [hsub, Measure.integral_comp_div g γ, abs_of_pos hγ, smul_eq_mul]

/-- Exact `√γ`-homogeneity of `cramerDist` under `z ↦ r + γ * z` (`γ > 0`). -/
theorem cramerDist_map_affine {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    cramerDist (μ.map (fun z ↦ r + γ * z)) (ν.map (fun z ↦ r + γ * z)) =
      Real.sqrt γ * cramerDist μ ν := by
  rw [cramerDist_apply, cramerDistSq_map_affine r hγ, Real.sqrt_mul hγ.le, ← cramerDist_apply]

/-! ### Categorical support measures and categorical Cramér projection -/

/-- Finite-grid categorical probability law on `ℝ` with atoms `θ` and weights `p`. -/
def categoricalSupportMeasure {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) : Measure ℝ :=
  (TauCeti.Probability.categoricalMeasure p).map θ

/-- Unfolding of `ProbabilityTheory.categoricalSupportMeasure`. -/
theorem categoricalSupportMeasure_def {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalSupportMeasure θ p = (TauCeti.Probability.categoricalMeasure p).map θ := (rfl)

/-- Every `categoricalSupportMeasure θ p` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCategoricalSupportMeasure {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) : IsProbabilityMeasure (categoricalSupportMeasure θ p) :=
  ⟨by rw [categoricalSupportMeasure_def, Measure.map_apply (measurable_of_finite θ)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Expansion of `categoricalSupportMeasure θ p` as a weighted finite sum of Dirac masses. -/
theorem categoricalSupportMeasure_eq_sum_dirac {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalSupportMeasure θ p =
      ∑ i : Fin (m + 1), (p.weights i : ℝ≥0∞) • Measure.dirac (θ i) := by
  have hθm : Measurable θ := measurable_of_finite θ
  rw [categoricalSupportMeasure_def, TauCeti.Probability.categoricalMeasure_def,
    Measure.map_finset_sum' (by simpa using hθm.aemeasurable)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.map_smul _ hθm.aemeasurable, Measure.map_dirac' hθm]

/-- For monotone `θ`, `categoricalSupportMeasure θ p` vanishes outside `[θ 0, θ (Fin.last m)]`. -/
theorem categoricalSupportMeasure_compl_Icc_eq_zero {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : Monotone θ) (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalSupportMeasure θ p (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := by
  rw [categoricalSupportMeasure_eq_sum_dirac, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmem : θ i ∈ Set.Icc (θ 0) (θ (Fin.last m)) := ⟨hθ (Fin.zero_le i), hθ (Fin.le_last i)⟩
  simp [hmem]

/-- Monotone-grid support bound `categoricalSupportMeasure θ p [θ 0, θ (Fin.last m)] = 1`. -/
theorem categoricalSupportMeasure_Icc_eq_one {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalSupportMeasure θ p (Set.Icc (θ 0) (θ (Fin.last m))) = 1 :=
  (prob_compl_eq_zero_iff measurableSet_Icc).mp (categoricalSupportMeasure_compl_Icc_eq_zero hθ p)

/-- Every finite-grid categorical law `categoricalSupportMeasure θ p` has finite Cramér norm. -/
theorem hasFiniteCramerNorm_categoricalSupportMeasure {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) : HasFiniteCramerNorm (categoricalSupportMeasure θ p) := by
  refine hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero
    (a := Finset.univ.inf' Finset.univ_nonempty θ)
    (b := Finset.univ.sup' Finset.univ_nonempty θ) ?_
  rw [categoricalSupportMeasure_eq_sum_dirac, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmem : θ i ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty θ)
      (Finset.univ.sup' Finset.univ_nonempty θ) :=
    ⟨Finset.inf'_le θ (Finset.mem_univ i), Finset.le_sup' θ (Finset.mem_univ i)⟩
  simp [hmem]

/-- Cumulative distribution function of `categoricalSupportMeasure θ p` at `x : ℝ`. -/
theorem cdf_categoricalSupportMeasure {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) (x : ℝ) :
    cdf (categoricalSupportMeasure θ p) x = ∑ i with θ i ≤ x, (p.weights i : ℝ) :=
  Convexity.StdSimplex.cdf_map_categoricalMeasure p θ x

/-- Below `θ 0`, `cdf (categoricalSupportMeasure θ p)` vanishes when `θ` is monotone. -/
theorem cdf_categoricalSupportMeasure_of_lt_first {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) {x : ℝ} (hx : x < θ 0) :
    cdf (categoricalSupportMeasure θ p) x = 0 :=
  cdf_eq_zero_of_compl_Icc (categoricalSupportMeasure_compl_Icc_eq_zero hθ p) hx

/-- At and above `θ (Fin.last m)`, `cdf (categoricalSupportMeasure θ p) = 1` for monotone `θ`. -/
theorem cdf_categoricalSupportMeasure_of_last_le {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) {x : ℝ} (hx : θ (Fin.last m) ≤ x) :
    cdf (categoricalSupportMeasure θ p) x = 1 :=
  cdf_eq_one_of_compl_Icc (categoricalSupportMeasure_compl_Icc_eq_zero hθ p) hx

/-- Step-function value of `cdf (categoricalSupportMeasure θ p)` on `[θ i.castSucc, θ i.succ)`. -/
theorem cdf_categoricalSupportMeasure_of_mem_Ico {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) (p : StdSimplex ℝ≥0 (Fin (m + 1))) (i : Fin m) {x : ℝ}
    (hx : x ∈ Set.Ico (θ i.castSucc) (θ i.succ)) :
    cdf (categoricalSupportMeasure θ p) x = ∑ j ≤ i.castSucc, (p.weights j : ℝ) := by
  rw [cdf_categoricalSupportMeasure]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  exact ⟨fun hj ↦ Fin.le_castSucc_iff.mpr (hθ.lt_iff_lt.mp (hj.trans_lt hx.2)),
    fun hj ↦ (hθ.monotone hj).trans hx.1⟩

/-- Expected value of `categoricalSupportMeasure θ p`. -/
@[simp, grind =] theorem integral_id_categoricalSupportMeasure {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    ∫ z, z ∂categoricalSupportMeasure θ p = ∑ i : Fin (m + 1), (p.weights i : ℝ) * θ i := by
  change ∫ z, id z ∂(TauCeti.Probability.categoricalMeasure p).map θ = _
  rw [integral_map (measurable_of_finite θ).aemeasurable measurable_id.aestronglyMeasurable,
    TauCeti.Probability.integral_categoricalMeasure]
  simp only [id_eq, smul_eq_mul]

/-- For strictly increasing `θ`, `categoricalSupportMeasure θ` is injective on the simplex. -/
theorem categoricalSupportMeasure_injective {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ) :
    Function.Injective (categoricalSupportMeasure θ) := fun p q hpq ↦
  StdSimplex.ext (Finsupp.ext fun k ↦ NNReal.coe_injective <| by
    simpa only [categoricalSupportMeasure_def,
      Convexity.StdSimplex.measureReal_map_categoricalMeasure_apply _ θ
        (measurableSet_singleton (θ k)), Set.mem_singleton_iff, hθ.injective.eq_iff,
      Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] using
      congrArg (fun ν : Measure ℝ ↦ ν.real {θ k}) hpq)

/-- Cell-averaged cumulative weight on `[θ i.castSucc, θ i.succ]` (`i : Fin m`). -/
def categoricalCramerCumWeight {m : ℕ} (θ : Fin (m + 1) → ℝ) (i : Fin m) (μ : Measure ℝ) : ℝ :=
  (θ i.succ - θ i.castSucc)⁻¹ * ∫ z in θ i.castSucc..θ i.succ, cdf μ z

/-- Function-level unfolding of `ProbabilityTheory.categoricalCramerCumWeight`. -/
theorem categoricalCramerCumWeight_def {m : ℕ} (θ : Fin (m + 1) → ℝ) (i : Fin m) :
    categoricalCramerCumWeight θ i =
      fun μ ↦ (θ i.succ - θ i.castSucc)⁻¹ * ∫ z in θ i.castSucc..θ i.succ, cdf μ z := (rfl)

@[simp, grind =] theorem categoricalCramerCumWeight_apply {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (i : Fin m) (μ : Measure ℝ) :
    categoricalCramerCumWeight θ i μ =
      (θ i.succ - θ i.castSucc)⁻¹ * ∫ z in θ i.castSucc..θ i.succ, cdf μ z := (rfl)

private lemma cdf_castSucc_le_categoricalCramerCumWeight {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) (i : Fin m) (μ : Measure ℝ) :
    cdf μ (θ i.castSucc) ≤ categoricalCramerCumWeight θ i μ := by
  have hlen : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hθ i.castSucc_lt_succ)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (hθ i.castSucc_lt_succ).le
    intervalIntegrable_const (monotone_cdf μ).intervalIntegrable fun z hz ↦ (monotone_cdf μ) hz.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [categoricalCramerCumWeight_apply, le_inv_mul_iff₀ hlen]; linarith

private lemma categoricalCramerCumWeight_le_cdf_succ {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) (i : Fin m) (μ : Measure ℝ) :
    categoricalCramerCumWeight θ i μ ≤ cdf μ (θ i.succ) := by
  have hlen : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hθ i.castSucc_lt_succ)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (hθ i.castSucc_lt_succ).le
    (monotone_cdf μ).intervalIntegrable intervalIntegrable_const fun z hz ↦ (monotone_cdf μ) hz.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [categoricalCramerCumWeight_apply, inv_mul_le_iff₀ hlen]; linarith

/-- Nonnegativity of `categoricalCramerCumWeight θ i μ` for strictly increasing `θ`. -/
theorem categoricalCramerCumWeight_nonneg {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (i : Fin m) (μ : Measure ℝ) : 0 ≤ categoricalCramerCumWeight θ i μ :=
  (cdf_nonneg μ _).trans (cdf_castSucc_le_categoricalCramerCumWeight hθ i μ)

/-- Upper bound `categoricalCramerCumWeight θ i μ ≤ 1` for strictly increasing `θ`. -/
theorem categoricalCramerCumWeight_le_one {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (i : Fin m) (μ : Measure ℝ) : categoricalCramerCumWeight θ i μ ≤ 1 :=
  (categoricalCramerCumWeight_le_cdf_succ hθ i μ).trans (cdf_le_one μ _)

/-- Monotonicity of `i ↦ categoricalCramerCumWeight θ i μ` on `Fin m`. -/
theorem monotone_categoricalCramerCumWeight {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (μ : Measure ℝ) : Monotone (fun i : Fin m ↦ categoricalCramerCumWeight θ i μ) := fun i j hij ↦
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (categoricalCramerCumWeight_le_cdf_succ hθ i μ).trans
      (((monotone_cdf μ) (hθ.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans
        (cdf_castSucc_le_categoricalCramerCumWeight hθ j μ))

private def cramerBoundaryCum {m : ℕ} (θ : Fin (m + 1) → ℝ) (μ : Measure ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases 0 (Fin.lastCases 1 (fun i : Fin m ↦ categoricalCramerCumWeight θ i μ))

@[simp] private lemma cramerBoundaryCum_zero {m : ℕ} (θ : Fin (m + 1) → ℝ) (μ : Measure ℝ) :
    cramerBoundaryCum θ μ 0 = 0 := rfl

@[simp] private lemma cramerBoundaryCum_succ_castSucc {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (μ : Measure ℝ) (i : Fin m) :
    cramerBoundaryCum θ μ i.castSucc.succ = categoricalCramerCumWeight θ i μ := by
  rw [cramerBoundaryCum, Fin.cases_succ, Fin.lastCases_castSucc]

@[simp] private lemma cramerBoundaryCum_last {m : ℕ} (θ : Fin (m + 1) → ℝ) (μ : Measure ℝ) :
    cramerBoundaryCum θ μ (Fin.last (m + 1)) = 1 := by
  rw [← Fin.succ_last, cramerBoundaryCum, Fin.cases_succ, Fin.lastCases_last]

private lemma monotone_cramerBoundaryCum {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (μ : Measure ℝ) : Monotone (cramerBoundaryCum θ μ) := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  cases k using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, cramerBoundaryCum_zero]
    cases (0 : Fin (m + 1)) using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [cramerBoundaryCum_succ_castSucc]
      exact categoricalCramerCumWeight_nonneg hθ i μ
  | succ j =>
    rw [Fin.castSucc_succ, cramerBoundaryCum_succ_castSucc]
    cases hnext : j.succ using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, cramerBoundaryCum_last]
      exact categoricalCramerCumWeight_le_one hθ j μ
    | cast r =>
      rw [cramerBoundaryCum_succ_castSucc]
      have hlt : j.castSucc < r.castSucc := by simpa only [← hnext] using j.castSucc_lt_succ
      exact monotone_categoricalCramerCumWeight hθ μ (Fin.castSucc_lt_castSucc_iff.mp hlt).le

private lemma fin_sum_Iic_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ j ≤ i.succ, f j) = f i.succ + ∑ j ≤ i.castSucc, f j := by
  have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert]
    exact ⟨fun hj ↦ (eq_or_lt_of_le hj).imp id Fin.le_castSucc_iff.mpr,
      fun hj ↦ hj.elim le_of_eq fun h ↦ h.trans i.castSucc_lt_succ.le⟩
  rw [hIic, Finset.sum_insert (Finset.mem_Iic.not.mpr (not_le.mpr i.castSucc_lt_succ))]

private lemma sum_Iic_cramerBoundaryCum_sub {m : ℕ} (θ : Fin (m + 1) → ℝ) (μ : Measure ℝ)
    (k : Fin (m + 1)) :
    (∑ j ≤ k, (cramerBoundaryCum θ μ j.succ - cramerBoundaryCum θ μ j.castSucc)) =
      cramerBoundaryCum θ μ k.succ := by
  induction k using Fin.induction with
  | zero =>
    have h0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext j; simp
    rw [h0, Finset.sum_singleton, Fin.castSucc_zero, cramerBoundaryCum_zero, sub_zero]
  | succ i ih => rw [fin_sum_Iic_succ, ih, Fin.castSucc_succ]; ring

/-- Categorical Cramér projection weight vector in `StdSimplex ℝ≥0 (Fin (m + 1))`. -/
def categoricalCramerWeights {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) (μ : Measure ℝ) :
    StdSimplex ℝ≥0 (Fin (m + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    Real.toNNReal (cramerBoundaryCum θ μ k.succ - cramerBoundaryCum θ μ k.castSucc)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; apply NNReal.coe_injective; push_cast
    have hnn : ∀ k : Fin (m + 1),
        0 ≤ cramerBoundaryCum θ μ k.succ - cramerBoundaryCum θ μ k.castSucc :=
      fun k ↦ sub_nonneg.mpr (monotone_cramerBoundaryCum hθ μ k.castSucc_lt_succ.le)
    simp only [Finsupp.coe_equivFunOnFinite_symm, Real.coe_toNNReal _ (hnn _)]
    have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
      ext k; simp [Fin.le_last]
    rw [huniv, sum_Iic_cramerBoundaryCum_sub, Fin.succ_last, cramerBoundaryCum_last]

private lemma coe_categoricalCramerWeights_apply {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) (k : Fin (m + 1)) :
    ((categoricalCramerWeights θ hθ μ).weights k : ℝ) =
      cramerBoundaryCum θ μ k.succ - cramerBoundaryCum θ μ k.castSucc := by
  have hnn : 0 ≤ cramerBoundaryCum θ μ k.succ - cramerBoundaryCum θ μ k.castSucc :=
    sub_nonneg.mpr (monotone_cramerBoundaryCum hθ μ k.castSucc_lt_succ.le)
  simp [categoricalCramerWeights, Real.coe_toNNReal _ hnn]

/-- Prefix sums of `categoricalCramerWeights` up to `i.castSucc` equal
`categoricalCramerCumWeight`. -/
@[simp] theorem sum_Iic_categoricalCramerWeights {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) (i : Fin m) :
    (∑ j ≤ i.castSucc, ((categoricalCramerWeights θ hθ μ).weights j : ℝ)) =
      categoricalCramerCumWeight θ i μ := by
  simp_rw [coe_categoricalCramerWeights_apply]
  rw [sum_Iic_cramerBoundaryCum_sub, cramerBoundaryCum_succ_castSucc]

/-- Orthogonal categorical Cramér projection `Π_θ μ` onto the strictly increasing grid `θ`. -/
def categoricalCramerProj {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) (μ : Measure ℝ) :
    Measure ℝ :=
  categoricalSupportMeasure θ (categoricalCramerWeights θ hθ μ)

/-- Unfolding of `ProbabilityTheory.categoricalCramerProj`. -/
theorem categoricalCramerProj_def {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) :
    categoricalCramerProj θ hθ μ =
      categoricalSupportMeasure θ (categoricalCramerWeights θ hθ μ) := (rfl)

/-- Every categorical Cramér projection is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCategoricalCramerProj {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (μ : Measure ℝ) : IsProbabilityMeasure (categoricalCramerProj θ hθ μ) :=
  instIsProbabilityMeasureCategoricalSupportMeasure θ _

/-- Every categorical Cramér projection has finite Cramér norm. -/
theorem hasFiniteCramerNorm_categoricalCramerProj {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (μ : Measure ℝ) : HasFiniteCramerNorm (categoricalCramerProj θ hθ μ) :=
  hasFiniteCramerNorm_categoricalSupportMeasure θ _

/-- Below `θ 0`, `cdf (categoricalCramerProj θ hθ μ)` vanishes. -/
theorem cdf_categoricalCramerProj_of_lt_first {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) {z : ℝ} (hz : z < θ 0) : cdf (categoricalCramerProj θ hθ μ) z = 0 :=
  cdf_categoricalSupportMeasure_of_lt_first hθ.monotone _ hz

/-- At and above `θ (Fin.last m)`, `cdf (categoricalCramerProj θ hθ μ)` equals `1`. -/
theorem cdf_categoricalCramerProj_of_last_le {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) {z : ℝ} (hz : θ (Fin.last m) ≤ z) :
    cdf (categoricalCramerProj θ hθ μ) z = 1 :=
  cdf_categoricalSupportMeasure_of_last_le hθ.monotone _ hz

/-- Exact step-function cumulative distribution formula on `[θ i.castSucc, θ i.succ)`. -/
theorem cdf_categoricalCramerProj_of_mem_Ico {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ : Measure ℝ) (i : Fin m) {z : ℝ} (hz : z ∈ Set.Ico (θ i.castSucc) (θ i.succ)) :
    cdf (categoricalCramerProj θ hθ μ) z =
      (θ i.succ - θ i.castSucc)⁻¹ * ∫ u in θ i.castSucc..θ i.succ, cdf μ u := by
  rw [categoricalCramerProj_def, cdf_categoricalSupportMeasure_of_mem_Ico hθ _ i hz,
    sum_Iic_categoricalCramerWeights, categoricalCramerCumWeight_apply]

private lemma intervalIntegral_eq_setIntegral_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Set.Ico a b, f x := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]

/-- Recovering the simplex weight vector of a grid measure via `categoricalCramerWeights`. -/
@[simp, grind =] theorem categoricalCramerWeights_categoricalSupportMeasure {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalCramerWeights θ hθ (categoricalSupportMeasure θ p) = p := by
  have hcum : ∀ i : Fin m, categoricalCramerCumWeight θ i (categoricalSupportMeasure θ p) =
      ∑ j ≤ i.castSucc, (p.weights j : ℝ) := fun i ↦ by
    have hlt := hθ i.castSucc_lt_succ
    rw [categoricalCramerCumWeight_apply, intervalIntegral_eq_setIntegral_Ico hlt.le,
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦
        cdf_categoricalSupportMeasure_of_mem_Ico hθ p i hx,
      ← intervalIntegral_eq_setIntegral_Ico hlt.le, intervalIntegral.integral_const, smul_eq_mul,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hlt.ne')]
  have hsum_eq : ∀ k : Fin (m + 1),
      (∑ j ≤ k, ((categoricalCramerWeights θ hθ (categoricalSupportMeasure θ p)).weights j : ℝ)) =
        ∑ j ≤ k, (p.weights j : ℝ) := fun k ↦ by
    cases k using Fin.lastCases with
    | last =>
      have huniv : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [huniv, StdSimplex.sum_coe_weights, StdSimplex.sum_coe_weights]
    | cast i => rw [sum_Iic_categoricalCramerWeights, hcum i]
  refine StdSimplex.ext (Finsupp.ext fun k ↦ NNReal.coe_injective ?_)
  induction k using Fin.induction with
  | zero =>
    have h0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by ext j; simp
    simpa only [h0, Finset.sum_singleton] using hsum_eq 0
  | succ i _ =>
    have h1 := hsum_eq i.succ
    rw [fin_sum_Iic_succ, fin_sum_Iic_succ, hsum_eq i.castSucc] at h1
    exact add_right_cancel h1

/-- Exact fixing of grid measures by `ProbabilityTheory.categoricalCramerProj`. -/
@[simp, grind =] theorem categoricalCramerProj_categoricalSupportMeasure {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalCramerProj θ hθ (categoricalSupportMeasure θ p) =
      categoricalSupportMeasure θ p := by
  rw [categoricalCramerProj_def, categoricalCramerWeights_categoricalSupportMeasure]

/-- Idempotence of `ProbabilityTheory.categoricalCramerProj`. -/
@[simp, grind =] theorem categoricalCramerProj_idem {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (μ : Measure ℝ) :
    categoricalCramerProj θ hθ (categoricalCramerProj θ hθ μ) = categoricalCramerProj θ hθ μ :=
  categoricalCramerProj_categoricalSupportMeasure θ hθ _

/-- A finite convex combination of probability measures is a probability measure. -/
theorem isProbabilityMeasure_sum_smul {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (μ : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] :
    IsProbabilityMeasure (∑ k : κ, ENNReal.ofReal (w k) • μ k) :=
  ⟨by simp only [_root_.sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw0 k), hw1, ENNReal.ofReal_one]⟩

/-- Cumulative distribution function of a finite convex combination of probability measures. -/
theorem cdf_sum_smul {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) (μ : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] (x : ℝ) :
    cdf (∑ k : κ, ENNReal.ofReal (w k) • μ k) x = ∑ k : κ, w k * cdf (μ k) x := by
  let _ := isProbabilityMeasure_sum_smul hw0 hw1 μ
  rw [cdf_eq_real, measureReal_def, _root_.sum_apply]
  simp_rw [smul_apply, smul_eq_mul]
  have hfin : ∀ k ∈ (Finset.univ : Finset κ), ENNReal.ofReal (w k) * μ k (Set.Iic x) ≠ ⊤ :=
    fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 k), ← measureReal_def, ← cdf_eq_real]

/-- Finite-mixture linearity of `ProbabilityTheory.categoricalCramerProj`. -/
theorem categoricalCramerProj_sum_smul {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (μ : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] :
    categoricalCramerProj θ hθ (∑ k : κ, ENNReal.ofReal (w k) • μ k) =
      ∑ k : κ, ENNReal.ofReal (w k) • categoricalCramerProj θ hθ (μ k) := by
  have hcum : ∀ i : Fin m,
      categoricalCramerCumWeight θ i (∑ k : κ, ENNReal.ofReal (w k) • μ k) =
        ∑ k : κ, w k * categoricalCramerCumWeight θ i (μ k) := fun i ↦ by
    have hle := (hθ i.castSucc_lt_succ).le
    simp only [categoricalCramerCumWeight_apply, cdf_sum_smul hw0 hw1 μ,
      intervalIntegral.integral_of_le hle]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (((monotone_cdf (μ k)).intervalIntegrable (μ := volume) (a := θ i.castSucc)
        (b := θ i.succ)).1).const_mul (w k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
  have hbnd : ∀ r : Fin (m + 2),
      cramerBoundaryCum θ (∑ k : κ, ENNReal.ofReal (w k) • μ k) r =
        ∑ k : κ, w k * cramerBoundaryCum θ (μ k) r := fun r ↦ by
    cases r using Fin.cases with
    | zero => simp
    | succ s =>
      cases s using Fin.lastCases with
      | last => simp [Fin.succ_last, hw1]
      | cast i => simp_rw [cramerBoundaryCum_succ_castSucc]; exact hcum i
  have hw_eq : ∀ j : Fin (m + 1),
      ((categoricalCramerWeights θ hθ (∑ k : κ, ENNReal.ofReal (w k) • μ k)).weights j : ℝ≥0∞) =
        ∑ k : κ, ENNReal.ofReal (w k) *
          ((categoricalCramerWeights θ hθ (μ k)).weights j : ℝ≥0∞) := fun j ↦ by
    have hreal : ((categoricalCramerWeights θ hθ
          (∑ k : κ, ENNReal.ofReal (w k) • μ k)).weights j : ℝ) =
        ∑ k : κ, w k * ((categoricalCramerWeights θ hθ (μ k)).weights j : ℝ) := by
      simp_rw [coe_categoricalCramerWeights_apply, hbnd, ← Finset.sum_sub_distrib, mul_sub]
    rw [← ENNReal.ofReal_coe_nnreal, hreal,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) (NNReal.coe_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.ofReal_mul (hw0 k), ENNReal.ofReal_coe_nnreal]
  simp only [categoricalCramerProj_def, categoricalSupportMeasure_eq_sum_dirac, hw_eq,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Binary convex-combination affinity of `ProbabilityTheory.categoricalCramerProj`. -/
theorem categoricalCramerProj_convexComb {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    categoricalCramerProj θ hθ (ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • ν) =
      ENNReal.ofReal (1 - α) • categoricalCramerProj θ hθ μ +
        ENNReal.ofReal α • categoricalCramerProj θ hθ ν := by
  let w : Fin 2 → ℝ := ![1 - α, α]; let M : Fin 2 → Measure ℝ := ![μ, ν]
  have hw0 : ∀ k : Fin 2, 0 ≤ w k := fun k ↦ by fin_cases k <;> simp [w, hα0, sub_nonneg.mpr hα1]
  have hw1 : ∑ k : Fin 2, w k = 1 := by simp [Fin.sum_univ_two, w]
  let _ : ∀ k : Fin 2, IsProbabilityMeasure (M k) := fun k ↦ by
    fin_cases k <;> dsimp [M] <;> infer_instance
  simpa [Fin.sum_univ_two, w, M] using categoricalCramerProj_sum_smul θ hθ hw0 hw1 M

private lemma intervalIntegral_cdf_eq_integral_clamp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) :
    (∫ z in a..b, cdf μ z) = ∫ y, max 0 (b - max a y) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  let _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator 1
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
  have hf_int : Integrable f (μ.prod ν) := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p.1 ≤ p.2 <;> simp [f, hp])
  have h1 : (∫ p, f p ∂μ.prod ν) = ∫ z in a..b, cdf μ z := by
    rw [integral_prod_symm f hf_int, intervalIntegral.integral_of_le hab]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hf_z : (fun y ↦ f (y, z)) = (Set.Iic z).indicator (1 : ℝ → ℝ) := by
      ext y; by_cases hyz : y ≤ z <;> simp [f, hyz]
    change (∫ y, f (y, z) ∂μ) = cdf μ z
    rw [hf_z, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  have h2 : (∫ p, f p ∂μ.prod ν) = ∫ y, max 0 (b - max a y) ∂μ := by
    rw [integral_prod f hf_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hf_y : (fun z ↦ f (y, z)) = (Set.Ici y).indicator (1 : ℝ → ℝ) := by
      ext z; by_cases hyz : y ≤ z <;> simp [f, hyz]
    change (∫ z, f (y, z) ∂ν) = max 0 (b - max a y)
    rw [hf_y, integral_indicator_one measurableSet_Ici,
      measureReal_restrict_apply measurableSet_Ici]
    rcases le_or_gt y a with hya | hay
    · have hinter : Set.Ici y ∩ Set.Ioc a b = Set.Ioc a b :=
        Set.inter_eq_right.mpr fun z hz ↦ hya.trans hz.1.le
      rw [hinter, Real.volume_real_Ioc, max_eq_left hya, max_comm]
    · have hinter : Set.Ici y ∩ Set.Ioc a b = Set.Icc y b := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hay.trans_le h.1, h.2⟩⟩
      rw [hinter, Real.volume_real_Icc, max_eq_right hay.le, max_comm]
  exact h1.symm.trans h2

/-- Clamped-expectation representation of `categoricalCramerCumWeight θ i μ`. -/
theorem categoricalCramerCumWeight_eq_integral_clamp {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) (i : Fin m) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    categoricalCramerCumWeight θ i μ =
      (θ i.succ - θ i.castSucc)⁻¹ * ∫ y, max 0 (θ i.succ - max (θ i.castSucc) y) ∂μ := by
  rw [categoricalCramerCumWeight_apply,
    intervalIntegral_cdf_eq_integral_clamp μ (hθ i.castSucc_lt_succ).le]

/-- Giry measurability of `categoricalCramerWeights` along any measurable probability kernel. -/
theorem measurable_categoricalCramerWeights {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {μ : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable μ) :
    Measurable fun ω ↦ categoricalCramerWeights θ hθ (μ ω) := by
  refine Convexity.StdSimplex.measurableEmbedding_toFun_comp_weights.measurable_comp_iff.mp ?_
  rw [measurable_pi_iff]
  have hcum : ∀ i : Fin m, Measurable fun ω ↦ categoricalCramerCumWeight θ i (μ ω) := fun i ↦ by
    let φ : ℝ → ℝ := fun y ↦ max 0 (θ i.succ - max (θ i.castSucc) y)
    have hφ : Measurable φ := by fun_prop
    have heq : (fun ω ↦ categoricalCramerCumWeight θ i (μ ω)) = fun ω ↦
        (θ i.succ - θ i.castSucc)⁻¹ * (∫⁻ y, ENNReal.ofReal (φ y) ∂μ ω).toReal := by
      ext ω
      have hnn : 0 ≤ᵐ[μ ω] φ := Filter.Eventually.of_forall fun y ↦ le_max_left 0 _
      rw [categoricalCramerCumWeight_eq_integral_clamp hθ i (μ ω)]
      change (θ i.succ - θ i.castSucc)⁻¹ * ∫ y, φ y ∂μ ω = _
      rw [integral_eq_lintegral_of_nonneg_ae hnn hφ.aestronglyMeasurable]
    rw [heq]; exact measurable_const.mul (ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hφ)).comp hμ))
  have hbnd : ∀ r : Fin (m + 2), Measurable fun ω ↦ cramerBoundaryCum θ (μ ω) r := fun r ↦ by
    cases r using Fin.cases with
    | zero => simp only [cramerBoundaryCum_zero]; exact measurable_const
    | succ s =>
      cases s using Fin.lastCases with
      | last => simp only [Fin.succ_last, cramerBoundaryCum_last]; exact measurable_const
      | cast i => simp only [cramerBoundaryCum_succ_castSucc]; exact hcum i
  intro k
  have hk : (fun ω ↦ ((categoricalCramerWeights θ hθ (μ ω)).weights : Fin (m + 1) → ℝ≥0) k) =
      fun ω ↦ Real.toNNReal (cramerBoundaryCum θ (μ ω) k.succ -
        cramerBoundaryCum θ (μ ω) k.castSucc) := by ext ω; simp [categoricalCramerWeights]
  change Measurable fun ω ↦ ((categoricalCramerWeights θ hθ (μ ω)).weights : Fin (m + 1) → ℝ≥0) k
  rw [hk]; exact measurable_real_toNNReal.comp ((hbnd k.succ).sub (hbnd k.castSucc))

/-- Giry measurability of `categoricalCramerProj` along any measurable probability kernel. -/
theorem measurable_categoricalCramerProj {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {μ : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable μ) :
    Measurable fun ω ↦ categoricalCramerProj θ hθ (μ ω) :=
  (Measure.measurable_map θ (measurable_of_finite θ)).comp
    (TauCeti.Probability.measurable_categoricalMeasure.comp
      (measurable_categoricalCramerWeights θ hθ hμ))

/-! ### Non-expansiveness, Pythagorean optimality, and mean preservation -/

private lemma intervalIntegral_sub_const_sq_eq {g : ℝ → ℝ} (hg : Measurable g)
    (hbdd : ∀ z, |g z| ≤ 2) {a b : ℝ} (hab : a < b) (K : ℝ) :
    (∫ z in a..b, (g z - K) ^ 2) =
      (∫ z in a..b, (g z - (b - a)⁻¹ * ∫ u in a..b, g u) ^ 2) +
        (b - a) * ((b - a)⁻¹ * (∫ u in a..b, g u) - K) ^ 2 := by
  let avg : ℝ := (b - a)⁻¹ * ∫ u in a..b, g u
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (Integrable.of_bound hg.aestronglyMeasurable 2 (Filter.Eventually.of_forall hbdd))
  have hdiff_int : IntervalIntegrable (fun z ↦ g z - avg) volume a b :=
    hg_int.sub intervalIntegrable_const
  have hsq_int : IntervalIntegrable (fun z ↦ (g z - avg) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine Integrable.of_bound ((hg.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 + |avg|) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : |g z - avg| ≤ 2 + |avg| := by linarith [abs_sub (g z) avg, hbdd z]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 2 + |avg|)] using hle)
  have hzero : (∫ z in a..b, (g z - avg)) = 0 := by
    rw [intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hab.ne'), sub_self]
  have hexp : (fun z ↦ (g z - K) ^ 2) =
      fun z ↦ ((g z - avg) ^ 2 + 2 * (avg - K) * (g z - avg)) + (avg - K) ^ 2 := by ext z; ring
  rw [hexp,
    intervalIntegral.integral_add (hsq_int.add (hdiff_int.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add hsq_int (hdiff_int.const_mul _),
    intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma sum_intervalIntegral_fin {m : ℕ} (θ : Fin (m + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∑ i : Fin m, ∫ z in θ i.castSucc..θ i.succ, f z) = ∫ z in θ 0..θ (Fin.last m), f z := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; have hprev := ih (fun k ↦ θ k.castSucc)
    simp only [Fin.castSucc_zero] at hprev; simp_rw [← Fin.succ_castSucc] at hprev
    rw [hprev, ← Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)

private lemma integral_split_Iio_interval_Ici {f : ℝ → ℝ} (hf : Integrable f volume) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ z, f z) = (∫ z in Set.Iio a, f z) + (∫ z in a..b, f z) + ∫ z in Set.Ici b, f z := by
  have hd1 : Disjoint (Set.Iio a) (Set.Ici a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1 h2
  have hd2 : Disjoint (Set.Ico a b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le.mpr hx1.2 hx2
  rw [← setIntegral_univ, ← Iio_union_Ici (a := a),
    setIntegral_union hd1 measurableSet_Ici hf.integrableOn hf.integrableOn,
    ← Ico_union_Ici_eq_Ici hab,
    setIntegral_union hd2 measurableSet_Ici hf.integrableOn hf.integrableOn,
    ← intervalIntegral_eq_setIntegral_Ico hab, add_assoc]

private lemma cramerDistSq_categoricalSupportMeasure_eq_sum {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) (p q : StdSimplex ℝ≥0 (Fin (m + 1))) :
    cramerDistSq (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q) =
      ∑ i : Fin m, (θ i.succ - θ i.castSucc) *
        ((∑ j ≤ i.castSucc, (p.weights j : ℝ)) - ∑ j ≤ i.castSucc, (q.weights j : ℝ)) ^ 2 := by
  have hint := (hasFiniteCramerNorm_categoricalSupportMeasure θ p).integrable_cdf_sub_sq
    (hasFiniteCramerNorm_categoricalSupportMeasure θ q)
  rw [cramerDistSq_apply,
    integral_split_Iio_interval_Ici hint (hθ.monotone (Fin.zero_le (Fin.last m))),
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [cdf_categoricalSupportMeasure_of_lt_first hθ.monotone p hz,
        cdf_categoricalSupportMeasure_of_lt_first hθ.monotone q hz]
      simp,
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [cdf_categoricalSupportMeasure_of_last_le hθ.monotone p hz,
        cdf_categoricalSupportMeasure_of_last_le hθ.monotone q hz]
      simp,
    zero_add, add_zero, ← sum_intervalIntegral_fin θ fun _ _ ↦ hint.intervalIntegrable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt := (hθ i.castSucc_lt_succ).le
  rw [intervalIntegral_eq_setIntegral_Ico hlt,
    setIntegral_congr_fun measurableSet_Ico fun z hz ↦ by
      rw [cdf_categoricalSupportMeasure_of_mem_Ico hθ p i hz,
        cdf_categoricalSupportMeasure_of_mem_Ico hθ q i hz],
    ← intervalIntegral_eq_setIntegral_Ico hlt, intervalIntegral.integral_const, smul_eq_mul]

/-- Cellwise Cramér contraction bound over `[θ 0, θ (Fin.last m)]`. -/
theorem cramerDistSq_categoricalCramerProj_le_intervalIntegral {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (μ ν : Measure ℝ) :
    cramerDistSq (categoricalCramerProj θ hθ μ) (categoricalCramerProj θ hθ ν) ≤
      ∫ z in θ 0..θ (Fin.last m), (cdf μ z - cdf ν z) ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ cdf μ z - cdf ν z
  have hg_meas : Measurable g := (monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable
  have hg_bdd : ∀ z, |g z| ≤ 2 := fun z ↦ abs_le.mpr
    ⟨by linarith [cdf_nonneg μ z, cdf_le_one ν z], by linarith [cdf_le_one μ z, cdf_nonneg ν z]⟩
  have hg2_int : ∀ a b, IntervalIntegrable (fun z ↦ g z ^ 2) volume a b := fun a b ↦ by
    let _ : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine intervalIntegrable_iff.mpr (Integrable.of_bound
      (hg_meas.pow_const 2).aestronglyMeasurable 4 (Filter.Eventually.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (hg_bdd z)]
  rw [categoricalCramerProj_def, categoricalCramerProj_def,
    cramerDistSq_categoricalSupportMeasure_eq_sum hθ, ← sum_intervalIntegral_fin θ hg2_int]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_Iic_categoricalCramerWeights, sum_Iic_categoricalCramerWeights]
  have havg : categoricalCramerCumWeight θ i μ - categoricalCramerCumWeight θ i ν =
      (θ i.succ - θ i.castSucc)⁻¹ * ∫ u in θ i.castSucc..θ i.succ, g u := by
    rw [categoricalCramerCumWeight_apply, categoricalCramerCumWeight_apply, ← mul_sub,
      intervalIntegral.integral_sub (monotone_cdf μ).intervalIntegrable
        (monotone_cdf ν).intervalIntegrable]
  have hpyth := intervalIntegral_sub_const_sq_eq hg_meas hg_bdd (hθ i.castSucc_lt_succ) 0
  simp only [sub_zero] at hpyth; rw [havg, hpyth]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (hθ i.castSucc_lt_succ).le
    fun _ _ ↦ sq_nonneg _)

/-- Non-expansiveness of `categoricalCramerProj` in `cramerDistSq`. -/
theorem cramerDistSq_categoricalCramerProj_le {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {μ ν : Measure ℝ} (hμ : HasFiniteCramerNorm μ) (hν : HasFiniteCramerNorm ν) :
    cramerDistSq (categoricalCramerProj θ hθ μ) (categoricalCramerProj θ hθ ν) ≤
      cramerDistSq μ ν := by
  refine (cramerDistSq_categoricalCramerProj_le_intervalIntegral θ hθ μ ν).trans ?_
  rw [cramerDistSq_apply, integral_split_Iio_interval_Ici (hμ.integrable_cdf_sub_sq hν)
    (hθ.monotone (Fin.zero_le (Fin.last m)))]
  linarith [integral_nonneg (μ := volume.restrict (Set.Iio (θ 0)))
      (fun x : ℝ ↦ sq_nonneg (cdf μ x - cdf ν x)),
    integral_nonneg (μ := volume.restrict (Set.Ici (θ (Fin.last m))))
      (fun x : ℝ ↦ sq_nonneg (cdf μ x - cdf ν x))]

/-- Non-expansiveness of `categoricalCramerProj` in `cramerDist`. -/
theorem cramerDist_categoricalCramerProj_le {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {μ ν : Measure ℝ} (hμ : HasFiniteCramerNorm μ) (hν : HasFiniteCramerNorm ν) :
    cramerDist (categoricalCramerProj θ hθ μ) (categoricalCramerProj θ hθ ν) ≤ cramerDist μ ν :=
  Real.sqrt_le_sqrt (cramerDistSq_categoricalCramerProj_le θ hθ hμ hν)

/-- Exact Pythagorean identity for the categorical Cramér projection onto `θ`. -/
theorem cramerDistSq_pythagorean_categoricalCramerProj {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) {μ : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    cramerDistSq μ (categoricalSupportMeasure θ p) =
      cramerDistSq μ (categoricalCramerProj θ hθ μ) +
        cramerDistSq (categoricalCramerProj θ hθ μ) (categoricalSupportMeasure θ p) := by
  let projμ := categoricalCramerProj θ hθ μ; let suppP := categoricalSupportMeasure θ p
  have hQp := hasFiniteCramerNorm_categoricalSupportMeasure θ p
  have hPr := hasFiniteCramerNorm_categoricalCramerProj θ hθ μ
  have hab : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le (Fin.last m))
  have h3 : cramerDistSq projμ suppP = ∑ i : Fin m, (θ i.succ - θ i.castSucc) *
      ((∑ j ≤ i.castSucc, ((categoricalCramerWeights θ hθ μ).weights j : ℝ)) -
        ∑ j ≤ i.castSucc, (p.weights j : ℝ)) ^ 2 :=
    cramerDistSq_categoricalSupportMeasure_eq_sum hθ _ _
  change cramerDistSq μ suppP = cramerDistSq μ projμ + cramerDistSq projμ suppP
  rw [h3, cramerDistSq_apply μ suppP,
    integral_split_Iio_interval_Ici (hμ.integrable_cdf_sub_sq hQp) hab,
    cramerDistSq_apply μ projμ,
    integral_split_Iio_interval_Ici (hμ.integrable_cdf_sub_sq hPr) hab]
  have hleft : (∫ z in Set.Iio (θ 0), (cdf μ z - cdf suppP z) ^ 2) =
      ∫ z in Set.Iio (θ 0), (cdf μ z - cdf projμ z) ^ 2 :=
    setIntegral_congr_fun measurableSet_Iio fun z hz ↦ by
      rw [cdf_categoricalSupportMeasure_of_lt_first hθ.monotone p hz,
        cdf_categoricalCramerProj_of_lt_first θ hθ μ hz]
  have hright : (∫ z in Set.Ici (θ (Fin.last m)), (cdf μ z - cdf suppP z) ^ 2) =
      ∫ z in Set.Ici (θ (Fin.last m)), (cdf μ z - cdf projμ z) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ici fun z hz ↦ by
      rw [cdf_categoricalSupportMeasure_of_last_le hθ.monotone p hz,
        cdf_categoricalCramerProj_of_last_le θ hθ μ hz]
  rw [hleft, hright,
    ← sum_intervalIntegral_fin θ fun _ _ ↦ (hμ.integrable_cdf_sub_sq hQp).intervalIntegrable,
    ← sum_intervalIntegral_fin θ fun _ _ ↦ (hμ.integrable_cdf_sub_sq hPr).intervalIntegrable]
  have hmid : (∑ i : Fin m, ∫ z in θ i.castSucc..θ i.succ, (cdf μ z - cdf suppP z) ^ 2) =
      (∑ i : Fin m, ∫ z in θ i.castSucc..θ i.succ, (cdf μ z - cdf projμ z) ^ 2) +
        ∑ i : Fin m, (θ i.succ - θ i.castSucc) *
          ((∑ j ≤ i.castSucc, ((categoricalCramerWeights θ hθ μ).weights j : ℝ)) -
            ∑ j ≤ i.castSucc, (p.weights j : ℝ)) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt := hθ i.castSucc_lt_succ
    have hbdd : ∀ z, |cdf μ z| ≤ 2 := fun z ↦
      abs_le.mpr ⟨by linarith [cdf_nonneg μ z], by linarith [cdf_le_one μ z]⟩
    have hc1 : (∫ z in θ i.castSucc..θ i.succ, (cdf μ z - cdf suppP z) ^ 2) =
        ∫ z in θ i.castSucc..θ i.succ, (cdf μ z - ∑ j ≤ i.castSucc, (p.weights j : ℝ)) ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ico hlt.le,
        setIntegral_congr_fun measurableSet_Ico fun z hz ↦ by
          rw [cdf_categoricalSupportMeasure_of_mem_Ico hθ p i hz],
        ← intervalIntegral_eq_setIntegral_Ico hlt.le]
    have hc2 : (∫ z in θ i.castSucc..θ i.succ, (cdf μ z - cdf projμ z) ^ 2) =
        ∫ z in θ i.castSucc..θ i.succ,
          (cdf μ z - categoricalCramerCumWeight θ i μ) ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ico hlt.le,
        setIntegral_congr_fun measurableSet_Ico fun z hz ↦ by
          rw [cdf_categoricalCramerProj_of_mem_Ico θ hθ μ i hz,
            ← categoricalCramerCumWeight_apply],
        ← intervalIntegral_eq_setIntegral_Ico hlt.le]
    rw [hc1, hc2, sum_Iic_categoricalCramerWeights, categoricalCramerCumWeight_apply,
      intervalIntegral_sub_const_sq_eq (monotone_cdf μ).measurable hbdd hlt]
  rw [hmid]; ring

/-- Variational optimality of `categoricalCramerProj` in `cramerDistSq`. -/
theorem cramerDistSq_categoricalCramerProj_le_categoricalSupportMeasure {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {μ : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    cramerDistSq μ (categoricalCramerProj θ hθ μ) ≤
      cramerDistSq μ (categoricalSupportMeasure θ p) := by
  rw [cramerDistSq_pythagorean_categoricalCramerProj θ hθ hμ p]
  exact le_add_of_nonneg_right (cramerDistSq_nonneg _ _)

/-- Variational optimality of `categoricalCramerProj` in `cramerDist`. -/
theorem cramerDist_categoricalCramerProj_le_categoricalSupportMeasure {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {μ : Measure ℝ} (hμ : HasFiniteCramerNorm μ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    cramerDist μ (categoricalCramerProj θ hθ μ) ≤ cramerDist μ (categoricalSupportMeasure θ p) :=
  Real.sqrt_le_sqrt (cramerDistSq_categoricalCramerProj_le_categoricalSupportMeasure θ hθ hμ p)

/-- Clamped-expectation formula for the mean of `categoricalCramerProj θ hθ μ`. -/
theorem integral_id_categoricalCramerProj_eq_integral_clamp {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ z, z ∂categoricalCramerProj θ hθ μ = ∫ y, min (θ (Fin.last m)) (max (θ 0) y) ∂μ := by
  rw [categoricalCramerProj_def, integral_id_categoricalSupportMeasure]
  simp_rw [coe_categoricalCramerWeights_apply, sub_mul, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin (m + 1), cramerBoundaryCum θ μ i.succ * θ i) =
      (∑ j : Fin m, categoricalCramerCumWeight θ j μ * θ j.castSucc) + θ (Fin.last m) := by
    rw [Fin.sum_univ_castSucc, Fin.succ_last, cramerBoundaryCum_last, one_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [cramerBoundaryCum_succ_castSucc]
  have hs2 : (∑ i : Fin (m + 1), cramerBoundaryCum θ μ i.castSucc * θ i) =
      ∑ j : Fin m, categoricalCramerCumWeight θ j μ * θ j.succ := by
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, cramerBoundaryCum_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.castSucc_succ, cramerBoundaryCum_succ_castSucc]
  have hsum : (∑ j : Fin m, categoricalCramerCumWeight θ j μ * (θ j.succ - θ j.castSucc)) =
      ∫ z in θ 0..θ (Fin.last m), cdf μ z := by
    rw [← sum_intervalIntegral_fin θ fun _ _ ↦ (monotone_cdf μ).intervalIntegrable]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [categoricalCramerCumWeight_apply, mul_comm,
        mul_inv_cancel_left₀ (sub_ne_zero.mpr (hθ j.castSucc_lt_succ).ne')]
  have hab : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le (Fin.last m))
  have hclamp_int : Integrable (fun y ↦ max 0 (θ (Fin.last m) - max (θ 0) y)) μ :=
    Integrable.of_bound (by fun_prop) (θ (Fin.last m) - θ 0)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (sub_nonneg.mpr hab) (sub_le_sub_left (le_max_left _ _) _))
  have halg : (∑ j : Fin m, categoricalCramerCumWeight θ j μ * θ j.castSucc + θ (Fin.last m)) -
      ∑ j : Fin m, categoricalCramerCumWeight θ j μ * θ j.succ =
      θ (Fin.last m) - ∑ j : Fin m, categoricalCramerCumWeight θ j μ *
        (θ j.succ - θ j.castSucc) := by
    have hsub_id : ∀ A B C : ℝ, A + B - C = B - (C - A) := fun _ _ _ ↦ by ring
    rw [hsub_id, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpoint : (fun y ↦ θ (Fin.last m) - max 0 (θ (Fin.last m) - max (θ 0) y)) =
      fun y ↦ min (θ (Fin.last m)) (max (θ 0) y) := by
    ext y; rcases le_or_gt (max (θ 0) y) (θ (Fin.last m)) with hle | hgt
    · rw [max_eq_right (sub_nonneg.mpr hle), min_eq_right hle, sub_sub_cancel]
    · rw [max_eq_left (sub_nonpos.mpr hgt.le), min_eq_left hgt.le, sub_zero]
  have hconst : θ (Fin.last m) = ∫ _ : ℝ, θ (Fin.last m) ∂μ := by simp [integral_const]
  rw [hs1, hs2, halg, hsum, intervalIntegral_cdf_eq_integral_clamp μ hab]
  calc
    θ (Fin.last m) - ∫ y, max 0 (θ (Fin.last m) - max (θ 0) y) ∂μ
        = (∫ _ : ℝ, θ (Fin.last m) ∂μ) - ∫ y, max 0 (θ (Fin.last m) - max (θ 0) y) ∂μ :=
          congrArg (· - _) hconst
    _ = ∫ y, min (θ (Fin.last m)) (max (θ 0) y) ∂μ := by
          rw [← integral_sub (integrable_const _) hclamp_int, hpoint]

/-- Exact mean preservation for probability measures carried on `[θ 0, θ (Fin.last m)]`. -/
theorem integral_id_categoricalCramerProj_of_measure_compl_Icc_eq_zero {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0) :
    ∫ z, z ∂categoricalCramerProj θ hθ μ = ∫ z, z ∂μ := by
  rw [integral_id_categoricalCramerProj_eq_integral_clamp θ hθ μ]
  refine integral_congr_ae ((ae_iff.mpr hμ).mono fun y hy ↦ ?_)
  dsimp only; rw [max_eq_right hy.1, min_eq_right hy.2]

/-- Exact mean preservation when `μ (Set.Icc (θ 0) (θ (Fin.last m))) = 1`. -/
theorem integral_id_categoricalCramerProj_of_support_Icc {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (θ 0) (θ (Fin.last m))) = 1) :
    ∫ z, z ∂categoricalCramerProj θ hθ μ = ∫ z, z ∂μ :=
  integral_id_categoricalCramerProj_of_measure_compl_Icc_eq_zero θ hθ
    ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ)

/-! ### Simplex completeness under Cramér metric, Dirac projection, and boundary witness -/

private lemma isCompact_univ_stdSimplexNNReal {ι : Type*} [Finite ι] :
    IsCompact (Set.univ : Set (StdSimplex ℝ≥0 ι)) := by
  cases nonempty_fintype ι
  rw [Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights_nnreal.isEmbedding.isCompact_iff,
    Set.image_univ]
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ≥0) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {s : ι → ℝ≥0 | ∑ i, s i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hrange : Set.range (fun p : StdSimplex ℝ≥0 ι ↦ (p.weights : ι → ℝ≥0)) =
      {s : ι → ℝ≥0 | ∑ i, s i = 1} := by rw [StdSimplex.range_toFun_comp_weights]; ext s; simp
  rw [hrange]; refine hbox.of_isClosed_subset hclosed fun s hs i _ ↦ ⟨bot_le, ?_⟩
  rw [← hs]; exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)

/-- Quantitative `ℓ¹`-to-Cramér Lipschitz bound on `categoricalSupportMeasure θ`. -/
theorem cramerDist_categoricalSupportMeasure_le {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ)
    (p q : StdSimplex ℝ≥0 (Fin (m + 1))) :
    cramerDist (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q) ≤
      Real.sqrt (θ (Fin.last m) - θ 0) *
        ∑ j : Fin (m + 1), |(p.weights j : ℝ) - (q.weights j : ℝ)| := by
  let S : ℝ := ∑ j : Fin (m + 1), |(p.weights j : ℝ) - (q.weights j : ℝ)|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hab : θ 0 ≤ θ (Fin.last m) := hθ (Fin.zero_le (Fin.last m))
  have hint := (hasFiniteCramerNorm_categoricalSupportMeasure θ p).integrable_cdf_sub_sq
    (hasFiniteCramerNorm_categoricalSupportMeasure θ q)
  have hsq : cramerDistSq (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q) ≤
      (θ (Fin.last m) - θ 0) * S ^ 2 := by
    rw [cramerDistSq_apply, integral_split_Iio_interval_Ici hint hab,
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [cdf_categoricalSupportMeasure_of_lt_first hθ p hz,
          cdf_categoricalSupportMeasure_of_lt_first hθ q hz, sub_self, zero_pow two_ne_zero],
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [cdf_categoricalSupportMeasure_of_last_le hθ p hz,
          cdf_categoricalSupportMeasure_of_last_le hθ q hz, sub_self, zero_pow two_ne_zero],
      zero_add, add_zero]
    have hle := intervalIntegral.integral_mono_on hab hint.intervalIntegrable
      (intervalIntegrable_const (c := S ^ 2)) fun z _ ↦ by
        have habs : |cdf (categoricalSupportMeasure θ p) z -
            cdf (categoricalSupportMeasure θ q) z| ≤ S := by
          rw [cdf_categoricalSupportMeasure, cdf_categoricalSupportMeasure,
            ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hS0] using habs)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  calc
    cramerDist (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q)
        ≤ Real.sqrt ((θ (Fin.last m) - θ 0) * S ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (θ (Fin.last m) - θ 0) * S := by
        rw [Real.sqrt_mul (sub_nonneg.mpr hab), Real.sqrt_sq hS0]

/-- Centered cumulative distribution `L²(ℝ)` representative of `categoricalSupportMeasure θ p`. -/
def categoricalCenteredCdfLp {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) : Lp ℝ 2 (volume : Measure ℝ) :=
  ((hasFiniteCramerNorm_iff _).mp (hasFiniteCramerNorm_categoricalSupportMeasure θ p)).toLp
    (centeredCdf (categoricalSupportMeasure θ p))

/-- Unfolding of `ProbabilityTheory.categoricalCenteredCdfLp`. -/
theorem categoricalCenteredCdfLp_def {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p : StdSimplex ℝ≥0 (Fin (m + 1))) :
    categoricalCenteredCdfLp θ p =
      ((hasFiniteCramerNorm_iff _).mp (hasFiniteCramerNorm_categoricalSupportMeasure θ p)).toLp
        (centeredCdf (categoricalSupportMeasure θ p)) := (rfl)

/-- `L²(ℝ)` distance between `categoricalCenteredCdfLp` classes equals `cramerDist`. -/
@[simp, grind =] theorem dist_categoricalCenteredCdfLp {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (p q : StdSimplex ℝ≥0 (Fin (m + 1))) :
    dist (categoricalCenteredCdfLp θ p) (categoricalCenteredCdfLp θ q) =
      cramerDist (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q) := by
  have hp := hasFiniteCramerNorm_categoricalSupportMeasure θ p
  have hq := hasFiniteCramerNorm_categoricalSupportMeasure θ q
  rw [dist_eq_norm, categoricalCenteredCdfLp_def, categoricalCenteredCdfLp_def,
    ← MemLp.toLp_sub hp hq, ← norm_toLp_cdf_sub hp hq]
  exact congrArg norm (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp))

/-- Injectivity of `categoricalCenteredCdfLp θ` for strictly increasing `θ`. -/
theorem categoricalCenteredCdfLp_injective {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ) :
    Function.Injective (categoricalCenteredCdfLp θ) := fun p q hpq ↦ by
  have hd : cramerDist (categoricalSupportMeasure θ p) (categoricalSupportMeasure θ q) = 0 := by
    rw [← dist_categoricalCenteredCdfLp, hpq, dist_self]
  exact categoricalSupportMeasure_injective hθ ((cramerDist_eq_zero_iff
    (hasFiniteCramerNorm_categoricalSupportMeasure θ p)
    (hasFiniteCramerNorm_categoricalSupportMeasure θ q)).mp hd)

/-- Continuity of `categoricalCenteredCdfLp θ` from the simplex into `L²(ℝ)`. -/
theorem continuous_categoricalCenteredCdfLp {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ) :
    Continuous (categoricalCenteredCdfLp θ) := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let g : StdSimplex ℝ≥0 (Fin (m + 1)) → ℝ := fun p ↦
    Real.sqrt (θ (Fin.last m) - θ 0) * ∑ j : Fin (m + 1), |(p.weights j : ℝ) - (p₀.weights j : ℝ)|
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g p₀ = 0 := by simp [g]
  filter_upwards [hg_cont.continuousAt.eventually (gt_mem_nhds (hg0.symm ▸ hε))] with p hp
  exact (dist_categoricalCenteredCdfLp θ p p₀).trans_lt
    ((cramerDist_categoricalSupportMeasure_le hθ p p₀).trans_lt hp)

/-- Closed embedding of `StdSimplex ℝ≥0 (Fin (m + 1))` into `L²(ℝ)` via
`categoricalCenteredCdfLp`. -/
theorem isClosedEmbedding_categoricalCenteredCdfLp {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : StrictMono θ) : Topology.IsClosedEmbedding (categoricalCenteredCdfLp θ) := by
  let _ : CompactSpace (StdSimplex ℝ≥0 (Fin (m + 1))) :=
    isCompact_univ_iff.mp isCompact_univ_stdSimplexNNReal
  exact (continuous_categoricalCenteredCdfLp hθ.monotone).isClosedEmbedding
    (categoricalCenteredCdfLp_injective hθ)

/-- Compactness of `Set.range (categoricalCenteredCdfLp θ)` in `L²(ℝ)`. -/
theorem isCompact_range_categoricalCenteredCdfLp {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : Monotone θ) :
    IsCompact (Set.range (categoricalCenteredCdfLp θ)) :=
  Set.image_univ (f := categoricalCenteredCdfLp θ) ▸
    isCompact_univ_stdSimplexNNReal.image (continuous_categoricalCenteredCdfLp hθ)

/-- Metric completeness of `Set.range (categoricalCenteredCdfLp θ)` in `L²(ℝ)`. -/
theorem isComplete_range_categoricalCenteredCdfLp {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ : Monotone θ) : IsComplete (Set.range (categoricalCenteredCdfLp θ)) :=
  (isCompact_range_categoricalCenteredCdfLp hθ).isComplete

/-- Completeness of `StdSimplex ℝ≥0 (Fin (m + 1))` under the Cramér metric `cramerDist`. -/
theorem exists_tendsto_of_cauchy_cramerDist {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    {p : ℕ → StdSimplex ℝ≥0 (Fin (m + 1))}
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      cramerDist (categoricalSupportMeasure θ (p j)) (categoricalSupportMeasure θ (p k)) < ε) :
    ∃ p_lim : StdSimplex ℝ≥0 (Fin (m + 1)),
      Tendsto p atTop (nhds p_lim) ∧
        Tendsto (fun n ↦
          cramerDist (categoricalSupportMeasure θ (p n)) (categoricalSupportMeasure θ p_lim))
          atTop (nhds 0) := by
  have hcauchy_lp : CauchySeq (fun n ↦ categoricalCenteredCdfLp θ (p n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ (hcauchy ε hε).imp fun _ hN j hj k hk ↦ by
      rw [dist_categoricalCenteredCdfLp]; exact hN j hj k hk
  obtain ⟨_, ⟨p_lim, rfl⟩, hu_lim⟩ := cauchySeq_tendsto_of_isComplete
    (isComplete_range_categoricalCenteredCdfLp hθ.monotone)
    (fun n ↦ Set.mem_range_self (p n)) hcauchy_lp
  exact ⟨p_lim,
    (isClosedEmbedding_categoricalCenteredCdfLp hθ).isEmbedding.tendsto_nhds_iff.mpr hu_lim,
    by simpa only [← dist_categoricalCenteredCdfLp] using tendsto_iff_dist_tendsto_zero.mp hu_lim⟩

private lemma categoricalSupportMeasure_single {m : ℕ} (θ : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    categoricalSupportMeasure θ (StdSimplex.single k) = Measure.dirac (θ k) := by
  have hw : ∀ j : Fin (m + 1), ((StdSimplex.single (R := ℝ≥0) k).weights j : ℝ≥0∞) =
      if j = k then 1 else 0 := fun j ↦ by
    change ((Finsupp.single k (1 : ℝ≥0) j : ℝ≥0) : ℝ≥0∞) = _
    by_cases hjk : j = k <;> simp [hjk]
  rw [categoricalSupportMeasure_eq_sum_dirac, Finset.sum_eq_single k]
  · rw [hw k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
  · intro j _ hjk; rw [hw j, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma categoricalCramerProj_eq_of_forall_cumWeight_eq {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) {μ ν : Measure ℝ}
    (h : ∀ j : Fin m, categoricalCramerCumWeight θ j μ = categoricalCramerCumWeight θ j ν) :
    categoricalCramerProj θ hθ μ = categoricalCramerProj θ hθ ν := by
  have hbnd : cramerBoundaryCum θ μ = cramerBoundaryCum θ ν := by
    ext r; cases r using Fin.cases with
    | zero => simp
    | succ s =>
      cases s using Fin.lastCases with
      | last => simp [Fin.succ_last]
      | cast j => simp_rw [cramerBoundaryCum_succ_castSucc]; exact h j
  have hw : categoricalCramerWeights θ hθ μ = categoricalCramerWeights θ hθ ν :=
    StdSimplex.ext (Finsupp.ext fun k ↦ by simp [categoricalCramerWeights, hbnd])
  rw [categoricalCramerProj_def, categoricalCramerProj_def, hw]

/-- Explicit linear-interpolation formula for `categoricalCramerProj θ hθ (Measure.dirac y)` when
`y ∈ Set.Icc (θ i.castSucc) (θ i.succ)`. -/
theorem categoricalCramerProj_dirac_of_mem_Icc {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (i : Fin m) {y : ℝ} (hy : y ∈ Set.Icc (θ i.castSucc) (θ i.succ)) :
    categoricalCramerProj θ hθ (Measure.dirac y) =
      ENNReal.ofReal ((θ i.succ - y) / (θ i.succ - θ i.castSucc)) •
          Measure.dirac (θ i.castSucc) +
        ENNReal.ofReal ((y - θ i.castSucc) / (θ i.succ - θ i.castSucc)) •
          Measure.dirac (θ i.succ) := by
  have hlen : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hθ i.castSucc_lt_succ)
  let α : ℝ := (y - θ i.castSucc) / (θ i.succ - θ i.castSucc)
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy.1) hlen.le
  have hα1 : α ≤ 1 := (div_le_one hlen).mpr (sub_le_sub_right hy.2 _)
  have h1α : 1 - α = (θ i.succ - y) / (θ i.succ - θ i.castSucc) := by
    dsimp [α]; field_simp [hlen.ne']; ring
  let ν : Measure ℝ := ENNReal.ofReal (1 - α) • Measure.dirac (θ i.castSucc) +
    ENNReal.ofReal α • Measure.dirac (θ i.succ)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_convexComb hα0 hα1
  have hproj_ν : categoricalCramerProj θ hθ ν = ν := by
    dsimp only [ν]
    rw [categoricalCramerProj_convexComb θ hθ _ _ hα0 hα1,
      ← categoricalSupportMeasure_single θ i.castSucc,
      ← categoricalSupportMeasure_single θ i.succ,
      categoricalCramerProj_categoricalSupportMeasure,
      categoricalCramerProj_categoricalSupportMeasure]
  rw [← h1α]; change categoricalCramerProj θ hθ (Measure.dirac y) = ν; rw [← hproj_ν]
  refine categoricalCramerProj_eq_of_forall_cumWeight_eq θ hθ fun j ↦ ?_
  let φ : ℝ → ℝ := fun w ↦ max 0 (θ j.succ - max (θ j.castSucc) w)
  have hφ_cont : Continuous φ := by fun_prop
  have hν_int : ∫ w, φ w ∂ν = (1 - α) * φ (θ i.castSucc) + α * φ (θ i.succ) := by
    have hi1 : Integrable φ (ENNReal.ofReal (1 - α) • Measure.dirac (θ i.castSucc)) :=
      (integrable_dirac (a := θ i.castSucc) (f := φ) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable φ (ENNReal.ofReal α • Measure.dirac (θ i.succ)) :=
      (integrable_dirac (a := θ i.succ) (f := φ) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hφ_cont.stronglyMeasurable,
      integral_dirac' _ _ hφ_cont.stronglyMeasurable,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0, smul_eq_mul,
      smul_eq_mul]
  rw [categoricalCramerCumWeight_eq_integral_clamp hθ j (Measure.dirac y),
    categoricalCramerCumWeight_eq_integral_clamp hθ j ν]
  change (θ j.succ - θ j.castSucc)⁻¹ * ∫ w, φ w ∂Measure.dirac y =
    (θ j.succ - θ j.castSucc)⁻¹ * ∫ w, φ w ∂ν
  rw [integral_dirac' _ _ hφ_cont.stronglyMeasurable, hν_int]; congr 1
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hj : θ j.succ ≤ θ i.castSucc := hθ.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    have h0 : ∀ w, θ i.castSucc ≤ w → φ w = 0 := fun w hw ↦ by
      dsimp [φ]; rw [max_eq_right ((hθ j.castSucc_lt_succ).le.trans (hj.trans hw)),
        max_eq_left (sub_nonpos.mpr (hj.trans hw))]
    rw [h0 y hy.1, h0 _ le_rfl, h0 _ (hθ i.castSucc_lt_succ).le]; ring
  · have haff : ∀ w ∈ Set.Icc (θ j.castSucc) (θ j.succ), φ w = θ j.succ - w := fun w hw ↦ by
      dsimp [φ]; rw [max_eq_right hw.1, max_eq_right (sub_nonneg.mpr hw.2)]
    rw [haff y hy, haff _ ⟨le_rfl, (hθ j.castSucc_lt_succ).le⟩,
      haff _ ⟨(hθ j.castSucc_lt_succ).le, le_rfl⟩, h1α]
    dsimp [α]; field_simp [hlen.ne']; ring
  · have hj : θ i.succ ≤ θ j.castSucc := hθ.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    have hc : ∀ w, w ≤ θ i.succ → φ w = θ j.succ - θ j.castSucc := fun w hw ↦ by
      dsimp [φ]; rw [max_eq_left (hw.trans hj),
        max_eq_right (sub_nonneg.mpr (hθ j.castSucc_lt_succ).le)]
    rw [hc y hy.2, hc _ (hθ i.castSucc_lt_succ).le, hc _ le_rfl]; ring

/-- Above `θ (Fin.last m)`, `categoricalCramerProj` clamps `Measure.dirac y` to
`Measure.dirac (θ (Fin.last m))`. -/
theorem categoricalCramerProj_dirac_of_last_le {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {y : ℝ} (hy : θ (Fin.last m) ≤ y) :
    categoricalCramerProj θ hθ (Measure.dirac y) = Measure.dirac (θ (Fin.last m)) := by
  have hfix : categoricalCramerProj θ hθ (Measure.dirac (θ (Fin.last m))) =
      Measure.dirac (θ (Fin.last m)) := by
    rw [← categoricalSupportMeasure_single θ (Fin.last m),
      categoricalCramerProj_categoricalSupportMeasure]
  rw [← hfix]
  refine categoricalCramerProj_eq_of_forall_cumWeight_eq θ hθ fun j ↦ ?_
  rw [categoricalCramerCumWeight_eq_integral_clamp hθ j (Measure.dirac y),
    categoricalCramerCumWeight_eq_integral_clamp hθ j (Measure.dirac (θ (Fin.last m))),
    integral_dirac' _ _ (by fun_prop : Continuous _).stronglyMeasurable,
    integral_dirac' _ _ (by fun_prop : Continuous _).stronglyMeasurable]
  have hj : θ j.succ ≤ θ (Fin.last m) := hθ.monotone (Fin.le_last j.succ)
  rw [max_eq_right ((hθ j.castSucc_lt_succ).le.trans (hj.trans hy)),
    max_eq_left (sub_nonpos.mpr (hj.trans hy)),
    max_eq_right ((hθ j.castSucc_lt_succ).le.trans hj), max_eq_left (sub_nonpos.mpr hj)]

/-- Boundary sharpness witness: for `θ (Fin.last m) < y`, `categoricalCramerProj θ hθ (dirac y)`
strictly alters the expectation. -/
theorem integral_id_categoricalCramerProj_dirac_ne_of_last_lt {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) {y : ℝ} (hy : θ (Fin.last m) < y) :
    ∫ z, z ∂categoricalCramerProj θ hθ (Measure.dirac y) ≠ ∫ z, z ∂Measure.dirac y := by
  rw [categoricalCramerProj_dirac_of_last_le θ hθ hy.le, integral_dirac, integral_dirac]
  exact hy.ne

end ProbabilityTheory

end
