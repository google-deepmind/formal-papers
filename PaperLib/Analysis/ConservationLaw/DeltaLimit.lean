/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Self-Similar Weak and Distributional Convergence to Delta Shocks and Vacuum States

This module develops filter-polymorphic measure-theoretic convergence theorems for families of
self-similar profiles `w : ι → ℝ → ℝ` concentrating mass on collapsing intervals while converging
outside them to two-state Heaviside profiles or three-state vacuum-gap profiles. It establishes
one-dimensional weak convergence against continuous compactly supported test functions on `ℝ`,
lifts the convergence to two-dimensional spacetime `ℝ × (0, ∞)` via spatial rescaling and
dominated convergence, and specializes all spacetime results to Mathlib's bundled test functions
`TestFunction Ω ℝ n`.

## Main declarations

* `ConservationLaw.heavisideStep`, `ConservationLaw.leftVacuumStep`,
  `ConservationLaw.rightVacuumStep`: canonical two-state Heaviside and three-state vacuum-gap
  step profiles, together with `_def`, evaluation, positive-time scaling, measurability,
  boundedness, and `Integrable` API lemmas.
* `ConservationLaw.tendsto_integral_selfSimilar_delta`: one-dimensional weak convergence of a
  collapsing-layer self-similar family to `heavisideStep` plus a weighted Dirac delta at `σ`.
* `ConservationLaw.tendsto_spacetime_selfSimilar_delta`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_delta_testFunction`: two-dimensional spacetime
  distributional convergence along the ray `x = σ * t` against continuous compactly supported
  functions and `TestFunction Ω ℝ n`.
* `ConservationLaw.tendsto_integral_selfSimilar_leftVacuum_delta`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_leftVacuum_delta`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_leftVacuum_delta_testFunction`: one-dimensional
  and spacetime convergence to a left vacuum gap `(uₗ, ν)` paired with a right delta shock at `ν`.
* `ConservationLaw.tendsto_integral_selfSimilar_delta_rightVacuum`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_delta_rightVacuum`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_delta_rightVacuum_testFunction`: symmetric
  one-dimensional and spacetime convergence to a left delta shock at `ν` paired with a right
  vacuum gap `(ν, uᵣ)`.
* `ConservationLaw.tendsto_spacetime_selfSimilar_delta_topHat_witness`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_leftVacuum_delta_witness`,
  `ConservationLaw.tendsto_spacetime_selfSimilar_delta_rightVacuum_witness`: concrete nontrivial
  narrowing top-hat witnesses on `ℝ` with nonzero states and nonzero Dirac weight.

## References

* Daria Bolbot, Dimitrios Mitsotakis, Athanasios E. Tzavaras, *Dispersive shocks in
  diffusive-dispersive approximations of elasticity and quantum-hydrodynamics*, arXiv:2301.00197
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ConservationLaw

open Filter MeasureTheory Set Topology

/-! ### 1. Canonical Step Functions -/

section StepFunctions

/-- Two-state Heaviside step function taking `aₗ` for `z < 0` and `aᵣ` for `0 ≤ z`. -/
def heavisideStep (aₗ aᵣ z : ℝ) : ℝ := if z < 0 then aₗ else aᵣ

theorem heavisideStep_def (aₗ aᵣ z : ℝ) :
    heavisideStep aₗ aᵣ z = if z < 0 then aₗ else aᵣ := rfl

@[simp, grind =]
theorem heavisideStep_of_lt {aₗ aᵣ z : ℝ} (hz : z < 0) :
    heavisideStep aₗ aᵣ z = aₗ := ite_eq_left hz

@[simp, grind =]
theorem heavisideStep_of_ge {aₗ aᵣ z : ℝ} (hz : 0 ≤ z) :
    heavisideStep aₗ aᵣ z = aᵣ := ite_eq_right (not_lt.mpr hz)

/-- Positive-time self-similar invariance of `heavisideStep` across the ray `x = σ * t`. -/
theorem heavisideStep_scale {aₗ aᵣ x σ t : ℝ} (ht : 0 < t) :
    heavisideStep aₗ aᵣ (x - σ * t) = heavisideStep aₗ aᵣ (x / t - σ) := by
  have hiff : x - σ * t < 0 ↔ x / t - σ < 0 := by
    rw [sub_lt_zero, sub_lt_zero, div_lt_iff₀ ht]
  simp only [heavisideStep_def, hiff]

theorem measurable_heavisideStep (aₗ aᵣ : ℝ) : Measurable (heavisideStep aₗ aᵣ) := by
  change Measurable (fun z : ℝ ↦ if z < 0 then aₗ else aᵣ)
  exact measurable_const.ite measurableSet_Iio measurable_const

theorem measurable_heavisideStep_sub (aₗ aᵣ σ : ℝ) :
    Measurable fun z : ℝ ↦ heavisideStep aₗ aᵣ (z - σ) :=
  (measurable_heavisideStep aₗ aᵣ).comp (measurable_id.sub_const σ)

theorem abs_heavisideStep_le (aₗ aᵣ z : ℝ) :
    |heavisideStep aₗ aᵣ z| ≤ max |aₗ| |aᵣ| := by
  rw [heavisideStep_def]
  split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Product of a shifted `heavisideStep` with a continuous compactly supported function is
integrable on `ℝ`. -/
theorem integrable_heavisideStep_mul {aₗ aᵣ σ : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z ↦ heavisideStep aₗ aᵣ (z - σ) * ψ z) :=
  (hψ_cont.integrable_of_hasCompactSupport hψ_supp).bdd_mul (c := max |aₗ| |aᵣ|)
    (measurable_heavisideStep_sub aₗ aᵣ σ).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using abs_heavisideStep_le aₗ aᵣ (z - σ))

/-- Three-state step function with a left vacuum gap: `aₗ` for `z ≤ uₗ`, `0` for `uₗ < z < ν`,
and `aᵣ` for `uₗ < z` and `ν ≤ z`. -/
def leftVacuumStep (aₗ aᵣ uₗ ν z : ℝ) : ℝ :=
  if z ≤ uₗ then aₗ else if z < ν then 0 else aᵣ

theorem leftVacuumStep_def (aₗ aᵣ uₗ ν z : ℝ) :
    leftVacuumStep aₗ aᵣ uₗ ν z = if z ≤ uₗ then aₗ else if z < ν then 0 else aᵣ := rfl

@[simp, grind =]
theorem leftVacuumStep_of_le {aₗ aᵣ uₗ ν z : ℝ} (hz : z ≤ uₗ) :
    leftVacuumStep aₗ aᵣ uₗ ν z = aₗ := ite_eq_left hz

@[simp, grind =]
theorem leftVacuumStep_of_gt_of_lt {aₗ aᵣ uₗ ν z : ℝ} (h₁ : uₗ < z) (h₂ : z < ν) :
    leftVacuumStep aₗ aᵣ uₗ ν z = 0 := by
  rw [leftVacuumStep_def, ite_eq_right (not_le.mpr h₁), ite_eq_left h₂]

@[simp, grind =]
theorem leftVacuumStep_of_gt_of_ge {aₗ aᵣ uₗ ν z : ℝ} (h₁ : uₗ < z) (h₂ : ν ≤ z) :
    leftVacuumStep aₗ aᵣ uₗ ν z = aᵣ := by
  rw [leftVacuumStep_def, ite_eq_right (not_le.mpr h₁), ite_eq_right (not_lt.mpr h₂)]

/-- Positive-time scaling identity for `leftVacuumStep`. -/
theorem leftVacuumStep_scale {aₗ aᵣ uₗ ν x t : ℝ} (ht : 0 < t) :
    leftVacuumStep aₗ aᵣ (uₗ * t) (ν * t) x = leftVacuumStep aₗ aᵣ uₗ ν (x / t) := by
  have h₁ : x ≤ uₗ * t ↔ x / t ≤ uₗ := (div_le_iff₀ ht).symm
  have h₂ : x < ν * t ↔ x / t < ν := (div_lt_iff₀ ht).symm
  simp only [leftVacuumStep_def, h₁, h₂]

theorem measurable_leftVacuumStep (aₗ aᵣ uₗ ν : ℝ) :
    Measurable (leftVacuumStep aₗ aᵣ uₗ ν) := by
  change Measurable (fun z : ℝ ↦ if z ≤ uₗ then aₗ else if z < ν then 0 else aᵣ)
  exact measurable_const.ite measurableSet_Iic
    (measurable_const.ite measurableSet_Iio measurable_const)

theorem abs_leftVacuumStep_le (aₗ aᵣ uₗ ν z : ℝ) :
    |leftVacuumStep aₗ aᵣ uₗ ν z| ≤ max |aₗ| |aᵣ| := by
  rw [leftVacuumStep_def]
  split_ifs
  · exact le_max_left _ _
  · rw [abs_zero]; exact le_trans (abs_nonneg aₗ) (le_max_left _ _)
  · exact le_max_right _ _

/-- Product of `leftVacuumStep` with a continuous compactly supported function is integrable
on `ℝ`. -/
theorem integrable_leftVacuumStep_mul {aₗ aᵣ uₗ ν : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z ↦ leftVacuumStep aₗ aᵣ uₗ ν z * ψ z) :=
  (hψ_cont.integrable_of_hasCompactSupport hψ_supp).bdd_mul (c := max |aₗ| |aᵣ|)
    (measurable_leftVacuumStep aₗ aᵣ uₗ ν).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using abs_leftVacuumStep_le aₗ aᵣ uₗ ν z)

/-- Three-state step function with a right vacuum gap: `aₗ` for `z < ν`, `0` for `ν ≤ z ≤ uᵣ`,
and `aᵣ` for `ν ≤ z` and `uᵣ < z`. -/
def rightVacuumStep (aₗ aᵣ ν uᵣ z : ℝ) : ℝ :=
  if z < ν then aₗ else if z ≤ uᵣ then 0 else aᵣ

theorem rightVacuumStep_def (aₗ aᵣ ν uᵣ z : ℝ) :
    rightVacuumStep aₗ aᵣ ν uᵣ z = if z < ν then aₗ else if z ≤ uᵣ then 0 else aᵣ := rfl

@[simp, grind =]
theorem rightVacuumStep_of_lt {aₗ aᵣ ν uᵣ z : ℝ} (hz : z < ν) :
    rightVacuumStep aₗ aᵣ ν uᵣ z = aₗ := ite_eq_left hz

@[simp, grind =]
theorem rightVacuumStep_of_ge_of_le {aₗ aᵣ ν uᵣ z : ℝ} (h₁ : ν ≤ z) (h₂ : z ≤ uᵣ) :
    rightVacuumStep aₗ aᵣ ν uᵣ z = 0 := by
  rw [rightVacuumStep_def, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

@[simp, grind =]
theorem rightVacuumStep_of_ge_of_gt {aₗ aᵣ ν uᵣ z : ℝ} (h₁ : ν ≤ z) (h₂ : uᵣ < z) :
    rightVacuumStep aₗ aᵣ ν uᵣ z = aᵣ := by
  rw [rightVacuumStep_def, ite_eq_right (not_lt.mpr h₁), ite_eq_right (not_le.mpr h₂)]

/-- Positive-time scaling identity for `rightVacuumStep`. -/
theorem rightVacuumStep_scale {aₗ aᵣ ν uᵣ x t : ℝ} (ht : 0 < t) :
    rightVacuumStep aₗ aᵣ (ν * t) (uᵣ * t) x = rightVacuumStep aₗ aᵣ ν uᵣ (x / t) := by
  have h₁ : x < ν * t ↔ x / t < ν := (div_lt_iff₀ ht).symm
  have h₂ : x ≤ uᵣ * t ↔ x / t ≤ uᵣ := (div_le_iff₀ ht).symm
  simp only [rightVacuumStep_def, h₁, h₂]

theorem measurable_rightVacuumStep (aₗ aᵣ ν uᵣ : ℝ) :
    Measurable (rightVacuumStep aₗ aᵣ ν uᵣ) := by
  change Measurable (fun z : ℝ ↦ if z < ν then aₗ else if z ≤ uᵣ then 0 else aᵣ)
  exact measurable_const.ite measurableSet_Iio
    (measurable_const.ite measurableSet_Iic measurable_const)

theorem abs_rightVacuumStep_le (aₗ aᵣ ν uᵣ z : ℝ) :
    |rightVacuumStep aₗ aᵣ ν uᵣ z| ≤ max |aₗ| |aᵣ| := by
  rw [rightVacuumStep_def]
  split_ifs
  · exact le_max_left _ _
  · rw [abs_zero]; exact le_trans (abs_nonneg aₗ) (le_max_left _ _)
  · exact le_max_right _ _

/-- Product of `rightVacuumStep` with a continuous compactly supported function is integrable
on `ℝ`. -/
theorem integrable_rightVacuumStep_mul {aₗ aᵣ ν uᵣ : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z ↦ rightVacuumStep aₗ aᵣ ν uᵣ z * ψ z) :=
  (hψ_cont.integrable_of_hasCompactSupport hψ_supp).bdd_mul (c := max |aₗ| |aᵣ|)
    (measurable_rightVacuumStep aₗ aᵣ ν uᵣ).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using abs_rightVacuumStep_le aₗ aᵣ ν uᵣ z)

end StepFunctions

/-! ### 2. Private Measure-Theoretic Building Blocks -/

section Helpers

private lemma bounded_abs_of_compactSupport {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  exact ⟨max M 0, le_max_right _ _, fun x ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM x) (le_max_left _ _)⟩

private lemma not_mem_Icc_abs_gt {R x : ℝ} (hR : 0 ≤ R) (hx : x ∉ Icc (-R) R) : R < |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (lt_of_lt_of_le h (neg_nonpos.mpr hR))]; linarith
  · exact lt_of_lt_of_le h (le_abs_self x)

private lemma exists_support_radius_prod {φ : ℝ × ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ (x, t) = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x t hxt ↦ ?_⟩
  by_contra hne
  have hmem : (x, t) ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
  have hle : dist (x, t) (0 : ℝ × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  have hle' : max |x| |t| ≤ max R₀ 1 := le_trans hle (le_max_left _ _)
  rcases hxt with hx | ht
  · exact not_lt_of_ge (le_trans (le_max_left _ _) hle') hx
  · exact not_lt_of_ge (le_trans (le_max_right _ _) hle') ht

private lemma hasCompactSupport_slice {φ : ℝ × ℝ → ℝ} (hφ_supp : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    HasCompactSupport fun ζ : ℝ ↦ φ (ζ * t, t) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R / t)) (b := R / t))
    fun ζ hζ ↦ ?_
  by_contra hnot
  have hgt : R / t < |ζ| := not_mem_Icc_abs_gt (div_nonneg hR_pos.le ht.le) hnot
  have hgt' : R < |ζ * t| := by
    rw [abs_mul, abs_of_pos ht]; exact (div_lt_iff₀ ht).mp hgt
  exact hζ (hR (ζ * t) t (Or.inl hgt'))

private lemma continuous_slice {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (t : ℝ) :
    Continuous fun ζ : ℝ ↦ φ (ζ * t, t) :=
  hφ_cont.comp ((continuous_id.mul continuous_const).prodMk continuous_const)

private lemma integral_Iic_eq_Iio (f : ℝ → ℝ) (a : ℝ) :
    ∫ ζ in Iic a, f ζ = ∫ ζ in Iio a, f ζ :=
  setIntegral_congr_set Iio_ae_eq_Iic.symm

private lemma integrableOn_of_eq_on_Iio {f g : ℝ → ℝ} {a : ℝ}
    (hg : Integrable g) (hfg : ∀ ζ < a, f ζ = g ζ) :
    IntegrableOn f (Iic a) := by
  have hae : f =ᵐ[volume.restrict (Iic a)] g := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact (ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun ζ hζ ↦ hfg ζ hζ)
  exact hg.integrableOn.congr_fun_ae hae.symm

private lemma setIntegral_Iic_eq_of_eq_on_Iio {f g : ℝ → ℝ} {a : ℝ}
    (hfg : ∀ ζ < a, f ζ = g ζ) :
    ∫ ζ in Iic a, f ζ = ∫ ζ in Iic a, g ζ := by
  rw [integral_Iic_eq_Iio, integral_Iic_eq_Iio]
  exact setIntegral_congr_fun measurableSet_Iio fun ζ hζ ↦ hfg ζ hζ

private lemma abs_sub_setIntegral_Iic_le {f : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f) (hfM : ∀ ζ, |f ζ| ≤ M) (a b : ℝ) :
    |(∫ ζ in Iic a, f ζ) - ∫ ζ in Iic b, f ζ| ≤ M * |a - b| := by
  have hstep : ∀ u v : ℝ, u ≤ v →
      |(∫ ζ in Iic v, f ζ) - ∫ ζ in Iic u, f ζ| ≤ M * (v - u) := fun u v huv ↦ by
    have hadd : ∫ ζ in Iic v, f ζ = (∫ ζ in Iic u, f ζ) + ∫ ζ in Ioc u v, f ζ := by
      rw [← Iic_union_Ioc_eq_Iic huv,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf.integrableOn hf.integrableOn]
    rw [hadd, add_sub_cancel_left]
    calc
      |∫ ζ in Ioc u v, f ζ| ≤ ∫ ζ in Ioc u v, |f ζ| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := f) (μ := volume.restrict (Ioc u v))
      _ ≤ ∫ _ in Ioc u v, M :=
        setIntegral_mono_on hf.norm.integrableOn
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun ζ _ ↦ hfM ζ
      _ = M * (v - u) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huv), mul_comm]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep b a hba

private lemma abs_sub_setIntegral_Ioi_le {f : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f) (hfM : ∀ ζ, |f ζ| ≤ M) (a b : ℝ) :
    |(∫ ζ in Ioi a, f ζ) - ∫ ζ in Ioi b, f ζ| ≤ M * |a - b| := by
  have ha : (∫ ζ in Iic a, f ζ) + ∫ ζ in Ioi a, f ζ = ∫ ζ, f ζ := by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hf
  have hb : (∫ ζ in Iic b, f ζ) + ∫ ζ in Ioi b, f ζ = ∫ ζ, f ζ := by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hf
  have heq : (∫ ζ in Ioi a, f ζ) - ∫ ζ in Ioi b, f ζ =
      -((∫ ζ in Iic a, f ζ) - ∫ ζ in Iic b, f ζ) := by linarith
  rw [heq, abs_neg]
  exact abs_sub_setIntegral_Iic_le hf hfM a b

private lemma tendsto_of_lipschitz_dist {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {α : ι → ℝ} {L a b : ℝ} (hL : 0 ≤ L)
    (hα : Tendsto α l (𝓝 a)) (hbound : ∀ i, dist (f i) b ≤ L * dist (α i) a) :
    Tendsto f l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < L + 1 := by linarith
  filter_upwards [(Metric.tendsto_nhds.mp hα) (ε / (L + 1)) (div_pos hε hK)] with i hi
  calc
    dist (f i) b ≤ L * dist (α i) a := hbound i
    _ ≤ (L + 1) * dist (α i) a := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hi hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma tendsto_setIntegral_Iic_const_mul {ι : Type*} {l : Filter ι}
    {α : ι → ℝ} {a c : ℝ} {ψ : ℝ → ℝ}
    (hα : Tendsto α l (𝓝 a)) (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ in Iic (α i), c * ψ ζ) l (𝓝 (∫ ζ in Iic a, c * ψ ζ)) := by
  obtain ⟨M, hM, hψM⟩ := bounded_abs_of_compactSupport hψ_cont hψ_supp
  have hf : Integrable (fun ζ ↦ c * ψ ζ) :=
    (hψ_cont.integrable_of_hasCompactSupport hψ_supp).const_mul c
  refine tendsto_of_lipschitz_dist (mul_nonneg (abs_nonneg c) hM) hα fun i ↦ ?_
  simpa [Real.dist_eq, abs_mul] using abs_sub_setIntegral_Iic_le hf
    (fun ζ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψM ζ) (abs_nonneg c)) (α i) a

private lemma tendsto_setIntegral_Ioi_const_mul {ι : Type*} {l : Filter ι}
    {β : ι → ℝ} {b c : ℝ} {ψ : ℝ → ℝ}
    (hβ : Tendsto β l (𝓝 b)) (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ in Ioi (β i), c * ψ ζ) l (𝓝 (∫ ζ in Ioi b, c * ψ ζ)) := by
  obtain ⟨M, hM, hψM⟩ := bounded_abs_of_compactSupport hψ_cont hψ_supp
  have hf : Integrable (fun ζ ↦ c * ψ ζ) :=
    (hψ_cont.integrable_of_hasCompactSupport hψ_supp).const_mul c
  refine tendsto_of_lipschitz_dist (mul_nonneg (abs_nonneg c) hM) hβ fun i ↦ ?_
  simpa [Real.dist_eq, abs_mul] using abs_sub_setIntegral_Ioi_le hf
    (fun ζ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψM ζ) (abs_nonneg c)) (β i) b

private lemma tendsto_setIntegral_Ioc_delta_mul {ι : Type*} {l : Filter ι}
    {w : ι → ℝ → ℝ} {α β : ι → ℝ} {σ W : ℝ} {ψ : ℝ → ℝ}
    (hα : Tendsto α l (𝓝 σ)) (hβ : Tendsto β l (𝓝 σ))
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ * ψ ζ) l (𝓝 (W * ψ σ)) := by
  obtain ⟨M, _, hψM⟩ := bounded_abs_of_compactSupport hψ_cont hψ_supp
  obtain ⟨C, hC⟩ := hw_l1_bdd
  have hmass_mul : Tendsto (fun i ↦ (∫ ζ in Ioc (α i) (β i), w i ζ) * ψ σ) l (𝓝 (W * ψ σ)) :=
    hw_mass.mul_const (ψ σ)
  have hrem : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ * (ψ ζ - ψ σ)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C' : ℝ := max C 0 + 1
    have hC'_pos : 0 < C' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (ε / C')
      (div_pos hε hC'_pos)
    filter_upwards [hw_int, hC, (Metric.tendsto_nhds.mp hα) δ hδ_pos,
      (Metric.tendsto_nhds.mp hβ) δ hδ_pos] with i hi_int hi_l1 hi_α hi_β
    rw [Real.dist_eq, sub_zero]
    have hsub_le : ∀ ζ ∈ Ioc (α i) (β i), |ψ ζ - ψ σ| ≤ ε / C' := fun ζ hζ ↦ by
      have hdist : dist ζ σ < δ := by
        rw [Real.dist_eq] at hi_α hi_β ⊢
        rw [abs_lt] at hi_α hi_β ⊢
        exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      exact le_of_lt (by simpa [Real.dist_eq] using hδ hdist)
    have hint_prod : IntegrableOn (fun ζ ↦ w i ζ * (ψ ζ - ψ σ)) (Ioc (α i) (β i)) := by
      refine hi_int.mul_bdd (c := 2 * M)
        ((hψ_cont.sub continuous_const).aestronglyMeasurable) ?_
      exact ae_of_all _ fun ζ ↦ by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (by linarith [hψM ζ, hψM σ])
    have hint_rhs : IntegrableOn (fun ζ ↦ |w i ζ| * (ε / C')) (Ioc (α i) (β i)) :=
      hi_int.norm.mul_const (ε / C')
    calc
      |∫ ζ in Ioc (α i) (β i), w i ζ * (ψ ζ - ψ σ)|
          ≤ ∫ ζ in Ioc (α i) (β i), |w i ζ * (ψ ζ - ψ σ)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun ζ ↦ w i ζ * (ψ ζ - ψ σ)) (μ := volume.restrict (Ioc (α i) (β i)))
      _ ≤ ∫ ζ in Ioc (α i) (β i), |w i ζ| * (ε / C') := by
            refine setIntegral_mono_on hint_prod.norm hint_rhs measurableSet_Ioc fun ζ hζ ↦ ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub_le ζ hζ) (abs_nonneg _)
      _ = (∫ ζ in Ioc (α i) (β i), |w i ζ|) * (ε / C') := integral_mul_const _ _
      _ ≤ C * (ε / C') := mul_le_mul_of_nonneg_right hi_l1 (div_nonneg hε.le hC'_pos.le)
      _ ≤ max C 0 * (ε / C') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hε.le hC'_pos.le)
      _ < C' * (ε / C') :=
            mul_lt_mul_of_pos_right (by dsimp [C']; linarith) (div_pos hε hC'_pos)
      _ = ε := mul_div_cancel₀ ε hC'_pos.ne'
  have hsum : Tendsto (fun i ↦ (∫ ζ in Ioc (α i) (β i), w i ζ * (ψ ζ - ψ σ)) +
      (∫ ζ in Ioc (α i) (β i), w i ζ) * ψ σ) l (𝓝 (0 + W * ψ σ)) := hrem.add hmass_mul
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hw_int] with i hi_int
  have hint_mul : IntegrableOn (fun ζ ↦ w i ζ * ψ ζ) (Ioc (α i) (β i)) :=
    hi_int.mul_bdd (c := M) hψ_cont.aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ by simpa [Real.norm_eq_abs] using hψM ζ)
  have hsub : ∫ ζ in Ioc (α i) (β i), w i ζ * (ψ ζ - ψ σ) =
      (∫ ζ in Ioc (α i) (β i), w i ζ * ψ ζ) - (∫ ζ in Ioc (α i) (β i), w i ζ) * ψ σ := by
    calc
      ∫ ζ in Ioc (α i) (β i), w i ζ * (ψ ζ - ψ σ)
          = ∫ ζ in Ioc (α i) (β i), (w i ζ * ψ ζ - w i ζ * ψ σ) :=
            setIntegral_congr_fun measurableSet_Ioc fun ζ _ ↦ by ring
      _ = (∫ ζ in Ioc (α i) (β i), w i ζ * ψ ζ) - ∫ ζ in Ioc (α i) (β i), w i ζ * ψ σ :=
            integral_sub hint_mul (hi_int.mul_const (ψ σ))
      _ = (∫ ζ in Ioc (α i) (β i), w i ζ * ψ ζ) - (∫ ζ in Ioc (α i) (β i), w i ζ) * ψ σ := by
            rw [integral_mul_const]
  linarith

private lemma tendsto_setIntegral_Ioc_vacuum_mul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {a b : ι → ℝ} {p q : ℝ} {ψ : ℝ → ℝ}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q))
    (hw_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (a i) (b i))))
    (hw_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (a i) (b i), |w i ζ| ≤ M)
    (hw_zero : ∀ ζ, p < ζ → ζ < q → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ in Ioc (a i) (b i), w i ζ * ψ ζ) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hw_bdd
  let F : ι → ℝ → ℝ := fun i ↦ (Ioc (a i) (b i)).indicator fun ζ ↦ w i ζ * ψ ζ
  have heq : ∀ i, ∫ ζ in Ioc (a i) (b i), w i ζ * ψ ζ = ∫ ζ, F i ζ := fun i ↦
    (integral_indicator measurableSet_Ioc).symm
  simp_rw [heq]
  have hF_meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume := by
    filter_upwards [hw_meas] with i hi
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hi.mul hψ_cont.aestronglyMeasurable)
  have hbound_int : Integrable (fun ζ ↦ max M 0 * |ψ ζ|) volume :=
    (hψ_cont.integrable_of_hasCompactSupport hψ_supp).norm.const_mul (max M 0)
  have hF_bound : ∀ᶠ i in l, ∀ᵐ ζ ∂volume, ‖F i ζ‖ ≤ max M 0 * |ψ ζ| := by
    filter_upwards [hM] with i hi
    refine ae_of_all _ fun ζ ↦ ?_
    by_cases hζ : ζ ∈ Ioc (a i) (b i)
    · simp only [F, indicator_of_mem hζ, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hi ζ hζ) (le_max_left _ _)) (abs_nonneg _)
    · simp only [F, indicator_of_notMem hζ, norm_zero]
      exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
  have hF_lim : ∀ᵐ ζ ∂volume, Tendsto (fun i ↦ F i ζ) l (𝓝 0) := by
    have hnull : ({p, q} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact (Set.toFinite ({p, q} : Set ℝ)).measure_zero volume
    filter_upwards [hnull] with ζ hζ
    have hζp : ζ ≠ p := fun h ↦ hζ (Or.inl h)
    have hζq : ζ ≠ q := fun h ↦ hζ (Or.inr h)
    rcases lt_or_gt_of_ne hζp with hltp | hgtp
    · have hev : ∀ᶠ i in l, F i ζ = 0 := by
        filter_upwards [ha.eventually (Ioi_mem_nhds hltp)] with i hi
        exact indicator_of_notMem (fun hmem : ζ ∈ Ioc (a i) (b i) ↦ not_lt_of_ge hmem.1.le hi) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ hi ↦ hi.symm)
    · rcases lt_or_gt_of_ne hζq with hltq | hgtq
      · have hev : ∀ᶠ i in l, F i ζ = w i ζ * ψ ζ := by
          filter_upwards [ha.eventually (Iio_mem_nhds hgtp), hb.eventually (Ioi_mem_nhds hltq)]
            with i hia hib
          exact indicator_of_mem (⟨hia, hib.le⟩ : ζ ∈ Ioc (a i) (b i)) _
        have hmul : Tendsto (fun i ↦ w i ζ * ψ ζ) l (𝓝 (0 * ψ ζ)) :=
          (hw_zero ζ hgtp hltq).mul_const (ψ ζ)
        rw [zero_mul] at hmul
        exact hmul.congr' (hev.mono fun _ hi ↦ hi.symm)
      · have hev : ∀ᶠ i in l, F i ζ = 0 := by
          filter_upwards [hb.eventually (Iio_mem_nhds hgtq)] with i hi
          exact indicator_of_notMem (fun hmem : ζ ∈ Ioc (a i) (b i) ↦ not_lt_of_ge hmem.2 hi) _
        exact tendsto_const_nhds.congr' (hev.mono fun _ hi ↦ hi.symm)
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun ζ ↦ max M 0 * |ψ ζ|) hF_meas hF_bound hbound_int hF_lim

private lemma integral_heavisideStep_eq_add {aₗ aᵣ σ : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ ζ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ =
      (∫ ζ in Iic σ, aₗ * ψ ζ) + ∫ ζ in Ioi σ, aᵣ * ψ ζ := by
  have hint := integrable_heavisideStep_mul (aₗ := aₗ) (aᵣ := aᵣ) (σ := σ) hψ_cont hψ_supp
  have hsplit : ∫ ζ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ =
      (∫ ζ in Iic σ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ) +
        ∫ ζ in Ioi σ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ := by
    rw [← compl_Iic]; exact (integral_add_compl measurableSet_Iic hint).symm
  have h1 : ∫ ζ in Iic σ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ = ∫ ζ in Iic σ, aₗ * ψ ζ :=
    setIntegral_Iic_eq_of_eq_on_Iio fun ζ hζ ↦ by rw [heavisideStep_of_lt (sub_neg.mpr hζ)]
  have h2 : ∫ ζ in Ioi σ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ = ∫ ζ in Ioi σ, aᵣ * ψ ζ :=
    setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      rw [heavisideStep_of_ge (sub_nonneg.mpr hζ.le)]
  rw [hsplit, h1, h2]

private lemma integral_leftVacuumStep_eq_add {aₗ aᵣ uₗ ν : ℝ} (huν : uₗ ≤ ν) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ ζ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ =
      (∫ ζ in Iic uₗ, aₗ * ψ ζ) + ∫ ζ in Ioi ν, aᵣ * ψ ζ := by
  have hint := integrable_leftVacuumStep_mul (aₗ := aₗ) (aᵣ := aᵣ) (uₗ := uₗ) (ν := ν)
    hψ_cont hψ_supp
  have h1 : ∫ ζ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ =
      (∫ ζ in Iic ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ) +
        ∫ ζ in Ioi ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ := by
    rw [← compl_Iic]; exact (integral_add_compl measurableSet_Iic hint).symm
  have h2 : ∫ ζ in Iic ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ =
      (∫ ζ in Iic uₗ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ) +
        ∫ ζ in Ioc uₗ ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ := by
    rw [← Iic_union_Ioc_eq_Iic huν,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
  have hleft : ∫ ζ in Iic uₗ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ = ∫ ζ in Iic uₗ, aₗ * ψ ζ :=
    setIntegral_congr_fun measurableSet_Iic fun ζ hζ ↦ by rw [leftVacuumStep_of_le hζ]
  have hmid : ∫ ζ in Ioc uₗ ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ = 0 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
    rw [leftVacuumStep_of_gt_of_lt hζ.1 hζ.2, zero_mul]
  have hright : ∫ ζ in Ioi ν, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ = ∫ ζ in Ioi ν, aᵣ * ψ ζ :=
    setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      rw [leftVacuumStep_of_gt_of_ge (lt_of_le_of_lt huν hζ) hζ.le]
  rw [h1, h2, hleft, hmid, add_zero, hright]

private lemma integral_rightVacuumStep_eq_add {aₗ aᵣ ν uᵣ : ℝ} (hνu : ν ≤ uᵣ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ ζ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ =
      (∫ ζ in Iic ν, aₗ * ψ ζ) + ∫ ζ in Ioi uᵣ, aᵣ * ψ ζ := by
  have hint := integrable_rightVacuumStep_mul (aₗ := aₗ) (aᵣ := aᵣ) (ν := ν) (uᵣ := uᵣ)
    hψ_cont hψ_supp
  have h1 : ∫ ζ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ =
      (∫ ζ in Iic uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ) +
        ∫ ζ in Ioi uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ := by
    rw [← compl_Iic]; exact (integral_add_compl measurableSet_Iic hint).symm
  have h2 : ∫ ζ in Iic uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ =
      (∫ ζ in Iic ν, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ) +
        ∫ ζ in Ioc ν uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ := by
    rw [← Iic_union_Ioc_eq_Iic hνu,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
  have hleft : ∫ ζ in Iic ν, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ = ∫ ζ in Iic ν, aₗ * ψ ζ :=
    setIntegral_Iic_eq_of_eq_on_Iio fun ζ hζ ↦ by rw [rightVacuumStep_of_lt hζ]
  have hmid : ∫ ζ in Ioc ν uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ by
      rw [rightVacuumStep_of_ge_of_le hζ.1.le hζ.2, zero_mul]
  have hright : ∫ ζ in Ioi uᵣ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ = ∫ ζ in Ioi uᵣ, aᵣ * ψ ζ :=
    setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      rw [rightVacuumStep_of_ge_of_gt (le_trans hνu hζ.le) hζ]
  rw [h1, h2, hleft, hmid, add_zero, hright]

private lemma integral_selfSimilar_changeVar (g : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, g (x / t) * φ (x, t) = t * ∫ ζ : ℝ, g ζ * φ (ζ * t, t) := by
  have hfun : (fun x : ℝ ↦ g (x / t) * φ (x, t)) =
      fun x : ℝ ↦ (fun ζ : ℝ ↦ g ζ * φ (ζ * t, t)) (x / t) := by
    ext x; simp only [div_mul_cancel₀ x ht.ne']
  rw [hfun]
  have hcomp := Measure.integral_comp_div (fun ζ : ℝ ↦ g ζ * φ (ζ * t, t)) t
  simpa [smul_eq_mul, abs_of_pos ht] using hcomp

private lemma continuousOn_integral_bdd_mul_slice {g : ℝ → ℝ} {B : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ ζ, |g ζ| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ ↦ t * ∫ ζ : ℝ, g ζ * φ (ζ * t, t)) (Ioi 0) := by
  obtain ⟨M, _, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  obtain ⟨R, _, hR⟩ := exists_support_radius_prod hφ_supp
  have hB : 0 ≤ max B 0 := le_max_right _ _
  refine continuousOn_id.mul fun t₀ (ht₀ : 0 < t₀) ↦ ContinuousAt.continuousWithinAt ?_
  let r : ℝ := 2 * R / t₀
  let bound : ℝ → ℝ := (Icc (-r) r).indicator fun _ ↦ max B 0 * M
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t ↦ hg_meas.mul (continuous_slice hφ_cont t).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with t ht
    refine ae_of_all _ fun ζ ↦ ?_
    by_cases hζ : ζ ∈ Icc (-r) r
    · simp only [bound, indicator_of_mem hζ, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (le_trans (hg_bdd ζ) (le_max_left _ _)) (hφM _) (abs_nonneg _) hB
    · have hgt : r < |ζ| := not_mem_Icc_abs_gt (by positivity) hζ
      have hgt' : R < |ζ * t| := by
        rw [abs_mul, abs_of_pos (lt_trans (half_pos ht₀) ht)]
        have h1 : R = r * (t₀ / 2) := by dsimp [r]; field_simp [ht₀.ne']
        have h2 : r * (t₀ / 2) < |ζ| * t :=
          mul_lt_mul' hgt.le ht (half_pos ht₀).le (lt_of_le_of_lt (by positivity) hgt)
        linarith
      simp only [bound, indicator_of_notMem hζ, Real.norm_eq_abs, hR (ζ * t) t (Or.inl hgt'),
        mul_zero, abs_zero, le_rfl]
  · exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  · exact ae_of_all _ fun ζ ↦ (continuous_const.mul
      (hφ_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_id))).continuousAt

private lemma integrableOn_spacetime_of_bdd_measurable {g : ℝ → ℝ} {B : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ ζ, |g ζ| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, g (x / t) * φ (x, t)) (Ioi 0) := by
  obtain ⟨M, _, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, g (x / t) * φ (x, t)) (Ioi 0) :=
    (continuousOn_integral_bdd_mul_slice hg_meas hg_bdd hφ_cont hφ_supp).congr
      fun _ ht ↦ integral_selfSimilar_changeVar g φ ht
  have hdom : IntegrableOn (fun t : ℝ ↦ (Ioc 0 R).indicator (fun _ ↦ max B 0 * M * (2 * R)) t)
      (Ioi 0) :=
    ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc).integrableOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs]
  by_cases htR : t ≤ R
  · rw [indicator_of_mem (⟨ht, htR⟩ : t ∈ Ioc 0 R)]
    have hcomp_meas : AEStronglyMeasurable (fun x : ℝ ↦ g (x / t) * φ (x, t)) volume := by
      have hq : QuasiMeasurePreserving (fun x : ℝ ↦ x / t) volume volume := by
        simpa [div_eq_mul_inv, smul_eq_mul, mul_comm] using
          (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) (inv_ne_zero ht.ne'))
      exact (hg_meas.comp_quasiMeasurePreserving hq).mul
        (hφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hbind : Integrable (fun x : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ max B 0 * M) x) :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    have hnorm_le : ∀ x, |g (x / t) * φ (x, t)| ≤
        (Icc (-R) R).indicator (fun _ ↦ max B 0 * M) x := fun x ↦ by
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx, abs_mul]
        exact mul_le_mul (le_trans (hg_bdd _) (le_max_left _ _)) (hφM _) (abs_nonneg _)
          (le_max_right _ _)
      · rw [indicator_of_notMem hx, hR x t (Or.inl (not_mem_Icc_abs_gt hR_pos.le hx)),
          mul_zero, abs_zero]
    have hint_f : Integrable (fun x : ℝ ↦ |g (x / t) * φ (x, t)|) :=
      hbind.mono' hcomp_meas.norm (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hnorm_le x)
    calc
      |∫ x : ℝ, g (x / t) * φ (x, t)|
          ≤ ∫ x : ℝ, |g (x / t) * φ (x, t)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun x : ℝ ↦ g (x / t) * φ (x, t)) (μ := volume)
      _ ≤ ∫ x : ℝ, (Icc (-R) R).indicator (fun _ ↦ max B 0 * M) x :=
            integral_mono hint_f hbind hnorm_le
      _ = max B 0 * M * (2 * R) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
            ring
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ htR h.2)]
    have hzero : ∀ x : ℝ, g (x / t) * φ (x, t) = 0 := fun x ↦ by
      rw [hR x t (Or.inr (by rw [abs_of_pos ht]; exact not_le.mp htR)), mul_zero]
    simp [hzero]

private lemma continuous_mul_setIntegral_of_integrableOn {w : ℝ → ℝ} {s : Set ℝ}
    (hw : IntegrableOn w s) {φ : ℝ × ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Continuous fun t : ℝ ↦ t * ∫ ζ in s, w ζ * φ (ζ * t, t) := by
  obtain ⟨M, _, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  refine continuous_id.mul (continuous_of_dominated (bound := fun ζ ↦ |w ζ| * M) ?_ ?_ ?_ ?_)
  · exact fun t ↦ hw.aestronglyMeasurable.mul (continuous_slice hφ_cont t).aestronglyMeasurable
  · exact fun t ↦ ae_of_all _ fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hφM _) (abs_nonneg _)
  · exact hw.norm.mul_const M
  · exact ae_of_all _ fun ζ ↦ continuous_const.mul
      (hφ_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_id))

private lemma integrableOn_ray_test {W σ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun t : ℝ ↦ W * t * φ (σ * t, t)) (Ioi 0) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  have hcont : Continuous fun t : ℝ ↦ W * t * φ (σ * t, t) :=
    (continuous_const.mul continuous_id).mul
      (hφ_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_id))
  have hsupp : HasCompactSupport fun t : ℝ ↦ W * t * φ (σ * t, t) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun t ht ↦ ?_
    by_contra hnot
    have hgt : R < |t| := not_mem_Icc_abs_gt hR_pos.le hnot
    exact ht (by dsimp only; rw [hR (σ * t) t (Or.inr hgt), mul_zero])
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma tendsto_spacetime_of_pointwise_and_bound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {g : ℝ → ℝ} {B σ W R K : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ ζ, |g ζ| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hpt : ∀ t > 0, Tendsto (fun i ↦ ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ x : ℝ, g (x / t) * φ (x, t)) + W * t * φ (σ * t, t))))
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, w i (x / t) * φ (x, t))
      (volume.restrict (Ioi 0)))
    (hbdd : ∀ᶠ i in l, ∀ t > 0, |∫ x : ℝ, w i (x / t) * φ (x, t)| ≤
      (Ioc 0 R).indicator (fun _ ↦ K) t) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, g (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (σ * t, t))) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (Ioc 0 R).indicator (fun _ ↦ K) t) (Ioi 0) :=
    ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hlim : Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 (∫ t in Ioi (0 : ℝ), ((∫ x : ℝ, g (x / t) * φ (x, t)) + W * t * φ (σ * t, t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ (Ioc 0 R).indicator (fun _ ↦ K) t) hmeas ?_ hdom ?_
    · filter_upwards [hbdd] with i hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [Real.norm_eq_abs] using hi t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt t ht
  rw [integral_add
    (integrableOn_spacetime_of_bdd_measurable hg_meas hg_bdd hφ_cont hφ_supp)
    (integrableOn_ray_test hφ_cont hφ_supp)] at hlim
  exact hlim

private lemma abs_mul_setIntegral_le_of_bdd {w : ℝ → ℝ} {s : Set ℝ} {B R M : ℝ}
    (hs : MeasurableSet s)
    (hw_meas : AEStronglyMeasurable w (volume.restrict s)) (hw_bdd : ∀ ζ ∈ s, |w ζ| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hR_pos : 0 < R) (hR : ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ (x, t) = 0)
    (hφM : ∀ p, |φ p| ≤ M) {t : ℝ} (ht : 0 < t) :
    |t * ∫ ζ in s, w ζ * φ (ζ * t, t)| ≤ max B 0 * M * (2 * R) := by
  have hcont_sl := continuous_slice hφ_cont t
  have hsupp_sl := hasCompactSupport_slice hφ_supp ht
  have hprod_int : IntegrableOn (fun ζ ↦ w ζ * φ (ζ * t, t)) s :=
    (hcont_sl.integrable_of_hasCompactSupport hsupp_sl).integrableOn.bdd_mul (c := max B 0)
      hw_meas ((ae_restrict_iff' hs).mpr (ae_of_all _ fun ζ hζ ↦ by
        rw [Real.norm_eq_abs]; exact le_trans (hw_bdd ζ hζ) (le_max_left _ _)))
  have hint_sl : Integrable (fun ζ : ℝ ↦ max B 0 * |φ (ζ * t, t)|) :=
    (hcont_sl.integrable_of_hasCompactSupport hsupp_sl).norm.const_mul (max B 0)
  have h1 : |∫ ζ in s, w ζ * φ (ζ * t, t)| ≤ ∫ ζ : ℝ, max B 0 * |φ (ζ * t, t)| := by
    calc
      |∫ ζ in s, w ζ * φ (ζ * t, t)|
          ≤ ∫ ζ in s, |w ζ * φ (ζ * t, t)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun ζ ↦ w ζ * φ (ζ * t, t)) (μ := volume.restrict s)
      _ ≤ ∫ ζ in s, max B 0 * |φ (ζ * t, t)| := by
            refine setIntegral_mono_on hprod_int.norm hint_sl.integrableOn hs fun ζ hζ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (le_trans (hw_bdd ζ hζ) (le_max_left _ _))
              (abs_nonneg _)
      _ ≤ ∫ ζ : ℝ, max B 0 * |φ (ζ * t, t)| :=
            setIntegral_le_integral hint_sl (ae_of_all _ fun ζ ↦
              mul_nonneg (le_max_right _ _) (abs_nonneg _))
  have h2 : t * ∫ ζ : ℝ, max B 0 * |φ (ζ * t, t)| = ∫ x : ℝ, max B 0 * |φ (x, t)| := by
    have heq := integral_selfSimilar_changeVar (fun _ ↦ max B 0) (fun p ↦ |φ p|) ht
    simpa using heq.symm
  have h3 : ∫ x : ℝ, max B 0 * |φ (x, t)| ≤ max B 0 * M * (2 * R) := by
    have hbind : Integrable (fun x : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ max B 0 * M) x) :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    have hint_x : Integrable (fun x : ℝ ↦ max B 0 * |φ (x, t)|) := by
      have hcont_x : Continuous fun x : ℝ ↦ |φ (x, t)| :=
        (hφ_cont.comp (continuous_id.prodMk continuous_const)).abs
      have hsupp_x : HasCompactSupport fun x : ℝ ↦ |φ (x, t)| := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
          fun x hx ↦ ?_
        by_contra hnot
        have hgt := not_mem_Icc_abs_gt hR_pos.le hnot
        exact hx (by dsimp only; rw [hR x t (Or.inl hgt), abs_zero])
      exact (hcont_x.integrable_of_hasCompactSupport hsupp_x).const_mul (max B 0)
    calc
      ∫ x : ℝ, max B 0 * |φ (x, t)|
          ≤ ∫ x : ℝ, (Icc (-R) R).indicator (fun _ ↦ max B 0 * M) x := by
            refine integral_mono hint_x hbind fun x ↦ ?_
            by_cases hx : x ∈ Icc (-R) R
            · rw [indicator_of_mem hx]
              exact mul_le_mul_of_nonneg_left (hφM _) (le_max_right _ _)
            · rw [indicator_of_notMem hx, hR x t (Or.inl (not_mem_Icc_abs_gt hR_pos.le hx)),
                abs_zero, mul_zero]
      _ = max B 0 * M * (2 * R) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
            ring
  rw [abs_mul, abs_of_pos ht]
  calc
    t * |∫ ζ in s, w ζ * φ (ζ * t, t)|
        ≤ t * ∫ ζ : ℝ, max B 0 * |φ (ζ * t, t)| := mul_le_mul_of_nonneg_left h1 ht.le
    _ = ∫ x : ℝ, max B 0 * |φ (x, t)| := h2
    _ ≤ max B 0 * M * (2 * R) := h3

private lemma abs_mul_setIntegral_Ioc_l1_le {w : ℝ → ℝ} {a b C R M : ℝ}
    (hw_int : IntegrableOn w (Ioc a b)) (hw_l1 : ∫ ζ in Ioc a b, |w ζ| ≤ C)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ)
    (hM : 0 ≤ M) (hφM : ∀ p, |φ p| ≤ M) {t : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    |t * ∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)| ≤ R * M * max C 0 := by
  have hhint : IntegrableOn (fun ζ ↦ w ζ * φ (ζ * t, t)) (Ioc a b) :=
    hw_int.mul_bdd (c := M) (continuous_slice hφ_cont t).aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ by simpa [Real.norm_eq_abs] using hφM _)
  have h1 : |∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)| ≤ M * max C 0 := by
    calc
      |∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)|
          ≤ ∫ ζ in Ioc a b, |w ζ * φ (ζ * t, t)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun ζ ↦ w ζ * φ (ζ * t, t)) (μ := volume.restrict (Ioc a b))
      _ ≤ ∫ ζ in Ioc a b, |w ζ| * M := by
            refine setIntegral_mono_on hhint.norm (hw_int.norm.mul_const M) measurableSet_Ioc
              fun ζ _ ↦ ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφM _) (abs_nonneg _)
      _ = (∫ ζ in Ioc a b, |w ζ|) * M := integral_mul_const _ _
      _ ≤ max C 0 * M := mul_le_mul_of_nonneg_right (le_trans hw_l1 (le_max_left _ _)) hM
      _ = M * max C 0 := mul_comm _ _
  rw [abs_mul, abs_of_pos ht]
  calc
    t * |∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)|
        ≤ t * (M * max C 0) := mul_le_mul_of_nonneg_left h1 ht.le
    _ ≤ R * (M * max C 0) := mul_le_mul_of_nonneg_right htR (mul_nonneg hM (le_max_right _ _))
    _ = R * M * max C 0 := by ring

private lemma integrableOn_Ioc_of_bdd {w : ℝ → ℝ} {a b M : ℝ}
    (hmeas : AEStronglyMeasurable w (volume.restrict (Ioc a b)))
    (hbdd : ∀ ζ ∈ Ioc a b, |w ζ| ≤ M) :
    IntegrableOn w (Ioc a b) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ max M 0) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
  rw [Real.norm_eq_abs]; exact le_trans (hbdd ζ hζ) (le_max_left _ _)

private lemma continuousOn_const_set_slice {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ ↦ t * ∫ ζ in s, c * φ (ζ * t, t)) (Ioi 0) := by
  have h := continuousOn_integral_bdd_mul_slice
    (g := s.indicator fun _ ↦ c) (B := |c|)
    (measurable_const.indicator hs).aestronglyMeasurable
    (fun ζ ↦ by by_cases hmem : ζ ∈ s <;> simp [hmem]) hφ_cont hφ_supp
  refine h.congr fun t _ ↦ ?_
  congr 1; rw [← integral_indicator hs]
  congr 1; ext ζ; by_cases hmem : ζ ∈ s <;> simp [hmem]

private lemma abs_mul_setIntegral_const_le {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) {R M : ℝ}
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hR_pos : 0 < R) (hR : ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ (x, t) = 0)
    (hφM : ∀ p, |φ p| ≤ M) {t : ℝ} (ht : 0 < t) :
    |t * ∫ ζ in s, c * φ (ζ * t, t)| ≤ |c| * M * (2 * R) := by
  have h := abs_mul_setIntegral_le_of_bdd (w := fun _ ↦ c) (B := |c|) hs
    aestronglyMeasurable_const (fun _ _ ↦ le_rfl) hφ_cont hφ_supp hR_pos hR hφM ht
  rwa [max_eq_left (abs_nonneg c)] at h

end Helpers

/-! ### 3. Single Delta-Shock Concentration Theorems (1D and 2D Spacetime) -/

section SingleDelta

private lemma integral_decomp_four {w ψ : ℝ → ℝ} {a b c aₗ aᵣ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hw_left : ∀ ζ < a, w ζ = aₗ) (hw_right : ∀ ζ > c, w ζ = aᵣ)
    (hw_int1 : IntegrableOn w (Ioc a b)) (hw_int2 : IntegrableOn w (Ioc b c))
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ ζ : ℝ, w ζ * ψ ζ =
      (∫ ζ in Iic a, aₗ * ψ ζ) + (∫ ζ in Ioc a b, w ζ * ψ ζ) +
        (∫ ζ in Ioc b c, w ζ * ψ ζ) + ∫ ζ in Ioi c, aᵣ * ψ ζ := by
  obtain ⟨M, _, hψM⟩ := bounded_abs_of_compactSupport hψ_cont hψ_supp
  have hleft_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Iic a) :=
    integrableOn_of_eq_on_Iio ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).const_mul aₗ)
      fun ζ hζ ↦ by rw [hw_left ζ hζ]
  have hmid1_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Ioc a b) :=
    hw_int1.mul_bdd (c := M) hψ_cont.aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ by simpa [Real.norm_eq_abs] using hψM ζ)
  have hmid2_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Ioc b c) :=
    hw_int2.mul_bdd (c := M) hψ_cont.aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ by simpa [Real.norm_eq_abs] using hψM ζ)
  have hright_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Ioi c) := by
    have hae : (fun ζ ↦ w ζ * ψ ζ) =ᵐ[volume.restrict (Ioi c)] fun ζ ↦ aᵣ * ψ ζ :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun ζ hζ ↦ by
        dsimp only; rw [hw_right ζ hζ])
    exact ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).const_mul aᵣ).integrableOn.congr_fun_ae
      hae.symm
  have hIicb_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Iic b) := by
    rw [← Iic_union_Ioc_eq_Iic hab]; exact hleft_int.union hmid1_int
  have hIicc_int : IntegrableOn (fun ζ ↦ w ζ * ψ ζ) (Iic c) := by
    rw [← Iic_union_Ioc_eq_Iic hbc]; exact hIicb_int.union hmid2_int
  have htot_int : Integrable (fun ζ ↦ w ζ * ψ ζ) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := c)]; exact hIicc_int.union hright_int
  have h1 : ∫ ζ : ℝ, w ζ * ψ ζ = (∫ ζ in Iic c, w ζ * ψ ζ) + ∫ ζ in Ioi c, w ζ * ψ ζ := by
    rw [← compl_Iic]; exact (integral_add_compl measurableSet_Iic htot_int).symm
  have h2 : ∫ ζ in Iic c, w ζ * ψ ζ =
      (∫ ζ in Iic b, w ζ * ψ ζ) + ∫ ζ in Ioc b c, w ζ * ψ ζ := by
    rw [← Iic_union_Ioc_eq_Iic hbc,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hIicb_int hmid2_int]
  have h3 : ∫ ζ in Iic b, w ζ * ψ ζ =
      (∫ ζ in Iic a, w ζ * ψ ζ) + ∫ ζ in Ioc a b, w ζ * ψ ζ := by
    rw [← Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hleft_int hmid1_int]
  rw [h1, h2, h3, setIntegral_Iic_eq_of_eq_on_Iio fun ζ hζ ↦ by rw [hw_left ζ hζ],
    setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by rw [hw_right ζ hζ]]

private lemma aestronglyMeasurable_spacetime_decomp_four {w : ℝ → ℝ} {a b c aₗ aᵣ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hw_left : ∀ ζ < a, w ζ = aₗ) (hw_right : ∀ ζ > c, w ζ = aᵣ)
    (hw_int1 : IntegrableOn w (Ioc a b)) (hw_int2 : IntegrableOn w (Ioc b c))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, w (x / t) * φ (x, t))
      (volume.restrict (Ioi 0)) := by
  have h1 := continuousOn_const_set_slice (s := Iic a) measurableSet_Iic aₗ hφ_cont hφ_supp
  have h2 : ContinuousOn (fun t : ℝ ↦ t * ∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)) (Ioi 0) :=
    (continuous_mul_setIntegral_of_integrableOn hw_int1 hφ_cont hφ_supp).continuousOn
  have h3 : ContinuousOn (fun t : ℝ ↦ t * ∫ ζ in Ioc b c, w ζ * φ (ζ * t, t)) (Ioi 0) :=
    (continuous_mul_setIntegral_of_integrableOn hw_int2 hφ_cont hφ_supp).continuousOn
  have h4 := continuousOn_const_set_slice (s := Ioi c) measurableSet_Ioi aᵣ hφ_cont hφ_supp
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, w (x / t) * φ (x, t)) (Ioi 0) := by
    refine (((h1.add h2).add h3).add h4).congr fun t ht ↦ ?_
    change _ = (t * ∫ ζ in Iic a, aₗ * φ (ζ * t, t)) +
      (t * ∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)) +
      (t * ∫ ζ in Ioc b c, w ζ * φ (ζ * t, t)) +
      (t * ∫ ζ in Ioi c, aᵣ * φ (ζ * t, t))
    rw [integral_selfSimilar_changeVar w φ ht,
      integral_decomp_four hab hbc hw_left hw_right hw_int1 hw_int2
        (continuous_slice hφ_cont t) (hasCompactSupport_slice hφ_supp ht),
      mul_add, mul_add, mul_add]
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma abs_spacetime_decomp_four_le {w : ℝ → ℝ} {a b c aₗ aᵣ Mφ R B₁ B₂ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hw_left : ∀ ζ < a, w ζ = aₗ) (hw_right : ∀ ζ > c, w ζ = aᵣ)
    (hw_int1 : IntegrableOn w (Ioc a b)) (hw_int2 : IntegrableOn w (Ioc b c))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hR_pos : 0 < R) (hR : ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ (x, t) = 0)
    (hφM : ∀ p, |φ p| ≤ Mφ)
    (hb₁ : ∀ t > 0, t ≤ R → |t * ∫ ζ in Ioc a b, w ζ * φ (ζ * t, t)| ≤ B₁)
    (hb₂ : ∀ t > 0, t ≤ R → |t * ∫ ζ in Ioc b c, w ζ * φ (ζ * t, t)| ≤ B₂)
    {t : ℝ} (ht : 0 < t) :
    |∫ x : ℝ, w (x / t) * φ (x, t)| ≤
      (Ioc 0 R).indicator (fun _ ↦ (|aₗ| + |aᵣ|) * Mφ * (2 * R) + B₁ + B₂) t := by
  by_cases htR : t ≤ R
  · rw [indicator_of_mem (⟨ht, htR⟩ : t ∈ Ioc 0 R), integral_selfSimilar_changeVar w φ ht,
      integral_decomp_four hab hbc hw_left hw_right hw_int1 hw_int2
        (continuous_slice hφ_cont t) (hasCompactSupport_slice hφ_supp ht),
      mul_add, mul_add, mul_add]
    have hbL := abs_mul_setIntegral_const_le (s := Iic a) measurableSet_Iic aₗ
      hφ_cont hφ_supp hR_pos hR hφM ht
    have hbR := abs_mul_setIntegral_const_le (s := Ioi c) measurableSet_Ioi aᵣ
      hφ_cont hφ_supp hR_pos hR hφM ht
    have h1 := hb₁ t ht htR
    have h2 := hb₂ t ht htR
    have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
      fun x₁ x₂ x₃ x₄ ↦ by
        linarith [abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
    exact le_trans (htri _ _ _ _) (by linarith)
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ htR h.2)]
    have hzero : ∀ x : ℝ, w (x / t) * φ (x, t) = 0 := fun x ↦ by
      rw [hR x t (Or.inr (by rw [abs_of_pos ht]; exact not_le.mp htR)), mul_zero]
    simp [hzero]

/-- **One-dimensional self-similar delta-shock concentration theorem**: if a family of profiles
`w i` equals `aₗ` to the left of `α i` and `aᵣ` to the right of `β i`, with `[α i, β i]`
collapsing to `σ`, uniform `L¹` bound on `(α i, β i]`, and total mass converging to `W`, then for
every continuous compactly supported `ψ : ℝ → ℝ`, `∫ w i * ψ` converges to
`(∫ heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ) + W * ψ σ`. -/
theorem tendsto_integral_selfSimilar_delta {ι : Type*} {l : Filter ι}
    {w : ι → ℝ → ℝ} {α β : ι → ℝ} {aₗ aᵣ σ W : ℝ}
    (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hα : Tendsto α l (𝓝 σ)) (hβ : Tendsto β l (𝓝 σ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ : ℝ, w i ζ * ψ ζ) l
      (𝓝 ((∫ ζ : ℝ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ) + W * ψ σ)) := by
  have hL := tendsto_setIntegral_Iic_const_mul (c := aₗ) hα hψ_cont hψ_supp
  have hM := tendsto_setIntegral_Ioc_delta_mul hα hβ hw_int hw_l1_bdd hw_mass hψ_cont hψ_supp
  have hR := tendsto_setIntegral_Ioi_const_mul (c := aᵣ) hβ hψ_cont hψ_supp
  have hsum := (hL.add hM).add hR
  have hlim_eq :
      ((∫ ζ in Iic σ, aₗ * ψ ζ) + W * ψ σ) + (∫ ζ in Ioi σ, aᵣ * ψ ζ) =
        (∫ ζ : ℝ, heavisideStep aₗ aᵣ (ζ - σ) * ψ ζ) + W * ψ σ := by
    rw [integral_heavisideStep_eq_add hψ_cont hψ_supp]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [hαβ, hw_left, hw_right, hw_int] with i hiαβ hil hir hiint
  have h4 := integral_decomp_four le_rfl hiαβ hil hir (by simp) hiint hψ_cont hψ_supp
  simpa only [Ioc_self, setIntegral_empty, add_zero] using h4.symm

/-- **Two-dimensional spacetime self-similar delta-shock lifting theorem**: under the hypotheses of
`tendsto_integral_selfSimilar_delta` along a countably generated filter `l`, the self-similar
functions `(x, t) ↦ w i (x / t)` converge distributionally on `ℝ × (0, ∞)` to
`heavisideStep aₗ aᵣ (x - σ * t)` plus the line-supported weighted Dirac measure
`W * t * δ_{x = σ t}` against every continuous compactly supported `φ : ℝ × ℝ → ℝ`. -/
theorem tendsto_spacetime_selfSimilar_delta {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {α β : ι → ℝ} {aₗ aᵣ σ W : ℝ}
    (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hα : Tendsto α l (𝓝 σ)) (hβ : Tendsto β l (𝓝 σ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, heavisideStep aₗ aᵣ (x - σ * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (σ * t, t))) := by
  obtain ⟨M, hM, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  obtain ⟨C, hC⟩ := hw_l1_bdd
  have hscale_eq :
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, heavisideStep aₗ aᵣ (x - σ * t) * φ (x, t)) =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, heavisideStep aₗ aᵣ (x / t - σ) * φ (x, t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [heavisideStep_scale ht])
  rw [hscale_eq]
  refine tendsto_spacetime_of_pointwise_and_bound
    (g := fun ζ ↦ heavisideStep aₗ aᵣ (ζ - σ)) (B := max |aₗ| |aᵣ|) (R := R)
    (K := (|aₗ| + |aᵣ|) * M * (2 * R) + 0 + R * M * max C 0)
    (measurable_heavisideStep_sub aₗ aᵣ σ).aestronglyMeasurable
    (fun ζ ↦ abs_heavisideStep_le aₗ aᵣ (ζ - σ)) hφ_cont hφ_supp ?_ ?_ ?_
  · intro t ht
    have h1d := tendsto_integral_selfSimilar_delta hαβ hα hβ hw_left hw_right hw_int ⟨C, hC⟩
      hw_mass (continuous_slice hφ_cont t) (hasCompactSupport_slice hφ_supp ht)
    have hscaled := h1d.const_mul t
    have hlim : t * ((∫ ζ : ℝ, heavisideStep aₗ aᵣ (ζ - σ) * φ (ζ * t, t)) + W * φ (σ * t, t)) =
        (∫ x : ℝ, heavisideStep aₗ aᵣ (x / t - σ) * φ (x, t)) + W * t * φ (σ * t, t) := by
      rw [mul_add, ← integral_selfSimilar_changeVar (fun ζ ↦ heavisideStep aₗ aᵣ (ζ - σ)) φ ht]
      ring
    rw [hlim] at hscaled
    exact hscaled.congr fun i ↦ (integral_selfSimilar_changeVar (w i) φ ht).symm
  · filter_upwards [hαβ, hw_left, hw_right, hw_int] with i hiαβ hil hir hiint
    exact aestronglyMeasurable_spacetime_decomp_four le_rfl hiαβ hil hir (by simp) hiint
      hφ_cont hφ_supp
  · filter_upwards [hαβ, hw_left, hw_right, hw_int, hC] with i hiαβ hil hir hiint hiC
    intro t ht
    exact abs_spacetime_decomp_four_le le_rfl hiαβ hil hir (by simp) hiint hφ_cont hφ_supp
      hR_pos hR hφM (fun _ _ _ ↦ by simp)
      (fun _ ht' htR ↦ abs_mul_setIntegral_Ioc_l1_le hiint hiC hφ_cont hM hφM ht' htR) ht

/-- Specialization of `tendsto_spacetime_selfSimilar_delta` to Mathlib bundled test functions
`TestFunction Ω ℝ n` on any open spacetime domain `Ω : TopologicalSpace.Opens (ℝ × ℝ)`. -/
theorem tendsto_spacetime_selfSimilar_delta_testFunction {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {α β : ι → ℝ} {aₗ aᵣ σ W : ℝ}
    (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hα : Tendsto α l (𝓝 σ)) (hβ : Tendsto β l (𝓝 σ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {Ω : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞} (φ : TestFunction Ω ℝ n) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, heavisideStep aₗ aᵣ (x - σ * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (σ * t, t))) :=
  tendsto_spacetime_selfSimilar_delta hαβ hα hβ hw_left hw_right hw_int hw_l1_bdd hw_mass
    φ.continuous φ.hasCompactSupport

end SingleDelta

/-! ### 4. Vacuum-Gap Plus Delta-Shock Concentration Theorems -/

section VacuumDelta

/-- **One-dimensional left-vacuum plus right-delta-shock concentration theorem**: if `w i` equals
`aₗ` on `(-∞, γ i)`, tends pointwise to `0` with a uniform bound on the vacuum zone `(γ i, α i]`
approaching `(uₗ, ν)`, concentrates mass `W` with bounded `L¹`-norm on `(α i, β i]` collapsing to
`ν`, and equals `aᵣ` on `(β i, ∞)`, then `∫ w i * ψ` converges to
`(∫ leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ) + W * ψ ν`. -/
theorem tendsto_integral_selfSimilar_leftVacuum_delta {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {γ α β : ι → ℝ} {aₗ aᵣ uₗ ν W : ℝ}
    (huν : uₗ ≤ ν)
    (hγα : ∀ᶠ i in l, γ i ≤ α i) (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hγ : Tendsto γ l (𝓝 uₗ)) (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν))
    (hw_left : ∀ᶠ i in l, ∀ ζ < γ i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (γ i) (α i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (γ i) (α i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, uₗ < ζ → ζ < ν → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ : ℝ, w i ζ * ψ ζ) l
      (𝓝 ((∫ ζ : ℝ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ) + W * ψ ν)) := by
  obtain ⟨M, hM⟩ := hw_vac_bdd
  have hL := tendsto_setIntegral_Iic_const_mul (c := aₗ) hγ hψ_cont hψ_supp
  have hV := tendsto_setIntegral_Ioc_vacuum_mul hγ hα hw_vac_meas ⟨M, hM⟩ hw_vac_zero
    hψ_cont hψ_supp
  have hD := tendsto_setIntegral_Ioc_delta_mul hα hβ hw_int hw_l1_bdd hw_mass hψ_cont hψ_supp
  have hR := tendsto_setIntegral_Ioi_const_mul (c := aᵣ) hβ hψ_cont hψ_supp
  have hsum := ((hL.add hV).add hD).add hR
  have hlim_eq :
      (((∫ ζ in Iic uₗ, aₗ * ψ ζ) + 0) + W * ψ ν) + (∫ ζ in Ioi ν, aᵣ * ψ ζ) =
        (∫ ζ : ℝ, leftVacuumStep aₗ aᵣ uₗ ν ζ * ψ ζ) + W * ψ ν := by
    rw [integral_leftVacuumStep_eq_add huν hψ_cont hψ_supp]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [hγα, hαβ, hw_left, hw_right, hw_vac_meas, hM, hw_int]
    with i hiγα hiαβ hil hir himeas hiM hiint
  exact (integral_decomp_four hiγα hiαβ hil hir
    (integrableOn_Ioc_of_bdd himeas hiM) hiint hψ_cont hψ_supp).symm

/-- **Two-dimensional spacetime left-vacuum plus right-delta-shock lifting theorem**: lifts
`tendsto_integral_selfSimilar_leftVacuum_delta` to `ℝ × (0, ∞)` against any continuous compactly
supported `φ : ℝ × ℝ → ℝ`. -/
theorem tendsto_spacetime_selfSimilar_leftVacuum_delta {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {γ α β : ι → ℝ} {aₗ aᵣ uₗ ν W : ℝ}
    (huν : uₗ ≤ ν)
    (hγα : ∀ᶠ i in l, γ i ≤ α i) (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hγ : Tendsto γ l (𝓝 uₗ)) (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν))
    (hw_left : ∀ᶠ i in l, ∀ ζ < γ i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (γ i) (α i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (γ i) (α i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, uₗ < ζ → ζ < ν → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, leftVacuumStep aₗ aᵣ uₗ ν (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (ν * t, t))) := by
  obtain ⟨Mφ, hMφ, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  obtain ⟨M, hM⟩ := hw_vac_bdd
  obtain ⟨C, hC⟩ := hw_l1_bdd
  refine tendsto_spacetime_of_pointwise_and_bound
    (g := leftVacuumStep aₗ aᵣ uₗ ν) (B := max |aₗ| |aᵣ|) (R := R)
    (K := (|aₗ| + |aᵣ|) * Mφ * (2 * R) + max M 0 * Mφ * (2 * R) + R * Mφ * max C 0)
    (measurable_leftVacuumStep aₗ aᵣ uₗ ν).aestronglyMeasurable
    (abs_leftVacuumStep_le aₗ aᵣ uₗ ν) hφ_cont hφ_supp ?_ ?_ ?_
  · intro t ht
    have h1d := tendsto_integral_selfSimilar_leftVacuum_delta huν hγα hαβ hγ hα hβ hw_left
      hw_right hw_vac_meas ⟨M, hM⟩ hw_vac_zero hw_int ⟨C, hC⟩ hw_mass
      (continuous_slice hφ_cont t) (hasCompactSupport_slice hφ_supp ht)
    have hscaled := h1d.const_mul t
    have hlim : t * ((∫ ζ : ℝ, leftVacuumStep aₗ aᵣ uₗ ν ζ * φ (ζ * t, t)) + W * φ (ν * t, t)) =
        (∫ x : ℝ, leftVacuumStep aₗ aᵣ uₗ ν (x / t) * φ (x, t)) + W * t * φ (ν * t, t) := by
      rw [mul_add, ← integral_selfSimilar_changeVar (leftVacuumStep aₗ aᵣ uₗ ν) φ ht]; ring
    rw [hlim] at hscaled
    exact hscaled.congr fun i ↦ (integral_selfSimilar_changeVar (w i) φ ht).symm
  · filter_upwards [hγα, hαβ, hw_left, hw_right, hw_vac_meas, hM, hw_int]
      with i hiγα hiαβ hil hir himeas hiM hiint
    exact aestronglyMeasurable_spacetime_decomp_four hiγα hiαβ hil hir
      (integrableOn_Ioc_of_bdd himeas hiM) hiint hφ_cont hφ_supp
  · filter_upwards [hγα, hαβ, hw_left, hw_right, hw_vac_meas, hM, hw_int, hC]
      with i hiγα hiαβ hil hir himeas hiM hiint hiC
    intro t ht
    exact abs_spacetime_decomp_four_le hiγα hiαβ hil hir (integrableOn_Ioc_of_bdd himeas hiM) hiint
      hφ_cont hφ_supp hR_pos hR hφM
      (fun _ ht' _ ↦ abs_mul_setIntegral_le_of_bdd measurableSet_Ioc himeas hiM
        hφ_cont hφ_supp hR_pos hR hφM ht')
      (fun _ ht' htR ↦ abs_mul_setIntegral_Ioc_l1_le hiint hiC hφ_cont hMφ hφM ht' htR) ht

/-- Specialization of `tendsto_spacetime_selfSimilar_leftVacuum_delta` to Mathlib bundled test
functions `TestFunction Ω ℝ n`. -/
theorem tendsto_spacetime_selfSimilar_leftVacuum_delta_testFunction {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {γ α β : ι → ℝ} {aₗ aᵣ uₗ ν W : ℝ}
    (huν : uₗ ≤ ν)
    (hγα : ∀ᶠ i in l, γ i ≤ α i) (hαβ : ∀ᶠ i in l, α i ≤ β i)
    (hγ : Tendsto γ l (𝓝 uₗ)) (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν))
    (hw_left : ∀ᶠ i in l, ∀ ζ < γ i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > β i, w i ζ = aᵣ)
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (γ i) (α i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (γ i) (α i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, uₗ < ζ → ζ < ν → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    {Ω : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞} (φ : TestFunction Ω ℝ n) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, leftVacuumStep aₗ aᵣ uₗ ν (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (ν * t, t))) :=
  tendsto_spacetime_selfSimilar_leftVacuum_delta huν hγα hαβ hγ hα hβ hw_left hw_right
    hw_vac_meas hw_vac_bdd hw_vac_zero hw_int hw_l1_bdd hw_mass φ.continuous φ.hasCompactSupport

/-- **One-dimensional left-delta-shock plus right-vacuum concentration theorem**: symmetric to
`tendsto_integral_selfSimilar_leftVacuum_delta`, with delta concentration on `(α i, β i]`
collapsing to `ν` and a bounded vacuum gap `(β i, γ i]` converging pointwise to `0` on `(ν, uᵣ)`. -/
theorem tendsto_integral_selfSimilar_delta_rightVacuum {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {α β γ : ι → ℝ} {aₗ aᵣ ν uᵣ W : ℝ}
    (hνu : ν ≤ uᵣ)
    (hαβ : ∀ᶠ i in l, α i ≤ β i) (hβγ : ∀ᶠ i in l, β i ≤ γ i)
    (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν)) (hγ : Tendsto γ l (𝓝 uᵣ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > γ i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (β i) (γ i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (β i) (γ i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, ν < ζ → ζ < uᵣ → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun i ↦ ∫ ζ : ℝ, w i ζ * ψ ζ) l
      (𝓝 ((∫ ζ : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ) + W * ψ ν)) := by
  obtain ⟨M, hM⟩ := hw_vac_bdd
  have hL := tendsto_setIntegral_Iic_const_mul (c := aₗ) hα hψ_cont hψ_supp
  have hD := tendsto_setIntegral_Ioc_delta_mul hα hβ hw_int hw_l1_bdd hw_mass hψ_cont hψ_supp
  have hV := tendsto_setIntegral_Ioc_vacuum_mul hβ hγ hw_vac_meas ⟨M, hM⟩ hw_vac_zero
    hψ_cont hψ_supp
  have hR := tendsto_setIntegral_Ioi_const_mul (c := aᵣ) hγ hψ_cont hψ_supp
  have hsum := ((hL.add hD).add hV).add hR
  have hlim_eq :
      (((∫ ζ in Iic ν, aₗ * ψ ζ) + W * ψ ν) + 0) + (∫ ζ in Ioi uᵣ, aᵣ * ψ ζ) =
        (∫ ζ : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * ψ ζ) + W * ψ ν := by
    rw [integral_rightVacuumStep_eq_add hνu hψ_cont hψ_supp]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [hαβ, hβγ, hw_left, hw_right, hw_int, hw_vac_meas, hM]
    with i hiαβ hiβγ hil hir hiint himeas hiM
  exact (integral_decomp_four hiαβ hiβγ hil hir hiint
    (integrableOn_Ioc_of_bdd himeas hiM) hψ_cont hψ_supp).symm

/-- **Two-dimensional spacetime left-delta-shock plus right-vacuum lifting theorem**: lifts
`tendsto_integral_selfSimilar_delta_rightVacuum` to `ℝ × (0, ∞)` against any continuous compactly
supported `φ : ℝ × ℝ → ℝ`. -/
theorem tendsto_spacetime_selfSimilar_delta_rightVacuum {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {α β γ : ι → ℝ} {aₗ aᵣ ν uᵣ W : ℝ}
    (hνu : ν ≤ uᵣ)
    (hαβ : ∀ᶠ i in l, α i ≤ β i) (hβγ : ∀ᶠ i in l, β i ≤ γ i)
    (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν)) (hγ : Tendsto γ l (𝓝 uᵣ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > γ i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (β i) (γ i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (β i) (γ i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, ν < ζ → ζ < uᵣ → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (ν * t, t))) := by
  obtain ⟨Mφ, hMφ, hφM⟩ := bounded_abs_of_compactSupport hφ_cont hφ_supp
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  obtain ⟨M, hM⟩ := hw_vac_bdd
  obtain ⟨C, hC⟩ := hw_l1_bdd
  refine tendsto_spacetime_of_pointwise_and_bound
    (g := rightVacuumStep aₗ aᵣ ν uᵣ) (B := max |aₗ| |aᵣ|) (R := R)
    (K := (|aₗ| + |aᵣ|) * Mφ * (2 * R) + R * Mφ * max C 0 + max M 0 * Mφ * (2 * R))
    (measurable_rightVacuumStep aₗ aᵣ ν uᵣ).aestronglyMeasurable
    (abs_rightVacuumStep_le aₗ aᵣ ν uᵣ) hφ_cont hφ_supp ?_ ?_ ?_
  · intro t ht
    have h1d := tendsto_integral_selfSimilar_delta_rightVacuum hνu hαβ hβγ hα hβ hγ hw_left
      hw_right hw_int ⟨C, hC⟩ hw_mass hw_vac_meas ⟨M, hM⟩ hw_vac_zero
      (continuous_slice hφ_cont t) (hasCompactSupport_slice hφ_supp ht)
    have hscaled := h1d.const_mul t
    have hlim : t * ((∫ ζ : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ ζ * φ (ζ * t, t)) + W * φ (ν * t, t)) =
        (∫ x : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ (x / t) * φ (x, t)) + W * t * φ (ν * t, t) := by
      rw [mul_add, ← integral_selfSimilar_changeVar (rightVacuumStep aₗ aᵣ ν uᵣ) φ ht]; ring
    rw [hlim] at hscaled
    exact hscaled.congr fun i ↦ (integral_selfSimilar_changeVar (w i) φ ht).symm
  · filter_upwards [hαβ, hβγ, hw_left, hw_right, hw_int, hw_vac_meas, hM]
      with i hiαβ hiβγ hil hir hiint himeas hiM
    exact aestronglyMeasurable_spacetime_decomp_four hiαβ hiβγ hil hir hiint
      (integrableOn_Ioc_of_bdd himeas hiM) hφ_cont hφ_supp
  · filter_upwards [hαβ, hβγ, hw_left, hw_right, hw_int, hC, hw_vac_meas, hM]
      with i hiαβ hiβγ hil hir hiint hiC himeas hiM
    intro t ht
    exact abs_spacetime_decomp_four_le hiαβ hiβγ hil hir hiint (integrableOn_Ioc_of_bdd himeas hiM)
      hφ_cont hφ_supp hR_pos hR hφM
      (fun _ ht' htR ↦ abs_mul_setIntegral_Ioc_l1_le hiint hiC hφ_cont hMφ hφM ht' htR)
      (fun _ ht' _ ↦ abs_mul_setIntegral_le_of_bdd measurableSet_Ioc himeas hiM
        hφ_cont hφ_supp hR_pos hR hφM ht') ht

/-- Specialization of `tendsto_spacetime_selfSimilar_delta_rightVacuum` to Mathlib bundled test
functions `TestFunction Ω ℝ n`. -/
theorem tendsto_spacetime_selfSimilar_delta_rightVacuum_testFunction {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℝ → ℝ} {α β γ : ι → ℝ} {aₗ aᵣ ν uᵣ W : ℝ}
    (hνu : ν ≤ uᵣ)
    (hαβ : ∀ᶠ i in l, α i ≤ β i) (hβγ : ∀ᶠ i in l, β i ≤ γ i)
    (hα : Tendsto α l (𝓝 ν)) (hβ : Tendsto β l (𝓝 ν)) (hγ : Tendsto γ l (𝓝 uᵣ))
    (hw_left : ∀ᶠ i in l, ∀ ζ < α i, w i ζ = aₗ)
    (hw_right : ∀ᶠ i in l, ∀ ζ > γ i, w i ζ = aᵣ)
    (hw_int : ∀ᶠ i in l, IntegrableOn (w i) (Ioc (α i) (β i)))
    (hw_l1_bdd : ∃ C : ℝ, ∀ᶠ i in l, ∫ ζ in Ioc (α i) (β i), |w i ζ| ≤ C)
    (hw_mass : Tendsto (fun i ↦ ∫ ζ in Ioc (α i) (β i), w i ζ) l (𝓝 W))
    (hw_vac_meas : ∀ᶠ i in l, AEStronglyMeasurable (w i) (volume.restrict (Ioc (β i) (γ i))))
    (hw_vac_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∀ ζ ∈ Ioc (β i) (γ i), |w i ζ| ≤ M)
    (hw_vac_zero : ∀ ζ, ν < ζ → ζ < uᵣ → Tendsto (fun i ↦ w i ζ) l (𝓝 0))
    {Ω : TopologicalSpace.Opens (ℝ × ℝ)} {n : ℕ∞} (φ : TestFunction Ω ℝ n) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, w i (x / t) * φ (x, t)) l
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, rightVacuumStep aₗ aᵣ ν uᵣ (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), W * t * φ (ν * t, t))) :=
  tendsto_spacetime_selfSimilar_delta_rightVacuum hνu hαβ hβγ hα hβ hγ hw_left hw_right hw_int
    hw_l1_bdd hw_mass hw_vac_meas hw_vac_bdd hw_vac_zero φ.continuous φ.hasCompactSupport

end VacuumDelta

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma topHat_mass_and_abs {w : ℕ → ℝ → ℝ} {a b : ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hlen : ∀ n : ℕ, b n - a n = 1 / ((n : ℝ) + 1))
    (heq : ∀ n : ℕ, ∀ ζ ∈ Ioc (a n) (b n), w n ζ = W * ((n : ℝ) + 1)) :
    (∀ n : ℕ, ∫ ζ in Ioc (a n) (b n), w n ζ = W) ∧
    (∀ n : ℕ, ∫ ζ in Ioc (a n) (b n), |w n ζ| = W) := by
  have hstep : ∀ n : ℕ, ∫ _ in Ioc (a n) (b n), W * ((n : ℝ) + 1) = W := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, hlen n,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [hpos.ne']
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioc (heq n), hstep n]
  · rw [setIntegral_congr_fun measurableSet_Ioc fun ζ hζ ↦ by
      rw [heq n ζ hζ, abs_of_nonneg (by positivity)], hstep n]

/-- Concrete narrowing top-hat family on `(0, 1 / (n + 1)]` with nonzero states `aₗ = 1`, `aᵣ = 2`,
and Dirac weight `W = 3`, witnessing non-vacuity of `tendsto_spacetime_selfSimilar_delta`. -/
theorem tendsto_spacetime_selfSimilar_delta_topHat_witness
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (if x / t < 0 then (1 : ℝ)
        else if x / t ≤ 1 / ((n : ℝ) + 1) then 3 * ((n : ℝ) + 1) else 2) * φ (x, t))
      atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, heavisideStep 1 2 (x - 0 * t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), 3 * t * φ (0 * t, t))) := by
  let w : ℕ → ℝ → ℝ := fun n ζ ↦
    if ζ < 0 then 1 else if ζ ≤ 1 / ((n : ℝ) + 1) then 3 * ((n : ℝ) + 1) else 2
  have hw_eq : ∀ n : ℕ, ∀ ζ ∈ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)),
      w n ζ = 3 * ((n : ℝ) + 1) := fun n ζ hζ ↦ by
    dsimp [w]; rw [ite_eq_right (not_lt.mpr hζ.1.le), ite_eq_left hζ.2]
  obtain ⟨hmass, habs⟩ := topHat_mass_and_abs (W := 3) (by norm_num) (fun _ ↦ sub_zero _) hw_eq
  exact tendsto_spacetime_selfSimilar_delta (w := w) (α := fun _ ↦ 0)
    (β := fun n ↦ 1 / ((n : ℝ) + 1)) (aₗ := 1) (aᵣ := 2) (σ := 0) (W := 3)
    (Eventually.of_forall fun _ ↦ by positivity)
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun _ ζ hζ ↦ ite_eq_left hζ)
    (Eventually.of_forall fun n ζ hζ ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [w]; rw [ite_eq_right (not_lt.mpr (lt_trans hpos hζ).le), ite_eq_right (not_le.mpr hζ)])
    (Eventually.of_forall fun n ↦
      (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun
        (fun ζ hζ ↦ (hw_eq n ζ hζ).symm) measurableSet_Ioc)
    ⟨3, Eventually.of_forall fun n ↦ (habs n).le⟩
    (by simp_rw [hmass]; exact tendsto_const_nhds)
    hφ_cont hφ_supp

/-- Concrete narrowing top-hat family with a decaying left vacuum gap `(-1, 1]` and delta shock at
`ν = 1`, witnessing non-vacuity of `tendsto_spacetime_selfSimilar_leftVacuum_delta`. -/
theorem tendsto_spacetime_selfSimilar_leftVacuum_delta_witness
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (if x / t < -1 then (1 : ℝ)
        else if x / t ≤ 1 then 1 / ((n : ℝ) + 1)
        else if x / t ≤ 1 + 1 / ((n : ℝ) + 1) then 3 * ((n : ℝ) + 1) else 2) * φ (x, t))
      atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, leftVacuumStep 1 2 (-1) 1 (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), 3 * t * φ (1 * t, t))) := by
  let w : ℕ → ℝ → ℝ := fun n ζ ↦
    if ζ < -1 then 1 else if ζ ≤ 1 then 1 / ((n : ℝ) + 1)
      else if ζ ≤ 1 + 1 / ((n : ℝ) + 1) then 3 * ((n : ℝ) + 1) else 2
  have hw_vac : ∀ n : ℕ, ∀ ζ ∈ Ioc (-1 : ℝ) 1, w n ζ = 1 / ((n : ℝ) + 1) := fun n ζ hζ ↦ by
    dsimp [w]; rw [ite_eq_right (not_lt.mpr hζ.1.le), ite_eq_left hζ.2]
  have hw_del : ∀ n : ℕ, ∀ ζ ∈ Ioc (1 : ℝ) (1 + 1 / ((n : ℝ) + 1)),
      w n ζ = 3 * ((n : ℝ) + 1) := fun n ζ hζ ↦ by
    dsimp [w]
    rw [ite_eq_right (by linarith [hζ.1]), ite_eq_right (not_le.mpr hζ.1), ite_eq_left hζ.2]
  obtain ⟨hmass, habs⟩ := topHat_mass_and_abs (W := 3) (by norm_num)
    (fun _ ↦ add_sub_cancel_left _ _) hw_del
  have hβ : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_spacetime_selfSimilar_leftVacuum_delta (w := w)
    (γ := fun _ ↦ -1) (α := fun _ ↦ 1) (β := fun n ↦ 1 + 1 / ((n : ℝ) + 1))
    (aₗ := 1) (aᵣ := 2) (uₗ := -1) (ν := 1) (W := 3)
    (by norm_num) (Eventually.of_forall fun _ ↦ by norm_num)
    (Eventually.of_forall fun n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    tendsto_const_nhds tendsto_const_nhds hβ
    (Eventually.of_forall fun _ ζ hζ ↦ ite_eq_left hζ)
    (Eventually.of_forall fun n ζ hζ ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [w]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.mpr hζ)])
    (Eventually.of_forall fun n ↦
      aestronglyMeasurable_const.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun ζ hζ ↦ (hw_vac n ζ hζ).symm)))
    ⟨1, Eventually.of_forall fun n ζ hζ ↦ by
      rw [hw_vac n ζ hζ, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
    (fun ζ h₁ h₂ ↦ by
      have heq : (fun n : ℕ ↦ w n ζ) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
        ext n; exact hw_vac n ζ ⟨h₁, h₂.le⟩
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
    (Eventually.of_forall fun n ↦
      (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun
        (fun ζ hζ ↦ (hw_del n ζ hζ).symm) measurableSet_Ioc)
    ⟨3, Eventually.of_forall fun n ↦ (habs n).le⟩
    (by simp_rw [hmass]; exact tendsto_const_nhds)
    hφ_cont hφ_supp

/-- Concrete narrowing top-hat family with a delta shock at `ν = -1` and decaying right vacuum
gap `(-1, 1]`, witnessing non-vacuity of `tendsto_spacetime_selfSimilar_delta_rightVacuum`. -/
theorem tendsto_spacetime_selfSimilar_delta_rightVacuum_witness
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (if x / t < -1 - 1 / ((n : ℝ) + 1) then (1 : ℝ)
        else if x / t ≤ -1 then 3 * ((n : ℝ) + 1)
        else if x / t ≤ 1 then 1 / ((n : ℝ) + 1) else 2) * φ (x, t))
      atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), ∫ x : ℝ, rightVacuumStep 1 2 (-1) 1 (x / t) * φ (x, t)) +
        ∫ t in Ioi (0 : ℝ), 3 * t * φ ((-1) * t, t))) := by
  let w : ℕ → ℝ → ℝ := fun n ζ ↦
    if ζ < -1 - 1 / ((n : ℝ) + 1) then 1 else if ζ ≤ -1 then 3 * ((n : ℝ) + 1)
      else if ζ ≤ 1 then 1 / ((n : ℝ) + 1) else 2
  have hw_del : ∀ n : ℕ, ∀ ζ ∈ Ioc (-1 - 1 / ((n : ℝ) + 1)) (-1 : ℝ),
      w n ζ = 3 * ((n : ℝ) + 1) := fun n ζ hζ ↦ by
    dsimp [w]; rw [ite_eq_right (not_lt.mpr hζ.1.le), ite_eq_left hζ.2]
  have hw_vac : ∀ n : ℕ, ∀ ζ ∈ Ioc (-1 : ℝ) 1, w n ζ = 1 / ((n : ℝ) + 1) := fun n ζ hζ ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [w]
    rw [ite_eq_right (by linarith [hζ.1]), ite_eq_right (not_le.mpr hζ.1), ite_eq_left hζ.2]
  obtain ⟨hmass, habs⟩ := topHat_mass_and_abs (W := 3) (by norm_num) (fun _ ↦ by ring) hw_del
  have hα : Tendsto (fun n : ℕ ↦ (-1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_spacetime_selfSimilar_delta_rightVacuum (w := w)
    (α := fun n ↦ -1 - 1 / ((n : ℝ) + 1)) (β := fun _ ↦ -1) (γ := fun _ ↦ 1)
    (aₗ := 1) (aᵣ := 2) (ν := -1) (uᵣ := 1) (W := 3)
    (by norm_num)
    (Eventually.of_forall fun n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    (Eventually.of_forall fun _ ↦ by norm_num)
    hα tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ζ hζ ↦ ite_eq_left hζ)
    (Eventually.of_forall fun n ζ hζ ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [w]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.mpr hζ)])
    (Eventually.of_forall fun n ↦
      (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun
        (fun ζ hζ ↦ (hw_del n ζ hζ).symm) measurableSet_Ioc)
    ⟨3, Eventually.of_forall fun n ↦ (habs n).le⟩
    (by simp_rw [hmass]; exact tendsto_const_nhds)
    (Eventually.of_forall fun n ↦
      aestronglyMeasurable_const.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun ζ hζ ↦ (hw_vac n ζ hζ).symm)))
    ⟨1, Eventually.of_forall fun n ζ hζ ↦ by
      rw [hw_vac n ζ hζ, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
    (fun ζ h₁ h₂ ↦ by
      have heq : (fun n : ℕ ↦ w n ζ) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
        ext n; exact hw_vac n ζ ⟨h₁, h₂.le⟩
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
    hφ_cont hφ_supp

end Witnesses

end ConservationLaw

end
