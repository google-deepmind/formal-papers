module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Distributions.EquilibriumArcsine
import PaperLib.RepresentationTheory.SU2.SatoTate
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The Wigner–Sato–Tate Semicircular Law and Moment Convergence

This module develops the normalized radius-`2` Wigner–Sato–Tate semicircular probability
distribution on `[-2, 2]` (`ProbabilityTheory.semicircularDensity`,
`ProbabilityTheory.semicircularMeasure`, `ProbabilityTheory.semicircularProbMeasure`), computes
all raw moments via `TauCeti.SU2`, and establishes weak and compact-interval convergence from
Catalan moment asymptotics.

## Main declarations

* `ProbabilityTheory.semicircularDensity`, `ProbabilityTheory.semicircularDensity_def`,
  `ProbabilityTheory.semicircularDensity_eq`,
  `ProbabilityTheory.semicircularDensity_nonneg`,
  `ProbabilityTheory.continuous_semicircularDensity`,
  `ProbabilityTheory.continuousOn_semicircularDensity`,
  `ProbabilityTheory.integrableOn_semicircularDensity`,
  `ProbabilityTheory.integrable_semicircularDensity`,
  `ProbabilityTheory.integral_semicircularDensity`: density on `[-2, 2]`, regularity, and unit
  mass.
* `ProbabilityTheory.semicircularMeasure`, `ProbabilityTheory.semicircularMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_semicircularMeasure`,
  `ProbabilityTheory.semicircularProbMeasure`, `ProbabilityTheory.coe_semicircularProbMeasure`:
  weighted Lebesgue probability measure on `ℝ` and bundled `ProbabilityMeasure ℝ`.
* `ProbabilityTheory.semicircularMeasure_Icc_compl_eq_zero`,
  `ProbabilityTheory.semicircularMeasure_real_Icc`,
  `ProbabilityTheory.semicircularMeasure_singleton_eq_zero`,
  `ProbabilityTheory.semicircularMeasure_frontier_Icc_eq_zero`: support on `[-2, 2]`, interval
  probabilities, atomlessness, and null interval boundaries.
* `ProbabilityTheory.integral_semicircularMeasure_eq_intervalIntegral`,
  `ProbabilityTheory.integral_pow_two_mul_semicircularMeasure`,
  `ProbabilityTheory.integral_pow_two_mul_add_one_semicircularMeasure`,
  `ProbabilityTheory.integral_pow_semicircularMeasure`: exact Catalan and vanishing odd moments via
  `TauCeti.SU2`.
* `ProbabilityTheory.tendsto_probabilityMeasure_semicircular_of_moments`,
  `ProbabilityTheory.tendsto_measureReal_Icc_semicircular_of_moments`,
  `ProbabilityTheory.tendsto_card_div_Icc_semicircular_of_moments`: weak convergence,
  compact-interval measure convergence, and finite-sample empirical convergence from semicircular
  moments.
* `ProbabilityTheory.integral_id_semicircularMeasure`,
  `ProbabilityTheory.integral_sq_semicircularMeasure`,
  `ProbabilityTheory.integral_pow_four_semicircularMeasure`,
  `ProbabilityTheory.semicircularMeasure_moment_witnesses`,
  `ProbabilityTheory.not_tendsto_dirac_zero_semicircularProbMeasure`,
  `ProbabilityTheory.exists_match_two_moments_not_tendsto_semicircular`: concrete `m = 0, 1, 2, 4`
  moment witnesses and sharpness counterexamples.

## References

* Sudhir Pujahari, Neelam Saikia, *Sato-Tate Distribution of $p$-adic hypergeometric functions*,
  arXiv:2207.10375 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Semicircular density and probability measure -/

/-- The normalized Wigner–Sato–Tate semicircular density `(2π)⁻¹ √(4 - t²)` supported on
`Set.Icc (-2) 2`. -/
def semicircularDensity (t : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-2) 2) (fun t ↦ (1 / (2 * Real.pi)) * Real.sqrt (4 - t ^ 2)) t

/-- Definitional unfolding of `ProbabilityTheory.semicircularDensity`. -/
lemma semicircularDensity_def (t : ℝ) :
    semicircularDensity t =
      Set.indicator (Set.Icc (-2) 2) (fun t ↦ (1 / (2 * Real.pi)) * Real.sqrt (4 - t ^ 2)) t :=
  rfl

/-- Inside `[-2, 2]`, `semicircularDensity t` evaluates to `(1 / (2 * π)) * √(4 - t²)`. -/
lemma semicircularDensity_apply_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    semicircularDensity t = (1 / (2 * Real.pi)) * Real.sqrt (4 - t ^ 2) := by
  rw [semicircularDensity_def, Set.indicator_of_mem ht]

/-- Outside `[-2, 2]`, `semicircularDensity t` vanishes identically. -/
@[simp, grind =]
lemma semicircularDensity_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (-2 : ℝ) 2) :
    semicircularDensity t = 0 := by
  rw [semicircularDensity_def, Set.indicator_of_notMem ht]

/-- Global identity: because `Real.sqrt` returns `0` on nonpositive reals, `semicircularDensity t`
equals `(1 / (2 * π)) * √(4 - t²)` everywhere on `ℝ`. -/
theorem semicircularDensity_eq (t : ℝ) :
    semicircularDensity t = (1 / (2 * Real.pi)) * Real.sqrt (4 - t ^ 2) := by
  by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
  · exact semicircularDensity_apply_of_mem ht
  · rw [semicircularDensity_eq_zero_of_notMem ht]
    have hle : 4 - t ^ 2 ≤ 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt <;> nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero]

/-- The semicircular density is everywhere nonnegative on `ℝ`. -/
theorem semicircularDensity_nonneg (t : ℝ) : 0 ≤ semicircularDensity t := by
  rw [semicircularDensity_eq]
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- The semicircular density is strictly positive on the open interval `(-2, 2)`. -/
theorem semicircularDensity_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2) :
    0 < semicircularDensity t := by
  rw [semicircularDensity_apply_of_mem ⟨ht.1.le, ht.2.le⟩]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))

@[simp, grind =]
lemma semicircularDensity_zero : semicircularDensity 0 = 1 / Real.pi := by
  rw [semicircularDensity_eq]
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsqrt]
  ring

@[simp, grind =]
lemma semicircularDensity_neg (t : ℝ) : semicircularDensity (-t) = semicircularDensity t := by
  simp only [semicircularDensity_eq, neg_sq]

/-- The semicircular density is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_semicircularDensity : Continuous semicircularDensity := by
  rw [show semicircularDensity = fun t ↦ (1 / (2 * Real.pi)) * Real.sqrt (4 - t ^ 2) from
    funext semicircularDensity_eq]
  fun_prop

/-- The semicircular density is continuous on `Set.Icc (-2) 2`. -/
theorem continuousOn_semicircularDensity :
    ContinuousOn semicircularDensity (Set.Icc (-2 : ℝ) 2) :=
  continuous_semicircularDensity.continuousOn

/-- The semicircular density is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_semicircularDensity : Measurable semicircularDensity :=
  continuous_semicircularDensity.measurable

/-- The semicircular density is integrable on `Set.Icc (-2) 2`. -/
theorem integrableOn_semicircularDensity :
    IntegrableOn semicircularDensity (Set.Icc (-2 : ℝ) 2) :=
  continuousOn_semicircularDensity.integrableOn_Icc

/-- The semicircular density is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_semicircularDensity : Integrable semicircularDensity :=
  integrableOn_semicircularDensity.integrable_of_forall_notMem_eq_zero fun _ ht ↦
    semicircularDensity_eq_zero_of_notMem ht

private lemma semicircularDensity_eq_zero_of_notMem_Ioc {t : ℝ} (ht : t ∉ Set.Ioc (-2 : ℝ) 2) :
    semicircularDensity t = 0 := by
  by_cases hmem : t ∈ Set.Icc (-2 : ℝ) 2
  · have ht2 : t = -2 := le_antisymm (not_lt.mp fun hlt ↦ ht ⟨hlt, hmem.2⟩) hmem.1
    subst ht2
    rw [semicircularDensity_apply_of_mem (by norm_num)]
    norm_num
  · exact semicircularDensity_eq_zero_of_notMem hmem

/-- The semicircular density integrates to `1` over `ℝ`. -/
theorem integral_semicircularDensity : ∫ t : ℝ, semicircularDensity t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ ht ↦ semicircularDensity_eq_zero_of_notMem_Ioc ht),
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hcongr :
      (∫ t in (-2 : ℝ)..2, semicircularDensity t) =
        (1 / (2 * Real.pi)) * ∫ t in (-2 : ℝ)..2, Real.sqrt (4 - t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ semicircularDensity_eq t
  rw [hcongr]
  exact TauCeti.SU2.one_div_two_pi_mul_integral_sqrt_four_sub_sq

/-- The normalized Wigner–Sato–Tate semicircular measure on `ℝ`, given by Lebesgue measure weighted
by `ProbabilityTheory.semicircularDensity`. -/
def semicircularMeasure : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (semicircularDensity t))

/-- Definitional unfolding of `ProbabilityTheory.semicircularMeasure`. -/
lemma semicircularMeasure_def :
    semicircularMeasure = volume.withDensity (fun t ↦ ENNReal.ofReal (semicircularDensity t)) :=
  rfl

/-- `ProbabilityTheory.semicircularMeasure` is a probability measure on `ℝ`. -/
noncomputable instance isProbabilityMeasure_semicircularMeasure :
    IsProbabilityMeasure semicircularMeasure where
  measure_univ := by
    rw [semicircularMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_semicircularDensity
        (Filter.Eventually.of_forall semicircularDensity_nonneg),
      integral_semicircularDensity, ENNReal.ofReal_one]

/-- Bundled `ProbabilityMeasure ℝ` for `ProbabilityTheory.semicircularMeasure`. -/
def semicircularProbMeasure : ProbabilityMeasure ℝ :=
  ⟨semicircularMeasure, isProbabilityMeasure_semicircularMeasure⟩

@[simp, grind =]
lemma coe_semicircularProbMeasure :
    (semicircularProbMeasure : Measure ℝ) = semicircularMeasure :=
  rfl

/-! ### Support, singletons, and compact-interval measures -/

/-- The complement of `[-2, 2]` has semicircular measure zero. -/
@[simp, grind =]
theorem semicircularMeasure_Icc_compl_eq_zero :
    semicircularMeasure (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [semicircularMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ ?_
  rw [Pi.zero_apply, semicircularDensity_eq_zero_of_notMem ht, ENNReal.ofReal_zero]

/-- A semicircular random variable takes values in `[-2, 2]` almost surely. -/
theorem ae_mem_Icc_semicircularMeasure :
    ∀ᵐ t ∂semicircularMeasure, t ∈ Set.Icc (-2 : ℝ) 2 :=
  ae_iff.mpr semicircularMeasure_Icc_compl_eq_zero

/-- The closed interval `[-2, 2]` carries full unit semicircular mass. -/
@[simp, grind =]
theorem semicircularMeasure_Icc_eq_one :
    semicircularMeasure (Set.Icc (-2 : ℝ) 2) = 1 := by
  have h := measure_add_measure_compl (μ := semicircularMeasure)
    (s := Set.Icc (-2 : ℝ) 2) measurableSet_Icc
  rw [semicircularMeasure_Icc_compl_eq_zero, add_zero, measure_univ] at h
  exact h

/-- `ProbabilityTheory.semicircularMeasure` assigns zero mass to every singleton `{t}`. -/
theorem semicircularMeasure_singleton_eq_zero (t : ℝ) :
    semicircularMeasure {t} = 0 := by
  rw [semicircularMeasure_def]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton t)

/-- `ProbabilityTheory.semicircularMeasure` has no atoms (`NullSingletonClass`). -/
instance nullSingletonClass_semicircularMeasure : NullSingletonClass semicircularMeasure :=
  ⟨semicircularMeasure_singleton_eq_zero⟩

/-- The topological frontier of any closed interval `Set.Icc a b` has semicircular measure zero. -/
theorem semicircularMeasure_frontier_Icc_eq_zero (a b : ℝ) :
    semicircularMeasure (frontier (Set.Icc a b)) = 0 := by
  have hsub : frontier (Set.Icc a b) ⊆ ({a} : Set ℝ) ∪ {b} := by
    rcases le_or_gt a b with hab | hba
    · rw [frontier_Icc hab]
      intro x hx
      rcases hx with rfl | rfl <;> simp
    · rw [Set.Icc_eq_empty_of_lt hba, frontier_empty]
      exact Set.empty_subset _
  refine measure_mono_null hsub ?_
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq (by simp))

/-- The topological frontier of `Set.Icc a b` has zero mass under `semicircularProbMeasure`. -/
theorem semicircularProbMeasure_frontier_Icc_eq_zero (a b : ℝ) :
    semicircularProbMeasure (frontier (Set.Icc a b)) = 0 :=
  (semicircularProbMeasure.null_iff_toMeasure_null _).mpr
    (semicircularMeasure_frontier_Icc_eq_zero a b)

private lemma semicircularMeasure_real_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) :
    semicircularMeasure.real (Set.Icc a b) = ∫ t in a..b, semicircularDensity t := by
  have hIoc : semicircularMeasure (Set.Icc a b) = semicircularMeasure (Set.Ioc a b) := by
    have hsub : Set.Icc a b ⊆ Set.Ioc a b ∪ ({a} : Set ℝ) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact Or.inr (Set.mem_singleton _)
      · exact Or.inl ⟨hlt, ht.2⟩
    refine le_antisymm ?_ (measure_mono Set.Ioc_subset_Icc_self)
    calc
      semicircularMeasure (Set.Icc a b)
          ≤ semicircularMeasure (Set.Ioc a b ∪ ({a} : Set ℝ)) := measure_mono hsub
      _ ≤ semicircularMeasure (Set.Ioc a b) + semicircularMeasure {a} := measure_union_le _ _
      _ = semicircularMeasure (Set.Ioc a b) := by simp
  rw [measureReal_def, hIoc, ← measureReal_def, semicircularMeasure_def,
    withDensity_real_apply_eq_integral
      measurable_semicircularDensity.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top)
      measurableSet_Ioc.nullMeasurableSet,
    ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact ENNReal.toReal_ofReal (semicircularDensity_nonneg t)

/-- For `-2 ≤ a ≤ b ≤ 2`, the semicircular probability of `[a, b]` equals
`(2π)⁻¹ ∫_a^b √(4 - t²) dt`. -/
theorem semicircularMeasure_real_Icc {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    semicircularMeasure.real (Set.Icc a b) =
      (1 / (2 * Real.pi)) * ∫ t in a..b, Real.sqrt (4 - t ^ 2) := by
  rw [semicircularMeasure_real_Icc_eq_intervalIntegral hab, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  exact semicircularDensity_apply_of_mem (Set.Icc_subset_Icc ha hb ht)

/-- General interval probability formula on `[a, b]` for any `a ≤ b`. -/
theorem semicircularMeasure_real_Icc_of_le {a b : ℝ} (hab : a ≤ b) :
    semicircularMeasure.real (Set.Icc a b) =
      (1 / (2 * Real.pi)) * ∫ t in a..b, Real.sqrt (4 - t ^ 2) := by
  rw [semicircularMeasure_real_Icc_eq_intervalIntegral hab, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ semicircularDensity_eq t

/-! ### Integrability, integral transfer, and exact Catalan moments -/

/-- Every real function continuous on `[-2, 2]` is integrable against `semicircularMeasure`. -/
theorem integrable_semicircularMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-2 : ℝ) 2)) : Integrable f semicircularMeasure := by
  rw [semicircularMeasure_def,
    integrable_withDensity_iff
      measurable_semicircularDensity.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmul : (fun t ↦ f t * (ENNReal.ofReal (semicircularDensity t)).toReal) =
      fun t ↦ f t * semicircularDensity t := by
    ext t
    rw [ENNReal.toReal_ofReal (semicircularDensity_nonneg t)]
  rw [hmul]
  have hint : IntegrableOn (fun t ↦ f t * semicircularDensity t) (Set.Icc (-2 : ℝ) 2) :=
    (hf.mul continuousOn_semicircularDensity).integrableOn_Icc
  refine hint.integrable_of_forall_notMem_eq_zero fun t ht ↦ ?_
  rw [semicircularDensity_eq_zero_of_notMem ht, mul_zero]

/-- Every monomial `t ↦ t ^ m` is integrable against `semicircularMeasure`. -/
theorem integrable_pow_semicircularMeasure (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ m) semicircularMeasure :=
  integrable_semicircularMeasure_of_continuousOn (by fun_prop)

/-- Unconditional interval-integral transfer for `ProbabilityTheory.semicircularMeasure`:
`∫ t, f t ∂semicircularMeasure = (2π)⁻¹ ∫_{-2}^2 f(t) √(4 - t²) dt`. -/
theorem integral_semicircularMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂semicircularMeasure =
      (1 / (2 * Real.pi)) * ∫ t in (-2 : ℝ)..2, f t * Real.sqrt (4 - t ^ 2) := by
  rw [semicircularMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      measurable_semicircularDensity.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcompl : ∀ t ∉ Set.Ioc (-2 : ℝ) 2,
      (ENNReal.ofReal (semicircularDensity t)).toReal • f t = 0 := fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (semicircularDensity_nonneg t),
      semicircularDensity_eq_zero_of_notMem_Ioc ht, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (semicircularDensity_nonneg t), smul_eq_mul, semicircularDensity_eq]
  ring

/-- **Even raw moments of the semicircular law are Catalan numbers:**
`∫ t, t ^ (2 * m) ∂semicircularMeasure = catalan m`. -/
theorem integral_pow_two_mul_semicircularMeasure (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m) ∂semicircularMeasure = (catalan m : ℝ) := by
  rw [integral_semicircularMeasure_eq_intervalIntegral]
  exact TauCeti.SU2.one_div_two_pi_mul_integral_pow_two_mul_sqrt_four_sub_sq m

/-- **Odd raw moments of the semicircular law vanish identically:**
`∫ t, t ^ (2 * m + 1) ∂semicircularMeasure = 0`. -/
@[simp]
theorem integral_pow_two_mul_add_one_semicircularMeasure (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m + 1) ∂semicircularMeasure = 0 := by
  rw [integral_semicircularMeasure_eq_intervalIntegral]
  exact TauCeti.SU2.one_div_two_pi_mul_integral_pow_odd_mul_sqrt_four_sub_sq m

/-- **Unified raw moment formula for the semicircular law:**
`∫ t, t ^ m ∂semicircularMeasure` equals `catalan (m / 2)` when `m` is even and `0` when `m`
is odd. -/
theorem integral_pow_semicircularMeasure (m : ℕ) :
    ∫ t : ℝ, t ^ m ∂semicircularMeasure =
      if Even m then (catalan (m / 2) : ℝ) else 0 := by
  rcases m.even_or_odd' with ⟨k, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    exact integral_pow_two_mul_semicircularMeasure k
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact integral_pow_two_mul_add_one_semicircularMeasure k

/-! ### Semicircular weak, interval, and empirical convergence from moments -/

/-- **Weak convergence to the semicircular law from Catalan moments:** if probability measures
`μs i` on `ℝ` are eventually supported on `[-2, 2]` along `l` and every positive raw moment
`∫ t, t ^ m ∂(μs i)` converges to `if Even m then catalan (m / 2) else 0`, then `μs`
converges weakly to `semicircularProbMeasure`. -/
theorem tendsto_probabilityMeasure_semicircular_of_moments
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ}
    (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun i ↦ ∫ t : ℝ, t ^ m ∂(μs i : Measure ℝ)) l
        (𝓝 (if Even m then (catalan (m / 2) : ℝ) else 0))) :
    Tendsto μs l (𝓝 semicircularProbMeasure) := by
  refine tendsto_probabilityMeasure_of_tendsto_integral_poly_pow_Icc
    (Q := Polynomial.X) (r := -2) (s := 2) (fun x _ y _ hxy ↦ by simpa using hxy)
    hsupp semicircularMeasure_Icc_compl_eq_zero fun k ↦ ?_
  simp only [Polynomial.eval_X, coe_semicircularProbMeasure, integral_pow_semicircularMeasure]
  cases k with
  | zero =>
    simp only [pow_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one, Even.zero, ↓reduceIte, Nat.zero_div, catalan_zero, Nat.cast_one]
    exact tendsto_const_nhds
  | succ m =>
    exact hmom (m + 1) (Nat.succ_pos m)

/-- **Compact-interval convergence to the semicircular law from Catalan moments:** under the same
support and moment hypotheses, for every `-2 ≤ a ≤ b ≤ 2`, `(μs i).real (Set.Icc a b)` converges
along `l` to `(2π)⁻¹ ∫_a^b √(4 - t²) dt`. -/
theorem tendsto_measureReal_Icc_semicircular_of_moments
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ}
    (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun i ↦ ∫ t : ℝ, t ^ m ∂(μs i : Measure ℝ)) l
        (𝓝 (if Even m then (catalan (m / 2) : ℝ) else 0)))
    {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    Tendsto (fun i ↦ (μs i : Measure ℝ).real (Set.Icc a b)) l
      (𝓝 ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.sqrt (4 - t ^ 2))) := by
  have hweak := tendsto_probabilityMeasure_semicircular_of_moments hsupp hmom
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak
    (semicircularProbMeasure_frontier_Icc_eq_zero a b)
  have hreal : Tendsto (fun i ↦ (μs i : Measure ℝ).real (Set.Icc a b)) l
      (𝓝 (semicircularMeasure.real (Set.Icc a b))) := by
    rw [← coe_semicircularProbMeasure]
    simpa only [Function.comp_def, ProbabilityMeasure.measureReal_eq_coe_coeFn] using
      NNReal.continuous_coe.continuousAt.tendsto.comp hport
  rwa [semicircularMeasure_real_Icc ha hab hb] at hreal

private noncomputable def empiricalMeasure {α : Type*} (S : Finset α) (f : α → ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨if S.Nonempty then ((S.card : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac (f x) else Measure.dirac 0, by
    split_ifs with h
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, sum_apply]
      simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h.card_pos.ne')
        (ENNReal.natCast_ne_top S.card)
    · infer_instance⟩

private lemma coe_empiricalMeasure_of_nonempty {α : Type*} {S : Finset α} {f : α → ℝ}
    (hS : S.Nonempty) :
    (empiricalMeasure S f : Measure ℝ) = ((S.card : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac (f x) := by
  rw [empiricalMeasure, ProbabilityMeasure.coe_mk, ite_eq_left hS]

private lemma empiricalMeasure_Icc_compl_eq_zero {α : Type*} {S : Finset α} {f : α → ℝ}
    (hS : S.Nonempty) (hf : ∀ x ∈ S, f x ∈ Set.Icc (-2 : ℝ) 2) :
    (empiricalMeasure S f : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  classical
  rw [coe_empiricalMeasure_of_nonempty hS, smul_apply, smul_eq_mul, sum_apply]
  have hzero : ∑ x ∈ S, Measure.dirac (f x) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hf x hx))]
  rw [hzero, mul_zero]

private lemma integral_pow_empiricalMeasure {α : Type*} {S : Finset α} {f : α → ℝ}
    (hS : S.Nonempty) (m : ℕ) :
    ∫ t : ℝ, t ^ m ∂(empiricalMeasure S f : Measure ℝ) = (∑ x ∈ S, f x ^ m) / (S.card : ℝ) := by
  rw [coe_empiricalMeasure_of_nonempty hS, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp)),
    Finset.sum_congr rfl fun x _ ↦ integral_dirac (fun t : ℝ ↦ t ^ m) (f x)]
  ring

private lemma empiricalMeasure_real_Icc {α : Type*} {S : Finset α} {f : α → ℝ}
    (hS : S.Nonempty) (a b : ℝ) :
    (empiricalMeasure S f : Measure ℝ).real (Set.Icc a b) =
      (((S.filter fun x ↦ f x ∈ Set.Icc a b).card : ℝ) / (S.card : ℝ)) := by
  classical
  have hcard :
      ∑ x ∈ S, Measure.dirac (f x) (Set.Icc a b) =
        ((S.filter fun x ↦ f x ∈ Set.Icc a b).card : ℝ≥0∞) := by
    calc
      ∑ x ∈ S, Measure.dirac (f x) (Set.Icc a b)
          = ∑ x ∈ S, if f x ∈ Set.Icc a b then (1 : ℝ≥0∞) else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply, Pi.one_apply]
      _ = ((S.filter fun x ↦ f x ∈ Set.Icc a b).card : ℝ≥0∞) := by
            rw [Finset.sum_boole]
  rw [measureReal_def, coe_empiricalMeasure_of_nonempty hS, smul_apply, smul_eq_mul, sum_apply,
    hcard, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.filter_congr_decidable]
  ring

/-- **Finite-sample empirical semicircular convergence from moments:** if finite nonempty sample
sets `S i` eventually map into `[-2, 2]` under `f i` and all positive empirical moments
`((S i).card)⁻¹ ∑ x ∈ S i, f i x ^ m` converge along `l` to the semicircular Catalan moments,
then for `-2 ≤ a ≤ b ≤ 2`, the empirical proportion in `[a, b]` converges to
`(2π)⁻¹ ∫_a^b √(4 - t²) dt`. -/
theorem tendsto_card_div_Icc_semicircular_of_moments
    {ι : Type*} {l : Filter ι} {α : ι → Type*}
    (S : (i : ι) → Finset (α i)) (f : (i : ι) → α i → ℝ)
    (hS : ∀ᶠ i in l, (S i).Nonempty ∧ ∀ x ∈ S i, f i x ∈ Set.Icc (-2 : ℝ) 2)
    (hmom : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun i ↦ (∑ x ∈ S i, f i x ^ m) / ((S i).card : ℝ)) l
        (𝓝 (if Even m then (catalan (m / 2) : ℝ) else 0)))
    {a b : ℝ} (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    Tendsto
      (fun i ↦ (((S i).filter fun x ↦ f i x ∈ Set.Icc a b).card : ℝ) / ((S i).card : ℝ)) l
      (𝓝 ((1 / (2 * Real.pi)) * ∫ t in a..b, Real.sqrt (4 - t ^ 2))) := by
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦ empiricalMeasure (S i) (f i)
  have hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
    filter_upwards [hS] with i hi
    exact empiricalMeasure_Icc_compl_eq_zero hi.1 hi.2
  have hmom' : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun i ↦ ∫ t : ℝ, t ^ m ∂(μs i : Measure ℝ)) l
        (𝓝 (if Even m then (catalan (m / 2) : ℝ) else 0)) := by
    intro m hm
    refine (hmom m hm).congr' ?_
    filter_upwards [hS] with i hi
    exact (integral_pow_empiricalMeasure hi.1 m).symm
  have hlim := tendsto_measureReal_Icc_semicircular_of_moments hsupp hmom' ha hab hb
  refine hlim.congr' ?_
  filter_upwards [hS] with i hi
  rw [empiricalMeasure_real_Icc hi.1 a b, Finset.filter_congr_decidable]

/-! ### Concrete moment witnesses and sharpness obstructions -/

/-- The mean (first moment) of `ProbabilityTheory.semicircularMeasure` is `0`. -/
@[simp]
theorem integral_id_semicircularMeasure : ∫ t : ℝ, t ∂semicircularMeasure = 0 := by
  simpa using integral_pow_two_mul_add_one_semicircularMeasure 0

/-- The second raw moment (and variance) of `ProbabilityTheory.semicircularMeasure` is `1`. -/
theorem integral_sq_semicircularMeasure : ∫ t : ℝ, t ^ 2 ∂semicircularMeasure = 1 := by
  simpa [catalan_one] using integral_pow_two_mul_semicircularMeasure 1

/-- The fourth raw moment of `ProbabilityTheory.semicircularMeasure` is `2`. -/
theorem integral_pow_four_semicircularMeasure : ∫ t : ℝ, t ^ 4 ∂semicircularMeasure = 2 := by
  have hcat2 : catalan 2 = 2 := by simp [catalan_succ, Fin.sum_univ_two]
  simpa [hcat2] using integral_pow_two_mul_semicircularMeasure 2

/-- Explicit low-degree raw moments (`m = 0, 1, 2, 4`) of `ProbabilityTheory.semicircularMeasure`:
`1`, `0`, `1 = C₁`, and `2 = C₂`. -/
theorem semicircularMeasure_moment_witnesses :
    (∫ t : ℝ, t ^ 0 ∂semicircularMeasure = 1) ∧
    (∫ t : ℝ, t ^ 1 ∂semicircularMeasure = 0) ∧
    (∫ t : ℝ, t ^ 2 ∂semicircularMeasure = 1) ∧
    (∫ t : ℝ, t ^ 4 ∂semicircularMeasure = 2) := by
  exact ⟨by simp, by simp, integral_sq_semicircularMeasure,
    integral_pow_four_semicircularMeasure⟩

/-- **Sharpness witness (`δ₀`)**: the constant sequence `μs _ = δ₀` is supported on `[-2, 2]` and
matches `m = 0` and all odd semicircular moments, yet fails at `m = 2` (`0 ≠ 1`) and fails to
converge weakly to `semicircularProbMeasure`. -/
theorem not_tendsto_dirac_zero_semicircularProbMeasure :
    let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    ((δ₀ : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0) ∧
    (∀ m : ℕ, ∫ t : ℝ, t ^ (2 * m + 1) ∂(δ₀ : Measure ℝ) = 0) ∧
    (∫ t : ℝ, t ^ 2 ∂(δ₀ : Measure ℝ) ≠ ∫ t : ℝ, t ^ 2 ∂semicircularMeasure) ∧
    ¬ Tendsto (fun _ : ℕ ↦ δ₀) atTop (𝓝 semicircularProbMeasure) := by
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply' (0 : ℝ) measurableSet_Icc.compl]
  · intro m
    simp
  · simp [semicircularMeasure_moment_witnesses.2.2.1]
  · intro hlim
    have heq : δ₀ = semicircularProbMeasure := tendsto_nhds_unique tendsto_const_nhds hlim
    have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {(0 : ℝ)}) heq
    have h1 : (δ₀ : Measure ℝ) {(0 : ℝ)} = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton 0)
    have h0 : (semicircularProbMeasure : Measure ℝ) {(0 : ℝ)} = 0 := by simp
    rw [h1, h0] at hval
    exact one_ne_zero hval

/-- **Sharpness witness (matching moments through order `3`)**: the symmetric two-point measure
`ρ = (1 / 2) (δ_{-1} + δ_1)` is a probability measure supported on `[-2, 2]` whose moments match
`semicircularMeasure` at `m = 0`, `m = 2`, and every odd order (`0`), yet `ρ` fails at `m = 4`
(`1 ≠ 2`) and fails weak convergence to `semicircularProbMeasure`. -/
theorem exists_match_two_moments_not_tendsto_semicircular :
    ∃ (ρ : ProbabilityMeasure ℝ),
      (ρ : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 ∧
      (∀ m : ℕ, ∫ t : ℝ, t ^ (2 * m + 1) ∂(ρ : Measure ℝ) =
        ∫ t : ℝ, t ^ (2 * m + 1) ∂semicircularMeasure) ∧
      (∫ t : ℝ, t ^ 2 ∂(ρ : Measure ℝ) = ∫ t : ℝ, t ^ 2 ∂semicircularMeasure) ∧
      (∫ t : ℝ, t ^ 4 ∂(ρ : Measure ℝ) ≠ ∫ t : ℝ, t ^ 4 ∂semicircularMeasure) ∧
      ¬ Tendsto (fun _ : ℕ ↦ ρ) atTop (𝓝 semicircularProbMeasure) := by
  let μraw : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))
  have hprob : IsProbabilityMeasure μraw := by
    refine ⟨?_⟩
    simp only [μraw, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top]
  let ρ : ProbabilityMeasure ℝ := ⟨μraw, hprob⟩
  have hint (k : ℕ) :
      ∫ t : ℝ, t ^ k ∂(ρ : Measure ℝ) = ((1 / 2 : ℝ) * ((-1 : ℝ) ^ k + (1 : ℝ) ^ k)) := by
    change ∫ t : ℝ, t ^ k ∂μraw = _
    dsimp only [μraw]
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
  · change μraw (Set.Icc (-2 : ℝ) 2)ᶜ = 0
    simp [μraw, Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  · intro m
    rw [hint, integral_pow_two_mul_add_one_semicircularMeasure]
    simp [pow_add, mul_zero]
  · rw [hint, semicircularMeasure_moment_witnesses.2.2.1]
    norm_num
  · rw [hint, semicircularMeasure_moment_witnesses.2.2.2]
    norm_num
  · intro hlim
    have heq : ρ = semicircularProbMeasure := tendsto_nhds_unique tendsto_const_nhds hlim
    have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {(1 : ℝ)}) heq
    have hpos : (ρ : Measure ℝ) {(1 : ℝ)} ≠ 0 := by
      change μraw {(1 : ℝ)} ≠ 0
      simp [μraw, Measure.dirac_apply' _ (measurableSet_singleton _),
        show (-1 : ℝ) ≠ 1 by norm_num]
    have h0 : (semicircularProbMeasure : Measure ℝ) {(1 : ℝ)} = 0 := by simp
    rw [h0] at hval
    exact hpos hval

end ProbabilityTheory
