module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Independence.PositiveAssociation

import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Holley's Lattice Coupling Theorem, Monotone Tilting, and FKG Positive Association

On a finite distributive lattice `L`, verifying Strassen's upper-set stochastic dominance condition
directly across all `2 ^ |L|` upsets is combinatorially intractable, whereas Holley's local lattice
inequality compares singleton weights pairwise via lattice meet `⊓` and join `⊔`. Combining the
Ahlswede–Daykin four-functions inequality (`holley`, `fkg`) with Strassen's finite monotone coupling
theorem (`ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated`) yields
Holley's monotone coupling theorem without any strict positivity assumption on the weights, closure
under products and normalized monotone tilts (including conditioning on positive-probability upper
sets), the signed Fortuin–Kasteleyn–Ginibre (FKG) covariance inequality, positive association
(`ProbabilityTheory.IsPosAssociated`) of monotone observables, and explicit ferromagnetic and
antiferromagnetic separating laws on the Boolean square `Bool × Bool`.

## Main declarations

* `ProbabilityTheory.IsHolleyOrdered`: discrete singleton-weight Holley lattice ordering
  `μ ≼_H ν` between measures on a measurable lattice (`μ Set.univ = ν Set.univ` and
  `μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y}`).
* `ProbabilityTheory.IsLogSupermodularMeasure`: discrete singleton-weight log-supermodularity
  `μ {x} * μ {y} ≤ μ {x ⊓ y} * μ {x ⊔ y}` of a measure on a measurable lattice.
* `ProbabilityTheory.IsHolleyOrdered.integral_le_of_monotone`,
  `ProbabilityTheory.IsHolleyOrdered.isStochasticallyDominated`,
  `ProbabilityTheory.IsHolleyOrdered.exists_isMonotoneCoupling`: Holley's expectation inequality,
  first-order stochastic dominance, and monotone coupling existence on finite distributive lattices.
* `ProbabilityTheory.isLogSupermodularMeasure_of_linearOrder`,
  `ProbabilityTheory.IsHolleyOrdered.prod`, `ProbabilityTheory.IsLogSupermodularMeasure.prod`,
  `ProbabilityTheory.isLogSupermodularMeasure_pi`: log-supermodularity on linear orders and product
  closure of Holley lattice ordering and log-supermodular measures.
* `ProbabilityTheory.holleyTiltedMeasure`,
  `ProbabilityTheory.IsLogSupermodularMeasure.isHolleyOrdered_holleyTiltedMeasure`,
  `ProbabilityTheory.IsLogSupermodularMeasure.isHolleyOrdered_cond`: normalized monotone tilting
  and upper-set conditioning `μ[|U]` Holley-dominating and coupling above `μ`.
* `ProbabilityTheory.IsLogSupermodularMeasure.integral_mul_integral_le`,
  `ProbabilityTheory.IsLogSupermodularMeasure.covariance_nonneg_of_monotone`,
  `ProbabilityTheory.IsLogSupermodularMeasure.isPosAssociated`: signed FKG expectation and
  covariance inequalities and positive association of monotone families under log-supermodular
  probability measures.
* `ProbabilityTheory.ferromagneticBoolPairMeasure`,
  `ProbabilityTheory.antiferromagneticBoolPairMeasure`: dependent log-supermodular positively
  associated ferromagnetic law and negatively correlated non-positively-associated
  antiferromagnetic law on `Bool × Bool`.

## References

* Benjamin Rossman, *Correlation Bounds Against Monotone NC¹*, doi:10.4230/LIPIcs.CCC.2015.392
  (2015) (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Holley Lattice Ordering and Log-Supermodular Measures -/

section LatticeOrderDefs

variable {L : Type*} [Lattice L] [MeasurableSpace L]

/-- Given two measures `μ` and `ν` on a measurable lattice `L`, `μ` is **Holley-ordered** below `ν`
(`μ ≼_H ν`) in the discrete singleton-weight sense if `μ Set.univ = ν Set.univ` and
`μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y}` for all `x, y : L`.

This condition is intended for discrete or atomic (in particular, finite) measurable lattices; on
atomless measures (where every singleton has measure zero) the inequality holds vacuously. -/
def IsHolleyOrdered (μ ν : Measure L) : Prop :=
  μ Set.univ = ν Set.univ ∧ ∀ x y : L, μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y}

/-- Definitional unfolding of `IsHolleyOrdered`. -/
theorem isHolleyOrdered_def (μ ν : Measure L) :
    IsHolleyOrdered μ ν =
      (μ Set.univ = ν Set.univ ∧ ∀ x y : L, μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y}) := by rfl

/-- Defining characterization of `IsHolleyOrdered`. -/
theorem isHolleyOrdered_iff {μ ν : Measure L} :
    IsHolleyOrdered μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ x y : L, μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y} := by rfl

/-- Total-mass equality component of `IsHolleyOrdered`. -/
theorem IsHolleyOrdered.measure_univ_eq {μ ν : Measure L} (h : IsHolleyOrdered μ ν) :
    μ Set.univ = ν Set.univ := h.1

/-- Local meet-join singleton weight inequality of `IsHolleyOrdered`. -/
theorem IsHolleyOrdered.singleton_mul_le {μ ν : Measure L} (h : IsHolleyOrdered μ ν) (x y : L) :
    μ {x} * ν {y} ≤ μ {x ⊓ y} * ν {x ⊔ y} := h.2 x y

/-- A measure Holley-dominating a finite measure is finite. -/
theorem IsHolleyOrdered.isFiniteMeasure_right {μ ν : Measure L} [IsFiniteMeasure μ]
    (h : IsHolleyOrdered μ ν) : IsFiniteMeasure ν :=
  ⟨h.measure_univ_eq ▸ measure_lt_top μ univ⟩

/-- A measure Holley-dominated by a finite measure is finite. -/
theorem IsHolleyOrdered.isFiniteMeasure_left {μ ν : Measure L} [IsFiniteMeasure ν]
    (h : IsHolleyOrdered μ ν) : IsFiniteMeasure μ :=
  ⟨h.measure_univ_eq.symm ▸ measure_lt_top ν univ⟩

/-- A measure Holley-dominating a probability measure is a probability measure. -/
theorem IsHolleyOrdered.isProbabilityMeasure_right {μ ν : Measure L} [IsProbabilityMeasure μ]
    (h : IsHolleyOrdered μ ν) : IsProbabilityMeasure ν :=
  ⟨h.measure_univ_eq.symm.trans measure_univ⟩

/-- A measure Holley-dominated by a probability measure is a probability measure. -/
theorem IsHolleyOrdered.isProbabilityMeasure_left {μ ν : Measure L} [IsProbabilityMeasure ν]
    (h : IsHolleyOrdered μ ν) : IsProbabilityMeasure μ :=
  ⟨h.measure_univ_eq.trans measure_univ⟩

/-- The zero measure on `L` is Holley-ordered below itself. -/
theorem isHolleyOrdered_zero : IsHolleyOrdered (0 : Measure L) (0 : Measure L) :=
  ⟨rfl, fun _ _ ↦ by simp⟩

/-- Nonnegative extended-real scalar multiplication preserves `IsHolleyOrdered`. -/
protected theorem IsHolleyOrdered.smul {μ ν : Measure L} (h : IsHolleyOrdered μ ν) (c : ℝ≥0∞) :
    IsHolleyOrdered (c • μ) (c • ν) := by
  refine ⟨by simp [h.measure_univ_eq], fun x y ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  calc (c * μ {x}) * (c * ν {y}) = (c * c) * (μ {x} * ν {y}) := by ring
    _ ≤ (c * c) * (μ {x ⊓ y} * ν {x ⊔ y}) := mul_le_mul_right (h.singleton_mul_le x y) _
    _ = (c * μ {x ⊓ y}) * (c * ν {x ⊔ y}) := by ring

/-- Real-valued characterization of `IsHolleyOrdered` when `μ` is finite (`ν Set.univ ≠ ∞` guards
against `ENNReal.toReal ∞ = 0` when `μ = 0`). -/
theorem isHolleyOrdered_iff_measureReal {μ ν : Measure L} [IsFiniteMeasure μ] :
    IsHolleyOrdered μ ν ↔
      ν Set.univ ≠ ∞ ∧ μ.real Set.univ = ν.real Set.univ ∧
        ∀ x y : L, μ.real {x} * ν.real {y} ≤ μ.real {x ⊓ y} * ν.real {x ⊔ y} := by
  refine ⟨fun h ↦ ?_, fun ⟨hν_top, hmass, hle⟩ ↦ ?_⟩
  · let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
    refine ⟨measure_ne_top ν _, by simp [measureReal_def, h.measure_univ_eq], fun x y ↦ ?_⟩
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _)) (h.singleton_mul_le x y)
  · let _ : IsFiniteMeasure ν := ⟨hν_top.lt_top⟩
    refine ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) hν_top).1 hmass, fun x y ↦ ?_⟩
    have hxy := hle x y
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at hxy
    exact (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _))
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _))).1 hxy

/-- A measure `μ` on a measurable lattice `L` is **log-supermodular** in the discrete
singleton-weight sense if `μ {x} * μ {y} ≤ μ {x ⊓ y} * μ {x ⊔ y}` for all `x, y : L`.

This condition is intended for discrete or atomic (in particular, finite) measurable lattices; on
atomless measures (where every singleton has measure zero) the inequality holds vacuously. -/
def IsLogSupermodularMeasure (μ : Measure L) : Prop :=
  ∀ x y : L, μ {x} * μ {y} ≤ μ {x ⊓ y} * μ {x ⊔ y}

/-- Definitional unfolding of `IsLogSupermodularMeasure`. -/
theorem isLogSupermodularMeasure_def (μ : Measure L) :
    IsLogSupermodularMeasure μ = ∀ x y : L, μ {x} * μ {y} ≤ μ {x ⊓ y} * μ {x ⊔ y} := by rfl

/-- Defining characterization of `IsLogSupermodularMeasure`. -/
theorem isLogSupermodularMeasure_iff {μ : Measure L} :
    IsLogSupermodularMeasure μ ↔ ∀ x y : L, μ {x} * μ {y} ≤ μ {x ⊓ y} * μ {x ⊔ y} := by rfl

/-- A measure `μ` is Holley-ordered below itself if and only if `μ` is log-supermodular. -/
@[simp]
theorem isHolleyOrdered_self_iff {μ : Measure L} :
    IsHolleyOrdered μ μ ↔ IsLogSupermodularMeasure μ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Real-valued singleton characterization of `IsLogSupermodularMeasure` for a finite measure. -/
theorem isLogSupermodularMeasure_iff_measureReal {μ : Measure L} [IsFiniteMeasure μ] :
    IsLogSupermodularMeasure μ ↔
      ∀ x y : L, μ.real {x} * μ.real {y} ≤ μ.real {x ⊓ y} * μ.real {x ⊔ y} := by
  simpa only [isHolleyOrdered_self_iff, measure_ne_top μ univ, ne_eq, not_false_eq_true, true_and]
    using (isHolleyOrdered_iff_measureReal (μ := μ) (ν := μ))

/-- The zero measure on `L` is log-supermodular. -/
@[simp]
theorem isLogSupermodularMeasure_zero : IsLogSupermodularMeasure (0 : Measure L) :=
  fun _ _ ↦ by simp

/-- Every Dirac point mass `Measure.dirac a` on a measurable lattice `L` with measurable singletons
is log-supermodular. -/
theorem isLogSupermodularMeasure_dirac [MeasurableSingletonClass L] (a : L) :
    IsLogSupermodularMeasure (Measure.dirac a) := fun x y ↦ by
  by_cases hax : a = x
  · subst hax
    by_cases hay : a = y
    · subst hay; simp
    · simp [mem_singleton_iff, hay]
  · simp [mem_singleton_iff, hax]

/-- Nonnegative extended-real scalar multiplication preserves `IsLogSupermodularMeasure`. -/
protected theorem IsLogSupermodularMeasure.smul {μ : Measure L}
    (h : IsLogSupermodularMeasure μ) (c : ℝ≥0∞) : IsLogSupermodularMeasure (c • μ) :=
  isHolleyOrdered_self_iff.1 ((isHolleyOrdered_self_iff.2 h).smul c)

/-- Ordered points `a ≤ b` on a lattice with measurable singletons induce Holley-ordered Dirac
measures `δ_a ≼_H δ_b`. -/
theorem isHolleyOrdered_dirac_of_le [MeasurableSingletonClass L] {a b : L} (hab : a ≤ b) :
    IsHolleyOrdered (Measure.dirac a) (Measure.dirac b) := by
  refine ⟨by simp, fun x y ↦ ?_⟩
  by_cases hax : a = x
  · subst hax
    by_cases hby : b = y
    · subst hby
      rw [inf_eq_left.2 hab, sup_eq_right.2 hab]
    · simp [mem_singleton_iff, hby]
  · simp [mem_singleton_iff, hax]

end LatticeOrderDefs

/-! ### Holley's Monotone Coupling Theorem on Finite Distributive Lattices -/

section HolleyFiniteDistribLattice

variable {L : Type*} [DistribLattice L] [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]

private lemma sum_measureReal_singleton_eq_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    (∑ x : α, μ.real {x}) = μ.real Set.univ := by
  have h1 := integral_fintype (μ := μ) (f := fun _ : α ↦ (1 : ℝ)) Integrable.of_finite
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- **Holley's expectation inequality.** On a finite distributive lattice `L` with measurable
singletons, if `μ` is finite and `IsHolleyOrdered μ ν`, then `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` for every
monotone function `f : L → ℝ`. -/
theorem IsHolleyOrdered.integral_le_of_monotone {μ ν : Measure L} [IsFiniteMeasure μ]
    (h : IsHolleyOrdered μ ν) {f : L → ℝ} (hf : Monotone f) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  rcases isEmpty_or_nonempty L with hE | hNE
  · rw [integral_of_isEmpty, integral_of_isEmpty]
  · obtain ⟨z₀, _, hz₀_min⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    set c : ℝ := f z₀
    let f₀ : L → ℝ := fun x ↦ f x - c
    have hf₀_nn : 0 ≤ f₀ := fun x ↦ sub_nonneg.2 (hz₀_min x (Finset.mem_univ x))
    have hf₀_mono : Monotone f₀ := fun _ _ hxy ↦ sub_le_sub_right (hf hxy) c
    obtain ⟨_, hmass_real, hle_real⟩ := (isHolleyOrdered_iff_measureReal (μ := μ) (ν := ν)).1 h
    have hp_nn : 0 ≤ fun x : L ↦ μ.real {x} := fun _ ↦ measureReal_nonneg
    have hq_nn : 0 ≤ fun y : L ↦ ν.real {y} := fun _ ↦ measureReal_nonneg
    have hsum_eq : (∑ x : L, μ.real {x}) = ∑ y : L, ν.real {y} :=
      (sum_measureReal_singleton_eq_univ μ).trans
        (hmass_real.trans (sum_measureReal_singleton_eq_univ ν).symm)
    have h_holley := holley (fun x ↦ μ.real {x}) (fun y ↦ ν.real {y}) f₀
      hf₀_nn hp_nn hq_nn hf₀_mono hsum_eq hle_real
    have h_int_μ : ∫ x, f x ∂μ = (∑ x : L, f₀ x * μ.real {x}) + c * ∑ x : L, μ.real {x} := by
      rw [integral_fintype Integrable.of_finite]
      simp only [f₀, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h_int_ν : ∫ y, f y ∂ν = (∑ y : L, f₀ y * ν.real {y}) + c * ∑ y : L, ν.real {y} := by
      rw [integral_fintype Integrable.of_finite]
      simp only [f₀, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h_int_μ, h_int_ν, hsum_eq]
    exact add_le_add_left h_holley _

/-- Dual Holley expectation inequality for antitone real functions `f : L → ℝ`. -/
theorem IsHolleyOrdered.integral_le_of_antitone {μ ν : Measure L} [IsFiniteMeasure μ]
    (h : IsHolleyOrdered μ ν) {f : L → ℝ} (hf : Antitone f) :
    ∫ y, f y ∂ν ≤ ∫ x, f x ∂μ := by
  have hneg := h.integral_le_of_monotone hf.neg
  change ∫ x, -f x ∂μ ≤ ∫ y, -f y ∂ν at hneg
  rw [integral_neg, integral_neg] at hneg
  linarith

/-- **Holley stochastic dominance theorem.** On a finite distributive lattice `L` with measurable
singletons, `IsHolleyOrdered μ ν` with `μ` finite implies `IsStochasticallyDominated μ ν`. -/
theorem IsHolleyOrdered.isStochasticallyDominated {μ ν : Measure L} [IsFiniteMeasure μ]
    (h : IsHolleyOrdered μ ν) : IsStochasticallyDominated μ ν :=
  isStochasticallyDominated_of_forall_integral_le h.measure_univ_eq
    fun _ hg ↦ h.integral_le_of_monotone hg

/-- **Holley's monotone coupling theorem.** On a finite distributive lattice `L` with measurable
singletons, any finite measure `μ` and measure `ν` satisfying `IsHolleyOrdered μ ν` admit a
monotone coupling `π` on `L × L`. -/
theorem IsHolleyOrdered.exists_isMonotoneCoupling {μ ν : Measure L} [IsFiniteMeasure μ]
    (h : IsHolleyOrdered μ ν) : ∃ π : Measure (L × L), IsMonotoneCoupling π μ ν :=
  exists_isMonotoneCoupling_iff_isStochasticallyDominated.2 h.isStochasticallyDominated

end HolleyFiniteDistribLattice

/-! ### Linear-Order Log-Supermodularity and Product Closure -/

section LinearAndProductClosure

/-- Every measure on a linearly ordered measurable space is log-supermodular. -/
theorem isLogSupermodularMeasure_of_linearOrder {L : Type*} [LinearOrder L] [MeasurableSpace L]
    (μ : Measure L) : IsLogSupermodularMeasure μ := fun x y ↦ by
  rcases le_total x y with hxy | hyx
  · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy]
  · rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx, mul_comm]

/-- **Product closure of Holley lattice ordering.** If `μ₁ ≼_H ν₁` on `L₁` and `μ₂ ≼_H ν₂` on `L₂`
with `s`-finite second factors, then `μ₁.prod μ₂ ≼_H ν₁.prod ν₂` on `L₁ × L₂`. -/
theorem IsHolleyOrdered.prod {L₁ L₂ : Type*} [Lattice L₁] [MeasurableSpace L₁]
    [Lattice L₂] [MeasurableSpace L₂] {μ₁ ν₁ : Measure L₁} {μ₂ ν₂ : Measure L₂}
    [SFinite μ₂] [SFinite ν₂]
    (h₁ : IsHolleyOrdered μ₁ ν₁) (h₂ : IsHolleyOrdered μ₂ ν₂) :
    IsHolleyOrdered (μ₁.prod μ₂) (ν₁.prod ν₂) := by
  refine ⟨?_, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_⟩
  · rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod, h₁.measure_univ_eq,
      h₂.measure_univ_eq]
  · simp_rw [Prod.mk_inf_mk, Prod.mk_sup_mk, ← singleton_prod_singleton, Measure.prod_prod]
    calc (μ₁ {x₁} * μ₂ {x₂}) * (ν₁ {y₁} * ν₂ {y₂})
        = (μ₁ {x₁} * ν₁ {y₁}) * (μ₂ {x₂} * ν₂ {y₂}) := by ring
      _ ≤ (μ₁ {x₁ ⊓ y₁} * ν₁ {x₁ ⊔ y₁}) * (μ₂ {x₂ ⊓ y₂} * ν₂ {x₂ ⊔ y₂}) :=
          mul_le_mul' (h₁.singleton_mul_le x₁ y₁) (h₂.singleton_mul_le x₂ y₂)
      _ = (μ₁ {x₁ ⊓ y₁} * μ₂ {x₂ ⊓ y₂}) * (ν₁ {x₁ ⊔ y₁} * ν₂ {x₂ ⊔ y₂}) := by ring

/-- Finite-measure specialization of `IsHolleyOrdered.prod` requiring `[IsFiniteMeasure μ₂]` only
(since `h₂.isFiniteMeasure_right` supplies finiteness of `ν₂`). -/
theorem IsHolleyOrdered.prod_of_isFiniteMeasure {L₁ L₂ : Type*} [Lattice L₁] [MeasurableSpace L₁]
    [Lattice L₂] [MeasurableSpace L₂] {μ₁ ν₁ : Measure L₁} {μ₂ ν₂ : Measure L₂}
    [IsFiniteMeasure μ₂]
    (h₁ : IsHolleyOrdered μ₁ ν₁) (h₂ : IsHolleyOrdered μ₂ ν₂) :
    IsHolleyOrdered (μ₁.prod μ₂) (ν₁.prod ν₂) := by
  let _ : IsFiniteMeasure ν₂ := h₂.isFiniteMeasure_right
  exact h₁.prod h₂

/-- **Product closure of log-supermodular measures.** If `μ₁` on `L₁` and `s`-finite `μ₂` on `L₂`
are log-supermodular, then `μ₁.prod μ₂` is log-supermodular on `L₁ × L₂`. -/
theorem IsLogSupermodularMeasure.prod {L₁ L₂ : Type*} [Lattice L₁] [MeasurableSpace L₁]
    [Lattice L₂] [MeasurableSpace L₂] {μ₁ : Measure L₁} {μ₂ : Measure L₂} [SFinite μ₂]
    (h₁ : IsLogSupermodularMeasure μ₁) (h₂ : IsLogSupermodularMeasure μ₂) :
    IsLogSupermodularMeasure (μ₁.prod μ₂) :=
  isHolleyOrdered_self_iff.1 ((isHolleyOrdered_self_iff.2 h₁).prod (isHolleyOrdered_self_iff.2 h₂))

/-- **Finite indexed product closure of log-supermodular measures.** For any finite index type `ι`
and `σ`-finite log-supermodular measures `μ i` on lattices `α i`, `Measure.pi μ` is
log-supermodular on `∀ i, α i`. -/
theorem isLogSupermodularMeasure_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Lattice (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, IsLogSupermodularMeasure (μ i)) :
    IsLogSupermodularMeasure (Measure.pi μ) := fun x y ↦ by
  rw [Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ hμ i (x i) (y i)

end LinearAndProductClosure

/-! ### Normalized Monotone Tilting and Upper-Set Conditioning -/

section MonotoneTilting

/-- The **normalized `w`-tilted measure** of `μ` by a weight `w : L → ℝ`, normalized to preserve
the total mass `μ Set.univ` via
`(μ Set.univ * (∫⁻ x, ENNReal.ofReal (w x) ∂μ)⁻¹) • μ.withDensity (ENNReal.ofReal ∘ w)`. -/
noncomputable def holleyTiltedMeasure {L : Type*} [MeasurableSpace L]
    (μ : Measure L) (w : L → ℝ) : Measure L :=
  (μ Set.univ * (∫⁻ x, ENNReal.ofReal (w x) ∂μ)⁻¹) •
    μ.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `holleyTiltedMeasure`. -/
theorem holleyTiltedMeasure_def {L : Type*} [MeasurableSpace L] (μ : Measure L) (w : L → ℝ) :
    holleyTiltedMeasure μ w =
      (μ Set.univ * (∫⁻ x, ENNReal.ofReal (w x) ∂μ)⁻¹) •
        μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by rfl

/-- Total-mass preservation `holleyTiltedMeasure μ w Set.univ = μ Set.univ` when the normalizing
partition function `∫⁻ x, ENNReal.ofReal (w x) ∂μ` is strictly positive and finite. -/
theorem holleyTiltedMeasure_univ {L : Type*} [MeasurableSpace L] (μ : Measure L) {w : L → ℝ}
    (hZ_pos : 0 < ∫⁻ x, ENNReal.ofReal (w x) ∂μ)
    (hZ_fin : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ ∞) :
    holleyTiltedMeasure μ w Set.univ = μ Set.univ := by
  rw [holleyTiltedMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, smul_eq_mul, mul_assoc, ENNReal.inv_mul_cancel hZ_pos.ne' hZ_fin, mul_one]

/-- When `μ` is a probability measure and `∫⁻ x, ENNReal.ofReal (w x) ∂μ` is positive and finite,
`holleyTiltedMeasure μ w` is a probability measure. -/
theorem isProbabilityMeasure_holleyTiltedMeasure {L : Type*} [MeasurableSpace L]
    (μ : Measure L) [IsProbabilityMeasure μ] {w : L → ℝ}
    (hZ_pos : 0 < ∫⁻ x, ENNReal.ofReal (w x) ∂μ)
    (hZ_fin : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ ∞) :
    IsProbabilityMeasure (holleyTiltedMeasure μ w) :=
  ⟨(holleyTiltedMeasure_univ μ hZ_pos hZ_fin).trans measure_univ⟩

/-- Singleton weight formula for `holleyTiltedMeasure` in `ℝ≥0∞` on a measurable singleton space. -/
theorem holleyTiltedMeasure_singleton {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]
    (μ : Measure L) (w : L → ℝ) (x : L) :
    holleyTiltedMeasure μ w {x} =
      (μ Set.univ * (∫⁻ z, ENNReal.ofReal (w z) ∂μ)⁻¹) * (ENNReal.ofReal (w x) * μ {x}) := by
  rw [holleyTiltedMeasure_def, smul_apply,
    withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, smul_eq_mul]

/-- Tilting a probability measure `μ` by the real indicator `U.indicator 1` of a measurable event
`U` coincides with the conditional probability measure `μ[|U]`. -/
theorem holleyTiltedMeasure_indicator_eq_cond {L : Type*} [MeasurableSpace L]
    (μ : Measure L) [IsProbabilityMeasure μ] {U : Set L} (hU : MeasurableSet U) :
    holleyTiltedMeasure μ (U.indicator 1) = μ[|U] := by
  have hfun : (fun x : L ↦ ENNReal.ofReal (U.indicator (1 : L → ℝ) x)) = U.indicator 1 := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [holleyTiltedMeasure_def, hfun, lintegral_indicator_one hU, withDensity_indicator_one hU,
    measure_univ, one_mul, cond]

section FintypeTilting

private lemma lintegral_ofReal_eq_ofReal_sum {L : Type*} [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (μ : Measure L) [IsFiniteMeasure μ] {w : L → ℝ} (hw₀ : 0 ≤ w) :
    ∫⁻ z, ENNReal.ofReal (w z) ∂μ = ENNReal.ofReal (∑ z : L, w z * μ.real {z}) := by
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun z _ ↦
    mul_nonneg (hw₀ z) measureReal_nonneg]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [ENNReal.ofReal_mul (hw₀ z), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Real singleton weight formula for `holleyTiltedMeasure μ w` on a finite discrete space. -/
theorem holleyTiltedMeasure_real_singleton {L : Type*} [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (μ : Measure L) [IsFiniteMeasure μ] {w : L → ℝ}
    (hw₀ : 0 ≤ w) (hZ : 0 < ∑ z : L, w z * μ.real {z}) (x : L) :
    (holleyTiltedMeasure μ w).real {x} =
      (μ.real Set.univ / ∑ z : L, w z * μ.real {z}) * (w x * μ.real {x}) := by
  have hZ_enn := lintegral_ofReal_eq_ofReal_sum μ hw₀
  rw [measureReal_def, holleyTiltedMeasure_singleton, hZ_enn,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ x),
    ← measureReal_def, ← measureReal_def, div_eq_mul_inv]

/-- **Holley dominance of normalized monotone tilts (`Fintype` form).** If `μ` is a finite
log-supermodular measure on a finite distributive lattice `L`, `w : L → ℝ` is nonnegative and
monotone, and `0 < ∑ z, w z * μ.real {z}`, then `IsHolleyOrdered μ (holleyTiltedMeasure μ w)`. -/
theorem IsLogSupermodularMeasure.isHolleyOrdered_holleyTiltedMeasure {L : Type*}
    [DistribLattice L] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure L} [IsFiniteMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {w : L → ℝ} (hw₀ : 0 ≤ w) (hw : Monotone w) (hZ : 0 < ∑ z : L, w z * μ.real {z}) :
    IsHolleyOrdered μ (holleyTiltedMeasure μ w) := by
  have hZ_enn := lintegral_ofReal_eq_ofReal_sum μ hw₀
  have hZ_pos : 0 < ∫⁻ z, ENNReal.ofReal (w z) ∂μ := by
    rw [hZ_enn]; exact ENNReal.ofReal_pos.2 hZ
  have hZ_fin : ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≠ ∞ := by
    rw [hZ_enn]; exact ENNReal.ofReal_ne_top
  refine ⟨(holleyTiltedMeasure_univ μ hZ_pos hZ_fin).symm, fun x y ↦ ?_⟩
  rw [holleyTiltedMeasure_singleton, holleyTiltedMeasure_singleton]
  set c : ℝ≥0∞ := μ Set.univ * (∫⁻ z, ENNReal.ofReal (w z) ∂μ)⁻¹
  calc μ {x} * (c * (ENNReal.ofReal (w y) * μ {y}))
      = c * (ENNReal.ofReal (w y) * (μ {x} * μ {y})) := by ring
    _ ≤ c * (ENNReal.ofReal (w (x ⊔ y)) * (μ {x ⊓ y} * μ {x ⊔ y})) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (hw le_sup_right)) (hμ x y)) c
    _ = μ {x ⊓ y} * (c * (ENNReal.ofReal (w (x ⊔ y)) * μ {x ⊔ y})) := by ring

/-- Normalized tilting by a nonnegative log-supermodular weight `w`
(`w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)`) preserves `IsLogSupermodularMeasure`. -/
theorem IsLogSupermodularMeasure.isLogSupermodularMeasure_holleyTiltedMeasure_of_mul_le
    {L : Type*} [Lattice L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure L} (hμ : IsLogSupermodularMeasure μ) {w : L → ℝ} (hw₀ : 0 ≤ w)
    (hw_lsm : ∀ x y : L, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) :
    IsLogSupermodularMeasure (holleyTiltedMeasure μ w) := fun x y ↦ by
  rw [holleyTiltedMeasure_singleton, holleyTiltedMeasure_singleton,
    holleyTiltedMeasure_singleton, holleyTiltedMeasure_singleton]
  set c : ℝ≥0∞ := μ Set.univ * (∫⁻ z, ENNReal.ofReal (w z) ∂μ)⁻¹
  have hw_enn : ENNReal.ofReal (w x) * ENNReal.ofReal (w y) ≤
      ENNReal.ofReal (w (x ⊓ y)) * ENNReal.ofReal (w (x ⊔ y)) := by
    rw [← ENNReal.ofReal_mul (hw₀ x), ← ENNReal.ofReal_mul (hw₀ (x ⊓ y))]
    exact ENNReal.ofReal_le_ofReal (hw_lsm x y)
  calc (c * (ENNReal.ofReal (w x) * μ {x})) * (c * (ENNReal.ofReal (w y) * μ {y}))
      = (c * c) * ((ENNReal.ofReal (w x) * ENNReal.ofReal (w y)) * (μ {x} * μ {y})) := by ring
    _ ≤ (c * c) * ((ENNReal.ofReal (w (x ⊓ y)) * ENNReal.ofReal (w (x ⊔ y))) *
          (μ {x ⊓ y} * μ {x ⊔ y})) :=
        mul_le_mul_right (mul_le_mul' hw_enn (hμ x y)) _
    _ = (c * (ENNReal.ofReal (w (x ⊓ y)) * μ {x ⊓ y})) *
          (c * (ENNReal.ofReal (w (x ⊔ y)) * μ {x ⊔ y})) := by ring

/-- Monotone coupling existence between a finite log-supermodular measure `μ` and its normalized
monotone tilt `holleyTiltedMeasure μ w` (`Fintype` form). -/
theorem IsLogSupermodularMeasure.exists_isMonotoneCoupling_holleyTiltedMeasure {L : Type*}
    [DistribLattice L] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure L} [IsFiniteMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {w : L → ℝ} (hw₀ : 0 ≤ w) (hw : Monotone w) (hZ : 0 < ∑ z : L, w z * μ.real {z}) :
    ∃ π : Measure (L × L), IsMonotoneCoupling π μ (holleyTiltedMeasure μ w) :=
  (hμ.isHolleyOrdered_holleyTiltedMeasure hw₀ hw hZ).exists_isMonotoneCoupling

end FintypeTilting

section FiniteTiltingAndCond

variable {L : Type*} [DistribLattice L] [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **Holley dominance of normalized monotone tilts (`Finite` integral form).** If `μ` is a finite
log-supermodular measure on `L`, `0 ≤ w`, `Monotone w`, and `0 < ∫ x, w x ∂μ`, then
`IsHolleyOrdered μ (holleyTiltedMeasure μ w)`. -/
theorem IsLogSupermodularMeasure.isHolleyOrdered_holleyTiltedMeasure_of_integral_pos
    {μ : Measure L} [IsFiniteMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {w : L → ℝ} (hw₀ : 0 ≤ w) (hw : Monotone w) (hZ : 0 < ∫ x, w x ∂μ) :
    IsHolleyOrdered μ (holleyTiltedMeasure μ w) := by
  let _ : Fintype L := Fintype.ofFinite L
  have hZ' : 0 < ∑ z : L, w z * μ.real {z} := by
    rw [integral_fintype Integrable.of_finite] at hZ
    simpa only [smul_eq_mul, mul_comm (μ.real _)] using hZ
  exact hμ.isHolleyOrdered_holleyTiltedMeasure hw₀ hw hZ'

/-- Monotone coupling existence between a finite log-supermodular measure `μ` and its normalized
monotone tilt `holleyTiltedMeasure μ w` (`Finite` integral form). -/
theorem IsLogSupermodularMeasure.exists_isMonotoneCoupling_holleyTiltedMeasure_of_integral_pos
    {μ : Measure L} [IsFiniteMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {w : L → ℝ} (hw₀ : 0 ≤ w) (hw : Monotone w) (hZ : 0 < ∫ x, w x ∂μ) :
    ∃ π : Measure (L × L), IsMonotoneCoupling π μ (holleyTiltedMeasure μ w) :=
  (hμ.isHolleyOrdered_holleyTiltedMeasure_of_integral_pos hw₀ hw hZ).exists_isMonotoneCoupling

/-- **Holley dominance under upper-set conditioning.** Conditioning a log-supermodular probability
measure `μ` on an upper set `U` of nonzero probability (`μ U ≠ 0`) yields a conditional law `μ[|U]`
satisfying `IsHolleyOrdered μ (μ[|U])`. -/
theorem IsLogSupermodularMeasure.isHolleyOrdered_cond {μ : Measure L} [IsProbabilityMeasure μ]
    (hμ : IsLogSupermodularMeasure μ) {U : Set L} (hU_upper : IsUpperSet U) (hU_pos : μ U ≠ 0) :
    IsHolleyOrdered μ (μ[|U]) := by
  have hU_meas : MeasurableSet U := MeasurableSet.of_discrete
  rw [← holleyTiltedMeasure_indicator_eq_cond μ hU_meas]
  have hw₀ : 0 ≤ U.indicator (1 : L → ℝ) := fun x ↦ by
    by_cases hx : x ∈ U <;> simp [hx]
  have hw_mono : Monotone (U.indicator (1 : L → ℝ)) := fun x y hxy ↦ by
    by_cases hx : x ∈ U
    · simp [hx, hU_upper hxy hx]
    · by_cases hy : y ∈ U <;> simp [hx, hy]
  have hZ : 0 < ∫ x, U.indicator (1 : L → ℝ) x ∂μ := by
    rw [integral_indicator_one hU_meas, measureReal_def]
    exact ENNReal.toReal_pos hU_pos (measure_ne_top μ U)
  exact hμ.isHolleyOrdered_holleyTiltedMeasure_of_integral_pos hw₀ hw_mono hZ

/-- **Monotone coupling under upper-set conditioning.** Conditioning a log-supermodular probability
measure `μ` on an upper set `U` with `μ U ≠ 0` admits a monotone coupling `π` above `μ`. -/
theorem IsLogSupermodularMeasure.exists_isMonotoneCoupling_cond {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {U : Set L} (hU_upper : IsUpperSet U) (hU_pos : μ U ≠ 0) :
    ∃ π : Measure (L × L), IsMonotoneCoupling π μ (μ[|U]) :=
  (hμ.isHolleyOrdered_cond hU_upper hU_pos).exists_isMonotoneCoupling

end FiniteTiltingAndCond

/-- Conditioning a log-supermodular measure `μ` on a lattice filter (`IsUpperSet U` and
`InfClosed U`) preserves `IsLogSupermodularMeasure`. -/
theorem IsLogSupermodularMeasure.isLogSupermodularMeasure_cond_of_infClosed
    {L : Type*} [Lattice L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure L} (hμ : IsLogSupermodularMeasure μ) {U : Set L} (hU_upper : IsUpperSet U)
    (hU_inf : InfClosed U) :
    IsLogSupermodularMeasure (μ[|U]) := fun x y ↦ by
  rw [cond_apply' (measurableSet_singleton x), cond_apply' (measurableSet_singleton y),
    cond_apply' (measurableSet_singleton (x ⊓ y)), cond_apply' (measurableSet_singleton (x ⊔ y))]
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · have hinf : x ⊓ y ∈ U := hU_inf hx hy
      have hsup : x ⊔ y ∈ U := hU_upper le_sup_left hx
      rw [inter_eq_right.2 (singleton_subset_iff.2 hx),
        inter_eq_right.2 (singleton_subset_iff.2 hy),
        inter_eq_right.2 (singleton_subset_iff.2 hinf),
        inter_eq_right.2 (singleton_subset_iff.2 hsup)]
      calc ((μ U)⁻¹ * μ {x}) * ((μ U)⁻¹ * μ {y})
          = ((μ U)⁻¹ * (μ U)⁻¹) * (μ {x} * μ {y}) := by ring
        _ ≤ ((μ U)⁻¹ * (μ U)⁻¹) * (μ {x ⊓ y} * μ {x ⊔ y}) := mul_le_mul_right (hμ x y) _
        _ = ((μ U)⁻¹ * μ {x ⊓ y}) * ((μ U)⁻¹ * μ {x ⊔ y}) := by ring
    · have h2 : U ∩ {y} = ∅ := by ext z; simp [hy]
      rw [h2, measure_empty, mul_zero, mul_zero]
      exact zero_le
  · have h1 : U ∩ {x} = ∅ := by ext z; simp [hx]
    rw [h1, measure_empty, mul_zero, zero_mul]
    exact zero_le

end MonotoneTilting

/-! ### Signed FKG Covariance Inequality and Positive Association -/

section FKGPositiveAssociation

variable {L : Type*} [DistribLattice L] [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **Signed FKG expectation inequality.** On a finite distributive lattice `L` with measurable
singletons, for any finite log-supermodular measure `μ` and any two (not necessarily nonnegative)
monotone functions `f, g : L → ℝ`,
`(∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ`. -/
theorem IsLogSupermodularMeasure.integral_mul_integral_le {μ : Measure L} [IsFiniteMeasure μ]
    (hμ : IsLogSupermodularMeasure μ) {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ μ.real Set.univ * ∫ x, f x * g x ∂μ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  rcases isEmpty_or_nonempty L with hE | hNE
  · rw [integral_of_isEmpty, integral_of_isEmpty, integral_of_isEmpty]
    simp
  · obtain ⟨x₀, _, hx₀_min⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    obtain ⟨y₀, _, hy₀_min⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
    set a : ℝ := f x₀
    set b : ℝ := g y₀
    let f₀ : L → ℝ := fun x ↦ f x - a
    let g₀ : L → ℝ := fun x ↦ g x - b
    have hf₀_nn : 0 ≤ f₀ := fun x ↦ sub_nonneg.2 (hx₀_min x (Finset.mem_univ x))
    have hg₀_nn : 0 ≤ g₀ := fun x ↦ sub_nonneg.2 (hy₀_min x (Finset.mem_univ x))
    have hf₀_mono : Monotone f₀ := fun _ _ hxy ↦ sub_le_sub_right (hf hxy) a
    have hg₀_mono : Monotone g₀ := fun _ _ hxy ↦ sub_le_sub_right (hg hxy) b
    have hp_nn : 0 ≤ fun x : L ↦ μ.real {x} := fun _ ↦ measureReal_nonneg
    have hp_lsm := (isLogSupermodularMeasure_iff_measureReal (μ := μ)).1 hμ
    have hfkg := fkg f₀ g₀ (fun x ↦ μ.real {x}) hp_nn hf₀_nn hg₀_nn hf₀_mono hg₀_mono hp_lsm
    have hsum_univ : (∑ x : L, μ.real {x}) = μ.real Set.univ :=
      sum_measureReal_singleton_eq_univ μ
    have h_int_f₀ : (∑ x : L, μ.real {x} * f₀ x) = (∫ x, f x ∂μ) - a * μ.real Set.univ := by
      rw [integral_fintype Integrable.of_finite, ← hsum_univ, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [f₀]; ring
    have h_int_g₀ : (∑ x : L, μ.real {x} * g₀ x) = (∫ x, g x ∂μ) - b * μ.real Set.univ := by
      rw [integral_fintype Integrable.of_finite, ← hsum_univ, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g₀]; ring
    have h_int_fg₀ : (∑ x : L, μ.real {x} * (f₀ x * g₀ x)) =
        (∫ x, f x * g x ∂μ) - b * (∫ x, f x ∂μ) - a * (∫ x, g x ∂μ) +
          a * b * μ.real Set.univ := by
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
        integral_fintype Integrable.of_finite, ← hsum_univ]
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [f₀, g₀]; ring
    rw [hsum_univ, h_int_f₀, h_int_g₀, h_int_fg₀] at hfkg
    linarith

/-- **Signed FKG covariance inequality for monotone pairs.** Under a log-supermodular probability
measure `μ` on a finite discrete distributive lattice `L`, `0 ≤ cov[f, g; μ]` for all monotone
functions `f, g : L → ℝ`. -/
theorem IsLogSupermodularMeasure.covariance_nonneg_of_monotone {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ cov[f, g; μ] := by
  have _ : DiscreteMeasurableSpace L := ⟨fun _ ↦ MeasurableSet.of_discrete⟩
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  have hle := hμ.integral_mul_integral_le hf hg
  rw [probReal_univ, one_mul] at hle
  exact sub_nonneg.2 hle

/-- **Signed FKG covariance inequality for antitone pairs.** Under a log-supermodular probability
measure `μ` on `L`, `0 ≤ cov[f, g; μ]` for all antitone functions `f, g : L → ℝ`. -/
theorem IsLogSupermodularMeasure.covariance_nonneg_of_antitone {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {f g : L → ℝ} (hf : Antitone f) (hg : Antitone g) :
    0 ≤ cov[f, g; μ] := by
  have h := hμ.covariance_nonneg_of_monotone hf.neg hg.neg
  change 0 ≤ cov[-f, -g; μ] at h
  rwa [covariance_neg_left, covariance_neg_right, neg_neg] at h

/-- **Signed FKG covariance inequality for monotone–antitone pairs.** Under a log-supermodular
probability measure `μ` on `L`, `cov[f, h; μ] ≤ 0` for every monotone `f : L → ℝ` and antitone
`h : L → ℝ`. -/
theorem IsLogSupermodularMeasure.covariance_nonpos_of_monotone_antitone {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {f h : L → ℝ} (hf : Monotone f) (hh : Antitone h) :
    cov[f, h; μ] ≤ 0 := by
  have hneg := hμ.covariance_nonneg_of_monotone hf hh.neg
  change 0 ≤ cov[f, -h; μ] at hneg
  rw [covariance_neg_right] at hneg
  linarith

/-- **Signed FKG covariance inequality for antitone–monotone pairs.** Under a log-supermodular
probability measure `μ` on `L`, `cov[h, f; μ] ≤ 0` for every antitone `h : L → ℝ` and monotone
`f : L → ℝ`. -/
theorem IsLogSupermodularMeasure.covariance_nonpos_of_antitone_monotone {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {h f : L → ℝ} (hh : Antitone h) (hf : Monotone f) :
    cov[h, f; μ] ≤ 0 := by
  rw [covariance_comm]
  exact hμ.covariance_nonpos_of_monotone_antitone hf hh

/-- Direct coordinatewise-monotone composition covariance inequality on a finite distributive
lattice (requiring no Borel measurability assumption on `Φ` or `Ψ`). -/
theorem IsLogSupermodularMeasure.covariance_comp_monotone_nonneg {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : IsLogSupermodularMeasure μ)
    {I : Type*} {X : I → L → ℝ} (hX : ∀ i, Monotone (X i))
    {n : ℕ} (τ : Fin n → I) {Φ Ψ : (Fin n → ℝ) → ℝ} (hΦ : Monotone Φ) (hΨ : Monotone Ψ) :
    0 ≤ cov[fun x ↦ Φ (fun k ↦ X (τ k) x), fun x ↦ Ψ (fun k ↦ X (τ k) x); μ] :=
  hμ.covariance_nonneg_of_monotone
    (fun _ _ hxy ↦ hΦ fun k ↦ hX (τ k) hxy)
    (fun _ _ hxy ↦ hΨ fun k ↦ hX (τ k) hxy)

/-- **FKG positive association theorem.** Under any log-supermodular probability measure `μ` on a
finite discrete distributive lattice `L`, every indexed family `X : I → L → ℝ` of monotone
observables is positively associated (`ProbabilityTheory.IsPosAssociated X μ`). -/
theorem IsLogSupermodularMeasure.isPosAssociated {μ : Measure L} [IsProbabilityMeasure μ]
    (hμ : IsLogSupermodularMeasure μ) {I : Type*} {X : I → L → ℝ}
    (hX : ∀ i, Monotone (X i)) :
    IsPosAssociated X μ :=
  isPosAssociated_iff.2 fun _ τ _ _ hΦ hΨ _ _ _ _ ↦
    hμ.covariance_comp_monotone_nonneg hX τ hΦ hΨ

end FKGPositiveAssociation

/-! ### Ferromagnetic and Antiferromagnetic Separating Laws on `Bool × Bool` -/

section BoolPairWitnesses

/-- The **ferromagnetic law** on `Bool × Bool` assigning weight `1/3` to `(false, false)` and
`(true, true)` and `1/6` to `(false, true)` and `(true, false)`. -/
noncomputable def ferromagneticBoolPairMeasure : Measure (Bool × Bool) :=
  (3⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
    (6⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (6⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac (true, true)

/-- Definitional unfolding of `ferromagneticBoolPairMeasure`. -/
theorem ferromagneticBoolPairMeasure_def :
    ferromagneticBoolPairMeasure =
      (3⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
        (6⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
        (6⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) := by rfl

/-- The **antiferromagnetic law** on `Bool × Bool` assigning weight `1/6` to `(false, false)` and
`(true, true)` and `1/3` to `(false, true)` and `(true, false)`. -/
noncomputable def antiferromagneticBoolPairMeasure : Measure (Bool × Bool) :=
  (6⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
    (6⁻¹ : ℝ≥0∞) • Measure.dirac (true, true)

/-- Definitional unfolding of `antiferromagneticBoolPairMeasure`. -/
theorem antiferromagneticBoolPairMeasure_def :
    antiferromagneticBoolPairMeasure =
      (6⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
        (6⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) := by rfl

private lemma ennreal_third_add_sixths_eq_one :
    (3⁻¹ : ℝ≥0∞) + 6⁻¹ + 6⁻¹ + 3⁻¹ = 1 := by
  rw [← ENNReal.toReal_eq_one_iff]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private lemma ennreal_sixth_add_thirds_eq_one :
    (6⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ + 6⁻¹ = 1 := by
  rw [← ENNReal.toReal_eq_one_iff]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- `ferromagneticBoolPairMeasure` is a probability measure on `Bool × Bool`. -/
scoped instance instIsProbabilityMeasureFerromagneticBoolPairMeasure :
    IsProbabilityMeasure ferromagneticBoolPairMeasure := ⟨by
  simpa [ferromagneticBoolPairMeasure_def] using ennreal_third_add_sixths_eq_one⟩

/-- `antiferromagneticBoolPairMeasure` is a probability measure on `Bool × Bool`. -/
scoped instance instIsProbabilityMeasureAntiferromagneticBoolPairMeasure :
    IsProbabilityMeasure antiferromagneticBoolPairMeasure := ⟨by
  simpa [antiferromagneticBoolPairMeasure_def] using ennreal_sixth_add_thirds_eq_one⟩

private lemma ferromagnetic_real_singleton (p : Bool × Bool) :
    ferromagneticBoolPairMeasure.real {p} =
      if p.1 = p.2 then (1 / 3 : ℝ) else (1 / 6 : ℝ) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [ferromagneticBoolPairMeasure_def, measureReal_def]

private lemma antiferromagnetic_real_singleton (p : Bool × Bool) :
    antiferromagneticBoolPairMeasure.real {p} =
      if p.1 = p.2 then (1 / 6 : ℝ) else (1 / 3 : ℝ) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [antiferromagneticBoolPairMeasure_def, measureReal_def]

/-- Under `ferromagneticBoolPairMeasure`, the coordinate projections `Prod.fst` and `Prod.snd` are
not independent (`1/3 ≠ (1/2) * (1/2)`). -/
theorem not_indepFun_fst_snd_ferromagneticBoolPairMeasure :
    ¬ IndepFun Prod.fst Prod.snd ferromagneticBoolPairMeasure := by
  intro hind
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  have h1 : (Prod.fst ⁻¹' ({true} : Set Bool) ∩ Prod.snd ⁻¹' ({true} : Set Bool)) =
      ({(true, true)} : Set (Bool × Bool)) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have h2 : Prod.fst ⁻¹' ({true} : Set Bool) =
      ({(true, false)} : Set (Bool × Bool)) ∪ {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have h3 : Prod.snd ⁻¹' ({true} : Set Bool) =
      ({(false, true)} : Set (Bool × Bool)) ∪ {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [h1, h2, h3, measure_union (by simp) (measurableSet_singleton _),
    measure_union (by simp) (measurableSet_singleton _)] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  simp only [← measureReal_def, ferromagnetic_real_singleton] at hr
  norm_num at hr

/-- `ferromagneticBoolPairMeasure` is log-supermodular on the distributive lattice `Bool × Bool`. -/
theorem isLogSupermodularMeasure_ferromagneticBoolPairMeasure :
    IsLogSupermodularMeasure ferromagneticBoolPairMeasure := by
  rw [isLogSupermodularMeasure_iff_measureReal]
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, ferromagnetic_real_singleton] <;> norm_num

/-- The `{0, 1}`-valued coordinate projections on `Bool × Bool` are positively associated under
`ferromagneticBoolPairMeasure`. -/
theorem isPosAssociated_ferromagneticBoolPairMeasure :
    IsPosAssociated
      (fun b : Bool ↦ fun p : Bool × Bool ↦ if (if b then p.2 else p.1) then (1 : ℝ) else 0)
      ferromagneticBoolPairMeasure := by
  refine isLogSupermodularMeasure_ferromagneticBoolPairMeasure.isPosAssociated fun b ↦ ?_
  have hbit : Monotone (fun x : Bool ↦ if x then (1 : ℝ) else 0) := by
    intro x y hxy
    cases x <;> cases y
    · exact le_rfl
    · simp
    · exact absurd hxy (by decide)
    · exact le_rfl
  cases b
  · exact fun _ _ hxy ↦ hbit hxy.1
  · exact fun _ _ hxy ↦ hbit hxy.2

/-- `antiferromagneticBoolPairMeasure` is **not** log-supermodular on `Bool × Bool`
(`(1/3) * (1/3) > (1/6) * (1/6)` at `((false, true), (true, false))`). -/
theorem not_isLogSupermodularMeasure_antiferromagneticBoolPairMeasure :
    ¬ IsLogSupermodularMeasure antiferromagneticBoolPairMeasure := by
  rw [isLogSupermodularMeasure_iff_measureReal]
  intro h
  have hbad := h (false, true) (true, false)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, antiferromagnetic_real_singleton] at hbad
  norm_num at hbad

/-- Exact negative covariance `-1 / 12` between the `{0, 1}` coordinate indicators under
`antiferromagneticBoolPairMeasure`. -/
theorem covariance_antiferromagneticBoolPairMeasure :
    cov[fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else 0,
        fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0;
        antiferromagneticBoolPairMeasure] = -1 / 12 := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Pi.mul_apply, smul_eq_mul,
    antiferromagnetic_real_singleton]
  norm_num

/-- Strict negative covariance of coordinate indicators under `antiferromagneticBoolPairMeasure`. -/
theorem covariance_antiferromagneticBoolPairMeasure_lt_zero :
    cov[fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else 0,
        fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else 0;
        antiferromagneticBoolPairMeasure] < 0 := by
  rw [covariance_antiferromagneticBoolPairMeasure]
  norm_num

/-- The `{0, 1}`-valued coordinate projections on `Bool × Bool` fail positive association under
`antiferromagneticBoolPairMeasure`. -/
theorem not_isPosAssociated_antiferromagneticBoolPairMeasure :
    ¬ IsPosAssociated
      (fun b : Bool ↦ fun p : Bool × Bool ↦ if (if b then p.2 else p.1) then (1 : ℝ) else 0)
      antiferromagneticBoolPairMeasure := by
  refine not_isPosAssociated_of_covariance_lt_zero (i := false) (j := true)
    MemLp.of_discrete MemLp.of_discrete ?_
  simpa using covariance_antiferromagneticBoolPairMeasure_lt_zero

end BoolPairWitnesses

/-! ### Nontrivial Satisfaction and Refutation Witnesses -/

section NontrivialWitnesses

private lemma exists_lt_of_nontrivial_lattice {L : Type*} [Lattice L] [Nontrivial L] :
    ∃ a b : L, a < b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  by_cases hle : x ≤ y
  · exact ⟨x, y, lt_of_le_of_ne hle hxy⟩
  · exact ⟨x ⊓ y, x, lt_of_le_of_ne inf_le_left fun heq ↦ hle (inf_eq_left.1 heq)⟩

private lemma dirac_ne_dirac_of_ne_lattice {L : Type*} [MeasurableSpace L]
    [DiscreteMeasurableSpace L] {a b : L} (hab : a ≠ b) :
    (Measure.dirac a : Measure L) ≠ Measure.dirac b := fun h_eq ↦ by
  have h_eval := congrArg (fun m : Measure L ↦ m {b}) h_eq
  simp [hab] at h_eval

/-- On any nontrivial discrete measurable lattice `L`, there exist distinct probability measures
satisfying `IsHolleyOrdered μ ν`. -/
theorem exists_ne_isHolleyOrdered {L : Type*} [Lattice L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] :
    ∃ μ ν : Measure L,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧ IsHolleyOrdered μ ν := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial_lattice (L := L)
  exact ⟨Measure.dirac a, Measure.dirac b, inferInstance, inferInstance,
    dirac_ne_dirac_of_ne_lattice hab.ne, isHolleyOrdered_dirac_of_le hab.le⟩

/-- On any nontrivial discrete measurable lattice `L`, there exist probability measures failing
`IsHolleyOrdered μ ν`. -/
theorem exists_not_isHolleyOrdered {L : Type*} [Lattice L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] :
    ∃ μ ν : Measure L,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ¬ IsHolleyOrdered μ ν := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial_lattice (L := L)
  refine ⟨Measure.dirac b, Measure.dirac a, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hle := h.singleton_mul_le b a
  rw [inf_eq_right.2 hab.le, sup_eq_left.2 hab.le] at hle
  simp [hab.ne'] at hle

/-- Non-degenerate satisfaction witness for `IsLogSupermodularMeasure` on any nontrivial discrete
measurable lattice `L`: there exists a non-Dirac probability measure that is log-supermodular. -/
theorem exists_isLogSupermodularMeasure {L : Type*} [Lattice L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] :
    ∃ μ : Measure L,
      IsProbabilityMeasure μ ∧ (∀ z : L, μ ≠ Measure.dirac z) ∧ IsLogSupermodularMeasure μ := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial_lattice (L := L)
  let μ : Measure L := (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b
  have hmass : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  refine ⟨μ, ⟨by simpa [μ] using hmass⟩, fun z hz ↦ ?_, fun x y ↦ ?_⟩
  · have h_eval := congrArg (fun m : Measure L ↦ m {a}) hz
    have hμa : μ {a} = 2⁻¹ := by simp [μ, hab.ne']
    rw [hμa] at h_eval
    by_cases hza : z = a
    · subst hza
      simp only [Measure.dirac_apply, mem_singleton_iff, indicator_of_mem, Pi.one_apply] at h_eval
      have hr := congrArg ENNReal.toReal h_eval
      norm_num at hr
    · simp only [Measure.dirac_apply, mem_singleton_iff, hza, not_false_eq_true,
        indicator_of_notMem] at h_eval
      have hr := congrArg ENNReal.toReal h_eval
      norm_num at hr
  · by_cases hx : x = a ∨ x = b
    · by_cases hy : y = a ∨ y = b
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp
        · rw [inf_eq_left.2 hab.le, sup_eq_right.2 hab.le]
        · rw [inf_eq_right.2 hab.le, sup_eq_left.2 hab.le, mul_comm]
        · simp
      · push Not at hy
        have hy0 : μ {y} = 0 := by simp [μ, hy.1.symm, hy.2.symm]
        rw [hy0, mul_zero]
        exact zero_le
    · push Not at hx
      have hx0 : μ {x} = 0 := by simp [μ, hx.1.symm, hx.2.symm]
      rw [hx0, zero_mul]
      exact zero_le

/-- Non-tautology witness for `IsLogSupermodularMeasure`: for any nontrivial discrete lattice `L`,
there exists a probability measure on `L × L` that is not log-supermodular. -/
theorem exists_not_isLogSupermodularMeasure {L : Type*} [Lattice L] [Nontrivial L]
    [MeasurableSpace L] [DiscreteMeasurableSpace L] :
    ∃ μ : Measure (L × L), IsProbabilityMeasure μ ∧ ¬ IsLogSupermodularMeasure μ := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial_lattice (L := L)
  let μ : Measure (L × L) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (a, b) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (b, a)
  have hmass : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  refine ⟨μ, ⟨by simpa [μ] using hmass⟩, fun hlsm ↦ ?_⟩
  have hbad := hlsm (a, b) (b, a)
  rw [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hab.le, inf_eq_right.2 hab.le,
    sup_eq_right.2 hab.le, sup_eq_left.2 hab.le] at hbad
  have hab_ne : (a, b) ≠ (a, a) := fun h ↦ hab.ne' (Prod.mk.inj h).2
  have hba_ne : (b, a) ≠ (a, a) := fun h ↦ hab.ne' (Prod.mk.inj h).1
  have hab_ba : (a, b) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
  have h0 : μ {(a, a)} = 0 := by simp [μ, hab_ne, hba_ne]
  have h1 : μ {(a, b)} = 2⁻¹ := by simp [μ, hab_ba.symm]
  have h2 : μ {(b, a)} = 2⁻¹ := by simp [μ, hab_ba]
  rw [h0, h1, h2, zero_mul] at hbad
  have hr := ENNReal.toReal_mono ENNReal.zero_ne_top hbad
  rw [ENNReal.toReal_zero, ENNReal.toReal_mul] at hr
  norm_num at hr

end NontrivialWitnesses

end ProbabilityTheory
