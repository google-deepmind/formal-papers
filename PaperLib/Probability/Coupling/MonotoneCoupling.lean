module

public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# Monotone Couplings, First-Order Stochastic Dominance, and Strassen's Theorem

When a measurable state space carries a preorder `≤`, replacing diagonal concentration
`{(x, x) | x : E}` by almost-everywhere concentration on the order graph
`{(x, y) : E × E | x ≤ y}` replaces total variation coupling by first-order stochastic dominance.
This module develops the measure-theoretic order calculus of monotone couplings, upper-set
stochastic dominance, and stochastically monotone Markov kernels on arbitrary preordered measurable
spaces, establishes general layer-cake expectation inequalities for `ℝ≥0∞`- and `ℝ`-valued monotone
observables, bridges to cumulative distribution functions (`ProbabilityTheory.cdf`) on `ℝ`, and
proves Strassen's monotone coupling theorem on finite preorders via finite Kantorovich duality
(`TauCeti.exists_cost_eq_finiteDualValue`), together with partial-order antisymmetry and
nontrivial separation witnesses.

## Main declarations

* `ProbabilityTheory.IsMonotoneCoupling`: a transport-plan coupling `π` of `μ` and `ν` concentrated
  almost everywhere on `{(x, y) | x ≤ y}`.
* `ProbabilityTheory.IsStochasticallyDominated`: first-order upper-set stochastic dominance
  (`μ Set.univ = ν Set.univ` and `μ U ≤ ν U` for every measurable upper set `U`).
* `ProbabilityTheory.IsStochasticallyMonotoneKernel`: a transition kernel `κ : Kernel E F` mapping
  ordered pairs `x ≤ y` to stochastically dominated laws `IsStochasticallyDominated (κ x) (κ y)`.
* `ProbabilityTheory.isStochasticallyDominated_iff_lowerSet`: lower-set complement duality for
  finite measures (`ν L ≤ μ L` on measurable lower sets `L`).
* `ProbabilityTheory.IsMonotoneCoupling.isStochasticallyDominated`,
  `ProbabilityTheory.isMonotoneCoupling_diagonalCoupling`,
  `ProbabilityTheory.isMonotoneCoupling_diagonalCoupling_of_measurableSet_le`: coupling necessity
  without order-graph measurability hypotheses and diagonal self-couplings.
* `ProbabilityTheory.IsStochasticallyDominated.lintegral_le_of_monotone`,
  `ProbabilityTheory.IsStochasticallyDominated.integral_le_of_monotone`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_lintegral_le`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_integral_le`: layer-cake expectation
  inequalities and expectation characterizations of stochastic dominance.
* `ProbabilityTheory.tfae_isStochasticallyDominated_real`,
  `ProbabilityTheory.isStochasticallyDominated_iff_cdf_le`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_real`: three-way
  equivalence among stochastic dominance, reversed CDF comparison, and monotone coupling on `ℝ`.
* `ProbabilityTheory.IsStochasticallyMonotoneKernel.comp_measure`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.comp`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.pow`: preservation of stochastic dominance and
  closure under composition and natural iterates for stochastically monotone Markov kernels.
* `ProbabilityTheory.exists_transportMatrix_monotone_iff_isStochasticallyDominated`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated`: Strassen's monotone
  coupling theorem on finite preorders via Kantorovich linear-programming duality.
* `ProbabilityTheory.IsStochasticallyDominated.antisymm`: antisymmetry of stochastic dominance on
  finite discrete partial orders via downward well-founded induction on principal filters.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Definitions and Basic Structural API -/

section Defs

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- A measure `π` on `E × E` is a **monotone coupling** of two measures `μ` and `ν` on a
preordered measurable space `E` if `π` is a coupling of `μ` and `ν` (`TauCeti.IsCoupling π μ ν`)
and `z.1 ≤ z.2` holds for `π`-almost every `z : E × E`. -/
def IsMonotoneCoupling (π : Measure (E × E)) (μ ν : Measure E) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2

/-- Definitional unfolding of `IsMonotoneCoupling`. -/
theorem isMonotoneCoupling_def (π : Measure (E × E)) (μ ν : Measure E) :
    IsMonotoneCoupling π μ ν = (TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2) := by rfl

/-- Defining characterization of `IsMonotoneCoupling`. -/
@[simp, grind =]
theorem isMonotoneCoupling_iff {π : Measure (E × E)} {μ ν : Measure E} :
    IsMonotoneCoupling π μ ν ↔ TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2 := by rfl

/-- Every monotone coupling of `μ` and `ν` is a coupling of `μ` and `ν`. -/
theorem IsMonotoneCoupling.isCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMonotoneCoupling π μ ν) : TauCeti.IsCoupling π μ ν := h.1

/-- Under a monotone coupling `π`, `z.1 ≤ z.2` holds `π`-almost everywhere. -/
theorem IsMonotoneCoupling.ae_le {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMonotoneCoupling π μ ν) : ∀ᵐ z ∂π, z.1 ≤ z.2 := h.2

/-- The zero measure on `E × E` is a monotone coupling of the zero measures on `E`. -/
@[simp high]
theorem isMonotoneCoupling_zero :
    IsMonotoneCoupling (0 : Measure (E × E)) (0 : Measure E) (0 : Measure E) :=
  ⟨isCoupling_zero, by simp⟩

/-- Nonnegative extended-real scaling preserves monotone couplings. -/
protected theorem IsMonotoneCoupling.smul {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMonotoneCoupling π μ ν) (c : ℝ≥0∞) : IsMonotoneCoupling (c • π) (c • μ) (c • ν) := by
  refine ⟨h.isCoupling.smul c, ?_⟩
  rw [ae_iff]
  simp only [smul_apply, smul_eq_mul, mul_eq_zero]
  exact .inr (ae_iff.1 h.ae_le)

/-- Measure addition preserves monotone couplings. -/
protected theorem IsMonotoneCoupling.add {π σ : Measure (E × E)} {μ ν μ' ν' : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hσ : IsMonotoneCoupling σ μ' ν') :
    IsMonotoneCoupling (π + σ) (μ + μ') (ν + ν') :=
  ⟨hπ.isCoupling.add hσ.isCoupling, ae_add_measure_iff.2 ⟨hπ.ae_le, hσ.ae_le⟩⟩

/-- Diagonal pushforward of a monotone coupling along a monotone measurable map remains a monotone
coupling whenever the target order graph is measurable. -/
protected theorem IsMonotoneCoupling.map {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) {g : E → F} (hg_mono : Monotone g) (hg_meas : Measurable g)
    (h_meas : MeasurableSet {z : F × F | z.1 ≤ z.2}) :
    IsMonotoneCoupling (π.map (Prod.map g g)) (μ.map g) (ν.map g) := by
  refine ⟨hπ.isCoupling.map hg_meas hg_meas, ?_⟩
  rw [ae_map_iff (hg_meas.prodMap hg_meas).aemeasurable h_meas]
  filter_upwards [hπ.ae_le] with z hz using hg_mono hz

/-- A measure `μ` on a preordered measurable space `E` is **stochastically dominated** by `ν`
(first-order upper-set stochastic dominance) if `μ Set.univ = ν Set.univ` and `μ U ≤ ν U` for
every measurable upper set `U : Set E`. -/
def IsStochasticallyDominated (μ ν : Measure E) : Prop :=
  μ Set.univ = ν Set.univ ∧ ∀ ⦃U : Set E⦄, MeasurableSet U → IsUpperSet U → μ U ≤ ν U

/-- Definitional unfolding of `IsStochasticallyDominated`. -/
theorem isStochasticallyDominated_def (μ ν : Measure E) :
    IsStochasticallyDominated μ ν =
      (μ Set.univ = ν Set.univ ∧ ∀ ⦃U : Set E⦄, MeasurableSet U → IsUpperSet U → μ U ≤ ν U) := by
  rfl

/-- Defining characterization of `IsStochasticallyDominated`. -/
@[simp, grind =]
theorem isStochasticallyDominated_iff {μ ν : Measure E} :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ ⦃U : Set E⦄, MeasurableSet U → IsUpperSet U → μ U ≤ ν U := by
  rfl

/-- Stochastically ordered measures have equal total mass. -/
theorem IsStochasticallyDominated.measure_univ_eq {μ ν : Measure E}
    (h : IsStochasticallyDominated μ ν) : μ Set.univ = ν Set.univ := h.1

/-- Upper-set monotonicity component of `IsStochasticallyDominated`. -/
theorem IsStochasticallyDominated.measure_upperSet_le {μ ν : Measure E}
    (h : IsStochasticallyDominated μ ν) {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) : μ U ≤ ν U := h.2 hU_meas hU_upper

/-- A measure stochastically dominating a finite measure is finite. -/
theorem IsStochasticallyDominated.isFiniteMeasure_right {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) : IsFiniteMeasure ν :=
  ⟨h.measure_univ_eq ▸ measure_lt_top μ univ⟩

/-- A measure stochastically dominated by a finite measure is finite. -/
theorem IsStochasticallyDominated.isFiniteMeasure_left {μ ν : Measure E} [IsFiniteMeasure ν]
    (h : IsStochasticallyDominated μ ν) : IsFiniteMeasure μ :=
  ⟨h.measure_univ_eq.symm ▸ measure_lt_top ν univ⟩

/-- A measure stochastically dominating a probability measure is a probability measure. -/
theorem IsStochasticallyDominated.isProbabilityMeasure_right {μ ν : Measure E}
    [IsProbabilityMeasure μ] (h : IsStochasticallyDominated μ ν) : IsProbabilityMeasure ν :=
  ⟨h.measure_univ_eq.symm.trans measure_univ⟩

/-- A measure stochastically dominated by a probability measure is a probability measure. -/
theorem IsStochasticallyDominated.isProbabilityMeasure_left {μ ν : Measure E}
    [IsProbabilityMeasure ν] (h : IsStochasticallyDominated μ ν) : IsProbabilityMeasure μ :=
  ⟨h.measure_univ_eq.trans measure_univ⟩

/-- A transition kernel `κ : Kernel E F` between preordered measurable spaces is
**stochastically monotone** if `x ≤ y` implies `IsStochasticallyDominated (κ x) (κ y)`. -/
def IsStochasticallyMonotoneKernel (κ : Kernel E F) : Prop :=
  ∀ ⦃x y : E⦄, x ≤ y → IsStochasticallyDominated (κ x) (κ y)

/-- Definitional unfolding of `IsStochasticallyMonotoneKernel`. -/
theorem isStochasticallyMonotoneKernel_def (κ : Kernel E F) :
    IsStochasticallyMonotoneKernel κ =
      (∀ ⦃x y : E⦄, x ≤ y → IsStochasticallyDominated (κ x) (κ y)) := by rfl

/-- Defining characterization of `IsStochasticallyMonotoneKernel`. -/
@[simp, grind =]
theorem isStochasticallyMonotoneKernel_iff {κ : Kernel E F} :
    IsStochasticallyMonotoneKernel κ ↔
      ∀ ⦃x y : E⦄, x ≤ y → IsStochasticallyDominated (κ x) (κ y) := by rfl

/-- Applying a stochastically monotone kernel to `x ≤ y` produces stochastically ordered laws. -/
theorem IsStochasticallyMonotoneKernel.isStochasticallyDominated {κ : Kernel E F}
    (hκ : IsStochasticallyMonotoneKernel κ) {x y : E} (hxy : x ≤ y) :
    IsStochasticallyDominated (κ x) (κ y) := hκ hxy

/-- For a stochastically monotone kernel `κ` and any measurable upper set `U`, `x ↦ κ x U` is
monotone. -/
theorem IsStochasticallyMonotoneKernel.measure_upperSet_mono {κ : Kernel E F}
    (hκ : IsStochasticallyMonotoneKernel κ) {U : Set F}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) : Monotone fun x ↦ κ x U :=
  fun _ _ hxy ↦ (hκ hxy).measure_upperSet_le hU_meas hU_upper

end Defs

/-! ### Order Calculus, Lower-Set Duality, and Coupling Necessity -/

section OrderCalculus

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- First-order stochastic dominance is reflexive. -/
@[simp high]
protected theorem IsStochasticallyDominated.refl (μ : Measure E) :
    IsStochasticallyDominated μ μ := ⟨rfl, fun _ _ _ ↦ le_rfl⟩

/-- First-order stochastic dominance is transitive. -/
protected theorem IsStochasticallyDominated.trans {μ ν ρ : Measure E}
    (h₁ : IsStochasticallyDominated μ ν) (h₂ : IsStochasticallyDominated ν ρ) :
    IsStochasticallyDominated μ ρ :=
  ⟨h₁.measure_univ_eq.trans h₂.measure_univ_eq,
    fun _ hU hUp ↦ (h₁.measure_upperSet_le hU hUp).trans (h₂.measure_upperSet_le hU hUp)⟩

/-- First-order stochastic dominance is preserved by nonnegative scalar multiplication. -/
protected theorem IsStochasticallyDominated.smul {μ ν : Measure E}
    (h : IsStochasticallyDominated μ ν) (c : ℝ≥0∞) : IsStochasticallyDominated (c • μ) (c • ν) := by
  refine ⟨by simp [h.measure_univ_eq], fun U hU hUp ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_right (h.measure_upperSet_le hU hUp) c

/-- First-order stochastic dominance is preserved by measure addition. -/
protected theorem IsStochasticallyDominated.add {μ₁ ν₁ μ₂ ν₂ : Measure E}
    (h₁ : IsStochasticallyDominated μ₁ ν₁) (h₂ : IsStochasticallyDominated μ₂ ν₂) :
    IsStochasticallyDominated (μ₁ + μ₂) (ν₁ + ν₂) := by
  refine ⟨by simp [h₁.measure_univ_eq, h₂.measure_univ_eq], fun U hU hUp ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply]
  exact add_le_add (h₁.measure_upperSet_le hU hUp) (h₂.measure_upperSet_le hU hUp)

/-- First-order stochastic dominance pushes forward along monotone measurable maps. -/
protected theorem IsStochasticallyDominated.map {μ ν : Measure E}
    (h : IsStochasticallyDominated μ ν) {g : E → F}
    (hg_mono : Monotone g) (hg_meas : Measurable g) :
    IsStochasticallyDominated (μ.map g) (ν.map g) := by
  refine ⟨?_, fun V hV_meas hV_upper ↦ ?_⟩
  · rw [Measure.map_apply hg_meas MeasurableSet.univ,
      Measure.map_apply hg_meas MeasurableSet.univ, preimage_univ, h.measure_univ_eq]
  · rw [Measure.map_apply hg_meas hV_meas, Measure.map_apply hg_meas hV_meas]
    exact h.measure_upperSet_le (hg_meas hV_meas) (hV_upper.preimage hg_mono)

/-- Ordered points `a ≤ b` induce stochastically ordered Dirac measures `δ_a ≼_st δ_b` on any
preordered measurable space. -/
theorem isStochasticallyDominated_dirac_of_le {a b : E} (hab : a ≤ b) :
    IsStochasticallyDominated (Measure.dirac a) (Measure.dirac b) := by
  refine ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [Measure.dirac_apply' a hU_meas, Measure.dirac_apply' b hU_meas]
  by_cases ha : a ∈ U
  · simp [ha, hU_upper hab ha]
  · simp [ha]

/-- The identity Markov kernel is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_id :
    IsStochasticallyMonotoneKernel (Kernel.id : Kernel E E) := fun x y hxy ↦ by
  simpa only [Kernel.id_apply] using isStochasticallyDominated_dirac_of_le hxy

/-- Every constant transition kernel is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_const (μ : Measure F) :
    IsStochasticallyMonotoneKernel (Kernel.const E μ) := fun _ _ _ ↦ by
  simp [Kernel.const_apply]

/-- The deterministic kernel of a monotone measurable map is stochastically monotone. -/
theorem isStochasticallyMonotoneKernel_deterministic {g : E → F}
    (hg_mono : Monotone g) (hg_meas : Measurable g) :
    IsStochasticallyMonotoneKernel (Kernel.deterministic g hg_meas) := fun _ _ hxy ↦ by
  simpa only [Kernel.deterministic_apply] using isStochasticallyDominated_dirac_of_le (hg_mono hxy)

/-- For finite measures, `IsStochasticallyDominated μ ν` reverses inequalities on measurable lower
sets: `ν L ≤ μ L` for every measurable lower set `L`. -/
theorem IsStochasticallyDominated.measure_lowerSet_le {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) {L : Set E}
    (hL_meas : MeasurableSet L) (hL_lower : IsLowerSet L) : ν L ≤ μ L := by
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  have hsum : ν L + μ Lᶜ ≤ μ L + μ Lᶜ :=
    calc ν L + μ Lᶜ ≤ ν L + ν Lᶜ :=
          add_le_add_right (h.measure_upperSet_le hL_meas.compl hL_lower.compl) _
      _ = μ univ := (measure_add_measure_compl hL_meas).trans h.measure_univ_eq.symm
      _ = μ L + μ Lᶜ := (measure_add_measure_compl hL_meas).symm
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ Lᶜ)).1 hsum

/-- **Lower-set duality for stochastic dominance.** When `μ` is finite, `μ` is stochastically
dominated by `ν` if and only if `μ Set.univ = ν Set.univ` and `ν L ≤ μ L` for every measurable
lower set `L`. -/
theorem isStochasticallyDominated_iff_lowerSet {μ ν : Measure E} [IsFiniteMeasure μ] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ ⦃L : Set E⦄, MeasurableSet L → IsLowerSet L → ν L ≤ μ L := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hL hLow ↦ h.measure_lowerSet_le hL hLow⟩, ?_⟩
  rintro ⟨hmass, hlower⟩
  let _ : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine ⟨hmass, fun U hU hUp ↦ ?_⟩
  have hsum : μ U + ν Uᶜ ≤ ν U + ν Uᶜ :=
    calc μ U + ν Uᶜ ≤ μ U + μ Uᶜ := add_le_add_right (hlower hU.compl hUp.compl) _
      _ = ν univ := (measure_add_measure_compl hU).trans hmass
      _ = ν U + ν Uᶜ := (measure_add_measure_compl hU).symm
  exact (ENNReal.add_le_add_iff_right (measure_ne_top ν Uᶜ)).1 hsum

/-- **Coupling necessity for stochastic dominance.** Every monotone coupling `π` of `μ` and `ν` on
an arbitrary preordered measurable space implies `IsStochasticallyDominated μ ν`, without any
measurability assumption on the diagonal or order graph. -/
theorem IsMonotoneCoupling.isStochasticallyDominated {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) : IsStochasticallyDominated μ ν := by
  refine ⟨hπ.isCoupling.measure_univ_eq, fun U hU_meas hU_upper ↦ ?_⟩
  rw [← hπ.isCoupling.measure_prod_univ hU_meas, ← hπ.isCoupling.measure_univ_prod hU_meas]
  refine measure_mono_ae ?_
  filter_upwards [hπ.ae_le] with z hz hzu using ⟨mem_univ z.1, hU_upper hz hzu.1⟩

/-- Whenever the order graph `{(x, y) : E × E | x ≤ y}` is measurable in the product `σ`-algebra,
`μ.diagonalCoupling` is a monotone coupling of `μ` with itself. -/
theorem isMonotoneCoupling_diagonalCoupling_of_measurableSet_le (μ : Measure E)
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    IsMonotoneCoupling μ.diagonalCoupling μ μ := by
  refine ⟨μ.isCoupling_diagonalCoupling, ?_⟩
  rw [ae_iff]
  change μ.diagonalCoupling {z : E × E | z.1 ≤ z.2}ᶜ = 0
  rw [Measure.diagonalCoupling_apply μ h_meas.compl]
  simp

/-- When `E` has measurable diagonal (`[MeasurableEq E]`), `μ.diagonalCoupling` is a monotone
coupling of `μ` with itself. -/
theorem isMonotoneCoupling_diagonalCoupling [MeasurableEq E] (μ : Measure E) :
    IsMonotoneCoupling μ.diagonalCoupling μ μ := by
  refine ⟨μ.isCoupling_diagonalCoupling, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (t := (diagonal E)ᶜ) (fun z hz hdiag ↦ hz (le_of_eq hdiag)) ?_
  rw [Measure.diagonalCoupling_apply μ measurableSet_diagonal.compl]
  simp

end OrderCalculus

/-! ### Layer-Cake Expectation Inequalities and Integral Characterizations -/

section LayerCake

private lemma lintegral_le_of_meas_gt_le {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    {f : α → ℝ≥0∞} (hf_meas : Measurable f)
    (h_tail : ∀ n : ℕ, ∀ t : ℝ,
      μ₁ {x | t < (min (f x) (n : ℝ≥0∞)).toReal} ≤
        μ₂ {x | t < (min (f x) (n : ℝ≥0∞)).toReal}) :
    ∫⁻ x, f x ∂μ₁ ≤ ∫⁻ y, f y ∂μ₂ := by
  have hsup : ∀ x, f x = ⨆ n : ℕ, min (f x) (n : ℝ≥0∞) := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ min_le_left _ _)
    rcases eq_or_ne (f x) ⊤ with htop | hfin
    · exact htop ▸ le_of_eq (by simp [ENNReal.iSup_natCast])
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
      exact (le_of_eq (min_eq_left hn.le).symm).trans
        (le_iSup (fun k : ℕ ↦ min (f x) (k : ℝ≥0∞)) n)
  rw [show ∫⁻ x, f x ∂μ₁ = ⨆ n : ℕ, ∫⁻ x, min (f x) (n : ℝ≥0∞) ∂μ₁ by
    rw [← lintegral_iSup (fun _ ↦ hf_meas.min measurable_const)
      fun _ _ hab x ↦ min_le_min_left (f x) (Nat.cast_le.2 hab)]
    exact lintegral_congr hsup]
  refine iSup_le fun n ↦ ?_
  let fn : α → ℝ := fun x ↦ (min (f x) (n : ℝ≥0∞)).toReal
  have hfn_meas : Measurable fn := (hf_meas.min measurable_const).ennreal_toReal
  have hfn_nn : 0 ≤ᵐ[μ₁] fn := .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hfn_nn₂ : 0 ≤ᵐ[μ₂] fn := .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hfn_ofReal : ∀ x, ENNReal.ofReal (fn x) = min (f x) (n : ℝ≥0∞) := fun x ↦
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
  calc ∫⁻ x, min (f x) (n : ℝ≥0∞) ∂μ₁
      = ∫⁻ x, ENNReal.ofReal (fn x) ∂μ₁ := lintegral_congr fun x ↦ (hfn_ofReal x).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), μ₁ {x | t < fn x} :=
        lintegral_eq_lintegral_meas_lt μ₁ hfn_nn hfn_meas.aemeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ₂ {x | t < fn x} := lintegral_mono (h_tail n)
    _ = ∫⁻ y, ENNReal.ofReal (fn y) ∂μ₂ :=
        (lintegral_eq_lintegral_meas_lt μ₂ hfn_nn₂ hfn_meas.aemeasurable).symm
    _ = ∫⁻ y, min (f y) (n : ℝ≥0∞) ∂μ₂ := lintegral_congr hfn_ofReal
    _ ≤ ∫⁻ y, f y ∂μ₂ := lintegral_mono fun _ ↦ min_le_left _ _

section GeneralPreorder

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- **Layer-cake expectation inequality (`ℝ≥0∞`).** If `μ` is stochastically dominated by `ν`, then
`∫⁻ x, f x ∂μ ≤ ∫⁻ y, f y ∂ν` for every monotone measurable function `f : E → ℝ≥0∞`. -/
theorem IsStochasticallyDominated.lintegral_le_of_monotone {μ ν : Measure E}
    (h : IsStochasticallyDominated μ ν) {f : E → ℝ≥0∞}
    (hf_mono : Monotone f) (hf_meas : Measurable f) : ∫⁻ x, f x ∂μ ≤ ∫⁻ y, f y ∂ν := by
  refine lintegral_le_of_meas_gt_le hf_meas fun n t ↦ ?_
  have hfn_mono : Monotone fun x ↦ (min (f x) (n : ℝ≥0∞)).toReal := fun _ _ hxy ↦
    ENNReal.toReal_mono ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
      (min_le_min_right _ (hf_mono hxy))
  exact h.measure_upperSet_le ((hf_meas.min measurable_const).ennreal_toReal measurableSet_Ioi)
    fun _ _ hxy hx ↦ lt_of_lt_of_le hx (hfn_mono hxy)

/-- Characterization of `IsStochasticallyDominated` via lower integrals of monotone measurable
`ℝ≥0∞`-valued observables. -/
theorem isStochasticallyDominated_iff_forall_lintegral_le {μ ν : Measure E} :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧
        ∀ ⦃f : E → ℝ≥0∞⦄, Monotone f → Measurable f → ∫⁻ x, f x ∂μ ≤ ∫⁻ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hfm hmeas ↦ h.lintegral_le_of_monotone hfm hmeas⟩, ?_⟩
  rintro ⟨hmass, hint⟩
  refine ⟨hmass, fun U hU_meas hU_upper ↦ ?_⟩
  have hmono : Monotone (U.indicator (1 : E → ℝ≥0∞)) := fun x y hxy ↦ by
    by_cases hx : x ∈ U
    · simp [hx, hU_upper hxy hx]
    · simp [hx]
  simpa only [lintegral_indicator_one hU_meas] using hint hmono (measurable_one.indicator hU_meas)

/-- Dual layer-cake expectation inequality for antitone measurable `ℝ≥0∞`-valued functions under a
finite dominated measure `μ`. -/
theorem IsStochasticallyDominated.lintegral_le_of_antitone {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) {f : E → ℝ≥0∞}
    (hf_anti : Antitone f) (hf_meas : Measurable f) : ∫⁻ y, f y ∂ν ≤ ∫⁻ x, f x ∂μ := by
  refine lintegral_le_of_meas_gt_le hf_meas fun n t ↦ ?_
  have hfn_anti : Antitone fun x ↦ (min (f x) (n : ℝ≥0∞)).toReal := fun _ _ hxy ↦
    ENNReal.toReal_mono ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
      (min_le_min_right _ (hf_anti hxy))
  exact h.measure_lowerSet_le ((hf_meas.min measurable_const).ennreal_toReal measurableSet_Ioi)
    fun _ _ hxy hy ↦ lt_of_lt_of_le hy (hfn_anti hxy)

/-- **Layer-cake Bochner expectation inequality (`ℝ`).** If `μ` is finite and stochastically
dominated by `ν`, then `∫ x, g x ∂μ ≤ ∫ y, g y ∂ν` for every monotone measurable function
`g : E → ℝ` integrable with respect to both `μ` and `ν`. -/
theorem IsStochasticallyDominated.integral_le_of_monotone {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) {g : E → ℝ} (hg_mono : Monotone g) (hg_meas : Measurable g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) : ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int_μ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int_ν]
  refine sub_le_sub (ENNReal.toReal_mono hg_int_ν.lintegral_lt_top.ne ?_)
    (ENNReal.toReal_mono hg_int_μ.neg.lintegral_lt_top.ne ?_)
  · exact h.lintegral_le_of_monotone (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (hg_mono hxy))
      hg_meas.ennreal_ofReal
  · exact h.lintegral_le_of_antitone
      (fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hg_mono hxy)))
      hg_meas.neg.ennreal_ofReal

/-- Dual Bochner expectation inequality for antitone measurable real-valued functions integrable
with respect to both `μ` and `ν`. -/
theorem IsStochasticallyDominated.integral_le_of_antitone {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) {g : E → ℝ} (hg_anti : Antitone g) (hg_meas : Measurable g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) : ∫ y, g y ∂ν ≤ ∫ x, g x ∂μ := by
  have hneg := h.integral_le_of_monotone (fun _ _ hxy ↦ neg_le_neg (hg_anti hxy)) hg_meas.neg
    hg_int_μ.neg hg_int_ν.neg
  rw [integral_neg, integral_neg] at hneg
  linarith

/-- Characterization of `IsStochasticallyDominated` for finite measures via Bochner integrals of
monotone measurable integrable real functions. -/
theorem isStochasticallyDominated_iff_forall_integral_le_of_isFiniteMeasure
    {μ ν : Measure E} [IsFiniteMeasure μ] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧
        ∀ ⦃g : E → ℝ⦄, Monotone g → Measurable g → Integrable g μ → Integrable g ν →
          ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hgm hmeas hμ hν ↦
    h.integral_le_of_monotone hgm hmeas hμ hν⟩, ?_⟩
  rintro ⟨hmass, hint⟩
  let _ : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine ⟨hmass, fun U hU_meas hU_upper ↦ ?_⟩
  have hmono : Monotone (U.indicator (1 : E → ℝ)) := fun x y hxy ↦ by
    by_cases hx : x ∈ U
    · simp [hx, hU_upper hxy hx]
    · by_cases hy : y ∈ U <;> simp [hx, hy]
  have hle := hint hmono (measurable_const.indicator hU_meas)
    ((integrable_const (1 : ℝ)).indicator hU_meas) ((integrable_const (1 : ℝ)).indicator hU_meas)
  rw [integral_indicator_one hU_meas, integral_indicator_one hU_meas,
    measureReal_def, measureReal_def] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ U) (measure_ne_top ν U)).1 hle

/-- Equal total mass together with `∫ x, g x ∂μ ≤ ∫ y, g y ∂ν` for all monotone functions
`g : E → ℝ` implies `IsStochasticallyDominated μ ν` when `μ` is finite. -/
theorem isStochasticallyDominated_of_forall_integral_le {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ)
    (hint : ∀ g : E → ℝ, Monotone g → ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν) :
    IsStochasticallyDominated μ ν :=
  isStochasticallyDominated_iff_forall_integral_le_of_isFiniteMeasure.2
    ⟨hmass, fun g hg _ _ _ ↦ hint g hg⟩

end GeneralPreorder

section FiniteDiscrete

variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] [Preorder E]

/-- On a finite discrete preordered space, `∫ x, g x ∂μ ≤ ∫ y, g y ∂ν` holds for every monotone
function `g : E → ℝ` under `IsStochasticallyDominated μ ν` with `μ` finite. -/
theorem IsStochasticallyDominated.integral_le_of_monotone_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) {g : E → ℝ} (hg_mono : Monotone g) :
    ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν := by
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  exact h.integral_le_of_monotone hg_mono Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite

/-- On a finite discrete preordered space, `∫ y, g y ∂ν ≤ ∫ x, g x ∂μ` holds for every antitone
function `g : E → ℝ` under `IsStochasticallyDominated μ ν` with `μ` finite. -/
theorem IsStochasticallyDominated.integral_le_of_antitone_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) {g : E → ℝ} (hg_anti : Antitone g) :
    ∫ y, g y ∂ν ≤ ∫ x, g x ∂μ := by
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  exact h.integral_le_of_antitone hg_anti Measurable.of_discrete
    Integrable.of_finite Integrable.of_finite

/-- On a finite discrete preordered space, a finite measure `μ` is stochastically dominated by `ν`
if and only if `μ Set.univ = ν Set.univ` and `∫ x, g x ∂μ ≤ ∫ y, g y ∂ν` for every monotone
function `g : E → ℝ`. -/
theorem isStochasticallyDominated_iff_forall_integral_le {μ ν : Measure E} [IsFiniteMeasure μ] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ g : E → ℝ, Monotone g → ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν :=
  ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hg ↦ h.integral_le_of_monotone_of_finite hg⟩,
    fun ⟨hmass, hint⟩ ↦ isStochasticallyDominated_of_forall_integral_le hmass hint⟩

end FiniteDiscrete

section FintypeDiscrete

variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E] [Preorder E]

/-- Finite-sum expectation inequality for monotone real observables under stochastic dominance on a
`Fintype` discrete preordered space. -/
theorem IsStochasticallyDominated.sum_measureReal_singleton_mul_le_of_monotone
    {μ ν : Measure E} [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν)
    {g : E → ℝ} (hg_mono : Monotone g) : ∑ x, μ.real {x} * g x ≤ ∑ y, ν.real {y} * g y := by
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  simpa only [integral_fintype Integrable.of_finite, smul_eq_mul] using
    h.integral_le_of_monotone_of_finite hg_mono

end FintypeDiscrete

end LayerCake

/-! ### Cumulative Distribution Characterization on the Real Line -/

section RealLine

/-- For Borel probability measures `μ` and `ν` on `ℝ`, `IsStochasticallyDominated μ ν` holds if
and only if their cumulative distribution functions satisfy `cdf ν x ≤ cdf μ x` for all `x : ℝ`. -/
theorem isStochasticallyDominated_iff_cdf_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔ ∀ x : ℝ, cdf ν x ≤ cdf μ x := by
  refine ⟨fun h x ↦ ?_, fun hcdf ↦ ?_⟩
  · rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ (Iic x))
      (h.measure_lowerSet_le measurableSet_Iic (IsLowerSet.Iic x))
  · obtain ⟨π, hπ, hle⟩ := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).2 hcdf
    exact IsMonotoneCoupling.isStochasticallyDominated ⟨hπ, hle⟩

/-- For Borel probability measures `μ` and `ν` on `ℝ`, a monotone coupling of `μ` and `ν` exists
if and only if `cdf ν x ≤ cdf μ x` for every `x : ℝ`. -/
theorem exists_isMonotoneCoupling_iff_cdf_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π μ ν) ↔ ∀ x : ℝ, cdf ν x ≤ cdf μ x := by
  simpa only [isMonotoneCoupling_iff] using
    Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν

/-- **Strassen's theorem on `ℝ`.** For Borel probability measures `μ` and `ν` on `ℝ`, a monotone
coupling of `μ` and `ν` exists if and only if `IsStochasticallyDominated μ ν`. -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_real (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν :=
  (exists_isMonotoneCoupling_iff_cdf_le μ ν).trans
    (isStochasticallyDominated_iff_cdf_le μ ν).symm

/-- **Three-way equivalence of first-order stochastic dominance on `ℝ`.** For Borel probability
measures `μ` and `ν` on `ℝ`, upper-set stochastic dominance, reversed pointwise CDF comparison,
and existence of a monotone coupling are equivalent. -/
theorem tfae_isStochasticallyDominated_real (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    [IsStochasticallyDominated μ ν,
      ∀ x : ℝ, cdf ν x ≤ cdf μ x,
      ∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π μ ν].TFAE := by
  tfae_have 1 → 2 := (isStochasticallyDominated_iff_cdf_le μ ν).1
  tfae_have 2 → 3 := (exists_isMonotoneCoupling_iff_cdf_le μ ν).2
  tfae_have 3 → 1 := fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated
  tfae_finish

end RealLine

/-! ### Stochastically Monotone Markov Kernels -/

section MonotoneKernels

variable {E F G : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]
  [MeasurableSpace G] [Preorder G]

/-- Pushing stochastically ordered measures `μ ≼_st ν` forward through a stochastically monotone
Markov kernel `κ` preserves stochastic dominance: `κ ∘ₘ μ ≼_st κ ∘ₘ ν`. -/
theorem IsStochasticallyMonotoneKernel.comp_measure {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {μ ν : Measure E}
    (hμν : IsStochasticallyDominated μ ν) : IsStochasticallyDominated (κ ∘ₘ μ) (κ ∘ₘ ν) := by
  refine ⟨?_, fun V hV_meas hV_upper ↦ ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable,
      Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp only [measure_univ, lintegral_one, hμν.measure_univ_eq]
  · rw [Measure.bind_apply hV_meas κ.aemeasurable, Measure.bind_apply hV_meas κ.aemeasurable]
    exact hμν.lintegral_le_of_monotone (hκ.measure_upperSet_mono hV_meas hV_upper)
      (κ.measurable_coe hV_meas)

/-- Composing any stochastically monotone kernel `κ` with a stochastically monotone Markov kernel
`η` yields a stochastically monotone kernel `η ∘ₖ κ`. -/
theorem IsStochasticallyMonotoneKernel.comp {κ : Kernel E F} {η : Kernel F G}
    [IsMarkovKernel η]
    (hκ : IsStochasticallyMonotoneKernel κ) (hη : IsStochasticallyMonotoneKernel η) :
    IsStochasticallyMonotoneKernel (η ∘ₖ κ) := fun x y hxy ↦ by
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact hη.comp_measure (hκ hxy)

/-- Every natural iterate `κ ^ n` of a stochastically monotone Markov kernel `κ` on `E` is
stochastically monotone. -/
theorem IsStochasticallyMonotoneKernel.pow {κ : Kernel E E} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) (n : ℕ) :
    IsStochasticallyMonotoneKernel (κ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isStochasticallyMonotoneKernel_id
  | succ n ih =>
    rw [pow_succ']
    exact (ih.comp hκ : IsStochasticallyMonotoneKernel (κ ∘ₖ (κ ^ n)))

end MonotoneKernels

/-! ### Strassen's Monotone Coupling Theorem on Finite Preorders -/

section StrassenFinite

private lemma measure_eq_sum_singletons {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Set α) :
    μ s = ∑ x ∈ s.toFinite.toFinset, μ {x} := by
  classical
  have hu : s = ⋃ x ∈ s.toFinite.toFinset, {x} := by ext x; simp
  conv_lhs => rw [hu]
  exact measure_biUnion_finset (fun _ _ _ _ hab ↦ disjoint_singleton.2 hab)
    fun a _ ↦ measurableSet_singleton a

section TransportMatrixForm

variable {E : Type*} [Fintype E] [Preorder E] [MeasurableSpace E] [MeasurableSingletonClass E]

private lemma isMonotoneCoupling_toPMF_toMeasure {p q : PMF E} (A : TransportMatrix p q)
    (hA : ∀ x y, A x y ≠ 0 → x ≤ y) :
    IsMonotoneCoupling A.toPMF.toMeasure p.toMeasure q.toMeasure := by
  refine ⟨A.isCoupling_toPMF_toMeasure, ?_⟩
  rw [ae_iff, measure_eq_sum_singletons]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), A.toPMF_apply]
  by_contra hne
  exact ((Set.toFinite _).mem_toFinset.1 hz) (hA z.1 z.2 hne)

/-- **Transport-matrix Strassen theorem on finite preorders.** Two probability mass functions `p`
and `q` on a finite preordered discrete measurable space `E` admit a transportation matrix
`A : TransportMatrix p q` supported on `{(x, y) | x ≤ y}` if and only if `p.toMeasure` is
stochastically dominated by `q.toMeasure`. -/
theorem exists_transportMatrix_monotone_iff_isStochasticallyDominated (p q : PMF E) :
    (∃ A : TransportMatrix p q, ∀ x y, A x y ≠ 0 → x ≤ y) ↔
      IsStochasticallyDominated p.toMeasure q.toMeasure := by
  classical
  refine ⟨fun ⟨A, hA⟩ ↦ (isMonotoneCoupling_toPMF_toMeasure A hA).isStochasticallyDominated,
    fun hdom ↦ ?_⟩
  let c : E × E → ℝ := fun z ↦ if z.1 ≤ z.2 then 0 else 1
  obtain ⟨A, φ, ψ, _, hfeas, hcost_eq⟩ := exists_cost_eq_finiteDualValue c p q
  let S : E → Finset E := fun y ↦ Finset.univ.filter fun z ↦ z ≤ y
  have hSne : ∀ y : E, (S y).Nonempty := fun y ↦ ⟨y, by simp [S]⟩
  let f : E → ℝ := fun y ↦ (S y).sup' (hSne y) φ
  have hφ_le : ∀ x : E, φ x ≤ f x := fun x ↦ Finset.le_sup' φ (by simp [S] : x ∈ S x)
  have hf_mono : Monotone f := fun y₁ y₂ hy ↦
    Finset.sup'_mono φ (fun z hz ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans hy) (hSne y₁)
  have hψ_le : ∀ y : E, ψ y ≤ -f y := fun y ↦ by
    have hsup : f y ≤ -ψ y := Finset.sup'_le (hSne y) φ fun z hz ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzy := hfeas z y
      simp only [c, hz, ↓reduceIte] at hzy
      linarith
    linarith
  have hdual_le : finiteDualValue p q φ ψ ≤ 0 := by
    rw [finiteDualValue_def]
    have hsum_p : ∑ x, (p x).toReal * φ x ≤ ∑ x, (p x).toReal * f x :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hφ_le x) ENNReal.toReal_nonneg
    have hsum_q : ∑ y, (q y).toReal * ψ y ≤ -(∑ y, (q y).toReal * f y) :=
      (Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hψ_le y) ENNReal.toReal_nonneg).trans_eq
        (by simp [mul_neg, Finset.sum_neg_distrib])
    have hint_le := hdom.integral_le_of_monotone_of_finite hf_mono
    rw [PMF.integral_eq_sum, PMF.integral_eq_sum] at hint_le
    simp only [smul_eq_mul] at hint_le
    linarith
  have hcost_nonpos : A.cost c ≤ 0 := hcost_eq.trans_le hdual_le
  rw [A.cost_def] at hcost_nonpos
  have hc_nn : ∀ z : E × E, 0 ≤ c z * A.toRealFun z := fun z ↦
    mul_nonneg (by dsimp only [c]; split_ifs <;> norm_num) (A.toRealFun_nonneg z)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hc_nn z).1
    (le_antisymm hcost_nonpos (Finset.sum_nonneg fun z _ ↦ hc_nn z))
  refine ⟨A, fun x y hne ↦ ?_⟩
  by_contra hnot
  have hterm := hterm_zero (x, y) (Finset.mem_univ _)
  simp only [c, hnot, ↓reduceIte, one_mul, A.toRealFun_apply] at hterm
  exact (ENNReal.toReal_eq_zero_iff (A x y)).1 hterm |>.elim hne (A.apply_ne_top x y)

end TransportMatrixForm

section MeasureForm

variable {E : Type*} [Finite E] [Preorder E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- **Strassen's monotone coupling theorem on finite preorders.** On a finite preordered discrete
measurable space `E`, a finite measure `μ` and a measure `ν` admit a monotone coupling `π` on
`E × E` if and only if `IsStochasticallyDominated μ ν`. -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsFiniteMeasure μ] :
    (∃ π : Measure (E × E), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated, fun h ↦ ?_⟩
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.1 hm0,
      Measure.measure_univ_eq_zero.1 (h.measure_univ_eq.symm.trans hm0)]
    exact ⟨0, isMonotoneCoupling_zero⟩
  · let μ₀ : Measure E := m⁻¹ • μ
    let ν₀ : Measure E := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← h.measure_univ_eq] using hinv⟩
    have hdom₀ : IsStochasticallyDominated μ₀.toPMF.toMeasure ν₀.toPMF.toMeasure := by
      simpa only [Measure.toPMF_toMeasure] using h.smul m⁻¹
    obtain ⟨A, hA⟩ :=
      (exists_transportMatrix_monotone_iff_isStochasticallyDominated μ₀.toPMF ν₀.toPMF).2 hdom₀
    have hπ₀ : IsMonotoneCoupling A.toPMF.toMeasure μ₀ ν₀ := by
      simpa only [Measure.toPMF_toMeasure] using isMonotoneCoupling_toPMF_toMeasure A hA
    have hscaled := hπ₀.smul m
    have hmul : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hm_top
    exact ⟨m • A.toPMF.toMeasure, by simpa only [μ₀, ν₀, smul_smul, hmul, one_smul] using hscaled⟩

end MeasureForm

end StrassenFinite

/-! ### Partial-Order Antisymmetry and Nontrivial Separation Witnesses -/

section DiracPreorder

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Preorder E]

/-- On a preordered space with measurable singletons, `δ_{(a, b)}` is a monotone coupling of
`δ_a` and `δ_b` whenever `a ≤ b`. -/
theorem isMonotoneCoupling_dirac_of_le {a b : E} (hab : a ≤ b) :
    IsMonotoneCoupling (Measure.dirac (a, b)) (Measure.dirac a) (Measure.dirac b) := by
  refine ⟨isCoupling_dirac_dirac a b, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (t := {(a, b)}ᶜ) (fun z hz h_eq ↦ ?_) ?_
  · rw [mem_singleton_iff.1 h_eq] at hz
    exact hz hab
  · rw [Measure.dirac_apply' (a, b) (measurableSet_singleton (a, b)).compl]
    simp

/-- Characterization of monotone couplings between two Dirac measures `δ_a` and `δ_b`. -/
@[simp high]
theorem isMonotoneCoupling_dirac_iff {π : Measure (E × E)} {a b : E} :
    IsMonotoneCoupling π (Measure.dirac a) (Measure.dirac b) ↔
      π = Measure.dirac (a, b) ∧ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun ⟨hπ, hab⟩ ↦ hπ.symm ▸ isMonotoneCoupling_dirac_of_le hab⟩
  have hπ_eq : π = Measure.dirac (a, b) := h.isCoupling.eq_dirac
  refine ⟨hπ_eq, ?_⟩
  by_contra hnot
  have hnull : Measure.dirac (a, b) {z : E × E | ¬ z.1 ≤ z.2} = 0 := hπ_eq ▸ ae_iff.1 h.ae_le
  have hone : Measure.dirac (a, b) {(a, b)} ≤
      Measure.dirac (a, b) {z : E × E | ¬ z.1 ≤ z.2} :=
    measure_mono (singleton_subset_iff.2 hnot)
  rw [hnull, Measure.dirac_apply_of_mem (mem_singleton (a, b))] at hone
  exact one_ne_zero (le_antisymm hone zero_le)

/-- For `a ≤ b`, `δ_{(a, b)}` is the unique monotone coupling of `δ_a` and `δ_b`. -/
theorem existsUnique_isMonotoneCoupling_dirac {a b : E} (hab : a ≤ b) :
    ∃! π : Measure (E × E), IsMonotoneCoupling π (Measure.dirac a) (Measure.dirac b) :=
  ⟨Measure.dirac (a, b), isMonotoneCoupling_dirac_of_le hab,
    fun _ hπ ↦ (isMonotoneCoupling_dirac_iff.1 hπ).1⟩

end DiracPreorder

section PosetSeparation

variable {E : Type*} [MeasurableSpace E] [PartialOrder E]

/-- In a partial order where `Set.Ici b` is measurable, `a < b` implies that `δ_b` is not
stochastically dominated by `δ_a`. -/
theorem not_isStochasticallyDominated_dirac_of_measurableSet_Ici {a b : E}
    (h_meas : MeasurableSet (Ici b)) (hab : a < b) :
    ¬ IsStochasticallyDominated (Measure.dirac b) (Measure.dirac a) := by
  intro hdom
  have hle := hdom.measure_upperSet_le h_meas (IsUpperSet.Ici b)
  rw [Measure.dirac_apply' b h_meas, Measure.dirac_apply' a h_meas] at hle
  have hb : b ∈ Ici b := le_rfl
  have ha : a ∉ Ici b := not_le_of_gt hab
  simp only [hb, ha, indicator_of_mem, indicator_of_notMem, not_false_eq_true, Pi.one_apply] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

/-- In a partial order with measurable singletons, `a < b` implies that `(δ_b, δ_a)` admits no
monotone coupling. -/
theorem not_exists_isMonotoneCoupling_dirac [MeasurableSingletonClass E] {a b : E} (hab : a < b) :
    ¬ ∃ π : Measure (E × E), IsMonotoneCoupling π (Measure.dirac b) (Measure.dirac a) := by
  rintro ⟨π, hπ⟩
  exact (not_le_of_gt hab) (isMonotoneCoupling_dirac_iff.1 hπ).2

end PosetSeparation

section FinitePartialOrder

variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] [PartialOrder E]

/-- **Antisymmetry of stochastic dominance on finite partial orders.** On a finite discrete
partially ordered space `E`, if `μ` is finite and `μ ≼_st ν` and `ν ≼_st μ`, then `μ = ν`. -/
theorem IsStochasticallyDominated.antisymm {μ ν : Measure E} [IsFiniteMeasure μ]
    (h₁ : IsStochasticallyDominated μ ν) (h₂ : IsStochasticallyDominated ν μ) : μ = ν := by
  let _ : IsFiniteMeasure ν := h₁.isFiniteMeasure_right
  have hsingle : ∀ x : E, μ {x} = ν {x} := fun x ↦
    wellFounded_gt.induction (C := fun z ↦ μ {z} = ν {z}) x fun x ih ↦ by
      have hU : μ (Ici x) = ν (Ici x) :=
        le_antisymm (h₁.measure_upperSet_le MeasurableSet.of_discrete (IsUpperSet.Ici x))
          (h₂.measure_upperSet_le MeasurableSet.of_discrete (IsUpperSet.Ici x))
      have hIoi : μ (Ioi x) = ν (Ioi x) := by
        rw [measure_eq_sum_singletons μ (Ioi x), measure_eq_sum_singletons ν (Ioi x)]
        exact Finset.sum_congr rfl fun y hy ↦ ih y ((Set.toFinite _).mem_toFinset.1 hy)
      have hsplit : Ici x = {x} ∪ Ioi x := by ext y; simp [le_iff_eq_or_lt]
      have hdisj : Disjoint ({x} : Set E) (Ioi x) := by simp
      rw [hsplit, measure_union hdisj MeasurableSet.of_discrete,
        measure_union hdisj MeasurableSet.of_discrete, hIoi] at hU
      exact (ENNReal.add_left_inj (measure_ne_top ν (Ioi x))).1 hU
  ext s
  rw [measure_eq_sum_singletons μ s, measure_eq_sum_singletons ν s]
  exact Finset.sum_congr rfl fun x _ ↦ hsingle x

/-- On a finite discrete partial order, `a < b` implies `¬ IsStochasticallyDominated δ_b δ_a`. -/
theorem not_isStochasticallyDominated_dirac {a b : E} (hab : a < b) :
    ¬ IsStochasticallyDominated (Measure.dirac b) (Measure.dirac a) :=
  not_isStochasticallyDominated_dirac_of_measurableSet_Ici MeasurableSet.of_discrete hab

end FinitePartialOrder

section NontrivialWitnesses

private lemma exists_lt_of_nontrivial {α : Type*} [LinearOrder α] [Nontrivial α] :
    ∃ a b : α, a < b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact ⟨x, y, hlt⟩
  · exact (hxy rfl).elim
  · exact ⟨y, x, hgt⟩

private lemma dirac_ne_dirac_of_ne {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {a b : α} (hab : a ≠ b) : (Measure.dirac a : Measure α) ≠ Measure.dirac b := fun h_eq ↦ by
  have h_eval := congrArg (fun m : Measure α ↦ m {b}) h_eq
  rw [Measure.dirac_apply' a MeasurableSet.of_discrete,
    Measure.dirac_apply' b MeasurableSet.of_discrete] at h_eval
  simp [hab] at h_eval

variable {E : Type*} [LinearOrder E] [Nontrivial E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- On any nontrivial discrete linearly ordered space, there exist distinct probability measures
admitting a monotone coupling. -/
theorem exists_ne_isMonotoneCoupling :
    ∃ (μ ν : Measure E) (π : Measure (E × E)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧ IsMonotoneCoupling π μ ν := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (α := E)
  exact ⟨Measure.dirac a, Measure.dirac b, Measure.dirac (a, b), inferInstance, inferInstance,
    dirac_ne_dirac_of_ne hab.ne, isMonotoneCoupling_dirac_of_le hab.le⟩

/-- On any nontrivial discrete linearly ordered space, there exists a valid transport coupling that
is not a monotone coupling. -/
theorem exists_isCoupling_not_isMonotoneCoupling :
    ∃ (μ ν : Measure E) (π : Measure (E × E)),
      TauCeti.IsCoupling π μ ν ∧ ¬ IsMonotoneCoupling π μ ν := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (α := E)
  exact ⟨Measure.dirac b, Measure.dirac a, Measure.dirac (b, a), isCoupling_dirac_dirac b a,
    fun h ↦ not_exists_isMonotoneCoupling_dirac hab ⟨Measure.dirac (b, a), h⟩⟩

/-- On any nontrivial discrete linearly ordered space, there exist distinct probability measures
satisfying `IsStochasticallyDominated μ ν`. -/
theorem exists_ne_isStochasticallyDominated :
    ∃ μ ν : Measure E,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsStochasticallyDominated μ ν := by
  obtain ⟨μ, ν, _, hμ, hν, hne, hπ⟩ := exists_ne_isMonotoneCoupling (E := E)
  exact ⟨μ, ν, hμ, hν, hne, hπ.isStochasticallyDominated⟩

/-- On any nontrivial discrete linearly ordered space, there exist probability measures failing
`IsStochasticallyDominated μ ν`. -/
theorem exists_not_isStochasticallyDominated :
    ∃ μ ν : Measure E,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ¬ IsStochasticallyDominated μ ν := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (α := E)
  exact ⟨Measure.dirac b, Measure.dirac a, inferInstance, inferInstance,
    not_isStochasticallyDominated_dirac_of_measurableSet_Ici MeasurableSet.of_discrete hab⟩

/-- On any nontrivial discrete linearly ordered space, there exists a non-constant Markov kernel
satisfying `IsStochasticallyMonotoneKernel`. -/
theorem exists_isStochasticallyMonotoneKernel :
    ∃ κ : Kernel E E,
      IsMarkovKernel κ ∧ (∃ x y : E, κ x ≠ κ y) ∧ IsStochasticallyMonotoneKernel κ := by
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (α := E)
  refine ⟨Kernel.id, inferInstance, ⟨a, b, ?_⟩, isStochasticallyMonotoneKernel_id⟩
  simpa only [Kernel.id_apply] using dirac_ne_dirac_of_ne hab.ne

/-- On any nontrivial discrete linearly ordered space, there exists a Markov kernel that is not
stochastically monotone. -/
theorem exists_not_isStochasticallyMonotoneKernel :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧ ¬ IsStochasticallyMonotoneKernel κ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (α := E)
  let g : E → E := fun x ↦ if x ≤ a then b else a
  refine ⟨Kernel.deterministic g Measurable.of_discrete, inferInstance, fun hmono ↦ ?_⟩
  have hdom := hmono hab.le
  simp only [Kernel.deterministic_apply, g, le_rfl, ↓reduceIte, not_le_of_gt hab] at hdom
  exact not_isStochasticallyDominated_dirac_of_measurableSet_Ici
    MeasurableSet.of_discrete hab hdom

end NontrivialWitnesses

section BoolWitnesses

/-- On `Bool`, `δ_false` is stochastically dominated by `δ_true`. -/
theorem isStochasticallyDominated_dirac_bool :
    IsStochasticallyDominated (Measure.dirac false) (Measure.dirac true) :=
  isStochasticallyDominated_dirac_of_le (Bool.false_le true)

/-- On `Bool × Bool`, `δ_{(false, true)}` is a monotone coupling of `δ_false` and `δ_true`. -/
theorem isMonotoneCoupling_dirac_bool :
    IsMonotoneCoupling (Measure.dirac (false, true)) (Measure.dirac false) (Measure.dirac true) :=
  isMonotoneCoupling_dirac_of_le (Bool.false_le true)

/-- On `Bool`, `δ_true` is not stochastically dominated by `δ_false`. -/
theorem not_isStochasticallyDominated_dirac_bool :
    ¬ IsStochasticallyDominated (Measure.dirac true) (Measure.dirac false) :=
  not_isStochasticallyDominated_dirac Bool.false_lt_true

/-- On `Bool`, the deterministic bit-flip Markov kernel `x ↦ !x` is not stochastically monotone. -/
theorem not_isStochasticallyMonotoneKernel_not_bool :
    ¬ IsStochasticallyMonotoneKernel (Kernel.deterministic Bool.not Measurable.of_discrete) := by
  intro hmono
  have hdom := hmono (Bool.false_le true)
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply] at hdom
  exact not_isStochasticallyDominated_dirac_bool hdom

end BoolWitnesses

end ProbabilityTheory
