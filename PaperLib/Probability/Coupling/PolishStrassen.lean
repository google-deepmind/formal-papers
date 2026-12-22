module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.Topology.Order.OrderClosed

/-!
# Maximal Order Couplings and Strassen's Theorem on Polish Preordered Spaces

On a preordered measurable space `(E, ≤)`, maximizing the in-order mass
`π (orderGraph E) = π {z : E × E | z.1 ≤ z.2}` over all couplings `π` of `μ` and `ν` is dual to
minimizing the off-graph Kantorovich indicator cost `ProbabilityTheory.orderOffGraphCost E` equal to
`0` when `z.1 ≤ z.2` and `1` otherwise. When `E` carries an order-closed topology
(`OrderClosedTopology E`), `orderGraph E` is closed and the off-graph set `(orderGraph E)ᶜ` is
open in `E × E`, making `orderOffGraphCost E` lower semicontinuous.

This module develops the general order-graph API (`orderGraph`), the `{0, 1}`-valued off-graph
indicator cost (`orderOffGraphCost`), the `ℝ≥0∞`- and `ℝ`-valued order-coupling suprema
(`ennrealOrderCouplingSup`, `orderCouplingSup`), maximal order couplings (`IsMaximalOrderCoupling`),
and upper-set discrepancy (`upperSetDiscrepancy`); proves primal attainment and weak compactness of
maximal order couplings on Polish Borel spaces via `TauCeti.exists_isOptimalCoupling` and
`TauCeti.isCompact_setOfPred_isOptimalCoupling`; proves **Strassen's maximal order coupling and
monotone coupling theorems** on Polish Borel preordered spaces with `OrderClosedTopology E`
(identifying `orderCouplingSup μ ν = 1 - upperSetDiscrepancy μ ν` via lower-semicontinuous
Kantorovich duality over bounded continuous potentials and Nachbin's compact upper-hull closure);
gives closed and open upper-set characterizations of stochastic dominance; specializes the
order-coupling supremum under the equality order (`x ≤ y ↔ x = y`) to lattice overlap
`(μ ⊓ ν) Set.univ` and `1 - tvDist μ ν / 2`; and provides general Dirac formulas and asymmetric
coupling examples on `ℝ`.

## Main declarations

* `ProbabilityTheory.orderGraph`, `ProbabilityTheory.isClosed_orderGraph`,
  `ProbabilityTheory.measurableSet_orderGraph`,
  `ProbabilityTheory.orderOffGraphCost`, `ProbabilityTheory.lowerSemicontinuous_orderOffGraphCost`,
  `ProbabilityTheory.lowerSemicontinuous_indicator_compl_orderGraph`:
  the order graph `{(x, y) | x ≤ y}` and the `{0, 1}`-valued off-graph indicator cost on `E × E`.
* `ProbabilityTheory.ennrealOrderCouplingSup`, `ProbabilityTheory.orderCouplingSup`,
  `ProbabilityTheory.IsMaximalOrderCoupling`, `ProbabilityTheory.upperSetDiscrepancy`:
  the `ℝ≥0∞`- and `ℝ`-valued suprema of `π {z | z.1 ≤ z.2}` over couplings `π` of `μ` and `ν`,
  the predicate cutting out optimal plans, and the dual upper-set discrepancy supremum.
* `ProbabilityTheory.ennrealOrderCouplingSup_eq_one_sub_transportCost`,
  `ProbabilityTheory.isMaximalOrderCoupling_iff_isOptimalCoupling`,
  `ProbabilityTheory.ennrealOrderCouplingSup_eq_iSup_coupling`: primal-cost complement identity,
  equivalence with `TauCeti.IsOptimalCoupling`, and bundled `TauCeti.Coupling` characterization.
* `ProbabilityTheory.exists_isMaximalOrderCoupling`,
  `ProbabilityTheory.isCompact_setOfPred_isMaximalOrderCoupling`: existence and weak compactness of
  maximal order couplings on Polish Borel spaces with `OrderClosedTopology E`.
* `ProbabilityTheory.transportCost_orderOffGraphCost_eq_ofReal_upperSetDiscrepancy`,
  `ProbabilityTheory.orderCouplingSup_eq_one_sub_upperSetDiscrepancy`,
  `ProbabilityTheory.exists_max_order_coupling_polish`,
  `ProbabilityTheory.IsStochasticallyDominated.transportCost_orderOffGraphCost_eq_zero`,
  `ProbabilityTheory.ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated`,
  `ProbabilityTheory.orderCouplingSup_eq_one_iff_isStochasticallyDominated`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_isClosed_isUpperSet`,
  `ProbabilityTheory.isStochasticallyDominated_iff_forall_isOpen_isUpperSet`:
  Strassen's maximal order coupling and monotone coupling theorems on Polish Borel preordered
  spaces with closed order.
* `ProbabilityTheory.ennrealOrderCouplingSup_eq_inf_univ`,
  `ProbabilityTheory.orderCouplingSup_eq_one_sub_tvDist_div_two`: equality-order specialization to
  measure-lattice overlap and total variation distance.
* `ProbabilityTheory.ennrealOrderCouplingSup_dirac_dirac`,
  `ProbabilityTheory.orderCouplingSup_dirac_dirac`,
  `ProbabilityTheory.orderCouplingSup_dirac_zero_one_real`,
  `ProbabilityTheory.orderCouplingSup_dirac_one_zero_real`,
  `ProbabilityTheory.orderCouplingSup_two_point_zero_two_one_three`,
  `ProbabilityTheory.orderCouplingSup_two_point_one_three_zero_two`: general Dirac formulas and
  concrete asymmetric coupling examples on `ℝ`.

## References

* Takashi Kamihigashi, John Stachurski, *Quantitative Convergence Rates for Stochastically
  Monotone Markov Chains*, arXiv:2409.19874 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ENNReal

namespace ProbabilityTheory

/-! ### Order Graph and Off-Graph Order Cost -/

section OrderGraph

/-- The order graph `{(x, y) : S × S | x ≤ y}` of a relation `≤` on `S`. -/
def orderGraph (S : Type*) [LE S] : Set (S × S) := {p : S × S | p.1 ≤ p.2}

/-- Definitional unfolding of `orderGraph`. -/
theorem orderGraph_def (S : Type*) [LE S] :
    orderGraph S = {p : S × S | p.1 ≤ p.2} := by rfl

@[simp, grind =]
theorem mem_orderGraph_iff {S : Type*} [LE S] {p : S × S} :
    p ∈ orderGraph S ↔ p.1 ≤ p.2 := by rfl

/-- In a preordered topological space with an order-closed topology, `orderGraph S` is closed. -/
theorem isClosed_orderGraph {S : Type*} [TopologicalSpace S] [Preorder S]
    [OrderClosedTopology S] : IsClosed (orderGraph S) := isClosed_le_prod

/-- In a second-countable preordered space with measurable opens and a closed order relation,
`orderGraph S` is measurable in the product `σ`-algebra. -/
theorem measurableSet_orderGraph {S : Type*} [TopologicalSpace S] [Preorder S]
    [OrderClosedTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [SecondCountableTopology S] : MeasurableSet (orderGraph S) :=
  isClosed_orderGraph.measurableSet

end OrderGraph

section OrderOffGraphCost

/-- The **off-graph order cost** on `E × E`: the indicator of `{p : E × E | p.1 ≤ p.2}ᶜ` taking
value `0` on ordered pairs `z.1 ≤ z.2` and `1` when `¬ z.1 ≤ z.2`. -/
def orderOffGraphCost (E : Type*) [Preorder E] (z : E × E) : ℝ≥0∞ :=
  ({p : E × E | p.1 ≤ p.2}ᶜ).indicator (1 : E × E → ℝ≥0∞) z

/-- Definitional unfolding of `ProbabilityTheory.orderOffGraphCost`. -/
theorem orderOffGraphCost_def (E : Type*) [Preorder E] (z : E × E) :
    orderOffGraphCost E z = ({p : E × E | p.1 ≤ p.2}ᶜ).indicator (1 : E × E → ℝ≥0∞) z := by
  rfl

/-- `orderOffGraphCost E` is the indicator of `(orderGraph E)ᶜ`. -/
theorem orderOffGraphCost_eq_indicator_compl_orderGraph (E : Type*) [Preorder E] (z : E × E) :
    orderOffGraphCost E z = (orderGraph E)ᶜ.indicator (1 : E × E → ℝ≥0∞) z := by
  rfl

/-- `orderOffGraphCost E z` vanishes whenever `z.1 ≤ z.2`. -/
@[simp]
theorem orderOffGraphCost_of_le {E : Type*} [Preorder E] {z : E × E} (hz : z.1 ≤ z.2) :
    orderOffGraphCost E z = 0 :=
  indicator_of_notMem (notMem_compl_iff.2 hz) _

/-- `orderOffGraphCost E z` equals `1` whenever `¬ z.1 ≤ z.2`. -/
@[simp]
theorem orderOffGraphCost_of_not_le {E : Type*} [Preorder E] {z : E × E} (hz : ¬ z.1 ≤ z.2) :
    orderOffGraphCost E z = 1 :=
  indicator_of_mem hz _

/-- `orderOffGraphCost E` vanishes along the diagonal `(x, x)`. -/
theorem orderOffGraphCost_self (E : Type*) [Preorder E] (x : E) :
    orderOffGraphCost E (x, x) = 0 :=
  orderOffGraphCost_of_le le_rfl

/-- `orderOffGraphCost E` is bounded above by `1` everywhere on `E × E`. -/
theorem orderOffGraphCost_le_one (E : Type*) [Preorder E] (z : E × E) :
    orderOffGraphCost E z ≤ 1 := by
  by_cases hz : z.1 ≤ z.2 <;> simp [hz]

/-- When the order graph `{p : E × E | p.1 ≤ p.2}` is measurable in `E × E`, `orderOffGraphCost E`
is measurable. -/
theorem measurable_orderOffGraphCost {E : Type*} [MeasurableSpace E] [Preorder E]
    (h_meas : MeasurableSet {p : E × E | p.1 ≤ p.2}) :
    Measurable (orderOffGraphCost E) :=
  measurable_one.indicator h_meas.compl

/-- When `{p : E × E | p.1 ≤ p.2}` is measurable, the lower integral of `orderOffGraphCost E`
against any measure `π` on `E × E` equals the off-graph measure `π {z : E × E | z.1 ≤ z.2}ᶜ`. -/
theorem lintegral_orderOffGraphCost {E : Type*} [MeasurableSpace E] [Preorder E]
    (π : Measure (E × E)) (h_meas : MeasurableSet {p : E × E | p.1 ≤ p.2}) :
    ∫⁻ z, orderOffGraphCost E z ∂π = π {z : E × E | z.1 ≤ z.2}ᶜ :=
  lintegral_indicator_one h_meas.compl

/-- When `E` carries an order-closed topology (`OrderClosedTopology E`), the off-graph set
`{p : E × E | p.1 ≤ p.2}ᶜ` is open and hence `orderOffGraphCost E` is lower semicontinuous. -/
theorem lowerSemicontinuous_orderOffGraphCost (E : Type*) [TopologicalSpace E] [Preorder E]
    [OrderClosedTopology E] :
    LowerSemicontinuous (orderOffGraphCost E) :=
  isClosed_le_prod.isOpen_compl.lowerSemicontinuous_indicator zero_le

/-- The directed order-violation cost `c(x, y) = 1_{x ≰ y}` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicator_compl_orderGraph {S : Type*} [TopologicalSpace S]
    [Preorder S] [OrderClosedTopology S] :
    LowerSemicontinuous ((orderGraph S)ᶜ.indicator (1 : S × S → ℝ≥0∞)) :=
  lowerSemicontinuous_orderOffGraphCost S

end OrderOffGraphCost

/-! ### Order-Coupling Suprema and Maximal Order Couplings -/

section OrderCouplingSup

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- Extended-nonnegative **order-coupling supremum** of two measures `μ` and `ν` on a preordered
measurable space `E`: the supremum of `π {z : E × E | z.1 ≤ z.2}` over all couplings `π` of `μ` and
`ν` (equal to `0` when no coupling exists). -/
def ennrealOrderCouplingSup (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ (π : Measure (E × E)) (_ : IsCoupling π μ ν), π {z : E × E | z.1 ≤ z.2}

/-- Definitional unfolding of `ProbabilityTheory.ennrealOrderCouplingSup`. -/
theorem ennrealOrderCouplingSup_def (μ ν : Measure E) :
    ennrealOrderCouplingSup μ ν =
      ⨆ (π : Measure (E × E)) (_ : IsCoupling π μ ν), π {z : E × E | z.1 ≤ z.2} := by
  rfl

/-- Real-valued **order-coupling supremum** of `μ` and `ν`, defined as
`(ennrealOrderCouplingSup μ ν).toReal`. -/
def orderCouplingSup (μ ν : Measure E) : ℝ :=
  (ennrealOrderCouplingSup μ ν).toReal

/-- Definitional unfolding of `ProbabilityTheory.orderCouplingSup`. -/
theorem orderCouplingSup_def (μ ν : Measure E) :
    orderCouplingSup μ ν = (ennrealOrderCouplingSup μ ν).toReal := by
  rfl

/-- A measure `π` on `E × E` is a **maximal order coupling** of `μ` and `ν` if `π` couples `μ` and
`ν` and attains `ennrealOrderCouplingSup μ ν` on `{z : E × E | z.1 ≤ z.2}`. -/
def IsMaximalOrderCoupling (π : Measure (E × E)) (μ ν : Measure E) : Prop :=
  IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν

/-- Definitional unfolding of `ProbabilityTheory.IsMaximalOrderCoupling`. -/
theorem isMaximalOrderCoupling_def (π : Measure (E × E)) (μ ν : Measure E) :
    IsMaximalOrderCoupling π μ ν =
      (IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν) := by
  rfl

/-- Defining characterization of `ProbabilityTheory.IsMaximalOrderCoupling`. -/
theorem isMaximalOrderCoupling_iff {π : Measure (E × E)} {μ ν : Measure E} :
    IsMaximalOrderCoupling π μ ν ↔
      IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν := by
  rfl

/-- Every maximal order coupling of `μ` and `ν` is a coupling of `μ` and `ν`. -/
theorem IsMaximalOrderCoupling.isCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) : IsCoupling π μ ν :=
  h.1

/-- A maximal order coupling attains `ennrealOrderCouplingSup μ ν` on `{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMaximalOrderCoupling.measure_le_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) :
    π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν :=
  h.2

/-- A maximal order coupling attains `orderCouplingSup μ ν` in real measure on
`{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMaximalOrderCoupling.measureReal_le_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) :
    π.real {z : E × E | z.1 ≤ z.2} = orderCouplingSup μ ν := by
  rw [measureReal_def, h.measure_le_eq, orderCouplingSup_def]

/-- Every coupling `π` of `μ` and `ν` assigns `ℝ≥0∞`-mass at most `ennrealOrderCouplingSup μ ν` to
`{z : E × E | z.1 ≤ z.2}`. -/
theorem measure_le_ennrealOrderCouplingSup {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) :
    π {z : E × E | z.1 ≤ z.2} ≤ ennrealOrderCouplingSup μ ν := by
  rw [ennrealOrderCouplingSup_def]
  exact le_iSup₂ (f := fun σ (_ : IsCoupling σ μ ν) ↦ σ {z : E × E | z.1 ≤ z.2}) π hπ

/-- Any common upper bound on `π {z : E × E | z.1 ≤ z.2}` across couplings `π` of `μ` and `ν`
bounds `ennrealOrderCouplingSup μ ν`. -/
theorem ennrealOrderCouplingSup_le {μ ν : Measure E} {a : ℝ≥0∞}
    (h : ∀ π, IsCoupling π μ ν → π {z : E × E | z.1 ≤ z.2} ≤ a) :
    ennrealOrderCouplingSup μ ν ≤ a := by
  rw [ennrealOrderCouplingSup_def]
  exact iSup₂_le h

/-- A plan `π` is a maximal order coupling of `μ` and `ν` if and only if it couples `μ` and `ν` and
maximizes `σ {z : E × E | z.1 ≤ z.2}` over all couplings `σ` of `μ` and `ν`. -/
theorem isMaximalOrderCoupling_iff_forall_isCoupling_le {π : Measure (E × E)} {μ ν : Measure E} :
    IsMaximalOrderCoupling π μ ν ↔
      IsCoupling π μ ν ∧
        ∀ σ, IsCoupling σ μ ν → σ {z : E × E | z.1 ≤ z.2} ≤ π {z : E × E | z.1 ≤ z.2} := by
  refine ⟨fun h ↦ ⟨h.isCoupling, fun σ hσ ↦ ?_⟩, fun ⟨hπ, hmax⟩ ↦ ⟨hπ, ?_⟩⟩
  · exact (measure_le_ennrealOrderCouplingSup hσ).trans_eq h.measure_le_eq.symm
  · exact le_antisymm (measure_le_ennrealOrderCouplingSup hπ) (ennrealOrderCouplingSup_le hmax)

/-- When `μ` and `ν` admit no coupling, `ennrealOrderCouplingSup μ ν = 0`. -/
theorem ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling {μ ν : Measure E}
    (h : ¬ ∃ π, IsCoupling π μ ν) :
    ennrealOrderCouplingSup μ ν = 0 :=
  nonpos_iff_eq_zero.1 <| ennrealOrderCouplingSup_le fun _ hπ ↦ absurd ⟨_, hπ⟩ h

/-- `ennrealOrderCouplingSup μ ν` is bounded above by the total mass `μ Set.univ`. -/
theorem ennrealOrderCouplingSup_le_measure_univ_left (μ ν : Measure E) :
    ennrealOrderCouplingSup μ ν ≤ μ Set.univ :=
  ennrealOrderCouplingSup_le fun _ hπ ↦
    (measure_mono (subset_univ _)).trans_eq hπ.measure_univ_left.symm

/-- When `μ` is a finite measure, `ennrealOrderCouplingSup μ ν` is finite. -/
theorem ennrealOrderCouplingSup_ne_top (μ ν : Measure E) [IsFiniteMeasure μ] :
    ennrealOrderCouplingSup μ ν ≠ ⊤ :=
  ((ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_lt (measure_lt_top μ univ)).ne

/-- When `μ` is a probability measure, `ennrealOrderCouplingSup μ ν ≤ 1`. -/
theorem ennrealOrderCouplingSup_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] :
    ennrealOrderCouplingSup μ ν ≤ 1 :=
  (ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_eq measure_univ

/-- When `μ` is a finite measure, every coupling `π` of `μ` and `ν` satisfies
`π.real {z : E × E | z.1 ≤ z.2} ≤ orderCouplingSup μ ν`. -/
theorem measureReal_le_orderCouplingSup {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    π.real {z : E × E | z.1 ≤ z.2} ≤ orderCouplingSup μ ν := by
  rw [measureReal_def, orderCouplingSup_def]
  exact ENNReal.toReal_mono (ennrealOrderCouplingSup_ne_top μ ν)
    (measure_le_ennrealOrderCouplingSup hπ)

/-- `orderCouplingSup μ ν` is always nonnegative. -/
theorem orderCouplingSup_nonneg (μ ν : Measure E) :
    0 ≤ orderCouplingSup μ ν := by
  rw [orderCouplingSup_def]
  exact ENNReal.toReal_nonneg

/-- When `μ` is a probability measure, `orderCouplingSup μ ν ≤ 1`. -/
theorem orderCouplingSup_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] :
    orderCouplingSup μ ν ≤ 1 := by
  rw [orderCouplingSup_def]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (ennrealOrderCouplingSup_le_one μ ν)

/-- **Universal upper-set bound on in-order coupling mass.** For any coupling `π` of `μ` and `ν`
and any measurable upper set `U : Set E`, `π {z : E × E | z.1 ≤ z.2} ≤ μ Uᶜ + ν U`. -/
theorem measure_le_compl_add_upperSet {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) {U : Set E} (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    π {z : E × E | z.1 ≤ z.2} ≤ μ Uᶜ + ν U := by
  calc
    π {z : E × E | z.1 ≤ z.2} ≤ π ((Uᶜ ×ˢ univ) ∪ (univ ×ˢ U)) := by
      refine measure_mono fun z hz ↦ ?_
      by_cases hz1 : z.1 ∈ U
      · exact Or.inr ⟨mem_univ z.1, hU_upper hz hz1⟩
      · exact Or.inl ⟨hz1, mem_univ z.2⟩
    _ ≤ π (Uᶜ ×ˢ univ) + π (univ ×ˢ U) := measure_union_le _ _
    _ = μ Uᶜ + ν U := by rw [hπ.measure_prod_univ hU_meas.compl, hπ.measure_univ_prod hU_meas]

/-- For any measurable upper set `U : Set E`, `ennrealOrderCouplingSup μ ν ≤ μ Uᶜ + ν U`. -/
theorem ennrealOrderCouplingSup_le_compl_add_upperSet (μ ν : Measure E) {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    ennrealOrderCouplingSup μ ν ≤ μ Uᶜ + ν U :=
  ennrealOrderCouplingSup_le fun _ hπ ↦ measure_le_compl_add_upperSet hπ hU_meas hU_upper

/-- For probability measures `μ` and `ν` and any measurable upper set `U`, the upper-set excess
`μ.real U - ν.real U` is bounded above by `1 - orderCouplingSup μ ν`. -/
theorem measureReal_upperSet_sub_le_one_sub_orderCouplingSup (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    μ.real U - ν.real U ≤ 1 - orderCouplingSup μ ν := by
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ Uᶜ, measure_ne_top ν U⟩)
    (ennrealOrderCouplingSup_le_compl_add_upperSet μ ν hU_meas hU_upper)
  rw [ENNReal.toReal_add (measure_ne_top μ Uᶜ) (measure_ne_top ν U), ← orderCouplingSup_def,
    ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub hU_meas] at hle
  linarith

/-- Every monotone coupling `π` of `μ` and `ν` is automatically a maximal order coupling of `μ` and
`ν`, attaining full mass `μ Set.univ` on `{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMonotoneCoupling.isMaximalOrderCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) :
    IsMaximalOrderCoupling π μ ν := by
  have hnull : π {z : E × E | z.1 ≤ z.2}ᶜ = 0 := ae_iff.1 hπ.ae_le
  have huniv : π {z : E × E | z.1 ≤ z.2} = μ univ := by
    refine le_antisymm
      ((measure_mono (subset_univ _)).trans_eq hπ.isCoupling.measure_univ_left.symm) ?_
    calc
      μ univ = π univ := hπ.isCoupling.measure_univ_left
      _ = π ({z : E × E | z.1 ≤ z.2} ∪ {z : E × E | z.1 ≤ z.2}ᶜ) := by rw [union_compl_self]
      _ ≤ π {z : E × E | z.1 ≤ z.2} + π {z : E × E | z.1 ≤ z.2}ᶜ := measure_union_le _ _
      _ = π {z : E × E | z.1 ≤ z.2} := by rw [hnull, add_zero]
  refine ⟨hπ.isCoupling, le_antisymm (measure_le_ennrealOrderCouplingSup hπ.isCoupling) ?_⟩
  exact (ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_eq huniv.symm

/-- **Primal complement identity (`ℝ≥0∞`).** When `μ` is a probability measure and the order graph
`{z : E × E | z.1 ≤ z.2}` is measurable,
`ennrealOrderCouplingSup μ ν = 1 - transportCost (orderOffGraphCost E) μ ν`. -/
theorem ennrealOrderCouplingSup_eq_one_sub_transportCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    ennrealOrderCouplingSup μ ν = 1 - transportCost (orderOffGraphCost E) μ ν := by
  by_cases hex : ∃ π, IsCoupling π μ ν
  · refine le_antisymm ?_ ?_
    · refine ennrealOrderCouplingSup_le fun π hπ ↦ ?_
      let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hle : transportCost (orderOffGraphCost E) μ ν ≤ 1 - π {z : E × E | z.1 ≤ z.2} := by
        simpa only [lintegral_orderOffGraphCost π h_meas, prob_compl_eq_one_sub h_meas] using
          transportCost_le_lintegral hπ (orderOffGraphCost E)
      calc
        π {z : E × E | z.1 ≤ z.2}
          = 1 - (1 - π {z : E × E | z.1 ≤ z.2}) :=
            (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
        _ ≤ 1 - transportCost (orderOffGraphCost E) μ ν := tsub_le_tsub_left hle 1
    · set s := ennrealOrderCouplingSup μ ν
      have hs_le : s ≤ 1 := ennrealOrderCouplingSup_le_one μ ν
      have hle_cost : 1 - s ≤ transportCost (orderOffGraphCost E) μ ν := by
        refine le_transportCost fun π hπ ↦ ?_
        let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        rw [lintegral_orderOffGraphCost π h_meas, prob_compl_eq_one_sub h_meas]
        exact tsub_le_tsub_left (measure_le_ennrealOrderCouplingSup hπ) 1
      calc
        1 - transportCost (orderOffGraphCost E) μ ν ≤ 1 - (1 - s) :=
          tsub_le_tsub_left hle_cost 1
        _ = s := ENNReal.sub_sub_cancel ENNReal.one_ne_top hs_le
  · rw [ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling hex,
      transportCost_eq_top_of_not_exists_isCoupling hex, ENNReal.sub_top]

/-- When `μ` and `ν` are probability measures and `{z : E × E | z.1 ≤ z.2}` is measurable,
`transportCost (orderOffGraphCost E) μ ν = 1 - ennrealOrderCouplingSup μ ν`. -/
theorem transportCost_orderOffGraphCost_eq_one_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    transportCost (orderOffGraphCost E) μ ν = 1 - ennrealOrderCouplingSup μ ν := by
  have hcost_le : transportCost (orderOffGraphCost E) μ ν ≤ 1 := by
    refine (transportCost_le_lintegral (isCoupling_prod μ ν) _).trans ?_
    rw [lintegral_orderOffGraphCost _ h_meas]
    exact prob_le_one
  rw [ennrealOrderCouplingSup_eq_one_sub_transportCost h_meas,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hcost_le]

/-- Real-valued complement identity between `orderCouplingSup μ ν` and
`(transportCost (orderOffGraphCost E) μ ν).toReal` for probability measures. -/
theorem orderCouplingSup_eq_one_sub_toReal_transportCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    orderCouplingSup μ ν = 1 - (transportCost (orderOffGraphCost E) μ ν).toReal := by
  have hcost_le : transportCost (orderOffGraphCost E) μ ν ≤ 1 := by
    rw [transportCost_orderOffGraphCost_eq_one_sub h_meas]
    exact tsub_le_self
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_eq_one_sub_transportCost h_meas,
    ENNReal.toReal_sub_of_le hcost_le ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **Equivalence with optimal Kantorovich couplings.** When `μ` is finite and
`{z : E × E | z.1 ≤ z.2}` is measurable, `π` is a maximal order coupling of `μ` and `ν` if and only
if `π` is an optimal coupling for `orderOffGraphCost E`. -/
theorem isMaximalOrderCoupling_iff_isOptimalCoupling {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    IsMaximalOrderCoupling π μ ν ↔ IsOptimalCoupling (orderOffGraphCost E) π μ ν := by
  rw [isMaximalOrderCoupling_iff_forall_isCoupling_le, isOptimalCoupling_iff]
  refine and_congr_right fun hπ ↦ forall₂_congr fun σ hσ ↦ ?_
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsFiniteMeasure σ := hσ.isFiniteMeasure
  have hπ_le : π {z : E × E | z.1 ≤ z.2} ≤ μ univ :=
    (measure_mono (subset_univ _)).trans_eq hπ.measure_univ_left.symm
  have hσ_le : σ {z : E × E | z.1 ≤ z.2} ≤ μ univ :=
    (measure_mono (subset_univ _)).trans_eq hσ.measure_univ_left.symm
  rw [lintegral_orderOffGraphCost π h_meas, lintegral_orderOffGraphCost σ h_meas,
    measure_compl h_meas (measure_ne_top π _), measure_compl h_meas (measure_ne_top σ _),
    ← hπ.measure_univ_left, ← hσ.measure_univ_left]
  refine ⟨fun hle ↦ tsub_le_tsub_left hle (μ univ), fun hle ↦ ?_⟩
  calc
    σ {z : E × E | z.1 ≤ z.2}
      = μ univ - (μ univ - σ {z : E × E | z.1 ≤ z.2}) :=
        (ENNReal.sub_sub_cancel (measure_ne_top μ univ) hσ_le).symm
    _ ≤ μ univ - (μ univ - π {z : E × E | z.1 ≤ z.2}) := tsub_le_tsub_left hle (μ univ)
    _ = π {z : E × E | z.1 ≤ z.2} :=
        ENNReal.sub_sub_cancel (measure_ne_top μ univ) hπ_le

/-- For bundled probability measures `μ, ν : ProbabilityMeasure E`, `ennrealOrderCouplingSup` equals
the supremum over bundled probability couplings `π : TauCeti.Coupling μ ν`. -/
theorem ennrealOrderCouplingSup_eq_iSup_coupling (μ ν : ProbabilityMeasure E) :
    ennrealOrderCouplingSup μ.toMeasure ν.toMeasure =
      ⨆ π : Coupling μ ν, π.val.toMeasure {z : E × E | z.1 ≤ z.2} := by
  refine le_antisymm (ennrealOrderCouplingSup_le fun π hπ ↦ ?_)
    (iSup_le fun π ↦ measure_le_ennrealOrderCouplingSup π.property)
  exact le_iSup (fun σ : Coupling μ ν ↦ σ.val.toMeasure {z : E × E | z.1 ≤ z.2})
    ⟨⟨π, hπ.isProbabilityMeasure⟩, hπ⟩

/-- For bundled probability measures `μ, ν : ProbabilityMeasure E`, `orderCouplingSup` equals the
real supremum over `π : TauCeti.Coupling μ ν`. -/
theorem orderCouplingSup_eq_iSup_coupling (μ ν : ProbabilityMeasure E) :
    orderCouplingSup μ.toMeasure ν.toMeasure =
      ⨆ π : Coupling μ ν, π.val.toMeasure.real {z : E × E | z.1 ≤ z.2} := by
  have hbdd : BddAbove (range fun π : Coupling μ ν ↦
      π.val.toMeasure.real {z : E × E | z.1 ≤ z.2}) :=
    ⟨1, forall_mem_range.2 fun π ↦
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one⟩
  refine le_antisymm ?_
    (ciSup_le fun π ↦ measureReal_le_orderCouplingSup π.property)
  set b : ℝ := ⨆ π : Coupling μ ν, π.val.toMeasure.real {z : E × E | z.1 ≤ z.2}
  have hb0 : 0 ≤ b :=
    measureReal_nonneg.trans (le_ciSup hbdd (Coupling.prod μ ν))
  have hsup_le : ennrealOrderCouplingSup μ.toMeasure ν.toMeasure ≤ ENNReal.ofReal b := by
    rw [ennrealOrderCouplingSup_eq_iSup_coupling]
    refine iSup_le fun π ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd π)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq (ENNReal.toReal_ofReal hb0)

end OrderCouplingSup

/-! ### Upper-Set Discrepancy -/

section UpperSetDiscrepancy

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- The **upper-set discrepancy** between two measures `μ` and `ν`: the supremum of
`μ.real I - ν.real I` over all measurable upper sets `I`. -/
noncomputable def upperSetDiscrepancy (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I}

/-- Definitional unfolding of `upperSetDiscrepancy`. -/
theorem upperSetDiscrepancy_def (μ ν : Measure S) :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by
  rfl

private lemma bddAbove_upperSetDiscrepancy_set (μ ν : Measure S) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = μ.real I - ν.real I} := by
  refine ⟨μ.real univ, ?_⟩
  rintro _ ⟨I, -, -, rfl⟩
  linarith [measureReal_mono (μ := μ) (subset_univ I), measureReal_nonneg (μ := ν) (s := I)]

/-- Every measurable upper set `I` satisfies `μ.real I - ν.real I ≤ upperSetDiscrepancy μ ν` when
`μ` is finite. -/
theorem measureReal_sub_le_upperSetDiscrepancy {μ ν : Measure S} [IsFiniteMeasure μ]
    {I : Set S} (hI_meas : MeasurableSet I) (hI_upper : IsUpperSet I) :
    μ.real I - ν.real I ≤ upperSetDiscrepancy μ ν :=
  le_csSup (bddAbove_upperSetDiscrepancy_set μ ν) ⟨I, hI_meas, hI_upper, rfl⟩

/-- The upper-set discrepancy is nonnegative for any finite measure `μ`. -/
theorem upperSetDiscrepancy_nonneg (μ ν : Measure S) [IsFiniteMeasure μ] :
    0 ≤ upperSetDiscrepancy μ ν := by
  simpa using measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) .empty isUpperSet_empty

/-- For a probability measure `μ`, the upper-set discrepancy is at most `1`. -/
theorem upperSetDiscrepancy_le_one (μ ν : Measure S) [IsProbabilityMeasure μ] :
    upperSetDiscrepancy μ ν ≤ 1 := by
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, -, -, rfl⟩
  linarith [probReal_univ (μ := μ) ▸ measureReal_mono (μ := μ) (subset_univ I),
    measureReal_nonneg (μ := ν) (s := I)]

/-- For probability measures `μ` and `ν`, `upperSetDiscrepancy μ ν ≤ 1 - orderCouplingSup μ ν`. -/
theorem upperSetDiscrepancy_le_one_sub_orderCouplingSup (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperSetDiscrepancy μ ν ≤ 1 - orderCouplingSup μ ν := by
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI_meas, hI_upper, rfl⟩
  exact measureReal_upperSet_sub_le_one_sub_orderCouplingSup μ ν hI_meas hI_upper

/-- Universal upper bound on the order-graph mass of any coupling of two probability measures. -/
theorem measureReal_orderGraph_le_one_sub_upperSetDiscrepancy {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (S × S)} (hσ : IsCoupling σ μ ν) (hG : MeasurableSet (orderGraph S)) :
    σ.real (orderGraph S) ≤ 1 - upperSetDiscrepancy μ ν := by
  let _ := hG
  have h1 : σ.real (orderGraph S) ≤ orderCouplingSup μ ν := measureReal_le_orderCouplingSup hσ
  have h2 := upperSetDiscrepancy_le_one_sub_orderCouplingSup μ ν
  linarith

/-- Under stochastic dominance, `upperSetDiscrepancy μ ν = 0`. -/
theorem upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hdom : IsStochasticallyDominated μ ν) :
    upperSetDiscrepancy μ ν = 0 :=
  le_antisymm
    (csSup_le ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
      fun _ ⟨I, hI, hUp, hr⟩ ↦ hr ▸ by
        have hle : μ.real I ≤ ν.real I :=
          ENNReal.toReal_mono (measure_ne_top ν I) (hdom.measure_upperSet_le hI hUp)
        linarith)
    (upperSetDiscrepancy_nonneg μ ν)

private lemma isStochasticallyDominated_of_upperSetDiscrepancy_nonpos {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    (hdisc : upperSetDiscrepancy μ ν ≤ 0) :
    IsStochasticallyDominated μ ν := by
  rw [isStochasticallyDominated_iff]
  refine ⟨hmass, fun I hI_meas hI_upper ↦ ?_⟩
  have hreal : μ.real I ≤ ν.real I := by
    linarith [measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) hI_meas hI_upper]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ I) (measure_ne_top ν I)).1 hreal

end UpperSetDiscrepancy

/-! ### Attainment and Strassen's Theorem on Polish Borel Spaces -/

section PolishStrassen

private lemma measureReal_add_compl {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {A : Set S} (hA : MeasurableSet A) :
    μ.real A + μ.real Aᶜ = μ.real univ := by
  have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hA)
  rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)] at h

private lemma measureReal_sdiff_compact_bound {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {A K : Set S} (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε)
    (hdiff : μ (A \ K) < ENNReal.ofReal ε) : μ.real A ≤ μ.real K + ε := by
  have h1 : μ A ≤ μ K + ENNReal.ofReal ε := by
    calc μ A = μ (K ∪ (A \ K)) := by rw [union_sdiff_cancel hKA]
      _ ≤ μ K + μ (A \ K) := measure_union_le _ _
      _ ≤ μ K + ENNReal.ofReal ε := add_le_add_right hdiff.le _
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h2

private lemma integrableOn_measureReal_superlevel {S : Type*} [MeasurableSpace S] (ρ : Measure S)
    [IsProbabilityMeasure ρ] (w : S → ℝ) :
    IntegrableOn (fun t : ℝ ↦ ρ.real {x | t ≤ w x}) (Ioc 0 1) volume :=
  Integrable.of_bound
    (Antitone.measurable fun _ _ hst ↦
      measure_mono fun _ hx ↦ hst.trans hx).ennreal_toReal.aestronglyMeasurable
    1 (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := ρ)]
      exact measureReal_mono (subset_univ _))

section TopologicalDiscrepancy

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- `upperSetDiscrepancy μ ν` equals the supremum over closed upper sets. -/
theorem upperSetDiscrepancy_eq_sSup_isClosed_isUpperSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ C : Set S, IsClosed C ∧ IsUpperSet C ∧ r = μ.real C - ν.real C} := by
  have hbdd :
      BddAbove {r : ℝ | ∃ C : Set S, IsClosed C ∧ IsUpperSet C ∧ r = μ.real C - ν.real C} := by
    refine ⟨μ.real univ, ?_⟩
    rintro _ ⟨C, -, -, rfl⟩
    linarith [measureReal_mono (μ := μ) (subset_univ C), measureReal_nonneg (μ := ν) (s := C)]
  refine le_antisymm ?_ (csSup_le ⟨0, ∅, isClosed_empty, isUpperSet_empty, by simp⟩
    fun _ ⟨C, hC, hUp, hr⟩ ↦ hr ▸ measureReal_sub_le_upperSetDiscrepancy hC.measurableSet hUp)
  refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
  rintro _ ⟨I, hI_meas, hI_upper, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hKI, hK_comp, -, hdiff⟩ :=
    hI_meas.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ I) (ENNReal.ofReal_pos.2 hε).ne'
  have hmem := le_csSup hbdd ⟨upperClosure K, hK_comp.isClosed_upperClosure, UpperSet.upper _, rfl⟩
  linarith [measureReal_sdiff_compact_bound hKI hε hdiff,
    measureReal_mono (μ := μ) (subset_upperClosure (s := K)),
    measureReal_mono (μ := ν) (upperClosure_min hKI hI_upper)]

/-- `upperSetDiscrepancy μ ν` equals the supremum over closed lower sets when `μ univ = ν univ`. -/
theorem upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ D : Set S, IsClosed D ∧ IsLowerSet D ∧ r = ν.real D - μ.real D} := by
  have hmass_real : μ.real univ = ν.real univ := congrArg ENNReal.toReal hmass
  have hbdd :
      BddAbove {r : ℝ | ∃ D : Set S, IsClosed D ∧ IsLowerSet D ∧ r = ν.real D - μ.real D} := by
    refine ⟨ν.real univ, ?_⟩
    rintro _ ⟨D, -, -, rfl⟩
    linarith [measureReal_mono (μ := ν) (subset_univ D), measureReal_nonneg (μ := μ) (s := D)]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ∅, .empty, isUpperSet_empty, by simp⟩ ?_
    rintro _ ⟨I, hI_meas, hI_upper, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hKIc, hK_comp, -, hdiff⟩ := hI_meas.compl.exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top ν Iᶜ) (ENNReal.ofReal_pos.2 hε).ne'
    have hmem := le_csSup hbdd
      ⟨lowerClosure K, IsCompact.isClosed_upperClosure (α := Sᵒᵈ) hK_comp, LowerSet.lower _, rfl⟩
    linarith [measureReal_sdiff_compact_bound hKIc hε hdiff,
      measureReal_mono (μ := ν) (subset_lowerClosure (s := K)),
      measureReal_mono (μ := μ) (lowerClosure_min hKIc hI_upper.compl),
      measureReal_add_compl (μ := μ) hI_meas, measureReal_add_compl (μ := ν) hI_meas]
  · refine csSup_le ⟨0, ∅, isClosed_empty, isLowerSet_empty, by simp⟩ ?_
    rintro _ ⟨D, hD_cl, hD_low, rfl⟩
    linarith [measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν)
      hD_cl.isOpen_compl.measurableSet hD_low.compl,
      measureReal_add_compl (μ := μ) hD_cl.measurableSet,
      measureReal_add_compl (μ := ν) hD_cl.measurableSet]

/-- `upperSetDiscrepancy μ ν` equals the supremum over open upper sets when `μ univ = ν univ`. -/
theorem upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ U : Set S, IsOpen U ∧ IsUpperSet U ∧ r = μ.real U - ν.real U} := by
  have hmass_real : μ.real univ = ν.real univ := congrArg ENNReal.toReal hmass
  rw [upperSetDiscrepancy_eq_sSup_isClosed_isLowerSet μ ν hmass]
  congr 1; ext r; constructor
  · rintro ⟨D, hD_cl, hD_low, rfl⟩
    exact ⟨Dᶜ, hD_cl.isOpen_compl, hD_low.compl, by
      linarith [measureReal_add_compl (μ := μ) hD_cl.measurableSet,
        measureReal_add_compl (μ := ν) hD_cl.measurableSet]⟩
  · rintro ⟨U, hU_op, hU_up, rfl⟩
    exact ⟨Uᶜ, hU_op.isClosed_compl, hU_up.compl, by
      linarith [measureReal_add_compl (μ := μ) hU_op.measurableSet,
        measureReal_add_compl (μ := ν) hU_op.measurableSet]⟩

end TopologicalDiscrepancy

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [Preorder E] [OrderClosedTopology E]

private lemma kantorovichDualValue_le_upperSetDiscrepancy [PolishSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (φ ψ : E →ᵇ ℝ)
    (hfeas : DualFeasible (fun z : E × E ↦ (orderOffGraphCost E z : EReal)) φ ψ) :
    kantorovichDualValue μ ν φ ψ ≤ upperSetDiscrepancy μ ν := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ
  have hfeas_le : ∀ x y : E, x ≤ y → φ x + ψ y ≤ 0 := fun x y hxy ↦ by
    have h := hfeas.ofReal_add_le x y
    rwa [orderOffGraphCost_of_le (z := (x, y)) hxy, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  have hfeas_all : ∀ x y : E, φ x + ψ y ≤ 1 := fun x y ↦
    ENNReal.ofReal_le_one.1 ((hfeas.ofReal_add_le x y).trans (orderOffGraphCost_le_one E (x, y)))
  have hψ_bdd : BddBelow (range fun y ↦ -ψ y) := by
    obtain ⟨C, hC⟩ := ψ.isBounded_range.subset_closedBall 0
    refine ⟨-C, fun _ ⟨y, hy⟩ ↦ hy ▸ ?_⟩
    linarith [(abs_le.1 (Real.norm_eq_abs (ψ y) ▸ mem_closedBall_zero_iff.1 (hC ⟨y, rfl⟩))).2]
  set b : ℝ := sInf (range fun y ↦ -ψ y)
  have hb_le : ∀ y : E, b ≤ -ψ y := fun y ↦ csInf_le hψ_bdd ⟨y, rfl⟩
  have hφ_le_b1 : ∀ x : E, φ x ≤ b + 1 := fun x ↦ by
    linarith [show φ x - 1 ≤ b from le_csInf (range_nonempty _)
      fun _ ⟨y, hy⟩ ↦ hy ▸ by linarith [hfeas_all x y]]
  let u : E → ℝ := fun x ↦ max (φ x) b - b
  let v : E → ℝ := fun y ↦ min (-ψ y) (b + 1) - b
  have hu_cont : Continuous u := (φ.continuous.max continuous_const).sub continuous_const
  have hv_cont : Continuous v := (ψ.continuous.neg.min continuous_const).sub continuous_const
  have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦ sub_nonneg.2 (le_max_right _ _)
  have hu_le1 : ∀ x, u x ≤ 1 := fun x ↦ by
    dsimp only [u]; linarith [max_le (hφ_le_b1 x) (by linarith : b ≤ b + 1)]
  have hv_nn : ∀ y, 0 ≤ v y := fun y ↦ sub_nonneg.2 (le_min (hb_le y) (by linarith))
  have hv_le1 : ∀ y, v y ≤ 1 := fun y ↦ by dsimp only [v]; linarith [min_le_right (-ψ y) (b + 1)]
  have huv_le : ∀ x y : E, x ≤ y → u x ≤ v y := fun x y hxy ↦ by
    dsimp only [u, v]
    linarith [le_min (max_le (by linarith [hfeas_le x y hxy]) (hb_le y))
      (max_le (hφ_le_b1 x) (by linarith))]
  have hu_int : Integrable u μ := Integrable.of_bound hu_cont.aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn x)]; exact hu_le1 x)
  have hv_int : Integrable v ν := Integrable.of_bound hv_cont.aestronglyMeasurable 1
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn y)]; exact hv_le1 y)
  have hdual_le_uv : kantorovichDualValue μ ν φ ψ ≤ ∫ x, u x ∂μ - ∫ y, v y ∂ν := by
    rw [kantorovichDualValue_def]
    have h1 : ∫ x, φ x ∂μ ≤ ∫ x, (u x + b) ∂μ :=
      integral_mono (φ.integrable μ) (hu_int.add (integrable_const b))
        fun x ↦ by dsimp only [u]; linarith [le_max_left (φ x) b]
    have h2 : ∫ y, ψ y ∂ν ≤ ∫ y, (-(v y + b)) ∂ν :=
      integral_mono (ψ.integrable ν) (hv_int.add (integrable_const b)).neg
        fun y ↦ by dsimp only [v]; linarith [min_le_left (-ψ y) (b + 1)]
    rw [integral_add hu_int (integrable_const b), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h1
    rw [integral_neg, integral_add hv_int (integrable_const b), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h2
    linarith
  refine hdual_le_uv.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨K, -, hK_comp, -, hK_diff⟩ := MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.2 hε).ne'
  have hKc_le : μ.real Kᶜ ≤ ε := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show μ Kᶜ ≤ ENNReal.ofReal ε by simpa [compl_eq_univ_sdiff] using hK_diff.le)
    rwa [ENNReal.toReal_ofReal hε.le] at h2
  have hpoint : ∀ t ∈ Ioc (0 : ℝ) 1,
      μ.real {x | t ≤ u x} ≤ ν.real {y | t ≤ v y} + (upperSetDiscrepancy μ ν + ε) := fun t _ ↦ by
    let C : Set E := upperClosure (K ∩ {x : E | t ≤ u x})
    have hC_cl : IsClosed C :=
      (hK_comp.inter_right (isClosed_le continuous_const hu_cont)).isClosed_upperClosure
    have hC_sub : C ⊆ {y : E | t ≤ v y} := fun y hy ↦ by
      obtain ⟨x, ⟨-, htx⟩, hxy⟩ := mem_upperClosure.1 hy
      exact htx.trans (huv_le x y hxy)
    have hsub : {x | t ≤ u x} ⊆ (K ∩ {x | t ≤ u x}) ∪ Kᶜ := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact .inl ⟨hxK, hx⟩
      · exact .inr hxK
    linarith [(measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _),
      measureReal_mono (μ := μ) (subset_upperClosure (s := K ∩ {x : E | t ≤ u x})),
      measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν) hC_cl.measurableSet
        (UpperSet.upper _), measureReal_mono (μ := ν) hC_sub]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ upperSetDiscrepancy μ ν + ε) (Ioc 0 1) volume :=
    integrableOn_const (by simp)
  have hint_le : ∫ t in Ioc (0 : ℝ) 1, μ.real {x | t ≤ u x} ≤
      ∫ t in Ioc (0 : ℝ) 1, (ν.real {y | t ≤ v y} + (upperSetDiscrepancy μ ν + ε)) :=
    setIntegral_mono_on (integrableOn_measureReal_superlevel μ u)
      ((integrableOn_measureReal_superlevel ν v).add hint_const) measurableSet_Ioc hpoint
  rw [integral_add (integrableOn_measureReal_superlevel ν v) hint_const, setIntegral_const,
    Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul,
    ← hu_int.integral_eq_integral_Ioc_meas_le (.of_forall hu_nn) (.of_forall hu_le1),
    ← hv_int.integral_eq_integral_Ioc_meas_le (.of_forall hv_nn) (.of_forall hv_le1)] at hint_le
  linarith

variable [PolishSpace E]

/-- **Attainment of maximal order couplings on Polish Borel spaces.** For any Borel probability
measures `μ` and `ν` on a Polish preordered space `E` with `OrderClosedTopology E`, there exists a
maximal order coupling `π` of `μ` and `ν`. -/
theorem exists_isMaximalOrderCoupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (E × E), IsMaximalOrderCoupling π μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν (lowerSemicontinuous_orderOffGraphCost E)
  exact ⟨π, (isMaximalOrderCoupling_iff_isOptimalCoupling isClosed_le_prod.measurableSet).2 hπ⟩

/-- Bundled `TauCeti.Coupling` attainment of maximal order couplings on Polish Borel spaces. -/
theorem exists_coupling_isMaximalOrderCoupling (μ ν : ProbabilityMeasure E) :
    ∃ π : Coupling μ ν, IsMaximalOrderCoupling π.val.toMeasure μ.toMeasure ν.toMeasure := by
  obtain ⟨π, hπ⟩ := exists_isMaximalOrderCoupling μ.toMeasure ν.toMeasure
  exact ⟨⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ.isCoupling⟩, hπ⟩

/-- **Weak compactness of maximal order couplings on Polish Borel spaces.** For Borel probability
measures `μ` and `ν` on `E`, the set of probability plans attaining `ennrealOrderCouplingSup μ ν` is
compact in `ProbabilityMeasure (E × E)`. -/
theorem isCompact_setOfPred_isMaximalOrderCoupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCompact {π : ProbabilityMeasure (E × E) | IsMaximalOrderCoupling π.toMeasure μ ν} := by
  have hset : {π : ProbabilityMeasure (E × E) | IsMaximalOrderCoupling π.toMeasure μ ν} =
      {π : ProbabilityMeasure (E × E) |
        IsOptimalCoupling (orderOffGraphCost E) π.toMeasure μ ν} := by
    ext π; exact isMaximalOrderCoupling_iff_isOptimalCoupling isClosed_le_prod.measurableSet
  rw [hset]
  exact isCompact_setOfPred_isOptimalCoupling isTightMeasureSet_singleton
    isTightMeasureSet_singleton (lowerSemicontinuous_orderOffGraphCost E)

/-- **Kantorovich duality identity for `orderOffGraphCost` on Polish spaces.** For Borel
probability measures `μ` and `ν` on a preordered Polish space `E` with `OrderClosedTopology E`,
`transportCost (orderOffGraphCost E) μ ν = ENNReal.ofReal (upperSetDiscrepancy μ ν)`. -/
theorem transportCost_orderOffGraphCost_eq_ofReal_upperSetDiscrepancy (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportCost (orderOffGraphCost E) μ ν = ENNReal.ofReal (upperSetDiscrepancy μ ν) := by
  refine le_antisymm ?_ ?_
  · exact (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) (lowerSemicontinuous_orderOffGraphCost E)).2 fun _ ⟨φ, ψ, hfeas, hr⟩ ↦
        hr ▸ ENNReal.ofReal_le_ofReal (kantorovichDualValue_le_upperSetDiscrepancy μ ν φ ψ hfeas)
  · have hcost_ne_top : transportCost (orderOffGraphCost E) μ ν ≠ ⊤ := by
      rw [transportCost_orderOffGraphCost_eq_one_sub isClosed_le_prod.measurableSet]
      exact (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_toReal hcost_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [upperSetDiscrepancy_le_one_sub_orderCouplingSup μ ν,
      orderCouplingSup_eq_one_sub_toReal_transportCost
        (μ := μ) (ν := ν) isClosed_le_prod.measurableSet]

/-- **Dual formula for `ennrealOrderCouplingSup` on Polish spaces.** -/
theorem ennrealOrderCouplingSup_eq_one_sub_ofReal_upperSetDiscrepancy (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ennrealOrderCouplingSup μ ν = 1 - ENNReal.ofReal (upperSetDiscrepancy μ ν) := by
  rw [ennrealOrderCouplingSup_eq_one_sub_transportCost isClosed_le_prod.measurableSet,
    transportCost_orderOffGraphCost_eq_ofReal_upperSetDiscrepancy]

/-- **Dual formula for `orderCouplingSup` on Polish spaces.** -/
theorem orderCouplingSup_eq_one_sub_upperSetDiscrepancy (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    orderCouplingSup μ ν = 1 - upperSetDiscrepancy μ ν := by
  have hle : ENNReal.ofReal (upperSetDiscrepancy μ ν) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (upperSetDiscrepancy_le_one μ ν)
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_eq_one_sub_ofReal_upperSetDiscrepancy,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (upperSetDiscrepancy_nonneg μ ν)]

/-- **Strassen's maximal order coupling theorem on Polish spaces.**
For any two Borel probability measures `μ, ν` on a preordered Polish space `S` with an
order-closed topology, there exists a coupling `π` of `μ` and `ν` maximizing `π.real (orderGraph S)`
and attaining `1 - upperSetDiscrepancy μ ν`. -/
theorem exists_max_order_coupling_polish {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] [Preorder S] [OrderClosedTopology S]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (S × S), IsCoupling π μ ν ∧
      π.real (orderGraph S) = 1 - upperSetDiscrepancy μ ν ∧
      ∀ σ : Measure (S × S), IsCoupling σ μ ν → σ.real (orderGraph S) ≤ π.real (orderGraph S) := by
  obtain ⟨π, hπ⟩ := exists_isMaximalOrderCoupling μ ν
  refine ⟨π, hπ.isCoupling, ?_, fun σ hσ ↦ ?_⟩
  · exact hπ.measureReal_le_eq.trans (orderCouplingSup_eq_one_sub_upperSetDiscrepancy μ ν)
  · exact (measureReal_le_orderCouplingSup hσ).trans_eq hπ.measureReal_le_eq.symm

/-- **Zero off-graph transport cost under stochastic dominance on Polish spaces.** If `μ` is a
Borel probability measure on a Polish preordered space `E` with `OrderClosedTopology E` and
`IsStochasticallyDominated μ ν`, then `transportCost (orderOffGraphCost E) μ ν = 0`. -/
theorem IsStochasticallyDominated.transportCost_orderOffGraphCost_eq_zero {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    transportCost (orderOffGraphCost E) μ ν = 0 := by
  let _ : IsProbabilityMeasure ν := hdom.isProbabilityMeasure_right
  rw [transportCost_orderOffGraphCost_eq_ofReal_upperSetDiscrepancy,
    upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated hdom, ENNReal.ofReal_zero]

/-- If `μ` is a Borel probability measure on a Polish preordered space with `OrderClosedTopology E`
and `IsStochasticallyDominated μ ν`, then `ennrealOrderCouplingSup μ ν = 1`. -/
theorem IsStochasticallyDominated.ennrealOrderCouplingSup_eq_one {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    ennrealOrderCouplingSup μ ν = 1 := by
  rw [ennrealOrderCouplingSup_eq_one_sub_transportCost isClosed_le_prod.measurableSet,
    hdom.transportCost_orderOffGraphCost_eq_zero, tsub_zero]

/-- If `μ` is a Borel probability measure on a Polish preordered space with `OrderClosedTopology E`
and `IsStochasticallyDominated μ ν`, then `orderCouplingSup μ ν = 1`. -/
theorem IsStochasticallyDominated.orderCouplingSup_eq_one {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    orderCouplingSup μ ν = 1 := by
  rw [orderCouplingSup_def, hdom.ennrealOrderCouplingSup_eq_one, ENNReal.toReal_one]

/-- **Polish Strassen characterization via `ennrealOrderCouplingSup`.** For a Borel probability
measure `μ` and any Borel measure `ν` on a Polish preordered space `E` with `OrderClosedTopology E`,
`ennrealOrderCouplingSup μ ν = 1` holds if and only if `IsStochasticallyDominated μ ν`. -/
theorem ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsProbabilityMeasure μ] :
    ennrealOrderCouplingSup μ ν = 1 ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun h1 ↦ ?_, fun hdom ↦ hdom.ennrealOrderCouplingSup_eq_one⟩
  have hex : ∃ π, IsCoupling π μ ν := by
    by_contra hnot
    have h0 := ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling hnot
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨π₀, hπ₀⟩ := hex
  let _ : IsProbabilityMeasure ν := hπ₀.isProbabilityMeasure_right
  obtain ⟨π, hπ⟩ := exists_isMaximalOrderCoupling μ ν
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hmono : IsMonotoneCoupling π μ ν := by
    refine isMonotoneCoupling_iff.2 ⟨hπ.isCoupling, ae_iff.2 ?_⟩
    change π {z : E × E | z.1 ≤ z.2}ᶜ = 0
    rw [prob_compl_eq_one_sub isClosed_le_prod.measurableSet, hπ.measure_le_eq, h1, tsub_self]
  exact hmono.isStochasticallyDominated

/-- **Polish Strassen characterization via `orderCouplingSup`.** For a Borel probability measure `μ`
and any Borel measure `ν` on a Polish preordered space `E` with `OrderClosedTopology E`,
`orderCouplingSup μ ν = 1` holds if and only if `IsStochasticallyDominated μ ν`. -/
theorem orderCouplingSup_eq_one_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsProbabilityMeasure μ] :
    orderCouplingSup μ ν = 1 ↔ IsStochasticallyDominated μ ν := by
  rw [← ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated, orderCouplingSup_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.toReal_one]⟩
  exact (ENNReal.toReal_eq_one_iff (ennrealOrderCouplingSup μ ν)).1 h

/-- **Strassen's Monotone Coupling Theorem on Polish Borel Spaces.** On a Polish Borel preordered
space `E` with `OrderClosedTopology E`, a finite Borel measure `μ` and a Borel measure `ν` admit a
monotone coupling `π` on `E × E` if and only if `IsStochasticallyDominated μ ν`. -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish {μ ν : Measure E}
    [IsFiniteMeasure μ] :
    (∃ π : Measure (E × E), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated, fun hdom ↦ ?_⟩
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.1 hm0,
      Measure.measure_univ_eq_zero.1 (hdom.measure_univ_eq.symm.trans hm0)]
    exact ⟨0, isMonotoneCoupling_zero⟩
  · let μ₀ : Measure E := m⁻¹ • μ
    let ν₀ : Measure E := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← hdom.measure_univ_eq] using hinv⟩
    obtain ⟨π₀, hπ₀⟩ := exists_isMaximalOrderCoupling μ₀ ν₀
    let _ : IsProbabilityMeasure π₀ := hπ₀.isCoupling.isProbabilityMeasure
    have hπ₀_mono : IsMonotoneCoupling π₀ μ₀ ν₀ := by
      refine isMonotoneCoupling_iff.2 ⟨hπ₀.isCoupling, ae_iff.2 ?_⟩
      change π₀ {z : E × E | z.1 ≤ z.2}ᶜ = 0
      rw [prob_compl_eq_one_sub isClosed_le_prod.measurableSet, hπ₀.measure_le_eq,
        (hdom.smul m⁻¹).ennrealOrderCouplingSup_eq_one, tsub_self]
    have hmul : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hm_top
    exact ⟨m • π₀,
      by simpa only [μ₀, ν₀, smul_smul, hmul, one_smul] using hπ₀_mono.smul m⟩

/-- **Strassen / Kamae–Krengel–O'Brien monotone coupling theorem on Polish spaces.** -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish'
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Preorder S] [OrderClosedTopology S] {μ ν : Measure S} [IsFiniteMeasure μ] :
    (∃ π : Measure (S × S), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν :=
  exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish

/-- Five-way equivalence (`List.TFAE`) for Polish Strassen duality on a Borel probability measure
`μ` and any Borel measure `ν`. -/
theorem tfae_isStochasticallyDominated_polish (μ ν : Measure E)
    [IsProbabilityMeasure μ] :
    [IsStochasticallyDominated μ ν,
      ∃ π : Measure (E × E), IsMonotoneCoupling π μ ν,
      ennrealOrderCouplingSup μ ν = 1,
      orderCouplingSup μ ν = 1,
      transportCost (orderOffGraphCost E) μ ν = 0].TFAE := by
  tfae_have 1 ↔ 2 := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish.symm
  tfae_have 1 ↔ 3 := ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated.symm
  tfae_have 1 ↔ 4 := orderCouplingSup_eq_one_iff_isStochasticallyDominated.symm
  tfae_have 1 → 5 := fun h1 ↦ h1.transportCost_orderOffGraphCost_eq_zero
  tfae_have 5 → 3 := fun h5 ↦ by
    rw [ennrealOrderCouplingSup_eq_one_sub_transportCost isClosed_le_prod.measurableSet, h5,
      tsub_zero]
  tfae_finish

section TopologicalDomination

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- On a preordered Polish Borel space with an order-closed topology, first-order stochastic
dominance for finite measures is completely determined by closed upper sets. -/
theorem isStochasticallyDominated_iff_forall_isClosed_isUpperSet
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ C : Set S, IsClosed C → IsUpperSet C → μ C ≤ ν C := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hC hUp ↦
    h.measure_upperSet_le hC.measurableSet hUp⟩, fun ⟨hmass, hcl⟩ ↦
    isStochasticallyDominated_of_upperSetDiscrepancy_nonpos hmass ?_⟩
  rw [upperSetDiscrepancy_eq_sSup_isClosed_isUpperSet]
  refine csSup_le ⟨0, ∅, isClosed_empty, isUpperSet_empty, by simp⟩
    fun _ ⟨C, hC, hUp, hr⟩ ↦ hr ▸ ?_
  have hle : μ.real C ≤ ν.real C := ENNReal.toReal_mono (measure_ne_top ν C) (hcl C hC hUp)
  linarith

/-- On a preordered Polish Borel space with an order-closed topology, first-order stochastic
dominance for finite measures is completely determined by open upper sets. -/
theorem isStochasticallyDominated_iff_forall_isOpen_isUpperSet
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ U : Set S, IsOpen U → IsUpperSet U → μ U ≤ ν U := by
  refine ⟨fun h ↦ ⟨h.measure_univ_eq, fun _ hU hUp ↦
    h.measure_upperSet_le hU.measurableSet hUp⟩, fun ⟨hmass, hop⟩ ↦
    isStochasticallyDominated_of_upperSetDiscrepancy_nonpos hmass ?_⟩
  rw [upperSetDiscrepancy_eq_sSup_isOpen_isUpperSet μ ν hmass]
  refine csSup_le ⟨0, ∅, isOpen_empty, isUpperSet_empty, by simp⟩
    fun _ ⟨U, hU, hUp, hr⟩ ↦ hr ▸ ?_
  have hle : μ.real U ≤ ν.real U := ENNReal.toReal_mono (measure_ne_top ν U) (hop U hU hUp)
  linarith

end TopologicalDomination

end PolishStrassen

/-! ### Equality-Order Specialization -/

section EqualityOrder

variable {E : Type*} [Preorder E]

private lemma setOf_le_eq_diagonal (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    {z : E × E | z.1 ≤ z.2} = diagonal E := by
  ext ⟨x, y⟩
  exact heq x y

/-- Under the equality preorder `∀ x y : E, x ≤ y ↔ x = y`, `orderOffGraphCost E` is the indicator
of the off-diagonal `(Set.diagonal E)ᶜ`. -/
theorem orderOffGraphCost_eq_indicator_compl_diagonal (heq : ∀ x y : E, x ≤ y ↔ x = y)
    (z : E × E) :
    orderOffGraphCost E z = (diagonal E)ᶜ.indicator (1 : E × E → ℝ≥0∞) z := by
  rw [orderOffGraphCost_def, setOf_le_eq_diagonal heq]

variable [MeasurableSpace E] [MeasurableEq E]

/-- Under the equality preorder `∀ x y : E, x ≤ y ↔ x = y` on a space with measurable diagonal, any
finite measure `μ` and measure `ν` of equal total mass satisfy
`ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ`. -/
theorem ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    (heq : ∀ x y : E, x ≤ y ↔ x = y) (hmass : μ Set.univ = ν Set.univ) :
    ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ := by
  have hdiag := setOf_le_eq_diagonal heq
  refine le_antisymm (ennrealOrderCouplingSup_le fun π hπ ↦ ?_) ?_
  · rw [hdiag]
    exact measure_diagonal_le_inf_univ hπ
  · have hmax := isMaximalCoupling_dobrushinCoupling hmass
    exact hmax.measure_diagonal.symm.trans_le
      (hdiag ▸ measure_le_ennrealOrderCouplingSup hmax.isCoupling)

/-- **Equality-order overlap identity (`ℝ≥0∞`).** Under `∀ x y : E, x ≤ y ↔ x = y` and
`[MeasurableEq E]`, probability measures `μ` and `ν` satisfy
`ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ`. -/
theorem ennrealOrderCouplingSup_eq_inf_univ {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ :=
  ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq heq (by simp)

/-- **Equality-order total-variation identity (`ℝ`).** Under `∀ x y : E, x ≤ y ↔ x = y` and
`[MeasurableEq E]`, probability measures `μ` and `ν` satisfy
`orderCouplingSup μ ν = 1 - tvDist μ ν / 2`. -/
theorem orderCouplingSup_eq_one_sub_tvDist_div_two {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    orderCouplingSup μ ν = 1 - tvDist μ ν / 2 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_eq_inf_univ heq, ← measureReal_def]
  have hcons := two_mul_inf_real_univ_add_tvDist (μ := μ) (ν := ν)
  simp only [probReal_univ] at hcons
  linarith

/-- Under `∀ x y : E, x ≤ y ↔ x = y` and `[MeasurableEq E]`, `IsMaximalOrderCoupling π μ ν` is
equivalent to Dobrushin's `IsMaximalCoupling π μ ν` for finite measures of equal total mass. -/
theorem isMaximalOrderCoupling_iff_isMaximalCoupling {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (heq : ∀ x y : E, x ≤ y ↔ x = y) (hmass : μ Set.univ = ν Set.univ) :
    IsMaximalOrderCoupling π μ ν ↔ IsMaximalCoupling π μ ν := by
  rw [isMaximalOrderCoupling_iff, isMaximalCoupling_iff, setOf_le_eq_diagonal heq,
    ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq heq hmass]

end EqualityOrder

/-! ### Dirac Formulas and Asymmetric Examples on `ℝ` -/

section DiracAndRealWitnesses

section GeneralDirac

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- Whenever `a ≤ b`, `ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1`. -/
@[simp]
theorem ennrealOrderCouplingSup_dirac_of_le {a b : E} (hab : a ≤ b) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1 := by
  refine le_antisymm (ennrealOrderCouplingSup_le_one _ _) ?_
  have hmem : ((a, b) : E × E) ∈ {z : E × E | z.1 ≤ z.2} := hab
  simpa only [Measure.dirac_apply_of_mem hmem] using
    measure_le_ennrealOrderCouplingSup (isCoupling_dirac_dirac a b)

/-- Whenever `¬ a ≤ b` and `{z : E × E | z.1 ≤ z.2}` is measurable,
`ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0`. -/
theorem ennrealOrderCouplingSup_dirac_of_not_le {a b : E}
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) (hab : ¬ a ≤ b) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0 := by
  refine nonpos_iff_eq_zero.1 <| ennrealOrderCouplingSup_le fun π hπ ↦ ?_
  rw [hπ.eq_dirac, Measure.dirac_apply' (a, b) h_meas]
  simp [hab]

/-- Whenever `a ≤ b`, `orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1`. -/
@[simp]
theorem orderCouplingSup_dirac_of_le {a b : E} (hab : a ≤ b) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_dirac_of_le hab, ENNReal.toReal_one]

/-- Whenever `¬ a ≤ b` and `{z : E × E | z.1 ≤ z.2}` is measurable,
`orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0`. -/
theorem orderCouplingSup_dirac_of_not_le {a b : E}
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) (hab : ¬ a ≤ b) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_dirac_of_not_le h_meas hab,
    ENNReal.toReal_zero]

/-- Formula for `ennrealOrderCouplingSup` of two Dirac measures on a preordered space with
measurable order graph. -/
theorem ennrealOrderCouplingSup_dirac_dirac {a b : E} [Decidable (a ≤ b)]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = if a ≤ b then 1 else 0 := by
  split_ifs with hab
  · exact ennrealOrderCouplingSup_dirac_of_le hab
  · exact ennrealOrderCouplingSup_dirac_of_not_le h_meas hab

/-- Formula for `orderCouplingSup` of two Dirac measures on a preordered space with
measurable order graph. -/
theorem orderCouplingSup_dirac_dirac {a b : E} [Decidable (a ≤ b)]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = if a ≤ b then 1 else 0 := by
  split_ifs with hab
  · exact orderCouplingSup_dirac_of_le hab
  · exact orderCouplingSup_dirac_of_not_le h_meas hab

end GeneralDirac

/-- Positive Dirac example on `ℝ`: `orderCouplingSup (Measure.dirac 0) (Measure.dirac 1) = 1`. -/
theorem orderCouplingSup_dirac_zero_one_real :
    orderCouplingSup (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 1 :=
  orderCouplingSup_dirac_of_le (by norm_num)

/-- Reversed Dirac example on `ℝ`: `orderCouplingSup (Measure.dirac 1) (Measure.dirac 0) = 0`. -/
theorem orderCouplingSup_dirac_one_zero_real :
    orderCouplingSup (Measure.dirac (1 : ℝ)) (Measure.dirac 0) = 0 :=
  orderCouplingSup_dirac_of_not_le isClosed_le_prod.measurableSet (by norm_num)

private lemma isProbabilityMeasure_two_point_real (a b : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- Non-Dirac positive example on `ℝ`: for `μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and
`ν = 2⁻¹ • δ_1 + 2⁻¹ • δ_3`, `orderCouplingSup μ ν = 1`. -/
theorem orderCouplingSup_two_point_zero_two_one_three :
    orderCouplingSup
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3) = 1 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  set ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_two_point_real 0 2
  set π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, 3)
  have hπ : IsCoupling π μ ν :=
    ((isCoupling_dirac_dirac (0 : ℝ) 1).smul 2⁻¹).add ((isCoupling_dirac_dirac 2 3).smul 2⁻¹)
  have hπ_val : π {z : ℝ × ℝ | z.1 ≤ z.2} = 1 := by
    have h01 : ((0, 1) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.1 ≤ z.2} := by norm_num
    have h23 : ((2, 3) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.1 ≤ z.2} := by norm_num
    simp [π, Measure.dirac_apply_of_mem h01, Measure.dirac_apply_of_mem h23,
      ENNReal.inv_two_add_inv_two]
  have hsup : ennrealOrderCouplingSup μ ν = 1 :=
    le_antisymm (ennrealOrderCouplingSup_le_one μ ν)
      (hπ_val ▸ measure_le_ennrealOrderCouplingSup hπ)
  rw [orderCouplingSup_def, hsup, ENNReal.toReal_one]

/-- Non-Dirac intermediate example on `ℝ`: reversing `μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and
`ν = 2⁻¹ • δ_1 + 2⁻¹ • δ_3` gives `orderCouplingSup ν μ = 1 / 2` (pairing `1 ≤ 2` while `3` cannot
be paired below `0` or `2`). -/
theorem orderCouplingSup_two_point_one_three_zero_two :
    orderCouplingSup
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) = 1 / 2 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  set ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  set π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (3, 0)
  have hπ : IsCoupling π ν μ := by
    have hadd := ((isCoupling_dirac_dirac (1 : ℝ) (2 : ℝ)).smul (2⁻¹ : ℝ≥0∞)).add
      ((isCoupling_dirac_dirac (3 : ℝ) (0 : ℝ)).smul (2⁻¹ : ℝ≥0∞))
    simpa only [π, ν, μ, add_comm ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ))] using hadd
  have hπ_val : π {z : ℝ × ℝ | z.1 ≤ z.2} = 2⁻¹ := by
    rw [show π {z : ℝ × ℝ | z.1 ≤ z.2} =
        2⁻¹ * Measure.dirac ((1 : ℝ), (2 : ℝ)) {z : ℝ × ℝ | z.1 ≤ z.2} +
          2⁻¹ * Measure.dirac ((3 : ℝ), (0 : ℝ)) {z : ℝ × ℝ | z.1 ≤ z.2} by simp [π],
      Measure.dirac_apply' _ isClosed_le_prod.measurableSet,
      Measure.dirac_apply' _ isClosed_le_prod.measurableSet]
    norm_num
  have hub : ennrealOrderCouplingSup ν μ ≤ 2⁻¹ := by
    refine (ennrealOrderCouplingSup_le_compl_add_upperSet ν μ measurableSet_Ici
      (IsUpperSet.Ici (3 : ℝ))).trans_eq ?_
    rw [compl_Ici]
    simp only [ν, μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Ici]
    norm_num
  have hsup : ennrealOrderCouplingSup ν μ = 2⁻¹ :=
    le_antisymm hub (hπ_val ▸ measure_le_ennrealOrderCouplingSup hπ)
  rw [orderCouplingSup_def, hsup, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Asymmetry of `orderCouplingSup` on `ℝ`: there exist non-Dirac Borel probability measures `μ`
and `ν` on `ℝ` such that `orderCouplingSup μ ν = 1` whereas `orderCouplingSup ν μ = 1 / 2`. -/
theorem exists_nonDirac_orderCouplingSup_asymmetric_real :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ (∀ y : ℝ, ν ≠ Measure.dirac y) ∧
      orderCouplingSup μ ν = 1 ∧ orderCouplingSup ν μ = 1 / 2 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  have hnot_dirac : ∀ {a b : ℝ}, a ≠ b → ∀ x : ℝ,
      (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b ≠ Measure.dirac x := by
    intro a b hab x heq
    have h1 := congrArg (fun m : Measure ℝ ↦ m {a}) heq
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton a),
      indicator_of_mem (mem_singleton a),
      indicator_of_notMem (mem_singleton_iff.not.2 hab.symm),
      Pi.one_apply, mul_one, mul_zero, add_zero] at h1
    by_cases hxa : x = a
    · subst hxa
      rw [indicator_of_mem (mem_singleton x), Pi.one_apply] at h1
      have hmul := congrArg (2 * ·) h1
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul
      exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hmul
    · rw [indicator_of_notMem (mem_singleton_iff.not.2 hxa)] at h1
      exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h1
  exact ⟨μ, ν, isProbabilityMeasure_two_point_real 0 2, isProbabilityMeasure_two_point_real 1 3,
    hnot_dirac (by norm_num), hnot_dirac (by norm_num),
    orderCouplingSup_two_point_zero_two_one_three,
    orderCouplingSup_two_point_one_three_zero_two⟩

end DiracAndRealWitnesses

end ProbabilityTheory
