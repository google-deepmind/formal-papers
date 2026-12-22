module

public import PaperLib.Probability.ConvexOrder.Coupling

import PaperLib.Probability.ConvexOrder.MartingaleStrassen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Irreducible Convex Order and Potential-Theoretic Component Decomposition on `ℝ`

One-dimensional potential-theoretic decomposition of convex stochastic order and transport-plan
martingale couplings on `ℝ`:

1. `ProbabilityTheory.potentialStrictSet`, `ProbabilityTheory.potentialZeroSet`, and
   `ProbabilityTheory.IsIrreducibleConvexOrder`.
2. Nonnegativity, `2`-Lipschitz continuity, openness of `potentialStrictSet μ ν`, and vanishing
   at `±∞` of `x ↦ measurePotential ν x - measurePotential μ x` under `ConvexOrder`.
3. Endpoint trapping and no-crossing at potential-coincidence points (`u_μ(c) = u_ν(c)`) for
   `ProbabilityTheory.IsMartingaleCouplingMeasure`.
4. Countable open-interval decomposition (`ProbabilityTheory.openIntervalComponent`,
   `ProbabilityTheory.potentialComponent`), diagonal coupling restriction on `I_0`,
   and countable reconstruction `π = Measure.sum π_n`.

## Main declarations

* `ProbabilityTheory.potentialStrictSet`, `ProbabilityTheory.potentialZeroSet`,
  `ProbabilityTheory.IsIrreducibleConvexOrder`: strict/coincidence loci and irreducible convex
  order.
* `ProbabilityTheory.lipschitzWith_two_measurePotential_sub`,
  `ProbabilityTheory.ConvexOrder.tendsto_measurePotential_sub_atTop`,
  `ProbabilityTheory.ConvexOrder.tendsto_measurePotential_sub_atBot`: regularity and `±∞` limits.
* `ProbabilityTheory.IsMartingaleCouplingMeasure.ae_no_crossing_of_measurePotential_eq`,
  `ProbabilityTheory.IsMartingaleCouplingMeasure.ae_mul_sub_nonneg_of_measurePotential_eq`:
  endpoint trapping and no-atom-splitting.
* `ProbabilityTheory.openIntervalComponent`, `ProbabilityTheory.potentialComponent`,
  `ProbabilityTheory.IsMartingaleCouplingMeasure.restrict_potentialZeroSet_eq_diagonalCoupling`,
  `ProbabilityTheory.IsMartingaleCouplingMeasure.sum_restrict_potentialComponent_eq`:
  open-interval partition and Beiglböck–Nutz–Touzi component disintegration.

## Axioms

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*,
  arXiv:2310.14473 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Function
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Strict potential locus and irreducible convex order -/

section IrreducibleConvexOrderDefs

/-- Strict potential inequality locus `{x : ℝ | measurePotential μ x < measurePotential ν x}` of
two Borel measures `μ` and `ν` on `ℝ`. -/
def potentialStrictSet (μ ν : Measure ℝ) : Set ℝ :=
  {x : ℝ | measurePotential μ x < measurePotential ν x}

/-- Definitional unfolding of `ProbabilityTheory.potentialStrictSet`. -/
lemma potentialStrictSet_def (μ ν : Measure ℝ) :
    potentialStrictSet μ ν = {x : ℝ | measurePotential μ x < measurePotential ν x} := by rfl

/-- Membership characterization for `ProbabilityTheory.potentialStrictSet`. -/
@[simp, grind =]
lemma mem_potentialStrictSet_iff {μ ν : Measure ℝ} {x : ℝ} :
    x ∈ potentialStrictSet μ ν ↔ measurePotential μ x < measurePotential ν x := by rfl

/-- Potential coincidence locus `{x : ℝ | measurePotential μ x = measurePotential ν x}` of two
Borel measures `μ` and `ν` on `ℝ`. -/
def potentialZeroSet (μ ν : Measure ℝ) : Set ℝ :=
  {x : ℝ | measurePotential μ x = measurePotential ν x}

/-- Definitional unfolding of `ProbabilityTheory.potentialZeroSet`. -/
lemma potentialZeroSet_def (μ ν : Measure ℝ) :
    potentialZeroSet μ ν = {x : ℝ | measurePotential μ x = measurePotential ν x} := by rfl

/-- Membership characterization for `ProbabilityTheory.potentialZeroSet`. -/
@[simp, grind =]
lemma mem_potentialZeroSet_iff {μ ν : Measure ℝ} {x : ℝ} :
    x ∈ potentialZeroSet μ ν ↔ measurePotential μ x = measurePotential ν x := by rfl

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in **irreducible convex order**
(`IsIrreducibleConvexOrder μ ν`) if `ConvexOrder μ ν` holds, the strict potential locus
`potentialStrictSet μ ν = {x : ℝ | measurePotential μ x < measurePotential ν x}` is open and
order-connected (hence an open interval), and `μ (potentialStrictSet μ ν)ᶜ = 0`. -/
def IsIrreducibleConvexOrder (μ ν : Measure ℝ) : Prop :=
  ConvexOrder μ ν ∧ IsOpen (potentialStrictSet μ ν) ∧ Set.OrdConnected (potentialStrictSet μ ν) ∧
    μ (potentialStrictSet μ ν)ᶜ = 0

/-- Definitional unfolding of `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
lemma isIrreducibleConvexOrder_def (μ ν : Measure ℝ) :
    IsIrreducibleConvexOrder μ ν =
      (ConvexOrder μ ν ∧ IsOpen (potentialStrictSet μ ν) ∧
        Set.OrdConnected (potentialStrictSet μ ν) ∧ μ (potentialStrictSet μ ν)ᶜ = 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
@[simp, grind =]
lemma isIrreducibleConvexOrder_iff {μ ν : Measure ℝ} :
    IsIrreducibleConvexOrder μ ν ↔
      ConvexOrder μ ν ∧ IsOpen (potentialStrictSet μ ν) ∧
        Set.OrdConnected (potentialStrictSet μ ν) ∧ μ (potentialStrictSet μ ν)ᶜ = 0 := by rfl

/-- Underlying `ProbabilityTheory.ConvexOrder` of an irreducible convex order. -/
lemma IsIrreducibleConvexOrder.convexOrder {μ ν : Measure ℝ} (h : IsIrreducibleConvexOrder μ ν) :
    ConvexOrder μ ν :=
  h.1

/-- Openness of `potentialStrictSet μ ν` under `ProbabilityTheory.IsIrreducibleConvexOrder`. -/
lemma IsIrreducibleConvexOrder.isOpen {μ ν : Measure ℝ} (h : IsIrreducibleConvexOrder μ ν) :
    IsOpen (potentialStrictSet μ ν) :=
  h.2.1

/-- Order connectedness of `potentialStrictSet μ ν` under
`ProbabilityTheory.IsIrreducibleConvexOrder`. -/
lemma IsIrreducibleConvexOrder.ordConnected {μ ν : Measure ℝ} (h : IsIrreducibleConvexOrder μ ν) :
    Set.OrdConnected (potentialStrictSet μ ν) :=
  h.2.2.1

/-- Vanishing of `μ` outside `potentialStrictSet μ ν` under
`ProbabilityTheory.IsIrreducibleConvexOrder`. -/
lemma IsIrreducibleConvexOrder.measure_compl_eq_zero {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : μ (potentialStrictSet μ ν)ᶜ = 0 :=
  h.2.2.2

/-- The left measure in `IsIrreducibleConvexOrder μ ν` is a probability measure. -/
lemma IsIrreducibleConvexOrder.isProbabilityMeasure_left {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : IsProbabilityMeasure μ :=
  h.convexOrder.hasFiniteFirstMoment_left.isProbabilityMeasure

/-- The right measure in `IsIrreducibleConvexOrder μ ν` is a probability measure. -/
lemma IsIrreducibleConvexOrder.isProbabilityMeasure_right {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : IsProbabilityMeasure ν :=
  h.convexOrder.hasFiniteFirstMoment_right.isProbabilityMeasure

/-- `μ`-almost every point lies in `potentialStrictSet μ ν` under
`ProbabilityTheory.IsIrreducibleConvexOrder`. -/
lemma IsIrreducibleConvexOrder.ae_mem_potentialStrictSet {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : ∀ᵐ x ∂μ, x ∈ potentialStrictSet μ ν :=
  ae_iff.mpr h.measure_compl_eq_zero

/-- Under `ProbabilityTheory.IsIrreducibleConvexOrder`, `potentialStrictSet μ ν` is nonempty. -/
theorem IsIrreducibleConvexOrder.nonempty_potentialStrictSet {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : (potentialStrictSet μ ν).Nonempty := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have huniv := h.measure_compl_eq_zero
  rw [hempty, Set.compl_empty, measure_univ] at huniv
  exact one_ne_zero huniv

/-- Under `ProbabilityTheory.IsIrreducibleConvexOrder`, `potentialStrictSet μ ν` is connected. -/
theorem IsIrreducibleConvexOrder.isConnected_potentialStrictSet {μ ν : Measure ℝ}
    (h : IsIrreducibleConvexOrder μ ν) : IsConnected (potentialStrictSet μ ν) :=
  ⟨h.nonempty_potentialStrictSet, h.ordConnected.isPreconnected⟩

end IrreducibleConvexOrderDefs

/-! ### 2. Regularity and asymptotics of the potential gap -/

section PotentialGapProperties

/-- For any finite Borel measure `μ` on `ℝ` with integrable identity, `measurePotential μ` is
Lipschitz with constant `(μ Set.univ).toNNReal`. -/
theorem lipschitzWith_measurePotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) : LipschitzWith (μ Set.univ).toNNReal (measurePotential μ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, measurePotential_apply, measurePotential_apply,
    ← integral_sub (integrable_abs_sub_of_integrable_id hμ x₁)
      (integrable_abs_sub_of_integrable_id hμ x₂)]
  calc ‖∫ y, (|y - x₁| - |y - x₂|) ∂μ‖
      ≤ ∫ y, ‖|y - x₁| - |y - x₂|‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, |x₁ - x₂| ∂μ :=
        integral_mono ((integrable_abs_sub_of_integrable_id hμ x₁).sub
          (integrable_abs_sub_of_integrable_id hμ x₂)).norm (integrable_const _) fun y ↦ by
            rw [Real.norm_eq_abs, show y - x₁ = (y - x₂) + (x₂ - x₁) by ring]
            exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
              rw [add_sub_cancel_left, abs_sub_comm])
    _ = ((μ Set.univ).toNNReal : ℝ) * dist x₁ x₂ := by
        rw [integral_const, Measure.real_def, smul_eq_mul, Real.dist_eq]; rfl

/-- For any Borel probability measure `μ` on `ℝ` with integrable identity, `measurePotential μ` is
`1`-Lipschitz. -/
theorem lipschitzWith_one_measurePotential {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : LipschitzWith 1 (measurePotential μ) := by
  simpa using lipschitzWith_measurePotential hμ

/-- For any finite Borel measure `μ` on `ℝ` with integrable identity, `measurePotential μ` is
continuous on `ℝ`. -/
theorem continuous_measurePotential {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Continuous (measurePotential μ) :=
  (lipschitzWith_measurePotential hμ).continuous

/-- For Borel probability measures `μ` and `ν` on `ℝ` with integrable identities, the potential
difference `x ↦ measurePotential ν x - measurePotential μ x` is `2`-Lipschitz. -/
theorem lipschitzWith_two_measurePotential_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    LipschitzWith 2 (fun x ↦ measurePotential ν x - measurePotential μ x) := by
  have hsub := (lipschitzWith_one_measurePotential hν).sub (lipschitzWith_one_measurePotential hμ)
  norm_num at hsub
  simpa only [measurePotential_def] using hsub

/-- Under `ProbabilityTheory.ConvexOrder μ ν` on `ℝ`, the potential gap
`measurePotential ν x - measurePotential μ x` is nonnegative at every `x : ℝ`. -/
lemma ConvexOrder.measurePotential_sub_nonneg {μ ν : Measure ℝ} (h : ConvexOrder μ ν) (x : ℝ) :
    0 ≤ measurePotential ν x - measurePotential μ x :=
  sub_nonneg.mpr (h.measurePotential_le x)

/-- For finite Borel measures `μ` and `ν` on `ℝ` with integrable identities, the strict potential
locus `potentialStrictSet μ ν` is open. -/
theorem isOpen_potentialStrictSet {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) : IsOpen (potentialStrictSet μ ν) :=
  isOpen_lt (continuous_measurePotential hμ) (continuous_measurePotential hν)

/-- For finite Borel measures `μ` and `ν` on `ℝ` with integrable identities, the potential
coincidence locus `potentialZeroSet μ ν` is closed. -/
theorem isClosed_potentialZeroSet {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) : IsClosed (potentialZeroSet μ ν) :=
  isClosed_eq (continuous_measurePotential hμ) (continuous_measurePotential hν)

/-- Under `ProbabilityTheory.ConvexOrder μ ν` on `ℝ`, `potentialStrictSet μ ν` is open. -/
lemma ConvexOrder.isOpen_potentialStrictSet {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    IsOpen (potentialStrictSet μ ν) := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  exact ProbabilityTheory.isOpen_potentialStrictSet
    h.hasFiniteFirstMoment_left.integrable_id h.hasFiniteFirstMoment_right.integrable_id

/-- Under `ProbabilityTheory.ConvexOrder μ ν` on `ℝ`, the complement of `potentialStrictSet μ ν`
coincides with `potentialZeroSet μ ν`. -/
lemma ConvexOrder.compl_potentialStrictSet_eq {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    (potentialStrictSet μ ν)ᶜ = potentialZeroSet μ ν := by
  ext x
  simp only [Set.mem_compl_iff, mem_potentialStrictSet_iff, not_lt, mem_potentialZeroSet_iff]
  exact ⟨fun hge ↦ le_antisymm (h.measurePotential_le x) hge, fun heq ↦ heq.ge⟩

/-- Constructor for `ProbabilityTheory.IsIrreducibleConvexOrder` from `ConvexOrder μ ν`,
order connectedness of `potentialStrictSet μ ν`, and `μ (potentialStrictSet μ ν)ᶜ = 0`
(automatically discharging openness of `potentialStrictSet μ ν`). -/
theorem IsIrreducibleConvexOrder.of_convexOrder {μ ν : Measure ℝ} (h : ConvexOrder μ ν)
    (hconn : Set.OrdConnected (potentialStrictSet μ ν)) (hnull : μ (potentialStrictSet μ ν)ᶜ = 0) :
    IsIrreducibleConvexOrder μ ν :=
  ⟨h, h.isOpen_potentialStrictSet, hconn, hnull⟩

private lemma tendsto_callPriceMeasure_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Tendsto (callPriceMeasure μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ ∫ y, callPayoff x y ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l := atTop) (fun y : ℝ ↦ |y|)
      (Eventually.of_forall fun x ↦
        (integrable_callPayoff_of_integrable_id hμ x).aestronglyMeasurable)
      ?_ hμ.norm (ae_of_all μ fun y ↦ ?_)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      refine ae_of_all μ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (callPayoff_nonneg x y), callPayoff_apply]
      exact max_le ((sub_le_self y hx).trans (le_abs_self y)) (abs_nonneg y)
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop y] with x hx; exact (callPayoff_of_le hx).symm)
  simpa only [callPriceMeasure_def, integral_zero] using hlim

private lemma lipschitzWith_one_putPayoff (x : ℝ) :
    LipschitzWith 1 (fun y : ℝ ↦ max (x - y) 0) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact (abs_max_sub_max_le_abs (x - y₁) (x - y₂) 0).trans_eq (by
    rw [show (x - y₁) - (x - y₂) = -(y₁ - y₂) by ring, abs_neg])

private lemma tendsto_putPrice_atBot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Tendsto (fun x : ℝ ↦ ∫ y, max (x - y) 0 ∂μ) atBot (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ ∫ y, max (x - y) 0 ∂μ) atBot
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l := atBot) (fun y : ℝ ↦ |y|)
      (Eventually.of_forall fun x ↦
        (integrable_of_lipschitzWith_of_integrable_id hμ
          (lipschitzWith_one_putPayoff x)).aestronglyMeasurable)
      ?_ hμ.norm (ae_of_all μ fun y ↦ ?_)
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      refine ae_of_all μ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_le_abs y]) (abs_nonneg y)
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_le_atBot y] with x hx
        exact (max_eq_right (sub_nonpos.mpr hx)).symm)
  simpa only [integral_zero] using hlim

private lemma measurePotential_eq_sub_add_two_mul_putPrice {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (x : ℝ) :
    measurePotential μ x = (∫ y, y ∂μ) - x + 2 * ∫ y, max (x - y) 0 ∂μ := by
  have hμ' : Integrable (fun y : ℝ ↦ y) μ := hμ
  have hpt : ∀ y : ℝ, |y - x| = (y - x) + 2 * max (x - y) 0 := fun y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx), max_eq_left (sub_nonneg.mpr hyx)]; ring
  have hsub_int : Integrable (fun y : ℝ ↦ y - x) μ := hμ'.sub (integrable_const x)
  rw [measurePotential_apply, funext hpt,
    integral_add hsub_int
      ((integrable_of_lipschitzWith_of_integrable_id hμ
        (lipschitzWith_one_putPayoff x)).const_mul 2),
    integral_sub hμ' (integrable_const x), integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Under `ProbabilityTheory.ConvexOrder μ ν` on `ℝ`, the potential gap
`measurePotential ν x - measurePotential μ x` tends to `0` as `x → +∞`. -/
theorem ConvexOrder.tendsto_measurePotential_sub_atTop {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    Tendsto (fun x ↦ measurePotential ν x - measurePotential μ x) atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ := h.hasFiniteFirstMoment_left.integrable_id
  have hν := h.hasFiniteFirstMoment_right.integrable_id
  have heq : (fun x ↦ measurePotential ν x - measurePotential μ x) =
      fun x ↦ 2 * (callPriceMeasure ν x - callPriceMeasure μ x) := by
    ext x
    rw [measurePotential_eq_add_two_mul_callPriceMeasure hν x,
      measurePotential_eq_add_two_mul_callPriceMeasure hμ x, h.integral_id_eq]
    ring
  rw [heq]
  simpa using ((tendsto_callPriceMeasure_atTop hν).sub
    (tendsto_callPriceMeasure_atTop hμ)).const_mul 2

/-- Under `ProbabilityTheory.ConvexOrder μ ν` on `ℝ`, the potential gap
`measurePotential ν x - measurePotential μ x` tends to `0` as `x → -∞`. -/
theorem ConvexOrder.tendsto_measurePotential_sub_atBot {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    Tendsto (fun x ↦ measurePotential ν x - measurePotential μ x) atBot (𝓝 0) := by
  have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ := h.hasFiniteFirstMoment_left.integrable_id
  have hν := h.hasFiniteFirstMoment_right.integrable_id
  have heq : (fun x ↦ measurePotential ν x - measurePotential μ x) =
      fun x ↦ 2 * ((∫ y, max (x - y) 0 ∂ν) - (∫ y, max (x - y) 0 ∂μ)) := by
    ext x
    rw [measurePotential_eq_sub_add_two_mul_putPrice hν x,
      measurePotential_eq_sub_add_two_mul_putPrice hμ x, h.integral_id_eq]
    ring
  rw [heq]
  simpa using ((tendsto_putPrice_atBot hν).sub (tendsto_putPrice_atBot hμ)).const_mul 2

end PotentialGapProperties

/-! ### 3. Endpoint trapping and no-crossing for martingale couplings -/

section EndpointTrapping

private noncomputable def signAt (c x : ℝ) : ℝ :=
  if x < c then -1 else if c < x then 1 else 0

private lemma abs_sub_sub_abs_sub_signAt_nonneg (c x y : ℝ) :
    0 ≤ |y - c| - |x - c| - signAt c x * (y - x) := by
  dsimp only [signAt]
  split_ifs with hxc hcx
  · rw [abs_of_neg (sub_neg.mpr hxc)]; linarith [neg_le_abs (y - c)]
  · rw [abs_of_pos (sub_pos.mpr hcx)]; linarith [le_abs_self (y - c)]
  · obtain rfl : x = c := le_antisymm (not_lt.mp hcx) (not_lt.mp hxc)
    simp [abs_nonneg]

private lemma no_crossing_of_abs_sub_sub_abs_sub_signAt_eq_zero {c x y : ℝ}
    (h : |y - c| - |x - c| - signAt c x * (y - x) = 0) :
    0 ≤ (x - c) * (y - c) ∧ (x = c → y = c) := by
  dsimp only [signAt] at h
  split_ifs at h with hxc hcx
  · rw [abs_of_neg (sub_neg.mpr hxc)] at h
    have hyc : y ≤ c := by
      by_contra hgt; push Not at hgt; rw [abs_of_pos (sub_pos.mpr hgt)] at h; linarith
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxc.le) (sub_nonpos.mpr hyc),
      fun heq ↦ absurd heq hxc.ne⟩
  · rw [abs_of_pos (sub_pos.mpr hcx)] at h
    have hyc : c ≤ y := by
      by_contra hlt; push Not at hlt; rw [abs_of_neg (sub_neg.mpr hlt)] at h; linarith
    exact ⟨mul_nonneg (sub_nonneg.mpr hcx.le) (sub_nonneg.mpr hyc),
      fun heq ↦ absurd heq hcx.ne'⟩
  · obtain rfl : x = c := le_antisymm (not_lt.mp hcx) (not_lt.mp hxc)
    simp only [sub_self, abs_zero, zero_mul, sub_zero, abs_eq_zero] at h
    exact ⟨by simp, fun _ ↦ sub_eq_zero.mp h⟩

/-- **Endpoint trapping and no-atom-splitting**: if `π` is a transport-plan one-step martingale
coupling between `μ` and `ν` on `ℝ` and `measurePotential μ c = measurePotential ν c` at `c : ℝ`,
then for `π`-almost every `(x, y)`, `0 ≤ (x - c) * (y - c)` and `x = c → y = c`. -/
theorem IsMartingaleCouplingMeasure.ae_no_crossing_of_measurePotential_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {c : ℝ} (hc : measurePotential μ c = measurePotential ν c) :
    ∀ᵐ p ∂π, 0 ≤ (p.1 - c) * (p.2 - c) ∧ (p.1 = c → p.2 = c) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  let diff : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1
  have hdiff_int : Integrable diff π := hπ.integrable_snd.sub hπ.integrable_fst
  have hsign_eq : (fun p : ℝ × ℝ ↦ signAt c p.1 * diff p) =
      fun p ↦ Set.indicator (Set.Ioi c ×ˢ Set.univ) diff p -
        Set.indicator (Set.Iio c ×ˢ Set.univ) diff p := by
    ext p
    simp only [signAt, diff, Set.indicator, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_univ, and_true]
    split_ifs <;> linarith
  have h_side : ∀ {s : Set ℝ}, MeasurableSet s → ∫ p in s ×ˢ Set.univ, diff p ∂π = 0 := by
    intro s hs
    have hset := hπ.isMartingaleCoupling.setIntegral_eq hs
    rw [Set.prod_univ,
      integral_sub hπ.integrable_snd.integrableOn hπ.integrable_fst.integrableOn, ← hset, sub_self]
  have hint_sign : Integrable (fun p : ℝ × ℝ ↦ signAt c p.1 * diff p) π := by
    rw [hsign_eq]
    exact (hdiff_int.indicator (measurableSet_Ioi.prod MeasurableSet.univ)).sub
      (hdiff_int.indicator (measurableSet_Iio.prod MeasurableSet.univ))
  have hint_sign_zero : ∫ p, signAt c p.1 * diff p ∂π = 0 := by
    rw [hsign_eq,
      integral_sub (hdiff_int.indicator (measurableSet_Ioi.prod MeasurableSet.univ))
        (hdiff_int.indicator (measurableSet_Iio.prod MeasurableSet.univ)),
      integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      integral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
      h_side measurableSet_Ioi, h_side measurableSet_Iio, sub_self]
  have hint_abs_snd : Integrable (fun p : ℝ × ℝ ↦ |p.2 - c|) π :=
    hπ.isCoupling.integrable_comp_snd (integrable_abs_sub_of_integrable_id hπ.integrable_id_right c)
  have hint_abs_fst : Integrable (fun p : ℝ × ℝ ↦ |p.1 - c|) π :=
    hπ.isCoupling.integrable_comp_fst (integrable_abs_sub_of_integrable_id hπ.integrable_id_left c)
  let G : ℝ × ℝ → ℝ := fun p ↦ |p.2 - c| - |p.1 - c| - signAt c p.1 * diff p
  have hG_int : Integrable G π := (hint_abs_snd.sub hint_abs_fst).sub hint_sign
  have hsub_abs : Integrable (fun p : ℝ × ℝ ↦ |p.2 - c| - |p.1 - c|) π :=
    hint_abs_snd.sub hint_abs_fst
  have hG_zero : ∫ p, G p ∂π = 0 := by
    dsimp only [G]
    rw [integral_sub hsub_abs hint_sign,
      integral_sub hint_abs_snd hint_abs_fst,
      hπ.isCoupling.integral_comp_snd
        (integrable_abs_sub_of_integrable_id hπ.integrable_id_right c).aestronglyMeasurable,
      hπ.isCoupling.integral_comp_fst
        (integrable_abs_sub_of_integrable_id hπ.integrable_id_left c).aestronglyMeasurable,
      ← measurePotential_apply ν c, ← measurePotential_apply μ c, hc, sub_self, hint_sign_zero,
      sub_self]
  exact ((integral_eq_zero_iff_of_nonneg (fun p ↦ abs_sub_sub_abs_sub_signAt_nonneg c p.1 p.2)
    hG_int).mp hG_zero).mono fun p hp ↦ no_crossing_of_abs_sub_sub_abs_sub_signAt_eq_zero hp

/-- Under a transport-plan martingale coupling `π` of `μ` and `ν` on `ℝ`, if
`measurePotential μ c = measurePotential ν c` at `c : ℝ`, then `0 ≤ (p.1 - c) * (p.2 - c)` holds
`π`-almost everywhere. -/
theorem IsMartingaleCouplingMeasure.ae_mul_sub_nonneg_of_measurePotential_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {c : ℝ} (hc : measurePotential μ c = measurePotential ν c) :
    ∀ᵐ p ∂π, 0 ≤ (p.1 - c) * (p.2 - c) :=
  (hπ.ae_no_crossing_of_measurePotential_eq hc).mono fun _ hp ↦ hp.1

/-- No upward crossing of a potential-coincidence point `c`: `π {p | p.1 < c ∧ c < p.2} = 0`. -/
theorem IsMartingaleCouplingMeasure.measure_setOf_lt_and_gt_eq_zero
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {c : ℝ} (hc : measurePotential μ c = measurePotential ν c) :
    π {p : ℝ × ℝ | p.1 < c ∧ c < p.2} = 0 := by
  have hae : ∀ᵐ p ∂π, ¬ (p.1 < c ∧ c < p.2) :=
    (hπ.ae_mul_sub_nonneg_of_measurePotential_eq hc).mono fun p hp ⟨hlt, hgt⟩ ↦ by
      have := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hgt); linarith
  simpa only [not_not] using ae_iff.mp hae

/-- No downward crossing of a potential-coincidence point `c`: `π {p | c < p.1 ∧ p.2 < c} = 0`. -/
theorem IsMartingaleCouplingMeasure.measure_setOf_gt_and_lt_eq_zero
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {c : ℝ} (hc : measurePotential μ c = measurePotential ν c) :
    π {p : ℝ × ℝ | c < p.1 ∧ p.2 < c} = 0 := by
  have hae : ∀ᵐ p ∂π, ¬ (c < p.1 ∧ p.2 < c) :=
    (hπ.ae_mul_sub_nonneg_of_measurePotential_eq hc).mono fun p hp ⟨hgt, hlt⟩ ↦ by
      have := mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr hlt); linarith
  simpa only [not_not] using ae_iff.mp hae

/-- No atom splitting at a potential-coincidence point `c`: `π {p | p.1 = c ∧ p.2 ≠ c} = 0`. -/
theorem IsMartingaleCouplingMeasure.measure_setOf_eq_and_ne_eq_zero
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {c : ℝ} (hc : measurePotential μ c = measurePotential ν c) :
    π {p : ℝ × ℝ | p.1 = c ∧ p.2 ≠ c} = 0 := by
  have hae : ∀ᵐ p ∂π, ¬ (p.1 = c ∧ p.2 ≠ c) :=
    (hπ.ae_no_crossing_of_measurePotential_eq hc).mono fun _ hp ⟨heq, hne⟩ ↦ hne (hp.2 heq)
  simpa only [not_not] using ae_iff.mp hae

end EndpointTrapping

/-! ### 4. Countable open-interval component decomposition -/

section OpenIntervalDecomposition

private noncomputable def ratEnum : ℕ → ℚ :=
  fun n ↦ ((Encodable.ofCountable ℚ).decode n).getD 0

private lemma exists_ratEnum_eq (q : ℚ) : ∃ n : ℕ, ratEnum n = q :=
  ⟨(Encodable.ofCountable ℚ).encode q, by simp [ratEnum, Encodable.encodek]⟩

/-- Canonical `n`-th connected open-interval component of an open subset `U ⊆ ℝ`, indexed via the
first rational representative in `U` not yet covered by earlier components (`∅` when inactive). -/
noncomputable def openIntervalComponent (U : Set ℝ) (n : ℕ) : Set ℝ := by
  classical
  exact if (ratEnum n : ℝ) ∈ U ∧
      ∀ m < n, (ratEnum n : ℝ) ∉ connectedComponentIn U (ratEnum m : ℝ) then
    connectedComponentIn U (ratEnum n : ℝ)
  else
    ∅

/-- Extended-real left endpoint of `ProbabilityTheory.openIntervalComponent U n` (`⊥` when empty).
-/
noncomputable def openIntervalLeft (U : Set ℝ) (n : ℕ) : EReal := by
  classical
  exact if (openIntervalComponent U n).Nonempty then
    sInf ((fun x : ℝ ↦ (x : EReal)) '' openIntervalComponent U n)
  else
    ⊥

/-- Extended-real right endpoint of `ProbabilityTheory.openIntervalComponent U n` (`⊥` when empty).
-/
noncomputable def openIntervalRight (U : Set ℝ) (n : ℕ) : EReal := by
  classical
  exact if (openIntervalComponent U n).Nonempty then
    sSup ((fun x : ℝ ↦ (x : EReal)) '' openIntervalComponent U n)
  else
    ⊥

private lemma openIntervalComponent_spec_of_nonempty {U : Set ℝ} {n : ℕ}
    (hne : (openIntervalComponent U n).Nonempty) :
    (ratEnum n : ℝ) ∈ U ∧
      (∀ m < n, (ratEnum n : ℝ) ∉ connectedComponentIn U (ratEnum m : ℝ)) ∧
      openIntervalComponent U n = connectedComponentIn U (ratEnum n : ℝ) := by
  classical
  dsimp only [openIntervalComponent] at hne ⊢
  split_ifs at hne ⊢ with hcond
  · exact ⟨hcond.1, hcond.2, rfl⟩
  · simp at hne

private lemma openIntervalLeft_of_nonempty {U : Set ℝ} {n : ℕ}
    (hne : (openIntervalComponent U n).Nonempty) :
    openIntervalLeft U n = sInf ((fun x : ℝ ↦ (x : EReal)) '' openIntervalComponent U n) := by
  classical
  simp [openIntervalLeft, hne]

private lemma openIntervalRight_of_nonempty {U : Set ℝ} {n : ℕ}
    (hne : (openIntervalComponent U n).Nonempty) :
    openIntervalRight U n = sSup ((fun x : ℝ ↦ (x : EReal)) '' openIntervalComponent U n) := by
  classical
  simp [openIntervalRight, hne]

/-- Each component `openIntervalComponent U n` of an open set `U ⊆ ℝ` is open. -/
theorem isOpen_openIntervalComponent {U : Set ℝ} (hU : IsOpen U) (n : ℕ) :
    IsOpen (openIntervalComponent U n) := by
  by_cases hne : (openIntervalComponent U n).Nonempty
  · rw [(openIntervalComponent_spec_of_nonempty hne).2.2]
    exact hU.connectedComponentIn
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty

/-- Each component `openIntervalComponent U n` of an open set `U ⊆ ℝ` is order-connected. -/
theorem ordConnected_openIntervalComponent {U : Set ℝ} (_hU : IsOpen U) (n : ℕ) :
    Set.OrdConnected (openIntervalComponent U n) := by
  by_cases hne : (openIntervalComponent U n).Nonempty
  · rw [(openIntervalComponent_spec_of_nonempty hne).2.2]
    exact isPreconnected_connectedComponentIn.ordConnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.ordConnected_empty

/-- An open order-connected subset `S ⊆ ℝ` coincides with the open extended-real interval
`(sInf ((↑) '' S), sSup ((↑) '' S))`. -/
theorem mem_iff_sInf_lt_lt_sSup {S : Set ℝ} (hopen : IsOpen S) (hord : Set.OrdConnected S)
    (x : ℝ) :
    x ∈ S ↔
      sInf ((fun z : ℝ ↦ (z : EReal)) '' S) < (x : EReal) ∧
        (x : EReal) < sSup ((fun z : ℝ ↦ (z : EReal)) '' S) := by
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hlo : x - ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith)
    have hhi : x + ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith)
    exact ⟨(sInf_le (s := (fun z : ℝ ↦ (z : EReal)) '' S) ⟨x - ε / 2, hlo, rfl⟩).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith)),
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le
        (le_sSup (s := (fun z : ℝ ↦ (z : EReal)) '' S) ⟨x + ε / 2, hhi, rfl⟩)⟩
  · rintro ⟨hlo, hhi⟩
    rw [sInf_lt_iff] at hlo
    rw [lt_sSup_iff] at hhi
    obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hlo
    obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ := hhi
    exact hord.out hy hz ⟨(EReal.coe_lt_coe_iff.mp hyx).le, (EReal.coe_lt_coe_iff.mp hxz).le⟩

/-- Any point in the closure of a nonempty set `S ⊆ ℝ` lies between its extended-real infimum and
supremum. -/
theorem sInf_le_and_le_sSup_of_mem_closure {S : Set ℝ} (hne : S.Nonempty)
    {y : ℝ} (hy : y ∈ closure S) :
    sInf ((fun z : ℝ ↦ (z : EReal)) '' S) ≤ (y : EReal) ∧
      (y : EReal) ≤ sSup ((fun z : ℝ ↦ (z : EReal)) '' S) := by
  rw [Metric.mem_closure_iff] at hy
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    cases ha : sInf ((fun z : ℝ ↦ (z : EReal)) '' S) using EReal.rec with
    | bot => rw [ha] at hlt; exact not_lt_of_ge bot_le hlt
    | top =>
      obtain ⟨x₀, hx₀⟩ := hne
      have hle := sInf_le (s := (fun z : ℝ ↦ (z : EReal)) '' S) ⟨x₀, hx₀, rfl⟩
      rw [ha] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top x₀)
    | coe r =>
      rw [ha] at hlt
      obtain ⟨z, hzS, hdist⟩ := hy (r - y) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlt))
      have hrz : (r : EReal) ≤ (z : EReal) := by
        rw [← ha]
        exact sInf_le (s := (fun w : ℝ ↦ (w : EReal)) '' S) ⟨z, hzS, rfl⟩
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [EReal.coe_le_coe_iff.mp hrz]
  · by_contra hlt
    push Not at hlt
    cases hb : sSup ((fun z : ℝ ↦ (z : EReal)) '' S) using EReal.rec with
    | top => rw [hb] at hlt; exact not_lt_of_ge le_top hlt
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hne
      have hge := le_sSup (s := (fun z : ℝ ↦ (z : EReal)) '' S) ⟨x₀, hx₀, rfl⟩
      rw [hb] at hge
      exact not_lt_of_ge hge (EReal.bot_lt_coe x₀)
    | coe s =>
      rw [hb] at hlt
      obtain ⟨z, hzS, hdist⟩ := hy (y - s) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlt))
      have hzs : (z : EReal) ≤ (s : EReal) := by
        rw [← hb]
        exact le_sSup (s := (fun w : ℝ ↦ (w : EReal)) '' S) ⟨z, hzS, rfl⟩
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [EReal.coe_le_coe_iff.mp hzs]

/-- Any point between the extended-real infimum and supremum of a nonempty open order-connected
set `S ⊆ ℝ` belongs to `closure S`. -/
theorem mem_closure_of_sInf_le_and_le_sSup {S : Set ℝ} (hopen : IsOpen S)
    (hord : Set.OrdConnected S) (hne : S.Nonempty) {y : ℝ}
    (hlo : sInf ((fun z : ℝ ↦ (z : EReal)) '' S) ≤ (y : EReal))
    (hhi : (y : EReal) ≤ sSup ((fun z : ℝ ↦ (z : EReal)) '' S)) : y ∈ closure S := by
  by_cases hyS : y ∈ S
  · exact subset_closure hyS
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_int := (mem_iff_sInf_lt_lt_sSup hopen hord x₀).mp hx₀
    have hy_not := mt (mem_iff_sInf_lt_lt_sSup hopen hord y).mpr hyS
    rw [not_and_or, not_lt, not_lt] at hy_not
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hy_not with hle_a | hge_b
    · have hy_eq : sInf ((fun z : ℝ ↦ (z : EReal)) '' S) = (y : EReal) := le_antisymm hlo hle_a
      have hy_lt_x₀ : y < x₀ := EReal.coe_lt_coe_iff.mp (hy_eq ▸ hx₀_int.1)
      let δ := min (ε / 2) ((x₀ - y) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hy_lt_x₀))
      refine ⟨y + δ, (mem_iff_sInf_lt_lt_sSup hopen hord (y + δ)).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hy_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      · exact (EReal.coe_lt_coe_iff.mpr (by
          have : δ ≤ (x₀ - y) / 2 := min_le_right _ _; linarith)).trans hx₀_int.2
      · rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : δ ≤ ε / 2 := min_le_left _ _; linarith
    · have hy_eq : sSup ((fun z : ℝ ↦ (z : EReal)) '' S) = (y : EReal) := le_antisymm hge_b hhi
      have hx₀_lt_y : x₀ < y := EReal.coe_lt_coe_iff.mp (hy_eq ▸ hx₀_int.2)
      let δ := min (ε / 2) ((y - x₀) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx₀_lt_y))
      refine ⟨y - δ, (mem_iff_sInf_lt_lt_sSup hopen hord (y - δ)).mpr ⟨?_, ?_⟩, ?_⟩
      · exact hx₀_int.1.trans (EReal.coe_lt_coe_iff.mpr (by
          have : δ ≤ (y - x₀) / 2 := min_le_right _ _; linarith))
      · rw [hy_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      · rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : δ ≤ ε / 2 := min_le_left _ _; linarith

/-- Every component `openIntervalComponent U n` of an open set `U ⊆ ℝ` has the open-interval form
`{x : ℝ | openIntervalLeft U n < (x : EReal) ∧ (x : EReal) < openIntervalRight U n}`. -/
theorem openIntervalComponent_eq_setOf_lt {U : Set ℝ} (hU : IsOpen U) (n : ℕ) :
    openIntervalComponent U n =
      {x : ℝ | openIntervalLeft U n < (x : EReal) ∧ (x : EReal) < openIntervalRight U n} := by
  by_cases hne : (openIntervalComponent U n).Nonempty
  · ext x
    rw [openIntervalLeft_of_nonempty hne, openIntervalRight_of_nonempty hne]
    exact mem_iff_sInf_lt_lt_sSup (isOpen_openIntervalComponent hU n)
      (ordConnected_openIntervalComponent hU n) x
  · have hempty : openIntervalComponent U n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    classical
    ext x
    simp [openIntervalLeft, openIntervalRight, hempty]

/-- The open-interval components `openIntervalComponent U n` (`n : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_openIntervalComponent (U : Set ℝ) :
    Pairwise (Disjoint on openIntervalComponent U) := by
  have hlt : ∀ {m n : ℕ}, m < n →
      Disjoint (openIntervalComponent U m) (openIntervalComponent U n) := by
    intro m n hmn
    by_cases hm : (openIntervalComponent U m).Nonempty
    · by_cases hn : (openIntervalComponent U n).Nonempty
      · obtain ⟨_, _, heq_m⟩ := openIntervalComponent_spec_of_nonempty hm
        obtain ⟨hqnU, hnot_m, heq_n⟩ := openIntervalComponent_spec_of_nonempty hn
        rw [heq_m, heq_n, Set.disjoint_left]
        intro z hzm hzn
        have hqn_mem : (ratEnum n : ℝ) ∈ connectedComponentIn U (ratEnum m : ℝ) := by
          rw [connectedComponentIn_eq hzm, ← connectedComponentIn_eq hzn]
          exact mem_connectedComponentIn hqnU
        exact hnot_m m hmn hqn_mem
      · rw [Set.not_nonempty_iff_eq_empty.mp hn]
        exact disjoint_empty _
    · rw [Set.not_nonempty_iff_eq_empty.mp hm]
      exact empty_disjoint _
  intro m n hne
  rcases lt_trichotomy m n with h1 | rfl | h2
  · exact hlt h1
  · exact absurd rfl hne
  · exact (hlt h2).symm

/-- For every open set `U ⊆ ℝ`, `⋃ n : ℕ, openIntervalComponent U n = U`. -/
theorem iUnion_openIntervalComponent_eq {U : Set ℝ} (hU : IsOpen U) :
    (⋃ n : ℕ, openIntervalComponent U n) = U := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hxn⟩
    have hne : (openIntervalComponent U n).Nonempty := ⟨x, hxn⟩
    rw [(openIntervalComponent_spec_of_nonempty hne).2.2] at hxn
    exact connectedComponentIn_subset U _ hxn
  · intro hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.connectedComponentIn x
      (mem_connectedComponentIn hxU)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x - ε / 2 < x + ε / 2 by linarith)
    have hq_mem : (q : ℝ) ∈ connectedComponentIn U x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    obtain ⟨k₀, hk₀⟩ := exists_ratEnum_eq q
    let P : ℕ → Prop := fun k ↦ (ratEnum k : ℝ) ∈ connectedComponentIn U x
    have hex : ∃ k, P k := ⟨k₀, by simpa [P, hk₀] using hq_mem⟩
    classical
    let n : ℕ := Nat.find hex
    have hn_mem : (ratEnum n : ℝ) ∈ connectedComponentIn U x := Nat.find_spec hex
    have hn_eq : connectedComponentIn U (ratEnum n : ℝ) = connectedComponentIn U x :=
      (connectedComponentIn_eq hn_mem).symm
    have hfirst : ∀ m < n, (ratEnum n : ℝ) ∉ connectedComponentIn U (ratEnum m : ℝ) := by
      intro m hmn hnm
      have hm_not : (ratEnum m : ℝ) ∉ connectedComponentIn U x := Nat.find_min hex hmn
      have hm_eq : connectedComponentIn U (ratEnum n : ℝ) =
          connectedComponentIn U (ratEnum m : ℝ) := (connectedComponentIn_eq hnm).symm
      have hm_mem : (ratEnum m : ℝ) ∈ connectedComponentIn U x := by
        have hmU : (ratEnum m : ℝ) ∈ U := connectedComponentIn_nonempty_iff.mp ⟨_, hnm⟩
        rw [← hn_eq, hm_eq]
        exact mem_connectedComponentIn hmU
      exact hm_not hm_mem
    refine ⟨n, ?_⟩
    dsimp only [openIntervalComponent]
    rw [ite_eq_left_iff.mpr (fun hnot ↦
      absurd ⟨connectedComponentIn_subset U x hn_mem, hfirst⟩ hnot),
      hn_eq]
    exact mem_connectedComponentIn hxU

/-- If `openIntervalComponent U n` is nonempty and its left endpoint is finite `r : ℝ`, then
`r ∉ U`. -/
theorem openIntervalLeft_notMem_of_nonempty {U : Set ℝ} (hU : IsOpen U) {n : ℕ}
    (hne : (openIntervalComponent U n).Nonempty) {r : ℝ}
    (hr : openIntervalLeft U n = (r : EReal)) : r ∉ U := by
  intro hrU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU r hrU
  have hlt : openIntervalLeft U n < ((r + ε : ℝ) : EReal) := by
    rw [hr]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [openIntervalLeft_of_nonempty hne, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := hlt
  have hr_le_y : r ≤ y := by
    have hle : openIntervalLeft U n ≤ (y : EReal) := by
      rw [openIntervalLeft_of_nonempty hne]
      exact sInf_le (s := (fun z : ℝ ↦ (z : EReal)) '' openIntervalComponent U n) ⟨y, hy, rfl⟩
    rw [hr] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hy_ball : y ∈ Metric.ball r ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_le_y)]
    linarith [EReal.coe_lt_coe_iff.mp hy_lt]
  have hr_comp : r ∈ connectedComponentIn U y :=
    (convex_ball r ε).isPreconnected.subset_connectedComponentIn hy_ball hball
      (Metric.mem_ball_self hε)
  have hcomp_eq : openIntervalComponent U n = connectedComponentIn U y := by
    have heq := (openIntervalComponent_spec_of_nonempty hne).2.2
    rw [heq] at hy ⊢
    exact connectedComponentIn_eq hy
  have hr_mem : r ∈ openIntervalComponent U n := hcomp_eq ▸ hr_comp
  rw [openIntervalComponent_eq_setOf_lt hU n, hr] at hr_mem
  exact lt_irrefl _ hr_mem.1

/-- If `openIntervalComponent U n` is nonempty and its right endpoint is finite `s : ℝ`, then
`s ∉ U`. -/
theorem openIntervalRight_notMem_of_nonempty {U : Set ℝ} (hU : IsOpen U) {n : ℕ}
    (hne : (openIntervalComponent U n).Nonempty) {s : ℝ}
    (hs : openIntervalRight U n = (s : EReal)) : s ∉ U := by
  intro hsU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU s hsU
  have hlt : ((s - ε : ℝ) : EReal) < openIntervalRight U n := by
    rw [hs]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [openIntervalRight_of_nonempty hne, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := hlt
  have hy_le_s : y ≤ s := by
    have hle : (y : EReal) ≤ openIntervalRight U n := by
      rw [openIntervalRight_of_nonempty hne]
      exact le_sSup (s := (fun z : ℝ ↦ (z : EReal)) '' openIntervalComponent U n) ⟨y, hy, rfl⟩
    rw [hs] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hy_ball : y ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_le_s)]
    linarith [EReal.coe_lt_coe_iff.mp hy_gt]
  have hs_comp : s ∈ connectedComponentIn U y :=
    (convex_ball s ε).isPreconnected.subset_connectedComponentIn hy_ball hball
      (Metric.mem_ball_self hε)
  have hcomp_eq : openIntervalComponent U n = connectedComponentIn U y := by
    have heq := (openIntervalComponent_spec_of_nonempty hne).2.2
    rw [heq] at hy ⊢
    exact connectedComponentIn_eq hy
  have hs_mem : s ∈ openIntervalComponent U n := hcomp_eq ▸ hs_comp
  rw [openIntervalComponent_eq_setOf_lt hU n, hs] at hs_mem
  exact lt_irrefl _ hs_mem.2

/-- Canonical countable partition of `ℝ` induced by two Borel measures `μ` and `ν`: index `0` is
the potential coincidence locus `potentialZeroSet μ ν`, and index `k + 1` is the `k`-th open
interval component of `potentialStrictSet μ ν`. -/
noncomputable def potentialComponent (μ ν : Measure ℝ) : ℕ → Set ℝ
  | 0 => potentialZeroSet μ ν
  | k + 1 => openIntervalComponent (potentialStrictSet μ ν) k

@[simp]
theorem potentialComponent_zero (μ ν : Measure ℝ) :
    potentialComponent μ ν 0 = potentialZeroSet μ ν := by rfl

@[simp]
theorem potentialComponent_succ (μ ν : Measure ℝ) (k : ℕ) :
    potentialComponent μ ν (k + 1) = openIntervalComponent (potentialStrictSet μ ν) k := by rfl

/-- The sets `potentialComponent μ ν n` (`n : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_potentialComponent (μ ν : Measure ℝ) :
    Pairwise (Disjoint on potentialComponent μ ν) := by
  have h0 : ∀ k : ℕ, Disjoint (potentialComponent μ ν 0) (potentialComponent μ ν (k + 1)) := by
    intro k
    rw [Set.disjoint_left]
    intro x hx0 hxk
    have hne : (openIntervalComponent (potentialStrictSet μ ν) k).Nonempty := ⟨x, hxk⟩
    dsimp only [potentialComponent] at hxk
    rw [(openIntervalComponent_spec_of_nonempty hne).2.2] at hxk
    have hstrict := connectedComponentIn_subset (potentialStrictSet μ ν) _ hxk
    simp only [potentialComponent, mem_potentialZeroSet_iff] at hx0
    rw [mem_potentialStrictSet_iff] at hstrict
    linarith
  intro m n hne
  cases m with
  | zero =>
    cases n with
    | zero => exact absurd rfl hne
    | succ k => exact h0 k
  | succ j =>
    cases n with
    | zero => exact (h0 j).symm
    | succ k =>
      exact pairwise_disjoint_openIntervalComponent (potentialStrictSet μ ν)
        (fun hjk ↦ hne (congrArg Nat.succ hjk))

/-- Under `ProbabilityTheory.ConvexOrder μ ν`, `⋃ n : ℕ, potentialComponent μ ν n = Set.univ`. -/
theorem iUnion_potentialComponent_eq {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    (⋃ n : ℕ, potentialComponent μ ν n) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ potentialStrictSet μ ν
  · rw [← iUnion_openIntervalComponent_eq h.isOpen_potentialStrictSet, Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + 1, hk⟩
  · rw [← Set.mem_compl_iff, h.compl_potentialStrictSet_eq] at hx
    exact ⟨0, hx⟩

/-- Every transport-plan martingale coupling `π` on `ℝ` satisfies potential dominance
`measurePotential μ c ≤ measurePotential ν c` at every `c : ℝ`. -/
theorem IsMartingaleCouplingMeasure.measurePotential_le
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) (c : ℝ) :
    measurePotential μ c ≤ measurePotential ν c := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  have hμ := hπ.integrable_id_left
  have hν := hπ.integrable_id_right
  have hcall := hπ.isCallConvexOrder
  have h_id : ∀ (η : Measure ℝ) [IsFiniteMeasure η], Integrable id η →
      measurePotential η c = c * η.real Set.univ - (∫ y, y ∂η) + 2 * callPriceMeasure η c := by
    intro η _ hη
    have hη' : Integrable (fun y : ℝ ↦ y) η := hη
    rw [measurePotential_apply, callPriceMeasure_apply,
      funext (abs_sub_eq_add_two_mul_callPayoff c),
      integral_add (f := fun y : ℝ ↦ c - y) (g := fun y : ℝ ↦ 2 * callPayoff c y)
        ((integrable_const c).sub hη') ((integrable_callPayoff_of_integrable_id hη c).const_mul 2),
      integral_sub (f := fun _ : ℝ ↦ c) (g := fun y : ℝ ↦ y) (integrable_const c) hη',
      integral_const, smul_eq_mul, mul_comm (η.real Set.univ) c, integral_const_mul]
  rw [h_id μ hμ, h_id ν hν, Measure.real_def, Measure.real_def, hπ.isCoupling.measure_univ_eq,
    hcall.integral_id_eq]
  linarith [hcall.callPriceMeasure_le c]

private lemma IsMartingaleCouplingMeasure.compl_potentialStrictSet_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    (potentialStrictSet μ ν)ᶜ = potentialZeroSet μ ν := by
  ext x
  simp only [Set.mem_compl_iff, mem_potentialStrictSet_iff, not_lt, mem_potentialZeroSet_iff]
  exact ⟨fun hge ↦ le_antisymm (hπ.measurePotential_le x) hge, fun heq ↦ heq.ge⟩

private lemma IsMartingaleCouplingMeasure.isOpen_potentialStrictSet
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    IsOpen (potentialStrictSet μ ν) := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  exact ProbabilityTheory.isOpen_potentialStrictSet hπ.integrable_id_left hπ.integrable_id_right

private lemma endpoint_eq_of_Ioo_subset {U : Set ℝ} (hU : IsOpen U) {x y : ℝ} (hxy : x < y)
    (hx : x ∉ U) (hsub : Set.Ioo x y ⊆ U) :
    ∃ k : ℕ, (openIntervalComponent U k).Nonempty ∧ openIntervalLeft U k = (x : EReal) := by
  have hmid : (x + y) / 2 ∈ U := hsub ⟨by linarith, by linarith⟩
  rw [← iUnion_openIntervalComponent_eq hU, Set.mem_iUnion] at hmid
  obtain ⟨k, hk⟩ := hmid
  have hne : (openIntervalComponent U k).Nonempty := ⟨(x + y) / 2, hk⟩
  have hcomp_eq := (openIntervalComponent_spec_of_nonempty hne).2.2
  have hioo : Set.Ioo x y ⊆ openIntervalComponent U k := by
    rw [hcomp_eq] at hk ⊢
    rw [connectedComponentIn_eq hk]
    exact (isConnected_Ioo hxy).isPreconnected.subset_connectedComponentIn
      ⟨by linarith, by linarith⟩ hsub
  refine ⟨k, hne, le_antisymm ?_ ?_⟩
  · cases hL : openIntervalLeft U k with
    | bot => exact bot_le
    | top =>
      have hle : openIntervalLeft U k ≤ (((x + y) / 2 : ℝ) : EReal) := by
        rw [openIntervalLeft_of_nonempty hne]
        exact sInf_le ⟨(x + y) / 2, hk, rfl⟩
      rw [hL] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      by_contra hlt
      push Not at hlt
      have hxr : x < r := EReal.coe_lt_coe_iff.mp hlt
      let z := (x + min r y) / 2
      have hz_ioo : z ∈ Set.Ioo x y := by
        have hmin : x < min r y := lt_min hxr hxy
        exact ⟨by dsimp [z]; linarith, by
          have : min r y ≤ y := min_le_right r y
          dsimp [z]; linarith⟩
      have hle : openIntervalLeft U k ≤ (z : EReal) := by
        rw [openIntervalLeft_of_nonempty hne]
        exact sInf_le ⟨z, hioo hz_ioo, rfl⟩
      rw [hL, EReal.coe_le_coe_iff] at hle
      have : min r y ≤ r := min_le_left r y
      dsimp [z] at hle
      linarith
  · rw [openIntervalLeft_of_nonempty hne]
    refine le_sInf ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [openIntervalComponent_eq_setOf_lt hU k] at hz
    by_contra hlt
    push Not at hlt
    have hk' := hk
    rw [openIntervalComponent_eq_setOf_lt hU k] at hk'
    have hx_mem : x ∈ openIntervalComponent U k := by
      rw [openIntervalComponent_eq_setOf_lt hU k]
      exact ⟨hz.1.trans hlt, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hk'.2⟩
    exact hx (by rw [← iUnion_openIntervalComponent_eq hU]; exact Set.mem_iUnion.mpr ⟨k, hx_mem⟩)

private lemma endpoint_eq_of_Ioo_subset_right {U : Set ℝ} (hU : IsOpen U) {x y : ℝ} (hyx : y < x)
    (hx : x ∉ U) (hsub : Set.Ioo y x ⊆ U) :
    ∃ k : ℕ, (openIntervalComponent U k).Nonempty ∧ openIntervalRight U k = (x : EReal) := by
  have hmid : (y + x) / 2 ∈ U := hsub ⟨by linarith, by linarith⟩
  rw [← iUnion_openIntervalComponent_eq hU, Set.mem_iUnion] at hmid
  obtain ⟨k, hk⟩ := hmid
  have hne : (openIntervalComponent U k).Nonempty := ⟨(y + x) / 2, hk⟩
  have hcomp_eq := (openIntervalComponent_spec_of_nonempty hne).2.2
  have hioo : Set.Ioo y x ⊆ openIntervalComponent U k := by
    rw [hcomp_eq] at hk ⊢
    rw [connectedComponentIn_eq hk]
    exact (isConnected_Ioo hyx).isPreconnected.subset_connectedComponentIn
      ⟨by linarith, by linarith⟩ hsub
  refine ⟨k, hne, le_antisymm ?_ ?_⟩
  · rw [openIntervalRight_of_nonempty hne]
    refine sSup_le ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [openIntervalComponent_eq_setOf_lt hU k] at hz
    by_contra hlt
    push Not at hlt
    have hk' := hk
    rw [openIntervalComponent_eq_setOf_lt hU k] at hk'
    have hx_mem : x ∈ openIntervalComponent U k := by
      rw [openIntervalComponent_eq_setOf_lt hU k]
      exact ⟨hk'.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith)), hlt.trans hz.2⟩
    exact hx (by rw [← iUnion_openIntervalComponent_eq hU]; exact Set.mem_iUnion.mpr ⟨k, hx_mem⟩)
  · cases hR : openIntervalRight U k with
    | top => exact le_top
    | bot =>
      have hge : (((y + x) / 2 : ℝ) : EReal) ≤ openIntervalRight U k := by
        rw [openIntervalRight_of_nonempty hne]
        exact le_sSup ⟨(y + x) / 2, hk, rfl⟩
      rw [hR] at hge
      exact absurd hge (not_le_of_gt (EReal.bot_lt_coe _))
    | coe s =>
      by_contra hlt
      push Not at hlt
      have hsx : s < x := EReal.coe_lt_coe_iff.mp hlt
      let z := (max s y + x) / 2
      have hz_ioo : z ∈ Set.Ioo y x := by
        have hmax : max s y < x := max_lt hsx hyx
        exact ⟨by
          have : y ≤ max s y := le_max_right s y
          dsimp [z]; linarith,
          by dsimp [z]; linarith⟩
      have hge : (z : EReal) ≤ openIntervalRight U k := by
        rw [openIntervalRight_of_nonempty hne]
        exact le_sSup ⟨z, hioo hz_ioo, rfl⟩
      rw [hR, EReal.coe_le_coe_iff] at hge
      have : s ≤ max s y := le_max_left s y
      dsimp [z] at hge
      linarith

/-- **Diagonal concentration on `I_0`**: for any transport-plan martingale coupling `π` of `μ` and
`ν` on `ℝ`, `π`-almost every pair `(x, y)` with `x ∈ potentialZeroSet μ ν` satisfies `x = y`. -/
theorem IsMartingaleCouplingMeasure.ae_fst_eq_snd_of_mem_potentialZeroSet
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    ∀ᵐ p ∂π, p.1 ∈ potentialZeroSet μ ν → p.1 = p.2 := by
  let U := potentialStrictSet μ ν
  have hU_open : IsOpen U := hπ.isOpen_potentialStrictSet
  have hcompl : Uᶜ = potentialZeroSet μ ν := hπ.compl_potentialStrictSet_eq
  have hae_rat : ∀ᵐ p ∂π, ∀ q : ℚ, (q : ℝ) ∈ potentialZeroSet μ ν →
      0 ≤ (p.1 - (q : ℝ)) * (p.2 - (q : ℝ)) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : (q : ℝ) ∈ potentialZeroSet μ ν
      · exact (hπ.ae_mul_sub_nonneg_of_measurePotential_eq hq).mono fun _ hp _ ↦ hp
      · exact ae_of_all π fun _ hq' ↦ absurd hq' hq
  have hae_left : ∀ᵐ p ∂π, ∀ (k : ℕ) (r : ℝ),
      (openIntervalComponent U k).Nonempty → openIntervalLeft U k = (r : EReal) →
      0 ≤ (p.1 - r) * (p.2 - r) ∧ (p.1 = r → p.2 = r) :=
    ae_all_iff.mpr fun k ↦ by
      cases hL : openIntervalLeft U k using EReal.rec with
      | bot | top => exact ae_of_all π fun _ _ _ hr ↦ by cases hr
      | coe a =>
        by_cases hne : (openIntervalComponent U k).Nonempty
        · have ha_zero : a ∈ potentialZeroSet μ ν :=
            hcompl ▸ openIntervalLeft_notMem_of_nonempty hU_open hne hL
          exact (hπ.ae_no_crossing_of_measurePotential_eq ha_zero).mono fun _ hp r _ hr ↦ by
            obtain rfl := EReal.coe_eq_coe_iff.mp hr
            exact hp
        · exact ae_of_all π fun _ _ hne' _ ↦ absurd hne' hne
  have hae_right : ∀ᵐ p ∂π, ∀ (k : ℕ) (s : ℝ),
      (openIntervalComponent U k).Nonempty → openIntervalRight U k = (s : EReal) →
      0 ≤ (p.1 - s) * (p.2 - s) ∧ (p.1 = s → p.2 = s) :=
    ae_all_iff.mpr fun k ↦ by
      cases hR : openIntervalRight U k using EReal.rec with
      | bot | top => exact ae_of_all π fun _ _ _ hs ↦ by cases hs
      | coe b =>
        by_cases hne : (openIntervalComponent U k).Nonempty
        · have hb_zero : b ∈ potentialZeroSet μ ν :=
            hcompl ▸ openIntervalRight_notMem_of_nonempty hU_open hne hR
          exact (hπ.ae_no_crossing_of_measurePotential_eq hb_zero).mono fun _ hp s _ hs ↦ by
            obtain rfl := EReal.coe_eq_coe_iff.mp hs
            exact hp
        · exact ae_of_all π fun _ _ hne' _ ↦ absurd hne' hne
  refine (hae_rat.and (hae_left.and hae_right)).mono fun p ⟨hq, hL, hR⟩ hp1 ↦ ?_
  have hp1_notU : p.1 ∉ U := by rwa [← hcompl] at hp1
  by_contra hne_xy
  rcases lt_or_gt_of_ne hne_xy with hlt | hgt
  · by_cases hsub_U : Set.Ioo p.1 p.2 ⊆ U
    · obtain ⟨k, hne_k, hLk⟩ := endpoint_eq_of_Ioo_subset hU_open hlt hp1_notU hsub_U
      exact hne_xy ((hL k p.1 hne_k hLk).2 rfl).symm
    · rw [Set.not_subset] at hsub_U
      obtain ⟨w, ⟨h1w, hwp2⟩, hwU⟩ := hsub_U
      obtain ⟨q, h1q, hqw⟩ := exists_rat_btwn h1w
      by_cases hqU : (q : ℝ) ∈ U
      · rw [← iUnion_openIntervalComponent_eq hU_open, Set.mem_iUnion] at hqU
        obtain ⟨k, hk⟩ := hqU
        have hne_k : (openIntervalComponent U k).Nonempty := ⟨(q : ℝ), hk⟩
        have hk_copy := hk
        rw [openIntervalComponent_eq_setOf_lt hU_open k] at hk_copy
        have hright_le : openIntervalRight U k ≤ (w : EReal) := by
          by_contra hgt_w
          push Not at hgt_w
          have hw_mem : w ∈ openIntervalComponent U k := by
            rw [openIntervalComponent_eq_setOf_lt hU_open k]
            exact ⟨hk_copy.1.trans (EReal.coe_lt_coe_iff.mpr hqw), hgt_w⟩
          exact hwU (by
            rw [← iUnion_openIntervalComponent_eq hU_open]; exact Set.mem_iUnion.mpr ⟨k, hw_mem⟩)
        cases hR_eq : openIntervalRight U k using EReal.rec with
        | bot => rw [hR_eq] at hk_copy; exact not_lt_of_ge bot_le hk_copy.2
        | top => rw [hR_eq] at hright_le; exact not_lt_of_ge hright_le (EReal.coe_lt_top w)
        | coe b =>
          rw [hR_eq] at hk_copy hright_le
          have hqb : (q : ℝ) < b := EReal.coe_lt_coe_iff.mp hk_copy.2
          have hbw : b ≤ w := EReal.coe_le_coe_iff.mp hright_le
          have hneg : (p.1 - b) * (p.2 - b) < 0 :=
            mul_neg_of_neg_of_pos (sub_neg.mpr (h1q.trans hqb))
              (sub_pos.mpr (hbw.trans_lt hwp2))
          linarith [(hR k b hne_k hR_eq).1]
      · have hq0 : (q : ℝ) ∈ potentialZeroSet μ ν := by rwa [← hcompl]
        have hneg : (p.1 - (q : ℝ)) * (p.2 - (q : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr h1q) (sub_pos.mpr (hqw.trans hwp2))
        linarith [hq q hq0]
  · by_cases hsub_U : Set.Ioo p.2 p.1 ⊆ U
    · obtain ⟨k, hne_k, hRk⟩ := endpoint_eq_of_Ioo_subset_right hU_open hgt hp1_notU hsub_U
      exact hne_xy ((hR k p.1 hne_k hRk).2 rfl).symm
    · rw [Set.not_subset] at hsub_U
      obtain ⟨w, ⟨hp2w, hw1⟩, hwU⟩ := hsub_U
      obtain ⟨q, hwq, hq1⟩ := exists_rat_btwn hw1
      by_cases hqU : (q : ℝ) ∈ U
      · rw [← iUnion_openIntervalComponent_eq hU_open, Set.mem_iUnion] at hqU
        obtain ⟨k, hk⟩ := hqU
        have hne_k : (openIntervalComponent U k).Nonempty := ⟨(q : ℝ), hk⟩
        have hk_copy := hk
        rw [openIntervalComponent_eq_setOf_lt hU_open k] at hk_copy
        have hleft_ge : (w : EReal) ≤ openIntervalLeft U k := by
          by_contra hlt_w
          push Not at hlt_w
          have hw_mem : w ∈ openIntervalComponent U k := by
            rw [openIntervalComponent_eq_setOf_lt hU_open k]
            exact ⟨hlt_w, (EReal.coe_lt_coe_iff.mpr hwq).trans hk_copy.2⟩
          exact hwU (by
            rw [← iUnion_openIntervalComponent_eq hU_open]; exact Set.mem_iUnion.mpr ⟨k, hw_mem⟩)
        cases hL_eq : openIntervalLeft U k using EReal.rec with
        | top => rw [hL_eq] at hk_copy; exact not_lt_of_ge le_top hk_copy.1
        | bot => rw [hL_eq] at hleft_ge; exact not_lt_of_ge hleft_ge (EReal.bot_lt_coe w)
        | coe a =>
          rw [hL_eq] at hk_copy hleft_ge
          have haq : a < (q : ℝ) := EReal.coe_lt_coe_iff.mp hk_copy.1
          have hwa : w ≤ a := EReal.coe_le_coe_iff.mp hleft_ge
          have hneg : (p.1 - a) * (p.2 - a) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr (haq.trans hq1))
              (sub_neg.mpr (hp2w.trans_le hwa))
          linarith [(hL k a hne_k hL_eq).1]
      · have hq0 : (q : ℝ) ∈ potentialZeroSet μ ν := by rwa [← hcompl]
        have hneg : (p.1 - (q : ℝ)) * (p.2 - (q : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hq1) (sub_neg.mpr (hp2w.trans hwq))
        linarith [hq q hq0]

private lemma IsMartingaleCouplingMeasure.fst_restrict_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (π.restrict (s ×ˢ Set.univ)).fst = μ.restrict s := by
  ext A hA
  rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA),
    Measure.restrict_apply hA, ← Set.prod_univ,
    show (A ×ˢ Set.univ) ∩ (s ×ˢ Set.univ) = (A ∩ s) ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    hπ.isCoupling.measure_prod_univ (hA.inter hs)]

/-- On the potential coincidence locus `potentialZeroSet μ ν`, the second marginal of
`π.restrict (potentialZeroSet μ ν ×ˢ Set.univ)` coincides with `μ.restrict (potentialZeroSet μ ν)`.
-/
theorem IsMartingaleCouplingMeasure.snd_restrict_potentialZeroSet
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    (π.restrict (potentialZeroSet μ ν ×ˢ Set.univ)).snd = μ.restrict (potentialZeroSet μ ν) := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  have hzero_meas : MeasurableSet (potentialZeroSet μ ν) :=
    (isClosed_potentialZeroSet hπ.integrable_id_left hπ.integrable_id_right).measurableSet
  let π₀ := π.restrict (potentialZeroSet μ ν ×ˢ Set.univ)
  have hae : ∀ᵐ p ∂π₀, p.1 = p.2 := by
    rw [ae_restrict_iff' (hzero_meas.prod MeasurableSet.univ)]
    exact hπ.ae_fst_eq_snd_of_mem_potentialZeroSet.mono fun p hp hmem ↦ hp hmem.1
  calc π₀.snd = π₀.map Prod.snd := rfl
    _ = π₀.map Prod.fst := Measure.map_congr (Filter.EventuallyEq.symm hae)
    _ = π₀.fst := rfl
    _ = μ.restrict (potentialZeroSet μ ν) := hπ.fst_restrict_eq hzero_meas

/-- **Diagonal disintegration on `I_0`**: for any transport-plan martingale coupling `π` of `μ` and
`ν` on `ℝ`, restricting `π` to `potentialZeroSet μ ν ×ˢ Set.univ` yields the diagonal coupling
`(μ.restrict (potentialZeroSet μ ν)).diagonalCoupling`. -/
theorem IsMartingaleCouplingMeasure.restrict_potentialZeroSet_eq_diagonalCoupling
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    π.restrict (potentialZeroSet μ ν ×ˢ Set.univ) =
      (μ.restrict (potentialZeroSet μ ν)).diagonalCoupling := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  have hzero_meas : MeasurableSet (potentialZeroSet μ ν) :=
    (isClosed_potentialZeroSet hπ.integrable_id_left hπ.integrable_id_right).measurableSet
  let π₀ := π.restrict (potentialZeroSet μ ν ×ˢ Set.univ)
  let μ₀ := μ.restrict (potentialZeroSet μ ν)
  have : IsFiniteMeasure π₀ := by dsimp [π₀]; infer_instance
  have hc₁ : TauCeti.IsCoupling π₀ μ₀ μ₀ :=
    ⟨hπ.fst_restrict_eq hzero_meas, hπ.snd_restrict_potentialZeroSet⟩
  have hc₂ : TauCeti.IsCoupling μ₀.diagonalCoupling μ₀ μ₀ := μ₀.isCoupling_diagonalCoupling
  have hs₁ : ∀ᵐ p ∂π₀, p ∈ {z : ℝ × ℝ | z.1 = z.2} := by
    rw [ae_restrict_iff' (hzero_meas.prod MeasurableSet.univ)]
    exact hπ.ae_fst_eq_snd_of_mem_potentialZeroSet.mono fun p hp hmem ↦ hp hmem.1
  have hs₂ : ∀ᵐ p ∂μ₀.diagonalCoupling, p ∈ {z : ℝ × ℝ | z.1 = z.2} := by
    rw [ae_iff]
    have hcompl : {a : ℝ × ℝ | a ∉ {z : ℝ × ℝ | z.1 = z.2}} =
        {z : ℝ × ℝ | z.1 = z.2}ᶜ := rfl
    rw [hcompl, μ₀.diagonalCoupling_apply
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl]
    simp
  exact hc₁.eq_of_ae_mem_of_subsingleton hc₂ hs₁ hs₂ (ae_of_all μ₀ fun _ _ hy₁ _ hy₂ ↦
    hy₁.symm.trans hy₂)

/-- On each open-interval component `I_k := openIntervalComponent (potentialStrictSet μ ν) k`,
`π.restrict (I_k ×ˢ Set.univ)` is concentrated almost everywhere on `I_k ×ˢ closure I_k`. -/
theorem IsMartingaleCouplingMeasure.ae_mem_closure_of_mem_component
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) (k : ℕ) :
    ∀ᵐ p ∂(π.restrict (openIntervalComponent (potentialStrictSet μ ν) k ×ˢ Set.univ)),
      p ∈ openIntervalComponent (potentialStrictSet μ ν) k ×ˢ
        closure (openIntervalComponent (potentialStrictSet μ ν) k) := by
  let U := potentialStrictSet μ ν
  let I := openIntervalComponent U k
  have hU_open : IsOpen U := hπ.isOpen_potentialStrictSet
  have hI_open : IsOpen I := isOpen_openIntervalComponent hU_open k
  have hI_ord : Set.OrdConnected I := ordConnected_openIntervalComponent hU_open k
  have hcompl : Uᶜ = potentialZeroSet μ ν := hπ.compl_potentialStrictSet_eq
  by_cases hne : I.Nonempty
  · have hae_left : ∀ᵐ p ∂π, p.1 ∈ I → openIntervalLeft U k ≤ (p.2 : EReal) := by
      cases hL : openIntervalLeft U k using EReal.rec with
      | bot => exact ae_of_all π fun _ _ ↦ bot_le
      | top =>
        exact ae_of_all π fun p hp ↦ by
          dsimp only [I] at hp
          rw [openIntervalComponent_eq_setOf_lt hU_open k, hL] at hp
          exact absurd hp.1 (not_lt_of_ge le_top)
      | coe a =>
        have ha_zero : a ∈ potentialZeroSet μ ν :=
          hcompl ▸ openIntervalLeft_notMem_of_nonempty hU_open hne hL
        refine (hπ.ae_mul_sub_nonneg_of_measurePotential_eq ha_zero).mono fun p hp hpI ↦ ?_
        dsimp only [I] at hpI
        rw [openIntervalComponent_eq_setOf_lt hU_open k, hL] at hpI
        have hap1 : a < p.1 := EReal.coe_lt_coe_iff.mp hpI.1
        have hap2 : a ≤ p.2 := by
          by_contra hlt2
          push Not at hlt2
          have hneg : (p.1 - a) * (p.2 - a) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hap1) (sub_neg.mpr hlt2)
          linarith
        exact EReal.coe_le_coe_iff.mpr hap2
    have hae_right : ∀ᵐ p ∂π, p.1 ∈ I → (p.2 : EReal) ≤ openIntervalRight U k := by
      cases hR : openIntervalRight U k using EReal.rec with
      | top => exact ae_of_all π fun _ _ ↦ le_top
      | bot =>
        exact ae_of_all π fun p hp ↦ by
          dsimp only [I] at hp
          rw [openIntervalComponent_eq_setOf_lt hU_open k, hR] at hp
          exact absurd hp.2 (not_lt_of_ge bot_le)
      | coe b =>
        have hb_zero : b ∈ potentialZeroSet μ ν :=
          hcompl ▸ openIntervalRight_notMem_of_nonempty hU_open hne hR
        refine (hπ.ae_mul_sub_nonneg_of_measurePotential_eq hb_zero).mono fun p hp hpI ↦ ?_
        dsimp only [I] at hpI
        rw [openIntervalComponent_eq_setOf_lt hU_open k, hR] at hpI
        have hp1b : p.1 < b := EReal.coe_lt_coe_iff.mp hpI.2
        have hp2b : p.2 ≤ b := by
          by_contra hgt2
          push Not at hgt2
          have hneg : (p.1 - b) * (p.2 - b) < 0 :=
            mul_neg_of_neg_of_pos (sub_neg.mpr hp1b) (sub_pos.mpr hgt2)
          linarith
        exact EReal.coe_le_coe_iff.mpr hp2b
    rw [ae_restrict_iff' (hI_open.measurableSet.prod MeasurableSet.univ)]
    refine (hae_left.and hae_right).mono fun p ⟨hleft, hright⟩ hp_mem ↦ ?_
    refine ⟨hp_mem.1, mem_closure_of_sInf_le_and_le_sSup hI_open hI_ord hne ?_ ?_⟩
    · rw [← openIntervalLeft_of_nonempty hne]; exact hleft hp_mem.1
    · rw [← openIntervalRight_of_nonempty hne]; exact hright hp_mem.1
  · have hempty : openIntervalComponent (potentialStrictSet μ ν) k = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    simp only [hempty, Set.empty_prod, Measure.restrict_empty, ae_zero, Filter.eventually_bot]

/-- Restriction of a transport-plan martingale coupling `π` to `I_k ×ˢ Set.univ` (where
`I_k = openIntervalComponent (potentialStrictSet μ ν) k`) is a transport-plan martingale coupling
between `μ.restrict I_k` and `(π.restrict (I_k ×ˢ Set.univ)).snd`. -/
theorem IsMartingaleCouplingMeasure.isMartingaleCouplingMeasure_restrict_component
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) (k : ℕ) :
    IsMartingaleCouplingMeasure
      (π.restrict (openIntervalComponent (potentialStrictSet μ ν) k ×ˢ Set.univ))
      (μ.restrict (openIntervalComponent (potentialStrictSet μ ν) k))
      (π.restrict (openIntervalComponent (potentialStrictSet μ ν) k ×ˢ Set.univ)).snd := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  let I := openIntervalComponent (potentialStrictSet μ ν) k
  have hI_meas : MeasurableSet I :=
    (isOpen_openIntervalComponent hπ.isOpen_potentialStrictSet k).measurableSet
  let π_I := π.restrict (I ×ˢ Set.univ)
  have : IsFiniteMeasure π_I := by dsimp [π_I]; infer_instance
  have hcoupl : TauCeti.IsCoupling π_I (μ.restrict I) π_I.snd :=
    ⟨hπ.fst_restrict_eq hI_meas, rfl⟩
  have hfst_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) π_I :=
    hπ.integrable_fst.mono_measure Measure.restrict_le_self
  have hsnd_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) π_I :=
    hπ.integrable_snd.mono_measure Measure.restrict_le_self
  have hμ_int : Integrable (id : ℝ → ℝ) (μ.restrict I) := by
    rw [← hcoupl.fst_eq]
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst_int
  have hν_int : Integrable (id : ℝ → ℝ) π_I.snd :=
    (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_int
  refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨hcoupl, inferInstance, hμ_int, hν_int, fun s hs ↦ ?_⟩
  have hμ' : AEStronglyMeasurable (fun x : ℝ ↦ x) (Measure.map Prod.fst π_I) := by
    rw [← Measure.fst, hcoupl.fst_eq]
    exact hμ_int.aestronglyMeasurable
  rw [← hcoupl.fst_eq, Measure.fst, setIntegral_map hs hμ' measurable_fst.aemeasurable,
    ← Set.prod_univ, Measure.restrict_restrict (hs.prod MeasurableSet.univ),
    show (s ×ˢ Set.univ) ∩ (I ×ˢ Set.univ) = (s ∩ I) ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    Set.prod_univ]
  exact (hπ.isMartingaleCoupling.setIntegral_eq (hs.inter hI_meas)).symm

private lemma IsMartingaleCouplingMeasure.iUnion_potentialComponent_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    (⋃ n : ℕ, potentialComponent μ ν n) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ potentialStrictSet μ ν
  · rw [← iUnion_openIntervalComponent_eq hπ.isOpen_potentialStrictSet, Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + 1, hk⟩
  · rw [← Set.mem_compl_iff, hπ.compl_potentialStrictSet_eq] at hx
    exact ⟨0, hx⟩

/-- Countable reconstruction of a transport-plan martingale coupling `π` along
`potentialComponent μ ν`:
`Measure.sum (fun n ↦ π.restrict (potentialComponent μ ν n ×ˢ Set.univ)) = π`. -/
theorem IsMartingaleCouplingMeasure.sum_restrict_potentialComponent_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    Measure.sum (fun n : ℕ ↦ π.restrict (potentialComponent μ ν n ×ˢ Set.univ)) = π := by
  have : IsFiniteMeasure μ := hπ.isFiniteMeasure_left
  have : IsFiniteMeasure ν := hπ.isFiniteMeasure_right
  have hmeas : ∀ n : ℕ, MeasurableSet (potentialComponent μ ν n ×ˢ (Set.univ : Set ℝ)) := by
    intro n
    cases n with
    | zero =>
      exact (isClosed_potentialZeroSet hπ.integrable_id_left
        hπ.integrable_id_right).measurableSet.prod MeasurableSet.univ
    | succ k =>
      exact (isOpen_openIntervalComponent hπ.isOpen_potentialStrictSet k).measurableSet.prod
        MeasurableSet.univ
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ potentialComponent μ ν n ×ˢ (Set.univ : Set ℝ)) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun _ hxm hxn ↦
      Set.disjoint_left.mp (pairwise_disjoint_potentialComponent μ ν hmn) hxm.1 hxn.1
  have hunion : (⋃ n : ℕ, potentialComponent μ ν n ×ˢ (Set.univ : Set ℝ)) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    have hp1 : p.1 ∈ ⋃ n : ℕ, potentialComponent μ ν n := by
      rw [hπ.iUnion_potentialComponent_eq]
      exact Set.mem_univ p.1
    exact Set.mem_iUnion.mp hp1
  rw [← Measure.restrict_iUnion hdisj hmeas, hunion, Measure.restrict_univ]

/-- Countable reconstruction of the right marginal `ν` along `potentialComponent μ ν`:
`Measure.sum (fun n ↦ (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).snd) = ν`. -/
theorem IsMartingaleCouplingMeasure.sum_snd_restrict_potentialComponent_eq
    {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (hπ : IsMartingaleCouplingMeasure π μ ν) :
    Measure.sum (fun n : ℕ ↦ (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).snd) = ν := by
  have hmap : ∀ n : ℕ,
      (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).snd =
        (π.restrict (potentialComponent μ ν n ×ˢ Set.univ)).map Prod.snd := fun _ ↦ rfl
  simp_rw [hmap]
  rw [← Measure.map_sum measurable_snd.aemeasurable, hπ.sum_restrict_potentialComponent_eq]
  exact hπ.snd_eq


end OpenIntervalDecomposition

end ProbabilityTheory
