module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import TauCeti.MeasureTheory.Integral.Average

/-!
# Boundedly Finite Measures, Annular Decay, and Continuous Maximal Operators

This module formalizes measures finite on bounded sets (`MeasureTheory.IsFiniteMeasureOnBounded`),
Buckley's $\delta$-annular decay (`MeasureTheory.HasAnnularDecayWith`,
`MeasureTheory.HasAnnularDecay`), and Górka's continuity theorem showing `MeasureTheory.maximalBCF`
maps `X →ᵇ E` $1$-Lipschitzly into `X →ᵇ ℝ` without doubling or properness assumptions.

## Main declarations

* `MeasureTheory.IsFiniteMeasureOnBounded`, `MeasureTheory.measure_lt_top_of_isBounded`,
  `MeasureTheory.measure_ball_lt_top_of_bounded`, `MeasureTheory.measure_ball_ne_top_of_bounded`,
  `MeasureTheory.measure_closedBall_lt_top_of_bounded`, `MeasureTheory.measure_ball_pos_of_openPos`,
  `MeasureTheory.measureReal_ball_pos`, `MeasureTheory.separableSpace_of_isOpenPosMeasure`,
  `MeasureTheory.integrableOn_boundedContinuous_ball`,
  `MeasureTheory.integrableOn_norm_boundedContinuous_ball`: boundedly finite measures and ball API.
* `MeasureTheory.HasAnnularDecayWith`, `MeasureTheory.HasAnnularDecay`,
  `MeasureTheory.annularDecayConst`, `MeasureTheory.hasAnnularDecayWith_annularDecayConst`,
  `MeasureTheory.one_le_annularDecayConst`, `MeasureTheory.hasAnnularDecayWith_iff_measureReal`,
  `MeasureTheory.HasAnnularDecayWith.measureReal_ball_add_diff_le`,
  `MeasureTheory.HasAnnularDecayWith.mono_const`,
  `MeasureTheory.HasAnnularDecayWith.of_exponent_le`,
  `MeasureTheory.HasAnnularDecay.of_exponent_le`,
  `MeasureTheory.measure_sphere_eq_zero_of_hasAnnularDecay`: Buckley's $\delta$-annular decay API.
* `MeasureTheory.realMaximalFunction`, `MeasureTheory.nonempty_image_setAverage_abs_ball`,
  `MeasureTheory.bddAbove_image_setAverage_abs_ball`,
  `MeasureTheory.realMaximalFunction_eq_sSup_setAverage_abs`,
  `MeasureTheory.realMaximalFunction_eq_sSup_setAverage_norm`,
  `MeasureTheory.setAverage_norm_ball_le_realMaximalFunction`,
  `MeasureTheory.exists_pos_realMaximalFunction_le_setAverage_add`,
  `MeasureTheory.norm_apply_le_realMaximalFunction`, `MeasureTheory.realMaximalFunction_add_le`,
  `MeasureTheory.abs_realMaximalFunction_sub_le`,
  `MeasureTheory.abs_realMaximalFunction_sub_le_norm`, `MeasureTheory.realMaximalFunction_smul`,
  `MeasureTheory.continuous_realMaximalFunction_of_hasAnnularDecay`, `MeasureTheory.maximalBCF`,
  `MeasureTheory.lipschitzWith_maximalBCF`: real maximal calculus and Górka's continuity theorem.
* `MeasureTheory.hasAnnularDecayWith_one_volume_real`, `MeasureTheory.hasAnnularDecay_volume_real`,
  `MeasureTheory.instHasAnnularDecayOneVolumeReal`,
  `MeasureTheory.continuous_realMaximalFunction_volume_real`,
  `MeasureTheory.not_hasAnnularDecay_dirac_add_dirac_real`: positive and negative witnesses on `ℝ`.

## References

* Piotr Michał Bies, Michał Gaczkowski, Przemysław Górka, *Maximal operator in Hölder spaces*,
  arXiv:2303.16713 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Measures Finite on Bounded Sets (`def:mm-annular-decay`, `prop:mm-annular-basic`) -/

/-- A measure `μ` is finite on bounded sets if `μ s < ∞` for every bounded `s : Set X`. -/
class IsFiniteMeasureOnBounded {X : Type*} [Bornology X] {_ : MeasurableSpace X}
    (μ : Measure X) : Prop where
  /-- Every bounded subset has finite `μ`-measure. -/
  protected lt_top_of_isBounded : ∀ ⦃s : Set X⦄, Bornology.IsBounded s → μ s < ∞

section Bornology
variable {X : Type*} [Bornology X] [MeasurableSpace X] {μ : Measure X} {s : Set X}

@[grind =] theorem isFiniteMeasureOnBounded_iff :
    IsFiniteMeasureOnBounded μ ↔ ∀ ⦃s : Set X⦄, Bornology.IsBounded s → μ s < ∞ :=
  ⟨fun h ↦ h.lt_top_of_isBounded, fun h ↦ ⟨h⟩⟩

/-- Every bounded subset has finite measure under `IsFiniteMeasureOnBounded`. -/
theorem measure_lt_top_of_isBounded [IsFiniteMeasureOnBounded μ] (hs : Bornology.IsBounded s) :
    μ s < ∞ := IsFiniteMeasureOnBounded.lt_top_of_isBounded hs

/-- Every bounded subset has measure distinct from `∞` under `IsFiniteMeasureOnBounded`. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem measure_ne_top_of_isBounded [IsFiniteMeasureOnBounded μ] (hs : Bornology.IsBounded s) :
    μ s ≠ ∞ := (measure_lt_top_of_isBounded hs).ne

/-- Every finite measure on a bornological space is finite on bounded sets. -/
instance (priority := 100) instIsFiniteMeasureOnBoundedOfIsFiniteMeasure (ν : Measure X)
    [IsFiniteMeasure ν] : IsFiniteMeasureOnBounded ν := ⟨fun _ _ ↦ measure_lt_top ν _⟩

/-- The zero measure is finite on bounded sets. -/
instance instIsFiniteMeasureOnBoundedZero : IsFiniteMeasureOnBounded (0 : Measure X) :=
  ⟨fun _ _ ↦ by simp⟩

/-- The sum of two measures finite on bounded sets is finite on bounded sets. -/
instance instIsFiniteMeasureOnBoundedAdd (μ₁ μ₂ : Measure X) [IsFiniteMeasureOnBounded μ₁]
    [IsFiniteMeasureOnBounded μ₂] : IsFiniteMeasureOnBounded (μ₁ + μ₂) :=
  ⟨fun _ hs ↦ add_apply μ₁ μ₂ _ ▸
    ENNReal.add_lt_top.mpr ⟨measure_lt_top_of_isBounded hs, measure_lt_top_of_isBounded hs⟩⟩

/-- Scaling a measure finite on bounded sets by `c : ℝ≥0` preserves finiteness on bounded sets. -/
instance instIsFiniteMeasureOnBoundedSMulNNReal (ν : Measure X) [IsFiniteMeasureOnBounded ν]
    (c : ℝ≥0) : IsFiniteMeasureOnBounded (c • ν) :=
  ⟨fun _ hs ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top_of_isBounded hs)⟩

/-- Restricting a measure finite on bounded sets preserves finiteness on bounded sets. -/
instance instIsFiniteMeasureOnBoundedRestrict {ν : Measure X} [IsFiniteMeasureOnBounded ν]
    {t : Set X} : IsFiniteMeasureOnBounded (ν.restrict t) :=
  ⟨fun _ hs ↦ (Measure.restrict_apply_le _ _).trans_lt (measure_lt_top_of_isBounded hs)⟩
end Bornology

section PseudoMetricSpace
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Every open ball has finite measure under `IsFiniteMeasureOnBounded`. -/
theorem measure_ball_lt_top_of_bounded [IsFiniteMeasureOnBounded μ] {x : X} {r : ℝ} :
    μ (ball x r) < ∞ := measure_lt_top_of_isBounded isBounded_ball

/-- Every open ball has measure distinct from `∞` under `IsFiniteMeasureOnBounded`. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem measure_ball_ne_top_of_bounded [IsFiniteMeasureOnBounded μ] {x : X} {r : ℝ} :
    μ (ball x r) ≠ ∞ := measure_ball_lt_top_of_bounded.ne

/-- Every closed ball has finite measure under `IsFiniteMeasureOnBounded`. -/
theorem measure_closedBall_lt_top_of_bounded [IsFiniteMeasureOnBounded μ] {x : X} {r : ℝ} :
    μ (closedBall x r) < ∞ := measure_lt_top_of_isBounded isBounded_closedBall

/-- Every closed ball has measure distinct from `∞` under `IsFiniteMeasureOnBounded`. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem measure_closedBall_ne_top_of_bounded [IsFiniteMeasureOnBounded μ] {x : X} {r : ℝ} :
    μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top_of_bounded.ne

/-- Every open ball of positive radius has strictly positive measure under `μ.IsOpenPosMeasure`. -/
theorem measure_ball_pos_of_openPos (μ : Measure X) [μ.IsOpenPosMeasure] (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (ball x r) := Metric.measure_ball_pos μ x hr

/-- Open balls of radius `r > 0` have `0 < μ.real (ball x r)` under open positivity. -/
theorem measureReal_ball_pos (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos_of_openPos μ x hr).ne' measure_ball_ne_top_of_bounded

/-- On a proper pseudometric space, finiteness on compacts implies finiteness on bounded sets. -/
instance (priority := 100) instIsFiniteMeasureOnBoundedOfProper [ProperSpace X] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasureOnBounded ν := ⟨fun _ hs ↦ hs.measure_lt_top⟩

/-- Every measure finite on bounded sets of a pseudometric space is locally finite. -/
instance (priority := 100) instIsLocallyFiniteMeasureOfIsFiniteMeasureOnBounded (ν : Measure X)
    [IsFiniteMeasureOnBounded ν] : IsLocallyFiniteMeasure ν :=
  ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, measure_ball_lt_top_of_bounded⟩⟩

/-- Every measure finite on bounded sets of a pseudometric space is `σ`-finite. -/
instance (priority := 100) instSigmaFiniteOfIsFiniteMeasureOnBounded (ν : Measure X)
    [IsFiniteMeasureOnBounded ν] : SigmaFinite ν := by
  classical
  refine ⟨⟨{
    set := fun n ↦ if h : Nonempty X then ball (Classical.choice h) (n + 1) else ∅
    set_mem := fun _ ↦ mem_univ _
    finite := fun n ↦ by split_ifs with h; exacts [measure_ball_lt_top_of_bounded, by simp]
    spanning := by
      by_cases h : Nonempty X
      · simp only [h, ↓reduceDIte, iUnion_ball_nat_succ]
      · have : IsEmpty X := not_nonempty_iff.mp h
        simp only [h, ↓reduceDIte, iUnion_empty, eq_iff_true_of_subsingleton] }⟩⟩

/-- Every `TauCeti.MetricMeasureSpace` reference measure is finite on bounded sets. -/
instance instIsFiniteMeasureOnBoundedReference {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (M : TauCeti.MetricMeasureSpace Y) : IsFiniteMeasureOnBounded M.reference :=
  ⟨fun s hs ↦ M.finite_bounded s hs⟩

/-- An opens-measurable $s$-finite open-positive measure on a pseudometric space forces the
underlying pseudometric space to be separable (and hence second-countable). -/
theorem separableSpace_of_isOpenPosMeasure [OpensMeasurableSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] [SFinite μ] : TopologicalSpace.SeparableSpace X := by
  have hex : ∀ m : ℕ, ∃ Z : Set X, Z.Countable ∧
      ∀ x : X, ∃ z ∈ Z, dist x z < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    set δ : ℝ := ((m : ℝ) + 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (by positivity)
    let P : Set (Set X) := {S : Set X | S.Pairwise fun x y ↦ δ ≤ dist x y}
    obtain ⟨Z, hZmax⟩ := zorn_subset P fun c hc hchain ↦ ⟨⋃₀ c,
      fun x ⟨sx, hsx, hxs⟩ y ⟨sy, hsy, hys⟩ hxy ↦ (hchain.total hsx hsy).elim
        (fun hsub ↦ hc hsy (hsub hxs) hys hxy) (fun hsub ↦ hc hsx hxs (hsub hys) hxy),
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
    have hdisj : Pairwise (Disjoint on fun z : Z ↦ ball (z : X) (δ / 2)) := fun u v huv ↦
      disjoint_left.mpr fun w hwu hwv ↦ by
        have hsep : δ ≤ dist (u : X) (v : X) :=
          hZmax.prop u.property v.property (Subtype.coe_ne_coe.mpr huv)
        rw [mem_ball] at hwu hwv; linarith [dist_triangle_left (u : X) (v : X) w]
    have hpos : {z : Z | 0 < μ (ball (z : X) (δ / 2))} = univ :=
      eq_univ_of_forall fun z ↦ measure_ball_pos_of_openPos μ z.val (half_pos hδ)
    have : Countable Z := countable_univ_iff.mp
      (hpos ▸ Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_ball) hdisj)
    refine ⟨Z, to_countable Z, fun x ↦ ?_⟩
    by_contra! hfar
    by_cases hxZ : x ∈ Z
    · exact (hfar x hxZ).not_gt (by simpa using hδ)
    · have hins : insert x Z ∈ P := Set.pairwise_insert.mpr
        ⟨hZmax.prop, fun z hz _ ↦ ⟨hfar z hz, by simpa [dist_comm] using hfar z hz⟩⟩
      exact hxZ (hZmax.eq_of_subset hins (subset_insert x Z) ▸ mem_insert x Z)
  choose Z hZ_count hZ_dense using hex
  refine ⟨⟨⋃ m : ℕ, Z m, countable_iUnion hZ_count, dense_iff.mpr fun x r hr ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_gt r⁻¹
  have hinv : ((m : ℝ) + 1)⁻¹ < r := (inv_lt_comm₀ (by positivity) hr).mpr (hm.trans (lt_add_one _))
  obtain ⟨z, hz, hxz⟩ := hZ_dense m x
  exact ⟨z, by simpa [dist_comm] using hxz.trans hinv, mem_iUnion.mpr ⟨m, hz⟩⟩
end PseudoMetricSpace

section BoundedContinuousIntegrable
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasureOnBounded μ]

/-- Every `f : X →ᵇ ℝ` is Bochner integrable on bounded sets without separability on `X`. -/
theorem integrableOn_boundedContinuous_of_isBounded (f : X →ᵇ ℝ) {s : Set X}
    (hs : Bornology.IsBounded s) : IntegrableOn (f : X → ℝ) s μ := by
  have : Fact (μ s < ∞) := ⟨measure_lt_top_of_isBounded hs⟩; exact f.integrable (μ.restrict s)

/-- For `g : X →ᵇ E`, `y ↦ ‖g y‖` is integrable on bounded sets without separability. -/
theorem integrableOn_norm_boundedContinuous_of_isBounded (g : X →ᵇ E) {s : Set X}
    (hs : Bornology.IsBounded s) : IntegrableOn (fun y ↦ ‖g y‖) s μ :=
  integrableOn_boundedContinuous_of_isBounded g.normComp hs

/-- Every `f : X →ᵇ ℝ` is Bochner integrable on open balls without separability on `X`. -/
theorem integrableOn_boundedContinuous_ball (f : X →ᵇ ℝ) (x : X) (r : ℝ) :
    IntegrableOn (f : X → ℝ) (ball x r) μ :=
  integrableOn_boundedContinuous_of_isBounded f isBounded_ball

/-- For `g : X →ᵇ E`, `y ↦ ‖g y‖` is Bochner integrable on open balls without separability. -/
theorem integrableOn_norm_boundedContinuous_ball (g : X →ᵇ E) (x : X) (r : ℝ) :
    IntegrableOn (fun y ↦ ‖g y‖) (ball x r) μ :=
  integrableOn_norm_boundedContinuous_of_isBounded g isBounded_ball

/-- Every `f : X →ᵇ ℝ` is Bochner integrable on closed balls without separability on `X`. -/
theorem integrableOn_boundedContinuous_closedBall (f : X →ᵇ ℝ) (x : X) (r : ℝ) :
    IntegrableOn (f : X → ℝ) (closedBall x r) μ :=
  integrableOn_boundedContinuous_of_isBounded f isBounded_closedBall

/-- For `g : X →ᵇ E`, `y ↦ ‖g y‖` is Bochner integrable on closed balls without separability. -/
theorem integrableOn_norm_boundedContinuous_closedBall (g : X →ᵇ E) (x : X) (r : ℝ) :
    IntegrableOn (fun y ↦ ‖g y‖) (closedBall x r) μ :=
  integrableOn_norm_boundedContinuous_of_isBounded g isBounded_closedBall
end BoundedContinuousIntegrable

/-! ### 2. Buckley's $\delta$-Annular Decay (`def:mm-annular-decay`, `prop:mm-annular-basic`) -/

/-- Buckley's quantitative `δ`-annular decay property with constant `K`: `1 ≤ K` and for every
`x : X`, `r > 0`, and `ε ∈ (0, 1)`,
`μ (ball x r \ ball x (r * (1 - ε))) ≤ ENNReal.ofReal (K * ε ^ δ) * μ (ball x r)`. -/
def HasAnnularDecayWith {X : Type*} [PseudoMetricSpace X] {_ : MeasurableSpace X}
    (μ : Measure X) (δ K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (x : X) {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
    μ (ball x r \ ball x (r * (1 - ε))) ≤ ENNReal.ofReal (K * ε ^ δ) * μ (ball x r)

/-- Typeclass asserting that `μ` satisfies Buckley's `δ`-annular decay property for some `K ≥ 1`. -/
class HasAnnularDecay {X : Type*} [PseudoMetricSpace X] {_ : MeasurableSpace X}
    (μ : Measure X) (δ : ℝ) : Prop where
  /-- Existence of an admissible annular decay constant `K ≥ 1`. -/
  exists_hasAnnularDecayWith : ∃ K : ℝ, HasAnnularDecayWith μ δ K

section AnnularDecay
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {δ δ' K K' : ℝ}

theorem hasAnnularDecayWith_def (μ : Measure X) (δ K : ℝ) :
    HasAnnularDecayWith μ δ K = (1 ≤ K ∧ ∀ (x : X) {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      μ (ball x r \ ball x (r * (1 - ε))) ≤ ENNReal.ofReal (K * ε ^ δ) * μ (ball x r)) := rfl

@[grind =] theorem hasAnnularDecayWith_iff :
    HasAnnularDecayWith μ δ K ↔ 1 ≤ K ∧ ∀ (x : X) {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      μ (ball x r \ ball x (r * (1 - ε))) ≤ ENNReal.ofReal (K * ε ^ δ) * μ (ball x r) := Iff.rfl

/-- Every annular decay constant satisfies `1 ≤ K`. -/
theorem HasAnnularDecayWith.one_le (h : HasAnnularDecayWith μ δ K) : 1 ≤ K := h.1

/-- Every annular decay constant is nonnegative. -/
theorem HasAnnularDecayWith.nonneg (h : HasAnnularDecayWith μ δ K) : 0 ≤ K := zero_le_one.trans h.1

/-- Inner-annulus measure estimate from `HasAnnularDecayWith`. -/
theorem HasAnnularDecayWith.measure_ball_diff_le (h : HasAnnularDecayWith μ δ K) (x : X)
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ (ball x r \ ball x (r * (1 - ε))) ≤ ENNReal.ofReal (K * ε ^ δ) * μ (ball x r) :=
  h.2 x hr hε0 hε1

@[grind =] theorem hasAnnularDecay_iff : HasAnnularDecay μ δ ↔ ∃ K : ℝ, HasAnnularDecayWith μ δ K :=
  ⟨fun h ↦ h.exists_hasAnnularDecayWith, fun h ↦ ⟨h⟩⟩

/-- Forgetful constructor from `HasAnnularDecayWith` to `HasAnnularDecay`. -/
theorem HasAnnularDecayWith.hasAnnularDecay (h : HasAnnularDecayWith μ δ K) :
    HasAnnularDecay μ δ := ⟨⟨K, h⟩⟩

/-- Chosen `δ`-annular decay constant of `μ` (defaulting to `1` when `¬ HasAnnularDecay μ δ`). -/
noncomputable def annularDecayConst (μ : Measure X) (δ : ℝ) : ℝ := by
  classical exact if h : HasAnnularDecay μ δ then h.exists_hasAnnularDecayWith.choose else 1

/-- Under `[HasAnnularDecay μ δ]`, `μ` satisfies `HasAnnularDecayWith` with `annularDecayConst`. -/
theorem hasAnnularDecayWith_annularDecayConst (μ : Measure X) (δ : ℝ) [h : HasAnnularDecay μ δ] :
    HasAnnularDecayWith μ δ (annularDecayConst μ δ) := by
  simp only [annularDecayConst, h, ↓reduceDIte]; exact h.exists_hasAnnularDecayWith.choose_spec

/-- The chosen constant `annularDecayConst μ δ` is always at least `1`. -/
theorem one_le_annularDecayConst (μ : Measure X) (δ : ℝ) : 1 ≤ annularDecayConst μ δ := by
  rw [annularDecayConst]; split_ifs with h
  · exact h.exists_hasAnnularDecayWith.choose_spec.one_le
  · exact le_rfl

/-- Monotonicity of `HasAnnularDecayWith` in the constant `K ≤ K'`. -/
theorem HasAnnularDecayWith.mono_const (h : HasAnnularDecayWith μ δ K) (hKK' : K ≤ K') :
    HasAnnularDecayWith μ δ K' :=
  ⟨h.one_le.trans hKK', fun x {_ _} hr hε0 hε1 ↦ (h.measure_ball_diff_le x hr hε0 hε1).trans <|
    mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg hε0.le δ)))
      zero_le⟩

/-- Lowering the annular decay exponent from `δ` to `δ' ≤ δ` preserves the constant `K`. -/
theorem HasAnnularDecayWith.of_exponent_le (h : HasAnnularDecayWith μ δ K) (hδ : δ' ≤ δ) :
    HasAnnularDecayWith μ δ' K :=
  ⟨h.one_le, fun x {_ _} hr hε0 hε1 ↦ (h.measure_ball_diff_le x hr hε0 hε1).trans <|
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hδ) h.nonneg))
      zero_le⟩

/-- Typeclass exponent-lowering rule for `HasAnnularDecay`. -/
theorem HasAnnularDecay.of_exponent_le [HasAnnularDecay μ δ] (hδ : δ' ≤ δ) :
    HasAnnularDecay μ δ' :=
  ((hasAnnularDecayWith_annularDecayConst μ δ).of_exponent_le hδ).hasAnnularDecay

/-- Outer-annulus inequality in `ℝ≥0∞` for `0 < r` and `0 < s`. -/
theorem HasAnnularDecayWith.measure_ball_add_diff_le (h : HasAnnularDecayWith μ δ K) (x : X)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    μ (ball x (r + s) \ ball x r) ≤
      ENNReal.ofReal (K * (s / (r + s)) ^ δ) * μ (ball x (r + s)) := by
  have hrs : 0 < r + s := add_pos hr hs
  have hrad : (r + s) * (1 - s / (r + s)) = r := by field_simp [hrs.ne']; ring
  simpa only [hrad] using h.measure_ball_diff_le x hrs (div_pos hs hrs)
    ((div_lt_one hrs).mpr (lt_add_of_pos_left s hr))

/-- Real-measure inequality for inner annuli under `IsFiniteMeasureOnBounded μ`. -/
theorem HasAnnularDecayWith.measureReal_ball_diff_le [IsFiniteMeasureOnBounded μ]
    (h : HasAnnularDecayWith μ δ K) (x : X) {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    μ.real (ball x r \ ball x (r * (1 - ε))) ≤ K * ε ^ δ * μ.real (ball x r) := by
  have hKε : 0 ≤ K * ε ^ δ := mul_nonneg h.nonneg (Real.rpow_nonneg hε0.le δ)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_ne_top_of_bounded) (h.measure_ball_diff_le x hr hε0 hε1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKε, ← measureReal_def, ← measureReal_def] at hle

/-- Equivalent `μ.real` form of `HasAnnularDecayWith` under `IsFiniteMeasureOnBounded`. -/
theorem hasAnnularDecayWith_iff_measureReal [IsFiniteMeasureOnBounded μ] :
    HasAnnularDecayWith μ δ K ↔ 1 ≤ K ∧ ∀ (x : X) {r ε : ℝ}, 0 < r → 0 < ε → ε < 1 →
      μ.real (ball x r \ ball x (r * (1 - ε))) ≤ K * ε ^ δ * μ.real (ball x r) := by
  refine ⟨fun h ↦ ⟨h.one_le, fun x {_ _} hr hε0 hε1 ↦ h.measureReal_ball_diff_le x hr hε0 hε1⟩,
    fun ⟨hK, hreal⟩ ↦ ⟨hK, fun x {r ε} hr hε0 hε1 ↦ ?_⟩⟩
  have hdiff_ne : μ (ball x r \ ball x (r * (1 - ε))) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_ne_top_of_bounded
  rw [← ENNReal.ofReal_toReal hdiff_ne, ← ENNReal.ofReal_toReal measure_ball_ne_top_of_bounded,
    ← measureReal_def, ← measureReal_def,
    ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hε0.le δ))]
  exact ENNReal.ofReal_le_ofReal (hreal x hr hε0 hε1)

/-- Outer-annulus inequality in `μ.real` under `IsFiniteMeasureOnBounded μ`. -/
theorem HasAnnularDecayWith.measureReal_ball_add_diff_le [IsFiniteMeasureOnBounded μ]
    (h : HasAnnularDecayWith μ δ K) (x : X) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    μ.real (ball x (r + s) \ ball x r) ≤
      K * (s / (r + s)) ^ δ * μ.real (ball x (r + s)) := by
  have hrs : 0 < r + s := add_pos hr hs
  have hrad : (r + s) * (1 - s / (r + s)) = r := by field_simp [hrs.ne']; ring
  simpa only [hrad] using h.measureReal_ball_diff_le x hrs (div_pos hs hrs)
    ((div_lt_one hrs).mpr (lt_add_of_pos_left s hr))

/-- Positive-radius spheres are `μ`-null under bounded finiteness and `δ`-annular decay. -/
theorem measure_sphere_eq_zero_of_hasAnnularDecay [IsFiniteMeasureOnBounded μ] (hδ : 0 < δ)
    [HasAnnularDecay μ δ] (x : X) {r : ℝ} (hr : 0 < r) :
    μ (sphere x r) = 0 := by
  have hK := hasAnnularDecayWith_annularDecayConst μ δ
  set K := annularDecayConst μ δ
  have hsphere_ne : μ (sphere x r) ≠ ∞ :=
    measure_ne_top_of_subset sphere_subset_closedBall measure_closedBall_ne_top_of_bounded
  suffices hreal : μ.real (sphere x r) = 0 from (measureReal_eq_zero_iff hsphere_ne).mp hreal
  have htend : Tendsto
      (fun n : ℕ ↦ 2 * K * (((n : ℝ) + 3)⁻¹) ^ δ * μ.real (ball x (2 * r))) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 2 * K * ε ^ δ * μ.real (ball x (2 * r))) 0 :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le))).mul
        continuousAt_const
    have hval : 2 * K * (0 : ℝ) ^ δ * μ.real (ball x (2 * r)) = 0 := by
      simp [Real.zero_rpow hδ.ne']
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := hcont.tendsto.comp hinv; rwa [hval] at hcomp
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_)
    measureReal_nonneg
  set ε : ℝ := ((n : ℝ) + 3)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (by positivity)
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 3)
  have hs : 0 < r * ε := mul_pos hr hε0
  have hsub : sphere x r ⊆
      (ball x (r + r * ε) \ ball x r) ∪ (ball x r \ ball x (r * (1 - ε))) := fun y hy ↦ by
    rw [mem_sphere] at hy
    by_cases hyr : y ∈ ball x r
    · exact Or.inr ⟨hyr, fun hinner ↦ by rw [mem_ball, hy] at hinner; nlinarith⟩
    · exact Or.inl ⟨by rw [mem_ball, hy]; linarith, hyr⟩
  have hquot_le : (r * ε) / (r + r * ε) ≤ ε := (div_le_iff₀ (add_pos hr hs)).mpr (by nlinarith)
  have hKε_nonneg : 0 ≤ K * ε ^ δ := mul_nonneg hK.nonneg (Real.rpow_nonneg hε0.le δ)
  have houter : μ.real (ball x (r + r * ε) \ ball x r) ≤ K * ε ^ δ * μ.real (ball x (2 * r)) :=
    (hK.measureReal_ball_add_diff_le x hr hs).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hquot_le hδ.le) hK.nonneg)
      (measureReal_mono (ball_subset_ball (by nlinarith)) measure_ball_ne_top_of_bounded)
      measureReal_nonneg hKε_nonneg
  have hinner : μ.real (ball x r \ ball x (r * (1 - ε))) ≤ K * ε ^ δ * μ.real (ball x (2 * r)) :=
    (hK.measureReal_ball_diff_le x hr hε0 hε1).trans <| mul_le_mul_of_nonneg_left
      (measureReal_mono (ball_subset_ball (by linarith)) measure_ball_ne_top_of_bounded) hKε_nonneg
  have hunion_ne :
      μ ((ball x (r + r * ε) \ ball x r) ∪ (ball x r \ ball x (r * (1 - ε)))) ≠ ∞ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_mono sdiff_subset).trans_lt measure_ball_lt_top_of_bounded,
        (measure_mono sdiff_subset).trans_lt measure_ball_lt_top_of_bounded⟩)).ne
  exact (measureReal_mono hsub hunion_ne).trans
    ((measureReal_union_le _ _).trans ((add_le_add houter hinner).trans_eq (by ring)))
end AnnularDecay

/-! ### 3. Real Centered Hardy–Littlewood Maximal Operator (`thm:mm-maximal-bcf-continuity`) -/

/-- The real-valued centered Hardy–Littlewood maximal function `M_μ^ℝ f x = (M_μ f x).toReal`. -/
noncomputable def realMaximalFunction {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : X → E) (x : X) : ℝ :=
  (TauCeti.maximalFunction μ f x).toReal

section RealMaximalBasic
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

theorem realMaximalFunction_def (μ : Measure X) (f : X → E) (x : X) :
    realMaximalFunction μ f x = (TauCeti.maximalFunction μ f x).toReal := rfl

/-- The real centered maximal function is nonnegative everywhere. -/
theorem realMaximalFunction_nonneg (μ : Measure X) (f : X → E) (x : X) :
    0 ≤ realMaximalFunction μ f x := ENNReal.toReal_nonneg

@[simp] theorem realMaximalFunction_zero (μ : Measure X) (x : X) :
    realMaximalFunction μ (0 : X → E) x = 0 := by simp [realMaximalFunction]

/-- The image of `Set.Ioi (0 : ℝ)` under any ball-average functional is nonempty. -/
theorem nonempty_image_setAverage_abs_ball (μ : Measure X) (f : X → ℝ) (x : X) :
    ((fun r ↦ ⨍ y in ball x r, |f y| ∂μ) '' Ioi (0 : ℝ)).Nonempty :=
  ⟨⨍ y in ball x 1, |f y| ∂μ, 1, one_pos, rfl⟩

/-- Pointwise extended-norm bound `TauCeti.maximalFunction μ f x ≤ ‖f‖ₑ` for `f : X →ᵇ E`. -/
theorem maximalFunction_le_enorm_of_boundedContinuous (μ : Measure X) (f : X →ᵇ E) (x : X) :
    TauCeti.maximalFunction μ f x ≤ ‖f‖ₑ :=
  (TauCeti.maximalFunction_le_eLpNormEssSup μ f x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun y ↦
      ENNReal.coe_le_coe.mpr (f.nnNorm_coe_le_nnNorm y)))

/-- For every `f : X →ᵇ E`, `TauCeti.maximalFunction μ f x < ∞` everywhere. -/
theorem maximalFunction_lt_top_of_boundedContinuous (μ : Measure X) (f : X →ᵇ E) (x : X) :
    TauCeti.maximalFunction μ f x < ∞ :=
  (maximalFunction_le_enorm_of_boundedContinuous μ f x).trans_lt eNorm_lt_top

/-- Uniform supremum bound `realMaximalFunction μ f x ≤ ‖f‖` for `f : X →ᵇ E`. -/
theorem realMaximalFunction_le_norm (μ : Measure X) (f : X →ᵇ E) (x : X) :
    realMaximalFunction μ f x ≤ ‖f‖ := by
  simpa only [realMaximalFunction, toReal_eNorm] using
    ENNReal.toReal_mono eNorm_ne_top (maximalFunction_le_enorm_of_boundedContinuous μ f x)

private lemma realMaximalFunction_neg_bcf (μ : Measure X) (f : X →ᵇ E) (x : X) :
    realMaximalFunction μ (-f : X →ᵇ E) x = realMaximalFunction μ f x :=
  congrArg ENNReal.toReal (TauCeti.maximalFunction_congr_ae (.of_forall fun _ ↦ by simp))

/-- Scalar homogeneity `realMaximalFunction μ (c • f) x = |c| * realMaximalFunction μ f x`. -/
theorem realMaximalFunction_smul [NormedSpace ℝ E] {μ : Measure X} (c : ℝ) (f : X →ᵇ E) (x : X) :
    realMaximalFunction μ (c • f : X →ᵇ E) x = |c| * realMaximalFunction μ f x := by
  have hcoe : (((c • f : X →ᵇ E) : X → E)) = c • (f : X → E) := rfl
  rw [realMaximalFunction_def, hcoe, TauCeti.maximalFunction_const_smul,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ← realMaximalFunction_def]
end RealMaximalBasic

section RealMaximalCalculus
private lemma setLAverage_enorm_eq_ofReal_setAverage_norm_of_integrableOn {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X} {s : Set X} {g : X → E}
    (hg : IntegrableOn (fun y ↦ ‖g y‖) s ν) :
    ⨍⁻ y in s, ‖g y‖ₑ ∂ν = ENNReal.ofReal (⨍ y in s, ‖g y‖ ∂ν) := by
  simpa only [eNorm_norm, norm_norm] using TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hg

private lemma setAverage_nonneg_of_forall_nonneg {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s : Set X} {g : X → ℝ} (hg : ∀ y, 0 ≤ g y) : 0 ≤ ⨍ y in s, g y ∂ν := by
  rw [setAverage_eq]; exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg hg)

private lemma bddAbove_and_realMaximalFunction_eq_sSup_of_integrableOn_norm {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X} {g : X → E}
    {x : X} (hfin : TauCeti.maximalFunction ν g x < ∞)
    (hint : ∀ {r : ℝ}, 0 < r → IntegrableOn (fun y ↦ ‖g y‖) (ball x r) ν) :
    BddAbove ((fun r ↦ ⨍ y in ball x r, ‖g y‖ ∂ν) '' Ioi (0 : ℝ)) ∧
      realMaximalFunction ν g x = sSup ((fun r ↦ ⨍ y in ball x r, ‖g y‖ ∂ν) '' Ioi (0 : ℝ)) := by
  have hle_max : ∀ {r : ℝ}, 0 < r → (⨍ y in ball x r, ‖g y‖ ∂ν) ≤ realMaximalFunction ν g x :=
    fun hr ↦ by
      have hle := ENNReal.toReal_mono hfin.ne (TauCeti.setLAverage_le_maximalFunction ν g x hr)
      rwa [setLAverage_enorm_eq_ofReal_setAverage_norm_of_integrableOn (hint hr),
        ENNReal.toReal_ofReal (setAverage_nonneg_of_forall_nonneg fun _ ↦ norm_nonneg _),
        ← realMaximalFunction_def] at hle
  have hbdd : BddAbove ((fun r ↦ ⨍ y in ball x r, ‖g y‖ ∂ν) '' Ioi (0 : ℝ)) :=
    ⟨realMaximalFunction ν g x, by rintro _ ⟨r, hr, rfl⟩; exact hle_max hr⟩
  have hne : ((fun r ↦ ⨍ y in ball x r, ‖g y‖ ∂ν) '' Ioi (0 : ℝ)).Nonempty :=
    ⟨⨍ y in ball x 1, ‖g y‖ ∂ν, 1, one_pos, rfl⟩
  refine ⟨hbdd, le_antisymm ?_ (csSup_le hne fun _ ⟨r, hr, h⟩ ↦ h ▸ hle_max hr)⟩
  set S := sSup ((fun r ↦ ⨍ y in ball x r, ‖g y‖ ∂ν) '' Ioi (0 : ℝ))
  have hS_nonneg : 0 ≤ S :=
    (setAverage_nonneg_of_forall_nonneg fun _ ↦ norm_nonneg _).trans
      (le_csSup hbdd ⟨1, one_pos, rfl⟩)
  have hle_enn : TauCeti.maximalFunction ν g x ≤ ENNReal.ofReal S :=
    TauCeti.maximalFunction_le fun r hr ↦ by
      rw [setLAverage_enorm_eq_ofReal_setAverage_norm_of_integrableOn (hint hr)]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨r, hr, rfl⟩)
  simpa only [realMaximalFunction, ENNReal.toReal_ofReal hS_nonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]

private lemma setAverage_ball_le_of_forall_mem_le {g : X → ℝ} {x : X} {r C : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (ball x r) μ) (hC : ∀ z ∈ ball x r, g z ≤ C) :
    (⨍ z in ball x r, g z ∂μ) ≤ C := by
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ (measureReal_ball_pos μ x hr)]
  exact (setIntegral_mono_on hg (integrableOn_const measure_ball_ne_top_of_bounded)
    measurableSet_ball hC).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])

private lemma le_setAverage_ball_of_forall_mem_le {g : X → ℝ} {x : X} {r C : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (ball x r) μ) (hC : ∀ z ∈ ball x r, C ≤ g z) :
    C ≤ ⨍ z in ball x r, g z ∂μ := by
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (measureReal_ball_pos μ x hr)]
  exact (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
    C * μ.real (ball x r) = ∫ _ in ball x r, C ∂μ).trans_le
    (setIntegral_mono_on (integrableOn_const measure_ball_ne_top_of_bounded) hg
      measurableSet_ball hC)

/-- Locally integrable `f : X → ℝ` with `M_μ f x < ∞` is integrable on `ball x r` (`r > 0`). -/
theorem integrableOn_ball_of_locallyIntegrable_of_maximalFunction_lt_top {f : X → ℝ}
    (hf : LocallyIntegrable f μ) {x : X} (hfin : TauCeti.maximalFunction μ f x < ∞) {r : ℝ}
    (_hr : 0 < r) : IntegrableOn f (ball x r) μ := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_isOpenPosMeasure μ
  exact ⟨hf.aestronglyMeasurable.restrict, hasFiniteIntegral_iff_eNorm.mpr <|
    (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
      measure_ball_ne_top_of_bounded).trans_lt
      (ENNReal.mul_lt_top measure_ball_lt_top_of_bounded hfin)⟩

/-- Ball averages of `|f|` (`r > 0`) are bounded above when `M_μ f x < ∞`. -/
theorem bddAbove_image_setAverage_abs_ball {f : X → ℝ} (hf : LocallyIntegrable f μ) {x : X}
    (hfin : TauCeti.maximalFunction μ f x < ∞) :
    BddAbove ((fun r ↦ ⨍ y in ball x r, |f y| ∂μ) '' Ioi (0 : ℝ)) := by
  simpa only [Real.norm_eq_abs] using
    (bddAbove_and_realMaximalFunction_eq_sSup_of_integrableOn_norm hfin fun hr ↦
      (integrableOn_ball_of_locallyIntegrable_of_maximalFunction_lt_top hf hfin hr).norm).1

/-- Bochner ball-average supremum formula for `realMaximalFunction μ f x` when `M_μ f x < ∞`. -/
theorem realMaximalFunction_eq_sSup_setAverage_abs {f : X → ℝ} (hf : LocallyIntegrable f μ) {x : X}
    (hfin : TauCeti.maximalFunction μ f x < ∞) :
    realMaximalFunction μ f x = sSup ((fun r ↦ ⨍ y in ball x r, |f y| ∂μ) '' Ioi (0 : ℝ)) := by
  simpa only [Real.norm_eq_abs] using
    (bddAbove_and_realMaximalFunction_eq_sSup_of_integrableOn_norm hfin fun hr ↦
      (integrableOn_ball_of_locallyIntegrable_of_maximalFunction_lt_top hf hfin hr).norm).2
end RealMaximalCalculus

section RealMaximalBCF
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X}

/-- Subadditivity of `realMaximalFunction` on `X →ᵇ E`. -/
theorem realMaximalFunction_add_le (f g : X →ᵇ E) (x : X) :
    realMaximalFunction μ (f + g : X →ᵇ E) x ≤
      realMaximalFunction μ f x + realMaximalFunction μ g x := by
  have hf_meas : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ :=
    (ENNReal.continuous_coe.comp f.continuous.nnNorm).measurable.aemeasurable
  have hadd : TauCeti.maximalFunction μ ((f : X → E) + (g : X → E)) x ≤
      TauCeti.maximalFunction μ f x + TauCeti.maximalFunction μ g x :=
    TauCeti.maximalFunction_add_le hf_meas x
  have hcoe : (((f + g : X →ᵇ E) : X → E)) = (f : X → E) + (g : X → E) := rfl
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(maximalFunction_lt_top_of_boundedContinuous μ f x).ne,
      (maximalFunction_lt_top_of_boundedContinuous μ g x).ne⟩) (hcoe ▸ hadd)
  rwa [ENNReal.toReal_add (maximalFunction_lt_top_of_boundedContinuous μ f x).ne
    (maximalFunction_lt_top_of_boundedContinuous μ g x).ne, ← realMaximalFunction_def,
    ← realMaximalFunction_def, ← realMaximalFunction_def] at hle

/-- Pointwise sublinear difference inequality for `realMaximalFunction` on `X →ᵇ E`. -/
theorem abs_realMaximalFunction_sub_le (f g : X →ᵇ E) (x : X) :
    |realMaximalFunction μ f x - realMaximalFunction μ g x| ≤
      realMaximalFunction μ (f - g : X →ᵇ E) x := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := realMaximalFunction_add_le (μ := μ) (f - g) g x
    rw [sub_add_cancel] at h; linarith
  · have h := realMaximalFunction_add_le (μ := μ) (g - f) f x
    rw [sub_add_cancel, show (g - f : X →ᵇ E) = -(f - g) from (neg_sub f g).symm,
      realMaximalFunction_neg_bcf] at h; linarith

/-- Uniform pointwise difference bound `|M_μ^ℝ f x - M_μ^ℝ g x| ≤ ‖f - g‖` on `X →ᵇ E`. -/
theorem abs_realMaximalFunction_sub_le_norm (f g : X →ᵇ E) (x : X) :
    |realMaximalFunction μ f x - realMaximalFunction μ g x| ≤ ‖f - g‖ :=
  (abs_realMaximalFunction_sub_le (μ := μ) f g x).trans (realMaximalFunction_le_norm μ (f - g) x)

section BoundedlyFiniteBCF
variable [IsFiniteMeasureOnBounded μ]

/-- Positive-radius Bochner ball averages of `‖f ·‖` are bounded by `realMaximalFunction μ f x`. -/
theorem setAverage_norm_ball_le_realMaximalFunction (f : X →ᵇ E) (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍ y in ball x r, ‖f y‖ ∂μ) ≤ realMaximalFunction μ f x := by
  have hle := ENNReal.toReal_mono (maximalFunction_lt_top_of_boundedContinuous μ f x).ne
    (TauCeti.setLAverage_le_maximalFunction μ f x hr)
  rwa [setLAverage_enorm_eq_ofReal_setAverage_norm_of_integrableOn
    (integrableOn_norm_boundedContinuous_ball f x r),
    ENNReal.toReal_ofReal (setAverage_nonneg_of_forall_nonneg fun _ ↦ norm_nonneg _),
    ← realMaximalFunction_def] at hle

/-- The family of positive-radius ball averages of `‖f ·‖` (`f : X →ᵇ E`) is bounded above. -/
theorem bddAbove_image_setAverage_norm_ball (f : X →ᵇ E) (x : X) :
    BddAbove ((fun r ↦ ⨍ y in ball x r, ‖f y‖ ∂μ) '' Ioi (0 : ℝ)) :=
  (bddAbove_and_realMaximalFunction_eq_sSup_of_integrableOn_norm
    (maximalFunction_lt_top_of_boundedContinuous μ f x) fun _ ↦
      integrableOn_norm_boundedContinuous_ball f x _).1

/-- Bochner ball-average supremum formula for `realMaximalFunction μ f x` (`f : X →ᵇ E`). -/
theorem realMaximalFunction_eq_sSup_setAverage_norm (f : X →ᵇ E) (x : X) :
    realMaximalFunction μ f x = sSup ((fun r ↦ ⨍ y in ball x r, ‖f y‖ ∂μ) '' Ioi (0 : ℝ)) :=
  (bddAbove_and_realMaximalFunction_eq_sSup_of_integrableOn_norm
    (maximalFunction_lt_top_of_boundedContinuous μ f x) fun _ ↦
      integrableOn_norm_boundedContinuous_ball f x _).2

/-- Near-maximizer `r > 0` with `M_μ^ℝ f x ≤ (⨍ y in ball x r, ‖f y‖ ∂μ) + η`. -/
theorem exists_pos_realMaximalFunction_le_setAverage_add (f : X →ᵇ E) (x : X) {η : ℝ}
    (hη : 0 < η) : ∃ r > 0, realMaximalFunction μ f x ≤ (⨍ y in ball x r, ‖f y‖ ∂μ) + η := by
  have hne : ((fun r ↦ ⨍ y in ball x r, ‖f y‖ ∂μ) '' Ioi (0 : ℝ)).Nonempty :=
    ⟨⨍ y in ball x 1, ‖f y‖ ∂μ, 1, one_pos, rfl⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hr_lt⟩ := exists_lt_of_lt_csSup hne
    (by rw [← realMaximalFunction_eq_sSup_setAverage_norm]; linarith :
      realMaximalFunction μ f x - η < sSup ((fun r ↦ ⨍ y in ball x r, ‖f y‖ ∂μ) '' Ioi (0 : ℝ)))
  exact ⟨r, hr, by linarith⟩

/-- Pointwise domination `‖f x‖ ≤ realMaximalFunction μ f x` for `f : X →ᵇ E`. -/
theorem norm_apply_le_realMaximalFunction [μ.IsOpenPosMeasure] (f : X →ᵇ E) (x : X) :
    ‖f x‖ ≤ realMaximalFunction μ f x := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp f.continuous.norm.continuousAt η hη
  have hlow : ‖f x‖ - η ≤ ⨍ y in ball x r, ‖f y‖ ∂μ :=
    le_setAverage_ball_of_forall_mem_le hr (integrableOn_norm_boundedContinuous_ball f x r)
      fun y hy ↦ by
        have hdist := hball hy; rw [Real.dist_eq] at hdist; linarith [abs_le.mp hdist.le]
  linarith [setAverage_norm_ball_le_realMaximalFunction (μ := μ) f x hr]
end BoundedlyFiniteBCF
end RealMaximalBCF

section GorkaContinuity
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E]

private lemma realMaximalFunction_le_add_of_annularDecay {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ K : ℝ} (hδ : 0 < δ) (hK : HasAnnularDecayWith μ δ K)
    (f : X →ᵇ E) {u v : X} {r₀ L ε : ℝ} (hr₀ : 0 < r₀) (huv_pos : 0 < dist u v)
    (hosc_u : ∀ z ∈ ball u r₀, ‖f z‖ ≤ L + ε / 4)
    (hosc_v : ∀ z ∈ ball v r₀, L - ε / 4 ≤ ‖f z‖)
    (hann : K * (2 * dist u v / r₀) ^ δ * ‖f‖ ≤ ε / 2) :
    realMaximalFunction μ f u ≤ realMaximalFunction μ f v + ε / 2 := by
  set a := dist u v
  have h2a : 0 < 2 * a := mul_pos two_pos huv_pos
  rw [realMaximalFunction_eq_sSup_setAverage_norm]
  refine csSup_le ⟨⨍ z in ball u 1, ‖f z‖ ∂μ, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  by_cases hrr₀ : r ≤ r₀
  · have hu_le := setAverage_ball_le_of_forall_mem_le (μ := μ) hr
      (integrableOn_norm_boundedContinuous_ball f u r)
      fun z hz ↦ hosc_u z (ball_subset_ball hrr₀ hz)
    have hv_ge := le_setAverage_ball_of_forall_mem_le (μ := μ) hr
      (integrableOn_norm_boundedContinuous_ball f v r)
      fun z hz ↦ hosc_v z (ball_subset_ball hrr₀ hz)
    linarith [setAverage_norm_ball_le_realMaximalFunction (μ := μ) f v hr]
  · push Not at hrr₀
    have hra : 0 < r + a := add_pos hr huv_pos
    have hsub₁ : ball u r ⊆ ball v (r + a) := fun z hz ↦ by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z u v]
    have hsub₂ : ball v (r + a) ⊆ ball u (r + 2 * a) := fun z hz ↦ by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z v u, dist_comm u v]
    set m₁ := μ.real (ball u r); set m₂ := μ.real (ball v (r + a))
    set m₃ := μ.real (ball u (r + 2 * a))
    have hm₁ : 0 < m₁ := measureReal_ball_pos μ u hr
    have hm₂ : 0 < m₂ := measureReal_ball_pos μ v hra
    have hm₃ : 0 < m₃ := measureReal_ball_pos μ u (add_pos hr h2a)
    have hm₁₂ : m₁ ≤ m₂ := measureReal_mono hsub₁ measure_ball_ne_top_of_bounded
    have hm₂₃ : m₂ ≤ m₃ := measureReal_mono hsub₂ measure_ball_ne_top_of_bounded
    set I₁ := ∫ z in ball u r, ‖f z‖ ∂μ; set I₂ := ∫ z in ball v (r + a), ‖f z‖ ∂μ
    have hI₁₂ : I₁ ≤ I₂ := setIntegral_mono_set
      (integrableOn_norm_boundedContinuous_ball f v (r + a))
      (.of_forall fun _ ↦ norm_nonneg _) hsub₁.eventuallySubset
    have hI₁_le : I₁ ≤ ‖f‖ * m₁ :=
      (setIntegral_mono_on (integrableOn_norm_boundedContinuous_ball f u r)
        (integrableOn_const measure_ball_ne_top_of_bounded) measurableSet_ball
        fun z _ ↦ f.norm_coe_le_norm z).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have havg_diff : (⨍ z in ball u r, ‖f z‖ ∂μ) - (⨍ z in ball v (r + a), ‖f z‖ ∂μ) ≤
        ((m₂ - m₁) / m₂) * ‖f‖ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div]
      have h₁ : I₁ / m₁ - I₂ / m₂ ≤ I₁ / m₁ - I₁ / m₂ :=
        sub_le_sub_left (div_le_div_of_nonneg_right hI₁₂ hm₂.le) _
      have h₂ : I₁ / m₁ - I₁ / m₂ = I₁ * (m₂ - m₁) / (m₁ * m₂) := by field_simp [hm₁.ne', hm₂.ne']
      have h₃ : I₁ * (m₂ - m₁) / (m₁ * m₂) ≤ (‖f‖ * m₁) * (m₂ - m₁) / (m₁ * m₂) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI₁_le (sub_nonneg.mpr hm₁₂))
          (mul_pos hm₁ hm₂).le
      have h₄ : (‖f‖ * m₁) * (m₂ - m₁) / (m₁ * m₂) = ((m₂ - m₁) / m₂) * ‖f‖ := by
        field_simp [hm₁.ne', hm₂.ne']
      linarith
    have hratio₂₃ : (m₂ - m₁) / m₂ ≤ (m₃ - m₁) / m₃ := by
      rw [sub_div, sub_div, div_self hm₂.ne', div_self hm₃.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_left hm₁.le hm₂ hm₂₃) 1
    have hdiff_bound : (m₃ - m₁) / m₃ ≤ K * (2 * a / (r + 2 * a)) ^ δ :=
      (div_le_iff₀ hm₃).mpr ((le_measureReal_sdiff measure_ball_ne_top_of_bounded).trans
        (hK.measureReal_ball_add_diff_le u hr h2a))
    have hscale : 2 * a / (r + 2 * a) ≤ 2 * a / r₀ :=
      div_le_div_of_nonneg_left h2a.le hr₀ (by linarith)
    have hann_step : ((m₃ - m₁) / m₃) * ‖f‖ ≤ K * (2 * a / r₀) ^ δ * ‖f‖ :=
      mul_le_mul_of_nonneg_right (hdiff_bound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg h2a.le (add_pos hr h2a).le) hscale hδ.le) hK.nonneg))
        (norm_nonneg f)
    linarith [setAverage_norm_ball_le_realMaximalFunction (μ := μ) f v hra,
      mul_le_mul_of_nonneg_right hratio₂₃ (norm_nonneg f)]

/-- **Górka's Continuity Theorem (2021)**: on an opens-measurable pseudometric space equipped with
an open-positive measure `μ` that is finite on bounded sets and satisfies `HasAnnularDecay μ δ` for
some `δ > 0`, the centered Hardy–Littlewood maximal function `realMaximalFunction μ f` of every
bounded continuous function `f : X →ᵇ E` is continuous on `X`. -/
theorem continuous_realMaximalFunction_of_hasAnnularDecay (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ : 0 < δ) [HasAnnularDecay μ δ] (f : X →ᵇ E) :
    Continuous (realMaximalFunction μ (f : X → E)) := by
  have hK := hasAnnularDecayWith_annularDecayConst μ δ
  set K := annularDecayConst μ δ
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨d₀, hd₀, hosc⟩ :=
    Metric.continuousAt_iff.mp f.continuous.norm.continuousAt (ε / 4) (by positivity)
  set r₀ : ℝ := d₀ / 2; have hr₀ : 0 < r₀ := half_pos hd₀
  have hcont_ann : ContinuousAt (fun t : ℝ ↦ K * (2 * t / r₀) ^ δ * ‖f‖) 0 := by
    have hlin : ContinuousAt (fun t : ℝ ↦ 2 * t / r₀) 0 := by fun_prop
    have hrpow : ContinuousAt (fun u : ℝ ↦ u ^ δ) (2 * (0 : ℝ) / r₀) := by
      simpa using Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)
    exact (continuousAt_const.mul
      (ContinuousAt.comp (g := fun u : ℝ ↦ u ^ δ) (f := fun t : ℝ ↦ 2 * t / r₀) hrpow hlin)).mul
      continuousAt_const
  have hval_zero : K * (2 * (0 : ℝ) / r₀) ^ δ * ‖f‖ = 0 := by simp [Real.zero_rpow hδ.ne']
  obtain ⟨ρ₁, hρ₁, hann_close⟩ := Metric.continuousAt_iff.mp hcont_ann (ε / 2) (half_pos hε)
  refine ⟨min r₀ ρ₁, lt_min hr₀ hρ₁, fun x hx ↦ ?_⟩
  rcases lt_min_iff.mp hx with ⟨hx_r₀, hx_ρ₁⟩
  by_cases hdist0 : dist x x₀ = 0
  · have hball_eq : ∀ r : ℝ, ball x r = ball x₀ r := fun r ↦ by
      ext z; simp only [mem_ball]
      exact ⟨fun hz ↦ by linarith [dist_triangle z x x₀],
        fun hz ↦ by linarith [dist_triangle z x₀ x, dist_comm x x₀]⟩
    have heq : realMaximalFunction μ f x = realMaximalFunction μ f x₀ := by
      simp only [realMaximalFunction_def, TauCeti.maximalFunction_def, hball_eq]
    simp [heq, hε]
  · have ha_pos : 0 < dist x x₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
    have hann_x : K * (2 * dist x x₀ / r₀) ^ δ * ‖f‖ ≤ ε / 2 := by
      have hc := hann_close (by rwa [Real.dist_eq, sub_zero, abs_of_pos ha_pos])
      rw [hval_zero, Real.dist_eq, sub_zero] at hc; exact (le_abs_self _).trans hc.le
    have hosc_x₀ : ∀ z ∈ ball x₀ r₀, |‖f z‖ - ‖f x₀‖| ≤ ε / 4 := fun z hz ↦ by
      rw [mem_ball] at hz
      exact (Real.dist_eq (‖f z‖) (‖f x₀‖) ▸ hosc (by linarith [show 2 * r₀ = d₀ by ring])).le
    have hosc_x : ∀ z ∈ ball x r₀, |‖f z‖ - ‖f x₀‖| ≤ ε / 4 := fun z hz ↦ by
      rw [mem_ball] at hz
      exact (Real.dist_eq (‖f z‖) (‖f x₀‖) ▸
        hosc (by linarith [dist_triangle z x x₀, show 2 * r₀ = d₀ by ring])).le
    have h₁ := realMaximalFunction_le_add_of_annularDecay (L := ‖f x₀‖) (ε := ε) hδ hK f hr₀ ha_pos
      (fun z hz ↦ by linarith [(abs_le.mp (hosc_x z hz)).2])
      (fun z hz ↦ by linarith [(abs_le.mp (hosc_x₀ z hz)).1]) hann_x
    have h₂ := realMaximalFunction_le_add_of_annularDecay (L := ‖f x₀‖) (ε := ε) hδ hK f hr₀
      (dist_comm x x₀ ▸ ha_pos) (fun z hz ↦ by linarith [(abs_le.mp (hosc_x₀ z hz)).2])
      (fun z hz ↦ by linarith [(abs_le.mp (hosc_x z hz)).1])
      (by simpa only [dist_comm x₀ x] using hann_x)
    rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

section MaximalBCF
variable (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ : 0 < δ)
  [HasAnnularDecay μ δ]

/-- Bundled centered Hardy–Littlewood maximal operator on bounded continuous functions:
under open positivity, bounded finiteness, and `HasAnnularDecay μ δ` (`δ > 0`), `maximalBCF μ hδ`
maps `X →ᵇ E` into `X →ᵇ ℝ`. -/
noncomputable def maximalBCF (f : X →ᵇ E) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (realMaximalFunction μ (f : X → E))
    (continuous_realMaximalFunction_of_hasAnnularDecay μ hδ f) ‖f‖ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (realMaximalFunction_nonneg μ f x)]
      exact realMaximalFunction_le_norm μ f x

@[simp] theorem maximalBCF_apply (f : X →ᵇ E) (x : X) :
    maximalBCF μ hδ f x = realMaximalFunction μ f x := rfl

@[simp] theorem maximalBCF_zero : maximalBCF μ hδ (0 : X →ᵇ E) = 0 := by ext x; simp

/-- Operator norm bound `‖maximalBCF μ hδ f‖ ≤ ‖f‖`. -/
theorem norm_maximalBCF_le (f : X →ᵇ E) : ‖maximalBCF μ hδ f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    (continuous_realMaximalFunction_of_hasAnnularDecay μ hδ f) (norm_nonneg f) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (realMaximalFunction_nonneg μ f x)]
      exact realMaximalFunction_le_norm μ f x

/-- Pointwise subadditivity of `maximalBCF` on `X →ᵇ E`. -/
theorem maximalBCF_add_le (f g : X →ᵇ E) (x : X) :
    maximalBCF μ hδ (f + g) x ≤ maximalBCF μ hδ f x + maximalBCF μ hδ g x :=
  realMaximalFunction_add_le f g x

/-- Non-expansive distance bound `dist (maximalBCF μ hδ f) (maximalBCF μ hδ g) ≤ dist f g`. -/
theorem dist_maximalBCF_le (f g : X →ᵇ E) :
    dist (maximalBCF μ hδ f) (maximalBCF μ hδ g) ≤ dist f g :=
  (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x ↦ by
    simpa only [maximalBCF_apply, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      abs_realMaximalFunction_sub_le_norm (μ := μ) f g x

/-- The bundled maximal operator `maximalBCF μ hδ : (X →ᵇ E) → (X →ᵇ ℝ)` is `1`-Lipschitz. -/
theorem lipschitzWith_maximalBCF : LipschitzWith 1 (maximalBCF μ hδ : (X →ᵇ E) → (X →ᵇ ℝ)) :=
  LipschitzWith.mk_one (dist_maximalBCF_le μ hδ)

/-- Continuity of the bundled maximal operator `maximalBCF μ hδ : (X →ᵇ E) → (X →ᵇ ℝ)`. -/
theorem continuous_maximalBCF : Continuous (maximalBCF μ hδ : (X →ᵇ E) → (X →ᵇ ℝ)) :=
  (lipschitzWith_maximalBCF μ hδ).continuous

/-- Scalar homogeneity `maximalBCF μ hδ (c • f) = |c| • maximalBCF μ hδ f` for `c : ℝ`. -/
theorem maximalBCF_smul [NormedSpace ℝ E] (c : ℝ) (f : X →ᵇ E) :
    maximalBCF μ hδ (c • f) = |c| • maximalBCF μ hδ f := by
  ext x; exact realMaximalFunction_smul c f x
end MaximalBCF
end GorkaContinuity

/-! ### 4. Concrete Witnesses on `ℝ` (`ex:mm-annular-witnesses`) -/

section RealWitnesses
/-- Lebesgue measure `volume : Measure ℝ` satisfies `1`-annular decay with `K = 1`. -/
theorem hasAnnularDecayWith_one_volume_real : HasAnnularDecayWith (volume : Measure ℝ) 1 1 := by
  rw [hasAnnularDecayWith_iff_measureReal]
  refine ⟨le_rfl, fun x {r ε} hr hε0 hε1 ↦ ?_⟩
  have hrε : 0 ≤ r * (1 - ε) := mul_nonneg hr.le (sub_nonneg.mpr hε1.le)
  have hsub : ball x (r * (1 - ε)) ⊆ ball x r :=
    ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith))
  rw [measureReal_sdiff hsub measurableSet_ball, Real.volume_real_ball hr.le,
    Real.volume_real_ball hrε, Real.rpow_one]
  linarith

/-- One-dimensional Lebesgue measure on `ℝ` satisfies `δ`-annular decay for every `δ ≤ 1`. -/
theorem hasAnnularDecay_volume_real {δ : ℝ} (hδ : δ ≤ 1) :
    HasAnnularDecay (volume : Measure ℝ) δ :=
  (hasAnnularDecayWith_one_volume_real.of_exponent_le hδ).hasAnnularDecay

/-- One-dimensional Lebesgue measure on `ℝ` carries a `1`-annular decay instance. -/
instance instHasAnnularDecayOneVolumeReal : HasAnnularDecay (volume : Measure ℝ) 1 :=
  hasAnnularDecay_volume_real le_rfl

/-- Górka's continuity theorem on `(ℝ, volume)` for any `f : ℝ →ᵇ E`. -/
theorem continuous_realMaximalFunction_volume_real {E : Type*} [NormedAddCommGroup E]
    (f : ℝ →ᵇ E) : Continuous (realMaximalFunction (volume : Measure ℝ) (f : ℝ → E)) :=
  continuous_realMaximalFunction_of_hasAnnularDecay volume one_pos f

/-- `Measure.dirac 0 + Measure.dirac 1` fails `HasAnnularDecayWith` for all `δ > 0` and `K`. -/
theorem not_hasAnnularDecayWith_dirac_add_dirac_real {δ K : ℝ} (hδ : 0 < δ) :
    ¬ HasAnnularDecayWith ((Measure.dirac (0 : ℝ)) + Measure.dirac 1) δ K := by
  intro h
  set μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  have hcont : ContinuousAt (fun ε : ℝ ↦ 2 * K * ε ^ δ) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le))
  have hval : 2 * K * (0 : ℝ) ^ δ = 0 := by simp [Real.zero_rpow hδ.ne']
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by positivity)
  set ε : ℝ := min (1 / 2) (ρ / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (half_pos hρ)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hερ : ε < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hprod_lt : 2 * K * ε ^ δ < 1 / 2 := by
    have hc := hsmall (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε0])
    rw [hval, Real.dist_eq, sub_zero] at hc; exact (le_abs_self _).trans_lt hc
  set r : ℝ := 1 + ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have h1_mem : (1 : ℝ) ∈ ball (0 : ℝ) r \ ball (0 : ℝ) (r * (1 - ε)) :=
    ⟨by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_one, hr_def]; linarith,
      by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_one, hr_def]; nlinarith⟩
  have hdiff_ge : (1 : ℝ≥0∞) ≤ μ (ball (0 : ℝ) r \ ball (0 : ℝ) (r * (1 - ε))) :=
    (by simp : (1 : ℝ≥0∞) = (Measure.dirac (1 : ℝ)) {1}).trans_le <|
      (measure_mono (singleton_subset_iff.mpr h1_mem)).trans (Measure.le_add_left le_rfl _)
  have hball_le : μ (ball (0 : ℝ) r) ≤ 2 := by
    rw [add_apply]
    simpa only [one_add_one_eq_two] using add_le_add (prob_le_one (μ := Measure.dirac (0 : ℝ)))
      (prob_le_one (μ := Measure.dirac (1 : ℝ)))
  have hchain : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * K * ε ^ δ) :=
    hdiff_ge.trans <| (h.measure_ball_diff_le 0 hr hε0 hε1).trans <|
      (mul_le_mul_of_nonneg_left hball_le zero_le).trans_eq <| by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (mul_nonneg h.nonneg (Real.rpow_nonneg hε0.le δ))]
        ring_nf
  have hnonneg : 0 ≤ 2 * K * ε ^ δ :=
    mul_nonneg (mul_nonneg zero_le_two h.nonneg) (Real.rpow_nonneg hε0.le δ)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchain
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hnonneg] at hto; linarith

/-- `Measure.dirac 0 + Measure.dirac 1` on `ℝ` fails `HasAnnularDecay` for all `δ > 0`. -/
theorem not_hasAnnularDecay_dirac_add_dirac_real {δ : ℝ} (hδ : 0 < δ) :
    ¬ HasAnnularDecay ((Measure.dirac (0 : ℝ)) + Measure.dirac 1) δ := fun ⟨_, hK⟩ ↦
  not_hasAnnularDecayWith_dirac_add_dirac_real hδ hK
end RealWitnesses
end MeasureTheory
