module

public import PaperLib.Probability.AffineTermStructure.Basic
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Analytic Discounted Semiflow of One-Factor Affine Bond Markets

This module formalizes, constructing
for any nonnegative càdlàg Markov family `(ℱ, P, R)` generating true-martingale affine discounted
bonds `(A, B)` the discounted path measures `bondDiscMeasure R P t x` and analytic cumulant
exponents `bondPhi R P t` and `bondPsi R P t`. Using analyticity of cumulant- and
moment-generating functions on `(-∞, 0)` together with the identity principle on `(0, ∞)`, we
extend the exponential-affine discounted Laplace formula, conditional Markov discounted shift, and
semiflow functional equations from the local image of `B` near `0` to all spectral parameters
`lam ≥ 0`.

## Main declarations

* `ProbabilityTheory.bondDiscMeasure`, `ProbabilityTheory.bondPhi`, `ProbabilityTheory.bondPsi`,
  `ProbabilityTheory.isFiniteMeasure_bondDiscMeasure`, `ProbabilityTheory.integral_bondDiscMeasure`.
* `ProbabilityTheory.bond_nonneg_and_local_cover`.
* `ProbabilityTheory.analyticOnNhd_bondPhi`, `ProbabilityTheory.analyticOnNhd_bondPsi`,
  `ProbabilityTheory.continuousOn_bondPhi`, `ProbabilityTheory.continuousOn_bondPsi`.
* `ProbabilityTheory.integral_exp_disc_eq_bond`, `ProbabilityTheory.bondPhi_zero`,
  `ProbabilityTheory.bondPsi_zero`, `ProbabilityTheory.bondPhi_nonneg`,
  `ProbabilityTheory.bondPsi_nonneg`, `ProbabilityTheory.bondPhi_eq_on_B`,
  `ProbabilityTheory.bondPsi_eq_on_B`, `ProbabilityTheory.bondPsi_pos`.
* `ProbabilityTheory.condExp_exp_disc_eq_bond`, `ProbabilityTheory.bondPhi_add`,
  `ProbabilityTheory.bondPsi_add`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Discounted Path Measures and Cumulant Exponents -/

private def bondDiscWeight {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)))).toNNReal

private lemma coe_bondDiscWeight {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    (bondDiscWeight R s t ω : ℝ) =
      Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω))) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

private lemma bondDiscWeight_pos {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    0 < (bondDiscWeight R s t ω : ℝ) := by
  rw [coe_bondDiscWeight]
  exact Real.exp_pos _

private lemma bondDiscWeight_le_one {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) :
    (bondDiscWeight R s t ω : ℝ) ≤ 1 := by
  rw [coe_bondDiscWeight]
  have hI : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω) :=
    intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
      fun r _ ↦ le_max_left 0 _
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hI)

private lemma stronglyAdapted_max_zero_int {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) := by
  let R_pos : ℝ≥0 → Ω → ℝ := fun t ω ↦ max 0 (R t ω)
  have hadp_pos : StronglyAdapted ℱ R_pos := fun t ↦
    (continuous_const.max continuous_id).comp_stronglyMeasurable (hM.stronglyAdapted t)
  have hrc_pos : ∀ ω, IsRightContinuous (fun t ↦ R_pos t ω) := fun ω t ↦
    (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
      ((hM.isCadlag ω).isRightContinuous t)
  exact (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hadp_pos hrc_pos).stronglyAdapted_timeIntegral

private lemma stronglyMeasurable_bondDiscWeight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[ℱ t] (bondDiscWeight R s t) := by
  have hadp_I := stronglyAdapted_max_zero_int hM
  have hdiff : ∀ ω, (∫ r in (s : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) =
      (∫ r in (0 : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) -
        ∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω) := fun ω ↦ by
    let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ max 0 (R u ω),
      ⟨fun u ↦ (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
        ((hM.isCadlag ω).isRightContinuous u),
        fun u ↦ by
          obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
          exact ⟨_, (continuous_const.max continuous_id).continuousAt.tendsto.comp hl⟩⟩⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (yPath.intervalIntegrable 0 (s : ℝ)) (yPath.intervalIntegrable (s : ℝ) (t : ℝ))
    dsimp only [yPath, SkorokhodSpace.coe_mk] at hadj
    linarith
  have heq : bondDiscWeight R s t = fun ω ↦
      (Real.exp (-((∫ r in (0 : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) -
        ∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω)))).toNNReal := by
    funext ω
    dsimp only [bondDiscWeight]
    rw [hdiff ω]
  rw [heq]
  exact (continuous_real_toNNReal.comp Real.continuous_exp).comp_stronglyMeasurable
    (((hadp_I t).sub ((hadp_I s).mono (ℱ.mono hst))).neg)

private lemma measurable_bondDiscWeight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable (bondDiscWeight R s t) :=
  ((stronglyMeasurable_bondDiscWeight hM hst).mono (ℱ.le t)).measurable

/-- Discounted sub-probability measure on `Ω` weighted by
`exp(-∫_0^t max 0 (R s.toNNReal ω) ds)` under `P x`. -/
def bondDiscMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (t : ℝ≥0) (x : ℝ) : Measure Ω :=
  (P x).withDensity (fun ω ↦
    (((Real.exp (-(∫ r in ((0 : ℝ≥0) : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)))).toNNReal :
      ℝ≥0) : ℝ≥0∞))

private lemma bondDiscMeasure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (t : ℝ≥0) (x : ℝ) :
    bondDiscMeasure R P t x =
      (P x).withDensity (fun ω ↦ (bondDiscWeight R 0 t ω : ℝ≥0∞)) := rfl

/-- At `t = 0`, the discounted path measure `bondDiscMeasure R P 0 x` coincides with `P x`. -/
@[simp]
theorem bondDiscMeasure_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (x : ℝ) :
    bondDiscMeasure R P 0 x = P x := by
  dsimp only [bondDiscMeasure]
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    Real.toNNReal_one, ENNReal.coe_one]
  exact withDensity_one

/-- State-independent discounted cumulant exponent
`bondPhi R P t lam = -log E_0[exp(-∫_0^t R_s ds - lam R_t)]` for `lam ≥ 0`. -/
def bondPhi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (t : ℝ≥0) (lam : ℝ) : ℝ :=
  -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 0) (-max 0 lam)

/-- State-linear discounted cumulant exponent
`bondPsi R P t lam = -log E_1[exp(-∫_0^t R_s ds - lam R_t)] - bondPhi R P t lam` for `lam ≥ 0`. -/
def bondPsi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (t : ℝ≥0) (lam : ℝ) : ℝ :=
  -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 1) (-max 0 lam) -
    bondPhi R P t lam

private lemma isFiniteMeasure_withDensity_bondDiscWeight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {s t : ℝ≥0} (hst : s ≤ t) :
    IsFiniteMeasure (μ.withDensity (fun ω ↦ (bondDiscWeight R s t ω : ℝ≥0∞))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ ω, (bondDiscWeight R s t ω : ℝ≥0∞) ≤ 1 := fun ω ↦ by
    have h1 : bondDiscWeight R s t ω ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one]
      exact bondDiscWeight_le_one R hst ω
    exact ENNReal.coe_le_one_iff.mpr h1
  exact (lintegral_mono hle).trans_lt (by simp [measure_lt_top μ univ])

/-- `bondDiscMeasure R P t x` is a finite measure whenever `0 ≤ x`. -/
theorem isFiniteMeasure_bondDiscMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    IsFiniteMeasure (bondDiscMeasure R P t x) := by
  let _ := hM.isProbabilityMeasure hx
  rw [bondDiscMeasure_eq]
  exact isFiniteMeasure_withDensity_bondDiscWeight R (P x) (zero_le : (0 : ℝ≥0) ≤ t)

/-- Bochner expectation under `bondDiscMeasure R P t x` equals the discounted expectation under
`P x`. -/
theorem integral_bondDiscMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(bondDiscMeasure R P t x) =
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) * g ω ∂(P x) := by
  rw [bondDiscMeasure_eq,
    integral_withDensity_eq_integral_smul
      (measurable_bondDiscWeight hM (zero_le : (0 : ℝ≥0) ≤ t))]
  refine integral_congr_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, coe_bondDiscWeight, NNReal.coe_zero]
  have hI : (∫ s in (0 : ℝ)..(t : ℝ), max 0 (R s.toNNReal ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω :=
    intervalIntegral.integral_congr fun s _ ↦ max_eq_right (hω s.toNNReal)
  rw [hI]

private lemma subset_interior_integrableExpSet_max_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : Ω → ℝ} (hX_m : Measurable X) {ν : Measure Ω} [IsFiniteMeasure ν] :
    Iio (0 : ℝ) ⊆ interior (integrableExpSet (fun ω ↦ max 0 (X ω)) ν) := by
  refine interior_maximal (fun v hv ↦ ?_) isOpen_Iio
  change Integrable (fun ω ↦ Real.exp (v * max 0 (X ω))) ν
  have hm : Measurable (fun ω ↦ Real.exp (v * max 0 (X ω))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max hX_m))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (mem_Iio.mp hv).le (le_max_left 0 _)

private lemma continuousOn_mgf_neg_max_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : Ω → ℝ} (hX_m : Measurable X) {ν : Measure Ω} [IsFiniteMeasure ν] :
    ContinuousOn (fun lam : ℝ ↦ mgf (fun ω ↦ max 0 (X ω)) ν (-lam)) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨lam₀, hlam₀⟩ ↦ ?_
  change ContinuousAt (fun u : Ici (0 : ℝ) ↦ ∫ ω, Real.exp (-(u : ℝ) * max 0 (X ω)) ∂ν)
    ⟨lam₀, hlam₀⟩
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun u ↦ (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.max hX_m))).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ Eventually.of_forall fun ω ↦ ?_)
    (integrable_const 1)
    (Eventually.of_forall fun ω ↦ ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.property) (le_max_left 0 _)
  · exact (Real.continuous_exp.comp
      ((continuous_subtypeVal.neg).mul continuous_const)).continuousAt

private lemma mgf_bondDiscMeasure_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) (lam : ℝ) :
    mgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t x) (-lam) =
      ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) := by
  dsimp only [mgf]
  rw [integral_bondDiscMeasure hM hx t]
  refine integral_congr_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
  dsimp only
  rw [max_eq_right (hω t), ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-! ### 2. Martingale Identities Along `B`, Nonnegativity, and Local Surjectivity Near `0` -/

private lemma integral_exp_disc_B_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {A B : ℝ → ℝ}
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) (t u : ℝ≥0) :
    ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - B (u : ℝ) * R t ω) ∂(P x) =
      Real.exp (-(A ((t : ℝ) + (u : ℝ)) - A (u : ℝ)) - B ((t : ℝ) + (u : ℝ)) * x) := by
  let _ := hM.isProbabilityMeasure hx
  have hset := (hmart hx (t + u)).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset
  change ∫ ω, discountedBondProcess R A B (t + u) 0 ω ∂(P x) =
    ∫ ω, discountedBondProcess R A B (t + u) t ω ∂(P x) at hset
  have h0_eval : ∫ ω, discountedBondProcess R A B (t + u) 0 ω ∂(P x) =
      Real.exp (-A ((t : ℝ) + (u : ℝ)) - B ((t : ℝ) + (u : ℝ)) * x) := by
    have hc : (fun ω ↦ discountedBondProcess R A B (t + u) 0 ω) =ᵐ[P x]
        fun _ ↦ Real.exp (-A ((t : ℝ) + (u : ℝ)) - B ((t : ℝ) + (u : ℝ)) * x) :=
      (hM.ae_init hx).mono fun ω hω ↦ by
        dsimp only
        rw [discountedBondProcess_zero, NNReal.coe_add, hω]
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  have ht_eval : ∫ ω, discountedBondProcess R A B (t + u) t ω ∂(P x) =
      Real.exp (-A (u : ℝ)) *
        ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - B (u : ℝ) * R t ω) ∂(P x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [discountedBondProcess_of_le R A B le_self_add, NNReal.coe_add, add_sub_cancel_left,
      ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  calc ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - B (u : ℝ) * R t ω) ∂(P x)
      = Real.exp (A (u : ℝ)) * (Real.exp (-A (u : ℝ)) *
          ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
            B (u : ℝ) * R t ω) ∂(P x)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (A (u : ℝ)) * Real.exp (-A ((t : ℝ) + (u : ℝ)) - B ((t : ℝ) + (u : ℝ)) * x) := by
        rw [← ht_eval, ← hset, h0_eval]
    _ = Real.exp (-(A ((t : ℝ) + (u : ℝ)) - A (u : ℝ)) - B ((t : ℝ) + (u : ℝ)) * x) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)

private lemma condExp_exp_disc_B_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {A B : ℝ → ℝ}
    (hBu_nn : ∀ v ≥ 0, 0 ≤ B v)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ≥0) :
    (P x)[fun ω ↦ Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) -
        B (u : ℝ) * R t ω) | ℱ s] =ᵐ[P x]
      fun ω ↦ Real.exp (-(A (((t - s : ℝ≥0) : ℝ) + (u : ℝ)) - A (u : ℝ)) -
        B (((t - s : ℝ≥0) : ℝ) + (u : ℝ)) * R s ω) := by
  let _ := hM.isProbabilityMeasure hx
  let W : Ω → ℝ := fun ω ↦ (bondDiscWeight R 0 s ω : ℝ) * Real.exp (-A (u : ℝ))
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) -
    B (u : ℝ) * R t ω)
  have hW_sm : StronglyMeasurable[ℱ s] W :=
    (NNReal.continuous_coe.comp_stronglyMeasurable
      (stronglyMeasurable_bondDiscWeight hM (zero_le : (0 : ℝ≥0) ≤ s))).mul_const _
  have hW_pos : ∀ ω, 0 < W ω := fun ω ↦ mul_pos (bondDiscWeight_pos R 0 s ω) (Real.exp_pos _)
  have hW_bd : ∀ ω, |W ω| ≤ Real.exp (-A (u : ℝ)) := fun ω ↦ by
    rw [abs_of_pos (hW_pos ω)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (bondDiscWeight_le_one R (zero_le : (0 : ℝ≥0) ≤ s) ω)
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hY_sm : StronglyMeasurable Y := by
    have hdiff : ∀ ω, (∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) =
        (∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
          ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω := fun ω ↦ by
      let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (xPath.intervalIntegrable 0 (s : ℝ)) (xPath.intervalIntegrable (s : ℝ) (t : ℝ))
      dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
      linarith
    have heq : Y = fun ω ↦ Real.exp (-((∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
        ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω) - B (u : ℝ) * R t ω) := by
      funext ω
      dsimp only [Y]
      rw [hdiff ω]
    rw [heq]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hadp_I t).mono (ℱ.le t)).sub ((hadp_I s).mono (ℱ.le s))).neg.sub
        (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul _))
  have hY_int : Integrable Y (P x) :=
    Integrable.of_bound hY_sm.aestronglyMeasurable 1 ((hM.ae_nonneg hx).mono fun ω hω ↦ by
      dsimp only [Y]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hI : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω :=
        intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
          fun r _ ↦ hω r.toNNReal
      linarith [mul_nonneg (hBu_nn (u : ℝ) u.coe_nonneg) (hω t)])
  have hWY_int : Integrable (W * Y) (P x) :=
    Integrable.of_bound (((hW_sm.mono (ℱ.le s)).mul hY_sm).aestronglyMeasurable)
      (Real.exp (-A (u : ℝ))) ((hM.ae_nonneg hx).mono fun ω hω ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hY_le1 : Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) -
            B (u : ℝ) * R t ω) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hI : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω :=
            intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
              fun r _ ↦ hω r.toNNReal
          linarith [mul_nonneg (hBu_nn (u : ℝ) u.coe_nonneg) (hω t)]
        exact (mul_le_mul (hW_bd ω) hY_le1 (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
          (mul_one _))
  have hWY_ae : W * Y =ᵐ[P x] discountedBondProcess R A B (t + u) t :=
    (hM.ae_nonneg hx).mono fun ω hω ↦ by
      dsimp only [Pi.mul_apply, W, Y]
      rw [coe_bondDiscWeight, NNReal.coe_zero, discountedBondProcess_of_le R A B le_self_add,
        NNReal.coe_add, add_sub_cancel_left]
      have hI0 : (∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω)) =
          ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω :=
        intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
      let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (xPath.intervalIntegrable 0 (s : ℝ)) (xPath.intervalIntegrable (s : ℝ) (t : ℝ))
      dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
      rw [hI0, ← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by linarith)
  have hpull := condExp_mul_of_stronglyMeasurable_left hW_sm hWY_int hY_int
  have hmart_ce := (hmart hx (t + u)).condExp_ae_eq hst
  have hce_eq : W * (P x)[Y | ℱ s] =ᵐ[P x] discountedBondProcess R A B (t + u) s :=
    hpull.symm.trans ((condExp_congr_ae hWY_ae).trans hmart_ce)
  filter_upwards [hce_eq, hM.ae_nonneg hx] with ω hω hnn
  have hs_le : s ≤ t + u := hst.trans le_self_add
  rw [discountedBondProcess_of_le R A B hs_le] at hω
  have hsub_eq : ((t + u : ℝ≥0) : ℝ) - (s : ℝ) = ((t - s : ℝ≥0) : ℝ) + (u : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_sub hst]
    ring
  have hI0 : (∫ r in (0 : ℝ)..(s : ℝ), max 0 (R r.toNNReal ω)) =
      ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω :=
    intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hnn r.toNNReal)
  have hrhs_fac : Real.exp (-(∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω) -
      A (((t + u : ℝ≥0) : ℝ) - (s : ℝ)) - B (((t + u : ℝ≥0) : ℝ) - (s : ℝ)) * R s ω) =
      W ω * Real.exp (-(A (((t - s : ℝ≥0) : ℝ) + (u : ℝ)) - A (u : ℝ)) -
        B (((t - s : ℝ≥0) : ℝ) + (u : ℝ)) * R s ω) := by
    dsimp only [W]
    rw [coe_bondDiscWeight, NNReal.coe_zero, hI0, hsub_eq, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [hrhs_fac] at hω
  exact mul_left_cancel₀ (hW_pos ω).ne' hω

/-- In any nonnegative càdlàg Markov bond market with $C^1([0, \infty))$ exponents $(A, B)$
satisfying $A(0) = B(0) = 0$, both $A$ and $B$ are nonnegative on $[0, \infty)$, their right
derivatives at $0$ satisfy $A'(0) \ge 0$ and $B'(0) \ge 1$, and $B$ maps a neighborhood
$[0, \delta_0]$ strictly monotonically onto $[0, \varepsilon_0]$. -/
theorem bond_nonneg_and_local_cover
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    (∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ A v) ∧
    (∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v) ∧
    0 ≤ derivWithin A (Ici 0) 0 ∧
    1 ≤ derivWithin B (Ici 0) 0 ∧
    ∃ δ₀ > 0, ∃ ε₀ > 0,
      StrictMonoOn B (Icc 0 δ₀) ∧
      B '' Icc 0 δ₀ = Icc 0 ε₀ ∧
      B '' Ioo 0 δ₀ = Ioo 0 ε₀ ∧
      ∀ u ∈ Icc 0 δ₀, 1 / 2 ≤ derivWithin B (Ici 0) u := by
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hlin_nn : ∀ (v : ℝ), 0 ≤ v → ∀ (x : ℝ), 0 ≤ x → 0 ≤ A v + B v * x := fun v hv x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    let t : ℝ≥0 := ⟨v, hv⟩
    have ht_coe : (t : ℝ) = v := rfl
    have hid := integral_exp_disc_B_add hM hmart hx t 0
    simp only [NNReal.coe_zero, add_zero, hA0, sub_zero, hB0, zero_mul, ht_coe] at hid
    have hbd : ∀ᵐ ω ∂(P x), Real.exp (-(∫ s in (0 : ℝ)..v, R s.toNNReal ω)) ≤ 1 :=
      (hM.ae_nonneg hx).mono fun ω hω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg (μ := volume) hv fun s _ ↦ hω s.toNNReal))
    have hint_e : Integrable
        (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..v, R s.toNNReal ω))) (P x) := by
      have hm : StronglyMeasurable
          (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω))) :=
        Real.continuous_exp.comp_stronglyMeasurable ((hadp_I t).mono (ℱ.le t)).neg
      rw [ht_coe] at hm
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (hbd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hω)
    have hexp_le : Real.exp (-A v - B v * x) ≤ 1 := by
      rw [← hid]
      exact (integral_mono_ae hint_e (integrable_const 1) hbd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith [Real.exp_le_one_iff.mp hexp_le]
  have hA_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ A v := fun v hv ↦ by
    linarith [hlin_nn v hv 0 le_rfl]
  have hB_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v := fun v hv ↦ by
    by_contra hlt
    push Not at hlt
    let x₀ : ℝ := -(A v + 1) / B v
    have hx₀ : 0 ≤ x₀ := div_nonneg_of_nonpos (by linarith [hA_nn hv]) hlt.le
    have hval := hlin_nn v hv x₀ hx₀
    have hcalc : B v * x₀ = -(A v + 1) := mul_div_cancel₀ (-(A v + 1)) hlt.ne
    linarith
  obtain ⟨hdA, hcA'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hA_c1
  obtain ⟨hdB, hcB'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hB_c1
  have hdA0 := (hdA 0 self_mem_Ici).hasDerivWithinAt
  have hdB0 := (hdB 0 self_mem_Ici).hasDerivWithinAt
  have ht_seq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n))
  have hA'0_nn : 0 ≤ derivWithin A (Ici 0) 0 := by
    have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hdA0.mono Ioi_subset_Ici_self)).comp ht_seq
    refine ge_of_tendsto' hslope fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_module, sub_zero, hA0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (one_div_pos.mpr (Nat.cast_add_one_pos n)).le)
      (hA_nn (one_div_pos.mpr (Nat.cast_add_one_pos n)).le)
  have hlin_deriv : ∀ x ≥ (0 : ℝ),
      x ≤ derivWithin A (Ici 0) 0 + derivWithin B (Ici 0) 0 * x := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    let h_n : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hh_pos : ∀ n, 0 < h_n n := fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n)
    let t_n : ℕ → ℝ≥0 := fun n ↦ ⟨h_n n, (hh_pos n).le⟩
    let q_n (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
      ENNReal.ofReal ((1 - Real.exp (-(∫ s in (0 : ℝ)..(t_n n : ℝ), R s.toNNReal ω))) / h_n n)
    have hq_meas : ∀ n, AEMeasurable (q_n n) (P x) := fun n ↦ by
      have hexp_sm := Real.continuous_exp.comp_stronglyMeasurable
        ((hadp_I (t_n n)).mono (ℱ.le _)).neg
      exact (((stronglyMeasurable_const.sub hexp_sm).measurable.div_const
        (h_n n)).ennreal_ofReal).aemeasurable
    have hae_lim : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ q_n n ω) atTop (𝓝 (ENNReal.ofReal x)) := by
      filter_upwards [hM.ae_init hx, hM.ae_nonneg hx] with ω hinit hnn
      refine ENNReal.tendsto_ofReal ?_
      have hrc : ContinuousWithinAt (fun s : ℝ ↦ R s.toNNReal ω) (Ici 0) 0 := by
        have h1 := (hM.isCadlag ω).isRightContinuous 0
        have h0_tend : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
          simpa [Real.toNNReal_zero] using
            (continuous_real_toNNReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have hmap : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.toNNReal h0_tend
            (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
              rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.le, NNReal.coe_zero]
              exact hs)
        have hcomp : ContinuousWithinAt (fun s : ℝ ↦ R s.toNNReal ω) (Ioi 0) 0 := by
          rw [ContinuousWithinAt, Real.toNNReal_zero]
          exact Tendsto.comp h1 hmap
        exact continuousWithinAt_Ioi_iff_Ici.mp hcomp
      have hI_tend : Tendsto (fun n ↦ (∫ s in (0 : ℝ)..h_n n, R s.toNNReal ω) / h_n n)
          atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hrc (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt_δ : h_n n < δ := by
          dsimp only [h_n]
          rw [div_lt_iff₀ (Nat.cast_add_one_pos n)]
          have h1 : 1 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          have h2 := mul_lt_mul_of_pos_left h1 hδ_pos
          rwa [mul_one_div_cancel hδ_pos.ne'] at h2
        let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ R u ω, hM.isCadlag ω⟩
        have hint_h : IntervalIntegrable (fun s : ℝ ↦ R s.toNNReal ω) volume 0 (h_n n) :=
          yPath.intervalIntegrable 0 (h_n n)
        have hdiff_eq : (∫ s in (0 : ℝ)..h_n n, R s.toNNReal ω) / h_n n - x =
            (∫ s in (0 : ℝ)..h_n n, (R s.toNNReal ω - x)) / h_n n := by
          rw [intervalIntegral.integral_sub hint_h (continuous_const.intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_div,
            mul_div_cancel_left₀ x (hh_pos n).ne']
        rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos (hh_pos n)]
        have habs_le : |∫ s in (0 : ℝ)..h_n n, (R s.toNNReal ω - x)| ≤ (ε / 2) * h_n n := by
          refine (intervalIntegral.abs_integral_le_integral_abs (hh_pos n).le).trans ?_
          refine (intervalIntegral.integral_mono_on (hh_pos n).le
            (hint_h.sub (continuous_const.intervalIntegrable _ _)).abs
            ((continuous_const (y := ε / 2)).intervalIntegrable 0 (h_n n))
            fun s hs ↦ ?_).trans_eq ?_
          · have hd := hδ hs.1 (by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
              exact hs.2.trans_lt hlt_δ)
            rw [Real.toNNReal_zero, hinit, Real.dist_eq] at hd
            exact hd.le
          · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        rw [div_lt_iff₀ (hh_pos n)]
        nlinarith [hh_pos n, hε]
      let z_n (n : ℕ) : ℝ := ∫ s in (0 : ℝ)..h_n n, R s.toNNReal ω
      have hz_nn : ∀ n, 0 ≤ z_n n := fun n ↦
        intervalIntegral.integral_nonneg (μ := volume) (hh_pos n).le fun s _ ↦ hnn s.toNNReal
      have hz_tend0 : Tendsto z_n atTop (𝓝 0) := by
        have hmul := hI_tend.mul tendsto_one_div_add_atTop_nhds_zero_nat
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        dsimp only [z_n, h_n]
        exact div_mul_cancel₀ _ (hh_pos n).ne'
      have hsq : ∀ n, z_n n / h_n n - (z_n n / h_n n) * z_n n / 2 ≤
          (1 - Real.exp (-z_n n)) / h_n n ∧
          (1 - Real.exp (-z_n n)) / h_n n ≤ z_n n / h_n n := fun n ↦ by
        have hu : 1 - Real.exp (-z_n n) ≤ z_n n := by linarith [Real.add_one_le_exp (-z_n n)]
        have hl : z_n n - (z_n n) ^ 2 / 2 ≤ 1 - Real.exp (-z_n n) := by
          let g (u : ℝ) : ℝ := (1 - Real.exp (-u)) - (u - u ^ 2 / 2)
          have hg_d : ∀ u, HasDerivAt g (u - (1 - Real.exp (-u))) u := fun u ↦ by
            have h1 : HasDerivAt (fun r ↦ 1 - Real.exp (-r)) (Real.exp (-u)) u :=
              (((hasDerivAt_neg u).exp).const_sub 1).congr_deriv (by ring)
            have h2a : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) u u :=
              ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
            have h2 : HasDerivAt (fun r ↦ r - r ^ 2 / 2) (1 - u) u :=
              (hasDerivAt_id' u).sub h2a
            exact (h1.sub h2).congr_deriv (by ring)
          have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ ↦ (hg_d u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hg_d u).differentiableAt.differentiableWithinAt)
            (fun u _ ↦ by
              rw [(hg_d u).deriv]
              linarith [Real.add_one_le_exp (-u)])
            self_mem_Ici (hz_nn n) (hz_nn n)
          have hg0 : g 0 = 0 := by simp [g]
          rw [hg0] at hm
          dsimp only [g] at hm
          linarith
        refine ⟨?_, div_le_div_of_nonneg_right hu (hh_pos n).le⟩
        calc z_n n / h_n n - (z_n n / h_n n) * z_n n / 2
            = (z_n n - (z_n n) ^ 2 / 2) / h_n n := by
              field_simp [(hh_pos n).ne']
          _ ≤ (1 - Real.exp (-z_n n)) / h_n n := div_le_div_of_nonneg_right hl (hh_pos n).le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hI_tend.sub ((hI_tend.mul hz_tend0).div_const 2))
        hI_tend (fun n ↦ (hsq n).1) (fun n ↦ (hsq n).2)
    have hfatou : ENNReal.ofReal x ≤ liminf (fun n ↦ ∫⁻ ω, q_n n ω ∂(P x)) atTop := by
      have hc : ∫⁻ _ : Ω, ENNReal.ofReal x ∂(P x) = ENNReal.ofReal x := by simp
      rw [← hc, lintegral_congr_ae (hae_lim.mono fun ω hω ↦ hω.liminf_eq.symm)]
      exact lintegral_liminf_le' hq_meas
    have hrhs_tend : Tendsto (fun n ↦ ∫⁻ ω, q_n n ω ∂(P x)) atTop
        (𝓝 (ENNReal.ofReal (derivWithin A (Ici 0) 0 + derivWithin B (Ici 0) 0 * x))) := by
      let F_x (v : ℝ) : ℝ := 1 - Real.exp (-A v - B v * x)
      have hF0 : F_x 0 = 0 := by simp [F_x, hA0, hB0]
      have hFd : HasDerivWithinAt F_x (derivWithin A (Ici 0) 0 + derivWithin B (Ici 0) 0 * x)
          (Ici 0) 0 := by
        have hlin_d : HasDerivWithinAt (fun v ↦ -A v - B v * x)
            (-derivWithin A (Ici 0) 0 - derivWithin B (Ici 0) 0 * x) (Ici 0) 0 :=
          hdA0.neg.sub (hdB0.mul_const x)
        have hexp_d := hlin_d.exp
        have hexp0 : Real.exp (-A 0 - B 0 * x) = 1 := by simp [hA0, hB0]
        rw [hexp0, one_mul] at hexp_d
        exact (hexp_d.const_sub 1).congr_deriv (by ring)
      have hquot_tend : Tendsto (fun n ↦ F_x (h_n n) / h_n n) atTop
          (𝓝 (derivWithin A (Ici 0) 0 + derivWithin B (Ici 0) 0 * x)) := by
        have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          (hFd.mono Ioi_subset_Ici_self)).comp ht_seq
        refine hslope.congr fun n ↦ ?_
        dsimp only [Function.comp_apply, h_n]
        rw [slope_def_module, sub_zero, hF0, sub_zero, smul_eq_mul, inv_mul_eq_div]
      refine (ENNReal.tendsto_ofReal hquot_tend).congr fun n ↦ ?_
      have hid := integral_exp_disc_B_add hM hmart hx (t_n n) 0
      simp only [NNReal.coe_zero, add_zero, hA0, sub_zero, hB0, zero_mul] at hid
      have hexp_sm := Real.continuous_exp.comp_stronglyMeasurable
        ((hadp_I (t_n n)).mono (ℱ.le _)).neg
      have hexp_int : Integrable
          (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t_n n : ℝ), R s.toNNReal ω))) (P x) :=
        Integrable.of_bound hexp_sm.aestronglyMeasurable 1
          ((hM.ae_nonneg hx).mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (μ := volume) (hh_pos n).le
              fun s _ ↦ hω s.toNNReal))
      have hg_int : Integrable (fun ω ↦
          (1 - Real.exp (-(∫ s in (0 : ℝ)..(t_n n : ℝ), R s.toNNReal ω))) / h_n n) (P x) :=
        ((integrable_const 1).sub hexp_int).div_const (h_n n)
      have hg_nn : ∀ᵐ ω ∂(P x),
          0 ≤ (1 - Real.exp (-(∫ s in (0 : ℝ)..(t_n n : ℝ), R s.toNNReal ω))) / h_n n :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ div_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (intervalIntegral.integral_nonneg (μ := volume) (hh_pos n).le
              fun s _ ↦ hω s.toNNReal))))
          (hh_pos n).le
      dsimp only [q_n]
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, integral_div,
        integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul]
      have hid' : ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t_n n : ℝ), R s.toNNReal ω)) ∂(P x) =
          Real.exp (-A (h_n n) - B (h_n n) * x) := hid
      rw [hid']
    rw [hrhs_tend.liminf_eq] at hfatou
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simpa using hA'0_nn
    · have hrhs_nn : 0 ≤ derivWithin A (Ici 0) 0 + derivWithin B (Ici 0) 0 * x := by
        by_contra hneg
        push Not at hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le] at hfatou
        exact not_lt_of_ge hfatou (ENNReal.ofReal_pos.mpr hx_pos)
      exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hfatou
  have hB'0_ge1 : 1 ≤ derivWithin B (Ici 0) 0 := by
    by_contra hlt
    push Not at hlt
    let gap : ℝ := 1 - derivWithin B (Ici 0) 0
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    let x₁ : ℝ := (derivWithin A (Ici 0) 0 + 1) / gap
    have hx₁ : 0 ≤ x₁ := div_nonneg (by linarith) hgap_pos.le
    have hle := hlin_deriv x₁ hx₁
    have hcalc1 : x₁ - derivWithin B (Ici 0) 0 * x₁ = gap * x₁ := by
      dsimp only [gap]
      ring
    have hcalc2 : gap * x₁ = derivWithin A (Ici 0) 0 + 1 := mul_div_cancel₀ _ hgap_pos.ne'
    linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hcB' 0 self_mem_Ici)
    (1 / 2) (by norm_num)
  let δ₀ : ℝ := δ₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ₁_pos
  have hB'_ge : ∀ u ∈ Icc 0 δ₀, 1 / 2 ≤ derivWithin B (Ici 0) u := fun u hu ↦ by
    have hd := hδ₁ hu.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt (half_lt_self hδ₁_pos))
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hstrict : StrictMonoOn B (Icc 0 δ₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 δ₀)
      (hB_c1.continuousOn.mono fun u hu ↦ hu.1)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hmem : Ici (0 : ℝ) ∈ 𝓝 u := Ici_mem_nhds hu.1
        rw [← derivWithin_of_mem_nhds hmem]
        linarith [hB'_ge u ⟨hu.1.le, hu.2.le⟩])
  let ε₀ : ℝ := B δ₀
  have hε₀_pos : 0 < ε₀ := by
    rw [← hB0]
    exact hstrict ⟨le_rfl, hδ₀_pos.le⟩ ⟨hδ₀_pos.le, le_rfl⟩ hδ₀_pos
  have him_Icc : B '' Icc 0 δ₀ = Icc 0 ε₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hB0]
        rcases eq_or_lt_of_le hu.1 with rfl | hup
        · exact le_rfl
        · exact (hstrict ⟨le_rfl, hδ₀_pos.le⟩ hu hup).le
      · rcases eq_or_lt_of_le hu.2 with rfl | hul
        · exact le_rfl
        · exact (hstrict hu ⟨hδ₀_pos.le, le_rfl⟩ hul).le
    · have hsub := intermediate_value_Icc hδ₀_pos.le (hB_c1.continuousOn.mono fun u hu ↦ hu.1)
      rwa [hB0] at hsub
  have him_Ioo : B '' Ioo 0 δ₀ = Ioo 0 ε₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hB0 ▸ hstrict ⟨le_rfl, hδ₀_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1,
        hstrict (Ioo_subset_Icc_self hu) ⟨hδ₀_pos.le, le_rfl⟩ hu.2⟩
    · have hsub := intermediate_value_Ioo hδ₀_pos.le (hB_c1.continuousOn.mono fun u hu ↦ hu.1)
      rwa [hB0] at hsub
  exact ⟨hA_nn, hB_nn, hA'0_nn, hB'0_ge1, δ₀, hδ₀_pos, ε₀, hε₀_pos, hstrict,
    him_Icc, him_Ioo, hB'_ge⟩

/-! ### 3. Analyticity, Continuity, and Global Discounted Laplace Extension -/

private lemma ne_zero_bondDiscMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    bondDiscMeasure R P t x ≠ 0 := by
  intro hzero
  have hm := mgf_bondDiscMeasure_eq_integral hM hx t 0
  have hid := integral_exp_disc_B_add hM hmart hx t 0
  simp only [NNReal.coe_zero, neg_zero, add_zero, hA0, sub_zero, hB0, zero_mul] at hid hm
  rw [hzero, mgf_zero_measure, Pi.zero_apply] at hm
  exact (Real.exp_pos (-A (t : ℝ) - B (t : ℝ) * x)).ne' (hm.trans hid).symm

/-- Analyticity of `bondPhi R P t` on `(0, ∞)`. -/
theorem analyticOnNhd_bondPhi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) (t : ℝ≥0) :
    AnalyticOnNhd ℝ (bondPhi R P t) (Ioi 0) := by
  let _ : IsFiniteMeasure (bondDiscMeasure R P t 0) :=
    isFiniteMeasure_bondDiscMeasure hM (le_rfl : (0 : ℝ) ≤ 0) t
  have hX_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hsub := subset_interior_integrableExpSet_max_zero hX_m (ν := bondDiscMeasure R P t 0)
  intro lam hlam
  have han : AnalyticAt ℝ
      (fun u : ℝ ↦ -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 0) (-u))
      lam :=
    ((analyticAt_cgf (hsub (neg_lt_zero.mpr hlam))).comp (analyticAt_id.neg)).neg
  refine han.congr ?_
  filter_upwards [Ioi_mem_nhds hlam] with u hu
  dsimp only [bondPhi]
  rw [max_eq_right (mem_Ioi.mp hu).le]

/-- Analyticity of `bondPsi R P t` on `(0, ∞)`. -/
theorem analyticOnNhd_bondPsi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) (t : ℝ≥0) :
    AnalyticOnNhd ℝ (bondPsi R P t) (Ioi 0) := by
  let _ : IsFiniteMeasure (bondDiscMeasure R P t 1) :=
    isFiniteMeasure_bondDiscMeasure hM (zero_le_one : (0 : ℝ) ≤ 1) t
  have hX_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hsub := subset_interior_integrableExpSet_max_zero hX_m (ν := bondDiscMeasure R P t 1)
  intro lam hlam
  have han1 : AnalyticAt ℝ
      (fun u : ℝ ↦ -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 1) (-u))
      lam :=
    ((analyticAt_cgf (hsub (neg_lt_zero.mpr hlam))).comp (analyticAt_id.neg)).neg
  have han1' : AnalyticAt ℝ
      (fun u : ℝ ↦ -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω))
        (bondDiscMeasure R P t 1) (-max 0 u)) lam := by
    refine han1.congr ?_
    filter_upwards [Ioi_mem_nhds hlam] with u hu
    rw [max_eq_right (mem_Ioi.mp hu).le]
  exact han1'.sub (analyticOnNhd_bondPhi hM t lam hlam)

/-- Continuity of `bondPhi R P t` on `[0, ∞)`. -/
theorem continuousOn_bondPhi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) :
    ContinuousOn (bondPhi R P t) (Ici 0) := by
  let _ : IsFiniteMeasure (bondDiscMeasure R P t 0) :=
    isFiniteMeasure_bondDiscMeasure hM (le_rfl : (0 : ℝ) ≤ 0) t
  have hX_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hne := ne_zero_bondDiscMeasure hM hA0 hB0 hmart (le_rfl : (0 : ℝ) ≤ 0) t
  have hcm := continuousOn_mgf_neg_max_zero hX_m (ν := bondDiscMeasure R P t 0)
  have hc_log : ContinuousOn
      (fun lam : ℝ ↦ -Real.log (mgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 0) (-lam)))
      (Ici 0) := by
    intro lam hlam
    have hint : Integrable (fun ω ↦ Real.exp ((-lam) * max 0 (R t ω)))
        (bondDiscMeasure R P t 0) := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.max hX_m))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (le_max_left 0 _)
    have hpos := mgf_pos' hne hint
    have hlog := ContinuousAt.comp_continuousWithinAt
      (f := fun u ↦ mgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 0) (-u))
      (Real.continuousAt_log hpos.ne') (hcm lam hlam)
    exact hlog.neg
  refine hc_log.congr fun lam hlam ↦ ?_
  dsimp only [bondPhi, ProbabilityTheory.cgf]
  rw [max_eq_right hlam]

/-- Continuity of `bondPsi R P t` on `[0, ∞)`. -/
theorem continuousOn_bondPsi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) :
    ContinuousOn (bondPsi R P t) (Ici 0) := by
  let _ : IsFiniteMeasure (bondDiscMeasure R P t 1) :=
    isFiniteMeasure_bondDiscMeasure hM (zero_le_one : (0 : ℝ) ≤ 1) t
  have hX_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hne := ne_zero_bondDiscMeasure hM hA0 hB0 hmart (zero_le_one : (0 : ℝ) ≤ 1) t
  have hcm := continuousOn_mgf_neg_max_zero hX_m (ν := bondDiscMeasure R P t 1)
  have hc1 : ContinuousOn
      (fun lam : ℝ ↦ -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω))
        (bondDiscMeasure R P t 1) (-max 0 lam)) (Ici 0) := by
    have hc_log : ContinuousOn
        (fun lam : ℝ ↦ -Real.log (mgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 1) (-lam)))
        (Ici 0) := by
      intro lam hlam
      have hint : Integrable (fun ω ↦ Real.exp ((-lam) * max 0 (R t ω)))
          (bondDiscMeasure R P t 1) := by
        refine Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_const.max hX_m))).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (le_max_left 0 _)
      have hpos := mgf_pos' hne hint
      have hlog := ContinuousAt.comp_continuousWithinAt
        (f := fun u ↦ mgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t 1) (-u))
        (Real.continuousAt_log hpos.ne') (hcm lam hlam)
      exact hlog.neg
    refine hc_log.congr fun lam hlam ↦ ?_
    dsimp only [ProbabilityTheory.cgf]
    rw [max_eq_right hlam]
  exact hc1.sub (continuousOn_bondPhi hM hA0 hB0 hmart t)

/-- Global exponential-affine discounted Laplace representation: for all `x ≥ 0`, `t ≥ 0`, and
`lam ≥ 0`, `E_x[exp(-∫_0^t R_s ds - lam R_t)] = exp(-bondPhi R P t lam - bondPsi R P t lam * x)`. -/
theorem integral_exp_disc_eq_bond
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) =
      Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x) := by
  obtain ⟨_, _, _, _, δ₀, hδ₀_pos, ε₀, hε₀_pos, _, _, him_Ioo, _⟩ :=
    bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
  let _ : IsFiniteMeasure (bondDiscMeasure R P t x) :=
    isFiniteMeasure_bondDiscMeasure hM hx t
  have hne : NeZero (bondDiscMeasure R P t x) :=
    ⟨ne_zero_bondDiscMeasure hM hA0 hB0 hmart hx t⟩
  have hX_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hsub := subset_interior_integrableExpSet_max_zero hX_m (ν := bondDiscMeasure R P t x)
  have hcgf_B : ∀ (y : ℝ), 0 ≤ y → ∀ (u : ℝ≥0),
      -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t y) (-B (u : ℝ)) =
        (A ((t : ℝ) + (u : ℝ)) - A (u : ℝ)) + B ((t : ℝ) + (u : ℝ)) * y :=
    fun y hy u ↦ by
      have hm := mgf_bondDiscMeasure_eq_integral hM hy t (B (u : ℝ))
      have hid := integral_exp_disc_B_add hM hmart hy t u
      dsimp only [ProbabilityTheory.cgf]
      rw [hm, hid, Real.log_exp]
      ring
  have hlocal_eq : ∀ v ∈ Ioo 0 ε₀,
      -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t x) (-v) =
        bondPhi R P t v + bondPsi R P t v * x := by
    intro v hv
    have hv' : v ∈ B '' Ioo 0 δ₀ := by rwa [him_Ioo]
    rcases hv' with ⟨u_r, hu_r, rfl⟩
    let u : ℝ≥0 := ⟨u_r, hu_r.1.le⟩
    have hu_coe : (u : ℝ) = u_r := rfl
    have hv_nn : 0 ≤ B (u : ℝ) := by
      rw [hu_coe]
      exact hv.1.le
    have h0 := hcgf_B 0 le_rfl u
    have h1 := hcgf_B 1 zero_le_one u
    have hx_u := hcgf_B x hx u
    have hphi_u : bondPhi R P t (B (u : ℝ)) = A ((t : ℝ) + (u : ℝ)) - A (u : ℝ) := by
      dsimp only [bondPhi]
      rw [max_eq_right hv_nn, h0]
      ring
    have hpsi_u : bondPsi R P t (B (u : ℝ)) = B ((t : ℝ) + (u : ℝ)) := by
      dsimp only [bondPsi]
      rw [max_eq_right hv_nn, h1, hphi_u]
      ring
    rw [hu_coe] at hx_u hphi_u hpsi_u
    rw [hx_u, hphi_u, hpsi_u]
  have han_lhs : AnalyticOnNhd ℝ
      (fun v : ℝ ↦ -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t x) (-v))
      (Ioi 0) :=
    fun v hv ↦ ((analyticAt_cgf (hsub (neg_lt_zero.mpr hv))).comp (analyticAt_id.neg)).neg
  have han_rhs : AnalyticOnNhd ℝ
      (fun v : ℝ ↦ bondPhi R P t v + bondPsi R P t v * x) (Ioi 0) :=
    fun v hv ↦ (analyticOnNhd_bondPhi hM t v hv).add
      ((analyticOnNhd_bondPsi hM t v hv).mul analyticAt_const)
  have hz₀_mem : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨half_pos hε₀_pos, half_lt_self hε₀_pos⟩
  have hev : (fun v : ℝ ↦
      -ProbabilityTheory.cgf (fun ω ↦ max 0 (R t ω)) (bondDiscMeasure R P t x) (-v)) =ᶠ[𝓝 (ε₀ / 2)]
      (fun v : ℝ ↦ bondPhi R P t v + bondPsi R P t v * x) := by
    filter_upwards [Ioo_mem_nhds hz₀_mem.1 hz₀_mem.2] with v hv
    exact hlocal_eq v hv
  have heq_Ioi := han_lhs.eqOn_of_preconnected_of_eventuallyEq han_rhs isPreconnected_Ioi
    (half_pos hε₀_pos) hev
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have h0 := hcgf_B 0 le_rfl 0
    have h1 := hcgf_B 1 zero_le_one 0
    have hx0 := hcgf_B x hx 0
    simp only [NNReal.coe_zero, hB0, add_zero, hA0, sub_zero] at h0 h1 hx0
    have hphi0 : bondPhi R P t 0 = A (t : ℝ) := by
      dsimp only [bondPhi]
      rw [max_self]
      linarith
    have hpsi0 : bondPsi R P t 0 = B (t : ℝ) := by
      dsimp only [bondPsi]
      rw [max_self, hphi0]
      linarith
    have hid := integral_exp_disc_B_add hM hmart hx t 0
    simp only [NNReal.coe_zero, add_zero, hA0, sub_zero, hB0, zero_mul] at hid
    simpa [hphi0, hpsi0] using hid
  · have hcgf_eq := heq_Ioi hlam_pos
    have hint : Integrable (fun ω ↦ Real.exp ((-lam) * max 0 (R t ω)))
        (bondDiscMeasure R P t x) :=
      hsub (neg_lt_zero.mpr hlam_pos) |> interior_subset
    rw [← mgf_bondDiscMeasure_eq_integral hM hx t lam, ← exp_cgf hint]
    refine congrArg Real.exp ?_
    linarith

/-- Initial condition `bondPhi R P 0 lam = 0` for `lam ≥ 0`. -/
theorem bondPhi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    bondPhi R P 0 lam = 0 := by
  let _ := hM.isProbabilityMeasure (le_rfl : (0 : ℝ) ≤ 0)
  have hid := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart (le_rfl : (0 : ℝ) ≤ 0) 0 hlam
  have hae : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), R s.toNNReal ω) -
      lam * R 0 ω)) =ᵐ[P 0] fun _ ↦ (1 : ℝ) :=
    (hM.ae_init (le_rfl : (0 : ℝ) ≤ 0)).mono fun ω hω ↦ by
      dsimp only
      rw [NNReal.coe_zero, intervalIntegral.integral_same, hω, mul_zero, neg_zero, sub_zero,
        Real.exp_zero]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, mul_zero, sub_zero,
    ← Real.exp_zero] at hid
  linarith [Real.exp_injective hid]

/-- Initial condition `bondPsi R P 0 lam = lam` for `lam ≥ 0`. -/
theorem bondPsi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    bondPsi R P 0 lam = lam := by
  let _ := hM.isProbabilityMeasure (zero_le_one : (0 : ℝ) ≤ 1)
  have hid := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart (zero_le_one : (0 : ℝ) ≤ 1)
    0 hlam
  have hphi := bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam
  have hae : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ), R s.toNNReal ω) -
      lam * R 0 ω)) =ᵐ[P 1] fun _ ↦ Real.exp (-lam) :=
    (hM.ae_init (zero_le_one : (0 : ℝ) ≤ 1)).mono fun ω hω ↦ by
      dsimp only
      rw [NNReal.coe_zero, intervalIntegral.integral_same, hω, mul_one, neg_zero, zero_sub]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, hphi, neg_zero, zero_sub,
    mul_one] at hid
  linarith [Real.exp_injective hid]

/-- Nonnegativity of `bondPhi R P t lam` for `lam ≥ 0`. -/
theorem bondPhi_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ bondPhi R P t lam := by
  let _ := hM.isProbabilityMeasure (le_rfl : (0 : ℝ) ≤ 0)
  have hid := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart (le_rfl : (0 : ℝ) ≤ 0) t hlam
  rw [mul_zero, sub_zero] at hid
  have hbd : ∀ᵐ ω ∂(P 0),
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ≤ 1 :=
    (hM.ae_nonneg le_rfl).mono fun ω hω ↦ Real.exp_le_one_iff.mpr (by
      have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
        fun s _ ↦ hω s.toNNReal
      linarith [mul_nonneg hlam (hω t)])
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hint : Integrable
      (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω)) (P 0) :=
    Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable
        (((hadp_I t).mono (ℱ.le t)).neg.sub
          (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul _))).aestronglyMeasurable 1
      (hbd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hω)
  have hle1 : Real.exp (-bondPhi R P t lam) ≤ 1 := by
    rw [← hid]
    exact (integral_mono_ae hint (integrable_const 1) hbd).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  linarith [Real.exp_le_one_iff.mp hle1]

/-- Nonnegativity of `bondPsi R P t lam` for `lam ≥ 0`. -/
theorem bondPsi_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ bondPsi R P t lam := by
  have hlin : ∀ (x : ℝ), 0 ≤ x → 0 ≤ bondPhi R P t lam + bondPsi R P t lam * x := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    have hid := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hlam
    have hbd : ∀ᵐ ω ∂(P x),
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ≤ 1 :=
      (hM.ae_nonneg hx).mono fun ω hω ↦ Real.exp_le_one_iff.mpr (by
        have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
          fun s _ ↦ hω s.toNNReal
        linarith [mul_nonneg hlam (hω t)])
    have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
    have hint : Integrable
        (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω)) (P x) :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hadp_I t).mono (ℱ.le t)).neg.sub
            (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul _))).aestronglyMeasurable 1
        (hbd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hω)
    have hle1 : Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x) ≤ 1 := by
      rw [← hid]
      exact (integral_mono_ae hint (integrable_const 1) hbd).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith [Real.exp_le_one_iff.mp hle1]
  by_contra hlt
  push Not at hlt
  let x₀ : ℝ := -(bondPhi R P t lam + 1) / bondPsi R P t lam
  have hx₀ : 0 ≤ x₀ := div_nonneg_of_nonpos
    (by linarith [bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart t hlam]) hlt.le
  have hval := hlin x₀ hx₀
  have hcalc : bondPsi R P t lam * x₀ = -(bondPhi R P t lam + 1) :=
    mul_div_cancel₀ (-(bondPhi R P t lam + 1)) hlt.ne
  linarith

/-- Identification of `bondPhi` along `B u`: `bondPhi R P t (B u) = A (t + u) - A u` for all
`u ≥ 0`. -/
theorem bondPhi_eq_on_B
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    bondPhi R P t (B u) = A ((t : ℝ) + u) - A u := by
  obtain ⟨_, hB_nn, _, _, _⟩ := bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
  let u_nn : ℝ≥0 := ⟨u, hu⟩
  have hu_coe : (u_nn : ℝ) = u := rfl
  have h1 := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart (le_rfl : (0 : ℝ) ≤ 0) t
    (hB_nn hu)
  have h2 := integral_exp_disc_B_add hM hmart (le_rfl : (0 : ℝ) ≤ 0) t u_nn
  rw [hu_coe] at h2
  linarith [Real.exp_injective (h1.symm.trans h2)]

/-- Identification of `bondPsi` along `B u`: `bondPsi R P t (B u) = B (t + u)` for all `u ≥ 0`. -/
theorem bondPsi_eq_on_B
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    bondPsi R P t (B u) = B ((t : ℝ) + u) := by
  obtain ⟨_, hB_nn, _, _, _⟩ := bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
  let u_nn : ℝ≥0 := ⟨u, hu⟩
  have hu_coe : (u_nn : ℝ) = u := rfl
  have h1 := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart (zero_le_one : (0 : ℝ) ≤ 1) t
    (hB_nn hu)
  have h2 := integral_exp_disc_B_add hM hmart (zero_le_one : (0 : ℝ) ≤ 1) t u_nn
  rw [hu_coe] at h2
  have hphi := bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart t hu
  linarith [Real.exp_injective (h1.symm.trans h2)]

/-- Strict positivity `0 < bondPsi R P t lam` for all `t ≥ 0` and `lam > 0` under Feller decay at
`+∞`. -/
theorem bondPsi_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (t : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    0 < bondPsi R P t lam := by
  have hnn := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart t hlam.le
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hzero' : bondPsi R P t lam = 0 := hzero.symm
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hle_decay : ∀ x ≥ (0 : ℝ),
      Real.exp (-bondPhi R P t lam) ≤ ∫ ω, Real.exp (-lam * R t ω) ∂(P x) := fun x hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    have hid := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hlam.le
    rw [hzero', zero_mul, sub_zero] at hid
    rw [← hid]
    have hint1 : Integrable
        (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω)) (P x) :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hadp_I t).mono (ℱ.le t)).neg.sub
            (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul _))).aestronglyMeasurable 1
        ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
            fun s _ ↦ hω s.toNNReal
          linarith [mul_nonneg hlam.le (hω t)])
    have hint2 : Integrable (fun ω ↦ Real.exp (-lam * R t ω)) (P x) :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul (-lam))).aestronglyMeasurable 1
        ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [hω t])
    refine integral_mono_ae hint1 hint2 ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
    refine Real.exp_le_exp.mpr ?_
    have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
      fun s _ ↦ hω s.toNNReal
    linarith
  have hlim := ge_of_tendsto (hfeller_decay t hlam)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ hle_decay x hx)
  exact not_lt_of_ge hlim (Real.exp_pos _)

/-! ### 4. Conditional Discounted Shift and Semiflow Functional Equations -/

/-- Conditional discounted Laplace Markov identity for all `x ≥ 0`, `s ≤ t`, and `lam ≥ 0`. -/
theorem condExp_exp_disc_eq_bond
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) {s t : ℝ≥0} (hst : s ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    (P x)[fun ω ↦ Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) - lam * R t ω) | ℱ s]
      =ᵐ[P x]
    fun ω ↦ Real.exp (-bondPhi R P (t - s) lam - bondPsi R P (t - s) lam * R s ω) := by
  obtain ⟨_, hB_nn, _, _, δ₀, hδ₀_pos, ε₀, hε₀_pos, _, _, him_Ioo, _⟩ :=
    bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
  let _ := hM.isProbabilityMeasure hx
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  let Y (v : ℝ) (ω : Ω) : ℝ :=
    Real.exp (-(∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) - v * R t ω)
  let Z (v : ℝ) (ω : Ω) : ℝ :=
    Real.exp (-bondPhi R P (t - s) v - bondPsi R P (t - s) v * R s ω)
  have hY_sm : ∀ v : ℝ, StronglyMeasurable (Y v) := fun v ↦ by
    have hdiff : ∀ ω, (∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω) =
        (∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
          ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω := fun ω ↦ by
      let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (xPath.intervalIntegrable 0 (s : ℝ)) (xPath.intervalIntegrable (s : ℝ) (t : ℝ))
      dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
      linarith
    have heq : Y v = fun ω ↦ Real.exp (-((∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
        ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω) - v * R t ω) := by
      funext ω
      dsimp only [Y]
      rw [hdiff ω]
    rw [heq]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hadp_I t).mono (ℱ.le t)).sub ((hadp_I s).mono (ℱ.le s))).neg.sub
        (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul _))
  have hZ_sm : ∀ v : ℝ, StronglyMeasurable[ℱ s] (Z v) := fun v ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.sub ((hM.stronglyAdapted s).const_mul _))
  have hY_int : ∀ {v : ℝ}, 0 ≤ v → Integrable (Y v) (P x) := fun {v} hv ↦
    Integrable.of_bound (hY_sm v).aestronglyMeasurable 1 ((hM.ae_nonneg hx).mono fun ω hω ↦ by
      dsimp only [Y]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hI := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
        fun r _ ↦ hω r.toNNReal
      linarith [mul_nonneg hv (hω t)])
  have hZ_int : ∀ {v : ℝ}, 0 ≤ v → Integrable (Z v) (P x) := fun {v} hv ↦
    Integrable.of_bound ((hZ_sm v).mono (ℱ.le s)).aestronglyMeasurable 1
      ((hM.ae_nonneg hx).mono fun ω hω ↦ by
        dsimp only [Z]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hp1 := bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) hv
        have hp2 := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) hv
        linarith [mul_nonneg hp2 (hω s)])
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hce0 := condExp_exp_disc_B_add hM (fun _ hv ↦ hB_nn hv) hmart hx hst 0
    have hphi0 := bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) le_rfl
    have hpsi0 := bondPsi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) le_rfl
    simp only [NNReal.coe_zero, add_zero, hA0, sub_zero, hB0] at hce0 hphi0 hpsi0
    exact hce0.trans (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [hphi0, hpsi0])
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hY_int hlam_pos.le)
      (fun _ _ _ ↦ (hZ_int hlam_pos.le).integrableOn) (fun S hS _ ↦ ?_)
      (hZ_sm lam).aestronglyMeasurable).symm
    have hS_m : MeasurableSet S := (ℱ.le s) S hS
    let μ_S : Measure Ω :=
      ((P x).restrict S).withDensity (fun ω ↦ (bondDiscWeight R s t ω : ℝ≥0∞))
    have _ : IsFiniteMeasure ((P x).restrict S) :=
      ⟨(Measure.restrict_apply_univ S).trans_lt (measure_lt_top _ _)⟩
    have _ : IsFiniteMeasure μ_S :=
      isFiniteMeasure_withDensity_bondDiscWeight R ((P x).restrict S) hst
    have hRt_m : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
    have hRs_m : Measurable (R s) := ((hM.stronglyAdapted s).mono (ℱ.le s)).measurable
    have hsub_t := subset_interior_integrableExpSet_max_zero hRt_m (ν := μ_S)
    have hsub_s := subset_interior_integrableExpSet_max_zero hRs_m (ν := (P x).restrict S)
    let fL (v : ℝ) : ℝ := mgf (fun ω ↦ max 0 (R t ω)) μ_S (-v)
    let fR (v : ℝ) : ℝ := Real.exp (-bondPhi R P (t - s) v) *
      mgf (fun ω ↦ max 0 (R s ω)) ((P x).restrict S) (-bondPsi R P (t - s) v)
    have hfL_eval : ∀ v ≥ (0 : ℝ), fL v = ∫ ω in S, Y v ω ∂(P x) := fun v _ ↦ by
      dsimp only [fL, mgf, μ_S]
      rw [integral_withDensity_eq_integral_smul (measurable_bondDiscWeight hM hst)]
      refine setIntegral_congr_ae hS_m ((hM.ae_nonneg hx).mono fun ω hω _ ↦ ?_)
      rw [NNReal.smul_def, smul_eq_mul, coe_bondDiscWeight, max_eq_right (hω t)]
      have hI : (∫ r in (s : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) =
          ∫ r in (s : ℝ)..(t : ℝ), R r.toNNReal ω :=
        intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
      dsimp only [Y]
      rw [hI, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hfR_eval : ∀ v ≥ (0 : ℝ), fR v = ∫ ω in S, Z v ω ∂(P x) := fun v _ ↦ by
      dsimp only [fR, mgf]
      rw [← integral_const_mul]
      refine setIntegral_congr_ae hS_m ((hM.ae_nonneg hx).mono fun ω hω _ ↦ ?_)
      dsimp only [Z]
      rw [max_eq_right (hω s), ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have han_L : AnalyticOnNhd ℝ fL (Ioi 0) := fun v hv ↦
      (analyticAt_mgf (hsub_t (neg_lt_zero.mpr hv))).comp (analyticAt_id.neg)
    have han_R : AnalyticOnNhd ℝ fR (Ioi 0) := fun v hv ↦ by
      have hψ_pos := bondPsi_pos hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart (t - s) hv
      have hmem_s : (-bondPsi R P (t - s)) v ∈
          interior (integrableExpSet (fun ω ↦ max 0 (R s ω)) ((P x).restrict S)) :=
        hsub_s (neg_lt_zero.mpr hψ_pos)
      exact (((analyticOnNhd_bondPhi hM (t - s) v hv).neg).rexp').mul
        ((analyticAt_mgf hmem_s).comp ((analyticOnNhd_bondPsi hM (t - s) v hv).neg))
    have hlocal : ∀ v ∈ Ioo 0 ε₀, fR v = fL v := fun v hv ↦ by
      have hv' : v ∈ B '' Ioo 0 δ₀ := by rwa [him_Ioo]
      rcases hv' with ⟨u_r, hu_r, rfl⟩
      let u : ℝ≥0 := ⟨u_r, hu_r.1.le⟩
      have hu_coe : (u : ℝ) = u_r := rfl
      have hv_nn : 0 ≤ B u_r := hv.1.le
      rw [hfR_eval (B u_r) hv_nn, hfL_eval (B u_r) hv_nn]
      have hce_u := condExp_exp_disc_B_add hM (fun _ hw ↦ hB_nn hw) hmart hx hst u
      have hphi_u := bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) hu_r.1.le
      have hpsi_u := bondPsi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart (t - s) hu_r.1.le
      have hset_u := setIntegral_condExp (ℱ.le s) (hY_int hv_nn) hS
      rw [← hset_u]
      refine setIntegral_congr_ae hS_m ((hce_u.mono fun ω hω _ ↦ ?_))
      dsimp only [Z]
      rw [hphi_u, hpsi_u]
      simpa only [hu_coe] using hω.symm
    have hz₀_mem : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨half_pos hε₀_pos, half_lt_self hε₀_pos⟩
    have hev : fR =ᶠ[𝓝 (ε₀ / 2)] fL := by
      filter_upwards [Ioo_mem_nhds hz₀_mem.1 hz₀_mem.2] with v hv
      exact hlocal v hv
    have heq_lam := han_R.eqOn_of_preconnected_of_eventuallyEq han_L isPreconnected_Ioi
      (half_pos hε₀_pos) hev hlam_pos
    rwa [hfR_eval lam hlam_pos.le, hfL_eval lam hlam_pos.le] at heq_lam

private lemma bond_semiflow_exp_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) (u v : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    bondPhi R P (u + v) lam + bondPsi R P (u + v) lam * x =
      bondPhi R P v lam + bondPhi R P u (bondPsi R P v lam) +
        bondPsi R P u (bondPsi R P v lam) * x := by
  let _ := hM.isProbabilityMeasure hx
  have huv : u ≤ u + v := le_self_add
  have hsub : u + v - u = v := add_tsub_cancel_left u v
  have hid_uv := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx (u + v) hlam
  have hce := condExp_exp_disc_eq_bond hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hx huv hlam
  rw [hsub] at hce
  let Wu (ω : Ω) : ℝ := Real.exp (-(∫ r in (0 : ℝ)..(u : ℝ), R r.toNNReal ω))
  let Yv (ω : Ω) : ℝ := Real.exp (-(∫ r in (u : ℝ)..((u + v : ℝ≥0) : ℝ), R r.toNNReal ω) -
    lam * R (u + v) ω)
  have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
  have hWu_sm : StronglyMeasurable[ℱ u] Wu :=
    Real.continuous_exp.comp_stronglyMeasurable (hadp_I u).neg
  have hYv_sm : StronglyMeasurable Yv := by
    have hdiff : ∀ ω, (∫ r in (u : ℝ)..((u + v : ℝ≥0) : ℝ), R r.toNNReal ω) =
        (∫ r in (0 : ℝ)..((u + v : ℝ≥0) : ℝ), R r.toNNReal ω) -
          ∫ r in (0 : ℝ)..(u : ℝ), R r.toNNReal ω := fun ω ↦ by
      let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (xPath.intervalIntegrable 0 (u : ℝ))
        (xPath.intervalIntegrable (u : ℝ) ((u + v : ℝ≥0) : ℝ))
      dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
      linarith
    have heq : Yv = fun ω ↦ Real.exp (-((∫ r in (0 : ℝ)..((u + v : ℝ≥0) : ℝ), R r.toNNReal ω) -
        ∫ r in (0 : ℝ)..(u : ℝ), R r.toNNReal ω) - lam * R (u + v) ω) := by
      funext ω
      dsimp only [Yv]
      rw [hdiff ω]
    rw [heq]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hadp_I (u + v)).mono (ℱ.le _)).sub ((hadp_I u).mono (ℱ.le u))).neg.sub
        (((hM.stronglyAdapted (u + v)).mono (ℱ.le _)).const_mul _))
  have hYv_int : Integrable Yv (P x) :=
    Integrable.of_bound hYv_sm.aestronglyMeasurable 1
      ((hM.ae_nonneg hx).mono fun ω hω ↦ by
        dsimp only [Yv]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hI := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr huv)
          fun r _ ↦ hω r.toNNReal
        linarith [mul_nonneg hlam (hω (u + v))])
  have hWY_eq : Wu * Yv = fun ω ↦
      Real.exp (-(∫ r in (0 : ℝ)..((u + v : ℝ≥0) : ℝ), R r.toNNReal ω) -
        lam * R (u + v) ω) := by
    funext ω
    dsimp only [Pi.mul_apply, Wu, Yv]
    let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (xPath.intervalIntegrable 0 (u : ℝ))
      (xPath.intervalIntegrable (u : ℝ) ((u + v : ℝ≥0) : ℝ))
    dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
    rw [← Real.exp_add]
    exact congrArg Real.exp (by linarith)
  have hWY_int : Integrable (Wu * Yv) (P x) := by
    rw [hWY_eq]
    exact Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable
        (((hadp_I (u + v)).mono (ℱ.le _)).neg.sub
          (((hM.stronglyAdapted (u + v)).mono (ℱ.le _)).const_mul _))).aestronglyMeasurable 1
      ((hM.ae_nonneg hx).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hI := intervalIntegral.integral_nonneg (μ := volume) (u + v).coe_nonneg
          fun r _ ↦ hω r.toNNReal
        linarith [mul_nonneg hlam (hω (u + v))])
  have hpull := condExp_mul_of_stronglyMeasurable_left hWu_sm hWY_int hYv_int
  have h1 : ∫ ω, (Wu * Yv) ω ∂(P x) = ∫ ω, (P x)[Wu * Yv | ℱ u] ω ∂(P x) :=
    (integral_condExp (ℱ.le u)).symm
  have h2 : (P x)[Wu * Yv | ℱ u] =ᵐ[P x] fun ω ↦ Real.exp (-bondPhi R P v lam) *
      Real.exp (-(∫ r in (0 : ℝ)..(u : ℝ), R r.toNNReal ω) - bondPsi R P v lam * R u ω) := by
    filter_upwards [hpull, hce] with ω hp hc
    dsimp only [Pi.mul_apply, Wu] at hp ⊢
    rw [hp, hc, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hψv_nn := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart v hlam
  have hid_u := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx u hψv_nn
  rw [← hWY_eq, h1, integral_congr_ae h2, integral_const_mul, hid_u, ← Real.exp_add] at hid_uv
  linarith [Real.exp_injective hid_uv]

/-- Semiflow functional equation for `bondPhi`:
`bondPhi R P (s + t) lam = bondPhi R P s lam + bondPhi R P t (bondPsi R P s lam)`. -/
theorem bondPhi_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (s t : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    bondPhi R P (s + t) lam = bondPhi R P s lam + bondPhi R P t (bondPsi R P s lam) := by
  have h := bond_semiflow_exp_eq hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
    (le_rfl : (0 : ℝ) ≤ 0) t s hlam
  rw [add_comm t s] at h
  linarith

/-- Semiflow functional equation for `bondPsi`:
`bondPsi R P (s + t) lam = bondPsi R P t (bondPsi R P s lam)`. -/
theorem bondPsi_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (s t : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    bondPsi R P (s + t) lam = bondPsi R P t (bondPsi R P s lam) := by
  have h1 := bond_semiflow_exp_eq hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
    (zero_le_one : (0 : ℝ) ≤ 1) t s hlam
  have h0 := bondPhi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart s t hlam
  rw [add_comm t s] at h1
  linarith

end ProbabilityTheory

end
