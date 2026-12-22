module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cramér–Lundberg Risk Reserve, Ruin Events, and Arrival-Epoch Reduction

This module defines the Cramér–Lundberg collective risk reserve process, finite-horizon and
ultimate strict and weak ruin events and probabilities, the arrival-epoch counting process, and the
relative claim-to-premium load ratio, and establishes pathwise infimum characterizations,
arrival-epoch sample-path reductions, event measurability, zero-reserve weak ruin identities, and
the canonical step-product survival bridge for Poisson arrivals:

1. **Risk reserve, ruin events, ruin probabilities, and claim load**:
   `ProbabilityTheory.riskReserve`, `ProbabilityTheory.arrivalEpochCount`,
   `ProbabilityTheory.strictRuinHorizonEvent`, `ProbabilityTheory.weakRuinHorizonEvent`,
   `ProbabilityTheory.strictRuinEvent`, `ProbabilityTheory.weakRuinEvent`,
   `ProbabilityTheory.strictRuinHorizonProb`, `ProbabilityTheory.weakRuinHorizonProb`,
   `ProbabilityTheory.strictRuinProb`, `ProbabilityTheory.weakRuinProb`, and
   `ProbabilityTheory.claimLoadRatio`, with complete unfolding and `@[simp, grind =]` APIs.
2. **Infimum characterizations, arrival-epoch reduction, and zero-reserve weak ruin**:
   characterizations via `sInf` on `[0, T]` and `[0, ∞)`, reduction of all four ruin events to
   countable unions over arrival epochs `T_arr n` (yielding `MeasurableSet` for all four events),
   and `weakRuinHorizonProb P 0 c N U T = 1` / `weakRuinProb P 0 c N U = 1` when `N 0 = 0` almost
   surely.
3. **Canonical step-product survival measure and Poisson arrival bridge**:
   `ProbabilityTheory.ruinStepMeasure`, `ProbabilityTheory.ruinStepWalk`,
   `ProbabilityTheory.ruinStepSurvSet`, and `ProbabilityTheory.ruinStepSurv` on the countable
   product `Measure.infinitePi (fun _ : ℕ ↦ (expMeasure lam).prod μU)`, together with one-step
   exponential conditioning (`ProbabilityTheory.ruinStepSurv_one_step`) and the distributional
   identification `1 - strictRuinProb P u c N U = ruinStepSurv lam μU c u`
   (`ProbabilityTheory.one_sub_strictRuinProb_eq_ruinStepSurv`).

## Main declarations

* `ProbabilityTheory.riskReserve`, `ProbabilityTheory.arrivalEpochCount`,
  `ProbabilityTheory.claimLoadRatio`, `ProbabilityTheory.claimLoadRatio_nonneg`: risk reserve
  process, arrival-epoch counting process, and claim-to-premium load ratio.
* `ProbabilityTheory.strictRuinHorizonEvent`, `ProbabilityTheory.weakRuinHorizonEvent`,
  `ProbabilityTheory.strictRuinEvent`, `ProbabilityTheory.weakRuinEvent`,
  `ProbabilityTheory.strictRuinHorizonProb`, `ProbabilityTheory.weakRuinHorizonProb`,
  `ProbabilityTheory.strictRuinProb`, `ProbabilityTheory.weakRuinProb`: finite-horizon and
  ultimate strict and weak ruin events and real-valued probabilities.
* `ProbabilityTheory.strictRuinHorizonProb_le_strictRuinProb`,
  `ProbabilityTheory.mem_strictRuinHorizonEvent_iff_sInf_lt_zero`,
  `ProbabilityTheory.mem_strictRuinEvent_iff_sInf_lt_zero`,
  `ProbabilityTheory.exists_arrival_le_riskReserve`,
  `ProbabilityTheory.strictRuinEvent_eq_iUnion_arrival`,
  `ProbabilityTheory.weakRuinEvent_eq_iUnion_arrival`,
  `ProbabilityTheory.strictRuinHorizonEvent_eq_iUnion_arrival`,
  `ProbabilityTheory.weakRuinHorizonEvent_eq_iUnion_arrival`,
  `ProbabilityTheory.measurableSet_strictRuinEvent`,
  `ProbabilityTheory.measurableSet_weakRuinEvent`,
  `ProbabilityTheory.measurableSet_strictRuinHorizonEvent`,
  `ProbabilityTheory.measurableSet_weakRuinHorizonEvent`,
  `ProbabilityTheory.weakRuinHorizonProb_zero_eq_one`,
  `ProbabilityTheory.weakRuinProb_zero_eq_one`: infimum characterizations, arrival-epoch
  reductions, measurability, and zero-reserve weak ruin.
* `ProbabilityTheory.ruinStepMeasure`, `ProbabilityTheory.ruinStepWalk`,
  `ProbabilityTheory.ruinStepSurvSet`, `ProbabilityTheory.ruinStepSurv`,
  `ProbabilityTheory.infinitePi_prod_map_arrowProdEquivProdArrow`,
  `ProbabilityTheory.ae_tendsto_arrival_atTop_of_exp`,
  `ProbabilityTheory.one_sub_strictRuinProb_eq_ruinStepSurv`,
  `ProbabilityTheory.ruinStepSurv_one_step`: canonical step-product survival process,
  Poisson arrival divergence, and one-step conditioning equation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Risk reserve, ruin events, ruin probabilities, and claim load -/

section Definitions

/-- The Cramér–Lundberg risk reserve process `R(t, ω) = u + c * t - ∑_{i < N(t, ω)} U_i(ω)` with
initial reserve `u`, premium rate `c`, counting process `N`, and claim sequence `U`. -/
def riskReserve {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  u + c * t - ∑ i ∈ Finset.range (N t ω), U i ω

/-- Function-level unfolding of `ProbabilityTheory.riskReserve`. -/
theorem riskReserve_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    riskReserve u c N U = fun t ω ↦ u + c * t - ∑ i ∈ Finset.range (N t ω), U i ω := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.riskReserve`. -/
@[simp, grind =]
theorem riskReserve_apply {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    riskReserve u c N U t ω = u + c * t - ∑ i ∈ Finset.range (N t ω), U i ω := (rfl)

/-- The finite-horizon strict ruin event `E_strict(u, T) = {ω | ∃ t ∈ [0, T], R(t, ω) < 0}`. -/
def strictRuinHorizonEvent {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    Set Ω :=
  {ω | ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω < 0}

/-- Structural unfolding of `ProbabilityTheory.strictRuinHorizonEvent`. -/
theorem strictRuinHorizonEvent_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    strictRuinHorizonEvent u c N U T =
      {ω | ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω < 0} := (rfl)

/-- Membership characterization for `ProbabilityTheory.strictRuinHorizonEvent`. -/
@[simp, grind =]
theorem mem_strictRuinHorizonEvent_iff {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ}
    {T : ℝ} {ω : Ω} :
    ω ∈ strictRuinHorizonEvent u c N U T ↔ ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω < 0 :=
  Iff.rfl

/-- The finite-horizon weak ruin event `E_weak(u, T) = {ω | ∃ t ∈ [0, T], R(t, ω) ≤ 0}`. -/
def weakRuinHorizonEvent {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    Set Ω :=
  {ω | ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω ≤ 0}

/-- Structural unfolding of `ProbabilityTheory.weakRuinHorizonEvent`. -/
theorem weakRuinHorizonEvent_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    weakRuinHorizonEvent u c N U T =
      {ω | ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω ≤ 0} := (rfl)

/-- Membership characterization for `ProbabilityTheory.weakRuinHorizonEvent`. -/
@[simp, grind =]
theorem mem_weakRuinHorizonEvent_iff {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ}
    {T : ℝ} {ω : Ω} :
    ω ∈ weakRuinHorizonEvent u c N U T ↔ ∃ t ∈ Set.Icc 0 T, riskReserve u c N U t ω ≤ 0 :=
  Iff.rfl

/-- The ultimate (infinite-horizon) strict ruin event `E_strict(u) = {ω | ∃ t ≥ 0, R(t, ω) < 0}`. -/
def strictRuinEvent {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t ≥ 0, riskReserve u c N U t ω < 0}

/-- Structural unfolding of `ProbabilityTheory.strictRuinEvent`. -/
theorem strictRuinEvent_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    strictRuinEvent u c N U = {ω | ∃ t ≥ 0, riskReserve u c N U t ω < 0} := (rfl)

/-- Membership characterization for `ProbabilityTheory.strictRuinEvent`. -/
@[simp, grind =]
theorem mem_strictRuinEvent_iff {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ} {ω : Ω} :
    ω ∈ strictRuinEvent u c N U ↔ ∃ t ≥ 0, riskReserve u c N U t ω < 0 := Iff.rfl

/-- The ultimate (infinite-horizon) weak ruin event `E_weak(u) = {ω | ∃ t ≥ 0, R(t, ω) ≤ 0}`. -/
def weakRuinEvent {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t ≥ 0, riskReserve u c N U t ω ≤ 0}

/-- Structural unfolding of `ProbabilityTheory.weakRuinEvent`. -/
theorem weakRuinEvent_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    weakRuinEvent u c N U = {ω | ∃ t ≥ 0, riskReserve u c N U t ω ≤ 0} := (rfl)

/-- Membership characterization for `ProbabilityTheory.weakRuinEvent`. -/
@[simp, grind =]
theorem mem_weakRuinEvent_iff {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ} {ω : Ω} :
    ω ∈ weakRuinEvent u c N U ↔ ∃ t ≥ 0, riskReserve u c N U t ω ≤ 0 := Iff.rfl

/-- Real measure probability `ψ_strict(u, T)` of finite-horizon strict ruin under `P`. -/
def strictRuinHorizonProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) : ℝ :=
  P.real (strictRuinHorizonEvent u c N U T)

/-- Function-level unfolding of `ProbabilityTheory.strictRuinHorizonProb`. -/
theorem strictRuinHorizonProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    strictRuinHorizonProb P u c N U = fun T ↦ P.real (strictRuinHorizonEvent u c N U T) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.strictRuinHorizonProb`. -/
@[simp, grind =]
theorem strictRuinHorizonProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    strictRuinHorizonProb P u c N U T = P.real (strictRuinHorizonEvent u c N U T) := (rfl)

/-- Real measure probability `ψ_weak(u, T)` of finite-horizon weak ruin under `P`. -/
def weakRuinHorizonProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) : ℝ :=
  P.real (weakRuinHorizonEvent u c N U T)

/-- Function-level unfolding of `ProbabilityTheory.weakRuinHorizonProb`. -/
theorem weakRuinHorizonProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    weakRuinHorizonProb P u c N U = fun T ↦ P.real (weakRuinHorizonEvent u c N U T) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.weakRuinHorizonProb`. -/
@[simp, grind =]
theorem weakRuinHorizonProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    weakRuinHorizonProb P u c N U T = P.real (weakRuinHorizonEvent u c N U T) := (rfl)

/-- Real measure probability `ψ(u)` of ultimate strict ruin under `P`. -/
def strictRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ) (N : ℝ → Ω → ℕ)
    (U : ℕ → Ω → ℝ) : ℝ :=
  P.real (strictRuinEvent u c N U)

/-- Evaluation of `ProbabilityTheory.strictRuinProb` as the real measure of the strict ruin
event. -/
@[simp, grind =]
theorem strictRuinProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    strictRuinProb P u c N U = P.real (strictRuinEvent u c N U) := (rfl)

/-- Real measure probability `ψ_weak(u)` of ultimate weak ruin under `P`. -/
def weakRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ) (N : ℝ → Ω → ℕ)
    (U : ℕ → Ω → ℝ) : ℝ :=
  P.real (weakRuinEvent u c N U)

/-- Evaluation of `ProbabilityTheory.weakRuinProb` as the real measure of the weak ruin event. -/
@[simp, grind =]
theorem weakRuinProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c : ℝ)
    (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    weakRuinProb P u c N U = P.real (weakRuinEvent u c N U) := (rfl)

/-- The relative claim-to-premium load ratio `ρ(λ, μ_U, c) = (λ * ∫ x ∂μ_U) / c`. -/
def claimLoadRatio (lam : ℝ) (μU : Measure ℝ) (c : ℝ) : ℝ :=
  (lam * ∫ x, x ∂μU) / c

/-- Function-level unfolding of `ProbabilityTheory.claimLoadRatio`. -/
theorem claimLoadRatio_def (lam : ℝ) (μU : Measure ℝ) :
    claimLoadRatio lam μU = fun c ↦ (lam * ∫ x, x ∂μU) / c := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.claimLoadRatio`. -/
@[simp, grind =]
theorem claimLoadRatio_apply (lam : ℝ) (μU : Measure ℝ) (c : ℝ) :
    claimLoadRatio lam μU c = (lam * ∫ x, x ∂μU) / c := (rfl)

/-- Nonnegativity of `claimLoadRatio lam μU c` whenever `0 ≤ lam`, `0 ≤ c`, and `μU` assigns zero
measure to `(-∞, 0)`. -/
theorem claimLoadRatio_nonneg {lam c : ℝ} {μU : Measure ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hneg : μU (Set.Iio 0) = 0) : 0 ≤ claimLoadRatio lam μU c := by
  rw [claimLoadRatio_apply]
  have h_ae : ∀ᵐ x ∂μU, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ Set.mem_Iio.mpr (not_le.mp hx)) hneg
  exact div_nonneg (mul_nonneg hlam (integral_nonneg_of_ae h_ae)) hc

/-- Counting process `N(t, ω) = sSup {k : ℕ | T_arr k ω ≤ t}` associated with an arrival-epoch
sequence `T_arr : ℕ → Ω → ℝ` (equal to `0` when `{k | T_arr k ω ≤ t}` is unbounded above). -/
def arrivalEpochCount {Ω : Type*} (T_arr : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  sSup {k : ℕ | T_arr k ω ≤ t}

/-- Function-level unfolding of `ProbabilityTheory.arrivalEpochCount`. -/
theorem arrivalEpochCount_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ) :
    arrivalEpochCount T_arr = fun t ω ↦ sSup {k : ℕ | T_arr k ω ≤ t} := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.arrivalEpochCount`. -/
@[simp, grind =]
theorem arrivalEpochCount_apply {Ω : Type*} (T_arr : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    arrivalEpochCount T_arr t ω = sSup {k : ℕ | T_arr k ω ≤ t} := (rfl)

end Definitions

/-! ### Infimum characterizations, arrival-epoch reduction, and zero-reserve weak ruin -/

section ArrivalReduction

/-- Finite-horizon strict ruin is always bounded above by ultimate strict ruin. -/
theorem strictRuinHorizonProb_le_strictRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (T : ℝ) :
    strictRuinHorizonProb P u c N U T ≤ strictRuinProb P u c N U := by
  rw [strictRuinHorizonProb_apply, strictRuinProb_apply]
  exact measureReal_mono fun _ ⟨t, ht, hlt⟩ ↦ ⟨t, ht.1, hlt⟩

/-- For `0 ≤ T`, whenever `{R(t, ω) : t ∈ [0, T]}` is bounded below, `ω` belongs to
`strictRuinHorizonEvent u c N U T` if and only if `sInf ((fun t ↦ R(t, ω)) '' Set.Icc 0 T) < 0`. -/
theorem mem_strictRuinHorizonEvent_iff_sInf_lt_zero {Ω : Type*} {u c T : ℝ} {N : ℝ → Ω → ℕ}
    {U : ℕ → Ω → ℝ} {ω : Ω} (hT : 0 ≤ T)
    (hbdd : BddBelow ((fun t ↦ riskReserve u c N U t ω) '' Set.Icc 0 T)) :
    ω ∈ strictRuinHorizonEvent u c N U T ↔
      sInf ((fun t ↦ riskReserve u c N U t ω) '' Set.Icc 0 T) < 0 := by
  rw [csInf_lt_iff hbdd ((Set.nonempty_Icc.mpr hT).image _), mem_strictRuinHorizonEvent_iff]
  simp only [mem_image, exists_exists_and_eq_and]

/-- Whenever `{R(t, ω) : t ≥ 0}` is bounded below, `ω` belongs to `strictRuinEvent u c N U` if and
only if `sInf ((fun t ↦ R(t, ω)) '' Set.Ici 0) < 0`. -/
theorem mem_strictRuinEvent_iff_sInf_lt_zero {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {U : ℕ → Ω → ℝ} {ω : Ω}
    (hbdd : BddBelow ((fun t ↦ riskReserve u c N U t ω) '' Set.Ici 0)) :
    ω ∈ strictRuinEvent u c N U ↔
      sInf ((fun t ↦ riskReserve u c N U t ω) '' Set.Ici 0) < 0 := by
  rw [csInf_lt_iff hbdd (Set.nonempty_Ici.image _), mem_strictRuinEvent_iff]
  simp only [mem_image, mem_Ici, exists_exists_and_eq_and]

private lemma count_arrival_eq_of_bddAbove {Ω : Type*} {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {t : ℝ} {ω : Ω} (hN : ∀ s, N s ω = sSup {k : ℕ | T_arr k ω ≤ s})
    (h0 : T_arr 0 ω = 0) (ht : 0 ≤ t) (hbdd : BddAbove {k : ℕ | T_arr k ω ≤ t}) :
    T_arr (N t ω) ω ≤ t ∧ N (T_arr (N t ω) ω) ω = N t ω := by
  set n := N t ω
  have hn_def : n = sSup {k : ℕ | T_arr k ω ≤ t} := hN t
  have h0_mem : 0 ∈ {k : ℕ | T_arr k ω ≤ t} := by simp [h0, ht]
  have hn_le : T_arr n ω ≤ t := hn_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
  have hbdd' : BddAbove {k : ℕ | T_arr k ω ≤ T_arr n ω} :=
    hbdd.mono fun _ (hk : T_arr _ ω ≤ T_arr n ω) ↦ hk.trans hn_le
  have hn_mem : n ∈ {k : ℕ | T_arr k ω ≤ T_arr n ω} := Set.mem_ofPred_eq.mpr le_rfl
  rw [hN (T_arr n ω)]
  refine ⟨hn_le, le_antisymm ?_ (le_csSup hbdd' hn_mem)⟩
  exact csSup_le ⟨n, hn_mem⟩ fun k (hk : T_arr k ω ≤ T_arr n ω) ↦
    hn_def ▸ le_csSup hbdd (hk.trans hn_le)

/-- Pathwise arrival-epoch bounding lemma: if `N` counts arrivals of `T_arr` starting at `0`,
`0 ≤ c`, `0 ≤ t`, and either `{k | T_arr k ω ≤ t}` is bounded above or `U` is nonnegative, some
arrival epoch `T_arr n ω ≤ t` achieves a risk reserve at most `R(t, ω)`. -/
theorem exists_arrival_le_riskReserve {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hN : ∀ s, N s ω = sSup {k : ℕ | T_arr k ω ≤ s}) (h0 : T_arr 0 ω = 0) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (h_case : BddAbove {k : ℕ | T_arr k ω ≤ t} ∨ ∀ i, 0 ≤ U i ω) :
    ∃ n : ℕ, T_arr n ω ≤ t ∧ riskReserve u c N U (T_arr n ω) ω ≤ riskReserve u c N U t ω := by
  by_cases hbdd : BddAbove {k : ℕ | T_arr k ω ≤ t}
  · obtain ⟨hn_le, hN_eq⟩ := count_arrival_eq_of_bddAbove hN h0 ht hbdd
    refine ⟨N t ω, hn_le, ?_⟩
    simp only [riskReserve_apply, hN_eq]
    nlinarith
  · rcases h_case with h_abs | hU
    · exact (hbdd h_abs).elim
    · refine ⟨0, by simp [h0, ht], ?_⟩
      have hN_t : N t ω = 0 := by rw [hN t, csSup_of_not_bddAbove hbdd, sSup_empty, bot_eq_zero]
      rw [h0, riskReserve_apply, riskReserve_apply, hN_t, Finset.range_zero, Finset.sum_empty]
      have h_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (N 0 ω)) ↦ hU i
      nlinarith

private lemma bddAbove_or_nonneg_of_reg {Ω : Type*} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (t : ℝ) (ω : Ω)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    BddAbove {k : ℕ | T_arr k ω ≤ t} ∨ ∀ i, 0 ≤ U i ω :=
  h_reg.imp
    (fun h_unb ↦ by
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp (h_unb ω) (t + 1)).exists_forall_of_atTop
      exact ⟨K, fun k (hk : T_arr k ω ≤ t) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩)
    (fun hU i ↦ hU i ω)

private lemma ruin_arrival_iff {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω))
    {P_pred : ℝ → Prop} (hP_anti : ∀ ⦃a b⦄, a ≤ b → P_pred b → P_pred a) (ω : Ω) :
    (∃ t ≥ 0, P_pred (riskReserve u c N U t ω)) ↔
      ∃ n : ℕ, P_pred (riskReserve u c N U (T_arr n ω) ω) := by
  have hm : Monotone (fun k ↦ T_arr k ω) := monotone_nat_of_le_succ fun k ↦ hmono k ω
  refine ⟨fun ⟨t, ht, hp⟩ ↦ ?_, fun ⟨n, hp⟩ ↦ ⟨T_arr n ω, h0 ω ▸ hm (Nat.zero_le n), hp⟩⟩
  obtain ⟨n, _, hle⟩ := exists_arrival_le_riskReserve (fun s ↦ hN s ω) (h0 ω) hc ht
    (bddAbove_or_nonneg_of_reg t ω h_reg)
  exact ⟨n, hP_anti hle hp⟩

private lemma horizon_ruin_arrival_iff {Ω : Type*} {u c T : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω))
    {P_pred : ℝ → Prop} (hP_anti : ∀ ⦃a b⦄, a ≤ b → P_pred b → P_pred a) (ω : Ω) :
    (∃ t ∈ Set.Icc 0 T, P_pred (riskReserve u c N U t ω)) ↔
      ∃ n : ℕ, T_arr n ω ≤ T ∧ P_pred (riskReserve u c N U (T_arr n ω) ω) := by
  have hm : Monotone (fun k ↦ T_arr k ω) := monotone_nat_of_le_succ fun k ↦ hmono k ω
  refine ⟨fun ⟨t, ⟨ht0, htT⟩, hp⟩ ↦ ?_,
    fun ⟨n, hnT, hp⟩ ↦ ⟨T_arr n ω, ⟨h0 ω ▸ hm (Nat.zero_le n), hnT⟩, hp⟩⟩
  obtain ⟨n, hn_le, hle⟩ := exists_arrival_le_riskReserve (fun s ↦ hN s ω) (h0 ω) hc ht0
    (bddAbove_or_nonneg_of_reg t ω h_reg)
  exact ⟨n, hn_le.trans htT, hP_anti hle hp⟩

/-- Arrival-epoch reduction of ultimate strict ruin: when `N(t, ω) = sSup {k | T_arr k ω ≤ t}` for
a nondecreasing sequence starting at `0`, `0 ≤ c`, and either `T_arr k ω → +∞` everywhere or
`U i ω ≥ 0` everywhere, `strictRuinEvent u c N U` equals `⋃ n, {ω | R(T_arr n ω, ω) < 0}`. -/
theorem strictRuinEvent_eq_iUnion_arrival {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    strictRuinEvent u c N U = ⋃ n : ℕ, {ω | riskReserve u c N U (T_arr n ω) ω < 0} := by
  ext ω
  simp only [mem_strictRuinEvent_iff, mem_iUnion, mem_ofPred_eq]
  exact ruin_arrival_iff (P_pred := (· < 0)) hN h0 hmono hc h_reg
    (fun _ _ h1 h2 ↦ h1.trans_lt h2) ω

/-- Arrival-epoch reduction of ultimate weak ruin under the hypotheses of
`strictRuinEvent_eq_iUnion_arrival`. -/
theorem weakRuinEvent_eq_iUnion_arrival {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    weakRuinEvent u c N U = ⋃ n : ℕ, {ω | riskReserve u c N U (T_arr n ω) ω ≤ 0} := by
  ext ω
  simp only [mem_weakRuinEvent_iff, mem_iUnion, mem_ofPred_eq]
  exact ruin_arrival_iff (P_pred := (· ≤ 0)) hN h0 hmono hc h_reg (fun _ _ h1 h2 ↦ h1.trans h2) ω

/-- Arrival-epoch reduction of finite-horizon strict ruin on `[0, T]` under the hypotheses of
`strictRuinEvent_eq_iUnion_arrival`. -/
theorem strictRuinHorizonEvent_eq_iUnion_arrival {Ω : Type*} {u c T : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    strictRuinHorizonEvent u c N U T =
      ⋃ n : ℕ, {ω | T_arr n ω ≤ T ∧ riskReserve u c N U (T_arr n ω) ω < 0} := by
  ext ω
  simp only [mem_strictRuinHorizonEvent_iff, mem_iUnion, mem_ofPred_eq]
  exact horizon_ruin_arrival_iff (P_pred := (· < 0)) hN h0 hmono hc h_reg
    (fun _ _ h1 h2 ↦ h1.trans_lt h2) ω

/-- Arrival-epoch reduction of finite-horizon weak ruin on `[0, T]` under the hypotheses of
`strictRuinEvent_eq_iUnion_arrival`. -/
theorem weakRuinHorizonEvent_eq_iUnion_arrival {Ω : Type*} {u c T : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    weakRuinHorizonEvent u c N U T =
      ⋃ n : ℕ, {ω | T_arr n ω ≤ T ∧ riskReserve u c N U (T_arr n ω) ω ≤ 0} := by
  ext ω
  simp only [mem_weakRuinHorizonEvent_iff, mem_iUnion, mem_ofPred_eq]
  exact horizon_ruin_arrival_iff (P_pred := (· ≤ 0)) hN h0 hmono hc h_reg
    (fun _ _ h1 h2 ↦ h1.trans h2) ω

private lemma measurable_count_comp {Ω : Type*} [MeasurableSpace Ω] {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {s : Ω → ℝ} (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hs_meas : Measurable s) (hs_nn : ∀ ω, 0 ≤ s ω) :
    Measurable fun ω ↦ N (s ω) ω := by
  let N_s : Ω → ℕ := fun ω ↦ N (s ω) ω
  have h_succ_meas : ∀ m : ℕ, MeasurableSet (N_s ⁻¹' {m + 1}) := fun m ↦ by
    have h_eq : N_s ⁻¹' {m + 1} = {ω | T_arr (m + 1) ω ≤ s ω ∧ s ω < T_arr (m + 2) ω} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, N_s, hN (s ω) ω]
      have hm : Monotone (fun k ↦ T_arr k ω) := monotone_nat_of_le_succ fun k ↦ hmono k ω
      have h0_mem : 0 ∈ {k : ℕ | T_arr k ω ≤ s ω} := by simp [h0 ω, hs_nn ω]
      refine ⟨fun h_sup ↦ ?_, fun ⟨h_le, h_lt⟩ ↦ ?_⟩
      · have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ s ω} := by
          by_contra h_nb
          rw [csSup_of_not_bddAbove h_nb] at h_sup
          simp at h_sup
        refine ⟨h_sup ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, ?_⟩
        by_contra! h_le
        have := le_csSup hbdd h_le
        omega
      · have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ s ω} := ⟨m + 1, fun k (hk : T_arr k ω ≤ s ω) ↦ by
          by_contra! hgt
          linarith [hm (show m + 2 ≤ k by omega)]⟩
        exact le_antisymm
          (csSup_le ⟨0, h0_mem⟩ fun k (hk : T_arr k ω ≤ s ω) ↦ by
            by_contra! hgt
            linarith [hm (show m + 2 ≤ k by omega)])
          (le_csSup hbdd h_le)
    rw [h_eq]
    exact (measurableSet_le (hT_meas (m + 1)) hs_meas).inter
      (measurableSet_lt hs_meas (hT_meas (m + 2)))
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
      have h0_set : N_s ⁻¹' {0} = (⋃ m : ℕ, N_s ⁻¹' {m + 1})ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        cases N_s ω <;> simp
      rw [h0_set]
      exact (MeasurableSet.iUnion h_succ_meas).compl
  | succ m => exact h_succ_meas m

private lemma measurable_riskReserve_arrival {Ω : Type*} [MeasurableSpace Ω] (u c : ℝ)
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hU_meas : ∀ i, Measurable (U i)) (n : ℕ) :
    Measurable fun ω ↦ riskReserve u c N U (T_arr n ω) ω := by
  have hn_nn : ∀ ω, 0 ≤ T_arr n ω := fun ω ↦
    h0 ω ▸ monotone_nat_of_le_succ (fun k ↦ hmono k ω) (Nat.zero_le n)
  let M : Ω → ℕ := fun ω ↦ N (T_arr n ω) ω
  have hM_meas : Measurable M := measurable_count_comp hN h0 hmono hT_meas (hT_meas n) hn_nn
  have h_sum_meas : Measurable fun ω ↦ ∑ i ∈ Finset.range (M ω), U i ω :=
    (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ ∑ i ∈ Finset.range p.1, U i p.2)
      fun m ↦ Finset.measurable_sum (Finset.range m) fun i _ ↦ hU_meas i).comp
      (hM_meas.prodMk measurable_id)
  exact (measurable_const.add ((hT_meas n).const_mul c)).sub h_sum_meas

/-- Measurability of `strictRuinEvent u c N U` whenever `N` is the arrival-epoch counting process of
measurable nondecreasing `T_arr` starting at `0`, `U` is coordinatewise measurable, `0 ≤ c`, and
either `T_arr` diverges pathwise or `U` is pathwise nonnegative. -/
theorem measurableSet_strictRuinEvent {Ω : Type*} [MeasurableSpace Ω] {u c : ℝ}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hU_meas : ∀ i, Measurable (U i)) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    MeasurableSet (strictRuinEvent u c N U) := by
  rw [strictRuinEvent_eq_iUnion_arrival hN h0 hmono hc h_reg]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_lt
    (measurable_riskReserve_arrival u c hN h0 hmono hT_meas hU_meas n) measurable_const

/-- Measurability of `weakRuinEvent u c N U` under the hypotheses of
`measurableSet_strictRuinEvent`. -/
theorem measurableSet_weakRuinEvent {Ω : Type*} [MeasurableSpace Ω] {u c : ℝ}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hU_meas : ∀ i, Measurable (U i)) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    MeasurableSet (weakRuinEvent u c N U) := by
  rw [weakRuinEvent_eq_iUnion_arrival hN h0 hmono hc h_reg]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_le
    (measurable_riskReserve_arrival u c hN h0 hmono hT_meas hU_meas n) measurable_const

/-- Measurability of `strictRuinHorizonEvent u c N U T` under the hypotheses of
`measurableSet_strictRuinEvent`. -/
theorem measurableSet_strictRuinHorizonEvent {Ω : Type*} [MeasurableSpace Ω] {u c T : ℝ}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hU_meas : ∀ i, Measurable (U i)) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    MeasurableSet (strictRuinHorizonEvent u c N U T) := by
  rw [strictRuinHorizonEvent_eq_iUnion_arrival hN h0 hmono hc h_reg]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_le (hT_meas n) measurable_const).inter
    (measurableSet_lt (measurable_riskReserve_arrival u c hN h0 hmono hT_meas hU_meas n)
      measurable_const)

/-- Measurability of `weakRuinHorizonEvent u c N U T` under the hypotheses of
`measurableSet_strictRuinEvent`. -/
theorem measurableSet_weakRuinHorizonEvent {Ω : Type*} [MeasurableSpace Ω] {u c T : ℝ}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (h0 : ∀ ω, T_arr 0 ω = 0) (hmono : ∀ k ω, T_arr k ω ≤ T_arr (k + 1) ω)
    (hT_meas : ∀ k, Measurable (T_arr k)) (hU_meas : ∀ i, Measurable (U i)) (hc : 0 ≤ c)
    (h_reg : (∀ ω, Tendsto (fun k ↦ T_arr k ω) atTop atTop) ∨ (∀ i ω, 0 ≤ U i ω)) :
    MeasurableSet (weakRuinHorizonEvent u c N U T) := by
  rw [weakRuinHorizonEvent_eq_iUnion_arrival hN h0 hmono hc h_reg]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_le (hT_meas n) measurable_const).inter
    (measurableSet_le (measurable_riskReserve_arrival u c hN h0 hmono hT_meas hU_meas n)
      measurable_const)

/-- On any probability space `(Ω, P)`, if `N 0 ω = 0` almost surely, then at initial reserve
`u = 0` one has `weakRuinHorizonProb P 0 c N U T = 1` for every `0 ≤ T`. -/
theorem weakRuinHorizonProb_zero_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c T : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ} (hT : 0 ≤ T)
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) :
    weakRuinHorizonProb P 0 c N U T = 1 := by
  have h_ae : weakRuinHorizonEvent 0 c N U T ∈ ae P :=
    hN0.mono fun _ hω ↦ ⟨0, ⟨le_rfl, hT⟩, by simp [hω]⟩
  rw [weakRuinHorizonProb_apply, measureReal_congr (ae_eq_univ.mpr (mem_ae_iff.mp h_ae)),
    probReal_univ]

/-- On any probability space `(Ω, P)`, if `N 0 ω = 0` almost surely, then at initial reserve
`u = 0` one has `weakRuinProb P 0 c N U = 1`. -/
theorem weakRuinProb_zero_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} {N : ℝ → Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) :
    weakRuinProb P 0 c N U = 1 := by
  have h_ae : weakRuinEvent 0 c N U ∈ ae P :=
    hN0.mono fun _ hω ↦ ⟨0, le_rfl, by simp [hω]⟩
  rw [weakRuinProb_apply, measureReal_congr (ae_eq_univ.mpr (mem_ae_iff.mp h_ae)), probReal_univ]

end ArrivalReduction

/-! ### Canonical step-product survival process and one-step conditioning -/

section StepProductBridge

/-- Canonical countable product law `((expMeasure lam).prod μU)^ℕ` of independent exponential
inter-arrival times and claim sizes. -/
def ruinStepMeasure (lam : ℝ) (μU : Measure ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μU

/-- Unfolding of `ProbabilityTheory.ruinStepMeasure`. -/
theorem ruinStepMeasure_def (lam : ℝ) (μU : Measure ℝ) :
    ruinStepMeasure lam μU = Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μU := (rfl)

/-- When `0 < lam` and `μU` is a probability measure, `ruinStepMeasure lam μU` is a probability
measure. -/
theorem isProbabilityMeasure_ruinStepMeasure {lam : ℝ} (hlam : 0 < lam) (μU : Measure ℝ)
    [IsProbabilityMeasure μU] : IsProbabilityMeasure (ruinStepMeasure lam μU) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [ruinStepMeasure_def]
  infer_instance

/-- Partial sum `∑_{i < n} (z_i.2 - c * z_i.1)` of net claim-minus-premium increments on the
canonical step space `ℕ → ℝ × ℝ`. -/
def ruinStepWalk (c : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((z i).2 - c * (z i).1)

/-- Function-level unfolding of `ProbabilityTheory.ruinStepWalk`. -/
theorem ruinStepWalk_def (c : ℝ) :
    ruinStepWalk c = fun z n ↦ ∑ i ∈ Finset.range n, ((z i).2 - c * (z i).1) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.ruinStepWalk`. -/
@[simp, grind =]
theorem ruinStepWalk_apply (c : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) :
    ruinStepWalk c z n = ∑ i ∈ Finset.range n, ((z i).2 - c * (z i).1) := (rfl)

@[fun_prop]
private lemma measurable_ruinStepWalk (c : ℝ) (n : ℕ) :
    Measurable fun z : ℕ → ℝ × ℝ ↦ ruinStepWalk c z n := by
  rw [ruinStepWalk_def]
  fun_prop

/-- Event `{z | ∀ n : ℕ, ruinStepWalk c z n ≤ v}` of infinite-horizon survival on the canonical
step space at initial reserve `v`. -/
def ruinStepSurvSet (c v : ℝ) : Set (ℕ → ℝ × ℝ) :=
  {z | ∀ n : ℕ, ruinStepWalk c z n ≤ v}

/-- Structural unfolding of `ProbabilityTheory.ruinStepSurvSet`. -/
theorem ruinStepSurvSet_def (c v : ℝ) :
    ruinStepSurvSet c v = {z | ∀ n : ℕ, ruinStepWalk c z n ≤ v} := (rfl)

/-- Membership characterization for `ProbabilityTheory.ruinStepSurvSet`. -/
@[simp, grind =]
theorem mem_ruinStepSurvSet_iff {c v : ℝ} {z : ℕ → ℝ × ℝ} :
    z ∈ ruinStepSurvSet c v ↔ ∀ n : ℕ, ruinStepWalk c z n ≤ v := Iff.rfl

/-- Survival probability `(ruinStepMeasure lam μU).real (ruinStepSurvSet c v)` on the canonical
step product space. -/
def ruinStepSurv (lam : ℝ) (μU : Measure ℝ) (c v : ℝ) : ℝ :=
  (ruinStepMeasure lam μU).real (ruinStepSurvSet c v)

/-- Function-level unfolding of `ProbabilityTheory.ruinStepSurv`. -/
theorem ruinStepSurv_def (lam : ℝ) (μU : Measure ℝ) (c : ℝ) :
    ruinStepSurv lam μU c = fun v ↦ (ruinStepMeasure lam μU).real (ruinStepSurvSet c v) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.ruinStepSurv`. -/
@[simp, grind =]
theorem ruinStepSurv_apply (lam : ℝ) (μU : Measure ℝ) (c v : ℝ) :
    ruinStepSurv lam μU c v = (ruinStepMeasure lam μU).real (ruinStepSurvSet c v) := (rfl)

/-- Measurability of the survival event `ruinStepSurvSet c v`. -/
theorem measurableSet_ruinStepSurvSet (c v : ℝ) : MeasurableSet (ruinStepSurvSet c v) := by
  have h_eq : ruinStepSurvSet c v = ⋂ n : ℕ, {z | ruinStepWalk c z n ≤ v} := by
    ext z
    simp
  rw [h_eq]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le (measurable_ruinStepWalk c n) measurable_const

/-- For negative reserve `v < 0`, the canonical step survival probability vanishes. -/
theorem ruinStepSurv_of_neg (lam : ℝ) (μU : Measure ℝ) (c : ℝ) {v : ℝ} (hv : v < 0) :
    ruinStepSurv lam μU c v = 0 := by
  have h_empty : ruinStepSurvSet c v = ∅ := by
    ext z
    simp only [mem_ruinStepSurvSet_iff, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, by simp [hv]⟩
  simp [h_empty]

/-- Monotonicity of `v ↦ ruinStepSurv lam μU c v` when `0 < lam` and `μU` is a probability
measure. -/
theorem monotone_ruinStepSurv (lam : ℝ) (μU : Measure ℝ) [IsProbabilityMeasure μU]
    (hlam : 0 < lam) (c : ℝ) : Monotone (ruinStepSurv lam μU c) := by
  let _ := isProbabilityMeasure_ruinStepMeasure hlam μU
  exact fun _ _ h12 ↦ measureReal_mono fun _ hz n ↦ (hz n).trans h12

/-- Two-sided probability bounds `0 ≤ ruinStepSurv lam μU c v ≤ 1` when `0 < lam`. -/
theorem ruinStepSurv_bounds {lam : ℝ} (hlam : 0 < lam) (μU : Measure ℝ)
    [IsProbabilityMeasure μU] (c v : ℝ) :
    0 ≤ ruinStepSurv lam μU c v ∧ ruinStepSurv lam μU c v ≤ 1 := by
  let _ := isProbabilityMeasure_ruinStepMeasure hlam μU
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private def consSeq {α : Type*} (p : α × (ℕ → α)) (n : ℕ) : α :=
  if n = 0 then p.1 else p.2 (n - 1)

@[fun_prop]
private lemma measurable_consSeq {α : Type*} [MeasurableSpace α] : Measurable (consSeq (α := α)) :=
  measurable_pi_iff.mpr fun n ↦ by
    dsimp only [consSeq]
    split_ifs
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma infinitePi_map_consSeq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map consSeq =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have h_pre : consSeq ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((s' : Set ℕ).pi fun k ↦ t (k + 1)) := by
    ext ⟨y, x⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s', Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial], fun k hk ↦ h (k + 1) hk⟩,
      fun ⟨h0, hs'⟩ n hn ↦ ?_⟩
    cases n with
    | zero => split_ifs at h0; exact h0
    | succ k => simpa [consSeq] using hs' k hn
  have ht' : ∀ k ∈ s', MeasurableSet (t (k + 1)) := fun k hk ↦
    ht (k + 1) ((Finset.mem_preimage (f := Nat.succ)).mp hk)
  rw [Measure.map_apply measurable_consSeq (.pi s.countable_toSet ht), h_pre,
    Measure.prod_prod, Measure.infinitePi_pi _ ht']
  by_cases h0 : 0 ∈ s
  · have hs_eq : s = insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext n; cases n <;> simp [s', h0]
    rw [ite_eq_left h0]
    conv_rhs => rw [hs_eq, Finset.prod_insert (by simp), Finset.prod_map]
    rfl
  · have hs_eq : s = s'.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n; cases n <;> simp [s', h0]
    rw [ite_eq_right h0, measure_univ, one_mul]
    conv_rhs => rw [hs_eq, Finset.prod_map]
    rfl

/-- Pushforward of an arbitrary indexed product of product probability measures under
`MeasurableEquiv.arrowProdEquivProdArrow` splits into the product of the indexed products. -/
theorem infinitePi_prod_map_arrowProdEquivProdArrow
    {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
        (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi (fun i ↦ (μ i).prod (ν i)) fun s t ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet ht)]
    let Φ : ((ι → α) × (ι → β)) → ((i : s) → α × β) := fun p i ↦ (p.1 i, p.2 i)
    have hΦ : Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map (Finset.restrict s) (Finset.restrict s) := by
      ext p i <;> rfl
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) := by
      ext p
      simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [hΦ, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s
        (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq
    rw [hpre, ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i i.property), hmap,
      Measure.pi_pi]
    exact s.prod_coe_sort (fun i ↦ ((μ i).prod (ν i)) (t i))
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
  simp

/-- Under i.i.d. `expMeasure lam` (`0 < lam`) inter-arrival increments starting from `T_arr 0 = 0`,
almost surely all increments are strictly positive and `T_arr k → +∞`. -/
theorem ae_tendsto_arrival_atTop_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr : ℕ → Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧
      Tendsto (fun k ↦ T_arr k ω) atTop atTop := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let ΔT : ℕ → Ω → ℝ := fun k ω ↦ T_arr (k + 1) ω - T_arr k ω
  have hpos_all : ∀ᵐ ω ∂P, ∀ k, 0 < ΔT k ω :=
    eventually_countable_forall.mpr fun k ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hΔ_law k)
  have hint_exp : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
  have hint0 : Integrable (ΔT 0) P := (hΔ_law 0).integrable_fun_comp hint_exp
  have hident : ∀ k, IdentDistrib (ΔT k) (ΔT 0) P P := fun k ↦ (hΔ_law k).identDistrib (hΔ_law 0)
  have hmean : ∫ ω, ΔT 0 ω ∂P = lam⁻¹ :=
    (hΔ_law 0).integral_eq.trans (TauCeti.Probability.integral_id_expMeasure hlam)
  have hsl := strong_law_ae_real ΔT hint0 (fun i j hij ↦ hΔ_indep.indepFun hij) hident
  rw [hmean] at hsl
  filter_upwards [hpos_all, hsl] with ω hpos hlim
  refine ⟨hpos, ?_⟩
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, ΔT i ω = T_arr n ω := by
    intro n
    induction n with
    | zero => simp [h0 ω]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [ΔT]
        ring
  simp_rw [hsum] at hlim
  exact (hlim.pos_mul_atTop (inv_pos.mpr hlam) tendsto_natCast_atTop_atTop).congr'
    (by filter_upwards [eventually_ne_atTop 0] with n hn
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))

/-- Joint pushforward of independent `expMeasure lam` inter-arrivals and `μU` claims equals
`ruinStepMeasure lam μU`. -/
theorem map_pairSeq_eq_ruinStepMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {lam : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P) :
    Measurable (fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)) ∧
      P.map (fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)) = ruinStepMeasure lam μU := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hτ : Measurable fun ω k ↦ T_arr (k + 1) ω - T_arr k ω :=
    measurable_pi_iff.mpr fun k ↦ (hT_meas (k + 1)).sub (hT_meas k)
  have hξ : Measurable fun ω i ↦ U i ω := measurable_pi_iff.mpr hU_meas
  have hΦ : Measurable fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω) :=
    measurable_pi_iff.mpr fun k ↦ ((hT_meas (k + 1)).sub (hT_meas k)).prodMk (hU_meas k)
  refine ⟨hΦ, (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ℕ).map_measurableEquiv_injective ?_⟩
  rw [ruinStepMeasure_def,
    Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ℕ).measurable hΦ,
    infinitePi_prod_map_arrowProdEquivProdArrow]
  have h_comp : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ℕ) ∘
      (fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)) =
      fun ω ↦ (fun k ↦ T_arr (k + 1) ω - T_arr k ω, fun i ↦ U i ω) := rfl
  rw [h_comp, h_indep.map_prod_eq_prod_map_map hτ.aemeasurable hξ.aemeasurable,
    (hΔ_indep.hasLaw_infinitePi hΔ_law hτ.aemeasurable).map_eq,
    (hU_indep.hasLaw_infinitePi hU_law hξ.aemeasurable).map_eq]

/-- Almost sure identification of `riskReserve` at arrival epochs `T_arr n` with
`u - ruinStepWalk c` along `(ΔT, U)`. -/
theorem ae_arrival_ruinStepWalk_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {lam : ℝ}
    (u c : ℝ) (hlam : 0 < lam) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) :
    ∀ᵐ ω ∂P, StrictMono (fun k ↦ T_arr k ω) ∧ Tendsto (fun k ↦ T_arr k ω) atTop atTop ∧
      ∀ n : ℕ, riskReserve u c N U (T_arr n ω) ω =
        u - ruinStepWalk c (fun k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)) n := by
  filter_upwards [ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law] with ω ⟨h_pos, h_unb⟩
  have h_strict : StrictMono (fun k ↦ T_arr k ω) := strictMono_nat_of_lt_succ fun k ↦ by
    linarith [h_pos k]
  have h_sum_T : ∀ n : ℕ, T_arr n ω = ∑ i ∈ Finset.range n, (T_arr (i + 1) ω - T_arr i ω) := by
    intro n
    induction n with
    | zero => simp [h0 ω]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hN_arr : ∀ n : ℕ, N (T_arr n ω) ω = n := fun n ↦ by
    rw [hN (T_arr n ω) ω]
    have h_set : {k : ℕ | T_arr k ω ≤ T_arr n ω} = {k : ℕ | k ≤ n} := by
      ext k; simp [h_strict.le_iff_le]
    rw [h_set]
    exact le_antisymm (csSup_le ⟨0, Nat.zero_le n⟩ fun k hk ↦ hk)
      (le_csSup ⟨n, fun k hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
  refine ⟨h_strict, h_unb, fun n ↦ ?_⟩
  rw [riskReserve_apply, hN_arr n, h_sum_T n, ruinStepWalk_apply, Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

/-- Distributional identification `1 - strictRuinProb P u c N U = ruinStepSurv lam μU c u` for
Poisson arrivals of rate `lam > 0` and i.i.d. claims of law `μU` with `0 ≤ c`. -/
theorem one_sub_strictRuinProb_eq_ruinStepSurv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {lam c : ℝ} (u : ℝ) {μU : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P)
    (hc : 0 ≤ c) :
    1 - strictRuinProb P u c N U = ruinStepSurv lam μU c u := by
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hU_meas hU_indep hU_law h_indep
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, U k ω)
  have h_ae : strictRuinEvent u c N U =ᵐ[P] (Φ ⁻¹' ruinStepSurvSet c u)ᶜ := by
    filter_upwards [ae_arrival_ruinStepWalk_eq (U := U) u c hlam h0 hΔ_indep hΔ_law hN] with ω
      ⟨h_strict, h_unb, hR_arr⟩
    simp only [mem_strictRuinEvent_iff, mem_compl_iff, mem_preimage,
      mem_ruinStepSurvSet_iff, not_forall, not_le]
    refine ⟨fun ⟨t, ht, hlt⟩ ↦ ?_, fun ⟨n, hn⟩ ↦
      ⟨T_arr n ω, h0 ω ▸ h_strict.monotone (Nat.zero_le n), by linarith [hR_arr n]⟩⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp h_unb (t + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ t} :=
      ⟨K, fun k (hk : T_arr k ω ≤ t) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
    obtain ⟨n, _, hle⟩ := exists_arrival_le_riskReserve (fun s ↦ hN s ω) (h0 ω) hc ht (Or.inl hbdd)
    exact ⟨n, by linarith [hR_arr n]⟩
  have hM_meas : MeasurableSet (Φ ⁻¹' ruinStepSurvSet c u) :=
    (measurableSet_ruinStepSurvSet c u).preimage hΦ_meas
  rw [strictRuinProb_apply, measureReal_congr h_ae, probReal_compl_eq_one_sub hM_meas,
    sub_sub_cancel, ruinStepSurv_apply, measureReal_def, measureReal_def,
    ← Measure.map_apply hΦ_meas (measurableSet_ruinStepSurvSet c u), hΦ_map]

/-- One-step conditioning identity for `ruinStepSurv lam μU c u` (`0 < lam`, `0 < c`, `0 ≤ u`)
obtained by integrating out the first exponential inter-arrival time and first claim size. -/
theorem ruinStepSurv_one_step {lam c u : ℝ} {μU : Measure ℝ} [IsProbabilityMeasure μU]
    (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u) :
    ruinStepSurv lam μU c u =
      (lam / c) * Real.exp ((lam / c) * u) *
        ∫ v in Set.Ioi u, Real.exp (-(lam / c) * v) *
          (∫ y, ruinStepSurv lam μU c (v - y) ∂μU) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_ruinStepMeasure hlam μU
  let μ_step := (expMeasure lam).prod μU
  have h_cons_map : (μ_step.prod (ruinStepMeasure lam μU)).map consSeq = ruinStepMeasure lam μU :=
    infinitePi_map_consSeq μ_step
  have h_pre : (consSeq (α := ℝ × ℝ)) ⁻¹' ruinStepSurvSet c u =
      {q | q.2 ∈ ruinStepSurvSet c (u + c * q.1.1 - q.1.2)} := by
    ext ⟨⟨t, y⟩, z'⟩
    simp only [mem_preimage, mem_ruinStepSurvSet_iff, mem_ofPred_eq]
    refine ⟨fun h m ↦ ?_, fun h n ↦ ?_⟩
    · have hm1 := h (m + 1)
      simp only [ruinStepWalk_apply, Finset.sum_range_succ', consSeq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hm1 ⊢
      linarith [hm1]
    · cases n with
      | zero => simp [hu]
      | succ m =>
          have hm := h m
          simp only [ruinStepWalk_apply, Finset.sum_range_succ', consSeq, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hm ⊢
          linarith [hm]
  let g : ℝ → ℝ := fun v ↦ ∫ y, ruinStepSurv lam μU c (v - y) ∂μU
  have hφ_meas : Measurable (ruinStepSurv lam μU c) :=
    (monotone_ruinStepSurv lam μU hlam c).measurable
  have h_step_int : Integrable (fun p : ℝ × ℝ ↦ ruinStepSurv lam μU c (u + c * p.1 - p.2))
      μ_step :=
    (integrable_const (1 : ℝ)).mono' ((hφ_meas.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        have hb := ruinStepSurv_bounds hlam μU c (u + c * p.1 - p.2)
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have h_step_eq : ruinStepSurv lam μU c u = ∫ t, g (u + c * t) ∂expMeasure lam := by
    have h_mset : MeasurableSet ((consSeq (α := ℝ × ℝ)) ⁻¹' ruinStepSurvSet c u) :=
      (measurableSet_ruinStepSurvSet c u).preimage measurable_consSeq
    rw [ruinStepSurv_apply, ← h_cons_map, measureReal_def,
      Measure.map_apply measurable_consSeq (measurableSet_ruinStepSurvSet c u),
      Measure.prod_apply h_mset]
    have h_slice : ∀ p : ℝ × ℝ,
        ruinStepMeasure lam μU (Prod.mk p ⁻¹' (consSeq ⁻¹' ruinStepSurvSet c u)) =
          ENNReal.ofReal (ruinStepSurv lam μU c (u + c * p.1 - p.2)) := fun p ↦ by
      have h_eq_p : Prod.mk p ⁻¹' (consSeq ⁻¹' ruinStepSurvSet c u) =
          ruinStepSurvSet c (u + c * p.1 - p.2) := by ext z; simp [h_pre]
      rw [h_eq_p, ruinStepSurv_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [h_slice]
    rw [← ofReal_integral_eq_lintegral_ofReal h_step_int
      (ae_of_all _ fun p : ℝ × ℝ ↦ (ruinStepSurv_bounds hlam μU c (u + c * p.1 - p.2)).1),
      ENNReal.toReal_ofReal (integral_nonneg fun p : ℝ × ℝ ↦
        (ruinStepSurv_bounds hlam μU c (u + c * p.1 - p.2)).1)]
    exact integral_prod _ h_step_int
  rw [h_step_eq, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  simp_rw [smul_eq_mul]
  let F1 : ℝ → ℝ := fun w ↦ lam * Real.exp (-(lam / c * w)) * g (u + w)
  have h_congr : EqOn (fun t ↦ lam * Real.exp (-(lam * t)) * g (u + c * t))
      (fun t ↦ F1 (c * t)) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only [F1]
    rw [show -(lam * t) = -(lam / c * (c * t)) by field_simp [hc.ne']]
  rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_comp_mul_left_Ioi F1 0 hc,
    mul_zero, smul_eq_mul]
  have h_pull : EqOn F1 (fun w ↦ lam * Real.exp ((lam / c) * u) *
      (Real.exp (-(lam / c) * (w + u)) * g (w + u))) (Set.Ioi 0) := fun w _ ↦ by
    dsimp only [F1]
    have hexp : Real.exp (-(lam / c * w)) =
        Real.exp ((lam / c) * u) * Real.exp (-(lam / c) * (w + u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_comm u w, hexp]; ring
  have h_shift_Ioi : (∫ w in Set.Ioi (0 : ℝ), Real.exp (-(lam / c) * (w + u)) * g (w + u)) =
      ∫ v in Set.Ioi u, Real.exp (-(lam / c) * v) * g v := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (fun v : ℝ ↦ (Set.Ioi u).indicator (fun x ↦ Real.exp (-(lam / c) * x) * g x) v) u]
    congr 1; ext w
    simp [Set.indicator]
  rw [setIntegral_congr_fun measurableSet_Ioi h_pull, integral_const_mul, h_shift_Ioi]
  ring

end StepProductBridge

end ProbabilityTheory

end
