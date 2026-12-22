module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.StripTransform

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Downward Strip Induction for the Canonical Record-Value Process

This module proves the downward strip induction (`lintegral_firstExceedTime_prod_Ioc_canonical`)
computing the joint Laplace–PGF transform of `firstExceedTime (a 0)` and the record-value counts
across any strictly increasing grid `a 0 < a 1 < ⋯ < a d` for a canonical planar Poisson random
measure `N` with intensity `dt ⊗ e^{-z} dz` on `(0, ∞) × ℝ`.

## Main declarations

- `ProbabilityTheory.lintegral_expNeg_mul_poissonMeasure`,
  `ProbabilityTheory.EReal_exp_neg_natCast_pow`,
  `ProbabilityTheory.recordValueMeasureLoc_Ioc_ae_natCast`: auxiliary integer-valuedness and
  Laplace-moment lemmas for canonical record-value counts.
- `ProbabilityTheory.lintegral_firstExceedTime_prod_Ioc_canonical`: downward strip induction
  factorizing the joint Laplace–PGF transform of `firstExceedTime (a 0)` and the grid record-value
  counts.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Downward strip induction for the canonical record-value process -/

section CanonicalRecordValuePRM

private lemma lintegral_exp_neg_mul_expMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-(θ * s))) ∂expMeasure r =
      ENNReal.ofReal (r / (θ + r)) := by
  have hexpPDF_meas : Measurable (exponentialPDF r) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
  have hf_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * s))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ hexpPDF_meas hf_meas]
  simp only [Pi.mul_apply]
  have hcongr : ∫⁻ s : ℝ, exponentialPDF r s * ENNReal.ofReal (Real.exp (-(θ * s))) =
      ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (r * Real.exp (-((θ + r) * s))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with s hs0
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem hs, exponentialPDF_eq, ite_eq_left hs.le,
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    · rw [Set.indicator_of_notMem hs]
      have hneg : ¬ (0 ≤ s) := not_le.mpr (lt_of_le_of_ne (not_lt.mp hs) hs0)
      simp [exponentialPDF_eq, hneg]
  rw [hcongr]
  have hθr : 0 < θ + r := by linarith
  have hint : IntegrableOn (fun s : ℝ ↦ r * Real.exp (-((θ + r) * s))) (Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ r * Real.exp (-(θ + r) * s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(θ + r)) (by linarith) 0).const_mul r
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only; congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ mul_nonneg hr.le (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul]
  have h1 := integral_exp_mul_Ioi (a := -(θ + r)) (by linarith) 0
  have hcongr_e : ∫ s in Ioi 0, Real.exp (-((θ + r) * s)) =
      ∫ s in Ioi 0, Real.exp (-(θ + r) * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by congr 1; ring
  rw [hcongr_e, h1, mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

private lemma recordValueMeasureLoc_ae_isIntegerValued {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) :
    ∀ᵐ ω ∂P, (recordValueMeasureLoc (N ω)).IsIntegerValued := by
  let := locallyCompactSpace_Ioi_zero
  filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hlf hint
  rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω)]
  refine Measure.isIntegerValued_def.mpr fun A hA hfin ↦ ?_
  rw [recordValueMeasure_def, Measure.map_apply measurable_snd hA, recordSubmeasure_def,
    Measure.restrict_apply (measurable_snd hA)] at hfin ⊢
  exact hint.exists_eq_natCast
    ((measurable_snd hA).inter (measurableSet_blockingQuadrant_eq_zero (N ω))) hfin

/-- For a canonical planar Poisson random measure, the record-value count in `(a, b]` is
almost surely a finite natural number equal to its floor. -/
lemma recordValueMeasureLoc_Ioc_ae_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, recordValueMeasureLoc (N ω) (Ioc a b) =
      (⌊(recordValueMeasureLoc (N ω) (Ioc a b)).toNNReal⌋₊ : ℝ≥0∞) := by
  let := locallyCompactSpace_Ioi_zero
  have hfin : ∀ᵐ ω ∂P, recordValueMeasureLoc (N ω) (Ioc a b) < ∞ := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
        N ω (Iio ⟨(n : ℝ) + 1, show (0 : ℝ) < (n : ℝ) + 1 by positivity⟩ ×ˢ Ioc a b) < ∞ := by
      refine ae_all_iff.mpr fun n ↦ hN.ae_lt_top (measurableSet_Iio.prod measurableSet_Ioc) ?_
      rw [canonicalRecordIntensity_def, Measure.prod_prod, timeLebesgue_Iio,
        expValueMeasure_Ioc hab.le]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    filter_upwards [hN.ae_isLocallyFiniteMeasure, firstExceedTime_pos_lt_top_ae hN b, hall]
      with ω hlf hpos hbox
    rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω)]
    have hlt_s : 0 < (firstExceedTime b (N ω)).toReal := ENNReal.toReal_pos hpos.1.ne' hpos.2.ne
    let s : Set.Ioi (0 : ℝ) := ⟨(firstExceedTime b (N ω)).toReal, hlt_s⟩
    have hs : firstExceedTime b (N ω) = ENNReal.ofReal (s : ℝ) :=
      (ENNReal.ofReal_toReal hpos.2.ne).symm
    obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) + 1)
    let t : Set.Ioi (0 : ℝ) := ⟨(n : ℝ) + 1, show (0 : ℝ) < (n : ℝ) + 1 by positivity⟩
    have hst : s < t := show (s : ℝ) < (n : ℝ) + 1 by linarith
    have hsub : (Prod.snd ⁻¹' Ioc a b) ∩ {p | N ω (blockingQuadrant p) = 0} ⊆
        Iio t ×ˢ Ioc a b := by
      intro p ⟨hp_z, hp_rec⟩
      refine ⟨?_, hp_z⟩
      change p.1 < t
      by_contra hnot
      have hge : t ≤ p.1 := not_lt.mp hnot
      have hs_lt : s < p.1 := lt_of_lt_of_le hst hge
      have hpos_b : 0 < N ω (Iio p.1 ×ˢ Ioi b) := by
        by_contra h0
        have h0' : N ω (Iio p.1 ×ˢ Ioi b) = 0 := le_antisymm (not_lt.mp h0) zero_le
        have hge_f := (firstExceedTime_ge_iff b (N ω) p.1).mpr h0'
        rw [hs] at hge_f
        have hle_s : (s : ℝ) ≤ (p.1 : ℝ) := hs_lt.le
        have hge_s : (p.1 : ℝ) ≤ (s : ℝ) := (ENNReal.ofReal_le_ofReal_iff s.property.le).mp hge_f
        exact (not_le_of_gt (show (s : ℝ) < p.1 from hs_lt)) hge_s
      have hsub_q : Iio p.1 ×ˢ Ioi b ⊆ blockingQuadrant p := fun q hq ↦
        (mem_blockingQuadrant (p := p) (q := q)).mpr ⟨hq.1, le_trans hp_z.2 hq.2.le⟩
      exact hpos_b.ne' (le_antisymm ((measure_mono hsub_q).trans_eq hp_rec) zero_le)
    rw [recordValueMeasure_def, Measure.map_apply measurable_snd measurableSet_Ioc,
      recordSubmeasure_def, Measure.restrict_apply (measurable_snd measurableSet_Ioc)]
    exact lt_of_le_of_lt (measure_mono hsub) (hbox n)
  filter_upwards [recordValueMeasureLoc_ae_isIntegerValued hN, hfin] with ω hint hlt
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast measurableSet_Ioc hlt
  rw [hk, ENNReal.toNNReal_natCast, Nat.floor_natCast]

private lemma EReal_exp_neg_pow_eq_ofReal_exp {x : ℝ≥0∞} (hx : x ≠ ∞) (k : ℕ) :
    EReal.exp (-(x : EReal)) ^ k = ENNReal.ofReal (Real.exp (-((k : ℝ) * x.toReal))) := by
  rw [← ENNReal.ofReal_toReal hx, EReal.coe_ennreal_ofReal, ← EReal.coe_neg, EReal.exp_coe,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
    max_eq_left ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 2; ring

/-- Rewriting `EReal.exp (-m) ^ k` as `ENNReal.ofReal (Real.exp (-k) ^ m)`. -/
lemma EReal_exp_neg_natCast_pow (m k : ℕ) :
    EReal.exp (-((m : ℝ≥0∞) : EReal)) ^ k = ENNReal.ofReal ((Real.exp (-(k : ℝ))) ^ m) := by
  rw [EReal_exp_neg_pow_eq_ofReal_exp (ENNReal.natCast_ne_top m) k, ENNReal.toReal_natCast,
    ← Real.exp_natCast_mul]
  congr 2; ring

/-- Mixed negative-exponential moment of a Poisson random variable cast into `ℝ≥0∞`. -/
lemma lintegral_expNeg_mul_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    ∫⁻ x : ℝ≥0∞, EReal.exp (-(x : EReal)) ^ k ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (-(1 - Real.exp (-(k : ℝ))) * (r : ℝ))) := by
  have hm : Measurable fun x : ℝ≥0∞ ↦ EReal.exp (-(x : EReal)) ^ k := by fun_prop
  rw [lintegral_map hm Measurable.of_discrete, lintegral_countable']
  have hterm (m : ℕ) :
      EReal.exp (-((m : ℝ≥0∞) : EReal)) ^ k * poissonMeasure r {m} =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m ! : ℝ) *
          (Real.exp (-(k : ℝ))) ^ m) := by
    rw [poissonMeasure_singleton, EReal_exp_neg_natCast_pow,
      ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le m)]
    congr 1; ring
  simp_rw [hterm]
  have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp (-(k : ℝ)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum.summable, hsum.tsum_eq]
  congr 2; ring

/-- **Downward strip induction (joint Laplace–PGF formula).** For a canonical planar Poisson random
measure `N` with intensity `dt ⊗ e^{-z} dz`, any strictly increasing real grid `a 0 < ⋯ < a d`,
Laplace parameter `θ ≥ 0`, and generating parameters `u i ∈ (0, 1]`, the joint expectation of
`exp (-θ * firstExceedTime (a 0) (N ω))` and `∏ i, (u i) ^ V(Ioc (a i) (a (i + 1)))` factorizes
into the exponential Laplace transform at rate `e^{-a 0}` times the independent Poisson PGFs with
rates `a (i + 1) - a i`. -/
theorem lintegral_firstExceedTime_prod_Ioc_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (d : ℕ) (a : Fin (d + 1) → ℝ) (ha : StrictMono a)
    {θ : ℝ} (hθ : 0 ≤ θ) {u : Fin d → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) :
    ∫⁻ ω,
        ENNReal.ofReal (Real.exp (-(θ * (firstExceedTime (a 0) (N ω)).toReal))) *
          ∏ i : Fin d, ENNReal.ofReal ((u i) ^
            ⌊(recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))).toNNReal⌋₊) ∂P =
      ENNReal.ofReal (Real.exp (-a 0) / (θ + Real.exp (-a 0))) *
        ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(1 - u i) * (a i.succ - a i.castSucc))) := by
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  induction d generalizing θ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hlaw := hasLaw_toReal_firstExceedTime hN (a 0)
    have hf : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * s))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hX : Measurable fun ω ↦ (firstExceedTime (a 0) (N ω)).toReal :=
      ENNReal.measurable_toReal.comp ((measurable_firstExceedTime (a 0)).comp hN.measurable)
    rw [← lintegral_map (f := fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * s)))) hf hX,
      hlaw.map_eq]
    exact lintegral_exp_neg_mul_expMeasure (Real.exp_pos (-a 0)) hθ
  | succ d ih =>
    let a' : Fin (d + 1) → ℝ := a ∘ Fin.succ
    have ha' : StrictMono a' := ha.comp Fin.strictMono_succ
    let a₀ : ℝ := a 0
    let b : ℝ := a 1
    have hab : a₀ < b := ha (Fin.zero_lt_one)
    let tailVec : Measure (Set.Ioi (0 : ℝ) × ℝ) → (Fin (d + 1) → ℝ≥0∞) :=
      fun ξ j ↦ Fin.cases (firstExceedTime b ξ)
        (fun i ↦ recordValueMeasureLoc ξ (Ioc (a' i.castSucc) (a' i.succ))) j
    have htailVec_meas : Measurable tailVec := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      refine Fin.cases ?_ ?_ j
      · exact measurable_firstExceedTime b
      · intro i
        exact (Measure.measurable_coe measurableSet_Ioc).comp measurable_recordValueMeasureLoc
    let Q_exp : Measure ℝ≥0∞ := (expMeasure (Real.exp (-b))).map ENNReal.ofReal
    let Q_pois (i : Fin d) : Measure ℝ≥0∞ :=
      (poissonMeasure ⟨a' i.succ - a' i.castSucc,
        sub_nonneg.mpr (ha' (Fin.castSucc_lt_succ (i := i))).le⟩).map (Nat.cast : ℕ → ℝ≥0∞)
    let Q_coord : Fin (d + 1) → Measure ℝ≥0∞ := Fin.cases Q_exp Q_pois
    let : ∀ j, IsProbabilityMeasure (Q_coord j) := fun j ↦ by
      refine Fin.cases ?_ ?_ j
      · let := isProbabilityMeasure_expMeasure (Real.exp_pos (-b))
        exact (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).mpr
          inferInstance
      · intro i
        let r : ℝ≥0 := ⟨a' i.succ - a' i.castSucc,
          sub_nonneg.mpr (ha' (Fin.castSucc_lt_succ (i := i))).le⟩
        let : IsProbabilityMeasure (poissonMeasure r) := ⟨by simp⟩
        exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
          inferInstance
    have hjoint_law : P.map (tailVec ∘ N) = Measure.pi Q_coord := by
      let : IsProbabilityMeasure (P.map (tailVec ∘ N)) :=
        (Measure.isProbabilityMeasure_map_iff
          (htailVec_meas.comp hN.measurable).aemeasurable).mpr inferInstance
      let : IsProbabilityMeasure (Measure.pi Q_coord) := inferInstance
      refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
      have hprod_meas : Measurable fun x : Fin (d + 1) → ℝ≥0∞ ↦
          ∏ j : Fin (d + 1), EReal.exp (-(x j : EReal)) ^ n j := by
        refine Finset.measurable_prod _ fun j _ ↦ ?_
        have hm1 : Measurable fun x : Fin (d + 1) → ℝ≥0∞ ↦ EReal.exp (-(x j : EReal)) := by
          fun_prop
        exact hm1.pow_const (n j)
      rw [lintegral_map hprod_meas (htailVec_meas.comp hN.measurable)]
      have hRHS : ∫⁻ x, ∏ j : Fin (d + 1), EReal.exp (-(x j : EReal)) ^ n j ∂Measure.pi Q_coord =
          ENNReal.ofReal (Real.exp (-b) / ((n 0 : ℝ) + Real.exp (-b))) *
            ∏ i : Fin d, ENNReal.ofReal (Real.exp (-(1 - Real.exp (-(n i.succ : ℝ))) *
              (a' i.succ - a' i.castSucc))) := by
        rw [TauCeti.lintegral_fintype_prod_eq_prod _
          (fun j ↦ (by fun_prop : Measurable fun y : ℝ≥0∞ ↦
            EReal.exp (-(y : EReal)) ^ n j))]
        rw [Fin.prod_univ_succ]
        congr 1
        · change ∫⁻ y, EReal.exp (-(y : EReal)) ^ n 0 ∂Q_exp = _
          rw [lintegral_map (by fun_prop) ENNReal.measurable_ofReal]
          have hcongr : ∀ᵐ s : ℝ ∂expMeasure (Real.exp (-b)),
              EReal.exp (-(ENNReal.ofReal s : EReal)) ^ n 0 =
                ENNReal.ofReal (Real.exp (-((n 0 : ℝ) * s))) := by
            have hnonneg : ∀ᵐ s : ℝ ∂expMeasure (Real.exp (-b)), 0 ≤ s := by
              rw [ae_iff]
              have hsub : {s : ℝ | ¬ (0 ≤ s)} = Iio 0 := by ext s; simp
              rw [hsub, TauCeti.Probability.expMeasure_eq_withDensity,
                withDensity_apply _ measurableSet_Iio]
              refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem measurableSet_Iio
                fun s hs ↦ ?_)
              simp [exponentialPDF_eq, not_le.mpr hs]
            filter_upwards [hnonneg] with s hs
            rw [EReal_exp_neg_pow_eq_ofReal_exp ENNReal.ofReal_ne_top (n 0),
              ENNReal.toReal_ofReal hs]
          rw [lintegral_congr_ae hcongr]
          exact lintegral_exp_neg_mul_expMeasure (Real.exp_pos (-b)) (Nat.cast_nonneg _)
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact lintegral_expNeg_mul_poissonMeasure _ (n i.succ)
      have hLHS_ae : ∀ᵐ ω ∂P,
          (∏ j : Fin (d + 1), EReal.exp (-((tailVec (N ω) j) : EReal)) ^ n j) =
            ENNReal.ofReal (Real.exp (-((n 0 : ℝ) * (firstExceedTime b (N ω)).toReal))) *
              ∏ i : Fin d, ENNReal.ofReal ((Real.exp (-(n i.succ : ℝ))) ^
                ⌊(recordValueMeasureLoc (N ω) (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊) := by
        have hnat_all : ∀ᵐ ω ∂P, ∀ i : Fin d,
            recordValueMeasureLoc (N ω) (Ioc (a' i.castSucc) (a' i.succ)) =
              (⌊(recordValueMeasureLoc (N ω)
                (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊ : ℝ≥0∞) :=
          ae_all_iff.mpr fun i ↦
            recordValueMeasureLoc_Ioc_ae_natCast hN (ha' (Fin.castSucc_lt_succ (i := i)))
        filter_upwards [firstExceedTime_pos_lt_top_ae hN b, hnat_all] with ω hpos hnat
        rw [Fin.prod_univ_succ]
        congr 1
        · exact EReal_exp_neg_pow_eq_ofReal_exp hpos.2.ne (n 0)
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          change EReal.exp (-((recordValueMeasureLoc (N ω)
            (Ioc (a' i.castSucc) (a' i.succ))) : EReal)) ^ n i.succ = _
          conv_lhs => rw [hnat i]
          rw [EReal_exp_neg_natCast_pow]
      dsimp only [Function.comp_apply]
      rw [hRHS, lintegral_congr_ae hLHS_ae]
      exact ih a' ha' (Nat.cast_nonneg (n 0))
        (u := fun i ↦ Real.exp (-(n i.succ : ℝ)))
        (fun i ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩)
    -- Step 2: Decompose into the disjoint strip `S_strip = (0, ∞) × (a₀, b]` and upper region
    -- `S_upper = (0, ∞) × (b, ∞)`.
    let S_strip : Set (Set.Ioi (0 : ℝ) × ℝ) := univ ×ˢ Ioc a₀ b
    let S_upper : Set (Set.Ioi (0 : ℝ) × ℝ) := univ ×ˢ Ioi b
    have hS_strip : MeasurableSet S_strip := MeasurableSet.univ.prod measurableSet_Ioc
    have hS_upper : MeasurableSet S_upper := MeasurableSet.univ.prod measurableSet_Ioi
    have hdisj : Disjoint S_strip S_upper :=
      Set.disjoint_left.mpr fun p h1 h2 ↦ (not_lt_of_ge h1.2.2) h2.2
    have hind_rest : IndepFun (fun ω ↦ (N ω).restrict S_strip) (fun ω ↦ (N ω).restrict S_upper) P :=
      hN.indepFun_restrict hS_strip hS_upper hdisj
    have hm_strip : Measurable fun ω ↦ (N ω).restrict S_strip :=
      Measure.measurable_of_measurable_coe _ fun E hE ↦ by
        simp_rw [Measure.restrict_apply hE]
        exact (Measure.measurable_coe (hE.inter hS_strip)).comp hN.measurable
    have hm_upper : Measurable fun ω ↦ (N ω).restrict S_upper :=
      Measure.measurable_of_measurable_coe _ fun E hE ↦ by
        simp_rw [Measure.restrict_apply hE]
        exact (Measure.measurable_coe (hE.inter hS_upper)).comp hN.measurable
    have hprod_law := (indepFun_iff_map_prod_eq_prod_map_map hm_strip.aemeasurable
      hm_upper.aemeasurable).mp hind_rest
    let W : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
      ∏ i : Fin d, ENNReal.ofReal ((u i.succ) ^
        ⌊(recordValueMeasureLoc ξ (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊)
    have hW_meas : Measurable W := by
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      exact ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
        (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
          ((Measure.measurable_coe measurableSet_Ioc).comp measurable_recordValueMeasureLoc))))
    let τ_strip : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
      ∫⁻ t : Set.Ioi (0 : ℝ), {t | ξ (Iio t ×ˢ Ioc a₀ b) = 0}.indicator 1 t ∂timeLebesgue
    have hτ_strip_meas : Measurable τ_strip := by
      have heq : τ_strip = fun ξ ↦ firstExceedTime a₀ (ξ.restrict S_strip) := by
        funext ξ
        rw [firstExceedTime_def]
        refine lintegral_congr fun t ↦ ?_
        have hset : Iio t ×ˢ Ioi a₀ ∩ S_strip = Iio t ×ˢ Ioc a₀ b := by
          ext ⟨s, z⟩
          simp only [S_strip, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_univ, true_and,
            mem_Ioc]
          tauto
        have hset_eq : {r : Set.Ioi (0 : ℝ) | ξ (Iio r ×ˢ Ioc a₀ b) = 0} =
            {r : Set.Ioi (0 : ℝ) | (ξ.restrict S_strip) (Iio r ×ˢ Ioi a₀) = 0} := by
          ext r
          simp only [mem_ofPred, Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioi)]
          have hr : Iio r ×ˢ Ioi a₀ ∩ S_strip = Iio r ×ˢ Ioc a₀ b := by
            ext ⟨s, z⟩
            simp only [S_strip, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_univ, true_and,
              mem_Ioc]
            tauto
          rw [hr]
        rw [hset_eq]
      rw [heq]
      refine (measurable_firstExceedTime a₀).comp ?_
      exact Measure.measurable_of_measurable_coe _ fun E hE ↦ by
        simp_rw [Measure.restrict_apply hE]
        exact Measure.measurable_coe (hE.inter hS_strip)
    -- Step 3: Show `N ω ({s} ×ˢ Ioc a₀ b) = 0` a.s. where `s = firstExceedTime b (N ω)`.
    have hvert_ae : ∀ᵐ ω ∂P,
        ∀ hs : 0 < (firstExceedTime b (N ω)).toReal,
          N ω ({⟨(firstExceedTime b (N ω)).toReal, hs⟩} ×ˢ Ioc a₀ b) = 0 := by
      let g : Measure (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun p ↦
        if 0 < (firstExceedTime b p.2).toReal then
          ⨅ (q : {q : ℚ × ℚ // 0 < q.1 ∧ q.1 < q.2}),
            if (q.val.1 : ℝ) < (firstExceedTime b p.2).toReal ∧
                (firstExceedTime b p.2).toReal < (q.val.2 : ℝ) then
              p.1 (Ioo ⟨(q.val.1 : ℝ), show (0 : ℝ) < (q.val.1 : ℝ) by exact_mod_cast q.property.1⟩
                ⟨(q.val.2 : ℝ), show (0 : ℝ) < (q.val.2 : ℝ) by
                  exact_mod_cast lt_trans q.property.1 q.property.2⟩ ×ˢ Ioc a₀ b)
            else ∞
        else 0
      have hm_s : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ (firstExceedTime b p.2).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_firstExceedTime b).comp measurable_snd)
      have hg_meas : Measurable g := by
        refine Measurable.ite (measurableSet_lt measurable_const hm_s) ?_ measurable_const
        refine Measurable.iInf fun q ↦ ?_
        refine Measurable.ite ((measurableSet_lt measurable_const hm_s).inter
          (measurableSet_lt hm_s measurable_const)) ?_ measurable_const
        exact (Measure.measurable_coe (measurableSet_Ioo.prod measurableSet_Ioc)).comp
          measurable_fst
      have hg_zero : ∫⁻ ω, g ((N ω).restrict S_strip, (N ω).restrict S_upper) ∂P = 0 := by
        rw [← lintegral_map hg_meas (hm_strip.prodMk hm_upper), hprod_law,
          lintegral_prod_symm _ hg_meas.aemeasurable]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun η ↦ ?_)
        change ∫⁻ ξ, g (ξ, η) ∂P.map (fun ω ↦ (N ω).restrict S_strip) = 0
        by_cases hs : 0 < (firstExceedTime b η).toReal
        · let s : ℝ := (firstExceedTime b η).toReal
          have hbound (q : {q : ℚ × ℚ // 0 < q.1 ∧ q.1 < q.2})
              (hq : (q.val.1 : ℝ) < s ∧ s < (q.val.2 : ℝ)) :
              ∫⁻ ξ, g (ξ, η) ∂P.map (fun ω ↦ (N ω).restrict S_strip) ≤
                ENNReal.ofReal
                  (((q.val.2 : ℝ) - (q.val.1 : ℝ)) * (Real.exp (-a₀) - Real.exp (-b))) := by
            let q₁ : Set.Ioi (0 : ℝ) :=
              ⟨(q.val.1 : ℝ), show (0 : ℝ) < (q.val.1 : ℝ) by exact_mod_cast q.property.1⟩
            let q₂ : Set.Ioi (0 : ℝ) :=
              ⟨(q.val.2 : ℝ), show (0 : ℝ) <
                  (q.val.2 : ℝ) by exact_mod_cast lt_trans q.property.1 q.property.2⟩
            have hle : ∀ ξ, g (ξ, η) ≤ ξ (Ioo q₁ q₂ ×ˢ Ioc a₀ b) := fun ξ ↦ by
              dsimp only [g]
              rw [ite_eq_left hs]
              refine (iInf_le _ q).trans ?_
              rw [ite_eq_left hq]
            refine (lintegral_mono hle).trans ?_
            rw [lintegral_map (Measure.measurable_coe (measurableSet_Ioo.prod measurableSet_Ioc))
              hm_strip]
            have hset_eq : (Ioo q₁ q₂ ×ˢ Ioc a₀ b) ∩ S_strip = Ioo q₁ q₂ ×ˢ Ioc a₀ b :=
              inter_eq_left.mpr (Set.prod_mono (subset_univ _) Subset.rfl)
            simp_rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioc), hset_eq]
            have hmean : ∫⁻ ω, N ω (Ioo q₁ q₂ ×ˢ Ioc a₀ b) ∂P =
                canonicalRecordIntensity (Ioo q₁ q₂ ×ˢ Ioc a₀ b) := by
              have h1 := hN.lintegral_lintegral_eq
                (f := (Ioo q₁ q₂ ×ˢ Ioc a₀ b).indicator (1 : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0∞))
                (measurable_const.indicator (measurableSet_Ioo.prod measurableSet_Ioc))
              simpa only [lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioc)]
                using h1
            rw [hmean]
            have hIoo_le : timeLebesgue (Ioo q₁ q₂) ≤ ENNReal.ofReal ((q₂ : ℝ) - (q₁ : ℝ)) := by
              have hsub : Ioo q₁ q₂ ⊆ Ioc q₁ q₂ := Ioo_subset_Ioc_self
              exact (measure_mono hsub).trans_eq (timeLebesgue_Ioc q₁ q₂)
            rw [canonicalRecordIntensity_def, Measure.prod_prod, expValueMeasure_Ioc hab.le]
            calc timeLebesgue (Ioo q₁ q₂) * ENNReal.ofReal (Real.exp (-a₀) - Real.exp (-b))
                ≤ ENNReal.ofReal ((q₂ : ℝ) - (q₁ : ℝ)) *
                    ENNReal.ofReal (Real.exp (-a₀) - Real.exp (-b)) := by gcongr
              _ = ENNReal.ofReal (((q.val.2 : ℝ) - (q.val.1 : ℝ)) *
                    (Real.exp (-a₀) - Real.exp (-b))) :=
                  (ENNReal.ofReal_mul (sub_nonneg.mpr (le_of_lt (lt_trans hq.1 hq.2)))).symm
          refine le_antisymm ?_ zero_le
          refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
          rw [zero_add]
          have hΔ : 0 < Real.exp (-a₀) - Real.exp (-b) :=
            sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
          let δ : ℝ := min (s / 2) ((ε : ℝ) / (2 * (Real.exp (-a₀) - Real.exp (-b))))
          have hδ : 0 < δ := lt_min (half_pos hs) (by positivity)
          obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (show s - δ < s by linarith)
          obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn (show s < s + δ by linarith)
          have hr₁_pos : (0 : ℚ) < r₁ := by
            have : (0 : ℝ) < s - δ := by
              have : δ ≤ s / 2 := min_le_left _ _
              linarith
            exact_mod_cast lt_trans this hr₁_lo
          have hr₁₂ : r₁ < r₂ := by exact_mod_cast lt_trans hr₁_hi hr₂_lo
          refine (hbound ⟨(r₁, r₂), hr₁_pos, hr₁₂⟩ ⟨hr₁_hi, hr₂_lo⟩).trans ?_
          have hdiff : ((r₂ : ℝ) - (r₁ : ℝ)) * (Real.exp (-a₀) - Real.exp (-b)) ≤ (ε : ℝ) := by
            have h2δ : (r₂ : ℝ) - (r₁ : ℝ) < 2 * δ := by linarith
            have hδ2 : δ ≤ (ε : ℝ) / (2 * (Real.exp (-a₀) - Real.exp (-b))) := min_le_right _ _
            have hmul : 2 * δ * (Real.exp (-a₀) - Real.exp (-b)) ≤ (ε : ℝ) := by
              calc 2 * δ * (Real.exp (-a₀) - Real.exp (-b))
                  ≤ 2 * ((ε : ℝ) / (2 * (Real.exp (-a₀) - Real.exp (-b)))) *
                      (Real.exp (-a₀) - Real.exp (-b)) := by gcongr
                _ = (ε : ℝ) := by
                    have hne : Real.exp (-a₀) - Real.exp (-b) ≠ 0 := hΔ.ne'
                    field_simp [hne]
            nlinarith
          exact (ENNReal.ofReal_le_ofReal hdiff).trans (by simp)
        · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ξ ↦ ?_)
          simp [g, hs]
      have hg_ae0 := (lintegral_eq_zero_iff (hg_meas.comp (hm_strip.prodMk hm_upper))).mp hg_zero
      filter_upwards [hg_ae0] with ω hω hs
      have hle : N ω ({⟨(firstExceedTime b (N ω)).toReal, hs⟩} ×ˢ Ioc a₀ b) ≤
          g ((N ω).restrict S_strip, (N ω).restrict S_upper) := by
        have hrew_f : firstExceedTime b ((N ω).restrict S_upper) = firstExceedTime b (N ω) :=
          firstExceedTime_restrict_Ioi b (N ω)
        simp only [g, hrew_f, hs, ↓reduceIte]
        refine le_iInf fun q ↦ ?_
        by_cases hq : (q.val.1 : ℝ) < (firstExceedTime b (N ω)).toReal ∧
            (firstExceedTime b (N ω)).toReal < (q.val.2 : ℝ)
        · simp only [hq, true_and, ↓reduceIte]
          rw [Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioc)]
          refine measure_mono fun p hp ↦ ?_
          refine ⟨⟨?_, hp.2⟩, trivial, hp.2⟩
          have hpeq : p.1 = ⟨(firstExceedTime b (N ω)).toReal, hs⟩ := hp.1
          rw [hpeq]
          exact hq
        · simp [hq]
      exact le_antisymm (hle.trans_eq hω) zero_le
    -- Step 4: Express the LHS integrand via `(N|_{S_strip}, N|_{S_upper})` and apply Fubini.
    let Φ : ℝ → ℝ≥0∞ := fun s ↦
      if hs : 0 < s then
        ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(θ *
            (min (ENNReal.ofReal s)
              (∫⁻ t : Set.Ioi (0 : ℝ),
                {t | ξ (Iio t ×ˢ Ioc a₀ b) = 0}.indicator 1 t ∂timeLebesgue)).toReal))) *
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)
          ∂((timeLebesgue.restrict (Iio ⟨s, hs⟩)).prod
              (expValueMeasure.restrict (Ioc a₀ b))).finitePoissonLawOf
      else 0
    let stripVal : Measure (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ :=
      fun p ↦
        if hs : 0 < (firstExceedTime b p.2).toReal then
          ENNReal.ofReal (Real.exp (-(θ * (min (firstExceedTime b p.2) (τ_strip p.1)).toReal))) *
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
              (p.1.restrict (Iio ⟨(firstExceedTime b p.2).toReal, hs⟩ ×ˢ Ioc a₀ b))
                univ).toNNReal⌋₊) * W p.2
        else 0
    have hm_cut : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) × ℝ ↦
        if hs : 0 < p.2 then p.1.restrict (Iio ⟨p.2, hs⟩ ×ˢ Ioc a₀ b) else 0 := by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have hsup_eq : (fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) × ℝ ↦
          (if hs : 0 < p.2 then p.1.restrict (Iio ⟨p.2, hs⟩ ×ˢ Ioc a₀ b) else 0) E) =
          fun p ↦ if 0 < p.2 then
            ⨆ (q : {q : ℚ // 0 < q}),
              if (q.val : ℝ) < p.2 then
                p.1 (E ∩ (Iio ⟨(q.val : ℝ), show (0 : ℝ) <
                    (q.val : ℝ) by exact_mod_cast q.property⟩ ×ˢ
                  Ioc a₀ b))
              else 0
          else 0 := by
        funext ⟨ξ, s⟩
        by_cases hs : 0 < s
        · simp only [hs, ↓reduceDIte, ↓reduceIte, Measure.restrict_apply hE]
          apply le_antisymm
          · have hcov : E ∩ (Iio ⟨s, hs⟩ ×ˢ Ioc a₀ b) =
                ⋃ (n : ℕ), E ∩ (Iio ⟨s - min (s / 2) (1 / ((n : ℝ) + 1)), by
                  change 0 < s - min (s / 2) (1 / ((n : ℝ) + 1))
                  have h1 : min (s / 2) (1 / ((n : ℝ) + 1)) ≤ s / 2 := min_le_left _ _
                  linarith⟩ ×ˢ Ioc a₀ b) := by
              ext ⟨⟨t, ht⟩, z⟩
              simp only [mem_inter_iff, mem_prod, mem_Iio, mem_Ioc, mem_iUnion]
              constructor
              · rintro ⟨hE', hts, hz⟩
                obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show t < s from hts))
                refine ⟨n, hE', ?_, hz⟩
                change t < s - min (s / 2) (1 / ((n : ℝ) + 1))
                have hmin : min (s / 2) (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
                linarith
              · rintro ⟨n, hE', hlt, hz⟩
                have hpos : 0 < min (s / 2) (1 / ((n : ℝ) + 1)) :=
                  lt_min (half_pos hs) (by positivity)
                exact ⟨hE', by
                  change t < s
                  linarith [show t < s - min (s / 2) (1 / ((n : ℝ) + 1)) from hlt], hz⟩
            rw [hcov, Monotone.measure_iUnion (fun m n hmn ↦ Set.inter_subset_inter_right E
              (Set.prod_mono (Iio_subset_Iio (by
                change s - min (s / 2) (1 / ((m : ℝ) + 1)) ≤ s - min (s / 2) (1 / ((n : ℝ) + 1))
                have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
                linarith [min_le_min_left (s / 2) hdiv])) Subset.rfl))]
            refine iSup_le fun n ↦ ?_
            have hlt_s : s - min (s / 2) (1 / ((n : ℝ) + 1)) < s := by
              have hpos : 0 < min (s / 2) (1 / ((n : ℝ) + 1)) :=
                lt_min (half_pos hs) (by positivity)
              linarith
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_s
            have hqpos : (0 : ℚ) < q := by
              have hpos1 : 0 < s - min (s / 2) (1 / ((n : ℝ) + 1)) := by
                have h1 : min (s / 2) (1 / ((n : ℝ) + 1)) ≤ s / 2 := min_le_left _ _
                linarith
              exact_mod_cast lt_trans hpos1 hq1
            refine le_trans ?_ (le_iSup _ ⟨q, hqpos⟩)
            simp only [hq2, ↓reduceIte]
            exact measure_mono (Set.inter_subset_inter_right E
              (Set.prod_mono (Iio_subset_Iio (show _ ≤ (q : ℝ) from hq1.le)) Subset.rfl))
          · refine iSup_le fun q ↦ ?_
            by_cases hqs : (q.val : ℝ) < s
            · simp only [hqs, ↓reduceIte]
              exact measure_mono (Set.inter_subset_inter_right E
                (Set.prod_mono (Iio_subset_Iio (show (q.val : ℝ) ≤ s from hqs.le)) Subset.rfl))
            · simp [hqs]
        · simp [hs]
      rw [hsup_eq]
      refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
      refine Measurable.iSup fun q ↦ Measurable.ite
        (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
      exact (Measure.measurable_coe (hE.inter
        (measurableSet_Iio.prod measurableSet_Ioc))).comp measurable_fst
    have hstripVal_meas : Measurable stripVal := by
      have hm_s : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ (firstExceedTime b p.2).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_firstExceedTime b).comp measurable_snd)
      have hcut_p : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          if hs : 0 < (firstExceedTime b p.2).toReal then
            p.1.restrict (Iio ⟨(firstExceedTime b p.2).toReal, hs⟩ ×ˢ Ioc a₀ b)
          else 0 := hm_cut.comp (measurable_fst.prodMk hm_s)
      have h1 : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          ENNReal.ofReal (Real.exp (-(θ * (min (firstExceedTime b p.2) (τ_strip p.1)).toReal))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (ENNReal.measurable_toReal.comp
            (((measurable_firstExceedTime b).comp measurable_snd).min
              (hτ_strip_meas.comp measurable_fst)))).neg))
      have h2 : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
            (if hs : 0 < (firstExceedTime b p.2).toReal then
              p.1.restrict (Iio ⟨(firstExceedTime b p.2).toReal, hs⟩ ×ˢ Ioc a₀ b)
            else 0) univ).toNNReal⌋₊) :=
        ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
          (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
            ((Measure.measurable_coe MeasurableSet.univ).comp
              (measurable_recordValueMeasureLoc.comp hcut_p)))))
      have h3 : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) ×
          Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ W p.2 := hW_meas.comp measurable_snd
      have hrew : stripVal = fun p ↦ if 0 < (firstExceedTime b p.2).toReal then
          ENNReal.ofReal (Real.exp (-(θ * (min (firstExceedTime b p.2) (τ_strip p.1)).toReal))) *
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
              (if hs : 0 < (firstExceedTime b p.2).toReal then
                p.1.restrict (Iio ⟨(firstExceedTime b p.2).toReal, hs⟩ ×ˢ Ioc a₀ b)
              else 0) univ).toNNReal⌋₊) * W p.2
        else 0 := by
        funext p
        by_cases hs : 0 < (firstExceedTime b p.2).toReal <;> simp [stripVal, hs]
      rw [hrew]
      exact Measurable.ite (measurableSet_lt measurable_const hm_s) ((h1.mul h2).mul h3)
        measurable_const
    -- Prove a.e. equality between the LHS integrand and `stripVal (N|_{S_strip}, N|_{S_upper})`.
    have hlhs_congr : ∀ᵐ ω ∂P,
        ENNReal.ofReal (Real.exp (-(θ * (firstExceedTime (a 0) (N ω)).toReal))) *
            ∏ i : Fin (d + 1), ENNReal.ofReal ((u i) ^
              ⌊(recordValueMeasureLoc (N ω) (Ioc (a i.castSucc) (a i.succ))).toNNReal⌋₊) =
          stripVal ((N ω).restrict S_strip, (N ω).restrict S_upper) := by
      filter_upwards [hN.ae_isLocallyFiniteMeasure, firstExceedTime_pos_lt_top_ae hN b, hvert_ae]
        with ω hlf hpos hvert
      have hs : 0 < (firstExceedTime b (N ω)).toReal := ENNReal.toReal_pos hpos.1.ne' hpos.2.ne
      have hfb_rest : firstExceedTime b ((N ω).restrict S_upper) = firstExceedTime b (N ω) :=
        firstExceedTime_restrict_Ioi b (N ω)
      have hs' : 0 < (firstExceedTime b ((N ω).restrict S_upper)).toReal := by rwa [hfb_rest]
      dsimp only [stripVal]
      rw [dite_eq_left hs', Fin.prod_univ_succ, ← mul_assoc]
      have hcut_eq : Iio (⟨(firstExceedTime b ((N ω).restrict S_upper)).toReal, hs'⟩ :
            Set.Ioi (0 : ℝ)) =
          Iio (⟨(firstExceedTime b (N ω)).toReal, hs⟩ : Set.Ioi (0 : ℝ)) := by
        congr 1; exact Subtype.ext (congrArg ENNReal.toReal hfb_rest)
      rw [hcut_eq, hfb_rest]
      have hmin_eq : firstExceedTime a₀ (N ω) =
          min (firstExceedTime b (N ω)) (τ_strip ((N ω).restrict S_strip)) := by
        rw [firstExceedTime_eq_min hab.le (N ω)]
        congr 1
        refine lintegral_congr fun t ↦ ?_
        have hset_eq : {r : Set.Ioi (0 : ℝ) | N ω (Iio r ×ˢ Ioc a₀ b) = 0} =
            {r : Set.Ioi (0 : ℝ) | ((N ω).restrict S_strip) (Iio r ×ˢ Ioc a₀ b) = 0} := by
          ext r
          simp only [mem_ofPred, Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc)]
          rw [inter_eq_left.mpr (Set.prod_mono (subset_univ _) Subset.rfl)]
        rw [hset_eq]
      have hstrip_val : recordValueMeasureLoc (N ω) (Ioc a₀ b) =
          recordValueMeasureLoc (((N ω).restrict S_strip).restrict
            (Iio ⟨(firstExceedTime b (N ω)).toReal, hs⟩ ×ˢ Ioc a₀ b)) univ := by
        let : IsLocallyFiniteMeasure (((N ω).restrict S_strip).restrict
            (Iio ⟨(firstExceedTime b (N ω)).toReal, hs⟩ ×ˢ Ioc a₀ b)) := inferInstance
        rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω),
          recordValueMeasureLoc_of_isLocallyFiniteMeasure _,
          Measure.restrict_restrict (measurableSet_Iio.prod measurableSet_Ioc),
          inter_eq_left.mpr (Set.prod_mono (subset_univ _) Subset.rfl)]
        exact recordValueMeasure_Ioc_eq_of_firstExceedTime
          (s := ⟨(firstExceedTime b (N ω)).toReal, hs⟩)
          (ENNReal.ofReal_toReal hpos.2.ne).symm (hvert hs)
      have hW_eq : (∏ i : Fin d, ENNReal.ofReal ((u i.succ) ^
            ⌊(recordValueMeasureLoc (N ω) (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊)) =
          W ((N ω).restrict S_upper) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        let : IsLocallyFiniteMeasure ((N ω).restrict S_upper) := inferInstance
        rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω),
          recordValueMeasureLoc_of_isLocallyFiniteMeasure _]
        have hsub : Ioc (a' i.castSucc) (a' i.succ) ⊆ Ioi b := by
          intro z hz
          have hge : b ≤ a' i.castSucc := by
            change a 1 ≤ a i.castSucc.succ
            exact ha.monotone (show (1 : Fin (d + 2)) ≤ i.castSucc.succ from
              Nat.succ_le_succ (Nat.zero_le _))
          exact lt_of_le_of_lt hge hz.1
        rw [recordValueMeasure_restrict_Ioi_eq (ξ := N ω) measurableSet_Ioc hsub]
      change (ENNReal.ofReal (Real.exp (-(θ * (firstExceedTime a₀ (N ω)).toReal))) *
          ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc (N ω) (Ioc a₀ b)).toNNReal⌋₊)) *
          (∏ i : Fin d, ENNReal.ofReal ((u i.succ) ^
            ⌊(recordValueMeasureLoc (N ω) (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊)) = _
      rw [hmin_eq, hstrip_val, hW_eq]
    rw [lintegral_congr_ae hlhs_congr, ← lintegral_map hstripVal_meas (hm_strip.prodMk hm_upper),
      hprod_law, lintegral_prod_symm _ hstripVal_meas.aemeasurable]
    have hinner (η : Measure (Set.Ioi (0 : ℝ) × ℝ)) (hfin_η : firstExceedTime b η ≠ ∞) :
        (∫⁻ ξ, stripVal (ξ, η) ∂P.map (fun ω ↦ (N ω).restrict S_strip)) =
          Φ ((firstExceedTime b η).toReal) * W η := by
      by_cases hs : 0 < (firstExceedTime b η).toReal
      · let s : Set.Ioi (0 : ℝ) := ⟨(firstExceedTime b η).toReal, hs⟩
        have hs_eq : firstExceedTime b η = ENNReal.ofReal (s : ℝ) :=
          (ENNReal.ofReal_toReal hfin_η).symm
        let A_box : Set (Set.Ioi (0 : ℝ) × ℝ) := Iio s ×ˢ Ioc a₀ b
        have hA_box : MeasurableSet A_box := measurableSet_Iio.prod measurableSet_Ioc
        have hΛ_box_eq : canonicalRecordIntensity.restrict A_box =
            (timeLebesgue.restrict (Iio s)).prod (expValueMeasure.restrict (Ioc a₀ b)) := by
          rw [canonicalRecordIntensity_def, ← Measure.prod_restrict]
        have hΛ_box_fin : IsFiniteMeasure (canonicalRecordIntensity.restrict A_box) := by
          refine ⟨?_⟩
          rw [hΛ_box_eq, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        have hlaw_box : (P.map fun ω ↦ (N ω).restrict S_strip).map (fun ξ ↦ ξ.restrict A_box) =
            ((timeLebesgue.restrict (Iio s)).prod
              (expValueMeasure.restrict (Ioc a₀ b))).finitePoissonLawOf := by
          have hm_box : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A_box :=
            Measure.measurable_of_measurable_coe _ fun E hE ↦ by
              simp_rw [Measure.restrict_apply hE]
              exact Measure.measurable_coe (hE.inter hA_box)
          rw [Measure.map_map hm_box hm_strip]
          have hcomp : (fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A_box) ∘
              (fun ω ↦ (N ω).restrict S_strip) = fun ω ↦ (N ω).restrict A_box := by
            funext ω
            dsimp only [Function.comp_apply]
            rw [Measure.restrict_restrict hA_box,
              inter_eq_left.mpr (Set.prod_mono (subset_univ _) Subset.rfl)]
          rw [hcomp, ← hΛ_box_eq]
          have hP1 := hN.restrict hA_box
          have hP2 : IsPoissonRandomMeasure
              (canonicalRecordIntensity.restrict A_box).finitePoissonLawOf
              id (canonicalRecordIntensity.restrict A_box) :=
            isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
              Measure.laplaceFunctional_finitePoissonLawOf _ hf
          simpa using hP1.map_eq hP2
        have hmin_cut (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
            min (ENNReal.ofReal (s : ℝ)) (τ_strip ξ) =
              min (ENNReal.ofReal (s : ℝ)) (τ_strip (ξ.restrict A_box)) := by
          have hle_iff (x : Set.Ioi (0 : ℝ)) (hxs : x ≤ s) :
              ξ (Iio x ×ˢ Ioc a₀ b) = 0 ↔ (ξ.restrict A_box) (Iio x ×ˢ Ioc a₀ b) = 0 := by
            rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc),
              inter_eq_left.mpr (Set.prod_mono (Iio_subset_Iio hxs) Subset.rfl)]
          have h_eq_ind (t : Set.Ioi (0 : ℝ)) (ht : t ∈ Iic s) :
              {r : Set.Ioi (0 : ℝ) | ξ (Iio r ×ˢ Ioc a₀ b) = 0}.indicator
                (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) t =
                {r : Set.Ioi (0 : ℝ) | (ξ.restrict A_box) (Iio r ×ˢ Ioc a₀ b) = 0}.indicator
                  (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) t := by
            by_cases h0 : ξ (Iio t ×ˢ Ioc a₀ b) = 0
            · rw [Set.indicator_of_mem h0, Set.indicator_of_mem ((hle_iff t ht).mp h0)]
            · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem (mt (hle_iff t ht).mpr h0)]
          apply le_antisymm <;> refine le_min (min_le_left _ _) ?_
          · by_cases hlt : ENNReal.ofReal (s : ℝ) ≤ τ_strip (ξ.restrict A_box)
            · exact (min_le_left _ _).trans hlt
            · refine (min_le_right _ _).trans ?_
              have hmono : ∀ t : Set.Ioi (0 : ℝ),
                  (ξ.restrict A_box) (Iio t ×ˢ Ioc a₀ b) ≤ ξ (Iio t ×ˢ Ioc a₀ b) := fun t ↦ by
                rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc)]
                exact measure_mono inter_subset_left
              refine lintegral_mono fun t ↦ ?_
              by_cases h0 : ξ (Iio t ×ˢ Ioc a₀ b) = 0
              · rw [Set.indicator_of_mem h0,
                  Set.indicator_of_mem (le_antisymm ((hmono t).trans_eq h0) zero_le)]
              · rw [Set.indicator_of_notMem h0]; exact zero_le
          · by_cases hlt : ENNReal.ofReal (s : ℝ) ≤ τ_strip ξ
            · exact (min_le_left _ _).trans hlt
            · have hs_pos : 0 < ξ (Iio s ×ˢ Ioc a₀ b) := by
                by_contra h0
                have h0' : ξ (Iio s ×ˢ Ioc a₀ b) = 0 := le_antisymm (not_lt.mp h0) zero_le
                exact hlt ((firstExceedTime_strip_gt_iff ξ s).mpr h0')
              refine (min_le_right _ _).trans (lintegral_mono fun t ↦ ?_)
              by_cases hts : t ≤ s
              · rw [h_eq_ind t hts]
              · have hst : s ≤ t := (not_le.mp hts).le
                have hne : (ξ.restrict A_box) (Iio t ×ˢ Ioc a₀ b) ≠ 0 := by
                  rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc),
                    inter_eq_right.mpr (Set.prod_mono (Iio_subset_Iio hst) Subset.rfl)]
                  exact hs_pos.ne'
                rw [Set.indicator_of_notMem hne]; exact zero_le
        let F_box : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
          ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal (s : ℝ)) (τ_strip ξ)).toReal))) *
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)
        have hF_box_meas : Measurable F_box := by
          have h1 : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
              ENNReal.ofReal
                (Real.exp (-(θ * (min (ENNReal.ofReal (s : ℝ)) (τ_strip ξ)).toReal))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              ((measurable_const.mul (ENNReal.measurable_toReal.comp
                (measurable_const.min hτ_strip_meas))).neg))
          have h2 : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
              ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊) :=
            ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
              (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
                ((Measure.measurable_coe MeasurableSet.univ).comp
                  measurable_recordValueMeasureLoc))))
          exact h1.mul h2
        have hm_box : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A_box :=
          Measure.measurable_of_measurable_coe _ fun E hE ↦ by
            simp_rw [Measure.restrict_apply hE]
            exact Measure.measurable_coe (hE.inter hA_box)
        have hrew_int : (fun ξ ↦ stripVal (ξ, η)) =
            fun ξ ↦ F_box (ξ.restrict A_box) * W η := by
          funext ξ
          dsimp only [stripVal, F_box]
          rw [dite_eq_left hs]
          change ENNReal.ofReal (Real.exp (-(θ * (min (firstExceedTime b η) (τ_strip ξ)).toReal))) *
              ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc (ξ.restrict A_box) univ).toNNReal⌋₊) *
              W η = _
          rw [hs_eq, hmin_cut ξ]
        rw [hrew_int, lintegral_mul_const _ (by exact hF_box_meas.comp hm_box),
          ← lintegral_map hF_box_meas hm_box, hlaw_box]
        dsimp only [Φ]
        rw [dite_eq_left hs]
      · simp only [stripVal, Φ, hs, ↓reduceDIte, zero_mul, lintegral_zero]
    have hfin_upper_ae : ∀ᵐ η ∂P.map (fun ω ↦ (N ω).restrict S_upper),
        firstExceedTime b η ≠ ∞ := by
      have hmeas_set : MeasurableSet {η : Measure (Set.Ioi (0 : ℝ) × ℝ) |
          firstExceedTime b η ≠ ∞} :=
        (measurableSet_eq_fun (measurable_firstExceedTime b) measurable_const).compl
      rw [ae_map_iff hm_upper.aemeasurable hmeas_set]
      filter_upwards [firstExceedTime_pos_lt_top_ae hN b] with ω hpos
      rw [firstExceedTime_restrict_Ioi]
      exact hpos.2.ne
    have houter_congr :
        (∫⁻ η, (∫⁻ ξ, stripVal (ξ, η) ∂P.map (fun ω ↦ (N ω).restrict S_strip))
            ∂P.map (fun ω ↦ (N ω).restrict S_upper)) =
          ∫⁻ η, Φ ((firstExceedTime b η).toReal) * W η
            ∂P.map (fun ω ↦ (N ω).restrict S_upper) :=
      lintegral_congr_ae (hfin_upper_ae.mono fun η hη ↦ hinner η hη)
    rw [houter_congr]
    have hΦ_meas : Measurable Φ := by
      let H : Measure (Set.Ioi (0 : ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun p ↦
        if hs : 0 < p.2 then
          ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal p.2) (τ_strip p.1)).toReal))) *
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
              (p.1.restrict (Iio ⟨p.2, hs⟩ ×ˢ Ioc a₀ b)) univ).toNNReal⌋₊)
        else 0
      have hH_meas : Measurable H := by
        have h1 : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) × ℝ ↦
            ENNReal.ofReal (Real.exp (-(θ *
              (min (ENNReal.ofReal p.2) (τ_strip p.1)).toReal))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (ENNReal.measurable_toReal.comp
              ((ENNReal.measurable_ofReal.comp measurable_snd).min
                (hτ_strip_meas.comp measurable_fst)))).neg))
        have h2 : Measurable fun p : Measure (Set.Ioi (0 : ℝ) × ℝ) × ℝ ↦
            ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
              (if hs : 0 < p.2 then p.1.restrict (Iio ⟨p.2, hs⟩ ×ˢ Ioc a₀ b) else 0)
                univ).toNNReal⌋₊) :=
          ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
            (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
              ((Measure.measurable_coe MeasurableSet.univ).comp
                (measurable_recordValueMeasureLoc.comp hm_cut)))))
        have hrew : H = fun p ↦ if 0 < p.2 then
            ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal p.2) (τ_strip p.1)).toReal))) *
              ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc
                (if hs : 0 < p.2 then p.1.restrict (Iio ⟨p.2, hs⟩ ×ˢ Ioc a₀ b) else 0)
                  univ).toNNReal⌋₊)
          else 0 := by
          funext p; by_cases hs : 0 < p.2 <;> simp [H, hs]
        rw [hrew]
        exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (h1.mul h2)
          measurable_const
      have hΦ_eq : Φ = fun s ↦ ∫⁻ ξ, H (ξ, s) ∂P.map (fun ω ↦ (N ω).restrict S_strip) := by
        funext s
        by_cases hs : 0 < s
        · let s' : Set.Ioi (0 : ℝ) := ⟨s, hs⟩
          let A_box : Set (Set.Ioi (0 : ℝ) × ℝ) := Iio s' ×ˢ Ioc a₀ b
          have hA_box : MeasurableSet A_box := measurableSet_Iio.prod measurableSet_Ioc
          have hΛ_box_eq : canonicalRecordIntensity.restrict A_box =
              (timeLebesgue.restrict (Iio s')).prod (expValueMeasure.restrict (Ioc a₀ b)) := by
            rw [canonicalRecordIntensity_def, ← Measure.prod_restrict]
          have hΛ_box_fin : IsFiniteMeasure (canonicalRecordIntensity.restrict A_box) := by
            refine ⟨?_⟩
            rw [hΛ_box_eq, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
              Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
          have hm_box : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A_box :=
            Measure.measurable_of_measurable_coe _ fun E hE ↦ by
              simp_rw [Measure.restrict_apply hE]
              exact Measure.measurable_coe (hE.inter hA_box)
          have hlaw_box : (P.map fun ω ↦ (N ω).restrict S_strip).map (fun ξ ↦ ξ.restrict A_box) =
              ((timeLebesgue.restrict (Iio s')).prod
                (expValueMeasure.restrict (Ioc a₀ b))).finitePoissonLawOf := by
            rw [Measure.map_map hm_box hm_strip]
            have hcomp : (fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A_box) ∘
                (fun ω ↦ (N ω).restrict S_strip) = fun ω ↦ (N ω).restrict A_box := by
              funext ω; dsimp only [Function.comp_apply]
              rw [Measure.restrict_restrict hA_box,
                inter_eq_left.mpr (Set.prod_mono (subset_univ _) Subset.rfl)]
            rw [hcomp, ← hΛ_box_eq]
            have hP1 := hN.restrict hA_box
            have hP2 : IsPoissonRandomMeasure
                (canonicalRecordIntensity.restrict A_box).finitePoissonLawOf id
                (canonicalRecordIntensity.restrict A_box) :=
              isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
                Measure.laplaceFunctional_finitePoissonLawOf _ hf
            simpa using hP1.map_eq hP2
          let F_box : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := fun ξ ↦
            ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal s) (τ_strip ξ)).toReal))) *
              ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)
          have hF_box_meas : Measurable F_box := by
            have h1 : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
                ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal s) (τ_strip ξ)).toReal))) :=
              ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                ((measurable_const.mul (ENNReal.measurable_toReal.comp
                  (measurable_const.min hτ_strip_meas))).neg))
            have h2 : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
                ENNReal.ofReal ((u 0) ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊) :=
              ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
                (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
                  ((Measure.measurable_coe MeasurableSet.univ).comp
                    measurable_recordValueMeasureLoc))))
            exact h1.mul h2
          have hmin_cut (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
              min (ENNReal.ofReal s) (τ_strip ξ) =
                min (ENNReal.ofReal s) (τ_strip (ξ.restrict A_box)) := by
            have hle_iff (x : Set.Ioi (0 : ℝ)) (hxs : x ≤ s') :
                ξ (Iio x ×ˢ Ioc a₀ b) = 0 ↔ (ξ.restrict A_box) (Iio x ×ˢ Ioc a₀ b) = 0 := by
              rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc),
                inter_eq_left.mpr (Set.prod_mono (Iio_subset_Iio hxs) Subset.rfl)]
            apply le_antisymm <;> refine le_min (min_le_left _ _) ?_
            · by_cases hlt : ENNReal.ofReal s ≤ τ_strip (ξ.restrict A_box)
              · exact (min_le_left _ _).trans hlt
              · refine (min_le_right _ _).trans (lintegral_mono fun t ↦ ?_)
                by_cases h0 : ξ (Iio t ×ˢ Ioc a₀ b) = 0
                · have hmono : (ξ.restrict A_box) (Iio t ×ˢ Ioc a₀ b) ≤ ξ (Iio t ×ˢ Ioc a₀ b) := by
                    rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc)]
                    exact measure_mono inter_subset_left
                  rw [Set.indicator_of_mem h0,
                    Set.indicator_of_mem (le_antisymm (hmono.trans_eq h0) zero_le)]
                · rw [Set.indicator_of_notMem h0]; exact zero_le
            · by_cases hlt : ENNReal.ofReal s ≤ τ_strip ξ
              · exact (min_le_left _ _).trans hlt
              · have hs_pos : 0 < ξ (Iio s' ×ˢ Ioc a₀ b) := by
                  by_contra h0
                  have h0' : ξ (Iio s' ×ˢ Ioc a₀ b) = 0 := le_antisymm (not_lt.mp h0) zero_le
                  exact hlt ((firstExceedTime_strip_gt_iff ξ s').mpr h0')
                refine (min_le_right _ _).trans (lintegral_mono fun t ↦ ?_)
                by_cases hts : t ≤ s'
                · by_cases h0 : ξ (Iio t ×ˢ Ioc a₀ b) = 0
                  · rw [Set.indicator_of_mem ((hle_iff t hts).mp h0), Set.indicator_of_mem h0]
                  · rw [Set.indicator_of_notMem (mt (hle_iff t hts).mpr h0),
                      Set.indicator_of_notMem h0]
                · have hst : s' ≤ t := (not_le.mp hts).le
                  have hne : (ξ.restrict A_box) (Iio t ×ˢ Ioc a₀ b) ≠ 0 := by
                    rw [Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc),
                      inter_eq_right.mpr (Set.prod_mono (Iio_subset_Iio hst) Subset.rfl)]
                    exact hs_pos.ne'
                  rw [Set.indicator_of_notMem hne]; exact zero_le
          have hH_rew : (fun ξ ↦ H (ξ, s)) = fun ξ ↦ F_box (ξ.restrict A_box) := by
            funext ξ; dsimp only [H, F_box]
            rw [dite_eq_left hs]
            change ENNReal.ofReal (Real.exp (-(θ * (min (ENNReal.ofReal s) (τ_strip ξ)).toReal))) *
                ENNReal.ofReal
                  ((u 0) ^ ⌊(recordValueMeasureLoc (ξ.restrict A_box) univ).toNNReal⌋₊) = _
            rw [hmin_cut ξ]
          rw [hH_rew, ← lintegral_map hF_box_meas hm_box, hlaw_box]
          dsimp only [Φ]
          rw [dite_eq_left hs]
        · simp [Φ, H, hs]
      rw [hΦ_eq]
      let : IsProbabilityMeasure (P.map fun ω ↦ (N ω).restrict S_strip) :=
        (Measure.isProbabilityMeasure_map_iff hm_strip.aemeasurable).mpr inferInstance
      exact hH_meas.lintegral_prod_left'
    have hm_outer : Measurable fun η : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
        Φ ((firstExceedTime b η).toReal) * W η :=
      (hΦ_meas.comp (ENNReal.measurable_toReal.comp (measurable_firstExceedTime b))).mul hW_meas
    rw [lintegral_map hm_outer hm_upper]
    have hrew_P : ∀ᵐ ω ∂P,
        Φ ((firstExceedTime b ((N ω).restrict S_upper)).toReal) * W ((N ω).restrict S_upper) =
          Φ ((tailVec (N ω) 0).toReal) *
            ∏ i : Fin d, ENNReal.ofReal ((u i.succ) ^ ⌊(tailVec (N ω) i.succ).toNNReal⌋₊) := by
      filter_upwards [hN.ae_isLocallyFiniteMeasure] with ω hlf
      rw [firstExceedTime_restrict_Ioi]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let : IsLocallyFiniteMeasure ((N ω).restrict S_upper) := inferInstance
      rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure _]
      change ENNReal.ofReal ((u i.succ) ^ ⌊(recordValueMeasure ((N ω).restrict S_upper)
          (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊) =
        ENNReal.ofReal ((u i.succ) ^ ⌊(recordValueMeasureLoc (N ω)
          (Ioc (a' i.castSucc) (a' i.succ))).toNNReal⌋₊)
      rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure (N ω)]
      have hsub : Ioc (a' i.castSucc) (a' i.succ) ⊆ Ioi b := fun z hz ↦
        lt_of_le_of_lt (ha.monotone (show (1 : Fin (d + 2)) ≤ i.castSucc.succ from
          Nat.succ_le_succ (Nat.zero_le _))) hz.1
      rw [recordValueMeasure_restrict_Ioi_eq (ξ := N ω) measurableSet_Ioc hsub]
    rw [lintegral_congr_ae hrew_P]
    let Ψ : (Fin (d + 1) → ℝ≥0∞) → ℝ≥0∞ := fun x ↦
      Φ ((x 0).toReal) * ∏ i : Fin d, ENNReal.ofReal ((u i.succ) ^ ⌊(x i.succ).toNNReal⌋₊)
    have hΨ_meas : Measurable Ψ :=
      (hΦ_meas.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply 0))).mul
        (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
          (Measurable.of_discrete.comp (Nat.measurable_floor.comp
            (ENNReal.measurable_toNNReal.comp (measurable_pi_apply i.succ)))))
    change ∫⁻ ω, Ψ ((tailVec ∘ N) ω) ∂P = _
    rw [← lintegral_map hΨ_meas (htailVec_meas.comp hN.measurable), hjoint_law]
    let f_coord : (j : Fin (d + 1)) → ℝ≥0∞ → ℝ≥0∞ :=
      Fin.cases (fun y ↦ Φ y.toReal) (fun i y ↦ ENNReal.ofReal ((u i.succ) ^ ⌊y.toNNReal⌋₊))
    have hΨ_prod : ∀ x : Fin (d + 1) → ℝ≥0∞, Ψ x = ∏ j : Fin (d + 1), f_coord j (x j) := fun x ↦ by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hΨ_prod]
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ (fun j ↦ by
      refine Fin.cases ?_ ?_ j
      · exact hΦ_meas.comp ENNReal.measurable_toReal
      · intro i
        exact ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
          (Nat.measurable_floor.comp ENNReal.measurable_toNNReal)))]
    rw [Fin.prod_univ_succ]
    have hfac0 : (∫⁻ y, f_coord 0 y ∂Q_coord 0) =
        ENNReal.ofReal (Real.exp (-a₀) / (θ + Real.exp (-a₀))) *
          ENNReal.ofReal (Real.exp (-(1 - u 0) * (b - a₀))) := by
      change ∫⁻ y, (Φ ∘ ENNReal.toReal) y ∂((expMeasure (Real.exp (-b))).map ENNReal.ofReal) = _
      rw [lintegral_map (hΦ_meas.comp ENNReal.measurable_toReal) ENNReal.measurable_ofReal]
      have hcongr_s : ∀ᵐ s : ℝ ∂expMeasure (Real.exp (-b)), Φ (ENNReal.ofReal s).toReal = Φ s := by
        have hnonneg : ∀ᵐ s : ℝ ∂expMeasure (Real.exp (-b)), 0 ≤ s := by
          rw [ae_iff]
          have hsub : {s : ℝ | ¬ (0 ≤ s)} = Iio 0 := by ext s; simp
          rw [hsub, TauCeti.Probability.expMeasure_eq_withDensity,
            withDensity_apply _ measurableSet_Iio]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem measurableSet_Iio
            fun s hs ↦ ?_)
          simp [exponentialPDF_eq, not_le.mpr hs]
        filter_upwards [hnonneg] with s hs
        rw [ENNReal.toReal_ofReal hs]
      dsimp only [Function.comp_apply]
      rw [lintegral_congr_ae hcongr_s,
        singleStrip_integral_identity hab hθ (hu 0).1 (hu 0).2,
        ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos (-a₀)]))]
    have hfac_succ (i : Fin d) : (∫⁻ y, f_coord i.succ y ∂Q_coord i.succ) =
        ENNReal.ofReal (Real.exp (-(1 - u i.succ) * (a' i.succ - a' i.castSucc))) := by
      let r : ℝ≥0 :=
        ⟨a' i.succ - a' i.castSucc, sub_nonneg.mpr (ha' (Fin.castSucc_lt_succ (i := i))).le⟩
      change ∫⁻ y, ENNReal.ofReal ((u i.succ) ^ ⌊y.toNNReal⌋₊) ∂((poissonMeasure r).map
        (Nat.cast : ℕ → ℝ≥0∞)) = _
      have hm_u : Measurable fun y : ℝ≥0∞ ↦ ENNReal.ofReal ((u i.succ) ^ ⌊y.toNNReal⌋₊) :=
        ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
          (Nat.measurable_floor.comp ENNReal.measurable_toNNReal))
      rw [lintegral_map hm_u Measurable.of_discrete, lintegral_countable']
      have hterm (m : ℕ) :
          ENNReal.ofReal ((u i.succ) ^ ⌊((m : ℝ≥0∞)).toNNReal⌋₊) * poissonMeasure r {m} =
            ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m ! : ℝ) * (u i.succ) ^ m) := by
        rw [ENNReal.toNNReal_natCast, Nat.floor_natCast, poissonMeasure_singleton,
          ← ENNReal.ofReal_mul (pow_nonneg (hu i.succ).1.le m)]
        congr 1; ring
      simp_rw [hterm]
      have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure r (u i.succ)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by
        have hu0 : 0 ≤ u i.succ := (hu i.succ).1.le
        positivity) hsum.summable, hsum.tsum_eq]
      congr 2; change (u i.succ - 1) * (a' i.succ - a' i.castSucc) = _; ring
    rw [hfac0, Fin.prod_univ_succ, mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ hfac_succ i

end CanonicalRecordValuePRM

end ProbabilityTheory
