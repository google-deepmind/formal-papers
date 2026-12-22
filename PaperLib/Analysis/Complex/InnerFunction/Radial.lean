/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.GleasonHardy
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
public import Mathlib.Analysis.Complex.Poisson

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Inner Functions on the Unit Disk: Radial Boundary Maps and Harmonic Measure Dynamics

This module develops the radial boundary and measure-theoretic dynamical theory of inner functions
on the open unit disk $\mathbb{D} = B(0, 1) \subset \mathbb{C}$ under standard Lean axioms,
connecting unit-circle
arc-length measure `Complex.unitCircleMeasure` with `HInftyBanachAlg (ball 0 1)`, Poisson
representations, harmonic measure, Löwner pushforward, nonsingular ergodic theory, and composition
and iteration closure (complementing
`PaperLib.Analysis.Complex.InnerFunction.SchwarzReflection`).

## Main declarations

- **Radial boundary map and Poisson–Fatou bridge**:
  `Complex.integral_unitCircleMeasure_eq_circleAverage`,
  `Complex.map_toCircle_volume_eq_unitCircleMeasure`,
  `Complex.ae_unitCircleMeasure_iff_ae_unitAddCircle`,
  `Complex.innerRadialMap`, `Complex.measurable_innerRadialMap`,
  `Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn`,
  `Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn`,
  `Complex.ae_eq_zero_of_forall_integral_poissonKernel_eq_zero`.
- **Disk inner functions and `HInftyBanachAlg` equivalence**:
  `Complex.IsInnerFunction`, `Complex.isInnerFunction_def`, `Complex.isInnerFunction_iff`,
  `Complex.isInnerFunction_iff_isInnerElement`, `Complex.isInnerFunction_bcfZeroExtend_iff`,
  `Complex.isInnerFunction_of_continuousOn_closedBall`,
  witnesses `Complex.isInnerFunction_id`, `Complex.isInnerFunction_pow`,
  `Complex.isInnerFunction_blaschkeFactor`, `Complex.isInnerFunction_blaschkeProduct`,
  `Complex.not_isInnerFunction_const`, `Complex.not_isInnerFunction_const_zero`,
  `Complex.not_isInnerFunction_half_id`.
- **Harmonic measure, Löwner pushforward, nonsingularity, and composition/iteration**:
  `Complex.diskHarmonicMeasure`, `Complex.diskHarmonicMeasure_zero`,
  `Complex.isProbabilityMeasure_diskHarmonicMeasure`,
  `Complex.diskHarmonicMeasure_eq_zero_iff`, `Complex.integral_diskHarmonicMeasure_eq`,
  `Complex.IsInnerFunction.map_innerRadialMap_diskHarmonicMeasure`,
  `Complex.IsInnerFunction.map_innerRadialMap_unitCircleMeasure`,
  `Complex.IsInnerFunction.isNonsingular_innerRadialMap`,
  `Complex.IsInnerFunction.measurePreserving_innerRadialMap_of_apply_zero`,
  `Complex.IsInnerFunction.conservative_innerRadialMap_of_exists_fixedPt`,
  `Complex.IsInnerFunction.ae_innerRadialMap_comp`, `Complex.IsInnerFunction.comp`,
  `Complex.IsInnerFunction.iterate`, `Complex.IsInnerFunction.ae_innerRadialMap_iterate`,
  `Complex.IsInnerFunction.ae_forall_iterate_mem_unitCircleSet`.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Circle Measure Bridge, Measurable Radial Boundary Map, and Poisson–Fatou Theory -/

section CircleMeasureAndRadialMap

private def innerRadialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma innerRadialSeq_pos (n : ℕ) : 0 < innerRadialSeq n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [innerRadialSeq]; linarith

private lemma innerRadialSeq_lt_one (n : ℕ) : innerRadialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma innerRadialSeq_mul_mem_ball (n : ℕ) {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) :
    (innerRadialSeq n : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (innerRadialSeq_pos n).le,
    mem_unitCircleSet_iff.mp hξ, mul_one]
  exact innerRadialSeq_lt_one n

private lemma tendsto_innerRadialSeq : Tendsto innerRadialSeq atTop (𝓝[<] (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Tendsto innerRadialSeq atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
    (Eventually.of_forall innerRadialSeq_lt_one)

private lemma restrict_unitCircleMeasure_unitCircleSet :
    unitCircleMeasure.restrict unitCircleSet = unitCircleMeasure := by
  ext s hs
  rw [Measure.restrict_apply hs]
  exact measure_congr (ae_mem_unitCircleSet.mono fun x hx ↦ by simp [hx])

/-- Integration against `Complex.unitCircleMeasure` coincides with Mathlib's `Real.circleAverage`
on the unit circle centered at `0`. -/
theorem integral_unitCircleMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂unitCircleMeasure = Real.circleAverage f 0 1 := by
  rw [integral_unitCircleMeasure_eq, Real.circleAverage_def]
  simp_rw [unitCircleParam_eq_circleMap]

private lemma toCircle_measurableEmbedding :
    MeasurableEmbedding (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) := by
  have heq : (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) =
      (fun z : Circle ↦ (z : ℂ)) ∘ AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) := by
    funext t
    simp [AddCircle.homeomorphCircle_apply]
  rw [heq]
  have hc : IsClosed (Submonoid.unitSphere ℂ : Set ℂ) := by
    simpa [Submonoid.unitSphere] using isClosed_sphere (x := (0 : ℂ)) (ε := 1)
  have h1 : MeasurableEmbedding (fun z : Circle ↦ (z : ℂ)) :=
    hc.isClosedEmbedding_subtypeVal.measurableEmbedding
  have h2 : MeasurableEmbedding (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)) :=
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).measurableEmbedding
  exact h1.comp h2

/-- Pushing forward normalized Haar measure on `UnitAddCircle` along `AddCircle.toCircle` recovers
`Complex.unitCircleMeasure`. -/
theorem map_toCircle_volume_eq_unitCircleMeasure :
    Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
      (volume : Measure UnitAddCircle) = unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have : IsProbabilityMeasure (Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
      (volume : Measure UnitAddCircle)) :=
    (Measure.isProbabilityMeasure_map_iff
      toCircle_measurableEmbedding.measurable.aemeasurable).mpr inferInstance
  ext s hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  have h1 : (Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
      (volume : Measure UnitAddCircle) s).toReal =
      ∫ t : UnitAddCircle,
        s.indicator (fun _ : ℂ ↦ (1 : ℝ)) (AddCircle.toCircle t : ℂ) ∂volume := by
    rw [Measure.map_apply toCircle_measurableEmbedding.measurable hs]
    have hpre : (fun t : UnitAddCircle ↦
        s.indicator (fun _ : ℂ ↦ (1 : ℝ)) (AddCircle.toCircle t : ℂ)) =
        ((fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' s).indicator
          (fun _ : UnitAddCircle ↦ (1 : ℝ)) := by
      ext t; by_cases ht : (AddCircle.toCircle t : ℂ) ∈ s <;> simp [ht]
    rw [hpre, integral_indicator (toCircle_measurableEmbedding.measurable hs),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have h2 : (unitCircleMeasure s).toReal =
      ∫ z : ℂ, s.indicator (fun _ : ℂ ↦ (1 : ℝ)) z ∂unitCircleMeasure := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [h1, h2, hvol, integral_unitCircleMeasure_eq_circleAverage]
  have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (s.indicator (fun _ : ℂ ↦ (1 : ℝ))) 0 1
  simpa using htr

/-- Almost-everywhere equivalence between `Complex.unitCircleMeasure` on `ℂ` and normalized Haar
measure `volume` on `UnitAddCircle`. -/
theorem ae_unitCircleMeasure_iff_ae_unitAddCircle {P : ℂ → Prop} :
    (∀ᵐ ξ ∂unitCircleMeasure, P ξ) ↔
      ∀ᵐ t : UnitAddCircle ∂volume, P (AddCircle.toCircle t : ℂ) := by
  rw [← map_toCircle_volume_eq_unitCircleMeasure, toCircle_measurableEmbedding.ae_map_iff]

/-- The measurable radial boundary map `g* : ℂ → ℂ` associated to `g : ℂ → ℂ`. On `unitCircleSet`
it returns the limit along the canonical radial sequence `r_n = 1 - 1 / (n + 2)` when that limit
exists, and `0` otherwise (and `0` outside `unitCircleSet`). It agrees with the full radial limit
at every point of `unitCircleSet` where the radial limit exists, and is Borel measurable whenever
`g` is continuous on `ball 0 1`. -/
def innerRadialMap (g : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  by
    classical
    exact if ξ ∈ unitCircleSet then
      if h : ∃ w : ℂ,
          Tendsto (fun n : ℕ ↦ g (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ξ)) atTop (𝓝 w) then
        h.choose
      else 0
    else 0

/-- Explicit formula for `Complex.innerRadialMap`. -/
theorem innerRadialMap_def (g : ℂ → ℂ) (ξ : ℂ) :
    innerRadialMap g ξ =
      by
        classical
        exact if ξ ∈ unitCircleSet then
          if h : ∃ w : ℂ,
              Tendsto (fun n : ℕ ↦ g (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ξ)) atTop (𝓝 w) then
            h.choose
          else 0
        else 0 := rfl

/-- Outside `unitCircleSet`, `Complex.innerRadialMap g` vanishes identically. -/
@[simp, grind =]
theorem innerRadialMap_of_notMem_unitCircleSet (g : ℂ → ℂ) {ξ : ℂ} (hξ : ξ ∉ unitCircleSet) :
    innerRadialMap g ξ = 0 := by
  classical
  simp [innerRadialMap_def, hξ]

/-- Whenever `g` has radial limit `w` at `ξ ∈ unitCircleSet`, `innerRadialMap g ξ = w`. -/
theorem innerRadialMap_eq_of_tendsto {g : ℂ → ℂ} {ξ w : ℂ} (hξ : ξ ∈ unitCircleSet)
    (h : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w)) :
    innerRadialMap g ξ = w := by
  classical
  have hseq : Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w) :=
    h.comp tendsto_innerRadialSeq
  have hex : ∃ w' : ℂ, Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w') :=
    ⟨w, hseq⟩
  have hval : innerRadialMap g ξ = hex.choose := by
    simp only [innerRadialMap_def, hξ, ↓reduceIte]
    exact dite_eq_left hex
  rw [hval]
  exact tendsto_nhds_unique hex.choose_spec hseq

/-- If `g` is continuous at `ξ ∈ unitCircleSet`, then `innerRadialMap g ξ = g ξ`. -/
theorem innerRadialMap_of_continuousAt {g : ℂ → ℂ} {ξ : ℂ} (hξ : ξ ∈ unitCircleSet)
    (hg : ContinuousAt g ξ) : innerRadialMap g ξ = g ξ := by
  refine innerRadialMap_eq_of_tendsto hξ ?_
  have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
    have hc : Continuous fun r : ℝ ↦ (r : ℂ) * ξ := by fun_prop
    exact (hc.tendsto' 1 ξ (by simp)).mono_left nhdsWithin_le_nhds
  exact hg.tendsto.comp hpath

/-- `Complex.innerRadialMap` depends only on the values of `g` on `ball 0 1`. -/
theorem innerRadialMap_congr_ball {g₁ g₂ : ℂ → ℂ} (hEq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) :
    innerRadialMap g₁ = innerRadialMap g₂ := by
  classical
  funext ξ
  by_cases hξ : ξ ∈ unitCircleSet
  · have hfn : (fun n : ℕ ↦ g₁ ((innerRadialSeq n : ℂ) * ξ)) =
        fun n : ℕ ↦ g₂ ((innerRadialSeq n : ℂ) * ξ) :=
      funext fun n ↦ hEq (innerRadialSeq_mul_mem_ball n hξ)
    simp only [innerRadialMap_def, hξ, ↓reduceIte]
    change (if h : ∃ w : ℂ, Tendsto (fun n : ℕ ↦ g₁ ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w) then
        h.choose else 0) =
      if h : ∃ w : ℂ, Tendsto (fun n : ℕ ↦ g₂ ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w) then
        h.choose else 0
    simp only [hfn]
  · simp [hξ]

/-- Pointwise norm bound on `innerRadialMap g` inherited from a uniform bound on `ball 0 1`. -/
theorem norm_innerRadialMap_le {g : ℂ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) (ξ : ℂ) : ‖innerRadialMap g ξ‖ ≤ M := by
  classical
  by_cases hξ : ξ ∈ unitCircleSet
  · simp only [innerRadialMap_def, hξ, ↓reduceIte]
    split_ifs with hex
    · exact le_of_tendsto hex.choose_spec.norm
        (Eventually.of_forall fun n ↦ hM _ (innerRadialSeq_mul_mem_ball n hξ))
    · simpa using hM0
  · simp [hξ, hM0]

private lemma measurable_ite_of_continuousOn {s : Set ℂ} (hs : MeasurableSet s) {f : ℂ → ℂ}
    (hf : ContinuousOn f s) :
    Measurable (fun z : ℂ ↦ by classical exact if z ∈ s then f z else 0) := by
  classical
  refine measurable_of_isClosed fun C hC ↦ ?_
  obtain ⟨u, hu, hpre⟩ := continuousOn_iff_isClosed.mp hf C hC
  have heq : (fun z : ℂ ↦ if z ∈ s then f z else 0) ⁻¹' C =
      (s ∩ u) ∪ (sᶜ ∩ (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' C) := by
    ext z
    by_cases hz : z ∈ s
    · simp only [mem_preimage, hz, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff,
        not_true_eq_false, false_and, or_false]
      have hmem := Set.ext_iff.mp hpre z
      simpa [hz] using hmem
    · simp [hz]
  rw [heq]
  exact (hs.inter hu.measurableSet).union (hs.compl.inter (measurable_const hC.measurableSet))

/-- For every function `g` continuous on `ball 0 1`, its radial boundary map `innerRadialMap g` is
Borel measurable on `ℂ`. -/
theorem measurable_innerRadialMap {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    Measurable (innerRadialMap g) := by
  classical
  let f : ℕ → ℂ → ℂ := fun n ξ ↦
    if ξ ∈ unitCircleSet then g ((innerRadialSeq n : ℂ) * ξ) else 0
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    have hcont : ContinuousOn (fun ξ : ℂ ↦ g ((innerRadialSeq n : ℂ) * ξ)) unitCircleSet :=
      hg.comp (continuous_const.mul continuous_id).continuousOn fun ξ hξ ↦
        innerRadialSeq_mul_mem_ball n hξ
    exact measurable_ite_of_continuousOn measurableSet_unitCircleSet hcont
  let C : Set ℂ := {ξ : ℂ | ξ ∈ unitCircleSet ∧
    ∃ w : ℂ, Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w)}
  have hC_eq : C = unitCircleSet ∩
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, {ξ : ℂ | dist (f m ξ) (f n ξ) < 1 / ((k : ℝ) + 1)} := by
    ext ξ
    simp only [C, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    refine and_congr_right fun hξ ↦ ?_
    have hcauchy : (∃ w : ℂ, Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w)) ↔
        CauchySeq (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) :=
      ⟨fun ⟨_, hw⟩ ↦ hw.cauchySeq, cauchySeq_tendsto_of_complete⟩
    rw [hcauchy, Metric.cauchySeq_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm n hn ↦ by
        simpa only [f, hξ, ↓reduceIte] using hN m hm n hn⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt : dist (f m ξ) (f n ξ) < 1 / ((k : ℝ) + 1) := hN m hm n hn
      simp only [f, hξ, ↓reduceIte] at hlt
      exact hlt.trans hk
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    refine measurableSet_unitCircleSet.inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_)
    exact measurableSet_lt ((hf_meas m).dist (hf_meas n)) measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n ξ ↦ if ξ ∈ C then f n ξ else 0)
    (fun n ↦ Measurable.ite hC_meas (hf_meas n) measurable_const)
    (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  by_cases hξC : ξ ∈ C
  · rcases hξC with ⟨hξ, hex⟩
    have hmem : ξ ∈ C := ⟨hξ, hex⟩
    have hval : innerRadialMap g ξ = hex.choose := by
      simp only [innerRadialMap_def, hξ, ↓reduceIte]
      exact dite_eq_left hex
    have hfn : (fun n : ℕ ↦ if ξ ∈ C then f n ξ else 0) =
        fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ) := by
      funext n; simp [f, hmem, mem_unitCircleSet_iff.mp hξ]
    rw [hfn, hval]
    exact hex.choose_spec
  · have hzero : innerRadialMap g ξ = 0 := by
      by_cases hξ : ξ ∈ unitCircleSet
      · have hne : ¬ ∃ w : ℂ, Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop (𝓝 w) :=
          fun hex ↦ hξC ⟨hξ, hex⟩
        simp only [innerRadialMap_def, hξ, ↓reduceIte]
        exact dite_eq_right hne
      · simp [hξ]
    simp [hξC, hzero]

/-- **Fatou's radial limit theorem** on `Complex.unitCircleMeasure`: every bounded holomorphic
function on `ball 0 1` admits a radial limit `unitCircleMeasure`-almost everywhere, equal to
`innerRadialMap g`. -/
theorem ae_exists_radial_limit_of_isBoundedHolomorphicOn {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g) :
    ∀ᵐ ξ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap g ξ)) := by
  have hrad : ∀ᵐ ξ ∂unitCircleMeasure, ∃ w : ℂ,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
    rw [ae_unitCircleMeasure_iff_ae_unitAddCircle]
    filter_upwards [fatouRadialLimitProperty (toHInftyBanachAlg hg)] with t ⟨w, hw⟩
    refine ⟨w, (hasRadialBoundaryLimitAt_iff.mp hw).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
      exact hr.2
    rw [bcfZeroExtend_of_mem _ hmem, coe_toHInftyBanachAlg_apply]
  filter_upwards [ae_mem_unitCircleSet, hrad] with ξ hξ ⟨w, hw⟩
  rwa [innerRadialMap_eq_of_tendsto hξ hw]

/-- **Poisson integral representation** for bounded holomorphic functions on `ball 0 1`: every
bounded holomorphic `g` is recovered at `w ∈ ball 0 1` as the Poisson integral of its radial
boundary map `innerRadialMap g` against `unitCircleMeasure`. -/
theorem eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    g w = ∫ ξ, poissonKernel 0 w ξ • innerRadialMap g ξ ∂unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  rcases hg with ⟨hg_diff, M, hM0, hM⟩
  have hK_cont : ContinuousOn (poissonKernel 0 w) unitCircleSet :=
    TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := unitCircleSet) fun h ↦
      (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp h)
  obtain ⟨MK, hMK⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  have hlim_L : Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * w)) atTop (𝓝 (g w)) := by
    have hpath : Tendsto (fun n : ℕ ↦ (innerRadialSeq n : ℂ) * w) atTop (𝓝 w) := by
      have h1 := tendsto_innerRadialSeq.mono_right nhdsWithin_le_nhds
      simpa using (continuous_ofReal.continuousAt.tendsto.comp h1).mul_const w
    exact (hg_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp hpath
  have hlim_R : Tendsto (fun n : ℕ ↦
      ∫ ξ, poissonKernel 0 w ξ • g ((innerRadialSeq n : ℂ) * ξ) ∂unitCircleMeasure) atTop
      (𝓝 (∫ ξ, poissonKernel 0 w ξ • innerRadialMap g ξ ∂unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ MK * M) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hcont : ContinuousOn (fun ξ : ℂ ↦ poissonKernel 0 w ξ • g ((innerRadialSeq n : ℂ) * ξ))
          unitCircleSet :=
        hK_cont.smul (hg_diff.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          fun ξ hξ ↦ innerRadialSeq_mul_mem_ball n hξ)
      exact restrict_unitCircleMeasure_unitCircleSet ▸
        hcont.aestronglyMeasurable measurableSet_unitCircleSet
    · intro n
      filter_upwards [ae_mem_unitCircleSet] with ξ hξ
      rw [norm_smul]
      exact mul_le_mul (hMK ξ hξ) (hM _ (innerRadialSeq_mul_mem_ball n hξ))
        (norm_nonneg _) ((norm_nonneg _).trans (hMK ξ hξ))
    · filter_upwards [ae_exists_radial_limit_of_isBoundedHolomorphicOn ⟨hg_diff, M, hM0, hM⟩]
        with ξ hξ
      exact tendsto_const_nhds.smul (hξ.comp tendsto_innerRadialSeq)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr fun n ↦ ?_)
  have hr0 := innerRadialSeq_pos n
  have hr1 := innerRadialSeq_lt_one n
  have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ g ((innerRadialSeq n : ℂ) * z)) (ball (0 : ℂ) 1) :=
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball 0 one_ne_zero]
      exact hg_diff.comp (by fun_prop) fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
  rw [integral_unitCircleMeasure_eq_circleAverage]
  exact hdiff.circleAverage_poissonKernel_smul hw

private lemma poissonKernel_harnack_le {w ξ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ unitCircleSet) :
    poissonKernel 0 w ξ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hξn : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  rw [poissonKernel_def, sub_zero, sub_zero, hξn, one_pow]
  have hden_ge : 1 - ‖w‖ ≤ ‖ξ - w‖ := by
    have htri := norm_sub_norm_le ξ w
    rwa [hξn] at htri
  have hden_sq : (1 - ‖w‖) ^ 2 ≤ ‖ξ - w‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hw1.le) hden_ge 2
  calc (1 - ‖w‖ ^ 2) / ‖ξ - w‖ ^ 2
      ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (sub_pos.mpr hw1))
          hden_sq
    _ = (1 + ‖w‖) / (1 - ‖w‖) := by
        have hne : 1 - ‖w‖ ≠ 0 := (sub_pos.mpr hw1).ne'
        field_simp [hne]; ring

private lemma poissonKernel_harnack_ge {w ξ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ unitCircleSet) :
    (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel 0 w ξ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hξn : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  rw [poissonKernel_def, sub_zero, sub_zero, hξn, one_pow]
  have hden_le : ‖ξ - w‖ ≤ 1 + ‖w‖ := by
    have htri := norm_sub_le ξ w
    rwa [hξn] at htri
  have hden_pos : 0 < ‖ξ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    subst h; linarith)
  have hden_sq : ‖ξ - w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hden_le 2
  calc (1 - ‖w‖) / (1 + ‖w‖)
      = (1 - ‖w‖ ^ 2) / (1 + ‖w‖) ^ 2 := by
        have hne : 1 + ‖w‖ ≠ 0 := by linarith [norm_nonneg w]
        field_simp [hne]; ring
    _ ≤ (1 - ‖w‖ ^ 2) / ‖ξ - w‖ ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (sq_pos_of_pos hden_pos) hden_sq

private lemma poissonKernel_symm_mul {r : ℝ} {ξ ζ : ℂ} (hξ : ξ ∈ unitCircleSet)
    (hζ : ζ ∈ unitCircleSet) :
    poissonKernel 0 ((r : ℂ) * ζ) ξ = poissonKernel 0 ((r : ℂ) * ξ) ζ := by
  have hξn : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  have hζn : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  rw [poissonKernel_def, poissonKernel_def]
  simp only [sub_zero, norm_mul, hξn, hζn, mul_one]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have h1 : Complex.normSq (ξ - (r : ℂ) * ζ) =
      1 + r ^ 2 - 2 * r * (ξ * starRingEnd ℂ ζ).re := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hξn, hζn]
    have hre1 : (ξ * starRingEnd ℂ ((r : ℂ) * ζ)).re = r * (ξ * starRingEnd ℂ ζ).re := by
      rw [map_mul, Complex.conj_ofReal,
        show ξ * ((r : ℂ) * starRingEnd ℂ ζ) = (r : ℂ) * (ξ * starRingEnd ℂ ζ) by ring,
        Complex.re_ofReal_mul]
    rw [hre1]; ring
  have h2 : Complex.normSq (ζ - (r : ℂ) * ξ) =
      1 + r ^ 2 - 2 * r * (ζ * starRingEnd ℂ ξ).re := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hξn, hζn]
    have hre2 : (ζ * starRingEnd ℂ ((r : ℂ) * ξ)).re = r * (ζ * starRingEnd ℂ ξ).re := by
      rw [map_mul, Complex.conj_ofReal,
        show ζ * ((r : ℂ) * starRingEnd ℂ ξ) = (r : ℂ) * (ζ * starRingEnd ℂ ξ) by ring,
        Complex.re_ofReal_mul]
    rw [hre2]; ring
  rw [h1, h2]
  have hre : (ξ * starRingEnd ℂ ζ).re = (ζ * starRingEnd ℂ ξ).re := by
    have h := Complex.conj_re (ξ * starRingEnd ℂ ζ)
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] at h
    exact h.symm
  rw [hre]

private lemma ae_eq_zero_of_forall_integral_mul_bcf_eq_zero {u : ℂ → ℝ}
    (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ ξ, |u ξ| ≤ M)
    (hzero : ∀ φ : BoundedContinuousFunction ℂ ℝ, ∫ ξ, φ ξ * u ξ ∂unitCircleMeasure = 0) :
    u =ᵐ[unitCircleMeasure] 0 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let uPos : ℂ → ℝ := fun ξ ↦ max (u ξ) 0
  let uNeg : ℂ → ℝ := fun ξ ↦ max (-u ξ) 0
  have huPos_m : Measurable uPos := hu_meas.max measurable_const
  have huNeg_m : Measurable uNeg := hu_meas.neg.max measurable_const
  have huPos_nn : ∀ ξ, 0 ≤ uPos ξ := fun ξ ↦ le_max_right _ _
  have huNeg_nn : ∀ ξ, 0 ≤ uNeg ξ := fun ξ ↦ le_max_right _ _
  have huPos_le : ∀ ξ, uPos ξ ≤ max M 0 := fun ξ ↦
    max_le ((le_abs_self _).trans ((hu_bd ξ).trans (le_max_left _ _))) (le_max_right _ _)
  have huNeg_le : ∀ ξ, uNeg ξ ≤ max M 0 := fun ξ ↦
    max_le ((neg_le_abs _).trans ((hu_bd ξ).trans (le_max_left _ _))) (le_max_right _ _)
  let μPos : Measure ℂ := unitCircleMeasure.withDensity fun ξ ↦ ENNReal.ofReal (uPos ξ)
  let μNeg : Measure ℂ := unitCircleMeasure.withDensity fun ξ ↦ ENNReal.ofReal (uNeg ξ)
  have : IsFiniteMeasure μPos := ⟨by
    rw [withDensity_apply _ .univ]
    calc ∫⁻ ξ in univ, ENNReal.ofReal (uPos ξ) ∂unitCircleMeasure
        ≤ ∫⁻ _ in univ, ENNReal.ofReal (max M 0) ∂unitCircleMeasure :=
          setLIntegral_mono' .univ fun ξ _ ↦ ENNReal.ofReal_le_ofReal (huPos_le ξ)
      _ < ⊤ := by simp⟩
  have : IsFiniteMeasure μNeg := ⟨by
    rw [withDensity_apply _ .univ]
    calc ∫⁻ ξ in univ, ENNReal.ofReal (uNeg ξ) ∂unitCircleMeasure
        ≤ ∫⁻ _ in univ, ENNReal.ofReal (max M 0) ∂unitCircleMeasure :=
          setLIntegral_mono' .univ fun ξ _ ↦ ENNReal.ofReal_le_ofReal (huNeg_le ξ)
      _ < ⊤ := by simp⟩
  have hμeq : μPos = μNeg := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    have hintPos : Integrable (fun ξ ↦ uPos ξ * φ ξ) unitCircleMeasure :=
      Integrable.of_bound (huPos_m.mul φ.continuous.measurable).aestronglyMeasurable
        (max M 0 * ‖φ‖) (Eventually.of_forall fun ξ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (huPos_nn ξ)]
          exact mul_le_mul (huPos_le ξ) (φ.norm_coe_le_norm ξ) (norm_nonneg _) (le_max_right _ _))
    have hintNeg : Integrable (fun ξ ↦ uNeg ξ * φ ξ) unitCircleMeasure :=
      Integrable.of_bound (huNeg_m.mul φ.continuous.measurable).aestronglyMeasurable
        (max M 0 * ‖φ‖) (Eventually.of_forall fun ξ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (huNeg_nn ξ)]
          exact mul_le_mul (huNeg_le ξ) (φ.norm_coe_le_norm ξ) (norm_nonneg _) (le_max_right _ _))
    rw [integral_withDensity_eq_integral_toReal_smul huPos_m.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul huNeg_m.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (huPos_nn _), ENNReal.toReal_ofReal (huNeg_nn _), smul_eq_mul]
    have hsub : ∫ ξ, (uPos ξ * φ ξ - uNeg ξ * φ ξ) ∂unitCircleMeasure = 0 := by
      have hcongr : (fun ξ ↦ uPos ξ * φ ξ - uNeg ξ * φ ξ) = fun ξ ↦ φ ξ * u ξ := by
        funext ξ; dsimp only [uPos, uNeg]
        rcases le_total 0 (u ξ) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [hcongr]; exact hzero φ
    linarith [integral_sub hintPos hintNeg]
  have hae_pos : (fun ξ ↦ ENNReal.ofReal (uPos ξ)) =ᵐ[unitCircleMeasure]
      fun ξ ↦ ENNReal.ofReal (uNeg ξ) :=
    (withDensity_eq_iff_of_sigmaFinite huPos_m.aemeasurable.ennreal_ofReal
      huNeg_m.aemeasurable.ennreal_ofReal).mp hμeq
  filter_upwards [hae_pos] with ξ hξ
  have heq := congrArg ENNReal.toReal hξ
  rw [ENNReal.toReal_ofReal (huPos_nn ξ), ENNReal.toReal_ofReal (huNeg_nn ξ)] at heq
  change u ξ = 0
  rcases le_total 0 (u ξ) with h | h
  · rw [show uPos ξ = u ξ from max_eq_left h,
      show uNeg ξ = 0 from max_eq_right (by linarith)] at heq
    exact heq
  · rw [show uPos ξ = 0 from max_eq_right h,
      show uNeg ξ = -u ξ from max_eq_left (by linarith)] at heq
    linarith

private lemma abs_planarPoissonIntegral_le_norm (φ : BoundedContinuousFunction ℂ ℝ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    |TauCeti.planarPoissonIntegral φ 0 1 w| ≤ ‖φ‖ := by
  rw [abs_le]
  have hlo : -‖φ‖ ≤ TauCeti.planarPoissonIntegral φ 0 1 w := by
    calc -‖φ‖ = TauCeti.planarPoissonIntegral (fun _ ↦ -‖φ‖) 0 1 w :=
          (TauCeti.planarPoissonIntegral_const (by simpa using hw) (-‖φ‖)).symm
      _ ≤ TauCeti.planarPoissonIntegral φ 0 1 w :=
          TauCeti.planarPoissonIntegral_mono (continuousOn_const.circleIntegrable zero_le_one)
            (φ.continuous.continuousOn.circleIntegrable zero_le_one) (by simpa using hw)
            fun ζ _ ↦ neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm ζ)
  have hhi : TauCeti.planarPoissonIntegral φ 0 1 w ≤ ‖φ‖ := by
    calc TauCeti.planarPoissonIntegral φ 0 1 w
        ≤ TauCeti.planarPoissonIntegral (fun _ ↦ ‖φ‖) 0 1 w :=
          TauCeti.planarPoissonIntegral_mono
            (φ.continuous.continuousOn.circleIntegrable zero_le_one)
            (continuousOn_const.circleIntegrable zero_le_one) (by simpa using hw)
            fun ζ _ ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm ζ)
      _ = ‖φ‖ := TauCeti.planarPoissonIntegral_const (by simpa using hw) ‖φ‖
  exact ⟨hlo, hhi⟩

/-- **Poisson kernel uniqueness on `unitCircleMeasure`**: a bounded measurable function on `ℂ`
whose Poisson integral vanishes at every point of `ball 0 1` vanishes `unitCircleMeasure`-a.e. -/
theorem ae_eq_zero_of_forall_integral_poissonKernel_eq_zero {f : ℂ → ℂ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bd : ∀ ξ, ‖f ξ‖ ≤ M)
    (hzero : ∀ w ∈ ball (0 : ℂ) 1, ∫ ξ, poissonKernel 0 w ξ • f ξ ∂unitCircleMeasure = 0) :
    f =ᵐ[unitCircleMeasure] 0 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have htest : ∀ φ : BoundedContinuousFunction ℂ ℝ,
      ∫ ξ, (φ ξ : ℂ) * f ξ ∂unitCircleMeasure = 0 := fun φ ↦ by
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ ξ, (TauCeti.planarPoissonIntegral φ 0 1 ((innerRadialSeq n : ℂ) * ξ) : ℂ) * f ξ
          ∂unitCircleMeasure)
        atTop (𝓝 (∫ ξ, (φ ξ : ℂ) * f ξ ∂unitCircleMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖ * M) ?_
        (integrable_const _) ?_ ?_
      · intro n
        have hcont : ContinuousOn (fun ξ : ℂ ↦
            TauCeti.planarPoissonIntegral φ 0 1 ((innerRadialSeq n : ℂ) * ξ)) unitCircleSet := by
          have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral (c := 0) (R := 1)
            (φ.continuous.continuousOn.circleIntegrable zero_le_one)
          have hcont_ball : ContinuousOn (TauCeti.planarPoissonIntegral φ 0 1) (ball (0 : ℂ) 1) :=
            fun w hw ↦ (hharm w (by
              simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hw).ne)).1.continuousAt
              |>.continuousWithinAt
          exact hcont_ball.comp (continuous_const.mul continuous_id).continuousOn
            fun ξ hξ ↦ innerRadialSeq_mul_mem_ball n hξ
        exact (restrict_unitCircleMeasure_unitCircleSet ▸
          ((Complex.continuous_ofReal.comp_continuousOn hcont).aestronglyMeasurable
            measurableSet_unitCircleSet)).mul hf_meas.aestronglyMeasurable
      · intro n
        filter_upwards [ae_mem_unitCircleSet] with ξ hξ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (abs_planarPoissonIntegral_le_norm φ (innerRadialSeq_mul_mem_ball n hξ))
          (hf_bd ξ) (norm_nonneg _) (norm_nonneg _)
      · filter_upwards [ae_mem_unitCircleSet] with ξ hξ
        have hpath : Tendsto (fun n : ℕ ↦ (innerRadialSeq n : ℂ) * ξ) atTop
            (𝓝[ball (0 : ℂ) 1] ξ) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n ↦ innerRadialSeq_mul_mem_ball n hξ)
          simpa using (continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_innerRadialSeq.mono_right nhdsWithin_le_nhds)).mul_const ξ
        have htend := (TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
          φ.continuous.continuousOn (by simpa [unitCircleSet_def] using hξ)).comp (by
            simpa using hpath)
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp htend).mul tendsto_const_nhds
    have hterm : ∀ n : ℕ,
        ∫ ξ, (TauCeti.planarPoissonIntegral φ 0 1 ((innerRadialSeq n : ℂ) * ξ) : ℂ) * f ξ
          ∂unitCircleMeasure = 0 := fun n ↦ by
      have hr0 := innerRadialSeq_pos n
      have hr1 := innerRadialSeq_lt_one n
      let F : ℂ × ℂ → ℂ := fun p ↦
        (poissonKernel 0 ((innerRadialSeq n : ℂ) * p.1) p.2 * φ p.2 : ℝ) • f p.1
      have hF_int : Integrable F (unitCircleMeasure.prod unitCircleMeasure) := by
        have hK_meas : Measurable (fun p : ℂ × ℂ ↦
            poissonKernel 0 ((innerRadialSeq n : ℂ) * p.1) p.2) := by
          simp_rw [poissonKernel_def]; fun_prop
        have hF_m : AEStronglyMeasurable F (unitCircleMeasure.prod unitCircleMeasure) :=
          ((hK_meas.mul (φ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).smul
            (hf_meas.comp measurable_fst).aestronglyMeasurable
        refine Integrable.of_bound hF_m
          (((1 + innerRadialSeq n) / (1 - innerRadialSeq n) * ‖φ‖) * M) ?_
        have hae_prod : ∀ᵐ p ∂(unitCircleMeasure.prod unitCircleMeasure),
            p.1 ∈ unitCircleSet ∧ p.2 ∈ unitCircleSet :=
          (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitCircleSet).and
            (Measure.quasiMeasurePreserving_snd.ae ae_mem_unitCircleSet)
        filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
        dsimp only [F]
        have hw := innerRadialSeq_mul_mem_ball n hp1
        have hwn : ‖(innerRadialSeq n : ℂ) * p.1‖ = innerRadialSeq n := by
          rw [norm_mul, Complex.norm_of_nonneg hr0.le, mem_unitCircleSet_iff.mp hp1, mul_one]
        have hKnn : 0 ≤ poissonKernel 0 ((innerRadialSeq n : ℂ) * p.1) p.2 :=
          TauCeti.poissonKernel_nonneg (by
            rw [sub_zero, sub_zero, hwn, mem_unitCircleSet_iff.mp hp2]; exact hr1.le)
        have hKbd : ‖poissonKernel 0 ((innerRadialSeq n : ℂ) * p.1) p.2‖ ≤
            (1 + innerRadialSeq n) / (1 - innerRadialSeq n) := by
          rw [Real.norm_of_nonneg hKnn]
          exact (poissonKernel_harnack_le hw hp2).trans_eq (by rw [hwn])
        have hC : 0 ≤ (1 + innerRadialSeq n) / (1 - innerRadialSeq n) :=
          div_nonneg (by linarith) (sub_nonneg.mpr hr1.le)
        rw [norm_smul, norm_mul]
        exact mul_le_mul (mul_le_mul hKbd (φ.norm_coe_le_norm p.2) (norm_nonneg _) hC)
          (hf_bd p.1) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      calc ∫ ξ, (TauCeti.planarPoissonIntegral φ 0 1 ((innerRadialSeq n : ℂ) * ξ) : ℂ) * f ξ
              ∂unitCircleMeasure
          = ∫ ξ, (∫ ζ, F (ξ, ζ) ∂unitCircleMeasure) ∂unitCircleMeasure := by
              refine integral_congr_ae (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
              dsimp only
              rw [TauCeti.planarPoissonIntegral_def, ← integral_unitCircleMeasure_eq_circleAverage]
              simp only [F, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
              rw [integral_mul_const]
              have hofReal : ↑(∫ ζ : ℂ, (poissonKernel 0 ((innerRadialSeq n : ℂ) * ξ) * φ) ζ
                  ∂unitCircleMeasure) =
                  ∫ ζ : ℂ, (poissonKernel 0 ((innerRadialSeq n : ℂ) * ξ) ζ : ℂ) * (φ ζ : ℂ)
                    ∂unitCircleMeasure := by
                have hint_real : Integrable
                    (fun ζ : ℂ ↦ poissonKernel 0 ((innerRadialSeq n : ℂ) * ξ) ζ * φ ζ)
                    unitCircleMeasure := by
                  have hw := innerRadialSeq_mul_mem_ball n hξ
                  have hK_c := TauCeti.continuousOn_poissonKernel (c := 0)
                    (w := (innerRadialSeq n : ℂ) * ξ) (s := unitCircleSet) fun h ↦
                      (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp h)
                  obtain ⟨CK, hCK⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hK_c
                  refine Integrable.of_bound
                    (restrict_unitCircleMeasure_unitCircleSet ▸
                      ((hK_c.mul φ.continuous.continuousOn).aestronglyMeasurable
                        measurableSet_unitCircleSet)) (CK * ‖φ‖) ?_
                  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
                  rw [norm_mul]
                  exact mul_le_mul (hCK ζ hζ) (φ.norm_coe_le_norm ζ) (norm_nonneg _)
                    ((norm_nonneg _).trans (hCK ζ hζ))
                have hc := Complex.ofRealCLM.integral_comp_comm hint_real
                simpa [Complex.ofRealCLM_apply, Pi.mul_def] using hc.symm
              rw [hofReal]
        _ = ∫ ζ, (∫ ξ, F (ξ, ζ) ∂unitCircleMeasure) ∂unitCircleMeasure :=
              integral_integral_swap hF_int
        _ = ∫ ζ, (0 : ℂ) ∂unitCircleMeasure := by
              refine integral_congr_ae (ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_)
              dsimp only
              have hinner : ∫ ξ, F (ξ, ζ) ∂unitCircleMeasure =
                  (φ ζ : ℂ) * ∫ ξ, poissonKernel 0 ((innerRadialSeq n : ℂ) * ζ) ξ • f ξ
                    ∂unitCircleMeasure := by
                rw [← integral_const_mul]
                refine integral_congr_ae (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
                simp only [F, Complex.real_smul, Complex.ofReal_mul,
                  poissonKernel_symm_mul hξ hζ]
                ring
              rw [hinner, hzero _ (innerRadialSeq_mul_mem_ball n hζ), mul_zero]
        _ = 0 := integral_zero _ _
    simp_rw [hterm] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hre : (fun ξ ↦ (f ξ).re) =ᵐ[unitCircleMeasure] 0 :=
    ae_eq_zero_of_forall_integral_mul_bcf_eq_zero (Complex.continuous_re.measurable.comp hf_meas)
      (fun ξ ↦ (Complex.abs_re_le_norm (f ξ)).trans (hf_bd ξ)) fun φ ↦ by
        have hint : Integrable (fun ξ ↦ (φ ξ : ℂ) * f ξ) unitCircleMeasure :=
          Integrable.of_bound
            ((Complex.continuous_ofReal.comp φ.continuous).measurable.aestronglyMeasurable.mul
              hf_meas.aestronglyMeasurable) (‖φ‖ * M) (Eventually.of_forall fun ξ ↦ by
                rw [norm_mul, Complex.norm_real]
                exact mul_le_mul (φ.norm_coe_le_norm ξ) (hf_bd ξ) (norm_nonneg _) (norm_nonneg _))
        have h := congrArg Complex.re (htest φ)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
        simpa using h
  have him : (fun ξ ↦ (f ξ).im) =ᵐ[unitCircleMeasure] 0 :=
    ae_eq_zero_of_forall_integral_mul_bcf_eq_zero (Complex.continuous_im.measurable.comp hf_meas)
      (fun ξ ↦ (Complex.abs_im_le_norm (f ξ)).trans (hf_bd ξ)) fun φ ↦ by
        have hint : Integrable (fun ξ ↦ (φ ξ : ℂ) * f ξ) unitCircleMeasure :=
          Integrable.of_bound
            ((Complex.continuous_ofReal.comp φ.continuous).measurable.aestronglyMeasurable.mul
              hf_meas.aestronglyMeasurable) (‖φ‖ * M) (Eventually.of_forall fun ξ ↦ by
                rw [norm_mul, Complex.norm_real]
                exact mul_le_mul (φ.norm_coe_le_norm ξ) (hf_bd ξ) (norm_nonneg _) (norm_nonneg _))
        have h := congrArg Complex.im (htest φ)
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint] at h
        simpa using h
  filter_upwards [hre, him] with ξ hξre hξim
  exact Complex.ext hξre hξim

end CircleMeasureAndRadialMap

/-! ### Disk Inner Functions, `HInftyBanachAlg` Equivalence, and Concrete Witnesses -/

section InnerFunctionDefs

/-- A holomorphic self-map `g : ℂ → ℂ` of the open unit disk `ball 0 1` is an *inner function* if
it maps `ball 0 1` into `ball 0 1` and admits a radial boundary limit in `unitCircleSet` for
`unitCircleMeasure`-almost every `ξ`. -/
def IsInnerFunction (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w)

/-- Explicit propositional formula for `Complex.IsInnerFunction`. -/
theorem isInnerFunction_def (g : ℂ → ℂ) :
    IsInnerFunction g =
      (DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
          Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w)) := rfl

/-- Definitional characterization of `Complex.IsInnerFunction`. -/
@[simp, grind =]
theorem isInnerFunction_iff {g : ℂ → ℂ} :
    IsInnerFunction g ↔
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
          Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := Iff.rfl

theorem IsInnerFunction.differentiableOn {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg.1

theorem IsInnerFunction.mapsTo {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hg.2.1

theorem IsInnerFunction.ae_radial_limit {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := hg.2.2

theorem IsInnerFunction.norm_lt_one {g : ℂ → ℂ} (hg : IsInnerFunction g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖g z‖ < 1 :=
  mem_ball_zero_iff.mp (hg.mapsTo hz)

theorem IsInnerFunction.isBoundedHolomorphicOn {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
  ⟨hg.differentiableOn, 1, zero_le_one, fun _ hz ↦ (hg.norm_lt_one hz).le⟩

/-- Bundle a disk inner function into `HInftyBanachAlg (ball 0 1)`. -/
def IsInnerFunction.toHInfty {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg hg.isBoundedHolomorphicOn

@[simp, grind =]
theorem IsInnerFunction.coe_toHInfty_apply {g : ℂ → ℂ} (hg : IsInnerFunction g)
    (z : ball (0 : ℂ) 1) : (hg.toHInfty).val z = g z.val := rfl

theorem IsInnerFunction.measurable_innerRadialMap {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    Measurable (innerRadialMap g) :=
  Complex.measurable_innerRadialMap hg.differentiableOn.continuousOn

theorem IsInnerFunction.ae_tendsto_innerRadialMap {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ᵐ ξ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap g ξ)) := by
  filter_upwards [ae_mem_unitCircleSet, hg.ae_radial_limit] with ξ hξ ⟨w, _, hw⟩
  rwa [innerRadialMap_eq_of_tendsto hξ hw]

theorem IsInnerFunction.ae_mem_unitCircleSet_innerRadialMap {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ᵐ ξ ∂unitCircleMeasure, innerRadialMap g ξ ∈ unitCircleSet := by
  filter_upwards [ae_mem_unitCircleSet, hg.ae_radial_limit] with ξ hξ ⟨w, hw_mem, hw⟩
  rwa [innerRadialMap_eq_of_tendsto hξ hw]

theorem IsInnerFunction.ae_norm_innerRadialMap_eq_one {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ᵐ ξ ∂unitCircleMeasure, ‖innerRadialMap g ξ‖ = 1 :=
  hg.ae_mem_unitCircleSet_innerRadialMap.mono fun _ h ↦ mem_unitCircleSet_iff.mp h

theorem IsInnerFunction.congr_ball {g₁ g₂ : ℂ → ℂ} (hg₁ : IsInnerFunction g₁)
    (hEq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) : IsInnerFunction g₂ := by
  refine ⟨hg₁.differentiableOn.congr (fun z hz ↦ (hEq hz).symm),
    fun z hz ↦ by rw [← hEq hz]; exact hg₁.mapsTo hz, ?_⟩
  filter_upwards [ae_mem_unitCircleSet, hg₁.ae_radial_limit] with ξ hξ ⟨w, hw_mem, hw⟩
  refine ⟨w, hw_mem, hw.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  refine hEq ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
    mem_unitCircleSet_iff.mp hξ, mul_one]
  exact hr.2

/-- **Equivalence with `Complex.IsInnerElement` on `HInftyBanachAlg (ball 0 1)`**: a holomorphic
self-map of `ball 0 1` is an inner function if and only if its bundled representative in
`HInftyBanachAlg (ball 0 1)` satisfies `IsInnerElement`. -/
theorem isInnerFunction_iff_isInnerElement {g : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsInnerFunction g ↔
      IsInnerElement (toHInftyBanachAlg (⟨hdiff, 1, zero_le_one,
        fun _ hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩ :
          IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g)) := by
  let hbh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    ⟨hdiff, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩
  have hnorm : ‖toHInftyBanachAlg hbh‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
      (mem_ball_zero_iff.mp (hmaps z.property)).le
  rw [isInnerFunction_iff, isInnerElement_iff, ae_unitCircleMeasure_iff_ae_unitAddCircle]
  have hae_iff : (∀ᵐ t : UnitAddCircle ∂volume,
      ∃ w ∈ unitCircleSet,
        Tendsto (fun r : ℝ ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 w)) ↔
      ∀ᵐ t : UnitAddCircle ∂volume,
        ∃ L : ℂ, HasRadialBoundaryLimitAt (toHInftyBanachAlg hbh) t L ∧ ‖L‖ = 1 := by
    refine ⟨fun h ↦ h.mono fun t ⟨w, hw_mem, hw⟩ ↦ ⟨w, ?_, mem_unitCircleSet_iff.mp hw_mem⟩,
      fun h ↦ h.mono fun t ⟨L, hL, hn⟩ ↦ ⟨L, mem_unitCircleSet_iff.mpr hn, ?_⟩⟩
    · rw [hasRadialBoundaryLimitAt_iff]
      refine hw.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
        exact hr.2
      rw [bcfZeroExtend_of_mem _ hmem, coe_toHInftyBanachAlg_apply]
    · refine (hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
        exact hr.2
      rw [bcfZeroExtend_of_mem _ hmem, coe_toHInftyBanachAlg_apply]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hnorm, hae_iff.mp h⟩, fun ⟨_, h⟩ ↦ ⟨hdiff, hmaps, hae_iff.mpr h⟩⟩

/-- For any `B : HInftyBanachAlg (ball 0 1)`, `bcfZeroExtend B.1` is a disk inner function if and
only if `B` is an inner element of `HInftyBanachAlg (ball 0 1)` mapping `ball 0 1` into
`ball 0 1`. -/
theorem isInnerFunction_bcfZeroExtend_iff (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInnerFunction (bcfZeroExtend B.val) ↔
      IsInnerElement B ∧ MapsTo (bcfZeroExtend B.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  constructor
  · intro h
    have hEq : toHInftyBanachAlg (⟨h.differentiableOn, 1, zero_le_one,
        fun _ hz ↦ (h.norm_lt_one hz).le⟩ :
          IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (bcfZeroExtend B.val)) = B := by
      apply Subtype.ext; ext z
      exact bcfZeroExtend_of_mem B.val z.property
    exact ⟨hEq ▸ (isInnerFunction_iff_isInnerElement h.differentiableOn h.mapsTo).mp h, h.mapsTo⟩
  · rintro ⟨hB, hmaps⟩
    have hdiff := (isBoundedHolomorphicOn_bcfZeroExtend B).1
    have hEq : toHInftyBanachAlg (⟨hdiff, 1, zero_le_one,
        fun _ hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩ :
          IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (bcfZeroExtend B.val)) = B := by
      apply Subtype.ext; ext z
      exact bcfZeroExtend_of_mem B.val z.property
    exact (isInnerFunction_iff_isInnerElement hdiff hmaps).mpr (hEq.symm ▸ hB)

/-- Every holomorphic self-map of `ball 0 1` that extends continuously to `closedBall 0 1` and
maps `unitCircleSet` into `unitCircleSet` is an inner function. -/
theorem isInnerFunction_of_continuousOn_closedBall {g : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hcont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hbdry : MapsTo g unitCircleSet unitCircleSet) : IsInnerFunction g := by
  refine ⟨hdiff, hmaps, ae_mem_unitCircleSet.mono fun ξ hξ ↦ ⟨g ξ, hbdry hξ, ?_⟩⟩
  have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] ξ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun r : ℝ ↦ (r : ℂ) * ξ := by fun_prop
      exact (hc.tendsto' 1 ξ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        mem_unitCircleSet_iff.mp hξ, mul_one]
      exact hr.2.le
  exact (hcont ξ (sphere_subset_closedBall hξ)).tendsto.comp hpath

/-- Positive witness: the identity map `id : ℂ → ℂ` is an inner function. -/
theorem isInnerFunction_id : IsInnerFunction (id : ℂ → ℂ) :=
  isInnerFunction_of_continuousOn_closedBall differentiableOn_id (mapsTo_id _)
    continuous_id.continuousOn (mapsTo_id _)

/-- Positive witness: every positive power `z ↦ z ^ n` (`1 ≤ n`) is an inner function. -/
theorem isInnerFunction_pow {n : ℕ} (hn : 1 ≤ n) : IsInnerFunction (fun z : ℂ ↦ z ^ n) := by
  refine isInnerFunction_of_continuousOn_closedBall (differentiableOn_id.pow n)
    (fun z hz ↦ ?_) (continuous_pow n).continuousOn (fun z hz ↦ ?_)
  · rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  · rw [mem_unitCircleSet_iff, norm_pow, mem_unitCircleSet_iff.mp hz, one_pow]

/-- Positive witness: every Blaschke factor `blaschkeFactor a` with `‖a‖ < 1` is an inner
function. -/
theorem isInnerFunction_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    IsInnerFunction (blaschkeFactor a) := by
  have hA : IsUnitDiscBlaschkeZeros {a} := isUnitDiscBlaschkeZeros_singleton.mpr ha
  have hdiff : DifferentiableOn ℂ (blaschkeFactor a) (closedBall (0 : ℂ) 1) :=
    (differentiableOn_blaschkeProduct_closedBall 1 hA).congr fun z _ ↦ by
      rw [blaschkeProduct_singleton, Circle.coe_one, one_mul]
  exact isInnerFunction_of_continuousOn_closedBall (hdiff.mono ball_subset_closedBall)
    (fun z hz ↦ mem_ball_zero_iff.mpr (norm_blaschkeFactor_lt_one ha hz))
    hdiff.continuousOn
    (fun z hz ↦ mem_unitCircleSet_iff.mpr
      (norm_blaschkeFactor_eq_one ha (by simpa [unitCircleSet_def] using hz)))

/-- Positive witness: every nonconstant finite Blaschke product `blaschkeProduct u A` (`A ≠ 0`
with unit-disc zeros) is an inner function. -/
theorem isInnerFunction_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hAne : A ≠ 0) :
    IsInnerFunction (blaschkeProduct u A) :=
  isInnerFunction_of_continuousOn_closedBall
    (differentiableOn_blaschkeProduct_ball u hA)
    (mapsTo_blaschkeProduct_ball u hA hAne)
    (differentiableOn_blaschkeProduct_closedBall u hA).continuousOn
    (mapsTo_blaschkeProduct_sphere u hA)

/-- Negative witness: no constant function `fun _ ↦ c` is an inner function. -/
theorem not_isInnerFunction_const (c : ℂ) : ¬ IsInnerFunction (fun _ : ℂ ↦ c) := by
  intro hc
  have hlt : ‖c‖ < 1 := hc.norm_lt_one (mem_ball_self zero_lt_one)
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨ξ, w, hw_mem, hw⟩ := hc.ae_radial_limit.exists
  have hcw : c = w := tendsto_nhds_unique tendsto_const_nhds hw
  linarith [hcw ▸ mem_unitCircleSet_iff.mp hw_mem]

/-- Negative witness: the constant zero function is not an inner function. -/
theorem not_isInnerFunction_const_zero : ¬ IsInnerFunction (fun _ : ℂ ↦ (0 : ℂ)) :=
  not_isInnerFunction_const 0

/-- Negative witness: the contraction `z ↦ z / 2` maps `ball 0 1` into `ball 0 1` holomorphically
yet is not an inner function. -/
theorem not_isInnerFunction_half_id : ¬ IsInnerFunction (fun z : ℂ ↦ z / 2) := by
  intro h
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  obtain ⟨ξ, hξ, w, hw_mem, hw⟩ := (ae_mem_unitCircleSet.and h.ae_radial_limit).exists
  have hlim : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ξ) / 2) (𝓝[<] (1 : ℝ)) (𝓝 (ξ / 2)) := by
    have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * ξ) / 2 := by fun_prop
    exact (hc.tendsto' 1 (ξ / 2) (by simp)).mono_left nhdsWithin_le_nhds
  have heq : w = ξ / 2 := tendsto_nhds_unique hw hlim
  have hnorm := mem_unitCircleSet_iff.mp hw_mem
  rw [heq, norm_div, mem_unitCircleSet_iff.mp hξ, Complex.norm_ofNat] at hnorm
  norm_num at hnorm

end InnerFunctionDefs

/-! ### Harmonic Measure, Löwner Pushforward, Nonsingularity, Composition, and Iteration -/

section LownerNonsingularityAndComposition

/-- Harmonic measure on the unit circle viewed from `w ∈ ball 0 1`: the measure with Poisson
kernel density `ζ ↦ poissonKernel 0 w ζ` relative to `Complex.unitCircleMeasure`. -/
def diskHarmonicMeasure (w : ℂ) : Measure ℂ :=
  unitCircleMeasure.withDensity fun ζ ↦ ENNReal.ofReal (poissonKernel 0 w ζ)

/-- Explicit formula for `Complex.diskHarmonicMeasure`. -/
theorem diskHarmonicMeasure_def (w : ℂ) :
    diskHarmonicMeasure w =
      unitCircleMeasure.withDensity fun ζ ↦ ENNReal.ofReal (poissonKernel 0 w ζ) := rfl

private lemma measurable_poissonKernel_zero (w : ℂ) : Measurable (poissonKernel 0 w) := by
  have : poissonKernel 0 w = fun z ↦ (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
    funext (poissonKernel_def 0 w)
  rw [this]; fun_prop

/-- At the origin `0`, harmonic measure coincides with `Complex.unitCircleMeasure`. -/
@[simp, grind =]
theorem diskHarmonicMeasure_zero : diskHarmonicMeasure 0 = unitCircleMeasure := by
  rw [diskHarmonicMeasure_def]
  have hae : (fun ζ ↦ ENNReal.ofReal (poissonKernel 0 0 ζ)) =ᵐ[unitCircleMeasure] 1 :=
    ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
      have hζn : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
      simp [poissonKernel_def, hζn]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- For every `w ∈ ball 0 1`, `diskHarmonicMeasure w` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_diskHarmonicMeasure {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsProbabilityMeasure (diskHarmonicMeasure w) := ⟨by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  rw [diskHarmonicMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ]
  have hint : Integrable (poissonKernel 0 w) unitCircleMeasure := by
    refine Integrable.of_bound (measurable_poissonKernel_zero w).aestronglyMeasurable
      ((1 + ‖w‖) / (1 - ‖w‖)) (ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_)
    have hnn : 0 ≤ poissonKernel 0 w ζ :=
      TauCeti.poissonKernel_nonneg (by
        rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hζ]; exact (mem_ball_zero_iff.mp hw).le)
    rw [Real.norm_of_nonneg hnn]
    exact poissonKernel_harnack_le hw hζ
  have hnn_ae : 0 ≤ᵐ[unitCircleMeasure] poissonKernel 0 w :=
    ae_mem_unitCircleSet.mono fun ζ hζ ↦
      TauCeti.poissonKernel_nonneg (by
        rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hζ]; exact (mem_ball_zero_iff.mp hw).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_ae,
    integral_unitCircleMeasure_eq_circleAverage,
    TauCeti.circleAverage_poissonKernel (by simpa using hw), ENNReal.ofReal_one]⟩

/-- Lower Harnack comparison: `((1 - ‖w‖) / (1 + ‖w‖)) * λ(s) ≤ ω_w(s)` for every `w ∈ ball 0 1`
and measurable set `s`. -/
theorem mul_unitCircleMeasure_le_diskHarmonicMeasure {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ENNReal.ofReal ((1 - ‖w‖) / (1 + ‖w‖)) * unitCircleMeasure s ≤ diskHarmonicMeasure w s := by
  rw [diskHarmonicMeasure_def, withDensity_apply _ hs]
  have hsub : ∫⁻ _ in s, ENNReal.ofReal ((1 - ‖w‖) / (1 + ‖w‖)) ∂unitCircleMeasure ≤
      ∫⁻ ζ in s, ENNReal.ofReal (poissonKernel 0 w ζ) ∂unitCircleMeasure := by
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ _
    exact ENNReal.ofReal_le_ofReal (poissonKernel_harnack_ge hw hζ)
  simpa [setLIntegral_const] using hsub

/-- Upper Harnack comparison: `ω_w(s) ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * λ(s)` for every `w ∈ ball 0 1`
and measurable set `s`. -/
theorem diskHarmonicMeasure_le_mul_unitCircleMeasure {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {s : Set ℂ} (hs : MeasurableSet s) :
    diskHarmonicMeasure w s ≤ ENNReal.ofReal ((1 + ‖w‖) / (1 - ‖w‖)) * unitCircleMeasure s := by
  rw [diskHarmonicMeasure_def, withDensity_apply _ hs]
  have hsub : ∫⁻ ζ in s, ENNReal.ofReal (poissonKernel 0 w ζ) ∂unitCircleMeasure ≤
      ∫⁻ _ in s, ENNReal.ofReal ((1 + ‖w‖) / (1 - ‖w‖)) ∂unitCircleMeasure := by
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ _
    exact ENNReal.ofReal_le_ofReal (poissonKernel_harnack_le hw hζ)
  simpa [setLIntegral_const] using hsub

/-- Harmonic measure `diskHarmonicMeasure w` (`w ∈ ball 0 1`) and `unitCircleMeasure` have the
same measurable null sets. -/
theorem diskHarmonicMeasure_eq_zero_iff {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {s : Set ℂ} (hs : MeasurableSet s) :
    diskHarmonicMeasure w s = 0 ↔ unitCircleMeasure s = 0 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlo_pos : 0 < ENNReal.ofReal ((1 - ‖w‖) / (1 + ‖w‖)) :=
    ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hw1) (by linarith [norm_nonneg w]))
  constructor
  · intro h0
    have hmul := (mul_unitCircleMeasure_le_diskHarmonicMeasure hw hs).trans_eq h0
    exact (mul_eq_zero.mp (le_antisymm hmul bot_le)).resolve_left hlo_pos.ne'
  · intro h0
    have hmul := diskHarmonicMeasure_le_mul_unitCircleMeasure hw hs
    rw [h0, mul_zero] at hmul
    exact le_antisymm hmul bot_le

/-- Integration of any `ℂ`-valued function against `diskHarmonicMeasure w` equals the Poisson
integral against `unitCircleMeasure`. -/
theorem integral_diskHarmonicMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (f : ℂ → E) :
    ∫ ξ, f ξ ∂diskHarmonicMeasure w =
      ∫ ξ, poissonKernel 0 w ξ • f ξ ∂unitCircleMeasure := by
  rw [diskHarmonicMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_poissonKernel_zero w).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
  dsimp only
  have hnn : 0 ≤ poissonKernel 0 w ξ :=
    TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hξ]; exact (mem_ball_zero_iff.mp hw).le)
  rw [ENNReal.toReal_ofReal hnn]

/-- **Löwner's harmonic-measure pushforward theorem**: for any inner function `g` and any
`w ∈ ball 0 1`, pushing forward `diskHarmonicMeasure w` by the radial boundary map
`innerRadialMap g` yields `diskHarmonicMeasure (g w)`. -/
theorem IsInnerFunction.map_innerRadialMap_diskHarmonicMeasure {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Measure.map (innerRadialMap g) (diskHarmonicMeasure w) = diskHarmonicMeasure (g w) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
    isProbabilityMeasure_diskHarmonicMeasure hw
  have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
    isProbabilityMeasure_diskHarmonicMeasure (hg.mapsTo hw)
  have : IsProbabilityMeasure (Measure.map (innerRadialMap g) (diskHarmonicMeasure w)) :=
    (Measure.isProbabilityMeasure_map_iff
      hg.measurable_innerRadialMap.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  rw [integral_map hg.measurable_innerRadialMap.aemeasurable
      φ.continuous.aestronglyMeasurable,
    integral_diskHarmonicMeasure_eq hw, integral_diskHarmonicMeasure_eq (hg.mapsTo hw)]
  let u : ℂ → ℝ := TauCeti.planarPoissonIntegral φ 0 1
  have hF_an : AnalyticOnNhd ℂ
      (fun z ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1)
      (ball (0 : ℂ) 1) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul
      ((Complex.continuous_ofReal.comp φ.continuous).continuousOn.circleIntegrable
        zero_le_one)).mono fun z hz hzs ↦
      (mem_ball_zero_iff.mp hz).ne (by simpa [mem_sphere_zero_iff_norm] using hzs)
  have hu_eq_re : ∀ z ∈ ball (0 : ℂ) 1,
      u z = (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1).re :=
    fun z hz ↦ by
      dsimp only [u]
      rw [TauCeti.planarPoissonIntegral_def,
        re_circleAverage_herglotzRieszKernel_smul
          (φ.continuous.continuousOn.circleIntegrable zero_le_one)
          (by simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hz).ne)]
      exact Real.circleAverage_congr_sphere fun ζ _ ↦ by
        simp [poissonKernel_eq_re_herglotzRieszKernel]
  have hug_harm : InnerProductSpace.HarmonicOnNhd (u ∘ g) (ball (0 : ℂ) 1) := by
    intro z hz
    have hcomp : AnalyticAt ℂ
        (fun y ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 (g y) ζ • (φ ζ : ℂ)) 0 1) z :=
      (hF_an (g z) (hg.mapsTo hz)).comp ((hg.differentiableOn.analyticOnNhd isOpen_ball) z hz)
    have heq : (u ∘ g) =ᶠ[𝓝 z] fun y ↦
        (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 (g y) ζ • (φ ζ : ℂ)) 0 1).re := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hu_eq_re (g y) (hg.mapsTo hy)
    exact (harmonicAt_congr_nhds heq).mpr hcomp.harmonicAt_re
  have hlim_L : Tendsto (fun n : ℕ ↦ u (g ((innerRadialSeq n : ℂ) * w))) atTop (𝓝 (u (g w))) := by
    have hpath : Tendsto (fun n : ℕ ↦ (innerRadialSeq n : ℂ) * w) atTop (𝓝 w) := by
      simpa using (continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_innerRadialSeq.mono_right nhdsWithin_le_nhds)).mul_const w
    exact (hug_harm w hw).1.continuousAt.tendsto.comp hpath
  have hlim_R : Tendsto (fun n : ℕ ↦
      ∫ ξ, poissonKernel 0 w ξ * u (g ((innerRadialSeq n : ℂ) * ξ)) ∂unitCircleMeasure) atTop
      (𝓝 (∫ ξ, poissonKernel 0 w ξ * φ (innerRadialMap g ξ) ∂unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ((1 + ‖w‖) / (1 - ‖w‖)) * ‖φ‖) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have hcont : ContinuousOn (fun ξ : ℂ ↦
          poissonKernel 0 w ξ * u (g ((innerRadialSeq n : ℂ) * ξ))) unitCircleSet := by
        have hK := TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := unitCircleSet)
          fun h ↦ (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp h)
        have hug_c : ContinuousOn (u ∘ g) (ball (0 : ℂ) 1) :=
          fun z hz ↦ (hug_harm z hz).1.continuousAt.continuousWithinAt
        exact hK.mul (hug_c.comp (continuous_const.mul continuous_id).continuousOn
          fun ξ hξ ↦ innerRadialSeq_mul_mem_ball n hξ)
      exact restrict_unitCircleMeasure_unitCircleSet ▸
        (hcont.aestronglyMeasurable measurableSet_unitCircleSet)
    · intro n
      filter_upwards [ae_mem_unitCircleSet] with ξ hξ
      have hKnn : 0 ≤ poissonKernel 0 w ξ :=
        TauCeti.poissonKernel_nonneg (by
          rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hξ]; exact (mem_ball_zero_iff.mp hw).le)
      have hC : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
        div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
      rw [norm_mul, Real.norm_of_nonneg hKnn, Real.norm_eq_abs]
      exact mul_le_mul (poissonKernel_harnack_le hw hξ)
        (abs_planarPoissonIntegral_le_norm φ (hg.mapsTo (innerRadialSeq_mul_mem_ball n hξ)))
        (abs_nonneg _) hC
    · filter_upwards [ae_mem_unitCircleSet, hg.ae_tendsto_innerRadialMap,
        hg.ae_mem_unitCircleSet_innerRadialMap] with ξ hξ htend hmem
      have hpath : Tendsto (fun n : ℕ ↦ g ((innerRadialSeq n : ℂ) * ξ)) atTop
          (𝓝[ball (0 : ℂ) 1] (innerRadialMap g ξ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (htend.comp tendsto_innerRadialSeq)
          (Eventually.of_forall fun n ↦ hg.mapsTo (innerRadialSeq_mul_mem_ball n hξ))
      have hu_lim : Tendsto (fun n : ℕ ↦ u (g ((innerRadialSeq n : ℂ) * ξ))) atTop
          (𝓝 (φ (innerRadialMap g ξ))) :=
        (TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) φ.continuous.continuousOn
          (by simpa [unitCircleSet_def] using hmem)).comp (by simpa using hpath)
      exact tendsto_const_nhds.mul hu_lim
  have heq : u (g w) = ∫ ξ, poissonKernel 0 w ξ * φ (innerRadialMap g ξ) ∂unitCircleMeasure := by
    refine tendsto_nhds_unique hlim_L (hlim_R.congr fun n ↦ ?_)
    have hr0 := innerRadialSeq_pos n
    have hr1 := innerRadialSeq_lt_one n
    have hharm_r : InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ u (g ((innerRadialSeq n : ℂ) * z)))
        (closedBall (0 : ℂ) 1) := by
      intro z hz
      have hmz : (innerRadialSeq n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
      have hscale : AnalyticAt ℂ (fun y : ℂ ↦ (innerRadialSeq n : ℂ) * y) z :=
        analyticAt_const.mul analyticAt_id
      have hcomp := ((hF_an (g ((innerRadialSeq n : ℂ) * z)) (hg.mapsTo hmz)).comp
        ((hg.differentiableOn.analyticOnNhd isOpen_ball) _ hmz)).comp hscale
      have hopen : IsOpen ((fun y : ℂ ↦ (innerRadialSeq n : ℂ) * y) ⁻¹' ball (0 : ℂ) 1) :=
        isOpen_ball.preimage (continuous_const.mul continuous_id)
      have heq_loc : (fun y : ℂ ↦ u (g ((innerRadialSeq n : ℂ) * y))) =ᶠ[𝓝 z]
          fun y ↦ (Real.circleAverage
            (fun ζ ↦ herglotzRieszKernel 0 (g ((innerRadialSeq n : ℂ) * y)) ζ • (φ ζ : ℂ))
            0 1).re := by
        filter_upwards [hopen.mem_nhds hmz] with y hy
        exact hu_eq_re (g ((innerRadialSeq n : ℂ) * y)) (hg.mapsTo hy)
      exact (harmonicAt_congr_nhds heq_loc).mpr hcomp.harmonicAt_re
    rw [integral_unitCircleMeasure_eq_circleAverage]
    have hca := hharm_r.circleAverage_poissonKernel_smul (by simpa using hw)
    simpa only [Pi.mul_def, smul_eq_mul] using hca
  have hu_gw : u (g w) = ∫ ξ, poissonKernel 0 (g w) ξ • φ ξ ∂unitCircleMeasure := by
    dsimp only [u]
    rw [TauCeti.planarPoissonIntegral_def, ← integral_unitCircleMeasure_eq_circleAverage]
    rfl
  simpa only [smul_eq_mul, hu_gw] using heq.symm

/-- Pushforward of `Complex.unitCircleMeasure` by `innerRadialMap g` equals harmonic measure at
`g 0`. -/
theorem IsInnerFunction.map_innerRadialMap_unitCircleMeasure {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    Measure.map (innerRadialMap g) unitCircleMeasure = diskHarmonicMeasure (g 0) := by
  simpa [diskHarmonicMeasure_zero] using
    hg.map_innerRadialMap_diskHarmonicMeasure (mem_ball_self zero_lt_one)

/-- **Nonsingularity of inner boundary maps**: for every inner function `g`, its radial boundary
map `innerRadialMap g` is nonsingular with respect to `Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.isNonsingular_innerRadialMap {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    IsNonsingular (innerRadialMap g) unitCircleMeasure := by
  refine ⟨hg.measurable_innerRadialMap, fun s hs ↦ ?_⟩
  rw [← Measure.map_apply hg.measurable_innerRadialMap hs,
    hg.map_innerRadialMap_unitCircleMeasure]
  exact diskHarmonicMeasure_eq_zero_iff (hg.mapsTo (mem_ball_self zero_lt_one)) hs

/-- Every inner function fixing the origin (`g 0 = 0`) has a measure-preserving radial boundary
map on `(ℂ, unitCircleMeasure)`. -/
theorem IsInnerFunction.measurePreserving_innerRadialMap_of_apply_zero {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (h0 : g 0 = 0) :
    MeasurePreserving (innerRadialMap g) unitCircleMeasure unitCircleMeasure :=
  ⟨hg.measurable_innerRadialMap, by
    rw [hg.map_innerRadialMap_unitCircleMeasure, h0, diskHarmonicMeasure_zero]⟩

/-- **Conservativity (recurrence) of elliptic inner functions**: if an inner function `g` has an
interior fixed point `p ∈ ball 0 1`, then `innerRadialMap g` is conservative with respect to
`Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.conservative_innerRadialMap_of_exists_fixedPt {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) (hfix : g p = p) :
    Conservative (innerRadialMap g) unitCircleMeasure := by
  have : IsProbabilityMeasure (diskHarmonicMeasure p) :=
    isProbabilityMeasure_diskHarmonicMeasure hp
  have hmp : MeasurePreserving (innerRadialMap g) (diskHarmonicMeasure p) (diskHarmonicMeasure p) :=
    ⟨hg.measurable_innerRadialMap, by
      rw [hg.map_innerRadialMap_diskHarmonicMeasure hp, hfix]⟩
  have hcons := hmp.conservative
  exact ⟨hg.isNonsingular_innerRadialMap.quasiMeasurePreserving, fun s hs hs0 ↦
    hcons.exists_mem_iterate_mem' hs fun hω0 ↦ hs0 ((diskHarmonicMeasure_eq_zero_iff hp hs).mp hω0)⟩

/-- **Chain rule for radial boundary maps**: if `g` is an inner function and `h` is bounded
holomorphic on `ball 0 1`, then `(h ∘ g)* = h* ∘ g*` `unitCircleMeasure`-almost everywhere. -/
theorem IsInnerFunction.ae_innerRadialMap_comp {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h) (hg : IsInnerFunction g) :
    innerRadialMap (h ∘ g) =ᵐ[unitCircleMeasure] innerRadialMap h ∘ innerRadialMap g := by
  rcases hh with ⟨hh_diff, M, hM0, hM⟩
  have hhg_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (h ∘ g) :=
    ⟨hh_diff.comp hg.differentiableOn hg.mapsTo, M, hM0, fun z hz ↦ hM (g z) (hg.mapsTo hz)⟩
  have hmeas_diff : Measurable
      (fun ξ ↦ innerRadialMap (h ∘ g) ξ - innerRadialMap h (innerRadialMap g ξ)) :=
    (Complex.measurable_innerRadialMap hhg_bh.1.continuousOn).sub
      ((Complex.measurable_innerRadialMap hh_diff.continuousOn).comp hg.measurable_innerRadialMap)
  have hbd_diff : ∀ ξ, ‖innerRadialMap (h ∘ g) ξ - innerRadialMap h (innerRadialMap g ξ)‖ ≤ 2 * M :=
    fun ξ ↦ (norm_sub_le _ _).trans <| by
      have h1 : ‖innerRadialMap (h ∘ g) ξ‖ ≤ M :=
        norm_innerRadialMap_le hM0 (fun z hz ↦ hM (g z) (hg.mapsTo hz)) ξ
      have h2 := norm_innerRadialMap_le hM0 hM (innerRadialMap g ξ)
      linarith
  have hzero : ∀ w ∈ ball (0 : ℂ) 1,
      ∫ ξ, poissonKernel 0 w ξ •
        (innerRadialMap (h ∘ g) ξ -
          innerRadialMap h (innerRadialMap g ξ)) ∂unitCircleMeasure = 0 := by
    intro w hw
    have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
    have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
      isProbabilityMeasure_diskHarmonicMeasure hw
    have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
      isProbabilityMeasure_diskHarmonicMeasure (hg.mapsTo hw)
    have hK_bd : ∀ ξ ∈ unitCircleSet, ‖poissonKernel 0 w ξ‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) := fun ξ hξ ↦ by
      have hnn : 0 ≤ poissonKernel 0 w ξ :=
        TauCeti.poissonKernel_nonneg (by
          rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hξ]; exact (mem_ball_zero_iff.mp hw).le)
      rw [Real.norm_of_nonneg hnn]
      exact poissonKernel_harnack_le hw hξ
    have hC : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
      div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
    have hint1 : Integrable (fun ξ ↦ poissonKernel 0 w ξ • innerRadialMap (h ∘ g) ξ)
        unitCircleMeasure :=
      Integrable.of_bound
        ((measurable_poissonKernel_zero w).aestronglyMeasurable.smul
          (Complex.measurable_innerRadialMap hhg_bh.1.continuousOn).aestronglyMeasurable)
        (((1 + ‖w‖) / (1 - ‖w‖)) * M) (ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hK_bd ξ hξ)
            (norm_innerRadialMap_le hM0 (fun z hz ↦ hM (g z) (hg.mapsTo hz)) ξ)
            (norm_nonneg _) hC)
    have hint2 : Integrable (fun ξ ↦ poissonKernel 0 w ξ • innerRadialMap h (innerRadialMap g ξ))
        unitCircleMeasure :=
      Integrable.of_bound
        ((measurable_poissonKernel_zero w).aestronglyMeasurable.smul
          ((Complex.measurable_innerRadialMap hh_diff.continuousOn).comp
            hg.measurable_innerRadialMap).aestronglyMeasurable)
        (((1 + ‖w‖) / (1 - ‖w‖)) * M) (ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hK_bd ξ hξ) (norm_innerRadialMap_le hM0 hM (innerRadialMap g ξ))
            (norm_nonneg _) hC)
    have h1 : ∫ ξ, poissonKernel 0 w ξ • innerRadialMap (h ∘ g) ξ ∂unitCircleMeasure = h (g w) :=
      (eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn hhg_bh hw).symm
    have h2 : ∫ ξ, poissonKernel 0 w ξ • innerRadialMap h (innerRadialMap g ξ) ∂unitCircleMeasure =
        h (g w) := by
      have hmap := integral_map (μ := diskHarmonicMeasure w)
        hg.measurable_innerRadialMap.aemeasurable
        (Complex.measurable_innerRadialMap hh_diff.continuousOn).aestronglyMeasurable
      have hlhs :
          ∫ ξ, poissonKernel 0 w ξ • innerRadialMap h (innerRadialMap g ξ) ∂unitCircleMeasure =
          ∫ ξ, innerRadialMap h (innerRadialMap g ξ) ∂diskHarmonicMeasure w :=
        (integral_diskHarmonicMeasure_eq hw (innerRadialMap h ∘ innerRadialMap g)).symm
      rw [hlhs, ← hmap, hg.map_innerRadialMap_diskHarmonicMeasure hw,
        integral_diskHarmonicMeasure_eq (hg.mapsTo hw) (innerRadialMap h)]
      exact (eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
        ⟨hh_diff, M, hM0, hM⟩ (hg.mapsTo hw)).symm
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, h1, h2, sub_self]
  have hae := ae_eq_zero_of_forall_integral_poissonKernel_eq_zero hmeas_diff hbd_diff hzero
  filter_upwards [hae] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- **Composition closure of inner functions**: if `h` and `g` are inner functions, then `h ∘ g`
is an inner function. -/
theorem IsInnerFunction.comp {h g : ℂ → ℂ} (hh : IsInnerFunction h) (hg : IsInnerFunction g) :
    IsInnerFunction (h ∘ g) := by
  have hhg_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (h ∘ g) :=
    ⟨hh.differentiableOn.comp hg.differentiableOn hg.mapsTo, 1, zero_le_one,
      fun z hz ↦ (hh.norm_lt_one (hg.mapsTo hz)).le⟩
  refine ⟨hh.differentiableOn.comp hg.differentiableOn hg.mapsTo,
    hh.mapsTo.comp hg.mapsTo, ?_⟩
  have hqmp := hg.isNonsingular_innerRadialMap.quasiMeasurePreserving
  have hmem_comp : ∀ᵐ ξ ∂unitCircleMeasure, innerRadialMap h (innerRadialMap g ξ) ∈ unitCircleSet :=
    hqmp.ae hh.ae_mem_unitCircleSet_innerRadialMap
  filter_upwards [ae_exists_radial_limit_of_isBoundedHolomorphicOn hhg_bh,
    hg.ae_innerRadialMap_comp hh.isBoundedHolomorphicOn, hmem_comp] with ξ hrad heq hmem
  exact ⟨innerRadialMap (h ∘ g) ξ, by simpa [heq] using hmem, hrad⟩

/-- **Iterate closure of inner functions**: every iterate `g^[n]` (`n : ℕ`) of an inner function
`g` is an inner function. -/
theorem IsInnerFunction.iterate {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ n : ℕ, IsInnerFunction (g^[n])
  | 0 => isInnerFunction_id
  | n + 1 => by
      rw [Function.iterate_succ]
      exact (hg.iterate n).comp hg

/-- **Iterate equivariance of radial boundary maps**: for every inner function `g` and `n : ℕ`,
`(g^[n])* = (g*)^[n]` `unitCircleMeasure`-almost everywhere. -/
theorem IsInnerFunction.ae_innerRadialMap_iterate {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ n : ℕ, innerRadialMap (g^[n]) =ᵐ[unitCircleMeasure] (innerRadialMap g)^[n]
  | 0 => ae_mem_unitCircleSet.mono fun ξ hξ ↦ innerRadialMap_of_continuousAt hξ continuousAt_id
  | n + 1 => by
      have ih := hg.ae_innerRadialMap_iterate n
      have hqmp := hg.isNonsingular_innerRadialMap.quasiMeasurePreserving
      have hcomp := hg.ae_innerRadialMap_comp (hg.iterate n).isBoundedHolomorphicOn
      rw [Function.iterate_succ, Function.iterate_succ]
      filter_upwards [hcomp, hqmp.ae ih] with ξ h1 h2
      simpa [Function.comp_apply, h2] using h1

/-- For `unitCircleMeasure`-almost every `ξ`, the full forward orbit `(innerRadialMap g)^[n] ξ`
remains on `unitCircleSet` and agrees with `innerRadialMap (g^[n]) ξ` for all `n : ℕ`. -/
theorem IsInnerFunction.ae_forall_iterate_mem_unitCircleSet {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    ∀ᵐ ξ ∂unitCircleMeasure, ∀ n : ℕ,
      (innerRadialMap g)^[n] ξ ∈ unitCircleSet ∧
        innerRadialMap (g^[n]) ξ = (innerRadialMap g)^[n] ξ := by
  rw [ae_all_iff]
  intro n
  have hmem := (hg.iterate n).ae_mem_unitCircleSet_innerRadialMap
  filter_upwards [hmem, hg.ae_innerRadialMap_iterate n] with ξ hξ heq
  exact ⟨heq ▸ hξ, heq⟩

end LownerNonsingularityAndComposition

end Complex
