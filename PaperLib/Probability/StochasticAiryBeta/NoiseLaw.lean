module

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.RandomMatrixUniversality.AiryNoiseLimit
public import PaperLib.Probability.StochasticAiryBeta.Spectrum
public import Mathlib.Probability.CDF

import PaperLib.Probability.BrownianMotion.Bridge
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Cdf

/-!
# Path-Law Invariance, Atomlessness, and Tracy--Widom β Law for the Stochastic Airy Operator

Defines the Tracy--Widom `β` probability measure `twBetaLaw β` on `ℝ` as the pushforward of
`-Λ_0^β` under standard Brownian motion, proves Borel measurability and almost-sure admissibility
on the canonical continuous-path Wiener space `C(ℝ≥0, ℝ)` (`canonicalWienerMeasure`), establishes
full distributional invariance for arbitrary `IsBrownianReal` realizations, proves atomlessness
and continuity of `cdf (twBetaLaw β)` for all `β > 0` via Brownian bridge gluing and strict ramp
monotonicity, and derives the joint independent centered Gaussian law of the Wiener--Airy
quadratic integrals `wienerAiryQuadIntegral` on pairwise interior-disjoint compactly supported
intervals.

## Main declarations

* `ProbabilityTheory.measurableSet_isAdmissibleNoise_nat_continuousMap`,
  `ProbabilityTheory.measurableSet_admissible_continuousMap`,
  `ProbabilityTheory.ae_admissible_canonicalWienerMeasure`: Borel admissibility on `C(ℝ≥0, ℝ)`.
* `ProbabilityTheory.measurable_airyPathEigenvalue_continuousMap_add_ramp`,
  `ProbabilityTheory.measurable_betaAiryPathEigenvalue_continuousMap`,
  `ProbabilityTheory.measurable_betaAiryPathEigenvalue_airyWienerPath`: Borel measurability of
  `betaAiryPathEigenvalue` on `C(ℝ≥0, ℝ)` and on `ℕ → C(unitInterval, ℝ)`.
* `ProbabilityTheory.twBetaLaw`, `ProbabilityTheory.instIsProbabilityMeasureTwBetaLaw`: the
  Tracy--Widom `β` law on `ℝ`.
* `ProbabilityTheory.brownianToContinuousMap`, `ProbabilityTheory.IsBrownianReal.ae_admissible`,
  `ProbabilityTheory.IsBrownianReal.map_path_eq_canonicalWienerMeasure`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_betaAiryPathEigenvalue_seq`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_neg_betaAiryPathEigenvalue_zero`: path-law invariance
  for general `IsBrownianReal` processes.
* `ProbabilityTheory.canonicalWienerMeasure_betaAiryPathEigenvalue_eq_zero`,
  `ProbabilityTheory.IsBrownianReal.measure_betaAiryPathEigenvalue_eq_zero`,
  `ProbabilityTheory.nullSingletonClass_twBetaLaw`, `ProbabilityTheory.continuous_cdf_twBetaLaw`:
  atomlessness and CDF continuity for `β > 0`.
* `ProbabilityTheory.wienerAiryQuadIntegral`,
  `ProbabilityTheory.betaAiryForm_compactSupport_interval_eq`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_wienerAiryQuadIntegral_pi`: compact-interval quadratic
  form decomposition and joint product Gaussian law of Wiener integrals.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Admissibility and Borel measurability on `C(ℝ≥0, ℝ)` -/

private def splitPath (γ : C(ℝ≥0, ℝ)) (k : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun u ↦ γ ⟨(k : ℝ) + (u : ℝ), add_nonneg (Nat.cast_nonneg k) u.property.1⟩,
    γ.continuous.comp (Continuous.nonnegMk (continuous_const.add continuous_subtypeVal) _)⟩

private lemma measurable_splitPath : Measurable splitPath := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro u _
  exact ContinuousMap.measurable_eval
    (⟨(k : ℝ) + (u : ℝ), add_nonneg (Nat.cast_nonneg k) u.property.1⟩ : ℝ≥0)

private lemma airyWienerPath_splitPath {γ : C(ℝ≥0, ℝ)} {x : ℝ} :
    airyWienerPath (splitPath γ) x = γ x.toNNReal - γ 0 := by
  rw [airyWienerPath_def, gluedWienerProcess_def]
  set t : ℝ≥0 := x.toNNReal
  set n : ℕ := ⌊(t : ℝ)⌋₊
  have hsum : ∑ k ∈ Finset.range n, (splitPath γ k 1 - splitPath γ k 0) =
      γ (n : ℝ≥0) - γ 0 := by
    have htele : ∑ k ∈ Finset.range n,
        (γ ((k + 1 : ℕ) : ℝ≥0) - γ (k : ℝ≥0)) = γ (n : ℝ≥0) - γ 0 := by
      simpa using Finset.sum_range_sub (fun k : ℕ ↦ γ (k : ℝ≥0)) n
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans htele
    have h1 : (⟨(k : ℝ) + ((1 : unitInterval) : ℝ),
        add_nonneg (Nat.cast_nonneg k) (1 : unitInterval).property.1⟩ : ℝ≥0) =
        ((k + 1 : ℕ) : ℝ≥0) := by
      ext; simp
    have h0 : (⟨(k : ℝ) + ((0 : unitInterval) : ℝ),
        add_nonneg (Nat.cast_nonneg k) (0 : unitInterval).property.1⟩ : ℝ≥0) = (k : ℝ≥0) := by
      ext; simp
    change γ ⟨(k : ℝ) + ((1 : unitInterval) : ℝ), _⟩ -
      γ ⟨(k : ℝ) + ((0 : unitInterval) : ℝ), _⟩ = _
    rw [h1, h0]
  have hrem : splitPath γ n ⟨(t : ℝ) - (n : ℝ),
      ⟨sub_nonneg.mpr (Nat.floor_le t.coe_nonneg),
        sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (t : ℝ)).le⟩⟩ - splitPath γ n 0 =
      γ t - γ (n : ℝ≥0) := by
    have hsum_t : (⟨(n : ℝ) + ((t : ℝ) - (n : ℝ)),
        add_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (Nat.floor_le t.coe_nonneg))⟩ : ℝ≥0) =
        t := by
      ext; simp
    have h0 : (⟨(n : ℝ) + ((0 : unitInterval) : ℝ),
        add_nonneg (Nat.cast_nonneg n) (0 : unitInterval).property.1⟩ : ℝ≥0) = (n : ℝ≥0) := by
      ext; simp
    change γ ⟨(n : ℝ) + ((t : ℝ) - (n : ℝ)), _⟩ -
      γ ⟨(n : ℝ) + ((0 : unitInterval) : ℝ), _⟩ = _
    rw [hsum_t, h0]
  rw [hsum, hrem]
  ring

/-- For every `M : ℕ`, the event that `x ↦ γ x.toNNReal` is admissible with constant `M` is
Borel measurable on `C(ℝ≥0, ℝ)`. -/
theorem measurableSet_isAdmissibleNoise_nat_continuousMap (M : ℕ) :
    MeasurableSet
      {γ : C(ℝ≥0, ℝ) | IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) (M : ℝ)} := by
  have heq : {γ : C(ℝ≥0, ℝ) | IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) (M : ℝ)} =
      splitPath ⁻¹' {w : ℕ → C(unitInterval, ℝ) | IsAdmissibleNoise (airyWienerPath w) M} := by
    ext γ
    simp only [mem_ofPred_eq, mem_preimage]
    refine ⟨fun h ↦ (h.add_const (-γ 0)).congr_Ici fun x _ ↦ ?_,
      fun h ↦ (h.add_const (γ 0)).congr_Ici fun x _ ↦ ?_⟩
    · dsimp only; rw [airyWienerPath_splitPath]; ring
    · dsimp only; rw [airyWienerPath_splitPath]; ring
  rw [heq]
  exact (measurableSet_isAdmissibleNoise_nat M).preimage measurable_splitPath

/-- The set of continuous paths `γ : C(ℝ≥0, ℝ)` whose nonnegative extension is admissible is
Borel measurable. -/
theorem measurableSet_admissible_continuousMap :
    MeasurableSet
      {γ : C(ℝ≥0, ℝ) | ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) C} := by
  have heq :
      {γ : C(ℝ≥0, ℝ) | ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) C} =
      ⋃ M : ℕ, {γ : C(ℝ≥0, ℝ) | IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) (M : ℝ)} := by
    ext γ; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨C, hC⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge C; ⟨M, hC.mono hM⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, hM⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion measurableSet_isAdmissibleNoise_nat_continuousMap

/-- Under `canonicalWienerMeasure`, sample paths on `[0, ∞)` are almost surely admissible. -/
theorem ae_admissible_canonicalWienerMeasure :
    ∀ᵐ γ ∂canonicalWienerMeasure, ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) C := by
  rw [canonicalWienerMeasure_def,
    ae_map_iff measurable_gluedWienerPath.aemeasurable measurableSet_admissible_continuousMap]
  filter_upwards [ae_admissible_airyWienerPath] with ω ⟨C, hC⟩
  exact ⟨C, hC.congr_Ici fun x _ ↦ by simp [airyWienerPath_def, gluedWienerPath_apply]⟩

/-- Joint Borel measurability of
`(γ, z) ↦ airyPathEigenvalue (fun x ↦ c * γ x.toNNReal + z * min x 1) r` on `C(ℝ≥0, ℝ) × ℝ`. -/
theorem measurable_airyPathEigenvalue_continuousMap_add_ramp (c : ℝ) (r : ℕ) :
    Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦
      airyPathEigenvalue (fun x ↦ c * p.1 x.toNNReal + p.2 * min x 1) r) := by
  let scalePath : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
    fun γ ↦ ⟨fun t ↦ c * γ t, continuous_const.mul γ.continuous⟩
  have hscale : Measurable scalePath := by
    rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
    intro t _; exact measurable_const.mul (ContinuousMap.measurable_eval t)
  have heq : (fun p : C(ℝ≥0, ℝ) × ℝ ↦
      airyPathEigenvalue (fun x ↦ c * p.1 x.toNNReal + p.2 * min x 1) r) =
      (fun q : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
        airyPathEigenvalue (fun x ↦ airyWienerPath q.1 x + q.2 * min x 1) r) ∘
        fun p ↦ (splitPath (scalePath p.1), p.2) := by
    ext p
    have h1 (B : ℝ → ℝ) : airyPathEigenvalue B r = betaAiryPathEigenvalue 1 B r := by
      rw [betaAiryPathEigenvalue_def]; simp
    rw [Function.comp_apply, h1, h1]
    symm
    rw [← betaAiryPathEigenvalue_add_const 1 _ (c * p.1 0) r]
    refine betaAiryPathEigenvalue_congr_Ici 1 (fun x _ ↦ ?_) r
    dsimp only
    rw [airyWienerPath_splitPath]
    simp only [scalePath, ContinuousMap.coe_mk]
    ring
  rw [heq]
  exact (measurable_airyPathEigenvalue_add_ramp r).comp
    ((measurable_splitPath.comp (hscale.comp measurable_fst)).prodMk measurable_snd)

/-- Borel measurability of `γ ↦ betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r` on
`C(ℝ≥0, ℝ)`. -/
theorem measurable_betaAiryPathEigenvalue_continuousMap (β : ℝ) (r : ℕ) :
    Measurable (fun γ : C(ℝ≥0, ℝ) ↦ betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r) := by
  have heq : (fun γ : C(ℝ≥0, ℝ) ↦ betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r) =
      (fun p : C(ℝ≥0, ℝ) × ℝ ↦
        airyPathEigenvalue (fun x ↦ (Real.sqrt β)⁻¹ * p.1 x.toNNReal + p.2 * min x 1) r) ∘
        fun γ ↦ (γ, (0 : ℝ)) := by
    ext γ; simp [betaAiryPathEigenvalue_def]
  rw [heq]
  exact (measurable_airyPathEigenvalue_continuousMap_add_ramp (Real.sqrt β)⁻¹ r).comp
    (measurable_id.prodMk measurable_const)

/-- Borel measurability of `ω ↦ betaAiryPathEigenvalue β (airyWienerPath ω) r` on
`ℕ → C(unitInterval, ℝ)`. -/
theorem measurable_betaAiryPathEigenvalue_airyWienerPath (β : ℝ) (r : ℕ) :
    Measurable
      (fun ω : ℕ → C(unitInterval, ℝ) ↦ betaAiryPathEigenvalue β (airyWienerPath ω) r) := by
  have heq : (fun ω : ℕ → C(unitInterval, ℝ) ↦ betaAiryPathEigenvalue β (airyWienerPath ω) r) =
      (fun γ : C(ℝ≥0, ℝ) ↦ betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r) ∘
        gluedWienerPath := by
    ext ω
    refine betaAiryPathEigenvalue_congr_Ici β (fun x _ ↦ ?_) r
    simp [airyWienerPath_def, gluedWienerPath_apply]
  rw [heq]
  exact (measurable_betaAiryPathEigenvalue_continuousMap β r).comp measurable_gluedWienerPath

/-! ### Tracy--Widom `β` law and general `IsBrownianReal` path-law invariance -/

/-- The **Tracy--Widom `β` probability distribution** on `ℝ`, defined as the law of `-Λ_0^β`
evaluated on standard Brownian motion (`stdWienerInfinitePi` / `airyWienerPath`). -/
def twBetaLaw (β : ℝ) : Measure ℝ :=
  stdWienerInfinitePi.map (fun ω ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) 0)

/-- Definitional expansion of `ProbabilityTheory.twBetaLaw`. -/
theorem twBetaLaw_def (β : ℝ) :
    twBetaLaw β = stdWienerInfinitePi.map
      (fun ω ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) 0) := by rfl

/-- Evaluation of `ProbabilityTheory.twBetaLaw` on a Borel measurable set. -/
@[simp]
theorem twBetaLaw_apply (β : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    twBetaLaw β s =
      stdWienerInfinitePi ((fun ω ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) 0) ⁻¹' s) := by
  rw [twBetaLaw_def]
  exact Measure.map_apply
    (measurable_neg.comp (measurable_betaAiryPathEigenvalue_airyWienerPath β 0)) hs

/-- For every `β : ℝ`, `twBetaLaw β` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwBetaLaw (β : ℝ) : IsProbabilityMeasure (twBetaLaw β) := by
  have hm : Measurable (fun ω ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) 0) :=
    measurable_neg.comp (measurable_betaAiryPathEigenvalue_airyWienerPath β 0)
  rw [twBetaLaw_def]
  exact ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩

/-- `twBetaLaw β` coincides with the pushforward of `canonicalWienerMeasure` under
`γ ↦ -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0`. -/
theorem twBetaLaw_eq_map_canonicalWienerMeasure (β : ℝ) :
    twBetaLaw β = canonicalWienerMeasure.map
      (fun γ : C(ℝ≥0, ℝ) ↦ -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0) := by
  have hm : Measurable (fun γ : C(ℝ≥0, ℝ) ↦
      -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0) :=
    measurable_neg.comp (measurable_betaAiryPathEigenvalue_continuousMap β 0)
  rw [twBetaLaw_def, canonicalWienerMeasure_def, Measure.map_map hm measurable_gluedWienerPath]
  refine Measure.map_congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, neg_inj]
  exact betaAiryPathEigenvalue_congr_Ici β
    (fun x _ ↦ by simp [airyWienerPath_def, gluedWienerPath_apply]) 0

/-- Totalized projection sending a path `W · ω : ℝ≥0 → ℝ` to `C(ℝ≥0, ℝ)` when continuous and to
`0` otherwise. -/
def brownianToContinuousMap {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(ℝ≥0, ℝ) :=
  @dite C(ℝ≥0, ℝ) (Continuous (fun t : ℝ≥0 ↦ W t ω)) (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ W t ω, h⟩) (fun _ ↦ 0)

/-- Definitional expansion of `ProbabilityTheory.brownianToContinuousMap`. -/
theorem brownianToContinuousMap_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianToContinuousMap W ω =
      @dite C(ℝ≥0, ℝ) (Continuous (fun t : ℝ≥0 ↦ W t ω)) (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ W t ω, h⟩) (fun _ ↦ 0) := by rfl

/-- When `t ↦ W t ω` is continuous, `brownianToContinuousMap W ω` agrees with it everywhere. -/
theorem brownianToContinuousMap_of_continuous {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : Continuous (fun t : ℝ≥0 ↦ W t ω)) :
    brownianToContinuousMap W ω = ⟨fun t ↦ W t ω, h⟩ := by
  rw [brownianToContinuousMap_def]
  split_ifs
  rfl

private lemma aemeasurable_brownianToContinuousMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    AEMeasurable (brownianToContinuousMap W) P := by
  refine (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ ?_
  refine (hW.aemeasurable t).congr ?_
  filter_upwards [hW.cont] with ω hcont
  rw [brownianToContinuousMap_of_continuous hcont, ContinuousMap.coe_mk]

/-- Any real Brownian motion `IsBrownianReal W P` pushes forward to `canonicalWienerMeasure` on
`C(ℝ≥0, ℝ)`. -/
theorem IsBrownianReal.map_path_eq_canonicalWienerMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    P.map (brownianToContinuousMap W) = canonicalWienerMeasure := by
  have hm := aemeasurable_brownianToContinuousMap hW
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_evalFinset I).aemeasurable hm]
  have hcongr : (ContinuousMap.evalFinset I) ∘ brownianToContinuousMap W =ᵐ[P]
      fun ω ↦ I.restrict (W · ω) := by
    filter_upwards [hW.cont] with ω hcont
    ext ⟨t, _⟩
    simp [ContinuousMap.evalFinset_apply, brownianToContinuousMap_of_continuous hcont]
  have hev : (ContinuousMap.evalFinset I : C(ℝ≥0, ℝ) → (I → ℝ)) =
      fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun x ↦ ω x) := by
    ext ω ⟨t, _⟩; simp [ContinuousMap.evalFinset_apply]
  rw [Measure.map_congr hcongr, hev]
  exact ((hW.toIsPreBrownianReal.hasLaw I).map_eq).trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

/-- Any real Brownian motion `IsBrownianReal W P` is almost surely admissible on `[0, ∞)`. -/
theorem IsBrownianReal.ae_admissible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ W x.toNNReal ω) C := by
  have hae : ∀ᵐ ω ∂P,
      ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ brownianToContinuousMap W ω x.toNNReal) C := by
    have h1 := ae_admissible_canonicalWienerMeasure
    rw [← hW.map_path_eq_canonicalWienerMeasure,
      ae_map_iff (aemeasurable_brownianToContinuousMap hW)
        measurableSet_admissible_continuousMap] at h1
    exact h1
  filter_upwards [hae, hW.cont] with ω ⟨C, hC⟩ hcont
  refine ⟨C, hC.congr_Ici fun x _ ↦ ?_⟩
  rw [brownianToContinuousMap_of_continuous hcont, ContinuousMap.coe_mk]

/-- For any `IsBrownianReal W P`, the full sequence `r ↦ -Λ_r^β(W)` has the same law on `ℕ → ℝ`
as under `stdWienerInfinitePi`. -/
theorem IsBrownianReal.hasLaw_betaAiryPathEigenvalue_seq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (β : ℝ) :
    HasLaw (fun ω r ↦ -betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r)
      (stdWienerInfinitePi.map (fun ω r ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) r)) P := by
  let Φ : C(ℝ≥0, ℝ) → (ℕ → ℝ) := fun γ r ↦ -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun r ↦
      measurable_neg.comp (measurable_betaAiryPathEigenvalue_continuousMap β r)
  have hcongr : (fun ω r ↦ -betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r) =ᵐ[P]
      Φ ∘ brownianToContinuousMap W := by
    filter_upwards [hW.cont] with ω hcont
    ext r
    simp only [Function.comp_apply, Φ, brownianToContinuousMap_of_continuous hcont,
      ContinuousMap.coe_mk]
  have hae : AEMeasurable (fun ω r ↦ -betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r) P :=
    (hΦ.comp_aemeasurable (aemeasurable_brownianToContinuousMap hW)).congr hcongr.symm
  refine ⟨hae, ?_⟩
  rw [Measure.map_congr hcongr,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (aemeasurable_brownianToContinuousMap hW),
    hW.map_path_eq_canonicalWienerMeasure, canonicalWienerMeasure_def,
    Measure.map_map hΦ measurable_gluedWienerPath]
  refine Measure.map_congr (.of_forall fun ω ↦ ?_)
  ext r
  simp only [Function.comp_apply, Φ, neg_inj]
  exact betaAiryPathEigenvalue_congr_Ici β
    (fun x _ ↦ by simp [airyWienerPath_def, gluedWienerPath_apply]) r

/-- For any `IsBrownianReal W P`, `-Λ_0^β(W)` has Tracy--Widom `β` law `twBetaLaw β`. -/
theorem IsBrownianReal.hasLaw_neg_betaAiryPathEigenvalue_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (β : ℝ) :
    HasLaw (fun ω ↦ -betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) 0) (twBetaLaw β) P := by
  have hseq := hW.hasLaw_betaAiryPathEigenvalue_seq β
  have hev0 : HasLaw (fun f : ℕ → ℝ ↦ f 0) (twBetaLaw β)
      (stdWienerInfinitePi.map
        (fun ω r ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) r)) := by
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    have hm : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) (r : ℕ) ↦
        -betaAiryPathEigenvalue β (airyWienerPath ω) r) :=
      measurable_pi_iff.mpr fun r ↦
        measurable_neg.comp (measurable_betaAiryPathEigenvalue_airyWienerPath β r)
    rw [Measure.map_map (measurable_pi_apply 0) hm]
    rfl
  exact hev0.fun_comp hseq

/-! ### Atomlessness for every `β > 0` and continuity of the CDF -/

private def bridgePath (γ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ brownianBridge 1 (fun s (f : C(ℝ≥0, ℝ)) ↦ f s) t γ, by
    have heq : (fun t : ℝ≥0 ↦ brownianBridge 1 (fun s (f : C(ℝ≥0, ℝ)) ↦ f s) t γ) =
        fun t ↦ γ (min t 1) - ((min t 1 : ℝ≥0) : ℝ) * γ 1 :=
      funext fun t ↦ by simp [brownianBridge_eq_min zero_lt_one]
    rw [heq]
    have hm : Continuous (fun t : ℝ≥0 ↦ min t 1) := continuous_id.min continuous_const
    exact (γ.continuous.comp hm).sub ((NNReal.continuous_coe.comp hm).mul continuous_const)⟩

private lemma bridgePath_apply (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    bridgePath γ t = brownianBridge 1 (fun s (f : C(ℝ≥0, ℝ)) ↦ f s) t γ := rfl

private lemma measurable_bridgePath : Measurable bridgePath := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  have heq : (fun γ : C(ℝ≥0, ℝ) ↦ bridgePath γ t) =
      fun γ ↦ γ (min t 1) - ((min t 1 : ℝ≥0) : ℝ) * γ 1 := by
    ext γ; simp [bridgePath_apply, brownianBridge_eq_min zero_lt_one]
  rw [heq]
  exact (ContinuousMap.measurable_eval (min t 1)).sub
    (measurable_const.mul (ContinuousMap.measurable_eval 1))

private lemma gluePath_one_eq_bridgePath_add_ramp (γ₁ γ₂ : C(ℝ≥0, ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    gluePath 1 γ₁ γ₂ x.toNNReal =
      gluePath 1 (bridgePath γ₁) γ₂ x.toNNReal + γ₁ 1 * min x 1 := by
  rw [gluePath_apply, gluePath_apply, bridgePath_apply,
    brownianBridge_eq_min zero_lt_one _ (min x.toNNReal 1) γ₁,
    min_eq_left (min_le_right x.toNNReal 1)]
  have hmin : ((min x.toNNReal 1 : ℝ≥0) : ℝ) = min x 1 := by
    rw [NNReal.coe_min, Real.coe_toNNReal x hx, NNReal.coe_one]
  rw [hmin]
  norm_num
  ring

/-- **Atomlessness on canonical Wiener space**: for every `β > 0`, `r : ℕ`, and `c : ℝ`,
`canonicalWienerMeasure {γ | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c} = 0`. -/
theorem canonicalWienerMeasure_betaAiryPathEigenvalue_eq_zero {β : ℝ} (hβ : 0 < β) (r : ℕ)
    (c : ℝ) :
    canonicalWienerMeasure
      {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c} = 0 := by
  let μ : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let Q : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) := μ.prod μ
  let B_glue : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun p ↦ gluePath 1 (bridgePath p.1) p.2
  let Z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p ↦ p.1 1
  have hB_meas : Measurable B_glue :=
    (measurable_uncurry_gluePath 1).comp ((measurable_bridgePath.comp measurable_fst).prodMk
      measurable_snd)
  have hZ_meas : Measurable Z := (ContinuousMap.measurable_eval 1).comp measurable_fst
  have hind_br : IndepFun bridgePath (fun γ : C(ℝ≥0, ℝ) ↦ γ 1) μ := by
    have hbr := indepFun_brownianBridge_eval isPreBrownianReal_eval_canonicalWienerMeasure
      (zero_lt_one : (0 : ℝ≥0) < 1)
    rw [IndepFun_iff_Indep] at hbr ⊢
    refine indep_of_indep_of_le_left hbr ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    have hev : (fun f : C(ℝ≥0, ℝ) ↦ f t.val) ∘ bridgePath =
        (fun g : ℝ≥0 → ℝ ↦ g t.val) ∘
          (fun (γ : C(ℝ≥0, ℝ)) (s : ℝ≥0) ↦ brownianBridge 1 (fun u f ↦ f u) s γ) := rfl
    rw [hev, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup (fun s : ℝ≥0 ↦
      MeasurableSpace.comap (fun g : ℝ≥0 → ℝ ↦ g s) inferInstance) t.val)
  have hZ1_law : μ.map (fun γ : C(ℝ≥0, ℝ) ↦ γ 1) = gaussianReal 0 1 := by
    simpa using (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval 1).map_eq
  let ν : Measure C(ℝ≥0, ℝ) := Q.map B_glue
  have hmap_pair : Q.map (fun p ↦ (B_glue p, Z p)) = ν.prod (gaussianReal 0 1) := by
    have hpair1 : μ.map (fun γ : C(ℝ≥0, ℝ) ↦ (bridgePath γ, γ 1)) =
        (μ.map bridgePath).prod (gaussianReal 0 1) := by
      rw [← hZ1_law]
      exact hind_br.map_prod_eq_prod_map_map measurable_bridgePath.aemeasurable
        (ContinuousMap.measurable_eval 1).aemeasurable
    let f1 : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) × ℝ := fun γ ↦ (bridgePath γ, γ 1)
    have hf1 : Measurable f1 := measurable_bridgePath.prodMk (ContinuousMap.measurable_eval 1)
    have hstep2 : Q.map (Prod.map f1 id) =
        ((μ.map bridgePath).prod (gaussianReal 0 1)).prod μ := by
      rw [← hpair1, ← Measure.map_prod_map μ μ hf1 measurable_id, Measure.map_id]
    let eAssoc₁ := MeasurableEquiv.prodAssoc (α := C(ℝ≥0, ℝ)) (β := ℝ) (γ := C(ℝ≥0, ℝ))
    let swap2 : C(ℝ≥0, ℝ) × (ℝ × C(ℝ≥0, ℝ)) → C(ℝ≥0, ℝ) × (C(ℝ≥0, ℝ) × ℝ) :=
      Prod.map id Prod.swap
    let eAssoc₂ := MeasurableEquiv.prodAssoc (α := C(ℝ≥0, ℝ)) (β := C(ℝ≥0, ℝ)) (γ := ℝ)
    let glMap : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ → C(ℝ≥0, ℝ) × ℝ :=
      Prod.map (fun q ↦ gluePath 1 q.1 q.2) id
    have hcomp : (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ (B_glue p, Z p)) =
        glMap ∘ eAssoc₂.symm ∘ swap2 ∘ eAssoc₁ ∘ Prod.map f1 id := rfl
    have hglMap : Measurable glMap := (measurable_uncurry_gluePath 1).prodMap measurable_id
    have hswap2 : Measurable swap2 := measurable_id.prodMap measurable_swap
    have hf1id : Measurable (Prod.map f1 (id : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ))) :=
      hf1.prodMap measurable_id
    rw [hcomp, ← Measure.map_map hglMap
        (eAssoc₂.symm.measurable.comp (hswap2.comp (eAssoc₁.measurable.comp hf1id))),
      ← Measure.map_map eAssoc₂.symm.measurable (hswap2.comp (eAssoc₁.measurable.comp hf1id)),
      ← Measure.map_map hswap2 (eAssoc₁.measurable.comp hf1id),
      ← Measure.map_map eAssoc₁.measurable hf1id, hstep2, Measure.prodAssoc_prod]
    dsimp only [swap2]
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap, ← Measure.prodAssoc_prod,
      Measure.map_map eAssoc₂.symm.measurable eAssoc₂.measurable,
      show (eAssoc₂.symm : _ → _) ∘ (eAssoc₂ : _ → _) = id from
        funext fun x ↦ eAssoc₂.symm_apply_apply x,
      Measure.map_id]
    have hB_prod : (μ.map bridgePath).prod μ = Q.map (Prod.map bridgePath id) := by
      rw [← Measure.map_prod_map μ μ measurable_bridgePath measurable_id, Measure.map_id]
    dsimp only [glMap, ν]
    rw [← Measure.map_prod_map _ _ (measurable_uncurry_gluePath 1) measurable_id, Measure.map_id]
    congr 1
    dsimp only [Q, B_glue]
    rw [hB_prod, Measure.map_map (measurable_uncurry_gluePath 1)
        (measurable_bridgePath.prodMap measurable_id)]
    rfl
  let F : C(ℝ≥0, ℝ) × ℝ → ℝ := fun q ↦ airyPathEigenvalue
    (fun x ↦ (Real.sqrt β)⁻¹ * q.1 x.toNNReal + ((Real.sqrt β)⁻¹ * q.2) * min x 1) r
  have hF_meas : Measurable F :=
    (measurable_airyPathEigenvalue_continuousMap_add_ramp (Real.sqrt β)⁻¹ r).comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  have hpt (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :
      betaAiryPathEigenvalue β (fun x ↦ (gluePath 1 p.1 p.2) x.toNNReal) r =
        F (B_glue p, Z p) := by
    have hF_eq : F (B_glue p, Z p) =
        betaAiryPathEigenvalue β (fun x ↦ (B_glue p) x.toNNReal + Z p * min x 1) r := by
      rw [betaAiryPathEigenvalue_def]
      exact congrArg (fun B ↦ airyPathEigenvalue B r) (funext fun x ↦ by ring)
    rw [hF_eq]
    exact betaAiryPathEigenvalue_congr_Ici β
      (fun x (hx : 0 ≤ x) ↦ gluePath_one_eq_bridgePath_add_ramp p.1 p.2 hx) r
  have hS_meas : MeasurableSet {q : C(ℝ≥0, ℝ) × ℝ | F q = c} :=
    hF_meas (measurableSet_singleton c)
  have hpre : (fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ gluePath 1 p.1 p.2) ⁻¹'
      {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c} =
      (fun p ↦ (B_glue p, Z p)) ⁻¹' {q | F q = c} := by
    ext p; simp only [mem_preimage, mem_ofPred_eq, hpt p]
  have hmeas_set :
      MeasurableSet {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c} :=
    (measurable_betaAiryPathEigenvalue_continuousMap β r) (measurableSet_singleton c)
  rw [← map_gluePath_canonicalWienerMeasure 1,
    Measure.map_apply (measurable_uncurry_gluePath 1) hmeas_set, hpre,
    ← Measure.map_apply (hB_meas.prodMk hZ_meas) hS_meas, hmap_pair, Measure.prod_apply hS_meas]
  have hν_adm : ∀ᵐ γ ∂ν, ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ γ x.toNNReal) C := by
    dsimp only [ν]
    rw [ae_map_iff hB_meas.aemeasurable measurableSet_admissible_continuousMap]
    have hQ_adm :
        ∀ᵐ p ∂Q, ∃ C : ℝ, IsAdmissibleNoise (fun x : ℝ ↦ (gluePath 1 p.1 p.2) x.toNNReal) C := by
      have h1 := ae_admissible_canonicalWienerMeasure
      rw [← map_gluePath_canonicalWienerMeasure 1,
        ae_map_iff (measurable_uncurry_gluePath 1).aemeasurable
          measurableSet_admissible_continuousMap] at h1
      exact h1
    filter_upwards [hQ_adm] with p ⟨C, hC⟩
    have hneg := isAdmissibleNoise_signed_ramp (-Z p)
    rw [abs_neg] at hneg
    refine ⟨C + |Z p|, (hC.add hneg).congr_Ici fun x (hx : 0 ≤ x) ↦ ?_⟩
    have hgl := gluePath_one_eq_bridgePath_add_ramp p.1 p.2 hx
    dsimp only [B_glue, Z] at hgl ⊢; linarith
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mpr ?_
  filter_upwards [hν_adm] with γ ⟨C, hCγ⟩
  have hsub : (Prod.mk γ ⁻¹' {q | F q = c}).Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    by_contra hne
    have hlt_imp {a b : ℝ} (hab : a < b) : F (γ, a) < F (γ, b) := by
      let Ba (x : ℝ) : ℝ :=
        (Real.sqrt β)⁻¹ * γ x.toNNReal + ((Real.sqrt β)⁻¹ * a) * min x 1
      have hBa : IsAdmissibleNoise Ba (|(Real.sqrt β)⁻¹| * C + |(Real.sqrt β)⁻¹ * a|) :=
        (hCγ.const_mul _).add (isAdmissibleNoise_signed_ramp _)
      have hδ : 0 < (Real.sqrt β)⁻¹ * (b - a) :=
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hβ)) (sub_pos.mpr hab)
      have hBb : IsAdmissibleNoise (fun x ↦ Ba x + ((Real.sqrt β)⁻¹ * (b - a)) * min x 1)
          (|(Real.sqrt β)⁻¹| * C + |(Real.sqrt β)⁻¹ * a| + (Real.sqrt β)⁻¹ * (b - a)) :=
        hBa.add (isAdmissibleNoise_min_one hδ.le)
      have heq_b :
          (fun x ↦ (Real.sqrt β)⁻¹ * γ x.toNNReal + ((Real.sqrt β)⁻¹ * b) * min x 1) =
          fun x ↦ Ba x + ((Real.sqrt β)⁻¹ * (b - a)) * min x 1 := by
        ext x; dsimp only [Ba]; ring
      dsimp only [F]
      rw [heq_b, airyPathEigenvalue_of_admissible hBa, airyPathEigenvalue_of_admissible hBb]
      exact airyEigenvalue_lt_add_min_one Ba hBa hδ r
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_imp hlt).ne (hz₁.trans hz₂.symm)
    · exact (hlt_imp hgt).ne (hz₂.trans hz₁.symm)
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact hsub.measure_zero (gaussianReal 0 1)

/-- For every `IsBrownianReal W P`, `β > 0`, `r : ℕ`, and `c : ℝ`,
`P {ω | betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r = c} = 0`. -/
theorem IsBrownianReal.measure_betaAiryPathEigenvalue_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {β : ℝ} (hβ : 0 < β) (r : ℕ) (c : ℝ) :
    P {ω | betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r = c} = 0 := by
  have hev : (fun ω ↦ betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r) =ᵐ[P]
      fun ω ↦ betaAiryPathEigenvalue β (fun x ↦ brownianToContinuousMap W ω x.toNNReal) r := by
    filter_upwards [hW.cont] with ω hcont
    rw [brownianToContinuousMap_of_continuous hcont]; rfl
  have hset : P {ω | betaAiryPathEigenvalue β (fun x ↦ W x.toNNReal ω) r = c} =
      P {ω | betaAiryPathEigenvalue β (fun x ↦ brownianToContinuousMap W ω x.toNNReal) r = c} :=
    measure_congr (eventuallyEqSet_iff.mpr (hev.mono fun ω hω ↦ by simp [hω]))
  rw [hset]
  have hmeas_set :
      MeasurableSet {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c} :=
    (measurable_betaAiryPathEigenvalue_continuousMap β r) (measurableSet_singleton c)
  change P ((brownianToContinuousMap W) ⁻¹'
    {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) r = c}) = 0
  rw [← Measure.map_apply_of_aemeasurable (aemeasurable_brownianToContinuousMap hW) hmeas_set,
    hW.map_path_eq_canonicalWienerMeasure]
  exact canonicalWienerMeasure_betaAiryPathEigenvalue_eq_zero hβ r c

/-- For every `β > 0`, the Tracy--Widom `β` law `twBetaLaw β` has no atoms. -/
theorem nullSingletonClass_twBetaLaw {β : ℝ} (hβ : 0 < β) : NullSingletonClass (twBetaLaw β) := by
  refine ⟨fun c ↦ ?_⟩
  have hm : Measurable (fun γ : C(ℝ≥0, ℝ) ↦
      -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0) :=
    measurable_neg.comp (measurable_betaAiryPathEigenvalue_continuousMap β 0)
  rw [twBetaLaw_eq_map_canonicalWienerMeasure, Measure.map_apply hm (measurableSet_singleton c)]
  have hpre :
      (fun γ : C(ℝ≥0, ℝ) ↦ -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0) ⁻¹' {c} =
      {γ : C(ℝ≥0, ℝ) | betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0 = -c} := by
    ext γ; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, neg_eq_iff_eq_neg]
  rw [hpre]
  exact canonicalWienerMeasure_betaAiryPathEigenvalue_eq_zero hβ 0 (-c)

/-- For every `β > 0`, the cumulative distribution function `cdf (twBetaLaw β)` is continuous on
`ℝ`. -/
theorem continuous_cdf_twBetaLaw {β : ℝ} (hβ : 0 < β) : Continuous (cdf (twBetaLaw β)) := by
  have _ : NullSingletonClass (twBetaLaw β) := nullSingletonClass_twBetaLaw hβ
  exact Measure.continuous_cdf_of_noAtoms (twBetaLaw β)

/-! ### Wiener--Airy quadratic integrals and joint product Gaussian law -/

/-- Pathwise Wiener--Airy quadratic integral `- ∫ x in A..B, W x * (u x * u' x)` arising from
integration by parts of `betaAiryForm` on `[A, B]`. -/
def wienerAiryQuadIntegral (W : ℝ → ℝ) (A B : ℝ) (u : AiryFormSpace) : ℝ :=
  -∫ x in A..B, W x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x)

/-- Definitional expansion of `ProbabilityTheory.wienerAiryQuadIntegral`. -/
theorem wienerAiryQuadIntegral_def (W : ℝ → ℝ) (A B : ℝ) (u : AiryFormSpace) :
    wienerAiryQuadIntegral W A B u =
      -∫ x in A..B, W x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x) := by rfl

private lemma integrableOn_airyEval_mul_airyDeriv (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ airyEval u x * (airyDeriv u : ℝ → ℝ) x) (Ioc a b) volume := by
  have hev : ContinuousOn (airyEval u) (Icc a b) :=
    (continuousOn_airyEval u).mono fun _ hx ↦ ha.trans hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hev
  exact (integrableOn_Ioc_of_airyL2 (airyDeriv u) ha).bdd_mul
    ((hev.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

private lemma integrableOn_continuous_mul_airyEval_airyDeriv {f : ℝ → ℝ} {u : AiryFormSpace}
    {a b : ℝ} (ha : 0 ≤ a) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun x ↦ f x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x)) (Ioc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrableOn_airyEval_mul_airyDeriv u ha).bdd_mul
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

/-- On an admissible path `b`, if `u ∈ AiryFormSpace` vanishes outside `(A, B)` (`0 ≤ A ≤ B`),
then `betaAiryForm β b hb u u` decomposes into the deterministic Airy energy on `(A, B]` plus
`4 * (Real.sqrt β)⁻¹ * wienerAiryQuadIntegral b A B u`. -/
theorem betaAiryForm_compactSupport_interval_eq (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (u : AiryFormSpace)
    (hu : ∀ x, x ≤ A ∨ B ≤ x → airyEval u x = 0) :
    betaAiryForm β b hb u u =
      (∫ x in Ioc A B, (airyDeriv u x ^ 2 + x * airyEval u x ^ 2)) +
        4 * (Real.sqrt β)⁻¹ * wienerAiryQuadIntegral b A B u := by
  have hB0 : 0 ≤ B := hA.trans hAB
  rw [betaAiryForm_compactSupport_eq β b hb hB0 u u (fun x hx ↦ hu x (Or.inr hx))
    (fun x hx ↦ hu x (Or.inr hx))]
  have h0B : Ioc (0 : ℝ) B = Ioc (0 : ℝ) A ∪ Ioc A B := (Ioc_union_Ioc_eq_Ioc hA hAB).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) A) (Ioc A B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint_fn (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ airyDeriv u x ^ 2 + x * airyEval u x ^ 2) (Ioc a₀ b₀) volume := by
    have h1 : IntegrableOn (fun x ↦ airyDeriv u x ^ 2) (Ioc a₀ b₀) volume :=
      (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
        (restrict_le_airyMeasure fun x (hx : x ∈ Ioc a₀ b₀) ↦ ha₀.trans_lt hx.1)
    have h2 : IntegrableOn (fun x ↦ x * airyEval u x ^ 2) (Ioc a₀ b₀) volume :=
      (continuous_id.continuousOn.mul
        (((continuousOn_airyEval u).mono fun x (hx : x ∈ Icc a₀ b₀) ↦ ha₀.trans hx.1).pow 2))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact h1.add h2
  have hint_b (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ b x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x))
        (Ioc a₀ b₀) volume :=
    integrableOn_continuous_mul_airyEval_airyDeriv ha₀
      (hb.continuousOn.mono fun x (hx : x ∈ Icc a₀ b₀) ↦ ha₀.trans hx.1)
  have hint_all (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))
        (Ioc a₀ b₀) volume :=
    ((hint_fn a₀ b₀ ha₀).sub ((hint_b a₀ b₀ ha₀).const_mul (4 * (Real.sqrt β)⁻¹))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [h0B, setIntegral_union hdisj measurableSet_Ioc (hint_all 0 A le_rfl) (hint_all A B hA)]
  have hderiv_zero : (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 A)] 0 :=
    airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero u le_rfl fun x hx ↦ hu x (Or.inl hx.2)
  have hleft_zero : ∫ x in Ioc (0 : ℝ) A,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hderiv_zero, ae_restrict_mem measurableSet_Ioc] with x hdx hx
    rw [hdx, Pi.zero_apply, hu x (Or.inl hx.2)]; ring
  rw [hleft_zero, zero_add]
  have hsplit_eq : ∫ x in Ioc A B,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) =
      ∫ x in Ioc A B,
        ((airyDeriv u x ^ 2 + x * airyEval u x ^ 2) -
          4 * (Real.sqrt β)⁻¹ * (b x * (airyEval u x * airyDeriv u x))) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [hsplit_eq, integral_sub (hint_fn A B hA) ((hint_b A B hA).const_mul _),
    integral_const_mul, wienerAiryQuadIntegral_def, intervalIntegral.integral_of_le hAB]
  ring

private lemma setIntegral_Ioc_partition {n : ℕ} {h : ℕ → ℝ} (hm : Monotone h)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (h 0) (h n)) volume) :
    ∫ x in Ioc (h 0) (h n), f x =
      ∑ j : Fin n, ∫ x in Ioc (h j.val) (h (j.val + 1)), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0n : h 0 ≤ h n := hm (Nat.zero_le n)
    have hnn1 : h n ≤ h (n + 1) := hm (Nat.le_succ n)
    have hunion : Ioc (h 0) (h (n + 1)) = Ioc (h 0) (h n) ∪ Ioc (h n) (h (n + 1)) :=
      (Ioc_union_Ioc_eq_Ioc h0n hnn1).symm
    have hdisj : Disjoint (Ioc (h 0) (h n)) (Ioc (h n) (h (n + 1))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hf1 : IntegrableOn f (Ioc (h 0) (h n)) volume := hf.mono_set (Ioc_subset_Ioc_right hnn1)
    have hf2 : IntegrableOn f (Ioc (h n) (h (n + 1))) volume :=
      hf.mono_set (Ioc_subset_Ioc_left h0n)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf1 hf2, ih hf1, Fin.sum_univ_castSucc]
    rfl

private lemma fin_sum_by_parts {N : ℕ} {a w : Fin (N + 2) → ℝ}
    (ha0 : a 0 = 0) (haN : a (Fin.last (N + 1)) = 0) :
    ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc) =
      -∑ j : Fin (N + 1), (a j.succ - a j.castSucc) * w j.succ := by
  have hshift : ∑ j : Fin (N + 1), a j.succ * w j.succ =
      ∑ j : Fin (N + 1), a j.castSucc * w j.castSucc := by
    have h1 := Fin.sum_univ_succ (fun k : Fin (N + 2) ↦ a k * w k)
    have h2 := Fin.sum_univ_castSucc (fun k : Fin (N + 2) ↦ a k * w k)
    rw [ha0, zero_mul, zero_add] at h1
    rw [haN, zero_mul, add_zero] at h2
    exact h1.symm.trans h2
  calc ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc)
      = (∑ j : Fin (N + 1), a j.castSucc * w j.succ) -
          ∑ j : Fin (N + 1), a j.castSucc * w j.castSucc := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ j : Fin (N + 1), a j.castSucc * w j.succ) -
          ∑ j : Fin (N + 1), a j.succ * w j.succ := by rw [hshift]
    _ = -∑ j : Fin (N + 1), (a j.succ - a j.castSucc) * w j.succ := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma airyEval_sq_sub_eq_integral (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    airyEval u b ^ 2 - airyEval u a ^ 2 =
      2 * ∫ x in Ioc a b, airyEval u x * (airyDeriv u : ℝ → ℝ) x := by
  have h1 := airyEval_mul_eq_integral u u (ha.trans hab)
  have h2 := airyEval_mul_eq_integral u u ha
  have hinter : Ioc (0 : ℝ) b = Ioc (0 : ℝ) a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt.mpr h1'.2 h2'.1
  have hint_b : IntegrableOn (fun t ↦ airyEval u t * (airyDeriv u : ℝ → ℝ) t +
      (airyDeriv u : ℝ → ℝ) t * airyEval u t) (Ioc (0 : ℝ) b) volume :=
    ((integrableOn_airyEval_mul_airyDeriv u le_rfl).const_mul 2).congr
      (Eventually.of_forall fun _ ↦ by ring)
  rw [sq, sq, h1, h2, hinter, setIntegral_union hdisj measurableSet_Ioc
    (hint_b.mono_set (Ioc_subset_Ioc_right hab)) (hint_b.mono_set (Ioc_subset_Ioc_left ha)),
    add_sub_cancel_left]
  rw [show (fun t ↦ airyEval u t * (airyDeriv u : ℝ → ℝ) t +
      (airyDeriv u : ℝ → ℝ) t * airyEval u t) =
      fun t ↦ 2 * (airyEval u t * (airyDeriv u : ℝ → ℝ) t) from funext fun _ ↦ by ring,
    integral_const_mul]

private lemma tendsto_riemannSum_mul_integral {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioc a b) volume) (useRight : Bool) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin (N + 1),
        f (a + ((if useRight then j.val + 1 else j.val : ℕ) : ℝ) /
          ((N + 1 : ℕ) : ℝ) * (b - a)) *
          ∫ x in Ioc (a + (j.val : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a))
            (a + ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)), g x)
      atTop (𝓝 (∫ x in Ioc a b, f x * g x)) := by
  let t (N k : ℕ) : ℝ := a + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)
  have ht_mono (N : ℕ) : Monotone (t N) := fun _ _ hij ↦ by
    have hlen : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hij' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hij
    dsimp only [t]; gcongr
  have ht_zero (N : ℕ) : t N 0 = a := by simp [t]
  have ht_last (N : ℕ) : t N (N + 1) = b := by
    dsimp only [t]; have hden : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_self hden, one_mul]; ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfg_int : IntegrableOn (fun x ↦ f x * g x) (Ioc a b) volume :=
    hg.bdd_mul ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hM x (Ioc_subset_Icc_self hx))
  have huc : UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_int : ℝ := ∫ x in Ioc a b, |g x|
  have hC_nn : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (C_int + 1)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / η)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hmesh : (b - a) / ((N + 1 : ℕ) : ℝ) < η := by
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hNpos]
    have hlt : (b - a) / η < ((N + 1 : ℕ) : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    linarith [(div_lt_iff₀ hη).mp hlt]
  have hpart_fg : ∫ x in Ioc a b, f x * g x = ∑ j : Fin (N + 1),
      ∫ x in Ioc (t N j.val) (t N (j.val + 1)), f x * g x := by
    have h := setIntegral_Ioc_partition (ht_mono N) (n := N + 1) (by rwa [ht_zero, ht_last])
    simpa [ht_zero, ht_last] using h
  have hpart_abs : C_int = ∑ j : Fin (N + 1),
      ∫ x in Ioc (t N j.val) (t N (j.val + 1)), |g x| := by
    have h := setIntegral_Ioc_partition (ht_mono N) (n := N + 1)
      (by rw [ht_zero, ht_last]; exact hg.norm)
    simpa [C_int, ht_zero, ht_last] using h
  let pt (j : Fin (N + 1)) : ℝ := t N (if useRight then j.val + 1 else j.val)
  have hdiff_eq : (∑ j : Fin (N + 1), f (pt j) *
        ∫ x in Ioc (t N j.val) (t N (j.val + 1)), g x) - ∫ x in Ioc a b, f x * g x =
      ∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x := by
    rw [hpart_fg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_j : Ioc (t N j.val) (t N (j.val + 1)) ⊆ Ioc a b := by
      rw [← ht_zero N, ← ht_last N]
      exact Ioc_subset_Ioc (ht_mono N (Nat.zero_le _))
        (ht_mono N (Nat.le_of_lt_succ (Nat.succ_lt_succ j.isLt)))
    rw [← integral_const_mul, ← integral_sub ((hg.mono_set hsub_j).const_mul _)
      (hfg_int.mono_set hsub_j)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [Real.dist_eq, hdiff_eq]
  calc |∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x|
      ≤ ∑ j : Fin (N + 1), |∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)),
          (ε / (C_int + 1)) * |g x| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsub_j : Ioc (t N j.val) (t N (j.val + 1)) ⊆ Ioc a b := by
          rw [← ht_zero N, ← ht_last N]
          exact Ioc_subset_Ioc (ht_mono N (Nat.zero_le _))
            (ht_mono N (Nat.le_of_lt_succ (Nat.succ_lt_succ j.isLt)))
        have hint_j : IntegrableOn (fun x ↦ (f (pt j) - f x) * g x)
            (Ioc (t N j.val) (t N (j.val + 1))) volume :=
          (((hg.mono_set hsub_j).const_mul _).sub (hfg_int.mono_set hsub_j)).congr
            (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
        refine abs_integral_le_integral_abs.trans
          (setIntegral_mono_on hint_j.norm ((hg.mono_set hsub_j).norm.const_mul _)
            measurableSet_Ioc fun x hx ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hjlt := j.isLt
        have hpt_mem : pt j ∈ Icc a b := by
          rw [← ht_zero N, ← ht_last N]
          dsimp only [pt]
          cases useRight
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨ht_mono N (Nat.zero_le _),
              ht_mono N (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hjlt))⟩
          · simp only [↓reduceIte]
            exact ⟨ht_mono N (Nat.zero_le _), ht_mono N hjlt⟩
        have hstep : t N (j.val + 1) - t N j.val = (b - a) / ((N + 1 : ℕ) : ℝ) := by
          dsimp only [t]; push_cast; field_simp; ring
        have hdist : dist (pt j) x < η := by
          rw [Real.dist_eq]
          dsimp only [pt]
          cases useRight
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
            linarith [hx.2]
          · simp only [↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
            linarith [hx.1]
        exact (hη_uc (pt j) hpt_mem x (Ioc_subset_Icc_self (hsub_j hx)) hdist).le
    _ = (ε / (C_int + 1)) * C_int := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, ← hpart_abs]
    _ < (ε / (C_int + 1)) * (C_int + 1) := by
        have hpos' : 0 < ε / (C_int + 1) := by positivity
        linarith
    _ = ε := by field_simp

private lemma iIndepFun_increments_of_pairwise_disjoint {K N : ℕ} (A B : Fin K → ℝ)
    (hAB : ∀ m, 0 ≤ A m ∧ A m < B m)
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂)))) :
    let t (m : Fin K) (k : ℕ) : ℝ := A m + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (B m - A m)
    iIndepFun (fun (p : Fin K × Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) ↦
      γ (t p.1 (p.2.val + 1)).toNNReal - γ (t p.1 p.2.val).toNNReal)
      canonicalWienerMeasure := by
  intro t
  have ht_mono (m : Fin K) : Monotone (t m) := fun _ _ hij ↦ by
    have hlen : 0 ≤ B m - A m := sub_nonneg.mpr (hAB m).2.le
    have hij' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hij
    dsimp only [t]; gcongr
  have ht_lt (m : Fin K) (j : Fin (N + 1)) : t m j.val < t m (j.val + 1) := by
    dsimp only [t]; have hlen : 0 < B m - A m := sub_pos.mpr (hAB m).2
    have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt' : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
    gcongr
  have ht_zero (m : Fin K) : t m 0 = A m := by simp [t]
  have ht_last (m : Fin K) : t m (N + 1) = B m := by
    dsimp only [t]; have hden : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_self hden, one_mul]; ring
  let idxEquiv := finProdFinEquiv (m := K) (n := N + 1)
  let M : ℕ := K * (N + 1)
  let a0 (p : Fin K × Fin (N + 1)) : ℝ := t p.1 p.2.val
  let b0 (p : Fin K × Fin (N + 1)) : ℝ := t p.1 (p.2.val + 1)
  have ha0_lt (p : Fin K × Fin (N + 1)) : a0 p < b0 p := ht_lt p.1 p.2
  have hdisj_ab : ∀ p₁ p₂ : Fin K × Fin (N + 1), p₁ ≠ p₂ → b0 p₁ ≤ a0 p₂ ∨ b0 p₂ ≤ a0 p₁ := by
    intro p₁ p₂ hne
    by_cases hm : p₁.1 = p₂.1
    · have hj : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hm h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · left; dsimp only [a0, b0]; rw [← hm]; exact ht_mono p₁.1 (Nat.succ_le_of_lt hlt)
      · right; dsimp only [a0, b0]; rw [hm]; exact ht_mono p₂.1 (Nat.succ_le_of_lt hgt)
    · by_contra hnot
      push Not at hnot
      let mid : ℝ := (max (a0 p₁) (a0 p₂) + min (b0 p₁) (b0 p₂)) / 2
      have hlt_lo : max (a0 p₁) (a0 p₂) < min (b0 p₁) (b0 p₂) :=
        lt_min (max_lt (ha0_lt p₁) hnot.1) (max_lt hnot.2 (ha0_lt p₂))
      have hsub_ab (p : Fin K × Fin (N + 1)) : Ioo (a0 p) (b0 p) ⊆ Ioo (A p.1) (B p.1) := by
        rw [← ht_zero p.1, ← ht_last p.1]
        exact Ioo_subset_Ioo (ht_mono p.1 (Nat.zero_le _))
          (ht_mono p.1 (Nat.succ_le_of_lt p.2.isLt))
      have hu_lt_mid : max (a0 p₁) (a0 p₂) < mid := by dsimp only [mid]; linarith
      have hmid_lt_v : mid < min (b0 p₁) (b0 p₂) := by dsimp only [mid]; linarith
      have hmid1 : mid ∈ Ioo (a0 p₁) (b0 p₁) :=
        ⟨(le_max_left _ _).trans_lt hu_lt_mid, hmid_lt_v.trans_le (min_le_left _ _)⟩
      have hmid2 : mid ∈ Ioo (a0 p₂) (b0 p₂) :=
        ⟨(le_max_right _ _).trans_lt hu_lt_mid, hmid_lt_v.trans_le (min_le_right _ _)⟩
      exact (hdisj hm).notMem_of_mem_left (hsub_ab p₁ hmid1) (hsub_ab p₂ hmid2)
  let key : Fin M → ℝ := fun i ↦ a0 (idxEquiv.symm i)
  let σ : Equiv.Perm (Fin M) := Tuple.sort key
  let p_ord : Fin M → Fin K × Fin (N + 1) := fun i ↦ idxEquiv.symm (σ i)
  have hp_inj : Function.Injective p_ord := idxEquiv.symm.injective.comp σ.injective
  have hb_le_a {i j : Fin M} (hij : i < j) : b0 (p_ord i) ≤ a0 (p_ord j) := by
    rcases hdisj_ab (p_ord i) (p_ord j) (hp_inj.ne hij.ne) with hle | hge
    · exact hle
    · exfalso
      have ha_le : a0 (p_ord i) ≤ a0 (p_ord j) := Tuple.monotone_sort key hij.le
      linarith [ha0_lt (p_ord j)]
  let grid : ℕ → ℝ≥0 := fun k ↦
    if hk : k < 2 * M then
      if k % 2 = 0 then (a0 (p_ord ⟨k / 2, by omega⟩)).toNNReal
      else (b0 (p_ord ⟨k / 2, by omega⟩)).toNNReal
    else if hM : 0 < M then (b0 (p_ord ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)).toNNReal else 0
  have hgrid_mono : Monotone grid := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [grid]
    by_cases hk1 : k < 2 * M <;> by_cases hk2 : k + 1 < 2 * M
    · have hkM : k / 2 < M := by omega
      have hk1M : (k + 1) / 2 < M := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h_e : (m + m) % 2 = 0 := by omega
        have h_o : (m + m + 1) % 2 ≠ 0 := by omega
        simp only [hk1, ↓reduceDIte, hk2, h_e, ↓reduceIte, h_o]
        rw [show (⟨(m + m) / 2, hkM⟩ : Fin M) = ⟨(m + m + 1) / 2, hk1M⟩ from
          Fin.ext (show (m + m) / 2 = (m + m + 1) / 2 by omega)]
        exact Real.toNNReal_mono (ha0_lt _).le
      · have h_o : (2 * m + 1) % 2 ≠ 0 := by omega
        have h_e : (2 * m + 1 + 1) % 2 = 0 := by omega
        simp only [hk1, ↓reduceDIte, hk2, h_o, ↓reduceIte, h_e]
        exact Real.toNNReal_mono (hb_le_a (Fin.mk_lt_mk.mpr (by omega)))
    · have hM : 0 < M := by omega
      have hk_e : k % 2 ≠ 0 := by omega
      simp only [hk1, ↓reduceDIte, hk2, hk_e, ↓reduceIte, hM]
      rw [show (⟨k / 2, by omega⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ from
        Fin.ext (show k / 2 = M - 1 by omega)]
    · exfalso; omega
    · simp only [hk1, ↓reduceDIte, hk2]
      exact le_rfl
  have hind_nat := isPreBrownianReal_eval_canonicalWienerMeasure.hasIndepIncrements.nat hgrid_mono
  have hind_ord : iIndepFun
      (fun (i : Fin M) (γ : C(ℝ≥0, ℝ)) ↦
        γ (b0 (p_ord i)).toNNReal - γ (a0 (p_ord i)).toNNReal) canonicalWienerMeasure := by
    refine (hind_nat.precomp (fun i j h ↦ Fin.ext (by dsimp at h; omega) :
      Function.Injective (fun i : Fin M ↦ 2 * i.val))).congr fun i ↦ .of_forall fun γ ↦ ?_
    have hiM := i.isLt
    have h2i : 2 * i.val < 2 * M := by omega
    have h2i1 : 2 * i.val + 1 < 2 * M := by omega
    have ha_eq : grid (2 * i.val) = (a0 (p_ord i)).toNNReal := by
      have h_e : (2 * i.val) % 2 = 0 := by omega
      simp only [grid, h2i, ↓reduceDIte, h_e, ↓reduceIte]
      rw [show (⟨(2 * i.val) / 2, by omega⟩ : Fin M) = i from
        Fin.ext (show (2 * i.val) / 2 = i.val by omega)]
    have hb_eq : grid (2 * i.val + 1) = (b0 (p_ord i)).toNNReal := by
      have h_o : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [grid, h2i1, ↓reduceDIte, h_o, ↓reduceIte]
      rw [show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin M) = i from
        Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)]
    simp [ha_eq, hb_eq]
  let equivM : (Fin K × Fin (N + 1)) ≃ Fin M := idxEquiv.trans σ.symm
  refine (hind_ord.precomp equivM.injective).congr fun p ↦ .of_forall fun γ ↦ ?_
  have hp_eq : p_ord (equivM p) = p := by
    dsimp only [p_ord, equivM, Equiv.trans_apply]; simp
  simp [hp_eq, a0, b0]

private lemma canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_pi
    {K : ℕ} (A B : Fin K → ℝ) (hAB : ∀ m, 0 ≤ A m ∧ A m < B m)
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂))))
    (u : Fin K → AiryFormSpace)
    (hsupp : ∀ m x, x ≤ A m ∨ B m ≤ x → airyEval (u m) x = 0) :
    HasLaw
      (fun (γ : C(ℝ≥0, ℝ)) m ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) (A m) (B m) (u m))
      (Measure.pi fun m ↦ gaussianReal 0
        ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
          mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩)
      canonicalWienerMeasure := by
  let μ : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let hW := isPreBrownianReal_eval_canonicalWienerMeasure
  let v (m : Fin K) : ℝ≥0 :=
    ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩
  let I_fn : C(ℝ≥0, ℝ) → (Fin K → ℝ) :=
    fun γ m ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) (A m) (B m) (u m)
  let t (N : ℕ) (m : Fin K) (k : ℕ) : ℝ :=
    A m + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (B m - A m)
  have ht_nonneg (N : ℕ) (m : Fin K) (k : ℕ) : 0 ≤ t N m k := by
    have hlen : 0 ≤ B m - A m := sub_nonneg.mpr (hAB m).2.le
    dsimp only [t]; exact add_nonneg (hAB m).1 (mul_nonneg (by positivity) hlen)
  have ht_lt (N : ℕ) (m : Fin K) (j : Fin (N + 1)) : t N m j.val < t N m (j.val + 1) := by
    dsimp only [t]; have hlen : 0 < B m - A m := sub_pos.mpr (hAB m).2
    have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt' : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
    gcongr
  let τ (N : ℕ) (m : Fin K) (k : ℕ) : ℝ≥0 := (t N m k).toNNReal
  have hτ_coe (N : ℕ) (m : Fin K) (k : ℕ) : (τ N m k : ℝ) = t N m k :=
    Real.coe_toNNReal _ (ht_nonneg N m k)
  let S (N : ℕ) (γ : C(ℝ≥0, ℝ)) (m : Fin K) : ℝ :=
    (1 / 2 : ℝ) * ∑ j : Fin (N + 1),
      (airyEval (u m) (t N m j.val)) ^ 2 * (γ (τ N m (j.val + 1)) - γ (τ N m j.val))
  have hS_meas (N : ℕ) : Measurable (S N) :=
    measurable_pi_iff.mpr fun m ↦ measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _)))
  have hS_tend (γ : C(ℝ≥0, ℝ)) : Tendsto (fun N ↦ S N γ) atTop (𝓝 (I_fn γ)) := by
    rw [tendsto_pi_nhds]
    intro m
    have hS_eq (N : ℕ) : S N γ m =
        -∑ j : Fin (N + 1), γ (τ N m (j.val + 1)) *
          ∫ x in Ioc (t N m j.val) (t N m (j.val + 1)),
            airyEval (u m) x * (airyDeriv (u m) : ℝ → ℝ) x := by
      let a : Fin (N + 2) → ℝ := fun k ↦ (airyEval (u m) (t N m k.val)) ^ 2
      let w : Fin (N + 2) → ℝ := fun k ↦ γ (τ N m k.val)
      have ha0 : a 0 = 0 := by simp [a, t, hsupp m (A m) (Or.inl le_rfl)]
      have haN : a (Fin.last (N + 1)) = 0 := by
        have hlast : t N m (N + 1) = B m := by
          dsimp only [t]; have hd : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [div_self hd, one_mul]; ring
        simp [a, hlast, hsupp m (B m) (Or.inr le_rfl)]
      have hleft : S N γ m =
          (1 / 2 : ℝ) * ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc) := rfl
      rw [hleft, fin_sum_by_parts ha0 haN, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff := airyEval_sq_sub_eq_integral (u m) (ht_nonneg N m j.val) (ht_lt N m j).le
      dsimp only [a, w, Fin.val_succ, Fin.val_castSucc]; rw [hdiff]; ring
    have hlim := (tendsto_riemannSum_mul_integral (hAB m).2
      (γ.continuous.comp continuous_real_toNNReal).continuousOn
      (integrableOn_airyEval_mul_airyDeriv (u m) (hAB m).1) true).neg
    rw [← intervalIntegral.integral_of_le (hAB m).2.le] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [hS_eq N]
    rfl
  have hI_meas : Measurable I_fn :=
    measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hS_tend)
  refine ⟨hI_meas.aemeasurable, ?_⟩
  have _ : ∀ m : Fin K, IsFiniteMeasure (gaussianReal 0 (v m)) := fun _ ↦ inferInstance
  refine charFunDual_eq_pi_iff.mp fun L ↦ ?_
  have hS_char (N : ℕ) :
      charFunDual (μ.map (S N)) L =
        Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 *
          ((1 / 4 : ℝ) * ∑ j : Fin (N + 1), (airyEval (u m) (t N m j.val)) ^ 4 *
            (t N m (j.val + 1) - t N m j.val))) : ℝ) / 2) := by
    let dW (p : Fin K × Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) : ℝ :=
      γ (τ N p.1 (p.2.val + 1)) - γ (τ N p.1 p.2.val)
    have hind_dW : iIndepFun dW μ :=
      iIndepFun_increments_of_pairwise_disjoint (N := N) A B hAB hdisj
    have hdW_law (p : Fin K × Fin (N + 1)) :
        HasLaw (dW p)
          (gaussianReal 0 (nnDist (τ N p.1 (p.2.val + 1) : ℝ) (τ N p.1 p.2.val : ℝ))) μ :=
      hW.hasLaw_sub (τ N p.1 (p.2.val + 1)) (τ N p.1 p.2.val)
    have hvec_gauss : HasGaussianLaw (fun (γ : C(ℝ≥0, ℝ)) p ↦ dW p γ) μ :=
      hind_dW.hasGaussianLaw fun p ↦ (hdW_law p).hasGaussianLaw
    let linS : ((Fin K × Fin (N + 1)) → ℝ) →L[ℝ] (Fin K → ℝ) :=
      { toFun := fun v m ↦ (1 / 2 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 2 * v (m, j)
        map_add' := fun x y ↦ by ext m; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum, mul_left_comm, Finset.mul_sum]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        cont := continuous_pi fun m ↦ continuous_const.mul (continuous_finsetSum Finset.univ
          fun j _ ↦ continuous_const.mul (continuous_apply (m, j))) }
    have hS_gauss : HasGaussianLaw (S N) μ := by
      rw [show S N = fun γ ↦ linS (fun p ↦ dW p γ) from rfl]
      exact hvec_gauss.map_fun linS
    let c (m : Fin K) : ℝ := L (Pi.single m 1)
    let w (p : Fin K × Fin (N + 1)) : ℝ :=
      c p.1 * (1 / 2 : ℝ) * (airyEval (u p.1) (t N p.1 p.2.val)) ^ 2
    have hLS_eq (γ : C(ℝ≥0, ℝ)) : L (S N γ) = ∑ p : Fin K × Fin (N + 1), w p * dW p γ := by
      have hdecomp : S N γ = ∑ m : Fin K, S N γ m • Pi.single m (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [S, c, w, dW]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmean : ∫ γ, L (S N γ) ∂μ = 0 := by
      simp_rw [hLS_eq]
      rw [integral_finsetSum _ fun p _ ↦
        (hdW_law p).hasGaussianLaw.integrable.const_mul (w p)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul, (hdW_law p).integral_eq, integral_id_gaussianReal, mul_zero]
    have hmem2 (p : Fin K × Fin (N + 1)) : MemLp (fun γ ↦ w p * dW p γ) 2 μ :=
      (hdW_law p).hasGaussianLaw.memLp_two.const_mul (w p)
    have hvar : Var[fun γ ↦ L (S N γ); μ] =
        ∑ m : Fin K, c m ^ 2 * ((1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 4 * (t N m (j.val + 1) - t N m j.val)) := by
      simp_rw [hLS_eq]
      rw [variance_fun_sum hmem2]
      have hcov0 (p₁ p₂ : Fin K × Fin (N + 1)) (hp : p₁ ≠ p₂) :
          cov[fun γ ↦ w p₁ * dW p₁ γ, fun γ ↦ w p₂ * dW p₂ γ; μ] = 0 :=
        ((hind_dW.indepFun hp).comp (measurable_const_mul (w p₁))
          (measurable_const_mul (w p₂))).covariance_eq_zero (hmem2 p₁) (hmem2 p₂)
      have hdiag (p : Fin K × Fin (N + 1)) :
          cov[fun γ ↦ w p * dW p γ, fun γ ↦ w p * dW p γ; μ] =
            w p ^ 2 * (t N p.1 (p.2.val + 1) - t N p.1 p.2.val) := by
        rw [covariance_self (hmem2 p).aemeasurable,
          variance_const_mul, (hdW_law p).variance_eq, variance_id_gaussianReal,
          coe_nnDist, Real.dist_eq, hτ_coe, hτ_coe,
          abs_of_nonneg (sub_nonneg.mpr (ht_lt N p.1 p.2).le)]
      have hsum1 : ∑ p₁ : Fin K × Fin (N + 1), ∑ p₂ : Fin K × Fin (N + 1),
          cov[fun γ ↦ w p₁ * dW p₁ γ, fun γ ↦ w p₂ * dW p₂ γ; μ] =
          ∑ p : Fin K × Fin (N + 1), w p ^ 2 * (t N p.1 (p.2.val + 1) - t N p.1 p.2.val) :=
        Finset.sum_congr rfl fun p₁ _ ↦ by
          rw [Finset.sum_eq_single p₁ (fun p₂ _ hne ↦ hcov0 p₁ p₂ hne.symm)
            (fun h ↦ (h (Finset.mem_univ p₁)).elim), hdiag p₁]
      rw [hsum1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    rw [hS_gauss.charFunDual_map_eq_fun L, hmean, Complex.ofReal_zero, zero_mul, zero_sub, hvar]
    dsimp only [c]; rw [neg_div]
  have hLHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L) atTop
      (𝓝 (charFunDual (μ.map I_fn) L)) := by
    have hcf_int (N : ℕ) : charFunDual (μ.map (S N)) L =
        ∫ γ, Complex.exp ((L (S N γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map (hS_meas N).aemeasurable (by fun_prop)]
    have hI_int : charFunDual (μ.map I_fn) L =
        ∫ γ, Complex.exp ((L (I_fn γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map hI_meas.aemeasurable (by fun_prop)]
    simp_rw [hcf_int, hI_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by fun_prop : Measurable (fun γ ↦
        Complex.exp ((L (S N γ) : ℂ) * Complex.I))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun γ ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul
          continuous_const)).continuousAt.tendsto.comp (hS_tend γ))
  have hRHS_lim (m : Fin K) :
      Tendsto (fun N ↦ (1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 4 * (t N m (j.val + 1) - t N m j.val))
        atTop (𝓝 (v m : ℝ)) := by
    dsimp only [v, NNReal.coe_mk]
    refine tendsto_const_nhds.mul ?_
    have hcont4 : ContinuousOn (fun x ↦ airyEval (u m) x ^ 4) (Icc (A m) (B m)) :=
      ((continuousOn_airyEval (u m)).pow 4).mono fun _ (hx : _ ∈ Icc (A m) (B m)) ↦
        (hAB m).1.trans hx.1
    have hlim := tendsto_riemannSum_mul_integral (hAB m).2 hcont4
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioc])) false
    simp_rw [mul_one, ← intervalIntegral.integral_of_le (hAB m).2.le] at hlim
    refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
    have hpart : ∑ j : Fin (N + 1), (airyEval (u m) (t N m j.val)) ^ 4 *
        (t N m (j.val + 1) - t N m j.val) =
        ∑ j : Fin (N + 1), airyEval (u m) (t N m j.val) ^ 4 *
          ∫ _ in Ioc (t N m j.val) (t N m (j.val + 1)), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_lt N m j).le), mul_one]
    simpa [t] using hpart.symm
  have hRHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L) atTop
      (𝓝 (Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 * (v m : ℝ)) : ℝ) / 2))) := by
    simp_rw [hS_char]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_const.mul (continuous_apply m))).neg.div_const 2).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr hRHS_lim))
  have hI_cf := tendsto_nhds_unique hLHS hRHS
  rw [hI_cf]
  have hfac (m : Fin K) :
      charFunDual (gaussianReal 0 (v m)) (L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)) =
        Complex.exp (-(((L (Pi.single m 1)) ^ 2 * (v m : ℝ) : ℝ) : ℂ) / 2) := by
    let M : StrongDual ℝ ℝ := L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)
    rw [charFunDual_eq_charFun_map_one M, gaussianReal_map_continuousLinearMap M,
      charFun_gaussianReal]
    simp only [map_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Complex.ofReal_one, one_pow, mul_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
    rw [neg_div]
    rfl
  have hprod :
      Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 * (v m : ℝ)) : ℝ) / 2) =
        ∏ m : Fin K,
          charFunDual (gaussianReal 0 (v m)) (L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)) := by
    rw [Finset.prod_congr rfl fun m _ ↦ hfac m, ← Complex.exp_sum, ← Finset.sum_div]
    simp only [Complex.ofReal_sum, Finset.sum_neg_distrib]
  exact hprod

/-- **Joint product Gaussian law of Wiener--Airy quadratic integrals**: for any real Brownian
motion `W`, pairwise interior-disjoint intervals `(A m, B m)` with `0 ≤ A m < B m`, and test
functions `u m ∈ AiryFormSpace` vanishing outside `(A m, B m)`, the functionals
`wienerAiryQuadIntegral (fun x ↦ W x.toNNReal ω) (A m) (B m) (u m)` (`m : Fin K`) are mutually
independent centered Gaussians with variance `(1 / 4) ∫_{A m}^{B m} u_m(x)^4 dx`. -/
theorem IsBrownianReal.hasLaw_wienerAiryQuadIntegral_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {K : ℕ} (A B : Fin K → ℝ) (hAB : ∀ m, 0 ≤ A m ∧ A m < B m)
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂))))
    (u : Fin K → AiryFormSpace)
    (hsupp : ∀ m x, x ≤ A m ∨ B m ≤ x → airyEval (u m) x = 0) :
    HasLaw
      (fun ω m ↦ wienerAiryQuadIntegral (fun x ↦ W x.toNNReal ω) (A m) (B m) (u m))
      (Measure.pi fun m ↦ gaussianReal 0
        ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
          mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩)
      P := by
  have hcan := canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_pi A B hAB hdisj u hsupp
  have hcongr :
      (fun ω m ↦ wienerAiryQuadIntegral (fun x ↦ W x.toNNReal ω) (A m) (B m) (u m)) =ᵐ[P]
      fun ω m ↦ wienerAiryQuadIntegral
        (fun x ↦ (brownianToContinuousMap W ω) x.toNNReal) (A m) (B m) (u m) := by
    filter_upwards [hW.cont] with ω hcont
    ext m; simp [brownianToContinuousMap_of_continuous hcont]
  have hm := aemeasurable_brownianToContinuousMap hW
  rw [← hW.map_path_eq_canonicalWienerMeasure] at hcan
  exact (hcan.fun_comp ⟨hm, rfl⟩).congr hcongr

end ProbabilityTheory
