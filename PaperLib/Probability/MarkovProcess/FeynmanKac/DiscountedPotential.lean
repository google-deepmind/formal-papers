module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Discounted Feynman–Kac Potentials, Ergodic Time Averages, and Strict Convexity Gap

Building on `PaperLib.Probability.MarkovProcess.PathLawFamily` and
`PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem`, this module develops continuous-path
discounted Feynman–Kac theory on topological Borel state spaces:

1. **Real-time shift semiflow and stationary Markov path laws**:
   `PaperLib.ProbabilityTheory.realPathShift`, `PaperLib.ProbabilityTheory.pathTransitionMap`,
   `PaperLib.ProbabilityTheory.IsMarkovPathLawFamily.pathTransitionKernel`,
   `PaperLib.ProbabilityTheory.stationaryPathLaw`, marginal preservation, and shift measure
   preservation.
2. **Discounted Feynman–Kac functionals and resolvent**:
   `PaperLib.ProbabilityTheory.feynmanKacPathIntegral`,
   `PaperLib.ProbabilityTheory.feynmanKacPathTimeAverage`,
   `PaperLib.ProbabilityTheory.feynmanKacInfinitePotential`, and
   `PaperLib.ProbabilityTheory.feynmanKacResolvent` with bounds, measurability, and integrability.
3. **Ergodic time-average limits and collapse identities**: horizon-truncation estimates, a.s. and
   $L^1$ convergence to the integrated resolvent, constant-potential collapse, and deterministic
   constant-ratio collapse.
4. **Strict exponential-convexity gap and `constPathLaw` examples**: quadratic remainder bound,
   strict Jensen gap
   (`PaperLib.ProbabilityTheory.integral_feynmanKacResolvent_const_lt_integral_div`), non-ergodic
   sharpness on `constPathLaw (S := ℝ)`, and an internal stationary-path non-vacuity check.

## Main declarations (in `PaperLib.ProbabilityTheory`)

* Shift semiflow & stationary laws: `realPathShift`, `realPathShift_add`,
  `continuous_uncurry_realPathShift`, `measurable_uncurry_realPathShift`, `pathTransitionMap`,
  `IsMarkovPathLawFamily.pathTransitionKernel`, `stationaryPathLaw`,
  `isProbabilityMeasure_stationaryPathLaw`, `integral_stationaryPathLaw`,
  `stationaryPathLaw_map_eval`, `measurePreserving_realPathShift_stationaryPathLaw`.
* Feynman–Kac functionals & resolvent: `feynmanKacPathIntegral`, `feynmanKacPathTimeAverage`,
  `feynmanKacInfinitePotential`, `feynmanKacResolvent`, `abs_feynmanKacInfinitePotential_le`,
  `abs_feynmanKacResolvent_le`, `measurable_feynmanKacInfinitePotential`,
  `measurable_feynmanKacResolvent`, `integral_stationaryPathLaw_feynmanKacInfinitePotential`.
* Ergodic limits & collapse identities: `feynmanKacInfinitePotential_realPathShift`,
  `abs_feynmanKacInfinitePotential_realPathShift_sub_le`,
  `abs_feynmanKacPathTimeAverage_sub_flowBirkhoffAverage_le`,
  `ae_tendsto_feynmanKacPathTimeAverage`, `tendsto_integral_norm_feynmanKacPathTimeAverage`,
  `integral_feynmanKacResolvent_const_potential`,
  `ae_tendsto_feynmanKacPathTimeAverage_const_potential`,
  `tendsto_integral_norm_feynmanKacPathTimeAverage_const_potential`,
  `feynmanKacPathIntegral_mul_right`, `abs_feynmanKacPathTimeAverage_mul_right_sub_le`,
  `tendsto_feynmanKacPathTimeAverage_mul_right`,
  `tendsto_feynmanKacPathTimeAverage_mul_right_integral`,
  `feynmanKacInfinitePotential_mul_right`, `feynmanKacResolvent_mul_right`.
* Strict convexity gap & `constPathLaw` examples: `exp_sub_sub_mul_ge_quadratic`,
  `integral_feynmanKacResolvent_const_lt_integral_div`,
  `invariant_pathTransitionKernel_constPathLaw`, `exists_not_isErgodicSemiflow_constPathLaw_real`.

## References

* Charles Hagwood, *Asymptotics of Some Feynman-Kac Functionals*, arXiv:2501.12228 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Continuous-path real-time shift semiflow and stationary Markov path laws -/

section ContinuousPathRealShift

variable {S : Type*} [TopologicalSpace S]

/-- Real-time continuous-path shift semiflow on `C(ℝ≥0, S)`: `t, ω ↦ pathShift t.toNNReal ω`. -/
def realPathShift (t : ℝ) (ω : C(ℝ≥0, S)) : C(ℝ≥0, S) := pathShift t.toNNReal ω

/-- Definitional equality for `PaperLib.ProbabilityTheory.realPathShift`. -/
theorem realPathShift_def (t : ℝ) (ω : C(ℝ≥0, S)) :
    realPathShift t ω = pathShift t.toNNReal ω := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.realPathShift`. -/
@[simp, grind =]
theorem realPathShift_apply (t : ℝ) (ω : C(ℝ≥0, S)) (s : ℝ≥0) :
    realPathShift t ω s = ω (s + t.toNNReal) := by rfl

/-- Shifting a continuous path by real time `0` is the identity. -/
@[simp, grind =]
theorem realPathShift_zero (ω : C(ℝ≥0, S)) : realPathShift 0 ω = ω := by
  rw [realPathShift_def, Real.toNNReal_zero, pathShift_zero]

/-- Shifting a continuous path by a nonpositive real time leaves it unchanged. -/
theorem realPathShift_of_nonpos {t : ℝ} (ht : t ≤ 0) (ω : C(ℝ≥0, S)) : realPathShift t ω = ω := by
  rw [realPathShift_def, Real.toNNReal_of_nonpos ht, pathShift_zero]

/-- Semiflow composition law `realPathShift (s + t) ω = realPathShift t (realPathShift s ω)` for
nonnegative times `0 ≤ s` and `0 ≤ t`. -/
theorem realPathShift_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ω : C(ℝ≥0, S)) :
    realPathShift (s + t) ω = realPathShift t (realPathShift s ω) := by
  rw [realPathShift_def, realPathShift_def, realPathShift_def, Real.toNNReal_add hs ht,
    add_comm s.toNNReal t.toNNReal, pathShift_add]

/-- Joint continuity of `(t, ω) ↦ realPathShift t ω` on `ℝ × C(ℝ≥0, S)`. -/
theorem continuous_uncurry_realPathShift :
    Continuous (Function.uncurry (realPathShift (S := S))) :=
  continuous_uncurry_pathShift.comp (continuous_real_toNNReal.prodMap continuous_id)

/-- Joint Borel measurability of `(t, ω) ↦ realPathShift t ω` on `ℝ × C(ℝ≥0, S)`. -/
theorem measurable_uncurry_realPathShift :
    Measurable (Function.uncurry (realPathShift (S := S))) :=
  continuous_uncurry_realPathShift.measurable

/-- For every `t : ℝ`, `realPathShift t` is Borel measurable on `C(ℝ≥0, S)`. -/
theorem measurable_realPathShift (t : ℝ) : Measurable (realPathShift (S := S) t) :=
  measurable_uncurry_realPathShift.comp measurable_prodMk_left

end ContinuousPathRealShift

section StationaryPathLaw

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- Time-`t` state transition measure map pushing `P x` forward along `ω ↦ ω t`. -/
noncomputable def pathTransitionMap (P : S → Measure C(ℝ≥0, S)) (t : ℝ≥0) (x : S) : Measure S :=
  (P x).map (fun ω ↦ ω t)

/-- Definitional equality for `PaperLib.ProbabilityTheory.pathTransitionMap`. -/
theorem pathTransitionMap_def (P : S → Measure C(ℝ≥0, S)) (t : ℝ≥0) (x : S) :
    pathTransitionMap P t x = (P x).map (fun ω ↦ ω t) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.pathTransitionMap` on a measurable set of states. -/
@[simp, grind =]
theorem pathTransitionMap_apply [BorelSpace S] (P : S → Measure C(ℝ≥0, S)) (t : ℝ≥0) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    pathTransitionMap P t x A = P x ((fun ω : C(ℝ≥0, S) ↦ ω t) ⁻¹' A) :=
  Measure.map_apply (ContinuousMap.measurable_eval t) hA

/-- For a Markov path law family `P` on a Borel space `S`, `pathTransitionMap P t` is measurable. -/
theorem measurable_pathTransitionMap [BorelSpace S] {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (t : ℝ≥0) : Measurable (pathTransitionMap P t) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  rw [show (fun x ↦ pathTransitionMap P t x A) =
      fun x ↦ P x ((fun ω : C(ℝ≥0, S) ↦ ω t) ⁻¹' A) from
    funext fun x ↦ pathTransitionMap_apply P t x hA]
  exact (Measure.measurable_coe ((ContinuousMap.measurable_eval t) hA)).comp hP.measurable

/-- Time-`t` Markov transition kernel `Kernel S S` induced by a Markov path law family `P`. -/
noncomputable def IsMarkovPathLawFamily.pathTransitionKernel [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) (t : ℝ≥0) : Kernel S S :=
  ⟨pathTransitionMap P t, measurable_pathTransitionMap hP t⟩

/-- Pointwise evaluation of `IsMarkovPathLawFamily.pathTransitionKernel`. -/
@[simp, grind =]
theorem IsMarkovPathLawFamily.pathTransitionKernel_apply [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) (t : ℝ≥0) (x : S) :
    IsMarkovPathLawFamily.pathTransitionKernel hP t x = pathTransitionMap P t x := by rfl

/-- For every `t : ℝ≥0`, `IsMarkovPathLawFamily.pathTransitionKernel hP t` is a Markov kernel. -/
theorem IsMarkovPathLawFamily.isMarkovKernel_pathTransitionKernel [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) (t : ℝ≥0) :
    IsMarkovKernel (IsMarkovPathLawFamily.pathTransitionKernel hP t) :=
  ⟨fun x ↦ ⟨by
    rw [IsMarkovPathLawFamily.pathTransitionKernel_apply,
      pathTransitionMap_apply P t x MeasurableSet.univ, preimage_univ]
    exact (hP.isProbabilityMeasure x).measure_univ⟩⟩

/-- Stationary path measure on `C(ℝ≥0, S)` mixing `P` with respect to `m : Measure S`. -/
noncomputable def stationaryPathLaw (P : S → Measure C(ℝ≥0, S)) (m : Measure S) :
    Measure C(ℝ≥0, S) := m.bind P

/-- Definitional equality for `PaperLib.ProbabilityTheory.stationaryPathLaw`. -/
theorem stationaryPathLaw_def (P : S → Measure C(ℝ≥0, S)) (m : Measure S) :
    stationaryPathLaw P m = m.bind P := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.stationaryPathLaw` on a measurable path event. -/
@[simp, grind =]
theorem stationaryPathLaw_apply {P : S → Measure C(ℝ≥0, S)} {m : Measure S}
    (hP : AEMeasurable P m) {E : Set C(ℝ≥0, S)} (hE : MeasurableSet E) :
    stationaryPathLaw P m E = ∫⁻ x, P x E ∂m := Measure.bind_apply hE hP

/-- When `m` is a probability measure and `P` is Markov, `stationaryPathLaw P m` is a
probability measure. -/
theorem isProbabilityMeasure_stationaryPathLaw {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (m : Measure S) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (stationaryPathLaw P m) :=
  ⟨by rw [stationaryPathLaw_apply hP.measurable.aemeasurable .univ]
      simp [fun x ↦ (hP.isProbabilityMeasure x).measure_univ]⟩

private lemma isFiniteMeasure_stationaryPathLaw {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (m : Measure S) [IsFiniteMeasure m] :
    IsFiniteMeasure (stationaryPathLaw P m) :=
  ⟨by rw [stationaryPathLaw_apply hP.measurable.aemeasurable .univ]
      simp [fun x ↦ (hP.isProbabilityMeasure x).measure_univ, measure_lt_top m univ]⟩

/-- Unfolding a Bochner integral against `stationaryPathLaw P m` for a bounded measurable path
observable under a Markov path law family and a finite initial measure. -/
theorem integral_stationaryPathLaw {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsFiniteMeasure m]
    {F : C(ℝ≥0, S) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bdd : ∀ ω, |F ω| ≤ M) :
    ∫ ω, F ω ∂stationaryPathLaw P m = ∫ x, (∫ ω, F ω ∂P x) ∂m := by
  have hfin : IsFiniteMeasure (m.bind P) := isFiniteMeasure_stationaryPathLaw hP m
  rw [stationaryPathLaw_def]
  exact Measure.integral_bind hP.measurable.aemeasurable
    (Integrable.of_bound hF.aestronglyMeasurable (max M 0)
      (Eventually.of_forall fun ω ↦ (hF_bdd ω).trans (le_max_left M 0)))

/-- Under invariance `(IsMarkovPathLawFamily.pathTransitionKernel hP t).Invariant m`, the time-`t`
coordinate marginal of `stationaryPathLaw P m` equals `m`. -/
theorem stationaryPathLaw_map_eval [BorelSpace S] {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} {t : ℝ≥0}
    (hinv : (IsMarkovPathLawFamily.pathTransitionKernel hP t).Invariant m) :
    (stationaryPathLaw P m).map (fun ω ↦ ω t) = m := by
  ext A hA
  rw [Measure.map_apply (ContinuousMap.measurable_eval t) hA,
    stationaryPathLaw_apply hP.measurable.aemeasurable ((ContinuousMap.measurable_eval t) hA),
    show (fun x : S ↦ P x ((fun ω : C(ℝ≥0, S) ↦ ω t) ⁻¹' A)) =
        fun x ↦ IsMarkovPathLawFamily.pathTransitionKernel hP t x A from funext fun x ↦ by
      rw [IsMarkovPathLawFamily.pathTransitionKernel_apply, pathTransitionMap_apply P t x hA],
    ← Measure.bind_apply hA (IsMarkovPathLawFamily.pathTransitionKernel hP t).aemeasurable]
  exact congrArg (fun ν : Measure S ↦ ν A) hinv.def

/-- If `m` is a finite measure invariant under `IsMarkovPathLawFamily.pathTransitionKernel hP s` for
every `s : ℝ≥0`, then `realPathShift t` preserves `stationaryPathLaw P m` for every `t : ℝ`. -/
theorem measurePreserving_realPathShift_stationaryPathLaw [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsFiniteMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m) (t : ℝ) :
    MeasurePreserving (realPathShift (S := S) t) (stationaryPathLaw P m)
      (stationaryPathLaw P m) := by
  have := isFiniteMeasure_stationaryPathLaw hP m
  refine ⟨measurable_realPathShift t, ?_⟩; ext E hE
  rw [Measure.map_apply (measurable_realPathShift t) hE,
    ← ofReal_measureReal (s := realPathShift t ⁻¹' E), ← ofReal_measureReal (s := E)]
  congr 1
  let H : C(ℝ≥0, S) → ℝ := E.indicator 1
  have hH_meas : Measurable H := measurable_const.indicator hE
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ E <;> simp [H, hω]
  let g : S → ℝ := fun y ↦ ∫ ω', H ω' ∂P y
  have hg_meas : Measurable g :=
    (measurable_integral_pathLaw hP (F := fun q : Unit × S × C(ℝ≥0, S) ↦ H q.2.2)
      (hH_meas.comp measurable_snd.snd)).comp (measurable_prodMk_left (x := ()))
  have hg_bdd : ∀ y, |g y| ≤ 1 := fun y ↦ by
    have := hP.isProbabilityMeasure y; rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω' ↦
      (Real.norm_eq_abs _).trans_le (hH_bdd ω'))).trans_eq (by simp)
  have hmark : (fun x : S ↦ ∫ ω, H (realPathShift t ω) ∂P x) =
      fun x ↦ ∫ ω, g (ω t.toNNReal) ∂P x := funext fun x ↦ by
    simpa only [one_mul, realPathShift_def] using hP.markov_integral t.toNNReal x
      (G := fun _ ↦ 1) (H := H) (M₁ := 1) (M₂ := 1) measurable_const hH_meas
      (fun _ ↦ by norm_num) hH_bdd
  rw [show (stationaryPathLaw P m).real (realPathShift t ⁻¹' E) =
        ∫ ω, H (realPathShift t ω) ∂stationaryPathLaw P m from by
      rw [show (fun ω ↦ H (realPathShift t ω)) = (realPathShift t ⁻¹' E).indicator 1 from
        funext fun ω ↦ by by_cases hω : realPathShift t ω ∈ E <;> simp [H, hω],
        integral_indicator_one ((measurable_realPathShift t) hE)],
    (integral_indicator_one hE).symm,
    integral_stationaryPathLaw hP (F := fun ω ↦ H (realPathShift t ω))
      (hH_meas.comp (measurable_realPathShift t)) (fun ω ↦ hH_bdd _),
    hmark, ← integral_stationaryPathLaw hP (F := fun ω ↦ g (ω t.toNNReal))
      (hg_meas.comp (ContinuousMap.measurable_eval t.toNNReal)) (fun ω ↦ hg_bdd _),
    ← integral_map (ContinuousMap.measurable_eval t.toNNReal).aemeasurable
      hg_meas.aestronglyMeasurable,
    stationaryPathLaw_map_eval hP (hinv t.toNNReal)]
  exact (integral_stationaryPathLaw hP hH_meas hH_bdd).symm

end StationaryPathLaw

/-! ### Discounted Feynman–Kac path functionals and resolvent -/

section DiscountedPotentials

variable {S : Type*} [TopologicalSpace S]

/-- Finite-horizon discounted Feynman–Kac path integral over `[t, T]`. -/
noncomputable def feynmanKacPathIntegral (K q : S → ℝ) (T t : ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
  ∫ s in t..T, q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal))

/-- Definitional equality for `PaperLib.ProbabilityTheory.feynmanKacPathIntegral`. -/
theorem feynmanKacPathIntegral_def (K q : S → ℝ) (T t : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathIntegral K q T t ω =
      ∫ s in t..T, q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal)) := by rfl

/-- When the start and end horizons coincide, `feynmanKacPathIntegral` vanishes. -/
@[simp, grind =]
theorem feynmanKacPathIntegral_self (K q : S → ℝ) (t : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathIntegral K q t t ω = 0 := by
  rw [feynmanKacPathIntegral_def, intervalIntegral.integral_same]

/-- `feynmanKacPathIntegral` vanishes for the zero payoff `q = 0`. -/
@[simp, grind =]
theorem feynmanKacPathIntegral_zero_left (K : S → ℝ) (T t : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathIntegral K 0 T t ω = 0 := by simp [feynmanKacPathIntegral_def]

/-- Cesàro time average of `feynmanKacPathIntegral` over `[0, T]`. -/
noncomputable def feynmanKacPathTimeAverage (K q : S → ℝ) (T : ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, feynmanKacPathIntegral K q T t ω

/-- Definitional equality for `PaperLib.ProbabilityTheory.feynmanKacPathTimeAverage`. -/
theorem feynmanKacPathTimeAverage_def (K q : S → ℝ) (T : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathTimeAverage K q T ω =
      T⁻¹ * ∫ t in (0 : ℝ)..T, feynmanKacPathIntegral K q T t ω := by rfl

/-- At horizon `T = 0`, `feynmanKacPathTimeAverage` vanishes. -/
@[simp, grind =]
theorem feynmanKacPathTimeAverage_zero (K q : S → ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathTimeAverage K q 0 ω = 0 := by simp [feynmanKacPathTimeAverage_def]

/-- `feynmanKacPathTimeAverage` vanishes for the zero payoff `q = 0`. -/
@[simp, grind =]
theorem feynmanKacPathTimeAverage_zero_func (K : S → ℝ) (T : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacPathTimeAverage K 0 T ω = 0 := by simp [feynmanKacPathTimeAverage_def]

/-- Infinite-horizon discounted Feynman–Kac path potential on `Ioi 0`. -/
noncomputable def feynmanKacInfinitePotential (K q : S → ℝ) (ω : C(ℝ≥0, S)) : ℝ :=
  ∫ u in Ioi (0 : ℝ), q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal))

/-- Definitional equality for `PaperLib.ProbabilityTheory.feynmanKacInfinitePotential`. -/
theorem feynmanKacInfinitePotential_def (K q : S → ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacInfinitePotential K q ω =
      ∫ u in Ioi (0 : ℝ),
        q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal)) := by rfl

/-- `feynmanKacInfinitePotential` vanishes for the zero payoff `q = 0`. -/
@[simp, grind =]
theorem feynmanKacInfinitePotential_zero_func (K : S → ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacInfinitePotential K 0 ω = 0 := by simp [feynmanKacInfinitePotential_def]

/-- State-space Feynman–Kac resolvent `R_K q (x) = ∫ ω, feynmanKacInfinitePotential K q ω ∂P x`. -/
noncomputable def feynmanKacResolvent (P : S → Measure C(ℝ≥0, S)) (K q : S → ℝ) (x : S) : ℝ :=
  ∫ ω, feynmanKacInfinitePotential K q ω ∂P x

/-- Definitional equality for `PaperLib.ProbabilityTheory.feynmanKacResolvent`. -/
theorem feynmanKacResolvent_def (P : S → Measure C(ℝ≥0, S)) (K q : S → ℝ) (x : S) :
    feynmanKacResolvent P K q x = ∫ ω, feynmanKacInfinitePotential K q ω ∂P x := by rfl

/-- `feynmanKacResolvent` vanishes for the zero payoff `q = 0`. -/
@[simp, grind =]
theorem feynmanKacResolvent_zero_func (P : S → Measure C(ℝ≥0, S)) (K : S → ℝ) (x : S) :
    feynmanKacResolvent P K 0 x = 0 := by simp [feynmanKacResolvent_def]

private lemma continuous_path_potential {K : S → ℝ} (hK : Continuous K) (ω : C(ℝ≥0, S)) :
    Continuous (fun τ : ℝ ↦ K (ω τ.toNNReal)) :=
  hK.comp (ω.continuous.comp continuous_real_toNNReal)

private lemma intervalIntegrable_path_potential {K : S → ℝ} (hK : Continuous K) (ω : C(ℝ≥0, S))
    (a b : ℝ) : IntervalIntegrable (fun τ : ℝ ↦ K (ω τ.toNNReal)) volume a b :=
  (continuous_path_potential hK ω).intervalIntegrable a b

private lemma mul_sub_le_intervalIntegral_potential {K : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hK_low : ∀ x, M ≤ K x) (ω : C(ℝ≥0, S)) {a b : ℝ} (hab : a ≤ b) :
    M * (b - a) ≤ ∫ τ in a..b, K (ω τ.toNNReal) := by
  rw [← show ∫ _ in a..b, M = M * (b - a) by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
  exact intervalIntegral.integral_mono hab intervalIntegrable_const
    (intervalIntegrable_path_potential hK ω a b) fun τ ↦ hK_low (ω τ.toNNReal)

private lemma intervalIntegral_potential_le_mul_sub {K : S → ℝ} (hK : Continuous K) {B : ℝ}
    (hK_high : ∀ x, K x ≤ B) (ω : C(ℝ≥0, S)) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in a..b, K (ω τ.toNNReal) ≤ B * (b - a) := by
  rw [← show ∫ _ in a..b, B = B * (b - a) by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
  exact intervalIntegral.integral_mono hab (intervalIntegrable_path_potential hK ω a b)
    intervalIntegrable_const fun τ ↦ hK_high (ω τ.toNNReal)

private lemma measurable_intervalIntegral_max_right {F : C(ℝ≥0, S) × ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : C(ℝ≥0, S) × ℝ ↦ ∫ τ in (0 : ℝ)..max p.2 0, F p τ) :=
  measurable_intervalIntegral_zero (g := fun p : C(ℝ≥0, S) × ℝ ↦ max p.2 0)
    (measurable_snd.max measurable_const) (fun p ↦ le_max_right p.2 0) hF

private lemma measurable_intervalIntegral_potential_max {K : S → ℝ} (hK : Continuous K) :
    Measurable (fun p : C(ℝ≥0, S) × ℝ ↦ ∫ τ in (0 : ℝ)..max p.2 0, K (p.1 τ.toNNReal)) :=
  measurable_intervalIntegral_max_right (hK.comp (continuous_eval.comp
    (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).measurable

private lemma integral_exp_neg_mul_sub {M T : ℝ} (hM : 0 < M) :
    ∫ t in (0 : ℝ)..T, Real.exp (-M * (T - t)) = (1 - Real.exp (-M * T)) / M := by
  have hderiv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-M * (T - s)) / M) (Real.exp (-M * (T - t))) t :=
    fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -M * (T - s)) M t := by
        have h := ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-M); simpa using h
      convert hd1.exp.div_const M using 1; field_simp [hM.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring

private lemma integrable_prod_Ioi_of_exp_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α × ℝ → ℝ} (hf : Measurable f) {C M : ℝ} (hM : 0 < M)
    (hbd : ∀ a : α, ∀ u ∈ Ioi (0 : ℝ), ‖f (a, u)‖ ≤ C * Real.exp (-M * u)) :
    Integrable f (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-M * u)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -M) (by linarith) 0).const_mul C
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun a ↦ hdom.mono'
      (hf.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; exact Eventually.of_forall (hbd a)
  · refine Integrable.of_bound
      (hf.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable (max (C / M) 0)
      (Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
    refine le_trans ?_ (le_max_left _ 0)
    calc ∫ u in Ioi (0 : ℝ), ‖f (a, u)‖ ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-M * u) := by
          refine setIntegral_mono_on ?_ hdom measurableSet_Ioi (hbd a)
          refine hdom.norm.mono'
            (hf.comp (measurable_prodMk_left (x := a))).norm.aestronglyMeasurable ?_
          rw [ae_restrict_iff' measurableSet_Ioi]
          exact Eventually.of_forall fun u hu ↦ by
            rw [norm_norm]; exact (hbd a u hu).trans (le_abs_self _)
      _ = C / M := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -M) (by linarith) 0,
            mul_zero, Real.exp_zero]; field_simp [hM.ne']

section PotentialRegularity

variable [MeasurableSpace S] [BorelSpace S]

private lemma integrableOn_feynmanKac_tail {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M)
    (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L)
    (ω : C(ℝ≥0, S)) {t T : ℝ} (htT : t ≤ T) :
    IntegrableOn
      (fun s : ℝ ↦ q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal)))
      (Ioi T) volume := by
  have hcont_int := intervalIntegral.continuous_primitive (intervalIntegrable_path_potential hK ω) t
  refine ((integrableOn_exp_mul_Ioi (a := -M) (by linarith) T).const_mul
    (L * Real.exp (M * t))).mono'
    ((hq_meas.comp (ω.continuous.comp continuous_real_toNNReal).measurable).mul
      (Real.continuous_exp.measurable.comp hcont_int.neg.measurable)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s hs ↦ ?_
  have hlow := mul_sub_le_intervalIntegral_potential hK hK_low ω (htT.trans hs.out.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-∫ τ in t..s, K (ω τ.toNNReal)) ≤ Real.exp (M * t) * Real.exp (-M * s) :=
    by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul (hq_bdd _) hexp (Real.exp_pos _).le
    ((abs_nonneg _).trans (hq_bdd (ω 0)))).trans_eq (by ring)

private lemma intervalIntegrable_feynmanKac_discounted {K q : S → ℝ} (hK : Continuous K) {L : ℝ}
    (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) (ω : C(ℝ≥0, S)) (a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ q (ω s.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal)))
      volume a b := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal))) :=
    Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (intervalIntegrable_path_potential hK ω) 0).neg
  obtain ⟨C₀, hC₀⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine MeasureTheory.IntegrableOn.intervalIntegrable
    ((integrableOn_const (C := max L 0 * max C₀ 0) (hs := isCompact_uIcc.measure_lt_top.ne)).mono'
      ((hq_meas.comp (ω.continuous.comp continuous_real_toNNReal).measurable).mul
        hcont.measurable).aestronglyMeasurable ?_)
  rw [ae_restrict_iff' measurableSet_uIcc]
  exact Eventually.of_forall fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hq_bdd _).trans (le_max_left L 0)) ((hC₀ s hs).trans (le_max_left C₀ 0))
      (abs_nonneg _) (le_max_right L 0)

/-- Uniform bound `|feynmanKacInfinitePotential K q ω| ≤ L / M` for `0 < M ≤ K` and `|q| ≤ L`. -/
theorem abs_feynmanKacInfinitePotential_le {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M)
    (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L)
    (ω : C(ℝ≥0, S)) : |feynmanKacInfinitePotential K q ω| ≤ L / M := by
  have hint := integrableOn_feynmanKac_tail hK hM hK_low hq_meas hq_bdd ω (t := 0) (T := 0) le_rfl
  have hdom : IntegrableOn (fun u : ℝ ↦ L * Real.exp (-M * u)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -M) (by linarith) 0).const_mul L
  rw [feynmanKacInfinitePotential_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Ioi (0 : ℝ), ‖q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal))‖
      ≤ ∫ u in Ioi (0 : ℝ), L * Real.exp (-M * u) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun u hu ↦ ?_
        have hlow := mul_sub_le_intervalIntegral_potential hK hK_low ω hu.out.le
        rw [sub_zero] at hlow; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hq_bdd _) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          ((abs_nonneg _).trans (hq_bdd (ω 0)))
    _ = L / M := by
        rw [integral_const_mul, integral_exp_mul_Ioi (a := -M) (by linarith) 0,
          mul_zero, Real.exp_zero]; field_simp [hM.ne']

/-- Uniform bound `|feynmanKacResolvent P K q x| ≤ L / M` when `P x` is a probability measure. -/
theorem abs_feynmanKacResolvent_le {P : S → Measure C(ℝ≥0, S)}
    (hprob : ∀ x, IsProbabilityMeasure (P x)) {K q : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) (x : S) : |feynmanKacResolvent P K q x| ≤ L / M := by
  have := hprob x; rw [feynmanKacResolvent_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := L / M) (Eventually.of_forall fun ω ↦
    (Real.norm_eq_abs _).trans_le
      (abs_feynmanKacInfinitePotential_le hK hM hK_low hq_meas hq_bdd ω))).trans_eq (by simp)

/-- Borel measurability of `feynmanKacInfinitePotential K q` on `C(ℝ≥0, S)`. -/
theorem measurable_feynmanKacInfinitePotential {K q : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) : Measurable (feynmanKacInfinitePotential K q) := by
  let H : C(ℝ≥0, S) → ℝ → ℝ := fun ω u ↦
    q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..max u 0, K (ω τ.toNNReal))
  have hH_meas : Measurable (Function.uncurry H) :=
    (hq_meas.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable).mul
      (Real.continuous_exp.measurable.comp (measurable_intervalIntegral_potential_max hK).neg)
  refine measurable_of_tendsto_metrizable (fun n : ℕ ↦
      measurable_intervalIntegral_zero (g := fun _ ↦ (n : ℝ)) measurable_const
        (fun _ ↦ Nat.cast_nonneg n) hH_meas)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  simp_rw [show ∀ n : ℕ, (∫ u in (0 : ℝ)..(n : ℝ), H ω u) = ∫ u in (0 : ℝ)..(n : ℝ),
      q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal)) from fun n ↦
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (Nat.cast_nonneg n)] at hu; simp [H, max_eq_left hu.1]]
  rw [feynmanKacInfinitePotential_def]
  exact intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_feynmanKac_tail hK hM hK_low hq_meas hq_bdd ω (t := 0) (T := 0) le_rfl)
    tendsto_natCast_atTop_atTop

/-- Borel measurability of `feynmanKacResolvent P K q` on `S` for a Markov path law family `P`. -/
theorem measurable_feynmanKacResolvent {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M)
    (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    Measurable (feynmanKacResolvent P K q) :=
  (measurable_integral_pathLaw hP (F := fun r : Unit × S × C(ℝ≥0, S) ↦
    feynmanKacInfinitePotential K q r.2.2)
    ((measurable_feynmanKacInfinitePotential hK hM hK_low hq_meas hq_bdd).comp
      measurable_snd.snd)).comp (measurable_prodMk_left (x := ()))

/-- Integrability of `feynmanKacInfinitePotential K q` under any finite measure on `C(ℝ≥0, S)`. -/
theorem integrable_feynmanKacInfinitePotential (μ : Measure C(ℝ≥0, S)) [IsFiniteMeasure μ]
    {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    Integrable (feynmanKacInfinitePotential K q) μ :=
  Integrable.of_bound
    (measurable_feynmanKacInfinitePotential hK hM hK_low hq_meas hq_bdd).aestronglyMeasurable
    (max (L / M) 0) (Eventually.of_forall fun ω ↦
      (abs_feynmanKacInfinitePotential_le hK hM hK_low hq_meas hq_bdd ω).trans (le_max_left _ 0))

/-- Integrability of `feynmanKacResolvent P K q` under any finite measure `m` on `S`. -/
theorem integrable_feynmanKacResolvent {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (m : Measure S) [IsFiniteMeasure m]
    {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    Integrable (feynmanKacResolvent P K q) m :=
  Integrable.of_bound
    (measurable_feynmanKacResolvent hP hK hM hK_low hq_meas hq_bdd).aestronglyMeasurable
    (max (L / M) 0) (Eventually.of_forall fun x ↦
      (abs_feynmanKacResolvent_le hP.isProbabilityMeasure hK hM hK_low hq_meas hq_bdd x).trans
        (le_max_left _ 0))

/-- Under `stationaryPathLaw P m`, `∫ ω, feynmanKacInfinitePotential K q ω ∂stationaryPathLaw P m =
∫ x, feynmanKacResolvent P K q x ∂m`. -/
theorem integral_stationaryPathLaw_feynmanKacInfinitePotential {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsFiniteMeasure m]
    {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    ∫ ω, feynmanKacInfinitePotential K q ω ∂stationaryPathLaw P m =
      ∫ x, feynmanKacResolvent P K q x ∂m := by
  have hfin : IsFiniteMeasure (m.bind P) := isFiniteMeasure_stationaryPathLaw hP m
  rw [stationaryPathLaw_def]
  exact Measure.integral_bind hP.measurable.aemeasurable
    (integrable_feynmanKacInfinitePotential (m.bind P) hK hM hK_low hq_meas hq_bdd)

end PotentialRegularity

end DiscountedPotentials

/-! ### Ergodic Feynman–Kac time-average limits and collapse identities -/

section ErgodicFeynmanKacLimit

section DeterministicRatioCollapse

variable {S : Type*} [TopologicalSpace S]

/-- **Constant-ratio pathwise identity**: for continuous `K` and `c : ℝ`,
`feynmanKacPathIntegral K (fun x ↦ c * K x) T t ω =
c * (1 - Real.exp (-∫ τ in t..T, K (ω τ.toNNReal)))`. -/
theorem feynmanKacPathIntegral_mul_right {K : S → ℝ} (hK : Continuous K) (c T t : ℝ)
    (ω : C(ℝ≥0, S)) :
    feynmanKacPathIntegral K (fun x ↦ c * K x) T t ω =
      c * (1 - Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))) := by
  let A : ℝ → ℝ := fun s ↦ ∫ τ in t..s, K (ω τ.toNNReal)
  have hA_deriv : ∀ s : ℝ, HasDerivAt A (K (ω s.toNNReal)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_path_potential hK ω t s)
      ((continuous_path_potential hK ω).stronglyMeasurableAtFilter _ _)
      (continuous_path_potential hK ω).continuousAt
  have hG_deriv : ∀ s ∈ uIcc t T, HasDerivAt (fun s : ℝ ↦ -c * Real.exp (-A s))
      (c * K (ω s.toNNReal) * Real.exp (-A s)) s := fun s _ ↦ by
    have h1 := ((hA_deriv s).neg.exp.const_mul (-c)); rw [Pi.neg_apply] at h1
    convert h1 using 1; ring
  rw [feynmanKacPathIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (Continuous.intervalIntegrable ((continuous_const.mul (continuous_path_potential hK ω)).mul
      (Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (intervalIntegrable_path_potential hK ω) t).neg))
      t T)]
  simp only [A, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]; ring

private lemma intervalIntegrable_exp_neg_potential_rev {K : S → ℝ} (hK : Continuous K)
    (ω : C(ℝ≥0, S)) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))) volume 0 T := by
  have hint_K := intervalIntegrable_path_potential hK ω
  rw [show (fun t : ℝ ↦ Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))) = fun t ↦
      Real.exp (-((∫ τ in (0 : ℝ)..T, K (ω τ.toNNReal)) -
        ∫ τ in (0 : ℝ)..t, K (ω τ.toNNReal))) from
    funext fun t ↦ by rw [intervalIntegral.integral_interval_sub_left (hint_K 0 T) (hint_K 0 t)]]
  exact (Real.continuous_exp.comp
    (continuous_const.sub (intervalIntegral.continuous_primitive hint_K 0)).neg).intervalIntegrable
    0 T

/-- Deterministic error bound for the constant-ratio Cesàro average (`q = c * K`) for `0 < T`. -/
theorem abs_feynmanKacPathTimeAverage_mul_right_sub_le {K : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) (c : ℝ) (ω : C(ℝ≥0, S)) {T : ℝ} (hT : 0 < T) :
    |feynmanKacPathTimeAverage K (fun x ↦ c * K x) T ω - c| ≤
      |c| * (1 - Real.exp (-M * T)) / (M * T) := by
  have hint_exp := intervalIntegrable_exp_neg_potential_rev hK ω T
  have heq : feynmanKacPathTimeAverage K (fun x ↦ c * K x) T ω - c =
      -(c * T⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))) := by
    rw [feynmanKacPathTimeAverage_def,
      show ∫ t in (0 : ℝ)..T, feynmanKacPathIntegral K (fun x ↦ c * K x) T t ω =
        ∫ t in (0 : ℝ)..T, (c - c * Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))) from
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [feynmanKacPathIntegral_mul_right hK c T t ω]; ring,
      intervalIntegral.integral_sub intervalIntegrable_const (hint_exp.const_mul c),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
      mul_sub, show T⁻¹ * (T * c) = c by field_simp [hT.ne']]; ring
  rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le),
    abs_of_nonneg (intervalIntegral.integral_nonneg hT.le fun t _ ↦ (Real.exp_pos _).le)]
  have hbound := (intervalIntegral.integral_mono_on hT.le hint_exp
    (Continuous.intervalIntegrable (by fun_prop) 0 T :
      IntervalIntegrable (fun t ↦ Real.exp (-M * (T - t))) volume 0 T)
    fun t ht ↦ Real.exp_le_exp.mpr
      (by linarith [mul_sub_le_intervalIntegral_potential hK hK_low ω ht.2])).trans_eq
    (integral_exp_neg_mul_sub hM)
  calc |c| * T⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp (-∫ τ in t..T, K (ω τ.toNNReal))
      ≤ |c| * T⁻¹ * ((1 - Real.exp (-M * T)) / M) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hT.le))
    _ = |c| * (1 - Real.exp (-M * T)) / (M * T) := by ring

/-- **Constant-ratio deterministic convergence**: for every path `ω : C(ℝ≥0, S)` and
continuous `K` with `0 < M ≤ K x`, `feynmanKacPathTimeAverage K (fun x ↦ c * K x) T ω → c`. -/
theorem tendsto_feynmanKacPathTimeAverage_mul_right {K : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) (c : ℝ) (ω : C(ℝ≥0, S)) :
    Tendsto (fun T : ℝ ↦ feynmanKacPathTimeAverage K (fun x ↦ c * K x) T ω) atTop (𝓝 c) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      (Real.norm_eq_abs _).trans_le (abs_feynmanKacPathTimeAverage_mul_right_sub_le hK hM hK_low
        c ω hT))
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)))).div_atTop
      (tendsto_id.const_mul_atTop hM)))

/-- Integral-form specialization of `tendsto_feynmanKacPathTimeAverage_mul_right` for any
probability measure `m` on `S`. -/
theorem tendsto_feynmanKacPathTimeAverage_mul_right_integral [MeasurableSpace S] {m : Measure S}
    [IsProbabilityMeasure m] {K : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M)
    (hK_low : ∀ x, M ≤ K x) (c : ℝ) (ω : C(ℝ≥0, S)) :
    Tendsto (fun T : ℝ ↦ feynmanKacPathTimeAverage K (fun x ↦ c * K x) T ω) atTop
      (𝓝 (∫ x, ((c * K x) / K x) ∂m)) := by
  rw [show (fun x : S ↦ (c * K x) / K x) = fun _ ↦ c from funext fun x ↦ by
      have hKx : K x ≠ 0 := (hM.trans_le (hK_low x)).ne'; field_simp [hKx],
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  exact tendsto_feynmanKacPathTimeAverage_mul_right hK hM hK_low c ω

/-- Pathwise infinite-horizon collapse: `feynmanKacInfinitePotential K (fun x ↦ c * K x) ω = c`. -/
theorem feynmanKacInfinitePotential_mul_right {K : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M)
    (hK_low : ∀ x, M ≤ K x) (c : ℝ) (ω : C(ℝ≥0, S)) :
    feynmanKacInfinitePotential K (fun x ↦ c * K x) ω = c := by
  let A : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal)
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (K (ω u.toNNReal)) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_path_potential hK ω 0 u)
      ((continuous_path_potential hK ω).stronglyMeasurableAtFilter _ _)
      (continuous_path_potential hK ω).continuousAt
  have hG_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -c * Real.exp (-A s))
      (c * K (ω u.toNNReal) * Real.exp (-A u)) u := fun u _ ↦ by
    have h1 := ((hA_deriv u).neg.exp.const_mul (-c)); rw [Pi.neg_apply] at h1
    convert h1 using 1; ring
  have hA_lim : Tendsto (fun s : ℝ ↦ -c * Real.exp (-A s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono' atTop
        ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
          change s * M ≤ A s
          simpa only [sub_zero, mul_comm M s] using
            mul_sub_le_intervalIntegral_potential hK hK_low ω hs)
        (tendsto_id.atTop_mul_const hM)))).const_mul (-c)
  rw [feynmanKacInfinitePotential_def]
  have hG0 : -c * Real.exp (-A 0) = -c := by simp [A]
  rcases le_total 0 c with hc | hc
  · linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv (fun u _ ↦
      mul_nonneg (mul_nonneg hc (hM.le.trans (hK_low _))) (Real.exp_pos _).le) hA_lim, hG0]
  · linarith [integral_Ioi_of_hasDerivAt_of_nonpos' hG_deriv (fun u _ ↦
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (hM.le.trans (hK_low _)))
        (Real.exp_pos _).le) hA_lim, hG0]

/-- State-space resolvent collapse: `feynmanKacResolvent P K (fun x ↦ c * K x) x = c`. -/
theorem feynmanKacResolvent_mul_right {P : S → Measure C(ℝ≥0, S)}
    (hprob : ∀ x, IsProbabilityMeasure (P x)) {K : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) (c : ℝ) (x : S) :
    feynmanKacResolvent P K (fun y ↦ c * K y) x = c := by
  have := hprob x
  rw [feynmanKacResolvent_def, show (fun ω : C(ℝ≥0, S) ↦
    feynmanKacInfinitePotential K (fun y ↦ c * K y) ω) = fun _ ↦ c from
    funext (feynmanKacInfinitePotential_mul_right hK hM hK_low c), integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

end DeterministicRatioCollapse

section GeneralErgodicAndConstantPotential

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Shift decomposition for `feynmanKacInfinitePotential` when `0 ≤ t ≤ T`. -/
theorem feynmanKacInfinitePotential_realPathShift {K q : S → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) (ω : C(ℝ≥0, S)) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    feynmanKacInfinitePotential K q (realPathShift t ω) - feynmanKacPathIntegral K q T t ω =
      ∫ s in Ioi T, q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal)) := by
  let g : ℝ → ℝ := fun s ↦ q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal))
  have hshift_eq : ∀ N : ℝ, 0 ≤ N →
      (∫ u in (0 : ℝ)..N, q ((realPathShift t ω) u.toNNReal) *
          Real.exp (-∫ τ in (0 : ℝ)..u, K ((realPathShift t ω) τ.toNNReal))) =
        ∫ s in t..(N + t), g s := fun N hN ↦ by
    rw [show (∫ u in (0 : ℝ)..N, q ((realPathShift t ω) u.toNNReal) *
          Real.exp (-∫ τ in (0 : ℝ)..u, K ((realPathShift t ω) τ.toNNReal))) =
        ∫ u in (0 : ℝ)..N, g (u + t) from intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hN] at hu
      rw [realPathShift_apply, ← Real.toNNReal_add hu.1 ht,
        show (∫ τ in (0 : ℝ)..u, K ((realPathShift t ω) τ.toNNReal)) =
            ∫ τ in (0 : ℝ)..u, K (ω (τ + t).toNNReal) from intervalIntegral.integral_congr
          fun τ hτ ↦ by
            rw [uIcc_of_le hu.1] at hτ; rw [realPathShift_apply, Real.toNNReal_add hτ.1 ht],
        intervalIntegral.integral_comp_add_right (fun σ ↦ K (ω σ.toNNReal)) t, zero_add],
      intervalIntegral.integral_comp_add_right g t, zero_add]
  have hg_tail := integrableOn_feynmanKac_tail hK hM hK_low hq_meas hq_bdd ω (t := t) (T := t)
    le_rfl
  have hg_Ioi : feynmanKacInfinitePotential K q (realPathShift t ω) = ∫ s in Ioi t, g s :=
    tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_feynmanKac_tail hK hM hK_low hq_meas
        hq_bdd (realPathShift t ω) le_rfl) tendsto_id).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun N hN ↦ hshift_eq N hN))
      (intervalIntegral_tendsto_integral_Ioi t hg_tail
        (tendsto_atTop_add_const_right atTop t tendsto_id))
  rw [hg_Ioi, feynmanKacPathIntegral_def]
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi hg_tail htT
  dsimp only [g] at hsub ⊢; linarith

/-- Exponential horizon-truncation bound for `0 ≤ t ≤ T`:
`|feynmanKacInfinitePotential K q (realPathShift t ω) - feynmanKacPathIntegral K q T t ω| ≤
L * Real.exp (-M * (T - t)) / M`. -/
theorem abs_feynmanKacInfinitePotential_realPathShift_sub_le {K q : S → ℝ} (hK : Continuous K)
    {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) (ω : C(ℝ≥0, S)) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    |feynmanKacInfinitePotential K q (realPathShift t ω) - feynmanKacPathIntegral K q T t ω| ≤
      L * Real.exp (-M * (T - t)) / M := by
  rw [feynmanKacInfinitePotential_realPathShift hK hM hK_low hq_meas hq_bdd ω ht htT,
    ← Real.norm_eq_abs]
  have hint := integrableOn_feynmanKac_tail hK hM hK_low hq_meas hq_bdd ω htT
  have hdom : IntegrableOn (fun s : ℝ ↦ (L * Real.exp (M * t)) * Real.exp (-M * s))
      (Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (a := -M) (by linarith) T).const_mul (L * Real.exp (M * t))
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ s in Ioi T, ‖q (ω s.toNNReal) * Real.exp (-∫ τ in t..s, K (ω τ.toNNReal))‖
      ≤ ∫ s in Ioi T, (L * Real.exp (M * t)) * Real.exp (-M * s) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun s hs ↦ ?_
        have hlow := mul_sub_le_intervalIntegral_potential hK hK_low ω (htT.trans hs.out.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-∫ τ in t..s, K (ω τ.toNNReal)) ≤
            Real.exp (M * t) * Real.exp (-M * s) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul (hq_bdd _) hexp (Real.exp_pos _).le
          ((abs_nonneg _).trans (hq_bdd (ω 0)))).trans_eq (by ring)
    _ = L * Real.exp (-M * (T - t)) / M := by
        rw [integral_const_mul, integral_exp_mul_Ioi (a := -M) (by linarith) T,
          show -(Real.exp (-M * T)) / -M = Real.exp (-M * T) / M by ring,
          show L * Real.exp (M * t) * (Real.exp (-M * T) / M) =
            L * (Real.exp (M * t) * Real.exp (-M * T)) / M by ring,
          ← Real.exp_add, show M * t + -M * T = -M * (T - t) by ring]

private lemma feynmanKacPathIntegral_eq_mul_sub {K q : S → ℝ} (hK : Continuous K)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) (ω : C(ℝ≥0, S)) (T t : ℝ) :
    feynmanKacPathIntegral K q T t ω =
      Real.exp (∫ τ in (0 : ℝ)..t, K (ω τ.toNNReal)) *
        ((∫ s in (0 : ℝ)..T,
            q (ω s.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal))) -
          (∫ s in (0 : ℝ)..t,
            q (ω s.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal)))) := by
  have hint_K := intervalIntegrable_path_potential hK ω
  have hint_h := intervalIntegrable_feynmanKac_discounted hK hq_meas hq_bdd ω
  rw [show feynmanKacPathIntegral K q T t ω =
      ∫ s in t..T, Real.exp (∫ τ in (0 : ℝ)..t, K (ω τ.toNNReal)) *
        (q (ω s.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal))) from
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [← intervalIntegral.integral_interval_sub_left (hint_K 0 s) (hint_K 0 t),
          neg_sub, sub_eq_add_neg, Real.exp_add]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_interval_sub_left (hint_h 0 T) (hint_h 0 t)]

private lemma measurable_feynmanKacPathTimeAverage_of_nonneg {K q : S → ℝ} (hK : Continuous K)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (feynmanKacPathTimeAverage K q T) := by
  have hpot_meas := measurable_intervalIntegral_potential_max hK
  let H : C(ℝ≥0, S) → ℝ → ℝ := fun ω u ↦
    q (ω u.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..max u 0, K (ω τ.toNNReal))
  have hH_meas : Measurable (Function.uncurry H) :=
    (hq_meas.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable).mul
      (Real.continuous_exp.measurable.comp hpot_meas.neg)
  let F : C(ℝ≥0, S) → ℝ → ℝ := fun ω t ↦
    Real.exp (∫ τ in (0 : ℝ)..max t 0, K (ω τ.toNNReal)) *
      ((∫ s in (0 : ℝ)..T, H ω s) - ∫ s in (0 : ℝ)..max t 0, H ω s)
  have hF_meas : Measurable (Function.uncurry F) :=
    (Real.continuous_exp.measurable.comp hpot_meas).mul
      (((measurable_intervalIntegral_zero (g := fun _ ↦ T) measurable_const (fun _ ↦ hT)
        hH_meas).comp measurable_fst).sub
        (measurable_intervalIntegral_max_right
          (hH_meas.comp (measurable_fst.fst.prodMk measurable_snd))))
  rw [show feynmanKacPathTimeAverage K q T = fun ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, F ω t from
    funext fun ω ↦ by
      rw [feynmanKacPathTimeAverage_def]; congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht; rw [feynmanKacPathIntegral_eq_mul_sub hK hq_meas hq_bdd]
      have hH_eq : ∀ b ≥ 0, (∫ s in (0 : ℝ)..b, H ω s) = ∫ s in (0 : ℝ)..b,
          q (ω s.toNNReal) * Real.exp (-∫ τ in (0 : ℝ)..s, K (ω τ.toNNReal)) := fun b hb ↦
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hb] at hs; simp [H, max_eq_left hs.1]
      dsimp only [F]
      rw [hH_eq T hT, max_eq_left ht.1, hH_eq t ht.1]]
  exact (measurable_intervalIntegral_zero (H := F) (g := fun _ ↦ T) measurable_const
    (fun _ ↦ hT) hF_meas).const_mul T⁻¹

/-- Deterministic time-average truncation bound for `0 < T`:
`|feynmanKacPathTimeAverage K q T ω - flowBirkhoffAverage realPathShift
(feynmanKacInfinitePotential K q) T ω| ≤ L * (1 - Real.exp (-M * T)) / (M ^ 2 * T)`. -/
theorem abs_feynmanKacPathTimeAverage_sub_flowBirkhoffAverage_le {K q : S → ℝ} (hK : Continuous K)
    {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) (ω : C(ℝ≥0, S)) {T : ℝ} (hT : 0 < T) :
    |feynmanKacPathTimeAverage K q T ω -
        flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω| ≤
      L * (1 - Real.exp (-M * T)) / (M ^ 2 * T) := by
  have hint1 : IntervalIntegrable (fun t ↦ feynmanKacPathIntegral K q T t ω) volume 0 T :=
    ((Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (intervalIntegrable_path_potential hK ω) 0)).mul
      (continuous_const.sub (intervalIntegral.continuous_primitive
        (intervalIntegrable_feynmanKac_discounted hK hq_meas hq_bdd ω) 0))).congr
      (fun t ↦ (feynmanKacPathIntegral_eq_mul_sub hK hq_meas hq_bdd ω T t).symm)
      |>.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun t ↦ feynmanKacInfinitePotential K q (realPathShift t ω)) volume 0 T :=
    MeasureTheory.IntegrableOn.intervalIntegrable
      ((integrableOn_const (C := max (L / M) 0)
        (hs := isCompact_uIcc.measure_lt_top.ne)).mono'
        ((measurable_feynmanKacInfinitePotential hK hM hK_low hq_meas hq_bdd).comp
          (measurable_uncurry_realPathShift.comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun t ↦
          (abs_feynmanKacInfinitePotential_le hK hM hK_low hq_meas hq_bdd _).trans
            (le_max_left _ 0)))
  rw [feynmanKacPathTimeAverage_def, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le),
    ← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T,
          (feynmanKacPathIntegral K q T t ω -
            feynmanKacInfinitePotential K q (realPathShift t ω))‖
      ≤ T⁻¹ * ∫ t in (0 : ℝ)..T,
          ‖feynmanKacPathIntegral K q T t ω -
            feynmanKacInfinitePotential K q (realPathShift t ω)‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hT.le)
          (inv_nonneg.mpr hT.le)
    _ ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (L / M) * Real.exp (-M * (T - t)) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT.le (hint1.sub hint2).norm
          (Continuous.intervalIntegrable (by fun_prop) 0 T) fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (abs_feynmanKacInfinitePotential_realPathShift_sub_le hK hM hK_low hq_meas
              hq_bdd ω ht.1 ht.2).trans_eq (by ring)) (inv_nonneg.mpr hT.le)
    _ = L * (1 - Real.exp (-M * T)) / (M ^ 2 * T) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hM]; ring

private lemma tendsto_truncation_error_zero (L M : ℝ) (hM : 0 < M) :
    Tendsto (fun T : ℝ ↦ L * (1 - Real.exp (-M * T)) / (M ^ 2 * T)) atTop (𝓝 0) :=
  (tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)))).div_atTop
    (tendsto_id.const_mul_atTop (by positivity))

/-- **Almost-sure Ergodic Feynman–Kac Time-Average Limit**: under shift invariance and
ergodicity of `stationaryPathLaw P m`, `feynmanKacPathTimeAverage K q T ω →
∫ x, feynmanKacResolvent P K q x ∂m` almost surely as `T → ∞`. -/
theorem ae_tendsto_feynmanKacPathTimeAverage {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    (herg : IsErgodicSemiflow (realPathShift (S := S)) (stationaryPathLaw P m))
    {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    ∀ᵐ ω ∂stationaryPathLaw P m,
      Tendsto (fun T : ℝ ↦ feynmanKacPathTimeAverage K q T ω) atTop
        (𝓝 (∫ x, feynmanKacResolvent P K q x ∂m)) := by
  have := isProbabilityMeasure_stationaryPathLaw hP m
  have hba := herg.ae_tendsto_flowBirkhoffAverage_integral realPathShift_zero
    (fun _ _ hs ht ω ↦ realPathShift_add hs ht ω) measurable_uncurry_realPathShift
    (fun t _ ↦ measurePreserving_realPathShift_stationaryPathLaw hP hinv t)
    (integrable_feynmanKacInfinitePotential (stationaryPathLaw P m) hK hM hK_low hq_meas hq_bdd)
  rw [integral_stationaryPathLaw_feynmanKacInfinitePotential hP hK hM hK_low hq_meas hq_bdd] at hba
  filter_upwards [hba] with ω hω
  have hdiff : Tendsto (fun T : ℝ ↦ feynmanKacPathTimeAverage K q T ω -
      flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_) (tendsto_truncation_error_zero L M hM))
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_feynmanKacPathTimeAverage_sub_flowBirkhoffAverage_le hK hM hK_low hq_meas hq_bdd ω hT
  simpa only [zero_add, sub_add_cancel] using hdiff.add hω

/-- **$L^1$ Ergodic Feynman–Kac Time-Average Limit**: under shift invariance and ergodicity of
`stationaryPathLaw P m`, `feynmanKacPathTimeAverage K q T` converges in `L¹` to
`∫ x, feynmanKacResolvent P K q x ∂m`. -/
theorem tendsto_integral_norm_feynmanKacPathTimeAverage {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    (herg : IsErgodicSemiflow (realPathShift (S := S)) (stationaryPathLaw P m))
    {K q : S → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    {L : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ L) :
    Tendsto (fun T : ℝ ↦
      ∫ ω, ‖feynmanKacPathTimeAverage K q T ω - ∫ x, feynmanKacResolvent P K q x ∂m‖
        ∂stationaryPathLaw P m) atTop (𝓝 0) := by
  have := isProbabilityMeasure_stationaryPathLaw hP m
  have hL1 := herg.tendsto_integral_norm_flowBirkhoffAverage_sub_integral realPathShift_zero
    (fun _ _ hs ht ω ↦ realPathShift_add hs ht ω) measurable_uncurry_realPathShift
    (fun t _ ↦ measurePreserving_realPathShift_stationaryPathLaw hP hinv t)
    (integrable_feynmanKacInfinitePotential (stationaryPathLaw P m) hK hM hK_low hq_meas hq_bdd)
  rw [integral_stationaryPathLaw_feynmanKacInfinitePotential hP hK hM hK_low hq_meas hq_bdd] at hL1
  let μ := stationaryPathLaw P m
  let I_val : ℝ := ∫ x, feynmanKacResolvent P K q x ∂m
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    (by simpa only [add_zero] using (tendsto_truncation_error_zero L M hM).add hL1)
  have hT0 : 0 ≤ T := hT.le
  have hba_bd (ω : C(ℝ≥0, S)) :
      |flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω| ≤ L / M := by
    rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hT0)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L / M)
      (f := fun t ↦ feynmanKacInfinitePotential K q (realPathShift t ω)) (a := 0) (b := T)
      fun t _ ↦ (Real.norm_eq_abs _).trans_le
        (abs_feynmanKacInfinitePotential_le hK hM hK_low hq_meas hq_bdd _)
    rw [sub_zero, abs_of_nonneg hT0] at hnorm
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, feynmanKacInfinitePotential K q (realPathShift t ω)‖
        ≤ T⁻¹ * (L / M * T) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hT0)
      _ = L / M := by field_simp [hT.ne']
  have hA_int : Integrable (feynmanKacPathTimeAverage K q T) μ :=
    Integrable.of_bound
      (measurable_feynmanKacPathTimeAverage_of_nonneg hK hq_meas hq_bdd hT0).aestronglyMeasurable
      (max (L / M + L * (1 - Real.exp (-M * T)) / (M ^ 2 * T)) 0)
      (Eventually.of_forall fun ω ↦ by
        have h1 := abs_le.mp (abs_feynmanKacPathTimeAverage_sub_flowBirkhoffAverage_le hK hM
          hK_low hq_meas hq_bdd ω hT)
        have h2 := abs_le.mp (hba_bd ω)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ 0))
  have hBA_int : Integrable
      (fun ω ↦ flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω) μ :=
    Integrable.of_bound
      ((measurable_intervalIntegral_zero (H := fun ω t ↦
          feynmanKacInfinitePotential K q (realPathShift t ω)) (g := fun _ ↦ T) measurable_const
        (fun _ ↦ hT0) ((measurable_feynmanKacInfinitePotential hK hM hK_low hq_meas hq_bdd).comp
          (measurable_uncurry_realPathShift.comp measurable_swap))).const_mul
        T⁻¹).aestronglyMeasurable
      (max (L / M) 0) (Eventually.of_forall fun ω ↦ (hba_bd ω).trans (le_max_left _ 0))
  have hdiff_int := (hA_int.sub hBA_int).norm
  have hRHS_int := (hBA_int.sub (integrable_const I_val)).norm
  have htri : ∫ ω, ‖feynmanKacPathTimeAverage K q T ω - I_val‖ ∂μ ≤
      (∫ ω, ‖feynmanKacPathTimeAverage K q T ω -
          flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω‖ ∂μ) +
        ∫ ω, ‖flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω -
          I_val‖ ∂μ := by
    have hadd := integral_add hdiff_int hRHS_int; dsimp only [Pi.sub_apply] at hadd
    exact (integral_mono (hA_int.sub (integrable_const I_val)).norm
      (hdiff_int.add hRHS_int) fun ω ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq hadd
  have hbd_int : ∫ ω, ‖feynmanKacPathTimeAverage K q T ω -
      flowBirkhoffAverage realPathShift (feynmanKacInfinitePotential K q) T ω‖ ∂μ ≤
      L * (1 - Real.exp (-M * T)) / (M ^ 2 * T) :=
    (integral_mono hdiff_int (integrable_const _) fun ω ↦ (Real.norm_eq_abs _).trans_le
      (abs_feynmanKacPathTimeAverage_sub_flowBirkhoffAverage_le hK hM hK_low hq_meas
        hq_bdd ω hT)).trans_eq (by
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul])
  linarith

/-- **Constant-potential resolvent collapse**: when `K ≡ K₀ > 0` and `m` is invariant,
`∫ x, feynmanKacResolvent P (fun _ ↦ K₀) q x ∂m = ∫ x, (q x / K₀) ∂m`. -/
theorem integral_feynmanKacResolvent_const_potential {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    {K₀ : ℝ} (hK₀ : 0 < K₀) {q : S → ℝ} {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) :
    ∫ x, feynmanKacResolvent P (fun _ ↦ K₀) q x ∂m = ∫ x, (q x / K₀) ∂m := by
  let μ := stationaryPathLaw P m
  have := isProbabilityMeasure_stationaryPathLaw hP m
  rw [← integral_stationaryPathLaw_feynmanKacInfinitePotential hP continuous_const hK₀
    (fun _ ↦ le_rfl) hq_meas hq_bdd]
  simp_rw [show ∀ ω : C(ℝ≥0, S), feynmanKacInfinitePotential (fun _ ↦ K₀) q ω =
      ∫ u in Ioi (0 : ℝ), q (ω u.toNNReal) * Real.exp (-K₀ * u) from fun ω ↦ by
    rw [feynmanKacInfinitePotential_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm u K₀, neg_mul]]
  let G : C(ℝ≥0, S) × ℝ → ℝ := fun p ↦ q (p.1 p.2.toNNReal) * Real.exp (-K₀ * p.2)
  have hG_meas : Measurable G :=
    (hq_meas.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable).mul (by fun_prop)
  have hG_int : Integrable G (μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_prod_Ioi_of_exp_bound μ hG_meas (C := max L 0) hK₀ fun ω u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((hq_bdd _).trans (le_max_left L 0)) le_rfl (Real.exp_pos _).le
        (le_max_right L 0)
  calc ∫ ω, (∫ u in Ioi (0 : ℝ), G (ω, u)) ∂μ
      = ∫ u in Ioi (0 : ℝ), (∫ ω, G (ω, u) ∂μ) := by
        rw [← integral_prod G hG_int, integral_prod_symm G hG_int]
    _ = ∫ u in Ioi (0 : ℝ), Real.exp (-K₀ * u) * ∫ x, q x ∂m :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          dsimp only [G]
          rw [integral_mul_const, mul_comm (∫ ω, q (ω u.toNNReal) ∂μ),
            ← integral_map (ContinuousMap.measurable_eval u.toNNReal).aemeasurable
              hq_meas.aestronglyMeasurable, stationaryPathLaw_map_eval hP (hinv u.toNNReal)]
    _ = ∫ x, (q x / K₀) ∂m := by
        rw [integral_mul_const, integral_exp_mul_Ioi (a := -K₀) (by linarith) 0, mul_zero,
          Real.exp_zero, show -(1 : ℝ) / -K₀ = K₀⁻¹ by field_simp [hK₀.ne'],
          show (fun x ↦ q x / K₀) = fun x ↦ K₀⁻¹ * q x from funext fun x ↦ by ring,
          integral_const_mul]

/-- Almost-sure ergodic Feynman–Kac time-average convergence for constant potential `K ≡ K₀ > 0`. -/
theorem ae_tendsto_feynmanKacPathTimeAverage_const_potential {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    (herg : IsErgodicSemiflow (realPathShift (S := S)) (stationaryPathLaw P m))
    {K₀ : ℝ} (hK₀ : 0 < K₀) {q : S → ℝ} {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) :
    ∀ᵐ ω ∂stationaryPathLaw P m,
      Tendsto (fun T : ℝ ↦ feynmanKacPathTimeAverage (fun _ ↦ K₀) q T ω) atTop
        (𝓝 (∫ x, (q x / K₀) ∂m)) := by
  have h := ae_tendsto_feynmanKacPathTimeAverage hP hinv herg continuous_const hK₀
    (fun _ ↦ le_rfl) hq_meas hq_bdd
  rwa [integral_feynmanKacResolvent_const_potential hP hinv hK₀ hq_meas hq_bdd] at h

/-- $L^1$ ergodic Feynman–Kac time-average convergence for constant potential `K ≡ K₀ > 0`. -/
theorem tendsto_integral_norm_feynmanKacPathTimeAverage_const_potential
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {m : Measure S}
    [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    (herg : IsErgodicSemiflow (realPathShift (S := S)) (stationaryPathLaw P m))
    {K₀ : ℝ} (hK₀ : 0 < K₀) {q : S → ℝ} {L : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∀ x, |q x| ≤ L) :
    Tendsto (fun T : ℝ ↦
      ∫ ω, ‖feynmanKacPathTimeAverage (fun _ ↦ K₀) q T ω - ∫ x, (q x / K₀) ∂m‖
        ∂stationaryPathLaw P m) atTop (𝓝 0) := by
  have h := tendsto_integral_norm_feynmanKacPathTimeAverage hP hinv herg continuous_const hK₀
    (fun _ ↦ le_rfl) hq_meas hq_bdd
  rwa [integral_feynmanKacResolvent_const_potential hP hinv hK₀ hq_meas hq_bdd] at h

end GeneralErgodicAndConstantPotential

end ErgodicFeynmanKacLimit

/-! ### Strict exponential-convexity gap and `constPathLaw` witnesses -/

section StrictConvexityGap

/-- Elementary quadratic lower bound on the linear Taylor remainder of `Real.exp`:
for `B_low ≤ z` and `B_low ≤ w`,
`(1 / 2) * Real.exp B_low * (z - w) ^ 2 ≤ Real.exp z - Real.exp w - Real.exp w * (z - w)`. -/
theorem exp_sub_sub_mul_ge_quadratic {B_low z w : ℝ} (hz : B_low ≤ z) (hw : B_low ≤ w) :
    (1 / 2 : ℝ) * Real.exp B_low * (z - w) ^ 2 ≤
      Real.exp z - Real.exp w - Real.exp w * (z - w) := by
  let φ : ℝ → ℝ := fun u ↦
    Real.exp u - Real.exp w - Real.exp w * (u - w) - (1 / 2 : ℝ) * Real.exp B_low * (u - w) ^ 2
  let φ' : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp w - Real.exp B_low * (u - w)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp w - Real.exp w * (x - w))
        (Real.exp u - Real.exp w) u := by
      convert ((Real.hasDerivAt_exp u).sub_const _).sub
        (((hasDerivAt_id' u).sub_const w).const_mul (Real.exp w)) using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp B_low * (x - w) ^ 2)
        (Real.exp B_low * (u - w)) u := by
      convert (((hasDerivAt_id' u).sub_const w).pow 2).const_mul
        ((1 / 2 : ℝ) * Real.exp B_low) using 1; simp; ring
    exact hd1.sub hd2
  have hφ'_deriv : ∀ u : ℝ, HasDerivAt φ' (Real.exp u - Real.exp B_low) u := fun u ↦ by
    convert ((Real.hasDerivAt_exp u).sub_const _).sub
      (((hasDerivAt_id' u).sub_const w).const_mul (Real.exp B_low)) using 1; ring
  have hφ'_mono : MonotoneOn φ' (Ici B_low) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici B_low)
      (fun u _ ↦ (hφ'_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hφ'_deriv u).hasDerivWithinAt) fun u hu ↦
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [interior_Ici] at hu; exact hu.le))
  have hφz_nonneg : 0 ≤ φ z := by
    have hφw : φ w = 0 := by simp [φ]
    have hφ'w : φ' w = 0 := by simp [φ']
    rcases le_total w z with hwz | hzw
    · exact hφw ▸ (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc w z)
        (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt) fun u hu ↦ by
          rw [interior_Icc] at hu; rw [← hφ'w]; exact hφ'_mono hw (hw.trans hu.1.le) hu.1.le)
        (left_mem_Icc.mpr hwz) (right_mem_Icc.mpr hwz) hwz
    · exact hφw ▸ (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z w)
        (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt) fun u hu ↦ by
          rw [interior_Icc] at hu; rw [← hφ'w]; exact hφ'_mono (hz.trans hu.1.le) hw hu.2.le)
        (left_mem_Icc.mpr hzw) (right_mem_Icc.mpr hzw) hzw
  dsimp only [φ] at hφz_nonneg; linarith

private lemma pointwise_exp_quadratic_gap {S : Type*} [TopologicalSpace S] {K : S → ℝ}
    (hK : Continuous K) {B c : ℝ} (hK_high : ∀ x, K x ≤ B) (hc : 0 < c) (ω : C(ℝ≥0, S))
    {u : ℝ} (hu : 0 < u) :
    let A := ∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal)
    let meanK := u⁻¹ * A
    (c / 2) * u ^ 2 * Real.exp (-u * B) *
        (u⁻¹ * ∫ τ in (0 : ℝ)..u, (K (ω τ.toNNReal) - meanK) ^ 2) ≤
      (c / u) * (∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal))) - c * Real.exp (-A) := by
  intro A meanK
  have hcK : Continuous (fun τ : ℝ ↦ K (ω τ.toNNReal)) := continuous_path_potential hK ω
  have hhigh := intervalIntegral_potential_le_mul_sub hK hK_high ω hu.le
  rw [sub_zero] at hhigh
  have hw : -u * B ≤ -A := by dsimp only [A]; linarith
  have hint_re : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-u * K (ω τ.toNNReal))) volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hint_lin2 : IntervalIntegrable (fun τ : ℝ ↦
      Real.exp (-A) * (-u * K (ω τ.toNNReal) - (-A))) volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hmono := intervalIntegral.integral_mono_on hu.le
    (Continuous.intervalIntegrable (by fun_prop) 0 u : IntervalIntegrable (fun τ : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-u * B) * (-u * K (ω τ.toNNReal) - (-A)) ^ 2) volume 0 u)
    ((hint_re.sub intervalIntegrable_const).sub hint_lin2) fun τ _ ↦
    exp_sub_sub_mul_ge_quadratic (by nlinarith [hK_high (ω τ.toNNReal)]) hw
  rw [show ∫ τ in (0 : ℝ)..u,
        (1 / 2 : ℝ) * Real.exp (-u * B) * (-u * K (ω τ.toNNReal) - (-A)) ^ 2 =
        (1 / 2 : ℝ) * u ^ 2 * Real.exp (-u * B) *
          ∫ τ in (0 : ℝ)..u, (K (ω τ.toNNReal) - meanK) ^ 2 from by
      rw [show (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-u * B) * (-u * K (ω τ.toNNReal) - (-A)) ^ 2) =
          fun τ ↦ ((1 / 2 : ℝ) * u ^ 2 * Real.exp (-u * B)) * (K (ω τ.toNNReal) - meanK) ^ 2 from
        funext fun τ ↦ by
          have hmean : u * meanK = A := by dsimp only [meanK]; field_simp [hu.ne']
          rw [show (-u * K (ω τ.toNNReal) - (-A)) ^ 2 = u ^ 2 * (K (ω τ.toNNReal) - meanK) ^ 2 by
            rw [← hmean]; ring]; ring,
        intervalIntegral.integral_const_mul],
    show ∫ τ in (0 : ℝ)..u, (Real.exp (-u * K (ω τ.toNNReal)) - Real.exp (-A) -
        Real.exp (-A) * (-u * K (ω τ.toNNReal) - (-A))) =
        (∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal))) - u * Real.exp (-A) from by
      rw [intervalIntegral.integral_sub (hint_re.sub intervalIntegrable_const) hint_lin2,
        intervalIntegral.integral_sub hint_re intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((intervalIntegrable_path_potential hK ω 0 u).const_mul (-u))
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        show ∫ τ in (0 : ℝ)..u, K (ω τ.toNNReal) = A from rfl,
        show -u * A - u * -A = 0 by ring, mul_zero, sub_zero]] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hc.le hu.le)
  have hL : (c / u) * ((1 / 2 : ℝ) * u ^ 2 * Real.exp (-u * B) *
      ∫ τ in (0 : ℝ)..u, (K (ω τ.toNNReal) - meanK) ^ 2) =
      c / 2 * u ^ 2 * Real.exp (-u * B) *
        (u⁻¹ * ∫ τ in (0 : ℝ)..u, (K (ω τ.toNNReal) - meanK) ^ 2) := by field_simp [hu.ne']
  have hR : (c / u) * ((∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal))) - u * Real.exp (-A)) =
      c / u * (∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal))) - c * Real.exp (-A) := by
    field_simp [hu.ne']
  linarith

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma integral_mean_exp_potential_eq {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    {K : S → ℝ} (hK : Continuous K) {M c : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    (hc : 0 < c) :
    let μ := stationaryPathLaw P m
    let rhs : C(ℝ≥0, S) × ℝ → ℝ := fun p ↦
      (c / p.2) * ∫ τ in (0 : ℝ)..max p.2 0, Real.exp (-p.2 * K (p.1 τ.toNNReal))
    (∀ u ∈ Ioi (0 : ℝ), ∫ ω, rhs (ω, u) ∂μ = ∫ x, c * Real.exp (-u * K x) ∂m) ∧
      (∫ u in Ioi (0 : ℝ), (∫ x, c * Real.exp (-u * K x) ∂m)) = ∫ x, (c / K x) ∂m := by
  intro μ rhs
  have := isProbabilityMeasure_stationaryPathLaw hP m
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hu_pos : 0 < u := hu.out
    let F_u : C(ℝ≥0, S) × ℝ → ℝ := fun q ↦ Real.exp (-u * K (q.1 q.2.toNNReal))
    have hFu_meas : Measurable F_u :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hK.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).measurable)
    have : Fact (volume (Ioc (0 : ℝ) u) < ∞) := ⟨measure_Ioc_lt_top⟩
    have hFu_int : Integrable F_u (μ.prod (volume.restrict (Ioc (0 : ℝ) u))) :=
      Integrable.of_bound hFu_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [hM.le.trans (hK_low (q.1 q.2.toNNReal)), hu_pos])
    have htau_eq : ∀ τ ∈ Ioc (0 : ℝ) u, (∫ ω, F_u (ω, τ) ∂μ) = ∫ x, Real.exp (-u * K x) ∂m :=
      fun τ _ ↦ by
        dsimp only [F_u]
        have hc_exp : Measurable (fun x : S ↦ Real.exp (-u * K x)) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul hK.measurable)
        rw [← integral_map (ContinuousMap.measurable_eval τ.toNNReal).aemeasurable
            hc_exp.aestronglyMeasurable, stationaryPathLaw_map_eval hP (hinv τ.toNNReal)]
    rw [show (fun ω : C(ℝ≥0, S) ↦ rhs (ω, u)) =
          fun ω ↦ (c / u) * ∫ τ in Ioc (0 : ℝ) u, F_u (ω, τ) from funext fun ω ↦ by
        dsimp only [rhs, F_u]
        rw [max_eq_left hu_pos.le, intervalIntegral.integral_of_le hu_pos.le],
      integral_const_mul, ← integral_prod F_u hFu_int, integral_prod_symm F_u hFu_int,
      setIntegral_congr_fun measurableSet_Ioc htau_eq, setIntegral_const,
      Real.volume_real_Ioc_of_le hu_pos.le, sub_zero, smul_eq_mul, ← mul_assoc,
      show (c / u) * u = c by field_simp [hu_pos.ne'], ← integral_const_mul]
  · let G_m : S × ℝ → ℝ := fun q ↦ c * Real.exp (-q.2 * K q.1)
    have hGm_meas : Measurable G_m :=
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_snd.neg.mul (hK.measurable.comp measurable_fst)))
    have hGm_int : Integrable G_m (m.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_prod_Ioi_of_exp_bound m hGm_meas hM fun x u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.out, hK_low x]))
          hc.le
    rw [← integral_prod_symm G_m hGm_int, integral_prod G_m hGm_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G_m]; have hKx : 0 < K x := hM.trans_le (hK_low x)
    rw [show (fun u : ℝ ↦ c * Real.exp (-u * K x)) = fun u ↦ c * Real.exp (-K x * u) from
      funext fun u ↦ by ring_nf,
      integral_const_mul, integral_exp_mul_Ioi (a := -K x) (by linarith) 0, mul_zero,
      Real.exp_zero]; field_simp [hKx.ne']

/-- **Strict Exponential-Convexity Gap Theorem**: if `K : S → ℝ` is continuous with
`0 < M ≤ K x ≤ B`, `c > 0`, `m` is an invariant probability measure for
`IsMarkovPathLawFamily.pathTransitionKernel hP s` (`∀ s : ℝ≥0`), and `K (ω 1) ≠ K (ω 0)` on a set
of positive `stationaryPathLaw P m`-measure, then
`∫ x, feynmanKacResolvent P K (fun _ ↦ c) x ∂m < ∫ x, (c / K x) ∂m`. -/
theorem integral_feynmanKacResolvent_const_lt_integral_div {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {m : Measure S} [IsProbabilityMeasure m]
    (hinv : ∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m)
    {K : S → ℝ} (hK : Continuous K) {M B c : ℝ} (hM : 0 < M) (hK_low : ∀ x, M ≤ K x)
    (hK_high : ∀ x, K x ≤ B) (hc : 0 < c)
    (hnonconst : ¬ (∀ᵐ ω ∂stationaryPathLaw P m, K (ω 1) = K (ω 0))) :
    ∫ x, feynmanKacResolvent P K (fun _ ↦ c) x ∂m < ∫ x, (c / K x) ∂m := by
  let μ := stationaryPathLaw P m
  have := isProbabilityMeasure_stationaryPathLaw hP m
  let ν : Measure (C(ℝ≥0, S) × ℝ) := μ.prod (volume.restrict (Ioi (0 : ℝ)))
  have hpot_meas := measurable_intervalIntegral_potential_max hK
  let Apos : C(ℝ≥0, S) → ℝ → ℝ := fun ω u ↦ ∫ τ in (0 : ℝ)..max u 0, K (ω τ.toNNReal)
  let lhs : C(ℝ≥0, S) × ℝ → ℝ := fun p ↦ c * Real.exp (-Apos p.1 p.2)
  let rhs : C(ℝ≥0, S) × ℝ → ℝ := fun p ↦
    (c / p.2) * ∫ τ in (0 : ℝ)..max p.2 0, Real.exp (-p.2 * K (p.1 τ.toNNReal))
  let meanK : C(ℝ≥0, S) → ℝ → ℝ := fun ω u ↦ u⁻¹ * Apos ω u
  let varK : C(ℝ≥0, S) → ℝ → ℝ := fun ω u ↦
    u⁻¹ * ∫ τ in (0 : ℝ)..max u 0, (K (ω τ.toNNReal) - meanK ω u) ^ 2
  let gap : C(ℝ≥0, S) × ℝ → ℝ := fun p ↦
    (c / 2) * p.2 ^ 2 * Real.exp (-p.2 * B) * varK p.1 p.2
  have hKm_eval : Measurable (fun q : (C(ℝ≥0, S) × ℝ) × ℝ ↦ K (q.1.1 q.2.toNNReal)) :=
    (hK.comp (continuous_eval.comp (continuous_fst.fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd)))).measurable
  have hlhs_meas : Measurable lhs :=
    measurable_const.mul (Real.continuous_exp.measurable.comp hpot_meas.neg)
  have hrhs_meas : Measurable rhs := (measurable_const.div measurable_snd).mul
    (measurable_intervalIntegral_max_right
      (Real.continuous_exp.measurable.comp (measurable_fst.snd.neg.mul hKm_eval)))
  have hgap_meas : Measurable gap :=
    (((measurable_const.mul (measurable_snd.pow_const 2)).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_const))).mul
      (measurable_snd.inv.mul (measurable_intervalIntegral_max_right
        ((hKm_eval.sub ((measurable_snd.inv.mul hpot_meas).comp measurable_fst)).pow_const 2))))
  have hlhs_int : Integrable lhs ν :=
    integrable_prod_Ioi_of_exp_bound μ hlhs_meas hM fun ω u hu ↦ by
      have hlow := mul_sub_le_intervalIntegral_potential hK hK_low ω hu.out.le
      rw [sub_zero] at hlow; dsimp only [lhs, Apos]
      rw [max_eq_left hu.out.le, Real.norm_eq_abs, abs_of_pos (mul_pos hc (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
  have hrhs_int : Integrable rhs ν :=
    integrable_prod_Ioi_of_exp_bound μ hrhs_meas hM fun ω u hu ↦ by
      have hu_pos : 0 < u := hu.out; have hcK := continuous_path_potential hK ω
      dsimp only [rhs]; rw [max_eq_left hu_pos.le, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg hc.le hu_pos.le)
          (intervalIntegral.integral_nonneg hu_pos.le fun _ _ ↦ (Real.exp_pos _).le))]
      have hmono : ∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal)) ≤ u * Real.exp (-M * u) := by
        rw [← show ∫ _ in (0 : ℝ)..u, Real.exp (-M * u) = u * Real.exp (-M * u) by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
        exact intervalIntegral.integral_mono_on hu_pos.le
          (Continuous.intervalIntegrable (by fun_prop) 0 u) intervalIntegrable_const
          fun τ _ ↦ Real.exp_le_exp.mpr (by nlinarith [hK_low (ω τ.toNNReal)])
      calc (c / u) * ∫ τ in (0 : ℝ)..u, Real.exp (-u * K (ω τ.toNNReal))
          ≤ (c / u) * (u * Real.exp (-M * u)) :=
            mul_le_mul_of_nonneg_left hmono (div_nonneg hc.le hu_pos.le)
        _ = c * Real.exp (-M * u) := by field_simp [hu_pos.ne']
  have hpt_ineq : ∀ ω : C(ℝ≥0, S), ∀ u ∈ Ioi (0 : ℝ),
      0 ≤ gap (ω, u) ∧ gap (ω, u) ≤ rhs (ω, u) - lhs (ω, u) := fun ω u hu ↦ by
    have hu_pos : 0 < u := hu.out
    refine ⟨?_, ?_⟩
    · dsimp only [gap, varK]; rw [max_eq_left hu_pos.le]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg u))
        (Real.exp_pos _).le) (mul_nonneg (inv_nonneg.mpr hu_pos.le)
          (intervalIntegral.integral_nonneg hu_pos.le fun _ _ ↦ sq_nonneg _))
    · have hpw := pointwise_exp_quadratic_gap hK hK_high hc ω hu_pos
      dsimp only [gap, varK, rhs, lhs, meanK, Apos]; rwa [max_eq_left hu_pos.le]
  have hae_Ioi : ∀ᵐ p : C(ℝ≥0, S) × ℝ ∂ν, p.2 ∈ Ioi (0 : ℝ) := by
    rw [show ν = (μ.restrict univ).prod (volume.restrict (Ioi (0 : ℝ))) by
      rw [Measure.restrict_univ], Measure.prod_restrict,
      ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
    exact Eventually.of_forall fun _ hp ↦ hp.2
  have hgap_int : Integrable gap ν :=
    (hrhs_int.sub hlhs_int).mono' hgap_meas.aestronglyMeasurable (by
      filter_upwards [hae_Ioi] with p hp
      rcases hpt_ineq p.1 p.2 hp with ⟨h0, hle⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle)
  have hlhs_eval : ∫ p, lhs p ∂ν = ∫ x, feynmanKacResolvent P K (fun _ ↦ c) x ∂m := by
    rw [integral_prod lhs hlhs_int]
    simp_rw [show ∀ ω : C(ℝ≥0, S),
        (∫ u in Ioi (0 : ℝ), lhs (ω, u)) = feynmanKacInfinitePotential K (fun _ ↦ c) ω from
      fun ω ↦ by
        rw [feynmanKacInfinitePotential_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          dsimp only [lhs, Apos]; rw [max_eq_left hu.out.le]]
    exact integral_stationaryPathLaw_feynmanKacInfinitePotential hP hK hM hK_low measurable_const
      (L := |c|) (fun _ ↦ le_rfl)
  have hrhs_eval : ∫ p, rhs p ∂ν = ∫ x, (c / K x) ∂m := by
    obtain ⟨h1, h2⟩ := integral_mean_exp_potential_eq hP hinv hK hM hK_low hc
    rw [integral_prod_symm rhs hrhs_int, setIntegral_congr_fun measurableSet_Ioi h1, h2]
  have hgap_le_diff : ∫ p, gap p ∂ν ≤
      (∫ x, (c / K x) ∂m) - ∫ x, feynmanKacResolvent P K (fun _ ↦ c) x ∂m := by
    rw [← hrhs_eval, ← hlhs_eval, ← integral_sub hrhs_int hlhs_int]
    exact integral_mono_ae hgap_int (hrhs_int.sub hlhs_int) (hae_Ioi.mono fun p hp ↦
      (hpt_ineq p.1 p.2 hp).2)
  let E : Set C(ℝ≥0, S) := {ω : C(ℝ≥0, S) | K (ω 1) ≠ K (ω 0)}
  have hS_pos : 0 < ν (E ×ˢ Ioo (1 : ℝ) 2) := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioi, max_eq_left zero_le_one, Real.volume_Ioo]
    exact ENNReal.mul_pos (fun h0 ↦ hnonconst (ae_iff.mpr h0)) (by norm_num)
  have hgap_pos_on : ∀ p ∈ E ×ˢ Ioo (1 : ℝ) 2, 0 < gap p := fun p ⟨hpE, hp1, _⟩ ↦ by
    have hu_pos : (0 : ℝ) < p.2 := zero_lt_one.trans hp1
    have hvar_pos : 0 < varK p.1 p.2 := by
      dsimp only [varK]; rw [max_eq_left hu_pos.le]
      refine mul_pos (inv_pos.mpr hu_pos) ?_
      have hcont_sq : ContinuousOn (fun τ : ℝ ↦ (K (p.1 τ.toNNReal) - meanK p.1 p.2) ^ 2)
          (Icc 0 p.2) := by have := continuous_path_potential hK p.1; fun_prop
      have hex_lt : ∃ τ₀ ∈ Icc (0 : ℝ) p.2,
          (0 : ℝ) < (K (p.1 τ₀.toNNReal) - meanK p.1 p.2) ^ 2 := by
        by_cases h0 : K (p.1 0) = meanK p.1 p.2
        · exact ⟨1, ⟨zero_le_one, hp1.le⟩, by
            rw [Real.toNNReal_one]
            exact sq_pos_of_ne_zero (by rw [← h0]; exact sub_ne_zero.mpr hpE)⟩
        · exact ⟨0, ⟨le_rfl, hu_pos.le⟩, by
            rw [Real.toNNReal_zero]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr h0)⟩
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu_pos
          continuousOn_const hcont_sq (fun _ _ ↦ sq_nonneg _) hex_lt
    dsimp only [gap]
    exact mul_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hu_pos)) (Real.exp_pos _))
      hvar_pos
  have hgap_nn_ae : 0 ≤ᵐ[ν] gap := hae_Ioi.mono fun p hp ↦ (hpt_ineq p.1 p.2 hp).1
  have hgap_set_pos : 0 < ∫ p in E ×ˢ Ioo (1 : ℝ) 2, gap p ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hgap_nn_ae)
      hgap_int.integrableOn]
    exact hS_pos.trans_le (measure_mono fun p hp ↦ ⟨(hgap_pos_on p hp).ne', hp⟩)
  linarith [hgap_set_pos.trans_le (setIntegral_le_integral hgap_int hgap_nn_ae)]

section ConstPathWitnesses

/-- Every measure `m` on a `T₁` Borel space `S` is invariant for
`IsMarkovPathLawFamily.pathTransitionKernel isMarkovPathLawFamily_constPathLaw s` at every time
`s : ℝ≥0`. -/
theorem invariant_pathTransitionKernel_constPathLaw [T1Space S] (m : Measure S) (s : ℝ≥0) :
    (IsMarkovPathLawFamily.pathTransitionKernel isMarkovPathLawFamily_constPathLaw s).Invariant
      m := by
  rw [Kernel.Invariant]; ext A hA
  rw [Measure.bind_apply hA
    (IsMarkovPathLawFamily.pathTransitionKernel isMarkovPathLawFamily_constPathLaw s).aemeasurable,
    show (fun x : S ↦
      IsMarkovPathLawFamily.pathTransitionKernel isMarkovPathLawFamily_constPathLaw s x A) =
      A.indicator (1 : S → ℝ≥0∞) from funext fun x ↦ by
        rw [IsMarkovPathLawFamily.pathTransitionKernel_apply, pathTransitionMap_apply _ s x hA,
          constPathLaw_apply x ((ContinuousMap.measurable_eval s) hA)]
        by_cases hx : x ∈ A <;> simp [hx],
    lintegral_indicator_one hA]

/-- Positive benchmark check on `ℝ` for `constPathLaw` and `Measure.dirac 0`. -/
private theorem exists_stationaryPathLaw_constPathLaw_witness :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : Nontrivial S) (P : S → Measure C(ℝ≥0, S)) (m : Measure S)
      (hP : IsMarkovPathLawFamily P),
      IsProbabilityMeasure m ∧
        (∀ s : ℝ≥0, (IsMarkovPathLawFamily.pathTransitionKernel hP s).Invariant m) ∧
        IsErgodicSemiflow (realPathShift (S := S)) (stationaryPathLaw P m) := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, constPathLaw,
    Measure.dirac (0 : ℝ), isMarkovPathLawFamily_constPathLaw, inferInstance,
    invariant_pathTransitionKernel_constPathLaw _, ?_⟩
  rw [isErgodicSemiflow_iff]; intro A hA _
  have hstat : stationaryPathLaw (constPathLaw (S := ℝ)) (Measure.dirac (0 : ℝ)) =
      Measure.dirac (ContinuousMap.const ℝ≥0 (0 : ℝ)) := by
    ext E hE
    have hmeas_E : Measurable (fun x : ℝ ↦ constPathLaw x E) :=
      (Measure.measurable_coe hE).comp isMarkovPathLawFamily_constPathLaw.measurable
    rw [stationaryPathLaw_apply isMarkovPathLawFamily_constPathLaw.measurable.aemeasurable hE,
      lintegral_dirac' (0 : ℝ) hmeas_E, constPathLaw_apply (0 : ℝ) hE,
      Measure.dirac_apply' (ContinuousMap.const ℝ≥0 (0 : ℝ)) hE]
  rw [hstat]
  by_cases h0 : ContinuousMap.const ℝ≥0 (0 : ℝ) ∈ A
  · right
    rw [Measure.dirac_apply' (ContinuousMap.const ℝ≥0 (0 : ℝ)) hA.compl,
      indicator_of_notMem (not_not.mpr h0)]
  · left
    rw [Measure.dirac_apply' (ContinuousMap.const ℝ≥0 (0 : ℝ)) hA, indicator_of_notMem h0]

private lemma measurableSet_eventually_zero_paths :
    MeasurableSet {ω : C(ℝ≥0, ℝ) | ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → ω t = 0} := by
  let B : Set C(ℝ≥0, ℝ) :=
    ⋃ N : ℕ, ⋂ q : {q : ℚ // 0 ≤ q}, ⋂ (_ : (N : ℚ) ≤ q.val),
      {ω : C(ℝ≥0, ℝ) | ω (q.val : ℝ).toNNReal = 0}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have hEq : {ω : C(ℝ≥0, ℝ) | ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → ω t = 0} = B := by
    ext ω; simp only [mem_ofPred_eq, B, mem_iUnion, mem_iInter]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun q hq ↦ hN _ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N + 1, fun t ht ↦ ?_⟩⟩
    · rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Real.coe_toNNReal _
        (Rat.cast_nonneg.mpr q.property)]
      exact_mod_cast hq
    · choose q hq1 hq2 using fun n : ℕ ↦
        exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity] :
          (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1))
      have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ).toNNReal) atTop (𝓝 t) := by
        simpa [Function.comp_def, Real.toNNReal_coe] using
          continuous_real_toNNReal.continuousAt.tendsto.comp
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa only [add_zero] using
                tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le))
      have hlim_val : Tendsto (fun n : ℕ ↦ ω (q n : ℝ).toNNReal) atTop (𝓝 (ω t)) :=
        ω.continuous.continuousAt.tendsto.comp hq_lim
      rw [show (fun n : ℕ ↦ ω (q n : ℝ).toNNReal) = fun _ ↦ (0 : ℝ) from funext fun n ↦ by
        have htN : (N : ℝ) ≤ (t : ℝ) := by
          have ht' : ((N + 1 : ℕ) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
          push_cast at ht'; linarith
        exact hN ⟨q n, (Nat.cast_nonneg N).trans (by exact_mod_cast htN.trans (hq1 n).le)⟩
          (by exact_mod_cast htN.trans (hq1 n).le)] at hlim_val
      exact tendsto_nhds_unique hlim_val tendsto_const_nhds
  rwa [hEq]

/-- Negative non-ergodic and sharpness example on `ℝ` for
`m₂ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1`. -/
theorem exists_not_isErgodicSemiflow_constPathLaw_real {K : ℝ → ℝ} (hK : Continuous K) {M : ℝ}
    (hM : 0 < M) (hK_low : ∀ x, M ≤ K x) (c : ℝ) :
    ∃ (m : Measure ℝ), IsProbabilityMeasure m ∧
      (∀ s : ℝ≥0,
        (IsMarkovPathLawFamily.pathTransitionKernel isMarkovPathLawFamily_constPathLaw s).Invariant
          m) ∧
      ¬ IsErgodicSemiflow (realPathShift (S := ℝ)) (stationaryPathLaw constPathLaw m) ∧
      (∫ x, feynmanKacResolvent constPathLaw K (fun _ ↦ c) x ∂m = ∫ x, (c / K x) ∂m) := by
  let m : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  refine ⟨m, ⟨by simp [m, ENNReal.inv_two_add_inv_two]⟩,
    invariant_pathTransitionKernel_constPathLaw m, ?_, ?_⟩
  · rw [isErgodicSemiflow_iff]; push Not
    let A : Set C(ℝ≥0, ℝ) := {ω : C(ℝ≥0, ℝ) | ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → ω t = 0}
    have hA_inv : ∀ t : ℝ, 0 ≤ t → realPathShift t ⁻¹' A = A := fun t _ ↦ by
      ext ω; simp only [mem_preimage, mem_ofPred_eq, A, realPathShift_apply]
      refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨N, fun s hs ↦ hN (s + t.toNNReal) (hs.trans
        le_self_add)⟩⟩
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (N + t.toNNReal : ℝ≥0)
      refine ⟨K₀, fun s hs ↦ ?_⟩
      have hle : t.toNNReal ≤ s := le_trans le_add_self (hK₀.trans hs)
      simpa [tsub_add_cancel_of_le hle] using hN (s - t.toNNReal) (by
        rw [le_tsub_iff_right hle]; exact hK₀.trans hs)
    have hstat_eval : ∀ {E : Set C(ℝ≥0, ℝ)}, MeasurableSet E →
        stationaryPathLaw constPathLaw m E =
          2⁻¹ * E.indicator 1 (ContinuousMap.const ℝ≥0 0) +
            2⁻¹ * E.indicator 1 (ContinuousMap.const ℝ≥0 1) := fun {E} hE ↦ by
      have hmeas_E : Measurable (fun x : ℝ ↦ constPathLaw x E) :=
        (Measure.measurable_coe hE).comp isMarkovPathLawFamily_constPathLaw.measurable
      rw [stationaryPathLaw_apply isMarkovPathLawFamily_constPathLaw.measurable.aemeasurable hE]
      dsimp only [m]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hmeas_E, lintegral_dirac' _ hmeas_E,
        constPathLaw_apply _ hE, constPathLaw_apply _ hE, smul_eq_mul, smul_eq_mul]
    have h0_in : ContinuousMap.const ℝ≥0 (0 : ℝ) ∈ A := ⟨0, fun _ _ ↦ rfl⟩
    have h1_not : ContinuousMap.const ℝ≥0 (1 : ℝ) ∉ A := fun ⟨N, hN⟩ ↦ one_ne_zero (hN N le_rfl)
    refine ⟨A, measurableSet_eventually_zero_paths, hA_inv, ?_, ?_⟩
    · rw [hstat_eval measurableSet_eventually_zero_paths, indicator_of_mem h0_in,
        indicator_of_notMem h1_not]; simp
    · rw [hstat_eval measurableSet_eventually_zero_paths.compl,
        indicator_of_notMem (show ContinuousMap.const ℝ≥0 (0 : ℝ) ∉ Aᶜ from not_not.mpr h0_in),
        indicator_of_mem (show ContinuousMap.const ℝ≥0 (1 : ℝ) ∈ Aᶜ from h1_not)]; simp
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [feynmanKacResolvent_def, constPathLaw_def,
      integral_dirac' _ (ContinuousMap.const ℝ≥0 x)
        (measurable_feynmanKacInfinitePotential hK hM hK_low measurable_const
          (L := |c|) (fun _ ↦ le_rfl)).stronglyMeasurable,
      feynmanKacInfinitePotential_def]
    have hfun : (fun u : ℝ ↦ c * Real.exp (-∫ _ in (0 : ℝ)..u, K x)) =
        fun u ↦ c * Real.exp (-K x * u) :=
      funext fun u ↦ by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm u (K x), neg_mul]
    have hKx : 0 < K x := hM.trans_le (hK_low x)
    simp only [ContinuousMap.const_apply, hfun, integral_const_mul,
      integral_exp_mul_Ioi (a := -K x) (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp [hKx.ne']

end ConstPathWitnesses

end StrictConvexityGap

end PaperLib.ProbabilityTheory
