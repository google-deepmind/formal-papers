module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Canonical Two-Sided Wiener Space, Shift Dynamical System, and Tempered Subspace

This module constructs canonical two-sided Wiener path space over `ℝ`, the continuous
increment-preserving shift dynamical system, the canonical two-sided Wiener Borel probability
measure built by gluing two independent one-sided Brownian motions, measure preservation of the
shift, and the full-measure shift-invariant subspace of paths with sublinear growth at `±∞`:

1. **Two-sided Wiener path space (`PaperLib.ProbabilityTheory.TwoSidedWienerPath`)**: continuous
   paths `ω : C(ℝ, ℝ)` vanishing at `0`, endowed with the compact-open subspace topology, Borel
   σ-algebra, second-countability, real vector space structure (`AddCommGroup`, `Module ℝ`,
   `ContinuousAdd`, `ContinuousSMul ℝ`), joint evaluation continuity, and coordinate/inclusion
   measurability (`measurable_twoSidedWienerPath_eval`, `measurable_toContinuousMap`).
2. **Two-sided Wiener shift (`PaperLib.ProbabilityTheory.wienerShift`)**: `(wienerShift t ω) s =
   ω (s + t) - ω t`, satisfying the flow law
   `wienerShift (s + t) ω = wienerShift t (wienerShift s ω)`, joint compact-open continuity
   `continuous_wienerShift_uncurry`, and joint/fiberwise measurability.
3. **Canonical two-sided Wiener measure (`PaperLib.ProbabilityTheory.twoSidedWienerMeasure`)**:
   pushforward of `stdWienerInfinitePi.prod stdWienerInfinitePi` along `glueTwoSidedPath`, forming a
   Borel probability measure under which evaluation is a centered Gaussian process with covariance
   `(|s| + |t| - |s - t|) / 2`, increments `ω t - ω s` are `gaussianReal 0 ⟨|t - s|, _⟩`, both
   half-line restrictions `t ↦ ω t` and `t ↦ ω (-t)` are standard Brownian motions, and
   `wienerShift t` is measure-preserving (`measurePreserving_wienerShift`).
4. **Tempered sublinear-growth invariant subspace (`PaperLib.ProbabilityTheory.temperedWienerSet`,
   `PaperLib.ProbabilityTheory.TemperedWienerPath`)**: measurable full-measure shift-invariant
   subset of paths with `ω t / t → 0` as `t → ±∞`, equipped with restricted `MeasurableSpace`,
   probability measure `temperedWienerMeasure`, jointly measurable flow `temperedWienerShift`, and
   `measurePreserving_temperedWienerShift`.
5. **Non-vacuity and sharpness witnesses**: `zero_mem_temperedWienerSet`,
   `id_notMem_temperedWienerSet`, and `twoSidedWienerMeasure_singleton_zero`.

## Main declarations

* `TwoSidedWienerPath`, `TwoSidedWienerPath.ext`, `TwoSidedWienerPath.coe_apply`,
  `TwoSidedWienerPath.mk_apply`, `TwoSidedWienerPath.map_zero`, `TwoSidedWienerPath.zero_apply`,
  `TwoSidedWienerPath.add_apply`, `TwoSidedWienerPath.neg_apply`, `TwoSidedWienerPath.sub_apply`,
  `TwoSidedWienerPath.smul_apply`, `TwoSidedWienerPath.continuous_toContinuousMap`,
  `TwoSidedWienerPath.isClosedEmbedding_toContinuousMap`,
  `TwoSidedWienerPath.measurableEmbedding_toContinuousMap`, `TwoSidedWienerPath.continuous_eval`,
  `TwoSidedWienerPath.continuous_eval_const`, `TwoSidedWienerPath.measurable_iff_toContinuousMap`,
  `TwoSidedWienerPath.measurable_iff_eval`, `measurable_twoSidedWienerPath_eval`,
  `measurable_toContinuousMap`.
* `wienerShift`, `wienerShift_def`, `wienerShift_apply`, `wienerShift_zero`, `wienerShift_add`,
  `continuous_wienerShift_uncurry`, `continuous_wienerShift`, `measurable_wienerShift_uncurry`,
  `measurable_wienerShift`.
* `glueTwoSidedPath`, `glueTwoSidedPath_def`, `glueTwoSidedPath_apply_nonneg`,
  `glueTwoSidedPath_apply_nonpos`, `glueTwoSidedPath_apply_nnreal`,
  `glueTwoSidedPath_apply_neg_nnreal`, `measurable_glueTwoSidedPath`, `twoSidedWienerMeasure`,
  `twoSidedWienerMeasure_def`, `isGaussianProcess_eval_twoSidedWienerMeasure`,
  `integral_eval_twoSidedWienerMeasure`, `covariance_eval_twoSidedWienerMeasure`,
  `hasLaw_sub_twoSidedWienerMeasure`, `isBrownianReal_pos_twoSidedWienerMeasure`,
  `isBrownianReal_neg_twoSidedWienerMeasure`, `measurePreserving_wienerShift`.
* `temperedWienerSet`, `temperedWienerSet_def`, `mem_temperedWienerSet_iff`,
  `measurableSet_temperedWienerSet`, `wienerShift_mem_temperedWienerSet`,
  `image_wienerShift_temperedWienerSet`, `twoSidedWienerMeasure_temperedWienerSet`,
  `ae_mem_temperedWienerSet`, `TemperedWienerPath`, `TemperedWienerPath.ext`,
  `TemperedWienerPath.coe_apply`, `TemperedWienerPath.map_zero`,
  `TemperedWienerPath.continuous_val`, `TemperedWienerPath.measurable_val`,
  `TemperedWienerPath.measurableEmbedding_val`, `temperedWienerMeasure`,
  `temperedWienerMeasure_def`, `temperedWienerShift`, `temperedWienerShift_def`,
  `temperedWienerShift_apply`, `temperedWienerShift_zero`, `temperedWienerShift_add`,
  `continuous_temperedWienerShift_uncurry`, `measurable_temperedWienerShift_uncurry`,
  `measurable_temperedWienerShift`, `measurePreserving_temperedWienerShift`.
* `zero_mem_temperedWienerSet`, `id_notMem_temperedWienerSet`,
  `twoSidedWienerMeasure_singleton_zero`.

## References

* Anhui Gu, Yangrong Li, *Sufficient Criteria for Existence of Pullback Attractors for
  Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*, arXiv:1404.0488
  (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Two-Sided Wiener Path Space -/

/-- Canonical path space of two-sided Wiener paths: continuous maps `ℝ → ℝ` vanishing at `0`,
endowed with the compact-open topology induced from `C(ℝ, ℝ)` and the corresponding Borel
σ-algebra. -/
structure TwoSidedWienerPath : Type where
  /-- Underlying continuous path `ℝ → ℝ`. -/
  toContinuousMap : C(ℝ, ℝ)
  /-- Initial-value normalization `ω 0 = 0`. -/
  map_zero' : toContinuousMap 0 = 0

namespace TwoSidedWienerPath

/-- Topology on `TwoSidedWienerPath` induced by `toContinuousMap : TwoSidedWienerPath → C(ℝ, ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace TwoSidedWienerPath :=
  TopologicalSpace.induced TwoSidedWienerPath.toContinuousMap inferInstance

/-- Borel measurable space on `TwoSidedWienerPath`. -/
instance instMeasurableSpace : MeasurableSpace TwoSidedWienerPath :=
  borel TwoSidedWienerPath

/-- `TwoSidedWienerPath` is a Borel space. -/
instance instBorelSpace : BorelSpace TwoSidedWienerPath := ⟨rfl⟩

/-- `TwoSidedWienerPath.toContinuousMap` is injective. -/
theorem toContinuousMap_injective : Function.Injective TwoSidedWienerPath.toContinuousMap := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ rfl; rfl

/-- Function-like coercion from `TwoSidedWienerPath` to `ℝ → ℝ`. -/
instance instFunLike : FunLike TwoSidedWienerPath ℝ ℝ where
  coe ω := ω.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

/-- Every `ω : TwoSidedWienerPath` is continuous as a map `ℝ → ℝ`. -/
instance instContinuousMapClass : ContinuousMapClass TwoSidedWienerPath ℝ ℝ where
  map_continuous ω := ω.toContinuousMap.continuous

/-- Every `ω : TwoSidedWienerPath` maps `0` to `0`. -/
instance instZeroHomClass : ZeroHomClass TwoSidedWienerPath ℝ ℝ where
  map_zero ω := ω.map_zero'

/-- Extensionality for `TwoSidedWienerPath`: two paths agreeing pointwise are equal. -/
@[ext]
theorem ext {ω₁ ω₂ : TwoSidedWienerPath} (h : ∀ t : ℝ, ω₁ t = ω₂ t) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- Coercion of `ω.toContinuousMap : C(ℝ, ℝ)` applied at `t : ℝ` equals `ω t`. -/
@[simp, grind =]
theorem toContinuousMap_apply (ω : TwoSidedWienerPath) (t : ℝ) : ω.toContinuousMap t = ω t := rfl

/-- Evaluation of a constructor `⟨f, hf⟩ : TwoSidedWienerPath` at `t : ℝ`. -/
@[simp, grind =]
theorem mk_apply (f : C(ℝ, ℝ)) (hf : f 0 = 0) (t : ℝ) :
    (⟨f, hf⟩ : TwoSidedWienerPath) t = f t := rfl

/-- Every `ω : TwoSidedWienerPath` vanishes at `t = 0`. -/
@[simp, grind =]
theorem map_zero (ω : TwoSidedWienerPath) : ω 0 = 0 := ω.map_zero'

/-- Zero path in `TwoSidedWienerPath`. -/
instance instZero : Zero TwoSidedWienerPath := ⟨⟨0, rfl⟩⟩

/-- `TwoSidedWienerPath` is inhabited by `0`. -/
instance instInhabited : Inhabited TwoSidedWienerPath := ⟨0⟩

/-- Pointwise addition of two-sided Wiener paths. -/
instance instAdd : Add TwoSidedWienerPath :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toContinuousMap + ω₂.toContinuousMap, by simp [ω₁.map_zero', ω₂.map_zero']⟩⟩

/-- Pointwise negation of a two-sided Wiener path. -/
instance instNeg : Neg TwoSidedWienerPath :=
  ⟨fun ω ↦ ⟨-ω.toContinuousMap, by simp [ω.map_zero']⟩⟩

/-- Pointwise subtraction of two-sided Wiener paths. -/
instance instSub : Sub TwoSidedWienerPath :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toContinuousMap - ω₂.toContinuousMap, by simp [ω₁.map_zero', ω₂.map_zero']⟩⟩

/-- Scalar multiplication on `TwoSidedWienerPath` by any continuous scalar action on `ℝ`. -/
instance instSMul {R : Type*} [SMulZeroClass R ℝ] [ContinuousConstSMul R ℝ] :
    SMul R TwoSidedWienerPath :=
  ⟨fun c ω ↦ ⟨c • ω.toContinuousMap, by simp [ω.map_zero']⟩⟩

@[simp, grind =] theorem zero_apply (t : ℝ) : (0 : TwoSidedWienerPath) t = 0 := rfl

@[simp, grind =] theorem add_apply (ω₁ ω₂ : TwoSidedWienerPath) (t : ℝ) :
    (ω₁ + ω₂) t = ω₁ t + ω₂ t := rfl

@[simp, grind =] theorem neg_apply (ω : TwoSidedWienerPath) (t : ℝ) : (-ω) t = -ω t := rfl

@[simp, grind =] theorem sub_apply (ω₁ ω₂ : TwoSidedWienerPath) (t : ℝ) :
    (ω₁ - ω₂) t = ω₁ t - ω₂ t := rfl

@[simp, grind =] theorem smul_apply {R : Type*} [SMulZeroClass R ℝ] [ContinuousConstSMul R ℝ]
    (c : R) (ω : TwoSidedWienerPath) (t : ℝ) : (c • ω) t = c • ω t := rfl

/-- Additive commutative group structure on `TwoSidedWienerPath`. -/
instance instAddCommGroup : AddCommGroup TwoSidedWienerPath :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `TwoSidedWienerPath`. -/
instance instModule : Module ℝ TwoSidedWienerPath :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Addition on `TwoSidedWienerPath` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd TwoSidedWienerPath :=
  ⟨continuous_induced_rng.mpr
    ((continuous_induced_dom.comp continuous_fst).add
      (continuous_induced_dom.comp continuous_snd))⟩

/-- Scalar multiplication by `ℝ` on `TwoSidedWienerPath` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ TwoSidedWienerPath :=
  ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_induced_dom.comp continuous_snd))⟩

/-- The canonical inclusion `toContinuousMap : TwoSidedWienerPath → C(ℝ, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toContinuousMap : Continuous TwoSidedWienerPath.toContinuousMap :=
  continuous_induced_dom

/-- `toContinuousMap : TwoSidedWienerPath → C(ℝ, ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_toContinuousMap :
    IsClosedEmbedding TwoSidedWienerPath.toContinuousMap where
  eq_induced := rfl
  injective := toContinuousMap_injective
  isClosed_range := by
    have hr : Set.range TwoSidedWienerPath.toContinuousMap = {f : C(ℝ, ℝ) | f 0 = 0} := by
      ext f
      exact ⟨by rintro ⟨ω, rfl⟩; exact ω.map_zero', fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
    rw [hr]
    exact isClosed_singleton.preimage (ContinuousEvalConst.continuous_eval_const (F := C(ℝ, ℝ)) 0)

/-- `TwoSidedWienerPath` is Hausdorff. -/
instance instT2Space : T2Space TwoSidedWienerPath :=
  isClosedEmbedding_toContinuousMap.t2Space

/-- `TwoSidedWienerPath` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology TwoSidedWienerPath :=
  TopologicalSpace.secondCountableTopology_induced TwoSidedWienerPath C(ℝ, ℝ)
    TwoSidedWienerPath.toContinuousMap

/-- `toContinuousMap : TwoSidedWienerPath → C(ℝ, ℝ)` is a measurable embedding. -/
theorem measurableEmbedding_toContinuousMap :
    MeasurableEmbedding TwoSidedWienerPath.toContinuousMap :=
  isClosedEmbedding_toContinuousMap.measurableEmbedding

/-- Continuous evaluation instance for `TwoSidedWienerPath`. -/
instance instContinuousEval : ContinuousEval TwoSidedWienerPath ℝ ℝ :=
  .of_continuous_forget (F := C(ℝ, ℝ)) continuous_toContinuousMap

/-- Joint evaluation `(ω, t) ↦ ω t` is continuous on `TwoSidedWienerPath × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_eval : Continuous (fun p : TwoSidedWienerPath × ℝ ↦ p.1 p.2) :=
  ContinuousEval.continuous_eval

/-- Point evaluation `ω ↦ ω t` is continuous on `TwoSidedWienerPath`. -/
@[continuity, fun_prop]
theorem continuous_eval_const (t : ℝ) : Continuous (fun ω : TwoSidedWienerPath ↦ ω t) :=
  ContinuousEvalConst.continuous_eval_const t

/-- A map into `TwoSidedWienerPath` is measurable iff its composition with `toContinuousMap` is
measurable into `C(ℝ, ℝ)`. -/
theorem measurable_iff_toContinuousMap {Z : Type*} [MeasurableSpace Z]
    {f : Z → TwoSidedWienerPath} : Measurable f ↔ Measurable (fun z ↦ (f z).toContinuousMap) :=
  measurableEmbedding_toContinuousMap.measurable_comp_iff.symm

/-- A map into `TwoSidedWienerPath` is measurable iff all coordinate evaluations `z ↦ f z t`
are measurable. -/
theorem measurable_iff_eval {Z : Type*} [MeasurableSpace Z] {f : Z → TwoSidedWienerPath} :
    Measurable f ↔ ∀ t : ℝ, Measurable (fun z ↦ f z t) := by
  rw [measurable_iff_toContinuousMap, ContinuousMap.measurable_iff_eval]
  rfl

end TwoSidedWienerPath

/-- For every `t : ℝ`, point evaluation `ω ↦ ω t` is Borel measurable on `TwoSidedWienerPath`. -/
@[fun_prop]
theorem measurable_twoSidedWienerPath_eval (t : ℝ) :
    Measurable (fun ω : TwoSidedWienerPath ↦ ω t) :=
  (TwoSidedWienerPath.continuous_eval_const t).measurable

/-- The canonical inclusion `toContinuousMap : TwoSidedWienerPath → C(ℝ, ℝ)` is Borel measurable. -/
@[fun_prop]
theorem measurable_toContinuousMap : Measurable TwoSidedWienerPath.toContinuousMap :=
  TwoSidedWienerPath.continuous_toContinuousMap.measurable

/-! ### 2. Two-Sided Wiener Shift Dynamical System -/

/-- The increment-preserving two-sided Wiener shift `θ_t ω (s) = ω (s + t) - ω (t)`. -/
def wienerShift (t : ℝ) (ω : TwoSidedWienerPath) : TwoSidedWienerPath :=
  ⟨⟨fun s ↦ ω (s + t) - ω t,
    ((map_continuous ω).comp (continuous_id.add continuous_const)).sub continuous_const⟩,
    by simp⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.wienerShift`. -/
theorem wienerShift_def (t : ℝ) (ω : TwoSidedWienerPath) :
    wienerShift t ω =
      ⟨⟨fun s ↦ ω (s + t) - ω t,
        ((map_continuous ω).comp (continuous_id.add continuous_const)).sub continuous_const⟩,
        by simp⟩ := by rfl

/-- Pointwise evaluation of `wienerShift t ω` at `s : ℝ`. -/
@[simp, grind =]
theorem wienerShift_apply (t : ℝ) (ω : TwoSidedWienerPath) (s : ℝ) :
    wienerShift t ω s = ω (s + t) - ω t := by rfl

/-- Shifting by `0` is the identity on `TwoSidedWienerPath`. -/
@[simp]
theorem wienerShift_zero (ω : TwoSidedWienerPath) : wienerShift 0 ω = ω := by
  ext s
  simp

/-- Flow property of `wienerShift`: `wienerShift (s + t) ω = wienerShift t (wienerShift s ω)`. -/
theorem wienerShift_add (s t : ℝ) (ω : TwoSidedWienerPath) :
    wienerShift (s + t) ω = wienerShift t (wienerShift s ω) := by
  ext u
  simp only [wienerShift_apply]
  rw [show u + t + s = u + (s + t) by ring, show t + s = s + t by ring]
  ring

/-- Joint continuity of `(t, ω) ↦ wienerShift t ω` in the compact-open topology. -/
@[continuity, fun_prop]
theorem continuous_wienerShift_uncurry :
    Continuous (fun p : ℝ × TwoSidedWienerPath ↦ wienerShift p.1 p.2) := by
  rw [continuous_induced_rng]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (TwoSidedWienerPath.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_fst.comp continuous_fst)))).sub
    (TwoSidedWienerPath.continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)))

/-- Continuity of `wienerShift t` for each fixed `t : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_wienerShift (t : ℝ) : Continuous (wienerShift t) :=
  continuous_wienerShift_uncurry.comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `(t, ω) ↦ wienerShift t ω`. -/
@[fun_prop]
theorem measurable_wienerShift_uncurry :
    Measurable (fun p : ℝ × TwoSidedWienerPath ↦ wienerShift p.1 p.2) :=
  continuous_wienerShift_uncurry.measurable

/-- Borel measurability of `wienerShift t` for each fixed `t : ℝ`. -/
@[fun_prop]
theorem measurable_wienerShift (t : ℝ) : Measurable (wienerShift t) :=
  (continuous_wienerShift t).measurable

/-! ### 3. Canonical Two-Sided Wiener Measure and Shift Invariance -/

/-- Glue two sequences `ω₁, ω₂ : ℕ → C(unitInterval, ℝ)` into a two-sided continuous path
vanishing at `0`, using `gluedWienerProcess t.toNNReal ω₁` for `t ≥ 0` and
`gluedWienerProcess (-t).toNNReal ω₂` for `t ≤ 0`. -/
@[expose]
noncomputable def glueTwoSidedPath (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) : TwoSidedWienerPath :=
  ⟨⟨fun t : ℝ ↦
      if 0 ≤ t then gluedWienerProcess (Real.toNNReal t) ω₁
      else gluedWienerProcess (Real.toNNReal (-t)) ω₂, by
      let g (t : ℝ) : ℝ :=
        if 0 ≤ t then gluedWienerProcess (Real.toNNReal t) ω₁
        else gluedWienerProcess (Real.toNNReal (-t)) ω₂
      have hf₁ : Continuous fun t : ℝ ↦ gluedWienerProcess (Real.toNNReal t) ω₁ :=
        (continuous_gluedWienerProcess ω₁).comp continuous_real_toNNReal
      have hf₂ : Continuous fun t : ℝ ↦ gluedWienerProcess (Real.toNNReal (-t)) ω₂ :=
        (continuous_gluedWienerProcess ω₂).comp (continuous_real_toNNReal.comp continuous_neg)
      have h_pos : ContinuousOn g (Set.Ici 0) :=
        hf₁.continuousOn.congr fun t (ht : 0 ≤ t) ↦ by simp [g, ht]
      have h_neg : ContinuousOn g (Set.Iic 0) := by
        refine hf₂.continuousOn.congr fun t (ht : t ≤ 0) ↦ ?_
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp [g]
        · simp [g, not_le.mpr hlt]
      have hunion : ContinuousOn g (Set.Ici 0 ∪ Set.Iic 0) :=
        h_pos.union_of_isClosed h_neg isClosed_Ici isClosed_Iic
      have huniv : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ :=
        Set.eq_univ_of_forall fun t ↦ le_total 0 t
      rw [huniv] at hunion
      exact continuousOn_univ.mp hunion⟩, by simp⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.glueTwoSidedPath`. -/
theorem glueTwoSidedPath_def (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) :
    glueTwoSidedPath ω₁ ω₂ =
      ⟨⟨fun t : ℝ ↦
          if 0 ≤ t then gluedWienerProcess (Real.toNNReal t) ω₁
          else gluedWienerProcess (Real.toNNReal (-t)) ω₂,
      (glueTwoSidedPath ω₁ ω₂).toContinuousMap.continuous⟩,
        (glueTwoSidedPath ω₁ ω₂).map_zero'⟩ := rfl

/-- Evaluation of `glueTwoSidedPath ω₁ ω₂` at `t ≥ 0`. -/
theorem glueTwoSidedPath_apply_nonneg (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    glueTwoSidedPath ω₁ ω₂ t = gluedWienerProcess (Real.toNNReal t) ω₁ := by
  change (if 0 ≤ t then gluedWienerProcess (Real.toNNReal t) ω₁
    else gluedWienerProcess (Real.toNNReal (-t)) ω₂) = _
  simp [ht]

/-- Evaluation of `glueTwoSidedPath ω₁ ω₂` at `t ≤ 0`. -/
theorem glueTwoSidedPath_apply_nonpos (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) {t : ℝ} (ht : t ≤ 0) :
    glueTwoSidedPath ω₁ ω₂ t = gluedWienerProcess (Real.toNNReal (-t)) ω₂ := by
  change (if 0 ≤ t then gluedWienerProcess (Real.toNNReal t) ω₁
    else gluedWienerProcess (Real.toNNReal (-t)) ω₂) = _
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · simp [not_le.mpr hlt]

/-- Evaluation of `glueTwoSidedPath ω₁ ω₂` at a nonnegative time `(t : ℝ)` (`t : ℝ≥0`). -/
@[simp, grind =]
theorem glueTwoSidedPath_apply_nnreal (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    glueTwoSidedPath ω₁ ω₂ (t : ℝ) = gluedWienerProcess t ω₁ := by
  rw [glueTwoSidedPath_apply_nonneg ω₁ ω₂ t.coe_nonneg, Real.toNNReal_coe]

/-- Evaluation of `glueTwoSidedPath ω₁ ω₂` at a nonpositive time `-(t : ℝ)` (`t : ℝ≥0`). -/
@[simp, grind =]
theorem glueTwoSidedPath_apply_neg_nnreal (ω₁ ω₂ : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    glueTwoSidedPath ω₁ ω₂ (-(t : ℝ)) = gluedWienerProcess t ω₂ := by
  rw [glueTwoSidedPath_apply_nonpos ω₁ ω₂ (neg_nonpos.mpr t.coe_nonneg), neg_neg, Real.toNNReal_coe]

/-- Joint Borel measurability of `(ω₁, ω₂) ↦ glueTwoSidedPath ω₁ ω₂`. -/
@[fun_prop]
theorem measurable_glueTwoSidedPath :
    Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      glueTwoSidedPath p.1 p.2) := by
  rw [TwoSidedWienerPath.measurable_iff_eval]
  intro t
  rcases le_or_gt 0 t with ht | ht
  · simp_rw [glueTwoSidedPath_apply_nonneg _ _ ht]
    exact (measurable_gluedWienerProcess (Real.toNNReal t)).comp measurable_fst
  · simp_rw [glueTwoSidedPath_apply_nonpos _ _ ht.le]
    exact (measurable_gluedWienerProcess (Real.toNNReal (-t))).comp measurable_snd

/-- Canonical two-sided Wiener probability measure on `TwoSidedWienerPath`, obtained by pushing
`stdWienerInfinitePi.prod stdWienerInfinitePi` forward along `glueTwoSidedPath`. -/
noncomputable def twoSidedWienerMeasure : Measure TwoSidedWienerPath :=
  (stdWienerInfinitePi.prod stdWienerInfinitePi).map (fun p ↦ glueTwoSidedPath p.1 p.2)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.twoSidedWienerMeasure`. -/
theorem twoSidedWienerMeasure_def :
    twoSidedWienerMeasure =
      (stdWienerInfinitePi.prod stdWienerInfinitePi).map
        (fun p ↦ glueTwoSidedPath p.1 p.2) := by rfl

/-- `twoSidedWienerMeasure` is a Borel probability measure on `TwoSidedWienerPath`. -/
instance isProbabilityMeasure_twoSidedWienerMeasure :
    IsProbabilityMeasure twoSidedWienerMeasure := by
  rw [twoSidedWienerMeasure_def]
  infer_instance

private lemma hasGaussianLaw_glued_eval_of_mp {Ω' : Type*} [MeasurableSpace Ω']
    {proj : Ω' → (ℕ → C(unitInterval, ℝ))}
    {P' : Measure Ω'} (hmp : MeasurePreserving proj P' stdWienerInfinitePi)
    (I : Finset ℝ) (φ : ℝ → ℝ≥0) :
    HasGaussianLaw (fun (p : Ω') (t : I) ↦ gluedWienerProcess (φ t.val) (proj p)) P' := by
  have hgp : IsGaussianProcess
      (fun (t : ℝ) (ω : ℕ → C(unitInterval, ℝ)) ↦ gluedWienerProcess (φ t) ω)
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isGaussianProcess.comp_right φ
  have hlaw := hgp.hasGaussianLaw I
  have hm_base : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) (t : I) ↦
      gluedWienerProcess (φ t.val) ω) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_gluedWienerProcess _
  refine ⟨(hm_base.comp hmp.measurable).aemeasurable, ?_⟩
  have hcomp : (fun (p : Ω') (t : I) ↦ gluedWienerProcess (φ t.val) (proj p)) =
      (fun (ω : ℕ → C(unitInterval, ℝ)) (t : I) ↦ gluedWienerProcess (φ t.val) ω) ∘ proj := rfl
  rw [hcomp, ← Measure.map_map hm_base hmp.measurable, hmp.map_eq]
  exact hlaw.isGaussian_map

/-- Under `twoSidedWienerMeasure`, coordinate evaluation `t ↦ (ω ↦ ω t)` is a Gaussian process
indexed by `ℝ`. -/
theorem isGaussianProcess_eval_twoSidedWienerMeasure :
    IsGaussianProcess (fun (t : ℝ) (ω : TwoSidedWienerPath) ↦ ω t) twoSidedWienerMeasure where
  hasGaussianLaw I := by
    classical
    let P₂ := stdWienerInfinitePi.prod stdWienerInfinitePi
    let G := fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      glueTwoSidedPath p.1 p.2
    let X₁ (p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) (t : I) : ℝ :=
      gluedWienerProcess (Real.toNNReal t.val) p.1
    let X₂ (p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) (t : I) : ℝ :=
      gluedWienerProcess (Real.toNNReal (-t.val)) p.2
    have hind : IndepFun X₁ X₂ P₂ :=
      indepFun_prod (measurable_pi_iff.mpr fun _ ↦ measurable_gluedWienerProcess _)
        (measurable_pi_iff.mpr fun _ ↦ measurable_gluedWienerProcess _)
    have hjoint : HasGaussianLaw (fun p ↦ (X₁ p, X₂ p)) P₂ :=
      hind.hasGaussianLaw (hasGaussianLaw_glued_eval_of_mp measurePreserving_fst I Real.toNNReal)
        (hasGaussianLaw_glued_eval_of_mp measurePreserving_snd I fun t ↦ Real.toNNReal (-t))
    let L : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun z t := if 0 ≤ t.val then z.1 t else z.2 t
        map_add' z w := by ext t; dsimp; split_ifs <;> rfl
        map_smul' c z := by ext t; dsimp; split_ifs <;> rfl
        cont := continuous_pi fun t ↦ by
          by_cases ht : 0 ≤ t.val <;> simp only [ht, ↓reduceIte] <;> fun_prop }
    have hLG : (fun p ↦ L (X₁ p, X₂ p)) =
        (fun ω : TwoSidedWienerPath ↦ fun t : I ↦ ω t) ∘ G := by
      ext p t
      change (if 0 ≤ t.val then X₁ p t else X₂ p t) = G p t.val
      split_ifs with ht
      · exact (glueTwoSidedPath_apply_nonneg p.1 p.2 ht).symm
      · exact (glueTwoSidedPath_apply_nonpos p.1 p.2 (not_le.mp ht).le).symm
    have hG_law : HasGaussianLaw
        ((fun ω : TwoSidedWienerPath ↦ fun t : I ↦ ω t) ∘ G) P₂ := by
      rw [← hLG]
      exact hjoint.map L
    refine ⟨by fun_prop, ?_⟩
    rw [twoSidedWienerMeasure_def, Measure.map_map (by fun_prop) measurable_glueTwoSidedPath]
    exact hG_law.isGaussian_map

/-- Under `twoSidedWienerMeasure`, every coordinate evaluation `ω ↦ ω t` has zero mean. -/
theorem integral_eval_twoSidedWienerMeasure (t : ℝ) :
    ∫ ω : TwoSidedWienerPath, ω t ∂twoSidedWienerMeasure = 0 := by
  rw [twoSidedWienerMeasure_def, integral_map measurable_glueTwoSidedPath.aemeasurable
    (measurable_twoSidedWienerPath_eval t).aestronglyMeasurable]
  rcases le_or_gt 0 t with ht | ht
  · simp_rw [glueTwoSidedPath_apply_nonneg _ _ ht]
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_gluedWienerProcess _).aestronglyMeasurable, measurePreserving_fst.map_eq]
    exact isPreBrownianReal_gluedWienerProcess.integral_eval _
  · simp_rw [glueTwoSidedPath_apply_nonpos _ _ ht.le]
    rw [← integral_map measurable_snd.aemeasurable
      (measurable_gluedWienerProcess _).aestronglyMeasurable, measurePreserving_snd.map_eq]
    exact isPreBrownianReal_gluedWienerProcess.integral_eval _

private lemma memLp_glued_prod_fst (r : ℝ≥0) :
    MemLp (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess r p.1) 2 (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
  (isPreBrownianReal_gluedWienerProcess.isGaussianProcess.hasGaussianLaw_eval
    r).memLp_two.comp_measurePreserving measurePreserving_fst

private lemma memLp_glued_prod_snd (r : ℝ≥0) :
    MemLp (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess r p.2) 2 (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
  (isPreBrownianReal_gluedWienerProcess.isGaussianProcess.hasGaussianLaw_eval
    r).memLp_two.comp_measurePreserving measurePreserving_snd

/-- Under `twoSidedWienerMeasure`, the covariance of evaluations at `s, t : ℝ` equals
`(|s| + |t| - |s - t|) / 2`. -/
theorem covariance_eval_twoSidedWienerMeasure (s t : ℝ) :
    cov[fun ω : TwoSidedWienerPath ↦ ω s, fun ω : TwoSidedWienerPath ↦ ω t;
      twoSidedWienerMeasure] = (|s| + |t| - |s - t|) / 2 := by
  let P₂ := stdWienerInfinitePi.prod stdWienerInfinitePi
  have hcov_map : cov[fun ω : TwoSidedWienerPath ↦ ω s, fun ω : TwoSidedWienerPath ↦ ω t;
      twoSidedWienerMeasure] =
      cov[fun p ↦ glueTwoSidedPath p.1 p.2 s, fun p ↦ glueTwoSidedPath p.1 p.2 t; P₂] := by
    rw [twoSidedWienerMeasure_def, covariance_map
      (measurable_twoSidedWienerPath_eval s).aestronglyMeasurable
      (measurable_twoSidedWienerPath_eval t).aestronglyMeasurable
      measurable_glueTwoSidedPath.aemeasurable]
    rfl
  rw [hcov_map]
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · simp_rw [glueTwoSidedPath_apply_nonneg _ _ hs, glueTwoSidedPath_apply_nonneg _ _ ht]
    change cov[gluedWienerProcess (Real.toNNReal s) ∘ Prod.fst,
      gluedWienerProcess (Real.toNNReal t) ∘ Prod.fst; P₂] = _
    rw [← covariance_map (measurable_gluedWienerProcess _).aestronglyMeasurable
        (measurable_gluedWienerProcess _).aestronglyMeasurable measurable_fst.aemeasurable,
      measurePreserving_fst.map_eq, isPreBrownianReal_gluedWienerProcess.covariance_eval,
      NNReal.coe_min, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, abs_of_nonneg hs,
      abs_of_nonneg ht, min_def]
    split_ifs with hst
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hst).le)]; ring
  · simp_rw [glueTwoSidedPath_apply_nonneg _ _ hs, glueTwoSidedPath_apply_nonpos _ _ ht.le]
    rw [(indepFun_prod (measurable_gluedWienerProcess _)
      (measurable_gluedWienerProcess _)).covariance_eq_zero (memLp_glued_prod_fst _)
      (memLp_glued_prod_snd _), abs_of_nonneg hs, abs_of_neg ht,
      abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hs))]
    ring
  · simp_rw [glueTwoSidedPath_apply_nonpos _ _ hs.le, glueTwoSidedPath_apply_nonneg _ _ ht]
    rw [(indepFun_prod (measurable_gluedWienerProcess _)
      (measurable_gluedWienerProcess _)).symm.covariance_eq_zero (memLp_glued_prod_snd _)
      (memLp_glued_prod_fst _), abs_of_neg hs, abs_of_nonneg ht,
      abs_of_nonpos (sub_nonpos.mpr (hs.le.trans ht))]
    ring
  · simp_rw [glueTwoSidedPath_apply_nonpos _ _ hs.le, glueTwoSidedPath_apply_nonpos _ _ ht.le]
    change cov[gluedWienerProcess (Real.toNNReal (-s)) ∘ Prod.snd,
      gluedWienerProcess (Real.toNNReal (-t)) ∘ Prod.snd; P₂] = _
    rw [← covariance_map (measurable_gluedWienerProcess _).aestronglyMeasurable
        (measurable_gluedWienerProcess _).aestronglyMeasurable measurable_snd.aemeasurable,
      measurePreserving_snd.map_eq, isPreBrownianReal_gluedWienerProcess.covariance_eval,
      NNReal.coe_min, Real.coe_toNNReal _ (neg_nonneg.mpr hs.le),
      Real.coe_toNNReal _ (neg_nonneg.mpr ht.le), abs_of_neg hs, abs_of_neg ht, min_def]
    split_ifs with hst
    · rw [abs_of_nonneg (sub_nonneg.mpr (neg_le_neg_iff.mp hst))]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (neg_le_neg_iff.mp (not_le.mp hst).le))]; ring

/-- Under `twoSidedWienerMeasure`, every increment `ω ↦ ω t - ω s` has law
`gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩`. -/
theorem hasLaw_sub_twoSidedWienerMeasure (s t : ℝ) :
    HasLaw (fun ω : TwoSidedWienerPath ↦ ω t - ω s)
      (gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) twoSidedWienerMeasure := by
  have hgauss : HasGaussianLaw (fun ω : TwoSidedWienerPath ↦ ω t - ω s) twoSidedWienerMeasure :=
    isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hm : ∫ ω : TwoSidedWienerPath, ω t - ω s ∂twoSidedWienerMeasure = 0 := by
    rw [integral_sub (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval t).integrable
      (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval s).integrable,
      integral_eval_twoSidedWienerMeasure t, integral_eval_twoSidedWienerMeasure s, sub_zero]
  have hvar : Var[fun ω : TwoSidedWienerPath ↦ ω t - ω s; twoSidedWienerMeasure] = |t - s| := by
    have hm_t : MemLp (fun ω : TwoSidedWienerPath ↦ ω t) 2 twoSidedWienerMeasure :=
      (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval t).memLp_two
    have hm_s : MemLp (fun ω : TwoSidedWienerPath ↦ ω s) 2 twoSidedWienerMeasure :=
      (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval s).memLp_two
    rw [← covariance_self hgauss.aemeasurable, covariance_fun_sub_fun_sub hm_t hm_s hm_t hm_s,
      covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure,
      covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure]
    simp only [abs_sub_comm s t, sub_self, abs_zero]
    ring
  rw [hm, hvar]
  congr 1
  exact Real.toNNReal_of_nonneg (abs_nonneg _)

/-- Under `twoSidedWienerMeasure`, the nonnegative half-line process `t : ℝ≥0 ↦ (ω ↦ ω t)` is a
standard real Brownian motion. -/
theorem isBrownianReal_pos_twoSidedWienerMeasure :
    IsBrownianReal (fun (t : ℝ≥0) (ω : TwoSidedWienerPath) ↦ ω (t : ℝ))
      twoSidedWienerMeasure where
  toIsPreBrownianReal :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.comp_right
      (fun t : ℝ≥0 ↦ (t : ℝ))).isPreBrownianReal_of_covariance
      (fun t ↦ integral_eval_twoSidedWienerMeasure t) fun s t hst ↦ by
        dsimp only [Function.comp_apply]
        rw [covariance_eval_twoSidedWienerMeasure, abs_of_nonneg s.coe_nonneg,
          abs_of_nonneg t.coe_nonneg, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))]
        ring
  cont := .of_forall fun ω ↦ (map_continuous ω).comp NNReal.continuous_coe

/-- Under `twoSidedWienerMeasure`, the reflected nonpositive half-line process
`t : ℝ≥0 ↦ (ω ↦ ω (-t))` is a standard real Brownian motion. -/
theorem isBrownianReal_neg_twoSidedWienerMeasure :
    IsBrownianReal (fun (t : ℝ≥0) (ω : TwoSidedWienerPath) ↦ ω (-(t : ℝ)))
      twoSidedWienerMeasure where
  toIsPreBrownianReal :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.comp_right
      (fun t : ℝ≥0 ↦ -(t : ℝ))).isPreBrownianReal_of_covariance
      (fun t ↦ integral_eval_twoSidedWienerMeasure (-t)) fun s t hst ↦ by
        dsimp only [Function.comp_apply]
        rw [covariance_eval_twoSidedWienerMeasure, abs_neg, abs_neg,
          abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg,
          show -(s : ℝ) - -(t : ℝ) = (t : ℝ) - (s : ℝ) by ring,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
        ring
  cont := .of_forall fun ω ↦ (map_continuous ω).comp NNReal.continuous_coe.neg

/-- **Shift invariance of two-sided Wiener measure**: for every `t : ℝ`, `wienerShift t` is
measure-preserving on `(TwoSidedWienerPath, twoSidedWienerMeasure)`. -/
theorem measurePreserving_wienerShift (t : ℝ) :
    MeasurePreserving (wienerShift t) twoSidedWienerMeasure twoSidedWienerMeasure where
  measurable := measurable_wienerShift t
  map_eq := by
    let ι : TwoSidedWienerPath → C(ℝ, ℝ) := TwoSidedWienerPath.toContinuousMap
    rw [← TwoSidedWienerPath.measurableEmbedding_toContinuousMap.map_injective.eq_iff]
    rw [Measure.map_map measurable_toContinuousMap (measurable_wienerShift t),
      Measure.eq_iff_forall_finset_map_evalFinset_eq]
    intro I
    rw [Measure.map_map (ContinuousMap.measurable_evalFinset I)
        (measurable_toContinuousMap.comp (measurable_wienerShift t)),
      Measure.map_map (ContinuousMap.measurable_evalFinset I) measurable_toContinuousMap]
    apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
    rw [MeasurableEquiv.coe_toLp, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    let X₁ (ω : TwoSidedWienerPath) (s : I) : ℝ := ω (s.val + t) - ω t
    let X₂ (ω : TwoSidedWienerPath) (s : I) : ℝ := ω s.val
    have hX₁_eq :
        (WithLp.toLp 2 ∘ ContinuousMap.evalFinset I ∘ ι ∘ wienerShift t) =
          fun ω ↦ WithLp.toLp 2 (X₁ ω) := by
      ext ω s; simp [X₁, ι]
    have hX₂_eq :
        (WithLp.toLp 2 ∘ ContinuousMap.evalFinset I ∘ ι) =
          fun ω ↦ WithLp.toLp 2 (X₂ ω) := by
      ext ω s; simp [X₂, ι]
    rw [hX₁_eq, hX₂_eq]
    have hgp₁ : IsGaussianProcess (fun (s : ℝ) (ω : TwoSidedWienerPath) ↦ ω (s + t) - ω t)
        twoSidedWienerMeasure := by
      simpa only [add_comm t] using isGaussianProcess_eval_twoSidedWienerMeasure.shift t
    have hlaw₁ : HasGaussianLaw X₁ twoSidedWienerMeasure := hgp₁.hasGaussianLaw I
    have hlaw₂ : HasGaussianLaw X₂ twoSidedWienerMeasure :=
      isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw I
    have hG₁ : IsGaussian (twoSidedWienerMeasure.map (fun ω ↦ WithLp.toLp 2 (X₁ ω))) :=
      (hlaw₁.toLp_pi 2).isGaussian_map
    have hG₂ : IsGaussian (twoSidedWienerMeasure.map (fun ω ↦ WithLp.toLp 2 (X₂ ω))) :=
      (hlaw₂.toLp_pi 2).isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
      simp only [id_eq]
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
      have he (Y : TwoSidedWienerPath → I → ℝ)
          (hY : ∀ s : I, ∫ ω, Y ω s ∂twoSidedWienerMeasure = 0)
          (hYi : ∀ s : I, Integrable (fun ω ↦ Y ω s) twoSidedWienerMeasure) :
          ∫ ω, WithLp.toLp 2 (Y ω) ∂twoSidedWienerMeasure = 0 := by
        change ∫ ω, e (Y ω) ∂twoSidedWienerMeasure = 0
        rw [e.integral_comp_comm, show ∫ ω, Y ω ∂twoSidedWienerMeasure = 0 from
          funext fun s ↦ (eval_integral hYi s).trans (hY s), map_zero]
      have hX₁_int (s : I) : ∫ ω, X₁ ω s ∂twoSidedWienerMeasure = 0 := by
        dsimp only [X₁]
        rw [integral_sub
          (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable
          (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable,
          integral_eval_twoSidedWienerMeasure, integral_eval_twoSidedWienerMeasure, sub_zero]
      rw [he X₁ hX₁_int (fun s ↦ (hlaw₁.eval s).integrable),
        he X₂ (fun s ↦ integral_eval_twoSidedWienerMeasure s.val)
          (fun s ↦ (hlaw₂.eval s).integrable)]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
        isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply]
      rw [covarianceBilin_apply_pi (X := fun s ω ↦ X₁ ω s) (fun i ↦ (hlaw₁.eval i).memLp_two),
        covarianceBilin_apply_pi (X := fun s ω ↦ X₂ ω s) (fun i ↦ (hlaw₂.eval i).memLp_two)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hm (r : ℝ) : MemLp (fun ω : TwoSidedWienerPath ↦ ω r) 2 twoSidedWienerMeasure :=
        (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval r).memLp_two
      dsimp only [X₁, X₂]
      rw [covariance_fun_sub_fun_sub (hm (i.val + t)) (hm t) (hm (j.val + t)) (hm t),
        covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure,
        covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure,
        covariance_eval_twoSidedWienerMeasure,
        show i.val + t - (j.val + t) = i.val - j.val by ring, show i.val + t - t = i.val by ring,
        show t - (j.val + t) = -j.val by ring, abs_neg, sub_self, abs_zero]
      ring

/-! ### 4. Tempered Sublinear-Growth Invariant Subspace -/

/-- The subset of two-sided Wiener paths satisfying sublinear growth `ω t / t → 0` as `t → ±∞`. -/
def temperedWienerSet : Set TwoSidedWienerPath :=
  {ω | Tendsto (fun t : ℝ ↦ ω t / t) atTop (𝓝 0) ∧ Tendsto (fun t : ℝ ↦ ω t / t) atBot (𝓝 0)}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.temperedWienerSet`. -/
theorem temperedWienerSet_def :
    temperedWienerSet =
      {ω : TwoSidedWienerPath |
        Tendsto (fun t : ℝ ↦ ω t / t) atTop (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ ω t / t) atBot (𝓝 0)} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.temperedWienerSet`. -/
theorem mem_temperedWienerSet_iff {ω : TwoSidedWienerPath} :
    ω ∈ temperedWienerSet ↔
      Tendsto (fun t : ℝ ↦ ω t / t) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ ω t / t) atBot (𝓝 0) := by rfl

private lemma tendsto_div_atTop_zero_iff_rat {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 0) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ (q : ℝ) → |f q / q| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro h k
    rw [Metric.tendsto_atTop] at h
    obtain ⟨R, hR⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨N, fun q hq ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero] using (hR (q : ℝ) (hN.trans hq)).le
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    let M : ℕ := max N 1
    refine ⟨(M : ℝ) + 1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by
      have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N 1
      linarith
    have hg_cont : ContinuousAt (fun u : ℝ ↦ |f u / u|) t :=
      (hf.continuousAt.div continuousAt_id ht_pos.ne').abs
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (ε - 1 / ((k : ℝ) + 1))
      (sub_pos.mpr hk)
    have hMt : (M : ℝ) < t := by linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt (sub_lt_self t hr_pos) hMt)
    have hNq : (N : ℝ) ≤ (q : ℝ) := by
      have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 1
      exact hNM.trans ((le_max_right (t - r) (M : ℝ)).trans hq_lo.le)
    have hdist : dist (q : ℝ) t < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have htr : t - r < (q : ℝ) := (le_max_left (t - r) (M : ℝ)).trans_lt hq_lo
      exact ⟨by linarith, by linarith⟩
    have hgt_diff := hr hdist
    rw [Real.dist_eq] at hgt_diff
    rw [Real.dist_eq, sub_zero]
    have htri : |f t / t| - |f q / q| ≤ |(|f q / q| - |f t / t|)| := by
      linarith [le_abs_self (|f t / t| - |f q / q|), abs_sub_comm |f q / q| |f t / t|]
    linarith [hN q hNq, htri]

private lemma tendsto_div_atBot_zero_iff_rat {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 0) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ (q : ℝ) →
        |f (-(q : ℝ)) / (q : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
  have hiff : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 0) ↔
      Tendsto (fun t : ℝ ↦ f (-t) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 0) ↔
        Tendsto (fun t : ℝ ↦ f (-t) / (-t)) atTop (𝓝 0) := by
      refine ⟨fun h ↦ h.comp tendsto_neg_atTop_atBot, fun h ↦ ?_⟩
      have hc : (fun t : ℝ ↦ f t / t) = (fun t : ℝ ↦ f (-t) / (-t)) ∘ Neg.neg := by
        ext t; simp
      rw [hc]
      exact h.comp tendsto_neg_atBot_atTop
    rw [h1]
    simp_rw [div_neg]
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩
  rw [hiff]
  exact tendsto_div_atTop_zero_iff_rat (hf.comp continuous_neg)

/-- `temperedWienerSet` is a Borel measurable subset of `TwoSidedWienerPath`. -/
theorem measurableSet_temperedWienerSet : MeasurableSet temperedWienerSet := by
  have heq : temperedWienerSet =
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (N : ℝ) ≤ (q : ℝ)),
        {ω : TwoSidedWienerPath | |ω (q : ℝ) / (q : ℝ)| ≤ 1 / ((k : ℝ) + 1)}) ∩
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (N : ℝ) ≤ (q : ℝ)),
        {ω : TwoSidedWienerPath | |ω (-(q : ℝ)) / (q : ℝ)| ≤ 1 / ((k : ℝ) + 1)}) := by
    ext ω
    simp only [mem_temperedWienerSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact and_congr (tendsto_div_atTop_zero_iff_rat (map_continuous ω))
      (tendsto_div_atBot_zero_iff_rat (map_continuous ω))
  rw [heq]
  refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp ((measurable_twoSidedWienerPath_eval (q : ℝ)).div_const _))
  · exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp ((measurable_twoSidedWienerPath_eval (-(q : ℝ))).div_const _))

/-- Sublinear-growth paths are preserved under `wienerShift t` for every `t : ℝ`. -/
theorem wienerShift_mem_temperedWienerSet (t : ℝ) {ω : TwoSidedWienerPath}
    (hω : ω ∈ temperedWienerSet) : wienerShift t ω ∈ temperedWienerSet := by
  rcases hω with ⟨htop, hbot⟩
  refine ⟨?_, ?_⟩
  · have h_add : Tendsto (fun s : ℝ ↦ s + t) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b - t, fun _ hx ↦ by linarith⟩
    have h2 : Tendsto (fun s : ℝ ↦ 1 + t / s) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h2
    have hlim : Tendsto (fun s : ℝ ↦ (ω (s + t) / (s + t)) * (1 + t / s) - ω t / s)
        atTop (𝓝 (0 * 1 - 0)) :=
      ((htop.comp h_add).mul h2).sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (max 1 (1 - t))] with s (hs : max 1 (1 - t) ≤ s)
    have hs0 : s ≠ 0 := by linarith [le_max_left 1 (1 - t)]
    have hst0 : s + t ≠ 0 := by linarith [le_max_right 1 (1 - t)]
    rw [wienerShift_apply]; field_simp
  · have h_add : Tendsto (fun s : ℝ ↦ s + t) atBot atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ Filter.eventually_atBot.mpr ⟨b - t, fun _ hx ↦ by linarith⟩
    have h2 : Tendsto (fun s : ℝ ↦ 1 + t / s) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atBot tendsto_id)
    rw [add_zero] at h2
    have hlim : Tendsto (fun s : ℝ ↦ (ω (s + t) / (s + t)) * (1 + t / s) - ω t / s)
        atBot (𝓝 (0 * 1 - 0)) :=
      ((hbot.comp h_add).mul h2).sub (tendsto_const_nhds.div_atBot tendsto_id)
    rw [zero_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (min (-1) (-1 - t))] with s (hs : s ≤ min (-1) (-1 - t))
    have hs0 : s ≠ 0 := by linarith [min_le_left (-1) (-1 - t)]
    have hst0 : s + t ≠ 0 := by linarith [min_le_right (-1) (-1 - t)]
    rw [wienerShift_apply]; field_simp

/-- `temperedWienerSet` is invariant under `wienerShift t` for every `t : ℝ`. -/
@[simp]
theorem image_wienerShift_temperedWienerSet (t : ℝ) :
    wienerShift t '' temperedWienerSet = temperedWienerSet := by
  refine Set.Subset.antisymm ?_ fun ω hω ↦ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    exact wienerShift_mem_temperedWienerSet t hω
  · refine ⟨wienerShift (-t) ω, wienerShift_mem_temperedWienerSet (-t) hω, ?_⟩
    rw [← wienerShift_add, neg_add_cancel, wienerShift_zero]

/-- Almost every path under `twoSidedWienerMeasure` belongs to `temperedWienerSet`. -/
theorem ae_mem_temperedWienerSet : ∀ᵐ ω ∂twoSidedWienerMeasure, ω ∈ temperedWienerSet := by
  have hpos := isBrownianReal_pos_twoSidedWienerMeasure.ae_tendsto_div_atTop_zero
    fun t ↦ (measurable_twoSidedWienerPath_eval t).stronglyMeasurable
  have hneg := isBrownianReal_neg_twoSidedWienerMeasure.ae_tendsto_div_atTop_zero
    fun t ↦ (measurable_twoSidedWienerPath_eval (-t)).stronglyMeasurable
  have h_toNN_top : Tendsto Real.toNNReal atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
      ⟨(b : ℝ), fun x hx ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal x (b.coe_nonneg.trans hx)]; exact hx⟩
  have h_toNN_bot : Tendsto (fun t : ℝ ↦ Real.toNNReal (-t)) atBot atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atBot.mpr
      ⟨-(b : ℝ), fun x hx ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal (-x) (by linarith [b.coe_nonneg])]; linarith⟩
  filter_upwards [hpos, hneg] with ω hω_pos hω_neg
  refine ⟨?_, ?_⟩
  · refine (hω_pos.comp h_toNN_top).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    simp [Real.coe_toNNReal t ht]
  · have hω_neg' : Tendsto
        (fun t : ℝ ↦ -(ω (-(Real.toNNReal (-t) : ℝ)) / (Real.toNNReal (-t) : ℝ)))
        atBot (𝓝 0) := by
      simpa only [Function.comp_def, Pi.neg_apply, neg_zero] using (hω_neg.comp h_toNN_bot).neg
    refine hω_neg'.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (0 : ℝ)] with t (ht : t ≤ 0)
    rw [Real.coe_toNNReal (-t) (neg_nonneg.mpr ht), neg_neg, div_neg, neg_neg]

/-- `temperedWienerSet` has full measure `1` under `twoSidedWienerMeasure`. -/
theorem twoSidedWienerMeasure_temperedWienerSet :
    twoSidedWienerMeasure temperedWienerSet = 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_temperedWienerSet).mp ae_mem_temperedWienerSet

/-- Non-vacuity witness: the zero path lies in `temperedWienerSet`. -/
theorem zero_mem_temperedWienerSet : (0 : TwoSidedWienerPath) ∈ temperedWienerSet := by
  refine ⟨?_, ?_⟩ <;>
    simpa only [TwoSidedWienerPath.zero_apply, zero_div] using tendsto_const_nhds

/-- The invariant full-measure subspace of two-sided Wiener paths with sublinear growth at `±∞`. -/
structure TemperedWienerPath : Type where
  /-- Underlying two-sided Wiener path. -/
  toTwoSided : TwoSidedWienerPath
  /-- Membership in the shift-invariant full-measure set of sublinearly growing paths. -/
  mem_temperedWienerSet' : toTwoSided ∈ temperedWienerSet

namespace TemperedWienerPath

/-- Topology on `TemperedWienerPath` induced by
`toTwoSided : TemperedWienerPath → TwoSidedWienerPath`. -/
instance instTopologicalSpace : TopologicalSpace TemperedWienerPath :=
  TopologicalSpace.induced TemperedWienerPath.toTwoSided inferInstance

/-- Borel measurable space on `TemperedWienerPath`. -/
instance instMeasurableSpace : MeasurableSpace TemperedWienerPath :=
  borel TemperedWienerPath

/-- `TemperedWienerPath` is a Borel space. -/
instance instBorelSpace : BorelSpace TemperedWienerPath := ⟨rfl⟩

/-- `TemperedWienerPath.toTwoSided` is injective. -/
theorem toTwoSided_injective : Function.Injective TemperedWienerPath.toTwoSided := by
  rintro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ rfl; rfl

/-- `TemperedWienerPath` is Hausdorff. -/
instance instT2Space : T2Space TemperedWienerPath :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, toTwoSided_injective⟩

/-- `TemperedWienerPath` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology TemperedWienerPath :=
  TopologicalSpace.secondCountableTopology_induced TemperedWienerPath TwoSidedWienerPath
    TemperedWienerPath.toTwoSided

/-- Function-like coercion from `TemperedWienerPath` to `ℝ → ℝ`. -/
instance instFunLike : FunLike TemperedWienerPath ℝ ℝ where
  coe ω := ω.toTwoSided
  coe_injective _ _ h := toTwoSided_injective (DFunLike.coe_injective h)

/-- Every `ω : TemperedWienerPath` is continuous as a map `ℝ → ℝ`. -/
instance instContinuousMapClass : ContinuousMapClass TemperedWienerPath ℝ ℝ where
  map_continuous ω := map_continuous ω.toTwoSided

/-- Every `ω : TemperedWienerPath` maps `0` to `0`. -/
instance instZeroHomClass : ZeroHomClass TemperedWienerPath ℝ ℝ where
  map_zero ω := ω.toTwoSided.map_zero'

/-- Extensionality for `TemperedWienerPath`. -/
@[ext]
theorem ext {ω₁ ω₂ : TemperedWienerPath} (h : ∀ t : ℝ, ω₁ t = ω₂ t) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- Coercion of `ω.toTwoSided : TwoSidedWienerPath` applied at `t : ℝ` equals `ω t`. -/
@[simp, grind =]
theorem toTwoSided_apply (ω : TemperedWienerPath) (t : ℝ) : ω.toTwoSided t = ω t := rfl

/-- Every `ω : TemperedWienerPath` vanishes at `0`. -/
@[simp, grind =]
theorem map_zero (ω : TemperedWienerPath) : ω 0 = 0 := ω.toTwoSided.map_zero'

/-- Membership of `ω.toTwoSided` in `temperedWienerSet`. -/
theorem mem_temperedWienerSet (ω : TemperedWienerPath) : ω.toTwoSided ∈ temperedWienerSet :=
  ω.mem_temperedWienerSet'

/-- The inclusion `toTwoSided : TemperedWienerPath → TwoSidedWienerPath` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toTwoSided : Continuous TemperedWienerPath.toTwoSided :=
  continuous_induced_dom

/-- The inclusion `toTwoSided : TemperedWienerPath → TwoSidedWienerPath` is measurable. -/
@[fun_prop]
theorem measurable_toTwoSided : Measurable TemperedWienerPath.toTwoSided :=
  continuous_toTwoSided.measurable

/-- Range of `TemperedWienerPath.toTwoSided` equals `temperedWienerSet`. -/
theorem range_toTwoSided : Set.range TemperedWienerPath.toTwoSided = temperedWienerSet := by
  ext ω
  exact ⟨by rintro ⟨x, rfl⟩; exact x.mem_temperedWienerSet', fun h ↦ ⟨⟨ω, h⟩, rfl⟩⟩

/-- The inclusion `toTwoSided : TemperedWienerPath → TwoSidedWienerPath` is a measurable
embedding. -/
theorem measurableEmbedding_toTwoSided :
    MeasurableEmbedding TemperedWienerPath.toTwoSided :=
  Topology.IsEmbedding.measurableEmbedding ⟨⟨rfl⟩, toTwoSided_injective⟩
    (by rw [range_toTwoSided]; exact measurableSet_temperedWienerSet)

/-- Zero path in `TemperedWienerPath`. -/
instance instZero : Zero TemperedWienerPath := ⟨⟨0, zero_mem_temperedWienerSet⟩⟩

/-- `TemperedWienerPath` is inhabited by the zero path. -/
instance instInhabited : Inhabited TemperedWienerPath := ⟨0⟩

end TemperedWienerPath

/-- Canonical probability measure on `TemperedWienerPath`, obtained by restricting
`twoSidedWienerMeasure` along `TemperedWienerPath.toTwoSided`. -/
noncomputable def temperedWienerMeasure : Measure TemperedWienerPath :=
  twoSidedWienerMeasure.comap TemperedWienerPath.toTwoSided

/-- Definitional expansion of `PaperLib.ProbabilityTheory.temperedWienerMeasure`. -/
theorem temperedWienerMeasure_def :
    temperedWienerMeasure = twoSidedWienerMeasure.comap TemperedWienerPath.toTwoSided := by rfl

/-- `temperedWienerMeasure` is a probability measure on `TemperedWienerPath`. -/
instance isProbabilityMeasure_temperedWienerMeasure :
    IsProbabilityMeasure temperedWienerMeasure := by
  rw [temperedWienerMeasure_def]
  refine TemperedWienerPath.measurableEmbedding_toTwoSided.isProbabilityMeasure_comap ?_
  rw [TemperedWienerPath.range_toTwoSided]
  exact ae_mem_temperedWienerSet

/-- Restricted Wiener shift dynamical system on `TemperedWienerPath`. -/
def temperedWienerShift (t : ℝ) (ω : TemperedWienerPath) : TemperedWienerPath :=
  ⟨wienerShift t ω.toTwoSided, wienerShift_mem_temperedWienerSet t ω.mem_temperedWienerSet'⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.temperedWienerShift`. -/
theorem temperedWienerShift_def (t : ℝ) (ω : TemperedWienerPath) :
    temperedWienerShift t ω =
      ⟨wienerShift t ω.toTwoSided,
        wienerShift_mem_temperedWienerSet t ω.mem_temperedWienerSet'⟩ := by rfl

/-- Pointwise evaluation of `temperedWienerShift t ω` at `s : ℝ`. -/
@[simp, grind =]
theorem temperedWienerShift_apply (t : ℝ) (ω : TemperedWienerPath) (s : ℝ) :
    temperedWienerShift t ω s = ω (s + t) - ω t := by rfl

/-- Shifting by `0` is the identity on `TemperedWienerPath`. -/
@[simp]
theorem temperedWienerShift_zero (ω : TemperedWienerPath) : temperedWienerShift 0 ω = ω := by
  ext s; simp

/-- Flow property of `temperedWienerShift`. -/
theorem temperedWienerShift_add (s t : ℝ) (ω : TemperedWienerPath) :
    temperedWienerShift (s + t) ω = temperedWienerShift t (temperedWienerShift s ω) := by
  ext u; exact DFunLike.congr_fun (wienerShift_add s t ω.toTwoSided) u

/-- Joint continuity of `(t, ω) ↦ temperedWienerShift t ω`. -/
@[continuity, fun_prop]
theorem continuous_temperedWienerShift_uncurry :
    Continuous (fun p : ℝ × TemperedWienerPath ↦ temperedWienerShift p.1 p.2) :=
  continuous_induced_rng.mpr
    (continuous_wienerShift_uncurry.comp
      (continuous_id.prodMap TemperedWienerPath.continuous_toTwoSided))

/-- Joint Borel measurability of `(t, ω) ↦ temperedWienerShift t ω`. -/
@[fun_prop]
theorem measurable_temperedWienerShift_uncurry :
    Measurable (fun p : ℝ × TemperedWienerPath ↦ temperedWienerShift p.1 p.2) :=
  continuous_temperedWienerShift_uncurry.measurable

/-- Borel measurability of `temperedWienerShift t` for each fixed `t : ℝ`. -/
@[fun_prop]
theorem measurable_temperedWienerShift (t : ℝ) : Measurable (temperedWienerShift t) :=
  measurable_temperedWienerShift_uncurry.comp (measurable_const.prodMk measurable_id)

/-- **Measure preservation on the tempered subspace**: for every `t : ℝ`, `temperedWienerShift t`
preserves `temperedWienerMeasure`. -/
theorem measurePreserving_temperedWienerShift (t : ℝ) :
    MeasurePreserving (temperedWienerShift t) temperedWienerMeasure temperedWienerMeasure where
  measurable := measurable_temperedWienerShift t
  map_eq := by
    let ι : TemperedWienerPath → TwoSidedWienerPath := TemperedWienerPath.toTwoSided
    rw [← TemperedWienerPath.measurableEmbedding_toTwoSided.map_injective.eq_iff]
    have hmap_val : temperedWienerMeasure.map ι = twoSidedWienerMeasure := by
      rw [temperedWienerMeasure_def, TemperedWienerPath.measurableEmbedding_toTwoSided.map_comap,
        TemperedWienerPath.range_toTwoSided]
      exact Measure.restrict_eq_self_of_ae_mem ae_mem_temperedWienerSet
    have hcomm : ι ∘ temperedWienerShift t = wienerShift t ∘ ι := rfl
    rw [Measure.map_map TemperedWienerPath.measurable_toTwoSided (measurable_temperedWienerShift t),
      hcomm, ← Measure.map_map (measurable_wienerShift t) TemperedWienerPath.measurable_toTwoSided,
      hmap_val, (measurePreserving_wienerShift t).map_eq]

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Sharpness witness: the linear path `t ↦ t` lies in `TwoSidedWienerPath` but is not in
`temperedWienerSet`. -/
theorem id_notMem_temperedWienerSet :
    (⟨ContinuousMap.id ℝ, ContinuousMap.id_apply 0⟩ : TwoSidedWienerPath) ∉
      temperedWienerSet := by
  rintro ⟨htop, -⟩
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
    have ht0 : t ≠ 0 := by linarith
    change (ContinuousMap.id ℝ t) / t = 1
    rw [ContinuousMap.id_apply, div_self ht0]
  have hconst : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst h1)

/-- Atomlessness witness at `0`: `twoSidedWienerMeasure` assigns mass `0` to `{0}`. -/
theorem twoSidedWienerMeasure_singleton_zero :
    twoSidedWienerMeasure {(0 : TwoSidedWienerPath)} = 0 := by
  have hsub : ({(0 : TwoSidedWienerPath)} : Set TwoSidedWienerPath) ⊆
      (fun ω : TwoSidedWienerPath ↦ ω 1) ⁻¹' {0} := by
    rintro ω rfl; simp
  have hle := measure_mono (μ := twoSidedWienerMeasure) hsub
  rw [← Measure.map_apply (measurable_twoSidedWienerPath_eval 1) (measurableSet_singleton 0)] at hle
  have hlaw := (isBrownianReal_pos_twoSidedWienerMeasure.hasLaw_eval 1).map_eq
  have hnull : gaussianReal 0 (1 : ℝ≥0) {0} = 0 := by
    have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
      nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have heval1 : (fun ω : TwoSidedWienerPath ↦ ω 1) =
      fun ω : TwoSidedWienerPath ↦ ω ((1 : ℝ≥0) : ℝ) := rfl
  rw [heval1, hlaw, hnull] at hle
  exact nonpos_iff_eq_zero.mp hle

end PaperLib.ProbabilityTheory
