module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

import PaperLib.MeasureTheory.VectorMeasure.Nikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Setwise Topology and Relative Compactness of Finite Measures

This module develops the setwise ($s$-) topology on finite nonnegative measures via
`MeasureTheory.SetwiseMeasure`, proves continuity of integration against bounded measurable
functions, establishes the Bogachev–Gänssler–Balder characterization of relative $s$-compactness
and sequential $s$-compactness on arbitrary measurable spaces, derives Gänssler's $L^1(\kappa)$
Radon–Nikodym weak compactness corollary, and provides non-vacuity and sharpness witnesses on `ℕ`.

## Main declarations

- **Setwise topology**: `MeasureTheory.SetwiseMeasure`, `MeasureTheory.toSetwiseMeasure`,
  `MeasureTheory.setwiseMeasureEquiv`, `MeasureTheory.SetwiseMeasure.instTopologicalSpace`,
  `MeasureTheory.SetwiseMeasure.instT2Space`,
  `MeasureTheory.SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto`,
  `MeasureTheory.SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real`,
  `MeasureTheory.SetwiseMeasure.tendsto_iff_forall_measurableSet_toMeasure_tendsto`,
  `MeasureTheory.SetwiseMeasure.continuous_eval`, `MeasureTheory.SetwiseMeasure.continuous_mass`,
  `MeasureTheory.SetwiseMeasure.continuous_integral_bounded_measurable`,
  `MeasureTheory.SetwiseMeasure.tendsto_integral_of_tendsto`,
  `MeasureTheory.SetwiseMeasure.tendsto_iff_forall_bounded_measurable_integral_tendsto`.
- **Nikodym completeness & Gänssler $L^1$ criterion**:
  `MeasureTheory.SetwiseMeasure.tendsto_uniform_of_antitone_iInter_empty`,
  `MeasureTheory.exists_tendsto_setwise_of_cauchySeq`, `MeasureTheory.rnDerivLp`,
  `MeasureTheory.uniformAbsContinuous_of_uniformDecay`,
  `MeasureTheory.uniformSetIntegral_rnDeriv_of_uniformDecay`,
  `MeasureTheory.uniformIntegrable_rnDeriv_of_massBdd_and_uniformDecay`,
  `MeasureTheory.isCompact_closure_toWeakSpace_rnDeriv_iff_uniformIntegrable`,
  `MeasureTheory.isCompact_closure_toWeakSpace_rnDeriv_iff_massBdd_and_uniformDecay`,
  `MeasureTheory.isCompact_closure_setwise_iff_isCompact_closure_toWeakSpace_rnDeriv`,
  `MeasureTheory.isCompact_closure_setwise_iff_uniformIntegrable_rnDeriv`.
- **Bogachev–Gänssler–Balder relative $s$-compactness**:
  `MeasureTheory.isCompact_closure_setwise_tfae`,
  `MeasureTheory.isCompact_closure_setwise_iff_seq_relCompact`,
  `MeasureTheory.isCompact_closure_setwise_iff_isSeqCompact_closure`,
  `MeasureTheory.isCompact_closure_setwise_iff_massBdd_and_uniformDecay`,
  `MeasureTheory.isCompact_closure_setwise_iff_massBdd_and_tendsto_iSup_ennreal`,
  `MeasureTheory.isCompact_closure_setwise_iff_massBdd_and_tendsto_iSup_real`,
  `MeasureTheory.isCompact_closure_setwise_iff_massBdd_and_uniformDisjointTail`,
  `MeasureTheory.seq_relCompact_setwise_iff_massBdd_and_uniformDecay`,
  `MeasureTheory.SetwiseMeasure.isCompact_closure_iff_massBdd_and_uniformDecay`.
- **Witnesses on $\mathbb{N}$**: `MeasureTheory.exists_isCompact_closure_setwise_dyadicDirac_nat`,
  `MeasureTheory.dirac_nat_massBdd_and_not_isCompact_closure_setwise`,
  `MeasureTheory.unbounded_diracZero_nat_uniformDecay_and_not_isCompact_closure_setwise`.

## References

* François Dufour, Tomás Prieto-Rumeau, *Absorbing Markov Decision Processes*, arXiv:2309.07059
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Topology Function

namespace MeasureTheory

/-! ### 1. `SetwiseMeasure` wrapper and basic algebraic API -/

section SetwiseMeasureWrapper

/-- Finite nonnegative measures on `α` equipped with the setwise ($s$-) topology. -/
@[ext]
structure SetwiseMeasure (α : Type*) [MeasurableSpace α] where
  /-- The underlying `FiniteMeasure α`. -/
  toFiniteMeasure : FiniteMeasure α

variable {α : Type*} [MeasurableSpace α]

/-- Embed a `FiniteMeasure α` into `SetwiseMeasure α`. -/
def toSetwiseMeasure (μ : FiniteMeasure α) : SetwiseMeasure α := ⟨μ⟩

/-- Definitional characterization of `MeasureTheory.toSetwiseMeasure`. -/
lemma toSetwiseMeasure_def (μ : FiniteMeasure α) : toSetwiseMeasure μ = ⟨μ⟩ := rfl

@[simp, grind =] lemma toFiniteMeasure_toSetwiseMeasure (μ : FiniteMeasure α) :
    (toSetwiseMeasure μ).toFiniteMeasure = μ := rfl

@[simp, grind =] lemma toSetwiseMeasure_toFiniteMeasure (μ : SetwiseMeasure α) :
    toSetwiseMeasure μ.toFiniteMeasure = μ := rfl

/-- `toSetwiseMeasure` is injective. -/
lemma toSetwiseMeasure_injective : Function.Injective (toSetwiseMeasure (α := α)) :=
  fun _ _ h ↦ congrArg SetwiseMeasure.toFiniteMeasure h

/-- Canonical bijection between `FiniteMeasure α` and `SetwiseMeasure α`. -/
def setwiseMeasureEquiv : FiniteMeasure α ≃ SetwiseMeasure α where
  toFun := toSetwiseMeasure
  invFun := SetwiseMeasure.toFiniteMeasure
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional description of `MeasureTheory.setwiseMeasureEquiv`. -/
lemma setwiseMeasureEquiv_def :
    (setwiseMeasureEquiv : FiniteMeasure α ≃ SetwiseMeasure α) =
      ⟨toSetwiseMeasure, SetwiseMeasure.toFiniteMeasure, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma setwiseMeasureEquiv_apply (μ : FiniteMeasure α) :
    setwiseMeasureEquiv μ = toSetwiseMeasure μ := rfl

@[simp, grind =] lemma setwiseMeasureEquiv_symm_apply (μ : SetwiseMeasure α) :
    setwiseMeasureEquiv.symm μ = μ.toFiniteMeasure := rfl

namespace SetwiseMeasure

/-- Coercion from `SetwiseMeasure α` to `Measure α`. -/
@[coe] def toMeasure (μ : SetwiseMeasure α) : Measure α := (μ.toFiniteMeasure : Measure α)

instance instCoe : Coe (SetwiseMeasure α) (Measure α) := ⟨toMeasure⟩

instance isFiniteMeasure (μ : SetwiseMeasure α) : IsFiniteMeasure (μ : Measure α) :=
  μ.toFiniteMeasure.isFiniteMeasure

/-- Definitional coercion from `SetwiseMeasure α` to `Measure α`. -/
lemma toMeasure_def (μ : SetwiseMeasure α) : (μ : Measure α) = (μ.toFiniteMeasure : Measure α) :=
  rfl

@[simp] lemma toMeasure_toSetwiseMeasure (μ : FiniteMeasure α) :
    ((toSetwiseMeasure μ : SetwiseMeasure α) : Measure α) = (μ : Measure α) := rfl

/-- Coercion `SetwiseMeasure α → Measure α` is injective. -/
lemma toMeasure_injective : Function.Injective ((↑) : SetwiseMeasure α → Measure α) :=
  fun _ _ h ↦ SetwiseMeasure.ext (FiniteMeasure.toMeasure_injective h)

@[macro_inline]
instance instFunLike : FunLike (SetwiseMeasure α) (Set α) ℝ≥0 where
  coe μ s := μ.toFiniteMeasure s
  coe_injective _ _ h := SetwiseMeasure.ext (DFunLike.coe_injective h)

/-- Definitional function coercion on `SetwiseMeasure α`. -/
lemma coeFn_def (μ : SetwiseMeasure α) : ⇑μ = ⇑μ.toFiniteMeasure := rfl

@[simp, grind =] lemma toSetwiseMeasure_apply (μ : FiniteMeasure α) (s : Set α) :
    (toSetwiseMeasure μ) s = μ s := rfl

@[simp, grind =] lemma toFiniteMeasure_apply (μ : SetwiseMeasure α) (s : Set α) :
    μ.toFiniteMeasure s = μ s := rfl

@[simp] lemma measureReal_eq_coe_coeFn (μ : SetwiseMeasure α) (s : Set α) :
    (μ : Measure α).real s = μ s := rfl

@[simp] lemma ennreal_coeFn_eq_coeFn_toMeasure (μ : SetwiseMeasure α) (s : Set α) :
    (μ s : ℝ≥0∞) = (μ : Measure α) s :=
  μ.toFiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure s

@[mono, gcongr] lemma apply_mono (μ : SetwiseMeasure α) {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) :
    μ s₁ ≤ μ s₂ :=
  μ.toFiniteMeasure.apply_mono h

/-- Two `SetwiseMeasure`s agree if they agree on all measurable sets. -/
lemma ext_of_forall_apply_eq {μ ν : SetwiseMeasure α}
    (h : ∀ s : Set α, MeasurableSet s → μ s = ν s) : μ = ν :=
  SetwiseMeasure.ext (FiniteMeasure.eq_of_forall_apply_eq μ.toFiniteMeasure ν.toFiniteMeasure h)

/-- Two `SetwiseMeasure`s agree if their underlying measures agree on all measurable sets. -/
lemma ext_of_forall_toMeasure_apply_eq {μ ν : SetwiseMeasure α}
    (h : ∀ s : Set α, MeasurableSet s → (μ : Measure α) s = (ν : Measure α) s) : μ = ν :=
  SetwiseMeasure.ext
    (FiniteMeasure.eq_of_forall_toMeasure_apply_eq μ.toFiniteMeasure ν.toFiniteMeasure h)

/-- The total mass `μ Set.univ` of a `SetwiseMeasure α`. -/
def mass (μ : SetwiseMeasure α) : ℝ≥0 := μ Set.univ

/-- Definitional formula for `SetwiseMeasure.mass`. -/
lemma mass_def (μ : SetwiseMeasure α) : μ.mass = μ Set.univ := rfl

@[simp] lemma apply_le_mass (μ : SetwiseMeasure α) (s : Set α) : μ s ≤ μ.mass :=
  μ.apply_mono (subset_univ s)

@[simp] lemma mass_toSetwiseMeasure (μ : FiniteMeasure α) :
    (toSetwiseMeasure μ).mass = μ.mass := rfl

@[simp] lemma mass_toFiniteMeasure (μ : SetwiseMeasure α) : μ.toFiniteMeasure.mass = μ.mass := rfl

@[simp] lemma ennreal_mass (μ : SetwiseMeasure α) : (μ.mass : ℝ≥0∞) = (μ : Measure α) Set.univ :=
  μ.ennreal_coeFn_eq_coeFn_toMeasure Set.univ

instance instZero : Zero (SetwiseMeasure α) where zero := ⟨0⟩

instance instInhabited : Inhabited (SetwiseMeasure α) := ⟨0⟩

instance : IsZeroApply (SetwiseMeasure α) where

@[simp] lemma zero_mass : (0 : SetwiseMeasure α).mass = 0 := rfl

@[simp] lemma mass_zero_iff (μ : SetwiseMeasure α) : μ.mass = 0 ↔ μ = 0 := by
  rw [← mass_toFiniteMeasure, FiniteMeasure.mass_zero_iff]
  exact ⟨fun h ↦ SetwiseMeasure.ext h, fun h ↦ congrArg toFiniteMeasure h⟩

instance instAdd : Add (SetwiseMeasure α) where
  add μ ν := ⟨μ.toFiniteMeasure + ν.toFiniteMeasure⟩

instance instSMul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] : SMul R (SetwiseMeasure α) where
  smul c μ := ⟨c • μ.toFiniteMeasure⟩

instance : IsAddApply (SetwiseMeasure α) where
  add_apply μ ν s := add_apply μ.toFiniteMeasure ν.toFiniteMeasure s

instance {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0] :
    IsSMulApply R (SetwiseMeasure α) where
  smul_apply μ c s := smul_apply μ.toFiniteMeasure c s

instance instAddCommMonoid : AddCommMonoid (SetwiseMeasure α) :=
  fast_instance% FunLike.addCommMonoid

instance instModule : Module ℝ≥0 (SetwiseMeasure α) := FunLike.module

@[simp] lemma toMeasure_zero : ((0 : SetwiseMeasure α) : Measure α) = 0 := rfl

@[simp] lemma toMeasure_add (μ ν : SetwiseMeasure α) :
    ((μ + ν : SetwiseMeasure α) : Measure α) = (μ : Measure α) + (ν : Measure α) := rfl

@[simp] lemma toMeasure_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : SetwiseMeasure α) :
    ((c • μ : SetwiseMeasure α) : Measure α) = c • (μ : Measure α) := rfl

@[simp] lemma toSetwiseMeasure_zero : toSetwiseMeasure (0 : FiniteMeasure α) = 0 := rfl

@[simp] lemma toSetwiseMeasure_add (μ ν : FiniteMeasure α) :
    toSetwiseMeasure (μ + ν) = toSetwiseMeasure μ + toSetwiseMeasure ν := rfl

@[simp] lemma toSetwiseMeasure_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : FiniteMeasure α) :
    toSetwiseMeasure (c • μ) = c • toSetwiseMeasure μ := rfl

@[simp] lemma toFiniteMeasure_zero : (0 : SetwiseMeasure α).toFiniteMeasure = 0 := rfl

@[simp] lemma toFiniteMeasure_add (μ ν : SetwiseMeasure α) :
    (μ + ν).toFiniteMeasure = μ.toFiniteMeasure + ν.toFiniteMeasure := rfl

@[simp] lemma toFiniteMeasure_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : SetwiseMeasure α) :
    (c • μ).toFiniteMeasure = c • μ.toFiniteMeasure := rfl

end SetwiseMeasure

end SetwiseMeasureWrapper

/-! ### 2. Setwise ($s$-) topology and continuity properties -/

namespace SetwiseMeasure

variable {α : Type*} [MeasurableSpace α]

/-- Evaluation of a `SetwiseMeasure` on the subtype of measurable sets, valued in `ℝ`. -/
def evalMeasurable (μ : SetwiseMeasure α) (B : {s : Set α // MeasurableSet s}) : ℝ :=
  (μ B.val : ℝ)

/-- Definitional formula for `SetwiseMeasure.evalMeasurable`. -/
lemma evalMeasurable_def (μ : SetwiseMeasure α) :
    μ.evalMeasurable = fun B : {s : Set α // MeasurableSet s} ↦ (μ B.val : ℝ) := rfl

@[simp]
lemma evalMeasurable_apply (μ : SetwiseMeasure α) (B : {s : Set α // MeasurableSet s}) :
    μ.evalMeasurable B = (μ B.val : ℝ) := rfl

/-- The setwise ($s$-) topology on `SetwiseMeasure α`, induced by `evalMeasurable`. -/
instance instTopologicalSpace : TopologicalSpace (SetwiseMeasure α) :=
  TopologicalSpace.induced SetwiseMeasure.evalMeasurable inferInstance

/-- `SetwiseMeasure.evalMeasurable` is topologically inducing for the setwise topology. -/
lemma isInducing_evalMeasurable : IsInducing (SetwiseMeasure.evalMeasurable (α := α)) := ⟨rfl⟩

/-- `SetwiseMeasure.evalMeasurable` is a topological embedding. -/
lemma isEmbedding_evalMeasurable : IsEmbedding (SetwiseMeasure.evalMeasurable (α := α)) where
  eq_induced := rfl
  injective μ ν h := ext_of_forall_apply_eq fun s hs ↦ NNReal.coe_injective <| by
    simpa [evalMeasurable] using congrFun h ⟨s, hs⟩

/-- The setwise ($s$-) topology on `SetwiseMeasure α` is Hausdorff on every measurable space. -/
instance instT2Space : T2Space (SetwiseMeasure α) := isEmbedding_evalMeasurable.t2Space

/-- Characterization of setwise convergence in terms of `ℝ`-valued evaluations on measurable
sets. -/
theorem tendsto_iff_forall_measurableSet_tendsto_real {γ : Type*} {F : Filter γ}
    {μs : γ → SetwiseMeasure α} {μ : SetwiseMeasure α} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ s : Set α, MeasurableSet s → Tendsto (fun i ↦ (μs i s : ℝ)) F (𝓝 (μ s : ℝ)) := by
  rw [isInducing_evalMeasurable.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h s hs ↦ h ⟨s, hs⟩, fun h B ↦ h B.val B.property⟩

/-- Characterization of setwise convergence in terms of `ℝ≥0`-valued evaluations on measurable
sets. -/
theorem tendsto_iff_forall_measurableSet_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → SetwiseMeasure α} {μ : SetwiseMeasure α} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ s : Set α, MeasurableSet s → Tendsto (fun i ↦ μs i s) F (𝓝 (μ s)) := by
  rw [tendsto_iff_forall_measurableSet_tendsto_real]
  exact forall₂_congr fun s _ ↦ NNReal.tendsto_coe (m := fun i ↦ μs i s)

/-- Characterization of setwise convergence in terms of `ℝ≥0∞`-valued measure evaluations on
measurable sets. -/
theorem tendsto_iff_forall_measurableSet_toMeasure_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → SetwiseMeasure α} {μ : SetwiseMeasure α} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ s : Set α, MeasurableSet s →
        Tendsto (fun i ↦ (μs i : Measure α) s) F (𝓝 ((μ : Measure α) s)) := by
  rw [tendsto_iff_forall_measurableSet_tendsto]
  refine forall₂_congr fun s _ ↦ ?_
  simp_rw [← ennreal_coeFn_eq_coeFn_toMeasure]
  exact (ENNReal.tendsto_coe (m := fun i ↦ μs i s)).symm

/-- Evaluation on any fixed measurable set is continuous for the setwise topology (`ℝ≥0` form). -/
@[fun_prop]
theorem continuous_eval {s : Set α} (hs : MeasurableSet s) :
    Continuous fun μ : SetwiseMeasure α ↦ μ s :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_forall_measurableSet_tendsto.1 continuous_id.continuousAt s hs

/-- Evaluation on any fixed measurable set is continuous for the setwise topology (`ℝ` form). -/
@[fun_prop]
theorem continuous_eval_real {s : Set α} (hs : MeasurableSet s) :
    Continuous fun μ : SetwiseMeasure α ↦ (μ s : ℝ) :=
  NNReal.continuous_coe.comp (continuous_eval hs)

/-- Evaluation on any fixed measurable set is continuous for the setwise topology (`ℝ≥0∞` form). -/
@[fun_prop]
theorem continuous_eval_toMeasure {s : Set α} (hs : MeasurableSet s) :
    Continuous fun μ : SetwiseMeasure α ↦ (μ : Measure α) s := by
  simpa only [← ennreal_coeFn_eq_coeFn_toMeasure, Function.comp_def] using
    ENNReal.continuous_coe.comp (continuous_eval hs)

/-- Total mass is continuous on `SetwiseMeasure α` (`ℝ≥0` form). -/
@[fun_prop]
theorem continuous_mass : Continuous fun μ : SetwiseMeasure α ↦ μ.mass :=
  continuous_eval MeasurableSet.univ

/-- Total mass is continuous on `SetwiseMeasure α` (`ℝ` form). -/
@[fun_prop]
theorem continuous_mass_real : Continuous fun μ : SetwiseMeasure α ↦ (μ.mass : ℝ) :=
  NNReal.continuous_coe.comp continuous_mass

instance instContinuousAdd : ContinuousAdd (SetwiseMeasure α) where
  continuous_add := continuous_iff_continuousAt.2 fun p ↦ by
    rw [ContinuousAt, tendsto_iff_forall_measurableSet_tendsto]
    intro s hs
    have h1 : Tendsto (fun q : SetwiseMeasure α × SetwiseMeasure α ↦ q.1 s) (𝓝 p) (𝓝 (p.1 s)) :=
      ((continuous_eval hs).comp continuous_fst).continuousAt.tendsto
    have h2 : Tendsto (fun q : SetwiseMeasure α × SetwiseMeasure α ↦ q.2 s) (𝓝 p) (𝓝 (p.2 s)) :=
      ((continuous_eval hs).comp continuous_snd).continuousAt.tendsto
    simpa [add_apply] using h1.add h2

instance instContinuousSMul : ContinuousSMul ℝ≥0 (SetwiseMeasure α) where
  continuous_smul := continuous_iff_continuousAt.2 fun p ↦ by
    rw [ContinuousAt, tendsto_iff_forall_measurableSet_tendsto]
    intro s hs
    have h1 : Tendsto (fun q : ℝ≥0 × SetwiseMeasure α ↦ q.1) (𝓝 p) (𝓝 p.1) :=
      continuous_fst.continuousAt.tendsto
    have h2 : Tendsto (fun q : ℝ≥0 × SetwiseMeasure α ↦ q.2 s) (𝓝 p) (𝓝 (p.2 s)) :=
      ((continuous_eval hs).comp continuous_snd).continuousAt.tendsto
    simpa [smul_apply] using h1.mul h2

/-- Integration against any bounded measurable real function is continuous in the setwise
topology. -/
theorem continuous_integral_bounded_measurable {f : α → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Continuous fun μ : SetwiseMeasure α ↦ ∫ x, f x ∂(μ : Measure α) := by
  classical
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := hb
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hfC (x : α) : f x ∈ Metric.closedBall (0 : ℝ) C := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (hC₀ x).trans (le_max_left _ _)
  let M : ℝ := (μ₀.mass : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let U : Set (SetwiseMeasure α) := {μ | (μ.mass : ℝ) < M}
  have hU_nhds : U ∈ 𝓝 μ₀ := (isOpen_lt continuous_mass_real continuous_const).mem_nhds
    (lt_add_one (μ₀.mass : ℝ))
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) C := Metric.mem_closedBall_self hC_nonneg
  have hunif := SimpleFunc.tendstoUniformly_approxOn hf h0_mem
    (isCompact_closedBall (0 : ℝ) C).totallyBounded fun x ↦ subset_closure (hfC x)
  let η : ℝ := ε / (3 * M)
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif η hη_pos)
  let g : SimpleFunc α ℝ := SimpleFunc.approxOn f hf (Metric.closedBall 0 C) 0 h0_mem N
  have hfg (x : α) : |f x - g x| ≤ η := by
    simpa only [g, Real.dist_eq, abs_sub_comm] using (hN N le_rfl x).le
  have hg_cont : Continuous fun μ : SetwiseMeasure α ↦ ∫ x, g x ∂(μ : Measure α) := by
    have heq (μ : SetwiseMeasure α) :
        ∫ x, g x ∂(μ : Measure α) = ∑ c ∈ g.range, (μ (g ⁻¹' {c}) : ℝ) * c := by
      rw [SimpleFunc.integral_eq_sum g g.integrable_of_isFiniteMeasure]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [smul_eq_mul]
    simp_rw [heq]
    induction g.range using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_eval_real (g.measurableSet_fiber a)).mul continuous_const).add ih
  have hV_nhds : {μ : SetwiseMeasure α | |∫ x, g x ∂(μ : Measure α) -
      ∫ x, g x ∂(μ₀ : Measure α)| < ε / 3} ∈ 𝓝 μ₀ :=
    Metric.tendsto_nhds.1 hg_cont.continuousAt (ε / 3) (by positivity)
  have h_err (μ : SetwiseMeasure α) (hμU : μ ∈ U) :
      |∫ x, f x ∂(μ : Measure α) - ∫ x, g x ∂(μ : Measure α)| ≤ ε / 3 := by
    have hf_int : Integrable f (μ : Measure α) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs (f x)).symm ▸ (hC₀ x).trans (le_max_left C₀ 0))
    rw [← integral_sub hf_int g.integrable_of_isFiniteMeasure, ← Real.norm_eq_abs]
    calc ‖∫ x, (f x - g x) ∂(μ : Measure α)‖
        ≤ η * (μ : Measure α).real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact hfg x)
      _ = η * (μ.mass : ℝ) := by rw [measureReal_eq_coe_coeFn, mass_def]
      _ ≤ η * M := mul_le_mul_of_nonneg_left (le_of_lt hμU) hη_pos.le
      _ = ε / 3 := by dsimp only [η]; field_simp
  refine Filter.mem_of_superset (Filter.inter_mem hU_nhds hV_nhds) fun μ ⟨hμU, hμV⟩ ↦ ?_
  have h1 := h_err μ hμU
  have h0 := h_err μ₀ (lt_add_one (μ₀.mass : ℝ))
  have h2 : |∫ x, g x ∂(μ : Measure α) - ∫ x, g x ∂(μ₀ : Measure α)| < ε / 3 := hμV
  change dist (∫ x, f x ∂(μ : Measure α)) (∫ x, f x ∂(μ₀ : Measure α)) < ε
  have hsplit : ∫ x, f x ∂(μ : Measure α) - ∫ x, f x ∂(μ₀ : Measure α) =
      (∫ x, f x ∂(μ : Measure α) - ∫ x, g x ∂(μ : Measure α)) +
      (∫ x, g x ∂(μ : Measure α) - ∫ x, g x ∂(μ₀ : Measure α)) -
      (∫ x, f x ∂(μ₀ : Measure α) - ∫ x, g x ∂(μ₀ : Measure α)) := by ring
  rw [Real.dist_eq, hsplit]
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_sub _ _).trans (add_le_add (abs_add_le a b) le_rfl)
  linarith [htri (∫ x, f x ∂(μ : Measure α) - ∫ x, g x ∂(μ : Measure α))
    (∫ x, g x ∂(μ : Measure α) - ∫ x, g x ∂(μ₀ : Measure α))
    (∫ x, f x ∂(μ₀ : Measure α) - ∫ x, g x ∂(μ₀ : Measure α))]

/-- Setwise convergence implies convergence of integrals of bounded measurable real functions. -/
theorem tendsto_integral_of_tendsto {γ : Type*} {F : Filter γ} {μs : γ → SetwiseMeasure α}
    {μ : SetwiseMeasure α} (h : Tendsto μs F (𝓝 μ)) {f : α → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure α)) F (𝓝 (∫ x, f x ∂(μ : Measure α))) :=
  ((continuous_integral_bounded_measurable hf hb).tendsto μ).comp h

/-- Setwise convergence is equivalent to convergence of integrals against all bounded measurable
real-valued functions. -/
theorem tendsto_iff_forall_bounded_measurable_integral_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → SetwiseMeasure α} {μ : SetwiseMeasure α} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : α → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure α)) F (𝓝 (∫ x, f x ∂(μ : Measure α))) := by
  refine ⟨fun h f hf hb ↦ tendsto_integral_of_tendsto h hf hb, fun h ↦ ?_⟩
  rw [tendsto_iff_forall_measurableSet_tendsto_real]
  intro s hs
  have hf_meas : Measurable (s.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hs
  have hf_bdd : ∃ C : ℝ, ∀ x, |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ C :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
  have heq (ν : SetwiseMeasure α) :
      ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν : Measure α) = (ν s : ℝ) := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_eq_coe_coeFn]
  simpa [heq] using h (s.indicator fun _ ↦ (1 : ℝ)) hf_meas hf_bdd

end SetwiseMeasure

/-! ### 3. Setwise Cauchy sequences and uniform decay (Bogachev–Nikodym) -/

section SetwiseCompleteness

variable {α : Type*} [MeasurableSpace α]

/-- Construct a `FiniteMeasure α` from a nonnegative, finitely additive set function on measurable
sets vanishing along decreasing sequences with empty intersection. -/
private noncomputable def finiteMeasureOfFinitelyAdditive
    (g : {s : Set α // MeasurableSet s} → ℝ) (hg_nonneg : ∀ B, 0 ≤ g B)
    (hg_empty : g ⟨∅, MeasurableSet.empty⟩ = 0)
    (hg_union : ∀ {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B),
      Disjoint A B → g ⟨A ∪ B, hA.union hB⟩ = g ⟨A, hA⟩ + g ⟨B, hB⟩)
    (hg_decay : ∀ (Γ : ℕ → Set α), Antitone Γ → (hΓm : ∀ k, MeasurableSet (Γ k)) →
      (⋂ k, Γ k) = ∅ → Tendsto (fun k ↦ g ⟨Γ k, hΓm k⟩) atTop (𝓝 0)) :
    {ν : FiniteMeasure α // ∀ B, (ν B.val : ℝ) = g B} := by
  have hg_sum_range (f : ℕ → Set α) (hf_meas : ∀ k, MeasurableSet (f k))
      (hf_disj : Pairwise (Disjoint on f)) (n : ℕ) :
      ∑ k ∈ Finset.range n, g ⟨f k, hf_meas k⟩ =
        g ⟨⋃ k ∈ Finset.range n, f k, Finset.measurableSet_biUnion _ fun k _ ↦ hf_meas k⟩ := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Finset.notMem_empty, iUnion_false,
        iUnion_empty]
      exact hg_empty.symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h_disj : Disjoint (⋃ k ∈ Finset.range n, f k) (f n) :=
        disjoint_iUnion₂_left.2 fun k hk ↦ hf_disj (Finset.mem_range.1 hk).ne
      have h_eq : (⋃ k ∈ Finset.range (n + 1), f k) = (⋃ k ∈ Finset.range n, f k) ∪ f n := by
        ext x; simp only [mem_iUnion, Finset.mem_range, mem_union, exists_prop]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
          (fun h ↦ Or.inl ⟨i, h, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
          fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hx⟩)
            (fun hx ↦ ⟨n, Nat.lt_succ_self n, hx⟩)⟩
      rw [← hg_union (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf_meas k)
        (hf_meas n) h_disj]
      congr 1; exact Subtype.ext h_eq.symm
  have hg_hasSum (f : ℕ → Set α) (hf_meas : ∀ k, MeasurableSet (f k))
      (hf_disj : Pairwise (Disjoint on f)) :
      HasSum (fun k ↦ g ⟨f k, hf_meas k⟩) (g ⟨⋃ k, f k, .iUnion hf_meas⟩) := by
    let U : Set α := ⋃ k, f k
    have hU : MeasurableSet U := .iUnion hf_meas
    let Γ : ℕ → Set α := fun n ↦ U \ ⋃ k ∈ Finset.range n, f k
    have hΓm (n : ℕ) : MeasurableSet (Γ n) :=
      hU.diff (Finset.measurableSet_biUnion _ fun k _ ↦ hf_meas k)
    have hΓa : Antitone Γ := fun m n hmn ↦
      sdiff_le_sdiff_left (biUnion_subset_biUnion_left (Finset.range_mono hmn))
    have hΓe : (⋂ n, Γ n) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have hx0 := mem_iInter.1 hx 0
      simp only [Γ, Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
        sdiff_empty, U, mem_iUnion] at hx0
      obtain ⟨k, hxk⟩ := hx0
      exact (mem_iInter.1 hx (k + 1)).2 (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k)) hxk)
    have h_diff (n : ℕ) :
        ∑ k ∈ Finset.range n, g ⟨f k, hf_meas k⟩ = g ⟨U, hU⟩ - g ⟨Γ n, hΓm n⟩ := by
      have h_eq : U = (⋃ k ∈ Finset.range n, f k) ∪ Γ n := by
        ext x; simp only [Γ, U, mem_union, Set.mem_sdiff, mem_iUnion, Finset.mem_range]; tauto
      have h_u := hg_union (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf_meas k)
        (hΓm n) disjoint_sdiff_self_right
      have h_g : g ⟨U, hU⟩ = g ⟨(⋃ k ∈ Finset.range n, f k) ∪ Γ n,
          (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf_meas k).union (hΓm n)⟩ := by
        congr 1; exact Subtype.ext h_eq
      rw [h_g, h_u, hg_sum_range f hf_meas hf_disj n]; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hg_nonneg ⟨f k, hf_meas k⟩)]
    simp_rw [h_diff]
    simpa only [sub_zero] using tendsto_const_nhds.sub (hg_decay Γ hΓa hΓm hΓe)
  let m : ∀ s : Set α, MeasurableSet s → ℝ≥0∞ := fun s hs ↦ ENNReal.ofReal (g ⟨s, hs⟩)
  have hmU : ∀ (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i)), Pairwise (Disjoint on f) →
      m (⋃ i, f i) (.iUnion hf) = ∑' i, m (f i) (hf i) := fun f hf hfd ↦ by
    have hs := hg_hasSum f hf hfd
    simpa [m, hs.tsum_eq] using
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg ⟨f k, hf k⟩) hs.summable
  let ν₀ : Measure α :=
    Measure.ofMeasurable m (by simp only [m, hg_empty, ENNReal.ofReal_zero]) hmU
  have hν₀_apply (B : {s : Set α // MeasurableSet s}) : ν₀ B.val = ENNReal.ofReal (g B) :=
    Measure.ofMeasurable_apply B.val B.property
  refine ⟨⟨ν₀, ⟨by rw [hν₀_apply ⟨Set.univ, MeasurableSet.univ⟩]; exact ENNReal.ofReal_lt_top⟩⟩,
    fun B ↦ ?_⟩
  change (ν₀ B.val).toReal = g B
  rw [hν₀_apply B, ENNReal.toReal_ofReal (hg_nonneg B)]

/-- **Nikodym–Bogachev uniform sequential continuity**: if `(μ n)` is setwise Cauchy, then
`((μ n).mass)` is uniformly bounded and `(μ n)` decays uniformly along every decreasing sequence
of measurable sets with empty intersection. -/
theorem SetwiseMeasure.tendsto_uniform_of_antitone_iInter_empty {μ : ℕ → FiniteMeasure α}
    (h_cauchy : ∀ s : Set α, MeasurableSet s → CauchySeq (fun n ↦ (μ n s : ℝ))) :
    (∃ M : ℝ≥0, ∀ n : ℕ, (μ n).mass ≤ M) ∧
      ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, (μ n (Γ k) : ℝ) < ε := by
  have hM : ∃ M : ℝ≥0, ∀ n : ℕ, (μ n).mass ≤ M := by
    obtain ⟨C, hC⟩ := (h_cauchy Set.univ MeasurableSet.univ).isBounded_range.bddAbove
    refine ⟨C.toNNReal, fun n ↦ ?_⟩
    rw [← NNReal.coe_le_coe]
    exact (hC ⟨n, rfl⟩).trans (Real.le_coe_toNNReal C)
  refine ⟨hM, fun Γ hΓ_anti hΓ_meas hΓ_empty ε hε ↦ ?_⟩
  let v : ℕ → SignedMeasure α := fun n ↦ (μ n : Measure α).toSignedMeasure
  have hv_cauchy (s : Set α) (hs : MeasurableSet s) : CauchySeq (fun n ↦ v n s) := by
    simpa [v, Measure.toSignedMeasure_apply_measurable hs] using h_cauchy s hs
  obtain ⟨K, hK⟩ := VectorMeasure.tendsto_uniform_of_antitone_iInter_empty
    hv_cauchy hΓ_anti hΓ_meas hΓ_empty hε
  refine ⟨K, fun k hk n ↦ ?_⟩
  have hnorm : ‖v n (Γ k)‖ = (μ n (Γ k) : ℝ) := by
    simp [v, Measure.toSignedMeasure_apply_measurable (hΓ_meas k)]
  exact hnorm ▸ hK k hk n

/-- **Sequential completeness of `SetwiseMeasure α`** (Bogachev–Nikodym): every sequence of finite
measures that is setwise Cauchy on all measurable sets converges in `SetwiseMeasure α` to a finite
measure. -/
theorem exists_tendsto_setwise_of_cauchySeq {μ : ℕ → FiniteMeasure α}
    (h_cauchy : ∀ s : Set α, MeasurableSet s → CauchySeq (fun n ↦ (μ n s : ℝ))) :
    ∃ ν : FiniteMeasure α,
      Tendsto (fun n ↦ toSetwiseMeasure (μ n)) atTop (𝓝 (toSetwiseMeasure ν)) := by
  have h_lim (B : {s : Set α // MeasurableSet s}) :
      ∃ l : ℝ, Tendsto (fun n ↦ (μ n B.val : ℝ)) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (h_cauchy B.val B.property)
  let g : {s : Set α // MeasurableSet s} → ℝ := fun B ↦ limUnder atTop (fun n ↦ (μ n B.val : ℝ))
  have hg_tend (B : {s : Set α // MeasurableSet s}) :
      Tendsto (fun n ↦ (μ n B.val : ℝ)) atTop (𝓝 (g B)) :=
    tendsto_nhds_limUnder (h_lim B)
  have hg_nonneg (B : {s : Set α // MeasurableSet s}) : 0 ≤ g B :=
    ge_of_tendsto (hg_tend B) (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
  have hg_empty : g ⟨∅, MeasurableSet.empty⟩ = 0 := by
    have h0 : Tendsto (fun n ↦ (μ n ∅ : ℝ)) atTop (𝓝 0) := by
      simp [FiniteMeasure.coeFn_def]
    exact tendsto_nhds_unique (hg_tend ⟨∅, MeasurableSet.empty⟩) h0
  have hg_union {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
      g ⟨A ∪ B, hA.union hB⟩ = g ⟨A, hA⟩ + g ⟨B, hB⟩ := by
    have h_add : Tendsto (fun n ↦ (μ n (A ∪ B) : ℝ)) atTop (𝓝 (g ⟨A, hA⟩ + g ⟨B, hB⟩)) := by
      have h_eq (n : ℕ) : (μ n (A ∪ B) : ℝ) = (μ n A : ℝ) + (μ n B : ℝ) := by
        simp only [← FiniteMeasure.measureReal_eq_coe_coeFn]
        exact measureReal_union hAB hB
      simp_rw [h_eq]
      exact (hg_tend ⟨A, hA⟩).add (hg_tend ⟨B, hB⟩)
    exact tendsto_nhds_unique (hg_tend ⟨A ∪ B, hA.union hB⟩) h_add
  have hg_decay (Γ : ℕ → Set α) (hΓa : Antitone Γ) (hΓm : ∀ k, MeasurableSet (Γ k))
      (hΓe : (⋂ k, Γ k) = ∅) :
      Tendsto (fun k ↦ g ⟨Γ k, hΓm k⟩) atTop (𝓝 0) := by
    obtain ⟨-, hdec⟩ := SetwiseMeasure.tendsto_uniform_of_antitone_iInter_empty h_cauchy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hdec Γ hΓa hΓm hΓe (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg _)]
    have hle : g ⟨Γ k, hΓm k⟩ ≤ ε / 2 :=
      le_of_tendsto (hg_tend ⟨Γ k, hΓm k⟩) (Eventually.of_forall fun n ↦ (hK k hk n).le)
    exact hle.trans_lt (half_lt_self hε)
  obtain ⟨ν, hν⟩ := finiteMeasureOfFinitelyAdditive g hg_nonneg hg_empty hg_union hg_decay
  refine ⟨ν, SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real.2 fun s hs ↦ ?_⟩
  simpa [hν ⟨s, hs⟩] using hg_tend ⟨s, hs⟩

end SetwiseCompleteness

/-! ### 4. Uniform absolute continuity and Gänssler's $L^1$ criterion -/

section UniformAbsoluteContinuityAndGaenssler

variable {α : Type*} [MeasurableSpace α]

/-- The $L^1(\kappa)$ class of the Radon–Nikodym density $\frac{d\mu}{d\kappa}$ of a finite
measure $\mu$. -/
noncomputable def rnDerivLp (κ : Measure α) (μ : FiniteMeasure α) : Lp ℝ 1 κ :=
  (memLp_one_iff_integrable.2
    (integrableOn_univ.1 (Measure.integrableOn_toReal_rnDeriv (μ := (μ : Measure α)) (ν := κ)
      (measure_ne_top (μ : Measure α) Set.univ)))).toLp
    (fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal)

/-- Almost-everywhere representative of `MeasureTheory.rnDerivLp`. -/
lemma rnDerivLp_coeFn (κ : Measure α) (μ : FiniteMeasure α) :
    (rnDerivLp κ μ : α → ℝ) =ᵐ[κ] fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal :=
  MemLp.coeFn_toLp _

/-- Set integral of `MeasureTheory.rnDerivLp κ μ` against a dominating $\sigma$-finite measure
$\kappa$ equals `(μ s : ℝ)`. -/
lemma setIntegral_rnDerivLp {κ : Measure α} [SigmaFinite κ] {μ : FiniteMeasure α}
    (hμκ : (μ : Measure α) ≪ κ) {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, (rnDerivLp κ μ : α → ℝ) x ∂κ = (μ s : ℝ) := by
  rw [integral_congr_ae (ae_restrict_of_ae (rnDerivLp_coeFn κ μ)),
    Measure.setIntegral_toReal_rnDeriv' hμκ hs, FiniteMeasure.measureReal_eq_coe_coeFn]

/-- Norm in $L^1(\kappa)$ of `MeasureTheory.rnDerivLp κ μ` when $\mu \ll \kappa$ and $\kappa$
is $\sigma$-finite equals `(μ.mass : ℝ)`. -/
lemma norm_rnDerivLp {κ : Measure α} [SigmaFinite κ] {μ : FiniteMeasure α}
    (hμκ : (μ : Measure α) ≪ κ) :
    ‖rnDerivLp κ μ‖ = (μ.mass : ℝ) := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hpos : (fun x ↦ ‖(rnDerivLp κ μ : α → ℝ) x‖) =ᵐ[κ]
      fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal :=
    (rnDerivLp_coeFn κ μ).mono fun x hx ↦ by
      dsimp only
      rw [hx, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  rw [integral_congr_ae hpos, Measure.integral_toReal_rnDeriv hμκ]
  rfl

/-- **Uniform absolute continuity from uniform decay**: if every `μ ∈ S` satisfies `μ ≪ κ` and
`S` decays uniformly along `Γ k ↓ ∅`, then `S` is uniformly `κ`-absolutely continuous. -/
theorem uniformAbsContinuous_of_uniformDecay {S : Set (FiniteMeasure α)} {κ : Measure α}
    (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ)
    (h_decay : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ μ ∈ S, ∀ s : Set α, MeasurableSet s →
      κ s ≤ ENNReal.ofReal δ → (μ s : ℝ) ≤ ε := by
  intro ε hε
  by_contra! hbad
  have hstep (k : ℕ) : ∃ μ ∈ S, ∃ B : Set α, MeasurableSet B ∧
      κ B ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∧ ε < (μ B : ℝ) := by
    obtain ⟨μ, hμS, B, hBm, hκB, hμB⟩ := hbad ((2⁻¹ : ℝ) ^ (k + 1)) (by positivity)
    refine ⟨μ, hμS, B, hBm, hκB.trans_eq ?_, hμB⟩
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  choose μ hμS B hBm hκB hμB using hstep
  let T : ℕ → Set α := fun n ↦ ⋃ k ≥ n, B k
  let N : Set α := ⋂ m : ℕ, T m
  let Γ' : ℕ → Set α := fun n ↦ T n \ N
  have hTm (n : ℕ) : MeasurableSet (T n) := .iUnion fun k ↦ .iUnion fun _ ↦ hBm k
  have hNm : MeasurableSet N := .iInter hTm
  have hΓ'm (n : ℕ) : MeasurableSet (Γ' n) := (hTm n).diff hNm
  have hT_anti : Antitone T := fun m n hmn x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨k, hmn.trans hk, hxk⟩
  have hΓ'_anti : Antitone Γ' := fun m n hmn ↦ sdiff_le_sdiff_right (hT_anti hmn)
  have hΓ'_empty : (⋂ n, Γ' n) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    (mem_iInter.1 hx 0).2 (mem_iInter.2 fun n ↦ (mem_iInter.1 hx n).1)
  have hκN : κ N = 0 := by
    have hT_le (n : ℕ) : κ (T n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      have h_eq : T n = ⋃ k : ℕ, B (n + k) := by
        ext x; simp only [T, mem_iUnion, exists_prop]
        refine ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k - n, ?_⟩, fun ⟨k, hxk⟩ ↦ ⟨n + k, Nat.le_add_right _ _, hxk⟩⟩
        rwa [Nat.add_sub_cancel' hk]
      rw [h_eq]
      calc κ (⋃ k : ℕ, B (n + k))
          ≤ ∑' k : ℕ, κ (B (n + k)) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + k + 1) := tsum_le_tsum (fun k ↦ hκB (n + k))
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by rw [← pow_add]; congr 1; omega
        _ = (2⁻¹ : ℝ≥0∞) ^ n := by
            rw [ENNReal.tsum_geometric_two, pow_succ, mul_assoc,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have h_tend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto h_tend (Eventually.of_forall fun n ↦
      (measure_mono (iInter_subset T n)).trans (hT_le n)))
  have hμ_ge (n : ℕ) : ε < (μ n (Γ' n) : ℝ) := by
    classical
    have hμN : μ n N = 0 :=
      (FiniteMeasure.null_iff_toMeasure_null (μ n) N).2 (h_ac (μ n) (hμS n) hκN)
    have hsub : B n ⊆ Γ' n ∪ N := fun x hx ↦
      if hxN : x ∈ N then Or.inr hxN else Or.inl ⟨mem_iUnion₂.2 ⟨n, le_rfl, hx⟩, hxN⟩
    have hle : μ n (B n) ≤ μ n (Γ' n) := by
      calc μ n (B n) ≤ μ n (Γ' n ∪ N) := (μ n).apply_mono hsub
        _ ≤ μ n (Γ' n) + μ n N := (μ n).apply_union_le
        _ = μ n (Γ' n) := by rw [hμN, add_zero]
    exact (hμB n).trans_le (NNReal.coe_le_coe.2 hle)
  obtain ⟨K, hK⟩ := h_decay Γ' hΓ'_anti hΓ'm hΓ'_empty ε hε
  exact (hK K le_rfl (μ K) (hμS K)).not_ge (hμ_ge K).le

/-- Set-integral Radon–Nikodym form of uniform absolute continuity. -/
theorem uniformSetIntegral_rnDeriv_of_uniformDecay {S : Set (FiniteMeasure α)} {κ : Measure α}
    [SigmaFinite κ] (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ)
    (h_decay : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ μ ∈ S, ∀ s : Set α, MeasurableSet s →
      κ s ≤ ENNReal.ofReal δ → ∫ x in s, ((μ : Measure α).rnDeriv κ x).toReal ∂κ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_le⟩ := uniformAbsContinuous_of_uniformDecay h_ac h_decay ε hε
  refine ⟨δ, hδ, fun μ hμS s hs hκs ↦ ?_⟩
  rw [Measure.setIntegral_toReal_rnDeriv' (h_ac μ hμS) hs, FiniteMeasure.measureReal_eq_coe_coeFn]
  exact hδ_le μ hμS s hs hκs

/-- **Gänssler's Corollary 2.7 (uniform integrability of Radon–Nikodym densities)**:
if `S` is mass-bounded, decays uniformly along `Γ k ↓ ∅`, and every `μ ∈ S` is dominated by a
$\sigma$-finite measure `κ`, then the Radon–Nikodym densities `((μ : Measure α).rnDeriv κ ·).toReal`
are uniformly integrable in $L^1(\kappa)$. -/
theorem uniformIntegrable_rnDeriv_of_massBdd_and_uniformDecay {S : Set (FiniteMeasure α)}
    {κ : Measure α} [SigmaFinite κ] (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ)
    (hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M)
    (h_decay : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) :
    UniformIntegrable (fun μ : S ↦ fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal) 1 κ := by
  obtain ⟨M, hM_le⟩ := hM
  refine ⟨?_, (iSup_le fun μ ↦ ?_).trans_lt (ENNReal.coe_lt_top (r := M))⟩
  · rw [unifIntegrable_iff']
    intro ε hε
    obtain ⟨ε', hε'pos, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | hεtop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεtop, (ENNReal.ofReal_toReal hεtop).le⟩
    obtain ⟨δ, hδpos, hδ⟩ := uniformAbsContinuous_of_uniformDecay h_ac h_decay ε' hε'pos
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδpos, fun μ s hs hκs ↦ ?_⟩
    have hμ_int : Integrable (fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal) (κ.restrict s) :=
      Measure.integrableOn_toReal_rnDeriv (μ := (μ.val : Measure α)) (ν := κ) (measure_ne_top _ _)
    rw [eLpNorm_one_eq_lintegral_eNorm hμ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hμ_int]
    have h_ae : (fun x ↦ ‖((μ.val : Measure α).rnDeriv κ x).toReal‖) =ᵐ[κ.restrict s]
        fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal :=
      Eventually.of_forall fun _ ↦ Real.norm_of_nonneg ENNReal.toReal_nonneg
    rw [integral_congr_ae h_ae, Measure.setIntegral_toReal_rnDeriv' (h_ac μ.val μ.property) hs,
      FiniteMeasure.measureReal_eq_coe_coeFn]
    exact (ENNReal.ofReal_le_ofReal (hδ μ.val μ.property s hs hκs)).trans hε'
  · have hμ_int : Integrable (fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal) κ :=
      integrableOn_univ.1
        (Measure.integrableOn_toReal_rnDeriv (μ := (μ.val : Measure α)) (ν :=
            κ) (measure_ne_top _ _))
    rw [eLpNorm_one_eq_lintegral_eNorm hμ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hμ_int]
    have h_ae : (fun x ↦ ‖((μ.val : Measure α).rnDeriv κ x).toReal‖) =ᵐ[κ]
        fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal :=
      Eventually.of_forall fun _ ↦ Real.norm_of_nonneg ENNReal.toReal_nonneg
    rw [integral_congr_ae h_ae, Measure.integral_toReal_rnDeriv (h_ac μ.val μ.property),
      FiniteMeasure.measureReal_eq_coe_coeFn, ← FiniteMeasure.mass]
    exact (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 (hM_le μ.val μ.property))).trans_eq
      ENNReal.ofReal_coe_nnreal

/-- Equivalence between uniform integrability of the pointwise Radon–Nikodym densities
indexed by `S` and weak relative compactness of `rnDerivLp κ '' S` in `Lp ℝ 1 κ`. -/
theorem isCompact_closure_toWeakSpace_rnDeriv_iff_uniformIntegrable
    {S : Set (FiniteMeasure α)} {κ : Measure α} [IsFiniteMeasure κ] :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 κ) '' (rnDerivLp κ '' S))) ↔
      UniformIntegrable (fun μ : S ↦ fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal) 1 κ := by
  rw [Lp.isCompact_closure_toWeakSpace_iff_uniformIntegrable]
  have h_eLp_eq (μ : FiniteMeasure α) (s : Set α) :
      eLpNorm (rnDerivLp κ μ : α → ℝ) 1 (κ.restrict s) =
        eLpNorm (fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal) 1 (κ.restrict s) :=
    eLpNorm_congr_ae ((rnDerivLp_coeFn κ μ).filter_mono ae_restrict_le)
  have h_eLp_univ (μ : FiniteMeasure α) :
      eLpNorm (rnDerivLp κ μ : α → ℝ) 1 κ =
        eLpNorm (fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal) 1 κ :=
    eLpNorm_congr_ae (rnDerivLp_coeFn κ μ)
  constructor
  · rintro ⟨hui, hlt⟩
    rw [unifIntegrable_iff'] at hui
    refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, (iSup_le fun μ ↦ ?_).trans_lt hlt⟩
    · obtain ⟨δ, hδ, h⟩ := hui ε hε
      refine ⟨δ, hδ, fun μ s hs hκs ↦ ?_⟩
      rw [← h_eLp_eq μ.val s]
      exact h ⟨rnDerivLp κ μ.val, mem_image_of_mem _ μ.property⟩ s hs hκs
    · rw [← h_eLp_univ μ.val]
      exact le_iSup (fun g : rnDerivLp κ '' S ↦ eLpNorm (g : α → ℝ) 1 κ)
        ⟨rnDerivLp κ μ.val, mem_image_of_mem _ μ.property⟩
  · rintro ⟨hui, hlt⟩
    rw [unifIntegrable_iff'] at hui
    refine ⟨unifIntegrable_iff'.2 fun ε hε ↦ ?_, (iSup_le fun f ↦ ?_).trans_lt hlt⟩
    · obtain ⟨δ, hδ, h⟩ := hui ε hε
      refine ⟨δ, hδ, fun f s hs hκs ↦ ?_⟩
      obtain ⟨μ, hμS, hμf⟩ := f.property
      rw [← hμf, h_eLp_eq μ s]
      exact h ⟨μ, hμS⟩ s hs hκs
    · obtain ⟨μ, hμS, hμf⟩ := f.property
      rw [← hμf, h_eLp_univ μ]
      exact le_iSup (fun ν : S ↦ eLpNorm (fun x ↦ ((ν.val : Measure α).rnDeriv κ x).toReal) 1 κ)
        ⟨μ, hμS⟩

/-- **Gänssler's Corollary 2.7 (weak $L^1$ compactness equivalence)**: for a family `S` dominated
by a finite measure `κ`, weak relative compactness of `{dμ/dκ : μ ∈ S}` in `L¹(κ)` holds iff `S`
is mass-bounded and decays uniformly along `Γ k ↓ ∅`. -/
theorem isCompact_closure_toWeakSpace_rnDeriv_iff_massBdd_and_uniformDecay
    {S : Set (FiniteMeasure α)} {κ : Measure α} [IsFiniteMeasure κ]
    (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 κ) '' (rnDerivLp κ '' S))) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε := by
  constructor
  · intro hcomp
    rw [Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_setIntegral_le] at hcomp
    obtain ⟨hbdd, h_unif⟩ := hcomp
    obtain ⟨R, hR⟩ := _root_.isBounded_iff_forall_norm_le.1 hbdd
    have hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M := ⟨R.toNNReal, fun μ hμS ↦ by
      rw [← NNReal.coe_le_coe, ← norm_rnDerivLp (h_ac μ hμS)]
      exact (hR (rnDerivLp κ μ) (mem_image_of_mem _ hμS)).trans (Real.le_coe_toNNReal R)⟩
    refine ⟨hM, fun Γ hΓ_anti hΓ_meas hΓ_empty ε hε ↦ ?_⟩
    obtain ⟨δ, hδpos, hδ⟩ := h_unif (ε / 2) (half_pos hε)
    have h_inter_lim : Tendsto (fun k ↦ κ (Γ k)) atTop (𝓝 0) := by
      have hlim := tendsto_measure_iInter_atTop (fun k ↦ (hΓ_meas k).nullMeasurableSet)
        (fun a b hab ↦ hΓ_anti hab) ⟨0, measure_ne_top κ (Γ 0)⟩
      rwa [hΓ_empty, measure_empty] at hlim
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (h_inter_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδpos)))
    refine ⟨K, fun k hk μ hμS ↦ ?_⟩
    have h_int : ∫ x in Γ k, ‖(rnDerivLp κ μ : α → ℝ) x‖ ∂κ ≤ ε / 2 :=
      hδ (rnDerivLp κ μ) (mem_image_of_mem _ hμS) (Γ k) (hΓ_meas k) (hK k hk).le
    have h_pos : (fun x ↦ ‖(rnDerivLp κ μ : α → ℝ) x‖) =ᵐ[κ.restrict (Γ k)]
        fun x ↦ ((μ : Measure α).rnDeriv κ x).toReal :=
      ae_restrict_of_ae <| (rnDerivLp_coeFn κ μ).mono fun x hx ↦ by
        dsimp only
        rw [hx, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [integral_congr_ae h_pos, Measure.setIntegral_toReal_rnDeriv' (h_ac μ hμS) (hΓ_meas k),
      FiniteMeasure.measureReal_eq_coe_coeFn] at h_int
    exact h_int.trans_lt (half_lt_self hε)
  · rintro ⟨hM, h_decay⟩
    exact isCompact_closure_toWeakSpace_rnDeriv_iff_uniformIntegrable.2
      (uniformIntegrable_rnDeriv_of_massBdd_and_uniformDecay h_ac hM h_decay)

end UniformAbsoluteContinuityAndGaenssler

/-! ### 5. Bogachev–Gänssler–Balder relative $s$-compactness theorem -/

section BogachevGaensslerBalder

variable {α : Type*} [MeasurableSpace α]

private lemma uniformDecay_lt_iff_le {S : Set (FiniteMeasure α)} :
    (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) ↔
      (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) ≤ ε) :=
  ⟨fun h Γ ha hm he ε hε ↦ let ⟨K, hK⟩ := h Γ ha hm he ε hε; ⟨K, fun k hk μ hμ ↦ (hK k hk μ hμ).le⟩,
   fun h Γ ha hm he ε hε ↦ let ⟨K, hK⟩ := h Γ ha hm he (ε / 2) (half_pos hε)
     ⟨K, fun k hk μ hμ ↦ (hK k hk μ hμ).trans_lt (half_lt_self hε)⟩⟩

private lemma uniformDecay_iff_tendsto_iSup_ennreal {S : Set (FiniteMeasure α)} :
    (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) ↔
      (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        Tendsto (fun k ↦ ⨆ μ ∈ S, (μ : Measure α) (Γ k)) atTop (𝓝 0)) := by
  refine forall₄_congr fun Γ _ _ _ ↦ ⟨fun h ↦ ?_, fun h ε hε ↦ ?_⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨ε, hεpos, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ η := by
      rcases eq_or_ne η ∞ with rfl | hηtop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' hηtop, (ENNReal.ofReal_toReal hηtop).le⟩
    obtain ⟨K, hK⟩ := h ε hεpos
    refine eventually_atTop.2 ⟨K, fun k hk ↦ (iSup₂_le fun μ hμS ↦ ?_).trans hεη⟩
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hK k hk μ hμS).le
  · obtain ⟨K, hK⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_zero.1 h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)))
    refine ⟨K, fun k hk μ hμS ↦ ?_⟩
    have hle : (μ : Measure α) (Γ k) ≤ ENNReal.ofReal (ε / 2) :=
      (le_iSup₂ (f := fun (μ : FiniteMeasure α) (_ : μ ∈ S) ↦ (μ : Measure α) (Γ k)) μ hμS).trans
        (hK k hk)
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at hle
    exact hle.trans_lt (half_lt_self hε)

private lemma tendsto_iSup_real_iff_uniformDecay {S : Set (FiniteMeasure α)} {M : ℝ≥0}
    (hM : ∀ μ ∈ S, μ.mass ≤ M) :
    (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        Tendsto (fun k ↦ ⨆ μ ∈ S, (μ (Γ k) : ℝ)) atTop (𝓝 0)) ↔
      (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) := by
  have hb (s : Set α) :
      BddAbove (Set.range fun μ : FiniteMeasure α ↦ ⨆ (_ : μ ∈ S), (μ s : ℝ)) := by
    refine ⟨(M : ℝ), ?_⟩
    rintro _ ⟨μ, rfl⟩
    by_cases hμ : μ ∈ S
    · simpa [hμ] using NNReal.coe_le_coe.2 ((μ.apply_le_mass s).trans (hM μ hμ))
    · simp [hμ]
  have hnonneg (s : Set α) : 0 ≤ ⨆ μ ∈ S, (μ s : ℝ) := by
    by_cases hne : S.Nonempty
    · obtain ⟨μ, hμ⟩ := hne
      exact (NNReal.coe_nonneg _).trans
        ((by simp [hμ] : (μ s : ℝ) ≤ ⨆ (_ : μ ∈ S), (μ s : ℝ)).trans (le_ciSup (hb s) μ))
    · simp [not_nonempty_iff_eq_empty.1 hne]
  refine forall₄_congr fun Γ _ _ _ ↦ ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h ε hε
    refine ⟨K, fun k hk μ hμS ↦ ?_⟩
    have h1 : (μ (Γ k) : ℝ) ≤ ⨆ (_ : μ ∈ S), (μ (Γ k) : ℝ) := by simp [hμS]
    have h2 : (⨆ μ ∈ S, (μ (Γ k) : ℝ)) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (hnonneg (Γ k))] using hK k hk
    exact (h1.trans (le_ciSup (hb (Γ k)) μ)).trans_lt h2
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := h (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (Γ k))]
    have hle : (⨆ μ ∈ S, (μ (Γ k) : ℝ)) ≤ ε / 2 := ciSup_le fun μ ↦ by
      by_cases hμ : μ ∈ S
      · simp [hμ, (hK k hk μ hμ).le]
      · simp [hμ, (half_pos hε).le]
    exact hle.trans_lt (half_lt_self hε)

private lemma uniformDecay_iff_uniformDisjointTail {S : Set (FiniteMeasure α)} :
    (∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) ↔
      (∀ A : ℕ → Set α, (∀ k, MeasurableSet (A k)) → Pairwise (Disjoint on A) →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ μ ∈ S, (μ (⋃ k ≥ K, A k) : ℝ) < ε) := by
  constructor
  · intro h A hAm hAd ε hε
    let Γ : ℕ → Set α := fun n ↦ ⋃ k ≥ n, A k
    have hΓm (n : ℕ) : MeasurableSet (Γ n) := .iUnion fun k ↦ .iUnion fun _ ↦ hAm k
    have hΓa : Antitone Γ := fun m n hmn x hx ↦
      let ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx; mem_iUnion₂.2 ⟨k, hmn.trans hk, hxk⟩
    have hΓe : (⋂ n, Γ n) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨k, -, hxk⟩ := mem_iUnion₂.1 (mem_iInter.1 hx 0)
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 (mem_iInter.1 hx (k + 1))
      exact Set.disjoint_left.1 (hAd (by omega : k ≠ m)) hxk hxm
    obtain ⟨K, hK⟩ := h Γ hΓa hΓm hΓe ε hε
    exact ⟨K, hK K le_rfl⟩
  · intro h Γ hΓa hΓm hΓe ε hε
    let A : ℕ → Set α := fun j ↦ Γ j \ Γ (j + 1)
    have hAm (j : ℕ) : MeasurableSet (A j) := (hΓm j).diff (hΓm (j + 1))
    have hAd : Pairwise (Disjoint on A) := (pairwise_disjoint_on _).2 fun i j hij ↦
      disjoint_sdiff_left.mono_right (sdiff_subset.trans (hΓa hij))
    have hΓ_eq (K : ℕ) : Γ K = ⋃ k ≥ K, A k := by
      classical
      ext x; simp only [A, mem_iUnion, Set.mem_sdiff, exists_prop]
      refine ⟨fun hxK ↦ ?_, fun ⟨k, hk, hx⟩ ↦ hΓa hk hx.1⟩
      have hnot : ∃ k, x ∉ Γ k := by
        by_contra! hall
        have : x ∈ ⋂ k, Γ k := mem_iInter.2 hall
        rw [hΓe] at this; exact this
      let k₀ := Nat.find hnot
      have hk₀ : x ∉ Γ k₀ := Nat.find_spec hnot
      have hKk₀ : K < k₀ := by by_contra! hle; exact hk₀ (hΓa hle hxK)
      have hx_prev : x ∈ Γ (k₀ - 1) := by
        by_contra hnp; exact Nat.find_min hnot (by omega : k₀ - 1 < k₀) hnp
      exact ⟨k₀ - 1, by omega, hx_prev, (Nat.sub_add_cancel (by omega : 1 ≤ k₀)).symm ▸ hk₀⟩
    obtain ⟨K, hK⟩ := h A hAm hAd ε hε
    exact ⟨K, fun k hk μ hμS ↦
      (NNReal.coe_le_coe.2 (μ.apply_mono ((hΓa hk).trans_eq (hΓ_eq K)))).trans_lt (hK μ hμS)⟩

private lemma massBdd_and_uniformDecay_of_isCompact_closure {S : Set (FiniteMeasure α)}
    (hcomp : IsCompact (closure (toSetwiseMeasure '' S))) :
    (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
      ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε := by
  have hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M := by
    obtain ⟨C, hC⟩ := (hcomp.image SetwiseMeasure.continuous_mass_real).bddAbove
    refine ⟨C.toNNReal, fun μ hμS ↦ ?_⟩
    rw [← NNReal.coe_le_coe]
    exact (hC ⟨toSetwiseMeasure μ, subset_closure (mem_image_of_mem _ hμS), rfl⟩).trans
      (Real.le_coe_toNNReal C)
  refine ⟨hM, fun Γ hΓ_anti hΓ_meas hΓ_empty ε hε ↦ ?_⟩
  let U : ℕ → Set (SetwiseMeasure α) := fun k ↦ {ν | (ν (Γ k) : ℝ) < ε}
  have hcover : closure (toSetwiseMeasure '' S) ⊆ ⋃ k : ℕ, U k := fun ν _ ↦ by
    have hlim : Tendsto (fun k ↦ (ν : Measure α) (Γ k)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun k ↦ (hΓ_meas k).nullMeasurableSet)
        (fun a b hab ↦ hΓ_anti hab) ⟨0, measure_ne_top (ν : Measure α) (Γ 0)⟩
      rwa [hΓ_empty, measure_empty] at h1
    have hlim_real : Tendsto (fun k ↦ (ν (Γ k) : ℝ)) atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
      simpa only [ENNReal.toReal_zero, Function.comp_def,
        ← SetwiseMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using ht
    exact mem_iUnion.2 (hlim_real.eventually (gt_mem_nhds hε)).exists
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U
    (fun k ↦ isOpen_lt (SetwiseMeasure.continuous_eval_real (hΓ_meas k)) continuous_const) hcover
  by_cases htn : t.Nonempty
  · refine ⟨t.max' htn, fun k hk μ hμS ↦ ?_⟩
    obtain ⟨j, hj, hUj⟩ := mem_iUnion₂.1 (ht (subset_closure (mem_image_of_mem _ hμS)))
    have hle : (μ (Γ k) : ℝ) ≤ ((toSetwiseMeasure μ) (Γ j) : ℝ) :=
      NNReal.coe_le_coe.2 (μ.apply_mono (hΓ_anti ((t.le_max' j hj).trans hk)))
    exact hle.trans_lt hUj
  · refine ⟨0, fun _ _ μ hμS ↦ ?_⟩
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (ht (subset_closure (mem_image_of_mem _ hμS)))
    exact absurd ⟨j, hj⟩ htn

private lemma massBdd_and_uniformDecay_of_seq_relCompact {S : Set (FiniteMeasure α)}
    (hseq : ∀ μ : ℕ → FiniteMeasure α, (∀ n, μ n ∈ S) →
      ∃ (ν : FiniteMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν))) :
    (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
      ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε := by
  have hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M := by
    by_contra! h_unbdd
    choose μ hμS hμM using fun n : ℕ ↦ h_unbdd (n : ℝ≥0)
    obtain ⟨ν, φ, hφ, hlim⟩ := hseq μ hμS
    have hmass_lim : Tendsto (fun j ↦ ((μ (φ j)).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
      simpa only [SetwiseMeasure.mass_toSetwiseMeasure, Function.comp_def] using
        (SetwiseMeasure.continuous_mass_real.tendsto (toSetwiseMeasure ν)).comp hlim
    obtain ⟨J, hJ⟩ :=
      eventually_atTop.1 (hmass_lim.eventually (gt_mem_nhds (lt_add_one (ν.mass : ℝ))))
    let j := max J (Nat.ceil ((ν.mass : ℝ) + 1))
    have h1 : ((μ (φ j)).mass : ℝ) < (ν.mass : ℝ) + 1 := hJ j (le_max_left _ _)
    have h2 : ((ν.mass : ℝ) + 1) ≤ (φ j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (hφ.id_le j)))
    have h3 : (φ j : ℝ) < ((μ (φ j)).mass : ℝ) := NNReal.coe_lt_coe.2 (hμM (φ j))
    linarith
  refine ⟨hM, fun Γ hΓ_anti hΓ_meas hΓ_empty ε hε ↦ ?_⟩
  by_contra! hbad
  choose k_of hk_ge μ hμS hμ_ge using hbad
  obtain ⟨ν, φ, hφ, hlim⟩ := hseq μ hμS
  have h_cauchy (s : Set α) (hs : MeasurableSet s) :
      CauchySeq (fun j ↦ (μ (φ j) s : ℝ)) :=
    (SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real.1 hlim s hs).cauchySeq
  obtain ⟨-, hdec⟩ := SetwiseMeasure.tendsto_uniform_of_antitone_iInter_empty h_cauchy
  obtain ⟨K, hK⟩ := hdec Γ hΓ_anti hΓ_meas hΓ_empty ε hε
  have h_lt : (μ (φ K) (Γ (φ K)) : ℝ) < ε := hK (φ K) (hφ.id_le K) K
  have h_ge' : ε ≤ (μ (φ K) (Γ (φ K)) : ℝ) :=
    (hμ_ge (φ K)).trans (NNReal.coe_le_coe.2 ((μ (φ K)).apply_mono (hΓ_anti (hk_ge (φ K)))))
  exact h_lt.not_ge h_ge'

private lemma isCompact_closure_of_massBdd_and_uniformDecay {S : Set (FiniteMeasure α)}
    (hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M)
    (hdecay : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) :
    IsCompact (closure (toSetwiseMeasure '' S)) := by
  obtain ⟨M, hM_le⟩ := hM
  let ι := {s : Set α // MeasurableSet s}
  let Φ : SetwiseMeasure α → (ι → ℝ) := SetwiseMeasure.evalMeasurable
  have hΦ_ind : IsInducing Φ := SetwiseMeasure.isInducing_evalMeasurable
  let K₀ : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Icc (0 : ℝ) (M : ℝ)
  have hK₀_comp : IsCompact K₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let L : Set (ι → ℝ) := closure (Φ '' (toSetwiseMeasure '' S))
  have hL_sub_K₀ : L ⊆ K₀ := closure_minimal (by
    rintro _ ⟨ν, ⟨μ, hμS, rfl⟩, rfl⟩ B _
    exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 ((μ.apply_le_mass B.val).trans (hM_le μ hμS))⟩)
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  have hL_comp : IsCompact L := hK₀_comp.of_isClosed_subset isClosed_closure hL_sub_K₀
  have hL_range : L ⊆ Set.range Φ := by
    intro g hgL
    have hg_nonneg (B : ι) : 0 ≤ g B := (hL_sub_K₀ hgL B (mem_univ B)).1
    have hg_empty : g ⟨∅, MeasurableSet.empty⟩ = 0 :=
      closure_minimal (by rintro _ ⟨ν, ⟨μ, -, rfl⟩, rfl⟩; simp [Φ])
        (isClosed_eq (continuous_apply ⟨∅, MeasurableSet.empty⟩) continuous_const) hgL
    have hg_union {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
        g ⟨A ∪ B, hA.union hB⟩ = g ⟨A, hA⟩ + g ⟨B, hB⟩ :=
      closure_minimal (by
        rintro _ ⟨ν, ⟨μ, -, rfl⟩, rfl⟩
        simp only [Φ, SetwiseMeasure.evalMeasurable_apply, SetwiseMeasure.toSetwiseMeasure_apply,
          mem_ofPred_eq]
        exact measureReal_union hAB hB)
        (isClosed_eq (continuous_apply ⟨A ∪ B, hA.union hB⟩)
          ((continuous_apply ⟨A, hA⟩).add (continuous_apply ⟨B, hB⟩))) hgL
    have hg_decay (Γ : ℕ → Set α) (hΓa : Antitone Γ) (hΓm : ∀ k, MeasurableSet (Γ k))
        (hΓe : (⋂ k, Γ k) = ∅) : Tendsto (fun k ↦ g ⟨Γ k, hΓm k⟩) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := hdecay Γ hΓa hΓm hΓe (ε / 2) (half_pos hε)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hle : g ⟨Γ k, hΓm k⟩ ≤ ε / 2 := closure_minimal
        (by rintro _ ⟨ν, ⟨μ, hμS, rfl⟩, rfl⟩; exact (hK k hk μ hμS).le)
        (isClosed_le (continuous_apply ⟨Γ k, hΓm k⟩) continuous_const) hgL
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg _)]
      exact hle.trans_lt (half_lt_self hε)
    obtain ⟨ν, hν⟩ := finiteMeasureOfFinitelyAdditive g hg_nonneg hg_empty hg_union hg_decay
    exact ⟨toSetwiseMeasure ν, funext fun B ↦ by simpa [Φ] using hν B⟩
  rw [hΦ_ind.isCompact_iff, hΦ_ind.closure_eq_preimage_closure_image,
    image_preimage_eq_iff.2 hL_range]
  exact hL_comp

private lemma seq_relCompact_of_massBdd_and_uniformDecay {S : Set (FiniteMeasure α)}
    (hM : ∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M)
    (hdecay : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε) :
    ∀ μ : ℕ → FiniteMeasure α, (∀ n, μ n ∈ S) →
      ∃ (ν : FiniteMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν)) := by
  intro μ hμS
  obtain ⟨M, hM_le⟩ := hM
  let ρ : Measure α := Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • (μ n : Measure α)
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have h_term (n : ℕ) : (((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • (μ n : Measure α)) Set.univ ≤
        (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (M : ℝ≥0∞) := by
      rw [smul_apply, smul_eq_mul]
      gcongr
      exact (μ n).ennreal_mass ▸ ENNReal.coe_le_coe.2 (hM_le (μ n) (hμS n))
    calc ∑' n : ℕ, (((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • (μ n : Measure α)) Set.univ
        ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (M : ℝ≥0∞) := tsum_le_tsum h_term
      _ = (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) * (M : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (M : ℝ≥0∞) := by
          rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ < ∞ := ENNReal.coe_lt_top
  have h_ac (n : ℕ) : (μ n : Measure α) ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ by
      rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hρs
      have hterm := hρs n
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hterm
      exact hterm.resolve_left (ENNReal.pow_pos (by simp) (n + 1)).ne'
  let S₀ : Set (FiniteMeasure α) := Set.range μ
  have hS₀_sub : S₀ ⊆ S := by rintro _ ⟨n, rfl⟩; exact hμS n
  have hS₀_ac : ∀ ν ∈ S₀, (ν : Measure α) ≪ ρ := by rintro _ ⟨n, rfl⟩; exact h_ac n
  have h_wk : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 ρ) '' (rnDerivLp ρ '' S₀))) :=
    (isCompact_closure_toWeakSpace_rnDeriv_iff_massBdd_and_uniformDecay hS₀_ac).2
      ⟨⟨M, fun ν hν ↦ hM_le ν (hS₀_sub hν)⟩, fun Γ ha hm he ε hε ↦
        let ⟨K, hK⟩ := hdecay Γ ha hm he ε hε; ⟨K, fun k hk ν hν ↦ hK k hk ν (hS₀_sub hν)⟩⟩
  obtain ⟨f, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure h_wk
    (u := fun n ↦ rnDerivLp ρ (μ n)) (fun n ↦ mem_image_of_mem _ (mem_range_self n))
  have h_set_lim (s : Set α) (hs : MeasurableSet s) :
      Tendsto (fun j ↦ (μ (φ j) s : ℝ)) atTop (𝓝 (∫ x in s, (f : α → ℝ) x ∂ρ)) := by
    have h_eq (j : ℕ) : ∫ x in s, (rnDerivLp ρ (μ (φ j)) : α → ℝ) x ∂ρ = (μ (φ j) s : ℝ) :=
      setIntegral_rnDerivLp (h_ac (φ j)) hs
    simpa only [h_eq] using Lp.tendsto_setIntegral_of_tendsto_toWeakSpace hlim s
  have hf_nonneg : 0 ≤ᵐ[ρ] (f : α → ℝ) := ae_nonneg_of_forall_setIntegral_nonneg
    (L1.integrable_coeFn f) fun s hs _ ↦
      ge_of_tendsto (h_set_lim s hs) (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
  let ν₀ : Measure α := ρ.withDensity (fun x ↦ ENNReal.ofReal ((f : α → ℝ) x))
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (L1.integrable_coeFn f).2
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩
  let ν : FiniteMeasure α := ⟨ν₀, hν₀_fin⟩
  refine ⟨ν, φ, hφ, SetwiseMeasure.tendsto_iff_forall_measurableSet_tendsto_real.2 fun s hs ↦ ?_⟩
  have h_eq_ν : ∫ x in s, (f : α → ℝ) x ∂ρ = (ν s : ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hf_nonneg)
      (Lp.aestronglyMeasurable f).restrict, ← withDensity_apply _ hs]
    rfl
  simpa only [SetwiseMeasure.toSetwiseMeasure_apply, h_eq_ν] using h_set_lim s hs

/-- **Bogachev–Gänssler–Balder theorem** (`List.TFAE`): equivalence of topological relative
$s$-compactness, sequential compactness of the closure, sequential relative $s$-compactness,
uniform mass boundedness with uniform decay on $s$-vanishing decreasing measurable sequences
(in `<`, `≤`, `ℝ≥0∞`-supremum, and `ℝ`-supremum forms), and uniform countable additivity on
pairwise disjoint measurable sequences. -/
theorem isCompact_closure_setwise_tfae (S : Set (FiniteMeasure α)) :
    List.TFAE [
      IsCompact (closure (toSetwiseMeasure '' S)),
      IsSeqCompact (closure (toSetwiseMeasure '' S)),
      ∀ μ : ℕ → FiniteMeasure α, (∀ n, μ n ∈ S) →
        ∃ (ν : FiniteMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν)),
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε,
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) ≤ ε,
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          Tendsto (fun k ↦ ⨆ μ ∈ S, (μ : Measure α) (Γ k)) atTop (𝓝 0),
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          Tendsto (fun k ↦ ⨆ μ ∈ S, (μ (Γ k) : ℝ)) atTop (𝓝 0),
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ A : ℕ → Set α, (∀ k, MeasurableSet (A k)) → Pairwise (Disjoint on A) →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ μ ∈ S, (μ (⋃ k ≥ K, A k) : ℝ) < ε
    ] := by
  tfae_have 1 → 4 := massBdd_and_uniformDecay_of_isCompact_closure
  tfae_have 4 → 1 := fun ⟨hM, hdec⟩ ↦ isCompact_closure_of_massBdd_and_uniformDecay hM hdec
  tfae_have 4 → 2 := by
    rintro ⟨⟨M, hM_le⟩, hdecay⟩ u hu
    let S' : Set (FiniteMeasure α) :=
      SetwiseMeasure.toFiniteMeasure '' closure (toSetwiseMeasure '' S)
    have hM' : ∃ M : ℝ≥0, ∀ ν ∈ S', ν.mass ≤ M := ⟨M, by
      rintro _ ⟨η, hη, rfl⟩
      exact NNReal.coe_le_coe.1 (closure_minimal
        (by rintro _ ⟨μ, hμ, rfl⟩; exact NNReal.coe_le_coe.2 (hM_le μ hμ))
        (isClosed_le SetwiseMeasure.continuous_mass_real continuous_const) hη)⟩
    have hdecay' : ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ ν ∈ S', (ν (Γ k) : ℝ) < ε := by
      intro Γ ha hm he ε hε
      obtain ⟨K, hK⟩ := hdecay Γ ha hm he (ε / 2) (half_pos hε)
      refine ⟨K, fun k hk ν ⟨η, hη, hνη⟩ ↦ ?_⟩
      rw [← hνη]
      exact (closure_minimal
        (by rintro _ ⟨μ, hμ, rfl⟩; exact (hK k hk μ hμ).le)
        (isClosed_le (SetwiseMeasure.continuous_eval_real (hm k)) continuous_const) hη).trans_lt
        (half_lt_self hε)
    obtain ⟨ν, φ, hφ, hlim⟩ := seq_relCompact_of_massBdd_and_uniformDecay hM' hdecay'
      (fun n ↦ (u n).toFiniteMeasure) (fun n ↦ mem_image_of_mem _ (hu n))
    exact ⟨toSetwiseMeasure ν,
      isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hu (φ j)), φ, hφ, hlim⟩
  tfae_have 2 → 3 := fun hseq μ hμS ↦ by
    obtain ⟨ν, -, φ, hφ, hlim⟩ := hseq (x := fun n ↦ toSetwiseMeasure (μ n))
      (fun n ↦ subset_closure (mem_image_of_mem _ (hμS n)))
    exact ⟨ν.toFiniteMeasure, φ, hφ, by
      simpa only [Function.comp_def, toSetwiseMeasure_toFiniteMeasure] using hlim⟩
  tfae_have 3 → 4 := massBdd_and_uniformDecay_of_seq_relCompact
  tfae_have 4 ↔ 5 := and_congr_right' uniformDecay_lt_iff_le
  tfae_have 4 ↔ 6 := and_congr_right' uniformDecay_iff_tendsto_iSup_ennreal
  tfae_have 4 ↔ 7 :=
    ⟨fun ⟨⟨M, hM⟩, hd⟩ ↦ ⟨⟨M, hM⟩, (tendsto_iSup_real_iff_uniformDecay hM).2 hd⟩,
     fun ⟨⟨M, hM⟩, hd⟩ ↦ ⟨⟨M, hM⟩, (tendsto_iSup_real_iff_uniformDecay hM).1 hd⟩⟩
  tfae_have 4 ↔ 8 := and_congr_right' uniformDecay_iff_uniformDisjointTail
  tfae_finish

/-- Relative $s$-compactness equals sequential relative $s$-compactness. -/
theorem isCompact_closure_setwise_iff_seq_relCompact (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      ∀ μ : ℕ → FiniteMeasure α, (∀ n, μ n ∈ S) →
        ∃ (ν : FiniteMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν)) :=
  (isCompact_closure_setwise_tfae S).out 1 3

/-- Relative $s$-compactness equals sequential compactness of the setwise closure. -/
theorem isCompact_closure_setwise_iff_isSeqCompact_closure (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      IsSeqCompact (closure (toSetwiseMeasure '' S)) :=
  (isCompact_closure_setwise_tfae S).out 1 2

/-- Relative $s$-compactness equals mass-boundedness together with uniform decay on
$s$-vanishing decreasing sequences of measurable sets. -/
theorem isCompact_closure_setwise_iff_massBdd_and_uniformDecay (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε :=
  (isCompact_closure_setwise_tfae S).out 1 4

/-- Relative $s$-compactness equals mass-boundedness together with `ℝ≥0∞` supremum decay. -/
theorem isCompact_closure_setwise_iff_massBdd_and_tendsto_iSup_ennreal
    (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          Tendsto (fun k ↦ ⨆ μ ∈ S, (μ : Measure α) (Γ k)) atTop (𝓝 0) :=
  (isCompact_closure_setwise_tfae S).out 1 6

/-- Relative $s$-compactness equals mass-boundedness together with `ℝ` supremum decay. -/
theorem isCompact_closure_setwise_iff_massBdd_and_tendsto_iSup_real
    (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          Tendsto (fun k ↦ ⨆ μ ∈ S, (μ (Γ k) : ℝ)) atTop (𝓝 0) :=
  (isCompact_closure_setwise_tfae S).out 1 7

/-- Relative $s$-compactness equals mass-boundedness together with uniform tail decay on
pairwise disjoint sequences of measurable sets. -/
theorem isCompact_closure_setwise_iff_massBdd_and_uniformDisjointTail
    (S : Set (FiniteMeasure α)) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ A : ℕ → Set α, (∀ k, MeasurableSet (A k)) → Pairwise (Disjoint on A) →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ μ ∈ S, (μ (⋃ k ≥ K, A k) : ℝ) < ε :=
  (isCompact_closure_setwise_tfae S).out 1 8

/-- Sequential relative $s$-compactness equals mass-boundedness together with uniform decay. -/
theorem seq_relCompact_setwise_iff_massBdd_and_uniformDecay (S : Set (FiniteMeasure α)) :
    (∀ μ : ℕ → FiniteMeasure α, (∀ n, μ n ∈ S) →
      ∃ (ν : FiniteMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν))) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S, (μ (Γ k) : ℝ) < ε :=
  (isCompact_closure_setwise_tfae S).out 3 4

/-- Bogachev–Gänssler–Balder characterization directly for subsets `T : Set (SetwiseMeasure α)`. -/
theorem SetwiseMeasure.isCompact_closure_iff_massBdd_and_uniformDecay
    (T : Set (SetwiseMeasure α)) :
    IsCompact (closure T) ↔
      (∃ M : ℝ≥0, ∀ μ ∈ T, μ.mass ≤ M) ∧
        ∀ Γ : ℕ → Set α, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
          ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ T, (μ (Γ k) : ℝ) < ε := by
  let S : Set (FiniteMeasure α) := SetwiseMeasure.toFiniteMeasure '' T
  have h_img : toSetwiseMeasure '' S = T := by ext ν; simp [S]
  have h := isCompact_closure_setwise_iff_massBdd_and_uniformDecay S
  rw [h_img] at h
  refine h.trans (and_congr ?_ ?_) <;> simp [S]

/-- **Gänssler's Corollary 2.7 ($s$-compactness ↔ weak $L^1$ compactness)**: when every
$\mu \in S$ is absolutely continuous with respect to a finite measure $\kappa$, relative
$s$-compactness of $S$ equals weak relative compactness of `{dμ/dκ : μ ∈ S}` in `L¹(κ)`. -/
theorem isCompact_closure_setwise_iff_isCompact_closure_toWeakSpace_rnDeriv
    {S : Set (FiniteMeasure α)} {κ : Measure α} [IsFiniteMeasure κ]
    (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 κ) '' (rnDerivLp κ '' S))) :=
  (isCompact_closure_setwise_iff_massBdd_and_uniformDecay S).trans
    (isCompact_closure_toWeakSpace_rnDeriv_iff_massBdd_and_uniformDecay h_ac).symm

/-- **Gänssler's Corollary 2.7 ($s$-compactness ↔ uniform integrability)**: when every $\mu \in S$
is absolutely continuous with respect to a finite measure $\kappa$, relative $s$-compactness of
$S$ equals uniform integrability of the Radon–Nikodym densities in $L^1(\kappa)$. -/
theorem isCompact_closure_setwise_iff_uniformIntegrable_rnDeriv
    {S : Set (FiniteMeasure α)} {κ : Measure α} [IsFiniteMeasure κ]
    (h_ac : ∀ μ ∈ S, (μ : Measure α) ≪ κ) :
    IsCompact (closure (toSetwiseMeasure '' S)) ↔
      UniformIntegrable (fun μ : S ↦ fun x ↦ ((μ.val : Measure α).rnDeriv κ x).toReal) 1 κ :=
  (isCompact_closure_setwise_iff_isCompact_closure_toWeakSpace_rnDeriv h_ac).trans
    isCompact_closure_toWeakSpace_rnDeriv_iff_uniformIntegrable

end BogachevGaensslerBalder

/-! ### 6. Non-vacuity and sharpness witnesses on `ℕ` -/

section Witnesses

/-- **Non-vacuity witness on $\mathbb{N}$**: the dominated sequence of weighted Dirac measures
$S_1 = \{2^{-(n+1)} \delta_n : n \in \mathbb{N}\}$ is relatively $s$-compact and has uniformly
integrable Radon–Nikodym densities w.r.t. $\kappa = \sum_{n=0}^\infty 2^{-(n+1)} \delta_n$. -/
theorem exists_isCompact_closure_setwise_dyadicDirac_nat :
    let δ : ℕ → FiniteMeasure ℕ := fun n ↦ ⟨Measure.dirac n, inferInstance⟩
    let S₁ : Set (FiniteMeasure ℕ) := Set.range fun n : ℕ ↦ ((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n
    let κ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
    IsCompact (closure (toSetwiseMeasure '' S₁)) ∧
      IsFiniteMeasure κ ∧
      (∀ μ ∈ S₁, (μ : Measure ℕ) ≪ κ) ∧
      UniformIntegrable (fun μ : S₁ ↦ fun x ↦ ((μ.val : Measure ℕ).rnDeriv κ x).toReal) 1 κ := by
  intro δ S₁ κ
  have hκ_fin : IsFiniteMeasure κ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have h_term (n : ℕ) : (((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n) Set.univ =
        (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_of_mem (mem_univ n), Pi.one_apply, mul_one]
    simp_rw [h_term, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.one_lt_top⟩
  have hδ_mem (n : ℕ) (s : Set ℕ) (hs : MeasurableSet s) (h : n ∈ s) : δ n s = 1 := by
    change (Measure.dirac n s).toNNReal = 1
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h, Pi.one_apply, ENNReal.toNNReal_one]
  have hδ_notMem (n : ℕ) (s : Set ℕ) (hs : MeasurableSet s) (h : n ∉ s) : δ n s = 0 := by
    change (Measure.dirac n s).toNNReal = 0
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h, ENNReal.toNNReal_zero]
  have h_ac : ∀ μ ∈ S₁, (μ : Measure ℕ) ≪ κ := by
    rintro _ ⟨n, rfl⟩
    refine Measure.AbsolutelyContinuous.mk fun s hs hκs ↦ ?_
    rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hκs
    have hn := hκs n
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hn
    have hdir : Measure.dirac n s = 0 := hn.resolve_left (ENNReal.pow_pos (by simp) (n + 1)).ne'
    have hns : n ∉ s := fun hmem ↦ by
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply] at hdir
      exact one_ne_zero hdir
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, smul_apply, smul_eq_mul,
      hδ_notMem n s hs hns, mul_zero, ENNReal.coe_zero]
  have hM : ∃ M : ℝ≥0, ∀ μ ∈ S₁, μ.mass ≤ M := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpow : (2⁻¹ : ℝ≥0) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    rw [FiniteMeasure.mass, smul_apply, smul_eq_mul,
      hδ_mem n Set.univ MeasurableSet.univ (mem_univ n), mul_one]
    exact hpow
  have h_decay : ∀ Γ : ℕ → Set ℕ, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S₁, (μ (Γ k) : ℝ) < ε := by
    intro Γ hΓ_anti hΓm hΓ_empty ε hε
    have h_pow_lim : Tendsto (fun N : ℕ ↦ ((2⁻¹ : ℝ) ^ (N + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (h_pow_lim.eventually (gt_mem_nhds hε)).exists
    have h_not_mem (n : ℕ) : ∃ K_n : ℕ, n ∉ Γ K_n := by
      by_contra! hall
      have hx : n ∈ ⋂ k, Γ k := mem_iInter.2 hall
      rw [hΓ_empty] at hx; exact hx
    choose K_of hK_of using h_not_mem
    refine ⟨(Finset.range N).sup K_of, fun k hk μ ⟨n, hn_eq⟩ ↦ ?_⟩
    subst hn_eq
    by_cases hn : n < N
    · have hle : K_of n ≤ k := (Finset.le_sup (Finset.mem_range.2 hn)).trans hk
      have hnot : n ∉ Γ k := fun hmem ↦ hK_of n (hΓ_anti hle hmem)
      have h0 : ((((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n) (Γ k) : ℝ) = 0 := by
        rw [smul_apply, smul_eq_mul, hδ_notMem n (Γ k) (hΓm k) hnot, mul_zero, NNReal.coe_zero]
      exact h0.symm ▸ hε
    · have h_pow : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hm : ((((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n) (Γ k) : ℝ) ≤
          ((((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n).mass : ℝ) :=
        NNReal.coe_le_coe.2 ((((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n).apply_le_mass (Γ k))
      have h_mass : ((((2⁻¹ : ℝ≥0) ^ (n + 1)) • δ n).mass : ℝ) = (2⁻¹ : ℝ) ^ (n + 1) := by
        rw [FiniteMeasure.mass, smul_apply, smul_eq_mul,
          hδ_mem n Set.univ MeasurableSet.univ (mem_univ n), mul_one]
        norm_num
      exact ((hm.trans_eq h_mass).trans h_pow).trans_lt hN
  have hcomp : IsCompact (closure (toSetwiseMeasure '' S₁)) :=
    (isCompact_closure_setwise_iff_massBdd_and_uniformDecay S₁).2 ⟨hM, h_decay⟩
  refine ⟨hcomp, hκ_fin, h_ac, ?_⟩
  exact (isCompact_closure_setwise_iff_uniformIntegrable_rnDeriv h_ac).1 hcomp

/-- **Sharpness witness 1 (mass-boundedness alone is insufficient)**: the family
$S_2 = \{\delta_n : n \in \mathbb{N}\}$ of Dirac probability measures on $\mathbb{N}$ has mass
$1$, yet fails uniform decay along $\Gamma_k = [k, \infty) \downarrow \emptyset$, so it is
neither relatively $s$-compact nor sequentially relatively $s$-compact. -/
theorem dirac_nat_massBdd_and_not_isCompact_closure_setwise :
    let δ : ℕ → FiniteMeasure ℕ := fun n ↦ ⟨Measure.dirac n, inferInstance⟩
    let S₂ : Set (FiniteMeasure ℕ) := Set.range δ
    (∀ μ ∈ S₂, μ.mass ≤ 1) ∧
      ¬ IsCompact (closure (toSetwiseMeasure '' S₂)) ∧
      ¬ (∀ μ : ℕ → FiniteMeasure ℕ, (∀ n, μ n ∈ S₂) →
          ∃ (ν : FiniteMeasure ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
            Tendsto (fun j ↦ toSetwiseMeasure (μ (φ j))) atTop (𝓝 (toSetwiseMeasure ν))) := by
  intro δ S₂
  have hM : ∀ μ ∈ S₂, μ.mass ≤ 1 := by rintro _ ⟨n, rfl⟩; simp [δ, FiniteMeasure.mass]
  have h_not_decay : ¬ (∀ Γ : ℕ → Set ℕ, Antitone Γ → (∀ k, MeasurableSet (Γ k)) →
      (⋂ k, Γ k) = ∅ → ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S₂, (μ (Γ k) : ℝ) < ε) := by
    intro h
    have hΓ_anti : Antitone (Set.Ici : ℕ → Set ℕ) := fun a b hab _ hxb ↦ le_trans hab hxb
    have hΓ_empty : (⋂ k : ℕ, Set.Ici k) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (Nat.lt_succ_self x).not_ge (mem_iInter.1 hx (x + 1))
    obtain ⟨K, hK⟩ := h Set.Ici hΓ_anti (fun _ ↦ trivial) hΓ_empty (1 / 2) (by norm_num)
    have h1 : (δ K (Set.Ici K) : ℝ) = 1 := by simp [δ]
    have hlt := hK K le_rfl (δ K) (mem_range_self K)
    linarith
  have h_not_comp : ¬ IsCompact (closure (toSetwiseMeasure '' S₂)) := fun hc ↦
    h_not_decay ((isCompact_closure_setwise_iff_massBdd_and_uniformDecay S₂).1 hc).2
  exact ⟨hM, h_not_comp, fun hs ↦
    h_not_comp ((isCompact_closure_setwise_iff_seq_relCompact S₂).2 hs)⟩

/-- **Sharpness witness 2 (uniform decay alone is insufficient)**: the family
$S_3 = \{n \cdot \delta_0 : n \in \mathbb{N}\}$ on $\mathbb{N}$ decays uniformly along every
decreasing sequence $\Gamma_k \downarrow \emptyset$, yet is not mass-bounded and hence is not
relatively $s$-compact. -/
theorem unbounded_diracZero_nat_uniformDecay_and_not_isCompact_closure_setwise :
    let δ₀ : FiniteMeasure ℕ := ⟨Measure.dirac 0, inferInstance⟩
    let S₃ : Set (FiniteMeasure ℕ) := Set.range fun n : ℕ ↦ (n : ℝ≥0) • δ₀
    (∀ Γ : ℕ → Set ℕ, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S₃, (μ (Γ k) : ℝ) < ε) ∧
      ¬ (∃ M : ℝ≥0, ∀ μ ∈ S₃, μ.mass ≤ M) ∧
      ¬ IsCompact (closure (toSetwiseMeasure '' S₃)) := by
  intro δ₀ S₃
  have hδ₀_mem (s : Set ℕ) (hs : MeasurableSet s) (h : 0 ∈ s) : δ₀ s = 1 := by
    change (Measure.dirac 0 s).toNNReal = 1
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h, Pi.one_apply, ENNReal.toNNReal_one]
  have hδ₀_notMem (s : Set ℕ) (hs : MeasurableSet s) (h : 0 ∉ s) : δ₀ s = 0 := by
    change (Measure.dirac 0 s).toNNReal = 0
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h, ENNReal.toNNReal_zero]
  have h_decay : ∀ Γ : ℕ → Set ℕ, Antitone Γ → (∀ k, MeasurableSet (Γ k)) → (⋂ k, Γ k) = ∅ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ μ ∈ S₃, (μ (Γ k) : ℝ) < ε := by
    intro Γ hΓ_anti hΓm hΓ_empty ε hε
    have h0 : ∃ K : ℕ, 0 ∉ Γ K := by
      by_contra! hall
      have hx : (0 : ℕ) ∈ ⋂ k, Γ k := mem_iInter.2 hall
      rw [hΓ_empty] at hx; exact hx
    obtain ⟨K, hK⟩ := h0
    refine ⟨K, fun k hk μ ⟨n, hn_eq⟩ ↦ ?_⟩
    subst hn_eq
    have hnot : (0 : ℕ) ∉ Γ k := fun hmem ↦ hK (hΓ_anti hk hmem)
    have hzero : (((n : ℝ≥0) • δ₀) (Γ k) : ℝ) = 0 := by
      rw [smul_apply, smul_eq_mul, hδ₀_notMem (Γ k) (hΓm k) hnot, mul_zero, NNReal.coe_zero]
    exact hzero.symm ▸ hε
  have h_not_bdd : ¬ (∃ M : ℝ≥0, ∀ μ ∈ S₃, μ.mass ≤ M) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (M : ℝ)
    have hm := NNReal.coe_le_coe.2 (hM _ (mem_range_self n))
    have heq : (((n : ℝ≥0) • δ₀).mass : ℝ) = n := by
      rw [FiniteMeasure.mass, smul_apply, smul_eq_mul,
        hδ₀_mem Set.univ MeasurableSet.univ (mem_univ 0), mul_one, NNReal.coe_natCast]
    linarith
  exact ⟨h_decay, h_not_bdd, fun hc ↦
    h_not_bdd ((isCompact_closure_setwise_iff_massBdd_and_uniformDecay S₃).1 hc).1⟩

end Witnesses

end MeasureTheory
