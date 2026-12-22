module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.Dynamics.Flow.Variational

/-!
# Auxiliary Function Method for Long-Time Averages and Min-Max Duality

Foundational theory of the auxiliary function method for bounding and computing maximal long-time
averages of continuous-time dynamical systems, culminating in Echeverria's infinitesimal
invariance characterization and the Tobasco–Goluskin–Doering strong min-max duality theorem:
1. Lie derivatives and Riesz gradients (`PaperLib.Dynamics.AuxiliaryFunction.lieDeriv`).
2. Orbital and long-time averages (`PaperLib.Dynamics.AuxiliaryFunction.orbitalTimeAvg`,
   `PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal`,
   `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn`).
3. Vanishing Lie-derivative averages
(`PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal_lieDeriv_eq_zero`),
   cohomological invariance, weak duality, and convexity.
4. Infinitesimal invariance and Tobasco–Goluskin–Doering strong min-max duality
   (`PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_eq_iInf_sSup`), plus concrete witnesses.

## Main definitions

* `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv`,
  `PaperLib.Dynamics.AuxiliaryFunction.orbitalTimeAvg`,
  `PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal`,
  `PaperLib.Dynamics.AuxiliaryFunction.flowLongTimeAvg`,
  `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn`,
  `PaperLib.Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures`.

## Main results

* `PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal_lieDeriv_eq_zero`,
  `PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal_add_lieDeriv`,
  `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_le_iInf`,
  `PaperLib.Dynamics.AuxiliaryFunction.mem_semiflowInvariant_iff_integral_lieDeriv_eq_zero`,
  `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_eq_iInf_sSup`,
  `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_euclidean_eq_iInf_sSup`.

## References

* I. Tobasco, D. Goluskin, and C. R. Doering, "Optimal bounds and extremal trajectories for time
  averages in nonlinear dynamical systems", *Phys. Lett. A* (2018),
  DOI `10.1016/j.physleta.2017.12.023`.
* P. Echeverría, "A criterion for invariant measures of Markov processes", *Z. Wahrsch. Verw.
  Gebiete* (1982), DOI `10.1007/bf00537221`.
* Andrew McMillan, Yin Lu Young, Mary Robinson, *Stability of a Parametrically Driven, Coupled
  Oscillator System: An Auxillary Function Method Approach*, arXiv:2110.12021 (2021) (source
  licensed under CC BY 4.0).
-/
public section
open Dynamics Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal Gradient
  InnerProductSpace NNReal
namespace PaperLib.Dynamics.AuxiliaryFunction
/-! ### 1. Lie Derivative of Scalar Auxiliary Functions -/
section LieDerivNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The Lie derivative `L_f V(x) = DV(x)(f(x))` of `V : E → ℝ` along `f : E → E` (`0` where `V` is
not Fréchet differentiable). -/
@[expose] noncomputable def lieDeriv (f : E → E) (V : E → ℝ) (x : E) : ℝ := fderiv ℝ V x (f x)
lemma lieDeriv_def (f : E → E) (V : E → ℝ) : lieDeriv f V = fun x ↦ fderiv ℝ V x (f x) := rfl
@[simp, grind =] lemma lieDeriv_apply (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f V x = fderiv ℝ V x (f x) := rfl
/-- The Lie derivative of a constant scalar function vanishes identically. -/
theorem lieDeriv_const (f : E → E) (c : ℝ) (x : E) : lieDeriv f (fun _ ↦ c) x = 0 := by simp
/-- The Lie derivative of the zero scalar function vanishes identically. -/
theorem lieDeriv_zero (f : E → E) (x : E) : lieDeriv f (0 : E → ℝ) x = 0 := by simp
/-- The Lie derivative along the zero vector field vanishes identically. -/
theorem lieDeriv_zero_left (V : E → ℝ) (x : E) : lieDeriv (0 : E → E) V x = 0 := by simp
/-- Negation linearity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv` in the auxiliary
function. -/
theorem lieDeriv_neg (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f (-V) x = -lieDeriv f V x := by simp [fderiv_neg]
/-- Scalar homogeneity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv` in the auxiliary
function. -/
theorem lieDeriv_smul (f : E → E) (a : ℝ) (V : E → ℝ) (x : E) :
    lieDeriv f (a • V) x = a * lieDeriv f V x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · let _ : Invertible a := invertibleOfNonzero ha; simp [fderiv_const_smul_of_invertible]
/-- Addition linearity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv` for functions Fréchet
differentiable at `x`. -/
theorem lieDeriv_add (f : E → E) {V₁ V₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ V₁ x) (h₂ : DifferentiableAt ℝ V₂ x) :
    lieDeriv f (V₁ + V₂) x = lieDeriv f V₁ x + lieDeriv f V₂ x := by simp [fderiv_add h₁ h₂]
/-- Subtraction linearity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv` for functions Fréchet
differentiable at `x`. -/
theorem lieDeriv_sub (f : E → E) {V₁ V₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ V₁ x) (h₂ : DifferentiableAt ℝ V₂ x) :
    lieDeriv f (V₁ - V₂) x = lieDeriv f V₁ x - lieDeriv f V₂ x := by simp [fderiv_sub h₁ h₂]
/-- Pointwise congruence of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv` when two vector fields
agree at `x`. -/
theorem lieDeriv_congr_of_eq {f₁ f₂ : E → E} (V : E → ℝ) {x : E} (h : f₁ x = f₂ x) :
    lieDeriv f₁ V x = lieDeriv f₂ V x := by rw [lieDeriv_apply, lieDeriv_apply, h]
/-- Continuity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv f V` for `C^1` auxiliary function
`V` and continuous `f`. -/
theorem continuous_lieDeriv {f : E → E} {V : E → ℝ} (hf : Continuous f) (hV : ContDiff ℝ 1 V) :
    Continuous (lieDeriv f V) := (hV.continuous_fderiv one_ne_zero).clm_apply hf
/-- Continuity of `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv f V` on `B` when `V` is `C^1` and
`f` is continuous on `B`. -/
theorem continuousOn_lieDeriv {f : E → E} {V : E → ℝ} {B : Set E}
    (hf : ContinuousOn f B) (hV : ContDiff ℝ 1 V) : ContinuousOn (lieDeriv f V) B :=
  ((hV.continuous_fderiv one_ne_zero).continuousOn).clm_apply hf
/-- Chain rule along a trajectory: if `x` has derivative `f (x t)` at `t` and `V` is Fréchet
differentiable at `x t`, then `s ↦ V (x s)` has derivative `lieDeriv f V (x t)` at `t`. -/
theorem hasDerivAt_comp_lieDeriv {f : E → E} {V : E → ℝ} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hV : DifferentiableAt ℝ V (x t)) :
    HasDerivAt (fun s ↦ V (x s)) (lieDeriv f V (x t)) t := hV.hasFDerivAt.comp_hasDerivAt t hx
end LieDerivNormed

section LieDerivInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- On a complete real inner-product space, `PaperLib.Dynamics.AuxiliaryFunction.lieDeriv f V x`
equals `⟪f x, ∇ V x⟫_ℝ`. -/
theorem lieDeriv_eq_inner_gradient (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f V x = ⟪f x, gradient V x⟫_ℝ := by
  rw [lieDeriv_apply, ← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
/-- Symmetric form `⟪∇ V x, f x⟫_ℝ` of
`PaperLib.Dynamics.AuxiliaryFunction.lieDeriv_eq_inner_gradient`. -/
theorem lieDeriv_eq_inner_gradient_left (f : E → E) (V : E → ℝ) (x : E) :
    lieDeriv f V x = ⟪gradient V x, f x⟫_ℝ := by rw [lieDeriv_eq_inner_gradient, real_inner_comm]
end LieDerivInnerProduct

/-! ### 2. Orbital Time Averages, Long-Time Averages, and Invariant Measures -/

section OrbitalAndLongTimeAvg
variable {α : Type*}
/-- Finite-horizon orbital time average `T⁻¹ * ∫ t in 0..T, Φ (x t)` (`0` at `T = 0`). -/
@[expose] noncomputable def orbitalTimeAvg (Φ : α → ℝ) (x : ℝ → α) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, Φ (x t)
lemma orbitalTimeAvg_def (Φ : α → ℝ) (x : ℝ → α) :
    orbitalTimeAvg Φ x = fun T ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Φ (x t) := rfl
@[grind =] lemma orbitalTimeAvg_apply (Φ : α → ℝ) (x : ℝ → α) (T : ℝ) :
    orbitalTimeAvg Φ x T = T⁻¹ * ∫ t in (0 : ℝ)..T, Φ (x t) := rfl
@[simp, grind =] lemma orbitalTimeAvg_zero (Φ : α → ℝ) (x : ℝ → α) :
    orbitalTimeAvg Φ x 0 = 0 := by simp [orbitalTimeAvg_apply]
@[simp, grind =] lemma orbitalTimeAvg_zero_left (x : ℝ → α) (T : ℝ) :
    orbitalTimeAvg (0 : α → ℝ) x T = 0 := by simp [orbitalTimeAvg_apply]
@[simp, grind =] lemma orbitalTimeAvg_neg (Φ : α → ℝ) (x : ℝ → α) (T : ℝ) :
    orbitalTimeAvg (-Φ) x T = -orbitalTimeAvg Φ x T := by
  simp [orbitalTimeAvg_apply, intervalIntegral.integral_neg, mul_neg]
@[simp, grind =] lemma orbitalTimeAvg_smul (c : ℝ) (Φ : α → ℝ) (x : ℝ → α) (T : ℝ) :
    orbitalTimeAvg (c • Φ) x T = c * orbitalTimeAvg Φ x T := by
  simp only [orbitalTimeAvg_apply, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]; ring
/-- For `T ≠ 0`, the orbital time average of a constant observable `c` equals `c`. -/
theorem orbitalTimeAvg_const {T : ℝ} (hT : T ≠ 0) (c : ℝ) (x : ℝ → α) :
    orbitalTimeAvg (fun _ ↦ c) x T = c := by
  rw [orbitalTimeAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hT]
/-- Additivity of `PaperLib.Dynamics.AuxiliaryFunction.orbitalTimeAvg` in the observable under
interval
integrability. -/
theorem orbitalTimeAvg_add {Φ₁ Φ₂ : α → ℝ} {x : ℝ → α} {T : ℝ}
    (h₁ : IntervalIntegrable (fun t ↦ Φ₁ (x t)) volume 0 T)
    (h₂ : IntervalIntegrable (fun t ↦ Φ₂ (x t)) volume 0 T) :
    orbitalTimeAvg (fun y ↦ Φ₁ y + Φ₂ y) x T = orbitalTimeAvg Φ₁ x T + orbitalTimeAvg Φ₂ x T := by
  rw [orbitalTimeAvg_apply, orbitalTimeAvg_apply, orbitalTimeAvg_apply,
    intervalIntegral.integral_add h₁ h₂, mul_add]
/-- Long-time supremum average `limsup_{T → +∞} T⁻¹ ∫_0^T Φ(x(t)) dt` in `ℝ`. -/
@[expose] noncomputable def longTimeAvgReal (Φ : α → ℝ) (x : ℝ → α) : ℝ :=
  Filter.limsup (fun T : ℝ ↦ orbitalTimeAvg Φ x T) atTop
lemma longTimeAvgReal_def (Φ : α → ℝ) (x : ℝ → α) :
    longTimeAvgReal Φ x = Filter.limsup (fun T : ℝ ↦ orbitalTimeAvg Φ x T) atTop := rfl
/-- When `orbitalTimeAvg Φ x` converges to `L` as `T → +∞`, `longTimeAvgReal Φ x = L`. -/
theorem longTimeAvgReal_eq_of_tendsto {Φ : α → ℝ} {x : ℝ → α} {L : ℝ}
    (h : Tendsto (orbitalTimeAvg Φ x) atTop (𝓝 L)) : longTimeAvgReal Φ x = L := h.limsup_eq
@[simp, grind =] lemma longTimeAvgReal_zero (x : ℝ → α) :
    longTimeAvgReal (0 : α → ℝ) x = 0 := by simp [longTimeAvgReal_def]
/-- The long-time average of a constant observable `c` along any trajectory equals `c`. -/
theorem longTimeAvgReal_const (c : ℝ) (x : ℝ → α) : longTimeAvgReal (fun _ ↦ c) x = c := by
  refine longTimeAvgReal_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (orbitalTimeAvg_const hT.ne' c x).symm
end OrbitalAndLongTimeAvg

section FlowLongTimeAvgAndMeasures
variable {E : Type*} [TopologicalSpace E]
/-- Long-time supremum average of `Φ : E → ℝ` along the orbit `t ↦ φ t x₀` of a flow `φ`. -/
@[expose] noncomputable def flowLongTimeAvg (φ : Flow ℝ E) (Φ : E → ℝ) (x₀ : E) : ℝ :=
  longTimeAvgReal Φ (fun t ↦ φ t x₀)
lemma flowLongTimeAvg_def (φ : Flow ℝ E) (Φ : E → ℝ) (x₀ : E) :
    flowLongTimeAvg φ Φ x₀ = longTimeAvgReal Φ (fun t ↦ φ t x₀) := rfl
@[simp, grind =] lemma flowLongTimeAvg_zero (φ : Flow ℝ E) (x₀ : E) :
    flowLongTimeAvg φ 0 x₀ = 0 := by simp [flowLongTimeAvg_def]
/-- The flow long-time average of a constant observable `c` equals `c`. -/
theorem flowLongTimeAvg_const (φ : Flow ℝ E) (c : ℝ) (x₀ : E) :
    flowLongTimeAvg φ (fun _ ↦ c) x₀ = c := longTimeAvgReal_const c _
/-- Maximal long-time average `sup_{x₀ ∈ B} flowLongTimeAvg φ Φ x₀` over `B ⊆ E`. -/
@[expose] noncomputable def maxLongTimeAvgOn (φ : Flow ℝ E) (B : Set E) (Φ : E → ℝ) : ℝ :=
  sSup (flowLongTimeAvg φ Φ '' B)
lemma maxLongTimeAvgOn_def (φ : Flow ℝ E) (B : Set E) (Φ : E → ℝ) :
    maxLongTimeAvgOn φ B Φ = sSup (flowLongTimeAvg φ Φ '' B) := rfl
/-- On a nonempty set `B`, `maxLongTimeAvgOn` of a constant observable `c` equals `c`. -/
theorem maxLongTimeAvgOn_const (φ : Flow ℝ E) {B : Set E} (hB : B.Nonempty) (c : ℝ) :
    maxLongTimeAvgOn φ B (fun _ ↦ c) = c := by
  rw [maxLongTimeAvgOn_def]
  have himg : flowLongTimeAvg φ (fun _ ↦ c) '' B = {c} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff, flowLongTimeAvg_const, exists_and_right]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hB, hr.symm⟩⟩
  rw [himg, csSup_singleton]
/-- Borel probability measures on `B` whose pushforward to `E` is preserved by `φ t` (`t ≥ 0`). -/
@[expose] def semiflowInvariantProbMeasures [MeasurableSpace E] (φ : Flow ℝ E) (B : Set E) :
    Set (ProbabilityMeasure B) := {μ : ProbabilityMeasure B | ∀ t : ℝ, 0 ≤ t →
      MeasurePreserving (φ t) ((μ : Measure B).map Subtype.val) ((μ : Measure B).map Subtype.val)}
lemma semiflowInvariantProbMeasures_def [MeasurableSpace E] (φ : Flow ℝ E) (B : Set E) :
    semiflowInvariantProbMeasures φ B = {μ : ProbabilityMeasure B | ∀ t : ℝ, 0 ≤ t →
      MeasurePreserving (φ t) ((μ : Measure B).map Subtype.val)
        ((μ : Measure B).map Subtype.val)} := rfl
@[grind =] lemma mem_semiflowInvariantProbMeasures_iff [MeasurableSpace E] {φ : Flow ℝ E}
    {B : Set E} {μ : ProbabilityMeasure B} :
    μ ∈ semiflowInvariantProbMeasures φ B ↔ ∀ t : ℝ, 0 ≤ t →
      MeasurePreserving (φ t) ((μ : Measure B).map Subtype.val)
        ((μ : Measure B).map Subtype.val) := Iff.rfl
/-- Forward invariance (`t ≥ 0`) of `(ι_B)_* μ` under `Flow ℝ E` equals two-sided invariance. -/
theorem mem_semiflowInvariantProbMeasures_iff_forall [MeasurableSpace E] [BorelSpace E]
    {φ : Flow ℝ E} {B : Set E} {μ : ProbabilityMeasure B} :
    μ ∈ semiflowInvariantProbMeasures φ B ↔ ∀ t : ℝ,
      MeasurePreserving (φ t) ((μ : Measure B).map Subtype.val)
        ((μ : Measure B).map Subtype.val) := by
  refine ⟨fun h t ↦ ?_, fun h t _ ↦ h t⟩
  rcases le_total 0 t with ht | ht
  · exact h t ht
  · have hneg := h (-t) (neg_nonneg.mpr ht)
    have hm_t : Measurable (φ t) := (φ.continuous continuous_const continuous_id).measurable
    refine ⟨hm_t, ?_⟩
    rw [← hneg.map_eq, Measure.map_map hm_t hneg.measurable,
      show φ t ∘ φ (-t) = id from funext fun y ↦ φ.map_apply_map_neg t y, Measure.map_id,
      hneg.map_eq]
/-- On closed forward-invariant `B ⊆ E`, `μ ∈ semiflowInvariantProbMeasures φ B` iff `μ` preserves
the restricted map `x ↦ ⟨φ t x, ...⟩ : B → B` for every `t ≥ 0`. -/
theorem mem_semiflowInvariantProbMeasures_iff_restrict [MeasurableSpace E] [BorelSpace E]
    {φ : Flow ℝ E} {B : Set E} (hB_closed : IsClosed B)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) {μ : ProbabilityMeasure B} :
    μ ∈ semiflowInvariantProbMeasures φ B ↔ ∀ t : ℝ, ∀ ht : 0 ≤ t,
      MeasurePreserving (fun x : B ↦ ⟨φ t x.val, hB_inv t ht x.property⟩)
        (μ : Measure B) (μ : Measure B) := by
  have hemb := hB_closed.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · let φB : B → B := fun x ↦ ⟨φ t x.val, hB_inv t ht x.property⟩
    have hmB : Measurable φB :=
      ((φ.continuous continuous_const continuous_subtypeVal).subtype_mk _).measurable
    refine ⟨hmB, hemb.map_injective ?_⟩
    rw [Measure.map_map hemb.measurable hmB, show (Subtype.val : B → E) ∘ φB = φ t ∘ Subtype.val
      from rfl, ← Measure.map_map (h t ht).measurable hemb.measurable, (h t ht).map_eq]
  · let φB : B → B := fun x ↦ ⟨φ t x.val, hB_inv t ht x.property⟩
    have hm_t : Measurable (φ t) := (φ.continuous continuous_const continuous_id).measurable
    refine ⟨hm_t, ?_⟩
    rw [Measure.map_map hm_t hemb.measurable, show φ t ∘ (Subtype.val : B → E) = Subtype.val ∘ φB
      from rfl, ← Measure.map_map hemb.measurable (h t ht).measurable, (h t ht).map_eq]
end FlowLongTimeAvgAndMeasures

/-! ### 3. Vanishing Long-Time Average of Lie Derivatives -/

section VanishingLieDerivAvg
/-- If `x` eventually stays in compact `B` where `V` is continuous, `(V(x T) - V(x 0)) / T → 0`. -/
theorem tendsto_sub_div_atTop_zero_of_eventually_mem {α : Type*} [TopologicalSpace α]
    {B : Set α} (hB : IsCompact B) {V : α → ℝ} (hV : ContinuousOn V B) {x : ℝ → α}
    (hx : ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    Tendsto (fun T : ℝ ↦ (V (x T) - V (x 0)) / T) atTop (𝓝 0) := by
  obtain ⟨T₀, hT₀⟩ := hx; obtain ⟨M, hM⟩ := (hB.image_of_continuousOn hV.abs).bddAbove
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_const_nhds (x := M + |V (x 0)|)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT_pos]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (hM ⟨x T, hT₀ T ((le_max_left T₀ 1).trans hT), rfl⟩) le_rfl)) hT_pos.le
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Fundamental Theorem of Calculus along `x'(t) = f(x(t))` on `[0, T]` (`0 < T`). -/
theorem orbitalTimeAvg_lieDeriv_eq_sub_div {f : E → E} {V : E → ℝ} {x : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hV : ContDiff ℝ 1 V) (hf : ContinuousOn f (x '' Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) :
    orbitalTimeAvg (lieDeriv f V) x T = (V (x T) - V (x 0)) / T := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦
    (hx t ht).continuousAt.continuousWithinAt
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.le
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ V (x s)) (lieDeriv f V (x t)) t := by
    intro t ht; rw [huIcc] at ht
    exact hasDerivAt_comp_lieDeriv (hx t ht) (hV.differentiable one_ne_zero (x t))
  have hint_cont : ContinuousOn (fun t ↦ lieDeriv f V (x t)) (Set.uIcc 0 T) := by
    rw [huIcc]; exact (continuousOn_lieDeriv hf hV).comp hx_cont (Set.mapsTo_image x _)
  rw [orbitalTimeAvg_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable,
    inv_mul_eq_div]
/-- Along `x'(t) = f(x(t))` (`t ≥ 0`) eventually in compact `B`, `orbitalTimeAvg (lieDeriv f V) x`
converges to `0` as `T → +∞`. -/
theorem tendsto_orbitalTimeAvg_lieDeriv_zero {f : E → E} {V : E → ℝ} {B : Set E} {x : ℝ → E}
    (hB : IsCompact B) (hV : ContDiff ℝ 1 V) (hf : Continuous f)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    Tendsto (orbitalTimeAvg (lieDeriv f V) x) atTop (𝓝 0) := by
  refine (tendsto_sub_div_atTop_zero_of_eventually_mem hB hV.continuous.continuousOn
    hx_mem).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (orbitalTimeAvg_lieDeriv_eq_sub_div hT hV hf.continuousOn fun t ht ↦ hx_deriv t ht.1).symm
/-- Along `x'(t) = f(x(t))` (`t ≥ 0`) eventually in compact `B`, `longTimeAvgReal (lieDeriv f V) x`
equals `0`. -/
theorem longTimeAvgReal_lieDeriv_eq_zero {f : E → E} {V : E → ℝ} {B : Set E} {x : ℝ → E}
    (hB : IsCompact B) (hV : ContDiff ℝ 1 V) (hf : Continuous f)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → x t ∈ B) : longTimeAvgReal (lieDeriv f V) x = 0 :=
  longTimeAvgReal_eq_of_tendsto (tendsto_orbitalTimeAvg_lieDeriv_zero hB hV hf hx_deriv hx_mem)
/-- On `t ↦ φ t x₀` (`x₀ ∈ B`) preserving compact `B` (`t ≥ 0`), `flowLongTimeAvg φ (lieDeriv f V)`
vanishes at `x₀`. -/
theorem flowLongTimeAvg_lieDeriv_eq_zero {φ : Flow ℝ E} {f : E → E} {V : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hV : ContDiff ℝ 1 V)
    (hf : ContinuousOn f B) {x₀ : E} (hx₀ : x₀ ∈ B)
    (hφ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x₀) (f (φ t x₀)) t) :
    flowLongTimeAvg φ (lieDeriv f V) x₀ = 0 := by
  refine longTimeAvgReal_eq_of_tendsto ((tendsto_sub_div_atTop_zero_of_eventually_mem hB
    hV.continuous.continuousOn ⟨0, fun t ht ↦ hB_inv t ht hx₀⟩).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (orbitalTimeAvg_lieDeriv_eq_sub_div hT hV
    (hf.mono (by rintro _ ⟨t, ht, rfl⟩; exact hB_inv t ht.1 hx₀))
    fun t ht ↦ hφ_deriv t ht.1).symm
end VanishingLieDerivAvg

/-! ### 4. Guarded Boundedness, Cohomological Invariance, Upper Bounds, and Convexity -/

section UpperBoundsAndWeakDuality
private lemma intervalIntegrable_comp_on {α : Type*} [TopologicalSpace α] {S : Set α}
    {g : α → ℝ} (hg : ContinuousOn g S) {x : ℝ → α} (hx : ContinuousOn x (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hmem : ∀ t : ℝ, a ≤ t → x t ∈ S) :
    IntervalIntegrable (fun t ↦ g (x t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
  exact hg.comp (hx.mono fun t ht ↦ ha.trans ht.1) fun t ht ↦ hmem t ht.1
private lemma isCoboundedUnder_le_of_eventually_ge {u : ℝ → ℝ} {m : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, m ≤ u T) : IsCoboundedUnder (· ≤ ·) atTop u := by
  refine ⟨m, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha
  obtain ⟨T, hT⟩ := (h.and ha).exists; exact hT.1.trans hT.2
private lemma limsup_add_tendsto_zero {u v : ℝ → ℝ}
    (hu_le : IsBoundedUnder (· ≤ ·) atTop u)
    (hu_cob : IsCoboundedUnder (· ≤ ·) atTop u) (hv : Tendsto v atTop (𝓝 0)) :
    Filter.limsup (fun T ↦ u T + v T) atTop = Filter.limsup u atTop := by
  have huv_le : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ u T + v T) := by
    obtain ⟨M, hM⟩ := hu_le; rw [Filter.eventually_map] at hM
    refine ⟨M + 1, ?_⟩; rw [Filter.eventually_map]
    filter_upwards [hM, hv.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with T hTM hT1
    rw [Real.dist_eq, sub_zero] at hT1; linarith [(abs_lt.mp hT1).2]
  have huv_cob : IsCoboundedUnder (· ≤ ·) atTop (fun T ↦ u T + v T) := by
    obtain ⟨m, hm⟩ := hu_cob; refine ⟨m - 1, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha
    have h_u : ∀ᶠ T in atTop, u T ≤ a + 1 := by
      filter_upwards [ha, hv.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with T hTa hTv
      rw [Real.dist_eq, sub_zero] at hTv; linarith [(abs_lt.mp hTv).1]
    linarith [hm (a + 1) (by rwa [Filter.eventually_map])]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [Filter.limsup_le_iff huv_cob huv_le]; intro y hy
    filter_upwards [Filter.eventually_lt_of_limsup_lt (by linarith : Filter.limsup u atTop <
        y - ε / 2) hu_le, hv.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with T hTu hTv
    rw [Real.dist_eq, sub_zero] at hTv; linarith [(abs_lt.mp hTv).2]
  · rw [Filter.limsup_le_iff hu_cob hu_le]; intro y hy
    filter_upwards [Filter.eventually_lt_of_limsup_lt (by linarith :
        Filter.limsup (fun T ↦ u T + v T) atTop < y - ε / 2) huv_le,
      hv.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with T hTuv hTv
    rw [Real.dist_eq, sub_zero] at hTv; linarith [(abs_lt.mp hTv).1]
/-- Guarded upper-boundedness of `PaperLib.Dynamics.AuxiliaryFunction.orbitalTimeAvg Φ x` along
`atTop`
whenever `x` is
continuous on `[0, ∞)` and eventually remains in compact `B` on which `Φ` is continuous. -/
theorem isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem {α : Type*} [TopologicalSpace α]
    {B : Set α} (hB : IsCompact B) {Φ : α → ℝ} (hΦ : ContinuousOn Φ B) {x : ℝ → α}
    (hx_cont : ContinuousOn x (Set.Ici 0)) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hint₀ : IntervalIntegrable (fun t ↦ Φ (x t)) volume 0 T₀)
    (hx_mem : ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    IsBoundedUnder (· ≤ ·) atTop (orbitalTimeAvg Φ x) := by
  obtain ⟨c₂, hc₂⟩ := (hB.image_of_continuousOn hΦ).bddAbove
  set I₀ : ℝ := ∫ t in (0 : ℝ)..T₀, Φ (x t)
  refine ⟨|I₀| + |c₂|, ?_⟩; rw [Filter.eventually_map]
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have hT_ge₀ : T₀ ≤ T := (le_max_left T₀ 1).trans hT
  have hT_ge₁ : 1 ≤ T := (le_max_right T₀ 1).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge₁
  have hint₁ := intervalIntegrable_comp_on hΦ hx_cont hT₀ hT_ge₀ hx_mem
  rw [orbitalTimeAvg_apply, ← intervalIntegral.integral_add_adjacent_intervals hint₀ hint₁]
  have htail : ∫ t in T₀..T, Φ (x t) ≤ c₂ * (T - T₀) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hT_ge₀ hint₁ intervalIntegrable_const
        fun t ht ↦ hc₂ ⟨x t, hx_mem t ht.1, rfl⟩
  have h1 : T⁻¹ * (I₀ + ∫ t in T₀..T, Φ (x t)) ≤ T⁻¹ * (|I₀| + |c₂| * (T - T₀)) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_abs_self I₀)
      (htail.trans (mul_le_mul_of_nonneg_right (le_abs_self c₂) (sub_nonneg.mpr hT_ge₀))))
      (inv_nonneg.mpr hT_pos.le)
  have hI : T⁻¹ * |I₀| ≤ |I₀| := by
    simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hT_ge₁) (abs_nonneg I₀)
  have hc : T⁻¹ * (|c₂| * (T - T₀)) ≤ |c₂| := by
    calc T⁻¹ * (|c₂| * (T - T₀)) ≤ T⁻¹ * (|c₂| * T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
            (inv_nonneg.mpr hT_pos.le)
      _ = |c₂| := by field_simp [hT_pos.ne']
  linarith [mul_add T⁻¹ |I₀| (|c₂| * (T - T₀))]
/-- Guarded lower-boundedness (`IsBoundedUnder (· ≥ ·)`) of
`PaperLib.Dynamics.AuxiliaryFunction.orbitalTimeAvg Φ x` along
`atTop` for eventually trapped trajectories. -/
theorem isBoundedUnder_ge_orbitalTimeAvg_of_eventually_mem {α : Type*} [TopologicalSpace α]
    {B : Set α} (hB : IsCompact B) {Φ : α → ℝ} (hΦ : ContinuousOn Φ B) {x : ℝ → α}
    (hx_cont : ContinuousOn x (Set.Ici 0)) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hint₀ : IntervalIntegrable (fun t ↦ Φ (x t)) volume 0 T₀)
    (hx_mem : ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    IsBoundedUnder (· ≥ ·) atTop (orbitalTimeAvg Φ x) := by
  obtain ⟨M, hM⟩ := isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ.neg hx_cont hT₀
    hint₀.neg hx_mem
  rw [Filter.eventually_map] at hM; refine ⟨-M, ?_⟩; rw [Filter.eventually_map]
  filter_upwards [hM] with T hT
  have hneg : orbitalTimeAvg (-Φ) x T ≤ M := hT
  rw [orbitalTimeAvg_neg] at hneg; linarith
private lemma isCoboundedUnder_le_orbitalTimeAvg_of_eventually_mem {α : Type*}
    [TopologicalSpace α] {B : Set α} (hB : IsCompact B) {Φ : α → ℝ} (hΦ : ContinuousOn Φ B)
    {x : ℝ → α} (hx_cont : ContinuousOn x (Set.Ici 0)) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hint₀ : IntervalIntegrable (fun t ↦ Φ (x t)) volume 0 T₀)
    (hx_mem : ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    IsCoboundedUnder (· ≤ ·) atTop (orbitalTimeAvg Φ x) := by
  obtain ⟨m, hm⟩ := isBoundedUnder_ge_orbitalTimeAvg_of_eventually_mem hB hΦ hx_cont hT₀ hint₀
    hx_mem
  rw [Filter.eventually_map] at hm; exact isCoboundedUnder_le_of_eventually_ge hm
private lemma integral_comp_mp {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have hmap : μ.map T = μ := hT.map_eq
  have hm := integral_map hT.measurable.aemeasurable (by rw [hmap]; exact hg)
  rw [hmap] at hm; exact hm.symm
private lemma integral_Ioc_flow_eq_mul {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {φ : Flow ℝ X} {B : Set X} (hB : IsCompact B)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    {μ : ProbabilityMeasure B} (hμ : μ ∈ semiflowInvariantProbMeasures φ B)
    (g : C(B, ℝ)) {T : ℝ} (hT : 0 < T) :
    ∫ x : B, (∫ t in (0 : ℝ)..T, g ⟨φ (max t 0) x.val, hB_inv _ (le_max_right _ _) x.property⟩)
        ∂(μ : Measure B) = T * ∫ x : B, g x ∂(μ : Measure B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  rcases isEmpty_or_nonempty B with hEmpty | _
  · simp [Measure.eq_zero_of_isEmpty (μ : Measure B)]
  have hmp := (mem_semiflowInvariantProbMeasures_iff_restrict hB.isClosed hB_inv).mp hμ
  let φpos : ℝ × B → B := fun p ↦ ⟨φ (max p.1 0) p.2.val, hB_inv _ (le_max_right _ _) p.2.property⟩
  have hφpos_cont : Continuous φpos :=
    (φ.continuous (continuous_fst.max continuous_const)
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  obtain ⟨Cg, hCg⟩ := isCompact_univ.bddAbove_image g.continuous.norm.continuousOn
  have hprod : Integrable (Function.uncurry fun t (x : B) ↦ g (φpos (t, x)))
      ((volume.restrict (Set.Ioc 0 T)).prod (μ : Measure B)) :=
    Integrable.of_bound (g.continuous.comp hφpos_cont).aestronglyMeasurable (max Cg 0)
      (Eventually.of_forall fun p ↦ (hCg ⟨φpos p, Set.mem_univ _, rfl⟩).trans (le_max_left _ _))
  have hlhs : ∫ x : B, (∫ t in (0 : ℝ)..T, g ⟨φ (max t 0) x.val, hB_inv _
      (le_max_right _ _) x.property⟩)
        ∂(μ : Measure B) = ∫ x : B, (∫ t in Set.Ioc 0 T, g (φpos (t, x))) ∂(μ : Measure B) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ intervalIntegral.integral_of_le hT.le)
  rw [hlhs, ← integral_integral_swap hprod]
  have hcongr : ∀ t ∈ Set.Ioc 0 T,
      ∫ x : B, g (φpos (t, x)) ∂(μ : Measure B) = ∫ x : B, g x ∂(μ : Measure B) := fun t ht ↦ by
    let φBt : B → B := fun x ↦ ⟨φ t x.val, hB_inv t ht.1.le x.property⟩
    have heq_t : (fun x : B ↦ g (φpos (t, x))) = fun x : B ↦ g (φBt x) := by
      ext x; simp [φpos, φBt, max_eq_left ht.1.le]
    rw [heq_t]; exact integral_comp_mp (hmp t ht.1.le) g.continuous.aestronglyMeasurable
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
    Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Cohomological invariance of long-time averages**: adding `lieDeriv f V` (`V ∈ C^1`) leaves
`PaperLib.Dynamics.AuxiliaryFunction.longTimeAvgReal` unchanged along any integral curve eventually
remaining in compact
`B`. -/
theorem longTimeAvgReal_add_lieDeriv {f : E → E} {Φ V : E → ℝ} {B : Set E} {x : ℝ → E}
    (hB : IsCompact B) (hΦ : Continuous Φ) (hV : ContDiff ℝ 1 V) (hf : Continuous f)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    longTimeAvgReal (fun y ↦ Φ y + lieDeriv f V y) x = longTimeAvgReal Φ x := by
  obtain ⟨T₀, hT₀, hmem⟩ := hx_mem
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have hint₀ := intervalIntegrable_comp_on hΦ.continuousOn hx_cont le_rfl hT₀
    fun _ _ ↦ Set.mem_univ _
  have heq : (fun T : ℝ ↦ orbitalTimeAvg (fun y ↦ Φ y + lieDeriv f V y) x T) =ᶠ[atTop]
      fun T : ℝ ↦ orbitalTimeAvg Φ x T + orbitalTimeAvg (lieDeriv f V) x T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact orbitalTimeAvg_add
      (intervalIntegrable_comp_on hΦ.continuousOn hx_cont le_rfl hT fun _ _ ↦ Set.mem_univ _)
      (intervalIntegrable_comp_on (continuous_lieDeriv hf hV).continuousOn hx_cont le_rfl hT
        fun _ _ ↦ Set.mem_univ _)
  rw [longTimeAvgReal_def, longTimeAvgReal_def, Filter.limsup_congr heq]
  exact limsup_add_tendsto_zero
    (isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ.continuousOn hx_cont hT₀ hint₀ hmem)
    (isCoboundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ.continuousOn hx_cont hT₀ hint₀
      hmem)
    (tendsto_orbitalTimeAvg_lieDeriv_zero hB hV hf hx_deriv ⟨T₀, hmem⟩)
private lemma longTimeAvgReal_le_of_eventually_le {α : Type*} [TopologicalSpace α] {B : Set α}
    (hB : IsCompact B) {Ψ : α → ℝ} (hΨ : ContinuousOn Ψ B) {x : ℝ → α}
    (hx_cont : ContinuousOn x (Set.Ici 0)) {T₀ U : ℝ} (hT₀ : 0 ≤ T₀)
    (hint₀ : IntervalIntegrable (fun t ↦ Ψ (x t)) volume 0 T₀)
    (hmem : ∀ t : ℝ, T₀ ≤ t → x t ∈ B) (hU : ∀ y ∈ B, Ψ y ≤ U) : longTimeAvgReal Ψ x ≤ U := by
  set J₀ : ℝ := ∫ t in (0 : ℝ)..T₀, Ψ (x t)
  have htend : Tendsto (fun T : ℝ ↦ (J₀ - U * T₀) / T + U) atTop (𝓝 U) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := U))
  rw [longTimeAvgReal_def, Filter.limsup_le_iff
    (isCoboundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΨ hx_cont hT₀ hint₀ hmem)
    (isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΨ hx_cont hT₀ hint₀ hmem)]
  intro y hy
  filter_upwards [eventually_gt_atTop (max T₀ 1), htend.eventually (Iio_mem_nhds hy)] with T hT hTy
  have hT_gt₀ : T₀ < T := lt_of_le_of_lt (le_max_left T₀ 1) hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT.le)
  have hint₁ := intervalIntegrable_comp_on hΨ hx_cont hT₀ hT_gt₀.le hmem
  have htail : ∫ t in T₀..T, Ψ (x t) ≤ U * (T - T₀) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hT_gt₀.le hint₁ intervalIntegrable_const
        fun t ht ↦ hU (x t) (hmem t ht.1)
  rw [orbitalTimeAvg_apply, ← intervalIntegral.integral_add_adjacent_intervals hint₀ hint₁]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (inv_nonneg.mpr hT_pos.le)
  |>.trans_eq
    (by field_simp [hT_pos.ne']; ring : T⁻¹ * (J₀ + U * (T - T₀)) = (J₀ - U * T₀) / T + U)).trans_lt
      hTy
/-- **Auxiliary-function upper bound for eventually trapped trajectories**: if `x'(t) = f(x(t))`
for `t ≥ 0`, `x(t) ∈ B` for `t ≥ T₀ ≥ 0` with `B` compact, and `Φ(y) + lieDeriv f V y ≤ U` on `B`,
then `longTimeAvgReal Φ x ≤ U`. -/
theorem longTimeAvgReal_le_of_eventually_mem_of_forall_le {f : E → E} {Φ V : E → ℝ} {B : Set E}
    {x : ℝ → E} {U : ℝ} (hB : IsCompact B) (hΦ : Continuous Φ) (hV : ContDiff ℝ 1 V)
    (hf : Continuous f) (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B)
    (hU : ∀ y ∈ B, Φ y + lieDeriv f V y ≤ U) : longTimeAvgReal Φ x ≤ U := by
  rw [← longTimeAvgReal_add_lieDeriv hB hΦ hV hf hx_deriv hx_mem]
  obtain ⟨T₀, hT₀, hmem⟩ := hx_mem
  have hΨ : Continuous fun y ↦ Φ y + lieDeriv f V y := hΦ.add (continuous_lieDeriv hf hV)
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  exact longTimeAvgReal_le_of_eventually_le hB hΨ.continuousOn hx_cont hT₀
    (intervalIntegrable_comp_on hΨ.continuousOn hx_cont le_rfl hT₀ fun _ _ ↦ Set.mem_univ _) hmem
    hU
/-- Nonnegativity certificate form `0 ≤ U - Φ y - lieDeriv f V y` on `B`. -/
theorem longTimeAvgReal_le_of_eventually_mem_of_sub_nonneg {f : E → E} {Φ V : E → ℝ} {B : Set E}
    {x : ℝ → E} {U : ℝ} (hB : IsCompact B) (hΦ : Continuous Φ) (hV : ContDiff ℝ 1 V)
    (hf : Continuous f) (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B)
    (hcert : ∀ y ∈ B, 0 ≤ U - Φ y - lieDeriv f V y) : longTimeAvgReal Φ x ≤ U :=
  longTimeAvgReal_le_of_eventually_mem_of_forall_le hB hΦ hV hf hx_deriv hx_mem
    fun y hy ↦ by linarith [hcert y hy]
/-- Supremum upper bound `longTimeAvgReal Φ x ≤ sSup ((Φ + lieDeriv f V) '' B)` on compact `B`. -/
theorem longTimeAvgReal_le_sSup_add_lieDeriv {f : E → E} {Φ V : E → ℝ} {B : Set E} {x : ℝ → E}
    (hB : IsCompact B) (hΦ : Continuous Φ) (hV : ContDiff ℝ 1 V) (hf : Continuous f)
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → x t ∈ B) :
    longTimeAvgReal Φ x ≤ sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B) := by
  have hΨ : Continuous (fun y ↦ Φ y + lieDeriv f V y) := hΦ.add (continuous_lieDeriv hf hV)
  exact longTimeAvgReal_le_of_eventually_mem_of_forall_le hB hΦ hV hf hx_deriv hx_mem
    fun y hy ↦ le_csSup (hB.image hΨ).bddAbove ⟨y, hy, rfl⟩
/-- **Pointwise upper bound on trajectories remaining in `B` for all `t ≥ 0`** (requiring
continuity of `Φ` and `f` only on `B`). -/
theorem longTimeAvgReal_le_of_forall_mem_of_forall_le {f : E → E} {Φ V : E → ℝ} {B : Set E}
    {x : ℝ → E} {U : ℝ} (hB : IsCompact B) (hΦ : ContinuousOn Φ B) (hV : ContDiff ℝ 1 V)
    (hf : ContinuousOn f B) (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hx_mem : ∀ t : ℝ, 0 ≤ t → x t ∈ B) (hU : ∀ y ∈ B, Φ y + lieDeriv f V y ≤ U) :
    longTimeAvgReal Φ x ≤ U := by
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have hv := tendsto_sub_div_atTop_zero_of_eventually_mem hB hV.continuous.continuousOn ⟨0, hx_mem⟩
  rw [longTimeAvgReal_def, Filter.limsup_le_iff
    (isCoboundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ hx_cont le_rfl
      IntervalIntegrable.refl hx_mem)
    (isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ hx_cont le_rfl
      IntervalIntegrable.refl hx_mem)]
  intro y hy
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hv.eventually (Metric.ball_mem_nhds 0 (sub_pos.mpr hy))] with T hT hTv
  rw [Real.dist_eq, sub_zero] at hTv
  have hΦ_int := intervalIntegrable_comp_on hΦ hx_cont le_rfl hT.le hx_mem
  have hL_int := intervalIntegrable_comp_on (continuousOn_lieDeriv hf hV) hx_cont le_rfl hT.le
    hx_mem
  have hftc := orbitalTimeAvg_lieDeriv_eq_sub_div hT hV
    (hf.mono (by rintro _ ⟨t, ht, rfl⟩; exact hx_mem t ht.1)) (fun t ht ↦ hx_deriv t ht.1)
  have hi := intervalIntegral.integral_mono_on hT.le (hΦ_int.add hL_int)
    intervalIntegrable_const fun t ht ↦ hU (x t) (hx_mem t ht.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hsum_le : orbitalTimeAvg (fun z ↦ Φ z + lieDeriv f V z) x T ≤ U :=
    (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel_left₀ hT.ne' U)
  rw [orbitalTimeAvg_add hΦ_int hL_int, hftc] at hsum_le; linarith [(abs_lt.mp hTv).1]
/-- Flow trajectory upper bound `flowLongTimeAvg φ Φ x₀ ≤ sSup ((Φ + lieDeriv f V) '' B)` for
`x₀ ∈ B` on compact forward-invariant `B`. -/
theorem flowLongTimeAvg_le_sSup_add_lieDeriv {φ : Flow ℝ E} {f : E → E} {Φ V : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hV : ContDiff ℝ 1 V) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {x₀ : E} (hx₀ : x₀ ∈ B) :
    flowLongTimeAvg φ Φ x₀ ≤ sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B) := by
  have hbdd := (hB.image_of_continuousOn (hΦ.add (continuousOn_lieDeriv hf hV))).bddAbove
  exact longTimeAvgReal_le_of_forall_mem_of_forall_le hB hΦ hV hf (hφ_deriv x₀ hx₀)
    (fun t ht ↦ hB_inv t ht hx₀) fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
/-- Explicit lower-boundedness guard (`BddBelow`) for the auxiliary-function infimum over `C^1(E)`
on nonempty compact forward-invariant `B`. -/
theorem bddBelow_range_sSup_add_lieDeriv {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    BddBelow (Set.range fun V : {V : E → ℝ // ContDiff ℝ 1 V} ↦
      sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B)) := by
  refine ⟨flowLongTimeAvg φ Φ hB_ne.some, ?_⟩; rintro _ ⟨V, rfl⟩
  exact flowLongTimeAvg_le_sSup_add_lieDeriv hB hB_inv hΦ V.property hf hφ_deriv hB_ne.some_mem
/-- Trajectory-free upper bound `maxLongTimeAvgOn φ B Φ ≤ sSup ((Φ + lieDeriv f V) '' B)` on
nonempty compact forward-invariant `B`. -/
theorem maxLongTimeAvgOn_le_sSup_add_lieDeriv {φ : Flow ℝ E} {f : E → E} {Φ V : E → ℝ}
    {B : Set E} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B) (hV : ContDiff ℝ 1 V)
    (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    maxLongTimeAvgOn φ B Φ ≤ sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B) := by
  rw [maxLongTimeAvgOn_def]; refine csSup_le (hB_ne.image _) ?_; rintro _ ⟨x₀, hx₀, rfl⟩
  exact flowLongTimeAvg_le_sSup_add_lieDeriv hB hB_inv hΦ hV hf hφ_deriv hx₀
/-- **Weak duality for trajectories**: `maxLongTimeAvgOn φ B Φ` is at most the infimum of
`sSup ((Φ + lieDeriv f V) '' B)` over all `V ∈ C^1(E, ℝ)`. -/
theorem maxLongTimeAvgOn_le_iInf {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    maxLongTimeAvgOn φ B Φ ≤
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) := by
  have : Nonempty {V : E → ℝ // ContDiff ℝ 1 V} := ⟨⟨0, contDiff_const⟩⟩
  exact le_ciInf fun V ↦ maxLongTimeAvgOn_le_sSup_add_lieDeriv hB hB_ne hB_inv hΦ V.property hf
      hφ_deriv
/-- Every semiflow-invariant Borel probability measure `μ` on compact forward-invariant `B`
annihilates all Lie derivatives `lieDeriv f V` (`V ∈ C^1(E, ℝ)`). -/
theorem integral_lieDeriv_eq_zero_of_mem_semiflowInvariant
    [MeasurableSpace E] [BorelSpace E] {φ : Flow ℝ E} {f : E → E} {V : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hV : ContDiff ℝ 1 V)
    (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {μ : ProbabilityMeasure B} (hμ : μ ∈ semiflowInvariantProbMeasures φ B) :
    ∫ x : B, lieDeriv f V x ∂(μ : Measure B) = 0 := by
  rcases isEmpty_or_nonempty B with hEmpty | _
  · simp [Measure.eq_zero_of_isEmpty (μ : Measure B)]
  let gB : C(B, ℝ) := ⟨fun x : B ↦ lieDeriv f V x.val,
    (continuousOn_lieDeriv hf hV).comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  obtain ⟨MV, hMV⟩ := (hB.image_of_continuousOn hV.continuous.continuousOn.abs).bddAbove
  have hMV0 : 0 ≤ MV :=
    (abs_nonneg _).trans (hMV ⟨(Classical.arbitrary B).val, (Classical.arbitrary B).property, rfl⟩)
  set d : ℝ := |∫ x : B, lieDeriv f V x ∂(μ : Measure B)|
  have hd_le : ∀ T : ℝ, 0 < T → T * d ≤ 2 * MV := fun T hT ↦ by
    let φpos : ℝ → B → B := fun t x ↦ ⟨φ (max t 0) x.val, hB_inv _ (le_max_right _ _) x.property⟩
    have hswap := integral_Ioc_flow_eq_mul hB hB_inv hμ gB hT
    have hftc_x : ∀ x : B, ∫ t in (0 : ℝ)..T, gB (φpos t x) = V (φ T x.val) - V x.val := fun x ↦ by
      have heq_int : ∫ t in (0 : ℝ)..T, gB (φpos t x) =
          ∫ t in (0 : ℝ)..T, lieDeriv f V (φ t x.val) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht; simp [gB, φpos, max_eq_left ht.1]
      have hftc := orbitalTimeAvg_lieDeriv_eq_sub_div hT hV
        (hf.mono (by rintro _ ⟨t, ht, rfl⟩; exact hB_inv t ht.1 x.property))
        (fun t ht ↦ hφ_deriv x.val x.property t ht.1)
      rw [orbitalTimeAvg_apply, Flow.map_zero_apply] at hftc; rw [heq_int]
      have hmul := congrArg (T * ·) hftc
      field_simp [hT.ne'] at hmul; exact hmul
    have heq_int := hswap.symm.trans (integral_congr_ae (Eventually.of_forall hftc_x))
    have hnorm := norm_integral_le_of_norm_le_const (μ := (μ : Measure B)) (C := 2 * MV)
      (f := fun x : B ↦ V (φ T x.val) - V x.val) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans ((add_le_add (hMV ⟨φ T x.val, hB_inv T hT.le x.property, rfl⟩)
          (hMV ⟨x.val, x.property, rfl⟩)).trans_eq (by ring)))
    rw [← heq_int, probReal_univ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hT] at hnorm
    exact hnorm
  by_contra hne; have hd_pos : 0 < d := abs_pos.mpr hne
  have hle := hd_le ((2 * MV + 1) / d) (div_pos (by positivity) hd_pos)
  rw [div_mul_cancel₀ _ hd_pos.ne'] at hle; linarith
/-- **Weak duality for invariant probability measures** on compact forward-invariant `B`. -/
theorem integral_le_iInf_of_mem_semiflowInvariantProbMeasures [MeasurableSpace E] [BorelSpace E]
    {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {μ : ProbabilityMeasure B} (hμ : μ ∈ semiflowInvariantProbMeasures φ B) :
    ∫ x : B, Φ x ∂(μ : Measure B) ≤
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : Nonempty {V : E → ℝ // ContDiff ℝ 1 V} := ⟨⟨0, contDiff_const⟩⟩
  let _ := hB_ne; refine le_ciInf fun V ↦ ?_
  have hz := integral_lieDeriv_eq_zero_of_mem_semiflowInvariant hB hB_inv V.property hf
    hφ_deriv hμ
  have hΦ_int : Integrable (fun x : B ↦ Φ x.val) (μ : Measure B) :=
    (hΦ.comp_continuous continuous_subtypeVal fun x ↦ x.property).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL_int : Integrable (fun x : B ↦ lieDeriv f V.val x.val) (μ : Measure B) :=
    ((continuousOn_lieDeriv hf V.property).comp_continuous continuous_subtypeVal
      fun x ↦ x.property).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbdd := (hB.image_of_continuousOn (hΦ.add (continuousOn_lieDeriv hf V.property))).bddAbove
  rw [← add_zero (∫ x : B, Φ x.val ∂(μ : Measure B)), ← hz, ← integral_add hΦ_int hL_int]
  exact (integral_mono (hΦ_int.add hL_int) (integrable_const _)
    fun x ↦ le_csSup hbdd ⟨x.val, x.property, rfl⟩).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]; rfl)
/-- Supremum form of weak duality for semiflow-invariant probability measures (when nonempty). -/
theorem sSup_integral_semiflowInvariantProbMeasures_le_iInf [MeasurableSpace E] [BorelSpace E]
    {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E} (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    (hM_ne : (semiflowInvariantProbMeasures φ B).Nonempty) :
    sSup ((fun μ : ProbabilityMeasure B ↦ ∫ x : B, Φ x ∂(μ : Measure B)) ''
      semiflowInvariantProbMeasures φ B) ≤
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) := by
  refine csSup_le (hM_ne.image _) ?_; rintro _ ⟨μ, hμ, rfl⟩
  exact integral_le_iInf_of_mem_semiflowInvariantProbMeasures hB hB_ne hB_inv hΦ hf hφ_deriv hμ
/-- **Convexity of `V ↦ sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B)`** on `C^1(E, ℝ)`. -/
theorem sSup_add_lieDeriv_combo_le {f : E → E} {Φ V₁ V₂ : E → ℝ} {B : Set E} {a b : ℝ}
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hΦ : ContinuousOn Φ B) (hf : ContinuousOn f B)
    (hV₁ : ContDiff ℝ 1 V₁) (hV₂ : ContDiff ℝ 1 V₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sSup ((fun y ↦ Φ y + lieDeriv f (a • V₁ + b • V₂) y) '' B) ≤
      a * sSup ((fun y ↦ Φ y + lieDeriv f V₁ y) '' B) +
        b * sSup ((fun y ↦ Φ y + lieDeriv f V₂ y) '' B) := by
  have hbdd₁ := (hB.image_of_continuousOn (hΦ.add (continuousOn_lieDeriv hf hV₁))).bddAbove
  have hbdd₂ := (hB.image_of_continuousOn (hΦ.add (continuousOn_lieDeriv hf hV₂))).bddAbove
  refine csSup_le (hB_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩; dsimp only
  rw [lieDeriv_add f ((hV₁.differentiable one_ne_zero y).const_smul a)
    ((hV₂.differentiable one_ne_zero y).const_smul b), lieDeriv_smul, lieDeriv_smul,
    show Φ y + (a * lieDeriv f V₁ y + b * lieDeriv f V₂ y) =
      a * (Φ y + lieDeriv f V₁ y) + b * (Φ y + lieDeriv f V₂ y) by linear_combination -Φ y * hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨y, hy, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup hbdd₂ ⟨y, hy, rfl⟩) hb)
end UpperBoundsAndWeakDuality

/-! ### 5. Infinitesimal Invariance and Tobasco–Goluskin–Doering Strong Min-Max Duality -/

section StrongMinMaxDuality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private lemma exists_lipschitz_contDiff_cutoff_on_compact {f : E → E} (hf : ContDiff ℝ 1 f)
    {B : Set E} (hB : IsCompact B) :
    ∃ (f_cut : E → E) (K : ℝ≥0),
      LipschitzWith K f_cut ∧ ContDiff ℝ 1 f_cut ∧ ∀ x ∈ B, f_cut x = f x := by
  obtain ⟨R₀, hR₀⟩ :=
    (hB.image toEuclidean.continuous).isBounded.subset_closedBall (toEuclidean (0 : E))
  let R : ℝ := max R₀ 0 + 1
  let c : ContDiffBump (toEuclidean (0 : E)) :=
    { rIn := R, rOut := R + 1, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let χ : E → ℝ := fun x ↦ c (toEuclidean x)
  let f_cut : E → E := fun x ↦ χ x • f x
  have hf_cut : ContDiff ℝ 1 f_cut := ((c.contDiff (n := 1)).comp toEuclidean.contDiff).smul hf
  have hf_eq : ∀ x ∈ B, f_cut x = f x := fun x hx ↦ by
    have hx_ball : toEuclidean x ∈ Metric.closedBall (toEuclidean (0 : E)) R :=
      Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith [le_max_left R₀ 0])
        (hR₀ ⟨x, hx, rfl⟩)
    simp [f_cut, χ, c.one_of_mem_closedBall hx_ball]
  have hzero_out : ∀ x ∉ Euclidean.closedBall (0 : E) (R + 1), fderiv ℝ f_cut x = 0 := by
    intro x hx
    have hev : f_cut =ᶠ[𝓝 x] (0 : E → E) := by
      filter_upwards [Euclidean.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have hy_zero : c (toEuclidean y) = 0 := by
        rw [← Function.notMem_support, c.support_eq]
        exact fun hb ↦ hy (Euclidean.ball_subset_closedBall hb)
      simp [f_cut, χ, hy_zero]
    rw [hev.fderiv_eq]; simp
  obtain ⟨K, hK⟩ := (Euclidean.isCompact_closedBall (x := (0 : E)) (r := R + 1)).image
    (hf_cut.continuous_fderiv one_ne_zero).nnNorm |>.bddAbove
  refine ⟨f_cut, K, lipschitzWith_of_nnNorm_fderiv_le (hf_cut.differentiable one_ne_zero)
    fun x ↦ ?_, hf_cut, hf_eq⟩
  by_cases hx : x ∈ Euclidean.closedBall (0 : E) (R + 1)
  · exact hK ⟨x, hx, rfl⟩
  · rw [hzero_out x hx, nnNorm_zero]; exact zero_le
private lemma flowOfLipschitz_eq_on_forward_invariant {φ : Flow ℝ E} {f f_cut : E → E} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f_cut) {B : Set E} (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hf_eq : ∀ x ∈ B, f_cut x = f x)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {x : E} (hx : x ∈ B) {t : ℝ} (ht : 0 ≤ t) :
    φ t x = TauCeti.flowOfLipschitz f_cut hf_lip t x := by
  have hγ : IsIntegralCurveOn (fun s ↦ φ s x) (fun _ z ↦ f_cut z) (Set.Icc 0 t) := fun s hs ↦ by
    dsimp only; rw [hf_eq (φ s x) (hB_inv s hs.1 hx)]; exact (hφ_deriv x hx s hs.1).hasDerivWithinAt
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hf_lip hγ (by rw [Set.uIcc_of_le ht])
  rwa [Flow.map_zero_apply] at heq
private lemma lieDeriv_comp_flowOfLipschitz_eq {f_cut : E → E} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f_cut) (hf_cut : ContDiff ℝ 1 f_cut)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) (x : E) :
    lieDeriv f_cut (fun y ↦ g (TauCeti.flowOfLipschitz f_cut hf_lip t y)) x =
      lieDeriv f_cut g (TauCeti.flowOfLipschitz f_cut hf_lip t x) := by
  set ψ : Flow ℝ E := TauCeti.flowOfLipschitz f_cut hf_lip
  have hdiff_ψ := TauCeti.differentiable_flowOfLipschitz_apply hf_lip hf_cut t x
  have hvel0 : HasDerivAt (fun s ↦ ψ s x) (f_cut x) 0 := by
    simpa only [Flow.map_zero_apply] using TauCeti.hasDerivAt_flowOfLipschitz hf_lip x 0
  have hvelt : HasDerivAt (fun s ↦ ψ s (ψ t x)) (f_cut (ψ t x)) 0 := by
    simpa only [Flow.map_zero_apply] using TauCeti.hasDerivAt_flowOfLipschitz hf_lip (ψ t x) 0
  change fderiv ℝ (g ∘ ψ t) x (f_cut x) = fderiv ℝ g (ψ t x) (f_cut (ψ t x))
  rw [fderiv_comp x (hg.differentiable one_ne_zero (ψ t x)) hdiff_ψ,
    ContinuousLinearMap.comp_apply, Flow.fderiv_apply_of_hasDerivAt hvel0 hvelt hdiff_ψ]
variable [MeasurableSpace E] [BorelSpace E]
/-- **Echeverria's Infinitesimal Invariance Characterization**: on a compact forward-invariant set
`B` in a finite-dimensional real normed space `E`, a Borel probability measure `μ` on `B` belongs
to `PaperLib.Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B` if and only if `∫_B
lieDeriv f V
dμ = 0` for every
`V ∈ C^1(E, ℝ)`. -/
theorem mem_semiflowInvariant_iff_integral_lieDeriv_eq_zero
    {φ : Flow ℝ E} {f : E → E} {B : Set E} (hf : ContDiff ℝ 1 f) (hB : IsCompact B)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t)
    {μ : ProbabilityMeasure B} :
    μ ∈ semiflowInvariantProbMeasures φ B ↔
      ∀ V : E → ℝ, ContDiff ℝ 1 V → ∫ x : B, lieDeriv f V x ∂(μ : Measure B) = 0 := by
  refine ⟨fun hμ V hV ↦ integral_lieDeriv_eq_zero_of_mem_semiflowInvariant hB hB_inv
    hV hf.continuous.continuousOn hφ_deriv hμ, fun hann ↦ ?_⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  rcases isEmpty_or_nonempty B with hEmpty | _
  · exfalso
    have h1 : (μ : Measure B) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hEmpty, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨f_cut, K, hf_lip, hf_cut, hf_eq⟩ := exists_lipschitz_contDiff_cutoff_on_compact hf hB
  set ψ : Flow ℝ E := TauCeti.flowOfLipschitz f_cut hf_lip
  have hann_cut : ∀ V : E → ℝ, ContDiff ℝ 1 V →
      ∫ x : B, lieDeriv f_cut V x ∂(μ : Measure B) = 0 := fun V hV ↦ by
    have hcongr : (fun x : B ↦ lieDeriv f_cut V x.val) = fun x : B ↦ lieDeriv f V x.val :=
      funext fun x ↦ lieDeriv_congr_of_eq V (hf_eq x.val x.property)
    rw [hcongr, hann V hV]
  have hint_c1 : ∀ g : E → ℝ, ContDiff ℝ 1 g → ∀ t : ℝ, 0 ≤ t →
      ∫ x : B, g (φ t x.val) ∂(μ : Measure B) = ∫ x : B, g x.val ∂(μ : Measure B) :=
          fun g hg t ht ↦ by
    let F : ℝ → ℝ := fun s ↦ ∫ x : B, g (ψ s x.val) ∂(μ : Measure B)
    have hψ_sub : ∀ s : ℝ, Continuous (fun x : B ↦ ψ s x.val) := fun _ ↦
      ψ.continuous continuous_const continuous_subtypeVal
    have hd : ∀ t₀ : ℝ, HasDerivAt F 0 t₀ := fun t₀ ↦ by
      let Kloc : Set E := (Function.uncurry ψ) '' (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ B)
      have hKloc : IsCompact Kloc :=
        (isCompact_Icc.prod hB).image (ψ.continuous continuous_fst continuous_snd)
      obtain ⟨Mloc, hMloc⟩ :=
        (hKloc.image (continuous_lieDeriv hf_cut.continuous hg).norm).bddAbove
      have hpar := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s (x : B) ↦ g (ψ s x.val)) (F' := fun s (x : B) ↦ lieDeriv f_cut g (ψ s x.val))
        (bound := fun _ : B ↦ max Mloc 0) (s := Metric.ball t₀ 1) (x₀ := t₀) (μ := (μ : Measure B))
        (Metric.ball_mem_nhds t₀ zero_lt_one)
        (Eventually.of_forall fun s ↦ (hg.continuous.comp (hψ_sub s)).aestronglyMeasurable)
        ((hg.continuous.comp (hψ_sub t₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_lieDeriv hf_cut.continuous hg).comp (hψ_sub t₀)).aestronglyMeasurable)
        (Eventually.of_forall fun x s hs ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          exact (hMloc ⟨ψ s x.val, ⟨(s, x.val), ⟨⟨by linarith [(abs_lt.mp hs).1],
            by linarith [(abs_lt.mp hs).2]⟩, x.property⟩, rfl⟩, rfl⟩).trans (le_max_left _ _))
        (integrable_const (max Mloc 0))
        (Eventually.of_forall fun x s _ ↦
          hasDerivAt_comp_lieDeriv (TauCeti.hasDerivAt_flowOfLipschitz hf_lip x.val s)
            (hg.differentiable one_ne_zero (ψ s x.val)))
      have hVt : ContDiff ℝ 1 (fun y ↦ g (ψ t₀ y)) :=
        hg.comp (TauCeti.contDiff_flowOfLipschitz_apply 0 f_cut hf_lip (by simpa using hf_cut) t₀)
      have heq_int : ∫ x : B, lieDeriv f_cut g (ψ t₀ x.val) ∂(μ : Measure B) = 0 := by
        rw [show (fun x : B ↦ lieDeriv f_cut g (ψ t₀ x.val)) =
            fun x : B ↦ lieDeriv f_cut (fun y ↦ g (ψ t₀ y)) x.val from
          funext fun x ↦ (lieDeriv_comp_flowOfLipschitz_eq hf_lip hf_cut hg t₀ x.val).symm,
          hann_cut _ hVt]
      simpa only [heq_int] using hpar.2
    have hconst :=
      is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have hFt : F t = ∫ x : B, g (φ t x.val) ∂(μ : Measure B) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [flowOfLipschitz_eq_on_forward_invariant hf_lip hB_inv hf_eq hφ_deriv x.property ht])
    exact hFt.symm.trans (hconst.trans (by simp [F, Flow.map_zero_apply]))
  let A : Subalgebra ℝ C(B, ℝ) :=
    { carrier := {h : C(B, ℝ) | ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ ∀ x : B, h x = g x.val}
      mul_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ ↦
        ⟨g₁ * g₂, hg₁.mul hg₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
      add_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ ↦
        ⟨g₁ + g₂, hg₁.add hg₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
      zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
      algebraMap_mem' := fun r ↦ ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩ }
  have hsep : A.SeparatesPoints := fun x₁ x₂ hne ↦ by
    have hdiff_ne : (x₁ : E) - (x₂ : E) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨ℓ, _, hℓ_eval⟩ :=
      exists_dual_vector ℝ ((x₁ : E) - (x₂ : E)) (norm_ne_zero_iff.mpr hdiff_ne)
    let hℓ : C(B, ℝ) := ⟨fun x : B ↦ ℓ x.val, ℓ.continuous.comp continuous_subtypeVal⟩
    refine ⟨hℓ, ⟨hℓ, ⟨ℓ, ℓ.contDiff, fun _ ↦ rfl⟩, rfl⟩, fun heq ↦ hdiff_ne ?_⟩
    have hsub : ℓ ((x₁ : E) - (x₂ : E)) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    rw [hℓ_eval] at hsub; exact norm_eq_zero.mp (by simpa using hsub)
  have habs_int : ∀ {u₁ u₂ : B → ℝ} {c : ℝ}, Continuous u₁ → Continuous u₂ →
      (∀ x : B, |u₁ x - u₂ x| ≤ c) →
      |∫ x : B, u₁ x ∂(μ : Measure B) - ∫ x : B, u₂ x ∂(μ : Measure B)| ≤ c := by
    intro u₁ u₂ c hc₁ hc₂ hbd
    rw [← integral_sub (hc₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hn := norm_integral_le_of_norm_le_const (μ := (μ : Measure B)) (C := c)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at hn
  rw [mem_semiflowInvariantProbMeasures_iff_restrict hB.isClosed hB_inv]; intro t ht
  let φB : B → B := fun x ↦ ⟨φ t x.val, hB_inv t ht x.property⟩
  have hφB_cont : Continuous φB :=
    (φ.continuous continuous_const continuous_subtypeVal).subtype_mk _
  rw [← mem_invariantProbMeasures_iff, mem_invariantProbMeasures_iff_forall_integral_eq hφB_cont]
  intro k; by_contra hne_int
  set δ : ℝ := |∫ x : B, k (φB x) ∂(μ : Measure B) - ∫ x : B, k x ∂(μ : Measure B)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne_int)
  obtain ⟨⟨gB, g, hg_diff, hg_eq⟩, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep k k.continuous
      (δ / 3) (by positivity)
  have h1 := habs_int (u₁ := fun x ↦ k (φB x)) (u₂ := fun x ↦ g (φ t x.val)) (c := δ / 3)
    (k.continuous.comp hφB_cont)
    (hg_diff.continuous.comp (φ.continuous continuous_const continuous_subtypeVal)) fun x ↦ by
      have hgx : ‖gB (φB x) - k (φB x)‖ < δ / 3 := hg_approx (φB x)
      rw [hg_eq (φB x), Real.norm_eq_abs, abs_sub_comm] at hgx; exact hgx.le
  have h2 := habs_int (u₁ := fun x ↦ g x.val) (u₂ := fun x ↦ k x) (c := δ / 3)
    (hg_diff.continuous.comp continuous_subtypeVal) k.continuous fun x ↦ by
      have hgx : ‖gB x - k x‖ < δ / 3 := hg_approx x
      rw [hg_eq x, Real.norm_eq_abs] at hgx; exact hgx.le
  have htri : δ ≤ |∫ x : B, k (φB x) ∂(μ : Measure B) - ∫ x : B, g (φ t x.val) ∂(μ : Measure B)| +
      |∫ x : B, g x.val ∂(μ : Measure B) - ∫ x : B, k x ∂(μ : Measure B)| := by
    dsimp only [δ]; rw [← hint_c1 g hg_diff t ht]; exact abs_sub_le _ _ _
  linarith
private lemma exists_mem_semiflowInvariantProbMeasures_ge_iInf
    {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E} (hf : ContDiff ℝ 1 f)
    (hB : IsCompact B) (hB_ne : B.Nonempty) (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B)
    (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ μ₀ ∈ semiflowInvariantProbMeasures φ B,
      (⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B)) ≤
        ∫ x : B, Φ x ∂(μ₀ : Measure B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB; have : Nonempty B := hB_ne.to_subtype
  set βstar : ℝ :=
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B)
  have hbdd_below :=
    bddBelow_range_sSup_add_lieDeriv hB hB_ne hB_inv hΦ hf.continuous.continuousOn hφ_deriv
  let ΦB : C(B, ℝ) :=
      ⟨fun x : B ↦ Φ x.val, hΦ.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  let W : Submodule ℝ C(B, ℝ) :=
    { carrier := {w : C(B, ℝ) | ∃ V : E → ℝ, ContDiff ℝ 1 V ∧ ∀ x : B, w x = lieDeriv f V x.val}
      add_mem' := fun ⟨V₁, hV₁, h₁⟩ ⟨V₂, hV₂, h₂⟩ ↦ ⟨V₁ + V₂, hV₁.add hV₂, fun x ↦ by
        rw [add_apply, h₁ x, h₂ x,
          ← lieDeriv_add f (hV₁.differentiable one_ne_zero x.val)
            (hV₂.differentiable one_ne_zero x.val)]⟩
      zero_mem' := ⟨0, contDiff_const, fun _ ↦ by simp⟩
      smul_mem' := by rintro c _ ⟨V, hV, h⟩; exact ⟨c • V, hV.const_smul c, fun x ↦ by
        rw [smul_apply, smul_eq_mul, h x, ← lieDeriv_smul]⟩ }
  let Uneg : Set C(B, ℝ) := {h : C(B, ℝ) | ∀ x : B, h x < βstar}
  let Taff : Set C(B, ℝ) := (fun w : C(B, ℝ) ↦ ΦB + w) '' (W : Set C(B, ℝ))
  have hU_conv : Convex ℝ Uneg := fun h₁ hh₁ h₂ hh₂ a b ha hb hab x ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hh₂ x
    · linarith [mul_lt_mul_of_pos_left (hh₁ x) ha_pos, mul_le_mul_of_nonneg_left (hh₂ x).le hb,
        show a * βstar + b * βstar = βstar by linear_combination βstar * hab]
  have hU_open : IsOpen Uneg := by
    rw [Metric.isOpen_iff]; intro h hh
    obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      h.continuous.continuousOn
    refine ⟨βstar - h xmax, sub_pos.mpr (hh xmax), fun k hk x ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hk
    have hkx : |k x - h x| ≤ ‖k - h‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (k - h) x
    have hx_le : h x ≤ h xmax := hmax (Set.mem_univ x)
    linarith [hx_le, (abs_le.mp hkx).2]
  have hT_conv : Convex ℝ Taff := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b _ _ hab
    refine ⟨a • w₁ + b • w₂, W.add_mem (W.smul_mem a hw₁) (W.smul_mem b hw₂), ?_⟩
    ext x; simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination ΦB x * hab.symm
  have hdisj : Disjoint Uneg Taff := by
    rw [Set.disjoint_left]; rintro h hh ⟨w, ⟨V, hV, hw⟩, rfl⟩
    have hle_sup : βstar ≤ sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B) :=
      ciInf_le hbdd_below ⟨V, hV⟩
    obtain ⟨y₀, hy₀, hymax⟩ := hB.exists_isMaxOn hB_ne
      (hΦ.add (continuousOn_lieDeriv hf.continuous.continuousOn hV))
    have hsup_eq : sSup ((fun y ↦ Φ y + lieDeriv f V y) '' B) ≤ Φ y₀ + lieDeriv f V y₀ := by
      refine csSup_le (hB_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩; exact hymax hy
    have hlt : Φ y₀ + lieDeriv f V y₀ < βstar := by
      simpa [add_apply, ΦB, hw ⟨y₀, hy₀⟩] using hh ⟨y₀, hy₀⟩
    linarith
  obtain ⟨Λ, u, hΛ_lt, hΛ_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hT_conv hdisj
  have hΛ_W : ∀ w ∈ W, Λ w = 0 := fun w hw ↦ by
    by_contra hne
    let r : ℝ := (u - Λ ΦB - 1) / Λ w
    have hge := hΛ_ge (ΦB + r • w) ⟨r • w, W.smul_mem r hw, rfl⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hge; linarith
  have hu_le : u ≤ Λ ΦB := by simpa using hΛ_ge (ΦB + 0) ⟨0, W.zero_mem, rfl⟩
  let h₀ : C(B, ℝ) := ContinuousMap.const B (βstar - 1)
  have hh₀ : h₀ ∈ Uneg := fun _ ↦ by simp [h₀]
  have hΛ_pos : ∀ h : C(B, ℝ), (∀ x : B, 0 ≤ h x) → 0 ≤ Λ h := fun h hh_nn ↦ by
    by_contra hneg; push Not at hneg
    let R : ℝ := max 0 ((u - Λ h₀ + 1) / (-Λ h))
    have hmem : h₀ - R • h ∈ Uneg := fun x ↦ by
      have hx : 0 ≤ R * h x := mul_nonneg (le_max_left _ _) (hh_nn x)
      simp only [sub_apply, smul_apply, smul_eq_mul, h₀,
        ContinuousMap.const_apply]; linarith
    have hlt := hΛ_lt (h₀ - R • h) hmem
    rw [map_sub, map_smul, smul_eq_mul] at hlt
    have hmul : u - Λ h₀ + 1 ≤ -(R * Λ h) := by
      simpa [mul_neg] using
        (div_le_iff₀ (neg_pos.mpr hneg)).mp (le_max_right 0 ((u - Λ h₀ + 1) / (-Λ h)))
    linarith
  have hΛ_one_pos : 0 < Λ 1 := by
    rcases (hΛ_pos 1 fun _ ↦ zero_le_one).eq_or_lt with hzero | hpos
    · exfalso
      have hall_zero : ∀ k : C(B, ℝ), Λ k = 0 := fun k ↦ by
        have hnk : ∀ x : B, |k x| ≤ ‖k‖ := fun x ↦ by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm k x
        have h1 : 0 ≤ Λ (‖k‖ • (1 : C(B, ℝ)) - k) := hΛ_pos _ fun x ↦ by
          simp only [sub_apply, smul_apply, one_apply,
            smul_eq_mul, mul_one, sub_nonneg]
          exact (le_abs_self (k x)).trans (hnk x)
        have h2 : 0 ≤ Λ (k + ‖k‖ • (1 : C(B, ℝ))) := hΛ_pos _ fun x ↦ by
          simp only [add_apply, smul_apply, one_apply,
            smul_eq_mul, mul_one]; linarith [neg_abs_le (k x), hnk x]
        rw [map_sub, map_smul, smul_eq_mul, ← hzero, mul_zero, zero_sub] at h1
        rw [map_add, map_smul, smul_eq_mul, ← hzero, mul_zero, add_zero] at h2; linarith
      have hlt0 := hΛ_lt h₀ hh₀
      rw [hall_zero h₀] at hlt0; rw [hall_zero ΦB] at hu_le; linarith
    · exact hpos
  have hβ_le : βstar ≤ (Λ 1)⁻¹ * Λ ΦB := by
    have hmul_le : βstar * Λ 1 ≤ u := by
      by_contra hgt; push Not at hgt
      let ε : ℝ := (βstar * Λ 1 - u) / (2 * Λ 1)
      have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
      have hlt := hΛ_lt ((βstar - ε) • (1 : C(B, ℝ))) fun _ ↦ by
        simp only [smul_apply, one_apply, smul_eq_mul, mul_one]
        linarith
      rw [map_smul, smul_eq_mul] at hlt
      have heq : (βstar - ε) * Λ 1 = (βstar * Λ 1 + u) / 2 := by
        dsimp only [ε]; field_simp [hΛ_one_pos.ne']; ring
      linarith
    calc βstar = (Λ 1)⁻¹ * (βstar * Λ 1) := by field_simp [hΛ_one_pos.ne']
      _ ≤ (Λ 1)⁻¹ * u := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hΛ_one_pos.le)
      _ ≤ (Λ 1)⁻¹ * Λ ΦB := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hΛ_one_pos.le)
  let Λ₀ : C_c(B, ℝ) →ₚ[ℝ] ℝ :=
    { toFun g := (Λ 1)⁻¹ * Λ g.toContinuousMap
      map_add' g₁ g₂ := by
        change (Λ 1)⁻¹ * Λ (g₁.toContinuousMap + g₂.toContinuousMap) = _; rw [map_add, mul_add]
      map_smul' c g := by
        change (Λ 1)⁻¹ * Λ (c • g.toContinuousMap) = c * ((Λ 1)⁻¹ * Λ g.toContinuousMap)
        rw [map_smul, smul_eq_mul]; ring
      monotone' g₁ g₂ hle := by
        have hdiff :=
          hΛ_pos (g₂.toContinuousMap - g₁.toContinuousMap) fun x ↦ sub_nonneg.mpr (hle x)
        rw [map_sub, sub_nonneg] at hdiff
        exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hΛ_one_pos.le) }
  let m₀ : Measure B := RealRMK.rieszMeasure Λ₀
  have hm₀_prob : IsProbabilityMeasure m₀ := by
    refine ⟨?_⟩
    have hint1 := RealRMK.integral_rieszMeasure Λ₀ ⟨1, HasCompactSupport.of_compactSpace _⟩
    change ∫ _ : B, (1 : ℝ) ∂m₀ = (Λ 1)⁻¹ * Λ 1 at hint1
    rw [inv_mul_cancel₀ hΛ_one_pos.ne', integral_const, Measure.real, smul_eq_mul, mul_one] at hint1
    rw [← ENNReal.ofReal_toReal (measure_ne_top m₀ Set.univ), hint1, ENNReal.ofReal_one]
  let μ₀ : ProbabilityMeasure B := ⟨m₀, hm₀_prob⟩
  have hμ₀_inv : μ₀ ∈ semiflowInvariantProbMeasures φ B := by
    rw [mem_semiflowInvariant_iff_integral_lieDeriv_eq_zero hf hB hB_inv
      hφ_deriv]; intro V hV
    let wB : C(B, ℝ) := ⟨fun x : B ↦ lieDeriv f V x.val,
      (continuous_lieDeriv hf.continuous hV).comp continuous_subtypeVal⟩
    have hint_w := RealRMK.integral_rieszMeasure Λ₀ ⟨wB, HasCompactSupport.of_compactSpace _⟩
    change ∫ x : B, lieDeriv f V x.val ∂(μ₀ : Measure B) = (Λ 1)⁻¹ * Λ wB at hint_w
    rw [hint_w, hΛ_W wB ⟨V, hV, fun _ ↦ rfl⟩, mul_zero]
  have hint_Φ := RealRMK.integral_rieszMeasure Λ₀ ⟨ΦB, HasCompactSupport.of_compactSpace _⟩
  change ∫ x : B, Φ x.val ∂(μ₀ : Measure B) = (Λ 1)⁻¹ * Λ ΦB at hint_Φ
  exact ⟨μ₀, hμ₀_inv, hβ_le.trans_eq hint_Φ.symm⟩
/-- **Tobasco–Goluskin–Doering Trajectory Attainment and Convergence Theorem**: on nonempty compact
forward-invariant `B ⊆ E` (`FiniteDimensional ℝ E`), there exists `x₀ ∈ B` attaining
`PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ`, with
`orbitalTimeAvg Φ (t ↦ φ t x₀) T → maxLongTimeAvgOn φ B Φ`
and equal to the `C^1` auxiliary-function infimum. -/
theorem exists_isMaxOn_flowLongTimeAvg_and_tendsto {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ}
    {B : Set E} (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ x₀ ∈ B, IsMaxOn (flowLongTimeAvg φ Φ) B x₀ ∧
      flowLongTimeAvg φ Φ x₀ = maxLongTimeAvgOn φ B Φ ∧
      Tendsto (orbitalTimeAvg Φ (fun t ↦ φ t x₀)) atTop (𝓝 (maxLongTimeAvgOn φ B Φ)) ∧
      flowLongTimeAvg φ Φ x₀ =
        ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : Nonempty B := hB_ne.to_subtype
  set βstar : ℝ :=
    ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B)
  obtain ⟨μ₀, hμ₀_inv, hβ_le_μ₀⟩ :=
    exists_mem_semiflowInvariantProbMeasures_ge_iInf hf hB hB_ne hB_inv hΦ hφ_deriv
  let ΦB_c : C(B, ℝ) :=
      ⟨fun x : B ↦ Φ x.val, hΦ.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  let ΦB_bcf : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ΦB_c
  obtain ⟨Φext, _, hΦext_eq⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed ΦB_bcf hB.isClosed
  have hΦ_eq_on : ∀ y ∈ B, Φext y = Φ y := fun y hy ↦ DFunLike.congr_fun hΦext_eq ⟨y, hy⟩
  let T₁ : B → B := fun x ↦ ⟨φ 1 x.val, hB_inv 1 zero_le_one x.property⟩
  have hT₁_cont : Continuous T₁ :=
    (φ.continuous continuous_const continuous_subtypeVal).subtype_mk _
  have hT₁_iter : ∀ (k : ℕ) (x : B), (T₁^[k] x).val = φ (k : ℝ) x.val := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply']
      change φ 1 (T₁^[k] x).val = _; rw [ih x, ← φ.map_add, Nat.cast_add, Nat.cast_one, add_comm]
  let Φ₁ : C(B, ℝ) :=
    ⟨fun x : B ↦ ∫ s in (0 : ℝ)..1, Φext (φ s x.val),
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : B) (s : ℝ) ↦ Φext (φ s x.val)) (μ := volume)
        (Φext.continuous.comp (φ.continuous continuous_snd
          (continuous_subtypeVal.comp continuous_fst))) 0 1⟩
  have hΦ₁_eq : ∀ x : B, Φ₁ x = ∫ s in (0 : ℝ)..1, Φ (φ s x.val) := fun x ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs; exact hΦ_eq_on (φ s x.val) (hB_inv s hs.1 x.property)
  have hμ₀_mp := (mem_semiflowInvariantProbMeasures_iff_restrict hB.isClosed hB_inv).mp hμ₀_inv
  have hμ₀_T₁ : μ₀ ∈ invariantProbMeasures T₁ := hμ₀_mp 1 zero_le_one
  have hμ₀_Φ₁ : ∫ x : B, Φ₁ x ∂(μ₀ : Measure B) = ∫ x : B, Φ x.val ∂(μ₀ : Measure B) := by
    have h1 := integral_Ioc_flow_eq_mul hB hB_inv hμ₀_inv ΦB_c zero_lt_one
    rw [one_mul] at h1
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h1
    rw [hΦ₁_eq x]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs; simp [ΦB_c, max_eq_left hs.1]
  have hsum_cont : ∀ n : ℕ, Continuous fun x : B ↦ ∑ k ∈ Finset.range n, Φ₁ (T₁^[k] x) := fun n ↦ by
    induction n with
    | zero => simp [continuous_const]
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]; exact ih.add (Φ₁.continuous.comp (hT₁_cont.iterate n))
  let fcoc : ℕ → C(B, ℝ) := fun n ↦ ⟨fun x : B ↦ ∑ k ∈ Finset.range n, Φ₁ (T₁^[k] x), hsum_cont n⟩
  have hfcoc_sub : IsSubadditiveSeq T₁ (fun n x ↦ (fcoc n x : EReal)) := by
    rw [isSubadditiveSeq_iff]; intro m n _ _ x; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    suffices ∑ k ∈ Finset.range (m + n), Φ₁ (T₁^[k] x) =
        (∑ j ∈ Finset.range m, Φ₁ (T₁^[j] (T₁^[n] x))) + ∑ k ∈ Finset.range n, Φ₁ (T₁^[k] x) by
      exact this.le
    rw [add_comm m n, Finset.sum_range_add, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_comm n j, Function.iterate_add_apply]
  have hΦ₁_abs : ∀ y : B, |Φ₁ y| ≤ ‖Φext‖ := fun y ↦ by
    change |∫ s in (0 : ℝ)..1, Φext (φ s y.val)| ≤ ‖Φext‖
    simpa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ‖Φext‖)
        fun s _ ↦ Φext.norm_coe_le_norm (φ s y.val)
  have hlb : ∀ n : ℕ, 1 ≤ n → ∀ x : B, (-‖Φext‖) * (n : ℝ) ≤ fcoc n x := fun n _ x ↦ by
    calc (-‖Φext‖) * (n : ℝ) = ∑ _k ∈ Finset.range n, (-‖Φext‖) := by simp; ring
      _ ≤ ∑ k ∈ Finset.range n, Φ₁ (T₁^[k] x) :=
        Finset.sum_le_sum fun k _ ↦ neg_le_of_abs_le (hΦ₁_abs _)
  obtain ⟨_, _, hmeas_eq, _, _, _, _, xstar, hxstar_eq⟩ :=
    maxErgodicAvgReal_variational_formulas hT₁_cont fcoc hfcoc_sub hlb
  have hsum_int : ∀ n : ℕ, ∫ x : B, fcoc n x ∂(μ₀ : Measure B) =
      (n : ℝ) * ∫ x : B, Φ₁ x ∂(μ₀ : Measure B) := fun n ↦ by
    induction n with
    | zero => simp [fcoc]
    | succ n ih =>
      simp_rw [show ∀ x : B, fcoc (n + 1) x = fcoc n x + Φ₁ (T₁^[n] x) from
        fun x ↦ by simp [fcoc, Finset.sum_range_succ]]
      have h1_int : Integrable (fun x : B ↦ fcoc n x) (μ₀ : Measure B) :=
        (fcoc n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2_int : Integrable (fun x : B ↦ Φ₁ (T₁^[n] x)) (μ₀ : Measure B) :=
        (Φ₁.continuous.comp (hT₁_cont.iterate n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add h1_int h2_int, ih,
        integral_comp_mp (hμ₀_T₁.iterate n) Φ₁.continuous.aestronglyMeasurable,
        Nat.cast_add, Nat.cast_one]; ring
  have hβ_le_avg : βstar ≤ maxErgodicAvgReal T₁ fcoc := by
    rw [hmeas_eq]; refine le_ciInf fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hbdd_sup : BddAbove
        (Set.range fun μ : ProbabilityMeasure B ↦ ∫ x : B, fcoc n x ∂(μ : Measure B)) := by
      obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (fcoc n).continuous.continuousOn
      refine ⟨M, ?_⟩; rintro _ ⟨μ, rfl⟩
      exact (integral_mono ((fcoc n).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const M)
        fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
    calc βstar ≤ ∫ x : B, Φ₁ x ∂(μ₀ : Measure B) := hβ_le_μ₀.trans_eq hμ₀_Φ₁.symm
      _ = ((n : ℕ) : ℝ)⁻¹ * ∫ x : B, fcoc n x ∂(μ₀ : Measure B) := by
          rw [hsum_int n, inv_mul_cancel_left₀ hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ *
          sSup (Set.range fun μ : ProbabilityMeasure B ↦ ∫ x : B, fcoc n x ∂(μ : Measure B)) :=
          mul_le_mul_of_nonneg_left (le_csSup hbdd_sup ⟨μ₀, rfl⟩) (inv_nonneg.mpr hn.le)
  have hx_cont : ContinuousOn (fun t ↦ φ t xstar.val) (Set.Ici 0) :=
    (φ.continuous continuous_id continuous_const).continuousOn
  have hfcoc_eq_int : ∀ n : ℕ, fcoc n xstar = ∫ t in (0 : ℝ)..(n : ℝ), Φ (φ t xstar.val) :=
      fun n ↦ by
    induction n with
    | zero => simp [fcoc]
    | succ n ih =>
      have hstep : fcoc (n + 1) xstar = fcoc n xstar + Φ₁ (T₁^[n] xstar) := by
        simp [fcoc, Finset.sum_range_succ]
      rw [hstep, ih, hΦ₁_eq (T₁^[n] xstar), hT₁_iter n xstar]
      have hshift : ∫ s in (0 : ℝ)..1, Φ (φ s (φ (n : ℝ) xstar.val)) =
          ∫ t in (n : ℝ)..((n : ℝ) + 1), Φ (φ t xstar.val) := by
        have hc := intervalIntegral.integral_comp_add_left (fun t ↦ Φ (φ t xstar.val)) (n : ℝ)
          (a := 0) (b := 1)
        rw [add_zero] at hc; rw [← hc]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [add_comm (n : ℝ) s, φ.map_add]
      rw [hshift, Nat.cast_add, Nat.cast_one]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_comp_on hΦ hx_cont le_rfl (Nat.cast_nonneg n)
          fun t ht ↦ hB_inv t ht xstar.property)
        (intervalIntegrable_comp_on hΦ hx_cont (Nat.cast_nonneg n) (by linarith)
          fun t ht ↦ hB_inv t ((Nat.cast_nonneg n).trans ht) xstar.property)
  have hbdd_xstar : BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * fcoc n xstar) := by
    refine ⟨-‖Φext‖, ?_⟩; rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    calc -‖Φext‖ = ((n : ℕ) : ℝ)⁻¹ * ((-‖Φext‖) * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ * fcoc n xstar :=
        mul_le_mul_of_nonneg_left (hlb n n.pos xstar) (inv_nonneg.mpr hn.le)
  have hnat_ge : ∀ n : ℕ, 1 ≤ n → βstar ≤ orbitalTimeAvg Φ (fun t ↦ φ t xstar.val) (n : ℝ) := by
    intro n hn; rw [orbitalTimeAvg_apply, ← hfcoc_eq_int n]
    exact hβ_le_avg.trans (hxstar_eq ▸ ciInf_le hbdd_xstar ⟨n, hn⟩)
  have hall_le : ∀ x ∈ B, flowLongTimeAvg φ Φ x ≤ βstar := fun x hx ↦ by
    have : Nonempty {V : E → ℝ // ContDiff ℝ 1 V} := ⟨⟨0, contDiff_const⟩⟩
    exact le_ciInf fun V ↦ flowLongTimeAvg_le_sSup_add_lieDeriv hB hB_inv hΦ V.property
      hf.continuous.continuousOn hφ_deriv hx
  have htend_xstar : Tendsto (orbitalTimeAvg Φ (fun t ↦ φ t xstar.val)) atTop (𝓝 βstar) := by
    have hle_u := isBoundedUnder_le_orbitalTimeAvg_of_eventually_mem hB hΦ hx_cont le_rfl
      IntervalIntegrable.refl (fun t ht ↦ hB_inv t ht xstar.property)
    rw [Metric.tendsto_atTop]; intro ε hε
    have hfl_zero : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
      have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
      rw [Real.norm_eq_abs, show (⌊T⌋₊ : ℝ) / T - 1 = ((⌊T⌋₊ : ℝ) - T) / T by field_simp [hT0.ne'],
        abs_div, abs_of_pos hT0, ← one_div]
      refine div_le_div_of_nonneg_right ?_ hT0.le
      rw [abs_le]; exact ⟨by linarith [Nat.lt_floor_add_one T], by linarith [Nat.floor_le hT0.le]⟩
    have hfloor_tend : Tendsto (fun T : ℝ ↦ ((⌊T⌋₊ : ℝ) / T) * βstar - ‖Φext‖ / T)
        atTop (𝓝 βstar) := by
      have hfl : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T) atTop (𝓝 1) := by
        simpa using hfl_zero.add_const (1 : ℝ)
      simpa using (hfl.mul_const βstar).sub (tendsto_const_nhds.div_atTop tendsto_id)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
      ((Filter.eventually_lt_of_limsup_lt (lt_add_of_le_of_pos
          (hall_le xstar.val xstar.property) hε)
        hle_u).and (hfloor_tend.eventually (Ioi_mem_nhds (sub_lt_self βstar hε)))))
    refine ⟨N, fun T hTN ↦ ?_⟩
    obtain ⟨hT1, hTu, hTl⟩ := hN T hTN
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    set m : ℕ := ⌊T⌋₊
    have hm1 : 1 ≤ m := Nat.floor_pos.mpr hT1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hint1 := intervalIntegrable_comp_on hΦ hx_cont le_rfl hm_pos.le
      fun t ht ↦ hB_inv t ht xstar.property
    have hint2 := intervalIntegrable_comp_on hΦ hx_cont hm_pos.le (Nat.floor_le hT0.le)
      fun t ht ↦ hB_inv t (hm_pos.le.trans ht) xstar.property
    have hrem : -‖Φext‖ ≤ ∫ t in (m : ℝ)..T, Φ (φ t xstar.val) := by
      have hi := intervalIntegral.integral_mono_on (Nat.floor_le hT0.le) intervalIntegrable_const
        hint2 fun t ht ↦ by
          rw [← hΦ_eq_on (φ t xstar.val) (hB_inv t (hm_pos.le.trans ht.1) xstar.property)]
          exact neg_le_of_abs_le (by
            simpa [Real.norm_eq_abs] using Φext.norm_coe_le_norm (φ t xstar.val))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi
      exact (by nlinarith [Nat.lt_floor_add_one T, norm_nonneg Φext] :
        -‖Φext‖ ≤ (T - (m : ℝ)) * (-‖Φext‖)).trans hi
    have hint_m : (m : ℝ) * βstar ≤ ∫ t in (0 : ℝ)..(m : ℝ), Φ (φ t xstar.val) := by
      have h := mul_le_mul_of_nonneg_left (hnat_ge m hm1) hm_pos.le
      rwa [orbitalTimeAvg_apply, mul_inv_cancel_left₀ hm_pos.ne'] at h
    have hdecomp : ((m : ℝ) / T) * βstar - ‖Φext‖ / T ≤
        orbitalTimeAvg Φ (fun t ↦ φ t xstar.val) T := by
      rw [orbitalTimeAvg_apply, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      exact (by field_simp [hT0.ne']; ring :
        ((m : ℝ) / T) * βstar - ‖Φext‖ / T = T⁻¹ * ((m : ℝ) * βstar + (-‖Φext‖))).trans_le
        (mul_le_mul_of_nonneg_left (add_le_add hint_m hrem) (inv_nonneg.mpr hT0.le))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hTl.trans_le hdecomp], by linarith⟩
  have hxstar_avg : flowLongTimeAvg φ Φ xstar.val = βstar :=
      longTimeAvgReal_eq_of_tendsto htend_xstar
  have hmax_eq : maxLongTimeAvgOn φ B Φ = βstar :=
    le_antisymm (maxLongTimeAvgOn_le_iInf hB hB_ne hB_inv hΦ hf.continuous.continuousOn hφ_deriv)
      (by rw [maxLongTimeAvgOn_def, ← hxstar_avg]
          exact le_csSup ⟨βstar, by rintro _ ⟨x, hx, rfl⟩; exact hall_le x hx⟩
            ⟨xstar.val, xstar.property, rfl⟩)
  refine ⟨xstar.val, xstar.property, fun x hx ↦ (hall_le x hx).trans_eq hxstar_avg.symm,
    hxstar_avg.trans hmax_eq.symm, hmax_eq.symm ▸ htend_xstar, hxstar_avg⟩
/-- **Tobasco–Goluskin–Doering Strong Min-Max Duality Theorem** (Tobasco, Goluskin, Doering,
*Phys. Lett. A* 382 (2018), Theorem 1): on a nonempty compact forward-invariant subset `B ⊆ E` of
a finite-dimensional real normed space, `maxLongTimeAvgOn φ B Φ` equals the infimum over
`V ∈ C^1(E, ℝ)` of `sup_{y ∈ B} (Φ(y) + lieDeriv f V y)`. -/
theorem maxLongTimeAvgOn_eq_iInf_sSup {φ : Flow ℝ E} {f : E → E} {Φ : E → ℝ} {B : Set E}
    (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    maxLongTimeAvgOn φ B Φ =
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) := by
  obtain ⟨_, _, _, h1, _, h2⟩ :=
    exists_isMaxOn_flowLongTimeAvg_and_tendsto hf hB hB_ne hB_inv hΦ hφ_deriv
  exact h1.symm.trans h2
/-- **Attainment of the invariant-measure maximum** on
`PaperLib.Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B`
matching `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn φ B Φ`. -/
theorem exists_mem_semiflowInvariantProbMeasures_integral_eq {φ : Flow ℝ E} {f : E → E}
    {Φ : E → ℝ} {B : Set E} (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    ∃ μ₀ ∈ semiflowInvariantProbMeasures φ B,
      ∫ x : B, Φ x ∂(μ₀ : Measure B) = maxLongTimeAvgOn φ B Φ := by
  obtain ⟨μ₀, hμ₀, hge⟩ :=
    exists_mem_semiflowInvariantProbMeasures_ge_iInf hf hB hB_ne hB_inv hΦ hφ_deriv
  have hle := integral_le_iInf_of_mem_semiflowInvariantProbMeasures hB hB_ne hB_inv hΦ
    hf.continuous.continuousOn hφ_deriv hμ₀
  exact ⟨μ₀, hμ₀, (le_antisymm hle hge).trans
    (maxLongTimeAvgOn_eq_iInf_sSup hf hB hB_ne hB_inv hΦ hφ_deriv).symm⟩
/-- **Invariant-measure variational identity**: `maxLongTimeAvgOn φ B Φ` equals the supremum of
`∫_B Φ dμ` over `PaperLib.Dynamics.AuxiliaryFunction.semiflowInvariantProbMeasures φ B`. -/
theorem maxLongTimeAvgOn_eq_sSup_semiflowInvariantProbMeasures {φ : Flow ℝ E} {f : E → E}
    {Φ : E → ℝ} {B : Set E} (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    maxLongTimeAvgOn φ B Φ = sSup ((fun μ : ProbabilityMeasure B ↦ ∫ x : B, Φ x ∂(μ : Measure B))
    ''
      semiflowInvariantProbMeasures φ B) := by
  obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ :=
    exists_mem_semiflowInvariantProbMeasures_integral_eq hf hB hB_ne hB_inv hΦ hφ_deriv
  have hduality := maxLongTimeAvgOn_eq_iInf_sSup hf hB hB_ne hB_inv hΦ hφ_deriv
  have hsup_le := sSup_integral_semiflowInvariantProbMeasures_le_iInf hB hB_ne hB_inv hΦ
    hf.continuous.continuousOn hφ_deriv ⟨μ₀, hμ₀⟩
  refine le_antisymm ?_ (hsup_le.trans_eq hduality.symm); rw [← hμ₀_eq]
  exact le_csSup ⟨_, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact integral_le_iInf_of_mem_semiflowInvariantProbMeasures hB hB_ne hB_inv hΦ
      hf.continuous.continuousOn hφ_deriv hμ⟩ ⟨μ₀, hμ₀, rfl⟩
/-- Specialization of `PaperLib.Dynamics.AuxiliaryFunction.maxLongTimeAvgOn_eq_iInf_sSup` to
`TauCeti.flowOfLipschitz`. -/
theorem maxLongTimeAvgOn_flowOfLipschitz_eq_iInf_sSup {f : E → E} {K : ℝ≥0}
    (hf_lip : LipschitzWith K f) (hf : ContDiff ℝ 1 f) {Φ : E → ℝ} {B : Set E}
    (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (TauCeti.flowOfLipschitz f hf_lip t) B B)
    (hΦ : ContinuousOn Φ B) :
    maxLongTimeAvgOn (TauCeti.flowOfLipschitz f hf_lip) B Φ =
      ⨅ V : {V : E → ℝ // ContDiff ℝ 1 V}, sSup ((fun y ↦ Φ y + lieDeriv f V.val y) '' B) :=
  maxLongTimeAvgOn_eq_iInf_sSup hf hB hB_ne hB_inv hΦ
    fun x _ t _ ↦ TauCeti.hasDerivAt_flowOfLipschitz hf_lip x t
end StrongMinMaxDuality

section EuclideanSpecialization
/-- Specialization of Tobasco–Goluskin–Doering strong min-max duality to `EuclideanSpace ℝ (Fin d)`
expressed directly in terms of `⟪f y, gradient V y⟫_ℝ`. -/
theorem maxLongTimeAvgOn_euclidean_eq_iInf_sSup {d : ℕ} {φ : Flow ℝ (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiff ℝ 1 f) (hB : IsCompact B) (hB_ne : B.Nonempty)
    (hB_inv : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) B B) (hΦ : ContinuousOn Φ B)
    (hφ_deriv : ∀ x ∈ B, ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t) :
    maxLongTimeAvgOn φ B Φ = ⨅ V : {V : EuclideanSpace ℝ (Fin d) → ℝ // ContDiff ℝ 1 V},
      sSup ((fun y ↦ Φ y + ⟪f y, gradient V.val y⟫_ℝ) '' B) := by
  borelize (EuclideanSpace ℝ (Fin d))
  rw [maxLongTimeAvgOn_eq_iInf_sSup hf hB hB_ne hB_inv hΦ hφ_deriv]
  congr 1; ext V; simp_rw [lieDeriv_eq_inner_gradient]
end EuclideanSpecialization

/-! ### 6. Concrete Witnesses: Planar Harmonic Oscillator and Non-Compactness Sharpness -/

section ConcreteWitnesses
/-- Counterclockwise planar harmonic oscillator `f(x_0, x_1) = (-x_1, x_0)` on `ℝ^2`. -/
@[expose]
noncomputable def harmonicOscField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
lemma harmonicOscField_def (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscField x =
      -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
@[simp, grind =] lemma harmonicOscField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscField x 0 = -x 1 := by simp [harmonicOscField_def]
@[simp, grind =] lemma harmonicOscField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscField x 1 = x 0 := by simp [harmonicOscField_def]
/-- Smoothness (`C^1`) of `PaperLib.Dynamics.AuxiliaryFunction.harmonicOscField`. -/
theorem contDiff_harmonicOscField : ContDiff ℝ 1 harmonicOscField := by
  unfold harmonicOscField; fun_prop
/-- Planar rotation flow generated by `PaperLib.Dynamics.AuxiliaryFunction.harmonicOscField` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def harmonicOscFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x :=
    (x 0 * Real.cos t - x 1 * Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (x 0 * Real.sin t + x 1 * Real.cos t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  cont' := by
    have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
      (X := ℝ × EuclideanSpace ℝ (Fin 2))
    have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
      (X := ℝ × EuclideanSpace ℝ (Fin 2))
    exact (((p0.mul (Real.continuous_cos.comp continuous_fst)).sub
      (p1.mul (Real.continuous_sin.comp continuous_fst))).smul continuous_const).add
      (((p0.mul (Real.continuous_sin.comp continuous_fst)).add
        (p1.mul (Real.continuous_cos.comp continuous_fst))).smul continuous_const)
  map_add' t₁ t₂ x := by ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  map_zero' x := by ext i; fin_cases i <;> simp
@[simp, grind =] lemma harmonicOscFlow_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscFlow t x 0 = x 0 * Real.cos t - x 1 * Real.sin t := by
  change ((x 0 * Real.cos t - x 1 * Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 0 * Real.sin t + x 1 * Real.cos t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = _; simp
@[simp, grind =] lemma harmonicOscFlow_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscFlow t x 1 = x 0 * Real.sin t + x 1 * Real.cos t := by
  change ((x 0 * Real.cos t - x 1 * Real.sin t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 0 * Real.sin t + x 1 * Real.cos t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = _; simp
/-- Every orbit of `PaperLib.Dynamics.AuxiliaryFunction.harmonicOscFlow` solves `x'(t) =
harmonicOscField
(x(t))`. -/
theorem hasDerivAt_harmonicOscFlow (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ harmonicOscFlow s x) (harmonicOscField (harmonicOscFlow t x)) t := by
  have hd0 := (((Real.hasDerivAt_cos t).const_mul (x 0)).sub
    ((Real.hasDerivAt_sin t).const_mul (x 1))).congr_deriv
      (show x 0 * -Real.sin t - x 1 * Real.cos t = -(x 0 * Real.sin t + x 1 * Real.cos t) by ring)
  have hd1 := (((Real.hasDerivAt_sin t).const_mul (x 0)).add
    ((Real.hasDerivAt_cos t).const_mul (x 1))).congr_deriv
      (show x 0 * Real.cos t + x 1 * -Real.sin t = x 0 * Real.cos t - x 1 * Real.sin t by ring)
  exact ((hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv
      (by ext i; fin_cases i <;> simp)
/-- The Euclidean unit circle `S^1 = {x ∈ ℝ^2 | x_0^2 + x_1^2 = 1}`. -/
@[expose]
def unitCircleEuclidean : Set (EuclideanSpace ℝ (Fin 2)) := {x | (x 0) ^ 2 + (x 1) ^ 2 = 1}
lemma unitCircleEuclidean_def :
    unitCircleEuclidean = {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 + (x 1) ^ 2 = 1} := rfl
@[simp, grind =] lemma mem_unitCircleEuclidean_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitCircleEuclidean ↔ (x 0) ^ 2 + (x 1) ^ 2 = 1 := Iff.rfl
/-- Compactness of `PaperLib.Dynamics.AuxiliaryFunction.unitCircleEuclidean`. -/
theorem isCompact_unitCircleEuclidean : IsCompact unitCircleEuclidean := by
  have heq : unitCircleEuclidean = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]; ext x; simp [Fin.sum_univ_two]
  rw [heq]; exact isCompact_sphere 0 1
/-- Nonemptiness of `PaperLib.Dynamics.AuxiliaryFunction.unitCircleEuclidean` (`(1, 0) ∈ S^1`). -/
theorem nonempty_unitCircleEuclidean : unitCircleEuclidean.Nonempty :=
  ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩
/-- Invariance of `PaperLib.Dynamics.AuxiliaryFunction.unitCircleEuclidean` under
`PaperLib.Dynamics.AuxiliaryFunction.harmonicOscFlow`. -/
theorem mapsTo_harmonicOscFlow_unitCircleEuclidean (t : ℝ) :
    MapsTo (harmonicOscFlow t) unitCircleEuclidean unitCircleEuclidean := fun x hx ↦ by
  rw [mem_unitCircleEuclidean_iff] at hx ⊢
  rw [harmonicOscFlow_apply_zero, harmonicOscFlow_apply_one]
  calc (x 0 * Real.cos t - x 1 * Real.sin t) ^ 2 + (x 0 * Real.sin t + x 1 * Real.cos t) ^ 2
      = ((x 0) ^ 2 + (x 1) ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = 1 := by rw [hx, Real.cos_sq_add_sin_sq, mul_one]
/-- Exact quadratic auxiliary function `V(x) = -(1 / 2) * x_0 * x_1` for `Φ(x) = x_0^2`. -/
@[expose] noncomputable def harmonicOscAux (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x *
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x)
lemma harmonicOscAux_def (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicOscAux x = -(1 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x *
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) := rfl
/-- Smoothness (`C^1`) of `PaperLib.Dynamics.AuxiliaryFunction.harmonicOscAux`. -/
theorem contDiff_harmonicOscAux : ContDiff ℝ 1 harmonicOscAux := by unfold harmonicOscAux; fun_prop
/-- Explicit Lie derivative `lieDeriv harmonicOscField harmonicOscAux x = (x_1^2 - x_0^2) / 2`. -/
theorem lieDeriv_harmonicOscAux (x : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv harmonicOscField harmonicOscAux x = (1 / 2 : ℝ) * ((x 1) ^ 2 - (x 0) ^ 2) := by
  have hd : HasFDerivAt harmonicOscAux
      ((-(1 / 2 : ℝ)) • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
        (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    unfold harmonicOscAux
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)).const_mul (-(1 / 2 : ℝ))
  rw [lieDeriv_apply, hd.fderiv]
  simp only [smul_apply, add_apply, EuclideanSpace.coe_proj, harmonicOscField_apply_zero,
    harmonicOscField_apply_one, smul_eq_mul]; ring
/-- **Harmonic oscillator exact duality witness**: on `S^1 ⊆ ℝ^2`, the maximal long-time average
of `x ↦ (x 0)^2` under `PaperLib.Dynamics.AuxiliaryFunction.harmonicOscFlow` equals `1 / 2`. -/
theorem maxLongTimeAvgOn_harmonicOscFlow_sq_eq_half :
    maxLongTimeAvgOn harmonicOscFlow unitCircleEuclidean (fun x ↦ (x 0) ^ 2) = 1 / 2 := by
  have hΦ_cont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).pow 2
  have hle : maxLongTimeAvgOn harmonicOscFlow unitCircleEuclidean (fun x ↦ (x 0) ^ 2) ≤ 1 / 2 := by
    refine (maxLongTimeAvgOn_le_sSup_add_lieDeriv isCompact_unitCircleEuclidean
      nonempty_unitCircleEuclidean (fun t _ ↦ mapsTo_harmonicOscFlow_unitCircleEuclidean t)
      hΦ_cont.continuousOn contDiff_harmonicOscAux
      contDiff_harmonicOscField.continuous.continuousOn
      fun x _ t _ ↦ hasDerivAt_harmonicOscFlow x t).trans
      (csSup_le (nonempty_unitCircleEuclidean.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_unitCircleEuclidean_iff] at hy; dsimp only; rw [lieDeriv_harmonicOscAux]; linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_mem : e₀ ∈ unitCircleEuclidean := by simp [e₀]
  have htend_e₀ : Tendsto (orbitalTimeAvg (fun x ↦ (x 0) ^ 2) (fun t ↦ harmonicOscFlow t e₀))
      atTop (𝓝 (1 / 2)) := by
    have heq : (fun T : ℝ ↦ orbitalTimeAvg (fun x ↦ (x 0) ^ 2) (fun t ↦ harmonicOscFlow t e₀) T)
        =ᶠ[atTop] fun T : ℝ ↦ 1 / 2 + Real.sin (2 * T) / (4 * T) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [orbitalTimeAvg_apply]
      simp_rw [show ∀ t : ℝ, (harmonicOscFlow t e₀ 0) ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * t) from
        fun t ↦ by rw [show harmonicOscFlow t e₀ 0 = Real.cos t by simp [e₀], Real.cos_sq]; ring]
      have hd : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u + (1 / 4 : ℝ) * Real.sin (2 * u))
            (1 / 2 + (1 / 2) * Real.cos (2 * t)) t := fun t _ ↦
        (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).add
          (((hasDerivAt_id t).const_mul (2 : ℝ)).sin.const_mul (1 / 4 : ℝ))).congr_deriv
            (by dsimp only [id_eq]; ring)
      have hint_cont : Continuous fun t : ℝ ↦ 1 / 2 + (1 / 2) * Real.cos (2 * t) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable 0 T)]
      simp only [mul_zero, Real.sin_zero, add_zero, sub_zero]; field_simp [hT.ne']
    have hrem : Tendsto (fun T : ℝ ↦ Real.sin (2 * T) / (4 * T)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (4⁻¹ : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 4 * T)]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_eq (by ring)
    exact (by simpa using tendsto_const_nhds.add hrem :
      Tendsto (fun T : ℝ ↦ 1 / 2 + Real.sin (2 * T) / (4 * T)) atTop (𝓝 (1 / 2))).congr' heq.symm
  refine le_antisymm hle ?_
  rw [maxLongTimeAvgOn_def, ← longTimeAvgReal_eq_of_tendsto htend_e₀]
  exact le_csSup ⟨sSup ((fun y ↦ (y 0) ^ 2 + lieDeriv harmonicOscField harmonicOscAux y) ''
      unitCircleEuclidean), by
    rintro _ ⟨x, hx, rfl⟩
    exact flowLongTimeAvg_le_sSup_add_lieDeriv isCompact_unitCircleEuclidean
      (fun t _ ↦ mapsTo_harmonicOscFlow_unitCircleEuclidean t) hΦ_cont.continuousOn
      contDiff_harmonicOscAux contDiff_harmonicOscField.continuous.continuousOn
      (fun z _ t _ ↦ hasDerivAt_harmonicOscFlow z t) hx⟩ ⟨e₀, he₀_mem, rfl⟩
/-- **Sharpness of compact trapping**: for `f(x) = 1` on `ℝ`, `x(t) = t`, and `V(x) = x`,
`longTimeAvgReal (lieDeriv f V) x = 1 ≠ 0`. -/
theorem longTimeAvgReal_lieDeriv_const_one_eq_one :
    longTimeAvgReal (lieDeriv (fun _ : ℝ ↦ (1 : ℝ)) (id : ℝ → ℝ)) (id : ℝ → ℝ) = 1 ∧
      longTimeAvgReal (lieDeriv (fun _ : ℝ ↦ (1 : ℝ)) (id : ℝ → ℝ)) (id : ℝ → ℝ) ≠ 0 := by
  have hl : lieDeriv (fun _ : ℝ ↦ (1 : ℝ)) (id : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := by ext x; simp
  rw [hl, longTimeAvgReal_const]; exact ⟨rfl, one_ne_zero⟩
end ConcreteWitnesses

end PaperLib.Dynamics.AuxiliaryFunction
