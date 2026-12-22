module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# The Hyperboloid Model as a Complete Smooth Riemannian Manifold

This module equips the upper sheet of the unit two-sheeted hyperboloid in Minkowski space
`ℝ × E`, over an arbitrary real inner product space `E`, with its canonical smooth manifold
structure, smooth Riemannian metric induced by the Lorentzian bilinear form, and induced
Riemannian metric space structure.

To keep all manifold, bundle, and metric instances cleanly isolated from the raw subtype
`TauCeti.hyperboloid E`, we introduce the dedicated wrapper carrier
`HyperbolicGeometry.HyperboloidManifold E`, linked to `TauCeti.hyperboloid E` by the
homeomorphism `toHyperboloidEquiv` and to the spatial model space `E` by the global graph
homeomorphism and diffeomorphism `paramEquiv` and `paramDiffeo`.

Pulling back the Lorentz bilinear form `TauCeti.lorentzForm` along the differential of the ambient
embedding `val : HyperboloidManifold E → ℝ × E` defines a smooth Riemannian metric
`hyperboloidMetric E`. On every tangent vector `v` at `p`, the ambient time component satisfies
`|(d val_p v).1| / p.time ≤ ‖v‖`, which proves that `p ↦ log p.time` is `1`-Lipschitz for the
induced Riemannian distance. Consequently, closed Riemannian balls have bounded time and spatial
coordinates, yielding `ProperSpace` whenever `E` is proper (in particular finite-dimensional),
`CompleteSpace` whenever `E` is complete, `NoncompactSpace` whenever `E` is nontrivial, and
geodesic completeness via the Hopf–Rinow theorem in finite dimension.

## Main declarations

- `HyperbolicGeometry.HyperboloidManifold`, `HyperbolicGeometry.HyperboloidManifold.val`,
  `HyperbolicGeometry.HyperboloidManifold.time`, `HyperbolicGeometry.HyperboloidManifold.space`,
  `HyperbolicGeometry.HyperboloidManifold.basepoint`: carrier wrapper, ambient coordinates, and
  canonical timelike basepoint `(1, 0)`.
- `HyperbolicGeometry.HyperboloidManifold.toHyperboloidEquiv`,
  `HyperbolicGeometry.HyperboloidManifold.paramEquiv`,
  `HyperbolicGeometry.HyperboloidManifold.instTopologicalSpace`,
  `HyperbolicGeometry.HyperboloidManifold.instT3Space`,
  `HyperbolicGeometry.HyperboloidManifold.instSecondCountableTopology`,
  `HyperbolicGeometry.HyperboloidManifold.instContractibleSpace`: topological structure and
  contractibility (implying simple connectedness, path connectedness, and connectedness).
- `HyperbolicGeometry.HyperboloidManifold.instChartedSpace`,
  `HyperbolicGeometry.HyperboloidManifold.instIsManifold`,
  `HyperbolicGeometry.HyperboloidManifold.paramDiffeo`,
  `HyperbolicGeometry.HyperboloidManifold.contMDiff_val`,
  `HyperbolicGeometry.HyperboloidManifold.contMDiff_iff_contMDiff_snd`,
  `HyperbolicGeometry.HyperboloidManifold.contMDiff_of_contMDiff_val`,
  `HyperbolicGeometry.HyperboloidManifold.hasMFDerivAt_val`,
  `HyperbolicGeometry.HyperboloidManifold.mfderiv_val_apply`,
  `HyperbolicGeometry.HyperboloidManifold.mvfderiv_val_apply`: smooth manifold structure, global
  graph diffeomorphism, smoothness criteria, and identification of `d val` with
  `TauCeti.Hyperboloid.tangentLift`.
- `HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric`,
  `HyperbolicGeometry.HyperboloidManifold.instRiemannianBundle`,
  `HyperbolicGeometry.HyperboloidManifold.instIsContMDiffRiemannianBundle`,
  `HyperbolicGeometry.HyperboloidManifold.instIsContinuousRiemannianBundle`,
  `HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm`,
  `HyperbolicGeometry.HyperboloidManifold.norm_snd_div_time_le_norm`,
  `HyperbolicGeometry.HyperboloidManifold.abs_fst_div_time_le_norm`: smooth pullback Riemannian
  metric and pointwise tangent-norm bounds.
- `HyperbolicGeometry.HyperboloidManifold.instMetricSpace`,
  `HyperbolicGeometry.HyperboloidManifold.instIsRiemannianManifold`,
  `HyperbolicGeometry.HyperboloidManifold.abs_log_time_sub_le_dist`,
  `HyperbolicGeometry.HyperboloidManifold.lipschitzWith_log_time`,
  `HyperbolicGeometry.HyperboloidManifold.time_le_mul_exp_dist`,
  `HyperbolicGeometry.HyperboloidManifold.norm_space_sub_le`,
  `HyperbolicGeometry.HyperboloidManifold.instProperSpace`,
  `HyperbolicGeometry.HyperboloidManifold.instCompleteSpace`,
  `HyperbolicGeometry.HyperboloidManifold.instNoncompactSpace`,
  `HyperbolicGeometry.HyperboloidManifold.isGeodesicallyCompleteAt`,
  `HyperbolicGeometry.HyperboloidManifold.expDomain_eq_univ`: Riemannian distance estimates,
  properness, completeness, noncompactness, and Hopf–Rinow geodesic completeness.
- `HyperbolicGeometry.HyperboloidManifold.fin2_witness`: concrete non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

universe u

namespace HyperbolicGeometry

/-- The upper sheet of the unit two-sheeted hyperboloid in `ℝ × E`, wrapped as a dedicated
carrier for its smooth manifold, Riemannian bundle, and induced Riemannian metric space
structures. -/
@[ext]
structure HyperboloidManifold (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The underlying point of `TauCeti.hyperboloid E`. -/
  toHyperboloid : TauCeti.hyperboloid E

namespace HyperboloidManifold

section Basic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient Minkowski coordinates `(t, x) ∈ ℝ × E` of a point on `HyperboloidManifold E`. -/
@[coe]
def val (p : HyperboloidManifold E) : ℝ × E :=
  p.toHyperboloid.val

/-- Coercion from `HyperboloidManifold E` to ambient Minkowski space `ℝ × E`. -/
instance instCoeOutProd : CoeOut (HyperboloidManifold E) (ℝ × E) :=
  ⟨val⟩

/-- Definitional unfolding of `HyperboloidManifold.val`. -/
theorem val_def (p : HyperboloidManifold E) : p.val = (p.toHyperboloid : ℝ × E) :=
  (rfl)

@[simp]
theorem val_mk (p : TauCeti.hyperboloid E) : (HyperboloidManifold.mk p).val = (p : ℝ × E) :=
  (rfl)

/-- The positive time coordinate `t` of a point `(t, x) ∈ HyperboloidManifold E`. -/
def time (p : HyperboloidManifold E) : ℝ :=
  p.val.1

/-- Definitional unfolding of `HyperboloidManifold.time`. -/
theorem time_def (p : HyperboloidManifold E) : p.time = p.val.1 :=
  (rfl)

/-- The spatial coordinate `x ∈ E` of a point `(t, x) ∈ HyperboloidManifold E`. -/
def space (p : HyperboloidManifold E) : E :=
  p.val.2

/-- Definitional unfolding of `HyperboloidManifold.space`. -/
theorem space_def (p : HyperboloidManifold E) : p.space = p.val.2 :=
  (rfl)

@[simp]
theorem fst_val (p : HyperboloidManifold E) : p.val.1 = p.time :=
  (rfl)

@[simp]
theorem snd_val (p : HyperboloidManifold E) : p.val.2 = p.space :=
  (rfl)

/-- The ambient coordinates of a point lie on `TauCeti.hyperboloid E`. -/
theorem val_mem_hyperboloid (p : HyperboloidManifold E) : p.val ∈ TauCeti.hyperboloid E :=
  p.toHyperboloid.property

/-- The time coordinate of a point on `HyperboloidManifold E` is strictly positive. -/
theorem time_pos (p : HyperboloidManifold E) : 0 < p.time :=
  TauCeti.Hyperboloid.time_pos p.toHyperboloid

/-- The hyperboloid identity `t² = 1 + ‖x‖²`. -/
theorem time_sq (p : HyperboloidManifold E) : p.time ^ 2 = 1 + ‖p.space‖ ^ 2 :=
  TauCeti.Hyperboloid.time_sq p.toHyperboloid

/-- The time coordinate of every point on `HyperboloidManifold E` is at least `1`. -/
theorem one_le_time (p : HyperboloidManifold E) : 1 ≤ p.time := by
  have hsq : 1 ≤ p.time ^ 2 := by
    rw [time_sq]
    linarith [sq_nonneg ‖p.space‖]
  nlinarith [time_pos p]

/-- The spatial norm is strictly smaller than the time coordinate. -/
theorem norm_space_lt_time (p : HyperboloidManifold E) : ‖p.space‖ < p.time :=
  TauCeti.mem_futureCone.mp (TauCeti.hyperboloid_subset_futureCone p.val_mem_hyperboloid)

/-- The ambient Minkowski square norm of a point on `HyperboloidManifold E` equals `1`. -/
@[simp]
theorem minkowskiNormSq_val (p : HyperboloidManifold E) : TauCeti.minkowskiNormSq p.val = 1 :=
  (TauCeti.mem_hyperboloid.mp p.val_mem_hyperboloid).2

/-- The Lorentz self-pairing of a point on `HyperboloidManifold E` equals `-1`. -/
theorem lorentzForm_val_self (p : HyperboloidManifold E) : TauCeti.lorentzForm p.val p.val = -1 :=
  TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p.toHyperboloid

/-- The ambient inclusion `val : HyperboloidManifold E → ℝ × E` is injective. -/
theorem val_injective : Function.Injective (val : HyperboloidManifold E → ℝ × E) := by
  intro p q h
  exact HyperboloidManifold.ext (Subtype.ext h)

/-- Two points of `HyperboloidManifold E` with equal ambient coordinates are equal. -/
theorem ext_val {p q : HyperboloidManifold E} (h : p.val = q.val) : p = q :=
  val_injective h

/-- The spatial projection `space : HyperboloidManifold E → E` is injective. -/
theorem space_injective : Function.Injective (space : HyperboloidManifold E → E) := by
  intro p q h
  apply HyperboloidManifold.ext
  apply TauCeti.Hyperboloid.parametrization.symm.injective
  change (p.toHyperboloid : ℝ × E).2 = (q.toHyperboloid : ℝ × E).2 at h
  simpa only [TauCeti.Hyperboloid.parametrization_symm_apply] using h

/-- Two points of `HyperboloidManifold E` with equal spatial coordinates are equal. -/
theorem ext_space {p q : HyperboloidManifold E} (h : p.space = q.space) : p = q :=
  space_injective h

omit [InnerProductSpace ℝ E] in
private theorem basepoint_mem_hyperboloid : ((1 : ℝ), (0 : E)) ∈ TauCeti.hyperboloid E := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
  simp

/-- The canonical timelike basepoint `(1, 0)` of `HyperboloidManifold E`. -/
def basepoint : HyperboloidManifold E :=
  ⟨⟨(1, 0), basepoint_mem_hyperboloid⟩⟩

/-- Canonical `Inhabited` instance via `basepoint`. -/
instance instInhabited : Inhabited (HyperboloidManifold E) :=
  ⟨basepoint⟩

@[simp]
theorem val_basepoint : (basepoint (E := E)).val = (1, 0) :=
  (rfl)

@[simp]
theorem time_basepoint : (basepoint (E := E)).time = 1 :=
  (rfl)

@[simp]
theorem space_basepoint : (basepoint (E := E)).space = 0 :=
  (rfl)

end Basic

section Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subspace topology on `HyperboloidManifold E` induced from `TauCeti.hyperboloid E`. -/
instance instTopologicalSpace : TopologicalSpace (HyperboloidManifold E) :=
  TopologicalSpace.induced toHyperboloid inferInstance

/-- The canonical homeomorphism between `HyperboloidManifold E` and `TauCeti.hyperboloid E`. -/
def toHyperboloidEquiv : HyperboloidManifold E ≃ₜ TauCeti.hyperboloid E where
  toFun := toHyperboloid
  invFun := HyperboloidManifold.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

/-- Definitional unfolding of `toHyperboloidEquiv`. -/
theorem toHyperboloidEquiv_def :
    (toHyperboloidEquiv (E := E) : HyperboloidManifold E → TauCeti.hyperboloid E) = toHyperboloid :=
  (rfl)

@[simp]
theorem toHyperboloidEquiv_apply (p : HyperboloidManifold E) :
    toHyperboloidEquiv p = p.toHyperboloid :=
  (rfl)

@[simp]
theorem toHyperboloidEquiv_symm_apply (p : TauCeti.hyperboloid E) :
    toHyperboloidEquiv.symm p = ⟨p⟩ :=
  (rfl)

/-- The global graph homeomorphism `x ↦ (√(1 + ‖x‖²), x)` from `E` onto `HyperboloidManifold E`. -/
noncomputable def paramEquiv : E ≃ₜ HyperboloidManifold E :=
  TauCeti.Hyperboloid.parametrization.trans toHyperboloidEquiv.symm

/-- Definitional unfolding of `paramEquiv`. -/
theorem paramEquiv_def :
    (paramEquiv (E := E)) = TauCeti.Hyperboloid.parametrization.trans toHyperboloidEquiv.symm :=
  (rfl)

@[simp]
theorem toHyperboloid_paramEquiv (x : E) :
    (paramEquiv x).toHyperboloid = TauCeti.Hyperboloid.parametrization x :=
  (rfl)

@[simp]
theorem val_paramEquiv (x : E) : (paramEquiv x).val = (Real.sqrt (1 + ‖x‖ ^ 2), x) := by
  rw [val_def, toHyperboloid_paramEquiv, TauCeti.Hyperboloid.coe_parametrization]

@[simp]
theorem time_paramEquiv (x : E) : (paramEquiv x).time = Real.sqrt (1 + ‖x‖ ^ 2) := by
  rw [time_def, val_paramEquiv]

@[simp]
theorem space_paramEquiv (x : E) : (paramEquiv x).space = x := by
  rw [space_def, val_paramEquiv]

@[simp]
theorem paramEquiv_symm_apply (p : HyperboloidManifold E) : paramEquiv.symm p = p.space := by
  change TauCeti.Hyperboloid.parametrization.symm p.toHyperboloid = p.space
  rw [TauCeti.Hyperboloid.parametrization_symm_apply]
  rfl

@[simp]
theorem paramEquiv_space (p : HyperboloidManifold E) : paramEquiv p.space = p := by
  rw [← paramEquiv_symm_apply]
  exact paramEquiv.apply_symm_apply p

@[simp]
theorem paramEquiv_zero : paramEquiv (0 : E) = basepoint :=
  ext_space (by simp)

/-- Continuity of the forgetful map `toHyperboloid`. -/
theorem continuous_toHyperboloid :
    Continuous (toHyperboloid : HyperboloidManifold E → TauCeti.hyperboloid E) :=
  toHyperboloidEquiv.continuous

/-- Continuity of the ambient coordinate map `val`. -/
theorem continuous_val : Continuous (val : HyperboloidManifold E → ℝ × E) :=
  continuous_subtypeVal.comp continuous_toHyperboloid

/-- Continuity of the time coordinate `time`. -/
theorem continuous_time : Continuous (time : HyperboloidManifold E → ℝ) :=
  continuous_fst.comp continuous_val

/-- Continuity of the spatial coordinate `space`. -/
theorem continuous_space : Continuous (space : HyperboloidManifold E → E) :=
  continuous_snd.comp continuous_val

/-- `HyperboloidManifold E` is a `T3Space` (and in particular Hausdorff and regular), since it is
homeomorphic to `E`. -/
instance instT3Space : T3Space (HyperboloidManifold E) :=
  paramEquiv.t3Space

/-- `HyperboloidManifold E` is second-countable whenever `E` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (HyperboloidManifold E) :=
  paramEquiv.symm.isInducing.secondCountableTopology

/-- `HyperboloidManifold E` is contractible, being homeomorphic to the real inner product space `E`.
This automatically yields `SimplyConnectedSpace`, `PathConnectedSpace`, and `ConnectedSpace`. -/
instance instContractibleSpace : ContractibleSpace (HyperboloidManifold E) :=
  paramEquiv.symm.contractibleSpace

end Topology

section SmoothManifold

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global charted space structure on `HyperboloidManifold E` given by the single global spatial
chart `paramEquiv.symm.toOpenPartialHomeomorph`. -/
noncomputable instance instChartedSpace : ChartedSpace E (HyperboloidManifold E) where
  atlas := {paramEquiv.symm.toOpenPartialHomeomorph}
  chartAt _ := paramEquiv.symm.toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_singleton _

/-- Every chart of `HyperboloidManifold E` is the global spatial projection homeomorphism. -/
theorem chartAt_eq (p : HyperboloidManifold E) :
    chartAt E p = paramEquiv.symm.toOpenPartialHomeomorph :=
  (rfl)

/-- Evaluating any chart of `HyperboloidManifold E` returns the spatial coordinate. -/
theorem chartAt_apply (p q : HyperboloidManifold E) : chartAt E p q = q.space := by
  rw [chartAt_eq]
  exact paramEquiv_symm_apply q

/-- Evaluating the inverse of any chart returns the global graph parametrization. -/
theorem chartAt_symm_apply (p : HyperboloidManifold E) (x : E) :
    (chartAt E p).symm x = paramEquiv x :=
  (rfl)

/-- Every chart of `HyperboloidManifold E` has full source `univ`. -/
theorem chartAt_source (p : HyperboloidManifold E) : (chartAt E p).source = univ :=
  (rfl)

/-- Every chart of `HyperboloidManifold E` has full target `univ`. -/
theorem chartAt_target (p : HyperboloidManifold E) : (chartAt E p).target = univ :=
  (rfl)

/-- Evaluating any extended chart of `HyperboloidManifold E` returns the spatial coordinate. -/
theorem extChartAt_apply (p q : HyperboloidManifold E) : extChartAt 𝓘(ℝ, E) p q = q.space := by
  change chartAt E p q = q.space
  exact chartAt_apply p q

/-- Evaluating the inverse of any extended chart returns the global graph parametrization. -/
theorem extChartAt_symm_apply (p : HyperboloidManifold E) (x : E) :
    (extChartAt 𝓘(ℝ, E) p).symm x = paramEquiv x :=
  (rfl)

/-- Every extended chart of `HyperboloidManifold E` has full source `univ`. -/
theorem extChartAt_source (p : HyperboloidManifold E) : (extChartAt 𝓘(ℝ, E) p).source = univ := by
  simp [extChartAt]

/-- Every extended chart of `HyperboloidManifold E` has full target `univ`. -/
theorem extChartAt_target (p : HyperboloidManifold E) : (extChartAt 𝓘(ℝ, E) p).target = univ := by
  simp [extChartAt]

/-- The single-chart atlas of `HyperboloidManifold E` is compatible with the `C^n` structure
groupoid for every smoothness order `n`, making `HyperboloidManifold E` an analytic (and smooth)
manifold without boundary. -/
instance instIsManifold {n : ℕ∞ω} : IsManifold 𝓘(ℝ, E) n (HyperboloidManifold E) := by
  have : HasGroupoid (HyperboloidManifold E) (contDiffGroupoid n 𝓘(ℝ, E)) := by
    refine ⟨?_⟩
    intro e e' he he'
    have h1 : e = paramEquiv.symm.toOpenPartialHomeomorph := mem_singleton_iff.mp he
    have h2 : e' = paramEquiv.symm.toOpenPartialHomeomorph := mem_singleton_iff.mp he'
    subst h1 h2
    have hid :
        paramEquiv.symm.toOpenPartialHomeomorph.symm.trans
            paramEquiv.symm.toOpenPartialHomeomorph =
          OpenPartialHomeomorph.refl E := by
      ext x <;> simp
    rw [hid]
    exact StructureGroupoid.id_mem _
  exact {}

/-- The global graph parametrization `paramEquiv` upgraded to a `C^n` diffeomorphism
`E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ HyperboloidManifold E` for every smoothness order `n`. -/
noncomputable def paramDiffeo (n : ℕ∞ω) :
    E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ HyperboloidManifold E where
  toEquiv := paramEquiv.toEquiv
  contMDiff_toFun x := by
    rw [contMDiffAt_iff]
    refine ⟨paramEquiv.continuous.continuousAt, ?_⟩
    convert contDiffWithinAt_id (𝕜 := ℝ) (n := n) (s := range 𝓘(ℝ, E)) (x := x) using 1
    · funext y
      simp
    · simp
  contMDiff_invFun p := by
    rw [contMDiffAt_iff]
    refine ⟨paramEquiv.symm.continuous.continuousAt, ?_⟩
    convert contDiffWithinAt_id (𝕜 := ℝ) (n := n) (s := range 𝓘(ℝ, E)) (x := p.space) using 1
    · funext y
      simp
    · exact extChartAt_apply p p

/-- Definitional unfolding of `paramDiffeo` as a function. -/
@[simp]
theorem coe_paramDiffeo (n : ℕ∞ω) : ⇑(paramDiffeo (E := E) n) = paramEquiv :=
  (rfl)

/-- Definitional unfolding of `(paramDiffeo n).symm` as a function. -/
@[simp]
theorem coe_paramDiffeo_symm (n : ℕ∞ω) : ⇑(paramDiffeo (E := E) n).symm = paramEquiv.symm :=
  (rfl)

/-- The global parametrization `paramEquiv : E → HyperboloidManifold E` is `C^n` for every `n`. -/
theorem contMDiff_paramEquiv {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (paramEquiv : E → HyperboloidManifold E) :=
  coe_paramDiffeo (E := E) n ▸ (paramDiffeo (E := E) n).contMDiff

/-- The spatial projection `space : HyperboloidManifold E → E` is `C^n` for every `n`. -/
theorem contMDiff_space {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (space : HyperboloidManifold E → E) := by
  have heq : (space : HyperboloidManifold E → E) = ⇑(paramDiffeo (E := E) n).symm := by
    funext p
    exact (paramEquiv_symm_apply p).symm
  rw [heq]
  exact (paramDiffeo (E := E) n).symm.contMDiff

/-- The ambient hyperboloid embedding `val : HyperboloidManifold E → ℝ × E` is `C^n` for every
smoothness order `n` (in particular smooth and analytic). -/
theorem contMDiff_val {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) n (val : HyperboloidManifold E → ℝ × E) := by
  have hgraph : ContDiff ℝ n (fun x : E ↦ (Real.sqrt (1 + ‖x‖ ^ 2), x)) := by
    have hnorm : ContDiff ℝ n (fun x : E ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add (contDiff_id.norm_sq ℝ)
    have hpos : ∀ x : E, 1 + ‖x‖ ^ 2 ≠ 0 := fun x ↦ by positivity
    exact (hnorm.sqrt hpos).prodMk contDiff_id
  have hcomp : val = (fun x : E ↦ (Real.sqrt (1 + ‖x‖ ^ 2), x)) ∘ space := by
    funext p
    exact (congrArg val (paramEquiv_space p)).symm.trans (val_paramEquiv p.space)
  rw [hcomp]
  exact hgraph.contMDiff.comp contMDiff_space

/-- The time coordinate `time : HyperboloidManifold E → ℝ` is `C^n` for every `n`. -/
theorem contMDiff_time {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (time : HyperboloidManifold E → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.comp contMDiff_val

section SmoothMapCriteria

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map `f : M → HyperboloidManifold E` is `C^n` within `s` at `x` if and only if its spatial
coordinate `m ↦ (f m).space` is `C^n` within `s` at `x`. -/
theorem contMDiffWithinAt_iff_contMDiffWithinAt_space {n : ℕ∞ω}
    {f : M → HyperboloidManifold E} {s : Set M} {x : M} :
    ContMDiffWithinAt IM 𝓘(ℝ, E) n f s x ↔
      ContMDiffWithinAt IM 𝓘(ℝ, E) n (fun m ↦ (f m).space) s x := by
  constructor
  · intro hf
    exact (contMDiff_space.contMDiffAt).comp_contMDiffWithinAt x hf
  · intro hf
    have hcomp : f = paramEquiv ∘ (fun m ↦ (f m).space) := by
      funext m
      exact (paramEquiv_space (f m)).symm
    rw [hcomp]
    exact (contMDiff_paramEquiv.contMDiffAt).comp_contMDiffWithinAt x hf

/-- A map `f : M → HyperboloidManifold E` is `C^n` on `s` if and only if its spatial coordinate is
`C^n` on `s`. -/
theorem contMDiffOn_iff_contMDiffOn_space {n : ℕ∞ω} {f : M → HyperboloidManifold E} {s : Set M} :
    ContMDiffOn IM 𝓘(ℝ, E) n f s ↔ ContMDiffOn IM 𝓘(ℝ, E) n (fun m ↦ (f m).space) s :=
  ⟨fun h x hx ↦ contMDiffWithinAt_iff_contMDiffWithinAt_space.mp (h x hx),
    fun h x hx ↦ contMDiffWithinAt_iff_contMDiffWithinAt_space.mpr (h x hx)⟩

/-- A map `f : M → HyperboloidManifold E` is `C^n` if and only if its spatial coordinate
`m ↦ (val (f m)).2` is `C^n`. -/
theorem contMDiff_iff_contMDiff_snd {n : ℕ∞ω} {f : M → HyperboloidManifold E} :
    ContMDiff IM 𝓘(ℝ, E) n f ↔ ContMDiff IM 𝓘(ℝ, E) n (fun m ↦ (val (f m)).2) :=
  ⟨fun h x ↦ contMDiffWithinAt_iff_contMDiffWithinAt_space.mp (h x),
    fun h x ↦ contMDiffWithinAt_iff_contMDiffWithinAt_space.mpr (h x)⟩

/-- A map `f : M → HyperboloidManifold E` is `C^n` if and only if its ambient composite
`val ∘ f : M → ℝ × E` is `C^n`. -/
theorem contMDiff_iff_contMDiff_val {n : ℕ∞ω} {f : M → HyperboloidManifold E} :
    ContMDiff IM 𝓘(ℝ, E) n f ↔ ContMDiff IM 𝓘(ℝ, ℝ × E) n (val ∘ f) := by
  constructor
  · intro hf
    exact contMDiff_val.comp hf
  · intro hf
    rw [contMDiff_iff_contMDiff_snd]
    exact (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff.comp hf

/-- A map into `HyperboloidManifold E` whose ambient composite `val ∘ f` is `C^n` is `C^n`. -/
theorem contMDiff_of_contMDiff_val {n : ℕ∞ω} {f : M → HyperboloidManifold E}
    (hf : ContMDiff IM 𝓘(ℝ, ℝ × E) n (val ∘ f)) :
    ContMDiff IM 𝓘(ℝ, E) n f :=
  contMDiff_iff_contMDiff_val.mpr hf

end SmoothMapCriteria

/-- The ambient differential of `val : HyperboloidManifold E → ℝ × E` at `p` is the Lorentz
tangent lift `TauCeti.Hyperboloid.tangentLift p.toHyperboloid`, transported through the canonical
model identifications of tangent spaces. -/
theorem hasMFDerivAt_val (p : HyperboloidManifold E) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p
      (((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p)).symm.toContinuousLinearMap).comp
        ((TauCeti.Hyperboloid.tangentLift p.toHyperboloid).comp
          (tangentSpaceCastModel 𝓘(ℝ, E) p).toContinuousLinearMap)) := by
  refine ⟨continuous_val.continuousAt, ?_⟩
  have hfun :
      writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) p val =
        fun y : E ↦ (TauCeti.Hyperboloid.parametrization y : ℝ × E) := by
    funext y
    rfl
  rw [hfun]
  have hp : TauCeti.Hyperboloid.parametrization p.space = p.toHyperboloid := by
    have h := TauCeti.Hyperboloid.parametrization.apply_symm_apply p.toHyperboloid
    rwa [TauCeti.Hyperboloid.parametrization_symm_apply] at h
  have hf := TauCeti.Hyperboloid.hasFDerivAt_parametrization p.space
  rw [hp] at hf
  rw [extChartAt_apply]
  convert hf.hasFDerivWithinAt using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- Formula for the manifold derivative `mfderiv` of the ambient embedding `val`. -/
theorem mfderiv_val (p : HyperboloidManifold E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p)).symm.toContinuousLinearMap).comp
        ((TauCeti.Hyperboloid.tangentLift p.toHyperboloid).comp
          (tangentSpaceCastModel 𝓘(ℝ, E) p).toContinuousLinearMap) :=
  (hasMFDerivAt_val p).mfderiv

/-- Evaluation of the manifold derivative of `val` on a tangent vector matches
`TauCeti.Hyperboloid.tangentLift`. -/
@[simp]
theorem mfderiv_val_apply (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p v =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p)).symm
        (TauCeti.Hyperboloid.tangentLift p.toHyperboloid (tangentSpaceCastModel 𝓘(ℝ, E) p v)) :=
  DFunLike.congr_fun (mfderiv_val p) v

/-- Evaluation of the ambient vector-valued derivative `mvfderiv` of `val` equals
`TauCeti.Hyperboloid.tangentLift`. -/
theorem mvfderiv_val_apply (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) val p v =
      TauCeti.Hyperboloid.tangentLift p.toHyperboloid (tangentSpaceCastModel 𝓘(ℝ, E) p v) := by
  change (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p v) = _
  rw [mfderiv_val_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Every vector in the image of `mvfderiv 𝓘(ℝ, E) val p` lies in the Lorentz-orthogonal tangent
hyperplane `TauCeti.Hyperboloid.tangent p.toHyperboloid`. -/
theorem mvfderiv_val_mem_tangent (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) val p v ∈ TauCeti.Hyperboloid.tangent p.toHyperboloid := by
  rw [mvfderiv_val_apply]
  exact TauCeti.Hyperboloid.tangentLift_mem p.toHyperboloid _

/-- The differential of the ambient embedding `val` is injective at every point. -/
theorem mfderiv_val_injective (p : HyperboloidManifold E) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p) := by
  intro v w h
  have h' : mvfderiv 𝓘(ℝ, E) val p v = mvfderiv 𝓘(ℝ, E) val p w := by
    change tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p v) =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p w)
    rw [h]
  have h2 := congrArg Prod.snd h'
  simp only [mvfderiv_val_apply, TauCeti.Hyperboloid.tangentLift_apply] at h2
  exact (tangentSpaceCastModel 𝓘(ℝ, E) p).injective h2

end SmoothManifold

section RiemannianMetric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lorentz bilinear form transported to `TangentSpace 𝓘(ℝ, ℝ × E) z`. -/
private noncomputable def tangentLorentzForm (z : ℝ × E) :
    TangentSpace 𝓘(ℝ, ℝ × E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × E) z →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z).toContinuousLinearMap).comp
    (((TauCeti.lorentzForm (E := E) : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)).comp
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z).toContinuousLinearMap)

private theorem tangentLorentzForm_apply (z : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) z) :
    tangentLorentzForm z u v =
      TauCeti.lorentzForm
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z v) :=
  (rfl)

/-- The ambient constant Lorentz bilinear form as a smooth section of the bundle of bilinear forms
on `T(ℝ × E)`. -/
private theorem contMDiffAt_const_lorentzForm (y : ℝ × E) :
    ContMDiffAt 𝓘(ℝ, ℝ × E)
      (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × E ↦
        TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
          (E := fun z : ℝ × E ↦
            TangentSpace 𝓘(ℝ, ℝ × E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × E) z →L[ℝ] ℝ)
          z (tangentLorentzForm z))
      y := by
  rw [contMDiffAt_section_iff]
  have hconst :
      (fun z : ℝ × E ↦
          (trivializationAt ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
            (fun w : ℝ × E ↦
              TangentSpace 𝓘(ℝ, ℝ × E) w →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × E) w →L[ℝ] ℝ)
            y ⟨z, tangentLorentzForm z⟩).2) =
        fun _ : ℝ × E ↦ (TauCeti.lorentzForm (E := E) : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) := by
    funext z
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := y) (x := z) (Set.mem_univ z)]
    have htc : ∀ u : ℝ × E, tangentCoordChange 𝓘(ℝ, ℝ × E) y z z u = u := by
      intro u
      simp [tangentCoordChange]
    change TauCeti.lorentzForm (tangentCoordChange 𝓘(ℝ, ℝ × E) y z z v)
      (tangentCoordChange 𝓘(ℝ, ℝ × E) y z z w) = TauCeti.lorentzForm v w
    rw [htc v, htc w]
  rw [hconst]
  exact contMDiffAt_const

variable (E) in
/-- The canonical smooth Riemannian metric on `HyperboloidManifold E`, obtained by pulling back the
Lorentz bilinear form `TauCeti.lorentzForm` along the differential of `val`. -/
noncomputable def hyperboloidMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun p : HyperboloidManifold E ↦ TangentSpace 𝓘(ℝ, E) p) where
  inner p :=
    (ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p)).comp
      ((tangentLorentzForm (val p)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p))
  symm p v w := by
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      tangentLorentzForm_apply]
    exact TauCeti.lorentzForm_comm _ _
  pos p v hv := by
    have hmem : mvfderiv 𝓘(ℝ, E) val p v ∈ TauCeti.Hyperboloid.tangent p.toHyperboloid :=
      mvfderiv_val_mem_tangent p v
    let u : TauCeti.Hyperboloid.tangent p.toHyperboloid := ⟨mvfderiv 𝓘(ℝ, E) val p v, hmem⟩
    have hu : u ≠ 0 := by
      intro h0
      apply hv
      have h0' : mvfderiv 𝓘(ℝ, E) val p v = 0 := congrArg Subtype.val h0
      have h2 := congrArg Prod.snd h0'
      simp only [mvfderiv_val_apply, TauCeti.Hyperboloid.tangentLift_apply, Prod.snd_zero] at h2
      exact (tangentSpaceCastModel 𝓘(ℝ, E) p).injective (by simpa using h2)
    change 0 < TauCeti.lorentzForm (u : ℝ × E) u
    exact TauCeti.Hyperboloid.lorentzForm_self_pos p.toHyperboloid u hu
  isVonNBounded p := by
    have hsub :
        {v : TangentSpace 𝓘(ℝ, E) p |
          ((ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p)).comp
            ((tangentLorentzForm (val p)).comp
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p))) v v < 1} ⊆
          (tangentSpaceCastModel 𝓘(ℝ, E) p) ⁻¹' Metric.ball (0 : E) p.time := by
      intro v hv
      simp only [Set.mem_ofPred_eq, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, tangentLorentzForm_apply] at hv
      have hmem := mvfderiv_val_mem_tangent p v
      have hlb := TauCeti.Hyperboloid.norm_snd_sq_div_le_lorentzForm_self p.toHyperboloid
        ⟨mvfderiv 𝓘(ℝ, E) val p v, hmem⟩
      change ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ ^ 2 / p.time ^ 2 ≤
        TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) val p v) (mvfderiv 𝓘(ℝ, E) val p v) at hlb
      have hlt : ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ ^ 2 / p.time ^ 2 < 1 := hlb.trans_lt hv
      have hsnd : (mvfderiv 𝓘(ℝ, E) val p v).2 = tangentSpaceCastModel 𝓘(ℝ, E) p v := by
        rw [mvfderiv_val_apply, TauCeti.Hyperboloid.tangentLift_apply]
      rw [hsnd, div_lt_one (sq_pos_of_pos (time_pos p))] at hlt
      have hnorm : ‖tangentSpaceCastModel 𝓘(ℝ, E) p v‖ < p.time := by
        nlinarith [norm_nonneg (tangentSpaceCastModel 𝓘(ℝ, E) p v), time_pos p]
      simpa [Metric.mem_ball, dist_zero_right] using hnorm
    have hball : Bornology.IsVonNBounded ℝ (Metric.ball (0 : E) p.time) :=
      NormedSpace.isVonNBounded_ball ℝ E p.time
    have himg :
        Bornology.IsVonNBounded ℝ
          ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm '' Metric.ball (0 : E) p.time) :=
      hball.image (tangentSpaceCastModel 𝓘(ℝ, E) p).symm.toContinuousLinearMap
    refine himg.subset ?_
    intro v hv
    refine ⟨tangentSpaceCastModel 𝓘(ℝ, E) p v, hsub hv, ?_⟩
    exact (tangentSpaceCastModel 𝓘(ℝ, E) p).symm_apply_apply v
  contMDiff p :=
    Bundle.contMDiffAt_bilinearForm_pullback (contMDiffAt_const_lorentzForm (val p))
      (contMDiff_val (n := (∞ : ℕ∞ω) + 1) p)

/-- The canonical `RiemannianBundle` instance on the tangent bundle of `HyperboloidManifold E`. -/
noncomputable instance instRiemannianBundle :
    RiemannianBundle (fun p : HyperboloidManifold E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  ⟨(hyperboloidMetric E).toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of the canonical Riemannian bundle on `HyperboloidManifold E`. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun p : HyperboloidManifold E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  Bundle.instIsContMDiffRiemannianBundle (hyperboloidMetric E)

/-- Continuity of the canonical Riemannian bundle on `HyperboloidManifold E`. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E
      (fun p : HyperboloidManifold E ↦ TangentSpace 𝓘(ℝ, E) p) :=
  Bundle.instIsContinuousRiemannianBundle (hyperboloidMetric E).toContinuousRiemannianMetric

/-- Evaluation of the bundled smooth metric `hyperboloidMetric E`. -/
theorem hyperboloidMetric_inner (p : HyperboloidManifold E) (v w : TangentSpace 𝓘(ℝ, E) p) :
    (hyperboloidMetric E).inner p v w =
      TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) val p v) (mvfderiv 𝓘(ℝ, E) val p w) :=
  (rfl)

/-- The Riemannian inner product of two tangent vectors on `HyperboloidManifold E` is the Lorentz
pairing of their ambient pushforwards under `d val`. -/
@[simp]
theorem inner_tangentSpace_eq_lorentzForm (p : HyperboloidManifold E)
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    ⟪v, w⟫_ℝ =
      TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) val p v) (mvfderiv 𝓘(ℝ, E) val p w) :=
  (rfl)

/-- Explicit spatial-coordinate formula for the Riemannian inner product on
`HyperboloidManifold E`. -/
theorem inner_tangentSpace_eq_spatial (p : HyperboloidManifold E)
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    ⟪v, w⟫_ℝ =
      ⟪tangentSpaceCastModel 𝓘(ℝ, E) p v, tangentSpaceCastModel 𝓘(ℝ, E) p w⟫_ℝ -
        ⟪p.space, tangentSpaceCastModel 𝓘(ℝ, E) p v⟫_ℝ *
          ⟪p.space, tangentSpaceCastModel 𝓘(ℝ, E) p w⟫_ℝ / p.time ^ 2 := by
  rw [inner_tangentSpace_eq_lorentzForm, mvfderiv_val_apply, mvfderiv_val_apply]
  exact TauCeti.Hyperboloid.lorentzForm_tangentLift p.toHyperboloid _ _

/-- The squared Riemannian norm of a tangent vector equals its ambient Lorentz self-pairing. -/
theorem norm_sq_tangentSpace_eq_lorentzForm (p : HyperboloidManifold E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    ‖v‖ ^ 2 =
      TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) val p v) (mvfderiv 𝓘(ℝ, E) val p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_eq_lorentzForm]

/-- Quantitative lower bound on the Riemannian norm in terms of the spatial coordinate:
`‖(d val_p v).2‖ / p.time ≤ ‖v‖`. -/
theorem norm_snd_div_time_le_norm (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time ≤ ‖v‖ := by
  have hlb := TauCeti.Hyperboloid.norm_snd_sq_div_le_lorentzForm_self p.toHyperboloid
    ⟨mvfderiv 𝓘(ℝ, E) val p v, mvfderiv_val_mem_tangent p v⟩
  change ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ ^ 2 / p.time ^ 2 ≤
    TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) val p v) (mvfderiv 𝓘(ℝ, E) val p v) at hlb
  rw [← norm_sq_tangentSpace_eq_lorentzForm p v, ← div_pow] at hlb
  have hnonneg : 0 ≤ ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time :=
    div_nonneg (norm_nonneg _) (time_pos p).le
  nlinarith [norm_nonneg v]

/-- Upper bound on the Riemannian norm by the spatial Euclidean norm:
`‖v‖ ≤ ‖(d val_p v).2‖`. -/
theorem norm_le_norm_snd (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    ‖v‖ ≤ ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ := by
  have hub := TauCeti.lorentzForm_self_le_norm_snd_sq (mvfderiv 𝓘(ℝ, E) val p v)
  rw [← norm_sq_tangentSpace_eq_lorentzForm p v] at hub
  nlinarith [norm_nonneg v, norm_nonneg (mvfderiv 𝓘(ℝ, E) val p v).2]

/-- Pointwise `1`-Lipschitz gradient bound for `log ∘ time`:
`|(d val_p v).1| / p.time ≤ ‖v‖`. -/
theorem abs_fst_div_time_le_norm (p : HyperboloidManifold E) (v : TangentSpace 𝓘(ℝ, E) p) :
    |(mvfderiv 𝓘(ℝ, E) val p v).1| / p.time ≤ ‖v‖ := by
  have htpos : 0 < p.time := time_pos p
  have hfst :
      (mvfderiv 𝓘(ℝ, E) val p v).1 =
        ⟪p.space, (mvfderiv 𝓘(ℝ, E) val p v).2⟫_ℝ / p.time :=
    TauCeti.Hyperboloid.time_eq p.toHyperboloid
      ⟨mvfderiv 𝓘(ℝ, E) val p v, mvfderiv_val_mem_tangent p v⟩
  have habs :
      |(mvfderiv 𝓘(ℝ, E) val p v).1| ≤
        ‖p.space‖ * ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time := by
    rw [hfst, abs_div, abs_of_pos htpos]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) htpos.le
  have hsp : ‖p.space‖ ≤ p.time := (norm_space_lt_time p).le
  have hstep :
      |(mvfderiv 𝓘(ℝ, E) val p v).1| / p.time ≤
        ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time := by
    calc
      |(mvfderiv 𝓘(ℝ, E) val p v).1| / p.time
          ≤ (‖p.space‖ * ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time) / p.time :=
            div_le_div_of_nonneg_right habs htpos.le
      _ = (‖p.space‖ / p.time) * (‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time) := by
            ring
      _ ≤ 1 * (‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time) := by
            gcongr
            exact (div_le_one htpos).mpr hsp
      _ = ‖(mvfderiv 𝓘(ℝ, E) val p v).2‖ / p.time := one_mul _
  exact hstep.trans (norm_snd_div_time_le_norm p v)

end RiemannianMetric

section MetricSpaceAndCompleteness

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The induced Riemannian metric space structure on `HyperboloidManifold E`, whose induced
topology is definitionally equal to `instTopologicalSpace`. -/
noncomputable instance instMetricSpace : MetricSpace (HyperboloidManifold E) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) (HyperboloidManifold E)

/-- The induced metric on `HyperboloidManifold E` is the Riemannian distance of
`hyperboloidMetric`. -/
instance instIsRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, E) (HyperboloidManifold E) :=
  ⟨fun _ _ ↦ (rfl)⟩

private theorem fderivWithin_val_comp_apply {γ : ℝ → HyperboloidManifold E} {a b t : ℝ}
    (hlt : a < b) (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (ht : t ∈ Icc a b) :
    fderivWithin ℝ (val ∘ γ) (Icc a b) t 1 =
      mvfderiv 𝓘(ℝ, E) val (γ t) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) := by
  have huniq : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hlt t ht
  have hγdiff : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t :=
    (hγ t ht).mdifferentiableWithinAt one_ne_zero
  have hc :=
    mfderiv_comp_mfderivWithin t (hasMFDerivAt_val (γ t)).mdifferentiableAt hγdiff
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr huniq)
  have hc1 :
      mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × E) (val ∘ γ) (Icc a b) t 1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val (γ t)
          (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) :=
    DFunLike.congr_fun hc 1
  have hmf :
      tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (val (γ t))
          (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × E) (val ∘ γ) (Icc a b) t 1) =
        fderivWithin ℝ (val ∘ γ) (Icc a b) t 1 := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [← hmf, hc1]
  rfl

/-- Along any `C¹` curve `γ` on `[a, b]`, the change in `log (γ t).time` is bounded by the
Riemannian length of `γ`. -/
theorem enorm_log_time_sub_le_pathELength {γ : ℝ → HyperboloidManifold E} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (hab : a ≤ b) :
    ‖Real.log (γ b).time - Real.log (γ a).time‖ₑ ≤ pathELength 𝓘(ℝ, E) γ a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun t ↦ Real.log (γ t).time
  have hval : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × E) 1 (val ∘ γ) (Icc a b) :=
    contMDiff_val.comp_contMDiffOn hγ
  have htime : ContDiffOn ℝ 1 (fun t ↦ (γ t).time) (Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiff_time.comp_contMDiffOn hγ
  have hg : ContDiffOn ℝ 1 g (Icc a b) :=
    htime.log fun t _ ↦ (time_pos (γ t)).ne'
  calc
    ‖Real.log (γ b).time - Real.log (γ a).time‖ₑ
        = ‖g b - g a‖ₑ := rfl
    _ ≤ ∫⁻ t in Icc a b, ‖derivWithin g (Icc a b) t‖ₑ :=
        eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hg hab
    _ ≤ ∫⁻ t in Icc a b, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1‖ₑ := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have huniq : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hlt t ht
        have hvd :
            HasFDerivWithinAt (val ∘ γ) (fderivWithin ℝ (val ∘ γ) (Icc a b) t) (Icc a b) t :=
          ((contMDiffWithinAt_iff_contDiffWithinAt.mp
            (hval t ht)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
        have hfd := (hasFDerivAt_fst (𝕜 := ℝ) (p := val (γ t))).comp_hasFDerivWithinAt t hvd
        have htimed :
            HasDerivWithinAt (fun s ↦ (γ s).time)
              (fderivWithin ℝ (val ∘ γ) (Icc a b) t 1).1 (Icc a b) t :=
          hfd.hasDerivWithinAt
        have hgd :
            HasDerivWithinAt g ((fderivWithin ℝ (val ∘ γ) (Icc a b) t 1).1 / (γ t).time)
              (Icc a b) t :=
          htimed.log (time_pos (γ t)).ne'
        have hderiv :
            derivWithin g (Icc a b) t =
              (mvfderiv 𝓘(ℝ, E) val (γ t)
                (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)).1 / (γ t).time := by
          rw [hgd.derivWithin huniq, fderivWithin_val_comp_apply hlt hγ ht]
        rw [hderiv, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (time_pos (γ t))]
        exact abs_fst_div_time_le_norm (γ t) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)
    _ = pathELength 𝓘(ℝ, E) γ a b :=
        (pathELength_eq_lintegral_mfderivWithin_Icc (I := 𝓘(ℝ, E))).symm

/-- Extended-distance `1`-Lipschitz bound for `p ↦ log p.time`. -/
theorem enorm_log_time_sub_le_edist (p q : HyperboloidManifold E) :
    ‖Real.log q.time - Real.log p.time‖ₑ ≤ edist p q := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) p q]
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (I := 𝓘(ℝ, E))
    fun γ h0 h1 hγ ↦ ?_
  simpa only [h0, h1] using enorm_log_time_sub_le_pathELength hγ zero_le_one

/-- The function `p ↦ log p.time` is `1`-Lipschitz with respect to the Riemannian distance:
`|log p.time - log q.time| ≤ dist p q`. -/
theorem abs_log_time_sub_le_dist (p q : HyperboloidManifold E) :
    |Real.log p.time - Real.log q.time| ≤ dist p q := by
  have he := enorm_log_time_sub_le_edist p q
  rw [edist_dist, ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm] at he
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp he

/-- `p ↦ log p.time` is `1`-Lipschitz on `HyperboloidManifold E`. -/
theorem lipschitzWith_log_time :
    LipschitzWith 1 (fun p : HyperboloidManifold E ↦ Real.log p.time) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simpa [Real.dist_eq] using abs_log_time_sub_le_dist p q

/-- Exponential upper bound on the time coordinate in terms of Riemannian distance:
`p.time ≤ q.time * exp (dist p q)`. -/
theorem time_le_mul_exp_dist (p q : HyperboloidManifold E) :
    p.time ≤ q.time * Real.exp (dist p q) := by
  have hlog : Real.log p.time ≤ Real.log q.time + dist p q := by
    have h := (le_abs_self (Real.log p.time - Real.log q.time)).trans
      (abs_log_time_sub_le_dist p q)
    linarith
  calc
    p.time = Real.exp (Real.log p.time) := (Real.exp_log (time_pos p)).symm
    _ ≤ Real.exp (Real.log q.time + dist p q) := Real.exp_le_exp.mpr hlog
    _ = q.time * Real.exp (dist p q) := by rw [Real.exp_add, Real.exp_log (time_pos q)]

/-- Exponential upper bound on the time coordinate from the canonical basepoint `(1, 0)`. -/
theorem time_le_exp_dist_basepoint (p : HyperboloidManifold E) :
    p.time ≤ Real.exp (dist basepoint p) := by
  simpa [dist_comm] using time_le_mul_exp_dist p basepoint

/-- Quantitative upper bound on the Euclidean distance between spatial coordinates in terms of the
Riemannian distance: `‖q.space - p.space‖ ≤ p.time * exp (dist p q) * dist p q`. -/
theorem norm_space_sub_le (p q : HyperboloidManifold E) :
    ‖q.space - p.space‖ ≤ p.time * Real.exp (dist p q) * dist p q := by
  have hstrict : ∀ r : ℝ, dist p q < r → ‖q.space - p.space‖ ≤ p.time * Real.exp r * r := by
    intro r hr
    have hrpos : 0 < r := dist_nonneg.trans_lt hr
    have hppos : 0 < p.time := time_pos p
    obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := 𝓘(ℝ, E)) hr
    have htime_bound : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).time ≤ p.time * Real.exp r := by
      intro t ht
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
      have hlogt :
          ‖Real.log (γ t).time - Real.log p.time‖ₑ ≤ ENNReal.ofReal r := by
        calc
          ‖Real.log (γ t).time - Real.log p.time‖ₑ
              = ‖Real.log (γ t).time - Real.log (γ 0).time‖ₑ := by rw [h0]
          _ ≤ pathELength 𝓘(ℝ, E) γ 0 t :=
              enorm_log_time_sub_le_pathELength (hγ.mono hsub) ht.1
          _ ≤ pathELength 𝓘(ℝ, E) γ 0 1 :=
              pathELength_mono le_rfl ht.2
          _ ≤ ENNReal.ofReal r := hlen.le
      rw [← ofReal_norm, Real.norm_eq_abs] at hlogt
      have habs : |Real.log (γ t).time - Real.log p.time| ≤ r :=
        (ENNReal.ofReal_le_ofReal_iff hrpos.le).mp hlogt
      have hlog : Real.log (γ t).time ≤ Real.log p.time + r := by
        linarith [le_abs_self (Real.log (γ t).time - Real.log p.time)]
      calc
        (γ t).time = Real.exp (Real.log (γ t).time) := (Real.exp_log (time_pos (γ t))).symm
        _ ≤ Real.exp (Real.log p.time + r) := Real.exp_le_exp.mpr hlog
        _ = p.time * Real.exp r := by rw [Real.exp_add, Real.exp_log hppos]
    have hsp : ContDiffOn ℝ 1 (space ∘ γ) (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact contMDiff_space.comp_contMDiffOn hγ
    have hval : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × E) 1 (val ∘ γ) (Icc 0 1) :=
      contMDiff_val.comp_contMDiffOn hγ
    have he :
        ‖q.space - p.space‖ₑ ≤
          ENNReal.ofReal (p.time * Real.exp r) * pathELength 𝓘(ℝ, E) γ 0 1 := by
      calc
        ‖q.space - p.space‖ₑ
            = ‖(space ∘ γ) 1 - (space ∘ γ) 0‖ₑ := by simp [h0, h1]
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (space ∘ γ) (Icc 0 1) t‖ₑ :=
            eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hsp zero_le_one
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
              ENNReal.ofReal (p.time * Real.exp r) *
                ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1‖ₑ := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
            have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
              uniqueDiffOn_Icc zero_lt_one t ht
            have hvd :
                HasFDerivWithinAt (val ∘ γ) (fderivWithin ℝ (val ∘ γ) (Icc 0 1) t) (Icc 0 1) t :=
              ((contMDiffWithinAt_iff_contDiffWithinAt.mp
                (hval t ht)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
            have hspd :
                HasDerivWithinAt (space ∘ γ)
                  (fderivWithin ℝ (val ∘ γ) (Icc 0 1) t 1).2 (Icc 0 1) t :=
              ((hasFDerivAt_snd (𝕜 := ℝ) (p := val (γ t))).comp_hasFDerivWithinAt t
                hvd).hasDerivWithinAt
            have hderiv :
                derivWithin (space ∘ γ) (Icc 0 1) t =
                  (mvfderiv 𝓘(ℝ, E) val (γ t)
                    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)).2 := by
              rw [hspd.derivWithin huniq, fderivWithin_val_comp_apply zero_lt_one hγ ht]
            rw [hderiv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hnorm := norm_snd_div_time_le_norm (γ t)
              (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
            have h1' :
                ‖(mvfderiv 𝓘(ℝ, E) val (γ t)
                    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)).2‖ ≤
                  (γ t).time * ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1‖ := by
              rwa [div_le_iff₀ (time_pos (γ t)), mul_comm] at hnorm
            exact h1'.trans
              (mul_le_mul_of_nonneg_right (htime_bound t ht) (norm_nonneg _))
        _ = ENNReal.ofReal (p.time * Real.exp r) * pathELength 𝓘(ℝ, E) γ 0 1 := by
            rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              pathELength_eq_lintegral_mfderivWithin_Icc (I := 𝓘(ℝ, E))]
    have he' : ‖q.space - p.space‖ₑ ≤ ENNReal.ofReal (p.time * Real.exp r * r) := by
      calc
        ‖q.space - p.space‖ₑ
            ≤ ENNReal.ofReal (p.time * Real.exp r) * pathELength 𝓘(ℝ, E) γ 0 1 := he
        _ ≤ ENNReal.ofReal (p.time * Real.exp r) * ENNReal.ofReal r :=
            mul_le_mul_right hlen.le _
        _ = ENNReal.ofReal (p.time * Real.exp r * r) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    rw [← ofReal_norm] at he'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he'
  have hcont : Continuous (fun r : ℝ ↦ p.time * Real.exp r * r) := by
    fun_prop
  have htend :
      Tendsto (fun n : ℕ ↦ p.time * Real.exp (dist p q + 1 / ((n : ℝ) + 1)) *
        (dist p q + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (p.time * Real.exp (dist p q) * dist p q)) := by
    have hseq : Tendsto (fun n : ℕ ↦ dist p q + 1 / ((n : ℝ) + 1)) atTop (𝓝 (dist p q)) := by
      simpa only [add_zero] using
        tendsto_const_nhds (x := dist p q) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hcont.tendsto (dist p q)).comp hseq
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ hstrict _ ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Whenever `E` is a proper metric space (in particular finite-dimensional),
`HyperboloidManifold E` with its induced Riemannian metric is a proper metric space: closed
Riemannian balls have bounded time and spatial coordinates and are therefore compact. -/
instance instProperSpace [ProperSpace E] : ProperSpace (HyperboloidManifold E) where
  isCompact_closedBall p r := by
    have hsub :
        Metric.closedBall p r ⊆
          paramEquiv '' Metric.closedBall (0 : E) (p.time * Real.exp r) := by
      intro q hq
      have hdist : dist q p ≤ r := Metric.mem_closedBall.mp hq
      have htime : q.time ≤ p.time * Real.exp r :=
        (time_le_mul_exp_dist q p).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdist) (time_pos p).le)
      have hnorm : ‖q.space‖ ≤ p.time * Real.exp r :=
        (norm_space_lt_time q).le.trans htime
      refine ⟨q.space, ?_, paramEquiv_space q⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
    exact ((isCompact_closedBall (0 : E) (p.time * Real.exp r)).image
      paramEquiv.continuous).of_isClosed_subset Metric.isClosed_closedBall hsub

/-- Whenever `E` is complete (in particular any finite-dimensional inner product space or Hilbert
space), `HyperboloidManifold E` is metrically complete for its induced Riemannian distance. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (HyperboloidManifold E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have htN : 0 < (u N).time := time_pos (u N)
  have hCpos : 0 < (u N).time * Real.exp 3 := by positivity
  have hsp_cauchy : CauchySeq (fun n ↦ (u n).space) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu (min 1 (ε / ((u N).time * Real.exp 3)))
      (lt_min one_pos (div_pos hε hCpos))
    refine ⟨max N M, fun m hm n hn ↦ ?_⟩
    have hmN : N ≤ m := (le_max_left N M).trans hm
    have hmM : M ≤ m := (le_max_right N M).trans hm
    have hnM : M ≤ n := (le_max_right N M).trans hn
    have hdmN : dist (u m) (u N) < 1 := hN m hmN N le_rfl
    have hdm : (u m).time ≤ (u N).time * Real.exp 1 :=
      (time_le_mul_exp_dist (u m) (u N)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdmN.le) htN.le)
    have hdmn : dist (u m) (u n) < min 1 (ε / ((u N).time * Real.exp 3)) := hM m hmM n hnM
    have hdmn1 : dist (u m) (u n) ≤ 1 := (hdmn.trans_le (min_le_left _ _)).le
    have hdmn2 : dist (u m) (u n) < ε / ((u N).time * Real.exp 3) :=
      hdmn.trans_le (min_le_right _ _)
    have hNexp1 : 0 ≤ (u N).time * Real.exp 1 := mul_nonneg htN.le (Real.exp_pos 1).le
    rw [dist_eq_norm, norm_sub_rev]
    calc
      ‖(u n).space - (u m).space‖
          ≤ (u m).time * Real.exp (dist (u m) (u n)) * dist (u m) (u n) :=
            norm_space_sub_le (u m) (u n)
      _ ≤ ((u N).time * Real.exp 1) * Real.exp 1 * dist (u m) (u n) := by
            gcongr
      _ ≤ ((u N).time * Real.exp 3) * dist (u m) (u n) := by
            have hexp : Real.exp 1 * Real.exp 1 ≤ Real.exp 3 := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by norm_num)
            have hmul :
                (u N).time * Real.exp 1 * Real.exp 1 ≤ (u N).time * Real.exp 3 := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hexp htN.le
            exact mul_le_mul_of_nonneg_right hmul dist_nonneg
      _ < ((u N).time * Real.exp 3) * (ε / ((u N).time * Real.exp 3)) :=
            mul_lt_mul_of_pos_left hdmn2 hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hsp_cauchy
  refine ⟨paramEquiv x, ?_⟩
  have hlim := (paramEquiv.continuous.tendsto x).comp hx
  simpa only [Function.comp_def, paramEquiv_space] using hlim

/-- Along any nonzero spatial ray `n ↦ paramEquiv (n • x)`, the Riemannian distance from the
basepoint diverges to `∞`. -/
theorem tendsto_dist_basepoint_paramEquiv_atTop {x : E} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ dist (basepoint (E := E)) (paramEquiv ((n : ℝ) • x))) atTop atTop := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * ‖x‖)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hnx)
  refine tendsto_atTop_mono' atTop ?_ hlog_tend
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) * ‖x‖ := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    positivity
  have hlt : (n : ℝ) * ‖x‖ ≤ (paramEquiv ((n : ℝ) • x)).time := by
    have h1 := (norm_space_lt_time (paramEquiv ((n : ℝ) • x))).le
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h1
  have hlog : Real.log ((n : ℝ) * ‖x‖) ≤ Real.log (paramEquiv ((n : ℝ) • x)).time :=
    Real.log_le_log hn_pos hlt
  have hdist :
      Real.log (paramEquiv ((n : ℝ) • x)).time ≤
        dist basepoint (paramEquiv ((n : ℝ) • x)) := by
    have h := (le_abs_self (Real.log (paramEquiv ((n : ℝ) • x)).time -
      Real.log (basepoint (E := E)).time)).trans
      (abs_log_time_sub_le_dist (paramEquiv ((n : ℝ) • x)) basepoint)
    simpa [dist_comm] using h
  exact hlog.trans hdist

/-- Whenever `E` is nontrivial, `HyperboloidManifold E` is noncompact. -/
instance instNoncompactSpace [Nontrivial E] : NoncompactSpace (HyperboloidManifold E) := by
  refine ⟨fun hcompact ↦ ?_⟩
  have : CompactSpace (HyperboloidManifold E) := ⟨hcompact⟩
  have hE : CompactSpace E := paramEquiv.symm.compactSpace
  exact NoncompactSpace.noncompact_univ (X := E) hE.isCompact_univ

/-- In finite dimension, every maximal geodesic of `HyperboloidManifold E` is defined for all time
(by the Hopf–Rinow theorem). -/
theorem isGeodesicallyCompleteAt [FiniteDimensional ℝ E] (p : HyperboloidManifold E) :
    TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, E) (HyperboloidManifold E) p :=
  (TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓘(ℝ, E)) p).mp inferInstance

/-- In finite dimension, the Riemannian exponential map of `HyperboloidManifold E` is defined on
the entire tangent space at every point. -/
theorem expDomain_eq_univ [FiniteDimensional ℝ E] (p : HyperboloidManifold E) :
    TauCeti.Manifold.expDomain 𝓘(ℝ, E) (HyperboloidManifold E) p = univ :=
  TauCeti.Manifold.expDomain_eq_univ_iff.mpr (isGeodesicallyCompleteAt p)

end MetricSpaceAndCompleteness

section Witness

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`: `HyperboloidManifold` realizes
a smooth, boundaryless, simply connected, proper, complete, noncompact Riemannian `2`-manifold on
which the radial and tangential unit coordinate directions at `paramEquiv e₀` are orthogonal with
squared Riemannian norms `1 / 2` and `1`, and `dist basepoint p ≥ log √2 > 0`. -/
theorem fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let p : HyperboloidManifold E := paramEquiv (EuclideanSpace.single 0 1)
    let v : TangentSpace 𝓘(ℝ, E) p :=
      (tangentSpaceCastModel 𝓘(ℝ, E) p).symm (EuclideanSpace.single 0 1)
    let w : TangentSpace 𝓘(ℝ, E) p :=
      (tangentSpaceCastModel 𝓘(ℝ, E) p).symm (EuclideanSpace.single 1 1)
    IsManifold 𝓘(ℝ, E) ∞ (HyperboloidManifold E) ∧
    BoundarylessManifold 𝓘(ℝ, E) (HyperboloidManifold E) ∧
    SimplyConnectedSpace (HyperboloidManifold E) ∧
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun q : HyperboloidManifold E ↦ TangentSpace 𝓘(ℝ, E) q) ∧
    IsRiemannianManifold 𝓘(ℝ, E) (HyperboloidManifold E) ∧
    ProperSpace (HyperboloidManifold E) ∧
    CompleteSpace (HyperboloidManifold E) ∧
    NoncompactSpace (HyperboloidManifold E) ∧
    p.time = Real.sqrt 2 ∧
    ‖v‖ ^ 2 = 1 / 2 ∧
    ‖w‖ ^ 2 = 1 ∧
    ⟪v, w⟫_ℝ = 0 ∧
    0 < Real.log (Real.sqrt 2) ∧
    Real.log (Real.sqrt 2) ≤ dist basepoint p := by
  intro E p v w
  have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by
    simp [PiLp.norm_single]
  have he1_norm : ‖(EuclideanSpace.single 1 (1 : ℝ) : E)‖ = 1 := by
    simp [PiLp.norm_single]
  have hinner00 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : E), EuclideanSpace.single 0 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hinner11 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : E), EuclideanSpace.single 1 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have hinner01 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : E), EuclideanSpace.single 1 1⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have hptime : p.time = Real.sqrt 2 := by
    change (paramEquiv (EuclideanSpace.single 0 (1 : ℝ) : E)).time = Real.sqrt 2
    rw [time_paramEquiv, he0_norm]
    norm_num
  have hptimesq : p.time ^ 2 = 2 := by
    rw [hptime, Real.sq_sqrt (by norm_num)]
  have hv_sq : ‖v‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_eq_spatial]
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, p, space_paramEquiv, hinner00, hptimesq]
    norm_num
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_eq_spatial]
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, p, space_paramEquiv, hinner11, hinner01]
    norm_num
  have hvw : ⟪v, w⟫_ℝ = 0 := by
    rw [inner_tangentSpace_eq_spatial]
    simp only [v, w, ContinuousLinearEquiv.apply_symm_apply, p, space_paramEquiv, hinner01]
    norm_num
  have hlog_pos : 0 < Real.log (Real.sqrt 2) :=
    Real.log_pos (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hlog_le : Real.log (Real.sqrt 2) ≤ dist basepoint p := by
    have h := (le_abs_self (Real.log p.time - Real.log (basepoint (E := E)).time)).trans
      (abs_log_time_sub_le_dist p basepoint)
    simpa [hptime, dist_comm] using h
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hptime, hv_sq, hw_sq, hvw, hlog_pos, hlog_le⟩

end Witness

end HyperboloidManifold

end HyperbolicGeometry
