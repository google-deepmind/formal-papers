module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.DoubleDual

/-!
# Vector Bundle Fiber Derivatives, Vertical Lifts, and the Cotangent Fiber Metric Pairing

On the total space `TotalSpace F V` of a real vector bundle `V → B`, restricting a function `f`
to the fiber over `z.proj` defines its **fiber derivative**
`PaperLib.Metriplectic.fiberDeriv f z` as a continuous linear functional on `V z.proj`, without
needing a choice of norm on the fibers `V b`. Dually, every fiber vector `η : V z.proj` embeds into
`TangentSpace (IB.prod 𝓘(ℝ, F)) z` via `PaperLib.Metriplectic.verticalLift z η`, yielding
`mvfderiv (IB.prod 𝓘(ℝ, F)) f z (verticalLift z η) = fiberDeriv f z η` and vanishing projection
differential.

Specializing to the cotangent bundle `CotangentBundle I N` of a finite-dimensional smooth manifold
`N`, double-dual evaluation identifies `fiberDeriv f z` canonically with a tangent vector
`PaperLib.Metriplectic.fiberDerivVec f z : TangentSpace I z.proj` without introducing norm
diamonds when a Riemannian metric is present. Equipping `N` with a `RiemannianBundle` metric yields
the symmetric positive semidefinite **fiber metric pairing**
`PaperLib.Metriplectic.fiberMetricPairing f g z = ⟪fiberDerivVec f z, fiberDerivVec g z⟫`, which
is a symmetric `ℝ`-biderivation, equals the derivative of `f` along the vertical lift of
`(fiberDerivVec g z)♭`, is `C^∞` for smooth `f, g` and a `C^∞` metric, and expands in
`Riemannian.Tensor.chartGramMatrix` and in standard coordinates on `EuclideanSpace ℝ (Fin n)`. All
definitions and results are formalized under standard Lean axioms.

## Main declarations

- `PaperLib.Metriplectic.fiberDeriv`, `PaperLib.Metriplectic.fiberDeriv_def`,
  `PaperLib.Metriplectic.fiberDeriv_eq_fderiv`,
  `PaperLib.Metriplectic.fiberDeriv_apply_eq_deriv`,
  `PaperLib.Metriplectic.fiberDeriv_const`, `PaperLib.Metriplectic.fiberDeriv_comp_proj`,
  `PaperLib.Metriplectic.fiberDeriv_add`, `PaperLib.Metriplectic.fiberDeriv_const_smul`,
  `PaperLib.Metriplectic.fiberDeriv_mul`, `PaperLib.Metriplectic.contMDiff_fiberDeriv`.
- `PaperLib.Metriplectic.verticalLift`, `PaperLib.Metriplectic.verticalLift_apply`,
  `PaperLib.Metriplectic.hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift`,
  `PaperLib.Metriplectic.mvfderiv_verticalLift_eq_fiberDeriv`,
  `PaperLib.Metriplectic.mfderiv_proj_verticalLift`,
  `PaperLib.Metriplectic.contMDiff_verticalLift_section`,
  `PaperLib.Metriplectic.contMDiff_verticalLift_comp`.
- `PaperLib.Metriplectic.fiberDerivVec`, `PaperLib.Metriplectic.apply_fiberDerivVec`,
  `PaperLib.Metriplectic.eq_fiberDerivVec_iff`, `PaperLib.Metriplectic.fiberDerivVec_const`,
  `PaperLib.Metriplectic.fiberDerivVec_comp_proj`, `PaperLib.Metriplectic.fiberDerivVec_add`,
  `PaperLib.Metriplectic.fiberDerivVec_const_smul`, `PaperLib.Metriplectic.fiberDerivVec_mul`,
  `PaperLib.Metriplectic.contMDiff_fiberDerivVec`.
- `PaperLib.Metriplectic.fiberMetricPairing`, `PaperLib.Metriplectic.fiberMetricPairing_def`,
  `PaperLib.Metriplectic.fiberMetricPairing_symm`,
  `PaperLib.Metriplectic.fiberMetricPairing_self_nonneg`,
  `PaperLib.Metriplectic.fiberMetricPairing_self_eq_zero_iff`,
  `PaperLib.Metriplectic.fiberMetricPairing_add_left`,
  `PaperLib.Metriplectic.fiberMetricPairing_add_right`,
  `PaperLib.Metriplectic.fiberMetricPairing_const_smul_left`,
  `PaperLib.Metriplectic.fiberMetricPairing_const_smul_right`,
  `PaperLib.Metriplectic.fiberMetricPairing_mul_left`,
  `PaperLib.Metriplectic.fiberMetricPairing_mul_right`,
  `PaperLib.Metriplectic.fiberMetricPairing_sq_le`,
  `PaperLib.Metriplectic.mvfderiv_verticalLift_innerSL_fiberDerivVec`,
  `PaperLib.Metriplectic.contMDiff_fiberDerivVec_innerSL`,
  `PaperLib.Metriplectic.contMDiff_fiberMetricPairing`.
- `PaperLib.Metriplectic.chartDualCovector`,
  `PaperLib.Metriplectic.fiberDerivVec_eq_sum_chartLocalFrame`,
  `PaperLib.Metriplectic.fiberMetricPairing_eq_chartGramMatrix`,
  `PaperLib.Metriplectic.fiberMetricPairing_euclidean`,
  `PaperLib.Metriplectic.fiberMetricPairing_euclidean_eq_sum_deriv`.

## References

- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
- D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series,
  vol. 142, Cambridge University Press, 1989, `doi:10.1017/cbo9780511526411`.
- Philip J. Morrison, *A paradigm for joined Hamiltonian and dissipative systems*, Physica D:
  Nonlinear Phenomena 18 (1986), no. 1–3, 410–419, `doi:10.1016/0167-2789(86)90209-5`.
- Partha Guha, *Metriplectic structure, Leibniz dynamics and dissipative systems*, Journal of
  Mathematical Analysis and Applications 326 (2006), no. 1, 121–136,
  `doi:10.1016/j.jmaa.2006.02.023`.
* Philip J. Morrison, Yong-Geun Oh, *Metriplectic dynamical systems on contact manifolds*,
  arXiv:2605.09482 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Metriplectic

open Bundle FiberBundle Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

/-! ### Vector bundle fiber derivative and vertical lift -/

section FiberDeriv

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The fiber derivative `d^{fiber}_z f : V z.proj →L[ℝ] ℝ` of a function `f : TotalSpace F V → ℝ`
at `z`, defined by differentiating `f` along the fiber through `z` via the preferred
trivialization at `z.proj`. -/
def fiberDeriv (f : TotalSpace F V → ℝ) (z : TotalSpace F V) : V z.proj →L[ℝ] ℝ :=
  (fderiv ℝ (fun v : F ↦
      f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
    ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd)).comp
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj)

/-- Defining formula for `PaperLib.Metriplectic.fiberDeriv` in the preferred trivialization at
`z.proj`. -/
theorem fiberDeriv_def (f : TotalSpace F V → ℝ) (z : TotalSpace F V) :
    fiberDeriv f z =
      (fderiv ℝ (fun v : F ↦
          f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
        ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd)).comp
          ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj) := by
  rfl

/-- When `f` is differentiable along the fiber at `z` (expressed in the trivialization at `z.proj`),
`fiberDeriv f z η` equals the directional derivative
`deriv (fun s : ℝ ↦ f ⟨z.proj, z.2 + s • η⟩) 0`. -/
theorem fiberDeriv_apply_eq_deriv {f : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : DifferentiableAt ℝ (fun v : F ↦
      f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (η : V z.proj) :
    fiberDeriv f z η = deriv (fun s : ℝ ↦ f ⟨z.proj, z.snd + s • η⟩) 0 := by
  set e := trivializationAt F V z.proj
  have hx : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V z.proj
  let v₀ : F := e.continuousLinearMapAt ℝ z.proj z.snd
  let ξ : F := e.continuousLinearMapAt ℝ z.proj η
  have hline : HasDerivAt (fun s : ℝ ↦ v₀ + s • ξ) ξ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add v₀
  have hf0 : DifferentiableAt ℝ (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v)))
      (v₀ + (0 : ℝ) • ξ) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp := hf0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hEq : ((fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) ∘
      fun s : ℝ ↦ v₀ + s • ξ) = fun s : ℝ ↦ f ⟨z.proj, z.snd + s • η⟩ := by
    funext s
    simp only [Function.comp_apply, v₀, ξ, map_add, map_smul, e.symmL_continuousLinearMapAt hx]
  rw [hEq] at hcomp
  rw [fiberDeriv_def, ContinuousLinearMap.comp_apply]
  simpa only [zero_smul, add_zero] using hcomp.deriv.symm

/-- The fiber derivative of a constant function vanishes. -/
@[simp]
theorem fiberDeriv_const (c : ℝ) (z : TotalSpace F V) :
    fiberDeriv (fun _ : TotalSpace F V ↦ c) z = 0 := by
  rw [fiberDeriv_def, (hasFDerivAt_const c _).fderiv, ContinuousLinearMap.zero_comp]

/-- The fiber derivative of a function pulled back from the base vanishes. -/
@[simp]
theorem fiberDeriv_comp_proj (g : B → ℝ) (z : TotalSpace F V) :
    fiberDeriv (fun w : TotalSpace F V ↦ g w.proj) z = 0 := by
  rw [fiberDeriv_def]
  change (fderiv ℝ (fun _ : F ↦ g z.proj) _).comp _ = 0
  rw [(hasFDerivAt_const (g z.proj) _).fderiv, ContinuousLinearMap.zero_comp]

/-- Additivity of `fiberDeriv` for functions differentiable along the fiber at `z`. -/
theorem fiberDeriv_add {f g : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : DifferentiableAt ℝ (fun v : F ↦
      f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg : DifferentiableAt ℝ (fun v : F ↦
      g (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberDeriv (f + g) z = fiberDeriv f z + fiberDeriv g z := by
  rw [fiberDeriv_def, fiberDeriv_def, fiberDeriv_def]
  have hsum : (fun v : F ↦ (f + g) (TotalSpace.mk' F z.proj
      ((trivializationAt F V z.proj).symmL ℝ z.proj v))) =
      (fun v : F ↦ f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v))) +
        fun v : F ↦ g (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)) :=
    rfl
  rw [hsum, fderiv_add hf hg, ContinuousLinearMap.add_comp]

/-- Scalar multiplication homogeneity of `fiberDeriv`. -/
@[simp]
theorem fiberDeriv_const_smul (c : ℝ) (f : TotalSpace F V → ℝ) (z : TotalSpace F V) :
    fiberDeriv (c • f) z = c • fiberDeriv f z := by
  rw [fiberDeriv_def, fiberDeriv_def]
  have hsmul : (fun v : F ↦ (c • f) (TotalSpace.mk' F z.proj
      ((trivializationAt F V z.proj).symmL ℝ z.proj v))) =
      c • fun v : F ↦ f (TotalSpace.mk' F z.proj
        ((trivializationAt F V z.proj).symmL ℝ z.proj v)) := rfl
  rw [hsmul, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_comp]

/-- Negation rule for `fiberDeriv`. -/
@[simp]
theorem fiberDeriv_neg (f : TotalSpace F V → ℝ) (z : TotalSpace F V) :
    fiberDeriv (-f) z = -fiberDeriv f z := by
  have hneg : (-f : TotalSpace F V → ℝ) = (-1 : ℝ) • f := by funext x; simp
  rw [hneg, fiberDeriv_const_smul]
  exact neg_one_smul ℝ (fiberDeriv f z)

/-- Leibniz rule for `fiberDeriv` of a pointwise product of functions differentiable along the
fiber at `z`. -/
theorem fiberDeriv_mul {f g : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : DifferentiableAt ℝ (fun v : F ↦
      f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg : DifferentiableAt ℝ (fun v : F ↦
      g (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberDeriv (f * g) z = f z • fiberDeriv g z + g z • fiberDeriv f z := by
  set e := trivializationAt F V z.proj
  have hx : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V z.proj
  have hz : TotalSpace.mk' F z.proj
      (e.symmL ℝ z.proj (e.continuousLinearMapAt ℝ z.proj z.snd)) = z := by
    rw [e.symmL_continuousLinearMapAt hx]
  rw [fiberDeriv_def, fiberDeriv_def, fiberDeriv_def]
  have hmul : (fun v : F ↦ (f * g) (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) =
      (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) *
        fun v : F ↦ g (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v)) := rfl
  rw [hmul, fderiv_mul hf hg, hz, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp]

end FiberDeriv

section NormedFiberDeriv

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- When the fibers carry normed vector space structures compatible with their bundle topologies,
`PaperLib.Metriplectic.fiberDeriv f z` coincides with the Fréchet derivative of the fiber
restriction `v ↦ f (TotalSpace.mk' F z.proj v)` at `z.2`. -/
theorem fiberDeriv_eq_fderiv (f : TotalSpace F V → ℝ) (z : TotalSpace F V) :
    fiberDeriv f z = fderiv ℝ (fun v : V z.proj ↦ f (TotalSpace.mk' F z.proj v)) z.snd := by
  set e := trivializationAt F V z.proj
  have hx : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V z.proj
  let A : V z.proj ≃L[ℝ] F := e.continuousLinearEquivAt ℝ z.proj hx
  have hAsymm : (A.symm : F → V z.proj) = e.symmL ℝ z.proj :=
    e.symm_continuousLinearEquivAt_eq hx
  have hA : (A : V z.proj → F) = e.continuousLinearMapAt ℝ z.proj :=
    e.coe_continuousLinearEquivAt_eq hx
  have hfun : (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) =
      (fun u : V z.proj ↦ f (TotalSpace.mk' F z.proj u)) ∘ A.symm := by
    funext v; simp [← hAsymm]
  rw [fiberDeriv_def, hfun, ← hA, ContinuousLinearEquiv.comp_right_fderiv]
  ext η
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [show (trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj η = A η from
    (congrFun hA η).symm, A.symm_apply_apply z.snd, A.symm_apply_apply η]

/-- When the fibers carry compatible norms and `v ↦ f (TotalSpace.mk' F z.proj v)` is
differentiable at `z.2`, `fiberDeriv f z η` equals
`deriv (fun s : ℝ ↦ f ⟨z.proj, z.2 + s • η⟩) 0`. -/
theorem fiberDeriv_apply_eq_deriv_of_differentiableAt
    {f : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : DifferentiableAt ℝ (fun v : V z.proj ↦ f (TotalSpace.mk' F z.proj v)) z.snd)
    (η : V z.proj) :
    fiberDeriv f z η = deriv (fun s : ℝ ↦ f ⟨z.proj, z.snd + s • η⟩) 0 := by
  set e := trivializationAt F V z.proj
  have hx : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V z.proj
  let A : V z.proj ≃L[ℝ] F := e.continuousLinearEquivAt ℝ z.proj hx
  have hAsymm : (A.symm : F → V z.proj) = e.symmL ℝ z.proj :=
    e.symm_continuousLinearEquivAt_eq hx
  have hA : (A : V z.proj → F) = e.continuousLinearMapAt ℝ z.proj :=
    e.coe_continuousLinearEquivAt_eq hx
  have hf' : DifferentiableAt ℝ (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v)))
      (e.continuousLinearMapAt ℝ z.proj z.snd) := by
    have hfun : (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) =
        (fun u : V z.proj ↦ f (TotalSpace.mk' F z.proj u)) ∘ A.symm := by
      funext v; simp [← hAsymm]
    rw [hfun, ← hA]
    exact (A.symm_apply_apply z.snd ▸ hf).comp _ A.symm.differentiableAt
  exact fiberDeriv_apply_eq_deriv hf' η

end NormedFiberDeriv

section VerticalLift

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (IB) in
/-- The canonical **vertical lift** `V z.proj →L[ℝ] TangentSpace (IB.prod 𝓘(ℝ, F)) z` at a point
`z` of the total space, sending a fiber vector `η` to `(0, e.continuousLinearMapAt ℝ z.proj η)` in
the preferred bundle chart at `z`. -/
def verticalLift (z : TotalSpace F V) :
    V z.proj →L[ℝ] TangentSpace (IB.prod 𝓘(ℝ, F)) z :=
  (tangentSpaceCastModel (IB.prod 𝓘(ℝ, F)) z).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ EB F).comp
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj))

/-- Coordinate formula for `PaperLib.Metriplectic.verticalLift` in the preferred chart at `z`. -/
theorem verticalLift_apply (z : TotalSpace F V) (η : V z.proj) :
    verticalLift IB z η =
      ((0 : EB), (trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj η) := by
  rfl

/-- Along the affine line `s ↦ TotalSpace.mk' F z.proj (z.2 + s • η)` in the fiber of `z`,
the manifold derivative at `0` sends `1` to `verticalLift IB z η`. -/
theorem hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift (z : TotalSpace F V) (η : V z.proj) :
    HasMFDerivAt 𝓘(ℝ) (IB.prod 𝓘(ℝ, F))
      (fun s : ℝ ↦ TotalSpace.mk' F z.proj (z.snd + s • η)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift IB z η)) :=
  TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (IB := IB) z.proj z.snd η

private lemma totalSpaceMk_symmL_continuousLinearMapAt (z : TotalSpace F V) :
    TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd)) = z := by
  have hb : z.proj ∈ (trivializationAt F V z.proj).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F V z.proj
  rw [(trivializationAt F V z.proj).symmL_continuousLinearMapAt hb]

/-- The fiber inclusion map `v ↦ TotalSpace.mk' F b (e.symmL ℝ b v)` is `C^n` for every `n`. -/
private lemma contMDiff_totalSpaceMk_symmL {n : WithTop ℕ∞} (b : B) :
    ContMDiff 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F)) n
      (fun v : F ↦ TotalSpace.mk' F b ((trivializationAt F V b).symmL ℝ b v)) := by
  intro v
  set e := trivializationAt F V b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V b
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩
  refine contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  change (e ⟨b, e.symmL ℝ b w⟩).2 = w
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb, e.continuousLinearMapAt_symmL hb]

/-- Any function `f : TotalSpace F V → ℝ` that is manifold-differentiable at `z` is Fréchet
differentiable along the fiber at `z` in the trivialization at `z.proj`. -/
theorem differentiableAt_fiber_of_mdifferentiableAt {f : TotalSpace F V → ℝ}
    {z : TotalSpace F V} (hf : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) f z) :
    DifferentiableAt ℝ (fun v : F ↦
      f (TotalSpace.mk' F z.proj ((trivializationAt F V z.proj).symmL ℝ z.proj v)))
      ((trivializationAt F V z.proj).continuousLinearMapAt ℝ z.proj z.snd) := by
  set e := trivializationAt F V z.proj
  let v₀ : F := e.continuousLinearMapAt ℝ z.proj z.snd
  have hz0 : TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v₀) = z :=
    totalSpaceMk_symmL_continuousLinearMapAt z
  have hι : MDifferentiableAt 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F))
      (fun v : F ↦ TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v)) v₀ :=
    (contMDiff_totalSpaceMk_symmL (IB := IB) (n := 1) z.proj v₀).mdifferentiableAt one_ne_zero
  exact mdifferentiableAt_iff_differentiableAt.mp (hf.comp_of_eq v₀ hι hz0)

/-- Differentiating `f : TotalSpace F V → ℝ` along the vertical lift of `η` recovers the fiber
derivative `fiberDeriv f z η`. -/
theorem mvfderiv_verticalLift_eq_fiberDeriv {f : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) f z) (η : V z.proj) :
    mvfderiv (IB.prod 𝓘(ℝ, F)) f z (verticalLift IB z η) = fiberDeriv f z η := by
  have hγ := hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift (IB := IB) z η
  have hz0 : TotalSpace.mk' F z.proj (z.snd + (0 : ℝ) • η) = z := by simp
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve (g := f) (t := (0 : ℝ))
    (hz0.symm ▸ hf) hγ
  have hderiv := hd.deriv
  rw [hz0] at hderiv
  rw [← hderiv]
  exact (fiberDeriv_apply_eq_deriv (differentiableAt_fiber_of_mdifferentiableAt hf) η).symm

/-- The bundle projection annihilates every vertical lift: `dπ_z (verticalLift IB z η) = 0`. -/
@[simp]
theorem mfderiv_proj_verticalLift (z : TotalSpace F V) (η : V z.proj) :
    mfderiv (IB.prod 𝓘(ℝ, F)) IB TotalSpace.proj z (verticalLift IB z η) = 0 := by
  have hγ := hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift (IB := IB) z η
  have h1 : mfderiv 𝓘(ℝ) (IB.prod 𝓘(ℝ, F))
      (fun s : ℝ ↦ TotalSpace.mk' F z.proj (z.snd + s • η)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = verticalLift IB z η := by
    rw [hγ.mfderiv]
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLift IB z η)) (1 : ℝ) = verticalLift IB z η
    simp
  have h := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((contMDiff_proj V).mdifferentiableAt (n := 1) one_ne_zero (x := z))
    hγ.mdifferentiableAt (by simp)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  rw [h1] at h
  rw [show (TotalSpace.proj ∘ fun s : ℝ ↦ TotalSpace.mk' F z.proj (z.snd + s • η)) =
      fun _ ↦ z.proj from rfl, mfderiv_const] at h
  exact h.symm.trans (zero_apply _)

/-- Additivity of `fiberDeriv` for functions manifold-differentiable at `z`. -/
theorem fiberDeriv_add_of_mdifferentiableAt {f g : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) f z)
    (hg : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) g z) :
    fiberDeriv (f + g) z = fiberDeriv f z + fiberDeriv g z :=
  fiberDeriv_add (differentiableAt_fiber_of_mdifferentiableAt hf)
    (differentiableAt_fiber_of_mdifferentiableAt hg)

/-- Leibniz rule for `fiberDeriv` of a product of functions manifold-differentiable at `z`. -/
theorem fiberDeriv_mul_of_mdifferentiableAt {f g : TotalSpace F V → ℝ} {z : TotalSpace F V}
    (hf : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) f z)
    (hg : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) g z) :
    fiberDeriv (f * g) z = f z • fiberDeriv g z + g z • fiberDeriv f z :=
  fiberDeriv_mul (differentiableAt_fiber_of_mdifferentiableAt hf)
    (differentiableAt_fiber_of_mdifferentiableAt hg)

/-- Reading `fiberDeriv f z` in the fixed trivialization `e = trivializationAt F V z₀.proj` gives
the Fréchet derivative of `u ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj u))` at `(e z).2`. -/
private lemma fiberDeriv_comp_symmL_eq_fderiv {z₀ z : TotalSpace F V}
    (hz : z.proj ∈ (trivializationAt F V z₀.proj).baseSet) (f : TotalSpace F V → ℝ) :
    (fiberDeriv f z).comp ((trivializationAt F V z₀.proj).symmL ℝ z.proj) =
      fderiv ℝ (fun u : F ↦
        f (TotalSpace.mk' F z.proj ((trivializationAt F V z₀.proj).symmL ℝ z.proj u)))
        ((trivializationAt F V z₀.proj z).2) := by
  set e₀ := trivializationAt F V z₀.proj
  set e := trivializationAt F V z.proj
  have hbz : z.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V z.proj
  let A₀ : F ≃L[ℝ] V z.proj := (e₀.continuousLinearEquivAt ℝ z.proj hz).symm
  let A : V z.proj ≃L[ℝ] F := e.continuousLinearEquivAt ℝ z.proj hbz
  let L : F ≃L[ℝ] F := A₀.trans A
  have hA₀ : (A₀ : F → V z.proj) = e₀.symmL ℝ z.proj := e₀.symm_continuousLinearEquivAt_eq hz
  have hA : (A : V z.proj → F) = e.continuousLinearMapAt ℝ z.proj :=
    e.coe_continuousLinearEquivAt_eq hbz
  have hfun : (fun u : F ↦ f (TotalSpace.mk' F z.proj (e₀.symmL ℝ z.proj u))) =
      (fun v : F ↦ f (TotalSpace.mk' F z.proj (e.symmL ℝ z.proj v))) ∘ L := by
    funext u
    have hL : e.symmL ℝ z.proj (L u) = e₀.symmL ℝ z.proj u := by
      change e.symmL ℝ z.proj (A (A₀ u)) = e₀.symmL ℝ z.proj u
      rw [hA, e.symmL_continuousLinearMapAt hbz, hA₀]
    rw [Function.comp_apply, hL]
  have hLval : L (e₀ z).2 = e.continuousLinearMapAt ℝ z.proj z.snd := by
    change A (A₀ (e₀ z).2) = _
    rw [hA₀, ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hz z.snd,
      e₀.symmL_continuousLinearMapAt hz, hA]
  rw [hfun, ContinuousLinearEquiv.comp_right_fderiv, hLval]
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, fiberDeriv_def]
  congr 1
  change e.continuousLinearMapAt ℝ z.proj (e₀.symmL ℝ z.proj u) = A (A₀ u)
  rw [hA, hA₀]

/-- **Smoothness of the fiber derivative**: if `f : TotalSpace F V → ℝ` is `C^n` on the total
space and `m + 1 ≤ n`, then `z ↦ fiberDeriv f z` is a `C^m` map into the dual bundle over `B`. -/
theorem contMDiff_fiberDeriv {m n : WithTop ℕ∞}
    [IsManifold (IB.prod 𝓘(ℝ, F)) 1 (TotalSpace F V)]
    {f : TotalSpace F V → ℝ} (hf : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) n f)
    (hmn : m + 1 ≤ n) :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) m
      (fun z ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun b : B ↦ V b →L[ℝ] ℝ) z.proj
        (fiberDeriv f z)) := by
  intro z₀
  set e₀ := trivializationAt F V z₀.proj
  have hbase : ∀ᶠ z in 𝓝 z₀, z.proj ∈ e₀.baseSet :=
    (FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
      (e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V z₀.proj))
  have hg : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) m (fun z : TotalSpace F V ↦ (e₀ z).2) z₀ :=
    Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := IB) z₀
  have hk : ContMDiffAt ((IB.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : TotalSpace F V × F ↦ TotalSpace.mk' F p.1.proj (e₀.symmL ℝ p.1.proj p.2))
      (z₀, (e₀ z₀).2) := by
    have hproj : ContMDiffAt ((IB.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) IB n
        (fun p : TotalSpace F V × F ↦ p.1.proj) (z₀, (e₀ z₀).2) :=
      (contMDiffAt_proj V).comp (z₀, (e₀ z₀).2) contMDiffAt_fst
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hproj, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbase] with p hp
    rw [e₀.symmL_apply (R := ℝ) hp, e₀.apply_mk_symm hp]
  have hd := ContMDiffAt.mfderiv
    (fun z u ↦ f (TotalSpace.mk' F z.proj (e₀.symmL ℝ z.proj u)))
    (fun z ↦ (e₀ z).2) ((hf _).comp _ hk) hg hmn
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj V, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase] with z hz
  ext u
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, inTangentCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space,
    mfderiv_eq_fderiv]
  change (fiberDeriv f z) (e₀.symmL ℝ z.proj u) =
    fderiv ℝ (fun u : F ↦ f (TotalSpace.mk' F z.proj (e₀.symmL ℝ z.proj u))) (e₀ z).2 u
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (· u) (fiberDeriv_comp_symmL_eq_fderiv hz f)

/-- **Smoothness of the vertical lift of a smooth bundle section over the total space**: if
`s z : V z.proj` varies `C^n`-smoothly with `z : TotalSpace F V`, then
`z ↦ ⟨z, verticalLift IB z (s z)⟩` is a `C^n` vector field on `TotalSpace F V`. -/
theorem contMDiff_verticalLift_section {n : WithTop ℕ∞}
    [IsManifold (IB.prod 𝓘(ℝ, F)) 1 (TotalSpace F V)]
    {s : ∀ z : TotalSpace F V, V z.proj}
    (hs : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      (fun z ↦ TotalSpace.mk' F z.proj (s z))) :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)).tangent n
      (fun z ↦ (⟨z, verticalLift IB z (s z)⟩ :
        TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) := by
  intro z₀
  rw [contMDiffAt_section_iff]
  set e₀ := trivializationAt F V z₀.proj
  set eT := trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(ℝ, F))) z₀
  have hchart : (chartAt (ModelProd HB F) z₀).source ∈ 𝓝 z₀ :=
    chart_source_mem_nhds (ModelProd HB F) z₀
  have hbase : ∀ᶠ z in 𝓝 z₀, z.proj ∈ e₀.baseSet :=
    (FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
      (e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V z₀.proj))
  have hsnd : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) n
      (fun z ↦ (e₀ (TotalSpace.mk' F z.proj (s z))).2) z₀ :=
    (contMDiffAt_totalSpace_iff.mp (hs z₀)).2
  have hprod : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, EB × F) n
      (fun z ↦ ((0 : EB), (e₀ (TotalSpace.mk' F z.proj (s z))).2)) z₀ :=
    (contMDiffAt_const (c := (0 : EB)) :
      ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) n _ z₀).prodMk_space hsnd
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hchart, hbase] with z hz hzb
  have hzT : z ∈ eT.baseSet := by
    simpa [eT, TangentBundle.trivializationAt_baseSet] using hz
  rw [← eT.continuousLinearMapAt_apply_of_mem (R := ℝ) hzT,
    TangentBundle.continuousLinearMapAt_trivializationAt hz]
  let γ : ℝ → TotalSpace F V := fun t ↦ TotalSpace.mk' F z.proj (z.snd + t • s z)
  have hγ := hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift (IB := IB) z (s z)
  have hext : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, EB × F)
      (extChartAt (IB.prod 𝓘(ℝ, F)) z₀) z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  have hz0 : γ 0 = z := by simp [γ]
  have hd1 := TauCeti.Manifold.hasDerivAt_comp_curve (t := (0 : ℝ)) (hz0.symm ▸ hext) hγ
  have hcoord : extChartAt (IB.prod 𝓘(ℝ, F)) z₀ ∘ γ =
      fun t : ℝ ↦ (extChartAt IB z₀.proj z.proj,
        (e₀ z).2 + t • e₀.continuousLinearMapAt ℝ z.proj (s z)) := by
    funext t
    rw [Function.comp_apply, FiberBundle.extChartAt, PartialEquiv.trans_apply,
      PartialEquiv.prod_coe, PartialEquiv.refl_coe]
    dsimp only
    rw [id_eq]
    have hfst : (e₀ (γ t)).1 = z.proj := e₀.coe_fst (e₀.mem_source.mpr hzb)
    have hsnd' : (e₀ (γ t)).2 = (e₀ z).2 + t • e₀.continuousLinearMapAt ℝ z.proj (s z) := by
      rw [← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb,
        ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb, map_add, map_smul]
    exact Prod.ext (congrArg (extChartAt IB z₀.proj) hfst) hsnd'
  have hd2 : HasDerivAt (extChartAt (IB.prod 𝓘(ℝ, F)) z₀ ∘ γ)
      ((0 : EB), e₀.continuousLinearMapAt ℝ z.proj (s z)) 0 := by
    rw [hcoord]
    have h1 : HasFDerivAt (fun _ : ℝ ↦ extChartAt IB z₀.proj z.proj)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : EB)) 0 :=
      (hasDerivAt_const (0 : ℝ) (extChartAt IB z₀.proj z.proj)).hasFDerivAt
    have h2' : HasDerivAt (fun t : ℝ ↦ (e₀ z).2 + t • e₀.continuousLinearMapAt ℝ z.proj (s z))
        (e₀.continuousLinearMapAt ℝ z.proj (s z)) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (e₀.continuousLinearMapAt ℝ z.proj (s z))).const_add
          (e₀ z).2
    simpa using (h1.prodMk h2'.hasFDerivAt).hasDerivAt
  have huniq := hd1.unique hd2
  have hz0' : TotalSpace.mk' F z.proj (z.snd + (0 : ℝ) • s z) = z := hz0
  rw [hz0'] at huniq
  have hfin : ((0 : EB), e₀.continuousLinearMapAt ℝ z.proj (s z)) =
      ((0 : EB), (e₀ ⟨z.proj, s z⟩).2) :=
    congrArg ((0 : EB), ·) (e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb (s z))
  exact huniq.trans hfin

/-- **Smoothness of the vertical lift of a fiber-preserving smooth bundle endomorphism**:
if `σ : TotalSpace F V → TotalSpace F V` satisfies `∀ z, (σ z).proj = z.proj` and is `C^n`, then
`z ↦ ⟨z, verticalLift IB z (hproj z ▸ (σ z).2)⟩` is a `C^n` vector field on `TotalSpace F V`. -/
theorem contMDiff_verticalLift_comp {n : WithTop ℕ∞}
    [IsManifold (IB.prod 𝓘(ℝ, F)) 1 (TotalSpace F V)]
    {σ : TotalSpace F V → TotalSpace F V} (hproj : ∀ z, (σ z).proj = z.proj)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n σ) :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)).tangent n
      (fun z ↦ (⟨z, verticalLift IB z (hproj z ▸ (σ z).snd)⟩ :
        TangentBundle (IB.prod 𝓘(ℝ, F)) (TotalSpace F V))) := by
  refine contMDiff_verticalLift_section (IB := IB) (s := fun z ↦ hproj z ▸ (σ z).snd) ?_
  refine hσ.congr fun z ↦ ?_
  exact TotalSpace.ext (hproj z).symm (eqRec_heq (hproj z) (σ z).snd)

end VerticalLift

/-! ### Cotangent fiber derivative vector and Riemannian fiber metric pairing -/

section FiberDerivVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The tangent vector `fiberDerivVec f z : TangentSpace I z.proj` canonically representing the
fiber derivative `PaperLib.Metriplectic.fiberDeriv f z : (TangentSpace I z.proj →L[ℝ] ℝ) →L[ℝ] ℝ`
via finite-dimensional double-dual evaluation, avoiding any choice of norm on
`TangentSpace I z.proj`. -/
def fiberDerivVec (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    TangentSpace I z.proj :=
  (TauCeti.bundleDoubleDualEquiv (𝕜 := ℝ) (F := E) (TangentSpace I) z.proj).symm
    (fiberDeriv f z)

/-- Evaluating any covector `η : TangentSpace I z.proj →L[ℝ] ℝ` on `fiberDerivVec f z` returns
`PaperLib.Metriplectic.fiberDeriv f z η`. -/
@[simp, grind =]
theorem apply_fiberDerivVec (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N)
    (η : TangentSpace I z.proj →L[ℝ] ℝ) :
    η (fiberDerivVec f z) = fiberDeriv f z η :=
  TauCeti.apply_bundleDoubleDualEquiv_symm (F := E) (TangentSpace I) z.proj _ η

/-- Uniqueness characterization of `fiberDerivVec f z` by pairing with arbitrary covectors. -/
theorem eq_fiberDerivVec_iff (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N)
    (v : TangentSpace I z.proj) :
    v = fiberDerivVec f z ↔
      ∀ η : TangentSpace I z.proj →L[ℝ] ℝ, η v = fiberDeriv f z η := by
  refine ⟨fun h η ↦ h ▸ apply_fiberDerivVec f z η, fun h ↦ ?_⟩
  apply (TauCeti.bundleDoubleDualEquiv (𝕜 := ℝ) (F := E) (TangentSpace I) z.proj).injective
  ext η
  rw [TauCeti.bundleDoubleDualEquiv_apply, h η, ← apply_fiberDerivVec f z η,
    TauCeti.bundleDoubleDualEquiv_apply]

/-- `fiberDerivVec` vanishes on constant functions. -/
@[simp]
theorem fiberDerivVec_const (c : ℝ) (z : CotangentBundle I N) :
    fiberDerivVec (fun _ : CotangentBundle I N ↦ c) z = 0 := by
  symm
  rw [eq_fiberDerivVec_iff]
  intro η
  simp

/-- `fiberDerivVec` vanishes on functions pulled back along the bundle projection. -/
@[simp]
theorem fiberDerivVec_comp_proj (g : N → ℝ) (z : CotangentBundle I N) :
    fiberDerivVec (fun w : CotangentBundle I N ↦ g w.proj) z = 0 := by
  symm
  rw [eq_fiberDerivVec_iff]
  intro η
  simp

/-- Additivity of `fiberDerivVec` for functions differentiable along the fiber at `z`. -/
theorem fiberDerivVec_add {f g : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hf : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberDerivVec (f + g) z = fiberDerivVec f z + fiberDerivVec g z := by
  symm
  rw [eq_fiberDerivVec_iff]
  intro η
  rw [fiberDeriv_add hf hg, add_apply, map_add,
    apply_fiberDerivVec, apply_fiberDerivVec]

/-- Additivity of `fiberDerivVec` for functions manifold-differentiable at `z`. -/
theorem fiberDerivVec_add_of_mdifferentiableAt {f g : CotangentBundle I N → ℝ}
    {z : CotangentBundle I N}
    (hf : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f z)
    (hg : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g z) :
    fiberDerivVec (f + g) z = fiberDerivVec f z + fiberDerivVec g z :=
  fiberDerivVec_add (differentiableAt_fiber_of_mdifferentiableAt hf)
    (differentiableAt_fiber_of_mdifferentiableAt hg)

/-- Scalar multiplication homogeneity of `fiberDerivVec`. -/
@[simp]
theorem fiberDerivVec_const_smul (c : ℝ) (f : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberDerivVec (c • f) z = c • fiberDerivVec f z := by
  symm
  rw [eq_fiberDerivVec_iff]
  intro η
  rw [fiberDeriv_const_smul, smul_apply, map_smul, apply_fiberDerivVec]

/-- Negation rule for `fiberDerivVec`. -/
@[simp]
theorem fiberDerivVec_neg (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    fiberDerivVec (-f) z = -fiberDerivVec f z := by
  have hneg : (-f : CotangentBundle I N → ℝ) = (-1 : ℝ) • f := by funext x; simp
  rw [hneg, fiberDerivVec_const_smul, neg_one_smul]

/-- Leibniz rule for `fiberDerivVec` of a product of functions differentiable along the fiber at
`z`. -/
theorem fiberDerivVec_mul {f g : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hf : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberDerivVec (f * g) z = f z • fiberDerivVec g z + g z • fiberDerivVec f z := by
  symm
  rw [eq_fiberDerivVec_iff]
  intro η
  rw [fiberDeriv_mul hf hg, add_apply, smul_apply, smul_apply, map_add, map_smul,
    map_smul, apply_fiberDerivVec, apply_fiberDerivVec]

/-- Leibniz rule for `fiberDerivVec` of a product of functions manifold-differentiable at `z`. -/
theorem fiberDerivVec_mul_of_mdifferentiableAt {f g : CotangentBundle I N → ℝ}
    {z : CotangentBundle I N}
    (hf : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f z)
    (hg : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g z) :
    fiberDerivVec (f * g) z = f z • fiberDerivVec g z + g z • fiberDerivVec f z :=
  fiberDerivVec_mul (differentiableAt_fiber_of_mdifferentiableAt hf)
    (differentiableAt_fiber_of_mdifferentiableAt hg)

section SmoothFiberDerivVec

private local instance instStrongDualTopAddGroup :
    ∀ x : N, IsTopologicalAddGroup (StrongDual ℝ (TangentSpace I x)) :=
  fun _ ↦ inferInstance

private local instance instStrongDualContinuousSMul :
    ∀ x : N, ContinuousSMul ℝ (StrongDual ℝ (TangentSpace I x)) :=
  fun _ ↦ inferInstance

private local instance instDoubleDualTopAddGroup :
    ∀ x : N, IsTopologicalAddGroup (StrongDual ℝ (StrongDual ℝ (TangentSpace I x))) :=
  fun _ ↦ inferInstance

private local instance instDoubleDualContinuousSMul :
    ∀ x : N, ContinuousSMul ℝ (StrongDual ℝ (StrongDual ℝ (TangentSpace I x))) :=
  fun _ ↦ inferInstance

attribute [local instance] Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace
  Bundle.ContinuousLinearMap.fiberBundle Bundle.ContinuousLinearMap.vectorBundle

/-- **Smoothness of `fiberDerivVec`**: if `g : CotangentBundle I N → ℝ` is `C^∞`, then
`z ↦ TotalSpace.mk' E z.proj (fiberDerivVec g z)` is a `C^∞` map into `TangentBundle I N`. -/
theorem contMDiff_fiberDerivVec [IsManifold I ∞ N] {g : CotangentBundle I N → ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I.tangent ∞
      (fun z ↦ TotalSpace.mk' E z.proj (fiberDerivVec g z)) := by
  let : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  let : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  have hDD :=
    (TauCeti.contMDiff_bundleDoubleDualEquiv_symm (𝕜 := ℝ) (I := I) (F := E)
      (V := TangentSpace I) (n := ∞)).comp
      (contMDiff_proj (F := E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ))
  have hFD := contMDiff_fiberDeriv (IB := I) (F := E →L[ℝ] ℝ)
    (V := fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) (m := ∞) (n := ∞) hg le_rfl
  exact hDD.clm_bundle_apply hFD

end SmoothFiberDerivVec

end FiberDerivVec

/-! ### Riemannian fiber metric pairing -/

section FiberMetricPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]

/-- The **fiber metric pairing** `⟨∂f/∂p, ∂g/∂p⟩_z := g_z(fiberDerivVec f z, fiberDerivVec g z)`
on the cotangent bundle `CotangentBundle I N` of a Riemannian manifold `N`. -/
def fiberMetricPairing (f g : CotangentBundle I N → ℝ) (z : CotangentBundle I N) : ℝ :=
  inner ℝ (fiberDerivVec f z) (fiberDerivVec g z)

/-- Definitional formula for `PaperLib.Metriplectic.fiberMetricPairing`. -/
theorem fiberMetricPairing_def (f g : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    fiberMetricPairing f g z = inner ℝ (fiberDerivVec f z) (fiberDerivVec g z) := by
  rfl

/-- Symmetry of `fiberMetricPairing`. -/
theorem fiberMetricPairing_symm (f g : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    fiberMetricPairing f g z = fiberMetricPairing g f z :=
  real_inner_comm _ _

/-- Nonnegativity of `fiberMetricPairing f f z`. -/
theorem fiberMetricPairing_self_nonneg (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    0 ≤ fiberMetricPairing f f z :=
  real_inner_self_nonneg

/-- Diagonal vanishing of `fiberMetricPairing` at `z` holds iff `fiberDerivVec f z = 0`. -/
theorem fiberMetricPairing_self_eq_zero_iff (f : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing f f z = 0 ↔ fiberDerivVec f z = 0 :=
  inner_self_eq_zero

/-- `fiberMetricPairing` vanishes when the left argument is constant. -/
@[simp]
theorem fiberMetricPairing_const_left (c : ℝ) (g : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing (fun _ ↦ c) g z = 0 := by
  rw [fiberMetricPairing_def, fiberDerivVec_const, inner_zero_left]

/-- `fiberMetricPairing` vanishes when the right argument is constant. -/
@[simp]
theorem fiberMetricPairing_const_right (f : CotangentBundle I N → ℝ) (c : ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing f (fun _ ↦ c) z = 0 := by
  rw [fiberMetricPairing_symm, fiberMetricPairing_const_left]

/-- `fiberMetricPairing` vanishes when the left argument depends only on the base point. -/
@[simp]
theorem fiberMetricPairing_comp_proj_left (h : N → ℝ) (g : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing (fun w ↦ h w.proj) g z = 0 := by
  rw [fiberMetricPairing_def, fiberDerivVec_comp_proj, inner_zero_left]

/-- `fiberMetricPairing` vanishes when the right argument depends only on the base point. -/
@[simp]
theorem fiberMetricPairing_comp_proj_right (f : CotangentBundle I N → ℝ) (h : N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing f (fun w ↦ h w.proj) z = 0 := by
  rw [fiberMetricPairing_symm, fiberMetricPairing_comp_proj_left]

/-- Left additivity of `fiberMetricPairing` for functions differentiable along the fiber at `z`. -/
theorem fiberMetricPairing_add_left {f₁ f₂ : CotangentBundle I N → ℝ}
    (g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hf₁ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f₁ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hf₂ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f₂ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberMetricPairing (f₁ + f₂) g z =
      fiberMetricPairing f₁ g z + fiberMetricPairing f₂ g z := by
  rw [fiberMetricPairing_def, fiberDerivVec_add hf₁ hf₂, inner_add_left,
    fiberMetricPairing_def, fiberMetricPairing_def]

/-- Right additivity of `fiberMetricPairing` for functions differentiable along the fiber at `z`. -/
theorem fiberMetricPairing_add_right (f : CotangentBundle I N → ℝ)
    {g₁ g₂ : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hg₁ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g₁ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg₂ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g₂ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberMetricPairing f (g₁ + g₂) z =
      fiberMetricPairing f g₁ z + fiberMetricPairing f g₂ z := by
  rw [fiberMetricPairing_symm, fiberMetricPairing_add_left f hg₁ hg₂, fiberMetricPairing_symm f g₁,
    fiberMetricPairing_symm f g₂]

/-- Left additivity of `fiberMetricPairing` for functions manifold-differentiable at `z`. -/
theorem fiberMetricPairing_add_left_of_mdifferentiableAt {f₁ f₂ : CotangentBundle I N → ℝ}
    (g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hf₁ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f₁ z)
    (hf₂ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f₂ z) :
    fiberMetricPairing (f₁ + f₂) g z =
      fiberMetricPairing f₁ g z + fiberMetricPairing f₂ g z :=
  fiberMetricPairing_add_left g (differentiableAt_fiber_of_mdifferentiableAt hf₁)
    (differentiableAt_fiber_of_mdifferentiableAt hf₂)

/-- Right additivity of `fiberMetricPairing` for functions manifold-differentiable at `z`. -/
theorem fiberMetricPairing_add_right_of_mdifferentiableAt (f : CotangentBundle I N → ℝ)
    {g₁ g₂ : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hg₁ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g₁ z)
    (hg₂ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g₂ z) :
    fiberMetricPairing f (g₁ + g₂) z =
      fiberMetricPairing f g₁ z + fiberMetricPairing f g₂ z :=
  fiberMetricPairing_add_right f (differentiableAt_fiber_of_mdifferentiableAt hg₁)
    (differentiableAt_fiber_of_mdifferentiableAt hg₂)

/-- Left scalar homogeneity of `fiberMetricPairing`. -/
@[simp]
theorem fiberMetricPairing_const_smul_left (c : ℝ) (f g : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing (c • f) g z = c * fiberMetricPairing f g z := by
  rw [fiberMetricPairing_def, fiberDerivVec_const_smul, real_inner_smul_left,
    fiberMetricPairing_def]

/-- Right scalar homogeneity of `fiberMetricPairing`. -/
@[simp]
theorem fiberMetricPairing_const_smul_right (c : ℝ) (f g : CotangentBundle I N → ℝ)
    (z : CotangentBundle I N) :
    fiberMetricPairing f (c • g) z = c * fiberMetricPairing f g z := by
  rw [fiberMetricPairing_symm, fiberMetricPairing_const_smul_left, fiberMetricPairing_symm]

/-- Left Leibniz rule for `fiberMetricPairing` of functions differentiable along the fiber at
`z`. -/
theorem fiberMetricPairing_mul_left {f₁ f₂ : CotangentBundle I N → ℝ}
    (g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hf₁ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f₁ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hf₂ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ f₂ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberMetricPairing (f₁ * f₂) g z =
      f₁ z * fiberMetricPairing f₂ g z + f₂ z * fiberMetricPairing f₁ g z := by
  rw [fiberMetricPairing_def, fiberDerivVec_mul hf₁ hf₂, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, fiberMetricPairing_def, fiberMetricPairing_def]

/-- Right Leibniz rule for `fiberMetricPairing` of functions differentiable along the fiber at
`z`. -/
theorem fiberMetricPairing_mul_right (f : CotangentBundle I N → ℝ)
    {g₁ g₂ : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hg₁ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g₁ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd))
    (hg₂ : DifferentiableAt ℝ (fun v : E →L[ℝ] ℝ ↦ g₂ (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z.proj).symmL
        ℝ z.proj v)))
      ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj).continuousLinearMapAt ℝ z.proj z.snd)) :
    fiberMetricPairing f (g₁ * g₂) z =
      g₁ z * fiberMetricPairing f g₂ z + g₂ z * fiberMetricPairing f g₁ z := by
  rw [fiberMetricPairing_symm, fiberMetricPairing_mul_left f hg₁ hg₂, fiberMetricPairing_symm f g₂,
    fiberMetricPairing_symm f g₁]

/-- Left Leibniz rule for `fiberMetricPairing` of functions manifold-differentiable at `z`. -/
theorem fiberMetricPairing_mul_left_of_mdifferentiableAt {f₁ f₂ : CotangentBundle I N → ℝ}
    (g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hf₁ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f₁ z)
    (hf₂ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f₂ z) :
    fiberMetricPairing (f₁ * f₂) g z =
      f₁ z * fiberMetricPairing f₂ g z + f₂ z * fiberMetricPairing f₁ g z :=
  fiberMetricPairing_mul_left g (differentiableAt_fiber_of_mdifferentiableAt hf₁)
    (differentiableAt_fiber_of_mdifferentiableAt hf₂)

/-- Right Leibniz rule for `fiberMetricPairing` of functions manifold-differentiable at `z`. -/
theorem fiberMetricPairing_mul_right_of_mdifferentiableAt (f : CotangentBundle I N → ℝ)
    {g₁ g₂ : CotangentBundle I N → ℝ} {z : CotangentBundle I N}
    (hg₁ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g₁ z)
    (hg₂ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) g₂ z) :
    fiberMetricPairing f (g₁ * g₂) z =
      g₁ z * fiberMetricPairing f g₂ z + g₂ z * fiberMetricPairing f g₁ z :=
  fiberMetricPairing_mul_right f (differentiableAt_fiber_of_mdifferentiableAt hg₁)
    (differentiableAt_fiber_of_mdifferentiableAt hg₂)

/-- Cauchy–Schwarz inequality for `fiberMetricPairing`. -/
theorem fiberMetricPairing_sq_le (f g : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    (fiberMetricPairing f g z) ^ 2 ≤ fiberMetricPairing f f z * fiberMetricPairing g g z := by
  rw [fiberMetricPairing_def, fiberMetricPairing_def, fiberMetricPairing_def, sq]
  exact real_inner_mul_inner_self_le _ _

/-- **Exact vertical-lift identity**: differentiating `f` at `z` along the vertical lift of the
metric-lowered covector `(fiberDerivVec g z)♭` equals `fiberMetricPairing f g z`. -/
theorem mvfderiv_verticalLift_innerSL_fiberDerivVec {f : CotangentBundle I N → ℝ}
    (g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hf : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) f z) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) f z
      (verticalLift I z (innerSL ℝ (fiberDerivVec g z))) =
      fiberMetricPairing f g z := by
  rw [mvfderiv_verticalLift_eq_fiberDeriv hf, ← apply_fiberDerivVec,
    innerSL_apply_apply, real_inner_comm, fiberMetricPairing_def]

section Smooth

variable [IsManifold I ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]

/-- Lowering `fiberDerivVec g z` with a `C^∞` Riemannian metric produces a `C^∞` map from
`CotangentBundle I N` to `CotangentBundle I N` covering the identity. -/
theorem contMDiff_fiberDerivVec_innerSL
    (g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)
        z.proj (innerSL ℝ (fiberDerivVec g z))) := by
  intro z
  have hvec := contMDiff_fiberDerivVec g.contMDiff z
  rw [← contMDiffWithinAt_univ] at hvec ⊢
  exact ContMDiffWithinAt.innerSL_bundle (I := I) (F := E)
    (V := fun x : N ↦ TangentSpace I x) (b := TotalSpace.proj) hvec

/-- For smooth functions `f, g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯` and a
`C^∞` Riemannian metric, `z ↦ fiberMetricPairing f g z` is `C^∞`. -/
theorem contMDiff_fiberMetricPairing
    (f g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (fun z ↦ fiberMetricPairing f g z) :=
  ContMDiff.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun x : N ↦ TangentSpace I x)
    (b := TotalSpace.proj) (contMDiff_fiberDerivVec f.contMDiff)
    (contMDiff_fiberDerivVec g.contMDiff)

end Smooth

end FiberMetricPairing

/-! ### Coordinate formulas in a chart frame and on Euclidean space -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The `i`-th chart dual covector at `x` relative to the chart at `a`: it composes the `i`-th
coordinate functional of `Module.finBasis ℝ E` with the tangent trivialization at `a`. On
`(chartAt H a).source` it is dual to `Riemannian.Tensor.chartLocalFrame (I := I) a i x`. -/
def chartDualCovector (a x : N) (i : Fin (Module.finrank ℝ E)) :
    TangentSpace I x →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x)

/-- Evaluation formula for `PaperLib.Metriplectic.chartDualCovector`. -/
@[simp, grind =]
theorem chartDualCovector_apply (a x : N) (i : Fin (Module.finrank ℝ E))
    (v : TangentSpace I x) :
    chartDualCovector (I := I) a x i v =
      (Module.finBasis ℝ E).repr
        ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ x v) i := by
  rfl

/-- On `(chartAt H a).source`, `chartDualCovector` pairs with `chartLocalFrame` to the Kronecker
delta. -/
theorem chartDualCovector_chartLocalFrame (a : N) {x : N} (hx : x ∈ (chartAt H a).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartDualCovector (I := I) a x i (Riemannian.Tensor.chartLocalFrame (I := I) a j x) =
      if i = j then 1 else 0 := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [chartDualCovector_apply, Riemannian.Tensor.chartLocalFrame_def,
    TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E) hxb j,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- On `(chartAt H a).source`, any tangent vector expands in `chartLocalFrame` with coefficients
given by `chartDualCovector`. -/
theorem eq_sum_chartDualCovector_smul_chartLocalFrame (a : N) {x : N}
    (hx : x ∈ (chartAt H a).source) (v : TangentSpace I x) :
    v = ∑ i, chartDualCovector (I := I) a x i v •
      Riemannian.Tensor.chartLocalFrame (I := I) a i x := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  simpa only [chartDualCovector_apply, Riemannian.Tensor.chartLocalFrame_def] using
    (Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame hxb v

/-- On `(chartAt H a).source`, `fiberDerivVec f z` expands in `chartLocalFrame` with coefficients
given by `fiberDeriv f z` evaluated on `chartDualCovector`. -/
theorem fiberDerivVec_eq_sum_chartLocalFrame (a : N) (f : CotangentBundle I N → ℝ)
    {z : CotangentBundle I N} (hz : z.proj ∈ (chartAt H a).source) :
    fiberDerivVec f z =
      ∑ i, fiberDeriv f z (chartDualCovector (I := I) a z.proj i) •
        Riemannian.Tensor.chartLocalFrame (I := I) a i z.proj := by
  conv_lhs => rw [eq_sum_chartDualCovector_smul_chartLocalFrame (I := I) a hz (fiberDerivVec f z)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [apply_fiberDerivVec]

/-- On `(chartAt H a).source`, `fiberMetricPairing f g z` expands via `chartGramMatrix` and the
fiber derivatives on `chartDualCovector`. -/
theorem fiberMetricPairing_eq_chartGramMatrix
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (a : N) (f g : CotangentBundle I N → ℝ) {z : CotangentBundle I N}
    (hz : z.proj ∈ (chartAt H a).source) :
    fiberMetricPairing f g z =
      ∑ i, ∑ j,
        Riemannian.Tensor.chartGramMatrix (I := I) a z.proj i j *
          fiberDeriv f z (chartDualCovector (I := I) a z.proj i) *
          fiberDeriv g z (chartDualCovector (I := I) a z.proj j) := by
  rw [fiberMetricPairing_def, fiberDerivVec_eq_sum_chartLocalFrame (I := I) a f hz,
    fiberDerivVec_eq_sum_chartLocalFrame (I := I) a g hz, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← Riemannian.Tensor.chartGramMatrix_apply]
  ring

/-- Coordinate formula on `EuclideanSpace ℝ (Fin n)` equipped with the standard Euclidean metric
`riemannianMetricVectorSpace`: `fiberMetricPairing f g z = ∑ i, ∂_{p_i} f * ∂_{p_i} g`. -/
theorem fiberMetricPairing_euclidean {n : ℕ}
    (f g : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ)
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    fiberMetricPairing f g z =
      ∑ i : Fin n,
        fiberDeriv f z
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            (NormedSpace.fromTangentSpace z.proj).toContinuousLinearMap) *
        fiberDeriv g z
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            (NormedSpace.fromTangentSpace z.proj).toContinuousLinearMap) := by
  rw [fiberMetricPairing_def]
  have hinner :
      inner ℝ (fiberDerivVec f z) (fiberDerivVec g z) =
        inner ℝ (NormedSpace.fromTangentSpace z.proj (fiberDerivVec f z))
          (NormedSpace.fromTangentSpace z.proj (fiberDerivVec g z)) := rfl
  rw [hinner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← apply_fiberDerivVec f z, ← apply_fiberDerivVec g z, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.proj_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Directional-derivative form of `fiberMetricPairing_euclidean` for functions differentiable
at `z`. -/
theorem fiberMetricPairing_euclidean_eq_sum_deriv {n : ℕ}
    {f g : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hf : MDifferentiableAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 𝓘(ℝ) f z)
    (hg : MDifferentiableAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 𝓘(ℝ) g z) :
    fiberMetricPairing f g z =
      ∑ i : Fin n,
        deriv (fun s : ℝ ↦ f ⟨z.proj, z.snd + s •
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            (NormedSpace.fromTangentSpace z.proj).toContinuousLinearMap)⟩) 0 *
        deriv (fun s : ℝ ↦ g ⟨z.proj, z.snd + s •
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            (NormedSpace.fromTangentSpace z.proj).toContinuousLinearMap)⟩) 0 := by
  rw [fiberMetricPairing_euclidean]
  have hf' := differentiableAt_fiber_of_mdifferentiableAt hf
  have hg' := differentiableAt_fiber_of_mdifferentiableAt hg
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fiberDeriv_apply_eq_deriv hf', fiberDeriv_apply_eq_deriv hg']

end Coordinates

end PaperLib.Metriplectic
