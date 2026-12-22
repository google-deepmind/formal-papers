/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.TangentRetraction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Vector Transports and Induced Retractions on Tangent Bundles

This module formalizes vector transports associated with a retraction `R : TM → M`, initial
covariant stationarity `(D_t 𝒯_{x, tη}(v))|_{t=0} = 0`, and the induced candidate retraction
`ℛ_{(x, v)}(ξ) = (R_x(ξ^hor), 𝒯_{x, ξ^hor}(v + ξ^ver))` on `T(TM)`.

## Main definitions and results

* `RiemannianGeometry.IsVectorTransport`, `RiemannianGeometry.IsInitiallyParallelTransport`, and
  `RiemannianGeometry.tangentBundleRetraction`: `C^n` vector transports associated with `R`,
  initial covariant stationarity `(D_t 𝒯_{x, tη}(v))|_{t=0} = 0`, and the induced map
  `ℛ_{(x, v)}(ξ) = (R_x(ξ^hor), 𝒯_{x, ξ^hor}(v + ξ^ver))` on `T(TM)`.
* `RiemannianGeometry.horizontalProj_mfderiv_tangentBundleRetraction_zero` and
  `RiemannianGeometry.connectionConnector_mfderiv_tangentBundleRetraction_zero`: horizontal and
  vertical components of `(dℛ_z)_{0_z}(ξ)`.
* `RiemannianGeometry.isManifoldRetraction_tangentBundleRetraction_iff`: for a `C^n` retraction `R`,
  a `C^n` vector transport `𝒯`, and a locally `C^n` connection `∇`, `ℛ` is a `C^n` retraction on
  `TM` if and only if `𝒯` is initially parallel, accompanied by a sharpness counterexample on
  `ℝ` (`RiemannianGeometry.tangentBundleRetraction_scaling_counterexample`).

## References

* Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker, *Retraction based regression methods
  on Riemannian manifolds*, arXiv:2606.02116 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Set
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 3. Vector transports and induced candidate retractions on $TM$ -/

section TangentBundleRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- A `C^n` vector transport `𝒯` associated with a map `R : TM → M` on an open neighbourhood
`U ⊆ TM` of the zero section assigns to each `(x, η) ∈ TM` a continuous linear map
`𝒯_{x, η} : T_x M →L[ℝ] T_{R(x, η)} M` such that `𝒯_{x, 0_x} = id_{T_x M}` and `(x, u, w) ↦
(R(x, e_0⁻¹(x, u)), 𝒯_{x, e_0⁻¹(x, u)}(e_0⁻¹(x, w)))` is `C^n` in local trivializations on the
domain where `(x, e_0⁻¹(x, u)) ∈ U`. -/
structure IsVectorTransport (n : WithTop ℕ∞) (R : TangentBundle I M → M)
    (U : Set (TangentBundle I M))
    (T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))) :
    Prop where
  /-- `𝒯_{x, 0_x}(ξ) = ξ` in `TM`. -/
  apply_zero : ∀ (x : M) (ξ : TangentSpace I x),
    (TotalSpace.mk' E (R (TotalSpace.mk' E x 0 : TangentBundle I M)) (T x 0 ξ) :
      TangentBundle I M) = TotalSpace.mk' E x ξ
  /-- `𝒯` is `C^n` in local tangent-bundle trivializations where `(x, η) ∈ U`. -/
  contMDiffOn_trivialization : ∀ x₀ : M,
    let e₀ := trivializationAt E (TangentSpace I) x₀
    ContMDiffOn (I.prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) I.tangent n
      (fun q : M × E × E ↦
        TotalSpace.mk' E (R (TotalSpace.mk' E q.1 (e₀.symmL ℝ q.1 q.2.1) : TangentBundle I M))
          (T q.1 (e₀.symmL ℝ q.1 q.2.1) (e₀.symmL ℝ q.1 q.2.2)))
      {q : M × E × E | q.1 ∈ e₀.baseSet ∧
        (TotalSpace.mk' E q.1 (e₀.symmL ℝ q.1 q.2.1) : TangentBundle I M) ∈ U}

/-- Initial covariant stationarity ("initial parallelness") of a vector transport `𝒯` with respect
to a covariant derivative `∇`: for every `x ∈ M` and `η, v ∈ T_x M`,
`(D_t 𝒯_{x, tη}(v))|_{t=0} = 0` along `t ↦ R_x(tη)`. -/
def IsInitiallyParallelTransport
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (R : TangentBundle I M → M)
    (T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))) :
    Prop :=
  ∀ (x : M) (η v : TangentSpace I x),
    cov.alongCurve
      (fun t : ℝ ↦ R (TotalSpace.mk' E x (t • η) : TangentBundle I M))
      (fun t : ℝ ↦ T x (t • η) v) 0 = 0

/-- Candidate retraction `ℛ_{(x, v)}(ξ) = (R_x(ξ^hor), 𝒯_{x, ξ^hor}(v + ξ^ver))` on `TM` induced by
a retraction `R`, a vector transport `𝒯`, and the connector `K` of a covariant derivative `∇`. -/
def tangentBundleRetraction
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (R : TangentBundle I M → M)
    (T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M)))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) : TangentBundle I M :=
  let η : TangentSpace I z.proj := horizontalProj z ξ
  let ζ : TangentSpace I z.proj := connectionConnector cov z ξ
  TotalSpace.mk' E (R (TotalSpace.mk' E z.proj η : TangentBundle I M)) (T z.proj η (z.snd + ζ))

/-- Base-point projection of `tangentBundleRetraction`. -/
@[simp]
theorem tangentBundleRetraction_proj
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (R : TangentBundle I M → M)
    (T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M)))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    (tangentBundleRetraction cov R T z ξ).proj =
      R (TotalSpace.mk' E z.proj (horizontalProj z ξ) : TangentBundle I M) := by
  rfl

/-- Fiber projection of `tangentBundleRetraction`. -/
@[simp]
theorem tangentBundleRetraction_snd
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (R : TangentBundle I M → M)
    (T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M)))
    (z : TangentBundle I M) (ξ : TangentSpace I.tangent z) :
    (tangentBundleRetraction cov R T z ξ).snd =
      T z.proj (horizontalProj z ξ) (z.snd + connectionConnector cov z ξ) := by
  rfl

/-- At `ξ = 0_z`, `ℛ_z(0_z) = z` whenever `𝒯_{x, 0_x}(v) = v`. -/
theorem tangentBundleRetraction_zero
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : WithTop ℕ∞} {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : IsVectorTransport n R U T) (z : TangentBundle I M) :
    tangentBundleRetraction cov R T z 0 = z := by
  dsimp only [tangentBundleRetraction]
  rw [map_zero, map_zero, add_zero]
  exact hT.apply_zero z.proj z.snd

section InducedRetractionCalculus

omit [FiniteDimensional ℝ E] in
/-- Helper: if a curve `t ↦ TotalSpace.mk' E (u t) (W t)` in `TM` is `MDifferentiableAt` at `t₀`,
then its local section coordinate `sectionCoord u W (u t₀)` is `DifferentiableAt ℝ` at `t₀`. -/
private theorem differentiableAt_sectionCoord_of_mdifferentiableAt
    {u : ℝ → M} (W : ∀ t : ℝ, TangentSpace I (u t)) {t₀ : ℝ}
    (hW : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t : ℝ ↦ TotalSpace.mk' E (u t) (W t)) t₀) :
    DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ (F := E) u W (u t₀)) t₀ := by
  let γ : ℝ → TangentBundle I M := fun t ↦ TotalSpace.mk' E (u t) (W t)
  have hchart : DifferentiableAt ℝ ((extChartAt I.tangent (γ t₀)) ∘ γ) t₀ :=
    ((mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℝ)) (I' := I.tangent) (f := γ) (x := t₀)
      (y := γ t₀) (mem_chart_source ℝ t₀)
      (mem_chart_source (ModelProd H E) (γ t₀))).mp hW).2.differentiableAt (by simp)
  have hcomp : ((fun p : E × E ↦ p.2) ∘ extChartAt I.tangent (γ t₀) ∘ γ) =ᶠ[𝓝 t₀]
      TauCeti.Manifold.sectionCoord ℝ (F := E) u W (u t₀) := by
    have hu_cont : ContinuousAt u t₀ :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hW.continuousAt
    filter_upwards [hu_cont.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t₀).proj).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (γ t₀).proj))] with t ht
    dsimp only [Function.comp_apply, γ]
    rw [TauCeti.Manifold.sectionCoord_apply,
      (trivializationAt E (TangentSpace I) (u t₀)).continuousLinearMapAt_apply_of_mem
        (R := ℝ) ht]
    rfl
  exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).differentiableAt.comp t₀ hchart)
    |>.congr_of_eventuallyEq hcomp.symm

/-- **Horizontal differential of `ℛ_z` at `0_z`**:
`(dπ_M)_z((dℛ_z)_{0_z}(ξ)) = ξ^hor`. -/
theorem horizontalProj_mfderiv_tangentBundleRetraction_zero
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : IsManifoldRetraction n R U)
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : IsVectorTransport n R U T)
    (z : TangentBundle I M)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E × E) I.tangent
      (fun w : E × E ↦ tangentBundleRetraction cov R T z
        ((tangentSpaceCastModel I.tangent z).symm w)) 0)
    (ξ : TangentSpace I.tangent z) :
    horizontalProj z
        ((mfderiv 𝓘(ℝ, E × E) I.tangent
          (fun w : E × E ↦ tangentBundleRetraction cov R T z
            ((tangentSpaceCastModel I.tangent z).symm w)) 0)
          (tangentSpaceCastModel I.tangent z ξ)) =
      horizontalProj z ξ := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  let η : TangentSpace I z.proj := horizontalProj z ξ
  let ζ : TangentSpace I z.proj := connectionConnector cov z ξ
  let u : ℝ → M := fun t ↦ R (TotalSpace.mk' E z.proj (t • η) : TangentBundle I M)
  let W : ∀ t : ℝ, TangentSpace I (u t) := fun t ↦ T z.proj (t • η) (z.snd + t • ζ)
  let γ : ℝ → TangentBundle I M := fun t ↦ TotalSpace.mk' E (u t) (W t)
  let gE : E × E → TangentBundle I M := fun w ↦
    tangentBundleRetraction cov R T z ((tangentSpaceCastModel I.tangent z).symm w)
  let vE : E × E := tangentSpaceCastModel I.tangent z ξ
  have hγ_eq : γ = gE ∘ fun t : ℝ ↦ t • vE := by
    have hsmul : ∀ t : ℝ, (tangentSpaceCastModel I.tangent z).symm (t • vE) = t • ξ := by
      intro t
      dsimp only [vE]
      rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply]
    ext t
    · dsimp only [Function.comp_apply, gE, tangentBundleRetraction, γ, u, η]
      rw [hsmul, map_smul]
    · dsimp only [Function.comp_apply, gE, tangentBundleRetraction, γ, u, W, η, ζ]
      rw [hsmul, map_smul, map_smul]
  have hray : HasDerivAt (fun t : ℝ ↦ t • vE) vE 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vE
  have hdiff0 : HasMFDerivAt 𝓘(ℝ, E × E) I.tangent gE ((0 : ℝ) • vE)
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE ((0 : ℝ) • vE)) := by
    dsimp only [gE]
    rw [zero_smul]
    exact hdiff.hasMFDerivAt
  have hcomp_m := hdiff0.comp (0 : ℝ) hray.hasFDerivAt.hasMFDerivAt
  have hγ_diff : MDifferentiableAt 𝓘(ℝ) I.tangent γ 0 := by
    rw [hγ_eq]
    exact hcomp_m.mdifferentiableAt
  have hvel : TauCeti.Manifold.curveVelocity I.tangent γ 0 =
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE 0) vE := by
    rw [TauCeti.Manifold.curveVelocity_apply, hγ_eq, hcomp_m.mfderiv, zero_smul]
    change mfderiv 𝓘(ℝ, E × E) I.tangent gE 0 ((1 : ℝ) • vE) =
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE 0) vE
    rw [one_smul]
  have hγ0 : γ 0 = z := by
    rw [hγ_eq, Function.comp_apply, zero_smul]
    simp [gE, tangentBundleRetraction_zero hT z]
  have hproj_ray :
      horizontalProj (γ 0) (TauCeti.Manifold.curveVelocity I.tangent γ 0) =
        TauCeti.Manifold.curveVelocity I u 0 :=
    horizontalProj_curveVelocity_tangentCurve W hγ_diff
  have hu_vel : TauCeti.Manifold.curveVelocity I u 0 = η := by
    let fE : E → M := fun v ↦ R (TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm v))
    have hRx_diff : MDifferentiableAt 𝓘(ℝ, E) I fE 0 := by
      have hsec_open :
          IsOpen {v : E | TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm v) ∈ U} :=
        hR.isOpen.preimage ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I) z.proj).comp
          (tangentSpaceCastModel I z.proj).symm.continuous)
      have hmk : ContMDiff 𝓘(ℝ, E) I.tangent ⊤
          (fun v : E ↦ TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm v)) :=
        contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ⊤)
          (contDiff_id (𝕜 := ℝ)).contMDiff z.proj
      have hcomp := hR.contMDiffOn.comp (hmk.of_le le_top).contMDiffOn fun _ hv ↦ hv
      exact (hcomp.contMDiffAt
        (hsec_open.mem_nhds (by simpa using hR.zero_mem z.proj))).mdifferentiableAt hn0
    let ηE : E := tangentSpaceCastModel I z.proj η
    have hη_ray : HasDerivAt (fun t : ℝ ↦ t • ηE) ηE 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ηE
    have hcomp_u : u = fE ∘ (fun t : ℝ ↦ t • ηE) := by
      ext t
      simp [u, fE, ηE]
    have hRx0 : HasMFDerivAt 𝓘(ℝ, E) I fE ((0 : ℝ) • ηE) (mfderiv 𝓘(ℝ, E) I fE ((0 : ℝ) • ηE)) := by
      dsimp only [fE]
      rw [zero_smul]
      exact hRx_diff.hasMFDerivAt
    have hcomp_um := hRx0.comp (0 : ℝ) hη_ray.hasFDerivAt.hasMFDerivAt
    rw [TauCeti.Manifold.curveVelocity_apply, hcomp_u, hcomp_um.mfderiv, zero_smul]
    change mfderiv 𝓘(ℝ, E) I fE 0 ((1 : ℝ) • ηE) = η
    rw [one_smul]
    have hR0 := DFunLike.congr_fun (hR.mfderiv_zero z.proj) η
    change (mfderiv 𝓘(ℝ, E) I
      (fun v ↦ R (TotalSpace.mk' E z.proj ((tangentSpaceCastModel I z.proj).symm v))) 0)
      (tangentSpaceCastModel I z.proj η) = η at hR0
    simpa [fE, ηE] using hR0
  rw [← hvel]
  have heq_base : horizontalProj z (TauCeti.Manifold.curveVelocity I.tangent γ 0) =
      TauCeti.Manifold.curveVelocity I u 0 := by
    rw [← hγ0]
    exact hproj_ray
  exact heq_base.trans hu_vel

/-- **Vertical (connector) differential of `ℛ_z` at `0_z`**:
`K_z((dℛ_z)_{0_z}(ξ)) = (D_t 𝒯_{x, t ξ^hor}(v))|_{t=0} + 𝒯_{x, 0}(ξ^ver)`. -/
theorem connectionConnector_mfderiv_tangentBundleRetraction_zero
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : WithTop ℕ∞} {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : IsVectorTransport n R U T)
    (z : TangentBundle I M)
    (ξ : TangentSpace I.tangent z)
    (hdiff : MDifferentiableAt 𝓘(ℝ, E × E) I.tangent
      (fun w : E × E ↦ tangentBundleRetraction cov R T z
        ((tangentSpaceCastModel I.tangent z).symm w)) 0)
    (hdiff_v : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t : ℝ ↦ TotalSpace.mk' E
        (R (TotalSpace.mk' E z.proj (t • horizontalProj z ξ) : TangentBundle I M))
        (T z.proj (t • horizontalProj z ξ) z.snd)) 0)
    (hdiff_ver : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t : ℝ ↦ TotalSpace.mk' E
        (R (TotalSpace.mk' E z.proj (t • horizontalProj z ξ) : TangentBundle I M))
        (T z.proj (t • horizontalProj z ξ) (connectionConnector cov z ξ))) 0) :
    connectionConnector cov z
        ((mfderiv 𝓘(ℝ, E × E) I.tangent
          (fun w : E × E ↦ tangentBundleRetraction cov R T z
            ((tangentSpaceCastModel I.tangent z).symm w)) 0)
          (tangentSpaceCastModel I.tangent z ξ)) =
      cov.alongCurve
        (fun t : ℝ ↦ R (TotalSpace.mk' E z.proj (t • horizontalProj z ξ) : TangentBundle I M))
        (fun t : ℝ ↦ T z.proj (t • horizontalProj z ξ) z.snd) 0 +
      T z.proj ((0 : ℝ) • horizontalProj z ξ) (connectionConnector cov z ξ) := by
  let η : TangentSpace I z.proj := horizontalProj z ξ
  let ζ : TangentSpace I z.proj := connectionConnector cov z ξ
  let u : ℝ → M := fun t ↦ R (TotalSpace.mk' E z.proj (t • η) : TangentBundle I M)
  let W : ∀ t : ℝ, TangentSpace I (u t) := fun t ↦ T z.proj (t • η) (z.snd + t • ζ)
  let γ : ℝ → TangentBundle I M := fun t ↦ TotalSpace.mk' E (u t) (W t)
  let gE : E × E → TangentBundle I M := fun w ↦
    tangentBundleRetraction cov R T z ((tangentSpaceCastModel I.tangent z).symm w)
  let vE : E × E := tangentSpaceCastModel I.tangent z ξ
  have hγ_eq : γ = gE ∘ fun t : ℝ ↦ t • vE := by
    have hsmul : ∀ t : ℝ, (tangentSpaceCastModel I.tangent z).symm (t • vE) = t • ξ := by
      intro t
      dsimp only [vE]
      rw [← map_smul, ContinuousLinearEquiv.symm_apply_apply]
    ext t
    · dsimp only [Function.comp_apply, gE, tangentBundleRetraction, γ, u, η]
      rw [hsmul, map_smul]
    · dsimp only [Function.comp_apply, gE, tangentBundleRetraction, γ, u, W, η, ζ]
      rw [hsmul, map_smul, map_smul]
  have hray : HasDerivAt (fun t : ℝ ↦ t • vE) vE 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vE
  have hdiff0 : HasMFDerivAt 𝓘(ℝ, E × E) I.tangent gE ((0 : ℝ) • vE)
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE ((0 : ℝ) • vE)) := by
    dsimp only [gE]
    rw [zero_smul]
    exact hdiff.hasMFDerivAt
  have hcomp_m := hdiff0.comp (0 : ℝ) hray.hasFDerivAt.hasMFDerivAt
  have hγ_diff : MDifferentiableAt 𝓘(ℝ) I.tangent γ 0 := by
    rw [hγ_eq]
    exact hcomp_m.mdifferentiableAt
  have hvel : TauCeti.Manifold.curveVelocity I.tangent γ 0 =
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE 0) vE := by
    rw [TauCeti.Manifold.curveVelocity_apply, hγ_eq, hcomp_m.mfderiv, zero_smul]
    change mfderiv 𝓘(ℝ, E × E) I.tangent gE 0 ((1 : ℝ) • vE) =
      (mfderiv 𝓘(ℝ, E × E) I.tangent gE 0) vE
    rw [one_smul]
  have hγ0 : γ 0 = z := by
    rw [hγ_eq, Function.comp_apply, zero_smul]
    simp [gE, tangentBundleRetraction_zero hT z]
  have hconn_ray :
      connectionConnector cov (γ 0) (TauCeti.Manifold.curveVelocity I.tangent γ 0) =
        cov.alongCurve u W 0 :=
    connectionConnector_curveVelocity_tangentCurve cov W hγ_diff
  have hsec_v : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) u (fun t ↦ T z.proj (t • η) z.snd) (u 0)) 0 :=
    differentiableAt_sectionCoord_of_mdifferentiableAt _ hdiff_v
  have hsec_ver : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) u (fun t ↦ T z.proj (t • η) ζ) (u 0)) 0 :=
    differentiableAt_sectionCoord_of_mdifferentiableAt _ hdiff_ver
  have hsec_smul : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) u (fun t ↦ t • T z.proj (t • η) ζ) (u 0)) 0 := by
    rw [TauCeti.Manifold.sectionCoord_fun_smul]
    exact differentiableAt_id.smul hsec_ver
  have halong : cov.alongCurve u W 0 =
      cov.alongCurve u (fun t ↦ T z.proj (t • η) z.snd) 0 + T z.proj ((0 : ℝ) • η) ζ := by
    have hW_eq : W = fun t : ℝ ↦
        (fun s : ℝ ↦ T z.proj (s • η) z.snd) t + (fun s : ℝ ↦ s • T z.proj (s • η) ζ) t := by
      ext t
      simp only [W, map_add, map_smul]
    rw [hW_eq, cov.alongCurve_add u (fun t ↦ T z.proj (t • η) z.snd)
      (fun t ↦ t • T z.proj (t • η) ζ) hsec_v hsec_smul,
      cov.alongCurve_smul u (fun t ↦ T z.proj (t • η) ζ) (fun t : ℝ ↦ t)
        differentiableAt_id hsec_ver,
      deriv_id'', one_smul]
    dsimp only [u]
    simp only [zero_smul, add_zero]
  rw [hvel] at hconn_ray
  have hconn_ray' :
      connectionConnector cov z ((mfderiv 𝓘(ℝ, E × E) I.tangent gE 0) vE) =
        cov.alongCurve u W 0 := by
    rw [← hγ0]
    exact hconn_ray
  exact hconn_ray'.trans halong

/-- **Necessary and sufficient condition for `ℛ` to be a retraction on `TM`**:
for a `C^n` retraction `R` (`1 ≤ n`), a `C^n` vector transport `𝒯`, and a locally `C^n` covariant
derivative `∇` on a `C^{n+2}` manifold `M`, `ℛ` is a `C^n` retraction on `(dπ_M)⁻¹(U)` if and only
if `𝒯` is initially parallel with respect to `∇`. -/
theorem isManifoldRetraction_tangentBundleRetraction_iff
    [I.Boundaryless]
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hn : 1 ≤ n)
    {R : TangentBundle I M → M} {U : Set (TangentBundle I M)}
    (hR : IsManifoldRetraction n R U)
    {T : ∀ (x : M) (η : TangentSpace I x),
      TangentSpace I x →L[ℝ] TangentSpace I (R (TotalSpace.mk' E x η : TangentBundle I M))}
    (hT : IsVectorTransport n R U T) :
    IsManifoldRetraction n
      (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
        tangentBundleRetraction cov R T w.proj w.snd)
      {w : TangentBundle I.tangent (TangentBundle I M) |
        TotalSpace.mk' E w.proj.proj (horizontalProj w.proj w.snd) ∈ U} ↔
      IsInitiallyParallelTransport cov R T := by
  have _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have _ : IsManifold I (n + 1) M := IsManifold.of_le (add_le_add_right one_le_two n)
  have _ : IsManifold I (n + 1 + 1) M :=
    IsManifold.of_le (by rw [add_assoc, one_add_one_eq_two])
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 1)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := n)
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := n + 1)
  have : ContMDiffVectorBundle n (E × E)
      (TangentSpace I.tangent : TangentBundle I M → Type _) I.tangent :=
    TangentBundle.contMDiffVectorBundle (n := n)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  let U2 : Set (TangentBundle I.tangent (TangentBundle I M)) :=
    {w | TotalSpace.mk' E w.proj.proj (horizontalProj w.proj w.snd) ∈ U}
  have hproj_cd : ContMDiff I.tangent I (n + 1)
      (TotalSpace.proj : TangentBundle I M → M) :=
    Bundle.contMDiff_proj (TangentSpace I : M → Type _)
  have htmap_cd : ContMDiff I.tangent.tangent I.tangent n
      (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M)) :=
    hproj_cd.contMDiff_tangentMap le_rfl
  have hU2_eq : U2 =
      (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M)) ⁻¹' U := by
    ext w
    simp [U2, tangentMap, horizontalProj_apply]
  have hopen : IsOpen U2 := by
    rw [hU2_eq]
    exact hR.isOpen.preimage htmap_cd.continuous
  have hdom_open : ∀ x₀ : M,
      let e₀ := trivializationAt E (TangentSpace I) x₀
      IsOpen {q : M × E × E | q.1 ∈ e₀.baseSet ∧
        (TotalSpace.mk' E q.1 (e₀.symmL ℝ q.1 q.2.1) : TangentBundle I M) ∈ U} := by
    intro x₀ e₀
    have hbase_open : IsOpen {q : M × E × E | q.1 ∈ e₀.baseSet} :=
      e₀.open_baseSet.preimage continuous_fst
    have hsymm_cont : ContinuousOn
        (fun q : M × E × E ↦ (TotalSpace.mk' E q.1 (e₀.symmL ℝ q.1 q.2.1) : TangentBundle I M))
        {q : M × E × E | q.1 ∈ e₀.baseSet} := by
      refine (e₀.continuousOn_symm.comp
        (s := {q : M × E × E | q.1 ∈ e₀.baseSet})
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun q (hq : q.1 ∈ e₀.baseSet) ↦ ⟨hq, mem_univ _⟩)).congr ?_
      intro q (hq : q.1 ∈ e₀.baseSet)
      exact TotalSpace.ext rfl (heq_of_eq (e₀.symmL_apply hq q.2.1))
    rw [isOpen_iff_mem_nhds]
    intro q hq
    exact Filter.inter_mem (hbase_open.mem_nhds hq.1)
      ((hsymm_cont.continuousAt (hbase_open.mem_nhds hq.1)).preimage_mem_nhds
        (hR.isOpen.mem_nhds hq.2))
  have hcurve : ∀ (x : M) (η w : TangentSpace I x),
      MDifferentiableAt 𝓘(ℝ) I.tangent
        (fun t : ℝ ↦ TotalSpace.mk' E (R (TotalSpace.mk' E x (t • η) : TangentBundle I M))
          (T x (t • η) w)) 0 := by
    intro x η w
    let e₀ := trivializationAt E (TangentSpace I) x
    let u₀ : E := e₀.continuousLinearMapAt ℝ x η
    let w₀ : E := e₀.continuousLinearMapAt ℝ x w
    let q : ℝ → M × E × E := fun t ↦ (x, t • u₀, w₀)
    have hq_cd : ContMDiff 𝓘(ℝ) (I.prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) n q := by
      have h1 : ContMDiff 𝓘(ℝ) I n (fun _ : ℝ ↦ x) := contMDiff_const
      have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) n (fun t : ℝ ↦ t • u₀) :=
        (contDiff_id.smul contDiff_const).contMDiff.of_le le_top
      have h3 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) n (fun _ : ℝ ↦ w₀) := contMDiff_const
      exact h1.prodMk (h2.prodMk h3)
    have hq0_mem : q 0 ∈ {p : M × E × E | p.1 ∈ e₀.baseSet ∧
        (TotalSpace.mk' E p.1 (e₀.symmL ℝ p.1 p.2.1) : TangentBundle I M) ∈ U} := by
      refine ⟨FiberBundle.mem_baseSet_trivializationAt' x, ?_⟩
      dsimp only [q]
      rw [zero_smul, map_zero]
      exact hR.zero_mem x
    have hcomp_cd := ((hT.contMDiffOn_trivialization x).contMDiffAt
      ((hdom_open x).mem_nhds hq0_mem)).comp (0 : ℝ) hq_cd.contMDiffAt
    have hfn_eq : (fun p : M × E × E ↦
        TotalSpace.mk' E (R (TotalSpace.mk' E p.1 (e₀.symmL ℝ p.1 p.2.1) : TangentBundle I M))
          (T p.1 (e₀.symmL ℝ p.1 p.2.1) (e₀.symmL ℝ p.1 p.2.2))) ∘ q =
        fun t : ℝ ↦ TotalSpace.mk' E (R (TotalSpace.mk' E x (t • η) : TangentBundle I M))
          (T x (t • η) w) := by
      have hsymm_lin : ∀ v : TangentSpace I x,
          e₀.symmL ℝ x (e₀.continuousLinearMapAt ℝ x v) = v := fun v ↦
        e₀.symmL_continuousLinearMapAt (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' x) v
      ext t
      · dsimp only [Function.comp_apply, q, u₀, w₀]
        rw [map_smul, hsymm_lin η]
      · dsimp only [Function.comp_apply, q, u₀, w₀]
        rw [map_smul, hsymm_lin η, hsymm_lin w]
    rw [hfn_eq] at hcomp_cd
    exact hcomp_cd.mdifferentiableAt hn0
  have hsmooth : ContMDiffOn I.tangent.tangent I.tangent n
      (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
        tangentBundleRetraction cov R T w.proj w.snd) U2 := by
    intro w₀ hw₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    let z₀ : TangentBundle I M := w₀.proj
    let x₀ : M := z₀.proj
    let e₀ := trivializationAt E (TangentSpace I) x₀
    let eT₀ := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    have hz₀_base : z₀.proj ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hz₀_src : z₀ ∈ e₀.source := e₀.mem_source.mpr hz₀_base
    have hw₀_base : w₀.proj ∈ eT₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀
    have hw₀_src : w₀ ∈ eT₀.source := eT₀.mem_source.mpr hw₀_base
    have htmap₀_src :
        tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M) w₀ ∈ e₀.source := by
      rw [e₀.mem_source]
      exact hz₀_base
    have hproj2_cd : ContMDiff I.tangent.tangent I.tangent (n + 1)
        (TotalSpace.proj : TangentBundle I.tangent (TangentBundle I M) → TangentBundle I M) :=
      Bundle.contMDiff_proj (TangentSpace I.tangent : TangentBundle I M → Type _)
    have hx_cd : ContMDiffAt I.tangent.tangent I n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦ w.proj.proj) w₀ :=
      ((hproj_cd.comp hproj2_cd).of_le le_self_add).contMDiffAt
    have hu_cd : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          (e₀ (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M) w)).2) w₀ :=
      contMDiffAt_snd.comp w₀
        ((e₀.contMDiffOn.contMDiffAt (e₀.open_source.mem_nhds htmap₀_src)).comp w₀
          htmap_cd.contMDiffAt)
    have hv_coord_cd : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦ (e₀ w.proj).2) w₀ :=
      contMDiffAt_snd.comp w₀
        ((e₀.contMDiffOn.contMDiffAt (e₀.open_source.mem_nhds hz₀_src)).comp w₀
          (hproj2_cd.of_le le_self_add).contMDiffAt)
    have hwT_coord_cd : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E × E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦ (eT₀ w).2) w₀ :=
      contMDiffAt_snd.comp w₀ (eT₀.contMDiffOn.contMDiffAt (eT₀.open_source.mem_nhds hw₀_src))
    have : ContMDiffCovariantDerivativeOn E n cov.toFun e₀.baseSet := hcov x₀
    have hΓ_on : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
        (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          (cov.isCovariantDerivativeOn (s := e₀.baseSet))) e₀.baseSet :=
      TauCeti.Manifold.contMDiffOn_christoffelMap (Module.finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e₀.baseSet))
    have hΓ_at : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            (cov.isCovariantDerivativeOn (s := e₀.baseSet)) w.proj.proj) w₀ :=
      (hΓ_on.contMDiffAt (e₀.open_baseSet.mem_nhds hz₀_base)).comp w₀ hx_cd
    have hΓv_at : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E →L[ℝ] E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
            (cov.isCovariantDerivativeOn (s := e₀.baseSet)) w.proj.proj (e₀ w.proj).2) w₀ :=
      hΓ_at.clm_apply hv_coord_cd
    let postFst : (E →L[ℝ] E) →L[ℝ] ((E × E) →L[ℝ] E) :=
      (ContinuousLinearMap.fst ℝ E E).precomp E
    have hterm_at : ContMDiffAt I.tangent.tangent 𝓘(ℝ, (E × E) →L[ℝ] E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          ContinuousLinearMap.snd ℝ E E +
            (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
              (cov.isCovariantDerivativeOn (s := e₀.baseSet)) w.proj.proj
              (e₀ w.proj).2).comp (ContinuousLinearMap.fst ℝ E E)) w₀ :=
      contMDiffAt_const.add (postFst.contMDiff.contMDiffAt.comp w₀ hΓv_at)
    have hin_at : ContMDiffAt I.tangent.tangent 𝓘(ℝ, (E × E) →L[ℝ] E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov)
            z₀ w.proj) w₀ :=
      hterm_at.congr_of_eventuallyEq
        ((hproj2_cd.continuous.continuousAt).eventually
          (inTangentCoordinates_connectionConnector_eventuallyEq cov z₀))
    have hconn_coord_cd : ContMDiffAt I.tangent.tangent 𝓘(ℝ, E) n
        (fun w : TangentBundle I.tangent (TangentBundle I M) ↦
          inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov)
            z₀ w.proj (eT₀ w).2) w₀ :=
      hin_at.clm_apply hwT_coord_cd
    let qMap : TangentBundle I.tangent (TangentBundle I M) → M × E × E :=
      fun w ↦
        (w.proj.proj,
          (e₀ (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M) w)).2,
          (e₀ w.proj).2 +
            inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov)
              z₀ w.proj (eT₀ w).2)
    have hqMap_cd : ContMDiffAt I.tangent.tangent (I.prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) n qMap w₀ :=
      hx_cd.prodMk (hu_cd.prodMk (hv_coord_cd.add hconn_coord_cd))
    have hη_helper : ∀ (w : TangentBundle I.tangent (TangentBundle I M)),
        w.proj.proj ∈ e₀.baseSet →
        e₀.symmL ℝ w.proj.proj
          (e₀ (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M) w)).2 =
          horizontalProj w.proj w.snd := by
      intro w hw_proj_base
      have h1 : (e₀ (tangentMap I.tangent I (TotalSpace.proj : TangentBundle I M → M) w)).2 =
          e₀.continuousLinearMapAt ℝ w.proj.proj
            (mfderiv I.tangent I (TotalSpace.proj : TangentBundle I M → M) w.proj w.snd) :=
        (e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hw_proj_base _).symm
      rw [h1, e₀.symmL_continuousLinearMapAt (R := ℝ) hw_proj_base]
      exact (horizontalProj_apply w.proj w.snd).symm
    have hqMap₀_mem : qMap w₀ ∈ {p : M × E × E | p.1 ∈ e₀.baseSet ∧
        (TotalSpace.mk' E p.1 (e₀.symmL ℝ p.1 p.2.1) : TangentBundle I M) ∈ U} := by
      refine ⟨hz₀_base, ?_⟩
      dsimp only [qMap]
      rw [hη_helper w₀ hz₀_base]
      exact hw₀
    have hcomp_cd := ((hT.contMDiffOn_trivialization x₀).contMDiffAt
      ((hdom_open x₀).mem_nhds hqMap₀_mem)).comp w₀ hqMap_cd
    refine hcomp_cd.congr_of_eventuallyEq ?_
    filter_upwards [eT₀.open_source.mem_nhds hw₀_src] with w hw_src
    have hw_base : w.proj ∈ eT₀.baseSet := eT₀.mem_source.mp hw_src
    have hw_proj_base : w.proj.proj ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet] at hw_base ⊢
      exact (TangentBundle.mem_chart_source_iff w.proj z₀).1 hw_base
    have hconn_eq : e₀.symmL ℝ w.proj.proj
        (inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov)
          z₀ w.proj (eT₀ w).2) =
        connectionConnector cov w.proj w.snd := by
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
        Function.comp_apply, ContinuousLinearMap.coe_comp]
      rw [← eT₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hw_base,
        eT₀.symmL_continuousLinearMapAt (R := ℝ) hw_base,
        e₀.symmL_continuousLinearMapAt (R := ℝ) hw_proj_base]
    have hv_eq : e₀.symmL ℝ w.proj.proj
        ((e₀ w.proj).2 +
          inTangentCoordinates I.tangent I id TotalSpace.proj (connectionConnector cov)
            z₀ w.proj (eT₀ w).2) =
        w.proj.snd + connectionConnector cov w.proj w.snd := by
      rw [map_add, hconn_eq]
      have hv0 : e₀.symmL ℝ w.proj.proj (e₀ w.proj).2 = w.proj.snd := by
        have h1 : (e₀ w.proj).2 = e₀.continuousLinearMapAt ℝ w.proj.proj w.proj.snd :=
          (e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hw_proj_base _).symm
        rw [h1, e₀.symmL_continuousLinearMapAt (R := ℝ) hw_proj_base]
      rw [hv0]
    dsimp only [Function.comp_apply, qMap, tangentBundleRetraction, e₀] at *
    rw [hη_helper w hw_proj_base, hv_eq, map_add]
  have hzero_mem : ∀ z : TangentBundle I M,
      TotalSpace.mk' (E × E) z (0 : TangentSpace I.tangent z) ∈ U2 := by
    intro z
    change TotalSpace.mk' E z.proj (horizontalProj z 0) ∈ U
    rw [map_zero]
    exact hR.zero_mem z.proj
  have hdiff_z : ∀ z : TangentBundle I M,
      MDifferentiableAt 𝓘(ℝ, E × E) I.tangent
        (fun w : E × E ↦ tangentBundleRetraction cov R T z
          ((tangentSpaceCastModel I.tangent z).symm w)) 0 := by
    intro z
    have hmk : ContMDiff 𝓘(ℝ, E × E) I.tangent.tangent ⊤
        (fun w : E × E ↦ TotalSpace.mk' (E × E) z ((tangentSpaceCastModel I.tangent z).symm w)) :=
      contMDiff_tangentBundle_mk_constBase (I := I.tangent) (M := TangentBundle I M) (n := ⊤)
        (contDiff_id (𝕜 := ℝ)).contMDiff z
    have hcomp := hsmooth.comp (hmk.of_le le_top).contMDiffOn fun _ hv ↦ hv
    have hsec_open : IsOpen
        {w : E × E | TotalSpace.mk' (E × E) z ((tangentSpaceCastModel I.tangent z).symm w) ∈ U2} :=
      hopen.preimage ((FiberBundle.continuous_totalSpaceMk (E × E) (TangentSpace I.tangent) z).comp
        (tangentSpaceCastModel I.tangent z).symm.continuous)
    exact (hcomp.contMDiffAt
      (hsec_open.mem_nhds (by simpa using hzero_mem z))).mdifferentiableAt hn0
  constructor
  · intro hRetr x η v
    let z : TangentBundle I M := TotalSpace.mk' E x v
    let ξ : TangentSpace I.tangent z := horizontalLift cov z η
    have hξ_hor : horizontalProj z ξ = η := horizontalProj_horizontalLift cov z η
    have hξ_ver : connectionConnector cov z ξ = 0 := connectionConnector_horizontalLift cov z η
    have hconn := connectionConnector_mfderiv_tangentBundleRetraction_zero
      (cov := cov) hT z ξ (hdiff_z z)
      (by rw [hξ_hor]; exact hcurve x η v)
      (by rw [hξ_hor, hξ_ver]; exact hcurve x η 0)
    have hmf := DFunLike.congr_fun (hRetr.mfderiv_zero z) ξ
    change (mfderiv 𝓘(ℝ, E × E) I.tangent
      (fun w : E × E ↦ tangentBundleRetraction cov R T z
        ((tangentSpaceCastModel I.tangent z).symm w)) 0)
      (tangentSpaceCastModel I.tangent z ξ) = ξ at hmf
    have hT0 : T x ((0 : ℝ) • η) 0 = 0 := map_zero _
    rw [hmf, hξ_ver, hξ_hor, hT0, add_zero] at hconn
    exact hconn.symm
  · intro hpar
    refine
      { isOpen := hopen
        zero_mem := hzero_mem
        contMDiffOn := hsmooth
        apply_zero := fun z ↦ tangentBundleRetraction_zero hT z
        mfderiv_zero := fun z ↦ ?_ }
    ext ξ
    have hconn := connectionConnector_mfderiv_tangentBundleRetraction_zero
      (cov := cov) hT z ξ (hdiff_z z)
      (hcurve z.proj (horizontalProj z ξ) z.snd)
      (hcurve z.proj (horizontalProj z ξ) (connectionConnector cov z ξ))
    have hT0 : T z.proj ((0 : ℝ) • horizontalProj z ξ) (connectionConnector cov z ξ) =
        connectionConnector cov z ξ := by
      rw [zero_smul]
      exact congrArg (fun p : TangentBundle I M ↦ (p.snd : E))
        (hT.apply_zero z.proj (connectionConnector cov z ξ))
    rw [hpar z.proj (horizontalProj z ξ) z.snd, hT0] at hconn
    have hconn' : connectionConnector cov z
        ((mfderiv 𝓘(ℝ, E × E) I.tangent
          (fun w : E × E ↦ tangentBundleRetraction cov R T z
            ((tangentSpaceCastModel I.tangent z).symm w)) 0)
          (tangentSpaceCastModel I.tangent z ξ)) =
        connectionConnector cov z ξ :=
      hconn.trans (zero_add _)
    change (mfderiv 𝓘(ℝ, E × E) I.tangent
      (fun w : E × E ↦ tangentBundleRetraction cov R T z
        ((tangentSpaceCastModel I.tangent z).symm w)) 0)
      (tangentSpaceCastModel I.tangent z ξ) = ξ
    let w0 : TangentSpace I.tangent z :=
      (mfderiv 𝓘(ℝ, E × E) I.tangent
        (fun w : E × E ↦ tangentBundleRetraction cov R T z
          ((tangentSpaceCastModel I.tangent z).symm w)) 0)
        (tangentSpaceCastModel I.tangent z ξ)
    change w0 = ξ
    refine (horizontalVerticalEquiv cov z).injective ?_
    rw [horizontalVerticalEquiv_apply, horizontalVerticalEquiv_apply]
    exact Prod.ext
      (horizontalProj_mfderiv_tangentBundleRetraction_zero hn hR hT z (hdiff_z z) ξ)
      hconn'

end InducedRetractionCalculus

/-- Addition retraction `R_x(η) = x + η` on `ℝ`. -/
def oneDimAddRetraction :
    TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ :=
  fun z ↦ z.proj + tangentSpaceCastModel 𝓘(ℝ, ℝ) z.proj z.snd

/-- Smooth scaling vector transport `𝒯_{x, η}(ξ) = (1 + η) • ξ` on `ℝ`. -/
def oneDimScalingTransport
    (x : ℝ)
    (η : TangentSpace 𝓘(ℝ, ℝ) x) :
    TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ)
        (oneDimAddRetraction (TotalSpace.mk' ℝ x η : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  (1 + tangentSpaceCastModel 𝓘(ℝ, ℝ) x η) •
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) x)

/-- Base point `(0, 1) ∈ Tℝ` for the counterexample. -/
def oneDimBaseTangent : TangentBundle 𝓘(ℝ, ℝ) ℝ :=
  TotalSpace.mk' ℝ (0 : ℝ) ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm 1)

/-- Horizontal tangent vector `(1, 0) ∈ T_{(0, 1)} Tℝ`. -/
def oneDimHorizTangent : TangentSpace 𝓘(ℝ, ℝ).tangent oneDimBaseTangent :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm (1, 0)

/-- **Sharpness counterexample on `M = ℝ`**: with the flat Levi-Civita connection on `M = ℝ`,
standard addition retraction `R_x(η) = x + η`, and the smooth global scaling vector transport
`𝒯_{x, η}(ξ) = (1 + η)ξ`, `𝒯` is a smooth global vector transport for `R` yet fails initial
covariant stationarity: at `z = (0, 1)` and horizontal tangent vector `ξ = (1, 0)`, the vertical
component of `(dℛ_z)_{0_z}(ξ)` is `1 ≠ 0`. -/
theorem tangentBundleRetraction_scaling_counterexample :
    IsManifoldRetraction ⊤ oneDimAddRetraction Set.univ ∧
      IsVectorTransport ⊤ oneDimAddRetraction Set.univ oneDimScalingTransport ∧
      connectionConnector (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) oneDimBaseTangent
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent
          (fun w : ℝ × ℝ ↦ tangentBundleRetraction
            (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
            oneDimAddRetraction oneDimScalingTransport oneDimBaseTangent
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)) 0)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent oneDimHorizTangent)) ≠
      connectionConnector (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        oneDimBaseTangent oneDimHorizTangent := by
  have hsum : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤ (fun p : ModelProd ℝ ℝ ↦ p.1 + p.2) :=
    (contDiff_fst.add contDiff_snd).contMDiff
  have hadd_cmd : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ⊤ oneDimAddRetraction :=
    hsum.comp (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := ⊤))
  have hR1 : IsManifoldRetraction ⊤ oneDimAddRetraction Set.univ :=
    { isOpen := isOpen_univ
      zero_mem := fun _ ↦ trivial
      contMDiffOn := hadd_cmd.contMDiffOn
      apply_zero := fun x ↦ by simp [oneDimAddRetraction, tangentSpaceCastModel]
      mfderiv_zero := fun x ↦ by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hfx : (fun w : ℝ ↦ oneDimAddRetraction
            (TotalSpace.mk' ℝ x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm w))) =
            fun w : ℝ ↦ x + w := by
          ext w; simp [oneDimAddRetraction, tangentSpaceCastModel]
        have hd : HasFDerivAt (fun w : ℝ ↦ x + w) (ContinuousLinearMap.id ℝ ℝ) 0 :=
          (hasFDerivAt_id (0 : ℝ)).const_add x
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun w : ℝ ↦ oneDimAddRetraction
            (TotalSpace.mk' ℝ x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm w))) 0)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) x v) = v
        rw [hfx, hd.hasMFDerivAt.mfderiv]
        rfl }
  have hT : IsVectorTransport ⊤ oneDimAddRetraction Set.univ oneDimScalingTransport :=
    { apply_zero := fun x v ↦
        TotalSpace.ext
          (by simp [oneDimAddRetraction, tangentSpaceCastModel])
          (heq_of_eq (by
            simp only [oneDimScalingTransport, tangentSpaceCastModel, map_zero, add_zero, one_smul]
            rfl))
      contMDiffOn_trivialization := fun x₀ ↦ by
        let e₀ := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀
        let I3 := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        let poly : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + q.2.1, (1 + q.2.1) * q.2.2)
        have hsum' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
            (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
          contMDiff_fst.add contMDiff_snd
        have hmul : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ⊤
            (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
          contMDiff_fst.mul contMDiff_snd
        have hq1 : ContMDiff I3 𝓘(ℝ, ℝ) ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.1) := contMDiff_fst
        have hq2 : ContMDiff I3 𝓘(ℝ, ℝ) ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) :=
          contMDiff_fst.comp contMDiff_snd
        have hq3 : ContMDiff I3 𝓘(ℝ, ℝ) ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) :=
          contMDiff_snd.comp contMDiff_snd
        have hpoly : ContMDiff I3 (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ⊤ poly :=
          (hsum'.comp (hq1.prodMk hq2)).prodMk
            (hmul.comp ((hsum'.comp ((contMDiff_const (c := (1 : ℝ))).prodMk hq2)).prodMk hq3))
        have hcomp : ContMDiffOn I3 𝓘(ℝ, ℝ).tangent ⊤
            (e₀.toOpenPartialHomeomorph.symm ∘ poly)
            {q : ℝ × ℝ × ℝ | q.1 ∈ e₀.baseSet ∧
              (TotalSpace.mk' ℝ q.1 (e₀.symmL ℝ q.1 q.2.1) : TangentBundle 𝓘(ℝ, ℝ) ℝ) ∈ univ} := by
          refine e₀.contMDiffOn_symm.comp hpoly.contMDiffOn ?_
          intro q _
          exact ⟨mem_univ _, mem_univ _⟩
        have heq : (fun q : ℝ × ℝ × ℝ ↦
            TotalSpace.mk' ℝ
              (oneDimAddRetraction (TotalSpace.mk' ℝ q.1 (e₀.symmL ℝ q.1 q.2.1)))
              (oneDimScalingTransport q.1 (e₀.symmL ℝ q.1 q.2.1) (e₀.symmL ℝ q.1 q.2.2))) =
            e₀.toOpenPartialHomeomorph.symm ∘ poly := by
          have hsymm_id : ∀ y v : ℝ, e₀.symmL ℝ y v = v := by
            intro y v
            change (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) y).symmL ℝ y v = v
            rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source ℝ y)]
            exact (tangentBundleCore 𝓘(ℝ, ℝ) ℝ).coordChange_self (achart ℝ y) y
              (mem_chart_source ℝ y) v
          have hsymm_snd : ∀ a b : ℝ,
              HEq b (e₀.toOpenPartialHomeomorph.symm (a, b)).snd := by
            intro a b
            have h1 : e₀.symm a b = b := (e₀.symmL_apply (mem_univ a) b).symm.trans (hsymm_id a b)
            exact (heq_of_eq h1.symm).trans
              ((heq_of_eq (e₀.symm_apply (mem_univ a) b)).trans (cast_heq _ _))
          ext q
          · dsimp only [Function.comp_apply, poly, oneDimAddRetraction, tangentSpaceCastModel]
            rw [hsymm_id]
            rfl
          · dsimp only [Function.comp_apply, poly, oneDimScalingTransport, tangentSpaceCastModel]
            rw [hsymm_id, hsymm_id]
            exact hsymm_snd _ _
        dsimp only [e₀]
        rw [heq]
        exact hcomp }
  refine ⟨hR1, hT, ?_⟩
  set cov := leviCivitaConnection 𝓘(ℝ, ℝ) ℝ
  have hform_pt : ∀ x : ℝ, TauCeti.Manifold.christoffelMap (Module.finBasis ℝ ℝ)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet)) x = 0 := by
    intro x
    refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ ℝ).ext fun j ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe]
    refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ ℝ).ext fun i ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe, zero_apply]
    rw [TauCeti.Manifold.christoffelMap_apply (Module.finBasis ℝ ℝ)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet)),
      TauCeti.Manifold.christoffelForm_apply (Module.finBasis ℝ ℝ)
        (cov.isCovariantDerivativeOn
          (s := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet))
        (FiberBundle.mem_baseSet_trivializationAt' x)]
    have hcov_frame : ∀ k : Fin (Module.finrank ℝ ℝ),
        cov ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).localFrame
          (Module.finBasis ℝ ℝ) k) x = 0 := by
      intro k
      let V : ∀ y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y :=
        fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (Module.finBasis ℝ ℝ k)
      have hlf : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).localFrame
          (Module.finBasis ℝ ℝ) k = V := by
        funext y
        have hy : y ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet := mem_univ y
        rw [(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).localFrame_apply_of_mem_baseSet
          (Module.finBasis ℝ ℝ) hy,
          TauCeti.Manifold.basisAt_apply (Module.finBasis ℝ ℝ) hy,
          TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, ℝ)) (mem_univ y)]
        simp [extChartAt, mfderivWithin_univ, mfderiv_id]
        rfl
      rw [hlf]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
      dsimp only [cov]
      have hV_const : V = fun _ : ℝ ↦ (Module.finBasis ℝ ℝ k : ℝ) := rfl
      have hV_diff : DifferentiableAt ℝ V x := by
        rw [hV_const]
        exact differentiableAt_const _
      rw [← (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm_apply_apply w,
        TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hV_diff,
        hV_const, fderiv_const_apply]
      simp
    simp only [hcov_frame, zero_apply, smul_zero, Finset.sum_const_zero, map_zero]
  have hconn_flat : ∀ (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ).tangent z),
      connectionConnector cov z ξ = (tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent z ξ).2 := by
    intro z ξ
    rw [connectionConnector_apply, hform_pt z.proj]
    simp only [zero_apply, add_zero, TauCeti.Manifold.symmL_trivializationAt_self]
    rfl
  have hhor_flat : ∀ (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ).tangent z),
      tangentSpaceCastModel 𝓘(ℝ, ℝ) z.proj (horizontalProj z ξ) =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent z ξ).1 := by
    intro z ξ
    rw [horizontalProj_apply]
    have hproj_diff : MDifferentiableAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ)
        (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) z :=
      (contMDiff_proj (n := ⊤) (TangentSpace 𝓘(ℝ, ℝ))).contMDiffAt.mdifferentiableAt (by simp)
    rw [hproj_diff.mfderiv]
    have hfd : fderivWithin ℝ
        (writtenInExtChartAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) z
          (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ))
        (Set.range 𝓘(ℝ, ℝ).tangent) (extChartAt 𝓘(ℝ, ℝ).tangent z z) =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
      have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) z
          (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) = Prod.fst := by
        ext p; rfl
      rw [hwr]
      exact hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
        ((ModelWithCorners.uniqueDiffOn (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) _ (mem_range_self _))
    rw [hfd]
    rfl
  let gE : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ := fun w ↦
    tangentBundleRetraction cov oneDimAddRetraction oneDimScalingTransport oneDimBaseTangent
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)
  let φ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, (1 + w.1) * (1 + w.2))
  have hchart_gE : tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ gE = φ := by
    ext w
    · dsimp only [Function.comp_apply]
      have hhor : tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
          (horizontalProj oneDimBaseTangent
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)) = w.1 :=
        hhor_flat _ _
      change oneDimBaseTangent.proj + tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
          (horizontalProj oneDimBaseTangent
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)) = w.1
      rw [hhor]
      simp [oneDimBaseTangent, tangentSpaceCastModel]
    · have hhor : tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
          (horizontalProj oneDimBaseTangent
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)) = w.1 :=
        hhor_flat _ _
      have hcon : connectionConnector cov oneDimBaseTangent
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w) = w.2 :=
        hconn_flat _ _
      change (1 + tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
            (horizontalProj oneDimBaseTangent
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w))) *
          tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
            (oneDimBaseTangent.snd + connectionConnector cov oneDimBaseTangent
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ).tangent oneDimBaseTangent).symm w)) =
        (1 + w.1) * (1 + w.2)
      rw [map_add, hhor, hcon]
      change (1 + w.1) * (1 + w.2) = (1 + w.1) * (1 + w.2)
      rfl
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hφ_fderiv : HasFDerivAt φ D (0 : ℝ × ℝ) := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (1 : ℝ) + w.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0 : ℝ × ℝ) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add (1 : ℝ)
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (1 : ℝ) + w.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add (1 : ℝ)
    simpa [φ, D] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk (h1.mul h2)
  have hgE0 : gE 0 = oneDimBaseTangent := by
    simpa only [gE, map_zero] using tangentBundleRetraction_zero hT oneDimBaseTangent
  have hgE_eq : gE = (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm ∘ φ := by
    ext w
    · exact congrArg Prod.fst (congrFun hchart_gE w)
    · have hs := congrArg Prod.snd (congrFun hchart_gE w)
      change (gE w).snd = (φ w).2 at hs
      exact heq_of_eq hs
  have hhomeo_symm_mdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (φ 0) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, ℝ)) (n := ⊤)).contMDiffAt.mdifferentiableAt (by simp)
  have hhomeo_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ).tangent (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) (gE 0) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph
      (I := 𝓘(ℝ, ℝ)) (n := ⊤)).contMDiffAt.mdifferentiableAt (by simp)
  have hgE_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE 0 := by
    rw [hgE_eq]
    exact hhomeo_symm_mdiff.comp 0 hφ_fderiv.hasMFDerivAt.mdifferentiableAt
  let L1 := mfderiv 𝓘(ℝ, ℝ).tangent (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) (gE 0)
  have hL1_gE : tangentSpaceCastModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) (gE 0))
      (L1 ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE 0) (1, 0))) =
      ((1 : ℝ), (1 : ℝ)) := by
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp 0 hhomeo_mdiff hgE_diff) (1, 0)
    have hcomp_has : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ gE) 0 D := by
      rw [hchart_gE]
      exact hφ_fderiv.hasMFDerivAt
    have hcomp2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ gE) 0) (1, 0) =
        D (1, 0) :=
      DFunLike.congr_fun hcomp_has.mfderiv (1, 0)
    have hL1_val : tangentSpaceCastModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) (gE 0))
        (L1 ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE 0) (1, 0))) =
        tangentSpaceCastModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) (gE 0))
          (D (1, 0)) := by
      congr 1
      exact hcomp.symm.trans hcomp2
    refine hL1_val.trans ?_
    change D (1, 0) = ((1 : ℝ), (1 : ℝ))
    simp only [D]
    refine Prod.ext (by norm_num) (by norm_num)
  have hL1_horiz : tangentSpaceCastModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) (gE 0))
      (L1 ((1 : ℝ), (0 : ℝ))) = ((1 : ℝ), (0 : ℝ)) := by
    let c : ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ :=
      fun w ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm (w.1, 1)
    let cChart : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, (1 : ℝ))
    have hc0 : c 0 = gE 0 := by
      rw [hgE0]
      ext <;> rfl
    have hc_chart : tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ c = cChart := by
      ext w <;> rfl
    let D0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
    have hc_fderiv : HasFDerivAt cChart D0 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk (hasFDerivAt_const _ _)
    have hc_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0 :=
      ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ))
        (n := ⊤)).contMDiffAt.mdifferentiableAt (by simp)).comp 0
        hc_fderiv.hasMFDerivAt.mdifferentiableAt
    have hcomp_c := DFunLike.congr_fun
      (mfderiv_comp 0
        (by rw [← hc0] at hhomeo_mdiff; exact hhomeo_mdiff) hc_diff) (1, 0)
    have hcomp_c_has : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ c) 0 D0 := by
      rw [hc_chart]
      exact hc_fderiv.hasMFDerivAt
    have hcomp_c2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) ∘ c) 0) (1, 0) =
        D0 (1, 0) :=
      DFunLike.congr_fun hcomp_c_has.mfderiv (1, 0)
    have hmc : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0) =
        ((1 : ℝ), (0 : ℝ)) := by
      have hhor_c : tangentSpaceCastModel 𝓘(ℝ, ℝ) (c 0).proj
          (horizontalProj (c 0)
            ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0))) = 1 := by
        rw [horizontalProj_apply]
        have hproj_diff : MDifferentiableAt 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ)
            (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) (c 0) :=
          (contMDiff_proj (n := ⊤) (TangentSpace 𝓘(ℝ, ℝ))).contMDiffAt.mdifferentiableAt (by simp)
        have hpc := DFunLike.congr_fun
          (mfderiv_comp 0 hproj_diff hc_diff) (1, 0)
        have hproj_c : (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) ∘ c = Prod.fst := by
          ext w; rfl
        rw [hproj_c, (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasMFDerivAt.mfderiv] at hpc
        exact hpc.symm
      have hcon_c : connectionConnector cov (c 0)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0)) = 0 := by
        let u0 : ℝ → ℝ := fun t ↦ t
        let V0 : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) (u0 t) :=
          fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1
        let ray0 : ℝ → ℝ × ℝ := fun t ↦ (t, (0 : ℝ))
        have hγ0_eq : (fun t : ℝ ↦ TotalSpace.mk' ℝ (u0 t) (V0 t)) = c ∘ ray0 := by
          ext t <;> rfl
        have hray0 : HasDerivAt ray0 (1, 0) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 0)
        have hγ0_diff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
            (fun t : ℝ ↦ TotalSpace.mk' ℝ (u0 t) (V0 t)) 0 := by
          rw [hγ0_eq]
          exact MDifferentiableAt.comp (0 : ℝ) (g := c) (f := ray0) hc_diff
            (HasDerivAt.hasFDerivAt hray0).hasMFDerivAt.mdifferentiableAt
        have hvel0 : TauCeti.Manifold.curveVelocity 𝓘(ℝ).tangent
            (fun t : ℝ ↦ TotalSpace.mk' ℝ (u0 t) (V0 t)) 0 =
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0) := by
          rw [TauCeti.Manifold.curveVelocity_apply, hγ0_eq]
          have hcm := DFunLike.congr_fun
            (HasMFDerivAt.comp (0 : ℝ) (g := c) (f := ray0) hc_diff.hasMFDerivAt
              (HasDerivAt.hasFDerivAt hray0).hasMFDerivAt).mfderiv (1 : ℝ)
          refine hcm.trans ?_
          exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0)
            (one_smul ℝ ((1 : ℝ), (0 : ℝ)))
        have hc_base : TotalSpace.mk' ℝ (u0 0) (V0 0) = c 0 := by
          ext <;> rfl
        rw [← hvel0, ← hc_base, connectionConnector_curveVelocity_tangentCurve cov V0 hγ0_diff]
        rw [cov.alongCurve_apply, cov.alongCurveInChartWithin_apply, hform_pt (u0 0)]
        simp only [zero_apply, add_zero]
        have hsec0 : TauCeti.Manifold.sectionCoord ℝ (F := ℝ) u0 V0 (u0 0) = fun _ ↦ (1 : ℝ) := by
          ext t
          rw [TauCeti.Manifold.sectionCoord_apply]
          simp [u0, V0, tangentSpaceCastModel]
          rfl
        have hsec_deriv :
            HasDerivAt (TauCeti.Manifold.sectionCoord ℝ (F := ℝ) u0 V0 (u0 0)) 0 0 := by
          rw [hsec0]
          exact hasDerivAt_const 0 1
        rw [hsec_deriv.hasDerivWithinAt.derivWithin uniqueDiffWithinAt_univ]
        exact map_zero _
      have h1 := hhor_flat (c 0)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0))
      have h2 := hconn_flat (c 0)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0))
      rw [hhor_c] at h1
      rw [hcon_c] at h2
      change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0) = (1, 0)
      apply Prod.ext
      · exact h1.symm
      · exact h2.symm
    have hL1_c : L1
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent c 0) (1, 0)) =
        D0 (1, 0) := by
      have hL1_eq : L1 = mfderiv 𝓘(ℝ, ℝ).tangent (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) (c 0) := by
        dsimp only [L1]
        rw [hc0]
      rw [hL1_eq]
      exact hcomp_c.symm.trans hcomp_c2
    rw [hmc] at hL1_c
    change L1 ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ))
    refine hL1_c.trans ?_
    refine Prod.ext ?_ ?_ <;> simp [D0]
  intro heq
  have h1 : tangentSpaceCastModel 𝓘(ℝ, ℝ) (gE 0).proj
      (horizontalProj (gE 0) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE 0) (1, 0))) = 1 := by
    have hhor0 := horizontalProj_mfderiv_tangentBundleRetraction_zero (le_top) hR1 hT
      oneDimBaseTangent hgE_diff oneDimHorizTangent
    have hhor0' := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) (gE 0).proj) hhor0
    have hhor_rhs : tangentSpaceCastModel 𝓘(ℝ, ℝ) oneDimBaseTangent.proj
        (horizontalProj oneDimBaseTangent oneDimHorizTangent) = 1 := by
      rw [hhor_flat]
      rfl
    have hproj_eq : (gE 0).proj = oneDimBaseTangent.proj := by rw [hgE0]
    rw [← hproj_eq] at hhor0'
    have hhor0'' : tangentSpaceCastModel 𝓘(ℝ, ℝ) (gE 0).proj
        (horizontalProj (gE 0) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0))) =
        tangentSpaceCastModel 𝓘(ℝ, ℝ) (gE 0).proj
          (horizontalProj oneDimBaseTangent oneDimHorizTangent) := by
      conv_lhs =>
        arg 2
        arg 1
        rw [hgE0]
      exact hhor0'
    rw [hhor0'', hproj_eq]
    exact hhor_rhs
  have h2 : connectionConnector cov (gE 0)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0)) = 0 := by
    have heq' : connectionConnector cov (gE 0)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0)) =
        connectionConnector cov oneDimBaseTangent oneDimHorizTangent := by
      conv_lhs =>
        arg 1
        rw [hgE0]
      exact heq
    rw [heq', hconn_flat]
    rfl
  have hvec_eq : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0) =
      ((1 : ℝ), (0 : ℝ)) := by
    have h1' := hhor_flat (gE 0) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0))
    have h2' := hconn_flat (gE 0) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0))
    rw [h1] at h1'
    rw [h2] at h2'
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent gE (0 : ℝ × ℝ)) (1, 0) = (1, 0)
    apply Prod.ext
    · exact h1'.symm
    · exact h2'.symm
  rw [hvec_eq, hL1_horiz] at hL1_gE
  exact zero_ne_one (congrArg Prod.snd hL1_gE)

end TangentBundleRetraction

end RiemannianGeometry

end
