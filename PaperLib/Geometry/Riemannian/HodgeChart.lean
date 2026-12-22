/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeSymbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OrientationLift
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart

/-!
# Oriented Riemannian chart coordinates and `L²` weight matrix

This module defines oriented Euclidean coordinate balls `HodgeChart` on an oriented Riemannian
manifold `(M, g, o)`, constructs coordinate transport of differential forms (`formInBall`,
`coordToForm`, `basisForm`), represents the Hodge star `starMat` and the Riemannian `L²` weight
matrix `weightMat` smoothly in coordinates, and establishes the exact coordinate `L²` integral
formula `integralTopForm_inner_eq_integral`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace PaperLib

open TauCeti

/-- Multiplying a function smooth on `ball x₀ R` by a bump supported inside `ball x₀ R` yields a
globally smooth function. -/
theorem contDiff_bump_smul {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : CoordinateSpace m} {R : ℝ} (b : ContDiffBump x₀) (hb : b.rOut < R)
    {f : CoordinateSpace m → F} (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) :
    ContDiff ℝ ∞ (fun y ↦ b y • f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball x₀ R
  · exact b.contDiffAt.fun_smul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
  · have hmem : y ∈ (Metric.closedBall x₀ b.rOut)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_lt] at hy ⊢
      linarith
    have hzero : (fun z ↦ b z • f z) =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with z hz
      have hbz : b z = 0 := by
        by_contra hne
        have : z ∈ tsupport b := subset_tsupport _ hne
        rw [b.tsupport_eq] at this
        exact hz this
      simp [hbz]
    exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hzero

/-! ### Section 1: Oriented coordinate ball charts -/

/-- An oriented coordinate ball chart centered at `x₀ ∈ M` with radius `R` inside the interior of
the extended chart target and constant orientation lift sign on the closed ball of radius `R`. -/
structure HodgeChart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {m : ℕ} (o : Manifold.Orientation I M (Fin m)) where
  /-- Basepoint of the coordinate chart on `M`. -/
  x₀ : M
  /-- Representative orientation lift defining `o`. -/
  lift : Manifold.OrientationLift I M (Fin m)
  hlift : Manifold.Orientation.mk lift = o
  /-- Basis of the model vector space `E` compatible with `lift.modelOrientation`. -/
  bE : Module.Basis (Fin m) ℝ E
  hmodel : lift.modelOrientation = bE.orientation
  /-- Positive radius parameter such that `closedBall center R` lies in the chart target. -/
  R : ℝ
  hR_pos : 0 < R
  hball_target :
    Metric.closedBall (eCoord bE (extChartAt I x₀ x₀)) R ⊆
      (eCoord bE) '' interior (extChartAt I x₀).target
  /-- Constant orientation sign of the chart across `closedBall center R`. -/
  sign : ℤˣ
  hsign : ∀ y ∈ Metric.closedBall (eCoord bE (extChartAt I x₀ x₀)) R,
    lift.signAt x₀ ((extChartAt I x₀).symm ((eCoord bE).symm y)) = sign

namespace HodgeChart

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] {m : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Center of the coordinate ball in `CoordinateSpace m`. -/
def center (c : HodgeChart I o) : CoordinateSpace m :=
  eCoord c.bE (extChartAt I c.x₀ c.x₀)

theorem center_apply (c : HodgeChart I o) :
    c.center = eCoord c.bE (extChartAt I c.x₀ c.x₀) := (rfl)

/-- Coordinate-to-model map `CoordinateSpace m → E`. -/
def toModel (c : HodgeChart I o) (y : CoordinateSpace m) : E :=
  (eCoord c.bE).symm y

theorem toModel_apply (c : HodgeChart I o) (y : CoordinateSpace m) :
    c.toModel y = (eCoord c.bE).symm y := (rfl)

/-- Coordinate-to-manifold map `CoordinateSpace m → M`. -/
def toManifold (c : HodgeChart I o) (y : CoordinateSpace m) : M :=
  (extChartAt I c.x₀).symm (c.toModel y)

theorem toManifold_apply (c : HodgeChart I o) (y : CoordinateSpace m) :
    c.toManifold y = (extChartAt I c.x₀).symm (c.toModel y) := (rfl)

/-- Manifold-to-coordinate map `M → CoordinateSpace m`. -/
def toCoord (c : HodgeChart I o) (x : M) : CoordinateSpace m :=
  eCoord c.bE (extChartAt I c.x₀ x)

theorem toCoord_apply (c : HodgeChart I o) (x : M) :
    c.toCoord x = eCoord c.bE (extChartAt I c.x₀ x) := (rfl)

theorem toManifold_center (c : HodgeChart I o) : c.toManifold c.center = c.x₀ := by
  rw [toManifold, toModel, center, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I c.x₀).left_inv (mem_extChartAt_source _)]

/-- Real value (`±1`) of the constant chart orientation sign. -/
def signVal (c : HodgeChart I o) : ℝ := (c.sign : ℝ)

theorem toModel_mem_interior_target (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toModel y ∈ interior (extChartAt I c.x₀).target := by
  obtain ⟨z, hz, hzy⟩ := c.hball_target hy
  have : c.toModel y = z := by
    rw [toModel, ← hzy, ContinuousLinearEquiv.symm_apply_apply]
  rwa [this]

theorem toModel_mem_target (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toModel y ∈ (extChartAt I c.x₀).target :=
  interior_subset (c.toModel_mem_interior_target hy)

theorem toManifold_mem_source (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toManifold y ∈ (extChartAt I c.x₀).source :=
  (extChartAt I c.x₀).map_target (c.toModel_mem_target hy)

theorem toManifold_mem_chart_source (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toManifold y ∈ (chartAt H c.x₀).source := by
  simpa only [extChartAt_source] using c.toManifold_mem_source hy

theorem toCoord_toManifold (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toCoord (c.toManifold y) = y := by
  rw [toCoord, toManifold, (extChartAt I c.x₀).right_inv (c.toModel_mem_target hy), toModel,
    ContinuousLinearEquiv.apply_symm_apply]

theorem toManifold_toCoord (c : HodgeChart I o) {x : M}
    (hx : x ∈ (extChartAt I c.x₀).source) :
    c.toManifold (c.toCoord x) = x := by
  rw [toManifold, toModel, toCoord, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I c.x₀).left_inv hx]

theorem toManifold_injOn (c : HodgeChart I o) :
    InjOn c.toManifold (Metric.closedBall c.center c.R) := by
  intro y₁ hy₁ y₂ hy₂ h
  have := congrArg c.toCoord h
  rwa [c.toCoord_toManifold hy₁, c.toCoord_toManifold hy₂] at this

theorem continuousOn_toManifold (c : HodgeChart I o) :
    ContinuousOn c.toManifold (Metric.closedBall c.center c.R) := by
  intro y hy
  exact (continuousAt_extChartAt_symm'' (c.toModel_mem_target hy)).continuousWithinAt.comp
    (eCoord c.bE).symm.continuous.continuousWithinAt (mapsTo_univ _ _)

/-- `eCoord c.bE` transports `c.bE.addHaar` to Lebesgue measure `volume` on `CoordinateSpace m`. -/
theorem measurePreserving_eCoord [MeasurableSpace E] [BorelSpace E] (c : HodgeChart I o) :
    MeasurePreserving (eCoord c.bE) c.bE.addHaar volume := by
  refine ⟨(eCoord c.bE).continuous.measurable, ?_⟩
  rw [Module.Basis.map_addHaar c.bE (eCoord c.bE)]
  have hb : c.bE.map (eCoord c.bE).toLinearEquiv = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
    ext i
    simp [EuclideanSpace.basisFun_apply]
  rw [hb, (EuclideanSpace.basisFun (Fin m) ℝ).addHaar_eq_volume]

/-- Every point of a boundaryless oriented manifold lies at the center of a `HodgeChart`. -/
theorem exists_hodgeChart [BoundarylessManifold I M] (o : Manifold.Orientation I M (Fin m))
    (x₀ : M) : ∃ c : HodgeChart I o, c.x₀ = x₀ := by
  let bE : Module.Basis (Fin m) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  obtain ⟨lift, hlift, hmodel⟩ := o.exists_lift_modelOrientation_eq bE.orientation
  let y₀ : CoordinateSpace m := eCoord bE (extChartAt I x₀ x₀)
  have htgt_open : IsOpen ((eCoord bE) '' interior (extChartAt I x₀).target) :=
    (eCoord bE).toHomeomorph.isOpenMap _ isOpen_interior
  have hy₀_mem : y₀ ∈ (eCoord bE) '' interior (extChartAt I x₀).target :=
    ⟨extChartAt I x₀ x₀, (I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint, rfl⟩
  have hcont_symm : ContinuousAt (fun y ↦ (extChartAt I x₀).symm ((eCoord bE).symm y)) y₀ := by
    have h1 : ContinuousAt (extChartAt I x₀).symm ((eCoord bE).symm y₀) := by
      rw [show (eCoord bE).symm y₀ = extChartAt I x₀ x₀ from
        ContinuousLinearEquiv.symm_apply_apply _ _]
      exact continuousAt_extChartAt_symm'' (mem_extChartAt_target x₀)
    exact h1.comp (eCoord bE).symm.continuous.continuousAt
  have hx0 : (extChartAt I x₀).symm ((eCoord bE).symm y₀) = x₀ := by
    simp [y₀]
  have hsign_cont : ContinuousAt
      (fun y ↦ lift.signAt x₀ ((extChartAt I x₀).symm ((eCoord bE).symm y))) y₀ := by
    have h0 : ContinuousAt (lift.signAt x₀)
        ((extChartAt I x₀).symm ((eCoord bE).symm y₀)) := by
      rw [hx0]
      exact (lift.continuousOn_signAt x₀).continuousAt
        ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    exact ContinuousAt.comp (f := fun y ↦ (extChartAt I x₀).symm ((eCoord bE).symm y))
      h0 hcont_symm
  have hsign_ev : ∀ᶠ y in 𝓝 y₀,
      lift.signAt x₀ ((extChartAt I x₀).symm ((eCoord bE).symm y)) = lift.signAt x₀ x₀ := by
    have hsingle : ({lift.signAt x₀ x₀} : Set ℤˣ) ∈
        𝓝 (lift.signAt x₀ ((extChartAt I x₀).symm ((eCoord bE).symm y₀))) := by
      rw [hx0]
      simp
    exact Filter.mem_of_superset (hsign_cont.preimage_mem_nhds hsingle) fun _ hy ↦ hy
  have hboth : (eCoord bE '' interior (extChartAt I x₀).target) ∩
      {y | lift.signAt x₀ ((extChartAt I x₀).symm ((eCoord bE).symm y)) = lift.signAt x₀ x₀}
      ∈ 𝓝 y₀ := Filter.inter_mem (htgt_open.mem_nhds hy₀_mem) hsign_ev
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hboth
  refine ⟨{
    x₀ := x₀
    lift := lift
    hlift := hlift
    bE := bE
    hmodel := hmodel
    R := ε / 2
    hR_pos := by linarith
    hball_target := fun y hy ↦ (hεsub (Metric.closedBall_subset_ball (by linarith) hy)).1
    sign := lift.signAt x₀ x₀
    hsign := fun y hy ↦ (hεsub (Metric.closedBall_subset_ball (by linarith) hy)).2 }, rfl⟩

end Basic

/-! ### Section 2: Coordinate transport of forms -/

section FormTransportBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]
  {m k : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Coordinate representation `CoordinateSpace m → (FormIdx m k → ℝ)` of a rough `k`-form in a
`HodgeChart`. -/
def formInBall (c : HodgeChart I o) (φ : RoughForm I M ℝ k) (y : CoordinateSpace m) :
    FormIdx m k → ℝ :=
  formCoordEquiv c.bE k (φ.inChartAt c.x₀ (c.toModel y))

theorem formInBall_apply (c : HodgeChart I o) (φ : RoughForm I M ℝ k) (y : CoordinateSpace m) :
    c.formInBall φ y = formCoordEquiv c.bE k (φ.inChartAt c.x₀ (c.toModel y)) :=
  (rfl)

@[simp]
theorem formInBall_zero (c : HodgeChart I o) (y : CoordinateSpace m) :
    c.formInBall (0 : RoughForm I M ℝ k) y = 0 := by
  simp only [formInBall, RoughForm.inChartAt_zero, Pi.zero_apply, map_zero]

@[simp]
theorem formInBall_add (c : HodgeChart I o) (φ ψ : RoughForm I M ℝ k) (y : CoordinateSpace m) :
    c.formInBall (φ + ψ) y = c.formInBall φ y + c.formInBall ψ y := by
  simp only [formInBall, RoughForm.inChartAt_add, Pi.add_apply, map_add]

@[simp]
theorem formInBall_smul (c : HodgeChart I o) (r : ℝ) (φ : RoughForm I M ℝ k)
    (y : CoordinateSpace m) :
    c.formInBall (r • φ) y = r • c.formInBall φ y := by
  simp only [formInBall, RoughForm.inChartAt_smul, Pi.smul_apply, map_smul]

theorem formInBall_fun_smul (c : HodgeChart I o) (f : M → ℝ) (φ : RoughForm I M ℝ k)
    (y : CoordinateSpace m) :
    c.formInBall (fun x ↦ f x • φ x) y = f (c.toManifold y) • c.formInBall φ y := by
  rw [formInBall, RoughForm.inChartAt_fun_smul, map_smul]
  rfl

/-- Pull a scalar function on `CoordinateSpace m` back to `M`, extended by `0` outside the chart
source. -/
def pullbackScalar (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ (extChartAt I c.x₀).source then χ (c.toCoord x) else 0

theorem pullbackScalar_toManifold (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center c.R) :
    c.pullbackScalar χ (c.toManifold y) = χ y := by
  classical
  simp only [pullbackScalar, c.toManifold_mem_source hy, ↓reduceIte, c.toCoord_toManifold hy]

theorem pullbackScalar_of_mem (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) {x : M}
    (hx : x ∈ (extChartAt I c.x₀).source) :
    c.pullbackScalar χ x = χ (c.toCoord x) := by
  classical
  simp only [pullbackScalar, hx, ↓reduceIte]

theorem pullbackScalar_of_notMem (c : HodgeChart I o) (χ : CoordinateSpace m → ℝ) {x : M}
    (hx : x ∉ (extChartAt I c.x₀).source) :
    c.pullbackScalar χ x = 0 := by
  classical
  simp only [pullbackScalar, hx, ↓reduceIte]

theorem tsupport_pullbackScalar_subset [T2Space M] (c : HodgeChart I o)
    {χ : CoordinateSpace m → ℝ} {r : ℝ} (hr : r < c.R)
    (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    tsupport (c.pullbackScalar χ) ⊆ c.toManifold '' Metric.closedBall c.center r := by
  have hK : IsCompact (c.toManifold '' Metric.closedBall c.center r) :=
    (isCompact_closedBall c.center r).image_of_continuousOn
      (c.continuousOn_toManifold.mono (Metric.closedBall_subset_closedBall hr.le))
  refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
  by_cases hsrc : x ∈ (extChartAt I c.x₀).source
  · have hχne : χ (c.toCoord x) ≠ 0 := by
      classical
      simpa only [Function.mem_support, pullbackScalar, hsrc, ↓reduceIte] using hx
    refine ⟨c.toCoord x, hχs (subset_tsupport _ hχne), c.toManifold_toCoord hsrc⟩
  · exfalso
    exact hx (c.pullbackScalar_of_notMem χ hsrc)

theorem tsupport_pullbackScalar_subset_source [T2Space M] (c : HodgeChart I o)
    {χ : CoordinateSpace m → ℝ} {r : ℝ} (hr : r < c.R)
    (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    tsupport (c.pullbackScalar χ) ⊆ (extChartAt I c.x₀).source :=
  (c.tsupport_pullbackScalar_subset hr hχs).trans <| by
    rintro _ ⟨y, hy, rfl⟩
    exact c.toManifold_mem_source (Metric.closedBall_subset_closedBall hr.le hy)

end FormTransportBasic

section FormTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {m k : ℕ} {o : Manifold.Orientation I M (Fin m)}

theorem toManifold_mem_baseSet (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    c.toManifold y ∈ (trivializationAt E (TangentSpace I) c.x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet (I := I)]
  exact c.toManifold_mem_chart_source hy

theorem contDiffOn_formInBall (c : HodgeChart I o) (φ : SmoothForm I M ℝ k) :
    ContDiffOn ℝ ∞ (c.formInBall φ.val) (Metric.ball c.center c.R) := by
  have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have h1 : ContDiffOn ℝ ∞ (RoughForm.inChartAt (I := I) φ.val c.x₀)
      (interior (extChartAt I c.x₀).target) :=
    φ.isSmoothForm.contDiffOn_inChartAt_interior_target c.x₀
  have h2 : ContDiffOn ℝ ∞ (fun y ↦ RoughForm.inChartAt (I := I) φ.val c.x₀ (c.toModel y))
      (Metric.ball c.center c.R) :=
    h1.comp (eCoord c.bE).symm.contDiff.contDiffOn fun y hy ↦
      c.toModel_mem_interior_target (Metric.ball_subset_closedBall hy)
  exact (formCoordEquiv c.bE k).contDiff.comp_contDiffOn h2

theorem contMDiff_pullbackScalar [T2Space M] (c : HodgeChart I o)
    {χ : CoordinateSpace m → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : r < c.R)
    (hχs : tsupport χ ⊆ Metric.closedBall c.center r) :
    ContMDiff I 𝓘(ℝ) ∞ (c.pullbackScalar χ) := by
  intro x
  by_cases hx : x ∈ (extChartAt I c.x₀).source
  · have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I c.x₀) x :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
    have hcoord : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ χ (c.toCoord z)) x :=
      ((hχ.comp (eCoord c.bE).contDiff).contDiffAt.contMDiffAt).comp x hchart
    refine hcoord.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source c.x₀).mem_nhds hx] with z hz
    classical
    simp only [pullbackScalar, hz, ↓reduceIte]
  · have hnot : x ∉ tsupport (c.pullbackScalar χ) := fun h ↦
      hx (c.tsupport_pullbackScalar_subset_source hr hχs h)
    have hzero : c.pullbackScalar χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.1 hnot
    exact contMDiffAt_const.congr_of_eventuallyEq hzero

/-- Convert a smooth coordinate vector function `v : CoordinateSpace m → (FormIdx m k → ℝ)` into
a globally smooth `k`-form on `M` by cutting off with a smooth bump `b : ContDiffBump c.center`
satisfying `b.rOut < c.R` and pulling back along `extChartAt I c.x₀`.
On `closedBall c.center b.rIn`, its coordinates equal `v`. -/
def coordToForm [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v) : SmoothForm I M ℝ k :=
  let vE : E → E [⋀^Fin k]→L[ℝ] ℝ :=
    fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z))
  have hvE : ContDiff ℝ ∞ vE :=
    (formCoordEquiv c.bE k).symm.contDiff.comp (hv.comp (eCoord c.bE).contDiff)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ (c.pullbackScalar b) :=
    c.contMDiff_pullbackScalar b.contDiff hb (by rw [b.tsupport_eq])
  have hχs : tsupport (c.pullbackScalar b) ⊆
      (chartAt H c.x₀).source ∩ extChartAt I c.x₀ ⁻¹' Set.univ := by
    simpa only [preimage_univ, inter_univ, ← extChartAt_source (I := I)] using
      c.tsupport_pullbackScalar_subset_source hb (by rw [b.tsupport_eq])
  have hsm : IsSmoothForm I ∞ fun x ↦ c.pullbackScalar b x •
      TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) (vE : RoughForm 𝓘(ℝ, E) E ℝ k) x := by
    have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    exact isSmoothForm_smul_mpullback_extChartAt isOpen_univ hvE.contDiffOn hχ hχs
  ⟨fun x ↦ c.pullbackScalar b x •
      TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) (vE : RoughForm 𝓘(ℝ, E) E ℝ k) x,
    hsm.mem_smoothBundleForms⟩

theorem coordToForm_congr [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    {v₁ v₂ : CoordinateSpace m → FormIdx m k → ℝ} (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂)
    (h : ∀ y, v₁ y = v₂ y) :
    c.coordToForm b hb v₁ hv₁ = c.coordToForm b hb v₂ hv₂ := by
  have heq : v₁ = v₂ := funext h
  subst heq
  rfl

theorem coordToForm_add [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v₁ v₂ : CoordinateSpace m → FormIdx m k → ℝ) (hv₁ : ContDiff ℝ ∞ v₁) (hv₂ : ContDiff ℝ ∞ v₂) :
    c.coordToForm b hb (fun y ↦ v₁ y + v₂ y) (hv₁.add hv₂) =
      c.coordToForm b hb v₁ hv₁ + c.coordToForm b hb v₂ hv₂ := by
  apply Subtype.ext
  funext x
  let ω₁ : RoughForm 𝓘(ℝ, E) E ℝ k := fun z ↦ (formCoordEquiv c.bE k).symm (v₁ (eCoord c.bE z))
  let ω₂ : RoughForm 𝓘(ℝ, E) E ℝ k := fun z ↦ (formCoordEquiv c.bE k).symm (v₂ (eCoord c.bE z))
  have hω : (fun z ↦ (formCoordEquiv c.bE k).symm (v₁ (eCoord c.bE z) + v₂ (eCoord c.bE z)) :
      RoughForm 𝓘(ℝ, E) E ℝ k) = ω₁ + ω₂ := by
    funext z
    rw [Pi.add_apply]
    exact map_add (formCoordEquiv c.bE k).symm _ _
  change c.pullbackScalar b x •
      TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀)
        (fun z ↦ (formCoordEquiv c.bE k).symm (v₁ (eCoord c.bE z) + v₂ (eCoord c.bE z)) :
          RoughForm 𝓘(ℝ, E) E ℝ k) x =
    c.pullbackScalar b x • TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) ω₁ x +
    c.pullbackScalar b x • TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) ω₂ x
  rw [hω, map_add, Pi.add_apply, smul_add]

theorem coordToForm_smul [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R) (a : ℝ)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v) :
    c.coordToForm b hb (fun y ↦ a • v y) (contDiff_const.fun_smul hv) =
      a • c.coordToForm b hb v hv := by
  apply Subtype.ext
  funext x
  let η : RoughForm 𝓘(ℝ, E) E ℝ k := fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z))
  have hη : (fun z ↦ (formCoordEquiv c.bE k).symm (a • v (eCoord c.bE z)) :
      RoughForm 𝓘(ℝ, E) E ℝ k) = a • η := by
    funext z
    rw [Pi.smul_apply]
    exact map_smul (formCoordEquiv c.bE k).symm a _
  change c.pullbackScalar b x •
      TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀)
        (fun z ↦ (formCoordEquiv c.bE k).symm (a • v (eCoord c.bE z)) :
          RoughForm 𝓘(ℝ, E) E ℝ k) x =
    a • (c.pullbackScalar b x • TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) η x)
  rw [hη, TauCeti.mpullback_smul, Pi.smul_apply, smul_comm]

theorem formInBall_coordToForm_eq_bump_smul [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center c.R) :
    c.formInBall (c.coordToForm b hb v hv).val y = b y • v y := by
  let vE : RoughForm 𝓘(ℝ, E) E ℝ k := fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z))
  change c.formInBall (fun x ↦ c.pullbackScalar b x •
    TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀) vE x) y = _
  rw [c.formInBall_fun_smul, c.pullbackScalar_toManifold _ hy, formInBall,
    RoughForm.inChartAt_mpullback_extChartAt vE c.x₀ (c.toModel_mem_target hy)]
  simp only [vE, toModel, ContinuousLinearEquiv.apply_symm_apply]

theorem formInBall_coordToForm [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center b.rIn) :
    c.formInBall (c.coordToForm b hb v hv).val y = v y := by
  have hyR : y ∈ Metric.closedBall c.center c.R :=
    Metric.closedBall_subset_closedBall (b.rIn_lt_rOut.trans hb).le hy
  rw [c.formInBall_coordToForm_eq_bump_smul b hb v hv hyR, b.one_of_mem_closedBall hy, one_smul]

theorem tsupport_coordToForm_subset_rOut [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (c.coordToForm b hb v hv).val ⊆
      c.toManifold '' Metric.closedBall c.center b.rOut := by
  have hK : IsCompact (c.toManifold '' Metric.closedBall c.center b.rOut) :=
    (isCompact_closedBall c.center b.rOut).image_of_continuousOn
      (c.continuousOn_toManifold.mono (Metric.closedBall_subset_closedBall hb.le))
  refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
  have hmem : x ∈ tsupport (c.pullbackScalar b) := by
    refine subset_tsupport _ fun h0 ↦ hx ?_
    change c.pullbackScalar b x •
      TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀)
        (fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z)) : RoughForm 𝓘(ℝ, E) E ℝ k)
        x = 0
    rw [h0, zero_smul]
  exact c.tsupport_pullbackScalar_subset hb (by rw [b.tsupport_eq]) hmem

theorem tsupport_coordToForm_subset [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R)
    (v : CoordinateSpace m → FormIdx m k → ℝ) (hv : ContDiff ℝ ∞ v)
    {r : ℝ} (hr : r < c.R) (hvs : tsupport v ⊆ Metric.closedBall c.center r) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (c.coordToForm b hb v hv).val ⊆
      c.toManifold '' Metric.closedBall c.center r := by
  have hK : IsCompact (c.toManifold '' Metric.closedBall c.center r) :=
    (isCompact_closedBall c.center r).image_of_continuousOn
      (c.continuousOn_toManifold.mono (Metric.closedBall_subset_closedBall hr.le))
  refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
  by_cases hsrc : x ∈ (extChartAt I c.x₀).source
  · have hmem_outer : x ∈ tsupport (c.pullbackScalar b) := by
      refine subset_tsupport _ fun h0 ↦ hx ?_
      have hzero : (c.coordToForm b hb v hv).val x = 0 := by
        change c.pullbackScalar b x •
          TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀)
            (fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z)) : RoughForm 𝓘(ℝ, E) E ℝ k)
            x = 0
        rw [h0, zero_smul]
      exact hzero
    have houter_sub := c.tsupport_pullbackScalar_subset hb (by rw [b.tsupport_eq]) hmem_outer
    obtain ⟨y, hy, rfl⟩ := houter_sub
    have hyR : y ∈ Metric.closedBall c.center c.R :=
      Metric.closedBall_subset_closedBall hb.le hy
    have hvy : v y ≠ 0 := by
      intro hv0
      apply hx
      have hcoord0 : c.formInBall (c.coordToForm b hb v hv).val y = 0 := by
        rw [c.formInBall_coordToForm_eq_bump_smul b hb v hv hyR, hv0, smul_zero]
      have hin0 :
          RoughForm.inChartAt (I := I) (c.coordToForm b hb v hv).val c.x₀ (c.toModel y) = 0 :=
        (formCoordEquiv c.bE k).injective (by simpa [formInBall] using hcoord0)
      have hsrcy : c.toManifold y ∈ (extChartAt I c.x₀).source := c.toManifold_mem_source hyR
      have heq : extChartAt I c.x₀ (c.toManifold y) = c.toModel y :=
        (extChartAt I c.x₀).right_inv (c.toModel_mem_target hyR)
      rw [← heq] at hin0
      exact (RoughForm.inChartAt_chart_eq_iff (φ := (c.coordToForm b hb v hv).val)
        (η := 0) hsrcy).1 (by simpa [RoughForm.inChartAt_zero] using hin0)
    exact ⟨y, hvs (subset_tsupport _ hvy), rfl⟩
  · exfalso
    apply hx
    have hzero : (c.coordToForm b hb v hv).val x = 0 := by
      change c.pullbackScalar b x •
        TauCeti.mpullback I 𝓘(ℝ, E) (extChartAt I c.x₀)
          (fun z ↦ (formCoordEquiv c.bE k).symm (v (eCoord c.bE z)) : RoughForm 𝓘(ℝ, E) E ℝ k)
          x = 0
      rw [c.pullbackScalar_of_notMem _ hsrc, zero_smul]
    exact hzero

/-- Smooth coordinate basis `k`-form equal to `Pi.single s 1` in coordinates on
`closedBall c.center b.rIn`. -/
def basisForm [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R) (k : ℕ) (s : FormIdx m k) :
    SmoothForm I M ℝ k :=
  c.coordToForm b hb (fun _ ↦ Pi.single s (1 : ℝ)) contDiff_const

theorem formInBall_basisForm [T2Space M] (c : HodgeChart I o)
    (b : ContDiffBump c.center) (hb : b.rOut < c.R) (k : ℕ) (s : FormIdx m k)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center b.rIn) :
    c.formInBall (c.basisForm b hb k s).val y = Pi.single s (1 : ℝ) :=
  c.formInBall_coordToForm b hb _ _ hy

end FormTransport

/-! ### Section 3: Fiber equivalence, coordinate Hodge star, weight matrix, and `L²` integral -/

section MetricWeight

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Inverse tangent trivialization `E ≃L[ℝ] TangentSpace I (c.toManifold y)` at a point of the
closed coordinate ball of radius `R`. -/
def tangentEquiv (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    E ≃L[ℝ] TangentSpace I (c.toManifold y) :=
  ((trivializationAt E (TangentSpace I) c.x₀).continuousLinearEquivAt ℝ (c.toManifold y)
    (c.toManifold_mem_baseSet hy)).symm

theorem tangentEquiv_apply (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) (v : E) :
    c.tangentEquiv hy v =
      (trivializationAt E (TangentSpace I) c.x₀).symmL ℝ (c.toManifold y) v := by
  rw [tangentEquiv, Trivialization.continuousLinearEquivAt_symm_apply,
    ← (trivializationAt E (TangentSpace I) c.x₀).symmL_apply (R := ℝ) (c.toManifold_mem_baseSet hy)]

theorem tangentEquiv_eq_mfderivWithin (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    (c.tangentEquiv hy).toContinuousLinearMap =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I c.x₀).symm (range I) (c.toModel y) := by
  ext v
  have h1 := TangentBundle.symmL_trivializationAt (I := I) (c.toManifold_mem_chart_source hy)
  have hr : extChartAt I c.x₀ (c.toManifold y) = c.toModel y :=
    (extChartAt I c.x₀).right_inv (c.toModel_mem_target hy)
  rw [hr] at h1
  rw [ContinuousLinearEquiv.coe_coe, c.tangentEquiv_apply hy]
  exact congrArg (fun L : E →L[ℝ] TangentSpace I (c.toManifold y) ↦ L v) h1

/-- Fiberwise coordinate equivalence `(TangentSpace I (c.toManifold y) [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
(FormIdx m k → ℝ)`. -/
def fiberEquiv (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    (TangentSpace I (c.toManifold y) [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (FormIdx m k → ℝ) :=
  let pull : (TangentSpace I (c.toManifold y) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ]
      (E [⋀^Fin k]→L[ℝ] ℝ) :=
    { toFun := fun η ↦ η.compContinuousLinearMap (c.tangentEquiv hy).toContinuousLinearMap
      invFun := fun α ↦ α.compContinuousLinearMap (c.tangentEquiv hy).symm.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun η ↦ by ext v; simp
      right_inv := fun α ↦ by ext v; simp }
  pull.toContinuousLinearEquiv.trans (formCoordEquiv c.bE k)

theorem fiberEquiv_apply (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R)
    (η : TangentSpace I (c.toManifold y) [⋀^Fin k]→L[ℝ] ℝ) :
    c.fiberEquiv k hy η =
      formCoordEquiv c.bE k (η.compContinuousLinearMap (c.tangentEquiv hy).toContinuousLinearMap) :=
  (rfl)

theorem fiberEquiv_symm_apply (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) (v : FormIdx m k → ℝ)
    (w : Fin k → TangentSpace I (c.toManifold y)) :
    (c.fiberEquiv k hy).symm v w =
      (formCoordEquiv c.bE k).symm v (fun i ↦ (c.tangentEquiv hy).symm (w i)) :=
  (rfl)

theorem formInBall_eq_fiberEquiv (c : HodgeChart I o) (φ : RoughForm I M ℝ k)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center c.R) :
    c.formInBall φ y = c.fiberEquiv k hy (φ (c.toManifold y)) := by
  have hin : φ.inChartAt c.x₀ (c.toModel y) =
      (φ (c.toManifold y)).compContinuousLinearMap (c.tangentEquiv hy).toContinuousLinearMap := by
    ext v
    rw [RoughForm.inChartAt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      c.tangentEquiv_eq_mfderivWithin hy]
    rfl
  rw [formInBall, hin, fiberEquiv_apply]

section WithMetric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Coordinate matrix of the Hodge star `⋆ : Ω^k → Ω^l`, extended by `0` outside
`closedBall c.center R`. -/
def starMat (c : HodgeChart I o) (hkl : k + l = m) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m l → ℝ) := by
  classical
  exact if hy : y ∈ Metric.closedBall c.center c.R then
    let _ := o.fact_finrank_tangentSpace (c.toManifold y)
    ((c.fiberEquiv l hy).toLinearMap ∘ₗ
      ((o.orientationAt (c.toManifold y)).formHodgeStar
        (hkl.trans (o.fact_finrank_tangentSpace (c.toManifold y)).out.symm)).toLinearMap ∘ₗ
      (c.fiberEquiv k hy).symm.toLinearMap).toContinuousLinearMap
  else 0

theorem starMat_apply_of_mem (c : HodgeChart I o) (hkl : k + l = m) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) (v : FormIdx m k → ℝ) :
    c.starMat hkl y v =
      (let _ := o.fact_finrank_tangentSpace (c.toManifold y)
       c.fiberEquiv l hy ((o.orientationAt (c.toManifold y)).formHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace (c.toManifold y)).out.symm)
         ((c.fiberEquiv k hy).symm v))) := by
  classical
  simp only [starMat, hy, ↓reduceDIte]
  rfl

/-- Signed coordinate volume density `(c.sign : ℝ) * (vol_g in chart evaluated on bE)`. -/
def volDensity (c : HodgeChart I o) (y : CoordinateSpace m) : ℝ :=
  c.signVal * (riemannianVolumeForm o).inChartAt c.x₀ (c.toModel y) c.bE

theorem volDensity_pos (c : HodgeChart I o) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) :
    0 < c.volDensity y := by
  set e := trivializationAt E (TangentSpace I) c.x₀
  have hbase : c.toManifold y ∈ e.baseSet := c.toManifold_mem_baseSet hy
  have hchart : c.toManifold y ∈ (chartAt H c.x₀).source := c.toManifold_mem_chart_source hy
  let _ := o.fact_finrank_tangentSpace (c.toManifold y)
  let B : Module.Basis (Fin m) ℝ (TangentSpace I (c.toManifold y)) := e.basisAt c.bE hbase
  have hB : ⇑B = fun i ↦ c.tangentEquiv hy (c.bE i) := by
    funext i
    rw [Manifold.basisAt_apply c.bE hbase, c.tangentEquiv_apply hy]
  have hval : (riemannianVolumeForm o).inChartAt c.x₀ (c.toModel y) c.bE =
      (o.orientationAt (c.toManifold y)).volumeForm B := by
    rw [RoughForm.inChartAt_apply, riemannianVolumeForm_apply]
    congr 1
    funext i
    rw [hB, ← c.tangentEquiv_eq_mfderivWithin hy]
    rfl
  have hmap : e.mapOrientation (Fin m) hbase (o.orientationAt (c.toManifold y)) =
      if c.sign = 1 then c.bE.orientation else -c.bE.orientation := by
    have ho : o.orientationAt (c.toManifold y) = c.lift.orientationAt (c.toManifold y) := by
      have h1 := congrArg (fun o' : Manifold.Orientation I M (Fin m) ↦
        o'.orientationAt (c.toManifold y)) c.hlift.symm
      exact h1.trans (Manifold.Orientation.orientationAt_mk c.lift (c.toManifold y))
    rw [ho, c.lift.mapOrientation_orientationAt hchart, c.lift.chartOrientation_eq_ite, c.hmodel]
    have hs : c.lift.signAt c.x₀ (c.toManifold y) = c.sign := c.hsign y hy
    rw [c.lift.signAt_of_mem hchart] at hs
    rw [hs]
  have hor : B.orientation = o.orientationAt (c.toManifold y) ↔
      c.bE.orientation = e.mapOrientation (Fin m) hbase (o.orientationAt (c.toManifold y)) := by
    have hBL : B = c.bE.map (e.linearEquivAt ℝ (c.toManifold y) hbase).symm := by
      simp only [B, Trivialization.basisAt]
    rw [hBL, Module.Basis.orientation_map, Trivialization.mapOrientation_apply,
      ← Orientation.map_symm, Equiv.symm_apply_eq]
  have hdet_pos : 0 < (Matrix.gram ℝ B).det :=
    (Matrix.posDef_gram_of_linearIndependent B.linearIndependent).det_pos
  have hsqrt_pos : 0 < Real.sqrt (Matrix.gram ℝ B).det := Real.sqrt_pos.2 hdet_pos
  rw [volDensity, signVal, hval]
  rcases Int.units_eq_one_or c.sign with hs | hs
  · have hpos : B.orientation = o.orientationAt (c.toManifold y) := by
      rw [hor, hmap, hs]
      simp only [↓reduceIte]
    rw [hs, Units.val_one, Int.cast_one, one_mul,
      (o.orientationAt (c.toManifold y)).volumeForm_apply_eq_sqrt_det_gram B hpos]
    exact hsqrt_pos
  · have hneg : B.orientation ≠ o.orientationAt (c.toManifold y) := by
      rw [ne_eq, hor, hmap, hs]
      simpa using Module.Ray.ne_neg_self c.bE.orientation
    rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      (o.orientationAt (c.toManifold y)).volumeForm_apply_eq_neg_sqrt_det_gram B hneg]
    linarith

/-- Positive-definite symmetric `L²` weight operator `W y : (FormIdx m k → ℝ) →L[ℝ]
(FormIdx m k → ℝ)` encoding `⟨·, ·⟩_g · volDensity y`, extended by `0` outside
`closedBall c.center R`. -/
def weightMat (c : HodgeChart I o) (k : ℕ) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) := by
  classical
  exact if hy : y ∈ Metric.closedBall c.center c.R then
    LinearMap.toContinuousLinearMap
      { toFun := fun v s ↦ c.volDensity y *
          alternatingFormInner (TangentSpace I (c.toManifold y)) k
            ((c.fiberEquiv k hy).symm (Pi.single s 1))
            ((c.fiberEquiv k hy).symm v)
        map_add' := fun v₁ v₂ ↦ by ext s; simp [mul_add]
        map_smul' := fun r v ↦ by ext s; simp [mul_left_comm] }
  else 0

theorem weightMat_of_notMem (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∉ Metric.closedBall c.center c.R) :
    c.weightMat k y = 0 := by
  classical
  simp only [weightMat, hy, ↓reduceDIte]

theorem dot_weightMat (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) (u v : FormIdx m k → ℝ) :
    ∑ s : FormIdx m k, u s * c.weightMat k y v s =
      c.volDensity y * alternatingFormInner (TangentSpace I (c.toManifold y)) k
        ((c.fiberEquiv k hy).symm u) ((c.fiberEquiv k hy).symm v) := by
  classical
  have hu : u = ∑ s : FormIdx m k, u s • Pi.single s (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [weightMat, hy, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

theorem weightMat_symm (c : HodgeChart I o) (k : ℕ) (y : CoordinateSpace m)
    (u v : FormIdx m k → ℝ) :
    ∑ s : FormIdx m k, u s * c.weightMat k y v s =
      ∑ s : FormIdx m k, v s * c.weightMat k y u s := by
  by_cases hy : y ∈ Metric.closedBall c.center c.R
  · rw [c.dot_weightMat k hy, c.dot_weightMat k hy, alternatingFormInner_comm]
  · classical
    simp only [weightMat, hy, ↓reduceDIte, zero_apply, Pi.zero_apply, mul_zero]

theorem weightMat_pos (c : HodgeChart I o) (k : ℕ) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center c.R) {v : FormIdx m k → ℝ} (hv : v ≠ 0) :
    0 < ∑ s : FormIdx m k, v s * c.weightMat k y v s := by
  rw [c.dot_weightMat k hy]
  refine mul_pos (c.volDensity_pos hy) ?_
  have hnonneg := alternatingFormInner_self_nonneg (V := TangentSpace I (c.toManifold y))
    ((c.fiberEquiv k hy).symm v)
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hv ?_
  have hzero := (alternatingFormInner_self_eq_zero (V := TangentSpace I (c.toManifold y))).1 h0.symm
  exact (c.fiberEquiv k hy).symm.injective (by simpa using hzero)

end WithMetric

section SmoothMetric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem formInBall_hodgeStar (c : HodgeChart I o) (hkl : k + l = m) (φ : SmoothForm I M ℝ k)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center c.R) :
    c.formInBall (SmoothForm.hodgeStar o hkl φ).val y = c.starMat hkl y (c.formInBall φ.val y) := by
  rw [c.formInBall_eq_fiberEquiv _ hy, c.formInBall_eq_fiberEquiv _ hy,
    c.starMat_apply_of_mem hkl hy, ContinuousLinearEquiv.symm_apply_apply]
  rw [show (SmoothForm.hodgeStar o hkl φ).val = RoughForm.hodgeStar o hkl φ.val from
    SmoothForm.coe_hodgeStar o hkl φ, RoughForm.hodgeStar_apply]

theorem contDiffOn_starMat [T2Space M] (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiffOn ℝ ∞ (c.starMat hkl) (Metric.ball c.center c.R) := by
  intro y hy
  have hy_lt : dist y c.center < c.R := Metric.mem_ball.1 hy
  let r₁ : ℝ := (dist y c.center + c.R) / 2
  let r₂ : ℝ := (r₁ + c.R) / 2
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]; linarith [dist_nonneg (x := y) (y := c.center), c.hR_pos]
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < c.R := by dsimp [r₁, r₂]; linarith
  have hr₁_lt : r₁ < c.R := hr₁_lt_r₂.trans hr₂_lt
  let b : ContDiffBump c.center := ⟨r₁, r₂, hr₁_pos, hr₁_lt_r₂⟩
  have hb : b.rOut < c.R := hr₂_lt
  have heq : Set.EqOn (c.starMat hkl)
      (fun z ↦ ∑ s : FormIdx m k,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FormIdx m k ↦ ℝ) s).smulRight
          (c.formInBall (SmoothForm.hodgeStar o hkl (c.basisForm b hb k s)).val z))
      (Metric.ball c.center r₁) := by
    intro z hz
    have hzR : z ∈ Metric.closedBall c.center b.rIn := Metric.ball_subset_closedBall hz
    have hz_ball : z ∈ Metric.closedBall c.center c.R :=
      Metric.closedBall_subset_closedBall (b.rIn_lt_rOut.trans hb).le hzR
    ext v t
    have hv : v = ∑ s : FormIdx m k, v s • Pi.single s (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← c.formInBall_basisForm b hb k s hzR, ← c.formInBall_hodgeStar hkl _ hz_ball]
  have hsm : ContDiffOn ℝ ∞
      (fun z ↦ ∑ s : FormIdx m k,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FormIdx m k ↦ ℝ) s).smulRight
          (c.formInBall (SmoothForm.hodgeStar o hkl (c.basisForm b hb k s)).val z))
      (Metric.ball c.center r₁) := by
    refine ContDiffOn.sum fun s _ ↦ ?_
    have hcol : ContDiffOn ℝ ∞
        (c.formInBall (SmoothForm.hodgeStar o hkl (c.basisForm b hb k s)).val)
        (Metric.ball c.center r₁) :=
      (c.contDiffOn_formInBall _).mono (Metric.ball_subset_ball hr₁_lt.le)
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (FormIdx m k → ℝ) (FormIdx m l → ℝ)
      (ContinuousLinearMap.proj s)).contDiff.comp_contDiffOn hcol
  have hy_r₁ : y ∈ Metric.ball c.center r₁ := by
    simpa [Metric.mem_ball, r₁] using by linarith
  exact ((hsm.congr heq).contDiffAt (Metric.isOpen_ball.mem_nhds hy_r₁)).contDiffWithinAt

theorem contDiffOn_weightMat [T2Space M] (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiffOn ℝ ∞ (c.weightMat k) (Metric.ball c.center c.R) := by
  intro y hy
  have hy_lt : dist y c.center < c.R := Metric.mem_ball.1 hy
  let r₁ : ℝ := (dist y c.center + c.R) / 2
  let r₂ : ℝ := (r₁ + c.R) / 2
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]; linarith [dist_nonneg (x := y) (y := c.center), c.hR_pos]
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < c.R := by dsimp [r₁, r₂]; linarith
  have hr₁_lt : r₁ < c.R := hr₁_lt_r₂.trans hr₂_lt
  let b : ContDiffBump c.center := ⟨r₁, r₂, hr₁_pos, hr₁_lt_r₂⟩
  have hb : b.rOut < c.R := hr₂_lt
  have hpair : ∀ s t : FormIdx m k,
      ContDiffOn ℝ ∞
        (fun z ↦ c.signVal *
          (RoughForm.inChartAt (I := I)
            (fun x ↦ alternatingFormInner (TangentSpace I x) k
              ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) •
                riemannianVolumeForm o x)
            c.x₀ (c.toModel z) c.bE))
        (Metric.ball c.center r₁) := fun s t ↦ by
    have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hsm : IsSmoothForm I ∞ (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) • riemannianVolumeForm o x) :=
      SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl _ _
    have h1 : ContDiffOn ℝ ∞ (fun z ↦ RoughForm.inChartAt (I := I)
        (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) • riemannianVolumeForm o x)
        c.x₀ (c.toModel z)) (Metric.ball c.center r₁) :=
      (hsm.contDiffOn_inChartAt_interior_target c.x₀).comp
        (eCoord c.bE).symm.contDiff.contDiffOn fun z hz ↦
          c.toModel_mem_interior_target
            (Metric.closedBall_subset_closedBall hr₁_lt.le (Metric.ball_subset_closedBall hz))
    have h2 := ((ContinuousAlternatingMap.apply ℝ E ℝ c.bE).contDiff.comp_contDiffOn h1)
    exact contDiffOn_const.mul h2
  have heq : Set.EqOn (c.weightMat k)
      (fun z ↦ ∑ t : FormIdx m k,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FormIdx m k ↦ ℝ) t).smulRight
          (fun s ↦ c.signVal *
            (RoughForm.inChartAt (I := I)
              (fun x ↦ alternatingFormInner (TangentSpace I x) k
                ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) •
                  riemannianVolumeForm o x)
              c.x₀ (c.toModel z) c.bE)))
      (Metric.ball c.center r₁) := by
    intro z hz
    have hzR : z ∈ Metric.closedBall c.center b.rIn := Metric.ball_subset_closedBall hz
    have hz_ball : z ∈ Metric.closedBall c.center c.R :=
      Metric.closedBall_subset_closedBall (by linarith [b.rIn_lt_rOut, hb]) hzR
    ext v s
    have hv : v = ∑ t : FormIdx m k, v t • Pi.single t (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    classical
    simp only [weightMat, hz_ball, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, volDensity]
    have hbs :
        (c.fiberEquiv k hz_ball).symm (Pi.single s 1) =
          (c.basisForm b hb k s).val (c.toManifold z) := by
      rw [← c.formInBall_basisForm b hb k s hzR, c.formInBall_eq_fiberEquiv _ hz_ball,
        ContinuousLinearEquiv.symm_apply_apply]
    have hbt :
        (c.fiberEquiv k hz_ball).symm (Pi.single t 1) =
          (c.basisForm b hb k t).val (c.toManifold z) := by
      rw [← c.formInBall_basisForm b hb k t hzR, c.formInBall_eq_fiberEquiv _ hz_ball,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hbs, hbt]
    have hin : (RoughForm.inChartAt (I := I)
        (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) • riemannianVolumeForm o x)
        c.x₀ (c.toModel z) c.bE) =
        alternatingFormInner (TangentSpace I (c.toManifold z)) k
          ((c.basisForm b hb k s).val (c.toManifold z))
          ((c.basisForm b hb k t).val (c.toManifold z)) *
          (riemannianVolumeForm o).inChartAt c.x₀ (c.toModel z) c.bE := by
      rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
      rfl
    rw [hin]
    ring
  have hsm : ContDiffOn ℝ ∞
      (fun z ↦ ∑ t : FormIdx m k,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FormIdx m k ↦ ℝ) t).smulRight
          (fun s ↦ c.signVal *
            (RoughForm.inChartAt (I := I)
              (fun x ↦ alternatingFormInner (TangentSpace I x) k
                ((c.basisForm b hb k s).val x) ((c.basisForm b hb k t).val x) •
                  riemannianVolumeForm o x)
              c.x₀ (c.toModel z) c.bE)))
      (Metric.ball c.center r₁) := by
    refine ContDiffOn.sum fun t _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (FormIdx m k → ℝ) (FormIdx m k → ℝ)
      (ContinuousLinearMap.proj t)).contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun s ↦ hpair s t)
  have hy_r₁ : y ∈ Metric.ball c.center r₁ := by
    simpa [Metric.mem_ball, r₁] using by linarith
  exact ((hsm.congr heq).contDiffAt (Metric.isOpen_ball.mem_nhds hy_r₁)).contDiffWithinAt

/-- **Exact coordinate `L²` integral formula**: when `tsupport (⟨α, β⟩ vol) ⊆
c.toManifold '' closedBall c.center r` with `r < R`, the global `L²` inner product equals the
Euclidean integral against `c.weightMat k`. -/
theorem integralTopForm_inner_eq_integral [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (α β : SmoothForm I M ℝ k) {r : ℝ} (hr : r < c.R)
    (hsupp : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
          riemannianVolumeForm o x) ⊆ c.toManifold '' Metric.closedBall c.center r) :
    integralTopForm o
        (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
          riemannianVolumeForm o x) =
      ∫ y : CoordinateSpace m, ∑ s : FormIdx m k, c.formInBall α.val y s *
        c.weightMat k y (c.formInBall β.val y) s := by
  let ψ : RoughForm I M ℝ m := fun x ↦
    alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) • riemannianVolumeForm o x
  have hsm : IsSmoothForm I ∞ ψ := SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α β
  have hK : IsCompact (c.toManifold '' Metric.closedBall c.center r) :=
    (isCompact_closedBall c.center r).image_of_continuousOn
      (c.continuousOn_toManifold.mono (Metric.closedBall_subset_closedBall hr.le))
  have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ) :=
    hK.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ) hsupp
  have hsrc : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ ⊆ (extChartAt I c.x₀).source :=
    hsupp.trans <| by
      rintro _ ⟨y, hy, rfl⟩
      exact c.toManifold_mem_source (Metric.closedBall_subset_closedBall hr.le hy)
  have hchart_src : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ ⊆ (chartAt H c.x₀).source := by
    simpa only [← extChartAt_source (I := I)] using hsrc
  have hint : IntegrableTopForm ψ :=
    (RoughForm.integrableTopForm_iff_of_tsupport_subset_chart c.bE c.x₀ hcomp hchart_src).2
      (by
        have hli := c.lift.integrable_signedInChartAt hsm c.bE c.x₀ hcomp hsrc
        have heq : ψ.signedInChartAt c.bE c.x₀ (fun x ↦ c.lift.signAt c.x₀ x) =
            fun z ↦ (c.sign : ℝ) * ψ.signedInChartAt c.bE c.x₀ (fun _ ↦ 1) z := by
          funext z
          exact congrFun (ψ.signedInChartAt_eq_const_mul_unsigned c.bE c.x₀
            (fun x ↦ c.lift.signAt c.x₀ x) c.sign fun x hx ↦ by
              obtain ⟨y, hy, hyx⟩ := hsupp hx
              rw [← hyx]
              exact c.hsign y (Metric.closedBall_subset_closedBall hr.le hy)) z
        rw [heq] at hli
        have hne : (c.sign : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or c.sign with h | h <;> simp [h]
        exact (integrable_const_mul_iff (show IsUnit (c.sign : ℝ) from hne.isUnit) _).1 hli)
  have ho_eq : integralTopForm o ψ = integralTopForm (Manifold.Orientation.mk c.lift) ψ :=
    congrArg (fun o' ↦ integralTopForm o' ψ) c.hlift.symm
  rw [ho_eq, integralTopForm_eq_chartIntegral c.lift ψ hint c.x₀ hsrc,
    c.lift.chartIntegral_eq_const_mul_unsigned ψ c.bE c.x₀ c.sign (fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hsupp hx
      rw [← hyx]
      exact c.hsign y (Metric.closedBall_subset_closedBall hr.le hy)),
    c.hmodel, _root_.Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul,
    ← integral_const_mul]
  rw [← (c.measurePreserving_eCoord).integral_comp'
    (f := (eCoord c.bE).toHomeomorph.toMeasurableEquiv)
    (g := fun y ↦ ∑ s : FormIdx m k,
      c.formInBall α.val y s * c.weightMat k y (c.formInBall β.val y) s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change _ = ∑ s : FormIdx m k,
    c.formInBall α.val (eCoord c.bE z) s *
      c.weightMat k (eCoord c.bE z) (c.formInBall β.val (eCoord c.bE z)) s
  set y : CoordinateSpace m := eCoord c.bE z
  have hz : c.toModel y = z := ContinuousLinearEquiv.symm_apply_apply (eCoord c.bE) z
  by_cases hy : y ∈ Metric.closedBall c.center c.R
  · have htgt : z ∈ (extChartAt I c.x₀).target := hz ▸ c.toModel_mem_target hy
    simp only [RoughForm.signedInChartAt_apply, htgt, ↓reduceDIte, Units.val_one, Int.cast_one,
      one_mul]
    rw [c.dot_weightMat k hy, c.formInBall_eq_fiberEquiv _ hy, c.formInBall_eq_fiberEquiv _ hy,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      volDensity, signVal, hz]
    have hin : ψ.inChartAt c.x₀ z c.bE =
        alternatingFormInner (TangentSpace I (c.toManifold y)) k
          (α.val (c.toManifold y)) (β.val (c.toManifold y)) *
          (riemannianVolumeForm o).inChartAt c.x₀ z c.bE := by
      rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
      simp only [ψ, toManifold]
      rw [hz]
      rfl
    rw [hin]
    ring
  · have hw0 : c.weightMat k y = 0 := by
      classical
      simp only [weightMat, hy, ↓reduceDIte]
    simp only [hw0, zero_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    by_cases htgt : z ∈ (extChartAt I c.x₀).target
    · have hnot : (extChartAt I c.x₀).symm z ∉
          _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ := by
        intro hmem
        obtain ⟨y', hy', heq⟩ := hsupp hmem
        have hy'R : y' ∈ Metric.closedBall c.center c.R :=
          Metric.closedBall_subset_closedBall hr.le hy'
        have : y' = y := by
          calc y' = c.toCoord (c.toManifold y') := (c.toCoord_toManifold hy'R).symm
            _ = c.toCoord ((extChartAt I c.x₀).symm z) := congrArg c.toCoord heq
            _ = y := by rw [toCoord, (extChartAt I c.x₀).right_inv htgt]
        exact hy (this ▸ hy'R)
      have hψ0 : ψ ((extChartAt I c.x₀).symm z) = 0 := by
        by_contra hne
        exact hnot (_root_.subset_tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ψ hne)
      simp only [RoughForm.signedInChartAt_apply, htgt, ↓reduceDIte, RoughForm.inChartAt_apply,
        hψ0, FunLike.coe_zero, Pi.zero_apply, mul_zero]
    · simp only [RoughForm.signedInChartAt_apply, htgt, ↓reduceDIte, mul_zero]

end SmoothMetric

end MetricWeight

end HodgeChart

end PaperLib
