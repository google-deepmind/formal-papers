/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Families
public import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Localization
public import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
public import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Local Elliptic Regularity on Riemannian Manifolds

Provides reusable Euclidean chart-coordinate helpers, coordinate measure-change formulas for
`riemannianVolume`, divergence-form coordinate formulas for `laplaceBeltrami`, and interior `C^∞`
elliptic regularity for locally weak divergence-form solutions of `-Δ u + c u = f` on smooth
boundaryless Riemannian manifolds, without compactness assumptions on the ambient manifold.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.RiemannianGeometry.hkCoordModelEquiv`, `PaperLib.RiemannianGeometry.hkCoordToEuc`,
  `PaperLib.RiemannianGeometry.hkCoordFromEuc`, `PaperLib.RiemannianGeometry.hkCoordTarget`,
  `PaperLib.RiemannianGeometry.hkChartMetricInv`, `PaperLib.RiemannianGeometry.hkChartDensityCoord`,
  `PaperLib.RiemannianGeometry.hkChartDivMatrix`: Euclidean chart coordinates and divergence-form
  metric coefficients.
- `PaperLib.RiemannianGeometry.exists_uniformlyEllipticOn_hkChartDivMatrix`: uniform ellipticity of
  `hkChartDivMatrix` on compact subsets of the chart target.
- `PaperLib.RiemannianGeometry.hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient`:
  divergence-form coordinate formula for `laplaceBeltrami`.
- `PaperLib.RiemannianGeometry.isOpen_hkCoordFromEuc_image`,
  `PaperLib.RiemannianGeometry.setIntegral_riemannianVolume_eq_hkCoord`: open-image and
  change-of-variables formulas in Euclidean chart coordinates.
- `PaperLib.RiemannianGeometry.exists_contMDiffOn_top_of_local_weak_laplace_eq`: interior `C^∞`
  regularity and pointwise classical equation `-Δ g + c g = f` for locally weak solutions.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Euclidean chart coordinates and divergence-form coefficients -/

private lemma natCast_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.2 le_top

section CoordMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Linear topological equivalence identifying the model space `E` with
`EuclideanSpace ℝ (Fin (n + 1))` by mapping `Module.finBasis ℝ E` to the standard basis. -/
def hkCoordModelEquiv (hdim : Module.finrank ℝ E = n + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).toContinuousLinearEquiv

theorem hkCoordModelEquiv_finBasis (hdim : Module.finrank ℝ E = n + 1) (i : Fin (n + 1)) :
    hkCoordModelEquiv hdim (Module.finBasis ℝ E ((finCongr hdim).symm i)) =
      EuclideanSpace.single i 1 := by
  have hre : Module.finBasis ℝ E ((finCongr hdim).symm i) =
      ((Module.finBasis ℝ E).reindex (finCongr hdim)) i := by
    simp [Module.Basis.reindex_apply]
  ext j
  rw [hre]
  change (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun
      (((Module.finBasis ℝ E).reindex (finCongr hdim)) i)) j =
    (EuclideanSpace.single i (1 : ℝ)) j
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
    PiLp.single_apply]

@[simp]
theorem hkCoordModelEquiv_symm_single (hdim : Module.finrank ℝ E = n + 1) (i : Fin (n + 1)) :
    (hkCoordModelEquiv hdim).symm (EuclideanSpace.single i 1) =
      Module.finBasis ℝ E ((finCongr hdim).symm i) := by
  apply (hkCoordModelEquiv hdim).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hkCoordModelEquiv_finBasis]

variable (I) in
/-- Forward Euclidean coordinate map on the chart at `α`. -/
def hkCoordToEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    M → EuclideanSpace ℝ (Fin (n + 1)) :=
  hkCoordModelEquiv hdim ∘ extChartAt I α

theorem hkCoordToEuc_def (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    hkCoordToEuc I hdim α = hkCoordModelEquiv hdim ∘ extChartAt I α := by
  rw [hkCoordToEuc]

@[simp]
theorem hkCoordToEuc_apply (hdim : Module.finrank ℝ E = n + 1) (α y : M) :
    hkCoordToEuc I hdim α y = hkCoordModelEquiv hdim (extChartAt I α y) := by
  rw [hkCoordToEuc]; rfl

variable (I) in
/-- Inverse Euclidean coordinate map from `EuclideanSpace ℝ (Fin (n + 1))` into the chart
at `α`. -/
def hkCoordFromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    EuclideanSpace ℝ (Fin (n + 1)) → M :=
  (extChartAt I α).symm ∘ (hkCoordModelEquiv hdim).symm

theorem hkCoordFromEuc_def (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    hkCoordFromEuc I hdim α = (extChartAt I α).symm ∘ (hkCoordModelEquiv hdim).symm := by
  rw [hkCoordFromEuc]

@[simp]
theorem hkCoordFromEuc_apply (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    hkCoordFromEuc I hdim α z = (extChartAt I α).symm ((hkCoordModelEquiv hdim).symm z) := by
  rw [hkCoordFromEuc]; rfl

variable (I) in
/-- Open target domain in `EuclideanSpace ℝ (Fin (n + 1))` of the chart at `α`. -/
def hkCoordTarget (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (hkCoordModelEquiv hdim).symm ⁻¹' (extChartAt I α).target

@[simp]
theorem mem_hkCoordTarget_iff (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    z ∈ hkCoordTarget I hdim α ↔ (hkCoordModelEquiv hdim).symm z ∈ (extChartAt I α).target := by
  rw [hkCoordTarget]; rfl

theorem isOpen_hkCoordTarget [I.Boundaryless] (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    IsOpen (hkCoordTarget I hdim α) :=
  (isOpen_extChartAt_target (I := I) α).preimage (hkCoordModelEquiv hdim).symm.continuous

theorem hkCoordToEuc_mem_hkCoordTarget (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    hkCoordToEuc I hdim α y ∈ hkCoordTarget I hdim α := by
  rw [mem_hkCoordTarget_iff, hkCoordToEuc_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).map_source (by rwa [extChartAt_source])

theorem hkCoordFromEuc_mem_chart_source (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ hkCoordTarget I hdim α) :
    hkCoordFromEuc I hdim α z ∈ (chartAt H α).source := by
  have hmem := (extChartAt I α).map_target hz
  rwa [extChartAt_source] at hmem

theorem hkCoordFromEuc_hkCoordToEuc (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    hkCoordFromEuc I hdim α (hkCoordToEuc I hdim α y) = y := by
  rw [hkCoordFromEuc_apply, hkCoordToEuc_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).left_inv (by rwa [extChartAt_source])

theorem hkCoordToEuc_hkCoordFromEuc (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ hkCoordTarget I hdim α) :
    hkCoordToEuc I hdim α (hkCoordFromEuc I hdim α z) = z := by
  rw [hkCoordToEuc_apply, hkCoordFromEuc_apply, (extChartAt I α).right_inv hz,
    ContinuousLinearEquiv.apply_symm_apply]

theorem contMDiffOn_hkCoordToEuc [IsManifold I ∞ M] (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (hkCoordToEuc I hdim α) (chartAt H α).source :=
  (hkCoordModelEquiv hdim).contDiff.contMDiff.comp_contMDiffOn
    (by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := α))

theorem contMDiffOn_hkCoordFromEuc [IsManifold I ∞ M] (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (hkCoordFromEuc I hdim α) (hkCoordTarget I hdim α) :=
  (contMDiffOn_extChartAt_symm (I := I) α).comp
    (hkCoordModelEquiv hdim).symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)

end CoordMaps

section ChartCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {n : ℕ}

variable (I) in
/-- The reindexed inverse metric matrix in Euclidean chart coordinates at `α`. -/
def hkChartMetricInv (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (chartInvGramMatrix (I := I) α (hkCoordFromEuc I hdim α z)).submatrix
    (finCongr hdim).symm (finCongr hdim).symm

@[simp]
theorem hkChartMetricInv_apply (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    hkChartMetricInv I hdim α z i j =
      chartInvGramMatrix (I := I) α (hkCoordFromEuc I hdim α z)
        ((finCongr hdim).symm i) ((finCongr hdim).symm j) := by
  rw [hkChartMetricInv]; rfl

variable (I) in
/-- The chart volume density read in Euclidean chart coordinates at `α`. -/
def hkChartDensityCoord (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartVolumeDensity (I := I) α (hkCoordFromEuc I hdim α z)

@[simp]
theorem hkChartDensityCoord_apply (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    hkChartDensityCoord I hdim α z =
      chartVolumeDensity (I := I) α (hkCoordFromEuc I hdim α z) := by
  rw [hkChartDensityCoord]

variable (I) in
/-- The divergence-form elliptic coefficient matrix `a(z) = ρ(z) G(z)⁻¹` in coordinates. -/
def hkChartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  hkChartDensityCoord I hdim α z • hkChartMetricInv I hdim α z

@[simp]
theorem hkChartDivMatrix_apply (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    hkChartDivMatrix I hdim α z i j =
      hkChartDensityCoord I hdim α z * hkChartMetricInv I hdim α z i j := by
  rw [hkChartDivMatrix]; rfl

theorem hkChartDensityCoord_pos (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ hkCoordTarget I hdim α) :
    0 < hkChartDensityCoord I hdim α z :=
  chartVolumeDensity_pos (I := I) α (by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      hkCoordFromEuc_mem_chart_source hdim hz)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem contDiffOn_hkChartMetricInv_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ hkChartMetricInv I hdim α z i j) (hkCoordTarget I hdim α) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) α
    ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hinv.comp (contMDiffOn_hkCoordFromEuc hdim α) fun z hz ↦
    show hkCoordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        hkCoordFromEuc_mem_chart_source hdim hz

theorem contDiffOn_hkChartDensityCoord (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContDiffOn ℝ ∞ (hkChartDensityCoord I hdim α) (hkCoordTarget I hdim α) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hρ := contMDiffOn_chartVolumeDensity (I := I) (n := ∞) α
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hρ.comp (contMDiffOn_hkCoordFromEuc hdim α) fun z hz ↦
    show hkCoordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        hkCoordFromEuc_mem_chart_source hdim hz

theorem contDiffOn_hkChartDivMatrix_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ hkChartDivMatrix I hdim α z i j) (hkCoordTarget I hdim α) :=
  (contDiffOn_hkChartDensityCoord hdim α).mul (contDiffOn_hkChartMetricInv_entry hdim α i j)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma posDef_hkChartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ hkCoordTarget I hdim α) :
    (hkChartDivMatrix I hdim α z).PosDef := by
  have hbase : hkCoordFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      hkCoordFromEuc_mem_chart_source hdim hz
  have hGinv : (chartInvGramMatrix (I := I) α (hkCoordFromEuc I hdim α z)).PosDef := by
    rw [chartInvGramMatrix_def]
    exact (posDef_chartGramMatrix (I := I) α hbase).inv
  have hsub : (hkChartMetricInv I hdim α z).PosDef := by
    have hsymm : (hkChartMetricInv I hdim α z)ᴴ = hkChartMetricInv I hdim α z := by
      ext i j
      have h := congrFun (congrFun hGinv.isHermitian.eq ((finCongr hdim).symm i))
        ((finCongr hdim).symm j)
      simpa [Matrix.conjTranspose_apply, hkChartMetricInv] using h
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
    set y : Fin (Module.finrank ℝ E) → ℝ := x ∘ (finCongr hdim)
    have hy : y ≠ 0 := by
      intro h0; apply hx; funext i
      have := congrFun h0 ((finCongr hdim).symm i)
      simpa [y] using this
    have heq : star x ⬝ᵥ (hkChartMetricInv I hdim α z *ᵥ x) =
        star y ⬝ᵥ (chartInvGramMatrix (I := I) α (hkCoordFromEuc I hdim α z) *ᵥ y) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, hkChartMetricInv, Matrix.submatrix_apply]
      rw [← (finCongr hdim).symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [y, Function.comp_apply, Equiv.apply_symm_apply]
      congr 1
      rw [← (finCongr hdim).symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.apply_symm_apply]
    rw [heq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hGinv).2 hy
  exact hsub.smul (hkChartDensityCoord_pos hdim α hz)

/-- Uniform ellipticity of `hkChartDivMatrix` on any compact subset of `hkCoordTarget`. -/
theorem exists_uniformlyEllipticOn_hkChartDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ hkCoordTarget I hdim α) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (hkChartDivMatrix I hdim α) lam Lam := by
  by_cases hKne : K.Nonempty
  · set a := hkChartDivMatrix I hdim α
    have hcont : ∀ i j, ContinuousOn (fun z ↦ a z i j) K := fun i j ↦
      ((contDiffOn_hkChartDivMatrix_entry hdim α i j).mono hKsub).continuousOn
    let q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun p ↦ (WithLp.ofLp p.2) ⬝ᵥ (a p.1 *ᵥ WithLp.ofLp p.2)
    have hq_cont : ContinuousOn q (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      have heq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
        funext p; simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hcoord : ∀ k, ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦ p.2 k)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := fun k ↦
        ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn
      have ha_ij : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦ a p.1 i j)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        (hcont i j).comp continuousOn_fst (fun _ hp ↦ hp.1)
      exact (hcoord i).mul (ha_ij.mul (hcoord j))
    have hcomp : IsCompact (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      hK.prod (isCompact_sphere 0 1)
    have hne : (K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).Nonempty :=
      hKne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
    obtain ⟨⟨z₀, ξ₀⟩, hmem₀, hmin⟩ := hcomp.exists_isMinOn hne hq_cont
    set lam : ℝ := q (z₀, ξ₀)
    have hlam_pos : 0 < lam := by
      have hξ₀_ne : (WithLp.ofLp ξ₀ : Fin (n + 1) → ℝ) ≠ 0 := by
        intro h0
        have hnorm : ‖ξ₀‖ = 1 := by simpa using hmem₀.2
        have hξ0 : ξ₀ = 0 := WithLp.ofLp_injective 2 h0
        rw [hξ0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (posDef_hkChartDivMatrix hdim α (hKsub hmem₀.1))).2 hξ₀_ne
      simpa only [lam, q, star_trivial] using hpd
    have hsum_cont : ContinuousOn (fun z ↦ ∑ i, ∑ j, |a z i j|) K :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (hcont i j).abs
    obtain ⟨z₁, -, hmax⟩ := hK.exists_isMaxOn hKne hsum_cont
    set Lam : ℝ := max lam (∑ i, ∑ j, |a z₁ i j|)
    refine ⟨lam, Lam, uniformlyEllipticOn_iff.mpr ⟨hlam_pos, le_max_left _ _,
      fun z hz ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
    · by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        set u : EuclideanSpace ℝ (Fin (n + 1)) := ‖ξ‖⁻¹ • ξ
        have hu_mem : u ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hlam_le : lam ≤ q (z, u) := hmin ⟨hz, hu_mem⟩
        have hscale : q (z, ξ) = ‖ξ‖ ^ 2 * q (z, u) := by
          have hξu : ξ = ‖ξ‖ • u := by
            dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
          dsimp only [q]; conv_lhs => rw [hξu]
          rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul]; ring
        rw [Matrix.toQuadraticForm'_apply]
        change lam * ‖ξ‖ ^ 2 ≤ q (z, ξ)
        rw [hscale]
        nlinarith [sq_nonneg ‖ξ‖]
    · have hnorm_le : ‖matrixBilinearForm (a z)‖ ≤ Lam :=
        (norm_matrixBilinearForm_le_sum_abs (a z)).trans ((hmax hz).trans (le_max_right _ _))
      have h1 := (matrixBilinearForm (a z)).le_opNorm₂ η ξ
      rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h1
      calc |η ⬝ᵥ (a z *ᵥ ξ)| ≤ ‖matrixBilinearForm (a z)‖ * ‖η‖ * ‖ξ‖ := h1
        _ ≤ Lam * ‖η‖ * ‖ξ‖ := by gcongr
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, 1, uniformlyEllipticOn_iff.mpr ⟨zero_lt_one, le_rfl, fun _ h ↦ h.elim⟩⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_chartLocalFrame_hkCoordFromEuc [I.Boundaryless]
    (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (i : Fin (n + 1)) :
    mvfderiv I f y (chartLocalFrame (I := I) α ((finCongr hdim).symm i) y) =
      fderiv ℝ (f ∘ hkCoordFromEuc I hdim α) (hkCoordToEuc I hdim α y)
        (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [chartLocalFrame_def,
    (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin α hy f,
    I.range_eq_univ, fderivWithin_univ]
  have hsymm_eq : (hkCoordModelEquiv hdim).symm (hkCoordToEuc I hdim α y) = extChartAt I α y := by
    rw [hkCoordToEuc_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hdiff_ext : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      ((hkCoordModelEquiv hdim).symm (hkCoordToEuc I hdim α y)) := by
    rw [hsymm_eq]
    have hmem : extChartAt I α y ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by rwa [extChartAt_source])
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hmem
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hy' : (extChartAt I α).symm (extChartAt I α y) = y :=
      (extChartAt I α).left_inv (by rwa [extChartAt_source])
    exact mdifferentiableAt_iff_differentiableAt.mp ((hy'.symm ▸ hf).comp _ hsymm)
  have hcomp := (hdiff_ext.hasFDerivAt.comp (hkCoordToEuc I hdim α y)
    (hkCoordModelEquiv hdim).symm.hasFDerivAt).fderiv
  rw [hsymm_eq] at hcomp
  have hfun : (f ∘ (extChartAt I α).symm) ∘ (hkCoordModelEquiv hdim).symm =
      f ∘ hkCoordFromEuc I hdim α := by
    ext z; simp [hkCoordFromEuc_apply]
  rw [hfun] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    hkCoordModelEquiv_symm_single]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma localFrameCoeff_mgradient_hk (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j, chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp := (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I f y)).1
  conv_lhs => rw [← hexp]
  rw [map_sum]
  have hcoeff : ∀ j,
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) •
          chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) else 0 := fun j ↦ by
    rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]; exact mul_one _
    · simp only [hkj, ↓reduceIte]; exact mul_zero _
  simp_rw [hcoeff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, chartDualFrame_apply,
    sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

private lemma matrixBilinearForm_basisFun_gradient_hk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (w : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (EuclideanSpace.basisFun ι ℝ i) (∇ u w) =
      ∑ j, A i j * fderiv ℝ u w (EuclideanSpace.single j 1) := by
  have hcoord : ∀ j, (∇ u w) j = fderiv ℝ u w (EuclideanSpace.single j 1) := fun j ↦ by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i * _ = _
    simp only [PiLp.single_apply, ite_true, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord j]
  · intro k _ hki
    have h0 : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by simp [hki]
    change (EuclideanSpace.single i (1 : ℝ)) k * _ = 0
    rw [h0, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Divergence-form coordinate formula for `laplaceBeltrami`.**
At any point `y` of the chart at `α` where `f` is `C²`, `ρ(y) * Δ f(y)` equals
`divMatrixGradient (hkChartDivMatrix α) (f ∘ hkCoordFromEuc α) (hkCoordToEuc α y)`. -/
theorem hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient [I.Boundaryless]
    (hdim : Module.finrank ℝ E = n + 1) (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    chartVolumeDensity (I := I) α y * laplaceBeltrami I f y =
      divMatrixGradient (hkChartDivMatrix I hdim α) (f ∘ hkCoordFromEuc I hdim α)
        (hkCoordToEuc I hdim α y) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun x ↦ TotalSpace.mk' E x (mgradient I f x)) y :=
    contMDiffAt_mgradient (I := I) (f := f) (x := y) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) y := hgrad_c1.mdifferentiableAt one_ne_zero
  rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base hgrad_mdiff,
    divMatrixGradient_def, ← (finCongr hdim).symm.sum_comp]
  have hf_ev : ∀ᶠ x in 𝓝 y, ContMDiffAt I 𝓘(ℝ) 2 f x := by
    obtain ⟨V, hV_nhds, hV_cd⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
    obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.1 hV_nhds
    exact Filter.eventually_of_mem (hW_open.mem_nhds hyW) fun x hx ↦
      (hV_cd.mono hW_sub).contMDiffAt (hW_open.mem_nhds hx)
  have hsrc_ev : ∀ᶠ x in 𝓝 y, x ∈ (chartAt H α).source :=
    (chartAt H α).open_source.mem_nhds hy
  have hzu : hkCoordToEuc I hdim α y ∈ hkCoordTarget I hdim α :=
    hkCoordToEuc_mem_hkCoordTarget hdim hy
  have hu_c2 : ContDiffAt ℝ 2 (f ∘ hkCoordFromEuc I hdim α) (hkCoordToEuc I hdim α y) := by
    have hf' : ContMDiffAt I 𝓘(ℝ) 2 f (hkCoordFromEuc I hdim α (hkCoordToEuc I hdim α y)) := by
      rwa [hkCoordFromEuc_hkCoordToEuc hdim hy]
    exact contMDiffAt_iff_contDiffAt.mp <| hf'.comp _
      (((contMDiffOn_hkCoordFromEuc hdim α).of_le (by simp)).contMDiffAt
        ((isOpen_hkCoordTarget hdim α).mem_nhds hzu))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set φ_i : M → ℝ := fun x ↦
    chartVolumeDensity (I := I) α x *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E)
        ((finCongr hdim).symm i) x (mgradient I f x)
  set ψ_i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦
    matrixBilinearForm (hkChartDivMatrix I hdim α w)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (∇ (f ∘ hkCoordFromEuc I hdim α) w)
  have hψ_eq_ev : φ_i =ᶠ[𝓝 y] ψ_i ∘ hkCoordToEuc I hdim α := by
    filter_upwards [hf_ev, hsrc_ev] with x hfx hx
    dsimp only [φ_i, ψ_i, Function.comp_apply]
    rw [localFrameCoeff_mgradient_hk α hx, ← (finCongr hdim).symm.sum_comp, Finset.mul_sum,
      matrixBilinearForm_basisFun_gradient_hk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mvfderiv_chartLocalFrame_hkCoordFromEuc hdim α hx (hfx.mdifferentiableAt two_ne_zero) j]
    simp only [hkChartDivMatrix_apply, hkChartDensityCoord_apply, hkChartMetricInv_apply,
      hkCoordFromEuc_hkCoordToEuc hdim hx]
    ring
  have hψ_diff : DifferentiableAt ℝ ψ_i (hkCoordToEuc I hdim α y) := by
    have hψ_exp : ψ_i = fun w ↦ ∑ j, hkChartDivMatrix I hdim α w i j *
        fderiv ℝ (f ∘ hkCoordFromEuc I hdim α) w (EuclideanSpace.single j 1) :=
      funext fun w ↦ matrixBilinearForm_basisFun_gradient_hk _ _ i w
    rw [hψ_exp]
    have hdu : DifferentiableAt ℝ (fderiv ℝ (f ∘ hkCoordFromEuc I hdim α))
        (hkCoordToEuc I hdim α y) :=
      (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have ha_diff : DifferentiableAt ℝ (fun w ↦ hkChartDivMatrix I hdim α w i j)
        (hkCoordToEuc I hdim α y) :=
      ((contDiffOn_hkChartDivMatrix_entry hdim α i j).contDiffAt
        ((isOpen_hkCoordTarget hdim α).mem_nhds hzu)).differentiableAt (by simp)
    exact ha_diff.mul (hdu.clm_apply (differentiableAt_const _))
  have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) ψ_i
      (hkCoordToEuc I hdim α y) := hψ_diff.mdifferentiableAt
  have hψ_comp_mdiff : MDifferentiableAt I 𝓘(ℝ) (ψ_i ∘ hkCoordToEuc I hdim α) y :=
    hψ_mdiff.comp y
      (((contMDiffOn_hkCoordToEuc hdim α).contMDiffAt
        ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [hψ_eq_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_hkCoordFromEuc hdim α hy hψ_comp_mdiff i,
    EuclideanSpace.basisFun_apply, hψ_diff.lineDeriv_eq_fderiv]
  have hcomp_ev :
      (ψ_i ∘ hkCoordToEuc I hdim α) ∘ hkCoordFromEuc I hdim α =ᶠ[𝓝 (hkCoordToEuc I hdim α y)]
        ψ_i := by
    filter_upwards [(isOpen_hkCoordTarget hdim α).mem_nhds hzu] with w hw
    simp only [Function.comp_apply, hkCoordToEuc_hkCoordFromEuc hdim hw]
  rw [hcomp_ev.fderiv_eq]

end ChartCoordinates

/-! ### Section 2: Coordinate measure change and variable-coefficient divergence IBP -/

section MeasureAndIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma map_volume_hkCoordModelEquiv_symm {n : ℕ} [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = n + 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map (hkCoordModelEquiv hdim).symm =
      (Module.finBasis ℝ E).addHaar := by
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map (hkCoordModelEquiv hdim).symm =
      ((Module.finBasis ℝ E).reindex (finCongr hdim)).addHaar := by
    rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).addHaar_eq_volume,
      Module.Basis.map_addHaar _ (hkCoordModelEquiv hdim).symm]
    congr 1
    ext i
    simp [EuclideanSpace.basisFun_apply]
  rw [h1, Module.Basis.addHaar_reindex]

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hkCoordFromEuc_image_eq_source_inter {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (p : M) {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : s ⊆ hkCoordTarget I hdim p) :
    hkCoordFromEuc I hdim p '' s =
      (extChartAt I p).source ∩ extChartAt I p ⁻¹' ((hkCoordModelEquiv hdim).symm '' s) := by
  ext x
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    have ht : (hkCoordModelEquiv hdim).symm ξ ∈ (extChartAt I p).target := hs hξ
    refine ⟨(extChartAt I p).map_target ht, ?_⟩
    rw [mem_preimage, hkCoordFromEuc_apply, (extChartAt I p).right_inv ht]
    exact ⟨ξ, hξ, rfl⟩
  · rintro ⟨hxsrc, ξ, hξ, hξeq⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [hkCoordFromEuc_apply, hξeq, (extChartAt I p).left_inv hxsrc]

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The image of an open subset of `hkCoordTarget` under `hkCoordFromEuc` is open in `M`. -/
theorem isOpen_hkCoordFromEuc_image {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (p : M) {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs_open : IsOpen s)
    (hs : s ⊆ hkCoordTarget I hdim p) :
    IsOpen (hkCoordFromEuc I hdim p '' s) := by
  rw [hkCoordFromEuc_image_eq_source_inter hdim p hs]
  exact isOpen_extChartAt_preimage' p
    ((hkCoordModelEquiv hdim).symm.toHomeomorph.isOpenMap _ hs_open)

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Change-of-variables formula for `riemannianVolume` on the image of an open Euclidean chart
subset `B ⊆ hkCoordTarget I hdim p`. -/
theorem setIntegral_riemannianVolume_eq_hkCoord {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : (B : Set _) ⊆ hkCoordTarget I hdim p) (g : M → ℝ) :
    ∫ x in hkCoordFromEuc I hdim p '' (B : Set _), g x ∂riemannianVolume I M =
      ∫ ξ in B, hkChartDensityCoord I hdim p ξ * g (hkCoordFromEuc I hdim p ξ) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (hkCoordModelEquiv hdim).symm '' (B : Set _)
  have hU_open : IsOpen U := (hkCoordModelEquiv hdim).symm.toHomeomorph.isOpenMap _ B.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hB hξ
  have hV_eq := hkCoordFromEuc_image_eq_source_inter (I := I) hdim p hB
  set V : Set M := hkCoordFromEuc I hdim p '' (B : Set _)
  have hV_open : IsOpen V := isOpen_hkCoordFromEuc_image (I := I) hdim p B.isOpen hB
  have hV_sub : V ⊆ (chartAt H p).source := by
    rw [← extChartAt_source (I := I), hV_eq]; exact inter_subset_left
  have hV_img : extChartAt I p '' V = U := by
    rw [hV_eq, PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.2 hUt]
  rw [setIntegral_riemannianVolume_of_subset hV_sub hV_open.measurableSet, hV_img]
  have hU_pre : (hkCoordModelEquiv hdim).symm ⁻¹' U = (B : Set _) :=
    (hkCoordModelEquiv hdim).symm.injective.preimage_image _
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ E :=
    (hkCoordModelEquiv hdim).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : _ → E) = (hkCoordModelEquiv hdim).symm := rfl
  have hmeas_eq :
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict B).map e =
        (Module.finBasis ℝ E).addHaar.restrict U := by
    have h1 := (e.restrict_map
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U).symm
    rw [he, hU_pre] at h1
    rw [he, h1, map_volume_hkCoordModelEquiv_symm hdim]
  have hchg := integral_map_equiv e
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict B)
    (fun z : E ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      g ((extChartAt I p).symm z))
  rw [hmeas_eq, he] at hchg
  simpa only [smul_eq_mul, hkChartDensityCoord_apply, hkCoordFromEuc_apply] using hchg

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma setLIntegral_riemannianVolume_eq_hkCoord {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : (B : Set _) ⊆ hkCoordTarget I hdim p) (g : M → ℝ≥0∞) :
    ∫⁻ x in hkCoordFromEuc I hdim p '' (B : Set _), g x ∂riemannianVolume I M =
      ∫⁻ ξ in B, ENNReal.ofReal (hkChartDensityCoord I hdim p ξ) *
        g (hkCoordFromEuc I hdim p ξ) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  set U : Set E := (hkCoordModelEquiv hdim).symm '' (B : Set _)
  have hU_open : IsOpen U := (hkCoordModelEquiv hdim).symm.toHomeomorph.isOpenMap _ B.isOpen
  have hUt : U ⊆ (extChartAt I p).target := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hB hξ
  rw [hkCoordFromEuc_image_eq_source_inter hdim p hB,
    setLIntegral_riemannianVolume_inter_preimage p hU_open hUt]
  have hU_pre : (hkCoordModelEquiv hdim).symm ⁻¹' U = (B : Set _) :=
    (hkCoordModelEquiv hdim).symm.injective.preimage_image _
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ E :=
    (hkCoordModelEquiv hdim).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : _ → E) = (hkCoordModelEquiv hdim).symm := rfl
  have hmeas_eq :
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict B).map e =
        (Module.finBasis ℝ E).addHaar.restrict U := by
    have h1 := (e.restrict_map
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U).symm
    rw [he, hU_pre] at h1
    rw [he, h1, map_volume_hkCoordModelEquiv_symm hdim]
  have hchg := lintegral_map_equiv
    (fun z : E ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm z)) *
      g ((extChartAt I p).symm z))
    e (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict B)
  rw [hmeas_eq, he] at hchg
  simpa only [hkChartDensityCoord_apply, hkCoordFromEuc_apply] using hchg

/-- Variable-coefficient integration by parts for `divMatrixGradient` against a test function. -/
theorem integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
    {ι : Type*} [Fintype ι] {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) B)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiffOn ℝ 2 g B) (φ : 𝓓(B, ℝ)) :
    ∫ ξ, matrixBilinearForm (a ξ) (∇ (φ : EuclideanSpace ℝ ι → ℝ) ξ) (∇ g ξ) =
      -∫ ξ, φ ξ * divMatrixGradient a g ξ := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let q : ι → EuclideanSpace ℝ ι → ℝ := fun i ξ ↦ matrixBilinearForm (a ξ) (b i) (∇ g ξ)
  have hgrad_coord (j : ι) : ContDiffOn ℝ 1 (fun ξ ↦ (∇ g ξ) j) B := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ g) B := hg.fderiv_of_isOpen B.isOpen (by norm_num)
    have hcd : ContDiffOn ℝ 1 (fun ξ ↦ fderiv ℝ g ξ (EuclideanSpace.single j (1 : ℝ))) B :=
      hfd.clm_apply contDiffOn_const
    refine hcd.congr fun ξ _ ↦ ?_
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  have hq : ∀ i, ContDiffOn ℝ 1 (q i) B := fun i ↦ by
    have hfun : q i = fun ξ ↦ ∑ j, a ξ i j * (∇ g ξ) j := by
      funext ξ
      dsimp only [q]
      rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hfun]
    exact ContDiffOn.sum fun j _ ↦ (ha i j).mul (hgrad_coord j)
  have hqd : ∀ i, LocallyIntegrableOn (fun ξ ↦ lineDeriv ℝ (q i) ξ (b i)) B volume := fun i ↦
    (((hq i).continuousOn_fderiv_of_isOpen B.isOpen le_rfl).clm_apply
      continuousOn_const).congr (fun ξ hξ ↦
        ((hq i).differentiableOn one_ne_zero |>.differentiableAt
          (B.isOpen.mem_nhds hξ)).lineDeriv_eq_fderiv)
      |>.locallyIntegrableOn B.isOpen.measurableSet
  have hqweak : ∀ i, HasWeakLineDerivOn volume B (q i)
      (fun ξ ↦ lineDeriv ℝ (q i) ξ (b i)) (b i) := fun i ↦
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hq i).continuousOn.locallyIntegrableOn B.isOpen.measurableSet) (hqd i)
      (fun ξ hξ ↦ ((hq i).differentiableOn one_ne_zero |>.differentiableAt
        (B.isOpen.mem_nhds hξ)).lineDifferentiableAt.hasLineDerivAt)
  calc
    ∫ ξ, matrixBilinearForm (a ξ) (∇ (φ : EuclideanSpace ℝ ι → ℝ) ξ) (∇ g ξ)
      = ∑ i, ∫ ξ, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) ξ (b i) * q i ξ := by
      have hint : ∀ i, Integrable
          (fun ξ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) ξ (b i) * q i ξ) volume := fun i ↦ by
        simpa only [smul_eq_mul] using
          integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn φ (b i)
      rw [← integral_finsetSum _ fun i _ ↦ hint i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hφd : ∀ v, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) ξ v =
          fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) ξ v := fun v ↦
        (φ.contDiff.differentiable (by simp) ξ).lineDeriv_eq_fderiv
      simpa only [hφd, ← inner_gradient_left] using
        (sum_inner_mul_matrixBilinearForm (A := a ξ) (∇ (φ : EuclideanSpace ℝ ι → ℝ) ξ)
          (∇ g ξ)).symm
    _ = -∫ ξ, φ ξ * divMatrixGradient a g ξ := by
      simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ φ.integrable_smul (hqd i)]
      simp only [Finset.mul_sum, divMatrixGradient_def, b, q, smul_eq_mul]

private lemma energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient_var
    {ι : Type*} [Fintype ι] {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) B)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiffOn ℝ 2 g B) {u : W1p volume B 2}
    (hug : W1p.value u =ᵐ[volume.restrict B] g) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) =
      -∫ ξ in B, φ ξ * divMatrixGradient a g ξ := by
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u (hg.of_le one_le_two) hug
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc
    ∫ ξ in B, matrixBilinearForm (a ξ)
        (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) ξ) (W1p.gradient u ξ)
      = ∫ ξ in B, matrixBilinearForm (a ξ) (∇ (φ : EuclideanSpace ℝ ι → ℝ) ξ) (∇ g ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with ξ hξ hφξ
      rw [W1p.gradient_ofTestFunctionₗ, hφξ, hξ]
    _ = ∫ ξ, matrixBilinearForm (a ξ) (∇ (φ : EuclideanSpace ℝ ι → ℝ) ξ) (∇ g ξ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        rw [gradient_of_notMem_tsupport fun h ↦ hξ (φ.tsupport_subset h), map_zero, zero_apply]
    _ = -∫ ξ, φ ξ * divMatrixGradient a g ξ :=
      integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient ha hg φ
    _ = -∫ ξ in B, φ ξ * divMatrixGradient a g ξ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by simp [φ.zero_on_compl hξ]]

private lemma divMatrixGradient_eq_nondivergence_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    {z : EuclideanSpace ℝ ι} (ha : ∀ i j, DifferentiableAt ℝ (fun w ↦ a w i j) z)
    (hu : ContDiffAt ℝ 2 u z) :
    divMatrixGradient a u z =
      ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ j, (∑ i, fderiv ℝ (fun w ↦ a w i j) z (EuclideanSpace.single i 1)) *
        fderiv ℝ u z (EuclideanSpace.single j 1) := by
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [divMatrixGradient_def]
  have hterm : ∀ i,
      lineDeriv ℝ (fun w ↦ matrixBilinearForm (a w)
        (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) z (EuclideanSpace.basisFun ι ℝ i) =
      ∑ j, (fderiv ℝ (fun w ↦ a w i j) z (EuclideanSpace.single i 1) *
            fderiv ℝ u z (EuclideanSpace.single j 1) +
          a z i j * fderiv ℝ (fderiv ℝ u) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i ↦ by
    have hfun : (fun w ↦ matrixBilinearForm (a w) (EuclideanSpace.basisFun ι ℝ i) (∇ u w)) =
        fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1) :=
      funext fun w ↦ matrixBilinearForm_basisFun_gradient_hk (a w) u i w
    rw [hfun, EuclideanSpace.basisFun_apply]
    have hd_j : ∀ j,
        DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      fun j ↦ hdu_diff.clm_apply (differentiableAt_const _)
    have hd_prod : ∀ j, DifferentiableAt ℝ
        (fun w ↦ a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      fun j ↦ (ha i j).mul (hd_j j)
    have hd_sum : DifferentiableAt ℝ
        (fun w ↦ ∑ j, a w i j * fderiv ℝ u w (EuclideanSpace.single j 1)) z :=
      DifferentiableAt.fun_sum fun j _ ↦ hd_prod j
    rw [hd_sum.lineDeriv_eq_fderiv, fderiv_fun_sum fun j _ ↦ hd_prod j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (ha i j) (hd_j j), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, fderiv_clm_apply_const_apply hdu_diff]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

private lemma continuousOn_divMatrixGradient_var {ι : Type*} [Fintype ι]
    {B : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) B)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiffOn ℝ 2 g B) :
    ContinuousOn (divMatrixGradient a g) B := by
  classical
  have hfun : EqOn (divMatrixGradient a g)
      (fun ξ ↦ ∑ i, ∑ j, a ξ i j * fderiv ℝ (fderiv ℝ g) ξ
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ j, (∑ i, fderiv ℝ (fun w ↦ a w i j) ξ (EuclideanSpace.single i 1)) *
          fderiv ℝ g ξ (EuclideanSpace.single j 1)) B := fun ξ hξ ↦
    divMatrixGradient_eq_nondivergence_var
      (fun i j ↦ ((ha i j).contDiffAt (B.isOpen.mem_nhds hξ)).differentiableAt one_ne_zero)
      (hg.contDiffAt (B.isOpen.mem_nhds hξ))
  refine ContinuousOn.congr ?_ hfun
  have hdg : ContinuousOn (fderiv ℝ g) B :=
    hg.continuousOn_fderiv_of_isOpen B.isOpen (by norm_num)
  have hddg : ContinuousOn (fderiv ℝ (fderiv ℝ g)) B :=
    (hg.fderiv_of_isOpen B.isOpen (by norm_num)).continuousOn_fderiv_of_isOpen B.isOpen le_rfl
  refine (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_).add
    (continuousOn_finsetSum _ fun j _ ↦ ?_)
  · exact (ha i j).continuousOn.mul
      ((hddg.clm_apply continuousOn_const).clm_apply continuousOn_const)
  · refine (continuousOn_finsetSum _ fun i _ ↦ ?_).mul (hdg.clm_apply continuousOn_const)
    exact ((ha i j).continuousOn_fderiv_of_isOpen B.isOpen le_rfl).clm_apply continuousOn_const

private lemma divMatrixGradient_eq_neg_of_forall_energyFormH1_eq_var
    {ι : Type*} [Fintype ι] {B : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) B)
    {g f : EuclideanSpace ℝ ι → ℝ} (hg : ContDiffOn ℝ 2 g B) (hf : ContinuousOn f B)
    {u : W1p volume B 2} (hug : W1p.value u =ᵐ[volume.restrict B] g)
    (hu : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, f ξ * φ ξ) :
    ∀ ξ ∈ B, divMatrixGradient a g ξ = -f ξ := by
  have hD := continuousOn_divMatrixGradient_var ha hg
  have hDl : LocallyIntegrableOn (divMatrixGradient a g) B volume :=
    hD.locallyIntegrableOn B.isOpen.measurableSet
  have hfl : LocallyIntegrableOn f B volume := hf.locallyIntegrableOn B.isOpen.measurableSet
  have hzero : ∀ᵐ ξ ∂volume, ξ ∈ (B : Set _) → divMatrixGradient a g ξ + f ξ = 0 := by
    refine B.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hDl.add hfl)
      fun φ hφ hφc hφs ↦ ?_
    let ψ : 𝓓(B, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have he := energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient_var ha hg hug ψ
    rw [hu ψ] at he
    have hfi := ψ.integrable_smul hfl
    have hDi := ψ.integrable_smul hDl
    have hset : ∫ ξ in B, f ξ * ψ ξ = ∫ ξ, ψ ξ * f ξ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by simp [ψ.zero_on_compl hξ]]
      simp only [mul_comm]
    rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun ξ hξ ↦ by simp [ψ.zero_on_compl hξ]] at he
    have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := TestFunction.coe_mk
    simp only [hψ, smul_eq_mul] at hDi hfi he
    simp only [smul_eq_mul, mul_add]
    rw [integral_add hDi hfi]
    linarith
  have hae : (fun ξ ↦ divMatrixGradient a g ξ + f ξ) =ᵐ[volume.restrict (B : Set _)] 0 :=
    (ae_restrict_iff' B.isOpen.measurableSet).2 hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae B.isOpen (hD.add hf) continuousOn_const
  intro ξ hξ
  exact eq_neg_iff_add_eq_zero.mpr (hpoint hξ)

end MeasureAndIBP

/-! ### Section 3: Interior `C^∞` regularity for locally weak solutions -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma energyFormH1_zero_zero_of_weak_with_potential {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c_coord f_coord g_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u_W : W1p volume B 2}
    (hcoeff0 : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hc_top : MemLp c_coord ⊤ (volume.restrict (B : Set _)))
    (hf_mem : MemLp f_coord 2 (volume.restrict (B : Set _)))
    (hg_c_ae : W1p.value u_W =ᵐ[volume.restrict (B : Set _)] g_c)
    (hu_weak : ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 c_coord u_W (v : W1p volume B 2) =
        ∫ ξ in B, f_coord ξ * W1p.value (v : W1p volume B 2) ξ)
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 a 0 0 u_W (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ ξ in B, (f_coord ξ - c_coord ξ * g_c ξ) * φ ξ := by
  let v_W : W1p volume B 2 := W1p.ofTestFunctionₗ volume B 2 φ
  have hv_ae : W1p.value v_W =ᵐ[volume.restrict (B : Set _)] (φ : _ → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ
  have h1 := hu_weak ⟨v_W, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  change energyFormH1 a 0 c_coord u_W v_W = ∫ ξ in B, f_coord ξ * W1p.value v_W ξ at h1
  rw [energyFormH1_def] at h1
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hInt1 : IntegrableOn (fun ξ ↦ matrixBilinearForm (a ξ)
      (W1p.gradient v_W ξ) (W1p.gradient u_W ξ)) (B : Set _) volume := by
    have h0 := integrable_energyIntegrand_jetField hcoeff0 u_W v_W
    simpa only [IntegrableOn, energyIntegrand_apply, jetField_apply, driftForm_apply,
      massForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero] using h0
  have hInt2 : IntegrableOn (fun ξ ↦ c_coord ξ * W1p.value u_W ξ * W1p.value v_W ξ)
      (B : Set _) volume := by
    have hcu : MemLp (fun ξ ↦ c_coord ξ * W1p.value u_W ξ) 2 (volume.restrict (B : Set _)) :=
      hc_top.fun_mul (Lp.memLp (W1p.value u_W))
    exact hcu.integrable_mul (Lp.memLp (W1p.value v_W))
  have hrew : (fun ξ ↦ energyIntegrand (a ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ξ) (c_coord ξ)
      (jetField u_W ξ) (jetField v_W ξ)) =
      fun ξ ↦ matrixBilinearForm (a ξ) (W1p.gradient v_W ξ) (W1p.gradient u_W ξ) +
        c_coord ξ * W1p.value u_W ξ * W1p.value v_W ξ := by
    funext ξ
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
  rw [hrew, integral_add hInt1 hInt2] at h1
  have hInt_f : IntegrableOn (fun ξ ↦ f_coord ξ * φ ξ) (B : Set _) volume :=
    hf_mem.integrable_mul
      ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (p := 2)).restrict (B : Set _))
  have hInt_cg : IntegrableOn (fun ξ ↦ c_coord ξ * g_c ξ * φ ξ) (B : Set _) volume := by
    refine hInt2.congr_fun_ae ?_
    filter_upwards [hg_c_ae, hv_ae] with ξ h1 h2
    rw [h1, h2]
  have hEq1 : ∫ ξ in B, f_coord ξ * W1p.value v_W ξ = ∫ ξ in B, f_coord ξ * φ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with ξ hξ
    rw [hξ]
  have hEq2 : ∫ ξ in B, c_coord ξ * W1p.value u_W ξ * W1p.value v_W ξ =
      ∫ ξ in B, c_coord ξ * g_c ξ * φ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hg_c_ae, hv_ae] with ξ h1 h2
    rw [h1, h2]
  rw [hEq1, hEq2] at h1
  have hsub : ∫ ξ in B, (f_coord ξ - c_coord ξ * g_c ξ) * φ ξ =
      (∫ ξ in B, f_coord ξ * φ ξ) - ∫ ξ in B, c_coord ξ * g_c ξ * φ ξ := by
    simpa only [sub_mul] using integral_sub hInt_f hInt_cg
  rw [hsub]; linarith

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma ae_eq_riemannianVolume_of_hkCoord_ae_eq {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_target : (B : Set _) ⊆ hkCoordTarget I hdim p) {u : M → ℝ}
    {g_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hae_B : (u ∘ hkCoordFromEuc I hdim p) =ᵐ[volume.restrict (B : Set _)] g_c) :
    u =ᵐ[(riemannianVolume I M).restrict (hkCoordFromEuc I hdim p '' (B : Set _))]
      fun x ↦ g_c (hkCoordToEuc I hdim p x) := by
  set U : Set M := hkCoordFromEuc I hdim p '' (B : Set _)
  have hU_open : IsOpen U := isOpen_hkCoordFromEuc_image hdim p B.isOpen hB_target
  have hU_src : U ⊆ (chartAt H p).source := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hkCoordFromEuc_mem_chart_source hdim (hB_target hξ)
  have hnull_B : volume ({ξ | u (hkCoordFromEuc I hdim p ξ) ≠ g_c ξ} ∩ (B : Set _)) = 0 := by
    have h1 : (volume.restrict (B : Set _))
        {ξ | u (hkCoordFromEuc I hdim p ξ) ≠ g_c ξ} = 0 := by
      simpa [Filter.EventuallyEq, MeasureTheory.ae_iff] using hae_B
    rwa [Measure.restrict_apply' B.isOpen.measurableSet] at h1
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_B
  set S : Set M := U ∩ hkCoordToEuc I hdim p ⁻¹' N
  have hS_meas : MeasurableSet S := by
    have hcont_to : ContinuousOn (hkCoordToEuc I hdim p) U :=
      ((contMDiffOn_hkCoordToEuc hdim p).continuousOn).mono hU_src
    have hpre : MeasurableSet ((U.domRestrict (hkCoordToEuc I hdim p)) ⁻¹' N) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont_to).measurable hN_meas
    have himg : MeasurableSet ((Subtype.val : U → M) ''
        ((U.domRestrict (hkCoordToEuc I hdim p)) ⁻¹' N)) :=
      (MeasurableEmbedding.subtypeVal hU_open.measurableSet).measurableSet_image.mpr hpre
    have heq : (Subtype.val : U → M) '' ((U.domRestrict (hkCoordToEuc I hdim p)) ⁻¹' N) = S := by
      ext x
      simp only [mem_image, mem_preimage, Set.domRestrict_apply, mem_inter_iff, Subtype.exists,
        exists_and_right, exists_eq_right, exists_prop, S]
    rwa [heq] at himg
  have hS_zero : riemannianVolume I M S = 0 := by
    have hS_sub_U : S ⊆ U := inter_subset_left
    rw [← lintegral_indicator_one hS_meas, ← setLIntegral_eq_of_support_subset
        (s := U) (fun x hx ↦ hS_sub_U (by by_contra h; exact hx (by simp [h]))),
      setLIntegral_riemannianVolume_eq_hkCoord hdim p hB_target]
    have hzero_ae : (fun ξ ↦ ENNReal.ofReal (hkChartDensityCoord I hdim p ξ) *
        S.indicator (1 : M → ℝ≥0∞) (hkCoordFromEuc I hdim p ξ)) =ᵐ[volume.restrict (B : Set _)]
        0 := by
      have hN_ae : ∀ᵐ ξ ∂volume.restrict (B : Set _), ξ ∉ N := by
        rw [MeasureTheory.ae_iff]
        have hset : {a : EuclideanSpace ℝ (Fin (n + 1)) | ¬a ∉ N} = N := by ext a; simp
        rw [hset, Measure.restrict_apply hN_meas]
        exact measure_mono_null inter_subset_left hN_zero
      filter_upwards [hN_ae, ae_restrict_mem B.isOpen.measurableSet] with ξ hξN hξB
      have hnotS : hkCoordFromEuc I hdim p ξ ∉ S := fun hmem ↦ by
        have h2 : hkCoordToEuc I hdim p (hkCoordFromEuc I hdim p ξ) ∈ N := hmem.2
        rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξB)] at h2
        exact hξN h2
      simp only [Pi.zero_apply, indicator_of_notMem hnotS, mul_zero]
    rw [lintegral_congr_ae hzero_ae]; simp
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff, Measure.restrict_apply' hU_open.measurableSet]
  refine measure_mono_null ?_ hS_zero
  rintro x ⟨hxne, hxU⟩
  obtain ⟨ξ, hξB, rfl⟩ := hxU
  refine ⟨⟨ξ, hξB, rfl⟩, ?_⟩
  rw [mem_preimage, hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξB)]
  refine hN_sub ⟨?_, hξB⟩
  intro heq; apply hxne
  rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξB)]
  exact heq

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma laplaceBeltrami_eq_of_divMatrixGradient_eq {n : ℕ}
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_target : (B : Set _) ⊆ hkCoordTarget I hdim p) {f : M → ℝ} (c : ℝ)
    {g_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_loc_cd : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ g_c (hkCoordToEuc I hdim p x))
      (hkCoordFromEuc I hdim p '' (B : Set _)))
    (hdiv_eq : ∀ ξ ∈ B, divMatrixGradient (hkChartDivMatrix I hdim p) g_c ξ =
      -(hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ) -
        c * hkChartDensityCoord I hdim p ξ * g_c ξ)) :
    ∀ x ∈ hkCoordFromEuc I hdim p '' (B : Set _),
      -laplaceBeltrami I (fun y ↦ g_c (hkCoordToEuc I hdim p y)) x +
        c * g_c (hkCoordToEuc I hdim p x) = f x := by
  set U : Set M := hkCoordFromEuc I hdim p '' (B : Set _)
  have hU_open : IsOpen U := isOpen_hkCoordFromEuc_image hdim p B.isOpen hB_target
  set g_loc : M → ℝ := fun x ↦ g_c (hkCoordToEuc I hdim p x)
  intro x hx
  rcases hx with ⟨ξ, hξ, rfl⟩
  have hsrc : hkCoordFromEuc I hdim p ξ ∈ (chartAt H p).source :=
    hkCoordFromEuc_mem_chart_source hdim (hB_target hξ)
  have hg_at : ContMDiffAt I 𝓘(ℝ) 2 g_loc (hkCoordFromEuc I hdim p ξ) :=
    (hg_loc_cd.of_le (natCast_le_infty 2)).contMDiffAt (hU_open.mem_nhds ⟨ξ, hξ, rfl⟩)
  have hlap := hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hsrc hg_at
  rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξ)] at hlap
  have hcomp_ev : (g_loc ∘ hkCoordFromEuc I hdim p) =ᶠ[𝓝 ξ] g_c := by
    filter_upwards [B.isOpen.mem_nhds hξ] with ζ hζ
    simp only [Function.comp_apply, g_loc, hkCoordToEuc_hkCoordFromEuc hdim (hB_target hζ)]
  have hdiv_congr : divMatrixGradient (hkChartDivMatrix I hdim p)
        (g_loc ∘ hkCoordFromEuc I hdim p) ξ =
      divMatrixGradient (hkChartDivMatrix I hdim p) g_c ξ := by
    simp only [divMatrixGradient_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fun w ↦ matrixBilinearForm (hkChartDivMatrix I hdim p w)
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
        (∇ (g_loc ∘ hkCoordFromEuc I hdim p) w)) =ᶠ[𝓝 ξ]
        fun w ↦ matrixBilinearForm (hkChartDivMatrix I hdim p w)
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (∇ g_c w) := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with w hw
      rw [hw.gradient_eq]
    exact hev.lineDeriv_eq
  rw [hdiv_congr, hdiv_eq ξ hξ] at hlap
  have hgl : g_c (hkCoordToEuc I hdim p (hkCoordFromEuc I hdim p ξ)) = g_c ξ := by
    rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξ)]
  have hρ_pos : 0 < hkChartDensityCoord I hdim p ξ := hkChartDensityCoord_pos hdim p (hB_target hξ)
  rw [← hkChartDensityCoord_apply] at hlap
  rw [hgl]
  have hmul : hkChartDensityCoord I hdim p ξ *
      (-laplaceBeltrami I g_loc (hkCoordFromEuc I hdim p ξ) + c * g_c ξ) =
      hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ) := by linarith
  exact mul_left_cancel₀ hρ_pos.ne' hmul

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Interior `C^∞` regularity in chart coordinates on a single ball `B = ball ξ₀ r`. -/
private lemma exists_chart_contDiffOn_of_weak_ball {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M)) (c : ℝ) {p : M}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hcl_target : closedBall ξ₀ r ⊆ hkCoordTarget I hdim p)
    (hcl_Ω : hkCoordFromEuc I hdim p '' closedBall ξ₀ r ⊆ (Ω : Set M))
    (u_W : W1p volume (⟨ball ξ₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hu_weak : ∀ v : W1p0 volume
        (⟨ball ξ₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (hkChartDivMatrix I hdim p) 0
          (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) u_W
          (v : W1p volume (⟨ball ξ₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) =
        ∫ ξ in ball ξ₀ r,
          (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
            W1p.value (v : W1p volume
              (⟨ball ξ₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) ξ) :
    ∃ g_c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ ∞ g_c (ball ξ₀ r) ∧
      W1p.value u_W =ᵐ[volume.restrict (ball ξ₀ r)] g_c ∧
      ∀ ξ ∈ ball ξ₀ r, divMatrixGradient (hkChartDivMatrix I hdim p) g_c ξ =
        -(hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ) -
          c * hkChartDensityCoord I hdim p ξ * g_c ξ) := by
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r, isOpen_ball⟩
  have hB_target : (B : Set _) ⊆ hkCoordTarget I hdim p := ball_subset_closedBall.trans hcl_target
  have hcl_B : closure (B : Set _) ⊆ closedBall ξ₀ r := closure_ball_subset_closedBall
  have hcl_comp : IsCompact (closure (B : Set _)) :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hcl_B
  have ha_cont : ContinuousOn (hkChartDivMatrix I hdim p) (closure (B : Set _)) :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hcl_target).continuousOn).mono hcl_B
  have hρ_cont_cl : ContinuousOn (hkChartDensityCoord I hdim p) (closedBall ξ₀ r) :=
    ((contDiffOn_hkChartDensityCoord hdim p).mono hcl_target).continuousOn
  have hc_cont : ContinuousOn (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) (closure (B : Set _)) :=
    (continuousOn_const.mul hρ_cont_cl).mono hcl_B
  have hcoeff0 : MemLp (fun ξ ↦ energyIntegrand (hkChartDivMatrix I hdim p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hcl_comp ha_cont continuousOn_const continuousOn_const
  have hc_top : MemLp (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) ⊤
      (volume.restrict (B : Set _)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hc_cont hcl_comp B.isOpen.measurableSet
      subset_closure ⊤
  obtain ⟨lam, Lam, hell_cl⟩ := exists_uniformlyEllipticOn_hkChartDivMatrix hdim p
    (isCompact_closedBall ξ₀ r) hcl_target
  have hell : UniformlyEllipticOn (B : Set _) (hkChartDivMatrix I hdim p) lam Lam :=
    hell_cl.mono_set ball_subset_closedBall
  let Uc : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' (Ω : Set M)
  have hUc_open : IsOpen Uc :=
    ((contMDiffOn_hkCoordFromEuc hdim p).continuousOn).isOpen_inter_preimage
      (isOpen_hkCoordTarget hdim p) Ω.isOpen
  have hcl_Uc : closedBall ξ₀ r ⊆ Uc := fun ξ hξ ↦ ⟨hcl_target hξ, hcl_Ω ⟨ξ, hξ, rfl⟩⟩
  have hf_cd : ContDiffOn ℝ ∞
      (fun ξ ↦ hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) Uc :=
    ((contDiffOn_hkChartDensityCoord hdim p).mono inter_subset_left).mul
      (contMDiffOn_iff_contDiffOn.1 (hf.comp
        ((contMDiffOn_hkCoordFromEuc hdim p).mono inter_subset_left) (fun _ hξ ↦ hξ.2)))
  have hf_mem : MemLp (fun ξ ↦ hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) 2
      (volume.restrict (B : Set _)) :=
    (hf_cd.continuousOn.mono hcl_Uc).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall ξ₀ r) B.isOpen.measurableSet ball_subset_closedBall 2
  have hf_wkp : ∀ ξ ∈ (B : Set _), ∃ V : Opens _, ξ ∈ V ∧
      ∀ k, ∃ F : Wkp volume V 2 k,
        (Wkp.value k F : _ → ℝ) =ᵐ[volume.restrict (V : Set _)]
          fun ζ ↦ hkChartDensityCoord I hdim p ζ * f (hkCoordFromEuc I hdim p ζ) :=
    fun ξ hξ ↦ ⟨B, hξ, fun k ↦ Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hUc_open
      (hf_cd.of_le (natCast_le_infty k)) (isCompact_closedBall ξ₀ r) ball_subset_closedBall hcl_Uc⟩
  obtain ⟨g_c, hg_c_cd, hg_c_ae⟩ := hell.exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ (contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hB_target)
    contDiffOn_const
    (contDiffOn_const.mul ((contDiffOn_hkChartDensityCoord hdim p).mono hB_target))
    hf_wkp hu_weak
  have htest0 : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (hkChartDivMatrix I hdim p) 0 0 u_W (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in B, (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ) -
          c * hkChartDensityCoord I hdim p ξ * g_c ξ) * φ ξ :=
    energyFormH1_zero_zero_of_weak_with_potential hcoeff0 hc_top hf_mem hg_c_ae hu_weak
  have hdiv_eq := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq_var
    (fun i j ↦ ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hB_target).of_le
      (natCast_le_infty 1))
    (hg_c_cd.of_le (natCast_le_infty 2))
    ((hf_cd.continuousOn.mono (ball_subset_closedBall.trans hcl_Uc)).sub
      ((continuousOn_const.mul (hρ_cont_cl.mono ball_subset_closedBall)).mul hg_c_cd.continuousOn))
    hg_c_ae htest0
  exact ⟨g_c, hg_c_cd, hg_c_ae, hdiv_eq⟩

/-- Local smooth regularity and pointwise PDE on a single chart ball. -/
private lemma exists_local_smooth_rep_of_weak_ball {n : ℕ}
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = n + 1) {Ω : Opens M} {u f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M)) (c : ℝ) {p : M} {r : ℝ} (hr : 0 < r)
    (hcl_target : closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p)
    (hcl_Ω : hkCoordFromEuc I hdim p '' closedBall (hkCoordToEuc I hdim p p) r ⊆ (Ω : Set M))
    (u_W : W1p volume
      (⟨ball (hkCoordToEuc I hdim p p) r, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hu_val : W1p.value u_W =ᵐ[volume.restrict (ball (hkCoordToEuc I hdim p p) r)]
      (u ∘ hkCoordFromEuc I hdim p))
    (hu_weak : ∀ v : W1p0 volume
        (⟨ball (hkCoordToEuc I hdim p p) r, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (hkChartDivMatrix I hdim p) 0
          (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) u_W
          (v : W1p volume
            (⟨ball (hkCoordToEuc I hdim p p) r, isOpen_ball⟩ :
              Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) =
        ∫ ξ in ball (hkCoordToEuc I hdim p p) r,
          (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
            W1p.value (v : W1p volume
              (⟨ball (hkCoordToEuc I hdim p p) r, isOpen_ball⟩ :
                Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) ξ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (Ω : Set M) ∧
      ∃ g_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g_loc U ∧
        u =ᵐ[(riemannianVolume I M).restrict U] g_loc ∧
        ∀ x ∈ U, -laplaceBeltrami I g_loc x + c * g_loc x = f x := by
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball (hkCoordToEuc I hdim p p) r, isOpen_ball⟩
  have hB_target : (B : Set _) ⊆ hkCoordTarget I hdim p := ball_subset_closedBall.trans hcl_target
  have hB_Ω : hkCoordFromEuc I hdim p '' (B : Set _) ⊆ (Ω : Set M) :=
    (image_mono ball_subset_closedBall).trans hcl_Ω
  obtain ⟨g_c, hg_c_cd, hg_c_ae, hdiv_eq⟩ :=
    exists_chart_contDiffOn_of_weak_ball hdim hf c hcl_target hcl_Ω u_W hu_weak
  let U : Set M := hkCoordFromEuc I hdim p '' (B : Set _)
  have hU_open : IsOpen U := isOpen_hkCoordFromEuc_image hdim p B.isOpen hB_target
  have hpU : p ∈ U :=
    ⟨hkCoordToEuc I hdim p p, mem_ball_self hr,
      hkCoordFromEuc_hkCoordToEuc hdim (mem_chart_source H p)⟩
  let g_loc : M → ℝ := fun x ↦ g_c (hkCoordToEuc I hdim p x)
  have hmaps : MapsTo (hkCoordToEuc I hdim p) U (B : Set _) := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_target hξ)]; exact hξ
  have hU_src : U ⊆ (chartAt H p).source := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hkCoordFromEuc_mem_chart_source hdim (hB_target hξ)
  have hg_loc_cd : ContMDiffOn I 𝓘(ℝ) ∞ g_loc U :=
    (contMDiffOn_iff_contDiffOn.mpr hg_c_cd).comp ((contMDiffOn_hkCoordToEuc hdim p).mono hU_src)
      hmaps
  have hae_U : u =ᵐ[(riemannianVolume I M).restrict U] g_loc :=
    ae_eq_riemannianVolume_of_hkCoord_ae_eq hdim p hB_target (hu_val.symm.trans hg_c_ae)
  have hpde_U : ∀ x ∈ U, -laplaceBeltrami I g_loc x + c * g_loc x = f x :=
    laplaceBeltrami_eq_of_divMatrixGradient_eq hdim p hB_target c hg_loc_cd hdiv_eq
  exact ⟨U, hU_open, hpU, hB_Ω, g_loc, hg_loc_cd, hae_U, hpde_U⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Local congruence of `laplaceBeltrami` for `C²` functions agreeing on a neighborhood of `x`. -/
private lemma laplaceBeltrami_eq_of_eventuallyEq {n : ℕ}
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = n + 1)
    {g₁ g₂ : M → ℝ} {x : M} (hg₁ : ContMDiffAt I 𝓘(ℝ) 2 g₁ x)
    (hg₂ : ContMDiffAt I 𝓘(ℝ) 2 g₂ x) (hev : g₁ =ᶠ[𝓝 x] g₂) :
    laplaceBeltrami I g₁ x = laplaceBeltrami I g₂ x := by
  have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have h1 := hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim x hxsrc hg₁
  have h2 := hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim x hxsrc hg₂
  have hξx : hkCoordToEuc I hdim x x ∈ hkCoordTarget I hdim x :=
    hkCoordToEuc_mem_hkCoordTarget hdim hxsrc
  have hcomp_ev : (g₁ ∘ hkCoordFromEuc I hdim x) =ᶠ[𝓝 (hkCoordToEuc I hdim x x)]
      (g₂ ∘ hkCoordFromEuc I hdim x) := by
    have hcont_at : ContinuousAt (hkCoordFromEuc I hdim x) (hkCoordToEuc I hdim x x) :=
      ((contMDiffOn_hkCoordFromEuc hdim x).continuousOn).continuousAt
        ((isOpen_hkCoordTarget hdim x).mem_nhds hξx)
    have ht := hcont_at.tendsto
    rw [hkCoordFromEuc_hkCoordToEuc hdim hxsrc] at ht
    exact ht.eventually hev
  have hdiv_eq : divMatrixGradient (hkChartDivMatrix I hdim x) (g₁ ∘ hkCoordFromEuc I hdim x)
        (hkCoordToEuc I hdim x x) =
      divMatrixGradient (hkChartDivMatrix I hdim x) (g₂ ∘ hkCoordFromEuc I hdim x)
        (hkCoordToEuc I hdim x x) := by
    simp only [divMatrixGradient_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_g : (fun w ↦ matrixBilinearForm (hkChartDivMatrix I hdim x w)
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
        (∇ (g₁ ∘ hkCoordFromEuc I hdim x) w)) =ᶠ[𝓝 (hkCoordToEuc I hdim x x)]
        fun w ↦ matrixBilinearForm (hkChartDivMatrix I hdim x w)
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
          (∇ (g₂ ∘ hkCoordFromEuc I hdim x) w) := by
      filter_upwards [hcomp_ev.eventuallyEq_nhds] with w hw
      rw [hw.gradient_eq]
    exact hev_g.lineDeriv_eq
  rw [hdiv_eq, ← h2] at h1
  have hρ_pos : 0 < chartVolumeDensity (I := I) x x :=
    chartVolumeDensity_pos x (FiberBundle.mem_baseSet_trivializationAt' x)
  exact mul_left_cancel₀ hρ_pos.ne' h1

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On a Lindelöf manifold, a.e. equality on an open cover of `Ω` implies a.e. equality on `Ω`. -/
private lemma ae_eq_of_locally_ae_eq_lindelof {Ω : Opens M} {u g : M → ℝ}
    (U : Ω → Set M) (hU_open : ∀ p : Ω, IsOpen (U p)) (hpU : ∀ p : Ω, (p : M) ∈ U p)
    (hae : ∀ p : Ω, u =ᵐ[(riemannianVolume I M).restrict (U p)] g) :
    u =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g := by
  obtain ⟨S, hS_count, hS_cover⟩ := LindelofSpace.elim_nhds_subcover
    (fun c : M ↦ (chartAt H c).source) (fun c ↦ chart_source_mem_nhds H c)
  have hnull_U : ∀ p : Ω, riemannianVolume I M ({x | u x ≠ g x} ∩ U p) = 0 := fun p ↦ by
    have h1 : (riemannianVolume I M).restrict (U p) {x | u x ≠ g x} = 0 := by
      simpa [Filter.EventuallyEq, MeasureTheory.ae_iff] using hae p
    rwa [Measure.restrict_apply' (hU_open p).measurableSet] at h1
  have hnull_chart : ∀ c : M,
      riemannianVolume I M ({x | u x ≠ g x} ∩ ((Ω : Set M) ∩ (chartAt H c).source)) = 0 :=
    fun c ↦ by
    let W : Ω → Set E := fun p ↦ extChartAt I c '' (U p ∩ (chartAt H c).source)
    have hW_open : ∀ p : Ω, IsOpen (W p) := fun p ↦ by
      have h1 : U p ∩ (chartAt H c).source =
          (extChartAt I c).source ∩ extChartAt I c ⁻¹'
            ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U p) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, extChartAt_source]
        constructor
        · rintro ⟨hxU, hxsrc⟩
          refine ⟨hxsrc, (extChartAt I c).map_source (by rwa [extChartAt_source]), ?_⟩
          rwa [(extChartAt I c).left_inv (by rwa [extChartAt_source])]
        · rintro ⟨hxsrc, _, hxU⟩
          rw [(extChartAt I c).left_inv (by rwa [extChartAt_source])] at hxU
          exact ⟨hxU, hxsrc⟩
      have hW_eq : W p = (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U p := by
        dsimp only [W]
        rw [h1, PartialEquiv.image_source_inter_eq',
          PartialEquiv.target_inter_inv_preimage_preimage,
          inter_eq_right.2 inter_subset_left]
      rw [hW_eq]
      exact (continuousOn_extChartAt_symm c).isOpen_inter_preimage
        (isOpen_extChartAt_target c) (hU_open p)
    obtain ⟨t, ht_count, ht_eq⟩ := isOpen_iUnion_countable W hW_open
    refine measure_mono_null (t := ⋃ p ∈ t, ({x | u x ≠ g x} ∩ U p)) ?_ ?_
    · rintro x ⟨hxne, hxΩ, hxsrc⟩
      have hxW : extChartAt I c x ∈ ⋃ p : Ω, W p :=
        mem_iUnion.2 ⟨⟨x, hxΩ⟩, x, ⟨hpU ⟨x, hxΩ⟩, hxsrc⟩, rfl⟩
      rw [← ht_eq] at hxW
      obtain ⟨p, hpt, y, ⟨hyU, hysrc⟩, hyx⟩ := mem_iUnion₂.1 hxW
      have hxy : y = x := (extChartAt I c).injOn (by rwa [extChartAt_source])
        (by rwa [extChartAt_source]) hyx
      exact mem_iUnion₂.2 ⟨p, hpt, hxne, hxy ▸ hyU⟩
    · exact (measure_biUnion_null_iff ht_count).2 fun p _ ↦ hnull_U p
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
  refine measure_mono_null
    (t := ⋃ c ∈ S, ({x | u x ≠ g x} ∩ ((Ω : Set M) ∩ (chartAt H c).source)))
    ?_ ((measure_biUnion_null_iff hS_count).2 fun c _ ↦ hnull_chart c)
  rintro x ⟨hxne, hxΩ⟩
  have hxM : x ∈ ⋃ c ∈ S, (chartAt H c).source := hS_cover ▸ mem_univ x
  obtain ⟨c, hcS, hxsrc⟩ := mem_iUnion₂.1 hxM
  exact mem_iUnion₂.2 ⟨c, hcS, hxne, hxΩ, hxsrc⟩

/-- **Interior `C^∞` elliptic regularity for locally weak solutions.**
If `u : M → ℝ` satisfies `-Δ u + c u = f` weakly in Euclidean chart coordinates around every point
of an open set `Ω` with `f` smooth on `Ω`, then `u` agrees almost everywhere on `Ω` with a `C^∞`
function `g` solving `-Δ g + c g = f` pointwise on `Ω`. -/
theorem exists_contMDiffOn_top_of_local_weak_laplace_eq {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {Ω : Opens M} (u f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M)) (c : ℝ)
    (hweak : ∀ p ∈ (Ω : Set M), ∃ r > 0,
      Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p ∧
      hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ (Ω : Set M) ∧
      ∃ u_W : W1p volume
          (⟨Metric.ball (hkCoordToEuc I hdim p p) r, Metric.isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        W1p.value u_W =ᵐ[volume.restrict (Metric.ball (hkCoordToEuc I hdim p p) r)]
          (u ∘ hkCoordFromEuc I hdim p) ∧
        ∀ v : W1p0 volume
            (⟨Metric.ball (hkCoordToEuc I hdim p p) r, Metric.isOpen_ball⟩ :
              Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
          energyFormH1 (hkChartDivMatrix I hdim p) 0
              (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) u_W
              (v : W1p volume
                (⟨Metric.ball (hkCoordToEuc I hdim p p) r, Metric.isOpen_ball⟩ :
                  Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) =
            ∫ ξ in Metric.ball (hkCoordToEuc I hdim p p) r,
              (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
                W1p.value (v : W1p volume
                  (⟨Metric.ball (hkCoordToEuc I hdim p p) r, Metric.isOpen_ball⟩ :
                    Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) ξ) :
    ∃ g : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ g (Ω : Set M) ∧
      u =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g ∧
      ∀ x ∈ (Ω : Set M), -laplaceBeltrami I g x + c * g x = f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  classical
  have hloc : ∀ p : Ω, ∃ U : Set M, IsOpen U ∧ (p : M) ∈ U ∧ U ⊆ (Ω : Set M) ∧
      ∃ g_loc : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g_loc U ∧
        u =ᵐ[(riemannianVolume I M).restrict U] g_loc ∧
        ∀ x ∈ U, -laplaceBeltrami I g_loc x + c * g_loc x = f x := fun p ↦ by
    obtain ⟨r, hr, hcl_target, hcl_Ω, u_W, hu_val, hu_weak⟩ := hweak p.val p.property
    exact exists_local_smooth_rep_of_weak_ball hdim hf c hr hcl_target hcl_Ω u_W hu_val hu_weak
  choose U hU_open hpU hUΩ floc hfloc_cd hfloc_ae hfloc_pde using hloc
  have hoverlap : ∀ p q : Ω, ∀ x ∈ U p ∩ U q, floc p x = floc q x := by
    intro p q x hx
    have h1 : u =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfloc_ae p)
    have h2 : u =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] floc q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfloc_ae q)
    exact Measure.eqOn_open_of_ae_eq (h1.symm.trans h2) ((hU_open p).inter (hU_open q))
      ((hfloc_cd p).continuousOn.mono inter_subset_left)
      ((hfloc_cd q).continuousOn.mono inter_subset_right) hx
  set g : M → ℝ := fun x ↦ if hx : x ∈ (Ω : Set M) then floc ⟨x, hx⟩ x else 0
  have hg_eqOn : ∀ p : Ω, EqOn g (floc p) (U p) := fun p x hx ↦ by
    have hxΩ : x ∈ (Ω : Set M) := hUΩ p hx
    simp only [g, hxΩ, ↓reduceDIte]
    exact hoverlap ⟨x, hxΩ⟩ p x ⟨hpU ⟨x, hxΩ⟩, hx⟩
  have hg_cd : ContMDiffOn I 𝓘(ℝ) ∞ g (Ω : Set M) := fun x hx ↦
    (((hfloc_cd ⟨x, hx⟩).congr (hg_eqOn ⟨x, hx⟩)).contMDiffAt
      ((hU_open ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩))).contMDiffWithinAt
  have hg_pde : ∀ x ∈ (Ω : Set M), -laplaceBeltrami I g x + c * g x = f x := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] floc ⟨x, hx⟩ :=
      Filter.eventuallyEq_of_mem ((hU_open ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩)) (hg_eqOn ⟨x, hx⟩)
    have hlap_eq := laplaceBeltrami_eq_of_eventuallyEq hdim
      ((hg_cd.of_le (natCast_le_infty 2)).contMDiffAt (Ω.isOpen.mem_nhds hx))
      (((hfloc_cd ⟨x, hx⟩).of_le (natCast_le_infty 2)).contMDiffAt
        ((hU_open ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩))) hev
    rw [hlap_eq, hev.eq_of_nhds]
    exact hfloc_pde ⟨x, hx⟩ x (hpU ⟨x, hx⟩)
  have hg_ae : u =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g :=
    ae_eq_of_locally_ae_eq_lindelof U hU_open hpU fun p ↦ by
      filter_upwards [hfloc_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
      exact hx.trans (hg_eqOn p hxU).symm
  exact ⟨g, hg_cd, hg_ae, hg_pde⟩

end MainTheorems

end PaperLib.RiemannianGeometry
