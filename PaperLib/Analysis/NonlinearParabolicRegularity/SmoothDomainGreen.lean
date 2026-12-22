module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Surface Measure, Gauss–Green Divergence Theorem, and Green's Identity on Smooth Domains

This module develops (under standard Lean axioms) surface integration, the Gauss–Green divergence
theorem, Green's
first identity, and the converse weak-to-classical Neumann boundary condition on any smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`).

## Main declarations

* `TauCeti.PDE.surfaceMeasure`: `(n - 1)`-dimensional normalized Euclidean Hausdorff measure
  restricted to `frontier Ω`, proved finite (`isFiniteMeasure_surfaceMeasure`) and positive on
  every boundary ball (`surfaceMeasure_ball_pos`).
* `TauCeti.PDE.divVec`: coordinate-free divergence of a vector field on `EuclideanSpace ℝ (Fin n)`,
  with coordinate expansion, product rule, Laplacian identity, affine-isometry invariance, and
  vanishing whole-space integral for compactly supported `C¹` fields.
* `TauCeti.PDE.gaussGreen_smoothDomain`: the Gauss–Green theorem
  `∫ x in Ω, divVec F x = -∫ x, ⟪F x, ∇ρ x⟫ ∂(surfaceMeasure Ω)` for every `C¹` field `F` and
  global smooth defining function `ρ` (inward unit normal `∇ρ` on `frontier Ω`).
* `TauCeti.PDE.greenFirstIdentity`, `TauCeti.PDE.greenFirstIdentity_zeroNeumann`,
  `TauCeti.PDE.neumann_eq_zero_of_greenFirstIdentity`: Green's first identity and its converse.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.PDE

private theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private theorem affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private theorem normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

private theorem continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (normalGraphEmbedding g) := by
  have h : normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

/-! ### Surface Measure on `frontier Ω` -/

section SurfaceMeasure

variable {n : ℕ}

/-- Surface measure on the boundary of `Ω ⊆ ℝⁿ`: normalized `(n - 1)`-dimensional Euclidean
Hausdorff measure restricted to `frontier Ω`. -/
def surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω)

/-- Unfolding lemma for `surfaceMeasure`. -/
theorem surfaceMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    surfaceMeasure Ω =
      (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier Ω) :=
  Measure.ext fun _ _ ↦ rfl

/-- Almost every point with respect to `surfaceMeasure Ω` lies on `frontier Ω`. -/
theorem ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ x ∂(surfaceMeasure Ω), x ∈ frontier Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

/-- Surface measure of a smooth bounded domain in `ℝⁿ` (`n ≥ 2`) is finite. -/
theorem surfaceMeasure_lt_top (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) : surfaceMeasure Ω univ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ E = n - 1 := finrank_euclideanSpace_fin
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x₀ ∈ U ∧ μHE[n - 1] (frontier Ω ∩ U) < ⊤ := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, hg_cs, -, -, -, -, -, hmem_fr, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    let U : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' normalCylinder a b
    have hU_open : IsOpen U := e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)
    have hx₀U : x₀ ∈ U :=
      ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩
    refine ⟨U, hU_open, hx₀U, ?_⟩
    have hsub : frontier Ω ∩ U ⊆
        (fun y : E ↦ e.symm (normalGraphEmbedding g y)) '' Metric.ball (0 : E) b := by
      rintro x ⟨hxfr, z, hz, rfl⟩
      have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hz).mp hxfr
      have hsnd : (WithLp.ofLp z).2 ∈ Metric.ball (0 : E) b := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (mem_normalCylinder.mp hz).2.2
      refine ⟨(WithLp.ofLp z).2, hsnd, ?_⟩
      dsimp only
      congr 1
      rw [normalGraphEmbedding_eq]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
    -- `g` is `C¹` with compact support, hence globally Lipschitz.
    obtain ⟨K, hK⟩ :=
      (hg_cs.fderiv ℝ).exists_bound_of_continuous (hg_cd.continuous_fderiv (by simp))
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hglip : LipschitzWith ⟨K, hK_nn⟩ g :=
      lipschitzWith_of_nnNorm_fderiv_le (hg_cd.differentiable (by simp)) fun y ↦ by
        exact_mod_cast hK y
    have hle : μHE[n - 1] (frontier Ω ∩ U) ≤
        μHE[n - 1] ((fun y : E ↦ e.symm (normalGraphEmbedding g y)) '' Metric.ball (0 : E) b) :=
      measure_mono hsub
    rw [← image_image, e.symm.isometry.euclideanHausdorffMeasure_image] at hle
    refine hle.trans_lt ?_
    have hlt_fin : μHE[Module.finrank ℝ E] (normalGraphEmbedding g '' Metric.ball (0 : E) b) < ⊤ :=
      (hglip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le
        (Metric.ball (0 : E) b)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
          Metric.isBounded_ball.measure_lt_top)
    simpa only [hfin] using hlt_fin
  choose U hU_open hxU hU_fin using hloc
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ U x.val x.property)
    (fun x ↦ hU_open x.val x.property) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  have hsub : frontier Ω ⊆ ⋃ x ∈ t, (frontier Ω ∩ U x.val x.property) := by
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨y, hyt, hx, hxy⟩
  rw [surfaceMeasure, Measure.restrict_apply_univ]
  exact (measure_mono hsub).trans_lt <| (measure_biUnion_finset_le t _).trans_lt <|
    ENNReal.sum_lt_top.mpr fun y _ ↦ hU_fin y.val y.property

/-- Surface measure on a smooth bounded domain in `ℝⁿ` (`n ≥ 2`) is a finite measure. -/
theorem isFiniteMeasure_surfaceMeasure (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) : IsFiniteMeasure (surfaceMeasure Ω) :=
  ⟨surfaceMeasure_lt_top hn hΩ⟩

/-- Every open ball centered at a boundary point of a smooth bounded domain (`n ≥ 2`) has strictly
positive surface measure. -/
theorem surfaceMeasure_ball_pos (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    0 < surfaceMeasure Ω (Metric.ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, -, -, -, -, hmem_fr, -⟩ :=
    exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
  have he0 : e.symm 0 = x₀ := by rw [← hex, e.symm_apply_apply]
  have hng_cont : Continuous (normalGraphEmbedding g) :=
    continuous_normalGraphEmbedding hg_cd.continuous
  have hcont : Continuous (fun y : E ↦ e.symm (normalGraphEmbedding g y)) :=
    e.symm.continuous.comp hng_cont
  have h0_eq : e.symm (normalGraphEmbedding g 0) = x₀ := by
    have hng0 : normalGraphEmbedding g (0 : E) = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
    rw [hng0, he0]
  have h0_cyl : normalGraphEmbedding g (0 : E) ∈ normalCylinder a b := by
    have hng0 : normalGraphEmbedding g (0 : E) = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
    rw [hng0]
    exact zero_mem_normalCylinder ha hb
  have hU_open : IsOpen
      ((fun y : E ↦ e.symm (normalGraphEmbedding g y)) ⁻¹' Metric.ball x₀ r ∩
        normalGraphEmbedding g ⁻¹' normalCylinder a b) :=
    (Metric.isOpen_ball.preimage hcont).inter ((isOpen_normalCylinder a b).preimage hng_cont)
  have h0_mem : (0 : E) ∈
      (fun y : E ↦ e.symm (normalGraphEmbedding g y)) ⁻¹' Metric.ball x₀ r ∩
        normalGraphEmbedding g ⁻¹' normalCylinder a b := by
    refine ⟨?_, h0_cyl⟩
    simp only [mem_preimage, Metric.mem_ball, h0_eq, dist_self]
    exact hr
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  have hsub : (fun y : E ↦ e.symm (normalGraphEmbedding g y)) '' Metric.ball (0 : E) δ ⊆
      Metric.ball x₀ r ∩ frontier Ω := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem := hδ_sub hy
    refine ⟨hmem.1, (hmem_fr _ hmem.2).mpr ?_⟩
    simp
  rw [surfaceMeasure, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  have hpos_vol : 0 < volume (Metric.ball (0 : E) δ) :=
    Metric.measure_ball_pos volume 0 hδ
  refine hpos_vol.trans_le ?_
  have hgraph_le : volume (Metric.ball (0 : E) δ) ≤
      μHE[n - 1] (normalGraphEmbedding g '' Metric.ball (0 : E) δ) := by
    have h := TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image g
      (Metric.ball (0 : E) δ)
    rwa [hfin] at h
  have hisom_eq : μHE[n - 1] (normalGraphEmbedding g '' Metric.ball (0 : E) δ) =
      μHE[n - 1] ((fun y : E ↦ e.symm (normalGraphEmbedding g y)) ''
        Metric.ball (0 : E) δ) := by
    have hcomp_img : (fun y : E ↦ e.symm (normalGraphEmbedding g y)) '' Metric.ball (0 : E) δ =
        e.symm '' (normalGraphEmbedding g '' Metric.ball (0 : E) δ) := by
      rw [image_image]
    rw [hcomp_img, e.symm.isometry.euclideanHausdorffMeasure_image]
  exact hgraph_le.trans (hisom_eq.le.trans (measure_mono hsub))

end SurfaceMeasure

/-! ### Coordinate-Free Divergence of Vector Fields -/

section Divergence

variable {n : ℕ}

/-- Divergence of a vector field on `EuclideanSpace ℝ (Fin n)`, defined as the trace of its
Fréchet derivative. -/
def divVec (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap

/-- Divergence expressed as a sum along any orthonormal basis. -/
theorem divVec_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divVec F x = ∑ i : ι, ⟪fderiv ℝ F x (b i), b i⟫_ℝ := by
  classical
  rw [divVec, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]

/-- Coordinate formula for the divergence of a differentiable vector field. -/
theorem divVec_eq_sum_single {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    divVec F x = ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ) F x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun y ↦ F y i) ((EuclideanSpace.proj i).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hproj.fderiv]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

/-- Divergence is additive on differentiable vector fields. -/
theorem divVec_add {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divVec (fun y ↦ F y + G y) x = divVec F x + divVec G x := by
  simp only [divVec, fderiv_fun_add hF hG, ContinuousLinearMap.toLinearMap_add, map_add]

/-- Divergence is additive over finite sums of differentiable vector fields. -/
theorem divVec_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    divVec (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, divVec (F i) x := by
  simp only [divVec, fderiv_fun_sum hF, ContinuousLinearMap.toLinearMap_sum, map_sum]

/-- Product rule for divergence: `div(f • F) = ⟨∇f, F⟩ + f * div(F)`. -/
theorem divVec_smul_fun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    divVec (fun y ↦ f y • F y) x = ⟪gradient f x, F x⟫_ℝ + f x * divVec F x := by
  rw [divVec, fderiv_fun_smul hf hF]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul]
  have h1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ f x).smulRight (F x)).toLinearMap = ⟪gradient f x, F x⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    have hgrad : fderiv ℝ f x = InnerProductSpace.toDual ℝ _ (gradient f x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv
    simp_rw [hgrad, InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, one_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, divVec, add_comm]

/-- Divergence of the gradient of a `C²` scalar function equals its Laplacian. -/
theorem divVec_gradient_eq_laplacian {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    divVec (gradient u) x = Laplacian.laplacian u x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hfd,
    divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin n) ℝ i)) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).comp
        (fderiv ℝ (fderiv ℝ u) x) :=
    (HasFDerivAt.comp x
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).hasFDerivAt
      hfd.hasFDerivAt).fderiv
  let dualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hdual : fderiv ℝ (gradient u) x = dualInv.comp (fderiv ℝ (fderiv ℝ u) x) :=
    (dualInv.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  rw [hstep, hdual]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, dualInv]
  change ⟪(InnerProductSpace.toDual ℝ _).symm
      (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.basisFun (Fin n) ℝ i)),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ = _
  exact InnerProductSpace.toDual_symm_apply

/-- Continuity of `divVec F` for a `C¹` vector field `F`. -/
theorem continuous_divVec {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) : Continuous (divVec F) := by
  have h : divVec F = fun x ↦ ∑ i : Fin n,
      ⟪fderiv ℝ F x (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ :=
    funext fun x ↦ divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ) F x
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const

/-- Invariance of divergence under an affine isometry equivalence into `WithLp 2 (ℝ × E)`. -/
theorem divVec_eq_trace_comp_affineIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    divVec F x = LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ (fun z ↦ e.linear (F (e.symm z))) (e x)).toLinearMap := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] WithLp 2 (ℝ × E) :=
    e.linearIsometryEquiv.toLinearEquiv
  have hsymm_fd : HasFDerivAt e.symm
      e.linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap (e x) :=
    affineIsometryEquiv_hasFDerivAt e.symm (e x)
  have hF_at : HasFDerivAt F (fderiv ℝ F x) (e.symm (e x)) := by
    simpa [e.symm_apply_apply] using hF.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ e.linear (F (e.symm z)))
      (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ F x).comp
          e.linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (e x) :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (e x)
      (hF_at.comp (e x) hsymm_fd)
  rw [hcomp.fderiv]
  change LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap =
    LinearMap.trace ℝ _
      (L.toLinearMap.comp ((fderiv ℝ F x).toLinearMap.comp L.symm.toLinearMap))
  exact (LinearMap.trace_conj' (fderiv ℝ F x).toLinearMap L).symm

/-- Whole-space integral of the divergence of a compactly supported `C¹` vector field is `0`. -/
theorem integral_divVec_eq_zero {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) : ∫ x, divVec F x = 0 := by
  have hdiff : ∀ x, DifferentiableAt ℝ F x := hF.differentiable (by simp)
  have hsum : divVec F = fun x ↦ ∑ i : Fin n,
      fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
    funext fun x ↦ divVec_eq_sum_single (hdiff x)
  rw [hsum, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hci : ContDiff ℝ 1 (fun y ↦ F y i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hF
    have hcsi : HasCompactSupport (fun y ↦ F y i) :=
      hFc.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i) rfl
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hci hcsi
      (EuclideanSpace.single i 1)
  · intro i _
    have hci : ContDiff ℝ 1 (fun y ↦ F y i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hF
    have hcsi : HasCompactSupport (fun y ↦ F y i) :=
      hFc.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i) rfl
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport hci hcsi _

end Divergence

/-! ### Epigraph Divergence Theorem -/

section EpigraphGreen

variable {n : ℕ}

/-- Orthonormal basis of `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` consisting of `(1, 0)` and
`(0, eⱼ)` for `j : Fin m`. -/
private def prodEuclidBasis (m : ℕ) :
    OrthonormalBasis (Option (Fin m)) ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
  let v : Option (Fin m) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := fun
    | none => WithLp.toLp 2 ((1 : ℝ), 0)
    | some j => WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)
  OrthonormalBasis.mkOfOrthogonalEqBot (v := v)
    (by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · simp [v]
      · simp [v]
      · simp [v]
      · simp [v, EuclideanSpace.inner_single_left, PiLp.single_apply])
    (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 : z.fst = 0 := by
        have h := hz (v none) (Submodule.subset_span ⟨none, rfl⟩)
        simpa [v, WithLp.prod_inner_apply] using h
      have h2 : z.snd = 0 := by
        ext j
        have h := hz (v (some j)) (Submodule.subset_span ⟨some j, rfl⟩)
        simpa [v, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left] using h
      exact WithLp.ofLp_injective 2 (Prod.ext h1 h2))

/-- Trace of `fderiv ℝ G z` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` splits into normal
and tangential coordinate derivatives. -/
private theorem trace_fderiv_prodEuclid {m : ℕ}
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (hG : DifferentiableAt ℝ G z) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) := by
  let b := prodEuclidBasis m
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Fintype.sum_option]
  have hfst : ⟪b none, fderiv ℝ G z (b none)⟫_ℝ =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) := by
    have hcomp : HasFDerivAt (fun w ↦ (G w).fst)
        ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp (fderiv ℝ G z)) z :=
      (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp z hG.hasFDerivAt
    rw [hcomp.fderiv]
    simp [b, prodEuclidBasis, WithLp.prod_inner_apply]
  rw [hfst]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : HasFDerivAt (fun w ↦ (G w).snd j)
      (((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ _)).comp (fderiv ℝ G z)) z :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m)))).hasFDerivAt.comp z hG.hasFDerivAt
  rw [hcomp.fderiv]
  simp [b, prodEuclidBasis, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

/-- Measure-preserving epigraph shear: `(t, y) ↦ (t + g y, y)` transforms the integral of any
compactly supported continuous function over `{z | g z.snd < z.fst}` into its integral over
`(0, ∞) × E`. -/
private theorem setIntegral_epigraph_eq_integral_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Continuous g) {h : WithLp 2 (ℝ × E) → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) :
    ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst}, h z =
      ∫ p : ℝ × E, h (WithLp.toLp 2 (p.1 + g p.2, p.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hInt : Integrable h volume := hh.integrable_of_hasCompactSupport hhc
  -- Pull back to `ℝ × E` via `WithLp.volume_preserving_toLp`.
  have h_emb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
  have hpre : ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst}, h z =
      ∫ p in {p : ℝ × E | g p.2 < p.1}, h (WithLp.toLp 2 p) := by
    rw [← (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb h_emb h]
    rfl
  rw [hpre]
  -- Write the set integral as an indicator integral and apply Fubini.
  have hopen_p : IsOpen {p : ℝ × E | g p.2 < p.1} :=
    isOpen_lt (hg.comp continuous_snd) continuous_fst
  rw [← integral_indicator hopen_p.measurableSet]
  have hind_int : Integrable
      ({p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)))
      (volume.prod volume) :=
    ((WithLp.volume_preserving_toLp ℝ E).integrable_comp_emb h_emb |>.mpr hInt).indicator
      hopen_p.measurableSet
  rw [Measure.volume_eq_prod, integral_prod_symm _ hind_int]
  -- Translate each fiber `s ↦ t + g y`.
  have hfiber : ∀ y : E,
      (∫ s : ℝ, {p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y)) =
        ∫ t in Ioi (0 : ℝ), h (WithLp.toLp 2 (t + g y, y)) := by
    intro y
    have hset : ∀ s : ℝ,
        {p : ℝ × E | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y) =
          (Ioi (g y)).indicator (fun s ↦ h (WithLp.toLp 2 (s, y))) s := by
      intro s
      by_cases hs : g y < s <;> simp [hs]
    simp_rw [hset]
    rw [← integral_indicator measurableSet_Ioi (f := fun t ↦ h (WithLp.toLp 2 (t + g y, y)))]
    rw [← integral_add_right_eq_self (fun t ↦ (Ioi (0 : ℝ)).indicator
      (fun u ↦ h (WithLp.toLp 2 (u + g y, y))) t) (-g y)]
    congr 1
    funext s
    by_cases hs : g y < s
    · have hs' : 0 < s + -g y := by linarith
      simp [hs, hs', add_assoc]
    · have hs' : ¬ 0 < s + -g y := by linarith
      simp [hs, hs']
  simp_rw [hfiber]
  -- Identify the iterated integral with the product integral on `(Ioi 0) × E`.
  let hshear_homeo : Homeomorph (ℝ × E) (WithLp 2 (ℝ × E)) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.1 + g p.2, p.2)
      invFun := fun z ↦ (z.fst - g z.snd, z.snd)
      left_inv := fun p ↦ by simp
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd)
      continuous_invFun :=
        ((WithLp.continuous_fst 2 ℝ E).sub (hg.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
          (WithLp.continuous_snd 2 ℝ E) }
  have hcomp_cont : Continuous (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2))) :=
    hh.comp hshear_homeo.continuous
  have hcomp_cs : HasCompactSupport (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2))) :=
    hhc.comp_homeomorph hshear_homeo
  have hprod_int : Integrable (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Integrable (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2)))
        (volume.prod volume) := hcomp_cont.integrable_of_hasCompactSupport hcomp_cs
    exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod_symm _ hprod_int]

/-- **Epigraph Gauss–Green theorem**: for a smooth graph `g : E → ℝ` and a compactly supported
`C¹` vector field `G` on `WithLp 2 (ℝ × E)`, the integral of `tr(DG)` over `{z | g z.snd < z.fst}`
equals `-∫ y, ⟨G (g y, y), (1, -∇g y)⟩`. -/
private theorem integral_epigraph_trace_fderiv {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g)
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
          (fderiv ℝ G z).toLinearMap =
      -(∫ y : EuclideanSpace ℝ (Fin m),
        ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (WithLp 2 (ℝ × E)) := {z | g z.snd < z.fst}
  have hGd : ∀ z, DifferentiableAt ℝ G z := hG.differentiable (by simp)
  have hgd : ∀ y, DifferentiableAt ℝ g y := hg.differentiable (by simp)
  -- Shear homeomorphism `T (t, y) = (t + g y, y)`.
  let T : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst + g z.snd, z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (z.fst - g z.snd, z.snd)
      left_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).add
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).sub
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E)) }
  have hT_cd : ContDiff ℝ 1 (T : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (((WithLp.fstL 2 ℝ ℝ E).contDiff.add (hg.comp (WithLp.sndL 2 ℝ ℝ E).contDiff)).prodMk
        (WithLp.sndL 2 ℝ ℝ E).contDiff)
  -- Split trace into normal + tangential parts.
  have hG1_cd : ContDiff ℝ 1 (fun w ↦ (G w).fst) := (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hG
  have hG1_cs : HasCompactSupport (fun w ↦ (G w).fst) :=
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.fst) rfl
  have hG2_cd : ∀ j : Fin m, ContDiff ℝ 1 (fun w ↦ (G w).snd j) := fun j ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ E)).contDiff.comp hG
  have hG2_cs : ∀ j : Fin m, HasCompactSupport (fun w ↦ (G w).snd j) := fun j ↦
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.snd j) rfl
  -- Normal term: `∫_S ∂₁ G₁ = -∫ y, G₁(g y, y)`.
  have hnorm : ∫ z in S, fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) =
      -(∫ y : E, (G (WithLp.toLp 2 (g y, y))).fst) := by
    have hcont : Continuous
        (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      (hG1_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      hG1_cs.fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    -- Rewrite using `H₁ z = G₁ (T z)` and `TauCeti.integral_prod_fderiv_normal`.
    let H1 : WithLp 2 (ℝ × E) → ℝ := fun z ↦ (G (T z)).fst
    have hH1_cd : ContDiff ℝ 1 H1 := hG1_cd.comp hT_cd
    have hH1_cs : HasCompactSupport H1 := hG1_cs.comp_homeomorph T
    have hderiv_eq : ∀ p : ℝ × E,
        fderiv ℝ (fun w ↦ (G w).fst) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((1 : ℝ), 0)) =
        fderiv ℝ H1 (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      intro p
      have hT_fd : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ T w)
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            (((WithLp.fstL 2 ℝ ℝ E) +
              (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E)).prod (WithLp.sndL 2 ℝ ℝ E)))
          (WithLp.toLp 2 p) := by
        have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst + g w.snd)
            ((WithLp.fstL 2 ℝ ℝ E) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E))
            (WithLp.toLp 2 p) :=
          (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.add
            ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp _
          (h1.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
      have hH1_fd : HasFDerivAt H1 _ (WithLp.toLp 2 p) :=
        ((hG1_cd.differentiable (by simp) _).hasFDerivAt).comp (WithLp.toLp 2 p) hT_fd
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hH1_fd.fderiv]
      simp [hTp]
    simp_rw [hderiv_eq]
    rw [TauCeti.integral_prod_fderiv_normal hH1_cd hH1_cs 0]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change (G (WithLp.toLp 2 (0 + g y, y))).fst = (G (WithLp.toLp 2 (g y, y))).fst
    rw [zero_add]
  -- Tangential terms: `∫_S ∂_{e_j} G₂_j = ∫ y, (∂_{e_j} g y) * G₂_j (g y, y)`.
  have htang : ∀ j : Fin m,
      ∫ z in S, fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) =
        ∫ y : E, fderiv ℝ g y (EuclideanSpace.single j 1) *
          (G (WithLp.toLp 2 (g y, y))).snd j := by
    intro j
    let vj : E := EuclideanSpace.single j 1
    have hcont : Continuous (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      ((hG2_cd j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      (hG2_cs j).fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    let Hj : WithLp 2 (ℝ × E) → ℝ := fun z ↦ (G (T z)).snd j
    have hHj_cd : ContDiff ℝ 1 Hj := (hG2_cd j).comp hT_cd
    have hHj_cs : HasCompactSupport Hj := (hG2_cs j).comp_homeomorph T
    have hchain : ∀ p : ℝ × E,
        fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj)) =
          fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) +
          fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      intro p
      have hT_fd : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ T w)
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            (((WithLp.fstL 2 ℝ ℝ E) +
              (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E)).prod (WithLp.sndL 2 ℝ ℝ E)))
          (WithLp.toLp 2 p) := by
        have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst + g w.snd)
            ((WithLp.fstL 2 ℝ ℝ E) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E))
            (WithLp.toLp 2 p) :=
          (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.add
            ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp _
          (h1.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
      have hHj_fd : HasFDerivAt Hj _ (WithLp.toLp 2 p) :=
        (((hG2_cd j).differentiable (by simp) _).hasFDerivAt).comp (WithLp.toLp 2 p) hT_fd
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hHj_fd.fderiv]
      let L := fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p))
      have hv_split : WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj) =
          WithLp.toLp 2 ((0 : ℝ), vj) +
            fderiv ℝ g p.2 vj • WithLp.toLp 2 ((1 : ℝ), (0 : E)) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      have hL_eq : L (WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj)) =
          L (WithLp.toLp 2 ((0 : ℝ), vj)) +
            fderiv ℝ g p.2 vj * L (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
        rw [hv_split, map_add, map_smul, smul_eq_mul]
      simpa [L, hTp] using hL_eq
    have h0_tang : ∫ p : ℝ × E,
        fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) = 0 :=
      TauCeti.integral_prod_fderiv_tangent hHj_cd hHj_cs 0 vj
    have hInt1 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((0 : ℝ), vj)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have h1 : Integrable (fun p : ℝ × E ↦
          fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p)) (WithLp.toLp 2 ((0 : ℝ), vj)))
          (volume.prod volume) :=
        (hcont.comp (T.continuous.comp
          (WithLp.homeomorphProd 2 ℝ E).symm.continuous)).integrable_of_hasCompactSupport
          ((hcs.comp_homeomorph T).comp_homeomorph (WithLp.homeomorphProd 2 ℝ E).symm)
      exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hInt2 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hc1 : Continuous (fun p : ℝ × E ↦ fderiv ℝ g p.2 vj) :=
        ((hg.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
      have hc2 : Continuous (fun p : ℝ × E ↦
          fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cd.continuous_fderiv (by simp)).comp
          (WithLp.homeomorphProd 2 ℝ E).symm.continuous).clm_apply continuous_const
      have hcs2 : HasCompactSupport (fun p : ℝ × E ↦
          fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cs.fderiv_apply ℝ _).comp_homeomorph (WithLp.homeomorphProd 2 ℝ E).symm).mul_left
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs2 |>.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hsum_zero :
        (∫ p : ℝ × E, fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) +
        (∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) = 0 := by
      rw [← integral_add hInt1 hInt2]
      simpa only [← hchain] using h0_tang
    have h2_val :
        ∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
          -(∫ y : E, fderiv ℝ g y vj * (G (WithLp.toLp 2 (g y, y))).snd j) := by
      rw [integral_prod_symm _ hInt2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      have he : Topology.IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
          (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
            (continuous_id.prodMk continuous_const) (fun _ _ h ↦ (Prod.mk.inj h).1)
            (fun C hC ↦ by
              have heq : (fun t : ℝ ↦ (t, y)) '' C =
                  {p : ℝ × E | p.2 = y} ∩ Prod.fst ⁻¹' C := by
                ext ⟨s, y'⟩
                simp [and_comm, eq_comm]
              rw [heq]
              exact (isClosed_eq continuous_snd continuous_const).inter
                (hC.preimage continuous_fst)))
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ Hj (WithLp.toLp 2 (t, y))) :=
        hHj_cd.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
          (contDiff_id.prodMk contDiff_const))
      have hftc := (hHj_cs.comp_isClosedEmbedding he).integral_Ioi_deriv_eq hline 0
      have hderiv_t : ∀ t : ℝ,
          fderiv ℝ Hj (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 ((1 : ℝ), 0)) =
            deriv (fun s : ℝ ↦ Hj (WithLp.toLp 2 (s, y))) t := fun t ↦
        (TauCeti.hasDerivAt_comp_toLp_fst (hHj_cd.differentiable (by simp) _)).deriv.symm
      simp_rw [hderiv_t]
      rw [hftc, mul_neg]
      congr 1
      change fderiv ℝ g y vj * (G (WithLp.toLp 2 (0 + g y, y))).snd j = _
      rw [zero_add]
    linarith
  -- Assemble the full trace integral.
  have htr : ∀ z, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) :=
    fun z ↦ trace_fderiv_prodEuclid (hGd z)
  change ∫ z in S, LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap = _
  simp_rw [htr]
  have hInt_n : IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) S :=
    (((hG1_cd.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hG1_cs.fderiv_apply ℝ _)).integrableOn
  have hInt_t : ∀ j : Fin m, IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S := fun j ↦
    ((((hG2_cd j).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((hG2_cs j).fderiv_apply ℝ _)).integrableOn
  rw [integral_add hInt_n (integrable_finsetSum _ fun j _ ↦ hInt_t j),
    integral_finsetSum _ fun j _ ↦ hInt_t j, hnorm,
    Finset.sum_congr rfl fun j _ ↦ htang j]
  -- Combine boundary integrals into `-(∫ y, ⟨G (g y, y), (1, -∇g y)⟩)`.
  have hG_bd_int : Integrable (fun y : E ↦ (G (WithLp.toLp 2 (g y, y))).fst) := by
    have he : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (g y, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
          (hg.continuous.prodMk continuous_id) (fun _ _ h ↦ (Prod.mk.inj h).2)
          (fun C hC ↦ by
            have heq : (fun y : E ↦ (g y, y)) '' C =
                {p : ℝ × E | p.1 = g p.2} ∩ Prod.snd ⁻¹' C := by
              ext ⟨s, y⟩
              simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, Prod.mk.injEq]
              constructor
              · rintro ⟨y', hy', rfl, rfl⟩; exact ⟨rfl, hy'⟩
              · rintro ⟨rfl, hy⟩; exact ⟨y, hy, rfl, rfl⟩
            rw [heq]
            exact (isClosed_eq continuous_fst (hg.continuous.comp continuous_snd)).inter
              (hC.preimage continuous_snd)))
    exact (hG1_cd.continuous.comp he.continuous).integrable_of_hasCompactSupport
      (hG1_cs.comp_isClosedEmbedding he)
  have hG_tang_int : ∀ j : Fin m, Integrable
      (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j) := by
    intro j
    have he : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (g y, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
          (hg.continuous.prodMk continuous_id) (fun _ _ h ↦ (Prod.mk.inj h).2)
          (fun C hC ↦ by
            have heq : (fun y : E ↦ (g y, y)) '' C =
                {p : ℝ × E | p.1 = g p.2} ∩ Prod.snd ⁻¹' C := by
              ext ⟨s, y⟩
              simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, Prod.mk.injEq]
              constructor
              · rintro ⟨y', hy', rfl, rfl⟩; exact ⟨rfl, hy'⟩
              · rintro ⟨rfl, hy⟩; exact ⟨y, hy, rfl, rfl⟩
            rw [heq]
            exact (isClosed_eq continuous_fst (hg.continuous.comp continuous_snd)).inter
              (hC.preimage continuous_snd)))
    have hc1 : Continuous (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc2 : Continuous (fun y : E ↦ (G (WithLp.toLp 2 (g y, y))).snd j) :=
      (hG2_cd j).continuous.comp he.continuous
    exact (hc1.mul hc2).integrable_of_hasCompactSupport
      ((hG2_cs j).comp_isClosedEmbedding he).mul_left
  rw [← integral_finsetSum _ fun j _ ↦ hG_tang_int j, neg_add_eq_sub, ← neg_sub,
    ← integral_sub hG_bd_int (integrable_finsetSum _ fun j _ ↦ hG_tang_int j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  simp only [inner_neg_right, RCLike.inner_apply, conj_trivial]
  have hinner : ⟪(G (WithLp.toLp 2 (g y, y))).snd, gradient g y⟫_ℝ =
      ∑ j : Fin m, fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : gradient g y j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hgd y).hasGradientAt).fderiv
      have h1 : fderiv ℝ g y (EuclideanSpace.single j 1) =
          ⟪gradient g y, EuclideanSpace.single j 1⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hfd
      rw [h1, EuclideanSpace.inner_single_right]
      simp
    simp only [star_trivial, hgj, mul_comm]
  change (G (WithLp.toLp 2 (g y, y))).fst -
      ∑ i : Fin m, fderiv ℝ g y (EuclideanSpace.single i 1) *
        (G (WithLp.toLp 2 (g y, y))).snd i =
    1 * (G (WithLp.toLp 2 (g y, y))).fst + -⟪(G (WithLp.toLp 2 (g y, y))).snd, gradient g y⟫_ℝ
  rw [hinner]
  ring

/-- In a smooth graph chart, the rotated inward unit normal `e.linear (∇ρ x)` equals the
normalized graph normal `(1 + ‖Dg y‖²)⁻¹/² (1, -∇g y)`. -/
private theorem linear_gradient_defining_eq_graphNormal
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ ∞ g)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1))
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2))
    {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : normalGraphEmbedding g y ∈ normalCylinder a b) :
    e.linear (gradient ρ (e.symm (normalGraphEmbedding g y))) =
      (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ •
        WithLp.toLp 2 ((1 : ℝ), -gradient g y) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let z₀ : WithLp 2 (ℝ × E) := normalGraphEmbedding g y
  let x₀ : EuclideanSpace ℝ (Fin n) := e.symm z₀
  let ν : WithLp 2 (ℝ × E) := e.linear (gradient ρ x₀)
  have hx₀_fr : x₀ ∈ frontier Ω := (hmem_fr z₀ hy).mpr (by simp [z₀])
  have hν_norm : ‖ν‖ = 1 := by
    change ‖e.linearIsometryEquiv (gradient ρ x₀)‖ = 1
    rw [e.linearIsometryEquiv.norm_map, hρ_norm x₀ hx₀_fr]
  -- Let `ψ z := ρ (e.symm z)`. Then `∇ψ z₀ = ν`.
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ ρ (e.symm z)
  have hψ_fd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ ν) z₀ := by
    have hρ_at : HasFDerivAt ρ (InnerProductSpace.toDual ℝ _ (gradient ρ x₀))
        (e.symm z₀) :=
      hasGradientAt_iff_hasFDerivAt.mp (hρ_cd.differentiable (by simp) x₀).hasGradientAt
    have hcomp := hρ_at.comp z₀ (affineIsometryEquiv_hasFDerivAt e.symm z₀)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    change ⟪gradient ρ x₀, e.linearIsometryEquiv.symm w⟫_ℝ =
      ⟪e.linearIsometryEquiv (gradient ρ x₀), w⟫_ℝ
    rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  -- Differentiate `y' ↦ ψ (normalGraphEmbedding g y') = 0` near `y`.
  have hng_cont : Continuous (normalGraphEmbedding g) :=
    continuous_normalGraphEmbedding hg_cd.continuous
  have hzero_ev : (fun y' ↦ ψ (normalGraphEmbedding g y')) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_normalCylinder a b).preimage hng_cont |>.mem_nhds hy] with y' hy'
    exact hρ_zero _ ((hmem_fr _ hy').mpr (by simp))
  have hzero_fd : HasFDerivAt (fun y' ↦ ψ (normalGraphEmbedding g y')) 0 y :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hzero_ev
  have hcomp_fd := hψ_fd.comp y (hg_cd.differentiable (by simp) y).hasFDerivAt.normalGraphEmbedding
  have hfd_eq := hcomp_fd.unique hzero_fd
  -- Extract `ν.snd = -ν.fst • gradient g y`.
  have hsnd : ν.snd = -(ν.fst • gradient g y) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
      ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq] at hw
    have hg_fd : fderiv ℝ g y w = ⟪gradient g y, w⟫_ℝ := by
      have h := (hasGradientAt_iff_hasFDerivAt.mp
        (hg_cd.differentiable (by simp) y).hasGradientAt).fderiv
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h
    rw [hg_fd] at hw
    rw [inner_neg_left, real_inner_smul_left]
    simp only [RCLike.inner_apply, conj_trivial] at hw
    change ⟪gradient g y, w⟫_ℝ * ν.fst + ⟪ν.snd, w⟫_ℝ = 0 at hw
    linarith
  have hν_eq : ν = ν.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp
    · simp [hsnd, smul_neg]
  -- Determine `ν.fst ≥ 0` from `ψ (g y + t, y) > 0` for small `t > 0`.
  have hfst_nn : 0 ≤ ν.fst := by
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ ψ (WithLp.toLp 2 (g y + t, y))) ν.fst 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (g y + t, y)) ((1 : ℝ), (0 : E)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (g y)).prodMk (hasDerivAt_const 0 y)
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt 0 h1
      have h0 : WithLp.toLp 2 (g y + (0 : ℝ), y) = z₀ :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp [z₀]) (by simp [z₀]))
      have hcomp := (h0 ▸ hψ_fd).comp_hasDerivAt 0 hl
      have hval : (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))) ν
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) = ν.fst := by
        simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
      simpa only [Function.comp_def, hval] using hcomp
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ (ψ (WithLp.toLp 2 (g y + t, y)) - 0) / t := by
      have hcont_t : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const)
      have h0_mem : WithLp.toLp 2 (g y + (0 : ℝ), y) ∈ normalCylinder a b := by
        convert hy using 1
        exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      filter_upwards [nhdsWithin_le_nhds ((isOpen_normalCylinder a b).preimage hcont_t |>.mem_nhds
          h0_mem), self_mem_nhdsWithin] with t ht htpos
      rw [mem_Ioi] at htpos
      have htΩ : e.symm (WithLp.toLp 2 (g y + t, y)) ∈ Ω :=
        (hmem_Ω _ ht).mpr (by change g y < g y + t; linarith)
      exact div_nonneg (sub_nonneg.mpr (hρ_pos _ htΩ).le) htpos.le
    have hψ0 : ψ (WithLp.toLp 2 (g y, y)) = 0 := by
      have h0 : WithLp.toLp 2 (g y, y) = z₀ := (normalGraphEmbedding_eq g y).symm
      rw [h0]
      exact hρ_zero _ hx₀_fr
    have hslope := hline_deriv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun t : ℝ ↦ (ψ (WithLp.toLp 2 (g y + t, y)) - 0) / t)
        (𝓝[>] 0) (𝓝 ν.fst) := by
      simpa [slope, hψ0, div_eq_inv_mul] using hslope
    exact ge_of_tendsto hslope' hpos_ev
  -- Compute `ν.fst = (√(1 + ‖Dg y‖²))⁻¹` from `‖ν‖ = 1`.
  have hnorm_vec : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ =
      Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    have hng : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
      rw [gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map]
    have hsq : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ ^ 2 =
        1 + ‖fderiv ℝ g y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [hng]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfst_val : ν.fst = (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ := by
    have h1 : 1 = ν.fst * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
      calc 1 = ‖ν‖ := hν_norm.symm
        _ = ‖ν.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ := by rw [← hν_eq]
        _ = |ν.fst| * ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ = ν.fst * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
              rw [abs_of_nonneg hfst_nn, hnorm_vec]
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact eq_inv_of_mul_eq_one_left (by linarith)
  rw [← hfst_val]
  exact hν_eq

/-- Local Gauss–Green theorem for a `C¹` vector field supported inside a single smooth boundary
graph chart cylinder. -/
private theorem gaussGreen_local_chart {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩopen : IsOpen Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ ∞ g)
    (hmem_Ω : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1))
    (hmem_fr : ∀ z ∈ normalCylinder a b,
      (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hFsupp : tsupport F ⊆ e.symm '' normalCylinder a b) :
    ∫ x in Ω, divVec F x =
      -(∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  let G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦ e.linear (F (e.symm z))
  have hG_cd : ContDiff ℝ 1 G :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hF.comp ((affineIsometryEquiv_contDiff e.symm).of_le (by simp)))
  have hG_cs : HasCompactSupport G :=
    (hFc.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero _)
  have hG_supp : tsupport G ⊆ normalCylinder a b := by
    refine (tsupport_comp_subset (map_zero _) _).trans ?_
    have h1 : tsupport (F ∘ e.symm) ⊆ e.symm ⁻¹' tsupport F :=
      tsupport_comp_subset_preimage F e.symm.continuous
    refine h1.trans ?_
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hFsupp hz
    rwa [e.symm.injective hwz] at hw
  -- Transform volume integral to the epigraph via `e.symm.measurePreserving`.
  have hvol : ∫ x in Ω, divVec F x =
      ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap := by
    have hpre : ∫ x in Ω, divVec F x =
        ∫ z in e.symm ⁻¹' Ω,
          LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap := by
      rw [← e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (divVec F) Ω]
      refine setIntegral_congr_fun (hΩopen.preimage e.symm.continuous).measurableSet fun z _ ↦ ?_
      have h1 := divVec_eq_trace_comp_affineIsometryEquiv e
        (hF.differentiable (by simp) (e.symm z))
      simpa [G, e.apply_symm_apply] using h1
    rw [hpre]
    have hS_open : IsOpen {z : WithLp 2 (ℝ × E) | g z.snd < z.fst} :=
      isOpen_lt (hg_cd.continuous.comp (WithLp.continuous_snd 2 ℝ E))
        (WithLp.continuous_fst 2 ℝ E)
    rw [← integral_indicator (hΩopen.preimage e.symm.continuous).measurableSet,
      ← integral_indicator hS_open.measurableSet]
    congr 1
    funext z
    by_cases hzc : z ∈ normalCylinder a b
    · have hiff : z ∈ e.symm ⁻¹' Ω ↔ z ∈ {w : WithLp 2 (ℝ × E) | g w.snd < w.fst} :=
        hmem_Ω z hzc
      by_cases hzΩ : z ∈ e.symm ⁻¹' Ω
      · rw [indicator_of_mem hzΩ, indicator_of_mem (hiff.mp hzΩ)]
      · rw [indicator_of_notMem hzΩ, indicator_of_notMem (mt hiff.mpr hzΩ)]
    · have hnot : z ∉ tsupport G := fun h ↦ hzc (hG_supp h)
      have hfd0 : fderiv ℝ G z = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp [Set.indicator_apply, hfd0]
  rw [hvol, integral_epigraph_trace_fderiv (hg_cd.of_le (by simp)) hG_cd hG_cs]
  congr 1
  -- Convert the tangential parameter integral into a surface integral over `frontier Ω`.
  let s : Set E := normalGraphEmbedding g ⁻¹' normalCylinder a b
  have hng_cont : Continuous (normalGraphEmbedding g) :=
    continuous_normalGraphEmbedding hg_cd.continuous
  have hs_meas : MeasurableSet s := ((isOpen_normalCylinder a b).preimage hng_cont).measurableSet
  have hzero_off_s : ∀ y : E, y ∉ s →
      ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ = 0 := by
    intro y hy
    have hnot : normalGraphEmbedding g y ∉ tsupport G := fun h ↦ hy (hG_supp h)
    have hG0 : G (WithLp.toLp 2 (g y, y)) = 0 := by
      rw [← normalGraphEmbedding_eq]
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hG0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off_s]
  have hrew : ∫ y in s,
      ⟪G (WithLp.toLp 2 (g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ =
      ∫ y in s, Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
        ⟪F (e.symm (normalGraphEmbedding g y)),
          gradient ρ (e.symm (normalGraphEmbedding g y))⟫_ℝ := by
    refine setIntegral_congr_fun hs_meas fun y hy ↦ ?_
    have hν := linear_gradient_defining_eq_graphNormal hρ_cd hρ_pos hρ_zero hρ_norm
      hg_cd hmem_Ω hmem_fr hy
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hvec : WithLp.toLp 2 ((1 : ℝ), -gradient g y) =
        Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
          e.linear (gradient ρ (e.symm (normalGraphEmbedding g y))) := by
      rw [hν, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
    rw [← normalGraphEmbedding_eq g y, hvec, real_inner_smul_right, smul_eq_mul]
    congr 1
    exact e.linearIsometryEquiv.inner_map_map _ _
  rw [hrew,
    ← TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hs_meas (fun y _ ↦ hg_cd.differentiable (by simp) y)
      (fun z ↦ ⟪F (e.symm z), gradient ρ (e.symm z)⟫_ℝ)]
  have himg : normalGraphEmbedding g '' s =
      e.symm ⁻¹' (frontier Ω ∩ e.symm '' normalCylinder a b) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hmem_fr _ hy).mpr (by simp), ⟨normalGraphEmbedding g y, hy, rfl⟩⟩
    · rintro ⟨hzfr, w, hw, hwz⟩
      have hzw : z = w := e.symm.injective hwz.symm
      subst hzw
      have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hw).mp hzfr
      have hng : normalGraphEmbedding g z.snd = z := by
        rw [normalGraphEmbedding_eq]
        exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
      refine ⟨z.snd, ?_, hng⟩
      change z.snd ∈ normalGraphEmbedding g ⁻¹' normalCylinder a b
      rwa [mem_preimage, hng]
  rw [himg, hfin]
  have hmp : MeasurePreserving e.symm μHE[n - 1] μHE[n - 1] :=
    e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  rw [hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding
    (fun x ↦ ⟪F x, gradient ρ x⟫_ℝ) (frontier Ω ∩ e.symm '' normalCylinder a b)]
  rw [surfaceMeasure]
  have hmeas_cyl : MeasurableSet (e.symm '' normalCylinder a b) :=
    (e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b)).measurableSet
  rw [← integral_indicator (isClosed_frontier.measurableSet.inter hmeas_cyl),
    ← integral_indicator isClosed_frontier.measurableSet]
  congr 1
  funext x
  by_cases hxc : x ∈ e.symm '' normalCylinder a b
  · by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc]
  · have hF0 : F x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxc (hFsupp h)
    by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc, hF0]

end EpigraphGreen

/-! ### Global Gauss–Green Divergence Theorem and Green's First Identity -/

section GlobalGreen

variable {n : ℕ}

private theorem integrable_of_continuous_surfaceMeasure (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    Integrable f (surfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact hC x hx

/-- **Gauss–Green Divergence Theorem on Smooth Bounded Domains**: for any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), global smooth defining function `ρ` (`ρ > 0` on `Ω`, `ρ = 0` and `‖∇ρ‖ = 1`
on `frontier Ω`, so `∇ρ` is the inward unit normal), and `C¹` vector field `F : ℝⁿ → ℝⁿ`,
`∫ x in Ω, divVec F x = -∫ x, ⟨F x, ∇ρ x⟩ ∂(surfaceMeasure Ω)`. -/
theorem gaussGreen_smoothDomain (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, divVec F x = -(∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) := by
  classical
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Collect a smooth graph chart at every boundary point.
  have hchart_at : ∀ x₀ ∈ frontier Ω,
      ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
        (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
        x₀ ∈ e.symm '' normalCylinder a b ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ ∞ g ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
        (∀ z ∈ normalCylinder a b,
          (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, -, -, hmem_Ω, hmem_fr, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    exact ⟨e, g, a, b,
      ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩,
      ha, hb, hg_cd, hmem_Ω, hmem_fr⟩
  choose e g a b hx_cyl ha hb hg_cd hmem_Ω hmem_fr using hchart_at
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover
    (fun x : frontier Ω ↦ (e x.val x.property).symm '' normalCylinder (a x.val x.property)
        (b x.val x.property))
    (fun x ↦ (e x.val x.property).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_cyl x hx⟩)
  -- Subordinate smooth partition of unity on `closure Ω`: `none` = `Ω`, `some i` = chart `i`.
  let U : Option t → Set (EuclideanSpace ℝ (Fin n)) := fun
    | none => Ω
    | some i => (e i.val.val i.val.property).symm '' normalCylinder (a i.val.val i.val.property)
        (b i.val.val i.val.property)
  have hU_open : ∀ i : Option t, IsOpen (U i) := by
    rintro (_ | i)
    · exact hΩ.isOpen
    · exact (e i.val.val i.val.property).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder _ _)
  have hU_bdd : ∀ i : Option t, Bornology.IsBounded (U i) := by
    rintro (_ | i)
    · exact hΩ.isBounded
    · exact (e i.val.val i.val.property).symm.lipschitzWith.isBounded_image
        (isBounded_normalCylinder _ _)
  have hU_cov : closure Ω ⊆ ⋃ i : Option t, U i := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hxfr)
      exact mem_iUnion.mpr ⟨some ⟨i, hit⟩, hxi⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) isClosed_closure U hU_open hU_cov
  have hχ_cs : ∀ i : Option t, HasCompactSupport (χ i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hU_bdd i).subset (hχ i))
  have hχ_sum : ∀ x ∈ closure Ω, ∑ i : Option t, χ i x = 1 := fun x hx ↦ by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
  -- Each localized field `F_i = χ_i • F` satisfies Gauss–Green.
  let Fi : Option t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i x ↦ χ i x • F x
  have hFi_cd : ∀ i, ContDiff ℝ 1 (Fi i) := fun i ↦
    ((χ i).contMDiff.contDiff.of_le (by simp)).smul hF
  have hFi_cs : ∀ i, HasCompactSupport (Fi i) := fun i ↦ (hχ_cs i).smul_right
  have hFi_gg : ∀ i : Option t,
      ∫ x in Ω, divVec (Fi i) x =
        -(∫ x, ⟪Fi i x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) := by
    rintro (_ | i)
    · -- Interior piece supported in `Ω`.
      have hsupp : tsupport (Fi none) ⊆ Ω := (tsupport_smul_subset_left _ _).trans (hχ none)
      have hdiv0 : ∀ x ∉ Ω, divVec (Fi none) x = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (Fi none) := fun h ↦ hx (hsupp h)
        simp [divVec, fderiv_of_notMem_tsupport ℝ hnot]
      have hlhs : ∫ x in Ω, divVec (Fi none) x = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv0]
        exact integral_divVec_eq_zero (hFi_cd none) (hFi_cs none)
      have hrhs : ∫ x, ⟪Fi none x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
        have hnot : x ∉ tsupport (Fi none) := fun h ↦
          hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hsupp h)
        change ⟪Fi none x, gradient ρ x⟫_ℝ = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]
      rw [hlhs, hrhs, neg_zero]
    · -- Boundary chart piece.
      exact gaussGreen_local_chart hΩ.isOpen hρ_cd hρ_pos hρ_zero hρ_norm
        (hg_cd i.val.val i.val.property) (hmem_Ω i.val.val i.val.property)
            (hmem_fr i.val.val i.val.property)
        (hFi_cd (some i)) (hFi_cs (some i))
        ((tsupport_smul_subset_left _ _).trans (hχ (some i)))
  -- Sum over all pieces using `∑ i, χ i = 1` on `closure Ω` (hence on `Ω` and `frontier Ω`).
  have hdiv_sum : ∀ x ∈ Ω, divVec F x = ∑ i : Option t, divVec (Fi i) x := by
    intro x hx
    have hev : F =ᶠ[𝓝 x] (fun y ↦ ∑ i : Option t, Fi i y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      simp only [Fi, ← Finset.sum_smul, hχ_sum y (subset_closure hy), one_smul]
    have hfd_eq : fderiv ℝ F x = fderiv ℝ (fun y ↦ ∑ i : Option t, Fi i y) x :=
      hev.fderiv_eq
    rw [divVec, hfd_eq, ← divVec, divVec_sum Finset.univ fun i _ ↦ (hFi_cd i).differentiable
      (by simp) x]
  have hint_vol : ∀ i : Option t, IntegrableOn (divVec (Fi i)) Ω := fun i ↦
    ((continuous_divVec (hFi_cd i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hFi_cs i) fun x hx ↦ by
        by_contra hnot
        exact hx (by simp [divVec, fderiv_of_notMem_tsupport ℝ hnot]))).integrableOn
  have hgrad_ρ_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by simp))
  have hint_surf : ∀ i : Option t,
      Integrable (fun x ↦ ⟪Fi i x, gradient ρ x⟫_ℝ) (surfaceMeasure Ω) := fun i ↦
    integrable_of_continuous_surfaceMeasure hn hΩ ((hFi_cd i).continuous.inner hgrad_ρ_cont)
  have hvol_eq : ∫ x in Ω, divVec F x = ∑ i : Option t, ∫ x in Ω, divVec (Fi i) x := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_sum,
      integral_finsetSum _ fun i _ ↦ hint_vol i]
  have hsurf_eq : ∫ x, ⟪F x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) =
      ∑ i : Option t, ∫ x, ⟪Fi i x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_surf i]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
    simp only [Fi, ← sum_inner, ← Finset.sum_smul, hχ_sum x (frontier_subset_closure hxfr),
      one_smul]
  rw [hvol_eq, hsurf_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hFi_gg i

/-- **Green's First Identity on Smooth Bounded Domains**: for `u ∈ C²(ℝⁿ)` and `v ∈ C¹(ℝⁿ)`,
`∫_Ω (Δu) v = -∫_Ω ⟨∇u, ∇v⟩ - ∫_{∂Ω} v ⟨∇u, ∇ρ⟩ dσ`. -/
theorem greenFirstIdentity (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in Ω, Laplacian.laplacian u x * v x =
      -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) -
        ∫ x, v x * ⟪gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) := by
  have hgrad_u_cd : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
  have hF_cd : ContDiff ℝ 1 (fun x ↦ v x • gradient u x) := hv.smul hgrad_u_cd
  have hgg := gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hdiv : ∀ x, divVec (fun y ↦ v y • gradient u y) x =
      ⟪gradient u x, gradient v x⟫_ℝ + Laplacian.laplacian u x * v x := by
    intro x
    rw [divVec_smul_fun (hv.differentiable (by simp) x) (hgrad_u_cd.differentiable (by simp) x),
      divVec_gradient_eq_laplacian (hu.contDiffAt), real_inner_comm, mul_comm]
  have hgrad_v_cont : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hv.continuous_fderiv (by simp))
  have h1_int : IntegrableOn (fun x ↦ ⟪gradient u x, gradient v x⟫_ℝ) Ω :=
    ((hgrad_u_cd.continuous.inner hgrad_v_cont).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have h2_int : IntegrableOn (fun x ↦ Laplacian.laplacian u x * v x) Ω :=
    ((hu.continuous_laplacian.mul hv.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv] at hgg
  rw [integral_add h1_int h2_int] at hgg
  have hsurf : (∫ x, ⟪v x • gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω)) =
      ∫ x, v x * ⟪gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left]
  rw [hsurf] at hgg
  linarith

/-- **Green's First Identity with Homogeneous Neumann Boundary Condition**: if `⟨∇u, ∇ρ⟩ = 0`
on `frontier Ω`, the boundary integral vanishes. -/
theorem greenFirstIdentity_zeroNeumann (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hN : ∀ x ∈ frontier Ω, ⟪gradient u x, gradient ρ x⟫_ℝ = 0) :
    ∫ x in Ω, Laplacian.laplacian u x * v x =
      -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) := by
  rw [greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hv]
  have h0 : ∫ x, v x * ⟪gradient u x, gradient ρ x⟫_ℝ ∂(surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    change v x * ⟪gradient u x, gradient ρ x⟫_ℝ = 0
    rw [hN x hx, mul_zero]
  rw [h0, sub_zero]

/-- **Converse Weak-to-Classical Neumann Boundary Condition**: if `u ∈ C²(ℝⁿ)` satisfies
`∫_Ω (Δu) v = -∫_Ω ⟨∇u, ∇v⟩` for every compactly supported smooth `v`, then `⟨∇u, ∇ρ⟩ = 0`
everywhere on `frontier Ω`. -/
theorem neumann_eq_zero_of_greenFirstIdentity (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hweak : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ v →
      HasCompactSupport v →
      ∫ x in Ω, Laplacian.laplacian u x * v x =
        -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ)) :
    ∀ x ∈ frontier Ω, ⟪gradient u x, gradient ρ x⟫_ℝ = 0 := by
  intro x₀ hx₀
  by_contra hne
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪gradient u x, gradient ρ x⟫_ℝ
  have hg_cont : Continuous g :=
    ((InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu.continuous_fderiv (by simp))).inner
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp)))
  -- Choose `s ∈ {1, -1}` so `s * g x₀ > 0`, and pick a small ball where `s * g > c > 0`.
  set s : ℝ := if 0 < g x₀ then 1 else -1
  have hsg_pos : 0 < s * g x₀ := by
    by_cases h : 0 < g x₀
    · simp [s, h]
    · have hlt : g x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      simp [s, h, hlt]
  set c : ℝ := (s * g x₀) / 2
  have hc_pos : 0 < c := half_pos hsg_pos
  have hopen : IsOpen {x | c < s * g x} := isOpen_lt continuous_const (continuous_const.mul hg_cont)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀
    (by change c < s * g x₀; simp only [c]; linarith)
  let bump : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hv_gg := greenFirstIdentity hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu
    (bump.contDiff (n := 1))
  have hv_wk := hweak bump bump.contDiff bump.hasCompactSupport
  have hsurf_zero : ∫ x, bump x * g x ∂(surfaceMeasure Ω) = 0 := by linarith
  have hsurf_s_zero : ∫ x, bump x * (s * g x) ∂(surfaceMeasure Ω) = 0 := by
    have heq : (fun x ↦ bump x * (s * g x)) = fun x ↦ s * (bump x * g x) :=
      funext fun x ↦ by ring
    rw [heq, integral_const_mul, hsurf_zero, mul_zero]
  have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure hn hΩ
  have hint_pos : Integrable (fun x ↦ bump x * (s * g x)) (surfaceMeasure Ω) :=
    integrable_of_continuous_surfaceMeasure hn hΩ
      (bump.continuous.mul (continuous_const.mul hg_cont))
  have hnonneg : ∀ x, 0 ≤ bump x * (s * g x) := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact mul_nonneg bump.nonneg (hc_pos.trans (hr_sub hx)).le
    · have h0 : bump x = 0 := by
        apply bump.zero_of_le_dist
        rwa [Metric.mem_ball, not_lt] at hx
      simp [h0]
  have hball_meas : MeasurableSet (Metric.ball x₀ (r / 2)) := Metric.isOpen_ball.measurableSet
  have hlower : ∫ x in Metric.ball x₀ (r / 2), c ∂(surfaceMeasure Ω) ≤
      ∫ x, bump x * (s * g x) ∂(surfaceMeasure Ω) := by
    calc ∫ x in Metric.ball x₀ (r / 2), c ∂(surfaceMeasure Ω)
        ≤ ∫ x in Metric.ball x₀ (r / 2), bump x * (s * g x) ∂(surfaceMeasure Ω) := by
          refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
            hint_pos.integrableOn hball_meas fun x hx ↦ ?_
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
          rw [hb1, one_mul]
          exact (hr_sub (Metric.ball_subset_ball (half_le_self hr.le) hx)).le
      _ ≤ ∫ x, bump x * (s * g x) ∂(surfaceMeasure Ω) :=
          setIntegral_le_integral hint_pos (Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hsurf_s_zero] at hlower
  have hpos_m : 0 < (surfaceMeasure Ω (Metric.ball x₀ (r / 2))).toReal :=
    ENNReal.toReal_pos (surfaceMeasure_ball_pos hn hΩ hx₀ (half_pos hr)).ne'
      (measure_lt_top _ _).ne
  have hprod_pos : 0 < (surfaceMeasure Ω (Metric.ball x₀ (r / 2))).toReal * c :=
    mul_pos hpos_m hc_pos
  linarith

end GlobalGreen

end TauCeti.PDE

