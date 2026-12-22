module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Classical $C^2$ Gauss--Green Divergence Theorem and Uniqueness of Surface Measure and Normal

On every bounded open domain $\Omega_1 \subset \mathbb{R}^3$ with uniformly $C^{2,0}$ boundary,
this module constructs a global compactly supported $C^1$ extension $\tilde{\nu}$ of the
outward unit normal on $\partial\Omega_1$, proves the classical $C^1$ Gauss--Green divergence
theorem against Euclidean surface measure $\mu_{\mathrm{HE}}^2 \llcorner \partial\Omega_1$,
and deduces uniqueness of the boundary measure and outward normal carried by any
`IsGaussGreenBoundaryDomain` structure on $\Omega_1$.

## Main declarations

* `MeasureTheory.exists_contDiff_outwardNormal_and_gaussGreen`: global $C_c^1$ outward unit
  normal extension and classical $C^1$ Gauss--Green identity on bounded $C^2$ domains.
* `MeasureTheory.gaussGreenBundle_eq_euclideanSurfaceMeasure_and_ae_normal`: identification of
  `D₁.boundaryMeasure` with `μHE[2].restrict (frontier Ω₁)` and `D₁.outwardNormal` with
  $\tilde{\nu}$ almost everywhere.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace MeasureTheory

section LocalNormalAndTrace

private abbrev Tan2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev Split3 : Type := WithLp 2 (ℝ × Tan2)

private def splitEquiv3 : Euclid3 ≃ₗᵢ[ℝ] Split3 :=
  TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)

/-- Unnormalized outward normal in local chart coordinates: `(∇ψ(y'), -1)`. -/
private def chartRawNormal (ψ : Tan2 → ℝ) (y' : Tan2) : Euclid3 :=
  @euclideanSplitJoin 3 (gradient ψ y') (-1)

/-- Outward unit normal in local chart coordinates. -/
private def chartLocalNormal (ψ : Tan2 → ℝ) (y' : Tan2) : Euclid3 :=
  (Real.sqrt (1 + ‖gradient ψ y'‖ ^ 2))⁻¹ • chartRawNormal ψ y'

/-- Outward unit normal in ambient coordinates attached to a boundary graph chart `C`. -/
private def chartOutwardNormal (C : BoundaryGraphChart 3) (x : Euclid3) : Euclid3 :=
  C.rotation.symm (chartLocalNormal C.profile (tangentialCoord (C.toCoord x)))

private lemma norm_chartRawNormal_sq (ψ : Tan2 → ℝ) (y' : Tan2) :
    ‖chartRawNormal ψ y'‖ ^ 2 = 1 + ‖gradient ψ y'‖ ^ 2 := by
  rw [chartRawNormal, norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
  ring

private lemma norm_chartLocalNormal (ψ : Tan2 → ℝ) (y' : Tan2) :
    ‖chartLocalNormal ψ y'‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖gradient ψ y'‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [chartLocalNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hnr : ‖chartRawNormal ψ y'‖ = Real.sqrt (1 + ‖gradient ψ y'‖ ^ 2) := by
    rw [← norm_chartRawNormal_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnr, inv_mul_cancel₀ hpos.ne']

private lemma norm_chartOutwardNormal (C : BoundaryGraphChart 3) (x : Euclid3) :
    ‖chartOutwardNormal C x‖ = 1 := by
  rw [chartOutwardNormal, C.rotation.symm.norm_map, norm_chartLocalNormal]

private lemma norm_gradient_eq_norm_fderiv (ψ : Tan2 → ℝ) (y' : Tan2) :
    ‖gradient ψ y'‖ = ‖fderiv ℝ ψ y'‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma inner_euclideanSplitJoin_eq (a' b' : Tan2) (a₂ b₂ : ℝ) :
    ⟪@euclideanSplitJoin 3 a' a₂, @euclideanSplitJoin 3 b' b₂⟫_ℝ =
      ⟪a', b'⟫_ℝ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Fin.sum_univ_two,
    euclideanSplitJoin_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub,
    Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false, ↓reduceDIte]
  have h0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
  rw [h0, h1]
  ring

private lemma inner_chartRawNormal_eq {ψ : Tan2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (y' : Tan2)
    (w : Euclid3) :
    ⟪chartRawNormal ψ y', w⟫_ℝ =
      fderiv ℝ ψ y' (tangentialCoord w) - verticalCoord w := by
  have hdiff : DifferentiableAt ℝ ψ y' := (hψ.differentiable (by decide)) y'
  conv_lhs => rw [← euclideanSplitJoin_tangentialCoord_verticalCoord w]
  rw [chartRawNormal, inner_euclideanSplitJoin_eq,
    inner_gradient_left (f := ψ) (x := y') (y := tangentialCoord w)]
  ring

private lemma contDiff_gradient_of_contDiff_two {ψ : Tan2 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (gradient ψ) := by
  have hgrad : gradient ψ =
      fun y' ↦ (InnerProductSpace.toDual ℝ Tan2).symm (fderiv ℝ ψ y') := rfl
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ Tan2).symm.toContinuousLinearMap.contDiff.comp
    (hψ.fderiv_right (by norm_num))

private lemma contDiff_chartOutwardNormal {C : BoundaryGraphChart 3}
    (hψ : ContDiff ℝ 2 C.profile) : ContDiff ℝ 1 (chartOutwardNormal C) := by
  have hg : ContDiff ℝ 1 (gradient C.profile) := contDiff_gradient_of_contDiff_two hψ
  have hcoord : ContDiff ℝ ∞ (fun x : Euclid3 ↦ tangentialCoord (C.toCoord x)) := by
    have htan : (fun x : Euclid3 ↦ tangentialCoord (C.toCoord x)) =
        fun x ↦ WithLp.sndL 2 ℝ ℝ Tan2 (splitEquiv3 (C.rotation (x - C.center))) :=
      funext fun x ↦ by
        rw [BoundaryGraphChart.toCoord_apply]
        exact (TauCeti.PDE.snd_euclideanSplitEquiv (by omega : 0 < 3) _).symm
    rw [htan]
    exact (WithLp.sndL 2 ℝ ℝ Tan2).contDiff.comp
      (splitEquiv3.toContinuousLinearMap.contDiff.comp
        (C.rotation.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hG : ContDiff ℝ 1 (fun x : Euclid3 ↦ gradient C.profile (tangentialCoord (C.toCoord x))) :=
    hg.comp (hcoord.of_le (by simp))
  have hsq : ContDiff ℝ 1 (fun x : Euclid3 ↦
      1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_const.add (hG.inner ℝ hG)
  have hsqrt_pos : ∀ x, 1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2 ≠ 0 :=
    fun x ↦ by positivity
  have hinv : ContDiff ℝ 1 (fun x : Euclid3 ↦
      (Real.sqrt (1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2))⁻¹) :=
    (hsq.sqrt hsqrt_pos).inv fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hraw : ContDiff ℝ 1 (fun x : Euclid3 ↦
      chartRawNormal C.profile (tangentialCoord (C.toCoord x))) := by
    have hjoin : ∀ y' : Tan2, chartRawNormal C.profile y' =
        splitEquiv3.symm (WithLp.toLp 2 ((-1 : ℝ), gradient C.profile y')) := fun y' ↦ by
      rw [chartRawNormal, splitEquiv3, TauCeti.PDE.euclideanSplitEquiv_symm_apply]
      rfl
    simp_rw [hjoin]
    exact splitEquiv3.symm.toContinuousLinearMap.contDiff.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.contDiff.comp
        (contDiff_const.prodMk hG))
  have hfn : chartOutwardNormal C = fun x ↦
      C.rotation.symm ((Real.sqrt (1 +
        ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2))⁻¹ •
          chartRawNormal C.profile (tangentialCoord (C.toCoord x))) := rfl
  rw [hfn]
  exact C.rotation.symm.toContinuousLinearMap.contDiff.comp (hinv.smul hraw)

private lemma hasDerivAt_chartDefining {C : BoundaryGraphChart 3}
    (hψ : ContDiff ℝ 2 C.profile) (x v : Euclid3) :
    HasDerivAt
      (fun t : ℝ ↦ C.profile (tangentialCoord (C.toCoord (x + t • v))) -
        verticalCoord (C.toCoord (x + t • v)))
      (Real.sqrt (1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2) *
        ⟪chartOutwardNormal C x, v⟫_ℝ) 0 := by
  let g : Euclid3 → ℝ := fun w ↦
    C.profile (tangentialCoord (C.toCoord w)) - verticalCoord (C.toCoord w)
  let htanL : Euclid3 →L[ℝ] Tan2 :=
    (WithLp.sndL 2 ℝ ℝ Tan2).comp splitEquiv3.toContinuousLinearMap
  let hverL : Euclid3 →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ Tan2).comp splitEquiv3.toContinuousLinearMap
  have htanL_eq : ∀ w : Euclid3, htanL w = tangentialCoord w := fun w ↦
    TauCeti.PDE.snd_euclideanSplitEquiv (by omega : 0 < 3) w
  have hverL_eq : ∀ w : Euclid3, hverL w = verticalCoord w := fun w ↦
    TauCeti.PDE.fst_euclideanSplitEquiv (by omega : 0 < 3) w
  have hL_to : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
    have hto : C.toCoord = fun w ↦ C.rotation.toContinuousLinearMap w - C.rotation C.center :=
      funext fun w ↦ by rw [C.toCoord_apply, map_sub]; rfl
    rw [hto, hasFDerivAt_sub_const_iff]
    exact C.rotation.toContinuousLinearMap.hasFDerivAt
  have hψd : HasFDerivAt C.profile (fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
      (tangentialCoord (C.toCoord x)) :=
    ((hψ.differentiable (by decide)) _).hasFDerivAt
  have hg_fderiv : HasFDerivAt g
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
          (htanL.comp C.rotation.toContinuousLinearMap)) -
        (hverL.comp C.rotation.toContinuousLinearMap)) x := by
    have hg_eq : g = fun w ↦ C.profile (htanL (C.toCoord w)) - hverL (C.toCoord w) :=
      funext fun w ↦ by simp only [g, htanL_eq, hverL_eq]
    rw [hg_eq]
    have hψd' : HasFDerivAt C.profile (fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))
        (htanL (C.toCoord x)) := by rwa [htanL_eq]
    exact (hψd'.comp x (htanL.hasFDerivAt.comp x hL_to)).sub
      (hverL.hasFDerivAt.comp x hL_to)
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    rw [hasDerivAt_const_add_iff]
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const v
    rwa [one_smul] at h1
  have hpath0 : x + (0 : ℝ) • v = x := by simp
  have hg_fderiv0 : HasFDerivAt g
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
          (htanL.comp C.rotation.toContinuousLinearMap)) -
        (hverL.comp C.rotation.toContinuousLinearMap)) (x + (0 : ℝ) • v) := by
    rwa [hpath0]
  have hcomp := hg_fderiv0.comp_hasDerivAt (0 : ℝ) hpath
  have hval :
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
          (htanL.comp C.rotation.toContinuousLinearMap)) -
        (hverL.comp C.rotation.toContinuousLinearMap)) v =
      Real.sqrt (1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2) *
        ⟪chartOutwardNormal C x, v⟫_ℝ := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, htanL_eq, hverL_eq]
    have hrotv : C.rotation.toContinuousLinearMap v = C.rotation v := rfl
    rw [hrotv, ← inner_chartRawNormal_eq hψ _ (C.rotation v)]
    have hpos : 0 < Real.sqrt (1 + ‖gradient C.profile (tangentialCoord (C.toCoord x))‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [chartOutwardNormal, chartLocalNormal, map_smul, real_inner_smul_left,
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
      ← C.rotation.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [hval] at hcomp
  exact hcomp

/-- On any overlap of two $C^2$ boundary graph charts matching $\Omega_1$, the two outward unit
normals agree identically at every common boundary point. -/
private lemma chartOutwardNormal_eq_on_overlap {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) {C₁ C₂ : BoundaryGraphChart 3}
    (hψ₁ : ContDiff ℝ 2 C₁.profile) (hψ₂ : ContDiff ℝ 2 C₂.profile)
    (hm₁ : C₁.MatchesCylinder r₀ M Ω₁) (hm₂ : C₂.MatchesCylinder r₀ M Ω₁)
    {x : Euclid3} (hxF : x ∈ frontier Ω₁)
    (hx₁ : x ∈ ball C₁.center r₀) (hx₂ : x ∈ ball C₂.center r₀) :
    chartOutwardNormal C₁ x = chartOutwardNormal C₂ x := by
  let g₁ : Euclid3 → ℝ := fun w ↦
    C₁.profile (tangentialCoord (C₁.toCoord w)) - verticalCoord (C₁.toCoord w)
  let g₂ : Euclid3 → ℝ := fun w ↦
    C₂.profile (tangentialCoord (C₂.toCoord w)) - verticalCoord (C₂.toCoord w)
  have hg₁0 : g₁ x = 0 := by
    have hmem : x ∈ ball C₁.center r₀ ∩ frontier Ω₁ := ⟨hx₁, hxF⟩
    rw [C₁.inter_ball_frontier_eq hm₁ hr₀ hM] at hmem
    exact sub_eq_zero.mpr hmem.2.symm
  have hg₂0 : g₂ x = 0 := by
    have hmem : x ∈ ball C₂.center r₀ ∩ frontier Ω₁ := ⟨hx₂, hxF⟩
    rw [C₂.inter_ball_frontier_eq hm₂ hr₀ hM] at hmem
    exact sub_eq_zero.mpr hmem.2.symm
  have hmem_iff (C : BoundaryGraphChart 3) (hm : C.MatchesCylinder r₀ M Ω₁)
      {w : Euclid3} (hw : w ∈ ball C.center r₀) :
      w ∈ Ω₁ ↔ C.profile (tangentialCoord (C.toCoord w)) - verticalCoord (C.toCoord w) < 0 := by
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hw
    have hiff : C.toCoord w ∈ C.toCoord '' Ω₁ ∩ boundaryCylinder 3 r₀ M ↔
        C.toCoord w ∈ {y | y ∈ boundaryCylinder 3 r₀ M ∧
          C.profile (tangentialCoord y) < verticalCoord y} := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hm).1]
    simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, hcyl, and_true,
      mem_ofPred_eq, true_and] at hiff
    exact hiff.trans sub_lt_zero.symm
  have himp : ∀ v : Euclid3, ⟪chartOutwardNormal C₁ x, v⟫_ℝ < 0 →
      ⟪chartOutwardNormal C₂ x, v⟫_ℝ ≤ 0 := by
    intro v hv₁
    have hd₁ := hasDerivAt_chartDefining hψ₁ x v
    have hd₂ := hasDerivAt_chartDefining hψ₂ x v
    have hc₁ : 0 < Real.sqrt (1 + ‖gradient C₁.profile (tangentialCoord (C₁.toCoord x))‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hc₂ : 0 < Real.sqrt (1 + ‖gradient C₂.profile (tangentialCoord (C₂.toCoord x))‖ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hneg_slope :
        Real.sqrt (1 + ‖gradient C₁.profile (tangentialCoord (C₁.toCoord x))‖ ^ 2) *
          ⟪chartOutwardNormal C₁ x, v⟫_ℝ < 0 := mul_neg_of_pos_of_neg hc₁ hv₁
    have hioi : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
    have hslope₁ : Tendsto (fun t : ℝ ↦ (g₁ (x + t • v) - g₁ x) / t) (𝓝[>] 0)
        (𝓝 (Real.sqrt (1 + ‖gradient C₁.profile (tangentialCoord (C₁.toCoord x))‖ ^ 2) *
          ⟪chartOutwardNormal C₁ x, v⟫_ℝ)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hd₁).mono_left
        (nhdsWithin_mono (0 : ℝ) hioi)).congr fun t ↦ ?_
      simp only [g₁, slope_def_field, zero_smul, add_zero, sub_zero]
    have hslope₂ : Tendsto (fun t : ℝ ↦ (g₂ (x + t • v) - g₂ x) / t) (𝓝[>] 0)
        (𝓝 (Real.sqrt (1 + ‖gradient C₂.profile (tangentialCoord (C₂.toCoord x))‖ ^ 2) *
          ⟪chartOutwardNormal C₂ x, v⟫_ℝ)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hd₂).mono_left
        (nhdsWithin_mono (0 : ℝ) hioi)).congr fun t ↦ ?_
      simp only [g₂, slope_def_field, zero_smul, add_zero, sub_zero]
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hball₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ ball C₁.center r₀ :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by simpa using hx₁)))
    have hball₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ ball C₂.center r₀ :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by simpa using hx₂)))
    have hlt₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, (g₁ (x + t • v) - g₁ x) / t < 0 :=
      hslope₁.eventually (gt_mem_nhds hneg_slope)
    have hle₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, (g₂ (x + t • v) - g₂ x) / t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hball₁, hball₂, hlt₁] with t ht hb₁ hb₂ hq₁
      have ht_pos : 0 < t := ht
      have hg₁_lt : g₁ (x + t • v) < 0 := by
        rw [hg₁0, sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hq₁; exact hq₁
      have hΩ : x + t • v ∈ Ω₁ := (hmem_iff C₁ hm₁ hb₁).mpr hg₁_lt
      have hg₂_lt : g₂ (x + t • v) < 0 := (hmem_iff C₂ hm₂ hb₂).mp hΩ
      rw [hg₂0, sub_zero]
      exact (div_neg_of_neg_of_pos hg₂_lt ht_pos).le
    have hprod_le :
        Real.sqrt (1 + ‖gradient C₂.profile (tangentialCoord (C₂.toCoord x))‖ ^ 2) *
          ⟪chartOutwardNormal C₂ x, v⟫_ℝ ≤ 0 :=
      le_of_tendsto hslope₂ hle₂
    exact nonpos_of_mul_nonpos_right hprod_le hc₂
  by_contra hne
  let v := chartOutwardNormal C₂ x - chartOutwardNormal C₁ x
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have h1 : ‖chartOutwardNormal C₁ x‖ = 1 := norm_chartOutwardNormal C₁ x
  have h2 : ‖chartOutwardNormal C₂ x‖ = 1 := norm_chartOutwardNormal C₂ x
  have hexp : ‖v‖ ^ 2 = 2 - 2 * ⟪chartOutwardNormal C₁ x, chartOutwardNormal C₂ x⟫_ℝ := by
    rw [norm_sub_sq_real, h1, h2, real_inner_comm]; ring
  have hlt : ⟪chartOutwardNormal C₁ x, v⟫_ℝ < 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, h1]; linarith
  have hgt : 0 < ⟪chartOutwardNormal C₂ x, v⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, h2, real_inner_comm]; linarith
  linarith [himp v hlt]

private lemma fderivDivergence_eq_trace {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence F x = LinearMap.trace ℝ Euclid3 (fderiv ℝ F x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  have hbi : b.toBasis j = EuclideanSpace.single j 1 := by
    change b j = EuclideanSpace.single j 1
    ext i
    simp [b, EuclideanSpace.basisFun_apply, eq_comm]
  have hrepr : ∀ w : Euclid3, b.toBasis.repr w j = w j := fun w ↦ by
    change b.repr w j = w j
    simp [b]
  rw [hbi, hrepr]
  let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun y ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x hF.hasFDerivAt
  rw [hcomp.fderiv]; rfl

private lemma fderivDivergence_rotate_fromCoord (C : BoundaryGraphChart 3)
    {H : Euclid3 → Euclid3} (hH : ContDiff ℝ 1 H) (y : Euclid3) :
    fderivDivergence (fun w ↦ C.rotation (H (C.fromCoord w))) y =
      fderivDivergence H (C.fromCoord y) := by
  have hdiffH : DifferentiableAt ℝ H (C.fromCoord y) := hH.differentiable one_ne_zero _
  have hfrom : HasFDerivAt C.fromCoord C.rotation.symm.toContinuousLinearMap y := by
    have hfr : C.fromCoord = fun w ↦ C.center + C.rotation.symm.toContinuousLinearMap w :=
      funext fun w ↦ C.fromCoord_apply w
    rw [hfr, hasFDerivAt_const_add_iff]
    exact C.rotation.symm.toContinuousLinearMap.hasFDerivAt
  have hrot : HasFDerivAt (fun w ↦ C.rotation (H (C.fromCoord w)))
      (C.rotation.toContinuousLinearMap.comp
        ((fderiv ℝ H (C.fromCoord y)).comp C.rotation.symm.toContinuousLinearMap)) y :=
    C.rotation.toContinuousLinearMap.hasFDerivAt.comp y (hdiffH.hasFDerivAt.comp y hfrom)
  rw [fderivDivergence_eq_trace hrot.differentiableAt, hrot.fderiv,
    fderivDivergence_eq_trace hdiffH]
  change LinearMap.trace ℝ Euclid3
    (C.rotation.toLinearMap.comp
      ((fderiv ℝ H (C.fromCoord y)).toLinearMap.comp C.rotation.symm.toLinearMap)) = _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hinv : C.rotation.symm.toLinearMap.comp C.rotation.toLinearMap = LinearMap.id := by
    ext w; simp
  rw [hinv, LinearMap.comp_id]

private lemma integral_fderivDivergence_eq_zero_of_compact {F : Euclid3 → Euclid3}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, fderivDivergence F x = 0 := by
  have hcoord : ∀ j : Fin 3,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)) ∧
      ∫ x, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) = 0 := by
    intro j
    let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : ContDiff ℝ 1 (fun y ↦ F y j) := pj.contDiff.comp hF
    have hFjc : HasCompactSupport (fun y ↦ F y j) := hFc.comp_left (map_zero pj)
    have hcont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)) :=
      (hFj.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine ⟨hcont.integrable_of_hasCompactSupport (hFjc.fderiv_apply (𝕜 := ℝ) _),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hFj hFjc _⟩
  rw [show (fun x ↦ fderivDivergence F x) =
      fun x ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) from
        funext fun x ↦ fderivDivergence_apply F x,
    integral_finsetSum _ fun j _ ↦ (hcoord j).1]
  exact Finset.sum_eq_zero fun j _ ↦ (hcoord j).2

end LocalNormalAndTrace

section ChartDivergenceTheorem

private lemma setIntegral_sheared_halfSpace (ψ : Tan2 → ℝ) (hψ : Continuous ψ)
    {f : Split3 → ℝ} (_hf : Integrable f volume) :
    ∫ w in {w : Split3 | ψ w.snd < w.fst}, f w =
      ∫ (w : Split3) in TauCeti.normalHalfSpace (E := Tan2) 0,
        f (WithLp.toLp 2 (w.fst + ψ w.snd, w.snd)) := by
  have hmp_lp := WithLp.volume_preserving_toLp ℝ Tan2
  have hemb_lp : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Tan2 → Split3) :=
    (MeasurableEquiv.toLp 2 (ℝ × Tan2)).measurableEmbedding
  have h1 : (∫ w in {w : Split3 | ψ w.snd < w.fst}, f w) =
      ∫ p : ℝ × Tan2,
        ({p : ℝ × Tan2 | ψ p.2 < p.1}.indicator (fun p ↦ f (WithLp.toLp 2 p))) p := by
    have hmeas : MeasurableSet {w : Split3 | ψ w.snd < w.fst} :=
      (isOpen_lt (hψ.comp (WithLp.continuous_snd 2 ℝ Tan2))
        (WithLp.continuous_fst 2 ℝ Tan2)).measurableSet
    rw [← integral_indicator hmeas,
      ← hmp_lp.integral_comp hemb_lp ({w : Split3 | ψ w.snd < w.fst}.indicator f)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : ψ p.2 < p.1 <;> simp [hp]
  have h2 : (∫ (w : Split3) in TauCeti.normalHalfSpace (E := Tan2) 0,
        f (WithLp.toLp 2 (w.fst + ψ w.snd, w.snd))) =
      ∫ p : ℝ × Tan2,
        ({p : ℝ × Tan2 | (0 : ℝ) < p.1}.indicator
          (fun p ↦ f (WithLp.toLp 2 (p.1 + ψ p.2, p.2)))) p := by
    have hmeas : MeasurableSet (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3) :=
      (TauCeti.normalHalfSpace (E := Tan2) 0).isOpen.measurableSet
    rw [← integral_indicator hmeas,
      ← hmp_lp.integral_comp hemb_lp
        ((TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3).indicator
          fun (w : Split3) ↦ f (WithLp.toLp 2 (w.fst + ψ w.snd, w.snd)))]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : (0 : ℝ) < p.1 <;> simp [TauCeti.mem_normalHalfSpace, hp]
  let shearEquiv : ℝ × Tan2 ≃ᵐ ℝ × Tan2 :=
    { toFun := fun p ↦ (p.1 + ψ p.2, p.2)
      invFun := fun p ↦ (p.1 - ψ p.2, p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      measurable_toFun :=
        (measurable_fst.add (hψ.measurable.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_fst.sub (hψ.measurable.comp measurable_snd)).prodMk measurable_snd }
  have hshear_mp : MeasurePreserving shearEquiv volume volume := by
    refine ⟨shearEquiv.measurable, ?_⟩
    rw [Measure.volume_eq_prod]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply shearEquiv.measurable hs,
      Measure.prod_apply_symm (shearEquiv.measurable hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun y' ↦ ?_
    have hsec : MeasurableSet ((fun t : ℝ ↦ (t, y')) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMk measurable_const)
    have hpre : (fun t : ℝ ↦ (t, y')) ⁻¹' (shearEquiv ⁻¹' s) =
        (fun t : ℝ ↦ t + ψ y') ⁻¹' ((fun t : ℝ ↦ (t, y')) ⁻¹' s) := rfl
    simpa only [hpre, Measure.map_apply (measurable_add_const _) hsec] using
      congrArg (fun μ : Measure ℝ ↦ μ ((fun t : ℝ ↦ (t, y')) ⁻¹' s))
        (map_add_right_eq_self (volume : Measure ℝ) (ψ y'))
  rw [h1, h2, ← hshear_mp.integral_comp shearEquiv.measurableEmbedding
    ({p : ℝ × Tan2 | ψ p.2 < p.1}.indicator fun p ↦ f (WithLp.toLp 2 p))]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : (0 : ℝ) < p.1
  · have hlt : ψ p.2 < p.1 + ψ p.2 := by linarith
    simp [shearEquiv, hp, hlt]
  · have hnot : ¬ ψ p.2 < p.1 + ψ p.2 := by linarith
    simp [shearEquiv, hp, hnot]

/-- Classical divergence theorem on a single $C^2$ graph half-space for compactly supported $C^1$
vector fields. -/
private lemma integral_fderivDivergence_graphHalfSpace {ψ : Tan2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {H : Euclid3 → Euclid3} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H) :
    (∫ y in {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y}, fderivDivergence H y) =
      ∫ y in {y : Euclid3 | verticalCoord y = ψ (tangentialCoord y)},
        ⟪H y, chartLocalNormal ψ (tangentialCoord y)⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
  let S : Split3 → Split3 := fun w ↦ WithLp.toLp 2 (w.fst + ψ w.snd, w.snd)
  let Sinv : Split3 → Split3 := fun w ↦ WithLp.toLp 2 (w.fst - ψ w.snd, w.snd)
  have hS_inv : Function.LeftInverse Sinv S := fun w ↦ by
    apply WithLp.ofLp_injective 2; ext <;> simp [S, Sinv]
  have hS_rinv : Function.RightInverse Sinv S := fun w ↦ by
    apply WithLp.ofLp_injective 2; ext <;> simp [S, Sinv]
  let hS_homeo : Split3 ≃ₜ Split3 :=
    { toFun := S
      invFun := Sinv
      left_inv := hS_inv
      right_inv := hS_rinv
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Tan2).add (hψ.continuous.comp
          (WithLp.continuous_snd 2 ℝ Tan2))).prodMk (WithLp.continuous_snd 2 ℝ Tan2))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Tan2).sub (hψ.continuous.comp
          (WithLp.continuous_snd 2 ℝ Tan2))).prodMk (WithLp.continuous_snd 2 ℝ Tan2)) }
  let sndL : Split3 →L[ℝ] Tan2 := WithLp.sndL 2 ℝ ℝ Tan2
  let fstL : Split3 →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ Tan2
  have hS_cd : ContDiff ℝ 2 S :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.contDiff.comp
      ((fstL.contDiff.add (hψ.comp sndL.contDiff)).prodMk sndL.contDiff)
  let K : Split3 → Euclid3 := fun w ↦ H (splitEquiv3.symm w)
  have hK_cd : ContDiff ℝ 1 K := hH.comp splitEquiv3.symm.toContinuousLinearMap.contDiff
  have hKc : HasCompactSupport K := hHc.comp_homeomorph splitEquiv3.symm.toHomeomorph
  let g : Fin 3 → Split3 → ℝ := fun j w ↦ K (S w) j
  have hg_cd : ∀ j : Fin 3, ContDiff ℝ 1 (g j) := fun j ↦
    (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff.comp
      (hK_cd.comp (hS_cd.of_le (by decide)))
  have hgc : ∀ j : Fin 3, HasCompactSupport (g j) := fun j ↦
    (hKc.comp_homeomorph hS_homeo).comp_left (map_zero (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ))
  let dψ : Fin 2 → Tan2 → ℝ := fun i y' ↦ fderiv ℝ ψ y' (EuclideanSpace.single i 1)
  have hdψ_cd : ∀ i : Fin 2, ContDiff ℝ 1 (dψ i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
      (hψ.fderiv_right (by norm_num))
  let gPerp : Split3 → ℝ := fun w ↦
    g 2 w - dψ 0 w.snd * g 0 w - dψ 1 w.snd * g 1 w
  have hgPerp_cd : ContDiff ℝ 1 gPerp :=
    ((hg_cd 2).sub (((hdψ_cd 0).comp sndL.contDiff).mul (hg_cd 0))).sub
      (((hdψ_cd 1).comp sndL.contDiff).mul (hg_cd 1))
  have hgPerp_c : HasCompactSupport gPerp :=
    ((hgc 2).sub (hgc 0).mul_left).sub (hgc 1).mul_left
  let e0 : Split3 := WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single 0 1)
  let e1 : Split3 := WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single 1 1)
  let e2 : Split3 := WithLp.toLp 2 ((1 : ℝ), (0 : Tan2))
  have hfst_symm (w : Split3) : verticalCoord (splitEquiv3.symm w) = w.fst := by
    simpa [splitEquiv3] using
      (TauCeti.PDE.fst_euclideanSplitEquiv (by omega : 0 < 3) (splitEquiv3.symm w)).symm
  have hsnd_symm (w : Split3) : tangentialCoord (splitEquiv3.symm w) = w.snd := by
    simpa [splitEquiv3] using
      (TauCeti.PDE.snd_euclideanSplitEquiv (by omega : 0 < 3) (splitEquiv3.symm w)).symm
  have hsplit_e0 : splitEquiv3.symm e0 = EuclideanSpace.single 0 1 := by
    apply splitEquiv3.injective
    rw [splitEquiv3.apply_symm_apply, splitEquiv3, TauCeti.PDE.euclideanSplitEquiv_def]
    apply WithLp.ofLp_injective 2; ext1
    · simp [e0]
    · ext i; fin_cases i <;> simp [e0]
  have hsplit_e1 : splitEquiv3.symm e1 = EuclideanSpace.single 1 1 := by
    apply splitEquiv3.injective
    rw [splitEquiv3.apply_symm_apply, splitEquiv3, TauCeti.PDE.euclideanSplitEquiv_def]
    apply WithLp.ofLp_injective 2; ext1
    · simp [e1]
    · ext i; fin_cases i <;> simp [e1]
  have hsplit_e2 : splitEquiv3.symm e2 = EuclideanSpace.single 2 1 := by
    apply splitEquiv3.injective
    rw [splitEquiv3.apply_symm_apply, splitEquiv3, TauCeti.PDE.euclideanSplitEquiv_def]
    apply WithLp.ofLp_injective 2; ext1
    · simp [e2]
    · ext i; fin_cases i <;> simp [e2]
  -- Exact pointwise cofactor / Piola identity
  have hpiola : ∀ w : Split3,
      fderivDivergence H (splitEquiv3.symm (S w)) =
        fderiv ℝ (g 0) w e0 + fderiv ℝ (g 1) w e1 + fderiv ℝ gPerp w e2 := by
    intro w
    have hS_fderiv : HasFDerivAt S
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.comp
          ((fstL + (fderiv ℝ ψ w.snd).comp sndL).prod sndL)) w := by
      have hψd : HasFDerivAt ψ (fderiv ℝ ψ w.snd) w.snd :=
        ((hψ.differentiable (by decide)) w.snd).hasFDerivAt
      have h1 : HasFDerivAt (fun z : Split3 ↦ z.fst + ψ z.snd)
          (fstL + (fderiv ℝ ψ w.snd).comp sndL) w :=
        fstL.hasFDerivAt.add (hψd.comp w sndL.hasFDerivAt)
      let eqv := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap
      exact eqv.hasFDerivAt.comp w (h1.prodMk sndL.hasFDerivAt)
    have hdg : ∀ (j : Fin 3) (v : Split3),
        fderiv ℝ (g j) w v =
          fderiv ℝ (fun y ↦ H y j) (splitEquiv3.symm (S w))
            (splitEquiv3.symm (WithLp.toLp 2 (v.fst + fderiv ℝ ψ w.snd v.snd, v.snd))) := by
      intro j v
      let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
      have hHj : DifferentiableAt ℝ (fun y ↦ H y j) (splitEquiv3.symm (S w)) :=
        (pj.contDiff.comp hH).differentiable one_ne_zero _
      have hcomp := (hHj.hasFDerivAt.comp (S w)
        splitEquiv3.symm.toContinuousLinearMap.hasFDerivAt).comp w hS_fderiv
      have hg_eq : g j = ((fun y ↦ H y j) ∘ ⇑splitEquiv3.symm) ∘ S := rfl
      rw [hg_eq, hcomp.fderiv]
      rfl
    have hdg_e2 : ∀ j : Fin 3,
        fderiv ℝ (g j) w e2 =
          fderiv ℝ (fun y ↦ H y j) (splitEquiv3.symm (S w)) (EuclideanSpace.single 2 1) := by
      intro j; rw [hdg j e2]; simp [e2, hsplit_e2]
    have hdg_e0 : fderiv ℝ (g 0) w e0 =
        fderiv ℝ (fun y ↦ H y 0) (splitEquiv3.symm (S w)) (EuclideanSpace.single 0 1) +
        dψ 0 w.snd * fderiv ℝ (g 0) w e2 := by
      rw [hdg 0 e0, hdg_e2 0]
      have hv : WithLp.toLp 2 (e0.fst + fderiv ℝ ψ w.snd e0.snd, e0.snd) =
          e0 + dψ 0 w.snd • e2 := by
        apply WithLp.ofLp_injective 2; ext <;> simp [e0, e2, dψ]
      rw [hv, map_add, map_smul, hsplit_e0, hsplit_e2, map_add, map_smul, smul_eq_mul]
    have hdg_e1 : fderiv ℝ (g 1) w e1 =
        fderiv ℝ (fun y ↦ H y 1) (splitEquiv3.symm (S w)) (EuclideanSpace.single 1 1) +
        dψ 1 w.snd * fderiv ℝ (g 1) w e2 := by
      rw [hdg 1 e1, hdg_e2 1]
      have hv : WithLp.toLp 2 (e1.fst + fderiv ℝ ψ w.snd e1.snd, e1.snd) =
          e1 + dψ 1 w.snd • e2 := by
        apply WithLp.ofLp_injective 2; ext <;> simp [e1, e2, dψ]
      rw [hv, map_add, map_smul, hsplit_e1, hsplit_e2, map_add, map_smul, smul_eq_mul]
    have hdψ_e2 : ∀ i : Fin 2, fderiv ℝ (dψ i ∘ WithLp.snd) w e2 = 0 := by
      intro i
      have hdiff : DifferentiableAt ℝ (dψ i) w.snd := (hdψ_cd i).differentiable one_ne_zero _
      have hcomp := hdiff.hasFDerivAt.comp w sndL.hasFDerivAt
      rw [hcomp.fderiv]
      change fderiv ℝ (dψ i) w.snd (0 : Tan2) = 0
      simp
    have hdgPerp : fderiv ℝ gPerp w e2 =
        fderiv ℝ (g 2) w e2 - dψ 0 w.snd * fderiv ℝ (g 0) w e2 -
          dψ 1 w.snd * fderiv ℝ (g 1) w e2 := by
      have h0d := (hg_cd 0).differentiable one_ne_zero w
      have h1d := (hg_cd 1).differentiable one_ne_zero w
      have h2d := (hg_cd 2).differentiable one_ne_zero w
      have hp0 : DifferentiableAt ℝ (dψ 0 ∘ WithLp.snd) w :=
        ((hdψ_cd 0).comp sndL.contDiff).differentiable one_ne_zero w
      have hp1 : DifferentiableAt ℝ (dψ 1 ∘ WithLp.snd) w :=
        ((hdψ_cd 1).comp sndL.contDiff).differentiable one_ne_zero w
      have hfd := ((h2d.hasFDerivAt.sub (hp0.hasFDerivAt.fun_mul h0d.hasFDerivAt)).sub
        (hp1.hasFDerivAt.fun_mul h1d.hasFDerivAt)).fderiv
      have hgP_eq : gPerp =
          (g 2 - fun i ↦ (dψ 0 ∘ WithLp.snd) i * g 0 i) -
            fun i ↦ (dψ 1 ∘ WithLp.snd) i * g 1 i := rfl
      rw [hgP_eq, hfd]
      simp only [sub_apply, add_apply, smul_apply, Function.comp_apply, smul_eq_mul, hdψ_e2,
        mul_zero, add_zero]
    rw [fderivDivergence_apply, Fin.sum_univ_three, hdg_e0, hdg_e1, hdgPerp, hdg_e2 2]
    ring
  -- Move the bulk integral to `Split3`, shear to `normalHalfSpace 0`, and integrate by parts
  have hdiv_cont : Continuous (fderivDivergence H) := by
    rw [fderivDivergence_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff.comp hH).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hdiv_supp : HasCompactSupport (fderivDivergence H) := by
    refine HasCompactSupport.of_support_subset_isCompact hHc.isCompact fun x hx ↦ ?_
    by_contra hnot
    apply hx
    rw [fderivDivergence_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsub : tsupport (fun y ↦ H y j) ⊆ tsupport H :=
      tsupport_comp_subset (map_zero (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) H
    rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hnot (hsub hm)]
    simp
  have hdiv_int : Integrable (fun w : Split3 ↦ fderivDivergence H (splitEquiv3.symm w)) :=
    (hdiv_cont.comp splitEquiv3.symm.continuous).integrable_of_hasCompactSupport
      (hdiv_supp.comp_homeomorph splitEquiv3.symm.toHomeomorph)
  have hbulk1 :
      (∫ y in {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y}, fderivDivergence H y) =
        ∫ w in {w : Split3 | ψ w.snd < w.fst}, fderivDivergence H (splitEquiv3.symm w) := by
    have hmp := splitEquiv3.symm.measurePreserving
    have himg : splitEquiv3.symm '' {w : Split3 | ψ w.snd < w.fst} =
        {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y} := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        change ψ (tangentialCoord (splitEquiv3.symm w)) < verticalCoord (splitEquiv3.symm w)
        rw [hsnd_symm, hfst_symm]; exact hw
      · intro hy
        refine ⟨splitEquiv3 y, ?_, splitEquiv3.symm_apply_apply y⟩
        change ψ (splitEquiv3 y).snd < (splitEquiv3 y).fst
        rw [splitEquiv3, TauCeti.PDE.snd_euclideanSplitEquiv, TauCeti.PDE.fst_euclideanSplitEquiv]
        exact hy
    rw [← himg]
    exact hmp.setIntegral_image_emb splitEquiv3.symm.toHomeomorph.measurableEmbedding
      (fderivDivergence H) _
  have hbulk2 :
      (∫ w in {w : Split3 | ψ w.snd < w.fst}, fderivDivergence H (splitEquiv3.symm w)) =
        ∫ w in TauCeti.normalHalfSpace (E := Tan2) 0,
          fderivDivergence H (splitEquiv3.symm (S w)) :=
    setIntegral_sheared_halfSpace ψ hψ.continuous hdiv_int
  have hint_df (f : Split3 → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (v : Split3) :
      IntegrableOn (fun w ↦ fderiv ℝ f w v) (TauCeti.normalHalfSpace (E := Tan2) 0) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) v)).integrableOn
  have hbulk3 :
      (∫ w in TauCeti.normalHalfSpace (E := Tan2) 0,
          fderivDivergence H (splitEquiv3.symm (S w))) =
        -∫ y' : Tan2, gPerp (WithLp.toLp 2 (0, y')) := by
    have h01 : IntegrableOn (fun w ↦ fderiv ℝ (g 0) w e0 + fderiv ℝ (g 1) w e1)
        (TauCeti.normalHalfSpace (E := Tan2) 0) :=
      (hint_df _ (hg_cd 0) (hgc 0) e0).add (hint_df _ (hg_cd 1) (hgc 1) e1)
    rw [integral_congr_ae (Eventually.of_forall hpiola),
      integral_add h01 (hint_df _ hgPerp_cd hgPerp_c e2),
      integral_add (hint_df _ (hg_cd 0) (hgc 0) e0) (hint_df _ (hg_cd 1) (hgc 1) e1),
      TauCeti.setIntegral_normalHalfSpace_fderiv_apply (hg_cd 0) (hgc 0) 0 e0,
      TauCeti.setIntegral_normalHalfSpace_fderiv_apply (hg_cd 1) (hgc 1) 0 e1,
      TauCeti.setIntegral_normalHalfSpace_fderiv_apply hgPerp_cd hgPerp_c 0 e2]
    simp [e0, e1, e2]
  -- Match the boundary integral using the area formula on normal graphs
  have hneg_gPerp : ∀ y' : Tan2,
      -gPerp (WithLp.toLp 2 (0, y')) =
        Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2) *
          ⟪H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')),
            chartLocalNormal ψ y'⟫_ℝ := by
    intro y'
    have hpt : S (WithLp.toLp 2 (0, y')) = TauCeti.normalGraphEmbedding ψ y' := by
      apply WithLp.ofLp_injective 2; ext1
      · change 0 + ψ y' = (TauCeti.normalGraphEmbedding ψ y').fst
        rw [zero_add, TauCeti.normalGraphEmbedding_fst]
      · change y' = (TauCeti.normalGraphEmbedding ψ y').snd
        rw [TauCeti.normalGraphEmbedding_snd]
    have hpos : 0 < Real.sqrt (1 + ‖gradient ψ y'‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← norm_gradient_eq_norm_fderiv, chartLocalNormal, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, real_inner_comm,
      inner_chartRawNormal_eq hψ y']
    have hK_eq : K (S (WithLp.toLp 2 (0, y'))) =
        H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) := by rw [hpt]
    have htan_eq : fderiv ℝ ψ y' (tangentialCoord (H (splitEquiv3.symm
          (TauCeti.normalGraphEmbedding ψ y')))) =
        dψ 0 y' * H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 0 +
        dψ 1 y' * H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 1 := by
      have hdecomp : tangentialCoord (H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y'))) =
          H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 0 • EuclideanSpace.single 0 1 +
          H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 1 •
            EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [dψ]; ring
    rw [htan_eq]
    have hg0 : g 0 (WithLp.toLp 2 (0, y')) =
        H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 0 := by
      change K (S (WithLp.toLp 2 (0, y'))) 0 = _; rw [hK_eq]
    have hg1 : g 1 (WithLp.toLp 2 (0, y')) =
        H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 1 := by
      change K (S (WithLp.toLp 2 (0, y'))) 1 = _; rw [hK_eq]
    have hg2 : g 2 (WithLp.toLp 2 (0, y')) =
        H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 2 := by
      change K (S (WithLp.toLp 2 (0, y'))) 2 = _; rw [hK_eq]
    have hv : verticalCoord (H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y'))) =
        H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) 2 := by
      simp
    change -(g 2 (WithLp.toLp 2 (0, y')) - dψ 0 y' * g 0 (WithLp.toLp 2 (0, y')) -
      dψ 1 y' * g 1 (WithLp.toLp 2 (0, y'))) = _
    rw [hg0, hg1, hg2, hv]; ring
  have hbd1 : (-∫ y' : Tan2, gPerp (WithLp.toLp 2 (0, y'))) =
      ∫ y' in (univ : Set Tan2), Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2) •
        ⟪H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')),
          chartLocalNormal ψ (TauCeti.normalGraphEmbedding ψ y').snd⟫_ℝ := by
    rw [Measure.restrict_univ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    dsimp only
    rw [TauCeti.normalGraphEmbedding_snd, smul_eq_mul]
    exact hneg_gPerp y'
  have hbd2 :
      (∫ y' in (univ : Set Tan2), Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2) •
          ⟪H (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')),
            chartLocalNormal ψ (TauCeti.normalGraphEmbedding ψ y').snd⟫_ℝ) =
        ∫ w in TauCeti.normalGraphEmbedding ψ '' (univ : Set Tan2),
          ⟪H (splitEquiv3.symm w), chartLocalNormal ψ w.snd⟫_ℝ ∂(μHE[2] : Measure Split3) := by
    have hfr : Module.finrank ℝ Tan2 = 2 := finrank_euclideanSpace_fin
    simpa only [hfr] using
      (TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
        MeasurableSet.univ (fun x _ ↦ (hψ.differentiable (by decide)) x)
        (fun w ↦ ⟪H (splitEquiv3.symm w), chartLocalNormal ψ w.snd⟫_ℝ)).symm
  have hbd3 :
      (∫ w in TauCeti.normalGraphEmbedding ψ '' (univ : Set Tan2),
          ⟪H (splitEquiv3.symm w), chartLocalNormal ψ w.snd⟫_ℝ ∂(μHE[2] : Measure Split3)) =
        ∫ y in {y : Euclid3 | verticalCoord y = ψ (tangentialCoord y)},
          ⟪H y, chartLocalNormal ψ (tangentialCoord y)⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
    have hmp_H : MeasurePreserving splitEquiv3.symm
        (μHE[2] : Measure Split3) (μHE[2] : Measure Euclid3) :=
      ⟨splitEquiv3.symm.continuous.measurable, by
        refine Measure.ext fun s hs ↦ ?_
        rw [Measure.map_apply splitEquiv3.symm.continuous.measurable hs]
        have hpre : splitEquiv3.symm ⁻¹' s = splitEquiv3 '' s := by
          ext w; simp only [mem_preimage, mem_image]
          exact ⟨fun hw ↦ ⟨splitEquiv3.symm w, hw, splitEquiv3.apply_symm_apply w⟩,
            by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [hpre, splitEquiv3.isometry.euclideanHausdorffMeasure_image]⟩
    have himg : splitEquiv3.symm '' (TauCeti.normalGraphEmbedding ψ '' univ) =
        {y : Euclid3 | verticalCoord y = ψ (tangentialCoord y)} := by
      ext y; constructor
      · rintro ⟨w, ⟨y', -, rfl⟩, rfl⟩
        change verticalCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')) =
          ψ (tangentialCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding ψ y')))
        rw [hfst_symm, hsnd_symm, TauCeti.normalGraphEmbedding_fst,
          TauCeti.normalGraphEmbedding_snd]
      · intro hy
        refine ⟨TauCeti.normalGraphEmbedding ψ (tangentialCoord y),
          ⟨tangentialCoord y, mem_univ _, rfl⟩, ?_⟩
        apply splitEquiv3.injective
        rw [splitEquiv3.apply_symm_apply]
        apply WithLp.ofLp_injective 2; ext1
        · change (TauCeti.normalGraphEmbedding ψ (tangentialCoord y)).fst = (splitEquiv3 y).fst
          rw [TauCeti.normalGraphEmbedding_fst, splitEquiv3, TauCeti.PDE.fst_euclideanSplitEquiv]
          exact hy.symm
        · change (TauCeti.normalGraphEmbedding ψ (tangentialCoord y)).snd = (splitEquiv3 y).snd
          rw [TauCeti.normalGraphEmbedding_snd, splitEquiv3, TauCeti.PDE.snd_euclideanSplitEquiv]
    have hgraph_eq : TauCeti.normalGraphEmbedding ψ '' (univ : Set Tan2) =
        {w : Split3 | w.fst = ψ w.snd} := by
      ext w; simp only [mem_image, mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨y', rfl⟩
        rw [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]
      · intro hw
        refine ⟨w.snd, ?_⟩
        apply WithLp.ofLp_injective 2; ext1
        · change (TauCeti.normalGraphEmbedding ψ w.snd).fst = w.fst
          rw [TauCeti.normalGraphEmbedding_fst, hw]
        · change (TauCeti.normalGraphEmbedding ψ w.snd).snd = w.snd
          rw [TauCeti.normalGraphEmbedding_snd]
    have hmeas_g : MeasurableSet (TauCeti.normalGraphEmbedding ψ '' (univ : Set Tan2)) := by
      rw [hgraph_eq]
      exact (isClosed_eq (WithLp.continuous_fst 2 ℝ Tan2)
        (hψ.continuous.comp (WithLp.continuous_snd 2 ℝ Tan2))).measurableSet
    rw [← himg, hmp_H.setIntegral_image_emb splitEquiv3.symm.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun hmeas_g fun w _ ↦ ?_
    rw [hsnd_symm]
  rw [hbulk1, hbulk2, hbulk3, hbd1, hbd2, hbd3]

private lemma setIntegral_eq_of_inter_ball_eq {μ : Measure Euclid3} {A B : Set Euclid3}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {c : Euclid3} {r : ℝ}
    (hAB : A ∩ ball c r = B ∩ ball c r) {f : Euclid3 → ℝ}
    (hf : ∀ y, y ∉ ball c r → f y = 0) :
    (∫ y in A, f y ∂μ) = ∫ y in B, f y ∂μ := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  congr 1
  ext y
  by_cases hy : y ∈ ball c r
  · have hiff : y ∈ A ↔ y ∈ B := by
      have := Set.ext_iff.mp hAB y
      simpa [hy] using this
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, indicator_of_mem (hiff.mp hyA)]
    · rw [indicator_of_notMem hyA, indicator_of_notMem (mt hiff.mpr hyA)]
  · by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB, hf y hy]

/-- Divergence theorem on $\Omega_1$ for a $C_c^1$ vector field supported in a single $C^2$ chart
ball $B(C.\mathrm{center}, r_0)$. -/
private lemma integral_fderivDivergence_chartPatch {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hΩ₁ : IsOpen Ω₁) (hr₀ : 0 < r₀) (hM : 0 ≤ M) {C : BoundaryGraphChart 3}
    (hψ : ContDiff ℝ 2 C.profile) (hm : C.MatchesCylinder r₀ M Ω₁)
    {H : Euclid3 → Euclid3} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H)
    (hsupp : tsupport H ⊆ ball C.center r₀) :
    (∫ x in Ω₁, fderivDivergence H x) =
      ∫ x in frontier Ω₁, ⟪H x, chartOutwardNormal C x⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
  let H' : Euclid3 → Euclid3 := fun y ↦ C.rotation (H (C.fromCoord y))
  have hH' : ContDiff ℝ 1 H' := by
    have hEq : H' = fun y ↦ C.rotation (H (C.center + C.rotation.symm y)) :=
      funext fun y ↦ by simp only [H', C.fromCoord_apply]
    rw [hEq]
    exact C.rotation.toContinuousLinearMap.contDiff.comp
      (hH.comp (contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff))
  let e_aff : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 :=
    (AffineIsometryEquiv.constVAdd ℝ Euclid3 (-C.center)).trans C.rotation.toAffineIsometryEquiv
  have he_to : ∀ x, e_aff x = C.toCoord x := fun x ↦ by
    simp [e_aff, BoundaryGraphChart.toCoord_apply, vadd_eq_add, sub_eq_add_neg, add_comm]
  have he_from : ∀ y, e_aff.symm y = C.fromCoord y := fun y ↦ by
    refine e_aff.symm_apply_eq.mpr ?_
    rw [he_to, C.toCoord_fromCoord]
  have hH'c : HasCompactSupport H' := by
    have hEq : H' = fun y ↦ C.rotation (H (e_aff.symm y)) :=
      funext fun y ↦ by simp only [H', he_from]
    rw [hEq]
    exact (hHc.comp_homeomorph e_aff.symm.toHomeomorph).comp_left (map_zero C.rotation)
  have hnot_tsupp : ∀ y, y ∉ ball (0 : Euclid3) r₀ → C.fromCoord y ∉ tsupport H := by
    intro y hy ht
    have hb := hsupp ht
    rw [mem_ball, dist_eq_norm] at hb hy
    have hny : ‖y‖ = ‖C.fromCoord y - C.center‖ := by
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
    simp [hny] at hy; linarith
  have hH'_zero_out : ∀ y, y ∉ ball (0 : Euclid3) r₀ → H' y = 0 := fun y hy ↦ by
    simp [H', image_eq_zero_of_notMem_tsupport (hnot_tsupp y hy)]
  have hdiv'_zero_out : ∀ y, y ∉ ball (0 : Euclid3) r₀ → fderivDivergence H' y = 0 := fun y hy ↦ by
    rw [fderivDivergence_rotate_fromCoord C hH y, fderivDivergence_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsub : tsupport (fun w ↦ H w j) ⊆ tsupport H :=
      tsupport_comp_subset (map_zero (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) H
    rw [fderiv_of_notMem_tsupport ℝ fun hmj ↦ hnot_tsupp y hy (hsub hmj)]
    simp
  have hmp_vol : MeasurePreserving e_aff.symm volume volume := by
    have heq : (e_aff.symm : Euclid3 → Euclid3) = fun y ↦ C.center + C.rotation.symm y :=
      funext fun y ↦ by rw [he_from, C.fromCoord_apply]
    rw [heq]
    exact (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving
  have hmp_H2 : MeasurePreserving e_aff.symm
      (μHE[2] : Measure Euclid3) (μHE[2] : Measure Euclid3) :=
    ⟨e_aff.symm.continuous.measurable, by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply e_aff.symm.continuous.measurable hs]
      have hpre : e_aff.symm ⁻¹' s = e_aff '' s := by
        ext y; simp only [mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨e_aff.symm y, hy, e_aff.apply_symm_apply y⟩,
          by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      rw [hpre, e_aff.isometry.euclideanHausdorffMeasure_image]⟩
  have hsub_cyl : ball (0 : Euclid3) r₀ ⊆ boundaryCylinder 3 r₀ M := fun y hy ↦ by
    have hfb : C.fromCoord y ∈ ball C.center r₀ := by
      rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply,
        add_sub_cancel_left, C.rotation.symm.norm_map]
      simpa [mem_ball] using hy
    simpa [C.toCoord_fromCoord] using C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hfb
  have hmeas_toΩ : MeasurableSet (C.toCoord '' Ω₁) := by
    have hpre : C.toCoord '' Ω₁ = e_aff.symm ⁻¹' Ω₁ := by
      ext y; simp [he_from, C.mem_image_toCoord]
    rw [hpre]; exact (hΩ₁.preimage e_aff.symm.continuous).measurableSet
  have hmeas_toF : MeasurableSet (C.toCoord '' frontier Ω₁) := by
    have hpre : C.toCoord '' frontier Ω₁ = e_aff.symm ⁻¹' frontier Ω₁ := by
      ext y; simp [he_from, C.mem_image_toCoord]
    rw [hpre]; exact (isClosed_frontier.preimage e_aff.symm.continuous).measurableSet
  have htan_cont : Continuous (tangentialCoord : Euclid3 → Tan2) := by
    rw [show (tangentialCoord : Euclid3 → Tan2) = WithLp.snd ∘ splitEquiv3 from
      funext fun y ↦ (TauCeti.PDE.snd_euclideanSplitEquiv (by omega : 0 < 3) y).symm]
    exact (WithLp.continuous_snd 2 ℝ Tan2).comp splitEquiv3.continuous
  have hmeas_graphΩ :
      MeasurableSet {y : Euclid3 | C.profile (tangentialCoord y) < verticalCoord y} :=
    (isOpen_lt (hψ.continuous.comp htan_cont) (continuous_verticalCoord 3)).measurableSet
  have hmeas_graphF :
      MeasurableSet {y : Euclid3 | verticalCoord y = C.profile (tangentialCoord y)} :=
    (isClosed_eq (continuous_verticalCoord 3) (hψ.continuous.comp htan_cont)).measurableSet
  have hbulk_rot : (∫ x in Ω₁, fderivDivergence H x) =
      ∫ y in C.toCoord '' Ω₁, fderivDivergence H' y := by
    have himg : e_aff.symm '' (C.toCoord '' Ω₁) = Ω₁ := by
      ext x; simp only [mem_image, he_from]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
        fun hx ↦ ⟨C.toCoord x, ⟨x, hx, rfl⟩, C.fromCoord_toCoord x⟩⟩
    nth_rw 1 [← himg]
    rw [hmp_vol.setIntegral_image_emb e_aff.symm.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun hmeas_toΩ fun y _ ↦ ?_
    rw [he_from, fderivDivergence_rotate_fromCoord C hH y]
  have hbulk_inter : C.toCoord '' Ω₁ ∩ ball (0 : Euclid3) r₀ =
      {y : Euclid3 | C.profile (tangentialCoord y) < verticalCoord y} ∩ ball (0 : Euclid3) r₀ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩
      have hm' : y ∈ C.toCoord '' Ω₁ ∩ boundaryCylinder 3 r₀ M := ⟨h1, hsub_cyl h2⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hm).1] at hm'
      exact ⟨hm'.2, h2⟩
    · rintro ⟨h1, h2⟩
      have hm' : y ∈ {w | w ∈ boundaryCylinder 3 r₀ M ∧
          C.profile (tangentialCoord w) < verticalCoord w} := ⟨hsub_cyl h2, h1⟩
      rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hm).1] at hm'
      exact ⟨hm'.1, h2⟩
  have hbd_rot :
      (∫ x in frontier Ω₁, ⟪H x, chartOutwardNormal C x⟫_ℝ ∂(μHE[2] : Measure Euclid3)) =
        ∫ y in C.toCoord '' frontier Ω₁,
          ⟪H' y, chartLocalNormal C.profile (tangentialCoord y)⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
    have himg : e_aff.symm '' (C.toCoord '' frontier Ω₁) = frontier Ω₁ := by
      ext x; simp only [mem_image, he_from]
      exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
        fun hx ↦ ⟨C.toCoord x, ⟨x, hx, rfl⟩, C.fromCoord_toCoord x⟩⟩
    nth_rw 1 [← himg]
    rw [hmp_H2.setIntegral_image_emb e_aff.symm.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun hmeas_toF fun y _ ↦ ?_
    rw [he_from, chartOutwardNormal, C.toCoord_fromCoord]
    simpa [H'] using (C.rotation.inner_map_map (H (C.fromCoord y))
      (C.rotation.symm (chartLocalNormal C.profile (tangentialCoord y)))).symm
  have hbd_inter : C.toCoord '' frontier Ω₁ ∩ ball (0 : Euclid3) r₀ =
      {y : Euclid3 | verticalCoord y = C.profile (tangentialCoord y)} ∩ ball (0 : Euclid3) r₀ := by
    ext y; constructor
    · rintro ⟨h1, h2⟩
      have hm' : y ∈ C.toCoord '' frontier Ω₁ ∩ boundaryCylinder 3 r₀ M := ⟨h1, hsub_cyl h2⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hm).2] at hm'
      exact ⟨hm'.2, h2⟩
    · rintro ⟨h1, h2⟩
      have hm' : y ∈ {w | w ∈ boundaryCylinder 3 r₀ M ∧
          verticalCoord w = C.profile (tangentialCoord w)} := ⟨hsub_cyl h2, h1⟩
      rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hm).2] at hm'
      exact ⟨hm'.1, h2⟩
  rw [hbulk_rot,
    setIntegral_eq_of_inter_ball_eq hmeas_toΩ hmeas_graphΩ hbulk_inter hdiv'_zero_out,
    integral_fderivDivergence_graphHalfSpace hψ hH' hH'c,
    ← setIntegral_eq_of_inter_ball_eq hmeas_toF hmeas_graphF hbd_inter
      fun y hy ↦ by simp [hH'_zero_out y hy],
    ← hbd_rot]

end ChartDivergenceTheorem

section GlobalGaussGreenAndUniqueness

/-- **Global $C^2$ Gauss--Green divergence theorem**: every bounded open domain $\Omega_1 \subset
\mathbb{R}^3$ with uniformly $C^{2,0}$ boundary admits a compactly supported $C^1$ outward unit
normal field $\tilde{\nu}$ satisfying $\int_{\Omega_1} \mathrm{div}\,F =
\int_{\partial\Omega_1} \langle F, \tilde{\nu}\rangle\, d\mu_{\mathrm{HE}}^2$ for all
$F \in C^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem exists_contDiff_outwardNormal_and_gaussGreen
    {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω₁) (hC2 : HasCkHolderBoundary 2 0 r₀ M Ω₁) :
    ∃ ν : Euclid3 → Euclid3,
      ContDiff ℝ 1 ν ∧ HasCompactSupport ν ∧
      (∀ x ∈ frontier Ω₁, ‖ν x‖ = 1) ∧
      ∀ F : Euclid3 → Euclid3, ContDiff ℝ 1 F →
        (∫ x in Ω₁, fderivDivergence F x) =
          ∫ x in frontier Ω₁, ⟪F x, ν x⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
  classical
  rcases hasCkHolderBoundary_iff.mp hC2 with ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  have hF_cpt : IsCompact (frontier Ω₁) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  have hcover : frontier Ω₁ ⊆ ⋃ z ∈ frontier Ω₁, ball z r₀ :=
    fun z hz ↦ mem_biUnion hz (mem_ball_self hr₀)
  obtain ⟨t_set, ht_sub_set, ht_fin, ht_cov_set⟩ := hF_cpt.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := r₀)) hcover
  let t : Finset Euclid3 := ht_fin.toFinset
  have ht_sub : ∀ z ∈ t, z ∈ frontier Ω₁ := fun z hz ↦ ht_sub_set (ht_fin.mem_toFinset.mp hz)
  have ht_cov : frontier Ω₁ ⊆ ⋃ z ∈ t, ball z r₀ := fun x hx ↦ by
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (ht_cov_set hx)
    exact mem_biUnion (ht_fin.mem_toFinset.mpr hzs) hxz
  choose chartOf hchart_center _ hchart_cd _ _ hchart_match using
    fun (z : t) ↦ hcharts z.val (ht_sub z.val z.property)
  let U : Option t → Set Euclid3 := fun i ↦ i.elim Ω₁ fun z ↦ ball z.val r₀
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | z)
    · exact hopen
    · exact isOpen_ball
  have hUb : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_ | z)
    · exact hbdd
    · exact isBounded_ball
  have hUc : closure Ω₁ ⊆ ⋃ i, U i := by
    intro x hx
    by_cases hxΩ : x ∈ Ω₁
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxF : x ∈ frontier Ω₁ := by rw [hopen.frontier_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxF)
      exact mem_iUnion.mpr ⟨some ⟨z, hzt⟩, hxz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3) isClosed_closure
    U hUo hUc
  have hρ_cd : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i ↦ (ρ i).contMDiff.contDiff
  have hρ_cpt : ∀ i, HasCompactSupport (ρ i) := fun i ↦
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hρ i))
  have hsum_cl : ∀ x ∈ closure Ω₁, ρ none x + ∑ z : t, ρ (some z) x = 1 := by
    intro x hx
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_option] using ρ.sum_eq_one hx
  have hρ_none_F : ∀ x ∈ frontier Ω₁, ρ none x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (ρ none) := fun hm ↦
      (hopen.frontier_eq ▸ hx).2 (hρ none hm)
    exact image_eq_zero_of_notMem_tsupport hnot
  have hsum_F : ∀ x ∈ frontier Ω₁, ∑ z : t, ρ (some z) x = 1 := by
    intro x hx
    have h := hsum_cl x (frontier_subset_closure hx)
    rwa [hρ_none_F x hx, zero_add] at h
  let ν : Euclid3 → Euclid3 := fun x ↦
    ∑ z : t, ρ (some z) x • chartOutwardNormal (chartOf z) x
  have hν_cd : ContDiff ℝ 1 ν :=
    ContDiff.sum fun z _ ↦ ((hρ_cd (some z)).of_le (by simp)).smul
      (contDiff_chartOutwardNormal (hchart_cd z))
  have hν_cpt : HasCompactSupport ν := by
    have hEq : ν = ∑ z : t, fun x ↦ ρ (some z) x • chartOutwardNormal (chartOf z) x := by
      ext x; simp [ν]
    rw [hEq]
    exact HasCompactSupport.finset_sum fun z _ ↦ (hρ_cpt (some z)).smul_right
  have hν_eq_chart : ∀ (z : t) {x : Euclid3}, x ∈ frontier Ω₁ → x ∈ ball z.val r₀ →
      ν x = chartOutwardNormal (chartOf z) x := by
    intro z x hxF hxz
    have hterm : ∀ w : t,
        ρ (some w) x • chartOutwardNormal (chartOf w) x =
          ρ (some w) x • chartOutwardNormal (chartOf z) x := by
      intro w
      by_cases h0 : ρ (some w) x = 0
      · simp [h0]
      · have hxw : x ∈ ball w.val r₀ := hρ (some w) (subset_tsupport _ h0)
        rw [chartOutwardNormal_eq_on_overlap hr₀ hM.le (hchart_cd w) (hchart_cd z)
          (hchart_match w) (hchart_match z) hxF
          (by rwa [hchart_center w]) (by rwa [hchart_center z])]
    simp only [ν, hterm, ← Finset.sum_smul, hsum_F x hxF, one_smul]
  have hν_unit : ∀ x ∈ frontier Ω₁, ‖ν x‖ = 1 := by
    intro x hxF
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxF)
    rw [hν_eq_chart ⟨z, hzt⟩ hxF hxz, norm_chartOutwardNormal]
  refine ⟨ν, hν_cd, hν_cpt, hν_unit, fun F hF ↦ ?_⟩
  have hF_split_on : ∀ x ∈ Ω₁,
      F x = ρ none x • F x + ∑ z : t, ρ (some z) x • F x := by
    intro x hx
    rw [← Finset.sum_smul, ← add_smul, hsum_cl x (subset_closure hx), one_smul]
  have hdiv_split : ∀ x ∈ Ω₁,
      fderivDivergence F x = fderivDivergence (fun y ↦ ρ none y • F y) x +
        ∑ z : t, fderivDivergence (fun y ↦ ρ (some z) y • F y) x := by
    intro x hx
    have hev : F =ᶠ[𝓝 x] fun y ↦ ρ none y • F y + ∑ z : t, ρ (some z) y • F y := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hF_split_on y hy
    have hfd_piece (i : Option t) :
        DifferentiableAt ℝ (fun y ↦ ρ i y • F y) x :=
      (((hρ_cd i).of_le (by simp)).smul hF).differentiable one_ne_zero x
    have hfd_sum : DifferentiableAt ℝ (fun y ↦ ∑ z : t, ρ (some z) y • F y) x :=
      DifferentiableAt.fun_sum fun z _ ↦ hfd_piece (some z)
    rw [fderivDivergence_eq_trace (hF.differentiable one_ne_zero x), hev.fderiv_eq,
      fderiv_fun_add (hfd_piece none) hfd_sum,
      fderiv_fun_sum fun z _ ↦ hfd_piece (some z)]
    simp only [ContinuousLinearMap.toLinearMap_add, map_add,
      fderivDivergence_eq_trace (hfd_piece none)]
    congr 1
    have htr_sum : LinearMap.trace ℝ Euclid3
        (∑ z : t, fderiv ℝ (fun y ↦ ρ (some z) y • F y) x).toLinearMap =
        ∑ z : t, LinearMap.trace ℝ Euclid3
          (fderiv ℝ (fun y ↦ ρ (some z) y • F y) x).toLinearMap := by
      rw [show (∑ z : t, fderiv ℝ (fun y ↦ ρ (some z) y • F y) x).toLinearMap =
          ∑ z : t, (fderiv ℝ (fun y ↦ ρ (some z) y • F y) x).toLinearMap by
        ext v; simp]
      exact map_sum _ _ _
    rw [htr_sum]
    exact Finset.sum_congr rfl fun z _ ↦ (fderivDivergence_eq_trace (hfd_piece (some z))).symm
  have hint_piece (i : Option t) :
      IntegrableOn (fderivDivergence (fun y ↦ ρ i y • F y)) Ω₁ := by
    have hcd : ContDiff ℝ 1 (fun y ↦ ρ i y • F y) := ((hρ_cd i).of_le (by simp)).smul hF
    have hcont : Continuous (fderivDivergence (fun y ↦ ρ i y • F y)) := by
      rw [fderivDivergence_def]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff.comp hcd).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    exact hcont.continuousOn.integrableOn_compact hbdd.isCompact_closure |>.mono_set subset_closure
  have hint_none_zero : (∫ x in Ω₁, fderivDivergence (fun y ↦ ρ none y • F y) x) = 0 := by
    have hcd : ContDiff ℝ 1 (fun y ↦ ρ none y • F y) := ((hρ_cd none).of_le (by simp)).smul hF
    have hc : HasCompactSupport (fun y ↦ ρ none y • F y) := (hρ_cpt none).smul_right
    have hts : tsupport (fun y ↦ ρ none y • F y) ⊆ Ω₁ :=
      (tsupport_smul_subset_left _ _).trans (hρ none)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [fderivDivergence_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsub : tsupport (fun y ↦ (ρ none y • F y) j) ⊆ Ω₁ :=
        (tsupport_comp_subset (map_zero (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) _).trans hts
      rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hsub hm)]
      simp]
    exact integral_fderivDivergence_eq_zero_of_compact hcd hc
  have hbd_fin : IsFiniteMeasure ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁)) := by
    constructor
    rw [Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_lt_top_iff]
    exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      (isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hC2.hasLipschitzBoundary⟩)
  have hint_bd (z : t) :
      IntegrableOn (fun x ↦ ρ (some z) x * ⟪F x, ν x⟫_ℝ) (frontier Ω₁)
        (μHE[2] : Measure Euclid3) := by
    have hcont : Continuous (fun x ↦ ρ (some z) x * ⟪F x, ν x⟫_ℝ) :=
      (hρ_cd (some z)).continuous.mul (hF.continuous.inner hν_cd.continuous)
    obtain ⟨C, hC⟩ := hF_cpt.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.mono' (integrable_const C) hcont.aestronglyMeasurable
      ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)
  calc
    (∫ x in Ω₁, fderivDivergence F x)
      = ∫ x in Ω₁, (fderivDivergence (fun y ↦ ρ none y • F y) x +
          ∑ z : t, fderivDivergence (fun y ↦ ρ (some z) y • F y) x) :=
        setIntegral_congr_fun hopen.measurableSet hdiv_split
    _ = (∫ x in Ω₁, fderivDivergence (fun y ↦ ρ none y • F y) x) +
          ∑ z : t, ∫ x in Ω₁, fderivDivergence (fun y ↦ ρ (some z) y • F y) x := by
        rw [integral_add (hint_piece none) (integrable_finsetSum _ fun z _ ↦ hint_piece (some z)),
          integral_finsetSum _ fun z _ ↦ hint_piece (some z)]
    _ = ∑ z : t, ∫ x in frontier Ω₁,
          ⟪ρ (some z) x • F x, chartOutwardNormal (chartOf z) x⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
        rw [hint_none_zero, zero_add]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hts_z : tsupport (ρ (some z)) ⊆ ball (chartOf z).center r₀ := by
          rw [hchart_center z]; exact hρ (some z)
        exact integral_fderivDivergence_chartPatch hopen hr₀ hM.le (hchart_cd z) (hchart_match z)
          (((hρ_cd (some z)).of_le (by simp)).smul hF) ((hρ_cpt (some z)).smul_right)
          ((tsupport_smul_subset_left _ _).trans hts_z)
    _ = ∑ z : t, ∫ x in frontier Ω₁,
          ρ (some z) x * ⟪F x, ν x⟫_ℝ ∂(μHE[2] : Measure Euclid3) := by
        refine Finset.sum_congr rfl fun z _ ↦ setIntegral_congr_fun isClosed_frontier.measurableSet
          fun x hxF ↦ ?_
        by_cases h0 : ρ (some z) x = 0
        · simp [h0]
        · have hxz : x ∈ ball z.val r₀ := hρ (some z) (subset_tsupport _ h0)
          rw [real_inner_smul_left, hν_eq_chart z hxF hxz]
    _ = ∫ x in frontier Ω₁, ∑ z : t, ρ (some z) x * ⟪F x, ν x⟫_ℝ ∂(μHE[2] : Measure Euclid3) :=
        (integral_finsetSum _ fun z _ ↦ hint_bd z).symm
    _ = ∫ x in frontier Ω₁, ⟪F x, ν x⟫_ℝ ∂(μHE[2] : Measure Euclid3) :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun x hxF ↦ by
          rw [← Finset.sum_mul, hsum_F x hxF, one_mul]

/-- If two finite Borel measures $\sigma_1, \sigma_2$ on $\mathbb{R}^3$ satisfy
$\int f \, d\sigma_2 \le \int f \, d\sigma_1$ for all bounded continuous nonnegative $f$,
then $\sigma_2 \le \sigma_1$. -/
private lemma measure_le_of_integral_le_continuous {σ₁ σ₂ : Measure Euclid3}
    [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hle : ∀ f : Euclid3 → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      (∫ x, f x ∂σ₂) ≤ ∫ x, f x ∂σ₁) :
    σ₂ ≤ σ₁ := by
  have hclosed : ∀ K : Set Euclid3, IsClosed K → σ₂ K ≤ σ₁ K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    let fn : ℕ → Euclid3 → ℝ := fun n x ↦ max 0 (1 - (n : ℝ) * Metric.infDist x K)
    have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
      continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))
    have hfn_nonneg : ∀ n x, 0 ≤ fn n x := fun n x ↦ le_max_left _ _
    have hfn_le_one : ∀ n x, fn n x ≤ 1 := fun n x ↦ max_le zero_le_one (by
      have := mul_nonneg (Nat.cast_nonneg n) (Metric.infDist_nonneg (x := x) (s := K))
      linarith)
    have hfn_tendsto : ∀ x,
        Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ K
      · simp [fn, Metric.infDist_zero_of_mem hx, hx]
      · have hd_pos : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hKne).mp hx
        have hev : ∀ᶠ n : ℕ in atTop, fn n x = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x K)⁻¹
          filter_upwards [eventually_ge_atTop N] with n hn
          have h1 : 1 ≤ (n : ℝ) * Metric.infDist x K := by
            have := (inv_lt_iff_one_lt_mul₀ hd_pos).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
            linarith
          simp [fn, max_eq_left (sub_nonpos.mpr h1)]
        simpa [hx] using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have htd (σ : Measure Euclid3) [IsFiniteMeasure σ] :
        Tendsto (fun n : ℕ ↦ ∫ x, fn n x ∂σ) atTop
          (𝓝 (∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂σ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hfn_cont n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nonneg n x)]; exact hfn_le_one n x)
        (Eventually.of_forall hfn_tendsto)
    have hreal : (∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂σ₂) ≤
        ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂σ₁ :=
      le_of_tendsto_of_tendsto (htd σ₂) (htd σ₁) (Eventually.of_forall fun n ↦
        hle (fn n) (hfn_cont n) (hfn_nonneg n) (hfn_le_one n))
    simp only [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top σ₂ K) (measure_ne_top σ₁ K)).mp hreal
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have hinner : σ₂.InnerRegularCompactLTTop := inferInstance
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKs, hKc, hKlt⟩ := hs.exists_isCompact_lt_add (measure_ne_top σ₂ s)
    (ENNReal.coe_pos.mpr hε).ne'
  exact hKlt.le.trans (add_le_add ((hclosed K hKc.isClosed).trans (measure_mono hKs)) le_rfl)

/-- **Uniqueness of the Gauss--Green surface measure and outward normal on bounded $C^2$ domains**:
for any `IsGaussGreenBoundaryDomain Ω₁ D₁` on a bounded $C^{2,0}$ domain $\Omega_1 \subset
\mathbb{R}^3$, there exists a global $C_c^1$ unit normal extension $\tilde{\nu}$ such that
`D₁.boundaryMeasure = μHE[2].restrict (frontier Ω₁)` and
`D₁.outwardNormal =ᵐ[D₁.boundaryMeasure] ν̃`. -/
theorem gaussGreenBundle_eq_euclideanSurfaceMeasure_and_ae_normal
    {Ω₁ : Set Euclid3} {r₀ M : ℝ} {D₁ : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω₁) (hC2 : HasCkHolderBoundary 2 0 r₀ M Ω₁)
    (hGG : IsGaussGreenBoundaryDomain Ω₁ D₁) :
    ∃ ν : Euclid3 → Euclid3,
      ContDiff ℝ 1 ν ∧ HasCompactSupport ν ∧
      (∀ x ∈ frontier Ω₁, ‖ν x‖ = 1) ∧
      D₁.boundaryMeasure = (μHE[2] : Measure Euclid3).restrict (frontier Ω₁) ∧
      D₁.outwardNormal =ᵐ[D₁.boundaryMeasure] ν := by
  obtain ⟨ν, hν_cd, hν_cpt, hν_unit, hν_gg⟩ :=
    exists_contDiff_outwardNormal_and_gaussGreen hbdd hC2
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin₁, hcompl₁, hmeas₁, hunit₁, hgg₁⟩
  let σ₁ : Measure Euclid3 := D₁.boundaryMeasure
  let σ₂ : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)
  have hfin₂ : IsFiniteMeasure σ₂ := by
    constructor
    rw [Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_lt_top_iff]
    exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      (isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hC2.hasLipschitzBoundary⟩)
  have hcompl₂ : σ₂ (frontier Ω₁)ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty]
  have hF_cpt : IsCompact (frontier Ω₁) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  have hae₁ : ∀ᵐ x ∂σ₁, x ∈ frontier Ω₁ := by
    rw [ae_iff]; exact hcompl₁
  have hae₂ : ∀ᵐ x ∂σ₂, x ∈ frontier Ω₁ := by
    rw [ae_iff]; exact hcompl₂
  have hid_c1 : ∀ F : Euclid3 → Euclid3, ContDiff ℝ 1 F →
      (∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) = ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂ := by
    intro F hF
    have h1 := (hgg₁ F hF).2.2
    have h2 := hν_gg F hF
    have hs1 : (∫ x in frontier Ω₁, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) =
        ∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁ := by
      rw [Measure.restrict_eq_self_of_ae_mem hae₁]
    have hs2 : (∫ x in frontier Ω₁, ⟪F x, ν x⟫_ℝ ∂(μHE[2] : Measure Euclid3)) =
        ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂ := rfl
    rw [← hs1, ← h1, h2, hs2]
  -- Extend pairing identity from C¹ to all continuous vector fields
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    hF_cpt.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hint₂ (G : Euclid3 → Euclid3) (hG : Continuous G) :
      Integrable (fun x ↦ ⟪G x, ν x⟫_ℝ) σ₂ := by
    have hcont : Continuous (fun x ↦ ⟪G x, ν x⟫_ℝ) := hG.inner hν_cd.continuous
    obtain ⟨C, hC⟩ := hF_cpt.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.mono' (integrable_const C) hcont.aestronglyMeasurable
      (hae₂.mono hC)
  have hid_cont : ∀ F : Euclid3 → Euclid3, Continuous F →
      (∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) = ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂ := by
    intro F hF
    have hint₁ (G : Euclid3 → Euclid3) (hG : Continuous G) :
        Integrable (fun x ↦ ⟪G x, D₁.outwardNormal x⟫_ℝ) σ₁ := by
      obtain ⟨C, hC⟩ := hF_cpt.exists_bound_of_continuousOn hG.continuousOn
      refine Integrable.mono' (integrable_const C)
        (hG.aestronglyMeasurable.inner hmeas₁.aestronglyMeasurable) ?_
      filter_upwards [hae₁] with x hx
      calc ‖⟪G x, D₁.outwardNormal x⟫_ℝ‖
        _ ≤ ‖G x‖ * ‖D₁.outwardNormal x‖ := norm_inner_le_norm _ _
        _ = ‖G x‖ := by rw [hunit₁ x hx, mul_one]
        _ ≤ C := hC x hx
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    let ctot : ℝ := σ₁.real univ + σ₂.real univ + 1
    have hctot : 0 < ctot := by positivity
    let δ : ℝ := ε / ctot
    have hδ : 0 < δ := div_pos hε hctot
    let χF : Euclid3 → Euclid3 := fun x ↦ χ x • F x
    have hχF_cont : Continuous χF := hχ_cd.continuous.smul hF
    have hχF_cpt : HasCompactSupport χF := hχ_cpt.smul_right
    obtain ⟨φ, _, hφ_dist⟩ := hχF_cont.exists_testFunction_dist_le (Ω := (⊤ : Opens Euclid3))
      hχF_cpt.isCompact subset_rfl one_pos (subset_univ _) hδ
    have hφ_c1 : ContDiff ℝ 1 (φ : Euclid3 → Euclid3) := φ.contDiff.of_le (by simp)
    have hdiff_F : ∀ x ∈ frontier Ω₁, ‖φ x - F x‖ ≤ δ := fun x hx ↦ by
      have hχx : χ x = 1 := interior_subset (hχ_one hx)
      simpa [χF, hχx, dist_eq_norm] using hφ_dist x
    have he₁ : |(∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) -
        ∫ x, ⟪φ x, D₁.outwardNormal x⟫_ℝ ∂σ₁| ≤ δ * σ₁.real univ := by
      rw [← integral_sub (hint₁ F hF) (hint₁ φ hφ_c1.continuous)]
      calc |∫ x, (⟪F x, D₁.outwardNormal x⟫_ℝ - ⟪φ x, D₁.outwardNormal x⟫_ℝ) ∂σ₁|
        _ ≤ ∫ x, ‖⟪F x, D₁.outwardNormal x⟫_ℝ - ⟪φ x, D₁.outwardNormal x⟫_ℝ‖ ∂σ₁ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _x, δ ∂σ₁ := by
            refine integral_mono_ae ((hint₁ F hF).sub (hint₁ φ hφ_c1.continuous)).norm
              (integrable_const δ) ?_
            filter_upwards [hae₁] with x hx
            rw [← inner_sub_left]
            calc ‖⟪F x - φ x, D₁.outwardNormal x⟫_ℝ‖
              _ ≤ ‖F x - φ x‖ * ‖D₁.outwardNormal x‖ := norm_inner_le_norm _ _
              _ = ‖φ x - F x‖ := by rw [hunit₁ x hx, mul_one, norm_sub_rev]
              _ ≤ δ := hdiff_F x hx
        _ = δ * σ₁.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have he₂ : |(∫ x, ⟪φ x, ν x⟫_ℝ ∂σ₂) - ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂| ≤ δ * σ₂.real univ := by
      rw [← integral_sub (hint₂ φ hφ_c1.continuous) (hint₂ F hF)]
      calc |∫ x, (⟪φ x, ν x⟫_ℝ - ⟪F x, ν x⟫_ℝ) ∂σ₂|
        _ ≤ ∫ x, ‖⟪φ x, ν x⟫_ℝ - ⟪F x, ν x⟫_ℝ‖ ∂σ₂ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _x, δ ∂σ₂ := by
            refine integral_mono_ae ((hint₂ φ hφ_c1.continuous).sub (hint₂ F hF)).norm
              (integrable_const δ) ?_
            filter_upwards [hae₂] with x hx
            rw [← inner_sub_left]
            calc ‖⟪φ x - F x, ν x⟫_ℝ‖
              _ ≤ ‖φ x - F x‖ * ‖ν x‖ := norm_inner_le_norm _ _
              _ = ‖φ x - F x‖ := by rw [hν_unit x hx, mul_one]
              _ ≤ δ := hdiff_F x hx
        _ = δ * σ₂.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have htri : |(∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) - ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂| ≤
        δ * σ₁.real univ + δ * σ₂.real univ := by
      calc |(∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) - ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂|
        _ = |((∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) - ∫ x, ⟪φ x, D₁.outwardNormal x⟫_ℝ ∂σ₁) +
              ((∫ x, ⟪φ x, D₁.outwardNormal x⟫_ℝ ∂σ₁) - ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ δ * σ₁.real univ + δ * σ₂.real univ := by
            nth_rw 2 [hid_c1 φ hφ_c1]; exact add_le_add he₁ he₂
    calc |(∫ x, ⟪F x, D₁.outwardNormal x⟫_ℝ ∂σ₁) - ∫ x, ⟪F x, ν x⟫_ℝ ∂σ₂|
      _ ≤ δ * (σ₁.real univ + σ₂.real univ) := by linarith
      _ ≤ δ * ctot := mul_le_mul_of_nonneg_left (by simp [ctot]) hδ.le
      _ = ε := div_mul_cancel₀ ε hctot.ne'
  -- Step 1: σ₂ ≤ σ₁
  have hσ₂_le_σ₁ : σ₂ ≤ σ₁ := by
    refine measure_le_of_integral_le_continuous fun f hf hf0 hf1 ↦ ?_
    have hpair := hid_cont (fun x ↦ f x • ν x) (hf.smul hν_cd.continuous)
    have hrhs : (∫ x, ⟪f x • ν x, ν x⟫_ℝ ∂σ₂) = ∫ x, f x ∂σ₂ := by
      refine integral_congr_ae ?_
      filter_upwards [hae₂] with x hx
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν_unit x hx]; ring
    have hlhs : (∫ x, ⟪f x • ν x, D₁.outwardNormal x⟫_ℝ ∂σ₁) ≤ ∫ x, f x ∂σ₁ := by
      have hintL : Integrable (fun x ↦ ⟪f x • ν x, D₁.outwardNormal x⟫_ℝ) σ₁ := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((hf.smul hν_cd.continuous).aestronglyMeasurable.inner hmeas₁.aestronglyMeasurable) ?_
        filter_upwards [hae₁] with x hx
        calc ‖⟪f x • ν x, D₁.outwardNormal x⟫_ℝ‖
          _ ≤ ‖f x • ν x‖ * ‖D₁.outwardNormal x‖ := norm_inner_le_norm _ _
          _ = |f x| * 1 * 1 := by rw [norm_smul, Real.norm_eq_abs, hν_unit x hx, hunit₁ x hx]
          _ ≤ 1 := by rw [abs_of_nonneg (hf0 x)]; linarith [hf1 x]
      have hintR : Integrable f σ₁ :=
        Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
      refine integral_mono_ae hintL hintR ?_
      filter_upwards [hae₁] with x hx
      rw [real_inner_smul_left]
      have hcs : ⟪ν x, D₁.outwardNormal x⟫_ℝ ≤ 1 := by
        calc ⟪ν x, D₁.outwardNormal x⟫_ℝ
          _ ≤ ‖ν x‖ * ‖D₁.outwardNormal x‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hν_unit x hx, hunit₁ x hx, mul_one]
      exact mul_le_of_le_one_right (hf0 x) hcs
    linarith
  -- Step 2: σ₁ univ ≤ σ₂ univ via L¹ approximation of D₁.outwardNormal and radial clamping
  have hσ₁_univ_le : σ₁ univ ≤ σ₂ univ := by
    have hnu_int : Integrable D₁.outwardNormal σ₁ :=
      Integrable.mono' (integrable_const (1 : ℝ)) hmeas₁.aestronglyMeasurable
        (hae₁.mono fun x hx ↦ by rw [hunit₁ x hx])
    have hreal_le : σ₁.real univ ≤ σ₂.real univ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨F, _, hF_err, hF_cont, hF_int⟩ :=
        hnu_int.exists_hasCompactSupport_integral_sub_le (half_pos hε)
      let G : Euclid3 → Euclid3 := fun x ↦ (max 1 ‖F x‖)⁻¹ • F x
      have hG_cont : Continuous G :=
        ((continuous_const.max hF_cont.norm).inv₀ fun x ↦
          (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖F x‖)).ne').smul hF_cont
      have hG_norm : ∀ x, ‖G x‖ ≤ 1 := fun x ↦ by
        have hpos : 0 < max 1 ‖F x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖F x‖)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_le_iff₀ hpos, mul_one]
        exact le_max_right 1 ‖F x‖
      have hG_err : ∀ x ∈ frontier Ω₁,
          ‖G x - D₁.outwardNormal x‖ ≤ 2 * ‖D₁.outwardNormal x - F x‖ := by
        intro x hx
        have hGF : ‖G x - F x‖ ≤ ‖D₁.outwardNormal x - F x‖ := by
          by_cases h1 : ‖F x‖ ≤ 1
          · simp [G, max_eq_left h1]
          · push Not at h1
            have hpos : 0 < ‖F x‖ := lt_trans zero_lt_one h1
            have hsub : G x - F x = ((‖F x‖)⁻¹ - 1) • F x := by
              simp [G, max_eq_right h1.le, sub_smul]
            rw [hsub, norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (by rw [sub_nonpos, inv_le_one_iff₀]; exact Or.inr h1.le)]
            have hcalc : -(‖F x‖⁻¹ - 1) * ‖F x‖ = ‖F x‖ - 1 := by field_simp [hpos.ne']; ring
            rw [hcalc, ← hunit₁ x hx]
            exact (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
        calc ‖G x - D₁.outwardNormal x‖
          _ = ‖(G x - F x) + (F x - D₁.outwardNormal x)‖ := by abel_nf
          _ ≤ ‖G x - F x‖ + ‖F x - D₁.outwardNormal x‖ := norm_add_le _ _
          _ ≤ ‖D₁.outwardNormal x - F x‖ + ‖D₁.outwardNormal x - F x‖ := by
              rw [norm_sub_rev (F x)]; exact add_le_add hGF le_rfl
          _ = 2 * ‖D₁.outwardNormal x - F x‖ := by ring
      have hpair := hid_cont G hG_cont
      have hR : (∫ x, ⟪G x, ν x⟫_ℝ ∂σ₂) ≤ σ₂.real univ := by
        calc (∫ x, ⟪G x, ν x⟫_ℝ ∂σ₂)
          _ ≤ ∫ _x, (1 : ℝ) ∂σ₂ := by
              refine integral_mono_ae (hint₂ G hG_cont) (integrable_const 1) ?_
              filter_upwards [hae₂] with x hx
              calc ⟪G x, ν x⟫_ℝ
                _ ≤ ‖G x‖ * ‖ν x‖ := real_inner_le_norm _ _
                _ ≤ 1 * 1 := mul_le_mul (hG_norm x) (hν_unit x hx).le (norm_nonneg _) zero_le_one
                _ = 1 := mul_one 1
          _ = σ₂.real univ := by rw [integral_const, smul_eq_mul, mul_one]
      have hL : σ₁.real univ - ε ≤ ∫ x, ⟪G x, D₁.outwardNormal x⟫_ℝ ∂σ₁ := by
        have hintG : Integrable (fun x ↦ ⟪G x, D₁.outwardNormal x⟫_ℝ) σ₁ :=
          Integrable.mono' (integrable_const (1 : ℝ))
            (hG_cont.aestronglyMeasurable.inner hmeas₁.aestronglyMeasurable)
            (hae₁.mono fun x hx ↦ by
              calc ‖⟪G x, D₁.outwardNormal x⟫_ℝ‖
                _ ≤ ‖G x‖ * ‖D₁.outwardNormal x‖ := norm_inner_le_norm _ _
                _ ≤ 1 * 1 := mul_le_mul (hG_norm x) (hunit₁ x hx).le (norm_nonneg _) zero_le_one
                _ = 1 := mul_one 1)
        have hdiff : σ₁.real univ - (∫ x, ⟪G x, D₁.outwardNormal x⟫_ℝ ∂σ₁) ≤ ε := by
          have h1 : σ₁.real univ - (∫ x, ⟪G x, D₁.outwardNormal x⟫_ℝ ∂σ₁) =
              ∫ x, (1 - ⟪G x, D₁.outwardNormal x⟫_ℝ) ∂σ₁ := by
            rw [integral_sub (integrable_const 1) hintG, integral_const, smul_eq_mul, mul_one]
          rw [h1]
          calc (∫ x, (1 - ⟪G x, D₁.outwardNormal x⟫_ℝ) ∂σ₁)
            _ ≤ ∫ x, 2 * ‖D₁.outwardNormal x - F x‖ ∂σ₁ := by
                refine integral_mono_ae ((integrable_const 1).sub hintG)
                  ((hnu_int.sub hF_int).norm.const_mul 2) ?_
                filter_upwards [hae₁] with x hx
                have hinner : 1 - ⟪G x, D₁.outwardNormal x⟫_ℝ =
                    ⟪D₁.outwardNormal x - G x, D₁.outwardNormal x⟫_ℝ := by
                  rw [inner_sub_left, real_inner_self_eq_norm_sq, hunit₁ x hx, one_pow]
                rw [hinner]
                calc ⟪D₁.outwardNormal x - G x, D₁.outwardNormal x⟫_ℝ
                  _ ≤ ‖D₁.outwardNormal x - G x‖ * ‖D₁.outwardNormal x‖ := real_inner_le_norm _ _
                  _ = ‖G x - D₁.outwardNormal x‖ := by rw [hunit₁ x hx, mul_one, norm_sub_rev]
                  _ ≤ 2 * ‖D₁.outwardNormal x - F x‖ := hG_err x hx
            _ ≤ 2 * (ε / 2) := by
                rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hF_err zero_le_two
            _ = ε := by ring
        linarith
      linarith
    exact (ENNReal.toReal_le_toReal (measure_ne_top σ₁ univ) (measure_ne_top σ₂ univ)).mp hreal_le
  -- Step 3: σ₁ = σ₂
  have hσ_eq : σ₁ = σ₂ := by
    have huniv : σ₁ univ = σ₂ univ := le_antisymm hσ₁_univ_le (hσ₂_le_σ₁ univ)
    refine Measure.ext fun s hs ↦ ?_
    have hle1 : σ₂ s ≤ σ₁ s := hσ₂_le_σ₁ s
    have hle2 : σ₂ sᶜ ≤ σ₁ sᶜ := hσ₂_le_σ₁ sᶜ
    have hsum1 : σ₁ s + σ₁ sᶜ = σ₁ univ := measure_add_measure_compl hs
    have hsum2 : σ₂ s + σ₂ sᶜ = σ₂ univ := measure_add_measure_compl hs
    have hsum_eq : σ₂ s + σ₂ sᶜ = σ₁ s + σ₁ sᶜ := by rw [hsum2, hsum1, huniv]
    have h1 : σ₂.real s ≤ σ₁.real s :=
      ENNReal.toReal_mono (measure_ne_top σ₁ s) hle1
    have h2 : σ₂.real sᶜ ≤ σ₁.real sᶜ :=
      ENNReal.toReal_mono (measure_ne_top σ₁ sᶜ) hle2
    have hsum_real : σ₂.real s + σ₂.real sᶜ = σ₁.real s + σ₁.real sᶜ := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_add (measure_ne_top σ₂ s) (measure_ne_top σ₂ sᶜ),
        ← ENNReal.toReal_add (measure_ne_top σ₁ s) (measure_ne_top σ₁ sᶜ), hsum_eq]
    have heq_real : σ₁.real s = σ₂.real s := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ₁ s) (measure_ne_top σ₂ s)).mp heq_real
  -- Step 4: D₁.outwardNormal =ᵐ[σ₁] ν
  have hnormal_ae : D₁.outwardNormal =ᵐ[σ₁] ν := by
    have hpair := hid_cont ν hν_cd.continuous
    rw [← hσ_eq] at hpair
    have hint_nu_nu : Integrable (fun x ↦ ⟪ν x, ν x⟫_ℝ) σ₁ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hν_cd.continuous.inner hν_cd.continuous).aestronglyMeasurable
        (hae₁.mono fun x hx ↦ by
          rw [real_inner_self_eq_norm_sq, hν_unit x hx, one_pow, norm_one])
    have hint_nu_n1 : Integrable (fun x ↦ ⟪ν x, D₁.outwardNormal x⟫_ℝ) σ₁ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hν_cd.continuous.aestronglyMeasurable.inner hmeas₁.aestronglyMeasurable)
        (hae₁.mono fun x hx ↦ by
          calc ‖⟪ν x, D₁.outwardNormal x⟫_ℝ‖
            _ ≤ ‖ν x‖ * ‖D₁.outwardNormal x‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hν_unit x hx, hunit₁ x hx, mul_one])
    have hzero_int : (∫ x, (⟪ν x, ν x⟫_ℝ - ⟪ν x, D₁.outwardNormal x⟫_ℝ) ∂σ₁) = 0 := by
      rw [integral_sub hint_nu_nu hint_nu_n1, hpair, sub_self]
    have hnonneg : (0 : Euclid3 → ℝ) ≤ᵐ[σ₁] fun x ↦ ⟪ν x, ν x⟫_ℝ - ⟪ν x, D₁.outwardNormal x⟫_ℝ := by
      filter_upwards [hae₁] with x hx
      change 0 ≤ ⟪ν x, ν x⟫_ℝ - ⟪ν x, D₁.outwardNormal x⟫_ℝ
      rw [real_inner_self_eq_norm_sq, hν_unit x hx, one_pow]
      have hcs : ⟪ν x, D₁.outwardNormal x⟫_ℝ ≤ 1 := by
        calc ⟪ν x, D₁.outwardNormal x⟫_ℝ
          _ ≤ ‖ν x‖ * ‖D₁.outwardNormal x‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hν_unit x hx, hunit₁ x hx, mul_one]
      linarith
    have hae_zero :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint_nu_nu.sub hint_nu_n1)).mp hzero_int
    filter_upwards [hae₁, hae_zero] with x hx hz
    have h1 : ⟪ν x, D₁.outwardNormal x⟫_ℝ = 1 := by
      change ⟪ν x, ν x⟫_ℝ - ⟪ν x, D₁.outwardNormal x⟫_ℝ = 0 at hz
      rw [real_inner_self_eq_norm_sq, hν_unit x hx, one_pow] at hz
      linarith
    have hnsq : ‖D₁.outwardNormal x - ν x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hunit₁ x hx, hν_unit x hx, real_inner_comm, h1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
  exact ⟨ν, hν_cd, hν_cpt, hν_unit, hσ_eq, hnormal_ae⟩

end GlobalGaussGreenAndUniqueness

end MeasureTheory

end
