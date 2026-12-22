module

public import PaperLib.Geometry.SmoothBoundary.MeanCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Surface Divergence Theorem and First Variation of Volume and De Giorgi Perimeter

This module develops the surface divergence theorem and the first-variation calculus of enclosed
volume and De Giorgi perimeter along ambient deformations `Φ_t(x) = x + t • X x` of compact
smooth-boundary Euclidean domains `Ω ⊆ ℝⁿ` (`IsCompactSmoothDomain`) in `TauCeti.PDE`:

1. **Surface divergence theorem (`integrable_boundaryTangentialDiv`,
   `integral_boundaryTangentialDiv_eq`, `integral_boundaryTangentialDiv_eq_zero_of_tangential`,
   `integral_boundaryMeanCurvature_mul_inner_self`)**: for `n ≥ 2` and `X ∈ C²(ℝⁿ, ℝⁿ)`,
   integrating `boundaryTangentialDiv Ω X` over `surfaceMeasure (interior Ω)` yields the boundary
   integral of `boundaryMeanCurvature Ω * ⟪X, boundaryOutwardUnitNormal Ω⟫_ℝ`. In particular,
   tangential `C²` fields have zero boundary integral of tangential divergence, and setting
   `X = id` yields Minkowski's first integral identity
   `∫ H_{∂Ω} ⟪x, ν_out⟫ dσ = (n - 1) σ(∂Ω)`.
2. **Ambient deformation geometry (`eventually_frontier_deformation`,
   `eventually_isCompactSmoothDomain_deformation`)**: for `X ∈ C¹(ℝⁿ, ℝⁿ)`, small-time ambient
   maps `x ↦ x + t • X x` preserve topological frontiers `frontier (Φ_t '' Ω) = Φ_t '' frontier Ω`,
   and for `X ∈ C^∞(ℝⁿ, ℝⁿ)` they preserve `IsCompactSmoothDomain`.
3. **First variation of enclosed volume and De Giorgi perimeter
   (`hasDerivAt_volume_real_deformation`, `hasDerivAt_volume_real_deformation_eq_boundary_integral`,
   `hasDerivAt_perimeter_toReal_deformation`,
   `hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature`)**: differentiating Jacobian
   determinants and Piola cofactor pullbacks of unit-ball test vector fields under the integral
   sign establishes both the divergence and boundary-normal forms of `(d/dt)|_{t=0} |Φ_t(Ω)|` and
   `(d/dt)|_{t=0} P(Φ_t(Ω))`.

## Main declarations

* `TauCeti.PDE.integrable_boundaryTangentialDiv`
* `TauCeti.PDE.integral_boundaryTangentialDiv_eq`
* `TauCeti.PDE.integral_boundaryTangentialDiv_eq_zero_of_tangential`
* `TauCeti.PDE.integral_boundaryMeanCurvature_mul_inner_self`
* `TauCeti.PDE.eventually_frontier_deformation`
* `TauCeti.PDE.eventually_isCompactSmoothDomain_deformation`
* `TauCeti.PDE.hasDerivAt_volume_real_deformation`
* `TauCeti.PDE.hasDerivAt_volume_real_deformation_eq_boundary_integral`
* `TauCeti.PDE.hasDerivAt_perimeter_toReal_deformation`
* `TauCeti.PDE.hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TestFunction
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.PDE

/-! ### Surface Divergence Theorem on Smooth Boundaries -/

section SurfaceDivergence

variable {n : ℕ}

private theorem isCompact_frontier_interior {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSmoothBoundedDomain (interior Ω)) : IsCompact (frontier (interior Ω)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hU.isBounded.closure.subset frontier_subset_closure)

private theorem exists_unitNorm_smoothOutwardNormalExtension (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hU : IsSmoothBoundedDomain (interior Ω)) :
    ∃ (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (V₀ : Set (EuclideanSpace ℝ (Fin n))),
      ContDiff ℝ ∞ N ∧ HasCompactSupport N ∧ IsOpen V₀ ∧ frontier (interior Ω) ⊆ V₀ ∧
      (∀ x ∈ V₀, ‖N x‖ = 1) ∧ (∀ x, ‖N x‖ ≤ 1) ∧
      ∀ x ∈ frontier (interior Ω), N x = boundaryOutwardUnitNormal Ω x := by
  obtain ⟨ρ, hρ_cd, _, _, _, hρ_grad⟩ := exists_globalSmoothDefiningFunction hn hU
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := gradient ρ
  have hG_cd : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ_cd.fderiv_right (by simp))
  let W : Set (EuclideanSpace ℝ (Fin n)) := {x | (1 / 2 : ℝ) < ‖G x‖}
  have hW_open : IsOpen W := isOpen_lt continuous_const hG_cd.continuous.norm
  obtain ⟨χ, hχ_cmd, hχ_eq1, hχ_supp, hχ_W, hχ_Icc⟩ :=
    (isCompact_frontier_interior hU).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hW_open fun x hx ↦ by
        change (1 / 2 : ℝ) < ‖G x‖
        rw [show ‖G x‖ = 1 from (hρ_grad x hx).1]
        norm_num
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_cmd
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (‖G x‖ ^ 2 + (1 - χ x) ^ 2)
  have hs_pos : ∀ x, 0 < s x := fun x ↦ Real.sqrt_pos.mpr <| by
    by_cases hxW : (1 / 2 : ℝ) < ‖G x‖
    · positivity
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hχ_W h), sub_zero]
      positivity
  have hs_cd : ContDiff ℝ ∞ s :=
    ((contDiff_norm_sq ℝ |>.comp hG_cd).add ((contDiff_const.sub hχ_cd).pow 2)).sqrt
      fun x ↦ (Real.sqrt_pos.mp (hs_pos x)).ne'
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -(χ x / s x) • G x
  have hV₀_sub : frontier (interior Ω) ⊆ interior {x | χ x = 1} := fun x hx ↦
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hχ_eq1 x hx)
  refine ⟨N, interior {x | χ x = 1}, ((hχ_cd.div hs_cd fun x ↦ (hs_pos x).ne').neg).smul hG_cd,
    HasCompactSupport.of_support_subset_isCompact hχ_supp fun x hx ↦
      subset_tsupport χ fun hχ0 ↦ hx (by simp [N, hχ0]),
    isOpen_interior, hV₀_sub, fun x hxV₀ ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hχx : χ x = 1 := interior_subset hxV₀
    have hxW : (1 / 2 : ℝ) < ‖G x‖ := hχ_W (subset_tsupport χ (by simp [hχx]))
    rw [norm_smul, Real.norm_eq_abs, abs_neg, hχx,
      show s x = ‖G x‖ by simp [s, hχx, Real.sqrt_sq (norm_nonneg _)], abs_div, abs_one,
      abs_of_nonneg (norm_nonneg _), one_div_mul_cancel (by linarith)]
  · rcases hχ_Icc x with ⟨hχ0, hχ1⟩
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg hχ0,
      abs_of_pos (hs_pos x), div_mul_eq_mul_div, div_le_one (hs_pos x)]
    exact (mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)).trans <|
      (by rw [one_mul, Real.sqrt_sq (norm_nonneg _)] : 1 * ‖G x‖ = Real.sqrt (‖G x‖ ^ 2)).trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · have hχx : χ x = 1 := interior_subset (hV₀_sub hx)
    have hGx_norm : ‖G x‖ = 1 := (hρ_grad x hx).1
    have hGx_eq : G x = boundaryInwardUnitNormal Ω x :=
      (hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn hU hx).mp
        (((hρ_grad x hx).2 (G x)).mpr rfl)
    have hsx : s x = 1 := by simp [s, hχx, hGx_norm]
    simp [N, hχx, hsx, hGx_eq]

private theorem fderiv_coord_apply
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ F y i) x v = fderiv ℝ F x v i := by
  change fderiv ℝ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ F) x v = _
  rw [((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv]
  rfl

private theorem sum_coord_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private theorem coord_sum_smul_single (f : Fin n → ℝ) (k : Fin n) :
    (∑ i : Fin n, f i • EuclideanSpace.single i (1 : ℝ)) k = f k := by
  simp [Finset.sum_apply, Pi.single_apply]

private theorem euclid_inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- **Integrability of `boundaryTangentialDiv`** on a compact smooth-boundary domain (`n ≥ 2`,
`X ∈ C¹(ℝⁿ, ℝⁿ)`). -/
theorem integrable_boundaryTangentialDiv (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    Integrable (boundaryTangentialDiv Ω X) (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  have hg_cont : Continuous (fun x ↦ divVec X x - ⟪N x, fderiv ℝ X x (N x)⟫_ℝ) :=
    (continuous_divVec hX).sub
      (hN_cd.continuous.inner ((hX.continuous_fderiv one_ne_zero).clm_apply hN_cd.continuous))
  obtain ⟨C, hC⟩ := (isCompact_frontier_interior hΩ.isSmoothBoundedDomain_interior)
    |>.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ((integrable_const C).mono' hg_cont.aestronglyMeasurable ?_).congr ?_
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx using hC x hx
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [boundaryTangentialDiv_apply, ← hN_eq x hx]

private theorem integrable_boundaryMeanCurvature_mul_inner (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : Continuous X) :
    Integrable (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
  obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  have hcont : Continuous (fun x ↦ ⟪X x, N x⟫_ℝ) := hX.inner hN_cd.continuous
  obtain ⟨C, hC⟩ := (isCompact_frontier_interior hΩ.isSmoothBoundedDomain_interior)
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have haesm : AEStronglyMeasurable (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, N x⟫_ℝ)
      (surfaceMeasure (interior Ω)) :=
    (integrable_boundaryMeanCurvature hn hΩ).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  refine (((integrable_boundaryMeanCurvature hn hΩ).norm.mul_const (max C 0)).mono'
    haesm ?_).congr ?_
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (abs_nonneg _)
  · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [hN_eq x hx]

/-- **Surface Divergence Theorem on Smooth Boundaries**: for `n ≥ 2`, any compact smooth-boundary
domain `Ω ⊆ ℝⁿ`, and any `C²` vector field `X : ℝⁿ → ℝⁿ`, the boundary integral of
`boundaryTangentialDiv Ω X` equals that of
`x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ`. -/
theorem integral_boundaryTangentialDiv_eq (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X) :
    ∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) =
      ∫ x, boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure (interior Ω) := by
  obtain ⟨N, V₀, hN_cd, _, hV₀_open, hV₀_sub, hN_unit, _, hN_eq⟩ :=
    exists_unitNorm_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j x ↦ N x j * X x i - N x i * X x j
  have hN_coord : ∀ k : Fin n, ContDiff ℝ 2 (fun x ↦ N x k) := fun k ↦
    (EuclideanSpace.proj k : _ →L[ℝ] ℝ).contDiff.comp (hN_cd.of_le (by simp))
  have hX_coord : ∀ k : Fin n, ContDiff ℝ 2 (fun x ↦ X x k) := fun k ↦
    (EuclideanSpace.proj k : _ →L[ℝ] ℝ).contDiff.comp hX
  have ha_cd : ∀ i j : Fin n, ContDiff ℝ 2 (a i j) := fun i j ↦
    ((hN_coord j).mul (hX_coord i)).sub ((hN_coord i).mul (hX_coord j))
  have ha_skew : ∀ i j : Fin n, a j i = -a i j := fun i j ↦ funext fun x ↦ by
    dsimp only [a, Pi.neg_apply]
    ring
  let w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ ∑ j : Fin n, fderiv ℝ (a i j) x (e j)
  have hw_cd : ∀ i : Fin n, ContDiff ℝ 1 (w i) := fun i ↦ ContDiff.sum fun j _ ↦
    (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp
      ((ha_cd i j).fderiv_right (m := 1) (by norm_num))
  let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ i : Fin n, w i x • e i
  have hW_cd : ContDiff ℝ 1 W := ContDiff.sum fun i _ ↦ (hw_cd i).smul contDiff_const
  have hW_coord : ∀ x (k : Fin n), W x k = w k x := fun x k ↦ coord_sum_smul_single (w · x) k
  have hdivW : ∀ x, divVec W x = 0 := fun x ↦ by
    rw [divVec_eq_sum_single (hW_cd.differentiable one_ne_zero x)]
    simp_rw [hW_coord]
    let c : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ (a i j)) x (e i) (e j)
    have hterm : ∀ i : Fin n, fderiv ℝ (fun y ↦ w i y) x (e i) = ∑ j : Fin n, c i j := fun i ↦ by
      have hfd : ∀ j : Fin n, DifferentiableAt ℝ (fderiv ℝ (a i j)) x := fun j ↦
        ((ha_cd i j).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      change fderiv ℝ (fun y ↦ ∑ j : Fin n, fderiv ℝ (a i j) y (e j)) x (e i) = _
      rw [fderiv_fun_sum fun j _ ↦ (hfd j).clm_apply (differentiableAt_const _), sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e j)) ∘ fderiv ℝ (a i j)) x (e i) = c i j
      rw [((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x (hfd j).hasFDerivAt).fderiv]
      rfl
    rw [show (∑ i : Fin n, fderiv ℝ (fun y ↦ w i y) x (EuclideanSpace.single i 1)) =
        ∑ i : Fin n, ∑ j : Fin n, c i j from Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hc_skew : ∀ i j : Fin n, c i j = -c j i := fun i j ↦ by
      have hsymm := IsSymmSndFDerivAt.eq
        (((ha_cd i j).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) (e i) (e j)
      have hneg1 : fderiv ℝ (a j i) = -fderiv ℝ (a i j) := by
        rw [ha_skew j i]
        ext y v
        simp [fderiv_neg]
      dsimp only [c]
      rw [hsymm, show fderiv ℝ (fderiv ℝ (a j i)) x = -fderiv ℝ (fderiv ℝ (a i j)) x by
        rw [hneg1, fderiv_neg], neg_apply, neg_apply, neg_neg]
    have hsum_neg : (∑ i : Fin n, ∑ j : Fin n, c i j) = -(∑ i : Fin n, ∑ j : Fin n, c i j) := by
      conv_lhs =>
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hc_skew i j,
          Finset.sum_comm]
      simp [Finset.sum_neg_distrib]
    linarith
  have hW_inner : ∀ x ∈ frontier (interior Ω), ⟪W x, boundaryOutwardUnitNormal Ω x⟫_ℝ =
      boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ -
        boundaryTangentialDiv Ω X x := fun x hx ↦ by
    have hNx : N x = boundaryOutwardUnitNormal Ω x := hN_eq x hx
    have hN_diff : DifferentiableAt ℝ N x := (hN_cd.differentiable (by simp)) x
    have hX_diff : DifferentiableAt ℝ X x := (hX.differentiable (by simp)) x
    have hN_norm_nhds : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1 :=
      Filter.eventually_of_mem (hV₀_open.mem_nhds (hV₀_sub hx)) hN_unit
    have horth : ∀ j : Fin n, ⟪N x, fderiv ℝ N x (e j)⟫_ℝ = 0 :=
      fun j ↦ inner_fderiv_eq_zero_of_norm_eq_one hN_diff hN_norm_nhds (e j)
    have hH_eq : boundaryMeanCurvature Ω x = divVec N x :=
      boundaryMeanCurvature_eq_divVec_of_norm_eq_one hn hΩ.isSmoothBoundedDomain_interior hx
        hN_diff hN_norm_nhds (Filter.Eventually.of_forall hN_eq)
    have ha_deriv : ∀ i j : Fin n, fderiv ℝ (a i j) x (e j) =
        fderiv ℝ N x (e j) j * X x i + N x j * fderiv ℝ X x (e j) i -
          fderiv ℝ N x (e j) i * X x j - N x i * fderiv ℝ X x (e j) j := fun i j ↦ by
      have hfd := (((((hN_coord j).differentiable (by simp) x).hasFDerivAt.fun_mul
        ((hX_coord i).differentiable (by simp) x).hasFDerivAt).fun_sub
        (((hN_coord i).differentiable (by simp) x).hasFDerivAt.fun_mul
          ((hX_coord j).differentiable (by simp) x).hasFDerivAt)).fderiv)
      change fderiv ℝ (fun y ↦ N y j * X y i - N y i * X y j) x (e j) = _
      rw [hfd, sub_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, fderiv_coord_apply hN_diff j,
        fderiv_coord_apply hX_diff i, fderiv_coord_apply hN_diff i, fderiv_coord_apply hX_diff j]
      ring
    rw [← hNx, euclid_inner_eq_sum]
    simp_rw [hW_coord, w, ha_deriv, Finset.sum_mul, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, fderiv ℝ N x (e j) j * X x i * N x i) =
        divVec N x * ⟪X x, N x⟫_ℝ := by
      rw [divVec_eq_sum_single hN_diff, euclid_inner_eq_sum, Finset.sum_mul]
      simp_rw [fderiv_coord_apply hN_diff, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, N x j * fderiv ℝ X x (e j) i * N x i) =
        ⟪N x, fderiv ℝ X x (N x)⟫_ℝ := by
      rw [euclid_inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, show ∑ j : Fin n, N x j * fderiv ℝ X x (e j) i = fderiv ℝ X x (N x) i
        by conv_rhs => rw [← sum_coord_smul_single (N x)]
           rw [map_sum]
           simp [Finset.sum_apply, map_smul, smul_eq_mul, e], mul_comm]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, fderiv ℝ N x (e j) i * X x j * N x i) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show (∑ i : Fin n, fderiv ℝ N x (e j) i * X x j * N x i) =
        ⟪N x, fderiv ℝ N x (e j)⟫_ℝ * X x j by
          rw [euclid_inner_eq_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        horth j, zero_mul]
    have h4 : (∑ i : Fin n, ∑ j : Fin n, N x i * fderiv ℝ X x (e j) j * N x i) = divVec X x := by
      have hnorm1 : ∑ i : Fin n, N x i * N x i = 1 := by
        rw [← euclid_inner_eq_sum, real_inner_self_eq_norm_sq, hN_unit x (hV₀_sub hx), one_pow]
      rw [divVec_eq_sum_single hX_diff]
      simp_rw [fderiv_coord_apply hX_diff]
      rw [show (∑ i : Fin n, ∑ j : Fin n, N x i * fderiv ℝ X x (e j) j * N x i) =
        (∑ i : Fin n, N x i * N x i) * ∑ j : Fin n, fderiv ℝ X x (e j) j by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring, hnorm1, one_mul]
    rw [h1, h2, h3, h4, hH_eq, hNx, boundaryTangentialDiv_apply]
    ring
  have hgg := gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hW_cd.contDiffOn
  rw [← hΩ.surfaceMeasure_interior] at hgg
  simp_rw [hdivW] at hgg
  have hae_W : (fun x ↦ ⟪W x, boundaryOutwardUnitNormal Ω x⟫_ℝ) =ᵐ[surfaceMeasure (interior Ω)]
      fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ -
        boundaryTangentialDiv Ω X x := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx using hW_inner x hx
  rw [integral_zero, integral_congr_ae hae_W,
    integral_sub (integrable_boundaryMeanCurvature_mul_inner hn hΩ hX.continuous)
      (integrable_boundaryTangentialDiv hn hΩ (hX.of_le (by norm_num)))] at hgg
  linarith

/-- **Surface Divergence Theorem for Tangential Vector Fields**: if `X ∈ C²(ℝⁿ, ℝⁿ)` is tangential
along `frontier Ω` (`∀ x ∈ frontier Ω, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0`), then
`∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) = 0`. -/
theorem integral_boundaryTangentialDiv_eq_zero_of_tangential (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X)
    (htan : ∀ x ∈ frontier Ω, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ = 0) :
    ∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω) = 0 := by
  have hae : (fun x ↦ boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      =ᵐ[surfaceMeasure (interior Ω)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [htan x (hΩ.frontier_interior ▸ hx), mul_zero]
  rw [integral_boundaryTangentialDiv_eq hn hΩ hX, integral_congr_ae hae, integral_zero]

private theorem divVec_eq_trace
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divVec F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [divVec_eq_sum_orthonormalBasis b, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- **Minkowski's First Integral Formula**: for any compact smooth-boundary domain `Ω ⊆ ℝⁿ`
(`n ≥ 2`), integrating `boundaryMeanCurvature Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ` over the
boundary yields `((n : ℝ) - 1) * (surfaceMeasure (interior Ω)).real univ`. -/
theorem integral_boundaryMeanCurvature_mul_inner_self (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ x, boundaryMeanCurvature Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure (interior Ω) =
      ((n : ℝ) - 1) * (surfaceMeasure (interior Ω)).real univ := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  have hid := integral_boundaryTangentialDiv_eq hn hΩ (contDiff_id : ContDiff ℝ 2 id)
  simp only [id_eq] at hid
  rw [← hid]
  have hae : boundaryTangentialDiv Ω id =ᵐ[surfaceMeasure (interior Ω)] fun _ ↦ (n : ℝ) - 1 := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [boundaryTangentialDiv_apply, divVec_eq_trace, fderiv_id]
    simp [LinearMap.trace_id,
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]

end SurfaceDivergence

/-! ### First Variation of Enclosed Volume and De Giorgi Perimeter -/

section FirstVariation

variable {n : ℕ}

private def jacTranspose (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ fderiv ℝ F x (EuclideanSpace.single k 1) l

private theorem toMatrix_basisFun_eq_jacTranspose_transpose
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F x).toLinearMap =
      (jacTranspose F x)ᵀ := by
  ext l k
  simp [jacTranspose, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem det_fderiv_eq_det_jacTranspose
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ F x).det = (jacTranspose F x).det := by
  change LinearMap.det (fderiv ℝ F x).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    toMatrix_basisFun_eq_jacTranspose_transpose, Matrix.det_transpose]

private theorem trace_jacTranspose_eq_divVec
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacTranspose F x).trace = divVec F x := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.diag, jacTranspose, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_right]

private theorem jacTranspose_id_add_smul
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hY : DifferentiableAt ℝ Y x) (t : ℝ) :
    jacTranspose (fun y ↦ y + t • Y y) x = 1 + t • jacTranspose Y x := by
  have hfd : fderiv ℝ (fun y ↦ y + t • Y y) x =
      ContinuousLinearMap.id ℝ _ + t • fderiv ℝ Y x :=
    ((hasFDerivAt_id x).add (hY.hasFDerivAt.const_smul t)).fderiv
  ext k l
  simp [jacTranspose, hfd, Matrix.one_apply, eq_comm]

section MatrixCalculus

open scoped Matrix.Norms.Operator

private def rowsToMatrixCLM (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
    cont := by simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      Matrix.coe_ofLinearEquiv, id_eq] using
        (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }

private theorem contDiff_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k l : Fin n, ContDiff ℝ r (fun y ↦ A y k l)) : ContDiff ℝ r A :=
  (rowsToMatrixCLM n).contDiff.comp (contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun l ↦ hA k l)

private theorem contDiff_adjugate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k l : Fin n, ContDiff ℝ r (fun y ↦ A y k l)) (i j : Fin n) :
    ContDiff ℝ r (fun y ↦ (A y).adjugate i j) := by
  let B : E → Fin n → Fin n → ℝ :=
    fun y k l ↦ if k = j then (if l = i then (1 : ℝ) else 0) else A y k l
  have hB : ContDiff ℝ r B := contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun l ↦ by
    by_cases hk : k = j <;> simp only [B, hk, ↓reduceIte]
    exacts [contDiff_const, hA k l]
  rw [show (fun y ↦ (A y).adjugate i j) = fun y ↦ (rowsToMatrixCLM n (B y)).det from funext fun y ↦
    by rw [Matrix.adjugate_apply]
       congr 1
       ext k l
       simp [rowsToMatrixCLM, B, Matrix.updateRow_apply, Pi.single_apply, eq_comm]]
  exact Matrix.contDiff_det.comp ((rowsToMatrixCLM n).contDiff.comp hB)

private theorem continuous_det_entrywise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k l : Fin n, Continuous (fun y ↦ A y k l)) :
    Continuous (fun y ↦ (A y).det) :=
  contDiff_zero.mp <| Matrix.contDiff_det.comp <|
    contDiff_matrix_of fun k l ↦ contDiff_zero.mpr (hA k l)

private theorem continuous_trace_adjugate_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k l : Fin n, Continuous (fun y ↦ A y k l))
    (hB : ∀ k l : Fin n, Continuous (fun y ↦ B y k l)) :
    Continuous (fun y ↦ ((A y).adjugate * B y).trace) := by
  have hadj_cd := contDiff_adjugate_apply fun k l ↦ contDiff_zero.mpr (hA k l)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact contDiff_zero.mp <| ContDiff.sum fun i _ ↦
    ContDiff.sum fun k _ ↦ (hadj_cd i k).mul (contDiff_zero.mpr (hB k i))

private theorem hasDerivAt_det_one_add_smul_at (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s • B).det) (((1 + t • B).adjugate * B).trace) t := by
  have h := (Matrix.differentiable_det (1 + t • B)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const B).const_add 1)
  rw [one_smul] at h
  exact HasDerivAt.congr_deriv h (Matrix.fderiv_det_apply_adjugate (1 + t • B) B)

end MatrixCalculus

private theorem exists_cutoff_diffeomorph_family {k : ℕ∞ω} (hk : 1 ≤ k) (hle : k ≤ (⊤ : ℕ∞))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ k X) :
    ∃ (Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (R δ : ℝ),
      0 < R ∧ 0 < δ ∧ closure Ω ⊆ ball 0 R ∧ ContDiff ℝ k Y ∧ HasCompactSupport Y ∧
      (∀ x ∈ ball 0 R, Y x = X x) ∧
      ∀ t : ℝ, |t| < δ →
        (∃ D : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
          ∀ x, D x = x + t • Y x) ∧
        ∀ x, 0 < (fderiv ℝ (fun y ↦ y + t • Y y) x).det := by
  obtain ⟨R₀, hR₀⟩ := hbdd.closure.subset_ball 0
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R, 2 * R, hR_pos, by linarith⟩
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ x • X x
  have hY_cd : ContDiff ℝ k Y := (χ.contDiff.of_le hle).smul hX
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport.smul_right
    (hY_cd.of_le hk) one_ne_zero
  set δ : ℝ := (2 * ((L : ℝ) + 1))⁻¹
  have hlt_one : ∀ s : ℝ, |s| < δ → ‖s‖₊ * L < 1 := fun s hs ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    have h1 : |s| * (L : ℝ) ≤ |s| * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [L.coe_nonneg]) (abs_nonneg s)
    have h2 : |s| * ((L : ℝ) + 1) < δ * ((L : ℝ) + 1) := mul_lt_mul_of_pos_right hs (by positivity)
    have h3 : δ * ((L : ℝ) + 1) = 1 / 2 := by
      dsimp only [δ]
      field_simp
    linarith
  have hlip : ∀ s : ℝ, LipschitzWith (‖s‖₊ * L) (fun x ↦ s • Y x) := fun s ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (norm_nonneg s)
  refine ⟨Y, R, δ, hR_pos, by positivity, hR₀.trans (ball_subset_ball (le_max_left _ _)), hY_cd,
    χ.hasCompactSupport.smul_right, fun x hx ↦ by
      simp [Y, χ.one_of_mem_closedBall (ball_subset_closedBall hx)],
    fun t ht ↦ ⟨⟨(hlip t).idAddDiffeomorph (hlt_one t ht) (hY_cd.const_smul t) hk,
      congrFun ((hlip t).coe_idAddDiffeomorph (hlt_one t ht) (hY_cd.const_smul t) hk)⟩,
      fun x ↦ ?_⟩⟩
  have hY_diff : DifferentiableAt ℝ Y x := (hY_cd.of_le hk).differentiable one_ne_zero x
  rw [det_fderiv_eq_det_jacTranspose, jacTranspose_id_add_smul hY_diff t]
  let g : ℝ → ℝ := fun s ↦ (1 + s • jacTranspose Y x).det
  have hg_cont : Continuous g :=
    continuous_det_entrywise fun _ _ ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hg_ne : ∀ s ∈ uIcc 0 t, g s ≠ 0 := fun s hs ↦ by
    have hs_abs : |s| < δ := by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        rw [abs_of_nonneg hs.1]
        exact hs.2.trans_lt (by rwa [abs_of_nonneg h0t] at ht)
      · rw [uIcc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2]
        exact (neg_le_neg hs.1).trans_lt (by rwa [abs_of_nonpos ht0] at ht)
    have hnorm : ‖-(s • fderiv ℝ Y x)‖ < 1 := by
      rw [norm_neg, (hY_diff.hasFDerivAt.const_smul s).fderiv.symm]
      exact (norm_fderiv_le_of_lipschitz ℝ (hlip s)).trans_lt (by exact_mod_cast hlt_one s hs_abs)
    let u := Units.oneSub (-(s • fderiv ℝ Y x)) hnorm
    have hu_val : (u.val : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        fderiv ℝ (fun y ↦ y + s • Y y) x := by
      have hfd_add := ((hasFDerivAt_id x).add (hY_diff.hasFDerivAt.const_smul s)).fderiv
      change fderiv ℝ (fun y ↦ y + s • Y y) x = _ at hfd_add
      rw [hfd_add]
      ext v
      simp [u, sub_eq_add_neg]
    have hmul : LinearMap.det ((u.val : _ →L[ℝ] _).toLinearMap.comp
        (u.inv : _ →L[ℝ] _).toLinearMap) = 1 := by
      have hcomp : (u.val : _ →L[ℝ] _).comp (u.inv : _ →L[ℝ] _) = ContinuousLinearMap.id ℝ _ :=
        u.val_inv
      change LinearMap.det ((u.val : _ →L[ℝ] _).comp (u.inv : _ →L[ℝ] _)).toLinearMap = 1
      rw [hcomp]
      exact LinearMap.det_id
    rw [LinearMap.det_comp] at hmul
    have hdet_ne : (fderiv ℝ (fun y ↦ y + s • Y y) x).det ≠ 0 :=
      hu_val ▸ left_ne_zero_of_mul_eq_one hmul
    rwa [det_fderiv_eq_det_jacTranspose, jacTranspose_id_add_smul hY_diff s] at hdet_ne
  by_contra hle
  rcases (isPreconnected_uIcc.image g hg_cont.continuousOn).Icc_subset
    (mem_image_of_mem g right_mem_uIcc) (mem_image_of_mem g left_mem_uIcc)
    ⟨(lt_of_le_of_ne (not_lt.mp hle) (hg_ne t right_mem_uIcc)).le,
      (by simp [g] : g 0 = 1) ▸ zero_le_one⟩ with ⟨s, hs, hgs⟩
  exact hg_ne s hs hgs

/-- **Small-time preservation of topological frontiers** along `C¹` ambient deformations: for any
compact smooth-boundary domain `Ω ⊆ ℝⁿ` and `X ∈ C¹(ℝⁿ, ℝⁿ)`, eventually for `t` near `0`,
`frontier ((fun x ↦ x + t • X x) '' Ω) = (fun x ↦ x + t • X x) '' frontier Ω`. -/
theorem eventually_frontier_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    ∀ᶠ t : ℝ in 𝓝 0,
      frontier ((fun x ↦ x + t • X x) '' Ω) = (fun x ↦ x + t • X x) '' frontier Ω := by
  obtain ⟨Y, R, δ, _, hδ, hcl_sub, _, _, hY_eq, hD⟩ :=
    exists_cutoff_diffeomorph_family (le_rfl : (1 : ℕ∞ω) ≤ 1) (by simp) hΩ.isBounded hX
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  obtain ⟨⟨D, hD_eq⟩, -⟩ := hD t (by simpa [mem_ball, Real.dist_eq] using ht)
  have hfg : ∀ x ∈ closure Ω, x + t • X x = D.toHomeomorph x := fun x hx ↦ by
    change x + t • X x = D x
    rw [hD_eq x, hY_eq x (hcl_sub hx)]
  rw [image_congr (fun x hx ↦ hfg x (subset_closure hx)),
    image_congr (fun x hx ↦ hfg x (frontier_subset_closure hx))]
  exact (D.toHomeomorph.image_frontier Ω).symm

/-- **Small-time preservation of `IsCompactSmoothDomain`** along smooth ambient deformations: for
any compact smooth-boundary domain `Ω ⊆ ℝⁿ` and `X ∈ C^∞(ℝⁿ, ℝⁿ)`, eventually for `t` near `0`,
`IsCompactSmoothDomain ((fun x ↦ x + t • X x) '' Ω)`. -/
theorem eventually_isCompactSmoothDomain_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ ∞ X) :
    ∀ᶠ t : ℝ in 𝓝 0, IsCompactSmoothDomain ((fun x ↦ x + t • X x) '' Ω) := by
  obtain ⟨Y, R, δ, _, hδ, hcl_sub, _, _, hY_eq, hD⟩ :=
    exists_cutoff_diffeomorph_family (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)) le_rfl hΩ.isBounded hX
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  obtain ⟨⟨D, hD_eq⟩, -⟩ := hD t (by simpa [mem_ball, Real.dist_eq] using ht)
  have hfg : ∀ x ∈ Ω, x + t • X x = D x := fun x hx ↦ by
    rw [hD_eq x, hY_eq x (hcl_sub (subset_closure hx))]
  rw [image_congr hfg, isCompactSmoothDomain_iff]
  have hint : interior (D '' Ω) = D '' interior Ω := (D.toHomeomorph.image_interior Ω).symm
  refine ⟨?_, by rw [hint, show (D '' interior Ω) = D.toHomeomorph '' interior Ω from rfl,
    ← D.toHomeomorph.image_closure, hΩ.closure_interior]; rfl⟩
  rw [hint, isSmoothBoundedDomain_iff]
  obtain ⟨hopen, _, hcharts⟩ := isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior
  have hD_cd : ContDiff ℝ ∞ (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_iff_contDiff.mp D.contMDiff_toFun
  have hDs_cd : ContDiff ℝ ∞ (D.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_iff_contDiff.mp D.contMDiff_invFun
  refine ⟨D.toHomeomorph.isOpenMap _ hopen,
    (hΩ.isCompact.image D.continuous).isBounded.subset (image_mono interior_subset), fun y hy ↦ ?_⟩
  rw [show (D '' interior Ω) = D.toHomeomorph '' interior Ω from rfl,
    ← D.toHomeomorph.image_frontier] at hy
  rcases hy with ⟨x, hx, rfl⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts x hx
  refine ⟨D '' V, φ ∘ D.symm, D.toHomeomorph.isOpenMap V hV, ⟨x, hxV, rfl⟩, hφ.comp hDs_cd,
    by simp [hφ0], fun hgrad0 ↦ hgrad ?_, ?_⟩
  · have hfd_zero : fderiv ℝ (φ ∘ D.symm) (D x) = 0 := by
      change ∇ (φ ∘ ⇑D.symm) (D x) = 0 at hgrad0
      rw [(hasGradientAt_iff_hasFDerivAt.mp
        (((hφ.comp hDs_cd).differentiable (by simp) (D x)).hasGradientAt)).fderiv, hgrad0, map_zero]
    have hcomp := (((hφ.comp hDs_cd).differentiable (by simp) (D x)).hasFDerivAt.comp x
      (hD_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ ((φ ∘ D.symm) ∘ D) x = _ at hcomp
    rw [← (by ext z; simp : φ = (φ ∘ D.symm) ∘ D), hfd_zero, zero_comp] at hcomp
    have h0 := DFunLike.congr_fun ((hasGradientAt_iff_hasFDerivAt.mp
      ((hφ.differentiable (by simp) x).hasGradientAt)).fderiv.symm.trans hcomp) (gradient φ x)
    simp only [InnerProductSpace.toDual_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · ext z
    simp only [mem_inter_iff, mem_image, Function.comp_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw_eq⟩⟩
      rw [D.injective hw_eq] at hw₂
      exact ⟨⟨w₁, hw₁, rfl⟩, by simpa using (Set.ext_iff.mp hchart w₁ |>.mp ⟨hw₁, hw₂⟩).2⟩
    · rintro ⟨⟨w, hwV, rfl⟩, hlt⟩
      exact ⟨⟨w, hwV, rfl⟩, ⟨w, (Set.ext_iff.mp hchart w |>.mpr ⟨hwV, by simpa using hlt⟩).2, rfl⟩⟩

/-- **First Variation of Enclosed Volume (Interior Divergence Form)**: for any compact
smooth-boundary domain `Ω ⊆ ℝⁿ` and any `C¹` vector field `X : ℝⁿ → ℝⁿ`,
`t ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)` has derivative `∫ x in Ω, divVec X x` at `t = 0`. -/
theorem hasDerivAt_volume_real_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    HasDerivAt (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)) (∫ x in Ω, divVec X x) 0 := by
  obtain ⟨Y, R, δ, _, hδ, hcl_sub, hY_cd, _, hY_eq, hD⟩ :=
    exists_cutoff_diffeomorph_family (le_rfl : (1 : ℕ∞ω) ≤ 1) (by simp) hΩ.isBounded hX
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (1 + t • jacTranspose X x).det
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ ((1 + t • jacTranspose X x).adjugate * jacTranspose X x).trace
  have hJX_cont : ∀ k l : Fin n, Continuous (fun x ↦ jacTranspose X x k l) := fun k l ↦
    (EuclideanSpace.proj l).continuous.comp
      ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hF'_joint : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F' p.1 p.2) :=
    continuous_trace_adjugate_mul
      (fun k l ↦ continuous_const.add (continuous_fst.mul ((hJX_cont k l).comp continuous_snd)))
      (fun k l ↦ (hJX_cont k l).comp continuous_snd)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) 1 |>.prod hΩ.isCompact).exists_bound_of_continuousOn
      hF'_joint.continuousOn
  have hΩ_meas : MeasurableSet Ω := hΩ.isClosed.measurableSet
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.isBounded.measure_lt_top⟩
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := F) (F' := F') (bound := fun _ ↦ C) (s := ball (0 : ℝ) 1) (ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (continuous_det_entrywise fun k l ↦
      continuous_const.add (continuous_const.mul (hJX_cont k l))).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ by simp [F]))
    (hF'_joint.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hΩ_meas] with x hx t ht using
      hC (t, x) ⟨ball_subset_closedBall ht, hx⟩) (integrable_const C)
    (Filter.Eventually.of_forall fun x t _ ↦
      hasDerivAt_det_one_add_smul_at (jacTranspose X x) t)).2
  simp_rw [show ∀ x, F' 0 x = divVec X x from fun x ↦ by
    simp [F', Matrix.adjugate_one, trace_jacTranspose_eq_divVec]] at hd_int
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  obtain ⟨⟨D, hD_eq⟩, hdet_pos⟩ := hD t (by simpa [mem_ball, Real.dist_eq] using ht)
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x + t • Y x
  have hΨ_fderiv : ∀ x ∈ Ω, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) Ω x := fun x _ ↦
    ((differentiableAt_fun_id.add
      ((hY_cd.differentiable one_ne_zero x).const_smul t)).hasFDerivAt).hasFDerivWithinAt
  rw [show (fun x ↦ x + t • X x) '' Ω = Ψ '' Ω from
      image_congr fun x hx ↦ by simp [Ψ, hY_eq x (hcl_sub (subset_closure hx))],
    show volume.real (Ψ '' Ω) = ∫ _ in Ψ '' Ω, (1 : ℝ) by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def],
    integral_image_eq_integral_abs_det_fderiv_smul volume hΩ_meas hΨ_fderiv
      (fun x₁ _ x₂ _ heq ↦ D.injective ((hD_eq x₁).trans (heq.trans (hD_eq x₂).symm)))
      (fun _ ↦ (1 : ℝ))]
  refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  have hYX_nhds : Y =ᶠ[𝓝 x] X :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (hcl_sub (subset_closure hx))) hY_eq
  rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x), det_fderiv_eq_det_jacTranspose,
    jacTranspose_id_add_smul (hY_cd.differentiable one_ne_zero x) t,
    show jacTranspose Y x = jacTranspose X x by ext k l; simp [jacTranspose, hYX_nhds.fderiv_eq]]

/-- **First Variation of Enclosed Volume (Boundary Normal Integral Form)**: for `n ≥ 2`, any
compact smooth-boundary domain `Ω ⊆ ℝⁿ`, and any `C¹` vector field `X : ℝⁿ → ℝⁿ`,
`t ↦ volume.real ((fun x ↦ x + t • X x) '' Ω)` has derivative
`∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)` at `t = 0`. -/
theorem hasDerivAt_volume_real_deformation_eq_boundary_integral (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    HasDerivAt (fun t : ℝ ↦ volume.real ((fun x ↦ x + t • X x) '' Ω))
      (∫ x, ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
  have hd := hasDerivAt_volume_real_deformation hΩ hX
  rwa [gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hX.contDiffOn,
    ← hΩ.surfaceMeasure_interior] at hd

private theorem contDiff_jacTranspose_apply
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΨ : ContDiff ℝ 2 Ψ)
    (k l : Fin n) : ContDiff ℝ 1 (fun y ↦ jacTranspose Ψ y k l) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  rw [show (fun y ↦ jacTranspose Ψ y k l) = fun y ↦ fderiv ℝ (fun z ↦ Ψ z l) y (e k) from
    funext fun y ↦ (fderiv_coord_apply
      ((hΨ.of_le (by norm_num)).differentiable one_ne_zero y) l (e k)).symm]
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp
    (((EuclideanSpace.proj l : _ →L[ℝ] ℝ).contDiff.comp hΨ).fderiv_right (m := 1) (by norm_num))

private theorem divVec_piolaPullback
    {Ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiff ℝ 2 Ψ) (hφ : ContDiff ℝ 1 φ) :
    let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ j : Fin n,
      (∑ i : Fin n, (jacTranspose Ψ x).adjugate i j * φ (Ψ x) i) • EuclideanSpace.single j 1
    ContDiff ℝ 1 P ∧ ∀ x, divVec P x = (jacTranspose Ψ x).det * divVec φ (Ψ x) := by
  intro P
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hΨ_coord : ∀ l : Fin n, ContDiff ℝ 2 (fun y ↦ Ψ y l) := fun l ↦
    (EuclideanSpace.proj l : _ →L[ℝ] ℝ).contDiff.comp hΨ
  have hJ_entry_cd := contDiff_jacTranspose_apply hΨ
  have hadj_cd := contDiff_adjugate_apply hJ_entry_cd
  have hφΨ_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ φ (Ψ y) i) := fun i ↦
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff.comp (hφ.comp (hΨ.of_le (by norm_num)))
  have hP_cd : ContDiff ℝ 1 P := ContDiff.sum fun j _ ↦
    (ContDiff.sum fun i _ ↦ (hadj_cd i j).mul (hφΨ_cd i)).smul contDiff_const
  refine ⟨hP_cd, fun x ↦ ?_⟩
  rw [divVec_eq_sum_single (hP_cd.differentiable one_ne_zero x)]
  simp_rw [show ∀ y (k : Fin n), P y k = ∑ i : Fin n, (jacTranspose Ψ y).adjugate i k * φ (Ψ y) i
    from fun y k ↦ coord_sum_smul_single _ k]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ ∑ i : Fin n, (jacTranspose Ψ y).adjugate i j * φ (Ψ y) i) x (e j) =
        ∑ i : Fin n, (fderiv ℝ (fun y ↦ (jacTranspose Ψ y).adjugate i j) x (e j) * φ (Ψ x) i +
          (jacTranspose Ψ x).adjugate i j * fderiv ℝ (fun y ↦ φ (Ψ y) i) x (e j)) := fun j ↦ by
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun y ↦ (jacTranspose Ψ y).adjugate i j * φ (Ψ y) i) x := fun i _ ↦
      ((hadj_cd i j).differentiable one_ne_zero x).mul ((hφΨ_cd i).differentiable one_ne_zero x)
    rw [fderiv_fun_sum hd, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [((((hadj_cd i j).differentiable one_ne_zero x).hasFDerivAt).fun_mul
      (((hφΨ_cd i).differentiable one_ne_zero x).hasFDerivAt)).fderiv, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [show (∑ j : Fin n, fderiv ℝ (fun y ↦ ∑ i : Fin n, (jacTranspose Ψ y).adjugate i j * φ (Ψ y) i)
      x (EuclideanSpace.single j 1)) = ∑ j : Fin n, ∑ i : Fin n,
        (fderiv ℝ (fun y ↦ (jacTranspose Ψ y).adjugate i j) x (e j) * φ (Ψ x) i +
          (jacTranspose Ψ x).adjugate i j * fderiv ℝ (fun y ↦ φ (Ψ y) i) x (e j)) from
    Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp_rw [Finset.sum_add_distrib]
  have hpiola : ∀ i : Fin n,
      ∑ j : Fin n, fderiv ℝ (fun y ↦ (jacTranspose Ψ y).adjugate i j) x (e j) = 0 := fun i ↦ by
    refine Matrix.sum_fderiv_adjugate_eq_zero_of_comm (jacTranspose Ψ) e x
      (fun k l ↦ (hJ_entry_cd k l).differentiable one_ne_zero x) (fun j k l ↦ ?_) i
    have heq_entry : ∀ m : Fin n, (fun y ↦ jacTranspose Ψ y m l) =
        (ContinuousLinearMap.apply ℝ ℝ (e m)) ∘ fderiv ℝ (fun z ↦ Ψ z l) := fun m ↦
      funext fun y ↦ (fderiv_coord_apply
        ((hΨ.of_le (by norm_num)).differentiable one_ne_zero y) l (e m)).symm
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ Ψ z l)) x :=
      ((hΨ_coord l).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [heq_entry k, heq_entry j,
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv,
      ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv]
    exact IsSymmSndFDerivAt.eq ((hΨ_coord l).contDiffAt.isSymmSndFDerivAt (by simp)) (e j) (e k)
  rw [show (∑ j : Fin n, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ (jacTranspose Ψ y).adjugate i j) x (e j) * φ (Ψ x) i) = 0 by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.sum_mul, hpiola i, zero_mul], zero_add, Finset.sum_comm]
  have hchain : ∀ i j : Fin n, fderiv ℝ (fun y ↦ φ (Ψ y) i) x (e j) =
      ∑ l : Fin n, jacTranspose Ψ x j l * fderiv ℝ (fun z ↦ φ z i) (Ψ x) (e l) := fun i j ↦ by
    have hφi_diff : DifferentiableAt ℝ (fun z ↦ φ z i) (Ψ x) :=
      ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff.comp hφ).differentiable one_ne_zero (Ψ x)
    have hcomp := (hφi_diff.hasFDerivAt.comp x
      ((hΨ.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ ((fun z ↦ φ z i) ∘ Ψ) x (e j) = _
    rw [hcomp, comp_apply, ← sum_coord_smul_single (fderiv ℝ Ψ x (e j)), map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [jacTranspose, map_smul, smul_eq_mul, e]
  simp_rw [hchain, Finset.mul_sum]
  have hsecond : ∀ i : Fin n, (∑ j : Fin n, ∑ l : Fin n, (jacTranspose Ψ x).adjugate i j *
      (jacTranspose Ψ x j l * fderiv ℝ (fun z ↦ φ z i) (Ψ x) (e l))) =
      (jacTranspose Ψ x).det * fderiv ℝ (fun z ↦ φ z i) (Ψ x) (e i) := fun i ↦ by
    rw [Finset.sum_comm, show (∑ l : Fin n, ∑ j : Fin n, (jacTranspose Ψ x).adjugate i j *
        (jacTranspose Ψ x j l * fderiv ℝ (fun z ↦ φ z i) (Ψ x) (e l))) =
        ∑ l : Fin n, ((jacTranspose Ψ x).adjugate * jacTranspose Ψ x) i l *
          fderiv ℝ (fun z ↦ φ z i) (Ψ x) (e l) from Finset.sum_congr rfl fun l _ ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Matrix.adjugate_mul]
    simp [Matrix.one_apply]
  simp_rw [hsecond, ← Finset.mul_sum]
  rw [divVec_eq_sum_single (hφ.differentiable one_ne_zero (Ψ x))]

private theorem exists_testFunction_approx_unit_on_isCompact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV_cont : Continuous V)
    (hV_ne : ∀ y ∈ K, V y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)),
      (∀ y, ‖φ y‖ ≤ 1) ∧
        ∀ y ∈ K, (1 - ε) * ‖V y‖ ≤ ⟪(φ y : EuclideanSpace ℝ (Fin n)), V y⟫_ℝ := by
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ ‖V y‖⁻¹ • V y
  have hu_unit : ∀ y ∈ K, ‖u y‖ = 1 := fun y hy ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hV_ne y hy))]
  have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ ball (x : EuclideanSpace ℝ (Fin n)) (2 * r), ‖u x - u y‖ < ε := fun ⟨x, hx⟩ ↦ by
    have hcontAt : ContinuousAt u x :=
      (hV_cont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (hV_ne x hx))).smul
        hV_cont.continuousAt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hcontAt (ball_mem_nhds (u x) hε))
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    have hy' : y ∈ ball x δ := by
      rw [show 2 * (δ / 2) = δ by ring] at hy
      exact hy
    have huy : u y ∈ ball (u x) ε := hsub hy'
    rw [mem_ball, dist_comm, dist_eq_norm] at huy
    exact huy
  let rad : K → ℝ := fun x ↦ Classical.choose (hex x)
  have hrad_pos : ∀ x : K, 0 < rad x := fun x ↦ (Classical.choose_spec (hex x)).1
  have hrad_close : ∀ (x : K), ∀ y ∈ ball (x : EuclideanSpace ℝ (Fin n)) (2 * rad x),
      ‖u x - u y‖ < ε := fun x ↦ (Classical.choose_spec (hex x)).2
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ ball (x : EuclideanSpace ℝ (Fin n)) (rad x)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩)⟩)
  let W : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ s, ball (i : EuclideanSpace ℝ (Fin n)) (rad i)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  obtain ⟨χ, hχ_cmd, hχ_eq1, hχ_supp, hχ_W, hχ_Icc⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hW_open hs_cov
  have hχ_cd : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_cmd
  let b : (i : K) → ContDiffBump (i : EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨rad i, 2 * rad i, hrad_pos i, by linarith [hrad_pos i]⟩
  have hb_cd : ∀ i : K, ContDiff ℝ ∞ (b i : EuclideanSpace ℝ (Fin n) → ℝ) := fun i ↦ (b i).contDiff
  have hb_nn : ∀ (i : K) y, 0 ≤ b i y := fun i y ↦ (b i).nonneg' y
  have hb_one : ∀ (i : K) {y}, y ∈ ball (i : EuclideanSpace ℝ (Fin n)) (rad i) → b i y = 1 :=
    fun i {y} hy ↦ (b i).one_of_mem_closedBall (ball_subset_closedBall hy)
  have hb_zero : ∀ (i : K) {y}, 2 * rad i ≤ dist y (i : EuclideanSpace ℝ (Fin n)) → b i y = 0 :=
    fun i {y} hy ↦ (b i).zero_of_le_dist hy
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 - χ y) + ∑ i ∈ s, b i y
  have hS_ge_one : ∀ y, 1 ≤ S y := fun y ↦ by
    have hsum_nn : 0 ≤ ∑ i ∈ s, b i y := Finset.sum_nonneg fun i _ ↦ hb_nn i y
    by_cases hyW : y ∈ W
    · rcases mem_iUnion₂.mp hyW with ⟨i, his, hyi⟩
      have h1 : 1 ≤ ∑ j ∈ s, b j y :=
        (hb_one i hyi).symm.le.trans (Finset.single_le_sum (fun j _ ↦ hb_nn j y) his)
      have hχ1 : 0 ≤ 1 - χ y := sub_nonneg.mpr (hχ_Icc y).2
      dsimp only [S]
      linarith
    · have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hyW (hχ_W h)
      dsimp only [S]
      linarith
  have hS_pos : ∀ y, 0 < S y := fun y ↦ lt_of_lt_of_le zero_lt_one (hS_ge_one y)
  have hS_cd : ContDiff ℝ ∞ S :=
    (contDiff_const.sub hχ_cd).add (ContDiff.sum fun i _ ↦ hb_cd i)
  let φ_fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (χ y / S y) • ∑ i ∈ s, b i y • u i
  have hφ_cd : ContDiff ℝ ∞ φ_fn :=
    (hχ_cd.div hS_cd fun y ↦ (hS_pos y).ne').smul
      (ContDiff.sum fun i _ ↦ (hb_cd i).smul contDiff_const)
  have hφ_supp : HasCompactSupport φ_fn :=
    HasCompactSupport.of_support_subset_isCompact hχ_supp fun y hy ↦
      subset_tsupport χ fun h0 ↦ hy (by simp [φ_fn, h0])
  have hφ_norm : ∀ y, ‖φ_fn y‖ ≤ 1 := fun y ↦ by
    rcases hχ_Icc y with ⟨hχ0, hχ1⟩
    have hsum_norm : ‖∑ i ∈ s, b i y • u i‖ ≤ ∑ i ∈ s, b i y :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hb_nn i y), hu_unit i i.property, mul_one]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hχ0, abs_of_pos (hS_pos y),
      div_mul_eq_mul_div, div_le_one (hS_pos y)]
    have hle1 : χ y * ‖∑ i ∈ s, b i y • u i‖ ≤ 1 * ∑ i ∈ s, b i y :=
      mul_le_mul hχ1 hsum_norm (norm_nonneg _) zero_le_one
    dsimp only [S]
    linarith
  refine ⟨⟨φ_fn, hφ_cd, hφ_supp, by simp⟩, hφ_norm, fun y hy ↦ ?_⟩
  have hχy : χ y = 1 := hχ_eq1.self_of_nhdsSet _ hy
  have hSy_eq : S y = ∑ i ∈ s, b i y := by simp [S, hχy]
  have hdiff_eq : φ_fn y - u y = (S y)⁻¹ • ∑ i ∈ s, b i y • (u i - u y) := by
    have hu_eq : u y = (S y)⁻¹ • ∑ i ∈ s, b i y • u y := by
      rw [← Finset.sum_smul, ← hSy_eq, inv_smul_smul₀ (hS_pos y).ne']
    dsimp only [φ_fn]
    rw [hχy, one_div]
    conv_lhs => rw [hu_eq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (b i y) (u i) (u y)).symm
  have hsub_u : ‖φ_fn y - u y‖ ≤ ε := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hS_pos y),
      inv_mul_le_iff₀ (hS_pos y)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, ← hSy_eq]))
    by_cases hyi : dist y (i : EuclideanSpace ℝ (Fin n)) < 2 * rad i
    · rw [norm_smul, Real.norm_of_nonneg (hb_nn i y)]
      exact mul_le_mul_of_nonneg_left (hrad_close i y hyi).le (hb_nn i y)
    · rw [hb_zero i (not_lt.mp hyi), zero_smul, norm_zero, zero_mul]
  have huy : ⟪u y, V y⟫_ℝ = ‖V y‖ := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hV_ne y hy)), one_mul]
  have hcs : -⟪φ_fn y - u y, V y⟫_ℝ ≤ ε * ‖V y‖ :=
    (neg_le_abs _).trans <|
      (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right hsub_u (norm_nonneg _)
  have hsp : ⟪φ_fn y, V y⟫_ℝ = ⟪u y, V y⟫_ℝ + ⟪φ_fn y - u y, V y⟫_ℝ := by
    rw [inner_sub_left]
    ring
  change (1 - ε) * ‖V y‖ ≤ ⟪φ_fn y, V y⟫_ℝ
  linarith

private theorem deriv_adjugate_one_add_smul_zero (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ (1 + s • B).adjugate i j) ((B.trace • 1 - B) i j) 0 := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (1 + s • B).adjugate
  have hA_cd : ∀ p q : Fin n, ContDiff ℝ ∞ (fun s : ℝ ↦ A s p q) :=
    contDiff_adjugate_apply fun _ _ ↦ contDiff_const.add (contDiff_id.smul contDiff_const)
  have hA_hd : ∀ p q : Fin n, HasDerivAt (fun s ↦ A s p q) (deriv (fun s ↦ A s p q) 0) 0 :=
    fun p q ↦ ((hA_cd p q).differentiable (by simp) 0).hasDerivAt
  have hlhs : HasDerivAt (fun s : ℝ ↦ (1 + s • B).det * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
      (deriv (fun s ↦ A s i j) 0 + B i j) 0 := by
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦
      (hA_hd i k).mul (((hasDerivAt_id (0 : ℝ)).smul_const (B k j)).const_add
        ((1 : Matrix (Fin n) (Fin n) ℝ) k j))
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · have hm :=
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (Matrix.adjugate_mul (1 + s • B))
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm
      rw [← hm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [A, Matrix.adjugate_one, one_mul, Finset.sum_add_distrib, Matrix.one_apply]
  have hu := hlhs.unique ((Matrix.hasDerivAt_det_one_add_smul B).mul_const _)
  exact (hA_hd i j).congr_deriv
    (by simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; linarith)

private theorem perimeter_diffeomorph_image_eq (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (D : EuclideanSpace ℝ (Fin n) ≃ₘ^2⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n))
    (hdet_pos : ∀ x, 0 < (fderiv ℝ (D : _ → _) x).det)
    {J_vec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hJ_cont : Continuous J_vec)
    (hJ_pos : ∀ x ∈ frontier (interior Ω), J_vec x ≠ 0)
    (hJ_eq : ∀ x ∈ frontier (interior Ω), ∀ i : Fin n,
      J_vec x i = ∑ j : Fin n, (jacTranspose D x).adjugate i j * boundaryOutwardUnitNormal Ω x j) :
    TauCeti.perimeter volume ⊤ (D '' Ω) =
      ENNReal.ofReal (∫ x, ‖J_vec x‖ ∂surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  have hD_cd : ContDiff ℝ 2 (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_iff_contDiff.mp D.contMDiff_toFun
  have hK_cpt := isCompact_frontier_interior hΩ.isSmoothBoundedDomain_interior
  have hs_meas : MeasurableSet (D '' Ω) := (hΩ.isCompact.image D.continuous).isClosed.measurableSet
  have hD_fderiv : ∀ x ∈ Ω, HasFDerivWithinAt (D : _ → _) (fderiv ℝ (D : _ → _) x) Ω x :=
    fun x _ ↦ (((hD_cd.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      |>.hasFDerivWithinAt)
  have hpiola_gg : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)),
      ∫ y in D '' Ω, divergenceCLM φ y =
        ∫ x, ⟪(φ (D x) : EuclideanSpace ℝ (Fin n)), J_vec x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
    intro φ
    obtain ⟨hP_cd, hP_div⟩ := divVec_piolaPullback hD_cd (φ.contDiff.of_le (by simp))
    let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ∑ j : Fin n,
      (∑ i : Fin n, (jacTranspose D x).adjugate i j * φ (D x) i) • EuclideanSpace.single j 1
    simp_rw [show ∀ y, divergenceCLM φ y = divVec φ y from fun y ↦ by
      rw [divergenceCLM_apply, divVec_eq_trace]]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.isClosed.measurableSet hD_fderiv
      (fun _ _ _ _ h ↦ D.injective h),
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ by
        rw [smul_eq_mul, abs_of_pos (hdet_pos x), det_fderiv_eq_det_jacTranspose, ← hP_div x],
      gaussGreen_outward hn hΩ isOpen_univ (subset_univ _) hP_cd.contDiffOn,
      ← hΩ.surfaceMeasure_interior]
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [euclid_inner_eq_sum, euclid_inner_eq_sum,
      show (∑ j : Fin n, P x j * boundaryOutwardUnitNormal Ω x j) = ∑ j : Fin n, ∑ i : Fin n,
        (jacTranspose D x).adjugate i j * φ (D x) i * boundaryOutwardUnitNormal Ω x j from
        Finset.sum_congr rfl fun j _ ↦ by rw [coord_sum_smul_single _ j, Finset.sum_mul],
      show (∑ i : Fin n, (φ (D x)) i * J_vec x i) = ∑ i : Fin n, ∑ j : Fin n,
        (φ (D x)) i * ((jacTranspose D x).adjugate i j * boundaryOutwardUnitNormal Ω x j) from
        Finset.sum_congr rfl fun i _ ↦ by rw [hJ_eq x hx i, Finset.mul_sum],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨C_t, hC_t⟩ := hK_cpt.exists_bound_of_continuousOn hJ_cont.norm.continuousOn
  have hF_int : Integrable (fun x ↦ ‖J_vec x‖) (surfaceMeasure (interior Ω)) :=
    (integrable_const C_t).mono' hJ_cont.norm.aestronglyMeasurable
      (by filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx; simpa using hC_t x hx)
  have hφJ_int : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)),
      (∀ y, ‖φ y‖ ≤ 1) → Integrable (fun x ↦ ⟪(φ (D x) : EuclideanSpace ℝ (Fin n)), J_vec x⟫_ℝ)
        (surfaceMeasure (interior Ω)) := fun φ hφ ↦
    hF_int.mono' (Continuous.inner (𝕜 := ℝ) (φ.continuous.comp D.continuous)
      hJ_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _
        |>.trans ((mul_le_mul_of_nonneg_right (hφ (D x)) (norm_nonneg _)).trans_eq (one_mul _))))
  rw [TauCeti.perimeter_eq_iSup hs_meas.nullMeasurableSet]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [hpiola_gg φ]
    exact integral_mono_ae (hφJ_int φ hφ) hF_int (Filter.Eventually.of_forall
      fun x ↦ (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hφ (D x)) (norm_nonneg _)).trans_eq (one_mul _))
  · refine ENNReal.le_of_forall_pos_le_add fun δ₀ hδ₀ _ ↦ ?_
    set I_t : ℝ := ∫ x, ‖J_vec x‖ ∂surfaceMeasure (interior Ω)
    have hIt_nn : 0 ≤ I_t := integral_nonneg fun x ↦ norm_nonneg (J_vec x)
    set ε : ℝ := (δ₀ : ℝ) / (I_t + 1)
    obtain ⟨φ, hφ_norm, hφ_ge⟩ := exists_testFunction_approx_unit_on_isCompact
      (hK_cpt.image D.continuous) (hJ_cont.comp D.symm.continuous)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hJ_pos x hx)
      (ε := ε) (div_pos (by exact_mod_cast hδ₀) (by linarith))
    have hφ_int : (1 - ε) * I_t ≤ ∫ y in D '' Ω, divergenceCLM φ y := by
      rw [hpiola_gg φ, ← integral_const_mul]
      refine integral_mono_ae (hF_int.const_mul (1 - ε)) (hφJ_int φ hφ_norm) ?_
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      simpa using hφ_ge (D x) ⟨x, hx, rfl⟩
    have hI_le : I_t ≤ (∫ y in D '' Ω, divergenceCLM φ y) + (δ₀ : ℝ) := by
      have hεI : ε * I_t ≤ (δ₀ : ℝ) := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [NNReal.coe_nonneg δ₀]
      rw [sub_mul, one_mul] at hφ_int
      linarith
    refine (ENNReal.ofReal_le_ofReal hI_le).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_coe_nnreal]
    exact add_le_add_left (le_iSup₂_of_le
      (f := fun (ψ : 𝓓(⊤, EuclideanSpace ℝ (Fin n))) (_ : ∀ y, ‖ψ y‖ ≤ 1) ↦
        ENNReal.ofReal (∫ y in D '' Ω, divergenceCLM ψ y)) φ hφ_norm le_rfl) δ₀

private theorem inner_deriv_cofactor_eq_boundaryTangentialDiv (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (interior Ω)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i : Fin n, v i = ∑ j : Fin n, ((jacTranspose X x).trace • (1 : Matrix (Fin n) (Fin n) ℝ)
      - jacTranspose X x) i j * boundaryOutwardUnitNormal Ω x j) :
    ⟪boundaryOutwardUnitNormal Ω x, v⟫_ℝ = boundaryTangentialDiv Ω X x := by
  let ν := boundaryOutwardUnitNormal Ω x
  have hv' : ∀ i : Fin n, v i =
      (jacTranspose X x).trace * ν i - ∑ j : Fin n, jacTranspose X x i j * ν j := fun i ↦ by
    rw [hv i]
    change (∑ j : Fin n, ((jacTranspose X x).trace • (1 : Matrix (Fin n) (Fin n) ℝ) -
      jacTranspose X x) i j * ν j) = _
    simp_rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
    simp
  rw [show boundaryOutwardUnitNormal Ω x = ν from rfl, euclid_inner_eq_sum]
  simp_rw [hv', mul_sub, Finset.sum_sub_distrib]
  have htr_part : (∑ i : Fin n, ν i * ((jacTranspose X x).trace * ν i)) = divVec X x := by
    rw [show (∑ i : Fin n, ν i * ((jacTranspose X x).trace * ν i)) =
        (jacTranspose X x).trace * ∑ i : Fin n, ν i * ν i by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← euclid_inner_eq_sum, real_inner_self_eq_norm_sq,
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx, one_pow, mul_one,
      trace_jacTranspose_eq_divVec]
  have hnorm_part : (∑ i : Fin n, ν i * ∑ j : Fin n, jacTranspose X x i j * ν j) =
      ⟪ν, fderiv ℝ X x ν⟫_ℝ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, euclid_inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ i : Fin n, ν i * (jacTranspose X x i j * ν j)) =
        (∑ i : Fin n, ν i * jacTranspose X x i j) * ν j by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ i : Fin n, ν i * jacTranspose X x i j = fderiv ℝ X x ν j by
        conv_rhs => rw [← sum_coord_smul_single ν]
        rw [map_sum]
        simp [jacTranspose, Finset.sum_apply, map_smul, smul_eq_mul], mul_comm]
  rw [htr_part, hnorm_part, boundaryTangentialDiv_apply]

private theorem exists_cofactorNormalFamily (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X) :
    ∃ (J J' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ t, Continuous (J t)) ∧ Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ J' p.1 p.2) ∧
      (∀ t x, HasDerivAt (fun s ↦ J s x) (J' t x) t) ∧
      (∀ x ∈ frontier (interior Ω), J 0 x = boundaryOutwardUnitNormal Ω x) ∧
      (∀ t, ∀ x ∈ frontier (interior Ω), ∀ i : Fin n,
        J t x i = ∑ j : Fin n, (1 + t • jacTranspose X x).adjugate i j *
          boundaryOutwardUnitNormal Ω x j) ∧
      (∀ x ∈ frontier (interior Ω), ⟪J 0 x, J' 0 x⟫_ℝ = boundaryTangentialDiv Ω X x) := by
  obtain ⟨N, _, hN_cd, _, _, _, _, _, hN_eq⟩ :=
    exists_unitNorm_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let jCoord : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i p ↦ ∑ j : Fin n, (1 + p.1 • jacTranspose X p.2).adjugate i j * N p.2 j
  have hadj_cd : ∀ i j : Fin n,
      ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1 + p.1 • jacTranspose X p.2).adjugate i j) :=
    contDiff_adjugate_apply fun k l ↦ contDiff_const.add
      (contDiff_fst.smul ((contDiff_jacTranspose_apply hX k l).comp contDiff_snd))
  have hjCoord_cd : ∀ i : Fin n, ContDiff ℝ 1 (jCoord i) := fun i ↦ ContDiff.sum fun j _ ↦
    (hadj_cd i j).mul (((EuclideanSpace.proj j : _ →L[ℝ] ℝ).contDiff.comp
      (hN_cd.of_le (by simp))).comp contDiff_snd)
  let J : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ ∑ i : Fin n, jCoord i (t, x) • e i
  let jCoord' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun i p ↦ fderiv ℝ (jCoord i) p (1, 0)
  let J' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ ∑ i : Fin n, jCoord' i (t, x) • e i
  have hjCoord_deriv : ∀ (i : Fin n) t x,
      HasDerivAt (fun s ↦ jCoord i (s, x)) (jCoord' i (t, x)) t := fun i t x ↦ by
    have h1 : HasFDerivAt (jCoord i) (fderiv ℝ (jCoord i) (t, x)) (t, x) :=
      ((hjCoord_cd i).differentiable one_ne_zero (t, x)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t := by
      simpa using (hasFDerivAt_prodMk_left t x).hasDerivAt
    simpa [Function.comp_def] using h1.comp_hasDerivAt t h2
  have hJ0_eq : ∀ x ∈ frontier (interior Ω), J 0 x = boundaryOutwardUnitNormal Ω x := fun x hx ↦ by
    rw [← hN_eq x hx, ← sum_coord_smul_single (N x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show jCoord i (0, x) = N x i by simp [jCoord, Matrix.adjugate_one, Matrix.one_apply]]
  refine ⟨J, J',
    fun t ↦ (contDiff_zero (𝕜 := ℝ)).mp <| ContDiff.sum fun i _ ↦ (contDiff_zero (𝕜 := ℝ)).mpr <|
      ((hjCoord_cd i).continuous.comp (continuous_const.prodMk continuous_id)).smul
        continuous_const,
    (contDiff_zero (𝕜 := ℝ)).mp <| ContDiff.sum fun i _ ↦ (contDiff_zero (𝕜 := ℝ)).mpr <|
      (((hjCoord_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
        continuous_const,
    fun t x ↦ HasDerivAt.fun_sum fun i _ ↦ (hjCoord_deriv i t x).smul_const (e i),
    hJ0_eq, fun t x hx i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coord_sum_smul_single (fun m ↦ jCoord m (t, x)) i]
    dsimp only [jCoord]
    rw [hN_eq x hx]
  · rw [hJ0_eq x hx]
    refine inner_deriv_cofactor_eq_boundaryTangentialDiv hn hΩ hx fun i ↦ ?_
    rw [coord_sum_smul_single (fun m ↦ jCoord' m (0, x)) i,
      (hjCoord_deriv i 0 x).unique (HasDerivAt.fun_sum fun j _ ↦
        (deriv_adjugate_one_add_smul_zero (jacTranspose X x) i j).mul_const (N x j)), hN_eq x hx]

/-- **First Variation of De Giorgi Perimeter (Tangential Divergence Form)**: for `n ≥ 2`, any
compact smooth-boundary domain `Ω ⊆ ℝⁿ`, and any `C²` vector field `X : ℝⁿ → ℝⁿ`,
`t ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal` is differentiable at `t = 0`
with derivative `∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω)`. -/
theorem hasDerivAt_perimeter_toReal_deformation (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X) :
    HasDerivAt
      (fun t : ℝ ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal)
      (∫ x, boundaryTangentialDiv Ω X x ∂surfaceMeasure (interior Ω)) 0 := by
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
  obtain ⟨J, J', hJ_t_cont, hJ'_cont, hJ_hasDerivAt, hJ0_eq, hJ_coord_eq, hJ'0_inner⟩ :=
    exists_cofactorNormalFamily hn hΩ hX
  obtain ⟨Y, R, δ, _, hδ, hcl_sub, hY_cd, _, hY_eq, hD⟩ :=
    exists_cutoff_diffeomorph_family (by norm_num : (1 : ℕ∞ω) ≤ 2) (by simp) hΩ.isBounded hX
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 1
    |>.prod (isCompact_frontier_interior hΩ.isSmoothBoundedDomain_interior))
    |>.exists_bound_of_continuousOn hJ'_cont.continuousOn
  set Bnd : ℝ := max M 0
  set δ₁ : ℝ := min (min δ 1) ((2 * (Bnd + 1))⁻¹)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ zero_lt_one) (by positivity)
  have hJ_norm_pos : ∀ t ∈ ball (0 : ℝ) δ₁, ∀ x ∈ frontier (interior Ω), 1 / 2 ≤ ‖J t x‖ :=
    fun t ht x hx ↦ by
      have ht_abs : |t| < δ₁ := by simpa [mem_ball, Real.dist_eq] using ht
      have ht1 : |t| ≤ 1 := ht_abs.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hseg : uIcc 0 t ⊆ closedBall (0 : ℝ) 1 := fun s hs ↦ by
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        rcases le_total 0 t with h0t | ht0
        · rw [uIcc_of_le h0t] at hs
          rw [abs_of_nonneg hs.1]
          exact hs.2.trans (by rwa [abs_of_nonneg h0t] at ht1)
        · rw [uIcc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2]
          exact (neg_le_neg hs.1).trans (by rwa [abs_of_nonpos ht0] at ht1)
      have hdiff_le : ‖J t x - J 0 x‖ ≤ Bnd * |t| := by
        simpa [Real.norm_eq_abs] using
          (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun s ↦ J s x) (f' := fun s ↦ J' s x) (C := Bnd)
            (fun s _ ↦ (hJ_hasDerivAt s x).hasDerivWithinAt)
            (fun s hs ↦ (hM (s, x) ⟨hseg hs, hx⟩).trans (le_max_left M 0))
            left_mem_uIcc right_mem_uIcc
      have hBM_lt : Bnd * |t| ≤ 1 / 2 := by
        have hB1 : 0 < Bnd + 1 := by linarith [le_max_right M 0]
        have h2 : Bnd * |t| ≤ (Bnd + 1) * (2 * (Bnd + 1))⁻¹ :=
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)).trans
            (mul_le_mul_of_nonneg_left (ht_abs.le.trans (min_le_right _ _)) hB1.le)
        have h3 : (Bnd + 1) * (2 * (Bnd + 1))⁻¹ = 1 / 2 := by field_simp
        linarith
      have hnorm0 : ‖J 0 x‖ = 1 :=
        (hJ0_eq x hx).symm ▸ norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx
      have htri : ‖J 0 x‖ ≤ ‖J t x‖ + ‖J t x - J 0 x‖ :=
        (show ‖J 0 x‖ = ‖J t x - (J t x - J 0 x)‖ by abel_nf) ▸ norm_sub_le _ _
      linarith
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ ‖J t x‖
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ ⟪J t x, J' t x⟫_ℝ / ‖J t x‖
  have hF_deriv : ∀ x ∈ frontier (interior Ω), ∀ t ∈ ball (0 : ℝ) δ₁,
      HasDerivAt (fun s ↦ F s x) (F' t x) t := fun x hx t ht ↦ by
    have hne : ‖J t x‖ ≠ 0 := by linarith [hJ_norm_pos t ht x hx]
    have hsqrt := (by simpa [real_inner_self_eq_norm_sq, real_inner_comm (J' t x) (J t x), two_mul]
      using (hJ_hasDerivAt t x).inner ℝ (hJ_hasDerivAt t x) :
        HasDerivAt (fun s ↦ ‖J s x‖ ^ 2) (2 * ⟪J t x, J' t x⟫_ℝ) t).sqrt (by positivity)
    rw [show (fun s ↦ Real.sqrt (‖J s x‖ ^ 2)) = fun s ↦ F s x from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt.congr_deriv (by dsimp only [F']; field_simp [hne])
  have hF'_bound : ∀ x ∈ frontier (interior Ω), ∀ t ∈ ball (0 : ℝ) δ₁, ‖F' t x‖ ≤ Bnd :=
    fun x hx t ht ↦ by
      have hpos : 0 < ‖J t x‖ := by linarith [hJ_norm_pos t ht x hx]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
        ((hM (t, x) ⟨ball_subset_closedBall (ball_subset_ball
          ((min_le_left _ _).trans (min_le_right _ _)) ht), hx⟩).trans (le_max_left M 0))
        (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hF'0_ae_cont : AEStronglyMeasurable (F' 0) (surfaceMeasure (interior Ω)) := by
    refine (Continuous.inner (𝕜 := ℝ) (hJ_t_cont 0) (show Continuous (fun x ↦ J' 0 x) from
      hJ'_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)))
      |>.aestronglyMeasurable.congr ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    dsimp only [F']
    rw [hJ0_eq x hx, norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx,
      div_one]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := surfaceMeasure (interior Ω)) (F := F) (F' := F') (bound := fun _ ↦ Bnd)
    (s := ball (0 : ℝ) δ₁) (ball_mem_nhds 0 hδ₁_pos)
    (Filter.Eventually.of_forall fun t ↦ (hJ_t_cont t).norm.aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).congr (by
      filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      dsimp only [F]
      rw [hJ0_eq x hx, norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx]))
    hF'0_ae_cont
    (by filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx t ht using
      hF'_bound x hx t ht) (integrable_const Bnd)
    (by filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx t ht using
      hF_deriv x hx t ht)).2
  have hae_F'0 : F' 0 =ᵐ[surfaceMeasure (interior Ω)] boundaryTangentialDiv Ω X := by
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    dsimp only [F']
    rw [← hJ'0_inner x hx, hJ0_eq x hx,
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hx, div_one]
  rw [integral_congr_ae hae_F'0] at hd_int
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ₁_pos] with t ht
  obtain ⟨⟨D, hD_eq⟩, hdet_pos⟩ := hD t ((by simpa [mem_ball, Real.dist_eq] using ht : |t| < δ₁)
    |>.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hD_fun : (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ x + t • Y x := funext hD_eq
  rw [show (fun x ↦ x + t • X x) '' Ω = D '' Ω from
      image_congr fun x hx ↦ by rw [hD_eq x, hY_eq x (hcl_sub (subset_closure hx))],
    perimeter_diffeomorph_image_eq hn hΩ D (fun x ↦ hD_fun ▸ hdet_pos x) (hJ_t_cont t)
      (fun x hx ↦ norm_ne_zero_iff.mp (by linarith [hJ_norm_pos t ht x hx]))
      (fun x hx i ↦ by
        have hYX_nhds : Y =ᶠ[𝓝 x] X := Filter.eventually_of_mem
          (isOpen_ball.mem_nhds (hcl_sub (frontier_subset_closure (hΩ.frontier_interior ▸ hx))))
          hY_eq
        rw [show jacTranspose D x = 1 + t • jacTranspose X x by
          rw [hD_fun,
            jacTranspose_id_add_smul ((hY_cd.of_le (by norm_num)).differentiable one_ne_zero x) t]
          congr 2
          ext k l
          simp [jacTranspose, hYX_nhds.fderiv_eq], hJ_coord_eq t x hx i]),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg (J t x))]

/-- **First Variation of De Giorgi Perimeter (Mean Curvature Form)**: for `n ≥ 2`, any compact
smooth-boundary domain `Ω ⊆ ℝⁿ`, and any `C²` vector field `X : ℝⁿ → ℝⁿ`,
`t ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal` is differentiable at `t = 0`
with derivative equal to the boundary integral of `boundaryMeanCurvature Ω * ⟪X, ν_out⟫`. -/
theorem hasDerivAt_perimeter_toReal_deformation_eq_meanCurvature (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X) :
    HasDerivAt
      (fun t : ℝ ↦ (TauCeti.perimeter volume ⊤ ((fun x ↦ x + t • X x) '' Ω)).toReal)
      (∫ x, boundaryMeanCurvature Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure (interior Ω)) 0 := by
  have hd := hasDerivAt_perimeter_toReal_deformation hn hΩ hX
  rwa [integral_boundaryTangentialDiv_eq hn hΩ hX] at hd

end FirstVariation

end TauCeti.PDE
