module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Sobolev `W^{1,2}` Integration by Parts, Tensor Green Formula, and Compact Vector Traces

Exact Euclidean Gauss–Green and Sobolev `W^{1,2}` integration-by-parts identities, orthogonal
normal–tangential boundary vector splittings, symmetric-tensor Green's formula, and compact
vector/partial boundary trace operators on bounded Lipschitz domains `Ω ⊆ ℝ^d` in Lean with
standard axioms.

## Main declarations

* Outward normal & splitting: `euclideanOuterNormal`, `normalComp`, `tangentialComp`,
  `measurable_euclideanOuterNormal`, `norm_euclideanOuterNormal_eq_one_or_eq_zero`,
  `norm_euclideanOuterNormal_le_one`, `normalComp_tangentialComp`,
  `inner_eq_normalComp_mul_add_inner_tangentialComp`,
  `inner_eq_normalComp_mul_add_inner_tangentialComp_euclideanOuterNormal`.
* Gauss–Green & Green formulas: `integral_trace_fderiv_eq_euclideanSurfaceMeasure`,
  `frontierTraceEuclidL_eq_euclideanFrontierTraceL`,
  `integrable_euclideanFrontierTraceL_mul_outerNormal`,
  `integral_w1pPartialDerivL_mul_add_eq_surface`, `inner_sobolevGrad_add_sobolevDiv_eq_surface`,
  `integral_sobolevDivL_eq_surface`, `green_formula_symmTensor_H1`.
* Compact traces & witnesses: `isCompactOperator_frontierTraceEuclidL`,
  `isCompactOperator_partialBoundaryTraceL`, `isCompactOperator_vecFrontierTraceEuclidL`,
  `isCompactOperator_vecPartialBoundaryTraceL`,
  `isCompactOperator_vecFrontierTraceEuclidL_comp_subtypeL`,
  `isCompactOperator_vecPartialBoundaryTraceL_comp_subtypeL`,
  `isCompactOperator_vecFrontierTraceEuclidL_mixedDirichlet`,
  `isCompactOperator_vecPartialBoundaryTraceL_mixedDirichlet`, `nontrivial_w1p_unitBall_fin_two`,
  `nontrivial_sobolevH1Vec_unitBall_fin_two`, `unitBall_fin_two_trace_green_witness`.

## References

* Yunru Bai, Nicușor Costea, Shengda Zeng, *Existence results for variational-hemivariational
  inequality systems with nonlinear couplings*, arXiv:2207.07076 (2022) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
open PaperLib.Analysis.Sobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace Topology

/-! ### 1. Measurable Outward Normal and Normal–Tangential Decomposition -/

section OuterNormalAndSplitting
variable {d : ℕ}
/-- Global Borel-measurable outward normal vector field of `Ω ⊆ ℝ^d` (`0` outside `∂*Ω`). -/
def euclideanOuterNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω

/-- Definitional formula for `euclideanOuterNormal`. -/
theorem euclideanOuterNormal_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanOuterNormal Ω = TauCeti.outerNormalBorel volume ⊤ Ω := by rfl

@[simp, grind =] theorem euclideanOuterNormal_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ Ω) :
    euclideanOuterNormal Ω x = TauCeti.outerNormal volume ⊤ Ω x := by
  exact TauCeti.outerNormalBorel_of_mem hx

@[simp, grind =] theorem euclideanOuterNormal_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ TauCeti.reducedBoundary volume ⊤ Ω) :
    euclideanOuterNormal Ω x = 0 := by exact TauCeti.outerNormalBorel_of_notMem hx

/-- `euclideanOuterNormal Ω` is Borel measurable on `ℝ^d`. -/
@[fun_prop] theorem measurable_euclideanOuterNormal (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (euclideanOuterNormal Ω) := by exact TauCeti.measurable_outerNormalBorel

/-- Everywhere norm dichotomy `‖euclideanOuterNormal Ω x‖ = 1 ∨ euclideanOuterNormal Ω x = 0`. -/
theorem norm_euclideanOuterNormal_eq_one_or_eq_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanOuterNormal Ω x‖ = 1 ∨ euclideanOuterNormal Ω x = 0 := by
  by_cases hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  · exact Or.inl ((congrArg norm (euclideanOuterNormal_of_mem hx)).trans
      (TauCeti.norm_outerNormal hx))
  · exact Or.inr (euclideanOuterNormal_of_notMem hx)

/-- Pointwise norm bound `‖euclideanOuterNormal Ω x‖ ≤ 1` everywhere on `ℝ^d`. -/
theorem norm_euclideanOuterNormal_le_one (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ‖euclideanOuterNormal Ω x‖ ≤ 1 := by
  rcases norm_euclideanOuterNormal_eq_one_or_eq_zero Ω x with h1 | h0
  · exact h1.le
  · rw [h0, norm_zero]; exact zero_le_one

/-- Scalar normal component `⟪w, ν⟫_ℝ` of `w : ℝ^d` along `ν : ℝ^d`. -/
def normalComp (ν w : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪w, ν⟫_ℝ

/-- Definitional formula for `normalComp`. -/
theorem normalComp_def (ν w : EuclideanSpace ℝ (Fin d)) : normalComp ν w = ⟪w, ν⟫_ℝ := by rfl

/-- Vector tangential component `w - ⟪w, ν⟫_ℝ • ν` of `w : ℝ^d` orthogonal to `ν : ℝ^d`. -/
def tangentialComp (ν w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := w - ⟪w, ν⟫_ℝ • ν

/-- Definitional formula for `tangentialComp`. -/
theorem tangentialComp_def (ν w : EuclideanSpace ℝ (Fin d)) :
    tangentialComp ν w = w - ⟪w, ν⟫_ℝ • ν := by rfl

@[simp, grind =] theorem normalComp_zero_left (w : EuclideanSpace ℝ (Fin d)) :
    normalComp (0 : EuclideanSpace ℝ (Fin d)) w = 0 := by exact inner_zero_right w

@[simp, grind =] theorem normalComp_zero_right (ν : EuclideanSpace ℝ (Fin d)) :
    normalComp ν 0 = 0 := by exact inner_zero_left ν

@[simp, grind =] theorem normalComp_add (ν w z : EuclideanSpace ℝ (Fin d)) :
    normalComp ν (w + z) = normalComp ν w + normalComp ν z := by exact inner_add_left w z ν

@[simp, grind =] theorem normalComp_smul (c : ℝ) (ν w : EuclideanSpace ℝ (Fin d)) :
    normalComp ν (c • w) = c * normalComp ν w := by exact real_inner_smul_left w ν c

@[simp, grind =] theorem tangentialComp_zero_left (w : EuclideanSpace ℝ (Fin d)) :
    tangentialComp (0 : EuclideanSpace ℝ (Fin d)) w = w := by simp [tangentialComp_def]

@[simp, grind =] theorem tangentialComp_zero_right (ν : EuclideanSpace ℝ (Fin d)) :
    tangentialComp ν 0 = 0 := by simp [tangentialComp_def]

@[simp, grind =] theorem tangentialComp_add (ν w z : EuclideanSpace ℝ (Fin d)) :
    tangentialComp ν (w + z) = tangentialComp ν w + tangentialComp ν z := by
  rw [tangentialComp_def, tangentialComp_def, tangentialComp_def, inner_add_left, add_smul]; abel

@[simp, grind =] theorem tangentialComp_smul (c : ℝ) (ν w : EuclideanSpace ℝ (Fin d)) :
    tangentialComp ν (c • w) = c • tangentialComp ν w := by
  rw [tangentialComp_def, tangentialComp_def, real_inner_smul_left, smul_sub, mul_smul]

/-- Algebraic reconstruction `normalComp ν w • ν + tangentialComp ν w = w`. -/
@[simp, grind =] theorem smul_normalComp_add_tangentialComp (ν w : EuclideanSpace ℝ (Fin d)) :
    normalComp ν w • ν + tangentialComp ν w = w := by exact add_sub_cancel _ _

/-- Whenever `‖ν‖ = 1 ∨ ν = 0`, the tangential component has zero normal component. -/
theorem normalComp_tangentialComp {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1 ∨ ν = 0)
    (w : EuclideanSpace ℝ (Fin d)) : normalComp ν (tangentialComp ν w) = 0 := by
  rcases hν with h1 | rfl
  · rw [normalComp_def, tangentialComp_def, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h1, one_pow, mul_one, sub_self]
  · simp

/-- Whenever `‖ν‖ = 1 ∨ ν = 0`, tangential projection is idempotent. -/
theorem tangentialComp_tangentialComp {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1 ∨ ν = 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    tangentialComp ν (tangentialComp ν w) = tangentialComp ν w := by
  rw [tangentialComp_def, ← normalComp_def, normalComp_tangentialComp hν w, zero_smul, sub_zero]

/-- **Orthogonal normal–tangential inner-product splitting** whenever `‖ν‖ = 1 ∨ ν = 0`. -/
theorem inner_eq_normalComp_mul_add_inner_tangentialComp {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1 ∨ ν = 0) (w z : EuclideanSpace ℝ (Fin d)) :
    ⟪w, z⟫_ℝ = normalComp ν w * normalComp ν z + ⟪tangentialComp ν w, tangentialComp ν z⟫_ℝ := by
  rcases hν with h1 | rfl
  · rw [normalComp_def, normalComp_def, tangentialComp_def, tangentialComp_def, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h1,
      real_inner_comm ν z]; ring
  · simp

/-- Orthogonal Pythagorean identity whenever `‖ν‖ = 1 ∨ ν = 0`. -/
theorem norm_sq_eq_normalComp_sq_add_norm_tangentialComp_sq {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1 ∨ ν = 0) (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = normalComp ν w ^ 2 + ‖tangentialComp ν w‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using
    inner_eq_normalComp_mul_add_inner_tangentialComp hν w w

@[simp, grind =] theorem normalComp_tangentialComp_euclideanOuterNormal
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) :
    normalComp (euclideanOuterNormal Ω x) (tangentialComp (euclideanOuterNormal Ω x) w) = 0 :=
  normalComp_tangentialComp (norm_euclideanOuterNormal_eq_one_or_eq_zero Ω x) w

@[simp, grind =] theorem tangentialComp_tangentialComp_euclideanOuterNormal
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) :
    tangentialComp (euclideanOuterNormal Ω x) (tangentialComp (euclideanOuterNormal Ω x) w) =
      tangentialComp (euclideanOuterNormal Ω x) w :=
  tangentialComp_tangentialComp (norm_euclideanOuterNormal_eq_one_or_eq_zero Ω x) w

/-- **Unconditional boundary normal–tangential inner-product splitting** at every `x ∈ ℝ^d`. -/
theorem inner_eq_normalComp_mul_add_inner_tangentialComp_euclideanOuterNormal
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x w z : EuclideanSpace ℝ (Fin d)) :
    ⟪w, z⟫_ℝ = normalComp (euclideanOuterNormal Ω x) w * normalComp (euclideanOuterNormal Ω x) z +
      ⟪tangentialComp (euclideanOuterNormal Ω x) w,
        tangentialComp (euclideanOuterNormal Ω x) z⟫_ℝ :=
  inner_eq_normalComp_mul_add_inner_tangentialComp
    (norm_euclideanOuterNormal_eq_one_or_eq_zero Ω x) w z

/-- Unconditional Pythagorean norm splitting along `euclideanOuterNormal Ω x` at every `x ∈ ℝ^d`. -/
theorem norm_sq_eq_normalComp_sq_add_norm_tangentialComp_sq_euclideanOuterNormal
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = normalComp (euclideanOuterNormal Ω x) w ^ 2 +
      ‖tangentialComp (euclideanOuterNormal Ω x) w‖ ^ 2 :=
  norm_sq_eq_normalComp_sq_add_norm_tangentialComp_sq
    (norm_euclideanOuterNormal_eq_one_or_eq_zero Ω x) w
end OuterNormalAndSplitting

/-! ### 2. Exact `C¹` and `W^{1,2}` Gauss–Green Formulas and Symmetric-Tensor Green Formula -/

section GaussGreenC1

private lemma trace_smulRight_euclid {d : ℕ}
    (α : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((α.smulRight v : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : _ →ₗ[ℝ] _) =
      α v := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)); rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right]
  have hsum : ∑ i, α (b i) * ⟪b i, v⟫_ℝ = α (∑ i, ⟪b i, v⟫_ℝ • b i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr']

/-- **Exact `C¹` Euclidean Gauss–Green theorem on bounded Lipschitz domains.** -/
theorem integral_trace_fderiv_eq_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y, ⟪φ y, euclideanOuterNormal Ω y⟫_ℝ ∂euclideanSurfaceMeasure Ω := by
  let X := EuclideanSpace ℝ (Fin d); let rb := TauCeti.reducedBoundary volume (⊤ : Opens X) Ω
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ :=
    (isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_of_isBoundedLipschitzDomain hΩ).closure).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  let φ' : X → X := χ • φ
  have h_eq_on (x : X) (hx : x ∈ closure Ω) : φ' =ᶠ[𝓝 x] φ := by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [φ', show χ y = 1 from interior_subset hy]
  have hGG := hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    ((hχ.of_le (by simp)).smul hφ) hχc.smul_right (subset_univ _)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X) =
      ∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ' x : X →ₗ[ℝ] X) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  rw [hLHS, hGG, show finrank ℝ X - 1 = d - 1 by rw [finrank_euclideanSpace_fin]]
  have hRHS_rb : ∫ y in rb, ⟪φ' y, TauCeti.outerNormal volume (⊤ : Opens X) Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in rb, ⟪φ y, euclideanOuterNormal Ω y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure
        (TauCeti.reducedBoundary_subset_frontier hy))).eq_of_nhds, euclideanOuterNormal_of_mem hy]
  rw [hRHS_rb, ← Measure.restrict_restrict_of_subset TauCeti.reducedBoundary_subset_frontier,
    ← euclideanSurfaceMeasure_def]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [euclideanOuterNormal_of_notMem hy, inner_zero_right]
end GaussGreenC1
section SobolevIBPAndGreen
/-- `frontierTraceEuclidL` and `euclideanFrontierTraceL` coincide on `W^{1,2}(Ω)`. -/
theorem frontierTraceEuclidL_eq_euclideanFrontierTraceL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    frontierTraceEuclidL hd hΩ = euclideanFrontierTraceL hΩ := by
  refine DFunLike.coe_injective <|
    (denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain (q := 2)
      ENNReal.ofNat_ne_top Ω hΩ).equalizer
      (frontierTraceEuclidL hd hΩ).continuous (euclideanFrontierTraceL hΩ).continuous
      (funext fun φ ↦ Lp.ext ?_)
  exact (frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn
    (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).trans
    (euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm

private lemma memLp_top_outerNormalCoord {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    MemLp (fun y ↦ euclideanOuterNormal Ω y j) ∞ (euclideanSurfaceMeasure Ω) :=
  memLp_top_of_bound (((PiLp.continuous_apply 2 _ j).measurable.comp
    (measurable_euclideanOuterNormal Ω)).aestronglyMeasurable) 1 <| Eventually.of_forall fun y ↦
      (PiLp.norm_apply_le (euclideanOuterNormal Ω y) j).trans (norm_euclideanOuterNormal_le_one Ω y)

private def surfaceNormalMulL {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    Lp ℝ 2 (euclideanSurfaceMeasure Ω) →L[ℝ] Lp ℝ 2 (euclideanSurfaceMeasure Ω) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (euclideanSurfaceMeasure Ω) ∞ 2 2
    ((memLp_top_outerNormalCoord Ω j).toLp _)

private lemma coeFn_surfaceNormalMulL {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d)
    (f : Lp ℝ 2 (euclideanSurfaceMeasure Ω)) :
    surfaceNormalMulL Ω j f =ᵐ[euclideanSurfaceMeasure Ω]
      fun y ↦ euclideanOuterNormal Ω y j * f y := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
      ((memLp_top_outerNormalCoord Ω j).toLp _) f,
    (memLp_top_outerNormalCoord Ω j).coeFn_toLp] with y hy hνy
  simpa only [surfaceNormalMulL, ContinuousLinearMap.holderL_apply_apply, hνy,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hy

private lemma inner_surfaceNormalMulL_eq_integral {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (j : Fin d) (f g : Lp ℝ 2 (euclideanSurfaceMeasure Ω)) :
    ⟪f, surfaceNormalMulL Ω j g⟫_ℝ =
      ∫ y, f y * g y * euclideanOuterNormal Ω y j ∂euclideanSurfaceMeasure Ω := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_surfaceNormalMulL Ω j g] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring

private def realL2InnerBilinL {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦ { toFun := fun g ↦ ⟪f, g⟫_ℝ, map_add' := inner_add_right f,
                         map_smul' := fun c g ↦ by simp [inner_smul_right] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext (inner_add_left f₁ f₂)
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by simp [inner_smul_left] }
    1 fun f g ↦ by simpa [one_mul] using abs_real_inner_le_norm f g
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
/-- Boundary integrability of `γ_Ω u * γ_Ω v * ν_j` with respect to `euclideanSurfaceMeasure Ω`. -/
theorem integrable_euclideanFrontierTraceL_mul_outerNormal (j : Fin d) (u v : W1p volume Ω 2) :
    Integrable (fun y ↦ euclideanFrontierTraceL hΩ u y * euclideanFrontierTraceL hΩ v y *
        euclideanOuterNormal (Ω : Set _) y j) (euclideanSurfaceMeasure (Ω : Set _)) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (euclideanFrontierTraceL hΩ u)
    (surfaceNormalMulL (Ω : Set _) j (euclideanFrontierTraceL hΩ v))).congr ?_
  filter_upwards [coeFn_surfaceNormalMulL (Ω : Set _) j (euclideanFrontierTraceL hΩ v)] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy]; ring

private lemma ibp_restrict_ofTestFunction (j : Fin d)
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let u₀ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    let v₀ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    ⟪w1pPartialDerivL j u₀, W1p.value v₀⟫_ℝ + ⟪W1p.value u₀, w1pPartialDerivL j v₀⟫_ℝ =
      ⟪euclideanFrontierTraceL hΩ u₀,
        surfaceNormalMulL (Ω : Set _) j (euclideanFrontierTraceL hΩ v₀)⟫_ℝ := by
  intro u₀ v₀; let S : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set _)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  let R (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) : W1p volume Ω 2 :=
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 χ)
  have hpart (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      w1pPartialDerivL j (R χ) =ᵐ[volume.restrict S]
        fun x ↦ fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x ej := by
    filter_upwards [w1pPartialDerivL_apply_ae j (R χ),
      (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 χ)).trans
        (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) χ))] with x hx1 hx2
    rw [hx1, hx2, inner_gradient_left]
  have hint (α β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      Integrable (fun x ↦ fderiv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x ej * β x)
        (volume.restrict S) :=
    (((α.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
      β.continuous).integrable_of_hasCompactSupport β.hasCompactSupport.mul_left
  have hpair (α β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      ⟪w1pPartialDerivL j (R α), W1p.value (R β)⟫_ℝ =
        ∫ x in S, fderiv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x ej * β x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hpart α, W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) β]
      with x hx1 hx2; rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (φ x * ψ x) • ej
  have hΦ : ContDiff ℝ 1 Φ :=
    (((φ.contDiff.of_le (by simp)).mul (ψ.contDiff.of_le (by simp)))).smul contDiff_const
  have htr_Φ (x : EuclideanSpace ℝ (Fin d)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ Φ x : _ →ₗ[ℝ] _) =
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ej * ψ x +
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x ej * φ x := by
    have hsmul : HasFDerivAt Φ ((φ x • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x +
      ψ x • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).smulRight ej) x :=
        ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
          (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).smul_const ej
    rw [hsmul.fderiv, trace_smulRight_euclid]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  change ⟪w1pPartialDerivL j (R φ), W1p.value (R ψ)⟫_ℝ +
    ⟪W1p.value (R φ), w1pPartialDerivL j (R ψ)⟫_ℝ = _
  rw [hpair φ ψ, real_inner_comm (w1pPartialDerivL j (R ψ)), hpair ψ φ,
    ← integral_add (hint φ ψ) (hint ψ φ)]; simp_rw [← htr_Φ]
  rw [integral_trace_fderiv_eq_euclideanSurfaceMeasure hΩ hΦ, inner_surfaceNormalMulL_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) φ),
    euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ ψ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) ψ)] with y hyφ hyψ
  rw [hyφ, hyψ]
  simp only [Φ, ej, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

/-- **Scalar `W^{1,2}` integration by parts on bounded Lipschitz domains.** -/
theorem integral_w1pPartialDerivL_mul_add_eq_surface (j : Fin d) (u v : W1p volume Ω 2) :
    ⟪w1pPartialDerivL j u, W1p.value v⟫_ℝ + ⟪W1p.value u, w1pPartialDerivL j v⟫_ℝ =
      ∫ y, euclideanFrontierTraceL hΩ u y * euclideanFrontierTraceL hΩ v y *
          euclideanOuterNormal (Ω : Set _) y j ∂euclideanSurfaceMeasure (Ω : Set _) := by
  let B₁ : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
    (realL2InnerBilinL _).bilinearComp (w1pPartialDerivL j) W1p.value +
      (realL2InnerBilinL _).bilinearComp W1p.value (w1pPartialDerivL j)
  let B₂ : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
    (realL2InnerBilinL _).bilinearComp (euclideanFrontierTraceL hΩ)
      ((surfaceNormalMulL (Ω : Set _) j).comp (euclideanFrontierTraceL hΩ))
  have hdense :=
    denseRange_restrictL_ofTestFunction_of_isBoundedLipschitzDomain (q := 2) ENNReal.ofNat_ne_top
      Ω hΩ
  have hB : B₁ = B₂ := DFunLike.coe_injective <|
    hdense.equalizer B₁.continuous B₂.continuous <| funext fun φ ↦ DFunLike.coe_injective <|
      hdense.equalizer (B₁ _).continuous (B₂ _).continuous <| funext fun ψ ↦ by
        simpa [B₁, B₂, realL2InnerBilinL] using
          ibp_restrict_ofTestFunction hΩ j φ ψ
  have huv := congrArg (fun F : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ ↦ F u v) hB
  simpa only [B₁, B₂, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, realL2InnerBilinL, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, inner_surfaceNormalMulL_eq_integral]
    using huv

/-- **Vector divergence Green's formula on bounded Lipschitz domains.** -/
theorem inner_sobolevGrad_add_sobolevDiv_eq_surface (q : W1p volume Ω 2) (u : SobolevH1Vec Ω) :
    (∑ j : Fin d, ⟪w1pPartialDerivL j q, sobolevH1VecValueL u j⟫_ℝ) +
        ⟪W1p.value q, sobolevDivL u⟫_ℝ =
      ∫ y, (∑ j : Fin d, euclideanFrontierTraceL hΩ (u j) y *
          euclideanOuterNormal (Ω : Set _) y j) * euclideanFrontierTraceL hΩ q y
        ∂euclideanSurfaceMeasure (Ω : Set _) := by
  rw [sobolevDivL_apply, inner_sum, ← Finset.sum_add_distrib]
  have hsum : (∑ j : Fin d, (⟪w1pPartialDerivL j q, sobolevH1VecValueL u j⟫_ℝ +
        ⟪W1p.value q, w1pPartialDerivL j (u j)⟫_ℝ)) =
      ∑ j : Fin d, ∫ y, euclideanFrontierTraceL hΩ q y * euclideanFrontierTraceL hΩ (u j) y *
          euclideanOuterNormal (Ω : Set _) y j ∂euclideanSurfaceMeasure (Ω : Set _) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [sobolevH1VecValueL_apply, integral_w1pPartialDerivL_mul_add_eq_surface hΩ j q (u j)]
  have hpull := (integral_finsetSum Finset.univ
    (fun j _ ↦ integrable_euclideanFrontierTraceL_mul_outerNormal hΩ j q (u j))).symm
  refine hsum.trans (hpull.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)))
  dsimp only; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Sobolev `H¹` divergence theorem on bounded Lipschitz domains.** -/
theorem integral_sobolevDivL_eq_surface (u : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set _), sobolevDivL u x =
      ∫ y, (∑ j : Fin d, euclideanFrontierTraceL hΩ (u j) y *
          euclideanOuterNormal (Ω : Set _) y j) ∂euclideanSurfaceMeasure (Ω : Set _) := by
  let q1 : W1p volume Ω 2 := constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)
  have hgreen := inner_sobolevGrad_add_sobolevDiv_eq_surface hΩ q1 u
  have hgrad0 (j : Fin d) : w1pPartialDerivL j q1 = 0 := by
    rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply,
      gradient_constOneW1p, map_zero]
  simp only [hgrad0, inner_zero_left, Finset.sum_const_zero, zero_add] at hgreen
  have hLHS : ⟪W1p.value q1, sobolevDivL u⟫_ℝ = ∫ x in (Ω : Set _), sobolevDivL u x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [value_constOneW1p_ae Ω (isBounded_of_isBoundedLipschitzDomain hΩ)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
  refine hLHS.symm.trans (hgreen.trans (integral_congr_ae ?_))
  filter_upwards [euclideanFrontierTraceL_constOneW1p_ae hΩ] with y hy; rw [hy, mul_one]

/-- **Symmetric-tensor Green's formula on bounded Lipschitz domains.** -/
theorem green_formula_symmTensor_H1 (σ : Fin d → Fin d → W1p volume Ω 2)
    (hσ : ∀ i j : Fin d, σ i j = σ j i) (v : SobolevH1Vec Ω) :
    (∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ) +
        (∑ i : Fin d, ⟪∑ j : Fin d, w1pPartialDerivL j (σ i j), sobolevH1VecValueL v i⟫_ℝ) =
      ∫ y, (∑ i : Fin d, (∑ j : Fin d, euclideanFrontierTraceL hΩ (σ i j) y *
          euclideanOuterNormal (Ω : Set _) y j) * euclideanFrontierTraceL hΩ (v i) y)
        ∂euclideanSurfaceMeasure (Ω : Set _) := by
  have hhalf (a : ℝ) : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * a = a := by ring
  have hcomm3 (a b c : ℝ) : a * c * b = a * b * c := by ring
  have hstrain : (∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ) =
      ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), w1pPartialDerivL j (v i)⟫_ℝ := by
    have hpt (i j : Fin d) : ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ =
        (1 / 2 : ℝ) * ⟪W1p.value (σ i j), w1pPartialDerivL j (v i)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪W1p.value (σ i j), w1pPartialDerivL i (v j)⟫_ℝ := by
      rw [sobolevSymmStrainL_apply, real_inner_smul_right, inner_add_right, mul_add]
    have hexp : (∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ) =
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), w1pPartialDerivL j (v i)⟫_ℝ) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          ⟪W1p.value (σ i j), w1pPartialDerivL i (v j)⟫_ℝ) := by
      rw [Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
        Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hpt i j]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : (∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), w1pPartialDerivL i (v j)⟫_ℝ) =
        ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ i j), w1pPartialDerivL j (v i)⟫_ℝ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hσ j i]
    rw [hexp, hswap, hhalf]
  have hdiv : (∑ i : Fin d, ⟪∑ j : Fin d, w1pPartialDerivL j (σ i j), sobolevH1VecValueL v i⟫_ℝ) =
      ∑ i : Fin d, ∑ j : Fin d, ⟪w1pPartialDerivL j (σ i j), W1p.value (v i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sobolevH1VecValueL_apply, sum_inner]
  have hlhs := (congrArg₂ (· + ·) hstrain hdiv).trans Finset.sum_add_distrib.symm
  have hint_j (i j : Fin d) := integrable_euclideanFrontierTraceL_mul_outerNormal hΩ j (σ i j) (v i)
  have hterm : (∑ i : Fin d, ((∑ j : Fin d, ⟪W1p.value (σ i j), w1pPartialDerivL j (v i)⟫_ℝ) +
        ∑ j : Fin d, ⟪w1pPartialDerivL j (σ i j), W1p.value (v i)⟫_ℝ)) =
      ∑ i : Fin d, ∫ y, (∑ j : Fin d, euclideanFrontierTraceL hΩ (σ i j) y *
          euclideanFrontierTraceL hΩ (v i) y * euclideanOuterNormal (Ω : Set _) y j)
        ∂euclideanSurfaceMeasure (Ω : Set _) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm.trans <|
      (Finset.sum_congr rfl fun j _ ↦ (add_comm _ _).trans
        (integral_w1pPartialDerivL_mul_add_eq_surface hΩ j (σ i j) (v i))).trans
        (integral_finsetSum Finset.univ fun j _ ↦ hint_j i j).symm
  have hint_i (i : Fin d) := integrable_finsetSum Finset.univ fun j _ ↦ hint_j i j
  have hpull_i := (integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
  refine hlhs.trans (hterm.trans (hpull_i.trans (integral_congr_ae (Eventually.of_forall ?_))))
  intro y; dsimp only; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hcomm3 _ _ _
end SobolevIBPAndGreen

/-! ### 3. Compactness of Vector and Partial Boundary Traces -/
section CompactVectorTraces
private def piLpSingleCLM {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin d) : Y →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c y ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] } 1 fun y ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
    rw [show (∑ j : Fin d, ‖if j = i then y else (0 : Y)‖ ^ 2) =
      ∑ j : Fin d, if j = i then ‖y‖ ^ 2 else 0 from
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ i]
    simp

private lemma isCompactOperator_of_piLp_apply {d : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T)
    (F : PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y))
    (hF : ∀ (u : PiLp 2 (fun _ : Fin d ↦ X)) (i : Fin d), F u i = T (u i)) :
    IsCompactOperator F := by
  have hsum : F =
      ∑ i : Fin d, (piLpSingleCLM i).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) i)) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hfun (s : Finset (Fin d)) :
        (∑ i ∈ s, piLpSingleCLM i (T (u i))) j = ∑ i ∈ s, if j = i then T (u i) else 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
    rw [hfun Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp [hF u j]
  rw [hsum]
  have hmem (s : Finset (Fin d)) : IsCompactOperator (fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦
      (∑ i ∈ s, (piLpSingleCLM i).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) i))) u) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := PiLp 2 (fun _ : Fin d ↦ X))
        (M₂ := PiLp 2 (fun _ : Fin d ↦ Y)) using 1; funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator (fun u : PiLp 2 (fun _ : Fin d ↦ X) ↦
          ((piLpSingleCLM a).comp (T.comp (PiLp.proj 2 (fun _ : Fin d ↦ X) a))) u) :=
        (hT.comp_clm (PiLp.proj 2 (fun _ : Fin d ↦ X) a)).clm_comp (piLpSingleCLM a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
/-- **Compactness** of the scalar Euclidean frontier trace `frontierTraceEuclidL`. -/
theorem isCompactOperator_frontierTraceEuclidL : IsCompactOperator (frontierTraceEuclidL hd hΩ) :=
  frontierTraceEuclidL_eq_euclideanFrontierTraceL hd hΩ ▸
    isCompactOperator_euclideanFrontierTraceL hΩ

/-- **Compactness** of the scalar partial boundary trace `partialBoundaryTraceL`. -/
theorem isCompactOperator_partialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (partialBoundaryTraceL hd hΩ Γ) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hle : σ.restrict Γ ≤ (1 : ℝ≥0∞) • σ := by simpa [one_smul] using Measure.restrict_le_self
  let RΓ : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 (σ.restrict Γ) :=
    Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hle
  have heq : partialBoundaryTraceL hd hΩ Γ = RΓ.comp (frontierTraceEuclidL hd hΩ) := by
    ext1 u; refine Lp.ext <| (partialBoundaryTraceL_ae_eq hd hΩ Γ u).trans
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (frontierTraceEuclidL hd hΩ u)).symm
  rw [heq]; exact (isCompactOperator_frontierTraceEuclidL hd hΩ).clm_comp RΓ

/-- **Compactness** of the vector-valued frontier trace `vecFrontierTraceEuclidL`. -/
theorem isCompactOperator_vecFrontierTraceEuclidL :
    IsCompactOperator (vecFrontierTraceEuclidL hd hΩ) :=
  isCompactOperator_of_piLp_apply (isCompactOperator_frontierTraceEuclidL hd hΩ)
    (vecFrontierTraceEuclidL hd hΩ) (vecFrontierTraceEuclidL_apply hd hΩ)

/-- **Compactness** of the vector-valued partial boundary trace `vecPartialBoundaryTraceL`. -/
theorem isCompactOperator_vecPartialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (vecPartialBoundaryTraceL hd hΩ Γ) :=
  isCompactOperator_of_piLp_apply (isCompactOperator_partialBoundaryTraceL hd hΩ Γ)
    (vecPartialBoundaryTraceL hd hΩ Γ) (vecPartialBoundaryTraceL_apply hd hΩ Γ)

/-- **Compactness** of `vecFrontierTraceEuclidL` on any `Submodule` of `SobolevH1Vec Ω`. -/
theorem isCompactOperator_vecFrontierTraceEuclidL_comp_subtypeL
    (S : Submodule ℝ (SobolevH1Vec Ω)) :
    IsCompactOperator ((vecFrontierTraceEuclidL hd hΩ).comp S.subtypeL) :=
  (isCompactOperator_vecFrontierTraceEuclidL hd hΩ).comp_clm S.subtypeL

/-- **Compactness** of `vecPartialBoundaryTraceL` on any `Submodule` of `SobolevH1Vec Ω`. -/
theorem isCompactOperator_vecPartialBoundaryTraceL_comp_subtypeL
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (S : Submodule ℝ (SobolevH1Vec Ω)) :
    IsCompactOperator ((vecPartialBoundaryTraceL hd hΩ Γ).comp S.subtypeL) :=
  (isCompactOperator_vecPartialBoundaryTraceL hd hΩ Γ).comp_clm S.subtypeL

/-- **Compactness** of `vecFrontierTraceEuclidL` on `MixedDirichletH1Vec hd hΩ Γ₁`. -/
theorem isCompactOperator_vecFrontierTraceEuclidL_mixedDirichlet
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator ((vecFrontierTraceEuclidL hd hΩ).comp
      (MixedDirichletH1Vec hd hΩ Γ₁).subtypeL) :=
  isCompactOperator_vecFrontierTraceEuclidL_comp_subtypeL hd hΩ (MixedDirichletH1Vec hd hΩ Γ₁)

/-- **Compactness** of `vecPartialBoundaryTraceL` on `MixedDirichletH1Vec hd hΩ Γ₁`. -/
theorem isCompactOperator_vecPartialBoundaryTraceL_mixedDirichlet
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator ((vecPartialBoundaryTraceL hd hΩ Γ₂).comp
      (MixedDirichletH1Vec hd hΩ Γ₁).subtypeL) :=
  isCompactOperator_vecPartialBoundaryTraceL_comp_subtypeL hd hΩ Γ₂ (MixedDirichletH1Vec hd hΩ Γ₁)
end CompactVectorTraces

/-! ### 4. Concrete `[Nontrivial]` Planar Unit-Disk Witnesses -/
section PlanarBallWitness
/-- `W^{1,2}(B(0, 1))` on the open planar unit disk is `[Nontrivial]`. -/
theorem nontrivial_w1p_unitBall_fin_two :
    Nontrivial (W1p volume (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens _) 2) :=
  ⟨⟨constOneW1p ⟨ball 0 1, isOpen_ball⟩ isBounded_ball, 0,
    constOneW1p_ne_zero isBounded_ball ⟨0, mem_ball_self one_pos⟩⟩⟩

/-- `SobolevH1Vec (B(0, 1))` on the open planar unit disk is `[Nontrivial]`. -/
theorem nontrivial_sobolevH1Vec_unitBall_fin_two :
    Nontrivial (SobolevH1Vec (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ : Opens _)) :=
  ⟨⟨WithLp.toLp 2 (fun i : Fin 2 ↦ coordW1pBall 1 i), 0, fun h0 ↦
    (frontierTraceEuclidL_coord_ball_witness (d := 2) le_rfl one_pos 0).2 <| by
      have hi : coordW1pBall (d := 2) 1 0 = 0 := by
        simpa using congrArg (fun v : SobolevH1Vec _ ↦ v 0) h0
      rw [hi, map_zero]⟩⟩

private abbrev unitDiskOpens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

private abbrev unitDiskSet : Set (EuclideanSpace ℝ (Fin 2)) := (unitDiskOpens : Set _)

private lemma unitDiskLip : IsBoundedLipschitzDomain unitDiskSet :=
  MeasureTheory.isBoundedLipschitzDomain_ball_fin_two

private lemma unitDisk_coord_flux_eq_vol (i : Fin 2) :
    (∫ y, y i * euclideanOuterNormal unitDiskSet y i ∂euclideanSurfaceMeasure unitDiskSet) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hGG := integral_trace_fderiv_eq_euclideanSurfaceMeasure unitDiskLip (L.contDiff (n := 1))
  have htr (x : EuclideanSpace ℝ (Fin 2)) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x : _ →ₗ[ℝ] _) = 1 := by
    rw [L.hasFDerivAt.fderiv, trace_smulRight_euclid]
    change (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = 1; simp
  have hlhs : (∫ x in unitDiskSet, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x : _ →ₗ[ℝ] _)) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    simp_rw [htr]; rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).symm.trans (hGG.symm.trans hlhs)
  dsimp only [L]; simp [real_inner_smul_left, EuclideanSpace.inner_single_left]

private lemma inner_coord_unitDisk_diag (i : Fin 2) :
    ⟪w1pPartialDerivL i (coordW1pBall (d := 2) 1 i),
      W1p.value
        (constOneW1p unitDiskOpens (isBounded_of_isBoundedLipschitzDomain unitDiskLip))⟫_ℝ =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  let uConst := constOneW1p unitDiskOpens (isBounded_of_isBoundedLipschitzDomain unitDiskLip)
  have hgrad0 : w1pPartialDerivL i uConst = 0 := by
    rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply, gradient_constOneW1p, map_zero]
  have hibp := integral_w1pPartialDerivL_mul_add_eq_surface unitDiskLip i (coordW1pBall 1 i) uConst
  rw [hgrad0, inner_zero_right, add_zero] at hibp
  refine hibp.trans ((integral_congr_ae ?_).trans (unitDisk_coord_flux_eq_vol i))
  filter_upwards [euclideanFrontierTraceL_ae_eq_of_continuousOn unitDiskLip
      (PiLp.continuous_apply 2 _ i).continuousOn (value_coordW1pBall_ae 1 i),
    euclideanFrontierTraceL_constOneW1p_ae unitDiskLip] with y hyi hy1; rw [hyi, hy1, mul_one]

private lemma unitDisk_traction_symmId :
    let uConst := constOneW1p unitDiskOpens (isBounded_of_isBoundedLipschitzDomain unitDiskLip)
    let xVec : SobolevH1Vec unitDiskOpens := WithLp.toLp 2 (fun i : Fin 2 ↦ coordW1pBall 1 i)
    let τId : Fin 2 → Fin 2 → W1p volume unitDiskOpens 2 := fun i j ↦ if i = j then uConst else 0
    (∫ y, (∑ i : Fin 2, (∑ j : Fin 2, euclideanFrontierTraceL unitDiskLip (τId i j) y *
        euclideanOuterNormal unitDiskSet y j) * euclideanFrontierTraceL unitDiskLip (xVec i) y)
        ∂euclideanSurfaceMeasure unitDiskSet) =
      2 * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  intro uConst xVec τId
  have hgrad (j : Fin 2) : w1pPartialDerivL j uConst = 0 := by
    rw [w1pPartialDerivL_def, ContinuousLinearMap.comp_apply, gradient_constOneW1p, map_zero]
  have hgreen := green_formula_symmTensor_H1 unitDiskLip τId (fun i j ↦ by simp [τId, eq_comm]) xVec
  have hdiv0 (i j : Fin 2) : w1pPartialDerivL j (τId i j) = 0 := by
    by_cases hij : i = j <;> simp [τId, hij, hgrad]
  simp only [hdiv0, Finset.sum_const_zero, inner_zero_left] at hgreen; rw [add_zero] at hgreen
  have hdiag (i : Fin 2) : (∑ j : Fin 2, ⟪W1p.value (τId i j), sobolevSymmStrainL xVec i j⟫_ℝ) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    have hterm (j : Fin 2) : ⟪W1p.value (τId i j), sobolevSymmStrainL xVec i j⟫_ℝ =
        if j = i then (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal else 0 := by
      by_cases hij : j = i
      · subst hij; rw [sobolevSymmStrainL_diag, show τId j j = uConst by simp [τId],
          show (if j = j then (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal else 0) =
            (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal by simp, real_inner_comm]
        exact inner_coord_unitDisk_diag j
      · rw [show τId i j = 0 by simp [τId, Ne.symm hij],
          show (if j = i then (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal else 0) = 0
            by simp [hij], map_zero, inner_zero_left]
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i]; simp
  refine hgreen.symm.trans ?_
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- **Concrete planar unit-disk witness (`B(0, 1) ⊂ ℝ²`)**: pairing constant and coordinate fields
in `integral_w1pPartialDerivL_mul_add_eq_surface` and `green_formula_symmTensor_H1` evaluates
explicitly to positive multiples of `(volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal`. -/
theorem unitBall_fin_two_trace_green_witness :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      MeasureTheory.isBoundedLipschitzDomain_ball_fin_two
    let uConst : W1p volume U 2 := constOneW1p U (isBounded_of_isBoundedLipschitzDomain hLip)
    let xVec : SobolevH1Vec U := WithLp.toLp 2 (fun i : Fin 2 ↦ coordW1pBall 1 i)
    let τId : Fin 2 → Fin 2 → W1p volume U 2 := fun i j ↦ if i = j then uConst else 0
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal ∧
      vecFrontierTraceEuclidL (by decide) hLip xVec ≠ 0 ∧
      (∫ y, y 0 * euclideanOuterNormal (U : Set (EuclideanSpace ℝ (Fin 2))) y 0
          ∂euclideanSurfaceMeasure (U : Set (EuclideanSpace ℝ (Fin 2)))) =
        (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal ∧
      (∫ y, (∑ i : Fin 2, (∑ j : Fin 2, euclideanFrontierTraceL hLip (τId i j) y *
          euclideanOuterNormal (U : Set (EuclideanSpace ℝ (Fin 2))) y j) *
          euclideanFrontierTraceL hLip (xVec i) y)
          ∂euclideanSurfaceMeasure (U : Set (EuclideanSpace ℝ (Fin 2)))) =
        2 * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
  ⟨ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne,
    fun h0 ↦ (frontierTraceEuclidL_coord_ball_witness (d := 2) le_rfl one_pos 0).2 <| by
      simpa using congrArg (fun v ↦ v 0) h0,
    unitDisk_coord_flux_eq_vol 0, unitDisk_traction_symmId⟩
end PlanarBallWitness
end MeasureTheory
end
