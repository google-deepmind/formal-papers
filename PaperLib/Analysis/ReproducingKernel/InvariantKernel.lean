module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Vector-Valued RKHS Point-Evaluation Bounds and Invariant Kernels

Reusable theory (proved under standard Lean axioms) for vector-valued reproducing kernel Hilbert
spaces (`RKHS`), group-invariant reproducing kernels and their induced unitary representations,
diagonal operator-valued kernels, Schur products, fundamental real scalar kernels (cosine,
inner-product exponential, anisotropic Gaussian), and normalized diagonal spectral-mixture kernels.

## Main declarations

- **Point-evaluation bounds**: `RKHS.norm_apply_le_of_sqrt_kernel_le`,
  `RKHS.norm_apply_le_of_kernel_norm_le_sq`, `RKHS.norm_apply_le_of_kernel_norm_le`,
  `RKHS.norm_apply_le_of_sSup_kernel`, `RKHS.bddAbove_sqrt_norm_kernel_of_bddAbove`.
- **Unitary pullback representation**: `RKHS.unitaryPullback`, `RKHS.unitaryPullback_apply`,
  `RKHS.unitaryPullback_isUnitary`, `RKHS.unitaryPullback_norm`, `RKHS.unitaryPullback_kerFun`.
- **Scalar & diagonal operator kernels**: `RKHS.realScalarKernelMatrix`, `RKHS.diagEuclideanCLM`,
  `RKHS.diagRealKernelMatrix`, `RKHS.posSemidef_realScalarKernelMatrix_iff`,
  `RKHS.diagRealKernelMatrix_posSemidef`.
- **Schur products & basic kernels**: `RKHS.posSemidef_hadamard_spectral`, `RKHS.posSemidef_mul`,
  `RKHS.posSemidef_cos_inner_sub`, `RKHS.posSemidef_exp_inner`,
  `RKHS.posSemidef_anisotropicGaussian_of_posSemidef`, `RKHS.posSemidef_anisotropicGaussian`.
- **Normalized diagonal spectral-mixture kernels & witnesses**: `RKHS.spectralMixtureScalarKernel`,
  `RKHS.spectralMixtureKernelMatrix`, `RKHS.spectralMixtureKernelMatrix_posSemidef`,
  `RKHS.spectralMixtureKernelMatrix_diag_eq_id`,
  `RKHS.norm_spectralMixtureKernelMatrix_diag_eq_one`,
  `RKHS.spectralMixtureKernelMatrix_invariant_of_affineOrthogonal`,
  `RKHS.spectralMixtureUnitaryPullback`, `RKHS.permEuclidAction`, `RKHS.swapInvariantSMKernel`,
  `RKHS.asymmetricSMKernel`.

## References

* Behrooz Tahmasebi, Melanie Weber, *Sparse Data Augmentation for Optimization with Provable
  Guarantees*, arXiv:2609.08133 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open ContinuousLinearMap InnerProductSpace Submodule
open scoped ComplexConjugate InnerProductSpace Matrix

namespace RKHS

/-! ### 1. Uniform point-evaluation bounds -/

section EvaluationBounds

variable {𝕜 V H X : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V]

/-- Uniform point-evaluation bound from a uniform square-root diagonal kernel bound: if
`√‖kernel H x x‖ ≤ C` for all `x : X`, then `‖h x‖ ≤ C * ‖h‖` for all `h : H` and `x : X`. -/
theorem norm_apply_le_of_sqrt_kernel_le {C : ℝ} (hC : ∀ x : X, √‖kernel H x x‖ ≤ C)
    (h : H) (x : X) :
    ‖h x‖ ≤ C * ‖h‖ := by
  calc ‖h x‖ ≤ ‖h‖ * √‖kernel H x x‖ := norm_apply_le h x
    _ = √‖kernel H x x‖ * ‖h‖ := mul_comm _ _
    _ ≤ C * ‖h‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg h)

/-- Uniform point-evaluation bound from a quadratic diagonal kernel bound: if `0 ≤ C` and
`‖kernel H x x‖ ≤ C ^ 2` for all `x : X`, then `‖h x‖ ≤ C * ‖h‖` for all `h : H` and `x : X`. -/
theorem norm_apply_le_of_kernel_norm_le_sq {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : X, ‖kernel H x x‖ ≤ C ^ 2) (h : H) (x : X) :
    ‖h x‖ ≤ C * ‖h‖ :=
  norm_apply_le_of_sqrt_kernel_le
    (fun y ↦ (Real.sqrt_le_sqrt (hC y)).trans_eq (Real.sqrt_sq hC0)) h x

/-- Uniform point-evaluation bound from a uniform diagonal kernel bound `‖kernel H x x‖ ≤ C`:
`‖h x‖ ≤ √C * ‖h‖` for all `h : H` and `x : X`. -/
theorem norm_apply_le_of_kernel_norm_le {C : ℝ} (hC : ∀ x : X, ‖kernel H x x‖ ≤ C)
    (h : H) (x : X) :
    ‖h x‖ ≤ √C * ‖h‖ :=
  norm_apply_le_of_sqrt_kernel_le (fun y ↦ Real.sqrt_le_sqrt (hC y)) h x

/-- Uniform point-evaluation bound in terms of the supremum `⨆ x : X, √‖kernel H x x‖`. -/
theorem norm_apply_le_of_sSup_kernel
    (hbdd : BddAbove (Set.range fun x : X ↦ √‖kernel H x x‖)) (h : H) (x : X) :
    ‖h x‖ ≤ (⨆ x : X, √‖kernel H x x‖) * ‖h‖ :=
  norm_apply_le_of_sqrt_kernel_le (fun y ↦ le_ciSup hbdd y) h x

/-- If `x ↦ ‖kernel H x x‖` is bounded above, then `x ↦ √‖kernel H x x‖` is bounded above. -/
theorem bddAbove_sqrt_norm_kernel_of_bddAbove
    (hbdd : BddAbove (Set.range fun x : X ↦ ‖kernel H x x‖)) :
    BddAbove (Set.range fun x : X ↦ √‖kernel H x x‖) := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨√M, by rintro _ ⟨x, rfl⟩; exact Real.sqrt_le_sqrt (hM ⟨x, rfl⟩)⟩

end EvaluationBounds

/-! ### 2. Group-invariant kernel pullback representation -/

section UnitaryPullback

private lemma inner_H₀_eq {𝕜 V X : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] (K : Matrix X X (V →L[𝕜] V))
    [Fact K.PosSemidef] (f g : H₀ K) :
    ⟪f, g⟫_𝕜 = f.sum fun ⟨y, u⟩ z ↦ g.sum fun ⟨x, v⟩ w ↦ star z * w * ⟪K x y u, v⟫_𝕜 :=
  rfl

private def pullbackKernelToH
    {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    (hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y) (g : G) :
    H₀ (kernel H) →ₗᵢ[𝕜] H where
  toLinearMap := Finsupp.linearCombination 𝕜 fun (xv : X × V) ↦ kerFun H (g • xv.1) xv.2
  norm_map' f := by
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_H₀_eq, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← kernel_inner,
      hK, mul_assoc]
    rfl

private def kernelToH
    {𝕜 V H X : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] :
    H₀ (kernel H) →ₗᵢ[𝕜] H where
  toLinearMap := Finsupp.linearCombination 𝕜 fun (xv : X × V) ↦ kerFun H xv.1 xv.2
  norm_map' f := by
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_H₀_eq, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← kernel_inner,
      mul_assoc]
    rfl

private def equivOfKernel
    {𝕜 V H X : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] :
    OfKernel (kernel H) ≃ₗᵢ[𝕜] H :=
  LinearIsometryEquiv.ofSurjective (kernelToH (𝕜 := 𝕜) (V := V) (H := H) (X := X)).fromCompletion <|
    by
      let Φ := kernelToH (𝕜 := 𝕜) (V := V) (H := H) (X := X)
      have hsub : Set.range Φ ⊆ Set.range ⇑Φ.fromCompletion := by
        rintro _ ⟨f, rfl⟩
        exact ⟨f, Φ.fromCompletion_apply_coe f⟩
      have hdense : Dense (Set.range Φ) := by
        convert dense_iff_topologicalClosure_eq_top.mpr (kerFun_dense H)
        simp only [Φ, kernelToH, LinearIsometry.coe_mk, ← LinearMap.coe_range,
          Finsupp.range_linearCombination, SetLike.coe_set_eq]
        congr! 1
        aesop
      rw [← Set.range_eq_univ,
        ← Φ.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
        (hdense.mono hsub).closure_eq]

private lemma equivOfKernel_coe
    {𝕜 V H X : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] (x₀ : H₀ (kernel H)) :
    equivOfKernel (𝕜 := 𝕜) (V := V) (H := H) (X := X) x₀ = kernelToH x₀ := by
  simpa [equivOfKernel] using
    (kernelToH (𝕜 := 𝕜) (V := V) (H := H) (X := X)).fromCompletion_apply_coe x₀

private lemma equivOfKernel_symm_kerFun
    {𝕜 V H X : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] (y : X) (v : V) :
    (equivOfKernel (𝕜 := 𝕜) (V := V) (H := H) (X := X)).symm (kerFun H y v) =
      ((Finsupp.single (y, v) 1 : H₀ (kernel H)) : OfKernel (kernel H)) := by
  apply (equivOfKernel (𝕜 := 𝕜) (V := V) (H := H) (X := X)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, equivOfKernel_coe]
  simp [kernelToH]

private def unitaryPullbackIsometry
    {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    (hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y) (g : G) :
    H →ₗᵢ[𝕜] H :=
  (pullbackKernelToH hK g).fromCompletion.comp
    (equivOfKernel (𝕜 := 𝕜) (V := V) (H := H) (X := X)).symm.toLinearIsometry

private lemma unitaryPullbackIsometry_kerFun
    {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    (hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y)
    (g : G) (y : X) (v : V) :
    unitaryPullbackIsometry hK g (kerFun H y v) = kerFun H (g • y) v := by
  change (pullbackKernelToH hK g).fromCompletion
    ((equivOfKernel (𝕜 := 𝕜) (V := V) (H := H) (X := X)).symm (kerFun H y v)) = _
  rw [equivOfKernel_symm_kerFun, LinearIsometry.fromCompletion_apply_coe]
  simp [pullbackKernelToH]

private lemma unitaryPullbackIsometry_apply
    {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    (hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y)
    (g : G) (h : H) (x : X) :
    unitaryPullbackIsometry hK g h x = h (g⁻¹ • x) := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  calc ⟪unitaryPullbackIsometry hK g h x, v⟫_𝕜
    _ = ⟪unitaryPullbackIsometry hK g h, kerFun H x v⟫_𝕜 := (inner_kerFun x v _).symm
    _ = ⟪unitaryPullbackIsometry hK g h,
          unitaryPullbackIsometry hK g (kerFun H (g⁻¹ • x) v)⟫_𝕜 := by
          rw [unitaryPullbackIsometry_kerFun, smul_inv_smul]
    _ = ⟪h, kerFun H (g⁻¹ • x) v⟫_𝕜 := (unitaryPullbackIsometry hK g).inner_map_map _ _
    _ = ⟪h (g⁻¹ • x), v⟫_𝕜 := inner_kerFun (g⁻¹ • x) v h

/-- Unitary pullback representation of a group `G` on an RKHS `H` with a `G`-invariant
reproducing kernel `kernel H (g • x) (g • y) = kernel H x y`, acting on functions via
`(g • h)(x) = h(g⁻¹ • x)`. -/
def unitaryPullback {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {X : Type*} [RKHS 𝕜 H X V] {G : Type*} [Group G] [MulAction G X]
    (hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y) :
    Representation 𝕜 G H where
  toFun g := (unitaryPullbackIsometry hK g).toLinearMap
  map_one' := LinearMap.ext fun h ↦ RKHS.ext fun x ↦ by
    simp [unitaryPullbackIsometry_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun h ↦ RKHS.ext fun x ↦ by
    simp [unitaryPullbackIsometry_apply, mul_smul]

/-- Pointwise evaluation formula for `RKHS.unitaryPullback`:
`unitaryPullback H hK g h x = h (g⁻¹ • x)`. -/
@[simp, grind =]
theorem unitaryPullback_apply {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    {hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y}
    (g : G) (h : H) (x : X) :
    unitaryPullback H hK g h x = h (g⁻¹ • x) :=
  unitaryPullbackIsometry_apply hK g h x

/-- `RKHS.unitaryPullback H hK g` preserves inner products on `H` for every `g : G`. -/
theorem unitaryPullback_isUnitary {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    {hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y}
    (g : G) (h₁ h₂ : H) :
    ⟪unitaryPullback H hK g h₁, unitaryPullback H hK g h₂⟫_𝕜 = ⟪h₁, h₂⟫_𝕜 :=
  (unitaryPullbackIsometry hK g).inner_map_map h₁ h₂

/-- `RKHS.unitaryPullback H hK g` preserves norms on `H` for every `g : G`. -/
theorem unitaryPullback_norm {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    {hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y}
    (g : G) (h : H) :
    ‖unitaryPullback H hK g h‖ = ‖h‖ :=
  (unitaryPullbackIsometry hK g).norm_map h

/-- Action of `RKHS.unitaryPullback` on reproducing kernel vectors `kerFun H y v`. -/
@[simp]
theorem unitaryPullback_kerFun {𝕜 V H X G : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X V] [Group G] [MulAction G X]
    {hK : ∀ (g : G) (x y : X), kernel H (g • x) (g • y) = kernel H x y}
    (g : G) (y : X) (v : V) :
    unitaryPullback H hK g (kerFun H y v) = kerFun H (g • y) v :=
  unitaryPullbackIsometry_kerFun hK g y v

end UnitaryPullback

/-! ### 3. Real scalar and diagonal operator kernel matrices -/

section RealScalarAndDiagKernels

/-- Operator-valued kernel matrix `X × X → (ℝ →L[ℝ] ℝ)` associated with a real scalar kernel
`k : X → X → ℝ`, sending `(x, y)` to scalar multiplication by `k x y`. -/
def realScalarKernelMatrix {X : Type*} (k : X → X → ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ (k x y) • ContinuousLinearMap.id ℝ ℝ

/-- Definitional equation for `RKHS.realScalarKernelMatrix`. -/
theorem realScalarKernelMatrix_def {X : Type*} (k : X → X → ℝ) :
    realScalarKernelMatrix k = Matrix.of fun x y ↦ (k x y) • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- Entry evaluation of `RKHS.realScalarKernelMatrix`. -/
@[simp, grind =]
theorem realScalarKernelMatrix_apply {X : Type*} (k : X → X → ℝ) (x y : X) :
    realScalarKernelMatrix k x y = (k x y) • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- Applying `realScalarKernelMatrix k x y` to `t : ℝ` gives `k x y * t`. -/
theorem realScalarKernelMatrix_apply_apply {X : Type*} (k : X → X → ℝ) (x y : X) (t : ℝ) :
    realScalarKernelMatrix k x y t = k x y * t := by simp

/-- Applying `realScalarKernelMatrix k x y` to `1 : ℝ` recovers `k x y`. -/
theorem realScalarKernelMatrix_apply_one {X : Type*} (k : X → X → ℝ) (x y : X) :
    realScalarKernelMatrix k x y 1 = k x y := by simp

/-- `realScalarKernelMatrix k` is Hermitian if and only if `k` is symmetric (`k y x = k x y`). -/
theorem isHermitian_realScalarKernelMatrix_iff {X : Type*} (k : X → X → ℝ) :
    (realScalarKernelMatrix k).IsHermitian ↔ ∀ x y : X, k y x = k x y := by
  have hstar : ∀ c : ℝ,
      star (c • ContinuousLinearMap.id ℝ ℝ) = c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by
    rw [star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
      star_trivial]
  constructor
  · intro h x y
    have hxy := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (h.apply x y)
    simpa only [realScalarKernelMatrix_apply, hstar, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using hxy
  · intro h; ext x y
    simp only [Matrix.conjTranspose_apply, realScalarKernelMatrix_apply, hstar, h x y]

/-- `realScalarKernelMatrix k` is positive semidefinite as an operator-valued matrix if and only if
`Matrix.of k` is positive semidefinite as a real scalar matrix. -/
theorem posSemidef_realScalarKernelMatrix_iff {X : Type*} (k : X → X → ℝ) :
    (realScalarKernelMatrix k).PosSemidef ↔ (Matrix.of k).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel', Matrix.PosSemidef]
  have hherm : (realScalarKernelMatrix k).IsHermitian ↔ (Matrix.of k).IsHermitian := by
    rw [isHermitian_realScalarKernelMatrix_iff]
    exact ⟨fun h ↦ by ext x y; exact h x y, fun h x y ↦ h.apply x y⟩
  have hterm : ∀ (hH : ∀ x y, k y x = k x y) (vv : X →₀ ℝ),
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪realScalarKernelMatrix k x' x w, w'⟫_ℝ) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * k x x' * w' := fun hH vv ↦ by
    refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ ?_
    simp only [realScalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real,
      star_trivial, hH x x']
    ring
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨hherm.mp hH, fun vv ↦ ?_⟩,
    fun ⟨hH, hpos⟩ ↦ ⟨hherm.mpr hH, fun vv ↦ ?_⟩⟩
  · have hH' : ∀ x y, k y x = k x y := (isHermitian_realScalarKernelMatrix_iff k).mp hH
    have hp := hpos vv
    rw [RCLike.re_to_real, hterm hH' vv] at hp
    simpa only [Matrix.of_apply] using hp
  · have hH' : ∀ x y, k y x = k x y := fun x y ↦ hH.apply x y
    rw [RCLike.re_to_real, hterm hH' vv]
    simpa only [Matrix.of_apply] using hpos vv

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin p)` multiplying coordinate `r`
by `c r`. -/
def diagEuclideanCLM {p : ℕ} (c : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun r ↦ c r * v r)
      map_add' := fun u v ↦ by ext r; simp [mul_add]
      map_smul' := fun a v ↦ by ext r; simp [mul_left_comm] }
    (∑ r : Fin p, |c r|)
    fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg v)),
        mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      change (c r * v.ofLp r) ^ 2 ≤ (∑ r' : Fin p, |c r'|) ^ 2 * v.ofLp r ^ 2
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle : |c r| ≤ ∑ r' : Fin p, |c r'| :=
        Finset.single_le_sum (fun r' _ ↦ abs_nonneg (c r')) (Finset.mem_univ r)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- Coordinate evaluation of `RKHS.diagEuclideanCLM`. -/
@[simp]
theorem diagEuclideanCLM_apply {p : ℕ} (c : Fin p → ℝ) (v : EuclideanSpace ℝ (Fin p))
    (r : Fin p) :
    diagEuclideanCLM c v r = c r * v r := by
  rw [diagEuclideanCLM, LinearMap.mkContinuous_apply]; rfl

/-- `diagEuclideanCLM` with constant weight `1` is the identity operator. -/
@[simp]
theorem diagEuclideanCLM_one {p : ℕ} :
    diagEuclideanCLM (fun _ : Fin p ↦ (1 : ℝ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by ext v r; simp

/-- `diagEuclideanCLM` with constant weight `0` is the zero operator. -/
@[simp]
theorem diagEuclideanCLM_zero {p : ℕ} :
    diagEuclideanCLM (fun _ : Fin p ↦ (0 : ℝ)) = 0 := by ext v r; simp

/-- Every real diagonal operator `diagEuclideanCLM c` is self-adjoint. -/
theorem adjoint_diagEuclideanCLM {p : ℕ} (c : Fin p → ℝ) :
    (diagEuclideanCLM c).adjoint = diagEuclideanCLM c := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, diagEuclideanCLM_apply]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Operator norm bound for `diagEuclideanCLM c` from a uniform bound on `|c r|`. -/
theorem norm_diagEuclideanCLM_le {p : ℕ} (c : Fin p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ r : Fin p, |c r| ≤ M) :
    ‖diagEuclideanCLM c‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [diagEuclideanCLM_apply, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc r) 2

/-- Diagonal operator-valued kernel matrix `X × X → (EuclideanSpace ℝ (Fin p) →L[ℝ]
EuclideanSpace ℝ (Fin p))` sending `(x, y)` to `diag(k 0 x y, ..., k (p - 1) x y)`. -/
def diagRealKernelMatrix {p : ℕ} {X : Type*} (k : Fin p → X → X → ℝ) :
    Matrix X X (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  Matrix.of fun x y ↦ diagEuclideanCLM (fun r ↦ k r x y)

/-- Definitional equation for `RKHS.diagRealKernelMatrix`. -/
theorem diagRealKernelMatrix_def {p : ℕ} {X : Type*} (k : Fin p → X → X → ℝ) :
    diagRealKernelMatrix k = Matrix.of fun x y ↦ diagEuclideanCLM (fun r ↦ k r x y) := by rfl

/-- Entry evaluation of `RKHS.diagRealKernelMatrix`. -/
@[simp, grind =]
theorem diagRealKernelMatrix_apply {p : ℕ} {X : Type*} (k : Fin p → X → X → ℝ) (x y : X) :
    diagRealKernelMatrix k x y = diagEuclideanCLM (fun r ↦ k r x y) := by rfl

/-- Coordinate evaluation of `RKHS.diagRealKernelMatrix`. -/
theorem diagRealKernelMatrix_apply_coord {p : ℕ} {X : Type*} (k : Fin p → X → X → ℝ)
    (x y : X) (v : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    diagRealKernelMatrix k x y v r = k r x y * v r := by simp

/-- If each component kernel `Matrix.of (k r)` is positive semidefinite, then the diagonal
operator-valued kernel `diagRealKernelMatrix k` is positive semidefinite. -/
theorem diagRealKernelMatrix_posSemidef {p : ℕ} {X : Type*} (k : Fin p → X → X → ℝ)
    (hk : ∀ r : Fin p, (Matrix.of (k r)).PosSemidef) :
    (diagRealKernelMatrix k).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v r
    simp only [Matrix.conjTranspose_apply, diagRealKernelMatrix_apply,
      ContinuousLinearMap.star_eq_adjoint, adjoint_diagEuclideanCLM, diagEuclideanCLM_apply]
    have hsym : k r y x = k r x y := by simpa using (hk r).isHermitian.apply x y
    rw [hsym]
  · simp only [RCLike.re_to_real]
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪diagRealKernelMatrix k x' x w, w'⟫_ℝ) =
        ∑ r : Fin p, ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          vv x r * k r x x' * vv x' r := by
      rw [Finsupp.sum]
      simp_rw [Finsupp.sum, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        diagRealKernelMatrix_apply, diagEuclideanCLM_apply]
      refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun x' _ ↦ ?_
      have hsym : k r x' x = k r x x' := by simpa using (hk r).isHermitian.apply x x'
      rw [hsym]
      ring
    rw [hsum]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hquad := ((hk r).submatrix (fun i : vv.support ↦ i.val)).dotProduct_mulVec_nonneg
      (fun i : vv.support ↦ vv i.val r)
    have hsub : (fun i : vv.support ↦ vv i.val r) ⬝ᵥ
        (((Matrix.of (k r)).submatrix (fun i : vv.support ↦ i.val)
          (fun i : vv.support ↦ i.val)) *ᵥ fun i : vv.support ↦ vv i.val r) =
        ∑ x ∈ vv.support, ∑ x' ∈ vv.support, vv x r * k r x x' * vv x' r := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
        Finset.mul_sum]
      rw [← Finset.sum_coe_sort vv.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort vv.support]
      refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    exact hsub ▸ hquad

end RealScalarAndDiagKernels

/-! ### 4. Schur product theorem and fundamental scalar kernels -/

section SchurAndBasicKernels

/-- **Schur product theorem** for finite real positive semidefinite matrices via spectral
decomposition (`Matrix.IsHermitian.spectral_theorem`). -/
theorem posSemidef_hadamard_spectral {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊙ B).PosSemidef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.hadamard hB.isHermitian, fun x ↦ ?_⟩
  let U : Matrix n n ℝ :=
    (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      hB.isHermitian.spectral_theorem
  have hB_entry (i j : n) :
      B i j = ∑ k : n, hB.isHermitian.eigenvalues k * (U i k * U j k) := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad : star x ⬝ᵥ ((A ⊙ B) *ᵥ x) =
      ∑ k : n, hB.isHermitian.eigenvalues k *
        (star (fun i ↦ x i * U i k) ⬝ᵥ (A *ᵥ fun i ↦ x i * U i k)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Pi.star_apply, star_trivial,
      hB_entry, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB.eigenvalues_nonneg k) ?_
  exact hA.dotProduct_mulVec_nonneg (fun i ↦ x i * U i k)

/-- Entrywise product of two positive semidefinite real scalar kernels on an arbitrary index
type `X` is positive semidefinite. -/
theorem posSemidef_mul {X : Type*} {k₁ k₂ : X → X → ℝ}
    (h₁ : (Matrix.of k₁).PosSemidef) (h₂ : (Matrix.of k₂).PosSemidef) :
    (Matrix.of fun x y ↦ k₁ x y * k₂ x y).PosSemidef := by
  rw [Matrix.posSemidef_iff_submatrix_finset]
  intro s
  exact posSemidef_hadamard_spectral (h₁.submatrix Subtype.val) (h₂.submatrix Subtype.val)

/-- Rank-two cosine kernel `(x, y) ↦ Real.cos ⟪ω, x - y⟫_ℝ` on a real inner product space is
positive semidefinite. -/
theorem posSemidef_cos_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω : E) :
    (Matrix.of fun x y : E ↦ Real.cos ⟪ω, x - y⟫_ℝ).PosSemidef := by
  have heq : (Matrix.of fun x y : E ↦ Real.cos ⟪ω, x - y⟫_ℝ) =
      Matrix.of fun x y : E ↦
        Real.cos ⟪ω, x⟫_ℝ * Real.cos ⟪ω, y⟫_ℝ + Real.sin ⟪ω, x⟫_ℝ * Real.sin ⟪ω, y⟫_ℝ := by
    ext x y
    rw [Matrix.of_apply, Matrix.of_apply, inner_sub_right, Real.cos_sub]
  rw [heq]
  exact (Matrix.posSemidef_vecMulVec_self (fun x : E ↦ Real.cos ⟪ω, x⟫_ℝ)).add
    (Matrix.posSemidef_vecMulVec_self (fun x : E ↦ Real.sin ⟪ω, x⟫_ℝ))

private theorem posSemidef_pow {X : Type*} {k : X → X → ℝ}
    (hk : (Matrix.of k).PosSemidef) (n : ℕ) :
    (Matrix.of fun x y ↦ k x y ^ n).PosSemidef := by
  induction n with
  | zero =>
    exact (TauCeti.posSemidef_const_one (R := ℝ) (α := X) :
      (Matrix.of fun _ _ : X ↦ (1 : ℝ) ^ 0).PosSemidef)
  | succ n ih =>
    simpa only [pow_succ] using posSemidef_mul ih hk

private lemma tendsto_sum_nat {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_real_exp {X : Type*} {k : X → X → ℝ}
    (hk : (Matrix.of k).PosSemidef) :
    (Matrix.of fun x y ↦ Real.exp (k x y)).PosSemidef := by
  change Matrix.PosSemidef fun x y ↦ Real.exp (k x y)
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨?_, fun {ι} _ v c ↦ ?_⟩
  · intro x y
    have hsym : k y x = k x y := by simpa using hk.isHermitian.apply x y
    simp [hsym]
  · have hS : ∀ N : ℕ, 0 ≤ ∑ i : ι, ∑ j : ι,
        star (c i) * (∑ n ∈ Finset.range N, k (v i) (v j) ^ n / (n.factorial : ℝ)) * c j :=
      fun N ↦ by
        have hmat : Matrix.PosSemidef
            fun x y ↦ ∑ n ∈ Finset.range N, k x y ^ n / (n.factorial : ℝ) := by
          have heq : (fun x y ↦ ∑ n ∈ Finset.range N, k x y ^ n / (n.factorial : ℝ)) =
              ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹ : ℝ) • Matrix.of fun x y ↦ k x y ^ n := by
            ext x y
            simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
              div_eq_inv_mul]
          rw [heq]
          exact Matrix.posSemidef_sum (Finset.range N) fun n _ ↦
            (posSemidef_pow hk n).smul (by positivity)
        exact (TauCeti.posSemidef_iff_finite_sum.mp hmat).2 v c
    have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ i : ι, ∑ j : ι,
        star (c i) * (∑ n ∈ Finset.range N, k (v i) (v j) ^ n / (n.factorial : ℝ)) * c j)
        Filter.atTop (nhds (∑ i : ι, ∑ j : ι,
          star (c i) * Real.exp (k (v i) (v j)) * c j)) := by
      refine tendsto_sum_nat Finset.univ _ _ fun i _ ↦ tendsto_sum_nat Finset.univ _ _ fun j _ ↦ ?_
      have hexp : Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, k (v i) (v j) ^ n / (n.factorial : ℝ))
          Filter.atTop (nhds (Real.exp (k (v i) (v j)))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (k (v i) (v j))).tendsto_sum_nat
      exact (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hS)

/-- Inner-product exponential kernel `(x, y) ↦ Real.exp ⟪φ x, φ y⟫_ℝ` is positive
semidefinite. -/
theorem posSemidef_exp_inner {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : X → F) :
    (Matrix.of fun x y : X ↦ Real.exp ⟪φ x, φ y⟫_ℝ).PosSemidef :=
  posSemidef_real_exp (Matrix.posSemidef_gram ℝ φ)

private lemma exists_transpose_mul_self_of_posSemidef {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, Aᵀ * A = B := by
  let U : Matrix (Fin d) (Fin d) ℝ :=
    (hB.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let s : Fin d → ℝ := fun k ↦ √(hB.isHermitian.eigenvalues k)
  refine ⟨Matrix.diagonal s * star U, ?_⟩
  have hspec : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using
      hB.isHermitian.spectral_theorem
  have hstar : (star U)ᵀ = U := by
    ext i j
    simp
  have hdiag : Matrix.diagonal s * Matrix.diagonal s =
      Matrix.diagonal hB.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    exact Real.mul_self_sqrt (hB.eigenvalues_nonneg k)
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hstar, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal s), hdiag, ← Matrix.mul_assoc]
  exact hspec.symm

@[simp]
private lemma inner_toEuclideanLin {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin B v⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, star_trivial, dotProduct_comm]

/-- Anisotropic Gaussian kernel `(x, y) ↦ Real.exp (-(1 / 2) * ⟪x - y, B (x - y)⟫_ℝ)` for any
positive semidefinite symmetric real matrix `B : Matrix (Fin d) (Fin d) ℝ` is positive
semidefinite. -/
theorem posSemidef_anisotropicGaussian_of_posSemidef {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    (Matrix.of fun x y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℝ)).PosSemidef := by
  obtain ⟨A, hA⟩ := exists_transpose_mul_self_of_posSemidef hB
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin A
  have hinner (u v : EuclideanSpace ℝ (Fin d)) :
      ⟪φ u, φ v⟫_ℝ = ⟪u, Matrix.toEuclideanLin B v⟫_ℝ := by
    simp only [φ, inner_toEuclideanLin]
    calc (A *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ v.ofLp)
      _ = (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ u.ofLp) := dotProduct_comm _ _
      _ = ((A *ᵥ v.ofLp) ᵥ* A) ⬝ᵥ u.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ (A *ᵥ v.ofLp)) ⬝ᵥ u.ofLp := by rw [Matrix.mulVec_transpose]
      _ = ((Aᵀ * A) *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = u.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by rw [hA, dotProduct_comm]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * ‖φ x‖ ^ 2)
  have heq : (Matrix.of fun x y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℝ)) =
      Matrix.of fun x y ↦ (g x * g y) * Real.exp ⟪φ x, φ y⟫_ℝ := by
    ext x y
    simp only [Matrix.of_apply, g]
    have hnorm_sq : ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℝ = ‖φ x - φ y‖ ^ 2 := by
      rw [← map_sub, ← hinner (x - y) (x - y), real_inner_self_eq_norm_sq]
    have hexp : -(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℝ =
        (-(1 / 2 : ℝ) * ‖φ x‖ ^ 2 + -(1 / 2 : ℝ) * ‖φ y‖ ^ 2) + ⟪φ x, φ y⟫_ℝ := by
      rw [hnorm_sq, norm_sub_sq_real]
      ring
    rw [hexp, Real.exp_add, Real.exp_add]
  rw [heq]
  exact posSemidef_mul (Matrix.posSemidef_vecMulVec_self g) (posSemidef_exp_inner φ)

/-- Anisotropic Gaussian kernel `(x, y) ↦ Real.exp (-(1 / 2) * ⟪x - y, B (x - y)⟫_ℝ)` for any
positive definite symmetric real matrix `B : Matrix (Fin d) (Fin d) ℝ` is positive
semidefinite. -/
theorem posSemidef_anisotropicGaussian {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (Matrix.of fun x y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℝ)).PosSemidef :=
  posSemidef_anisotropicGaussian_of_posSemidef hB.posSemidef

end SchurAndBasicKernels

/-! ### 5. Normalized diagonal spectral-mixture kernels and witnesses -/

section SpectralMixture

/-- Scalar spectral-mixture kernel component on `EuclideanSpace ℝ (Fin d)` with `M` mixture
components, weights `γ : Fin M → ℝ`, precision matrices `B : Fin M → Matrix (Fin d) (Fin d) ℝ`,
and frequencies `ω : Fin M → EuclideanSpace ℝ (Fin d)`. -/
def spectralMixtureScalarKernel (d M : ℕ) (γ : Fin M → ℝ)
    (B : Fin M → Matrix (Fin d) (Fin d) ℝ) (ω : Fin M → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a : Fin M, γ a *
    Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin (B a) (x - y)⟫_ℝ) *
    Real.cos ⟪ω a, x - y⟫_ℝ

/-- Definitional equation for `RKHS.spectralMixtureScalarKernel`. -/
theorem spectralMixtureScalarKernel_def (d M : ℕ) (γ : Fin M → ℝ)
    (B : Fin M → Matrix (Fin d) (Fin d) ℝ) (ω : Fin M → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureScalarKernel d M γ B ω x y =
      ∑ a : Fin M, γ a *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin (B a) (x - y)⟫_ℝ) *
        Real.cos ⟪ω a, x - y⟫_ℝ := by rfl

/-- Evaluation formula for `RKHS.spectralMixtureScalarKernel`. -/
@[simp, grind =]
theorem spectralMixtureScalarKernel_apply (d M : ℕ) (γ : Fin M → ℝ)
    (B : Fin M → Matrix (Fin d) (Fin d) ℝ) (ω : Fin M → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureScalarKernel d M γ B ω x y =
      ∑ a : Fin M, γ a *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin (B a) (x - y)⟫_ℝ) *
        Real.cos ⟪ω a, x - y⟫_ℝ := by rfl

/-- On the diagonal `(x, x)`, `spectralMixtureScalarKernel d M γ B ω x x` equals `∑ a, γ a`. -/
theorem spectralMixtureScalarKernel_diag (d M : ℕ) (γ : Fin M → ℝ)
    (B : Fin M → Matrix (Fin d) (Fin d) ℝ) (ω : Fin M → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureScalarKernel d M γ B ω x x = ∑ a : Fin M, γ a := by
  simp [spectralMixtureScalarKernel]

/-- Positive semidefiniteness of `RKHS.spectralMixtureScalarKernel` when `γ a ≥ 0` and each `B a`
is positive definite. -/
theorem posSemidef_spectralMixtureScalarKernel {d M : ℕ} {γ : Fin M → ℝ}
    {B : Fin M → Matrix (Fin d) (Fin d) ℝ} {ω : Fin M → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ a : Fin M, 0 ≤ γ a) (hB : ∀ a : Fin M, (B a).PosDef) :
    (Matrix.of (spectralMixtureScalarKernel d M γ B ω)).PosSemidef := by
  have heq : Matrix.of (spectralMixtureScalarKernel d M γ B ω) =
      ∑ a : Fin M, (γ a) • Matrix.of fun x y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanLin (B a) (x - y)⟫_ℝ) *
          Real.cos ⟪ω a, x - y⟫_ℝ := by
    ext x y
    simp only [Matrix.of_apply, spectralMixtureScalarKernel_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [heq]
  refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ (posSemidef_mul
    (posSemidef_anisotropicGaussian (hB a)) (posSemidef_cos_inner_sub (ω a))).smul (hγ a)

/-- Normalized diagonal spectral-mixture operator-valued kernel matrix on
`EuclideanSpace ℝ (Fin d)` taking values in `EuclideanSpace ℝ (Fin p) →L[ℝ]
EuclideanSpace ℝ (Fin p)`. -/
def spectralMixtureKernelMatrix (p d : ℕ) (A : Fin p → ℕ)
    (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)) :
    Matrix (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
  diagRealKernelMatrix fun r ↦ spectralMixtureScalarKernel d (A r) (γ r) (B r) (ω r)

/-- Definitional equation for `RKHS.spectralMixtureKernelMatrix`. -/
theorem spectralMixtureKernelMatrix_def (p d : ℕ) (A : Fin p → ℕ)
    (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)) :
    spectralMixtureKernelMatrix p d A γ B ω =
      diagRealKernelMatrix fun r ↦ spectralMixtureScalarKernel d (A r) (γ r) (B r) (ω r) := by rfl

/-- Entry evaluation of `RKHS.spectralMixtureKernelMatrix`. -/
@[simp, grind =]
theorem spectralMixtureKernelMatrix_apply (p d : ℕ) (A : Fin p → ℕ)
    (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureKernelMatrix p d A γ B ω x y =
      diagEuclideanCLM fun r ↦ spectralMixtureScalarKernel d (A r) (γ r) (B r) (ω r) x y := by
  rfl

/-- Positive semidefiniteness of `RKHS.spectralMixtureKernelMatrix` when all mixture weights are
nonnegative (`0 ≤ γ r a`) and all precision matrices are positive definite (`(B r a).PosDef`). -/
theorem spectralMixtureKernelMatrix_posSemidef {p d : ℕ} {A : Fin p → ℕ}
    {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ r a, 0 ≤ γ r a) (hB : ∀ r a, (B r a).PosDef) :
    (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef :=
  diagRealKernelMatrix_posSemidef _ fun r ↦
    posSemidef_spectralMixtureScalarKernel (hγ r) (hB r)

/-- On the diagonal `(x, x)`, a normalized spectral-mixture kernel (`∑ a, γ r a = 1`) equals the
identity operator `ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))`. -/
theorem spectralMixtureKernelMatrix_diag_eq_id {p d : ℕ} {A : Fin p → ℕ}
    {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    (hγ_sum : ∀ r : Fin p, ∑ a : Fin (A r), γ r a = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureKernelMatrix p d A γ B ω x x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  simp [spectralMixtureKernelMatrix, hγ_sum]

/-- On the diagonal `(x, x)`, a normalized spectral-mixture kernel (`∑ a, γ r a = 1`) equals `1`
in the operator ring `EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)`. -/
theorem spectralMixtureKernelMatrix_diag_eq_one {p d : ℕ} {A : Fin p → ℕ}
    {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    (hγ_sum : ∀ r : Fin p, ∑ a : Fin (A r), γ r a = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureKernelMatrix p d A γ B ω x x = 1 := by
  rw [spectralMixtureKernelMatrix_diag_eq_id hγ_sum x]; rfl

/-- Operator-norm diagonal bound `‖K x x‖ ≤ 1` for a normalized spectral-mixture kernel. -/
theorem norm_spectralMixtureKernelMatrix_diag_le_one {p d : ℕ} {A : Fin p → ℕ}
    {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    (hγ_sum : ∀ r : Fin p, ∑ a : Fin (A r), γ r a = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖spectralMixtureKernelMatrix p d A γ B ω x x‖ ≤ 1 := by
  rw [spectralMixtureKernelMatrix_diag_eq_id hγ_sum x]; exact ContinuousLinearMap.norm_id_le

/-- Exact operator-norm diagonal identity `‖K x x‖ = 1` when `0 < p`. -/
theorem norm_spectralMixtureKernelMatrix_diag_eq_one {p d : ℕ} (hp : 0 < p) {A : Fin p → ℕ}
    {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    (hγ_sum : ∀ r : Fin p, ∑ a : Fin (A r), γ r a = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖spectralMixtureKernelMatrix p d A γ B ω x x‖ = 1 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, hp⟩) h
      simp at h0⟩⟩
  rw [spectralMixtureKernelMatrix_diag_eq_id hγ_sum x, ContinuousLinearMap.norm_id]

private lemma inner_toEuclideanLin_eq_of_transpose_mul_self {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Q u, Matrix.toEuclideanLin Q v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [inner_toEuclideanLin, Matrix.ofLp_toLpLin]
  calc (Q *ᵥ u.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp)
    _ = (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ u.ofLp) := dotProduct_comm _ _
    _ = ((Q *ᵥ v.ofLp) ᵥ* Q) ⬝ᵥ u.ofLp :=
          Matrix.dotProduct_mulVec (Q *ᵥ v.ofLp) Q u.ofLp
    _ = (Qᵀ *ᵥ (Q *ᵥ v.ofLp)) ⬝ᵥ u.ofLp := by rw [Matrix.mulVec_transpose]
    _ = ((Qᵀ * Q) *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by rw [Matrix.mulVec_mulVec]
    _ = u.ofLp ⬝ᵥ v.ofLp := by rw [hQ, Matrix.one_mulVec, dotProduct_comm]
    _ = ⟪u, v⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toEuclideanLin_conj {d : ℕ}
    (Q B : Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Q z, Matrix.toEuclideanLin B (Matrix.toEuclideanLin Q z)⟫_ℝ =
      ⟪z, Matrix.toEuclideanLin (Qᵀ * B * Q) z⟫_ℝ := by
  simp only [inner_toEuclideanLin, Matrix.ofLp_toLpLin]
  calc (Q *ᵥ z.ofLp) ⬝ᵥ (B *ᵥ (Q *ᵥ z.ofLp))
    _ = (B *ᵥ (Q *ᵥ z.ofLp)) ⬝ᵥ (Q *ᵥ z.ofLp) := dotProduct_comm _ _
    _ = ((B *ᵥ (Q *ᵥ z.ofLp)) ᵥ* Q) ⬝ᵥ z.ofLp :=
          Matrix.dotProduct_mulVec (B *ᵥ (Q *ᵥ z.ofLp)) Q z.ofLp
    _ = (Qᵀ *ᵥ (B *ᵥ (Q *ᵥ z.ofLp))) ⬝ᵥ z.ofLp := by rw [Matrix.mulVec_transpose]
    _ = ((Qᵀ * B * Q) *ᵥ z.ofLp) ⬝ᵥ z.ofLp := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = z.ofLp ⬝ᵥ ((Qᵀ * B * Q) *ᵥ z.ofLp) := dotProduct_comm _ _

/-- **Group invariance of normalized diagonal spectral-mixture kernels under affine orthogonal
actions**: if `g : G` acts on `EuclideanSpace ℝ (Fin d)` by `g • x = Q g x + shift g` where
`(Q g)ᵀ * Q g = 1`, `(Q g)ᵀ * B r a * Q g = B r a`, and `Q g (ω r a) ∈ {ω r a, -ω r a}`, then
`spectralMixtureKernelMatrix p d A γ B ω (g • x) (g • y) =
  spectralMixtureKernelMatrix p d A γ B ω x y`. -/
theorem spectralMixtureKernelMatrix_invariant_of_affineOrthogonal
    {p d : ℕ} {A : Fin p → ℕ} {γ : ∀ r : Fin p, Fin (A r) → ℝ}
    {B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ}
    {ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d)}
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d))))
    (g : G) (x y : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureKernelMatrix p d A γ B ω (g • x) (g • y) =
      spectralMixtureKernelMatrix p d A γ B ω x y := by
  ext v r
  simp only [spectralMixtureKernelMatrix_apply, diagEuclideanCLM_apply,
    spectralMixtureScalarKernel_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdiff : g • x - g • y = Matrix.toEuclideanLin (Q g) (x - y) := by
    rw [hact g x, hact g y, add_sub_add_right_eq_sub, ← map_sub]
  have hquad :
      ⟪g • x - g • y, Matrix.toEuclideanLin (B r a) (g • x - g • y)⟫_ℝ =
        ⟪x - y, Matrix.toEuclideanLin (B r a) (x - y)⟫_ℝ := by
    rw [hdiff, inner_toEuclideanLin_conj, hB_inv g r a]
  have hcos : Real.cos ⟪ω r a, g • x - g • y⟫_ℝ = Real.cos ⟪ω r a, x - y⟫_ℝ := by
    rw [hdiff]
    rcases hω_inv g r a with hplus | hminus
    · conv_lhs => rw [← hplus]
      rw [inner_toEuclideanLin_eq_of_transpose_mul_self (hQ g)]
    · have hneg : ω r a = -Matrix.toEuclideanLin (Q g) (ω r a) := by rw [hminus, neg_neg]
      conv_lhs => rw [hneg]
      rw [inner_neg_left, inner_toEuclideanLin_eq_of_transpose_mul_self (hQ g),
        Real.cos_neg]
  rw [hquad, hcos]

/-- Kernel invariance of `RKHS.OfKernel (spectralMixtureKernelMatrix p d A γ B ω)` under an
affine orthogonal group action. -/
theorem spectralMixtureOfKernel_invariant_of_affineOrthogonal
    (p d : ℕ) (A : Fin p → ℕ) (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    [Fact (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef]
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d))))
    (g : G) (x y : EuclideanSpace ℝ (Fin d)) :
    kernel (OfKernel (spectralMixtureKernelMatrix p d A γ B ω)) (g • x) (g • y) =
      kernel (OfKernel (spectralMixtureKernelMatrix p d A γ B ω)) x y := by
  rw [OfKernel.kernel_ofKernel]
  exact spectralMixtureKernelMatrix_invariant_of_affineOrthogonal
    Q shift hact hQ hB_inv hω_inv g x y

/-- Induced unitary representation of `G` on the RKHS
`RKHS.OfKernel (spectralMixtureKernelMatrix p d A γ B ω)` under an affine orthogonal group
action. -/
def spectralMixtureUnitaryPullback
    (p d : ℕ) (A : Fin p → ℕ) (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    [Fact (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef]
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d)))) :
    Representation ℝ G (OfKernel (spectralMixtureKernelMatrix p d A γ B ω)) :=
  unitaryPullback (OfKernel (spectralMixtureKernelMatrix p d A γ B ω))
    (spectralMixtureOfKernel_invariant_of_affineOrthogonal p d A γ B ω
      Q shift hact hQ hB_inv hω_inv)

/-- Pointwise evaluation of `RKHS.spectralMixtureUnitaryPullback`. -/
@[simp, grind =]
theorem spectralMixtureUnitaryPullback_apply
    (p d : ℕ) (A : Fin p → ℕ) (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    [Fact (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef]
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d))))
    (g : G) (h : OfKernel (spectralMixtureKernelMatrix p d A γ B ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralMixtureUnitaryPullback p d A γ B ω Q shift hact hQ hB_inv hω_inv g h x =
      h (g⁻¹ • x) :=
  unitaryPullback_apply g h x

/-- `RKHS.spectralMixtureUnitaryPullback` preserves inner products. -/
theorem spectralMixtureUnitaryPullback_isUnitary
    (p d : ℕ) (A : Fin p → ℕ) (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    [Fact (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef]
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d))))
    (g : G) (h₁ h₂ : OfKernel (spectralMixtureKernelMatrix p d A γ B ω)) :
    ⟪spectralMixtureUnitaryPullback p d A γ B ω Q shift hact hQ hB_inv hω_inv g h₁,
      spectralMixtureUnitaryPullback p d A γ B ω Q shift hact hQ hB_inv hω_inv g h₂⟫_ℝ =
        ⟪h₁, h₂⟫_ℝ :=
  unitaryPullback_isUnitary g h₁ h₂

/-- `RKHS.spectralMixtureUnitaryPullback` preserves norms. -/
theorem spectralMixtureUnitaryPullback_norm
    (p d : ℕ) (A : Fin p → ℕ) (γ : ∀ r : Fin p, Fin (A r) → ℝ)
    (B : ∀ r : Fin p, Fin (A r) → Matrix (Fin d) (Fin d) ℝ)
    (ω : ∀ r : Fin p, Fin (A r) → EuclideanSpace ℝ (Fin d))
    [Fact (spectralMixtureKernelMatrix p d A γ B ω).PosSemidef]
    {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin d))]
    (Q : G → Matrix (Fin d) (Fin d) ℝ) (shift : G → EuclideanSpace ℝ (Fin d))
    (hact : ∀ (g : G) (x : EuclideanSpace ℝ (Fin d)),
      g • x = Matrix.toEuclideanLin (Q g) x + shift g)
    (hQ : ∀ g : G, (Q g)ᵀ * Q g = 1)
    (hB_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)), (Q g)ᵀ * B r a * Q g = B r a)
    (hω_inv : ∀ (g : G) (r : Fin p) (a : Fin (A r)),
      Matrix.toEuclideanLin (Q g) (ω r a) ∈ ({ω r a, -ω r a} : Set (EuclideanSpace ℝ (Fin d))))
    (g : G) (h : OfKernel (spectralMixtureKernelMatrix p d A γ B ω)) :
    ‖spectralMixtureUnitaryPullback p d A γ B ω Q shift hact hQ hB_inv hω_inv g h‖ = ‖h‖ :=
  unitaryPullback_norm g h

end SpectralMixture

/-! ### 6. Concrete positive and negative sharpness witnesses -/

section Witnesses

/-- Left coordinate-permutation action of `Equiv.Perm (Fin d)` on `EuclideanSpace ℝ (Fin d)`,
`(g • x) i = x (g⁻¹ i)`. -/
@[instance_reducible, expose]
def permEuclidAction (d : ℕ) :
    MulAction (Equiv.Perm (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  smul g x := WithLp.toLp 2 (fun i ↦ x (g⁻¹ i))
  one_smul x := by ext i; rfl
  mul_smul g₁ g₂ x := by
    ext i
    change x.ofLp ((g₁ * g₂)⁻¹ i) = x.ofLp (g₂⁻¹ (g₁⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Coordinate evaluation of `RKHS.permEuclidAction`. -/
@[simp, grind =]
theorem permEuclidAction_smul_apply (d : ℕ) (g : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    @HSMul.hSMul (Equiv.Perm (Fin d)) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (@instHSMul _ _ (permEuclidAction d).toSMul) g x i = x (g⁻¹ i) :=
  rfl

private def swapPermMatrix (g : Equiv.Perm (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if g j = i then 1 else 0

private lemma toEuclideanLin_swapPermMatrix_apply (g : Equiv.Perm (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanLin (swapPermMatrix g) x i = x (g⁻¹ i) := by
  change (swapPermMatrix g *ᵥ x.ofLp) i = x.ofLp (g⁻¹ i)
  simp only [Matrix.mulVec, dotProduct, swapPermMatrix, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (g⁻¹ i)]
  · simp
  · intro j _ hj
    have hne : g j ≠ i := fun h ↦ hj (by subst h; simp)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (g⁻¹ i)) hmem

private lemma permEuclidAction_eq_toEuclideanLin (g : Equiv.Perm (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    @HSMul.hSMul (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (@instHSMul _ _ (permEuclidAction 2).toSMul) g x =
      Matrix.toEuclideanLin (swapPermMatrix g) x + 0 := by
  ext i
  rw [add_zero, toEuclideanLin_swapPermMatrix_apply]
  rfl

private lemma swapPermMatrix_transpose_mul_self (g : Equiv.Perm (Fin 2)) :
    (swapPermMatrix g)ᵀ * swapPermMatrix g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, swapPermMatrix, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : g j ≠ g i := fun h ↦ hij (g.injective h).symm
    simp [hij]

private def symTwoByTwo (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p, q; q, p]

private lemma symTwoByTwo_apply (p q : ℝ) (i j : Fin 2) :
    symTwoByTwo p q i j = if i = j then p else q := by
  fin_cases i <;> fin_cases j <;> simp [symTwoByTwo]

private lemma posDef_symTwoByTwo {p q : ℝ} (hp : |q| < p) :
    (symTwoByTwo p q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symTwoByTwo]
  · have h00 : symTwoByTwo p q 0 0 = p := rfl
    have h01 : symTwoByTwo p q 0 1 = q := rfl
    have h10 : symTwoByTwo p q 1 0 = q := rfl
    have h11 : symTwoByTwo p q 1 1 = p := rfl
    have hquad : star x ⬝ᵥ (symTwoByTwo p q *ᵥ x) =
        p * (x 0 ^ 2 + x 1 ^ 2) + 2 * q * (x 0 * x 1) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        h00, h01, h10, h11]
      ring
    have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
    have hab : 2 * |x 0| * |x 1| ≤ x 0 ^ 2 + x 1 ^ 2 := by
      nlinarith [sq_abs (x 0), sq_abs (x 1), sq_nonneg (|x 0| - |x 1|)]
    have h2 : |2 * q * (x 0 * x 1)| ≤ |q| * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |q| * (|x 0| * |x 1|)
        _ = |q| * (2 * |x 0| * |x 1|) := by ring
        _ ≤ |q| * (x 0 ^ 2 + x 1 ^ 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg q)
    have hle_neg : -(|q| * (x 0 ^ 2 + x 1 ^ 2)) ≤ 2 * q * (x 0 * x 1) :=
      (abs_le.mp h2).1
    nlinarith

private lemma swapPermMatrix_conj_symTwoByTwo (g : Equiv.Perm (Fin 2)) (p q : ℝ) :
    (swapPermMatrix g)ᵀ * symTwoByTwo p q * swapPermMatrix g = symTwoByTwo p q := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, swapPermMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g j)]
  · simp [symTwoByTwo_apply, g.injective.eq_iff]
  · intro k _ hk
    rw [ite_eq_right (fun h ↦ absurd h.symm hk), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (g j)) hmem

private lemma toEuclideanLin_swapPermMatrix_symm_vec (g : Equiv.Perm (Fin 2)) (c : ℝ) :
    Matrix.toEuclideanLin (swapPermMatrix g) !₂[c, c] = !₂[c, c] := by
  ext i
  rw [toEuclideanLin_swapPermMatrix_apply]
  have hi : g⁻¹ i = 0 ∨ g⁻¹ i = 1 := by omega
  rcases hi with h | h <;> rw [h] <;> fin_cases i <;> rfl

private lemma toEuclideanLin_swapPermMatrix_antisymm_vec (g : Equiv.Perm (Fin 2)) (c : ℝ) :
    Matrix.toEuclideanLin (swapPermMatrix g) !₂[c, -c] ∈
      ({!₂[c, -c], -!₂[c, -c]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h0 : g⁻¹ 0 = 0 ∨ g⁻¹ 0 = 1 := by omega
  rcases h0 with h0 | h0
  · left
    have h1 : g⁻¹ 1 = 1 := by
      by_contra hne
      have h1' : g⁻¹ 1 = 0 := by omega
      exact absurd (g⁻¹.injective (h0.trans h1'.symm)) (by decide)
    ext i
    rw [toEuclideanLin_swapPermMatrix_apply]
    fin_cases i <;> simp [h0, h1]
  · right
    have h1 : g⁻¹ 1 = 0 := by
      by_contra hne
      have h1' : g⁻¹ 1 = 1 := by omega
      exact absurd (g⁻¹.injective (h0.trans h1'.symm)) (by decide)
    ext i
    rw [PiLp.neg_apply, toEuclideanLin_swapPermMatrix_apply]
    fin_cases i <;> simp [h0, h1]

private def swapInvariantWeights : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1 / 3
  | 0, 1 => 2 / 3
  | 1, 0 => 1 / 4
  | 1, 1 => 3 / 4

private def swapInvariantPrecision : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0, 0 => symTwoByTwo 2 (1 / 2)
  | 0, 1 => symTwoByTwo 3 (-1)
  | 1, 0 => symTwoByTwo 1 0
  | 1, 1 => symTwoByTwo (5 / 2) (1 / 2)

private def swapInvariantFreq : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => !₂[1, 1]
  | 0, 1 => !₂[2, -2]
  | 1, 0 => !₂[3, 3]
  | 1, 1 => !₂[1 / 2, -1 / 2]

/-- Concrete nontrivial multi-frequency (`p = 2, d = 2`) normalized diagonal spectral-mixture
kernel invariant under coordinate permutations `Equiv.Perm (Fin 2)`. -/
@[irreducible]
def swapInvariantSMKernel :
    Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  spectralMixtureKernelMatrix 2 2 (fun _ ↦ 2)
    swapInvariantWeights swapInvariantPrecision swapInvariantFreq

private lemma swapInvariantWeights_nonneg (r a : Fin 2) :
    0 ≤ swapInvariantWeights r a := by
  fin_cases r <;> fin_cases a <;> norm_num [swapInvariantWeights]

private lemma swapInvariantWeights_sum (r : Fin 2) :
    ∑ a : Fin 2, swapInvariantWeights r a = 1 := by
  fin_cases r <;> norm_num [Fin.sum_univ_two, swapInvariantWeights]

private lemma swapInvariantPrecision_posDef (r a : Fin 2) :
    (swapInvariantPrecision r a).PosDef := by
  fin_cases r <;> fin_cases a <;> exact posDef_symTwoByTwo (by norm_num)

private lemma swapInvariantPrecision_conj (g : Equiv.Perm (Fin 2)) (r a : Fin 2) :
    (swapPermMatrix g)ᵀ * swapInvariantPrecision r a * swapPermMatrix g =
      swapInvariantPrecision r a := by
  fin_cases r <;> fin_cases a <;> exact swapPermMatrix_conj_symTwoByTwo g _ _

private lemma swapInvariantFreq_mem (g : Equiv.Perm (Fin 2)) (r a : Fin 2) :
    Matrix.toEuclideanLin (swapPermMatrix g) (swapInvariantFreq r a) ∈
      ({swapInvariantFreq r a, -swapInvariantFreq r a} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [swapInvariantFreq, toEuclideanLin_swapPermMatrix_symm_vec]
    exact Set.mem_insert _ _
  · rw [swapInvariantFreq]
    exact toEuclideanLin_swapPermMatrix_antisymm_vec g 2
  · rw [swapInvariantFreq, toEuclideanLin_swapPermMatrix_symm_vec]
    exact Set.mem_insert _ _
  · rw [swapInvariantFreq, neg_div]
    exact toEuclideanLin_swapPermMatrix_antisymm_vec g (1 / 2)

/-- Positive witness: `RKHS.swapInvariantSMKernel` is positive semidefinite. -/
theorem posSemidef_swapInvariantSMKernel : swapInvariantSMKernel.PosSemidef := by
  rw [swapInvariantSMKernel]
  exact spectralMixtureKernelMatrix_posSemidef swapInvariantWeights_nonneg
    swapInvariantPrecision_posDef

/-- Positive witness: `RKHS.swapInvariantSMKernel` satisfies `‖K x x‖ = 1` (hence `C_H = 1`)
for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_swapInvariantSMKernel_diag (x : EuclideanSpace ℝ (Fin 2)) :
    ‖swapInvariantSMKernel x x‖ = 1 := by
  rw [swapInvariantSMKernel]
  exact norm_spectralMixtureKernelMatrix_diag_eq_one (by decide : 0 < 2)
    swapInvariantWeights_sum x

private theorem nontrivial_ofKernel_of_diag_apply_ne_zero {𝕜 V X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (K : Matrix X X (V →L[𝕜] V)) [Fact K.PosSemidef]
    {x : X} {v : V} (hdiag : K x x v ≠ 0) :
    Nontrivial (OfKernel K) := by
  refine ⟨⟨kerFun (OfKernel K) x v, 0, fun h ↦ hdiag ?_⟩⟩
  have hev := congrArg (fun f : OfKernel K ↦ f x) h
  simpa [kerFun_apply, OfKernel.kernel_ofKernel] using hev

/-- Positive witness: `RKHS.swapInvariantSMKernel` is invariant under coordinate permutations
`Equiv.Perm (Fin 2)` (including `Equiv.swap 0 1`), inducing a unitary representation on
`RKHS.OfKernel swapInvariantSMKernel` and uniform evaluation bound `‖h x‖ ≤ ‖h‖`. -/
theorem swapInvariantSMKernel_invariant_and_bounded :
    let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := permEuclidAction 2
    let _ : Fact swapInvariantSMKernel.PosSemidef := ⟨posSemidef_swapInvariantSMKernel⟩
    (∀ (g : Equiv.Perm (Fin 2)) (x y : EuclideanSpace ℝ (Fin 2)),
      swapInvariantSMKernel (g • x) (g • y) = swapInvariantSMKernel x y) ∧
    (∀ (h : OfKernel swapInvariantSMKernel) (x : EuclideanSpace ℝ (Fin 2)), ‖h x‖ ≤ ‖h‖) ∧
    Nontrivial (OfKernel swapInvariantSMKernel) := by
  extract_lets instMul instFact
  have hinv : ∀ (g : Equiv.Perm (Fin 2)) (x y : EuclideanSpace ℝ (Fin 2)),
      swapInvariantSMKernel (g • x) (g • y) = swapInvariantSMKernel x y := by
    intro g x y
    rw [swapInvariantSMKernel]
    exact spectralMixtureKernelMatrix_invariant_of_affineOrthogonal
      swapPermMatrix (fun _ ↦ 0) permEuclidAction_eq_toEuclideanLin
      swapPermMatrix_transpose_mul_self swapInvariantPrecision_conj swapInvariantFreq_mem g x y
  refine ⟨hinv, fun h x ↦ ?_, ?_⟩
  · have hC : ∀ z : EuclideanSpace ℝ (Fin 2),
        ‖kernel (OfKernel swapInvariantSMKernel) z z‖ ≤ 1 := fun z ↦ by
      rw [OfKernel.kernel_ofKernel]
      exact (norm_swapInvariantSMKernel_diag z).le
    have hle := norm_apply_le_of_kernel_norm_le hC h x
    simpa only [Real.sqrt_one, one_mul] using hle
  · refine @nontrivial_ofKernel_of_diag_apply_ne_zero
      ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) _ _ _ _
      swapInvariantSMKernel instFact 0 !₂[1, 0] fun h0 ↦ ?_
    have hdiag : swapInvariantSMKernel 0 0 !₂[1, 0] 0 = 1 := by
      rw [swapInvariantSMKernel, spectralMixtureKernelMatrix_diag_eq_id swapInvariantWeights_sum]
      rfl
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rw [hdiag] at h0'
    simp at h0'

/-- Negative sharpness witness: anisotropic spectral-mixture kernel on `EuclideanSpace ℝ (Fin 2)`
with precision matrix `diag(3, 1)` and frequency `(1, 0)` (not invariant under coordinate swap). -/
@[irreducible]
def asymmetricSMKernel :
    Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  spectralMixtureKernelMatrix 1 2 (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ ↦ Matrix.diagonal ![3, 1]) (fun _ _ ↦ !₂[1, 0])

/-- Negative witness part 1: `RKHS.asymmetricSMKernel` is positive semidefinite and normalized
(`K x x = 1`). -/
theorem posSemidef_asymmetricSMKernel : asymmetricSMKernel.PosSemidef := by
  rw [asymmetricSMKernel]
  refine spectralMixtureKernelMatrix_posSemidef (fun _ _ ↦ zero_le_one) fun _ _ ↦ ?_
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.diagonal (![3, 1] : Fin 2 → ℝ) *ᵥ x) =
      3 * x 0 ^ 2 + x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

private lemma asymmetricSMKernel_eval_0x :
    asymmetricSMKernel 0 !₂[1, 0] (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0 =
      Real.exp (-(3 / 2 : ℝ)) * Real.cos 1 := by
  rw [asymmetricSMKernel, spectralMixtureKernelMatrix_apply, diagEuclideanCLM_apply]
  simp only [spectralMixtureScalarKernel_apply, Fin.sum_univ_one, Fin.isValue, one_mul]
  have hq : ⟪(0 : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0],
      Matrix.toEuclideanLin (Matrix.diagonal (![3, 1] : Fin 2 → ℝ))
        ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0])⟫_ℝ = 3 := by
    rw [zero_sub, inner_toEuclideanLin]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hc : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) - !₂[1, 0]⟫_ℝ = -1 := by
    rw [zero_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  rw [hq, hc, Real.cos_neg]
  change Real.exp (-(1 / 2) * 3) * Real.cos 1 * 1 = Real.exp (-(3 / 2)) * Real.cos 1
  norm_num

private lemma asymmetricSMKernel_eval_swap_0x :
    let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := permEuclidAction 2
    asymmetricSMKernel (Equiv.swap (0 : Fin 2) 1 • 0)
      (Equiv.swap (0 : Fin 2) 1 • !₂[1, 0]) (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0 =
      Real.exp (-(1 / 2 : ℝ)) := by
  extract_lets instMul
  rw [asymmetricSMKernel, spectralMixtureKernelMatrix_apply, diagEuclideanCLM_apply]
  simp only [spectralMixtureScalarKernel_apply, Fin.sum_univ_one, Fin.isValue, one_mul]
  have hdiff : ((Equiv.swap (0 : Fin 2) 1 • (0 : EuclideanSpace ℝ (Fin 2))) -
      (Equiv.swap (0 : Fin 2) 1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))).ofLp = ![0, -1] := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      · dsimp only [HSMul.hSMul, SMul.smul, instMul, permEuclidAction]
        simp
  have hq : ⟪Equiv.swap (0 : Fin 2) 1 • (0 : EuclideanSpace ℝ (Fin 2)) -
        Equiv.swap (0 : Fin 2) 1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      Matrix.toEuclideanLin (Matrix.diagonal (![3, 1] : Fin 2 → ℝ))
        (Equiv.swap (0 : Fin 2) 1 • (0 : EuclideanSpace ℝ (Fin 2)) -
          Equiv.swap (0 : Fin 2) 1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))⟫_ℝ = 1 := by
    rw [inner_toEuclideanLin, hdiff]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hc : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      Equiv.swap (0 : Fin 2) 1 • (0 : EuclideanSpace ℝ (Fin 2)) -
        Equiv.swap (0 : Fin 2) 1 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hdiff]
    simp [dotProduct, Fin.sum_univ_two]
  rw [hq, hc, Real.cos_zero]
  change Real.exp (-(1 / 2) * 1) * 1 * 1 = Real.exp (-(1 / 2))
  norm_num

/-- Negative witness part 2: `RKHS.asymmetricSMKernel` fails invariance under coordinate swap
`Equiv.swap 0 1`. -/
theorem asymmetricSMKernel_not_invariant :
    let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := permEuclidAction 2
    ∃ (g : Equiv.Perm (Fin 2)) (x y : EuclideanSpace ℝ (Fin 2)),
      asymmetricSMKernel (g • x) (g • y) ≠ asymmetricSMKernel x y := by
  extract_lets instMul
  refine ⟨Equiv.swap 0 1, 0, !₂[1, 0], fun heq ↦ ?_⟩
  have hent := congrArg
    (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
      T (!₂[1] : EuclideanSpace ℝ (Fin 1)) 0) heq
  rw [asymmetricSMKernel_eval_swap_0x, asymmetricSMKernel_eval_0x] at hent
  have hlt1 : Real.exp (-(3 / 2 : ℝ)) * Real.cos 1 ≤ Real.exp (-(3 / 2 : ℝ)) :=
    mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one 1)
  have hlt2 : Real.exp (-(3 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Negative witness part 3: for `RKHS.asymmetricSMKernel`, no map `T` on
`RKHS.OfKernel asymmetricSMKernel` implementing pullback `(T h) z = h (g⁻¹ • z)` can be unitary
(or even norm-preserving). -/
theorem asymmetricSMKernel_not_unitary_pullback :
    let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := permEuclidAction 2
    let _ : Fact asymmetricSMKernel.PosSemidef := ⟨posSemidef_asymmetricSMKernel⟩
    ∃ g : Equiv.Perm (Fin 2), ¬ ∃ T : OfKernel asymmetricSMKernel → OfKernel asymmetricSMKernel,
      (∀ (h : OfKernel asymmetricSMKernel) (z : EuclideanSpace ℝ (Fin 2)), T h z = h (g⁻¹ • z)) ∧
      ∀ h : OfKernel asymmetricSMKernel, ‖T h‖ = ‖h‖ := by
  extract_lets instMul instFact
  let g : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨g, fun ⟨T, hT, hnorm⟩ ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hginv : g⁻¹ = g := Equiv.swap_inv 0 1
  let h : OfKernel asymmetricSMKernel :=
    kerFun (OfKernel asymmetricSMKernel) (g • x) e₀ +
      kerFun (OfKernel asymmetricSMKernel) (g • y) e₀
  let k' : OfKernel asymmetricSMKernel :=
    kerFun (OfKernel asymmetricSMKernel) x e₀ + kerFun (OfKernel asymmetricSMKernel) y e₀
  have hinner_eq : ⟪T h, k'⟫_ℝ = ‖h‖ ^ 2 := by
    calc ⟪T h, k'⟫_ℝ
      _ = ⟪T h, kerFun (OfKernel asymmetricSMKernel) x e₀⟫_ℝ +
            ⟪T h, kerFun (OfKernel asymmetricSMKernel) y e₀⟫_ℝ :=
          inner_add_right _ _ _
      _ = ⟪T h x, e₀⟫_ℝ + ⟪T h y, e₀⟫_ℝ := by
          rw [inner_kerFun, inner_kerFun]
      _ = ⟪h (g⁻¹ • x), e₀⟫_ℝ + ⟪h (g⁻¹ • y), e₀⟫_ℝ := by
          rw [hT h x, hT h y]
      _ = ⟪h (g • x), e₀⟫_ℝ + ⟪h (g • y), e₀⟫_ℝ := by
          rw [hginv]
      _ = ⟪h, kerFun (OfKernel asymmetricSMKernel) (g • x) e₀⟫_ℝ +
            ⟪h, kerFun (OfKernel asymmetricSMKernel) (g • y) e₀⟫_ℝ := by
          rw [← inner_kerFun (g • x) e₀ h, ← inner_kerFun (g • y) e₀ h]
      _ = ⟪h, h⟫_ℝ := (inner_add_right _ _ _).symm
      _ = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
  have hcs : ‖h‖ ^ 2 ≤ ‖h‖ * ‖k'‖ := by
    rw [← hinner_eq, ← hnorm h]
    exact real_inner_le_norm (T h) k'
  have hent_eval (u v : EuclideanSpace ℝ (Fin 2)) :
      ⟪kerFun (OfKernel asymmetricSMKernel) u e₀,
        kerFun (OfKernel asymmetricSMKernel) v e₀⟫_ℝ =
        asymmetricSMKernel v u e₀ 0 := by
    rw [← kernel_inner, OfKernel.kernel_ofKernel, PiLp.inner_apply, Fin.sum_univ_one]
    simp [e₀]
  have hdiag_one (z : EuclideanSpace ℝ (Fin 2)) :
      asymmetricSMKernel z z e₀ 0 = 1 := by
    have hd := congrArg
      (fun S : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦ S e₀ 0)
      (spectralMixtureKernelMatrix_diag_eq_id (p := 1) (d := 2) (A := fun _ ↦ 1)
        (γ := fun _ _ ↦ 1) (B := fun _ _ ↦ Matrix.diagonal ![3, 1])
        (ω := fun _ _ ↦ !₂[1, 0]) (fun _ ↦ by simp) z)
    simp [asymmetricSMKernel, e₀]
  have hh_sq : ‖h‖ ^ 2 = 2 + 2 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hent_eval, hent_eval, hent_eval, hdiag_one, hdiag_one, asymmetricSMKernel_eval_swap_0x]
    ring
  have hk_sq : ‖k'‖ ^ 2 = 2 + 2 * Real.exp (-(3 / 2 : ℝ)) * Real.cos 1 := by
    rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hent_eval, hent_eval, hent_eval, hdiag_one, hdiag_one, asymmetricSMKernel_eval_0x]
    ring
  have hle_sq : ‖h‖ ^ 2 ≤ ‖k'‖ ^ 2 := by
    have hpos : 0 < ‖h‖ := by
      by_contra h0
      have h0' : ‖h‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg h)
      rw [h0', zero_pow (by norm_num)] at hh_sq
      have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
      linarith
    have hhk : ‖h‖ ≤ ‖k'‖ := le_of_mul_le_mul_left (by simpa [sq] using hcs) hpos
    exact pow_le_pow_left₀ (norm_nonneg h) hhk 2
  rw [hh_sq, hk_sq] at hle_sq
  have hlt1 : Real.exp (-(3 / 2 : ℝ)) * Real.cos 1 ≤ Real.exp (-(3 / 2 : ℝ)) :=
    mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one 1)
  have hlt2 : Real.exp (-(3 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Witnesses

end RKHS
