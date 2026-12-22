module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Parametric Manifold Differential Calculus and Gauss–Newton Curvature Decomposition

First- and second-order Fréchet differential calculus for smooth parametric maps
`D : EuclideanSpace ℝ (Fin d) → V` into real normed and inner product spaces `V`, together with
composed objectives `paramLoss L D = L ∘ D`, proved under standard Lean axioms. Establishes
tangent generators, the induced parametric tangent subspace, Riesz-dual parameter gradients and
tangent-kernel orthogonality, the Gauss–Newton plus extrinsic curvature decomposition
`hessianMatrix (paramLoss L D) θ = gaussNewtonMatrix L D θ + curvatureMatrix L D θ` on the
canonical `Optimization.hessianMatrix`, positive semidefiniteness and Hilbert quadratic Gram
specialization of the Gauss–Newton matrix, directional maximal curvature, and both quantitative
and Peano little-$o$ first- and second-order Taylor remainder bounds.

## Main declarations

- **Tangent generators & tangent space**: `Optimization.tangentGen`,
  `Optimization.tangentGen_def`, `Optimization.tangentGen_apply`, `Optimization.tangentSpace`,
  `Optimization.tangentSpace_def`, `Optimization.fderiv_eq_sum_tangentGen`,
  `Optimization.fderiv_apply_mem_tangentSpace`, `Optimization.tangentGen_affine`.
- **Parameter loss & chain rule**: `Optimization.paramLoss`, `Optimization.paramLoss_def`,
  `Optimization.paramLoss_apply`, `Optimization.paramGrad`, `Optimization.paramGrad_def`,
  `Optimization.inner_paramGrad_eq`, `Optimization.paramGrad_apply`,
  `Optimization.dotProduct_paramGrad_eq_zero_of_sum_tangentGen_eq_zero`.
- **Second-order Fréchet Hessian & Gauss–Newton decomposition**:
  `Optimization.hessianOp`, `Optimization.hessianOp_def`, `Optimization.hessianOp_apply`,
  `Optimization.hessianOp_comp_apply`, `Optimization.gaussNewtonMatrix`,
  `Optimization.gaussNewtonMatrix_def`, `Optimization.gaussNewtonMatrix_apply`,
  `Optimization.curvatureMatrix`, `Optimization.curvatureMatrix_def`,
  `Optimization.curvatureMatrix_apply`, `Optimization.hessianMatrix_paramLoss_eq`,
  `Optimization.posSemidef_gaussNewtonMatrix`, `Optimization.hessianOp_affine`,
  `Optimization.curvatureMatrix_eq_zero_of_affine`,
  `Optimization.gaussNewtonMatrix_hilbert_half_norm_sq`.
- **Maximal curvature & Peano Taylor remainder bounds**:
  `Optimization.maximalCurvature`, `Optimization.maximalCurvature_def`,
  `Optimization.maximalCurvature_nonneg`, `Optimization.norm_hessianOp_self_le_maximalCurvature`,
  `Optimization.maximalCurvature_affine`, `Optimization.norm_fderiv_sub_add_hessianOp_le`,
  `Optimization.norm_fderiv_sub_step_le`, `Optimization.norm_sub_taylor2_le`,
  `Optimization.isLittleO_fderiv_sub_step`, `Optimization.isLittleO_sub_taylor2_div_step`.
- **Witnesses**: `Optimization.affine_manifold_witness`,
  `Optimization.curved_parabola_witness`.

## References

* Anthony Nouy, Agustín Somacal, *Natural gradient descent with momentum*, arXiv:2604.15554
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Matrix Topology

namespace Optimization

/-! ### Tangent Generators and Parametric Tangent Space -/

section TangentSpace

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `i`-th tangent generator `∂D(θ)/∂θᵢ` of a parametric map `D` at `θ`, obtained by
evaluating `fderiv ℝ D θ` on the `i`-th standard orthonormal basis vector of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def tangentGen (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : V :=
  fderiv ℝ D θ (EuclideanSpace.basisFun (Fin d) ℝ i)

/-- Unapplied definitional unfolding of `Optimization.tangentGen`. -/
theorem tangentGen_def (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    tangentGen D θ = fun i ↦ fderiv ℝ D θ (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- Pointwise evaluation of `Optimization.tangentGen` at coordinate `i`. -/
@[simp, grind =]
theorem tangentGen_apply (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tangentGen D θ i = fderiv ℝ D θ (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- The parametric tangent subspace at `θ`, defined as the `ℝ`-linear span of the tangent
generators `tangentGen D θ i` for `i : Fin d`. -/
noncomputable def tangentSpace (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (tangentGen D θ))

/-- Definitional unfolding of `Optimization.tangentSpace`. -/
theorem tangentSpace_def (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    tangentSpace D θ = Submodule.span ℝ (Set.range (tangentGen D θ)) := by rfl

/-- Expansion of `fderiv ℝ D θ c` in coordinates `c.ofLp i` along the tangent generators
`tangentGen D θ i` when `D` is differentiable at `θ`. -/
theorem fderiv_eq_sum_tangentGen {D : EuclideanSpace ℝ (Fin d) → V}
    {θ : EuclideanSpace ℝ (Fin d)} (hD : DifferentiableAt ℝ D θ)
    (c : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ D θ c = ∑ i : Fin d, c.ofLp i • tangentGen D θ i := by
  obtain ⟨f', hf'⟩ := hD
  have hc : c = ∑ i : Fin d, c.ofLp i • EuclideanSpace.basisFun (Fin d) ℝ i := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr c).symm
  rw [hf'.fderiv]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, tangentGen_apply, hf'.fderiv]

/-- The image `fderiv ℝ D θ c` of any parameter perturbation `c` lies in `tangentSpace D θ`
when `D` is differentiable at `θ`. -/
theorem fderiv_apply_mem_tangentSpace {D : EuclideanSpace ℝ (Fin d) → V}
    {θ : EuclideanSpace ℝ (Fin d)} (hD : DifferentiableAt ℝ D θ)
    (c : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ D θ c ∈ tangentSpace D θ := by
  rw [fderiv_eq_sum_tangentGen hD c, tangentSpace_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Tangent generators of an affine map `θ ↦ v₀ + A θ` equal the basis images
`A (EuclideanSpace.basisFun (Fin d) ℝ i)`. -/
theorem tangentGen_affine (v₀ : V) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] V)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tangentGen (fun θ ↦ v₀ + A θ) θ i = A (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [tangentGen_apply, (A.hasFDerivAt.const_add v₀).fderiv]

end TangentSpace

/-! ### Parameter Loss and Riesz-Dual Chain Rule -/

section ParameterLoss

/-- Parameter-space loss `θ ↦ L (D θ)` induced by a parametric map `D` and ambient objective
`L`. -/
def paramLoss {d : ℕ} {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L (D θ)

/-- Unapplied definitional unfolding of `Optimization.paramLoss` as `L ∘ D`. -/
theorem paramLoss_def {d : ℕ} {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V) :
    paramLoss L D = L ∘ D := by rfl

/-- Pointwise evaluation of `Optimization.paramLoss` at `θ`. -/
@[simp, grind =]
theorem paramLoss_apply {d : ℕ} {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    paramLoss L D θ = L (D θ) := by rfl

/-- Parameter-space gradient of `paramLoss L D` at `θ`, represented in `EuclideanSpace ℝ (Fin d)`
via the Riesz isomorphism `(InnerProductSpace.toDual ℝ _).symm`. -/
noncomputable def paramGrad {d : ℕ} {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (paramLoss L D) θ)

/-- Definitional unfolding of `Optimization.paramGrad`. -/
theorem paramGrad_def {d : ℕ} {V : Type*} (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    paramGrad L D θ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (paramLoss L D) θ) := by rfl

/-- Directional chain rule for the parameter gradient: `⟪paramGrad L D θ, c⟫_ℝ` equals the
directional derivative `fderiv ℝ L (D θ) (fderiv ℝ D θ c)`. -/
theorem inner_paramGrad_eq {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hL : DifferentiableAt ℝ L (D θ)) (hD : DifferentiableAt ℝ D θ)
    (c : EuclideanSpace ℝ (Fin d)) :
    ⟪paramGrad L D θ, c⟫_ℝ = fderiv ℝ L (D θ) (fderiv ℝ D θ c) := by
  rw [paramGrad_def, InnerProductSpace.toDual_symm_apply, paramLoss_def,
    fderiv_comp θ hL hD, ContinuousLinearMap.comp_apply]

/-- Coordinate chain rule for the parameter gradient: `(paramGrad L D θ).ofLp i` equals
`fderiv ℝ L (D θ) (tangentGen D θ i)`. -/
theorem paramGrad_apply {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hL : DifferentiableAt ℝ L (D θ)) (hD : DifferentiableAt ℝ D θ) (i : Fin d) :
    (paramGrad L D θ).ofLp i = fderiv ℝ L (D θ) (tangentGen D θ i) := by
  have hinner : (paramGrad L D θ).ofLp i =
      ⟪paramGrad L D θ, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ := by
    rw [real_inner_comm, ← (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply,
      EuclideanSpace.basisFun_repr]
  rw [hinner, inner_paramGrad_eq hL hD, tangentGen_apply]

/-- Any coefficient vector `c : Fin d → ℝ` in the synthesis kernel of `tangentGen D θ` is
orthogonal to the parameter gradient `(paramGrad L D θ).ofLp`. -/
theorem dotProduct_paramGrad_eq_zero_of_sum_tangentGen_eq_zero {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hL : DifferentiableAt ℝ L (D θ)) (hD : DifferentiableAt ℝ D θ) {c : Fin d → ℝ}
    (hsum : ∑ i : Fin d, c i • tangentGen D θ i = 0) :
    c ⬝ᵥ (paramGrad L D θ).ofLp = 0 := by
  have h1 : c ⬝ᵥ (paramGrad L D θ).ofLp =
      fderiv ℝ L (D θ) (∑ i : Fin d, c i • tangentGen D θ i) := by
    simp [dotProduct, paramGrad_apply hL hD, map_sum, map_smul]
  rw [h1, hsum, map_zero]

end ParameterLoss

/-! ### Second-Order Fréchet Hessian and Gauss–Newton Decomposition -/

section SecondOrderHessian

/-- Second-order Fréchet derivative operator `fderiv ℝ (fderiv ℝ f) x` as a continuous bilinear
map `E →L[ℝ] E →L[ℝ] F`. -/
noncomputable def hessianOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ f) x

/-- Definitional unfolding of `Optimization.hessianOp`. -/
theorem hessianOp_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    hessianOp f x = fderiv ℝ (fderiv ℝ f) x := by rfl

/-- Bilinear evaluation of `Optimization.hessianOp`. -/
theorem hessianOp_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x u v : E) :
    hessianOp f x u v = fderiv ℝ (fderiv ℝ f) x u v := by rfl

/-- Second-order chain rule: for $C^2$ maps `D` at `θ` and `L` at `D θ`, the bilinear Hessian
of `paramLoss L D` decomposes into the Gauss–Newton bilinear form plus the ambient differential
paired with the second derivative of `D`. -/
theorem hessianOp_comp_apply {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : ContDiffAt ℝ 2 D θ) (hL : ContDiffAt ℝ 2 L (D θ))
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    hessianOp (paramLoss L D) θ w₁ w₂ =
      hessianOp L (D θ) (fderiv ℝ D θ w₁) (fderiv ℝ D θ w₂) +
        fderiv ℝ L (D θ) (hessianOp D θ w₁ w₂) := by
  have hD_ev : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ D y :=
    (hD.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hL_ev : ∀ᶠ z in 𝓝 (D θ), DifferentiableAt ℝ L z :=
    (hL.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hLD_ev : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ L (D y) :=
    hD.continuousAt.tendsto.eventually hL_ev
  have heq : fderiv ℝ (paramLoss L D) =ᶠ[𝓝 θ]
      fun y ↦ (fderiv ℝ L (D y)).comp (fderiv ℝ D y) := by
    filter_upwards [hD_ev, hLD_ev] with y hyD hyL
    rw [paramLoss_def]
    exact fderiv_comp y hyL hyD
  have hdfL : DifferentiableAt ℝ (fderiv ℝ L) (D θ) :=
    (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdD : DifferentiableAt ℝ D θ := hD.differentiableAt (by norm_num)
  have hdfD : DifferentiableAt ℝ (fderiv ℝ D) θ :=
    (hD.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg₁ : HasFDerivAt (fun y ↦ fderiv ℝ L (D y))
      ((hessianOp L (D θ)).comp (fderiv ℝ D θ)) θ :=
    hdfL.hasFDerivAt.comp θ hdD.hasFDerivAt
  have hg₂ : HasFDerivAt (fderiv ℝ D) (hessianOp D θ) θ := hdfD.hasFDerivAt
  have hcomp := hg₁.clm_comp hg₂
  rw [hessianOp_def, heq.fderiv_eq, hcomp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

section Matrices

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Gauss–Newton matrix `G(θ)` of `paramLoss L D` at `θ`, with `(i, j)` entry
`hessianOp L (D θ) (tangentGen D θ i) (tangentGen D θ j)`. -/
noncomputable def gaussNewtonMatrix (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ hessianOp L (D θ) (tangentGen D θ i) (tangentGen D θ j)

/-- Definitional unfolding of `Optimization.gaussNewtonMatrix`. -/
theorem gaussNewtonMatrix_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonMatrix L D θ =
      Matrix.of fun i j ↦ hessianOp L (D θ) (tangentGen D θ i) (tangentGen D θ j) := by rfl

/-- Entrywise evaluation of `Optimization.gaussNewtonMatrix`. -/
@[simp, grind =]
theorem gaussNewtonMatrix_apply (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    gaussNewtonMatrix L D θ i j =
      hessianOp L (D θ) (tangentGen D θ i) (tangentGen D θ j) := by rfl

/-- Extrinsic curvature matrix `K(θ)` of `paramLoss L D` at `θ`, with `(i, j)` entry
`fderiv ℝ L (D θ) (hessianOp D θ eᵢ eⱼ)`. -/
noncomputable def curvatureMatrix (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ L (D θ)
      (hessianOp D θ (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ j))

/-- Definitional unfolding of `Optimization.curvatureMatrix`. -/
theorem curvatureMatrix_def (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    curvatureMatrix L D θ = Matrix.of fun i j ↦
      fderiv ℝ L (D θ)
        (hessianOp D θ (EuclideanSpace.basisFun (Fin d) ℝ i)
          (EuclideanSpace.basisFun (Fin d) ℝ j)) := by rfl

/-- Entrywise evaluation of `Optimization.curvatureMatrix`. -/
@[simp, grind =]
theorem curvatureMatrix_apply (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    curvatureMatrix L D θ i j =
      fderiv ℝ L (D θ)
        (hessianOp D θ (EuclideanSpace.basisFun (Fin d) ℝ i)
          (EuclideanSpace.basisFun (Fin d) ℝ j)) := by rfl

/-- Gauss–Newton Hessian decomposition `H_L(θ) = G(θ) + K(θ)` in canonical coordinates on
`Optimization.hessianMatrix` for $C^2$ maps `D` at `θ` and `L` at `D θ`. -/
theorem hessianMatrix_paramLoss_eq {L : V → ℝ} {D : EuclideanSpace ℝ (Fin d) → V}
    {θ : EuclideanSpace ℝ (Fin d)} (hD : ContDiffAt ℝ 2 D θ) (hL : ContDiffAt ℝ 2 L (D θ)) :
    hessianMatrix (paramLoss L D) θ = gaussNewtonMatrix L D θ + curvatureMatrix L D θ := by
  ext i j
  have hsingle : ∀ k : Fin d,
      EuclideanSpace.single k (1 : ℝ) = EuclideanSpace.basisFun (Fin d) ℝ k := by
    intro k; simp [EuclideanSpace.basisFun_apply]
  simp only [hessianMatrix_apply, hsingle, Matrix.add_apply, gaussNewtonMatrix_apply,
    curvatureMatrix_apply, tangentGen_apply, ← hessianOp_def]
  exact hessianOp_comp_apply hD hL _ _

/-- Positive semidefiniteness of the Gauss–Newton matrix `gaussNewtonMatrix L D θ` whenever
`hessianOp L (D θ)` is symmetric and positive semidefinite on `V`. -/
theorem posSemidef_gaussNewtonMatrix (L : V → ℝ) (D : EuclideanSpace ℝ (Fin d) → V)
    (θ : EuclideanSpace ℝ (Fin d))
    (hsymm : ∀ v₁ v₂ : V, hessianOp L (D θ) v₁ v₂ = hessianOp L (D θ) v₂ v₁)
    (hnonneg : ∀ v : V, 0 ≤ hessianOp L (D θ) v v) :
    (gaussNewtonMatrix L D θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, gaussNewtonMatrix_apply, hsymm]
  · let v : V := ∑ i : Fin d, x i • tangentGen D θ i
    have hv1 : hessianOp L (D θ) v v =
        ∑ i : Fin d, x i * hessianOp L (D θ) (tangentGen D θ i) v := by
      have h1 : hessianOp L (D θ) v =
          ∑ i : Fin d, x i • hessianOp L (D θ) (tangentGen D θ i) := by
        simp [v, map_sum, map_smul]
      simp [h1, smul_eq_mul]
    have hv2 : ∀ i : Fin d, hessianOp L (D θ) (tangentGen D θ i) v =
        ∑ j : Fin d, hessianOp L (D θ) (tangentGen D θ i) (tangentGen D θ j) * x j := by
      intro i
      simp [v, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hquad : star x ⬝ᵥ (gaussNewtonMatrix L D θ *ᵥ x) = hessianOp L (D θ) v v := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, gaussNewtonMatrix_apply, hv1, hv2]
    rw [hquad]
    exact hnonneg v

/-- The second-order Fréchet derivative of an affine map `θ ↦ v₀ + A θ` vanishes identically. -/
theorem hessianOp_affine (v₀ : V) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] V)
    (θ : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun θ ↦ v₀ + A θ) θ = 0 := by
  have hf : fderiv ℝ (fun θ ↦ v₀ + A θ) = fun _ ↦ A := by
    ext1 θ'
    exact (A.hasFDerivAt.const_add v₀).fderiv
  rw [hessianOp_def, hf]
  exact fderiv_const_apply A

/-- The extrinsic curvature matrix vanishes identically for any affine parameterization
`θ ↦ v₀ + A θ`. -/
theorem curvatureMatrix_eq_zero_of_affine (L : V → ℝ) (v₀ : V)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] V) (θ : EuclideanSpace ℝ (Fin d)) :
    curvatureMatrix L (fun θ ↦ v₀ + A θ) θ = 0 := by
  ext i j
  simp [curvatureMatrix_apply, hessianOp_affine]

end Matrices

/-- In a real Hilbert space `V`, the half-squared-distance loss `L(v) = (1 / 2) * ‖v - u‖ ^ 2`
is $C^2$, has Riesz-dual derivative `InnerProductSpace.toDual ℝ V (v - u)` and constant inner
product Hessian `hessianOp L v w₁ w₂ = ⟪w₁, w₂⟫_ℝ`, and its Gauss–Newton matrix coincides with
the tangent Gram matrix `Matrix.gram ℝ (tangentGen D θ)`. -/
theorem gaussNewtonMatrix_hilbert_half_norm_sq {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (u : V) (D : EuclideanSpace ℝ (Fin d) → V) (θ : EuclideanSpace ℝ (Fin d)) :
    let L : V → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2
    ContDiff ℝ 2 L ∧
      (∀ v : V, fderiv ℝ L v = InnerProductSpace.toDual ℝ V (v - u)) ∧
      (∀ v w₁ w₂ : V, hessianOp L v w₁ w₂ = ⟪w₁, w₂⟫_ℝ) ∧
      gaussNewtonMatrix L D θ = Matrix.gram ℝ (tangentGen D θ) := by
  intro L
  let toDualCLM : V →L[ℝ] StrongDual ℝ V :=
    (InnerProductSpace.toDual ℝ V).toLinearIsometry.toContinuousLinearMap
  have htoDual : ∀ z : V, toDualCLM z = InnerProductSpace.toDual ℝ V z := fun _ ↦ rfl
  have hL_cd : ContDiff ℝ 2 L :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hfL : ∀ v : V, HasFDerivAt L (toDualCLM (v - u)) v := fun v ↦ by
    have hsub : HasFDerivAt (fun x : V ↦ x - u) (ContinuousLinearMap.id ℝ V) v :=
      (hasFDerivAt_id v).sub_const u
    have hnsq := (hsub.norm_sq).const_mul (1 / 2 : ℝ)
    refine hnsq.congr_fderiv ?_
    ext w
    simp [htoDual]
  have hfderiv : ∀ v : V, fderiv ℝ L v = InnerProductSpace.toDual ℝ V (v - u) :=
    fun v ↦ (hfL v).fderiv
  have hhess : ∀ v w₁ w₂ : V, hessianOp L v w₁ w₂ = ⟪w₁, w₂⟫_ℝ := fun v w₁ w₂ ↦ by
    have hfeq : fderiv ℝ L = fun x : V ↦ toDualCLM (x - u) := funext fun x ↦ (hfL x).fderiv
    have hd2 : HasFDerivAt (fun x : V ↦ toDualCLM (x - u))
        (toDualCLM.comp (ContinuousLinearMap.id ℝ V)) v :=
      toDualCLM.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const u)
    rw [hessianOp_def, hfeq, hd2.fderiv, ContinuousLinearMap.comp_id, htoDual,
      InnerProductSpace.toDual_apply_apply]
  refine ⟨hL_cd, hfderiv, hhess, ?_⟩
  ext i j
  rw [gaussNewtonMatrix_apply, hhess, Matrix.gram_apply]

end SecondOrderHessian

/-! ### Maximal Curvature and Peano Taylor Remainder Bounds -/

section MaximalCurvatureAndTaylor

/-- Directional maximal curvature `sup_{‖q‖ = 1} ‖D²D(θ)[q, q]‖` of `D : ℝ^d → X` at `θ`
(defaulting to `0` when `d = 0` so the unit sphere is empty). -/
noncomputable def maximalCurvature {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : EuclideanSpace ℝ (Fin d) → X) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 ∧ r = ‖hessianOp D θ q q‖}

/-- Definitional unfolding of `Optimization.maximalCurvature`. -/
theorem maximalCurvature_def {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : EuclideanSpace ℝ (Fin d) → X) (θ : EuclideanSpace ℝ (Fin d)) :
    maximalCurvature D θ =
      sSup {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 ∧ r = ‖hessianOp D θ q q‖} := by rfl

private lemma bddAbove_curvatureSet {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : EuclideanSpace ℝ (Fin d) → X) (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 ∧ r = ‖hessianOp D θ q q‖} := by
  refine ⟨‖hessianOp D θ‖, ?_⟩
  rintro r ⟨q, hq, rfl⟩
  calc ‖hessianOp D θ q q‖
      ≤ ‖hessianOp D θ q‖ * ‖q‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖hessianOp D θ‖ * ‖q‖) * ‖q‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖hessianOp D θ‖ := by rw [hq, mul_one, mul_one]

/-- Maximal curvature is everywhere nonnegative. -/
theorem maximalCurvature_nonneg {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : EuclideanSpace ℝ (Fin d) → X) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ maximalCurvature D θ := by
  rw [maximalCurvature_def]
  apply Real.sSup_nonneg
  rintro r ⟨_, -, rfl⟩
  exact norm_nonneg _

/-- Quadratic directional curvature bound: `‖D²D(θ)[q, q]‖ ≤ maximalCurvature D θ * ‖q‖ ^ 2`
for every vector `q : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_hessianOp_self_le_maximalCurvature {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : EuclideanSpace ℝ (Fin d) → X) (θ q : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOp D θ q q‖ ≤ maximalCurvature D θ * ‖q‖ ^ 2 := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let u : EuclideanSpace ℝ (Fin d) := (‖q‖⁻¹) • q
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
        inv_mul_cancel₀ hq_pos.ne']
    have hmem : ‖hessianOp D θ u u‖ ∈
        {r : ℝ | ∃ q' : EuclideanSpace ℝ (Fin d), ‖q'‖ = 1 ∧ r = ‖hessianOp D θ q' q'‖} :=
      ⟨u, hu, rfl⟩
    have hle : ‖hessianOp D θ u u‖ ≤ maximalCurvature D θ :=
      le_csSup (bddAbove_curvatureSet D θ) hmem
    have hq_eq : q = ‖q‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hq_pos.ne']
    conv_lhs => rw [hq_eq]
    simp only [map_smul, smul_apply, norm_smul, Real.norm_of_nonneg hq_pos.le]
    calc ‖q‖ * (‖q‖ * ‖hessianOp D θ u u‖)
        = ‖hessianOp D θ u u‖ * ‖q‖ ^ 2 := by ring
      _ ≤ maximalCurvature D θ * ‖q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- An affine map `θ ↦ v₀ + A θ` has zero maximal curvature everywhere. -/
theorem maximalCurvature_affine {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v₀ : X) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] X) (θ : EuclideanSpace ℝ (Fin d)) :
    maximalCurvature (fun θ ↦ v₀ + A θ) θ = 0 := by
  apply le_antisymm _ (maximalCurvature_nonneg _ _)
  rw [maximalCurvature_def]
  apply Real.sSup_le
  · rintro r ⟨_, -, rfl⟩
    simp [hessianOp_affine]
  · exact le_rfl

/-- First-order Taylor remainder estimate for the Fréchet derivative `fderiv ℝ D` around `θ`:
when `fderiv ℝ D` is differentiable at `θ`, for any `ε > 0` there exists `η > 0` such that
`‖fderiv ℝ D (θ - δ) - fderiv ℝ D θ + hessianOp D θ δ‖ ≤ ε * ‖δ‖` whenever `‖δ‖ ≤ η`. -/
theorem norm_fderiv_sub_add_hessianOp_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : DifferentiableAt ℝ (fderiv ℝ D) θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ ≤ η →
      ‖fderiv ℝ D (θ - δ) - fderiv ℝ D θ + hessianOp D θ δ‖ ≤ ε * ‖δ‖ := by
  have hev : ∀ᶠ x in 𝓝 θ,
      ‖fderiv ℝ D x - fderiv ℝ D θ - hessianOp D θ (x - θ)‖ ≤ ε * ‖x - θ‖ :=
    Asymptotics.isLittleO_iff.mp hD.hasFDerivAt.isLittleO hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r / 2, half_pos hr_pos, fun δ hδ ↦ ?_⟩
  have hball : θ - δ ∈ Metric.ball θ r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have h := hr (θ - δ) hball
  rw [sub_sub_cancel_left, map_neg, sub_neg_eq_add, norm_neg] at h
  exact h

/-- Finite-difference Jacobian-vector product remainder bound along `δ = h • p` with `0 ≤ h` and
`h * ‖p‖ ≤ η`:
`‖(fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p) p‖ ≤ ε * (h * ‖p‖ ^ 2)`. -/
theorem norm_fderiv_sub_step_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : DifferentiableAt ℝ (fderiv ℝ D) θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (h : ℝ) (p : EuclideanSpace ℝ (Fin d)), 0 ≤ h → h * ‖p‖ ≤ η →
      ‖(fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p) p‖ ≤
        ε * (h * ‖p‖ ^ 2) := by
  obtain ⟨η, hη_pos, hη⟩ := norm_fderiv_sub_add_hessianOp_le hD hε
  refine ⟨η, hη_pos, fun h p hh hhp ↦ ?_⟩
  have hnorm : ‖h • p‖ ≤ η := by
    rw [norm_smul, Real.norm_of_nonneg hh]
    exact hhp
  have hstep := hη (h • p) hnorm
  rw [map_smul, norm_smul, Real.norm_of_nonneg hh] at hstep
  calc ‖(fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p) p‖
      ≤ ‖fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p‖ * ‖p‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * (h * ‖p‖)) * ‖p‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
    _ = ε * (h * ‖p‖ ^ 2) := by ring

/-- Second-order Taylor expansion remainder bound: when `D` is $C^2$ at `θ`, for every `ε > 0`
there exists `η > 0` such that for all `δ : EuclideanSpace ℝ (Fin d)` with `‖δ‖ ≤ η`,
`‖D (θ + δ) - D θ - fderiv ℝ D θ δ - (1 / 2 : ℝ) • hessianOp D θ δ δ‖ ≤ ε * ‖δ‖ ^ 2`. -/
theorem norm_sub_taylor2_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : ContDiffAt ℝ 2 D θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ ≤ η →
      ‖D (θ + δ) - D θ - fderiv ℝ D θ δ - (1 / 2 : ℝ) • hessianOp D θ δ δ‖ ≤
        ε * ‖δ‖ ^ 2 := by
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] V := hessianOp D θ
  have hB_symm : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), B w₁ w₂ = B w₂ w₁ :=
    hD.isSymmSndFDerivAt (by simp)
  let g : EuclideanSpace ℝ (Fin d) → V :=
    fun u ↦ D (θ + u) - D θ - fderiv ℝ D θ u - (1 / 2 : ℝ) • B u u
  have hg_fderiv : ∀ u : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ D (θ + u) →
      HasFDerivAt g (fderiv ℝ D (θ + u) - fderiv ℝ D θ - B u) u := fun u hu ↦ by
    have h1 : HasFDerivAt (fun x ↦ D (θ + x)) (fderiv ℝ D (θ + u)) u := by
      have hcomp := hu.hasFDerivAt.comp u ((hasFDerivAt_id u).const_add θ)
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have hquad : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) • B x x) (B u) u := by
      have hbilin : HasFDerivAt (fun x ↦ B x x)
          ((B u).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) + B.flip u) u :=
        B.hasFDerivAt.clm_apply (hasFDerivAt_id u)
      have hlin : (1 / 2 : ℝ) •
          ((B u).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
            B.flip u) = B u := by
        ext v
        simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
        rw [hB_symm v u, ← two_smul ℝ, smul_smul]
        norm_num
      have hsmul := hbilin.const_smul (1 / 2 : ℝ)
      rw [hlin] at hsmul
      exact hsmul
    exact (((h1.sub_const (D θ)).sub (fderiv ℝ D θ).hasFDerivAt).sub hquad)
  have hD_ev : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ D y :=
    (hD.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hdfD : DifferentiableAt ℝ (fderiv ℝ D) θ :=
    (hD.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev_deriv : ∀ᶠ y in 𝓝 θ,
      ‖fderiv ℝ D y - fderiv ℝ D θ - B (y - θ)‖ ≤ ε * ‖y - θ‖ :=
    Asymptotics.isLittleO_iff.mp hdfD.hasFDerivAt.isLittleO hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (hD_ev.and hev_deriv)
  refine ⟨r / 2, half_pos hr_pos, fun δ hδ ↦ ?_⟩
  have hdiff_on : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖δ‖,
      DifferentiableAt ℝ g u := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu
    have hball : θ + u ∈ Metric.ball θ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    exact (hg_fderiv u (hr (θ + u) hball).1).differentiableAt
  have hbound : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖δ‖,
      ‖fderiv ℝ g u‖ ≤ ε * ‖δ‖ := fun u hu ↦ by
    rw [mem_closedBall_zero_iff] at hu
    have hball : θ + u ∈ Metric.ball θ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    obtain ⟨huD, hu_est⟩ := hr (θ + u) hball
    rw [(hg_fderiv u huD).fderiv]
    rw [add_sub_cancel_left] at hu_est
    exact hu_est.trans (mul_le_mul_of_nonneg_left hu hε.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_on hbound
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖δ‖)
    (Metric.mem_closedBall_self (norm_nonneg δ))
    (mem_closedBall_zero_iff.mpr le_rfl)
  have hg0 : g 0 = 0 := by
    simp [g, B]
  rw [hg0, sub_zero, sub_zero] at hmvt
  calc ‖D (θ + δ) - D θ - fderiv ℝ D θ δ - (1 / 2 : ℝ) • hessianOp D θ δ δ‖
      = ‖g δ‖ := rfl
    _ ≤ (ε * ‖δ‖) * ‖δ‖ := hmvt
    _ = ε * ‖δ‖ ^ 2 := by ring

/-- Peano little-$o$ bound for the backward finite-difference Jacobian-vector product along `p`
as `h → 0⁺`: when `fderiv ℝ D` is differentiable at `θ`,
`‖(fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p) p‖ = o(h * ‖p‖ ^ 2)`. -/
theorem isLittleO_fderiv_sub_step {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : DifferentiableAt ℝ (fderiv ℝ D) θ) (p : EuclideanSpace ℝ (Fin d)) :
    (fun h : ℝ ↦ ‖(fderiv ℝ D (θ - h • p) - fderiv ℝ D θ + h • hessianOp D θ p) p‖) =o[
      nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h * ‖p‖ ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    simp only [smul_zero, sub_zero, map_zero, add_zero, norm_zero]
    exact Asymptotics.isLittleO_zero _ _
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η, hη_pos, hη⟩ := norm_fderiv_sub_step_le hD hc
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hη_pos hp_pos))] with h hh hh_lt
    have hh_pos : 0 < h := hh
    have hhp : h * ‖p‖ ≤ η := ((lt_div_iff₀ hp_pos).mp hh_lt).le
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hh_pos.le (sq_nonneg _))]
    exact hη h p hh_pos.le hhp

/-- Peano little-$o$ bound for the divided second-order Taylor remainder along `p` as `h → 0⁺`:
when `D` is $C^2$ at `θ`, the divided remainder
`‖D (θ + h • p) - D θ - h • fderiv ℝ D θ p - (h ^ 2 / 2) • hessianOp D θ p p‖ / h` is
`o(h * ‖p‖ ^ 2)`. -/
theorem isLittleO_sub_taylor2_div_step {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hD : ContDiffAt ℝ 2 D θ) (p : EuclideanSpace ℝ (Fin d)) :
    (fun h : ℝ ↦
      ‖D (θ + h • p) - D θ - h • fderiv ℝ D θ p - (h ^ 2 / 2 : ℝ) • hessianOp D θ p p‖ / h) =o[
      nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h * ‖p‖ ^ 2) := by
  by_cases hp : p = 0
  · subst hp
    simp only [smul_zero, add_zero, sub_self, map_zero, norm_zero, zero_div]
    exact Asymptotics.isLittleO_zero _ _
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η, hη_pos, hη⟩ := norm_sub_taylor2_le hD hc
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hη_pos hp_pos))] with h hh hh_lt
    have hh_pos : 0 < h := hh
    have hhp : ‖h • p‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      exact ((lt_div_iff₀ hp_pos).mp hh_lt).le
    have hstep := hη (h • p) hhp
    have hquad : (1 / 2 : ℝ) • hessianOp D θ (h • p) (h • p) =
        (h ^ 2 / 2 : ℝ) • hessianOp D θ p p := by
      simp only [map_smul, smul_apply, smul_smul]
      congr 1
      ring
    rw [map_smul, hquad, norm_smul, Real.norm_of_nonneg hh_pos.le] at hstep
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hh_pos.le),
      Real.norm_of_nonneg (mul_nonneg hh_pos.le (sq_nonneg _)), div_le_iff₀ hh_pos]
    calc ‖D (θ + h • p) - D θ - h • fderiv ℝ D θ p - (h ^ 2 / 2 : ℝ) • hessianOp D θ p p‖
        ≤ c * (h * ‖p‖) ^ 2 := hstep
      _ = c * (h * ‖p‖ ^ 2) * h := by ring

end MaximalCurvatureAndTaylor

/-! ### Non-Vacuity and Curvature Witnesses -/

section Witnesses

/-- Non-vacuity witness on an affine map `θ ↦ v₀ + id θ` in `EuclideanSpace ℝ (Fin 2)`:
its tangent generators recover the standard orthonormal basis while both its extrinsic curvature
matrix and maximal curvature vanish identically. -/
theorem affine_manifold_witness (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v₀ θ : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 2, tangentGen (fun x ↦ v₀ + ContinuousLinearMap.id ℝ _ x) θ i =
        EuclideanSpace.basisFun (Fin 2) ℝ i) ∧
      curvatureMatrix L (fun x ↦ v₀ + ContinuousLinearMap.id ℝ _ x) θ = 0 ∧
      maximalCurvature (fun x ↦ v₀ + ContinuousLinearMap.id ℝ _ x) θ = 0 := by
  refine ⟨fun i ↦ ?_, curvatureMatrix_eq_zero_of_affine L v₀ _ θ,
    maximalCurvature_affine v₀ _ θ⟩
  rw [tangentGen_affine]
  rfl

/-- Curved manifold witness on the parabola `D(θ) = (θ₀, θ₀²)` into `ℝ × ℝ` with shifted
quadratic ambient loss `L(v₁, v₂) = (1 / 2) (v₁² + (v₂ - 1)²)` at `θ = 0`:
establishes joint $C^2$ regularity, the nontrivial Gauss–Newton plus curvature decomposition
`H_L(0) = G(0) + K(0)` on `Optimization.hessianMatrix` with `G(0) = 1` positive semidefinite and
`K(0) = -2 ≠ 0`, and strictly positive maximal curvature `maximalCurvature D 0 = 2`. -/
theorem curved_parabola_witness :
    let D : EuclideanSpace ℝ (Fin 1) → ℝ × ℝ := fun θ ↦ (θ.ofLp 0, (θ.ofLp 0) ^ 2)
    let L : ℝ × ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * (v.1 ^ 2 + (v.2 - 1) ^ 2)
    ContDiffAt ℝ 2 D 0 ∧
      ContDiffAt ℝ 2 L (D 0) ∧
      hessianMatrix (paramLoss L D) 0 = gaussNewtonMatrix L D 0 + curvatureMatrix L D 0 ∧
      (gaussNewtonMatrix L D 0).PosSemidef ∧
      curvatureMatrix L D 0 0 0 = -2 ∧
      maximalCurvature D 0 = 2 := by
  intro D L
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hD_cd : ContDiff ℝ 2 D := π.contDiff.prodMk (π.contDiff.pow 2)
  have hL_cd : ContDiff ℝ 2 L :=
    contDiff_const.mul
      (ContDiff.add ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.pow 2)
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.sub contDiff_const).pow 2))
  have hD2 : ContDiffAt ℝ 2 D 0 := hD_cd.contDiffAt
  have hL2 : ContDiffAt ℝ 2 L (D 0) := hL_cd.contDiffAt
  have hfD : fderiv ℝ D = fun x ↦ π.prod ((2 * x.ofLp 0) • π) := by
    ext1 x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) π x := π.hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0) ^ 2)
        ((2 * x.ofLp 0) • π) x := by
      have hmul := h1.mul h1
      refine (hmul.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ sq (y.ofLp 0))).congr_fderiv ?_
      ext y
      simp [π, two_mul]
      ring
    exact (h1.prodMk h2).fderiv
  have hfL : ∀ v : ℝ × ℝ, HasFDerivAt L
      (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (v.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
    intro v
    have hf1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
        ((2 * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
      have hmul := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := v) |>.mul
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := v))
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ sq w.1)).congr_fderiv ?_
      ext; all_goals simp [two_mul]
    have hf2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2 - 1) ^ 2)
        ((2 * (v.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
      have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := v) |>.sub_const 1
      have hmul := hs.mul hs
      refine (hmul.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sq (w.2 - 1))).congr_fderiv ?_
      ext; all_goals simp [two_mul]
    have hsum := (hf1.add hf2).const_mul (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_
    ext; all_goals simp
  have hhessL : hessianOp L (D 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    have hfl : fderiv ℝ L = fun v : ℝ × ℝ ↦
        v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (v.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun v ↦ (hfL v).fderiv
    rw [hessianOp_def, hfl]
    have d1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) (D 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have d2 : HasFDerivAt (fun v : ℝ × ℝ ↦ (v.2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) (D 0) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const 1).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (d1.add d2).fderiv
  have hhessD : hessianOp D 0 =
      ((2 : ℝ) • π).smulRight ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).prod π) := by
    rw [hessianOp_def, hfD]
    let L2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      ((2 : ℝ) • π).smulRight π
    let Lprod : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 1)) ℝ (ℝ × ℝ)
        (ContinuousLinearMap.inr ℝ ℝ ℝ)).comp L2
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ π.prod ((2 * x.ofLp 0) • π)) =
        fun x ↦ π.prod 0 + Lprod x := by
      ext x y <;> simp [Lprod, L2, ContinuousLinearMap.smulRight_apply, π]
    rw [heq, ((Lprod.hasFDerivAt (x := 0)).const_add (π.prod 0)).fderiv]
    ext x y <;> simp [Lprod, L2, ContinuousLinearMap.smulRight_apply, π]
  refine ⟨hD2, hL2, hessianMatrix_paramLoss_eq hD2 hL2, ?_, ?_, ?_⟩
  · refine posSemidef_gaussNewtonMatrix L D 0 (fun v₁ v₂ ↦ ?_) (fun v ↦ ?_)
    · simp [hhessL, ContinuousLinearMap.smulRight_apply, mul_comm]
    · simp only [hhessL, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · rw [curvatureMatrix_apply, (hfL (D 0)).fderiv, hhessD]
    simp [D, π, ContinuousLinearMap.smulRight_apply]
  · have hq_norm : ∀ q : EuclideanSpace ℝ (Fin 1), ‖q‖ = |q.ofLp 0| := by
      intro q
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    apply le_antisymm
    · rw [maximalCurvature_def]
      apply Real.sSup_le
      · rintro r ⟨q, hq, rfl⟩
        rw [hq_norm] at hq
        have hq_sq : q.ofLp 0 ^ 2 = 1 := by
          rw [← sq_abs, hq, one_pow]
        rw [hhessD]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.prod_apply, zero_apply]
        have hπq : π q = q.ofLp 0 := rfl
        rw [hπq, norm_smul, Prod.norm_mk, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          two_smul, ← two_mul, abs_mul, abs_two, max_eq_right (abs_nonneg _)]
        exact le_of_eq <| by
          calc 2 * |q.ofLp 0| * |q.ofLp 0| = 2 * |q.ofLp 0| ^ 2 := by ring
            _ = 2 * (q.ofLp 0) ^ 2 := by rw [sq_abs]
            _ = 2 := by rw [hq_sq, mul_one]
      · norm_num
    · let e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
      have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
      have hle := norm_hessianOp_self_le_maximalCurvature D 0 e₀
      rw [he₀, one_pow, mul_one, hhessD] at hle
      simpa [e₀, π, ContinuousLinearMap.smulRight_apply] using hle

end Witnesses

end Optimization
