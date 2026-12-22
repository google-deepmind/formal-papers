module

public import PaperLib.Dynamics.Hamiltonian.CanonicalTransform
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gradient Symplectic Neural Networks (G-SympNets)

Reusable formalization (under standard Lean axioms) of Gradient Symplectic Neural Networks
(G-SympNets, Jin–Zhang–Zhu–Tang–Karniadakis 2020) over finite-dimensional Euclidean phase spaces
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` and general real inner product phase spaces
`E × E`, built on the coordinatewise multidimensional activation `NeuralNetwork.multidimAct` from
`PaperLib.NumericalAnalysis.NeuralNetwork.Defs` and its regularity from
`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`.

## Main declarations

- **Gradient activation modules**:
  `NeuralNetwork.gradModule`, `NeuralNetwork.gradModule_def`,
  `NeuralNetwork.gradModule_apply`, `NeuralNetwork.gradModule_apply_eq_sum`,
  `NeuralNetwork.continuous_gradModule`, `NeuralNetwork.contDiff_gradModule`,
  `NeuralNetwork.hasGradientAt_gradModule_potential`, `NeuralNetwork.hasFDerivAt_gradModule`,
  `NeuralNetwork.isSelfAdjoint_fderiv_gradModule`,
  `NeuralNetwork.inner_fderiv_gradModule_symm`, `NeuralNetwork.differentiableAt_gradModule`,
  `NeuralNetwork.differentiable_gradModule`.
- **Gradient shear maps on phase space**:
  `NeuralNetwork.sympUp`, `NeuralNetwork.sympLow`, `NeuralNetwork.sympUpInv`,
  `NeuralNetwork.sympLowInv`, `NeuralNetwork.sympUpInv_sympUp`, `NeuralNetwork.sympUp_sympUpInv`,
  `NeuralNetwork.sympLowInv_sympLow`, `NeuralNetwork.sympLow_sympLowInv`,
  `NeuralNetwork.sympUpEquiv`, `NeuralNetwork.sympLowEquiv`,
  `NeuralNetwork.sympUpHomeomorph`, `NeuralNetwork.sympLowHomeomorph`,
  `NeuralNetwork.contDiff_sympUp`, `NeuralNetwork.contDiff_sympLow`,
  `NeuralNetwork.contDiff_sympUpInv`, `NeuralNetwork.contDiff_sympLowInv`,
  `NeuralNetwork.isCanonicalMap_sympUp_iff`, `NeuralNetwork.isCanonicalMap_sympUp`,
  `NeuralNetwork.isCanonicalMap_sympLow_iff`, `NeuralNetwork.isCanonicalMap_sympLow`,
  `NeuralNetwork.isCanonicalMap_sympUpInv`, `NeuralNetwork.isCanonicalMap_sympLowInv`.
- **G-SympNet shear layers and compositions**:
  `NeuralNetwork.SympLayerKind`, `NeuralNetwork.GSympLayer`,
  `NeuralNetwork.GSympLayer.up`, `NeuralNetwork.GSympLayer.low`,
  `NeuralNetwork.GSympLayer.eval`, `NeuralNetwork.GSympLayer.evalInv`,
  `NeuralNetwork.GSympLayer.evalInv_eval`, `NeuralNetwork.GSympLayer.eval_evalInv`,
  `NeuralNetwork.GSympLayer.equiv`, `NeuralNetwork.GSympLayer.homeomorph`,
  `NeuralNetwork.GSympLayer.contDiff_eval`, `NeuralNetwork.GSympLayer.contDiff_evalInv`,
  `NeuralNetwork.GSympLayer.isCanonicalMap_eval`,
  `NeuralNetwork.GSympLayer.isCanonicalMap_evalInv`,
  `NeuralNetwork.GSympNet`, `NeuralNetwork.GSympNet.IsAlternating`,
  `NeuralNetwork.GSympNet.eval`, `NeuralNetwork.GSympNet.evalInv`,
  `NeuralNetwork.GSympNet.evalInv_eval`, `NeuralNetwork.GSympNet.eval_evalInv`,
  `NeuralNetwork.GSympNet.equiv`, `NeuralNetwork.GSympNet.homeomorph`,
  `NeuralNetwork.GSympNet.contDiff_eval`, `NeuralNetwork.GSympNet.contDiff_evalInv`,
  `NeuralNetwork.GSympNet.isCanonicalMap_eval`, `NeuralNetwork.GSympNet.isCanonicalMap_evalInv`,
  `NeuralNetwork.GSympNet.contDiff_eval_tanh`, `NeuralNetwork.GSympNet.contDiff_evalInv_tanh`,
  `NeuralNetwork.GSympNet.isCanonicalMap_tanh`,
  `NeuralNetwork.GSympNet.isCanonicalMap_evalInv_tanh`,
  `NeuralNetwork.GSympNet.isHamiltonianODECurveOn_comp_iff`.
- **Non-vacuity and sharpness witnesses**:
  `NeuralNetwork.exists_nontrivial_alternating_tanh_gSympNet`,
  `NeuralNetwork.not_isCanonicalMap_nonsymmetric_linear_shear`.

## References

* Tingwei Meng, Zhen Zhang, Jérôme Darbon, George Em Karniadakis, *SympOCnet: Solving Optimal
  Control Problems with Applications to High-Dimensional Multiagent Path Planning Problems*,
  arXiv:2201.05475 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open scoped InnerProductSpace Matrix

/-! ### Gradient Activation Modules -/

section GradientModule

private lemma ofLp_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((Matrix.toEuclideanLin A) x).ofLp = A.mulVec x.ofLp := rfl

private lemma hasFDerivAt_multidimAct {σ : ℝ → ℝ} {l : ℕ} {y : Fin l → ℝ}
    {σ' : Fin l → ℝ} (hσ : ∀ i, HasDerivAt σ (σ' i) (y i)) :
    HasFDerivAt (multidimAct σ (d := l))
      (ContinuousLinearMap.pi fun i : Fin l ↦
        σ' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i) y :=
  hasFDerivAt_pi.mpr fun i ↦
    (hσ i).comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).hasFDerivAt

/-- Gradient activation module `\hat{\sigma}_{K, a, b}(x) = K^\top (a \odot \sigma(K x + b))`
on `EuclideanSpace ℝ (Fin n)` with hidden width `l`, weight matrix `K`, scaling vector `a`, and
bias vector `b`. -/
def gradModule (σ : ℝ → ℝ) {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (a b : Fin l → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Kᵀ.mulVec (fun i ↦ a i * σ ((K.mulVec x.ofLp) i + b i)))

lemma gradModule_def (σ : ℝ → ℝ) {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (a b : Fin l → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradModule σ K a b x =
      WithLp.toLp 2 (Kᵀ.mulVec (fun i ↦ a i * σ ((K.mulVec x.ofLp) i + b i))) := by rfl

@[simp, grind =] lemma gradModule_apply (σ : ℝ → ℝ) {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (a b : Fin l → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradModule σ K a b x j =
      Kᵀ.mulVec (fun i ↦ a i * σ ((K.mulVec x.ofLp) i + b i)) j := by rfl

lemma gradModule_apply_eq_sum (σ : ℝ → ℝ) {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (a b : Fin l → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradModule σ K a b x j = ∑ i : Fin l, K i j * (a i * σ ((K.mulVec x.ofLp) i + b i)) := by
  simp [gradModule_apply, Matrix.mulVec, dotProduct]

private lemma gradModule_eq_comp (σ : ℝ → ℝ) {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ)
    (a b : Fin l → ℝ) :
    gradModule σ K a b =
      fun x ↦ (Matrix.toEuclideanLin Kᵀ).toContinuousLinearMap
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).symm
            (multidimAct σ
              ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ))
                ((Matrix.toEuclideanLin K).toContinuousLinearMap x) + b)))) := by
  ext x j
  simp only [gradModule_apply, LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin,
    Matrix.ofLp_toEuclideanCLM, PiLp.coe_continuousLinearEquiv,
    PiLp.coe_symm_continuousLinearEquiv]
  refine congrArg (fun w : Fin l → ℝ ↦ (Kᵀ.mulVec w) j) (funext fun i ↦ ?_)
  simp [Matrix.mulVec_diagonal]

/-- If `σ : ℝ → ℝ` is continuous, then `gradModule σ K a b` is continuous. -/
theorem continuous_gradModule {σ : ℝ → ℝ} (hσ : Continuous σ) {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    Continuous (gradModule σ K a b) := by
  rw [gradModule_eq_comp]
  exact (Matrix.toEuclideanLin Kᵀ).toContinuousLinearMap.continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)).continuous.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).symm.continuous.comp
        ((continuous_multidimAct hσ).comp
          (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).continuous.comp
            (Matrix.toEuclideanLin K).toContinuousLinearMap.continuous).add continuous_const))))

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `gradModule σ K a b` is `ContDiff ℝ k`. -/
theorem contDiff_gradModule {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    ContDiff ℝ k (gradModule σ K a b) := by
  rw [gradModule_eq_comp]
  exact (Matrix.toEuclideanLin Kᵀ).toContinuousLinearMap.contDiff.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).symm.contDiff.comp
        ((contDiff_multidimAct hσ).comp
          (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).contDiff.comp
            (Matrix.toEuclideanLin K).toContinuousLinearMap.contDiff).add contDiff_const))))

/-- If `F : ℝ → ℝ` is an antiderivative of `σ` at each affine pre-activation `(K x)_i + b_i`,
then `gradModule σ K a b x` is the Euclidean gradient of the scalar potential
`x ↦ ∑ i, a i * F ((K x)_i + b_i)`. -/
theorem hasGradientAt_gradModule_potential {F σ : ℝ → ℝ} {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i : Fin l,
      HasDerivAt F (σ ((K.mulVec x.ofLp) i + b i)) ((K.mulVec x.ofLp) i + b i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin l, a i * F ((K.mulVec y.ofLp) i + b i)) (gradModule σ K a b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let LK : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (Matrix.toEuclideanLin K).toContinuousLinearMap
  have hterm : ∀ i : Fin l,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ a i * F ((K.mulVec y.ofLp) i + b i))
        ((a i * σ ((K.mulVec x.ofLp) i + b i)) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ↦ ℝ) i).comp LK)) x := fun i ↦ by
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (K.mulVec y.ofLp) i + b i)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ↦ ℝ) i).comp LK) x :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ↦ ℝ) i).comp LK).hasFDerivAt.add_const (b i)
    rw [mul_smul]
    exact ((hF i).comp_hasFDerivAt x haff).const_mul (a i)
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin l, a i * F ((K.mulVec y.ofLp) i + b i))
      (∑ i : Fin l, (a i * σ ((K.mulVec x.ofLp) i + b i)) •
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ↦ ℝ) i).comp LK)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have heq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradModule σ K a b x) =
        ∑ i : Fin l, (a i * σ ((K.mulVec x.ofLp) i + b i)) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ↦ ℝ) i).comp LK) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, gradModule_apply_eq_sum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul, LK,
      LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact hsum

/-- Fréchet derivative of `gradModule σ K a b`: if `σ` has derivative `σ'` at every affine
pre-activation `(K x)_i + b_i`, then `gradModule σ K a b` has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (Kᵀ * Matrix.diagonal (fun i ↦ a i * σ' ((K x)_i + b_i)) * K)`
at `x`. -/
theorem hasFDerivAt_gradModule {σ σ' : ℝ → ℝ} {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ i : Fin l,
      HasDerivAt σ (σ' ((K.mulVec x.ofLp) i + b i)) ((K.mulVec x.ofLp) i + b i)) :
    HasFDerivAt (gradModule σ K a b)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Kᵀ * Matrix.diagonal (fun i ↦ a i * σ' ((K.mulVec x.ofLp) i + b i)) * K)) x := by
  let E2Pi := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)
  let LK : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (Matrix.toEuclideanLin K).toContinuousLinearMap
  let LKT : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Kᵀ).toContinuousLinearMap
  let La : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)
  let Dσ'Pi : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin l ↦
      σ' ((K.mulVec x.ofLp) i + b i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ E2Pi (LK y) + b)
      (E2Pi.toContinuousLinearMap.comp LK) x :=
    (E2Pi.toContinuousLinearMap.comp LK).hasFDerivAt.add_const b
  have hact : HasFDerivAt (multidimAct σ (d := l)) Dσ'Pi (E2Pi (LK x) + b) :=
    hasFDerivAt_multidimAct fun i ↦ by
      simpa [E2Pi, LK, PiLp.coe_continuousLinearEquiv, ofLp_toEuclideanLin] using hσ i
  have hcomp1 := E2Pi.symm.toContinuousLinearMap.hasFDerivAt.comp x (hact.comp x haff)
  have hcomp := LKT.hasFDerivAt.comp x (La.hasFDerivAt.comp x hcomp1)
  have heq :
      LKT.comp (La.comp (E2Pi.symm.toContinuousLinearMap.comp
        (Dσ'Pi.comp (E2Pi.toContinuousLinearMap.comp LK)))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Kᵀ * Matrix.diagonal (fun i ↦ a i * σ' ((K.mulVec x.ofLp) i + b i)) * K) := by
    ext v j
    simp only [ContinuousLinearMap.comp_apply, Matrix.ofLp_toEuclideanCLM, LKT, La, Dσ'Pi, E2Pi,
      LK, LinearMap.coe_toContinuousLinearMap', ofLp_toEuclideanLin,
      ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
      PiLp.coe_continuousLinearEquiv, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc]
    simp only [← Matrix.mulVec_mulVec]
    refine congrArg (fun w : Fin l → ℝ ↦ (Kᵀ.mulVec w) j) (funext fun i ↦ ?_)
    simp [Matrix.mulVec_diagonal, mul_assoc]
  rw [gradModule_eq_comp, ← heq]
  exact hcomp

/-- The Fréchet derivative of `gradModule σ K a b` at `x` is a self-adjoint operator whenever `σ`
is differentiable at every affine pre-activation `(K x)_i + b_i`. -/
theorem isSelfAdjoint_fderiv_gradModule {σ : ℝ → ℝ} {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ i : Fin l, DifferentiableAt ℝ σ ((K.mulVec x.ofLp) i + b i)) :
    IsSelfAdjoint (fderiv ℝ (gradModule σ K a b) x) := by
  let D : Matrix (Fin l) (Fin l) ℝ :=
    Matrix.diagonal fun i ↦ a i * deriv σ ((K.mulVec x.ofLp) i + b i)
  have hfderiv : fderiv ℝ (gradModule σ K a b) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Kᵀ * D * K) :=
    (hasFDerivAt_gradModule K a b (σ' := deriv σ) fun i ↦ (hσ i).hasDerivAt).fderiv
  have hsymm : IsSelfAdjoint (Kᵀ * D * K) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hfderiv]
  exact hsymm.map (Matrix.toEuclideanCLM (𝕜 := ℝ))

/-- Symmetry of the Fréchet derivative of `gradModule σ K a b` with respect to the Euclidean inner
product whenever `σ` is differentiable at every affine pre-activation `(K x)_i + b_i`. -/
theorem inner_fderiv_gradModule_symm {σ : ℝ → ℝ} {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ i : Fin l, DifferentiableAt ℝ σ ((K.mulVec x.ofLp) i + b i))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradModule σ K a b) x u, v⟫_ℝ = ⟪u, fderiv ℝ (gradModule σ K a b) x v⟫_ℝ := by
  have hsa : (fderiv ℝ (gradModule σ K a b) x).adjoint = fderiv ℝ (gradModule σ K a b) x :=
    isSelfAdjoint_fderiv_gradModule K a b hσ
  rw [← ContinuousLinearMap.adjoint_inner_right, hsa]

/-- If `σ` is differentiable at every affine pre-activation `(K x)_i + b_i`, then
`gradModule σ K a b` is differentiable at `x`. -/
theorem differentiableAt_gradModule {σ : ℝ → ℝ} {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ i : Fin l, DifferentiableAt ℝ σ ((K.mulVec x.ofLp) i + b i)) :
    DifferentiableAt ℝ (gradModule σ K a b) x :=
  (hasFDerivAt_gradModule K a b (σ' := deriv σ) fun i ↦ (hσ i).hasDerivAt).differentiableAt

/-- If `σ : ℝ → ℝ` is differentiable everywhere, then `gradModule σ K a b` is differentiable
everywhere. -/
theorem differentiable_gradModule {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {n l : ℕ}
    (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    Differentiable ℝ (gradModule σ K a b) :=
  fun _ ↦ differentiableAt_gradModule K a b fun _ ↦ hσ _

end GradientModule

/-! ### Gradient Shear Maps on Phase Space -/

section ShearAlgebra

variable {E : Type*} [AddCommGroup E]

/-- Upper symplectic shear `(x, p) ↦ (x, p + g x)` on `E × E`. -/
def sympUp (g : E → E) (z : E × E) : E × E := (z.1, z.2 + g z.1)

lemma sympUp_def (g : E → E) (z : E × E) : sympUp g z = (z.1, z.2 + g z.1) := by rfl

@[simp, grind =] lemma sympUp_fst (g : E → E) (z : E × E) : (sympUp g z).1 = z.1 := by rfl

@[simp, grind =] lemma sympUp_snd (g : E → E) (z : E × E) : (sympUp g z).2 = z.2 + g z.1 := by rfl

@[simp, grind =] lemma sympUp_apply (g : E → E) (x p : E) :
    sympUp g (x, p) = (x, p + g x) := by rfl

/-- Exact inverse of `NeuralNetwork.sympUp`, mapping `(x, p) ↦ (x, p - g x)`. -/
def sympUpInv (g : E → E) (z : E × E) : E × E := (z.1, z.2 - g z.1)

lemma sympUpInv_def (g : E → E) (z : E × E) : sympUpInv g z = (z.1, z.2 - g z.1) := by rfl

@[simp, grind =] lemma sympUpInv_fst (g : E → E) (z : E × E) : (sympUpInv g z).1 = z.1 := by rfl

@[simp, grind =] lemma sympUpInv_snd (g : E → E) (z : E × E) :
    (sympUpInv g z).2 = z.2 - g z.1 := by rfl

@[simp, grind =] lemma sympUpInv_apply (g : E → E) (x p : E) :
    sympUpInv g (x, p) = (x, p - g x) := by rfl

/-- Lower symplectic shear `(x, p) ↦ (g p + x, p)` on `E × E`. -/
def sympLow (g : E → E) (z : E × E) : E × E := (g z.2 + z.1, z.2)

lemma sympLow_def (g : E → E) (z : E × E) : sympLow g z = (g z.2 + z.1, z.2) := by rfl

@[simp, grind =] lemma sympLow_fst (g : E → E) (z : E × E) :
    (sympLow g z).1 = g z.2 + z.1 := by rfl

@[simp, grind =] lemma sympLow_snd (g : E → E) (z : E × E) : (sympLow g z).2 = z.2 := by rfl

@[simp, grind =] lemma sympLow_apply (g : E → E) (x p : E) :
    sympLow g (x, p) = (g p + x, p) := by rfl

/-- Exact inverse of `NeuralNetwork.sympLow`, mapping `(x, p) ↦ (x - g p, p)`. -/
def sympLowInv (g : E → E) (z : E × E) : E × E := (z.1 - g z.2, z.2)

lemma sympLowInv_def (g : E → E) (z : E × E) : sympLowInv g z = (z.1 - g z.2, z.2) := by rfl

@[simp, grind =] lemma sympLowInv_fst (g : E → E) (z : E × E) :
    (sympLowInv g z).1 = z.1 - g z.2 := by rfl

@[simp, grind =] lemma sympLowInv_snd (g : E → E) (z : E × E) :
    (sympLowInv g z).2 = z.2 := by rfl

@[simp, grind =] lemma sympLowInv_apply (g : E → E) (x p : E) :
    sympLowInv g (x, p) = (x - g p, p) := by rfl

lemma sympUpInv_eq_sympUp_neg (g : E → E) : sympUpInv g = sympUp (fun x ↦ -g x) := by
  ext z <;> simp [sub_eq_add_neg]

lemma sympLowInv_eq_sympLow_neg (g : E → E) : sympLowInv g = sympLow (fun p ↦ -g p) := by
  ext z <;> simp [neg_add_eq_sub]

/-- Left inverse identity `sympUpInv g (sympUp g z) = z`. -/
@[simp, grind =] theorem sympUpInv_sympUp (g : E → E) (z : E × E) :
    sympUpInv g (sympUp g z) = z := by ext <;> simp

/-- Right inverse identity `sympUp g (sympUpInv g z) = z`. -/
@[simp, grind =] theorem sympUp_sympUpInv (g : E → E) (z : E × E) :
    sympUp g (sympUpInv g z) = z := by ext <;> simp

/-- Left inverse identity `sympLowInv g (sympLow g z) = z`. -/
@[simp, grind =] theorem sympLowInv_sympLow (g : E → E) (z : E × E) :
    sympLowInv g (sympLow g z) = z := by ext <;> simp

/-- Right inverse identity `sympLow g (sympLowInv g z) = z`. -/
@[simp, grind =] theorem sympLow_sympLowInv (g : E → E) (z : E × E) :
    sympLow g (sympLowInv g z) = z := by ext <;> simp

/-- Bijective equivalence on `E × E` given by `sympUp g` and `sympUpInv g`. -/
def sympUpEquiv (g : E → E) : (E × E) ≃ (E × E) where
  toFun := sympUp g
  invFun := sympUpInv g
  left_inv := sympUpInv_sympUp g
  right_inv := sympUp_sympUpInv g

lemma sympUpEquiv_def (g : E → E) :
    sympUpEquiv g = ⟨sympUp g, sympUpInv g, sympUpInv_sympUp g, sympUp_sympUpInv g⟩ := by rfl

@[simp, grind =] lemma sympUpEquiv_apply (g : E → E) (z : E × E) :
    sympUpEquiv g z = sympUp g z := by rfl

@[simp, grind =] lemma sympUpEquiv_symm_apply (g : E → E) (z : E × E) :
    (sympUpEquiv g).symm z = sympUpInv g z := by rfl

/-- Bijective equivalence on `E × E` given by `sympLow g` and `sympLowInv g`. -/
def sympLowEquiv (g : E → E) : (E × E) ≃ (E × E) where
  toFun := sympLow g
  invFun := sympLowInv g
  left_inv := sympLowInv_sympLow g
  right_inv := sympLow_sympLowInv g

lemma sympLowEquiv_def (g : E → E) :
    sympLowEquiv g =
      ⟨sympLow g, sympLowInv g, sympLowInv_sympLow g, sympLow_sympLowInv g⟩ := by rfl

@[simp, grind =] lemma sympLowEquiv_apply (g : E → E) (z : E × E) :
    sympLowEquiv g z = sympLow g z := by rfl

@[simp, grind =] lemma sympLowEquiv_symm_apply (g : E → E) (z : E × E) :
    (sympLowEquiv g).symm z = sympLowInv g z := by rfl

end ShearAlgebra

section ShearTopology

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Continuity of `sympUp g` when `g` is continuous. -/
theorem continuous_sympUp {g : E → E} (hg : Continuous g) : Continuous (sympUp g) :=
  continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

/-- Continuity of `sympUpInv g` when `g` is continuous. -/
theorem continuous_sympUpInv {g : E → E} (hg : Continuous g) : Continuous (sympUpInv g) :=
  continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

/-- Continuity of `sympLow g` when `g` is continuous. -/
theorem continuous_sympLow {g : E → E} (hg : Continuous g) : Continuous (sympLow g) :=
  ((hg.comp continuous_snd).add continuous_fst).prodMk continuous_snd

/-- Continuity of `sympLowInv g` when `g` is continuous. -/
theorem continuous_sympLowInv {g : E → E} (hg : Continuous g) : Continuous (sympLowInv g) :=
  (continuous_fst.sub (hg.comp continuous_snd)).prodMk continuous_snd

/-- Global homeomorphism on `E × E` given by `sympUp g` when `g` is continuous. -/
def sympUpHomeomorph {g : E → E} (hg : Continuous g) : (E × E) ≃ₜ (E × E) where
  toEquiv := sympUpEquiv g
  continuous_toFun := continuous_sympUp hg
  continuous_invFun := continuous_sympUpInv hg

lemma sympUpHomeomorph_toEquiv {g : E → E} (hg : Continuous g) :
    (sympUpHomeomorph hg).toEquiv = sympUpEquiv g := by rfl

@[simp, grind =] lemma sympUpHomeomorph_apply {g : E → E} (hg : Continuous g) (z : E × E) :
    sympUpHomeomorph hg z = sympUp g z := by rfl

@[simp, grind =] lemma sympUpHomeomorph_symm_apply {g : E → E} (hg : Continuous g) (z : E × E) :
    (sympUpHomeomorph hg).symm z = sympUpInv g z := by rfl

/-- Global homeomorphism on `E × E` given by `sympLow g` when `g` is continuous. -/
def sympLowHomeomorph {g : E → E} (hg : Continuous g) : (E × E) ≃ₜ (E × E) where
  toEquiv := sympLowEquiv g
  continuous_toFun := continuous_sympLow hg
  continuous_invFun := continuous_sympLowInv hg

lemma sympLowHomeomorph_toEquiv {g : E → E} (hg : Continuous g) :
    (sympLowHomeomorph hg).toEquiv = sympLowEquiv g := by rfl

@[simp, grind =] lemma sympLowHomeomorph_apply {g : E → E} (hg : Continuous g) (z : E × E) :
    sympLowHomeomorph hg z = sympLow g z := by rfl

@[simp, grind =] lemma sympLowHomeomorph_symm_apply {g : E → E} (hg : Continuous g) (z : E × E) :
    (sympLowHomeomorph hg).symm z = sympLowInv g z := by rfl

end ShearTopology

section ShearSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → E` is `ContDiff ℝ k`, then `sympUp g` is `ContDiff ℝ k`. -/
theorem contDiff_sympUp {k : WithTop ℕ∞} {g : E → E} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (sympUp g) :=
  contDiff_fst.prodMk (contDiff_snd.add (hg.comp contDiff_fst))

/-- If `g : E → E` is `ContDiff ℝ k`, then `sympUpInv g` is `ContDiff ℝ k`. -/
theorem contDiff_sympUpInv {k : WithTop ℕ∞} {g : E → E} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (sympUpInv g) :=
  contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))

/-- If `g : E → E` is `ContDiff ℝ k`, then `sympLow g` is `ContDiff ℝ k`. -/
theorem contDiff_sympLow {k : WithTop ℕ∞} {g : E → E} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (sympLow g) :=
  ((hg.comp contDiff_snd).add contDiff_fst).prodMk contDiff_snd

/-- If `g : E → E` is `ContDiff ℝ k`, then `sympLowInv g` is `ContDiff ℝ k`. -/
theorem contDiff_sympLowInv {k : WithTop ℕ∞} {g : E → E} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (sympLowInv g) :=
  (contDiff_fst.sub (hg.comp contDiff_snd)).prodMk contDiff_snd

/-- Fréchet derivative of `sympUp g` at `z` whenever `g` has Fréchet derivative `g'` at `z.1`. -/
theorem hasFDerivAt_sympUp {g : E → E} {g' : E →L[ℝ] E} {z : E × E}
    (hg : HasFDerivAt g g' z.1) :
    HasFDerivAt (sympUp g)
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E + g'.comp (ContinuousLinearMap.fst ℝ E E))) z :=
  (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ)).add (hg.comp z (hasFDerivAt_fst (𝕜 := ℝ))))

/-- Fréchet derivative of `sympLow g` at `z` whenever `g` has Fréchet derivative `g'` at `z.2`. -/
theorem hasFDerivAt_sympLow {g : E → E} {g' : E →L[ℝ] E} {z : E × E}
    (hg : HasFDerivAt g g' z.2) :
    HasFDerivAt (sympLow g)
      ((g'.comp (ContinuousLinearMap.snd ℝ E E) + ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E)) z :=
  ((hg.comp z (hasFDerivAt_snd (𝕜 := ℝ))).add (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ))

end ShearSmooth

section ShearSymplectic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Characterization of symplectic upper shears**: a differentiable upper shear `sympUp g` is
globally symplectic on `E × E` iff `fderiv ℝ g x` is symmetric with respect to the inner product at
every `x : E`. -/
theorem isCanonicalMap_sympUp_iff {g : E → E} (hg : Differentiable ℝ g) :
    Dynamics.IsCanonicalMap (sympUp g) ↔
      ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ := by
  have hdiff : Differentiable ℝ (sympUp g) :=
    fun z ↦ (hasFDerivAt_sympUp (hg z.1).hasFDerivAt).differentiableAt
  have hfderiv : ∀ z : E × E, fderiv ℝ (sympUp g) z =
      (ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E +
          (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ E E)) :=
    fun z ↦ (hasFDerivAt_sympUp (hg z.1).hasFDerivAt).fderiv
  rw [Dynamics.isCanonicalMap_iff]
  constructor
  · intro ⟨_, hsymp⟩ x u v
    have hform := hsymp (x, 0) (u, 0) (v, 0)
    rw [hfderiv (x, 0)] at hform
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_add,
      TauCeti.stdSymplecticForm_apply, inner_zero_right, inner_zero_left, sub_zero] at hform
    linarith
  · intro hsymm
    refine ⟨hdiff, fun z u v ↦ ?_⟩
    rw [hfderiv z]
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply,
      inner_add_right, inner_add_left]
    rw [hsymm z.1 u.1 v.1]
    ring

/-- An upper shear `sympUp g` is globally symplectic whenever `g` is differentiable with symmetric
Fréchet derivative at every point. -/
theorem isCanonicalMap_sympUp {g : E → E} (hg : Differentiable ℝ g)
    (hsymm : ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ) :
    Dynamics.IsCanonicalMap (sympUp g) :=
  (isCanonicalMap_sympUp_iff hg).mpr hsymm

/-- **Characterization of symplectic lower shears**: a differentiable lower shear `sympLow g` is
globally symplectic on `E × E` iff `fderiv ℝ g x` is symmetric with respect to the inner product at
every `x : E`. -/
theorem isCanonicalMap_sympLow_iff {g : E → E} (hg : Differentiable ℝ g) :
    Dynamics.IsCanonicalMap (sympLow g) ↔
      ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ := by
  have hdiff : Differentiable ℝ (sympLow g) :=
    fun z ↦ (hasFDerivAt_sympLow (hg z.2).hasFDerivAt).differentiableAt
  have hfderiv : ∀ z : E × E, fderiv ℝ (sympLow g) z =
      ((fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ E E) +
        ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E) :=
    fun z ↦ (hasFDerivAt_sympLow (hg z.2).hasFDerivAt).fderiv
  rw [Dynamics.isCanonicalMap_iff]
  constructor
  · intro ⟨_, hsymp⟩ x u v
    have hform := hsymp (0, x) (0, u) (0, v)
    rw [hfderiv (0, x)] at hform
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_zero,
      TauCeti.stdSymplecticForm_apply, inner_zero_right, inner_zero_left, sub_zero] at hform
    linarith
  · intro hsymm
    refine ⟨hdiff, fun z u v ↦ ?_⟩
    rw [hfderiv z]
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply,
      inner_add_right, inner_add_left]
    rw [hsymm z.2 u.2 v.2]
    ring

/-- A lower shear `sympLow g` is globally symplectic whenever `g` is differentiable with symmetric
Fréchet derivative at every point. -/
theorem isCanonicalMap_sympLow {g : E → E} (hg : Differentiable ℝ g)
    (hsymm : ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ) :
    Dynamics.IsCanonicalMap (sympLow g) :=
  (isCanonicalMap_sympLow_iff hg).mpr hsymm

/-- The inverse upper shear `sympUpInv g` is globally symplectic whenever `g` is differentiable
with symmetric Fréchet derivative at every point. -/
theorem isCanonicalMap_sympUpInv {g : E → E} (hg : Differentiable ℝ g)
    (hsymm : ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ) :
    Dynamics.IsCanonicalMap (sympUpInv g) := by
  rw [sympUpInv_eq_sympUp_neg]
  refine isCanonicalMap_sympUp hg.neg fun x u v ↦ ?_
  have hneg : fderiv ℝ (fun y ↦ -g y) x = -fderiv ℝ g x := (hg x).hasFDerivAt.neg.fderiv
  rw [hneg, neg_apply, neg_apply, inner_neg_left, inner_neg_right, hsymm x u v]

/-- The inverse lower shear `sympLowInv g` is globally symplectic whenever `g` is differentiable
with symmetric Fréchet derivative at every point. -/
theorem isCanonicalMap_sympLowInv {g : E → E} (hg : Differentiable ℝ g)
    (hsymm : ∀ x u v : E, ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ) :
    Dynamics.IsCanonicalMap (sympLowInv g) := by
  rw [sympLowInv_eq_sympLow_neg]
  refine isCanonicalMap_sympLow hg.neg fun x u v ↦ ?_
  have hneg : fderiv ℝ (fun y ↦ -g y) x = -fderiv ℝ g x := (hg x).hasFDerivAt.neg.fderiv
  rw [hneg, neg_apply, neg_apply, inner_neg_left, inner_neg_right, hsymm x u v]

end ShearSymplectic

/-! ### G-SympNet Layers and Alternating Compositions -/

section GSympNetArch

/-- Shear orientation of a G-SympNet gradient layer: `up` updates momentum via
`(x, p) ↦ (x, p + \hat{\sigma}_{K, a, b}(x))`, while `low` updates position via
`(x, p) ↦ (\hat{\sigma}_{K, a, b}(p) + x, p)`. -/
inductive SympLayerKind
  /-- Upper shear updating the momentum coordinate. -/
  | up
  /-- Lower shear updating the position coordinate. -/
  | low
  deriving DecidableEq, Repr

/-- A single G-SympNet shear layer on phase space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure GSympLayer (n : ℕ) where
  /-- Shear orientation (`up` or `low`). -/
  kind : SympLayerKind
  /-- Hidden width `l` of the gradient activation module. -/
  width : ℕ
  /-- Weight matrix `K ∈ ℝ^{width × n}`. -/
  K : Matrix (Fin width) (Fin n) ℝ
  /-- Output scaling vector `a ∈ ℝ^{width}`. -/
  a : Fin width → ℝ
  /-- Bias vector `b ∈ ℝ^{width}`. -/
  b : Fin width → ℝ

namespace GSympLayer

/-- Construct an upper G-SympNet layer (`SympLayerKind.up`) with width `l`. -/
@[expose] def up {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) : GSympLayer n :=
  ⟨.up, l, K, a, b⟩

lemma up_def {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    up K a b = ⟨.up, l, K, a, b⟩ := by rfl

@[simp, grind =] lemma up_kind {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    (up K a b).kind = .up := by rfl

@[simp, grind =] lemma up_width {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    (up K a b).width = l := by rfl

/-- Construct a lower G-SympNet layer (`SympLayerKind.low`) with width `l`. -/
@[expose] def low {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) : GSympLayer n :=
  ⟨.low, l, K, a, b⟩

lemma low_def {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    low K a b = ⟨.low, l, K, a, b⟩ := by rfl

@[simp, grind =] lemma low_kind {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    (low K a b).kind = .low := by rfl

@[simp, grind =] lemma low_width {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ) :
    (low K a b).width = l := by rfl

/-- Forward phase-space transformation realized by a G-SympNet layer `L` with activation `σ`. -/
def eval {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  match L.kind with
  | .up => sympUp (gradModule σ L.K L.a L.b)
  | .low => sympLow (gradModule σ L.K L.a L.b)

lemma eval_def {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    L.eval σ = match L.kind with
      | .up => sympUp (gradModule σ L.K L.a L.b)
      | .low => sympLow (gradModule σ L.K L.a L.b) := by rfl

@[simp, grind =] lemma eval_up {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (σ : ℝ → ℝ) : (up K a b).eval σ = sympUp (gradModule σ K a b) := by rfl

@[simp, grind =] lemma eval_low {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (σ : ℝ → ℝ) : (low K a b).eval σ = sympLow (gradModule σ K a b) := by rfl

/-- Exact inverse phase-space transformation of a G-SympNet layer `L` with activation `σ`. -/
def evalInv {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  match L.kind with
  | .up => sympUpInv (gradModule σ L.K L.a L.b)
  | .low => sympLowInv (gradModule σ L.K L.a L.b)

lemma evalInv_def {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    L.evalInv σ = match L.kind with
      | .up => sympUpInv (gradModule σ L.K L.a L.b)
      | .low => sympLowInv (gradModule σ L.K L.a L.b) := by rfl

@[simp, grind =] lemma evalInv_up {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (σ : ℝ → ℝ) : (up K a b).evalInv σ = sympUpInv (gradModule σ K a b) := by rfl

@[simp, grind =] lemma evalInv_low {n l : ℕ} (K : Matrix (Fin l) (Fin n) ℝ) (a b : Fin l → ℝ)
    (σ : ℝ → ℝ) : (low K a b).evalInv σ = sympLowInv (gradModule σ K a b) := by rfl

/-- Left inverse identity `L.evalInv σ (L.eval σ z) = z`. -/
@[simp, grind =] theorem evalInv_eval {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.evalInv σ (L.eval σ z) = z := by
  cases h : L.kind <;> simp [eval_def, evalInv_def, h]

/-- Right inverse identity `L.eval σ (L.evalInv σ z) = z`. -/
@[simp, grind =] theorem eval_evalInv {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.eval σ (L.evalInv σ z) = z := by
  cases h : L.kind <;> simp [eval_def, evalInv_def, h]

/-- Bijective phase-space equivalence realized by a G-SympNet layer `L` with activation `σ`. -/
def equiv {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := L.eval σ
  invFun := L.evalInv σ
  left_inv := L.evalInv_eval σ
  right_inv := L.eval_evalInv σ

lemma equiv_def {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ) :
    L.equiv σ = ⟨L.eval σ, L.evalInv σ, L.evalInv_eval σ, L.eval_evalInv σ⟩ := by rfl

@[simp, grind =] lemma equiv_apply {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.equiv σ z = L.eval σ z := by rfl

@[simp, grind =] lemma equiv_symm_apply {n : ℕ} (L : GSympLayer n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (L.equiv σ).symm z = L.evalInv σ z := by rfl

/-- Continuity of `L.eval σ` for any continuous scalar activation `σ`. -/
theorem continuous_eval {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (L.eval σ) := by
  cases h : L.kind with
  | up => simpa [eval_def, h] using continuous_sympUp (continuous_gradModule hσ L.K L.a L.b)
  | low => simpa [eval_def, h] using continuous_sympLow (continuous_gradModule hσ L.K L.a L.b)

/-- Continuity of `L.evalInv σ` for any continuous scalar activation `σ`. -/
theorem continuous_evalInv {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (L.evalInv σ) := by
  cases h : L.kind with
  | up => simpa [evalInv_def, h] using continuous_sympUpInv (continuous_gradModule hσ L.K L.a L.b)
  | low => simpa [evalInv_def, h] using continuous_sympLowInv (continuous_gradModule hσ L.K L.a L.b)

/-- Global phase-space homeomorphism realized by a G-SympNet layer `L` with continuous activation
`σ`. -/
def homeomorph {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := L.equiv σ
  continuous_toFun := L.continuous_eval hσ
  continuous_invFun := L.continuous_evalInv hσ

lemma homeomorph_toEquiv {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (L.homeomorph hσ).toEquiv = L.equiv σ := by rfl

@[simp, grind =] lemma homeomorph_apply {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    L.homeomorph hσ z = L.eval σ z := by rfl

@[simp, grind =] lemma homeomorph_symm_apply {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (L.homeomorph hσ).symm z = L.evalInv σ z := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `L.eval σ` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval {n : ℕ} (L : GSympLayer n) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (L.eval σ) := by
  cases h : L.kind with
  | up => simpa [eval_def, h] using contDiff_sympUp (contDiff_gradModule hσ L.K L.a L.b)
  | low => simpa [eval_def, h] using contDiff_sympLow (contDiff_gradModule hσ L.K L.a L.b)

/-- Smoothness (`ContDiff ℝ k`) of `L.evalInv σ` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_evalInv {n : ℕ} (L : GSympLayer n) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (L.evalInv σ) := by
  cases h : L.kind with
  | up => simpa [evalInv_def, h] using contDiff_sympUpInv (contDiff_gradModule hσ L.K L.a L.b)
  | low => simpa [evalInv_def, h] using contDiff_sympLowInv (contDiff_gradModule hσ L.K L.a L.b)

/-- Every G-SympNet layer `L.eval σ` with differentiable activation `σ` is globally symplectic. -/
theorem isCanonicalMap_eval {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Dynamics.IsCanonicalMap (L.eval σ) := by
  have hg := differentiable_gradModule hσ L.K L.a L.b
  have hsymm : ∀ x u v,
      ⟪fderiv ℝ (gradModule σ L.K L.a L.b) x u, v⟫_ℝ =
        ⟪u, fderiv ℝ (gradModule σ L.K L.a L.b) x v⟫_ℝ :=
    fun _ u v ↦ inner_fderiv_gradModule_symm L.K L.a L.b (fun _ ↦ hσ _) u v
  cases h : L.kind with
  | up => simpa [eval_def, h] using isCanonicalMap_sympUp hg hsymm
  | low => simpa [eval_def, h] using isCanonicalMap_sympLow hg hsymm

/-- Every inverse G-SympNet layer `L.evalInv σ` with differentiable activation `σ` is globally
symplectic. -/
theorem isCanonicalMap_evalInv {n : ℕ} (L : GSympLayer n) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) : Dynamics.IsCanonicalMap (L.evalInv σ) := by
  have hg := differentiable_gradModule hσ L.K L.a L.b
  have hsymm : ∀ x u v,
      ⟪fderiv ℝ (gradModule σ L.K L.a L.b) x u, v⟫_ℝ =
        ⟪u, fderiv ℝ (gradModule σ L.K L.a L.b) x v⟫_ℝ :=
    fun _ u v ↦ inner_fderiv_gradModule_symm L.K L.a L.b (fun _ ↦ hσ _) u v
  cases h : L.kind with
  | up => simpa [evalInv_def, h] using isCanonicalMap_sympUpInv hg hsymm
  | low => simpa [evalInv_def, h] using isCanonicalMap_sympLowInv hg hsymm

end GSympLayer

/-- A Gradient Symplectic Neural Network (G-SympNet) on `2n`-dimensional phase space, represented
as a finite list of `GSympLayer n` shear layers composed in order from first to last. -/
abbrev GSympNet (n : ℕ) := List (GSympLayer n)

namespace GSympNet

/-- Predicate asserting that consecutive layers in a G-SympNet alternate strictly between `up`
and `low` shear orientations. -/
def IsAlternating {n : ℕ} : GSympNet n → Prop
  | [] => True
  | [_] => True
  | L₁ :: L₂ :: rest => L₁.kind ≠ L₂.kind ∧ IsAlternating (L₂ :: rest)

@[simp] lemma isAlternating_nil {n : ℕ} : IsAlternating ([] : GSympNet n) := by trivial

@[simp] lemma isAlternating_singleton {n : ℕ} (L : GSympLayer n) : IsAlternating [L] := by trivial

@[simp, grind =] lemma isAlternating_cons_cons {n : ℕ} (L₁ L₂ : GSympLayer n) (rest : GSympNet n) :
    IsAlternating (L₁ :: L₂ :: rest) ↔ L₁.kind ≠ L₂.kind ∧ IsAlternating (L₂ :: rest) := Iff.rfl

/-- Forward phase-space evaluation of a G-SympNet `net = [L₁, …, Lₘ]`, applying `L₁` first and
`Lₘ` last: `eval (L :: rest) σ = eval rest σ ∘ L.eval σ`. -/
def eval {n : ℕ} : GSympNet n → (ℝ → ℝ) →
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | [], _ => id
  | L :: rest, σ => eval rest σ ∘ L.eval σ

@[simp, grind =] lemma eval_nil {n : ℕ} (σ : ℝ → ℝ) :
    eval ([] : GSympNet n) σ = id := by rfl

lemma eval_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n) (σ : ℝ → ℝ) :
    eval (L :: rest) σ = eval rest σ ∘ L.eval σ := by rfl

@[simp, grind =] lemma eval_cons_apply {n : ℕ} (L : GSympLayer n) (rest : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eval (L :: rest) σ z = eval rest σ (L.eval σ z) := by rfl

/-- Exact inverse phase-space evaluation of a G-SympNet `net = [L₁, …, Lₘ]`, applying layer inverses
in reverse order (`Lₘ⁻¹` first, `L₁⁻¹` last):
`evalInv (L :: rest) σ = L.evalInv σ ∘ evalInv rest σ`. -/
def evalInv {n : ℕ} : GSympNet n → (ℝ → ℝ) →
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | [], _ => id
  | L :: rest, σ => L.evalInv σ ∘ evalInv rest σ

@[simp, grind =] lemma evalInv_nil {n : ℕ} (σ : ℝ → ℝ) :
    evalInv ([] : GSympNet n) σ = id := by rfl

lemma evalInv_cons {n : ℕ} (L : GSympLayer n) (rest : GSympNet n) (σ : ℝ → ℝ) :
    evalInv (L :: rest) σ = L.evalInv σ ∘ evalInv rest σ := by rfl

@[simp, grind =] lemma evalInv_cons_apply {n : ℕ} (L : GSympLayer n) (rest : GSympNet n)
    (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    evalInv (L :: rest) σ z = L.evalInv σ (evalInv rest σ z) := by rfl

/-- Concatenating two G-SympNets composes their forward maps in order. -/
theorem eval_append {n : ℕ} (net₁ net₂ : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eval (net₁ ++ net₂) σ z = eval net₂ σ (eval net₁ σ z) := by
  induction net₁ generalizing z with
  | nil => simp
  | cons L rest ih => simp [ih]

/-- Concatenating two G-SympNets composes their inverse maps in reverse order. -/
theorem evalInv_append {n : ℕ} (net₁ net₂ : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    evalInv (net₁ ++ net₂) σ z = evalInv net₁ σ (evalInv net₂ σ z) := by
  induction net₁ with
  | nil => simp
  | cons L rest ih => simp [ih]

/-- Exact left-inverse identity `net.evalInv σ (net.eval σ z) = z` for every G-SympNet. -/
@[simp, grind =] theorem evalInv_eval {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    evalInv net σ (eval net σ z) = z := by
  induction net generalizing z with
  | nil => simp
  | cons L rest ih => simp [ih]

/-- Exact right-inverse identity `net.eval σ (net.evalInv σ z) = z` for every G-SympNet. -/
@[simp, grind =] theorem eval_evalInv {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eval net σ (evalInv net σ z) = z := by
  induction net generalizing z with
  | nil => simp
  | cons L rest ih => simp [ih]

/-- Bijective equivalence on phase space realized by a G-SympNet `net` with activation `σ`. -/
def equiv {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun := eval net σ
  invFun := evalInv net σ
  left_inv := evalInv_eval net σ
  right_inv := eval_evalInv net σ

lemma equiv_def {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ) :
    equiv net σ =
      ⟨eval net σ, evalInv net σ, evalInv_eval net σ, eval_evalInv net σ⟩ := by rfl

@[simp, grind =] lemma equiv_apply {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    equiv net σ z = eval net σ z := by rfl

@[simp, grind =] lemma equiv_symm_apply {n : ℕ} (net : GSympNet n) (σ : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (equiv net σ).symm z = evalInv net σ z := by rfl

/-- Continuity of `GSympNet.eval net σ` for every continuous activation `σ`. -/
theorem continuous_eval {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (eval net σ) := by
  induction net with
  | nil => simpa using continuous_id
  | cons L rest ih => simpa [eval_cons] using ih.comp (L.continuous_eval hσ)

/-- Continuity of `GSympNet.evalInv net σ` for every continuous activation `σ`. -/
theorem continuous_evalInv {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (evalInv net σ) := by
  induction net with
  | nil => simpa using continuous_id
  | cons L rest ih => simpa [evalInv_cons] using (L.continuous_evalInv hσ).comp ih

/-- Global phase-space homeomorphism realized by a G-SympNet `net` with continuous activation
`σ`. -/
def homeomorph {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toEquiv := equiv net σ
  continuous_toFun := continuous_eval net hσ
  continuous_invFun := continuous_evalInv net hσ

lemma homeomorph_toEquiv {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (homeomorph net hσ).toEquiv = equiv net σ := by rfl

@[simp, grind =] lemma homeomorph_apply {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    homeomorph net hσ z = eval net σ z := by rfl

@[simp, grind =] lemma homeomorph_symm_apply {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (homeomorph net hσ).symm z = evalInv net σ z := by rfl

/-- Smoothness (`ContDiff ℝ k`) of `GSympNet.eval net σ` whenever `σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval {n : ℕ} (net : GSympNet n) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (eval net σ) := by
  induction net with
  | nil => simpa using contDiff_id
  | cons L rest ih => simpa [eval_cons] using ih.comp (L.contDiff_eval hσ)

/-- Smoothness (`ContDiff ℝ k`) of `GSympNet.evalInv net σ` whenever `σ` is `ContDiff ℝ k`. -/
theorem contDiff_evalInv {n : ℕ} (net : GSympNet n) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) : ContDiff ℝ k (evalInv net σ) := by
  induction net with
  | nil => simpa using contDiff_id
  | cons L rest ih => simpa [evalInv_cons] using (L.contDiff_evalInv hσ).comp ih

/-- Every G-SympNet `eval net σ` with differentiable activation `σ` is globally symplectic. -/
theorem isCanonicalMap_eval {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Dynamics.IsCanonicalMap (eval net σ) := by
  induction net with
  | nil => simp
  | cons L rest ih => simpa [eval_cons] using ih.comp (L.isCanonicalMap_eval hσ)

/-- Every inverse G-SympNet `evalInv net σ` with differentiable activation `σ` is globally
symplectic. -/
theorem isCanonicalMap_evalInv {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) : Dynamics.IsCanonicalMap (evalInv net σ) := by
  induction net with
  | nil => simp
  | cons L rest ih => simpa [evalInv_cons] using (L.isCanonicalMap_evalInv hσ).comp ih

/-- Every `Real.tanh`-activated G-SympNet is `ContDiff ℝ k` for every regularity order `k`
(including `C^∞`). -/
theorem contDiff_eval_tanh {n : ℕ} (net : GSympNet n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (eval net Real.tanh) :=
  contDiff_eval net contDiff_tanh

/-- The explicit inverse of every `Real.tanh`-activated G-SympNet is `ContDiff ℝ k` for every
regularity order `k` (including `C^∞`). -/
theorem contDiff_evalInv_tanh {n : ℕ} (net : GSympNet n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalInv net Real.tanh) :=
  contDiff_evalInv net contDiff_tanh

/-- Every `Real.tanh`-activated G-SympNet is globally symplectic on `2n`-dimensional Euclidean
phase space. -/
theorem isCanonicalMap_tanh {n : ℕ} (net : GSympNet n) :
    Dynamics.IsCanonicalMap (eval net Real.tanh) :=
  isCanonicalMap_eval net (contDiff_tanh.differentiable one_ne_zero)

/-- The explicit inverse of every `Real.tanh`-activated G-SympNet is globally symplectic. -/
theorem isCanonicalMap_evalInv_tanh {n : ℕ} (net : GSympNet n) :
    Dynamics.IsCanonicalMap (evalInv net Real.tanh) :=
  isCanonicalMap_evalInv net (contDiff_tanh.differentiable one_ne_zero)

/-- **Hamiltonian ODE coordinate invariance under G-SympNets**: for any G-SympNet `net` with
differentiable activation `σ`, a curve `z` solves the Hamiltonian ODE for `H` on `I` iff
`net.eval σ ∘ z` solves the Hamiltonian ODE for `H ∘ net.evalInv σ` on `I`. -/
theorem isHamiltonianODECurveOn_comp_iff {n : ℕ} (net : GSympNet n) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    Dynamics.IsHamiltonianODECurveOn H z I ↔
      Dynamics.IsHamiltonianODECurveOn (H ∘ evalInv net σ) (eval net σ ∘ z) I :=
  Dynamics.isHamiltonianODECurveOn_comp_iff_of_isCanonicalMap
    (evalInv_eval net σ) (eval_evalInv net σ) (isCanonicalMap_eval net hσ)
    ((Dynamics.isCanonicalMap_iff.mp (isCanonicalMap_evalInv net hσ)).1) H z I

end GSympNet

end GSympNetArch

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists an explicit nontrivial 2-layer alternating `Real.tanh`
G-SympNet on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` that is smooth (`C^∞`),
globally symplectic, satisfies exact two-sided inversion, and moves `(0, 0)` away from itself. -/
theorem exists_nontrivial_alternating_tanh_gSympNet :
    ∃ net : GSympNet 1,
      net.length = 2 ∧
      GSympNet.IsAlternating net ∧
      ContDiff ℝ ⊤ (GSympNet.eval net Real.tanh) ∧
      Dynamics.IsCanonicalMap (GSympNet.eval net Real.tanh) ∧
      (∀ z, GSympNet.evalInv net Real.tanh (GSympNet.eval net Real.tanh z) = z ∧
            GSympNet.eval net Real.tanh (GSympNet.evalInv net Real.tanh z) = z) ∧
      GSympNet.eval net Real.tanh (0, 0) ≠ (0, 0) := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let L₁ : GSympLayer 1 := GSympLayer.up K (fun _ ↦ 1) (fun _ ↦ 1)
  let L₂ : GSympLayer 1 := GSympLayer.low K (fun _ ↦ 1) (fun _ ↦ 0)
  let net : GSympNet 1 := [L₁, L₂]
  refine ⟨net, rfl, ?_, GSympNet.contDiff_eval_tanh net, GSympNet.isCanonicalMap_tanh net,
    fun z ↦ ⟨GSympNet.evalInv_eval net Real.tanh z, GSympNet.eval_evalInv net Real.tanh z⟩, ?_⟩
  · refine ⟨?_, trivial⟩
    decide
  · intro heq
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 (0 : Fin 1)) heq
    have htanh_ne : Real.tanh 1 ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_pos_iff.mpr one_pos).ne' (Real.cosh_pos 1).ne'
    simp only [net, L₁, L₂, K, GSympNet.eval_cons_apply, GSympNet.eval_nil, id_eq,
      GSympLayer.eval_up, GSympLayer.eval_low, sympLow_snd, sympUp_snd, gradModule_apply_eq_sum,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_zero, Pi.zero_apply, zero_add, one_mul] at hcoord
    exact htanh_ne hcoord

/-- Sharpness counterexample: replacing the symmetric derivative matrix `Kᵀ diag(a ⊙ σ') K` of a
gradient module by a non-symmetric linear map `M` on `EuclideanSpace ℝ (Fin 2)` breaks global
symplecticity for both upper and lower shears. -/
theorem not_isCanonicalMap_nonsymmetric_linear_shear :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ Dynamics.IsCanonicalMap (sympUp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)) ∧
      ¬ Dynamics.IsCanonicalMap (sympLow (Matrix.toEuclideanCLM (𝕜 := ℝ) M)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hge0 : g e₀ = 0 := by
    ext i
    fin_cases i <;> simp [g, M, e₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hge1 : g e₁ = e₀ := by
    ext i
    fin_cases i <;> simp [g, M, e₀, e₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hnot_symm : ¬ ∀ x u v : EuclideanSpace ℝ (Fin 2),
      ⟪fderiv ℝ g x u, v⟫_ℝ = ⟪u, fderiv ℝ g x v⟫_ℝ := by
    intro hsymm
    have h0 := hsymm 0 e₀ e₁
    rw [ContinuousLinearMap.fderiv, hge0, hge1, inner_zero_left] at h0
    have he0 : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp [e₀]
    rw [he0] at h0
    norm_num at h0
  refine ⟨M, ?_, ?_⟩
  · intro hup
    exact hnot_symm ((isCanonicalMap_sympUp_iff g.differentiable).mp hup)
  · intro hlow
    exact hnot_symm ((isCanonicalMap_sympLow_iff g.differentiable).mp hlow)

end Witnesses

end NeuralNetwork
