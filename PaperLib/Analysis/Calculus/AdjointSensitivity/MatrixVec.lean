/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockBidiagonal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Vec
public import TauCeti.Topology.Algebra.Module.Matrix

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Fréchet Calculus, Kronecker Vectorization, and Block-Bidiagonal Adjoints

This module bridges finite-dimensional coordinate adjoint sensitivity
(`PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder`), matrix vectorization and Kronecker
products (`Mathlib.LinearAlgebra.Matrix.Vec`, `TauCeti.LinearAlgebra.Matrix.Vec`), and one-level
block lower-bidiagonal inversion (`PaperLib.NumericalAnalysis.LinearAlgebra.BlockBidiagonal`):

1. **Matrix Fréchet calculus**: continuous linear matrix operators
   (`AdjointSensitivity.transposeCLM`, `AdjointSensitivity.vecCLM`,
   `AdjointSensitivity.mulLeftCLM`, `AdjointSensitivity.mulRightCLM`,
   `AdjointSensitivity.mulLeftRightCLM`, `AdjointSensitivity.mulVecRightCLM`, together with
   `Matrix.mulVecCLM`) and differentiation rules
   (`AdjointSensitivity.hasFDerivAt_matrix_transpose`,
   `AdjointSensitivity.hasFDerivAt_matrix_mul`, `AdjointSensitivity.hasFDerivAt_matrix_mulVec`,
   `AdjointSensitivity.hasFDerivAt_matrix_vec`, `AdjointSensitivity.hasFDerivAt_matrix_inv`,
   `AdjointSensitivity.hasFDerivAt_comp_matrix_inv`,
   `AdjointSensitivity.fderiv_matrix_inv_apply`, `AdjointSensitivity.contDiffAt_matrix_inv`).
2. **Kronecker-vectorized Jacobians (Roth identities)**: `AdjointSensitivity.matrixCoordJac` and
   `AdjointSensitivity.matrixVecActionJac` identifying the vectorized coordinate Jacobian of
   `X ↦ P * X * Q` as `Qᵀ ⊗ₖ P`, of `X ↦ P * X * Pᵀ` as `P ⊗ₖ P`, of `X ↦ X⁻¹` as
   `-(X⁻¹)ᵀ ⊗ₖ X⁻¹`, and of `X ↦ (P * X * Q) *ᵥ y` as `Matrix.rowVecKronecker (Q *ᵥ y) P`.
3. **Block lower-bidiagonal adjoint sweep**: block matrix-vector multiplication `blockVecMulVec`,
   blockwise transpose `blockTransposeVec`, flattening equivalence `blockFlattenEquiv`, backward
   adjoint sweep `adjointSweepBackward`, unique solvability
   `blockVecMulVec_transpose_blockBidiag_eq_iff`, and exact inverse representation via
   `Matrix.blockBidiagInv`.
4. **Non-vacuity witnesses**: `Fin 2` witnesses for vectorized matrix inversion Jacobians and
   block-bidiagonal backward adjoint sweeps.

## References

* Yuan Wu, Sicheng He, *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine
  Learning*, arXiv:2509.07474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Kronecker Matrix

/-! ### 1. Row-Vector Kronecker Product and Algebraic Vectorization API -/

namespace Matrix

section RowVecKronecker

variable {R l m n : Type*}

/-- Left-row Kronecker contraction `uᵀ ⊗ₖ P : Matrix l (n × m) R` for `u : n → R` and
`P : Matrix l m R`, omitting the trivial singleton row index. -/
def rowVecKronecker [Mul R] (u : n → R) (P : Matrix l m R) : Matrix l (n × m) R :=
  Matrix.of fun i jk ↦ u jk.1 * P i jk.2

lemma rowVecKronecker_def [Mul R] (u : n → R) (P : Matrix l m R) :
    rowVecKronecker u P = Matrix.of fun i jk ↦ u jk.1 * P i jk.2 := rfl

@[simp, grind =] lemma rowVecKronecker_apply [Mul R] (u : n → R) (P : Matrix l m R)
    (i : l) (jk : n × m) : rowVecKronecker u P i jk = u jk.1 * P i jk.2 := rfl

/-- Relationship between `rowVecKronecker u P` and the `(Unit × l) × (n × m)` Kronecker product
`(Matrix.replicateRow Unit u) ⊗ₖ P`. -/
theorem rowVecKronecker_eq_submatrix_kronecker [Mul R] (u : n → R) (P : Matrix l m R) :
    rowVecKronecker u P =
      ((Matrix.replicateRow Unit u) ⊗ₖ P).submatrix (fun i ↦ ((), i)) id := by
  ext i ⟨j, k⟩; simp [Matrix.kroneckerMap_apply]

/-- Vectorized right-action identity: `(rowVecKronecker u P) *ᵥ X.vec = (P * X) *ᵥ u`. -/
theorem rowVecKronecker_mulVec_vec [CommSemiring R] [Fintype m] [Fintype n]
    (u : n → R) (P : Matrix l m R) (X : Matrix m n R) :
    rowVecKronecker u P *ᵥ X.vec = (P * X) *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rowVecKronecker_apply, Matrix.vec, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] lemma rowVecKronecker_zero_left [MulZeroClass R] (P : Matrix l m R) :
    rowVecKronecker (0 : n → R) P = 0 := by
  ext i jk; simp

@[simp] lemma rowVecKronecker_zero_right [MulZeroClass R] (u : n → R) :
    rowVecKronecker u (0 : Matrix l m R) = 0 := by
  ext i jk; simp

@[simp] lemma rowVecKronecker_neg_left [NonUnitalNonAssocRing R] (u : n → R) (P : Matrix l m R) :
    rowVecKronecker (-u) P = -rowVecKronecker u P := by
  ext i jk; simp

@[simp] lemma rowVecKronecker_neg_right [NonUnitalNonAssocRing R] (u : n → R) (P : Matrix l m R) :
    rowVecKronecker u (-P) = -rowVecKronecker u P := by
  ext i jk; simp

end RowVecKronecker

end Matrix

/-! ### 2. Matrix Fréchet Calculus -/

namespace AdjointSensitivity

section MatrixCLMs

/-- Continuous linear map realizing matrix transposition `A ↦ Aᵀ`. -/
def transposeCLM (m n : Type*) : Matrix m n ℝ →L[ℝ] Matrix n m ℝ where
  toFun := Matrix.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp, grind =] lemma transposeCLM_apply {m n : Type*} (A : Matrix m n ℝ) :
    transposeCLM m n A = Aᵀ := rfl

/-- Continuous linear map realizing column-stacking vectorization `A ↦ A.vec`. -/
def vecCLM (m n : Type*) : Matrix m n ℝ →L[ℝ] (n × m → ℝ) where
  toFun := Matrix.vec
  map_add' := Matrix.vec_add
  map_smul' := Matrix.vec_smul
  cont := continuous_pi fun ij ↦ by
    change Continuous fun A : Matrix m n ℝ ↦ A ij.2 ij.1
    fun_prop

@[simp, grind =] lemma vecCLM_apply {m n : Type*} (A : Matrix m n ℝ) :
    vecCLM m n A = A.vec := rfl

/-- Continuous linear map realizing left matrix multiplication `X ↦ P * X`. -/
def mulLeftCLM (l m n : Type*) [Fintype m] (P : Matrix l m ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix l n ℝ where
  toFun X := P * X
  map_add' := Matrix.mul_add P
  map_smul' _ _ := Matrix.mul_smul P _ _
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun X : Matrix m n ℝ ↦ ∑ k : m, P i k * X k j
    fun_prop

@[simp, grind =] lemma mulLeftCLM_apply {l m n : Type*} [Fintype m]
    (P : Matrix l m ℝ) (X : Matrix m n ℝ) : mulLeftCLM l m n P X = P * X := rfl

/-- Continuous linear map realizing right matrix multiplication `X ↦ X * Q`. -/
def mulRightCLM (l m n : Type*) [Fintype m] (Q : Matrix m n ℝ) :
    Matrix l m ℝ →L[ℝ] Matrix l n ℝ where
  toFun X := X * Q
  map_add' X₁ X₂ := Matrix.add_mul X₁ X₂ Q
  map_smul' r X := Matrix.smul_mul r X Q
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun X : Matrix l m ℝ ↦ ∑ k : m, X i k * Q k j
    fun_prop

@[simp, grind =] lemma mulRightCLM_apply {l m n : Type*} [Fintype m]
    (Q : Matrix m n ℝ) (X : Matrix l m ℝ) : mulRightCLM l m n Q X = X * Q := rfl

/-- Continuous linear map realizing left-and-right matrix multiplication `X ↦ P * X * Q`. -/
def mulLeftRightCLM (n : Type*) [Fintype n] (P Q : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (mulRightCLM n n n Q).comp (mulLeftCLM n n n P)

@[simp, grind =] lemma mulLeftRightCLM_apply {n : Type*} [Fintype n]
    (P Q X : Matrix n n ℝ) : mulLeftRightCLM n P Q X = P * X * Q := rfl

/-- Continuous linear map realizing vector-matrix multiplication `A ↦ A *ᵥ v`. -/
def mulVecRightCLM (m n : Type*) [Fintype n] (v : n → ℝ) :
    Matrix m n ℝ →L[ℝ] (m → ℝ) where
  toFun A := A *ᵥ v
  map_add' A₁ A₂ := Matrix.add_mulVec A₁ A₂ v
  map_smul' r A := Matrix.smul_mulVec r A v
  cont := continuous_pi fun i ↦ by
    change Continuous fun A : Matrix m n ℝ ↦ ∑ j : n, A i j * v j
    fun_prop

@[simp, grind =] lemma mulVecRightCLM_apply {m n : Type*} [Fintype n]
    (v : n → ℝ) (A : Matrix m n ℝ) : mulVecRightCLM m n v A = A *ᵥ v := rfl

end MatrixCLMs

section MatrixFrechetCalculus

variable {E l m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma clm_comp_hasFDerivAt {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (T : F →L[ℝ] G) {A : E → F} {A' : E →L[ℝ] F} {x : E} (hA : HasFDerivAt A A' x) :
    HasFDerivAt (fun y ↦ T (A y)) (T.comp A') x := by
  refine .of_isLittleOTVS ?_
  exact (T.isBigOTVS_comp.trans_isLittleOTVS hA.isLittleOTVS).congr_left fun x' ↦ by
    simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_apply]

private def evalEntryCLM {p q : Type*} (L : E →L[ℝ] Matrix p q ℝ) (i : p) (j : q) :
    E →L[ℝ] ℝ where
  toFun dx := L dx i j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by fun_prop

private lemma matrixEntryCLM_hasFDerivAt {p q : Type*}
    {A : E → Matrix p q ℝ} {A' : E →L[ℝ] Matrix p q ℝ} {x : E} (hA : HasFDerivAt A A' x)
    (i : p) (j : q) :
    HasFDerivAt (fun y ↦ A y i j) (evalEntryCLM A' i j) x := by
  let proj_ij : Matrix p q ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  exact clm_comp_hasFDerivAt proj_ij hA

private lemma hasFDerivAt_of_entries [Finite l] [Finite n]
    {F : E → Matrix l n ℝ} {L : E →L[ℝ] Matrix l n ℝ} {x : E}
    (h : ∀ i j, HasFDerivAt (fun y ↦ F y i j) (evalEntryCLM L i j) x) :
    HasFDerivAt F L x := by
  cases nonempty_fintype l
  cases nonempty_fintype n
  let ofCLM : (l → n → ℝ) →L[ℝ] Matrix l n ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id }
  have hpi : HasFDerivAt (fun y i j ↦ F y i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ evalEntryCLM L i j) x :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ h i j
  have hcomp := clm_comp_hasFDerivAt ofCLM hpi
  have hL : ofCLM.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ evalEntryCLM L i j) = L := by
    ext dx i j; rfl
  rw [hL] at hcomp
  exact hcomp

/-- Fréchet derivative of matrix transposition `y ↦ (A y)ᵀ`. -/
theorem hasFDerivAt_matrix_transpose {A : E → Matrix m n ℝ} {A' : E →L[ℝ] Matrix m n ℝ} {x : E}
    (hA : HasFDerivAt A A' x) :
    HasFDerivAt (fun y ↦ (A y)ᵀ) ((transposeCLM m n).comp A') x :=
  clm_comp_hasFDerivAt (transposeCLM m n) hA

/-- Fréchet derivative of column-stacking vectorization `y ↦ (A y).vec`. -/
theorem hasFDerivAt_matrix_vec {A : E → Matrix m n ℝ} {A' : E →L[ℝ] Matrix m n ℝ} {x : E}
    (hA : HasFDerivAt A A' x) :
    HasFDerivAt (fun y ↦ (A y).vec) ((vecCLM m n).comp A') x :=
  clm_comp_hasFDerivAt (vecCLM m n) hA

/-- Fréchet derivative of matrix multiplication `y ↦ A y * B y`. -/
theorem hasFDerivAt_matrix_mul [Finite l] [Fintype m] [Finite n]
    {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ}
    {A' : E →L[ℝ] Matrix l m ℝ} {B' : E →L[ℝ] Matrix m n ℝ} {x : E}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun y ↦ A y * B y)
      ((mulLeftCLM l m n (A x)).comp B' + (mulRightCLM l m n (B x)).comp A') x := by
  refine hasFDerivAt_of_entries fun i j ↦ ?_
  have hterm (k : m) := (matrixEntryCLM_hasFDerivAt hA i k).mul (matrixEntryCLM_hasFDerivAt hB k j)
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  refine hsum.congr_fderiv ?_
  ext dx
  simp [evalEntryCLM, Matrix.mul_apply, mul_comm, Finset.sum_add_distrib]

/-- Fréchet derivative of matrix-vector multiplication `y ↦ A y *ᵥ v y`. -/
theorem hasFDerivAt_matrix_mulVec [Finite m] [Fintype n]
    {A : E → Matrix m n ℝ} {v : E → (n → ℝ)}
    {A' : E →L[ℝ] Matrix m n ℝ} {v' : E →L[ℝ] (n → ℝ)} {x : E}
    (hA : HasFDerivAt A A' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ A y *ᵥ v y)
      ((A x).mulVecCLM.comp v' + (mulVecRightCLM m n (v x)).comp A') x := by
  cases nonempty_fintype m
  have hv_j (j : n) :
      HasFDerivAt (fun y ↦ v y j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp v') x :=
    clm_comp_hasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j) hv
  have hrow (i : m) :
      HasFDerivAt (fun y ↦ (A y *ᵥ v y) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i).comp
          ((A x).mulVecCLM.comp v' + (mulVecRightCLM m n (v x)).comp A')) x := by
    have hterm (j : n) := (matrixEntryCLM_hasFDerivAt hA i j).mul (hv_j j)
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    refine hsum.congr_fderiv ?_
    ext dx
    simp [evalEntryCLM, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_add_distrib]
  exact hasFDerivAt_pi.mpr fun i ↦ hrow i

/-- Fréchet derivative of matrix inversion `X ↦ X⁻¹` at an invertible matrix `A`, yielding
directional derivative `dX ↦ -A⁻¹ * dX * A⁻¹`. -/
theorem hasFDerivAt_matrix_inv [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hunit : IsUnit A) :
    HasFDerivAt (fun X : Matrix n n ℝ ↦ X⁻¹) (-mulLeftRightCLM n A⁻¹ A⁻¹) A := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let _ : CompleteSpace (Matrix n n ℝ) := Matrix.linftyOpCompleteSpace
  let u : (Matrix n n ℝ)ˣ := hunit.unit
  have hinv_ring :
      HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) A :=
    hasFDerivAt_ringInverse u
  have hinv_tvs := hinv_ring.isLittleOTVS
  have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = A⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit u).symm
  refine .of_isLittleOTVS ?_
  refine hinv_tvs.congr_left fun X ↦ ?_
  ext i j
  simp [Matrix.nonsing_inv_eq_ringInverse, hu_inv, ContinuousLinearMap.mulLeftRight_apply]

/-- Fréchet derivative of matrix inversion `y ↦ (A y)⁻¹` at a point `x` where `A x` is
invertible (`IsUnit (A x)`), yielding directional derivative `-(A x)⁻¹ * (A' dx) * (A x)⁻¹`. -/
theorem hasFDerivAt_comp_matrix_inv [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ}
    {A' : E →L[ℝ] Matrix n n ℝ} {x : E} (hA : HasFDerivAt A A' x) (hunit : IsUnit (A x)) :
    HasFDerivAt (fun y ↦ (A y)⁻¹) (-(mulLeftRightCLM n (A x)⁻¹ (A x)⁻¹).comp A') x := by
  have hA_tvs := hA.isLittleOTVS
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let _ : CompleteSpace (Matrix n n ℝ) := Matrix.linftyOpCompleteSpace
  let u : (Matrix n n ℝ)ˣ := hunit.unit
  let A'_norm : E →L[ℝ] Matrix n n ℝ :=
    { toFun := A'
      map_add' := A'.map_add
      map_smul' := A'.map_smul
      cont := A'.continuous }
  have hA_norm : HasFDerivAt A A'_norm x := HasFDerivAt.of_isLittleOTVS hA_tvs
  have hinv_ring :
      HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) (A x) :=
    hasFDerivAt_ringInverse u
  have hcomp : HasFDerivAt (fun y ↦ Ring.inverse (A y))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)).comp A'_norm) x :=
    hinv_ring.comp x hA_norm
  have hcomp_tvs := hcomp.isLittleOTVS
  have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = (A x)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit u).symm
  have hclm (dx : E) :
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)).comp A'_norm) dx =
        (-(mulLeftRightCLM n (A x)⁻¹ (A x)⁻¹).comp A') dx := by
    ext i j
    rw [hu_inv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      Matrix.neg_apply, mulLeftRightCLM_apply]
    rfl
  refine .of_isLittleOTVS ?_
  refine hcomp_tvs.congr_left fun x' ↦ ?_
  rw [hclm, ← Matrix.nonsing_inv_eq_ringInverse (A x'), ← Matrix.nonsing_inv_eq_ringInverse (A x)]

/-- Evaluates the Fréchet derivative of `y ↦ (A y)⁻¹` on a tangent vector `dx`. -/
lemma fderiv_matrix_inv_apply [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ}
    {A' : E →L[ℝ] Matrix n n ℝ} {x : E} (hA : HasFDerivAt A A' x) (hunit : IsUnit (A x))
    (dx : E) :
    fderiv ℝ (fun y ↦ (A y)⁻¹) x dx = -(A x)⁻¹ * A' dx * (A x)⁻¹ := by
  rw [(hasFDerivAt_comp_matrix_inv hA hunit).fderiv]
  simp

open scoped Matrix.Norms.Operator in
/-- Smoothness (`ContDiffAt`) of matrix inversion `y ↦ (A y)⁻¹` whenever `A` is `ContDiffAt`
and `IsUnit (A x)` under `Matrix.Norms.Operator`. -/
theorem contDiffAt_matrix_inv [Fintype n] [DecidableEq n] {r : ℕ∞ω} {A : E → Matrix n n ℝ} {x : E}
    (hA : ContDiffAt ℝ r A x) (hunit : IsUnit (A x)) :
    ContDiffAt ℝ r (fun y ↦ (A y)⁻¹) x :=
  (Matrix.contDiffAt_inv_of_isUnit hunit).comp x hA

end MatrixFrechetCalculus

/-! ### 3. Vectorized Matrix Coordinate Jacobians and Roth Identities -/

section VectorizedDefs

variable {l m n p : Type*}

/-- Coordinate Jacobian of a matrix-valued function `f : Matrix m n ℝ → Matrix l p ℝ`
with respect to column-stacked coordinates `Matrix.vecLinearEquiv`:
`matrixCoordJac f A : Matrix (p × l) (n × m) ℝ`. -/
noncomputable def matrixCoordJac [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → Matrix l p ℝ) (A : Matrix m n ℝ) : Matrix (p × l) (n × m) ℝ :=
  coordJacobian (fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec) A.vec

lemma matrixCoordJac_def [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → Matrix l p ℝ) (A : Matrix m n ℝ) :
    matrixCoordJac f A =
      coordJacobian (fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec) A.vec := rfl

@[simp, grind =] lemma matrixCoordJac_apply [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → Matrix l p ℝ) (A : Matrix m n ℝ) (ij : p × l) (kl : n × m) :
    matrixCoordJac f A ij kl =
      fderiv ℝ (fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec ij) A.vec
        (Pi.single kl 1) := rfl

/-- Coordinate Jacobian of a matrix-to-vector function `f : Matrix m n ℝ → (l → ℝ)`
with respect to column-stacked coordinates `Matrix.vecLinearEquiv`:
`matrixVecActionJac f A : Matrix l (n × m) ℝ`. -/
noncomputable def matrixVecActionJac [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → (l → ℝ)) (A : Matrix m n ℝ) : Matrix l (n × m) ℝ :=
  coordJacobian (fun v ↦ f ((Matrix.vecLinearEquiv ℝ).symm v)) A.vec

lemma matrixVecActionJac_def [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → (l → ℝ)) (A : Matrix m n ℝ) :
    matrixVecActionJac f A =
      coordJacobian (fun v ↦ f ((Matrix.vecLinearEquiv ℝ).symm v)) A.vec := rfl

@[simp, grind =] lemma matrixVecActionJac_apply [DecidableEq n] [DecidableEq m]
    (f : Matrix m n ℝ → (l → ℝ)) (A : Matrix m n ℝ) (i : l) (kl : n × m) :
    matrixVecActionJac f A i kl =
      fderiv ℝ (fun v ↦ f ((Matrix.vecLinearEquiv ℝ).symm v) i) A.vec (Pi.single kl 1) := rfl

end VectorizedDefs

/-- Continuous linear equivalence inverse unstacking `n × m → ℝ` into `Matrix m n ℝ`. -/
def vecSymmCLM (m n : Type*) : (n × m → ℝ) →L[ℝ] Matrix m n ℝ where
  toLinearMap := (Matrix.vecLinearEquiv ℝ).symm.toLinearMap
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simpa [Matrix.vecLinearEquiv_symm_apply] using continuous_apply (j, i)

@[simp, grind =] lemma vecSymmCLM_apply {m n : Type*} (v : n × m → ℝ) :
    vecSymmCLM m n v = (Matrix.vecLinearEquiv ℝ).symm v := rfl

private lemma hasFDerivAt_comp_vecSymm {m n : Type*}
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {f : Matrix m n ℝ → G} {L : Matrix m n ℝ →L[ℝ] G} {v : n × m → ℝ}
    (hf : HasFDerivAt f L ((Matrix.vecLinearEquiv ℝ).symm v)) :
    HasFDerivAt (fun w ↦ f ((Matrix.vecLinearEquiv ℝ).symm w))
      (L.comp (vecSymmCLM m n)) v := by
  refine .of_isLittleOTVS ?_
  have hcomp := hf.isLittleOTVS.comp_tendsto ((vecSymmCLM m n).continuous.tendsto v)
  have hbig : (fun w ↦ (vecSymmCLM m n w : Matrix m n ℝ) - vecSymmCLM m n v) =O[ℝ; 𝓝 v]
      fun w ↦ w - v := by
    have hsub : (fun w ↦ vecSymmCLM m n w - vecSymmCLM m n v) =
        fun w ↦ vecSymmCLM m n (w - v) := by
      ext w i j; simp [map_sub]
    rw [hsub]
    exact (vecSymmCLM m n).isBigOTVS_comp
  exact (hcomp.trans_isBigOTVS hbig).congr_left fun w ↦ by
    simp only [Function.comp_apply, vecSymmCLM_apply, map_sub, ContinuousLinearMap.comp_apply]

section VectorizedJacobian

variable {l m n p r : Type*}

/-- **Roth Vectorization Jacobian Theorem**: if `f : Matrix m n ℝ → Matrix l p ℝ` is Fréchet
differentiable at `A` with derivative `dX ↦ P * dX * Q`, then its vectorized coordinate Jacobian
equals `Qᵀ ⊗ₖ P`. -/
theorem matrixCoordJac_of_hasFDerivAt [Finite l] [Fintype m] [Fintype n] [Finite p]
    [DecidableEq n] [DecidableEq m]
    {f : Matrix m n ℝ → Matrix l p ℝ} {L : Matrix m n ℝ →L[ℝ] Matrix l p ℝ}
    {A : Matrix m n ℝ} (hf : HasFDerivAt f L A)
    (P : Matrix l m ℝ) (Q : Matrix n p ℝ) (hL : ∀ dX, L dX = P * dX * Q) :
    matrixCoordJac f A = Qᵀ ⊗ₖ P := by
  cases nonempty_fintype l
  cases nonempty_fintype p
  let g : (n × m → ℝ) → (p × l → ℝ) :=
    fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec
  have hsymm : (Matrix.vecLinearEquiv ℝ).symm A.vec = A :=
    Matrix.vecLinearEquiv_symm_vec ℝ A
  have hf' : HasFDerivAt f L ((Matrix.vecLinearEquiv ℝ).symm A.vec) := by
    rw [hsymm]; exact hf
  have hg_fderiv : HasFDerivAt g ((vecCLM l p).comp (L.comp (vecSymmCLM m n))) A.vec :=
    hasFDerivAt_matrix_vec (hasFDerivAt_comp_vecSymm hf')
  have hmul : ∀ v : n × m → ℝ,
      coordJacobian g A.vec *ᵥ v = (Qᵀ ⊗ₖ P) *ᵥ v := by
    intro v
    rw [coordJacobian_mulVec hg_fderiv.differentiableAt v, hg_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, vecCLM_apply, vecSymmCLM_apply, hL]
    have hX := Matrix.vec_vecLinearEquiv_symm ℝ v
    conv_rhs => rw [← hX, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  ext ij kl
  have hsingle := congr_fun (hmul (Pi.single kl 1)) ij
  simpa [matrixCoordJac_def, g, Matrix.mulVec, dotProduct, Pi.single_apply] using hsingle

/-- Linear-combination version of the Roth Jacobian theorem for derivatives of the form
`dX ↦ ∑ s ∈ t, P s * dX * Q s`. -/
theorem matrixCoordJac_of_hasFDerivAt_sum [Finite l] [Fintype m] [Fintype n] [Finite p]
    [DecidableEq n] [DecidableEq m] {ι : Type*} (t : Finset ι)
    {f : Matrix m n ℝ → Matrix l p ℝ} {L : Matrix m n ℝ →L[ℝ] Matrix l p ℝ}
    {A : Matrix m n ℝ} (hf : HasFDerivAt f L A)
    (P : ι → Matrix l m ℝ) (Q : ι → Matrix n p ℝ)
    (hL : ∀ dX, L dX = ∑ s ∈ t, P s * dX * Q s) :
    matrixCoordJac f A = ∑ s ∈ t, (Q s)ᵀ ⊗ₖ P s := by
  cases nonempty_fintype l
  cases nonempty_fintype p
  let g : (n × m → ℝ) → (p × l → ℝ) :=
    fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec
  have hsymm : (Matrix.vecLinearEquiv ℝ).symm A.vec = A :=
    Matrix.vecLinearEquiv_symm_vec ℝ A
  have hf' : HasFDerivAt f L ((Matrix.vecLinearEquiv ℝ).symm A.vec) := by
    rw [hsymm]; exact hf
  have hg_fderiv : HasFDerivAt g ((vecCLM l p).comp (L.comp (vecSymmCLM m n))) A.vec :=
    hasFDerivAt_matrix_vec (hasFDerivAt_comp_vecSymm hf')
  have hmul : ∀ v : n × m → ℝ,
      coordJacobian g A.vec *ᵥ v = (∑ s ∈ t, (Q s)ᵀ ⊗ₖ P s) *ᵥ v := by
    intro v
    rw [coordJacobian_mulVec hg_fderiv.differentiableAt v, hg_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, vecCLM_apply, vecSymmCLM_apply, hL,
      Matrix.vec_sum, Matrix.sum_mulVec]
    have hX := Matrix.vec_vecLinearEquiv_symm ℝ v
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_rhs => rw [← hX, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  ext ij kl
  have hsingle := congr_fun (hmul (Pi.single kl 1)) ij
  simpa [matrixCoordJac_def, g, Matrix.mulVec, dotProduct, Pi.single_apply] using hsingle

/-- Vectorized Jacobian of left matrix multiplication `X ↦ P * X` equals `1 ⊗ₖ P`. -/
theorem matrixCoordJac_mul_left [Finite l] [Fintype m] [Finite n]
    [DecidableEq n] [DecidableEq m] (P : Matrix l m ℝ) (A : Matrix m n ℝ) :
    matrixCoordJac (fun X : Matrix m n ℝ ↦ P * X) A =
      (1 : Matrix n n ℝ) ⊗ₖ P := by
  cases nonempty_fintype l
  cases nonempty_fintype n
  have hL : HasFDerivAt (fun X : Matrix m n ℝ ↦ P * X) (mulLeftCLM l m n P) A :=
    (mulLeftCLM l m n P).hasFDerivAt
  simpa using matrixCoordJac_of_hasFDerivAt hL P (1 : Matrix n n ℝ) fun dX ↦ by simp

/-- Vectorized Jacobian of right matrix multiplication `X ↦ X * Q` equals `Qᵀ ⊗ₖ 1`. -/
theorem matrixCoordJac_mul_right [Finite m] [Fintype n] [Finite p]
    [DecidableEq n] [DecidableEq m] (Q : Matrix n p ℝ) (A : Matrix m n ℝ) :
    matrixCoordJac (fun X : Matrix m n ℝ ↦ X * Q) A =
      Qᵀ ⊗ₖ (1 : Matrix m m ℝ) := by
  cases nonempty_fintype m
  cases nonempty_fintype p
  have hL : HasFDerivAt (fun X : Matrix m n ℝ ↦ X * Q) (mulRightCLM m n p Q) A :=
    (mulRightCLM m n p Q).hasFDerivAt
  simpa using matrixCoordJac_of_hasFDerivAt hL (1 : Matrix m m ℝ) Q fun dX ↦ by simp

/-- Vectorized Jacobian of congruence `X ↦ P * X * Pᵀ` equals `P ⊗ₖ P`. -/
theorem matrixCoordJac_congruence [Finite l] [Fintype n] [DecidableEq n]
    (P : Matrix l n ℝ) (A : Matrix n n ℝ) :
    matrixCoordJac (fun X : Matrix n n ℝ ↦ P * X * Pᵀ) A = P ⊗ₖ P := by
  let T : Matrix n n ℝ →L[ℝ] Matrix l l ℝ :=
    (mulRightCLM l n l Pᵀ).comp (mulLeftCLM l n n P)
  have hL : HasFDerivAt (fun X : Matrix n n ℝ ↦ P * X * Pᵀ) T A := T.hasFDerivAt
  have hres := matrixCoordJac_of_hasFDerivAt hL P Pᵀ fun dX ↦ by
    simp [T, mulRightCLM_apply, mulLeftCLM_apply]
  simpa [Matrix.transpose_transpose] using hres

/-- Vectorized Jacobian of matrix inversion `X ↦ X⁻¹` at an invertible matrix `A` equals
`-((A⁻¹)ᵀ ⊗ₖ A⁻¹)`. -/
theorem matrixCoordJac_inv [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hunit : IsUnit A) :
    matrixCoordJac (fun X : Matrix n n ℝ ↦ X⁻¹) A = -((A⁻¹)ᵀ ⊗ₖ A⁻¹) := by
  have hinv := hasFDerivAt_matrix_inv hunit
  have hres := matrixCoordJac_of_hasFDerivAt hinv (-A⁻¹) A⁻¹ fun dX ↦ by simp
  rw [hres]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

/-- Vectorized Jacobian of the matrix-vector action `X ↦ (P * X * Q) *ᵥ y` equals
`Matrix.rowVecKronecker (Q *ᵥ y) P`. -/
theorem matrixVecActionJac_of_hasFDerivAt [Finite l] [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    {f : Matrix m n ℝ → (l → ℝ)} {L : Matrix m n ℝ →L[ℝ] (l → ℝ)}
    {A : Matrix m n ℝ} (hf : HasFDerivAt f L A)
    (P : Matrix l m ℝ) (Q : Matrix n p ℝ) (y : p → ℝ)
    (hL : ∀ dX, L dX = (P * dX * Q) *ᵥ y) :
    matrixVecActionJac f A = Matrix.rowVecKronecker (Q *ᵥ y) P := by
  cases nonempty_fintype l
  let g : (n × m → ℝ) → (l → ℝ) := fun v ↦ f ((Matrix.vecLinearEquiv ℝ).symm v)
  have hsymm : (Matrix.vecLinearEquiv ℝ).symm A.vec = A :=
    Matrix.vecLinearEquiv_symm_vec ℝ A
  have hf' : HasFDerivAt f L ((Matrix.vecLinearEquiv ℝ).symm A.vec) := by
    rw [hsymm]; exact hf
  have hg_fderiv : HasFDerivAt g (L.comp (vecSymmCLM m n)) A.vec :=
    hasFDerivAt_comp_vecSymm hf'
  have hmul : ∀ v : n × m → ℝ,
      coordJacobian g A.vec *ᵥ v = Matrix.rowVecKronecker (Q *ᵥ y) P *ᵥ v := by
    intro v
    rw [coordJacobian_mulVec hg_fderiv.differentiableAt v, hg_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, vecSymmCLM_apply, hL]
    have hX := Matrix.vec_vecLinearEquiv_symm ℝ v
    conv_rhs => rw [← hX, Matrix.rowVecKronecker_mulVec_vec, Matrix.mulVec_mulVec]
  ext i kl
  have hsingle := congr_fun (hmul (Pi.single kl 1)) i
  simpa [matrixVecActionJac_def, g, Matrix.mulVec, dotProduct, Pi.single_apply] using hsingle

/-- Composite chain rule for `g ∘ f` in vectorized matrix coordinates:
`coordJacobian (fun v ↦ g (f (vec⁻¹ v)).vec) A.vec`
`= coordJacobian g (f A).vec * matrixCoordJac f A`. -/
theorem coordJacobian_comp_matrixVec [Fintype l] [Finite m] [Finite n] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [DecidableEq p] [Finite r]
    {f : Matrix m n ℝ → Matrix l p ℝ} {g : (p × l → ℝ) → (r → ℝ)} {A : Matrix m n ℝ}
    (hf : DifferentiableAt ℝ f A) (hg : DifferentiableAt ℝ g (f A).vec) :
    coordJacobian (fun v ↦ g (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec) A.vec =
      coordJacobian g (f A).vec * matrixCoordJac f A := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hsymm : (Matrix.vecLinearEquiv ℝ).symm A.vec = A :=
    Matrix.vecLinearEquiv_symm_vec ℝ A
  have hf' : HasFDerivAt f (fderiv ℝ f ((Matrix.vecLinearEquiv ℝ).symm A.vec))
      ((Matrix.vecLinearEquiv ℝ).symm A.vec) := by
    rw [hsymm]; exact hf.hasFDerivAt
  have hf_vec : DifferentiableAt ℝ
      (fun v ↦ (f ((Matrix.vecLinearEquiv ℝ).symm v)).vec) A.vec :=
    (hasFDerivAt_matrix_vec (hasFDerivAt_comp_vecSymm hf')).differentiableAt
  have hg' : DifferentiableAt ℝ g (f ((Matrix.vecLinearEquiv ℝ).symm A.vec)).vec := by
    rw [hsymm]; exact hg
  have hcomp := coordJacobian_comp hf_vec hg'
  rw [hsymm] at hcomp
  exact hcomp

/-- Composite chain rule for `g ∘ f` when `g : Matrix l p ℝ → (r → ℝ)`:
`matrixVecActionJac (g ∘ f) A = matrixVecActionJac g (f A) * matrixCoordJac f A`. -/
theorem matrixVecActionJac_comp [Fintype l] [Finite m] [Finite n] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [DecidableEq p] [Finite r]
    {f : Matrix m n ℝ → Matrix l p ℝ} {g : Matrix l p ℝ → (r → ℝ)} {A : Matrix m n ℝ}
    (hf : DifferentiableAt ℝ f A) (hg : DifferentiableAt ℝ g (f A)) :
    matrixVecActionJac (fun X ↦ g (f X)) A = matrixVecActionJac g (f A) * matrixCoordJac f A := by
  let gv : (p × l → ℝ) → (r → ℝ) := fun w ↦ g ((Matrix.vecLinearEquiv ℝ).symm w)
  have hsymm_fA : (Matrix.vecLinearEquiv ℝ).symm (f A).vec = f A :=
    Matrix.vecLinearEquiv_symm_vec ℝ (f A)
  have hg' : HasFDerivAt g (fderiv ℝ g ((Matrix.vecLinearEquiv ℝ).symm (f A).vec))
      ((Matrix.vecLinearEquiv ℝ).symm (f A).vec) := by
    rw [hsymm_fA]; exact hg.hasFDerivAt
  have hgv : DifferentiableAt ℝ gv (f A).vec :=
    (hasFDerivAt_comp_vecSymm hg').differentiableAt
  simpa [matrixVecActionJac, gv, Function.comp_def] using
    coordJacobian_comp_matrixVec hf hgv

end VectorizedJacobian

/-! ### 4. Block Lower-Bidiagonal Adjoint Systems and Backward Sweep -/

section BlockBidiagonalPure

variable {B : Type*}

/-- Blockwise transpose of a block matrix `M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)`,
transposing both outer block indices and inner `B × B` blocks. -/
def blockTransposeVec (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) :
    Matrix (Fin N) (Fin N) (Matrix B B ℝ) :=
  Matrix.of fun p q ↦ (M q p)ᵀ

lemma blockTransposeVec_def (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) :
    blockTransposeVec N M = Matrix.of fun p q ↦ (M q p)ᵀ := rfl

@[simp, grind =] lemma blockTransposeVec_apply (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) (p q : Fin N) :
    blockTransposeVec N M p q = (M q p)ᵀ := rfl

@[simp] lemma blockTransposeVec_one [DecidableEq B] (N : ℕ) :
    blockTransposeVec N (1 : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) = 1 := by
  ext p q i j
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.one_apply, eq_comm]
  · simp [hpq, Ne.symm hpq]

/-- Flattening linear equivalence `(Fin N → B → ℝ) ≃ₗ[ℝ] (Fin N × B → ℝ)`. -/
def blockFlattenEquiv (N : ℕ) (B : Type*) :
    (Fin N → B → ℝ) ≃ₗ[ℝ] (Fin N × B → ℝ) where
  toFun x pb := x pb.1 pb.2
  invFun y p b := y (p, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma blockFlattenEquiv_apply (N : ℕ) (x : Fin N → B → ℝ) (p : Fin N) (b : B) :
    blockFlattenEquiv N B x (p, b) = x p b := rfl

@[simp, grind =] lemma blockFlattenEquiv_symm_apply (N : ℕ) (y : Fin N × B → ℝ)
    (p : Fin N) (b : B) : (blockFlattenEquiv N B).symm y p b = y (p, b) := rfl

/-- Flattened matrix corresponding to a block matrix `M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)`. -/
def blockFlattenMatrix (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) :
    Matrix (Fin N × B) (Fin N × B) ℝ :=
  Matrix.of fun pi qj ↦ M pi.1 qj.1 pi.2 qj.2

@[simp, grind =] lemma blockFlattenMatrix_apply (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) (pi qj : Fin N × B) :
    blockFlattenMatrix N M pi qj = M pi.1 qj.1 pi.2 qj.2 := rfl

@[simp] lemma blockFlattenMatrix_transpose (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) :
    (blockFlattenMatrix N M)ᵀ = blockFlattenMatrix N (blockTransposeVec N M) := by
  ext ⟨p, i⟩ ⟨q, j⟩; rfl

end BlockBidiagonalPure

section BlockBidiagonalAdjoint

variable {B : Type*} [Fintype B]

/-- Block matrix-vector product `M *ᵥ x` for a block matrix
`M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)` and block vector `x : Fin N → (B → ℝ)`. -/
def blockVecMulVec (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ))
    (x : Fin N → (B → ℝ)) : Fin N → (B → ℝ) :=
  fun p ↦ ∑ q : Fin N, M p q *ᵥ x q

lemma blockVecMulVec_def (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ))
    (x : Fin N → (B → ℝ)) :
    blockVecMulVec N M x = fun p ↦ ∑ q : Fin N, M p q *ᵥ x q := rfl

@[simp, grind =] lemma blockVecMulVec_apply (N : ℕ) (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ))
    (x : Fin N → (B → ℝ)) (p : Fin N) :
    blockVecMulVec N M x p = ∑ q : Fin N, M p q *ᵥ x q := rfl

theorem blockTransposeVec_mul (N : ℕ)
    (M₁ M₂ : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) :
    blockTransposeVec N (M₁ * M₂) = blockTransposeVec N M₂ * blockTransposeVec N M₁ := by
  ext p q
  simp only [blockTransposeVec_apply, Matrix.mul_apply, Matrix.transpose_sum, Matrix.transpose_mul]

@[simp] lemma blockVecMulVec_one [DecidableEq B] (N : ℕ) (x : Fin N → (B → ℝ)) :
    blockVecMulVec N (1 : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) x = x := by
  ext p i
  rw [blockVecMulVec_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp.symm]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

theorem blockVecMulVec_mul (N : ℕ) (M₁ M₂ : Matrix (Fin N) (Fin N) (Matrix B B ℝ))
    (x : Fin N → (B → ℝ)) :
    blockVecMulVec N (M₁ * M₂) x = blockVecMulVec N M₁ (blockVecMulVec N M₂ x) := by
  ext p i
  simp only [blockVecMulVec_apply, Matrix.mul_apply, Matrix.sum_mulVec, Finset.sum_apply,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_sum]
  rw [Finset.sum_comm]

theorem blockFlattenMatrix_mulVec (N : ℕ)
    (M : Matrix (Fin N) (Fin N) (Matrix B B ℝ)) (x : Fin N → B → ℝ) :
    blockFlattenMatrix N M *ᵥ blockFlattenEquiv N B x =
      blockFlattenEquiv N B (blockVecMulVec N M x) := by
  ext ⟨p, i⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockVecMulVec_apply]

/-- Backward adjoint sweep solving `ψ k = rhs k - (A_sub (k + 1))ᵀ *ᵥ ψ (k + 1)` from `N - 1`
down to `0`, computing the unique solution to `(blockBidiag N A_sub)ᵀ *ᵥ ψ = rhs`. -/
def adjointSweepBackward (N : ℕ) (A_sub : ℕ → Matrix B B ℝ) (rhs : Fin N → B → ℝ)
    (p : Fin N) : B → ℝ :=
  Nat.rec (motive := fun _ ↦ (k : ℕ) → k < N → B → ℝ)
    (fun k hk ↦ rhs ⟨k, hk⟩)
    (fun _ ih k hk ↦
      if hsucc : k + 1 < N then
        rhs ⟨k, hk⟩ - (A_sub (k + 1))ᵀ *ᵥ ih (k + 1) hsucc
      else
        rhs ⟨k, hk⟩)
    (N - 1 - p.val) p.val p.isLt

lemma adjointSweepBackward_def (N : ℕ) (A_sub : ℕ → Matrix B B ℝ) (rhs : Fin N → B → ℝ) :
    adjointSweepBackward N A_sub rhs = fun p ↦
      Nat.rec (motive := fun _ ↦ (k : ℕ) → k < N → B → ℝ)
        (fun k hk ↦ rhs ⟨k, hk⟩)
        (fun _ ih k hk ↦
          if hsucc : k + 1 < N then
            rhs ⟨k, hk⟩ - (A_sub (k + 1))ᵀ *ᵥ ih (k + 1) hsucc
          else
            rhs ⟨k, hk⟩)
        (N - 1 - p.val) p.val p.isLt := rfl

/-- At the final time step `p.val + 1 = N`, `adjointSweepBackward` returns `rhs p`. -/
@[simp, grind =] lemma adjointSweepBackward_last (N : ℕ) (A_sub : ℕ → Matrix B B ℝ)
    (rhs : Fin N → B → ℝ) {p : Fin N} (hp : p.val + 1 = N) :
    adjointSweepBackward N A_sub rhs p = rhs p := by
  have hd : N - 1 - p.val = 0 := by omega
  rw [adjointSweepBackward, hd]
  rfl

/-- Backward recurrence step of `adjointSweepBackward` for `p.val + 1 < N`. -/
lemma adjointSweepBackward_step (N : ℕ) (A_sub : ℕ → Matrix B B ℝ) (rhs : Fin N → B → ℝ)
    {p : Fin N} (hp : p.val + 1 < N) :
    adjointSweepBackward N A_sub rhs p =
      rhs p - (A_sub (p.val + 1))ᵀ *ᵥ adjointSweepBackward N A_sub rhs ⟨p.val + 1, hp⟩ := by
  let d : ℕ := N - 1 - (p.val + 1)
  have hd : N - 1 - p.val = d + 1 := by dsimp [d]; omega
  rw [adjointSweepBackward, hd]
  dsimp only
  rw [dite_eq_left hp]
  rfl

/-- Explicit row evaluation of `(blockTransposeVec N (Matrix.blockBidiag N A_sub)) *ᵥ ψ`. -/
theorem blockVecMulVec_transpose_blockBidiag_apply [DecidableEq B] (N : ℕ)
    (A_sub : ℕ → Matrix B B ℝ) (ψ : Fin N → B → ℝ) (p : Fin N) :
    blockVecMulVec N (blockTransposeVec N (Matrix.blockBidiag N A_sub)) ψ p =
      ψ p + if h : p.val + 1 < N then (A_sub (p.val + 1))ᵀ *ᵥ ψ ⟨p.val + 1, h⟩ else 0 := by
  rw [blockVecMulVec_apply]
  by_cases hsucc : p.val + 1 < N
  · let p_succ : Fin N := ⟨p.val + 1, hsucc⟩
    have hne : p_succ ≠ p := fun h ↦ by
      have := congrArg Fin.val h; dsimp [p_succ] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p_succ⟩)]
    have hrest : ∑ q ∈ (Finset.univ.erase p).erase p_succ,
        blockTransposeVec N (Matrix.blockBidiag N A_sub) p q *ᵥ ψ q = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hq
      have h1 : q.val ≠ p.val := fun h ↦ hq.2.1 (Fin.ext h)
      have h2 : q.val ≠ p.val + 1 := fun h ↦ hq.1 (Fin.ext (by dsimp [p_succ]; omega))
      simp [blockTransposeVec_apply, Matrix.blockBidiag_apply_of_ne N A_sub h1 h2]
    rw [hrest, add_zero, blockTransposeVec_apply, Matrix.blockBidiag_apply_diag,
      Matrix.transpose_one, Matrix.one_mulVec, blockTransposeVec_apply,
      Matrix.blockBidiag_apply_subdiag N A_sub (p := p_succ) (q := p) rfl, dite_eq_left hsucc]
  · rw [Finset.sum_eq_single p]
    · simp [blockTransposeVec_apply, hsucc]
    · intro q _ hqp
      have h1 : q.val ≠ p.val := fun h ↦ hqp (Fin.ext h)
      have h2 : q.val ≠ p.val + 1 := by omega
      simp [blockTransposeVec_apply, Matrix.blockBidiag_apply_of_ne N A_sub h1 h2]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- **Unique Backward-Sweep Characterization**: `ψ` solves the transposed block lower-bidiagonal
system `(blockBidiag N A_sub)ᵀ *ᵥ ψ = rhs` if and only if `ψ = adjointSweepBackward N A_sub rhs`.
-/
theorem blockVecMulVec_transpose_blockBidiag_eq_iff [DecidableEq B] (N : ℕ)
    (A_sub : ℕ → Matrix B B ℝ) (ψ rhs : Fin N → B → ℝ) :
    blockVecMulVec N (blockTransposeVec N (Matrix.blockBidiag N A_sub)) ψ = rhs ↔
      ψ = adjointSweepBackward N A_sub rhs := by
  constructor
  · intro heq
    ext p i
    suffices h : ∀ d : ℕ, ∀ q : Fin N, N - 1 - q.val = d →
        ψ q = adjointSweepBackward N A_sub rhs q by
      exact congr_fun (h (N - 1 - p.val) p rfl) i
    intro d
    induction d with
    | zero =>
      intro q hq
      have hlast : q.val + 1 = N := by omega
      have hrow := congr_fun heq q
      rw [blockVecMulVec_transpose_blockBidiag_apply, dite_eq_right (by omega), add_zero] at hrow
      rw [hrow, adjointSweepBackward_last N A_sub rhs hlast]
    | succ d ih =>
      intro q hq
      have hsucc : q.val + 1 < N := by omega
      let q_next : Fin N := ⟨q.val + 1, hsucc⟩
      have hih : ψ q_next = adjointSweepBackward N A_sub rhs q_next :=
        ih q_next (by dsimp [q_next]; omega)
      have hrow := congr_fun heq q
      rw [blockVecMulVec_transpose_blockBidiag_apply, dite_eq_left hsucc] at hrow
      have hsolve : ψ q = rhs q - (A_sub (q.val + 1))ᵀ *ᵥ ψ q_next := eq_sub_of_add_eq hrow
      rw [hsolve, hih, adjointSweepBackward_step N A_sub rhs hsucc]
  · intro hψ
    subst hψ
    ext p i
    rw [blockVecMulVec_transpose_blockBidiag_apply]
    by_cases hsucc : p.val + 1 < N
    · rw [dite_eq_left hsucc, adjointSweepBackward_step N A_sub rhs hsucc]
      simp
    · have hlast : p.val + 1 = N := by omega
      rw [dite_eq_right hsucc, adjointSweepBackward_last N A_sub rhs hlast]
      simp

/-- The backward adjoint sweep agrees with multiplying `rhs` by the transpose of the explicit
block lower-bidiagonal inverse `Matrix.blockBidiagInv N A_sub`. -/
theorem adjointSweepBackward_eq_blockBidiagInv [DecidableEq B] (N : ℕ)
    (A_sub : ℕ → Matrix B B ℝ) (rhs : Fin N → B → ℝ) :
    adjointSweepBackward N A_sub rhs =
      blockVecMulVec N (blockTransposeVec N (Matrix.blockBidiagInv N A_sub)) rhs := by
  symm
  rw [← blockVecMulVec_transpose_blockBidiag_eq_iff, ← blockVecMulVec_mul, ← blockTransposeVec_mul,
    Matrix.blockBidiagInv_mul_blockBidiag, blockTransposeVec_one, blockVecMulVec_one]

/-- Flattened equivalence for block lower-bidiagonal adjoint systems: solving
`(blockFlattenMatrix N (blockBidiag N A_sub))ᵀ *ᵥ ψ_flat = rhs_flat` is equivalent to `ψ_flat`
being the flattened `adjointSweepBackward`. -/
theorem blockFlattenMatrix_transpose_blockBidiag_mulVec_eq_iff [DecidableEq B] (N : ℕ)
    (A_sub : ℕ → Matrix B B ℝ) (ψ_flat rhs_flat : Fin N × B → ℝ) :
    (blockFlattenMatrix N (Matrix.blockBidiag N A_sub))ᵀ *ᵥ ψ_flat = rhs_flat ↔
      ψ_flat = blockFlattenEquiv N B
        (adjointSweepBackward N A_sub ((blockFlattenEquiv N B).symm rhs_flat)) := by
  let ψ : Fin N → B → ℝ := (blockFlattenEquiv N B).symm ψ_flat
  let rhs : Fin N → B → ℝ := (blockFlattenEquiv N B).symm rhs_flat
  have hψ : ψ_flat = blockFlattenEquiv N B ψ :=
    ((blockFlattenEquiv N B).apply_symm_apply ψ_flat).symm
  have hrhs : rhs_flat = blockFlattenEquiv N B rhs :=
    ((blockFlattenEquiv N B).apply_symm_apply rhs_flat).symm
  conv_lhs => rw [hψ, hrhs, blockFlattenMatrix_transpose, blockFlattenMatrix_mulVec]
  rw [((blockFlattenEquiv N B).injective).eq_iff,
    blockVecMulVec_transpose_blockBidiag_eq_iff, hψ, ((blockFlattenEquiv N B).injective).eq_iff]

end BlockBidiagonalAdjoint

/-! ### 5. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: at the invertible upper-triangular matrix `[[1, 2], [0, 1]]`,
the vectorized coordinate Jacobian of matrix inversion equals `-((A⁻¹)ᵀ ⊗ₖ A⁻¹)` and is
nontrivial (nonzero at entry `((0, 0), (0, 1))`). -/
theorem exists_matrixCoordJac_inv_fin2 :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧
      matrixCoordJac (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X⁻¹) A = -((A⁻¹)ᵀ ⊗ₖ A⁻¹) ∧
      matrixCoordJac (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X⁻¹) A (0, 0) (0, 1) ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => 0 | 1, 1 => 1
  have hmul : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply]
  have hdet : IsUnit A.det := by
    have hdet1 : A.det = 1 := by simp [A, Matrix.det_fin_two]
    rw [hdet1]; exact isUnit_one
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  have hAinv : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hmul
  refine ⟨A, hunit, matrixCoordJac_inv hunit, ?_⟩
  rw [matrixCoordJac_inv hunit, hAinv]
  simp [Ainv, Matrix.kroneckerMap_apply]

/-- Non-vacuity witness on `Fin 2`: a coupled `2`-stage block lower-bidiagonal adjoint system
admits a unique nonzero solution computed identically by `adjointSweepBackward` and
`Matrix.blockBidiagInv`. -/
theorem exists_adjointSweepBackward_fin2 :
    ∃ (A_sub : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (rhs ψ : Fin 2 → Fin 2 → ℝ),
      A_sub 1 ≠ 0 ∧
      blockVecMulVec 2 (blockTransposeVec 2 (Matrix.blockBidiag 2 A_sub)) ψ = rhs ∧
      ψ = adjointSweepBackward 2 A_sub rhs ∧
      ψ = blockVecMulVec 2 (blockTransposeVec 2 (Matrix.blockBidiagInv 2 A_sub)) rhs ∧
      ψ 0 ≠ rhs 0 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 3
  let A_sub : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S
  let rhs : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let ψ := adjointSweepBackward 2 A_sub rhs
  have hS_ne : A_sub 1 ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [A_sub, S] at h00
  have hsol : blockVecMulVec 2 (blockTransposeVec 2 (Matrix.blockBidiag 2 A_sub)) ψ = rhs :=
    (blockVecMulVec_transpose_blockBidiag_eq_iff 2 A_sub ψ rhs).mpr rfl
  have hinv : ψ = blockVecMulVec 2 (blockTransposeVec 2 (Matrix.blockBidiagInv 2 A_sub)) rhs :=
    adjointSweepBackward_eq_blockBidiagInv 2 A_sub rhs
  have hstep : ψ 0 ≠ rhs 0 := by
    have h0 := adjointSweepBackward_step 2 A_sub rhs (p := (0 : Fin 2)) (by decide)
    have hlast : adjointSweepBackward 2 A_sub rhs ⟨1, by decide⟩ = rhs ⟨1, by decide⟩ :=
      adjointSweepBackward_last 2 A_sub rhs (p := (⟨1, by decide⟩ : Fin 2)) rfl
    intro heq
    have hval := congr_fun heq 0
    have hstep0 := congr_fun h0 0
    change ψ 0 0 = _ at hstep0
    simp only [Fin.val_zero, zero_add] at hstep0
    rw [hlast] at hstep0
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      A_sub, S, rhs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hstep0
    simp only [rhs, Matrix.cons_val_zero] at hval
    linarith [hval]
  exact ⟨A_sub, rhs, ψ, hS_ne, hsol, rfl, hinv, hstep⟩

end Witnesses

end AdjointSensitivity
