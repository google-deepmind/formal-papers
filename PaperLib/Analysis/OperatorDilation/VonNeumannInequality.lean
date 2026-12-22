/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Analysis.OperatorDilation.HerglotzNaimark
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary

/-!
# Matrix Norm on `C(X, ℂ)`, Matrix-Valued von Neumann Inequality, and Disk Polynomial Algebra

This module develops the canonical operator space norm on commutative C⋆-algebras `C(X, ℂ)`,
the matrix-valued von Neumann inequality for unitary operators and contractions on complex Hilbert
spaces, and the operator-algebra realization of `(ℂ[z], ‖·‖_{closedBall 0 1})`:

1. **Exact matrix norm on `C(X, ℂ)`** (`CStarAlgebra`):
   For any compact topological space `X`, the diagonal multiplication representation
   `CStarAlgebra.diagMulContinuousMap : C(X, ℂ) →⋆ₐ[ℂ] (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))` is faithful,
   yielding the exact matrix norm formula `CStarAlgebra.matrixNorm_continuousMap_eq`:
   `OperatorSpace.matrixNorm ℂ m n F = ⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ f x)` when `X` is
   nonempty, and `0` when `X` is empty (`CStarAlgebra.matrixNorm_continuousMap_of_isEmpty`).
2. **Matrix-valued von Neumann inequality** (`OperatorDilation`):
   For every unitary operator `U : K ≃ₗᵢ[ℂ] K` on a complex Hilbert space `K`, restricting
   continuous functions on `Circle` to `spectrum ℂ U` and applying the continuous functional
   calculus yields a unital `⋆`-homomorphism `C(Circle, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)` extending
   `p ↦ Polynomial.aeval U p`, which is a complete contraction
   (`OperatorDilation.matrixNorm_aeval_unitary_le_circle`,
   `OperatorDilation.matrixNorm_aeval_unitary_le_closedBall`). Combining this with Sz.-Nagy's
   unitary dilation (`OperatorDilation.szNagy_unitary_dilation`) proves the matrix-valued von
   Neumann inequality for arbitrary Hilbert-space contractions `‖T‖ ≤ 1`
   (`OperatorDilation.matrixNorm_aeval_contraction_le_circle`,
   `OperatorDilation.matrixNorm_aeval_contraction_le_closedBall`).
3. **Operator-algebra realization of `(ℂ[z], ‖·‖_{closedBall 0 1})`** (`OperatorDilation`):
   The algebra homomorphism `OperatorDilation.closedDiskPolyRep` embeds `Polynomial ℂ` faithfully as
   a unital subalgebra `OperatorDilation.closedDiskPolyOpAlg` of `B(ℓ²(closedBall 0 1, ℂ))` via
   `OperatorDilation.closedDiskPolyAlgEquiv`, realizing the closed-disk matrix sup-norms identically
   (`OperatorDilation.matrixNorm_closedDiskPolyRep_eq`,
   `OperatorDilation.norm_closedDiskPolyRep_eq`).
4. **Concrete `[Nontrivial]` witnesses** (`private`):
   Positive contraction witness `T = (1 / 2 : ℂ) • 1` and sharpness counterexample `T = (2 : ℂ) • 1`
   on `EuclideanSpace ℂ (Fin 2)`, together with nontriviality and matrix-norm computations on
   `closedDiskPolyOpAlg`.

## Main declarations

* `CStarAlgebra.diagMulContinuousMap`, `CStarAlgebra.injective_diagMulContinuousMap`,
  `CStarAlgebra.bddAbove_l2OpNorm_continuousMap`,
  `CStarAlgebra.matrixNorm_continuousMap_of_isEmpty`, `CStarAlgebra.matrixNorm_continuousMap_eq`.
* `OperatorDilation.matrixNorm_aeval_unitary_le_circle`,
  `OperatorDilation.matrixNorm_aeval_unitary_le_closedBall`,
  `OperatorDilation.matrixNorm_aeval_contraction_le_circle`,
  `OperatorDilation.matrixNorm_aeval_contraction_le_closedBall`.
* `OperatorDilation.closedDiskPolyRep`, `OperatorDilation.injective_closedDiskPolyRep`,
  `OperatorDilation.closedDiskPolyOpAlg`, `OperatorDilation.closedDiskPolyAlgEquiv`,
  `OperatorDilation.matrixNorm_closedDiskPolyRep_eq`, `OperatorDilation.norm_closedDiskPolyRep_eq`,
  `OperatorDilation.matrixNorm_aeval_contraction_le_closedDiskPolyRep`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix lp

/-! ### Section 1: Exact Matrix Norm on `C(X, ℂ)` via Diagonal Multiplication -/

namespace CStarAlgebra

section ContinuousMapMatrixNorm

/-- Diagonal multiplication `⋆`-representation of `C(X, ℂ)` on `ℓ²(X, ℂ)`, sending `f` to the
pointwise multiplication operator `ξ ↦ (fun x ↦ f x * ξ x)`. -/
@[expose] def diagMulContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    C(X, ℂ) →⋆ₐ[ℂ] (lp (fun _ : X ↦ ℂ) 2 →L[ℂ] lp (fun _ : X ↦ ℂ) 2) where
  toFun f :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦
          ⟨fun x ↦ f x * ξ x,
            Memℓp.mono ((lp.memℓp ξ).norm.const_mul ‖f‖) fun x ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)⟩
        map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add _ _ _)
        map_smul' := fun c _ ↦ lp.ext (funext fun x ↦ by
          change f x * (c * _) = c * (f x * _)
          ring) }
      ‖f‖
      fun ξ ↦ by
        have hmem : Memℓp (fun x ↦ f x * ξ x) 2 :=
          Memℓp.mono ((lp.memℓp ξ).norm.const_mul ‖f‖) fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)
        have hmono : ‖(⟨fun x ↦ f x * ξ x, hmem⟩ : lp (fun _ : X ↦ ℂ) 2)‖ ≤
            ‖(‖f‖ : ℂ) • ξ‖ :=
          lp.norm_mono (by norm_num) fun x ↦ by
            change ‖f x * ξ x‖ ≤ ‖((‖f‖ : ℂ) • ξ) x‖
            rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)
        refine hmono.trans_eq ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
  map_one' := by
    ext ξ x
    change (1 : C(X, ℂ)) x * ξ x = ξ x
    simp
  map_mul' f g := by
    ext ξ x
    change (f * g) x * ξ x = f x * (g x * ξ x)
    simp [mul_assoc]
  map_zero' := by
    ext ξ x
    change (0 : C(X, ℂ)) x * ξ x = (0 : lp (fun _ : X ↦ ℂ) 2) x
    simp
  map_add' f g := by
    ext ξ x
    change (f + g) x * ξ x = f x * ξ x + g x * ξ x
    simp [add_mul]
  commutes' c := by
    ext ξ x
    change (algebraMap ℂ C(X, ℂ) c) x * ξ x = (algebraMap ℂ _ c) * ξ x
    simp
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    change ⟪star (f x) * ξ x, η x⟫_ℂ = ⟪ξ x, f x * η x⟫_ℂ
    simp only [RCLike.inner_apply, map_mul, Complex.star_def, starRingEnd_self_apply]
    ring

/-- Definitional characterization of `CStarAlgebra.diagMulContinuousMap`. -/
theorem diagMulContinuousMap_def {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) (ξ : lp (fun _ : X ↦ ℂ) 2) :
    (diagMulContinuousMap f ξ : X → ℂ) = fun x ↦ f x * ξ x := rfl

/-- Pointwise evaluation of `CStarAlgebra.diagMulContinuousMap`. -/
@[simp, grind =]
theorem diagMulContinuousMap_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) (ξ : lp (fun _ : X ↦ ℂ) 2) (x : X) :
    diagMulContinuousMap f ξ x = f x * ξ x := rfl

/-- The diagonal multiplication representation `CStarAlgebra.diagMulContinuousMap` is faithful
(injective). -/
theorem injective_diagMulContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Function.Injective (diagMulContinuousMap (X := X)) := by
  classical
  intro f g h
  ext x
  have hx := congrArg (fun T : lp (fun _ : X ↦ ℂ) 2 →L[ℂ] lp (fun _ : X ↦ ℂ) 2 ↦
    T (lp.single 2 x (1 : ℂ)) x) h
  simpa [diagMulContinuousMap_apply, lp.single_apply] using hx

/-- On a compact space `X`, the pointwise Euclidean operator norms
`x ↦ Matrix.l2OpNorm (F.map fun f ↦ f x)` are bounded above for every matrix `F` over `C(X, ℂ)`.
-/
theorem bddAbove_l2OpNorm_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m n : ℕ} (F : Matrix (Fin m) (Fin n) C(X, ℂ)) :
    BddAbove (Set.range fun x : X ↦ Matrix.l2OpNorm (F.map fun f ↦ f x)) := by
  refine ⟨OperatorSpace.matrixNorm ℂ m n F, ?_⟩
  rintro _ ⟨x, rfl⟩
  let ev : C(X, ℂ) →⋆ₙₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom
  have hle :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
      (ev.isCompleteContraction_toContinuousLinearMap) m n F
  rw [OperatorSpace.matrixNorm_self, NonUnitalStarAlgHom.coe_toContinuousLinearMap] at hle
  exact hle

/-- On an empty compact space `X`, every matrix over `C(X, ℂ)` has operator-space matrix norm `0`.
-/
theorem matrixNorm_continuousMap_of_isEmpty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [IsEmpty X] (m n : ℕ) (F : Matrix (Fin m) (Fin n) C(X, ℂ)) :
    OperatorSpace.matrixNorm ℂ m n F = 0 := by
  have hF : F = 0 := by
    ext i j x
    exact isEmptyElim x
  rw [hF, OperatorSpace.matrixNorm_zero]

private lemma norm_blockCLM_diagMul_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {m n : ℕ} (F : Matrix (Fin m) (Fin n) C(X, ℂ)) :
    ‖ContinuousLinearMap.blockCLM (F.map (diagMulContinuousMap (X := X)))‖ ≤
      ⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ f x) := by
  set M : ℝ := ⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ f x)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hM : 0 ≤ M := (Matrix.l2OpNorm_nonneg _).trans
    (le_ciSup (bddAbove_l2OpNorm_continuousMap F) x₀)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let v : X → EuclideanSpace ℂ (Fin n) := fun x ↦ WithLp.toLp 2 fun j ↦ (ξ j) x
  have hv_sum : ∀ j : Fin n, Summable fun x : X ↦ ‖(ξ j) x‖ ^ 2 := fun j ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp (ξ j)).summable hp
  have hv_norm_sum : Summable fun x : X ↦ ‖v x‖ ^ 2 := by
    have hfun : (fun x : X ↦ ‖v x‖ ^ 2) = fun x : X ↦ ∑ j : Fin n, ‖(ξ j) x‖ ^ 2 :=
      funext fun x ↦ by simp [v, EuclideanSpace.norm_sq_eq]
    rw [hfun]
    exact summable_sum fun j _ ↦ hv_sum j
  have hξ_sq : ‖ξ‖ ^ 2 = ∑' x : X, ‖v x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : (∑ j : Fin n, ‖ξ j‖ ^ 2) = ∑ j : Fin n, ∑' x : X, ‖(ξ j) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp (ξ j)
    rw [h1, ← Summable.tsum_finsetSum fun j _ ↦ hv_sum j]
    exact tsum_congr fun x ↦ by simp [v, EuclideanSpace.norm_sq_eq]
  let B := ContinuousLinearMap.blockCLM (F.map (diagMulContinuousMap (X := X)))
  have hB_entry (i : Fin m) (x : X) :
      ((B ξ) i) x = (Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)).ofLp i := by
    rw [show (B ξ) i = ∑ j : Fin n, diagMulContinuousMap (F i j) (ξ j) from
      ContinuousLinearMap.blockCLM_apply _ ξ i, FunLike.coe_sum, Finset.sum_apply]
    simp [v, Matrix.mulVec, dotProduct]
  have hB_sum : ∀ i : Fin m, Summable fun x : X ↦ ‖((B ξ) i) x‖ ^ 2 := fun i ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ((B ξ) i)).summable hp
  have hB_out_sum :
      Summable fun x : X ↦ ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ^ 2 := by
    have hfun :
        (fun x : X ↦ ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ^ 2) =
          fun x : X ↦ ∑ i : Fin m, ‖((B ξ) i) x‖ ^ 2 :=
      funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hB_entry i x]
    rw [hfun]
    exact summable_sum fun i _ ↦ hB_sum i
  have hB_sq : ‖B ξ‖ ^ 2 =
      ∑' x : X, ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : (∑ i : Fin m, ‖(B ξ) i‖ ^ 2) = ∑ i : Fin m, ∑' x : X, ‖((B ξ) i) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp ((B ξ) i)
    rw [h1, ← Summable.tsum_finsetSum fun i _ ↦ hB_sum i]
    exact tsum_congr fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hB_entry i x]
  have hpt : ∀ x : X,
      ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ^ 2 ≤ M ^ 2 * ‖v x‖ ^ 2 := fun x ↦ by
    have hle1 : ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ≤
        Matrix.l2OpNorm (F.map fun f ↦ f x) * ‖v x‖ :=
      (Matrix.toEuclideanRectCLM (F.map fun f ↦ f x)).le_opNorm (v x)
    have hle2 : Matrix.l2OpNorm (F.map fun f ↦ f x) * ‖v x‖ ≤ M * ‖v x‖ :=
      mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_l2OpNorm_continuousMap F) x)
        (norm_nonneg (v x))
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr (hle1.trans hle2)
  calc ‖B ξ‖ ^ 2
      = ∑' x : X, ‖Matrix.toEuclideanRectCLM (F.map fun f ↦ f x) (v x)‖ ^ 2 := hB_sq
    _ ≤ ∑' x : X, M ^ 2 * ‖v x‖ ^ 2 :=
        hB_out_sum.tsum_le_tsum hpt (hv_norm_sum.mul_left (M ^ 2))
    _ = M ^ 2 * ∑' x : X, ‖v x‖ ^ 2 := tsum_mul_left
    _ = (M * ‖ξ‖) ^ 2 := by rw [← hξ_sq, mul_pow]

/-- **Exact operator-space matrix norm on `C(X, ℂ)`**: for any nonempty compact space `X` and
rectangular matrix `F : Matrix (Fin m) (Fin n) C(X, ℂ)`, the canonical C⋆-algebra matrix norm
equals `⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ f x)`. -/
theorem matrixNorm_continuousMap_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (m n : ℕ) (F : Matrix (Fin m) (Fin n) C(X, ℂ)) :
    OperatorSpace.matrixNorm ℂ m n F = ⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ f x) := by
  refine le_antisymm ?_ ?_
  · rw [← CStarAlgebra.matrixNorm_map_representation
        (diagMulContinuousMap (X := X)).toNonUnitalStarAlgHom injective_diagMulContinuousMap m n F,
      ContinuousLinearMap.matrixNorm_apply]
    exact norm_blockCLM_diagMul_le F
  · refine ciSup_le fun x ↦ ?_
    let ev : C(X, ℂ) →⋆ₙₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom
    have hle :=
      (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
        (ev.isCompleteContraction_toContinuousLinearMap) m n F
    rwa [OperatorSpace.matrixNorm_self, NonUnitalStarAlgHom.coe_toContinuousLinearMap] at hle

end ContinuousMapMatrixNorm

end CStarAlgebra

/-! ### Section 2: Matrix-Valued von Neumann Inequalities for Unitaries and Contractions -/

namespace OperatorDilation

section UnitaryAndContraction

private def polyEvalAlgHom {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) :
    Polynomial ℂ →ₐ[ℂ] C(X, ℂ) where
  toFun p := ⟨fun x ↦ p.eval (f x), p.continuous.comp f.continuous⟩
  map_one' := by ext x; simp
  map_mul' p q := by ext x; simp
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp
  commutes' c := by ext x; simp

private lemma polyEvalAlgHom_X {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) :
    polyEvalAlgHom f Polynomial.X = f := by
  ext x
  change Polynomial.eval (f x) Polynomial.X = f x
  simp

private lemma linearIsometryEquiv_mem_unitary' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have hadj : ContinuousLinearMap.adjoint (U : K →L[ℂ] K) = (U.symm : K →L[ℂ] K) :=
    ((ContinuousLinearMap.eq_adjoint_iff (U.symm : K →L[ℂ] K) (U : K →L[ℂ] K)).mpr fun a b ↦
      ((U.inner_map_map _ _).symm.trans (by simp))).symm
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint (U : K →L[ℂ] K) * U = 1 ∧
    (U : K →L[ℂ] K) * ContinuousLinearMap.adjoint (U : K →L[ℂ] K) = 1
  rw [hadj]
  constructor <;> ext x <;> simp

/-- **Matrix-valued von Neumann inequality for unitary operators (circle form)**: for any unitary
operator `U : K ≃ₗᵢ[ℂ] K` on a complex Hilbert space `K` and any polynomial matrix
`P : Matrix (Fin m) (Fin n) (Polynomial ℂ)`,
`‖[p_{ij}(U)]‖ ≤ sup_{z ∈ Circle} ‖[p_{ij}(z)]‖`. -/
theorem matrixNorm_aeval_unitary_le_circle {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) (m n : ℕ)
    (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval (U : K →L[ℂ] K) p) ≤
      ⨆ z : Circle, Matrix.l2OpNorm (P.map fun p ↦ p.eval (z : ℂ)) := by
  let U_clm : K →L[ℂ] K := U
  have hU_mem : U_clm ∈ unitary (K →L[ℂ] K) := linearIsometryEquiv_mem_unitary' U
  have hU_norm : IsStarNormal U_clm := isStarNormal_of_mem_unitary hU_mem
  have hU_spec : spectrum ℂ U_clm ⊆ Metric.sphere (0 : ℂ) 1 :=
    Unitary.spectrum_subset_circle ⟨U_clm, hU_mem⟩
  let ι : C(spectrum ℂ U_clm, Circle) :=
    ⟨fun z ↦ ⟨z.val, hU_spec z.property⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
  let φ : C(Circle, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    (cfcHom hU_norm).comp (ContinuousMap.compStarAlgHom' ℂ ℂ ι)
  let circleInc : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
  let polyToCircle : Polynomial ℂ →ₐ[ℂ] C(Circle, ℂ) := polyEvalAlgHom circleInc
  have hφ_comp : φ.toAlgHom.comp polyToCircle = Polynomial.aeval U_clm := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, StarAlgHom.coe_toAlgHom, Function.comp_apply, polyToCircle,
      polyEvalAlgHom_X, φ, StarAlgHom.comp_apply, ContinuousMap.compStarAlgHom'_apply]
    have hι : circleInc.comp ι = (ContinuousMap.id ℂ).restrict (spectrum ℂ U_clm) := by
      ext z
      rfl
    rw [hι, cfcHom_id hU_norm, Polynomial.aeval_X]
  have hmap : P.map (fun p ↦ Polynomial.aeval U_clm p) =
      (P.map polyToCircle).map φ.toNonUnitalStarAlgHom.toContinuousLinearMap :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, NonUnitalStarAlgHom.coe_toContinuousLinearMap]
      change Polynomial.aeval U_clm (P i j) = φ (polyToCircle (P i j))
      rw [← hφ_comp]
      rfl
  rw [hmap]
  have hcc :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
      (φ.toNonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap)
      m n (P.map polyToCircle)
  refine hcc.trans_eq ?_
  rw [CStarAlgebra.matrixNorm_continuousMap_eq]
  rfl

private lemma bddAbove_closedBall_l2OpNorm (m n : ℕ)
    (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    BddAbove (Set.range fun z : Metric.closedBall (0 : ℂ) 1 ↦
      Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val)) := by
  let polyToBall : Polynomial ℂ →ₐ[ℂ] C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
    polyEvalAlgHom ⟨Subtype.val, continuous_subtypeVal⟩
  exact CStarAlgebra.bddAbove_l2OpNorm_continuousMap (P.map polyToBall)

private lemma ciSup_circle_l2OpNorm_le_closedBall (m n : ℕ)
    (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    (⨆ z : Circle, Matrix.l2OpNorm (P.map fun p ↦ p.eval (z : ℂ))) ≤
      ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val) := by
  refine ciSup_le fun z ↦ ?_
  have hz : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr z.norm_coe.le
  exact le_ciSup (bddAbove_closedBall_l2OpNorm m n P) ⟨(z : ℂ), hz⟩

/-- **Matrix-valued von Neumann inequality for unitary operators (closed unit disk form)**: for any
unitary operator `U : K ≃ₗᵢ[ℂ] K` on a complex Hilbert space `K` and any polynomial matrix
`P : Matrix (Fin m) (Fin n) (Polynomial ℂ)`,
`‖[p_{ij}(U)]‖ ≤ sup_{|z| ≤ 1} ‖[p_{ij}(z)]‖`. -/
theorem matrixNorm_aeval_unitary_le_closedBall {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) (m n : ℕ)
    (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval (U : K →L[ℂ] K) p) ≤
      ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val) :=
  (matrixNorm_aeval_unitary_le_circle U m n P).trans
    (ciSup_circle_l2OpNorm_le_closedBall m n P)

private lemma matrixNorm_compression_le {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (I : H →ₗᵢ[ℂ] K) (m n : ℕ) (M : Matrix (Fin m) (Fin n) (K →L[ℂ] K)) :
    OperatorSpace.matrixNorm ℂ m n
        (M.map fun A ↦ I.toContinuousLinearMap.adjoint ∘L A ∘L I.toContinuousLinearMap) ≤
      OperatorSpace.matrixNorm ℂ m n M := by
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ContinuousLinearMap.blockCLM M))
    fun ξ ↦ ?_
  let ξK : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 fun j ↦ I (ξ j)
  have hξ : ‖ξK‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2, ξK]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change ‖I (ξ j)‖ ^ 2 = ‖ξ j‖ ^ 2
      rw [I.norm_map]
  have hI_norm : ‖I.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖I x‖ ≤ 1 * ‖x‖
      rw [one_mul, I.norm_map]
  have hIadj_norm : ‖I.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hI_norm
  have hcomp_pt : ∀ i : Fin m,
      ‖(ContinuousLinearMap.blockCLM
          (M.map fun A ↦ I.toContinuousLinearMap.adjoint ∘L A ∘L I.toContinuousLinearMap) ξ) i‖ ≤
        ‖(ContinuousLinearMap.blockCLM M ξK) i‖ := fun i ↦ by
    have heq :
        (ContinuousLinearMap.blockCLM
            (M.map fun A ↦ I.toContinuousLinearMap.adjoint ∘L A ∘L I.toContinuousLinearMap) ξ) i =
          I.toContinuousLinearMap.adjoint ((ContinuousLinearMap.blockCLM M ξK) i) := by
      simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, comp_apply, map_sum]
      rfl
    rw [heq]
    exact (I.toContinuousLinearMap.adjoint.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hIadj_norm)
  have hcomp_norm :
      ‖ContinuousLinearMap.blockCLM
          (M.map fun A ↦ I.toContinuousLinearMap.adjoint ∘L A ∘L I.toContinuousLinearMap) ξ‖ ≤
        ‖ContinuousLinearMap.blockCLM M ξK‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcomp_pt i)
  exact hcomp_norm.trans ((ContinuousLinearMap.blockCLM M).le_opNorm ξK |>.trans_eq (by rw [hξ]))

/-- **Matrix-valued von Neumann inequality for contractions (circle form)**: for any complex Hilbert
space `H`, any contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`), and any polynomial matrix
`P : Matrix (Fin m) (Fin n) (Polynomial ℂ)`,
`‖[p_{ij}(T)]‖ ≤ sup_{z ∈ Circle} ‖[p_{ij}(z)]‖`. -/
theorem matrixNorm_aeval_contraction_le_circle {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
      ⨆ z : Circle, Matrix.l2OpNorm (P.map fun p ↦ p.eval (z : ℂ)) := by
  obtain ⟨K, _, _, _, I, U, _, hpoly, _⟩ := szNagy_unitary_dilation hT
  have hmap : P.map (fun p ↦ Polynomial.aeval T p) =
      (P.map fun p ↦ Polynomial.aeval (U : K →L[ℂ] K) p).map
        fun A ↦ I.toContinuousLinearMap.adjoint ∘L A ∘L I.toContinuousLinearMap :=
    Matrix.ext fun i j ↦ (hpoly (P i j)).symm
  rw [hmap]
  exact (matrixNorm_compression_le I m n _).trans (matrixNorm_aeval_unitary_le_circle U m n P)

/-- **Matrix-valued von Neumann inequality for contractions (closed unit disk form)**: for any
complex Hilbert space `H`, any contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`), and any polynomial matrix
`P : Matrix (Fin m) (Fin n) (Polynomial ℂ)`,
`‖[p_{ij}(T)]‖ ≤ sup_{|z| ≤ 1} ‖[p_{ij}(z)]‖`. -/
theorem matrixNorm_aeval_contraction_le_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
      ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val) :=
  (matrixNorm_aeval_contraction_le_circle hT m n P).trans
    (ciSup_circle_l2OpNorm_le_closedBall m n P)

end UnitaryAndContraction

/-! ### Section 3: Operator-Algebra Realization of `(ℂ[z], ‖·‖_{closedBall 0 1})` -/

section ClosedDiskPolyAlgebra

/-- Canonical representation of `Polynomial ℂ` as diagonal multiplication operators on
`ℓ²(closedBall 0 1, ℂ)`. -/
@[expose] def closedDiskPolyRep :
    Polynomial ℂ →ₐ[ℂ]
      (lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2) :=
  CStarAlgebra.diagMulContinuousMap.toAlgHom.comp
    { toFun := fun p ↦
        ⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦ p.eval z.val,
          p.continuous.comp continuous_subtypeVal⟩
      map_one' := by ext z; simp
      map_mul' := fun p q ↦ by ext z; simp
      map_zero' := by ext z; simp
      map_add' := fun p q ↦ by ext z; simp
      commutes' := fun c ↦ by ext z; simp }

/-- Definitional characterization of `OperatorDilation.closedDiskPolyRep`. -/
theorem closedDiskPolyRep_def (p : Polynomial ℂ) :
    closedDiskPolyRep p =
      CStarAlgebra.diagMulContinuousMap
        ⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦ p.eval z.val,
          p.continuous.comp continuous_subtypeVal⟩ := rfl

/-- Pointwise evaluation of `OperatorDilation.closedDiskPolyRep p` on `ℓ²(closedBall 0 1, ℂ)`. -/
@[simp, grind =]
theorem closedDiskPolyRep_apply (p : Polynomial ℂ)
    (ξ : lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2)
    (z : Metric.closedBall (0 : ℂ) 1) :
    closedDiskPolyRep p ξ z = p.eval z.val * ξ z := rfl

/-- The operator representation `OperatorDilation.closedDiskPolyRep` is injective. -/
theorem injective_closedDiskPolyRep : Function.Injective closedDiskPolyRep := by
  intro p q hpq
  have hcm := CStarAlgebra.injective_diagMulContinuousMap hpq
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | (p - q).IsRoot z} := fun z hz ↦ by
    have hval := congrArg (fun f : C(Metric.closedBall (0 : ℂ) 1, ℂ) ↦ f ⟨z, hz⟩) hcm
    change p.eval z = q.eval z at hval
    simp [Polynomial.IsRoot, hval]
  have hinf : (Metric.closedBall (0 : ℂ) 1).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) (fun a b hab ↦ ?_) fun n ↦ ?_
    · have hab' : (a : ℂ) = b := add_right_cancel (inv_injective hab)
      exact Nat.cast_injective hab'
    · rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have hre : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (1 : ℝ) ≤ (n : ℝ) + 1 := hre
        _ = ‖((n : ℂ) + 1)‖ := by
            rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (p - q) (hinf.mono hsub))

/-- Unital subalgebra of `B(ℓ²(closedBall 0 1, ℂ))` realizing `(ℂ[z], ‖·‖_{closedBall 0 1})`. -/
@[expose] def closedDiskPolyOpAlg :
    Subalgebra ℂ
      (lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2) :=
  closedDiskPolyRep.range

/-- Membership characterization for `OperatorDilation.closedDiskPolyOpAlg`. -/
@[simp, grind =]
theorem mem_closedDiskPolyOpAlg_iff
    (T : lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2) :
    T ∈ closedDiskPolyOpAlg ↔ ∃ p : Polynomial ℂ, closedDiskPolyRep p = T :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Canonical algebra isomorphism `Polynomial ℂ ≃ₐ[ℂ] closedDiskPolyOpAlg`. -/
@[expose] def closedDiskPolyAlgEquiv : Polynomial ℂ ≃ₐ[ℂ] closedDiskPolyOpAlg :=
  AlgEquiv.ofInjective closedDiskPolyRep injective_closedDiskPolyRep

/-- Definitional characterization of `OperatorDilation.closedDiskPolyAlgEquiv`. -/
theorem closedDiskPolyAlgEquiv_def :
    closedDiskPolyAlgEquiv =
      AlgEquiv.ofInjective closedDiskPolyRep injective_closedDiskPolyRep := rfl

/-- Coercing `closedDiskPolyAlgEquiv p` to an operator recovers `closedDiskPolyRep p`. -/
@[simp, grind =]
theorem closedDiskPolyAlgEquiv_apply (p : Polynomial ℂ) :
    ((closedDiskPolyAlgEquiv p : closedDiskPolyOpAlg) :
      lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : Metric.closedBall (0 : ℂ) 1 ↦ ℂ) 2) = closedDiskPolyRep p := rfl

/-- Applying the inverse of `closedDiskPolyAlgEquiv` to `closedDiskPolyRep p` recovers `p`. -/
@[simp]
theorem closedDiskPolyAlgEquiv_symm_apply (p : Polynomial ℂ) :
    closedDiskPolyAlgEquiv.symm ⟨closedDiskPolyRep p, p, rfl⟩ = p :=
  closedDiskPolyAlgEquiv.symm_apply_apply p

/-- Exact matrix norm formula on the operator-algebra realization `closedDiskPolyRep`:
`OperatorSpace.matrixNorm ℂ m n (P.map closedDiskPolyRep) =
  ⨆ z : closedBall 0 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.1)`. -/
theorem matrixNorm_closedDiskPolyRep_eq (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map (fun p ↦ closedDiskPolyRep p)) =
      ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val) := by
  let _ : Nonempty (Metric.closedBall (0 : ℂ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let polyToBall : Polynomial ℂ →ₐ[ℂ] C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
    polyEvalAlgHom ⟨Subtype.val, continuous_subtypeVal⟩
  have hmap : P.map (fun p ↦ closedDiskPolyRep p) =
      (P.map polyToBall).map
        (CStarAlgebra.diagMulContinuousMap
          (X := Metric.closedBall (0 : ℂ) 1)).toNonUnitalStarAlgHom :=
    Matrix.ext fun i j ↦ closedDiskPolyRep_def (P i j)
  rw [hmap, CStarAlgebra.matrixNorm_map_representation
    (CStarAlgebra.diagMulContinuousMap (X := Metric.closedBall (0 : ℂ) 1)).toNonUnitalStarAlgHom
    CStarAlgebra.injective_diagMulContinuousMap m n (P.map polyToBall),
    CStarAlgebra.matrixNorm_continuousMap_eq]
  rfl

/-- Exact operator norm formula for a single polynomial in the closed-disk operator algebra:
`‖closedDiskPolyRep p‖ = ⨆ z : closedBall 0 1, ‖p.eval z.1‖`. -/
theorem norm_closedDiskPolyRep_eq (p : Polynomial ℂ) :
    ‖closedDiskPolyRep p‖ = ⨆ z : Metric.closedBall (0 : ℂ) 1, ‖p.eval z.val‖ := by
  have h := matrixNorm_closedDiskPolyRep_eq 1 1 (Matrix.of fun _ _ ↦ p)
  rw [show (Matrix.of fun _ _ : Fin 1 ↦ p).map (fun q ↦ closedDiskPolyRep q) =
      Matrix.of fun _ _ ↦ closedDiskPolyRep p from rfl,
    OperatorSpace.matrixNorm_one_one] at h
  refine h.trans (congrArg iSup (funext fun z ↦ ?_))
  rw [← OperatorSpace.matrixNorm_self (𝕜 := ℂ)]
  exact OperatorSpace.matrixNorm_one_one (p.eval z.val)

/-- Reformulation of the matrix-valued von Neumann inequality: for any Hilbert-space contraction
`T : H →L[ℂ] H` (`‖T‖ ≤ 1`), polynomial functional calculus `p(z) ↦ p(T)` is completely contractive
relative to the operator-algebra realization `closedDiskPolyRep`. -/
theorem matrixNorm_aeval_contraction_le_closedDiskPolyRep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (m n : ℕ) (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)) :
    OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
      OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ closedDiskPolyRep p) :=
  (matrixNorm_aeval_contraction_le_closedBall hT m n P).trans_eq
    (matrixNorm_closedDiskPolyRep_eq m n P).symm

end ClosedDiskPolyAlgebra

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℂ (Fin 2)`: the strict contraction
`T = (1 / 2 : ℂ) • 1` has `‖T‖ ≤ 1` and satisfies the matrix-valued von Neumann inequality over
both `Metric.closedBall (0 : ℂ) 1` and `Circle`. -/
private theorem exists_contraction_matrix_vonNeumann_witness :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ‖T‖ ≤ 1 ∧
      (∀ m n (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
        OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
          ⨆ z : Metric.closedBall (0 : ℂ) 1, Matrix.l2OpNorm (P.map fun p ↦ p.eval z.val)) ∧
      (∀ m n (P : Matrix (Fin m) (Fin n) (Polynomial ℂ)),
        OperatorSpace.matrixNorm ℂ m n (P.map fun p ↦ Polynomial.aeval T p) ≤
          ⨆ z : Circle, Matrix.l2OpNorm (P.map fun p ↦ p.eval (z : ℂ))) := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • 1
  have hT : ‖T‖ ≤ 1 := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left norm_id_le (by positivity)).trans (by norm_num)
  exact ⟨T, inferInstance, hT,
    fun m n P ↦ matrixNorm_aeval_contraction_le_closedBall hT m n P,
    fun m n P ↦ matrixNorm_aeval_contraction_le_circle hT m n P⟩

/-- Negative `[Nontrivial]` sharpness witness on `EuclideanSpace ℂ (Fin 2)`: the operator
`T = (2 : ℂ) • 1` has `1 < ‖T‖` and violates the matrix von Neumann inequality at level `(1, 1)`
for `P = Matrix.of fun _ _ ↦ Polynomial.X`, over both `Metric.closedBall (0 : ℂ) 1` and `Circle`.
-/
private theorem exists_not_matrix_vonNeumann_two_smul_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      1 < ‖T‖ ∧
      ¬ (OperatorSpace.matrixNorm ℂ 1 1
            ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
              fun p ↦ Polynomial.aeval T p) ≤
          ⨆ z : Metric.closedBall (0 : ℂ) 1,
            Matrix.l2OpNorm
              ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
                fun p ↦ p.eval z.val)) ∧
      ¬ (OperatorSpace.matrixNorm ℂ 1 1
            ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
              fun p ↦ Polynomial.aeval T p) ≤
          ⨆ z : Circle,
            Matrix.l2OpNorm
              ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
                fun p ↦ p.eval (z : ℂ))) := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
  have hT_norm : ‖T‖ = 2 := by
    rw [norm_smul, Complex.norm_ofNat, norm_one, mul_one]
  have hLHS : OperatorSpace.matrixNorm ℂ 1 1
      ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
        fun p ↦ Polynomial.aeval T p) = 2 := by
    have hmat : ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
        fun p ↦ Polynomial.aeval T p) = Matrix.of fun _ _ : Fin 1 ↦ T := by
      ext i j; simp
    rw [hmat, OperatorSpace.matrixNorm_one_one, hT_norm]
  have hRHS_ball : (⨆ z : Metric.closedBall (0 : ℂ) 1,
      Matrix.l2OpNorm
        ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
          fun p ↦ p.eval z.val)) ≤ 1 := by
    refine ciSup_le fun z ↦ ?_
    have hmat : ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
        fun p ↦ p.eval z.val) = Matrix.of fun _ _ : Fin 1 ↦ z.val := by
      ext i j; simp
    rw [hmat, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OperatorSpace.matrixNorm_one_one]
    exact mem_closedBall_zero_iff.mp z.property
  have hRHS_circle : (⨆ z : Circle,
      Matrix.l2OpNorm
        ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
          fun p ↦ p.eval (z : ℂ))) ≤ 1 := by
    refine ciSup_le fun z ↦ ?_
    have hmat : ((Matrix.of fun _ _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ)).map
        fun p ↦ p.eval (z : ℂ)) = Matrix.of fun _ _ : Fin 1 ↦ (z : ℂ) := by
      ext i j; simp
    rw [hmat, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OperatorSpace.matrixNorm_one_one]
    exact z.norm_coe.le
  refine ⟨T, inferInstance, by linarith, ?_, ?_⟩
  · linarith
  · linarith

/-- Concrete `[Nontrivial]` witness on the operator-algebra realization `closedDiskPolyOpAlg`:
`closedDiskPolyOpAlg` is nontrivial, `‖closedDiskPolyRep Polynomial.X‖ = 1`, and the `2 × 2`
all-ones matrix over `closedDiskPolyRep` has operator-space matrix norm `2` (strictly exceeding its
entrywise supremum norm `1`). -/
private theorem closedDiskPolyOpAlg_witness :
    Nontrivial closedDiskPolyOpAlg ∧
      ‖closedDiskPolyRep Polynomial.X‖ = 1 ∧
      OperatorSpace.matrixNorm ℂ 2 2
        ((Matrix.of fun _ _ : Fin 2 ↦ (1 : Polynomial ℂ)).map fun p ↦ closedDiskPolyRep p) = 2 := by
  have hX : ‖closedDiskPolyRep Polynomial.X‖ = 1 := by
    rw [norm_closedDiskPolyRep_eq]
    refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
    · simpa using mem_closedBall_zero_iff.mp z.property
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_one]
      have hbdd : BddAbove (Set.range fun z : Metric.closedBall (0 : ℂ) 1 ↦
          ‖Polynomial.X.eval z.val‖) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨z, rfl⟩
        simpa using mem_closedBall_zero_iff.mp z.property
      have hle := le_ciSup hbdd ⟨1, h1⟩
      simpa using hle
  have hnt : Nontrivial closedDiskPolyOpAlg :=
    ⟨⟨closedDiskPolyAlgEquiv Polynomial.X, 0, fun h ↦ by
      have hval := congrArg (fun a : closedDiskPolyOpAlg ↦ ‖a.val‖) h
      simp [hX] at hval⟩⟩
  have hJ : OperatorSpace.matrixNorm ℂ 2 2
      ((Matrix.of fun _ _ : Fin 2 ↦ (1 : Polynomial ℂ)).map fun p ↦ closedDiskPolyRep p) = 2 := by
    rw [matrixNorm_closedDiskPolyRep_eq]
    have hpt : ∀ z : Metric.closedBall (0 : ℂ) 1,
        Matrix.l2OpNorm
          ((Matrix.of fun _ _ : Fin 2 ↦ (1 : Polynomial ℂ)).map fun p ↦ p.eval z.val) = 2 :=
      fun z ↦ by
        have hmat : ((Matrix.of fun _ _ : Fin 2 ↦ (1 : Polynomial ℂ)).map fun p ↦ p.eval z.val) =
            Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
          ext i j; simp
        rw [hmat]
        exact Matrix.l2OpNorm_ones (𝕜 := ℂ) 2
    simp_rw [hpt]
    let _ : Nonempty (Metric.closedBall (0 : ℂ) 1) :=
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    exact ciSup_const
  exact ⟨hnt, hX, hJ⟩

end Witnesses

end OperatorDilation
