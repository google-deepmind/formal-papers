module

public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.DualNumber.Matrix

/-!
# Matrices over Dual Numbers, Jacobi's Determinant Formula, and First-Order Matrix Inversion

This file develops the entrywise and algebraic calculus of matrices over the dual numbers `R[ε]`,
extending Mathlib's `Matrix.dualNumberEquiv : Matrix n n R[ε] ≃ₐ[R] (Matrix n n R)[ε]` and
TauCeti's `TauCeti.Algebra.DualNumber.Matrix`:

1. **Entrywise decomposition, products, and powers**: splitting `Matrix.dualNumberEquiv.symm` as
   `A.map inl + B.map inr`, products of scalar and infinitesimal matrices over arbitrary semirings,
   the action of `A.map inl + B.map inr` on dual vectors (`*ᵥ` and `ᵥ*`), and the binomial formula
   `(1 + M.map inr) ^ k = 1 + (k • M).map inr`.
2. **Trace and transpose compatibility**: scalar and infinitesimal parts of `Matrix.trace`, trace
   of `Matrix.dualNumberEquiv.symm`, and compatibility of `Matrix.dualNumberEquiv` with transpose.
3. **Jacobi's first-order determinant variation**: over any commutative ring `R`,
   `det (1 + M.map inr) = 1 + inr (trace M)`, and for arbitrary square matrices `A, B`,
   `det (A.map inl + B.map inr) = inl (det A) + inr (trace (adjugate A * B))` (proved without
   invertibility or characteristic assumptions), specializing when `IsUnit A.det` to
   `det A * trace (A⁻¹ * B)`.
4. **Invertibility and explicit first-order matrix inverse**: invertibility of `1 + M.map inr` with
   explicit inverse `1 - M.map inr`, characterization `IsUnit M ↔ IsUnit (M.map fst)` for
   `M : Matrix n n R[ε]`, and the explicit inverse formula
   `(A.map inl + B.map inr)⁻¹ = A⁻¹.map inl - (A⁻¹ * B * A⁻¹).map inr` when `IsUnit A.det`, plus
   a concrete `Fin 2` integer witness.

## Main declarations

* `Matrix.dualNumberEquiv_symm_eq_map_inl_add_map_inr`: `dualNumberEquiv.symm d` splits into
  `d.fst.map inl + d.snd.map inr`.
* `Matrix.map_inl_add_map_inr_mulVec`, `Matrix.vecMul_map_inl_add_map_inr`: dual matrix-vector
  multiplication formulas.
* `Matrix.one_add_map_inr_pow`: `(1 + M.map inr) ^ k = 1 + (k • M).map inr`.
* `Matrix.fst_trace`, `Matrix.snd_trace`, `Matrix.dualNumberEquiv_transpose`: trace and transpose
  compatibility with dual-number components.
* `Matrix.det_one_add_map_inr`: `det (1 + M.map inr) = 1 + inr (trace M)`.
* `Matrix.det_map_inl_add_map_inr`: Jacobi's determinant formula
  `det (A.map inl + B.map inr) = inl (det A) + inr (trace (adjugate A * B))`.
* `Matrix.snd_det_map_inl_add_map_inr_of_isUnit_det`: invertible-base specialization
  `(det (A.map inl + B.map inr)).snd = det A * trace (A⁻¹ * B)`.
* `Matrix.isUnit_one_add_map_inr`: `1 + M.map inr` is a unit over any ring.
* `Matrix.isUnit_dualNumber_iff`: `IsUnit M ↔ IsUnit (M.map fst)` for `M : Matrix n n R[ε]`.
* `Matrix.nonsing_inv_map_inl_add_map_inr`: explicit nonsingular inverse
  `(A.map inl + B.map inr)⁻¹ = A⁻¹.map inl - (A⁻¹ * B * A⁻¹).map inr` when `IsUnit A.det`.
* `Matrix.exists_fin_two_int_dual_matrix_unit_and_nonunit`: non-vacuity witness on
  `Matrix (Fin 2) (Fin 2) ℤ[ε]`.

## References

* Omer Cantor, Urban Jezernik, Andoni Zozaya, *Two-generation of traceless matrices over finite
  fields*, arXiv:2404.11240 (2024) (source licensed under CC BY 4.0).
-/

public section

open DualNumber TrivSqZeroExt Polynomial

namespace Matrix

section Semiring

variable {R l m n : Type*} [Semiring R]

/-- A scalar matrix multiplied on the right by an infinitesimal matrix is the infinitesimal matrix
of their product. -/
@[simp]
theorem map_inl_mul_map_inr [Fintype m] (A : Matrix l m R) (B : Matrix m n R) :
    A.map (inl : R → R[ε]) * B.map (inr : R → R[ε]) = (A * B).map inr := by
  ext i j : 2
  · simp [Matrix.mul_apply, fst_sum]
  · simp [Matrix.mul_apply, snd_sum]

/-- An infinitesimal matrix multiplied on the right by a scalar matrix is the infinitesimal matrix
of their product. -/
@[simp]
theorem map_inr_mul_map_inl [Fintype m] (A : Matrix l m R) (B : Matrix m n R) :
    A.map (inr : R → R[ε]) * B.map (inl : R → R[ε]) = (A * B).map inr := by
  ext i j : 2
  · simp [Matrix.mul_apply, fst_sum]
  · simp [Matrix.mul_apply, snd_sum]

/-- The product of two scalar matrices is the scalar matrix of their product. -/
@[simp]
theorem map_inl_mul_map_inl [Fintype m] (A : Matrix l m R) (B : Matrix m n R) :
    A.map (inl : R → R[ε]) * B.map (inl : R → R[ε]) = (A * B).map inl := by
  ext i j : 2
  · simp [Matrix.mul_apply, fst_sum]
  · simp [Matrix.mul_apply, snd_sum]

/-- Action of a dual matrix `A.map inl + B.map inr` on a dual column vector `u + ε u'`. -/
theorem map_inl_add_map_inr_mulVec [Fintype n] (A : Matrix m n R) (B : Matrix m n R)
    (u u' : n → R) :
    (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) *ᵥ (fun j ↦ inl (u j) + inr (u' j)) =
      fun i ↦ inl ((A *ᵥ u) i) + inr ((A *ᵥ u' + B *ᵥ u) i) := by
  ext i
  · simp [mulVec, dotProduct, fst_sum, add_mul]
  · simp [mulVec, dotProduct, snd_sum, add_mul, Finset.sum_add_distrib, add_comm]

/-- Scalar coordinate of `(M *ᵥ v) i` for a matrix and vector over the dual numbers. -/
@[simp]
theorem fst_mulVec_apply [Fintype n] (M : Matrix m n R[ε]) (v : n → R[ε]) (i : m) :
    ((M *ᵥ v) i).fst = (M.map fst *ᵥ fun j ↦ (v j).fst) i := by
  simp [mulVec, dotProduct, fst_sum]

/-- Infinitesimal coordinate of `(M *ᵥ v) i` for a matrix and vector over the dual numbers. -/
@[simp]
theorem snd_mulVec_apply [Fintype n] (M : Matrix m n R[ε]) (v : n → R[ε]) (i : m) :
    ((M *ᵥ v) i).snd =
      (M.map fst *ᵥ (fun j ↦ (v j).snd) + M.map snd *ᵥ (fun j ↦ (v j).fst)) i := by
  simp [mulVec, dotProduct, snd_sum, Finset.sum_add_distrib]

/-- Action of a dual row vector `u + ε u'` on a dual matrix `A.map inl + B.map inr`. -/
theorem vecMul_map_inl_add_map_inr [Fintype m] (u u' : m → R)
    (A : Matrix m n R) (B : Matrix m n R) :
    (fun i ↦ inl (u i) + inr (u' i)) ᵥ* (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) =
      fun j ↦ inl ((u ᵥ* A) j) + inr ((u ᵥ* B + u' ᵥ* A) j) := by
  ext j
  · simp [vecMul, dotProduct, fst_sum, mul_add]
  · simp [vecMul, dotProduct, snd_sum, mul_add, Finset.sum_add_distrib, add_comm]

/-- Binomial power formula for an infinitesimal perturbation of the identity matrix:
`(1 + M.map inr) ^ k = 1 + (k • M).map inr`. -/
@[simp]
theorem one_add_map_inr_pow [Fintype n] [DecidableEq n] (M : Matrix n n R) (k : ℕ) :
    (1 + M.map (inr : R → R[ε])) ^ k = 1 + (k • M).map inr := by
  have h := List.prod_map_one_add_map_inr (List.replicate k ()) (fun _ ↦ M)
  simpa [List.map_replicate, List.prod_replicate, List.sum_replicate] using h

end Semiring

section TraceAndTranspose

variable {R n : Type*}

/-- The scalar part of the trace of a dual-number matrix is the trace of its scalar part. -/
@[simp]
theorem fst_trace [AddCommMonoid R] [Fintype n] (M : Matrix n n R[ε]) :
    (trace M).fst = trace (M.map fst) := by
  simp [trace, fst_sum]

/-- The infinitesimal part of the trace of a dual-number matrix is the trace of its infinitesimal
part. -/
@[simp]
theorem snd_trace [AddCommMonoid R] [Fintype n] (M : Matrix n n R[ε]) :
    (trace M).snd = trace (M.map snd) := by
  simp [trace, snd_sum]

/-- `Matrix.dualNumberEquiv.symm` decomposes a dual matrix `d` as the sum of the scalar matrix
`d.fst.map inl` and the infinitesimal matrix `d.snd.map inr`. -/
theorem dualNumberEquiv_symm_eq_map_inl_add_map_inr [CommSemiring R] [Fintype n] [DecidableEq n]
    (d : (Matrix n n R)[ε]) :
    dualNumberEquiv.symm d = d.fst.map inl + d.snd.map inr := by
  ext i j : 2
  · simp only [dualNumberEquiv_symm_apply, Matrix.add_apply, map_apply, fst_add, fst_inl, fst_inr,
      add_zero]
    rfl
  · simp only [dualNumberEquiv_symm_apply, Matrix.add_apply, map_apply, snd_add, snd_inl, snd_inr,
      zero_add]
    rfl

/-- Trace commutes with `Matrix.dualNumberEquiv.symm` by acting componentwise on
`(Matrix n n R)[ε]`. -/
theorem trace_dualNumberEquiv_symm [CommSemiring R] [Fintype n] [DecidableEq n]
    (d : (Matrix n n R)[ε]) :
    trace (dualNumberEquiv.symm d) = inl (trace d.fst) + inr (trace d.snd) := by
  rw [dualNumberEquiv_symm_eq_map_inl_add_map_inr]
  ext <;> simp [trace, fst_sum, snd_sum]

/-- `Matrix.dualNumberEquiv` commutes with matrix transposition componentwise. -/
theorem dualNumberEquiv_transpose [CommSemiring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R[ε]) :
    dualNumberEquiv Mᵀ = ⟨(dualNumberEquiv M).fstᵀ, (dualNumberEquiv M).sndᵀ⟩ := by
  ext i j <;> rfl

/-- Scalar part of `dualNumberEquiv Mᵀ`. -/
@[simp]
theorem fst_dualNumberEquiv_transpose [CommSemiring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R[ε]) :
    (dualNumberEquiv Mᵀ).fst = (dualNumberEquiv M).fstᵀ :=
  rfl

/-- Infinitesimal part of `dualNumberEquiv Mᵀ`. -/
@[simp]
theorem snd_dualNumberEquiv_transpose [CommSemiring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R[ε]) :
    (dualNumberEquiv Mᵀ).snd = (dualNumberEquiv M).sndᵀ :=
  rfl

end TraceAndTranspose

section JacobiDet

private theorem snd_finset_prod {R α : Type*} [CommSemiring R] [DecidableEq α]
    (s : Finset α) (f : α → R[ε]) :
    (∏ i ∈ s, f i).snd =
      ∑ i ∈ s, (f i).snd * ∏ j ∈ s.erase i, (f j).fst := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, DualNumber.snd_mul, ih, Finset.mul_sum]
    have hfst : (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
      map_prod (fstHom R R R) f s
    rw [hfst, Finset.erase_cons ha, add_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b hb ↦ ?_)
    have hne : a ≠ b := fun hab ↦ ha (hab ▸ hb)
    rw [Finset.erase_cons_of_ne ha hne, Finset.prod_cons]
    exact mul_left_comm (f a).fst (f b).snd _

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- First-order determinant expansion around the identity matrix:
`det (1 + M.map inr) = 1 + inr (trace M)` over any commutative ring `R`. -/
theorem det_one_add_map_inr (M : Matrix n n R) :
    det (1 + M.map (inr : R → R[ε])) = 1 + inr (trace M) := by
  let φ : R[X] →+* R[ε] := eval₂RingHom (inlHom R R) ε
  have hφC : ∀ r : R, φ (C r) = inl r := fun r ↦ by simp [φ]
  have hφX : φ X = ε := by simp [φ]
  have hφX2 : φ (X ^ 2) = 0 := by rw [map_pow, hφX, eps_pow_two]
  have hmat : φ.mapMatrix (1 + (X : R[X]) • M.map C) = 1 + M.map (inr : R → R[ε]) := by
    ext i j : 2
    · simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hφC, hφX]
      split_ifs <;> simp
    · simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hφC, hφX]
      split_ifs <;> simp
  have hdet := congrArg φ (Matrix.det_one_add_X_smul M)
  rw [RingHom.map_det, hmat] at hdet
  rw [hdet]
  simp only [map_add, map_one, map_mul, hφX2, mul_zero, add_zero, Algebra.smul_def,
    ← C_eq_algebraMap, hφC, hφX]
  ext <;> simp

/-- Scalar part of `det (1 + M.map inr)`. -/
@[simp]
theorem fst_det_one_add_map_inr (M : Matrix n n R) :
    (det (1 + M.map (inr : R → R[ε]))).fst = 1 := by
  rw [det_one_add_map_inr]
  simp

/-- Infinitesimal part of `det (1 + M.map inr)`. -/
@[simp]
theorem snd_det_one_add_map_inr (M : Matrix n n R) :
    (det (1 + M.map (inr : R → R[ε]))).snd = trace M := by
  rw [det_one_add_map_inr]
  simp

/-- **Jacobi's determinant formula over dual numbers**: for any square matrices `A, B` over a
commutative ring `R` (with no invertibility or characteristic assumptions),
`det (A.map inl + B.map inr) = inl (det A) + inr (trace (adjugate A * B))`. -/
theorem det_map_inl_add_map_inr (A B : Matrix n n R) :
    det (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) =
      inl (det A) + inr (trace (adjugate A * B)) := by
  ext
  · have hfst :
        (fstHom R R R).toRingHom.mapMatrix
            (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) = A := by
      ext i j
      simp
    simpa [fst_inl, fst_inr] using
      (RingHom.map_det (fstHom R R R).toRingHom
        (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε]))).trans (congrArg det hfst)
  · rw [det_apply, snd_sum, snd_add, snd_inl, snd_inr, zero_add]
    simp_rw [Units.smul_def, snd_smul, snd_finset_prod]
    simp only [Matrix.add_apply, map_apply, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
      add_zero, zero_add]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcol : ∀ i : n,
        (∑ σ : Equiv.Perm n,
            (Equiv.Perm.sign σ : ℤ) • (B (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j)) =
          (A.updateCol i (fun r ↦ B r i)).det := by
      intro i
      rw [det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ A.updateCol i (fun r ↦ B r i) (σ j) j)
        (Finset.mem_univ i)]
      congr 1
      · simp [updateCol_self]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [updateCol_ne hji]
    simp_rw [hcol]
    rw [trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    have hterm : ∀ k : n,
        adjugate A i k * B k i = cramer A (Pi.single k (B k i)) i := fun k ↦ by
      have hadj : adjugate A i k = cramer A (Pi.single k 1) i := by
        have h1 := congrFun (congrFun (adjugate_transpose Aᵀ) i) k
        simpa [adjugate_def] using h1.symm
      rw [hadj, mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul',
        smul_eq_mul, mul_one]
    have hrhs :
        ∑ k : n, adjugate A i k * B k i = (A.updateCol i (fun r ↦ B r i)).det := by
      simp_rw [hterm, ← Finset.sum_apply, ← map_sum]
      have hsum : (∑ k : n, Pi.single k (B k i)) = fun r ↦ B r i := by
        ext r
        simp [Pi.single_apply]
      rw [hsum, cramer_apply]
    exact hrhs.symm

/-- Scalar part of `det (A.map inl + B.map inr)`. -/
@[simp]
theorem fst_det_map_inl_add_map_inr (A B : Matrix n n R) :
    (det (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε]))).fst = det A := by
  rw [det_map_inl_add_map_inr]
  simp

/-- Infinitesimal part of `det (A.map inl + B.map inr)`. -/
@[simp]
theorem snd_det_map_inl_add_map_inr (A B : Matrix n n R) :
    (det (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε]))).snd = trace (adjugate A * B) := by
  rw [det_map_inl_add_map_inr]
  simp

/-- Jacobi's determinant formula stated directly via `Matrix.dualNumberEquiv.symm`. -/
theorem det_dualNumberEquiv_symm (d : (Matrix n n R)[ε]) :
    det (dualNumberEquiv.symm d) =
      inl (det d.fst) + inr (trace (adjugate d.fst * d.snd)) := by
  rw [dualNumberEquiv_symm_eq_map_inl_add_map_inr, det_map_inl_add_map_inr]

/-- When `det A` is a unit in `R`, the infinitesimal part of `det (A.map inl + B.map inr)` equals
`det A * trace (A⁻¹ * B)`. -/
theorem snd_det_map_inl_add_map_inr_of_isUnit_det {A : Matrix n n R} (B : Matrix n n R)
    (hA : IsUnit A.det) :
    (det (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε]))).snd =
      det A * trace (A⁻¹ * B) := by
  rw [snd_det_map_inl_add_map_inr]
  have hadj : adjugate A = A.det • A⁻¹ := by
    rw [nonsing_inv_apply A hA, smul_smul, IsUnit.mul_val_inv, one_smul]
  rw [hadj, smul_mul_assoc, trace_smul, smul_eq_mul]

end JacobiDet

section UnitsAndInverse

/-- Right inverse identity `(1 + M.map inr) * (1 - M.map inr) = 1` over any ring `R`. -/
@[simp]
theorem one_add_map_inr_mul_one_sub_map_inr {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) :
    (1 + M.map (inr : R → R[ε])) * (1 - M.map (inr : R → R[ε])) = 1 := by
  rw [mul_sub, add_mul, one_mul, mul_one, add_mul, one_mul, map_inr_mul_map_inr, add_zero,
    add_sub_cancel_right]

/-- Left inverse identity `(1 - M.map inr) * (1 + M.map inr) = 1` over any ring `R`. -/
@[simp]
theorem one_sub_map_inr_mul_one_add_map_inr {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) :
    (1 - M.map (inr : R → R[ε])) * (1 + M.map (inr : R → R[ε])) = 1 := by
  rw [sub_mul, mul_add, mul_one, one_mul, mul_add, mul_one, map_inr_mul_map_inr, add_zero,
    add_sub_cancel_right]

/-- Every infinitesimal perturbation `1 + M.map inr` of the identity matrix is a unit over any
ring `R`. -/
theorem isUnit_one_add_map_inr {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) :
    IsUnit (1 + M.map (inr : R → R[ε])) :=
  ⟨⟨1 + M.map inr, 1 - M.map inr,
    one_add_map_inr_mul_one_sub_map_inr M,
    one_sub_map_inr_mul_one_add_map_inr M⟩, rfl⟩

section CommRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- A square matrix over `R[ε]` is a unit if and only if its scalar part `M.map fst` is a unit. -/
theorem isUnit_dualNumber_iff (M : Matrix n n R[ε]) :
    IsUnit M ↔ IsUnit (M.map fst) := by
  rw [← MulEquiv.isUnit_map (f := dualNumberEquiv.toMulEquiv) (x := M), isUnit_iff_isUnit_fst]
  rfl

/-- Right inverse verification for `A.map inl + B.map inr` when `IsUnit A.det`. -/
theorem map_inl_add_map_inr_mul_inv {A : Matrix n n R} (B : Matrix n n R) (hA : IsUnit A.det) :
    (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) *
        (A⁻¹.map (inl : R → R[ε]) - (A⁻¹ * B * A⁻¹).map (inr : R → R[ε])) = 1 := by
  have hmap_neg : (-(A⁻¹ * B * A⁻¹)).map (inr : R → R[ε]) =
      -(A⁻¹ * B * A⁻¹).map (inr : R → R[ε]) := by
    ext i j : 2 <;> simp
  rw [sub_eq_add_neg, ← hmap_neg, add_mul, mul_add, mul_add,
    map_inl_mul_map_inl, map_inl_mul_map_inr, map_inr_mul_map_inl, map_inr_mul_map_inr,
    add_zero, mul_nonsing_inv A hA, mul_neg, Matrix.mul_assoc,
    ← Matrix.mul_assoc A A⁻¹ (B * A⁻¹), mul_nonsing_inv A hA, Matrix.one_mul]
  have h1 : (1 : Matrix n n R).map (inl : R → R[ε]) = 1 := by
    ext i j : 2
    · simp [Matrix.one_apply]
      split_ifs <;> simp
    · simp [Matrix.one_apply]
      split_ifs <;> simp
  have hcancel : (-(B * A⁻¹)).map (inr : R → R[ε]) + (B * A⁻¹).map (inr : R → R[ε]) = 0 := by
    ext i j : 2 <;> simp
  rw [h1, add_assoc, hcancel, add_zero]

/-- Left inverse verification for `A.map inl + B.map inr` when `IsUnit A.det`. -/
theorem inv_mul_map_inl_add_map_inr {A : Matrix n n R} (B : Matrix n n R) (hA : IsUnit A.det) :
    (A⁻¹.map (inl : R → R[ε]) - (A⁻¹ * B * A⁻¹).map (inr : R → R[ε])) *
        (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])) = 1 := by
  have hmap_neg : (-(A⁻¹ * B * A⁻¹)).map (inr : R → R[ε]) =
      -(A⁻¹ * B * A⁻¹).map (inr : R → R[ε]) := by
    ext i j : 2 <;> simp
  rw [sub_eq_add_neg, ← hmap_neg, add_mul, mul_add, mul_add,
    map_inl_mul_map_inl, map_inl_mul_map_inr, map_inr_mul_map_inl, map_inr_mul_map_inr,
    add_zero, nonsing_inv_mul A hA, neg_mul, Matrix.mul_assoc (A⁻¹ * B) A⁻¹ A,
    nonsing_inv_mul A hA, Matrix.mul_one]
  have h1 : (1 : Matrix n n R).map (inl : R → R[ε]) = 1 := by
    ext i j : 2
    · simp [Matrix.one_apply]
      split_ifs <;> simp
    · simp [Matrix.one_apply]
      split_ifs <;> simp
  have hcancel : (A⁻¹ * B).map (inr : R → R[ε]) + (-(A⁻¹ * B)).map (inr : R → R[ε]) = 0 := by
    ext i j : 2 <;> simp
  rw [h1, add_assoc, hcancel, add_zero]

/-- **First-order matrix inverse formula over dual numbers**: when `det A` is a unit in `R`,
`(A.map inl + B.map inr)⁻¹ = A⁻¹.map inl - (A⁻¹ * B * A⁻¹).map inr`. -/
theorem nonsing_inv_map_inl_add_map_inr {A : Matrix n n R} (B : Matrix n n R) (hA : IsUnit A.det) :
    (A.map (inl : R → R[ε]) + B.map (inr : R → R[ε]))⁻¹ =
      A⁻¹.map (inl : R → R[ε]) - (A⁻¹ * B * A⁻¹).map (inr : R → R[ε]) := by
  let M := A.map (inl : R → R[ε]) + B.map (inr : R → R[ε])
  let N := A⁻¹.map (inl : R → R[ε]) - (A⁻¹ * B * A⁻¹).map (inr : R → R[ε])
  have hMdet : IsUnit M.det := by
    rw [isUnit_iff_isUnit_fst, fst_det_map_inl_add_map_inr]
    exact hA
  calc
    M⁻¹ = (N * M) * M⁻¹ := by rw [inv_mul_map_inl_add_map_inr B hA, Matrix.one_mul]
    _ = N * (M * M⁻¹) := by rw [Matrix.mul_assoc]
    _ = N := by rw [mul_nonsing_inv M hMdet, Matrix.mul_one]

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℤ[ε]`: there exist both an invertible
dual-number matrix with nontrivial infinitesimal part and a non-invertible nonzero dual-number
matrix over `ℤ`. -/
theorem exists_fin_two_int_dual_matrix_unit_and_nonunit :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ[ε], IsUnit M ∧ M.map snd ≠ 0) ∧
      (∃ N : Matrix (Fin 2) (Fin 2) ℤ[ε], N ≠ 0 ∧ ¬ IsUnit N) := by
  refine ⟨⟨1 + (1 : Matrix (Fin 2) (Fin 2) ℤ).map inr, isUnit_one_add_map_inr 1, ?_⟩,
    ⟨(1 : Matrix (Fin 2) (Fin 2) ℤ).map inr, ?_, ?_⟩⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · intro h
    have h00 := congrArg TrivSqZeroExt.snd (congrFun (congrFun h 0) 0)
    simp at h00
  · rw [isUnit_dualNumber_iff]
    have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (inr : ℤ → ℤ[ε])).map fst = 0 := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> simp
    rw [h0, isUnit_iff_isUnit_det]
    simp

end CommRing

end UnitsAndInverse

end Matrix

