/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.Elimination
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jacobian Duals, Taylor Presentations, and Binomial Minors

This module develops reusable commutative-algebraic infrastructure for Jacobian duals of
presentation matrices, Taylor resolutions of monomial ideals, determinantal ideals of matrices
over polynomial rings, binomial polynomials, and cyclic bidiagonal determinants:

1. **Jacobian duals and reduction modulo the base maximal ideal**:
   `reesAlgebra.reesVarRow`, `reesAlgebra.baseVarRow`, `reesAlgebra.IsJacobianDual`,
   `reesAlgebra.linearPresentationMatrix`, `reesAlgebra.jacobianDualMatrix`,
   `reesAlgebra.reducedJacobianDualMatrix`, `reesAlgebra.modMaximalIdealHom`, and the
   uniqueness theorem `reesAlgebra.IsJacobianDual.map_modMaximalIdealHom_eq` showing that the
   reduced Jacobian dual `B.map modMaximalIdealHom` depends only on the presentation matrix `φ`.
2. **Taylor resolution cofactors and presentation columns**:
   `MvPolynomial.taylorLcm`, `MvPolynomial.taylorCofactor`,
   `MvPolynomial.taylorPresentationCol`, and the syzygy identity
   `MvPolynomial.sum_taylorPresentationCol_mul_monomial_eq_zero` together with membership in
   `RingHom.ker (reesAlgebra.mvPolynomialSumEval ...)`.
3. **Matrix minors, determinantal ideals, determinantal rank, and binomials**:
   `Matrix.tMinors`, `Matrix.determinantalIdeal`, `Matrix.determinantalRank`,
   `MvPolynomial.IsMonomialPoly`, `MvPolynomial.IsBinomial`,
   `MvPolynomial.IsSquareFreeCoprimeBinomial`, `MvPolynomial.binomialPart`, zero-row/column
   invariance of determinantal ideals, and the determinant of a cyclic bidiagonal matrix
   `Matrix.det_cyclicBidiagonalMatrix`.
4. **Domain-authentic witnesses**:
   explicit nontriviality and sharpness witnesses on `Fin 2` over nontrivial commutative rings.

## Main declarations

* `reesAlgebra.reesVarRow`, `reesAlgebra.baseVarRow`, `reesAlgebra.IsJacobianDual`,
  `reesAlgebra.linearPresentationMatrix`, `reesAlgebra.jacobianDualMatrix`,
  `reesAlgebra.reducedJacobianDualMatrix`, `reesAlgebra.modMaximalIdealHom`,
  `reesAlgebra.IsJacobianDual.map_modMaximalIdealHom_eq`.
* `MvPolynomial.taylorLcm`, `MvPolynomial.taylorCofactor`,
  `MvPolynomial.taylorPresentationCol`,
  `MvPolynomial.sum_taylorPresentationCol_mul_monomial_eq_zero`,
  `MvPolynomial.sum_taylorPresentationCol_mul_X_mem_ker_mvPolynomialSumEval`.
* `Matrix.tMinors`, `Matrix.determinantalIdeal`, `Matrix.determinantalRank`,
  `Matrix.determinantalIdeal_submatrix_of_zero_cols`,
  `Matrix.determinantalIdeal_submatrix_of_zero_rows`, `Matrix.cyclicBidiagonalMatrix`,
  `Matrix.det_cyclicBidiagonalMatrix`.
* `MvPolynomial.IsMonomialPoly`, `MvPolynomial.IsBinomial`,
  `MvPolynomial.IsSquareFreeCoprimeBinomial`, `MvPolynomial.binomialPart`.
-/

@[expose] public section

open Finset MvPolynomial Matrix

/-! ### Jacobian duals and reduction modulo the base maximal ideal -/

namespace reesAlgebra

section JacobianDual

variable {k σ Λ ι : Type*} [CommRing k]

variable (k σ Λ) in
/-- The row vector `[T_e]_{e ∈ Λ}` of Rees indeterminates `X (Sum.inr e)` inside
`MvPolynomial (σ ⊕ Λ) k`. -/
noncomputable def reesVarRow :
    Λ → MvPolynomial (σ ⊕ Λ) k :=
  fun e ↦ MvPolynomial.X (Sum.inr e)

@[simp, grind =]
theorem reesVarRow_apply (e : Λ) :
    reesVarRow k σ Λ e = MvPolynomial.X (Sum.inr e) := rfl

variable (k σ Λ) in
/-- The row vector `[x_v]_{v ∈ σ}` of base indeterminates `X (Sum.inl v)` inside
`MvPolynomial (σ ⊕ Λ) k`. -/
noncomputable def baseVarRow :
    σ → MvPolynomial (σ ⊕ Λ) k :=
  fun v ↦ MvPolynomial.X (Sum.inl v)

@[simp, grind =]
theorem baseVarRow_apply (v : σ) :
    baseVarRow k σ Λ v = MvPolynomial.X (Sum.inl v) := rfl

variable (k σ Λ) in
/-- The `k`-algebra homomorphism `π_m : MvPolynomial (σ ⊕ Λ) k →ₐ[k] MvPolynomial Λ k` reducing
modulo the homogeneous maximal ideal `m = (x_v | v ∈ σ)` by sending `X (Sum.inl v) ↦ 0` and
`X (Sum.inr e) ↦ X e`. -/
noncomputable def modMaximalIdealHom :
    MvPolynomial (σ ⊕ Λ) k →ₐ[k] MvPolynomial Λ k :=
  MvPolynomial.aeval (Sum.elim (fun _ : σ ↦ (0 : MvPolynomial Λ k)) MvPolynomial.X)

theorem modMaximalIdealHom_def :
    modMaximalIdealHom k σ Λ =
      MvPolynomial.aeval (Sum.elim (fun _ : σ ↦ (0 : MvPolynomial Λ k)) MvPolynomial.X) := rfl

@[simp, grind =]
theorem modMaximalIdealHom_X_inl (v : σ) :
    modMaximalIdealHom k σ Λ (MvPolynomial.X (Sum.inl v)) = 0 := by
  simp [modMaximalIdealHom]

@[simp, grind =]
theorem modMaximalIdealHom_X_inr (e : Λ) :
    modMaximalIdealHom k σ Λ (MvPolynomial.X (Sum.inr e)) = MvPolynomial.X e := by
  simp [modMaximalIdealHom]

@[simp, grind =]
theorem modMaximalIdealHom_rename_inr (p : MvPolynomial Λ k) :
    modMaximalIdealHom k σ Λ (MvPolynomial.rename Sum.inr p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [modMaximalIdealHom]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p e hp => rw [map_mul, MvPolynomial.rename_X, map_mul, hp, modMaximalIdealHom_X_inr]

@[simp, grind =]
theorem modMaximalIdealHom_rename_inl (p : MvPolynomial σ k) :
    modMaximalIdealHom k σ Λ (MvPolynomial.rename Sum.inl p) = MvPolynomial.C (p.coeff 0) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [modMaximalIdealHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, modMaximalIdealHom_X_inl, mul_zero,
      MvPolynomial.coeff_mul_X', ite_eq_right_iff.mpr (by simp), map_zero]

/-- A matrix `B : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)` is a *Jacobian dual* of a presentation
matrix `φ : Matrix Λ ι (MvPolynomial σ k)` if every entry of `B` is homogeneous of degree `1` in
the `Sum.inr` variables and `[T] · φ = [x] · B` columnwise inside `MvPolynomial (σ ⊕ Λ) k`. -/
def IsJacobianDual [Fintype σ] [Fintype Λ]
    (φ : Matrix Λ ι (MvPolynomial σ k))
    (B : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)) : Prop :=
  (∀ v j, (B v j).IsWeightedHomogeneous (Sum.elim (fun _ : σ ↦ (0 : ℕ)) (fun _ : Λ ↦ 1)) 1) ∧
  (∀ j : ι, ∑ e : Λ, MvPolynomial.X (Sum.inr e) * MvPolynomial.rename Sum.inl (φ e j) =
    ∑ v : σ, MvPolynomial.X (Sum.inl v) * B v j)

theorem isJacobianDual_iff [Fintype σ] [Fintype Λ]
    (φ : Matrix Λ ι (MvPolynomial σ k))
    (B : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)) :
    IsJacobianDual φ B ↔
      (∀ v j, (B v j).IsWeightedHomogeneous (Sum.elim (fun _ : σ ↦ (0 : ℕ)) (fun _ : Λ ↦ 1)) 1) ∧
      (∀ j : ι, ∑ e : Λ, MvPolynomial.X (Sum.inr e) * MvPolynomial.rename Sum.inl (φ e j) =
        ∑ v : σ, MvPolynomial.X (Sum.inl v) * B v j) :=
  Iff.rfl

/-- Given linear presentation coefficients `a : Λ → ι → σ → k`, the linear presentation matrix
`φ_{e, j} = ∑ v, a e j v • X v`. -/
noncomputable def linearPresentationMatrix [Fintype σ] (a : Λ → ι → σ → k) :
    Matrix Λ ι (MvPolynomial σ k) :=
  Matrix.of fun e j ↦ ∑ v : σ, MvPolynomial.C (a e j v) * MvPolynomial.X v

@[simp, grind =]
theorem linearPresentationMatrix_apply [Fintype σ] (a : Λ → ι → σ → k) (e : Λ) (j : ι) :
    linearPresentationMatrix a e j = ∑ v : σ, MvPolynomial.C (a e j v) * MvPolynomial.X v := rfl

/-- The reduced Jacobian dual matrix `B̄_{v, j} = ∑ e, a e j v • T_e` in `MvPolynomial Λ k`
associated to linear presentation coefficients `a : Λ → ι → σ → k`. -/
noncomputable def reducedJacobianDualMatrix [Fintype Λ] (a : Λ → ι → σ → k) :
    Matrix σ ι (MvPolynomial Λ k) :=
  Matrix.of fun v j ↦ ∑ e : Λ, MvPolynomial.C (a e j v) * MvPolynomial.X e

@[simp, grind =]
theorem reducedJacobianDualMatrix_apply [Fintype Λ] (a : Λ → ι → σ → k) (v : σ) (j : ι) :
    reducedJacobianDualMatrix a v j = ∑ e : Λ, MvPolynomial.C (a e j v) * MvPolynomial.X e := rfl

/-- The Jacobian dual matrix `B_{v, j} = ∑ e, a e j v • T_e` in `MvPolynomial (σ ⊕ Λ) k`
associated to linear presentation coefficients `a : Λ → ι → σ → k`. -/
noncomputable def jacobianDualMatrix [Fintype Λ] (a : Λ → ι → σ → k) :
    Matrix σ ι (MvPolynomial (σ ⊕ Λ) k) :=
  (reducedJacobianDualMatrix a).map (MvPolynomial.rename Sum.inr)

@[simp, grind =]
theorem jacobianDualMatrix_apply [Fintype Λ] (a : Λ → ι → σ → k) (v : σ) (j : ι) :
    jacobianDualMatrix a v j =
      ∑ e : Λ, MvPolynomial.C (a e j v) * MvPolynomial.X (Sum.inr e) := by
  simp [jacobianDualMatrix, reducedJacobianDualMatrix, map_sum, map_mul, MvPolynomial.rename_X]

@[simp]
theorem map_modMaximalIdealHom_jacobianDualMatrix [Fintype Λ] (a : Λ → ι → σ → k) :
    (jacobianDualMatrix a).map (modMaximalIdealHom k σ Λ) = reducedJacobianDualMatrix a := by
  ext v j
  simp [jacobianDualMatrix]

/-- `jacobianDualMatrix a` is a Jacobian dual of `linearPresentationMatrix a`. -/
theorem isJacobianDual_jacobianDualMatrix [Fintype σ] [Fintype Λ] (a : Λ → ι → σ → k) :
    IsJacobianDual (linearPresentationMatrix a) (jacobianDualMatrix a) := by
  refine ⟨fun v j ↦ ?_, fun j ↦ ?_⟩
  · rw [jacobianDualMatrix_apply]
    refine MvPolynomial.IsWeightedHomogeneous.sum Finset.univ _ _ fun e _ ↦ ?_
    have hmul := (MvPolynomial.isWeightedHomogeneous_C
      (Sum.elim (fun _ : σ ↦ (0 : ℕ)) (fun _ : Λ ↦ 1)) (a e j v)).mul
      (MvPolynomial.isWeightedHomogeneous_X k
        (Sum.elim (fun _ : σ ↦ (0 : ℕ)) (fun _ : Λ ↦ 1)) (Sum.inr e))
    simpa only [Sum.elim_inr, zero_add] using hmul
  · simp only [linearPresentationMatrix_apply, jacobianDualMatrix_apply, map_sum, map_mul,
      MvPolynomial.rename_C, MvPolynomial.rename_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    ring

/-- **Uniqueness of the reduced Jacobian dual**: for any presentation matrix `φ` and any two
Jacobian duals `B₁, B₂` of `φ`, their reductions modulo `m = (x_v)` agree entrywise, and in fact
equal the `x_v`-partial derivative of `[T] · φ` reduced modulo `m`. -/
theorem IsJacobianDual.map_modMaximalIdealHom_apply_eq [Fintype σ] [Fintype Λ]
    {φ : Matrix Λ ι (MvPolynomial σ k)}
    {B : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)} (hB : IsJacobianDual φ B) (v : σ) (j : ι) :
    modMaximalIdealHom k σ Λ (B v j) =
      modMaximalIdealHom k σ Λ
        (MvPolynomial.pderiv (Sum.inl v)
          (∑ e : Λ, MvPolynomial.X (Sum.inr e) * MvPolynomial.rename Sum.inl (φ e j))) := by
  classical
  rw [hB.2 j, map_sum, map_sum]
  rw [Finset.sum_eq_single v]
  · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, map_add, map_mul,
      modMaximalIdealHom_X_inl, zero_mul, add_zero]
  · intro w _ hwv
    rw [MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (by intro h; exact hwv (Sum.inl.inj h)),
      zero_mul, zero_add, map_mul, modMaximalIdealHom_X_inl, zero_mul]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

/-- Any two Jacobian duals of the same presentation matrix `φ` have the exact same reduced Jacobian
dual modulo `m = (x_v | v ∈ σ)`. -/
theorem IsJacobianDual.map_modMaximalIdealHom_eq [Fintype σ] [Fintype Λ]
    {φ : Matrix Λ ι (MvPolynomial σ k)}
    {B₁ B₂ : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)}
    (h₁ : IsJacobianDual φ B₁) (h₂ : IsJacobianDual φ B₂) :
    B₁.map (modMaximalIdealHom k σ Λ) = B₂.map (modMaximalIdealHom k σ Λ) := by
  ext v j
  simp only [Matrix.map_apply]
  rw [h₁.map_modMaximalIdealHom_apply_eq v j, h₂.map_modMaximalIdealHom_apply_eq v j]

/-- If the columns of `φ` are syzygies of a generating family `s : Λ → MvPolynomial σ k` of `I`,
then each column of `[x] · B` lies in `RingHom.ker (mvPolynomialSumEval s hs)`. -/
theorem IsJacobianDual.sum_X_inl_mul_mem_ker_mvPolynomialSumEval [Fintype σ] [Fintype Λ]
    {I : Ideal (MvPolynomial σ k)} {s : Λ → MvPolynomial σ k} (hs : ∀ e, s e ∈ I)
    {φ : Matrix Λ ι (MvPolynomial σ k)} {B : Matrix σ ι (MvPolynomial (σ ⊕ Λ) k)}
    (hB : IsJacobianDual φ B) (hsyz : ∀ j : ι, ∑ e : Λ, φ e j * s e = 0) (j : ι) :
    ∑ v : σ, MvPolynomial.X (Sum.inl v) * B v j ∈
      RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) := by
  rw [RingHom.mem_ker, RingHom.coe_coe, ← hB.2 j, map_sum]
  have h1 :
      ∑ e : Λ, mvPolynomialSumEval s hs
        (MvPolynomial.X (Sum.inr e) * MvPolynomial.rename Sum.inl (φ e j)) =
      ∑ e : Λ, monomialDegreeOne (hs e) *
        algebraMap (MvPolynomial σ k) (reesAlgebra I) (φ e j) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul, mvPolynomialSumEval_X_inr, mvPolynomialSumEval_rename_inl]
  rw [h1]
  apply Subtype.ext
  push_cast
  have hterm : ∀ e : Λ,
      ((monomialDegreeOne (hs e) : reesAlgebra I) : Polynomial (MvPolynomial σ k)) *
        (algebraMap (MvPolynomial σ k) (Polynomial (MvPolynomial σ k))) (φ e j) =
      Polynomial.monomial 1 (φ e j * s e) := by
    intro e
    rw [coe_monomialDegreeOne, Polynomial.algebraMap_eq, mul_comm, Polynomial.C_mul_monomial]
  simp_rw [hterm]
  rw [← map_sum, hsyz j, map_zero]

end JacobianDual

end reesAlgebra

/-! ### Taylor resolution cofactors and presentation columns -/

namespace MvPolynomial

section TaylorPresentation

variable {k σ Λ : Type*} [CommRing k]

/-- The least common multiple exponent `m(e₁) ⊔ m(e₂)` of two monomials in `σ →₀ ℕ`. -/
noncomputable def taylorLcm (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) : σ →₀ ℕ :=
  m e₁ ⊔ m e₂

theorem taylorLcm_def (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    taylorLcm m e₁ e₂ = m e₁ ⊔ m e₂ := rfl

theorem taylorLcm_comm (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    taylorLcm m e₁ e₂ = taylorLcm m e₂ e₁ :=
  sup_comm _ _

/-- The Taylor cofactor exponent `lcm(m(e₁), m(e₂)) - m(e₁)` in `σ →₀ ℕ`. -/
noncomputable def taylorCofactor (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) : σ →₀ ℕ :=
  taylorLcm m e₁ e₂ - m e₁

theorem taylorCofactor_def (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    taylorCofactor m e₁ e₂ = m e₁ ⊔ m e₂ - m e₁ := rfl

@[simp, grind =]
theorem taylorCofactor_self (m : Λ → σ →₀ ℕ) (e : Λ) :
    taylorCofactor m e e = 0 := by
  simp [taylorCofactor, taylorLcm]

theorem taylorCofactor_add_self (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    taylorCofactor m e₁ e₂ + m e₁ = taylorLcm m e₁ e₂ :=
  tsub_add_cancel_of_le le_sup_left

theorem taylorCofactor_mul_monomial (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    MvPolynomial.monomial (taylorCofactor m e₁ e₂) (1 : k) * MvPolynomial.monomial (m e₁) 1 =
      MvPolynomial.monomial (taylorLcm m e₁ e₂) 1 := by
  rw [MvPolynomial.monomial_mul_monomial, mul_one, taylorCofactor_add_self]

/-- The fundamental Taylor syzygy identity:
`(lcm / f_{e₁}) * f_{e₁} - (lcm / f_{e₂}) * f_{e₂} = 0`. -/
theorem taylor_syzygy_eq_zero (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    MvPolynomial.monomial (taylorCofactor m e₁ e₂) (1 : k) * MvPolynomial.monomial (m e₁) 1 -
      MvPolynomial.monomial (taylorCofactor m e₂ e₁) (1 : k) * MvPolynomial.monomial (m e₂) 1 =
      0 := by
  rw [taylorCofactor_mul_monomial, taylorCofactor_mul_monomial, taylorLcm_comm, sub_self]

variable (k) in
/-- The `(e₁, e₂)`-column of the Taylor presentation matrix for a monomial family `m : Λ → σ →₀ ℕ`,
having entry `+ X^{lcm / m(e₁)}` at row `e₁`, `- X^{lcm / m(e₂)}` at row `e₂` (for `e₁ ≠ e₂`),
and `0` elsewhere. -/
noncomputable def taylorPresentationCol [DecidableEq Λ]
    (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) (e : Λ) : MvPolynomial σ k :=
  if e = e₁ then MvPolynomial.monomial (taylorCofactor m e₁ e₂) 1
  else if e = e₂ then -MvPolynomial.monomial (taylorCofactor m e₂ e₁) 1
  else 0

@[simp]
theorem taylorPresentationCol_fst [DecidableEq Λ] (m : Λ → σ →₀ ℕ) (e₁ e₂ : Λ) :
    taylorPresentationCol k m e₁ e₂ e₁ = MvPolynomial.monomial (taylorCofactor m e₁ e₂) 1 := by
  simp [taylorPresentationCol]

@[simp]
theorem taylorPresentationCol_snd [DecidableEq Λ] (m : Λ → σ →₀ ℕ) {e₁ e₂ : Λ} (hne : e₁ ≠ e₂) :
    taylorPresentationCol k m e₁ e₂ e₂ = -MvPolynomial.monomial (taylorCofactor m e₂ e₁) 1 := by
  simp [taylorPresentationCol, hne.symm]

theorem taylorPresentationCol_of_ne [DecidableEq Λ] (m : Λ → σ →₀ ℕ) {e₁ e₂ e : Λ}
    (h₁ : e ≠ e₁) (h₂ : e ≠ e₂) :
    taylorPresentationCol k m e₁ e₂ e = 0 := by
  simp [taylorPresentationCol, h₁, h₂]

/-- Every off-diagonal Taylor presentation column is a syzygy of the monomial family `m`. -/
theorem sum_taylorPresentationCol_mul_monomial_eq_zero [Fintype Λ] [DecidableEq Λ]
    (m : Λ → σ →₀ ℕ) {e₁ e₂ : Λ} (hne : e₁ ≠ e₂) :
    ∑ e : Λ, taylorPresentationCol k m e₁ e₂ e * MvPolynomial.monomial (m e) 1 = 0 := by
  rw [Finset.sum_eq_add e₁ e₂ hne]
  · rw [taylorPresentationCol_fst, taylorPresentationCol_snd m hne, neg_mul, ← sub_eq_add_neg,
      taylor_syzygy_eq_zero]
  · intro e _ h
    rw [taylorPresentationCol_of_ne m h.1 h.2, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ e₁))
  · intro h; exact False.elim (h (Finset.mem_univ e₂))

/-- Every Taylor linear binomial `X^{lcm/f_{e₁}} T_{e₁} - X^{lcm/f_{e₂}} T_{e₂}` belongs to the
flattened Rees defining ideal `RingHom.ker (reesAlgebra.mvPolynomialSumEval ...)`. -/
theorem taylorBinomial_mem_ker_mvPolynomialSumEval
    {I : Ideal (MvPolynomial σ k)} (m : Λ → σ →₀ ℕ)
    (hs : ∀ e, MvPolynomial.monomial (m e) (1 : k) ∈ I) (e₁ e₂ : Λ) :
    MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor m e₁ e₂) 1) *
        MvPolynomial.X (Sum.inr e₁) -
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor m e₂ e₁) 1) *
        MvPolynomial.X (Sum.inr e₂) ∈
      RingHom.ker (RingHomClass.toRingHom
        (reesAlgebra.mvPolynomialSumEval (fun e ↦ MvPolynomial.monomial (m e) 1) hs)) := by
  rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, map_mul, map_mul,
    reesAlgebra.mvPolynomialSumEval_rename_inl, reesAlgebra.mvPolynomialSumEval_rename_inl,
    reesAlgebra.mvPolynomialSumEval_X_inr, reesAlgebra.mvPolynomialSumEval_X_inr, sub_eq_zero]
  apply Subtype.ext
  push_cast
  simp only [reesAlgebra.coe_monomialDegreeOne, Polynomial.algebraMap_eq,
    Polynomial.C_mul_monomial, taylorCofactor_mul_monomial, taylorLcm_comm]

/-- The linear form `∑ e, taylorPresentationCol k m e₁ e₂ e * T_e` belongs to the flattened
linear-syzygy ideal `reesAlgebra.sumLinearSyzygyIdeal` (and hence the Rees defining ideal). -/
theorem sum_taylorPresentationCol_mul_X_mem_sumLinearSyzygyIdeal [Fintype Λ] [DecidableEq Λ]
    {I : Ideal (MvPolynomial σ k)} (m : Λ → σ →₀ ℕ)
    (hs : ∀ e, MvPolynomial.monomial (m e) (1 : k) ∈ I) {e₁ e₂ : Λ} (hne : e₁ ≠ e₂) :
    ∑ e : Λ, MvPolynomial.rename Sum.inl (taylorPresentationCol k m e₁ e₂ e) *
        MvPolynomial.X (Sum.inr e) ∈
      reesAlgebra.sumLinearSyzygyIdeal (fun e ↦ MvPolynomial.monomial (m e) 1) hs := by
  have heq :
      ∑ e : Λ, MvPolynomial.rename Sum.inl (taylorPresentationCol k m e₁ e₂ e) *
        MvPolynomial.X (Sum.inr e) =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor m e₁ e₂) 1) *
          MvPolynomial.X (Sum.inr e₁) -
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial (taylorCofactor m e₂ e₁) 1) *
          MvPolynomial.X (Sum.inr e₂) := by
    rw [Finset.sum_eq_add e₁ e₂ hne]
    · rw [taylorPresentationCol_fst, taylorPresentationCol_snd m hne, map_neg, neg_mul,
        sub_eq_add_neg]
    · intro e _ h; rw [taylorPresentationCol_of_ne m h.1 h.2, map_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ e₁))
    · intro h; exact False.elim (h (Finset.mem_univ e₂))
  rw [heq]
  refine reesAlgebra.mem_sumLinearSyzygyIdeal_of_isWeightedHomogeneous ?_
    (RingHom.mem_ker.mp (taylorBinomial_mem_ker_mvPolynomialSumEval m hs e₁ e₂))
  have h0 (u : σ →₀ ℕ) :
      (MvPolynomial.rename (R := k) (Sum.inl : σ → σ ⊕ Λ)
        (MvPolynomial.monomial u (1 : k))).IsWeightedHomogeneous
        (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 0 := by
    rw [MvPolynomial.rename_monomial]
    have hw : Finsupp.weight (Sum.elim (fun _ : σ ↦ (0 : ℕ)) (fun _ : Λ ↦ 1))
        (Finsupp.mapDomain Sum.inl u) = 0 := by
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      simp
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ hw
  have h1 := (h0 (taylorCofactor m e₁ e₂)).mul
    (MvPolynomial.isWeightedHomogeneous_X k (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) (Sum.inr e₁))
  have h2 := (h0 (taylorCofactor m e₂ e₁)).mul
    (MvPolynomial.isWeightedHomogeneous_X k (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) (Sum.inr e₂))
  rw [zero_add] at h1 h2
  exact h1.sub h2

theorem sum_taylorPresentationCol_mul_X_mem_ker_mvPolynomialSumEval [Fintype Λ] [DecidableEq Λ]
    {I : Ideal (MvPolynomial σ k)} (m : Λ → σ →₀ ℕ)
    (hs : ∀ e, MvPolynomial.monomial (m e) (1 : k) ∈ I) {e₁ e₂ : Λ} (hne : e₁ ≠ e₂) :
    ∑ e : Λ, MvPolynomial.rename Sum.inl (taylorPresentationCol k m e₁ e₂ e) *
        MvPolynomial.X (Sum.inr e) ∈
      RingHom.ker (RingHomClass.toRingHom
        (reesAlgebra.mvPolynomialSumEval (fun e ↦ MvPolynomial.monomial (m e) 1) hs)) :=
  reesAlgebra.sumLinearSyzygyIdeal_le_ker_mvPolynomialSumEval _ hs
    (sum_taylorPresentationCol_mul_X_mem_sumLinearSyzygyIdeal m hs hne)

end TaylorPresentation

end MvPolynomial

/-! ### Monomials, binomials, and square-free coprime binomials -/

namespace MvPolynomial

section Binomials

variable {k E : Type*} [CommRing k]

/-- A polynomial `p ∈ MvPolynomial E k` is a *monomial polynomial* (possibly zero) if `p = c X^m`
for some exponent `m : E →₀ ℕ` and scalar `c : k`. -/
def IsMonomialPoly (p : MvPolynomial E k) : Prop :=
  ∃ (m : E →₀ ℕ) (c : k), p = MvPolynomial.monomial m c

theorem isMonomialPoly_def (p : MvPolynomial E k) :
    IsMonomialPoly p ↔ ∃ (m : E →₀ ℕ) (c : k), p = MvPolynomial.monomial m c := Iff.rfl

@[simp]
theorem isMonomialPoly_zero : IsMonomialPoly (0 : MvPolynomial E k) :=
  ⟨0, 0, MvPolynomial.monomial_zero.symm⟩

@[simp]
theorem isMonomialPoly_one : IsMonomialPoly (1 : MvPolynomial E k) :=
  ⟨0, 1, rfl⟩

@[simp]
theorem isMonomialPoly_C (c : k) : IsMonomialPoly (MvPolynomial.C c : MvPolynomial E k) :=
  ⟨0, c, rfl⟩

@[simp]
theorem isMonomialPoly_X (e : E) : IsMonomialPoly (MvPolynomial.X e : MvPolynomial E k) :=
  ⟨Finsupp.single e 1, 1, rfl⟩

@[simp]
theorem isMonomialPoly_monomial (m : E →₀ ℕ) (c : k) :
    IsMonomialPoly (MvPolynomial.monomial m c) :=
  ⟨m, c, rfl⟩

theorem IsMonomialPoly.neg {p : MvPolynomial E k} (hp : IsMonomialPoly p) :
    IsMonomialPoly (-p) := by
  rcases hp with ⟨m, c, rfl⟩
  exact ⟨m, -c, by rw [map_neg]⟩

theorem IsMonomialPoly.mul {p q : MvPolynomial E k}
    (hp : IsMonomialPoly p) (hq : IsMonomialPoly q) :
    IsMonomialPoly (p * q) := by
  rcases hp with ⟨m₁, c₁, rfl⟩
  rcases hq with ⟨m₂, c₂, rfl⟩
  exact ⟨m₁ + m₂, c₁ * c₂, MvPolynomial.monomial_mul_monomial⟩

theorem IsMonomialPoly.card_support_le_one {p : MvPolynomial E k} (hp : IsMonomialPoly p) :
    p.support.card ≤ 1 := by
  rcases hp with ⟨m, c, rfl⟩
  exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)

theorem isMonomialPoly_iff_card_support_le_one (p : MvPolynomial E k) :
    IsMonomialPoly p ↔ p.support.card ≤ 1 := by
  classical
  refine ⟨IsMonomialPoly.card_support_le_one, fun h ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [Finset.card_eq_zero, MvPolynomial.support_eq_empty] at h0
    rw [h0]; exact isMonomialPoly_zero
  · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
    refine ⟨m, p.coeff m, ?_⟩
    conv_lhs => rw [p.as_sum, hm, Finset.sum_singleton]

/-- A polynomial `p ∈ MvPolynomial E k` is a *binomial* if it is a sum of at most two monomials
`c₁ X^{m₁} + c₂ X^{m₂}`. -/
def IsBinomial (p : MvPolynomial E k) : Prop :=
  ∃ (m₁ m₂ : E →₀ ℕ) (c₁ c₂ : k),
    p = MvPolynomial.monomial m₁ c₁ + MvPolynomial.monomial m₂ c₂

theorem isBinomial_def (p : MvPolynomial E k) :
    IsBinomial p ↔ ∃ (m₁ m₂ : E →₀ ℕ) (c₁ c₂ : k),
      p = MvPolynomial.monomial m₁ c₁ + MvPolynomial.monomial m₂ c₂ := Iff.rfl

@[simp]
theorem isBinomial_zero : IsBinomial (0 : MvPolynomial E k) :=
  ⟨0, 0, 0, 0, by simp⟩

theorem IsMonomialPoly.isBinomial {p : MvPolynomial E k} (hp : IsMonomialPoly p) :
    IsBinomial p := by
  rcases hp with ⟨m, c, rfl⟩
  exact ⟨m, 0, c, 0, by simp⟩

theorem IsBinomial.neg {p : MvPolynomial E k} (hp : IsBinomial p) :
    IsBinomial (-p) := by
  rcases hp with ⟨m₁, m₂, c₁, c₂, rfl⟩
  exact ⟨m₁, m₂, -c₁, -c₂, by rw [neg_add, ← map_neg, ← map_neg]⟩

theorem IsMonomialPoly.mul_isBinomial {p q : MvPolynomial E k}
    (hp : IsMonomialPoly p) (hq : IsBinomial q) :
    IsBinomial (p * q) := by
  rcases hp with ⟨m, c, rfl⟩
  rcases hq with ⟨m₁, m₂, c₁, c₂, rfl⟩
  refine ⟨m + m₁, m + m₂, c * c₁, c * c₂, ?_⟩
  rw [mul_add, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]

theorem IsBinomial.card_support_le_two {p : MvPolynomial E k} (hp : IsBinomial p) :
    p.support.card ≤ 2 := by
  classical
  rcases hp with ⟨m₁, m₂, c₁, c₂, rfl⟩
  calc (MvPolynomial.monomial m₁ c₁ + MvPolynomial.monomial m₂ c₂).support.card
      ≤ ((MvPolynomial.monomial m₁ c₁).support ∪ (MvPolynomial.monomial m₂ c₂).support).card :=
        Finset.card_le_card MvPolynomial.support_add
    _ ≤ (MvPolynomial.monomial m₁ c₁).support.card +
          (MvPolynomial.monomial m₂ c₂).support.card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (isMonomialPoly_monomial m₁ c₁).card_support_le_one
        (isMonomialPoly_monomial m₂ c₂).card_support_le_one
    _ = 2 := rfl

theorem isBinomial_iff_card_support_le_two (p : MvPolynomial E k) :
    IsBinomial p ↔ p.support.card ≤ 2 := by
  classical
  refine ⟨IsBinomial.card_support_le_two, fun h ↦ ?_⟩
  have hc : p.support.card = 0 ∨ p.support.card = 1 ∨ p.support.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero, MvPolynomial.support_eq_empty] at h0
    rw [h0]; exact isBinomial_zero
  · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
    refine ⟨m, 0, p.coeff m, 0, ?_⟩
    conv_lhs => rw [p.as_sum, hm, Finset.sum_singleton]
    simp
  · obtain ⟨m₁, m₂, hne, hm⟩ := Finset.card_eq_two.mp h2
    refine ⟨m₁, m₂, p.coeff m₁, p.coeff m₂, ?_⟩
    conv_lhs => rw [p.as_sum, hm, Finset.sum_pair hne]

/-- Over a ring without zero divisors, cancelling a nonzero monomial factor preserves binomiality.
-/
theorem IsMonomialPoly.isBinomial_of_mul_left [NoZeroDivisors k] {p q : MvPolynomial E k}
    (hp : IsMonomialPoly p) (hp0 : p ≠ 0) (hpq : IsBinomial (p * q)) :
    IsBinomial q := by
  classical
  rcases hp with ⟨m, c, rfl⟩
  have hc : c ≠ 0 := fun h ↦ hp0 (h ▸ MvPolynomial.monomial_zero)
  rw [isBinomial_iff_card_support_le_two]
  have hsub : q.support.map ⟨(m + ·), add_right_injective m⟩ ⊆
      (MvPolynomial.monomial m c * q).support := by
    intro d hd
    rcases Finset.mem_map.mp hd with ⟨d', hd', rfl⟩
    rw [MvPolynomial.mem_support_iff] at hd' ⊢
    dsimp only [Function.Embedding.coeFn_mk]
    rw [MvPolynomial.coeff_monomial_mul]
    exact mul_ne_zero hc hd'
  calc q.support.card
      = (q.support.map ⟨(m + ·), add_right_injective m⟩).card := (Finset.card_map _).symm
    _ ≤ (MvPolynomial.monomial m c * q).support.card := Finset.card_le_card hsub
    _ ≤ 2 := hpq.card_support_le_two

variable (k) in
/-- Product of variables `∏ e ∈ s, X e` in `MvPolynomial E k`. -/
noncomputable def monomialProd (s : Finset E) : MvPolynomial E k :=
  ∏ e ∈ s, MvPolynomial.X e

@[simp]
theorem monomialProd_empty : monomialProd k (∅ : Finset E) = 1 :=
  Finset.prod_empty

theorem monomialProd_eq_monomial (s : Finset E) :
    monomialProd k s = MvPolynomial.monomial (∑ e ∈ s, Finsupp.single e 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomialProd]
  | insert a s ha ih =>
    rw [monomialProd, Finset.prod_insert ha, ← monomialProd, ih, Finset.sum_insert ha,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-- A polynomial `p ∈ MvPolynomial E k` is a *monic square-free coprime binomial of degree `t`*
if `p = ∏_{e ∈ A} X_e - ∏_{e ∈ B} X_e` for disjoint `t`-element subsets `A, B : Finset E`. -/
def IsSquareFreeCoprimeBinomial (p : MvPolynomial E k) (t : ℕ) : Prop :=
  ∃ A B : Finset E, Disjoint A B ∧ A.card = t ∧ B.card = t ∧
    p = monomialProd k A - monomialProd k B

theorem isSquareFreeCoprimeBinomial_def (p : MvPolynomial E k) (t : ℕ) :
    IsSquareFreeCoprimeBinomial p t ↔
      ∃ A B : Finset E, Disjoint A B ∧ A.card = t ∧ B.card = t ∧
        p = monomialProd k A - monomialProd k B := Iff.rfl

theorem IsSquareFreeCoprimeBinomial.neg {p : MvPolynomial E k} {t : ℕ}
    (hp : IsSquareFreeCoprimeBinomial p t) :
    IsSquareFreeCoprimeBinomial (-p) t := by
  rcases hp with ⟨A, B, hAB, hA, hB, rfl⟩
  exact ⟨B, A, hAB.symm, hB, hA, by ring⟩

theorem IsSquareFreeCoprimeBinomial.isBinomial {p : MvPolynomial E k} {t : ℕ}
    (hp : IsSquareFreeCoprimeBinomial p t) :
    IsBinomial p := by
  rcases hp with ⟨A, B, _, _, _, rfl⟩
  refine ⟨∑ e ∈ A, Finsupp.single e 1, ∑ e ∈ B, Finsupp.single e 1, 1, -1, ?_⟩
  rw [monomialProd_eq_monomial, monomialProd_eq_monomial, map_neg, sub_eq_add_neg]

/-- The ideal generated by all binomial elements of an ideal `I ⊆ MvPolynomial E k`. -/
noncomputable def binomialPart (I : Ideal (MvPolynomial E k)) : Ideal (MvPolynomial E k) :=
  Ideal.span {p ∈ I | IsBinomial p}

theorem binomialPart_le (I : Ideal (MvPolynomial E k)) : binomialPart I ≤ I :=
  Ideal.span_le.mpr fun _ hp ↦ hp.1

theorem mem_binomialPart_of_mem_of_isBinomial {I : Ideal (MvPolynomial E k)}
    {p : MvPolynomial E k} (hpI : p ∈ I) (hpB : IsBinomial p) :
    p ∈ binomialPart I :=
  Ideal.subset_span ⟨hpI, hpB⟩

end Binomials

end MvPolynomial

/-! ### Matrix minors, determinantal ideals, and cyclic bidiagonal determinants -/

namespace Matrix

section DeterminantalIdeals

variable {R m n : Type*} [CommRing R]

/-- The set of all `t × t` minors `det (A.submatrix r c)` of `A : Matrix m n R`, indexed by
injective embeddings `r : Fin t ↪ m` and `c : Fin t ↪ n`. -/
def tMinors (A : Matrix m n R) (t : ℕ) : Set R :=
  {d | ∃ (r : Fin t ↪ m) (c : Fin t ↪ n), (A.submatrix r c).det = d}

theorem mem_tMinors_iff (A : Matrix m n R) (t : ℕ) (d : R) :
    d ∈ tMinors A t ↔ ∃ (r : Fin t ↪ m) (c : Fin t ↪ n), (A.submatrix r c).det = d :=
  Iff.rfl

@[simp]
theorem det_submatrix_mem_tMinors (A : Matrix m n R) {t : ℕ}
    (r : Fin t ↪ m) (c : Fin t ↪ n) :
    (A.submatrix r c).det ∈ tMinors A t :=
  ⟨r, c, rfl⟩

/-- The `t`-th determinantal ideal `I_t(A)` generated by all `t × t` minors of `A`. -/
def determinantalIdeal (A : Matrix m n R) (t : ℕ) : Ideal R :=
  Ideal.span (tMinors A t)

theorem determinantalIdeal_def (A : Matrix m n R) (t : ℕ) :
    determinantalIdeal A t = Ideal.span (tMinors A t) := rfl

theorem det_submatrix_mem_determinantalIdeal (A : Matrix m n R) {t : ℕ}
    (r : Fin t ↪ m) (c : Fin t ↪ n) :
    (A.submatrix r c).det ∈ determinantalIdeal A t :=
  Ideal.subset_span (det_submatrix_mem_tMinors A r c)

theorem determinantalIdeal_le_iff (A : Matrix m n R) (t : ℕ) {I : Ideal R} :
    determinantalIdeal A t ≤ I ↔
      ∀ (r : Fin t ↪ m) (c : Fin t ↪ n), (A.submatrix r c).det ∈ I := by
  rw [determinantalIdeal, Ideal.span_le]
  exact ⟨fun h r c ↦ h ⟨r, c, rfl⟩, fun h _ ⟨r, c, hd⟩ ↦ hd ▸ h r c⟩

@[simp]
theorem determinantalIdeal_zero (A : Matrix m n R) :
    determinantalIdeal A 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa only [Matrix.det_isEmpty] using det_submatrix_mem_determinantalIdeal A
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩ ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

/-- Removing zero columns does not change the determinantal ideal `I_t(A)`. -/
theorem determinantalIdeal_submatrix_of_zero_cols {n' : Type*} (A : Matrix m n R)
    (e : n' ↪ n) (hzero : ∀ j : n, j ∉ Set.range e → ∀ i : m, A i j = 0) (t : ℕ) :
    determinantalIdeal (A.submatrix id e) t = determinantalIdeal A t := by
  apply le_antisymm
  · rw [determinantalIdeal_le_iff]
    intro r c
    exact det_submatrix_mem_determinantalIdeal A r (c.trans e)
  · rw [determinantalIdeal_le_iff]
    intro r c
    by_cases h : ∀ k : Fin t, c k ∈ Set.range e
    · choose f hf using h
      have hf_inj : Function.Injective f := fun a b hab ↦
        c.injective (by rw [← hf a, ← hf b, hab])
      let fe : Fin t ↪ n' := ⟨f, hf_inj⟩
      have hsub : A.submatrix r c = (A.submatrix id e).submatrix r fe := by
        ext i j; simp [fe, hf j]
      rw [hsub]
      exact det_submatrix_mem_determinantalIdeal _ r fe
    · push Not at h
      obtain ⟨k, hk⟩ := h
      have hcol : ∀ i : Fin t, (A.submatrix r c) i k = 0 := fun i ↦ hzero (c k) hk (r i)
      rw [Matrix.det_eq_zero_of_column_eq_zero k hcol]
      exact Ideal.zero_mem _

/-- Removing zero rows does not change the determinantal ideal `I_t(A)`. -/
theorem determinantalIdeal_submatrix_of_zero_rows {m' : Type*} (A : Matrix m n R)
    (e : m' ↪ m) (hzero : ∀ i : m, i ∉ Set.range e → ∀ j : n, A i j = 0) (t : ℕ) :
    determinantalIdeal (A.submatrix e id) t = determinantalIdeal A t := by
  apply le_antisymm
  · rw [determinantalIdeal_le_iff]
    intro r c
    exact det_submatrix_mem_determinantalIdeal A (r.trans e) c
  · rw [determinantalIdeal_le_iff]
    intro r c
    by_cases h : ∀ k : Fin t, r k ∈ Set.range e
    · choose f hf using h
      have hf_inj : Function.Injective f := fun a b hab ↦
        r.injective (by rw [← hf a, ← hf b, hab])
      let fe : Fin t ↪ m' := ⟨f, hf_inj⟩
      have hsub : A.submatrix r c = (A.submatrix e id).submatrix fe c := by
        ext i j; simp [fe, hf i]
      rw [hsub]
      exact det_submatrix_mem_determinantalIdeal _ fe c
    · push Not at h
      obtain ⟨k, hk⟩ := h
      have hrow : ∀ j : Fin t, (A.submatrix r c) k j = 0 := fun j ↦ hzero (r k) hk (c j)
      rw [Matrix.det_eq_zero_of_row_eq_zero k hrow]
      exact Ideal.zero_mem _

/-- The determinantal rank of a matrix `A`: the supremum of sizes `t` for which `A` has a
nonzero `t × t` minor (and `0` if `A = 0`). -/
noncomputable def determinantalRank (A : Matrix m n R) : ℕ :=
  sSup {t : ℕ | ∃ d ∈ tMinors A t, d ≠ 0}

theorem le_min_card_of_mem_tMinors_ne_zero [Fintype m] [Fintype n] {A : Matrix m n R}
    {t : ℕ} {d : R} (hd : d ∈ tMinors A t) :
    t ≤ min (Fintype.card m) (Fintype.card n) := by
  rcases hd with ⟨r, c, _⟩
  exact le_min (by simpa using Fintype.card_le_of_injective r r.injective)
    (by simpa using Fintype.card_le_of_injective c c.injective)

theorem determinantalRank_le_min_card [Fintype m] [Fintype n] (A : Matrix m n R) :
    determinantalRank A ≤ min (Fintype.card m) (Fintype.card n) := by
  by_cases hne : ({t : ℕ | ∃ d ∈ tMinors A t, d ≠ 0}).Nonempty
  · exact csSup_le hne fun _ ⟨_, hd, _⟩ ↦ le_min_card_of_mem_tMinors_ne_zero hd
  · rw [determinantalRank, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

theorem le_determinantalRank_of_mem_tMinors_ne_zero [Finite m] [Finite n] {A : Matrix m n R}
    {t : ℕ} {d : R} (hd : d ∈ tMinors A t) (hd0 : d ≠ 0) :
    t ≤ determinantalRank A := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  exact le_csSup ⟨min (Fintype.card m) (Fintype.card n), fun _ ⟨_, h, _⟩ ↦
    le_min_card_of_mem_tMinors_ne_zero h⟩ ⟨d, hd, hd0⟩

theorem determinantalIdeal_eq_bot_of_determinantalRank_lt [Finite m] [Finite n]
    (A : Matrix m n R) {t : ℕ} (ht : determinantalRank A < t) :
    determinantalIdeal A t = ⊥ := by
  rw [eq_bot_iff, determinantalIdeal_le_iff]
  intro r c
  rw [Ideal.mem_bot]
  by_contra hne
  have hle := le_determinantalRank_of_mem_tMinors_ne_zero (det_submatrix_mem_tMinors A r c) hne
  omega

/-- Row and column permutations multiply the determinant by a sign `ε ∈ {1, -1}`. -/
theorem det_submatrix_equiv_mul_sign [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (er ec : m ≃ m) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ (A.submatrix er ec).det = ε * A.det := by
  have hdet : (A.submatrix er ec).det =
      (Equiv.Perm.sign er * Equiv.Perm.sign ec : ℤ) * A.det := by
    have h1 : A.submatrix er ec = (A.submatrix er id).submatrix id ec := by
      ext i j; rfl
    rw [h1, Matrix.det_permute', Matrix.det_permute]
    push_cast; ring
  refine ⟨((Equiv.Perm.sign er * Equiv.Perm.sign ec : ℤ) : R), ?_, hdet⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign er) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign ec) with h2 | h2 <;>
    simp [h1, h2]

end DeterminantalIdeals

section CyclicBidiagonal

variable {R : Type*} [CommRing R]

/-- The `t × t` cyclic bidiagonal matrix with diagonal entries `a j` at `(j, j)` and subdiagonal
cyclic entries `-b j` at `((j + 1) % t, j)`. For `t ≥ 2`, its determinant is
`∏ j, a j - ∏ j, b j`. -/
def cyclicBidiagonalMatrix {t : ℕ} (a b : Fin t → R) : Matrix (Fin t) (Fin t) R :=
  Matrix.of fun i j ↦
    if i = j then a j
    else if (j.val + 1) % t = i.val then -b j
    else 0

@[simp]
theorem cyclicBidiagonalMatrix_apply {t : ℕ} (a b : Fin t → R) (i j : Fin t) :
    cyclicBidiagonalMatrix a b i j =
      if i = j then a j
      else if (j.val + 1) % t = i.val then -b j
      else 0 := rfl

private def cyclicShiftPerm {t : ℕ} (ht : 0 < t) : Equiv.Perm (Fin t) where
  toFun j := ⟨(j.val + 1) % t, Nat.mod_lt _ ht⟩
  invFun j := ⟨(j.val + t - 1) % t, Nat.mod_lt _ ht⟩
  left_inv j := by
    ext; dsimp only
    by_cases h : j.val + 1 < t
    · rw [Nat.mod_eq_of_lt h, show j.val + 1 + t - 1 = j.val + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = t := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv j := by
    ext; dsimp only
    by_cases h : j.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t),
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · have h1 : j.val + t - 1 = (j.val - 1) + t := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < t),
        show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

private lemma sign_cyclicShiftPerm {t : ℕ} (ht : 2 ≤ t) :
    (Equiv.Perm.sign (cyclicShiftPerm (by omega : 0 < t)) : ℤ) = (-1 : ℤ) ^ (t - 1) := by
  have hmul : ∀ m : ℕ, (hm : m ≤ t - 1) →
      ∃ σ : Equiv.Perm (Fin t),
        (∀ j : Fin t, σ j =
          if hlt : j.val < m then ⟨j.val + 1, by omega⟩
          else if j.val = m then ⟨0, by omega⟩
          else j) ∧
        (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun j ↦ ?_, by simp⟩
      by_cases hj : j.val = 0
      · simp [hj, Fin.ext_iff]
      · simp [hj]
    | succ m ih =>
      intro hm
      obtain ⟨σ, hσ, hsign⟩ := ih (by omega)
      let τ : Equiv.Perm (Fin t) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩
      refine ⟨σ * τ, fun j ↦ ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        by_cases hjm : j.val = m
        · have hjeq : j = ⟨m, by omega⟩ := Fin.ext hjm
          rw [hjeq]
          have h1 : τ ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := Equiv.swap_apply_left _ _
          rw [h1, hσ]
          have hlt : m < m + 1 := Nat.lt_succ_self m
          have hne : ¬ (m + 1 < m) := by omega
          simp [hlt, hne]
        · by_cases hjm1 : j.val = m + 1
          · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext hjm1
            rw [hjeq]
            have h1 : τ ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := Equiv.swap_apply_right _ _
            rw [h1, hσ]
            simp
          · have ha : j ≠ ⟨m, by omega⟩ := fun h ↦ hjm (congrArg Fin.val h)
            have hb : j ≠ ⟨m + 1, by omega⟩ := fun h ↦ hjm1 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne ha hb, hσ]
            by_cases hlt : j.val < m
            · have hlt' : j.val < m + 1 := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ j.val < m + 1 := by omega
              simp [hlt, hlt', hjm, hjm1]
      · have hne_swap : (⟨m, by omega⟩ : Fin t) ≠ ⟨m + 1, by omega⟩ := by
          intro h
          have hv : m = m + 1 := congrArg Fin.val h
          omega
        rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap hne_swap, hsign]
        simp only [Units.val_neg, Units.val_one]
        ring
  obtain ⟨σ, hσ, hsign⟩ := hmul (t - 1) le_rfl
  have heq : cyclicShiftPerm (by omega : 0 < t) = σ := by
    ext j
    rw [hσ]
    simp only [cyclicShiftPerm, Equiv.coe_fn_mk]
    by_cases hlt : j.val < t - 1
    · simp [hlt, Nat.mod_eq_of_lt (by omega : j.val + 1 < t)]
    · have hj : j.val = t - 1 := by omega
      simp [hj, show t - 1 + 1 = t by omega, Nat.mod_self]
  rw [heq, hsign]

/-- **Determinant of a cyclic bidiagonal matrix**: for `t ≥ 2` and `a, b : Fin t → R`,
`det (cyclicBidiagonalMatrix a b) = ∏ j, a j - ∏ j, b j`. -/
theorem det_cyclicBidiagonalMatrix {t : ℕ} (ht : 2 ≤ t) (a b : Fin t → R) :
    (cyclicBidiagonalMatrix a b).det = ∏ j : Fin t, a j - ∏ j : Fin t, b j := by
  let cperm : Equiv.Perm (Fin t) := cyclicShiftPerm (by omega)
  have hcne : cperm ≠ 1 := by
    intro h
    have h0 := Equiv.congr_fun h ⟨0, by omega⟩
    have : (1 % t : ℕ) = 0 := congrArg Fin.val h0
    rw [Nat.mod_eq_of_lt (by omega : 1 < t)] at this
    exact one_ne_zero this
  have hterm : ∀ σ : Equiv.Perm (Fin t),
      σ ≠ 1 → σ ≠ cperm →
        ∏ j : Fin t, cyclicBidiagonalMatrix a b (σ j) j = 0 := by
    intro σ h1 hc
    by_contra hne
    have hnonzero : ∀ j : Fin t, cyclicBidiagonalMatrix a b (σ j) j ≠ 0 := fun j h0 ↦
      hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hcases : ∀ j : Fin t, σ j = j ∨ σ j = cperm j := by
      intro j
      have hj := hnonzero j
      simp only [cyclicBidiagonalMatrix_apply] at hj
      by_cases heq : σ j = j
      · exact Or.inl heq
      · simp only [heq, ↓reduceIte] at hj
        by_cases hmod : (j.val + 1) % t = (σ j).val
        · exact Or.inr (Fin.ext hmod.symm)
        · simp [hmod] at hj
    have hall_or : (∀ j : Fin t, σ j = j) ∨ (∀ j : Fin t, σ j = cperm j) := by
      by_cases h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩
      · left
        have hind : ∀ k : ℕ, (hk : k < t) → σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero => intro _; exact h0
          | succ k ih =>
            intro hk
            rcases hcases ⟨k + 1, hk⟩ with heq | heq
            · exact heq
            · exfalso
              have hk' := ih (by omega)
              obtain ⟨j, hj⟩ := σ.surjective ⟨k + 1, hk⟩
              rcases hcases j with hjj | hjc
              · have hjeq : j = ⟨k + 1, hk⟩ := hjj.symm.trans hj
                have h2 : cperm ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ := by
                  rw [← heq, ← hjeq, hjj, hjeq]
                have hval : (k + 2) % t = k + 1 := congrArg Fin.val h2
                by_cases hlt : k + 2 < t
                · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                · have : k + 2 = t := by omega
                  rw [this, Nat.mod_self] at hval; omega
              · have hcj : cperm j = ⟨k + 1, hk⟩ := hjc.symm.trans hj
                have hjval : (j.val + 1) % t = k + 1 := congrArg Fin.val hcj
                have hjv : j.val = k := by
                  by_cases h1 : j.val + 1 < t
                  · rw [Nat.mod_eq_of_lt h1] at hjval; omega
                  · have : j.val + 1 = t := by omega
                    rw [this, Nat.mod_self] at hjval; omega
                have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjv
                rw [hj_eq] at hj
                rw [hk'] at hj
                have : k = k + 1 := congrArg Fin.val hj
                omega
        exact fun j ↦ hind j.val j.isLt
      · right
        have h0c : σ ⟨0, by omega⟩ = cperm ⟨0, by omega⟩ :=
          (hcases ⟨0, by omega⟩).resolve_left h0
        have hind : ∀ k : ℕ, (hk : k < t) → σ ⟨k, hk⟩ = cperm ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero => intro _; exact h0c
          | succ k ih =>
            intro hk
            rcases hcases ⟨k + 1, hk⟩ with heq | heq
            · exfalso
              have hk' := ih (by omega)
              have hkc : cperm ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
                ext; simp [cperm, cyclicShiftPerm, Nat.mod_eq_of_lt hk]
              rw [hkc] at hk'
              have := σ.injective (hk'.trans heq.symm)
              have : k = k + 1 := congrArg Fin.val this
              omega
            · exact heq
        exact fun j ↦ hind j.val j.isLt
    rcases hall_or with hall | hall
    · exact h1 (Equiv.ext hall)
    · exact hc (Equiv.ext hall)
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin t)) cperm hcne.symm]
  · have hprod_1 : ∏ j : Fin t, cyclicBidiagonalMatrix a b ((1 : Equiv.Perm (Fin t)) j) j =
        ∏ j : Fin t, a j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    have hprod_c : ∏ j : Fin t, cyclicBidiagonalMatrix a b (cperm j) j =
        (-1 : R) ^ t * ∏ j : Fin t, b j := by
      have hterm_c : ∀ j : Fin t, cyclicBidiagonalMatrix a b (cperm j) j = (-1 : R) * b j := by
        intro j
        have hne : cperm j ≠ j := by
          intro heq
          have hval : (j.val + 1) % t = j.val := congrArg Fin.val heq
          by_cases hlt : j.val + 1 < t
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have : j.val + 1 = t := by omega
            rw [this, Nat.mod_self] at hval; omega
        rw [cyclicBidiagonalMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
        have hmod : (j.val + 1) % t = (cperm j).val := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmod)), neg_one_mul]
      simp_rw [hterm_c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod_1, hprod_c, map_one, one_smul, Units.smul_def, sign_cyclicShiftPerm ht,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add,
      show t - 1 + t = 2 * t - 1 by omega]
    have hodd : (-1 : R) ^ (2 * t - 1) = -1 := by
      have hodd' : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
      exact hodd'.neg_one_pow
    rw [hodd, neg_one_mul, sub_eq_add_neg]
  · intro σ _ h
    rw [hterm σ h.1 h.2, smul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro h; exact False.elim (h (Finset.mem_univ _))

end CyclicBidiagonal

section Witnesses

/-- Positive witness: over any nontrivial commutative ring `k`, the `2 × 2` cyclic bidiagonal
matrix with `a = ![X 0, X 1]` and `b = ![X 2, X 3]` has determinant `X 0 * X 1 - X 2 * X 3`,
which is a square-free coprime binomial of degree `2` and is not a monomial polynomial. -/
theorem cyclicBidiagonalMatrix_fin_two_witness (k : Type*) [CommRing k] [Nontrivial k] :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) k) :=
      cyclicBidiagonalMatrix ![MvPolynomial.X 0, MvPolynomial.X 1]
        ![MvPolynomial.X 2, MvPolynomial.X 3]
    M.det = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      MvPolynomial.IsSquareFreeCoprimeBinomial M.det 2 ∧
      ¬ MvPolynomial.IsMonomialPoly M.det := by
  intro M
  have hdet : M.det =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3 := by
    rw [det_cyclicBidiagonalMatrix (by omega)]
    simp [Fin.prod_univ_two]
  refine ⟨hdet, ?_, ?_⟩
  · refine ⟨{0, 1}, {2, 3}, by decide, by decide, by decide, ?_⟩
    rw [hdet]
    simp [MvPolynomial.monomialProd, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  · intro hmon
    rw [hdet] at hmon
    have hcard := hmon.card_support_le_one
    have hm1 : MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 1 =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hm2 : MvPolynomial.X (R := k) (2 : Fin 4) * MvPolynomial.X 3 =
        MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hne : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1 ≠
        Finsupp.single (2 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 := by
      intro h
      have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
      simp at hv
    have h01 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1 ∈
        (MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 1 -
          MvPolynomial.X 2 * MvPolynomial.X 3).support := by
      simp [hm1, hm2, hne]
    have h23 : Finsupp.single (2 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 ∈
        (MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 1 -
          MvPolynomial.X 2 * MvPolynomial.X 3).support := by
      simp [hm1, hm2, hne.symm]
    have h2 : 2 ≤ (MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 1 -
        MvPolynomial.X 2 * MvPolynomial.X 3).support.card := by
      have hsub : {Finsupp.single (0 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1,
          Finsupp.single (2 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1} ⊆
          (MvPolynomial.X (R := k) (0 : Fin 4) * MvPolynomial.X 1 -
            MvPolynomial.X 2 * MvPolynomial.X 3).support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({Finsupp.single (0 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1,
            Finsupp.single (2 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1} : Finset _).card :=
          (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

end Witnesses

end Matrix

