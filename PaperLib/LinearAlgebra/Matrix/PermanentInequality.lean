/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic
import TauCeti.LinearAlgebra.Matrix.Permanent.CharTwo
import TauCeti.LinearAlgebra.Matrix.Permanent.Ryser

/-!
# Marcus's Permanent Dominance Inequality for Positive Semidefinite Matrices

This module proves Marcus's permanent analogue of Hadamard's determinant inequality for real
positive semidefinite matrices, together with first-column and double Laplace expansion identities
for `Matrix.permanent`, explicit `2 × 2` and `3 × 3` permanent formulas, the Gram-matrix
sum-of-squares factorization in symmetric tensor coordinates, and positive semidefiniteness of
permanent compound matrices.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Matrix.permanent_succ_column_zero`: first-column Laplace expansion of
  `Matrix.permanent` on `Fin (n + 1)`.
* `PaperLib.Matrix.permanent_succ_succ_expand`: double Laplace expansion along column `0` and row
  `0` on `Fin (m + 2)`.
* `PaperLib.Matrix.permanent_fin_two` and `PaperLib.Matrix.permanent_fin_three`: explicit formulas
  for `2 × 2` and `3 × 3` permanents.
* `PaperLib.Matrix.factorial_mul_permanent_submatrix_mul_transpose` and
  `PaperLib.Matrix.factorial_mul_sum_permanent_submatrix_mul_transpose`: Gram-matrix identities
  expressing `(Fintype.card β)! * ((W * Wᵀ).submatrix r s).permanent` and the associated quadratic
  form as explicit inner products and sums of squares over index tuples `β → κ`.
* `PaperLib.Matrix.PosSemidef.permanent_submatrix_posSemidef`: for any real positive semidefinite
  matrix `B`, the permanent compound matrix `(i, j) ↦ (B.submatrix (p i) (p j)).permanent` is
  positive semidefinite.
* `PaperLib.Matrix.PosSemidef.permanent_ge_diag_mul_submatrix` and
  `PaperLib.Matrix.PosSemidef.permanent_ge_diag_mul_submatrix_subtype`: one-step Marcus dominance
  bounds `M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent ≤ M.permanent` and the subtype version
  for any index `i₀ : ι`.
* `PaperLib.Matrix.PosSemidef.permanent_ge_prod_diag` and
  `PaperLib.Matrix.PosDef.permanent_pos`: Marcus's permanent dominance inequality
  `∏ i : ι, M i i ≤ M.permanent` for real positive semidefinite matrices and strict positivity of
  the permanent for positive definite matrices.

## References

* M. Marcus, *The permanent analogue of the Hadamard determinant theorem*, Bulletin of the American
  Mathematical Society **69** (1963), 494--496.
* M. Marcus, *The Hadamard theorem for permanents*, Proceedings of the American Mathematical Society
  **15** (1964), 967--973.

## Tags

permanent, positive semidefinite, Marcus inequality, Hadamard inequality, Gram matrix
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-! ### Section 1: Laplace Expansion of the Permanent -/

section LaplaceExpansion

/-- Laplace expansion of `Matrix.permanent` along column `0`. -/
theorem permanent_succ_column_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent = ∑ i : Fin (n + 1), M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  simpa [Fin.succAbove_zero] using _root_.Matrix.permanent_succ_column M 0

private lemma permanent_succ_row_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent = ∑ j : Fin (n + 1), M 0 j * (M.submatrix Fin.succ j.succAbove).permanent := by
  rw [← _root_.Matrix.permanent_transpose, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Matrix.transpose_apply, ← _root_.Matrix.permanent_transpose,
    _root_.Matrix.transpose_submatrix, _root_.Matrix.transpose_transpose]

/-- Double Laplace expansion of `Matrix.permanent` along column `0` and row `0`. -/
theorem permanent_succ_succ_expand {R : Type*} [CommSemiring R] {m : ℕ}
    (M : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    M.permanent =
      M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        M i.succ 0 * M 0 j.succ *
          ((M.submatrix Fin.succ Fin.succ).submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [permanent_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Matrix.submatrix_apply, Fin.succ_succAbove_zero, ← mul_assoc]
  congr 2
  ext k l
  simp only [_root_.Matrix.submatrix_apply, Fin.succ_succAbove_succ]

/-- Explicit formula for the permanent of a `2 × 2` matrix. -/
theorem permanent_fin_two {R : Type*} [CommSemiring R] (M : _root_.Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [permanent_succ_column_zero, Fin.sum_univ_two]
  simp [_root_.Matrix.permanent_unique]

/-- Explicit formula for the permanent of a `3 × 3` matrix expanded along column `0`. -/
theorem permanent_fin_three {R : Type*} [CommSemiring R] (M : _root_.Matrix (Fin 3) (Fin 3) R) :
    M.permanent =
      M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
      M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
      M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2) := by
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  rw [permanent_succ_column_zero, Fin.sum_univ_three]
  simp [permanent_fin_two, h21, add_assoc]

end LaplaceExpansion

/-! ### Section 2: Gram Factorization and Positive Semidefiniteness of Permanent Compounds -/

section GramPermanent

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma posSemidef_exists_gram {α : Type*} [Fintype α]
    {A : _root_.Matrix α α ℝ} (hA : A.PosSemidef) :
    ∃ W : _root_.Matrix α α ℝ, W * Wᵀ = A := by
  classical
  exact ⟨CFC.sqrt A, hA.sqrt_mul_transpose_sqrt⟩

/-- For any Gram matrix `W * Wᵀ` and index maps `r, s : β → α`, the scaled submatrix permanent
`(card β)! * ((W * Wᵀ).submatrix r s).permanent` equals the inner product of the symmetrized
tensor coordinates `f ↦ ∑ τ, ∏ t, W (r (τ t)) (f t)` and `f ↦ ∑ τ, ∏ t, W (s (τ t)) (f t)`. -/
theorem factorial_mul_permanent_submatrix_mul_transpose
    {α β κ R : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [CommSemiring R]
    (W : _root_.Matrix α κ R) (r s : β → α) :
    ((Fintype.card β).factorial : R) * ((W * Wᵀ).submatrix r s).permanent =
      ∑ f : β → κ,
        (∑ τ : Equiv.Perm β, ∏ t : β, W (r (τ t)) (f t)) *
        (∑ τ : Equiv.Perm β, ∏ t : β, W (s (τ t)) (f t)) := by
  symm
  calc
    ∑ f : β → κ,
        (∑ τ₁ : Equiv.Perm β, ∏ t : β, W (r (τ₁ t)) (f t)) *
        (∑ τ₂ : Equiv.Perm β, ∏ t : β, W (s (τ₂ t)) (f t))
        = ∑ f : β → κ, ∑ τ₁ : Equiv.Perm β, ∑ τ₂ : Equiv.Perm β,
            ∏ t : β, (W (r (τ₁ t)) (f t) * W (s (τ₂ t)) (f t)) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    _ = ∑ τ₂ : Equiv.Perm β, ∑ τ₁ : Equiv.Perm β, ∑ f : β → κ,
          ∏ t : β, (W (r (τ₁ t)) (f t) * W (s (τ₂ t)) (f t)) := by
      rw [Finset.sum_comm]
      calc
        ∑ τ₁ : Equiv.Perm β, ∑ f : β → κ, ∑ τ₂ : Equiv.Perm β,
            ∏ t : β, (W (r (τ₁ t)) (f t) * W (s (τ₂ t)) (f t))
            = ∑ τ₁ : Equiv.Perm β, ∑ τ₂ : Equiv.Perm β, ∑ f : β → κ,
                ∏ t : β, (W (r (τ₁ t)) (f t) * W (s (τ₂ t)) (f t)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ τ₂ : Equiv.Perm β, ∑ τ₁ : Equiv.Perm β, ∑ f : β → κ,
              ∏ t : β, (W (r (τ₁ t)) (f t) * W (s (τ₂ t)) (f t)) :=
          Finset.sum_comm
    _ = ∑ τ₂ : Equiv.Perm β, ∑ τ₁ : Equiv.Perm β,
          ∏ t : β, (W * Wᵀ) (r (τ₁ t)) (s (τ₂ t)) := by
      refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [← Fintype.prod_sum (fun t k ↦ W (r (τ₁ t)) k * W (s (τ₂ t)) k)]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.transpose_apply]
    _ = ∑ _τ₂ : Equiv.Perm β, ((W * Wᵀ).submatrix r s).permanent := by
      refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      rw [_root_.Matrix.permanent]
      refine Fintype.sum_equiv (Equiv.mulRight τ₂⁻¹) _ _ fun τ₁ ↦ ?_
      refine Fintype.prod_equiv τ₂ _ _ fun t ↦ ?_
      simp [Equiv.Perm.mul_apply]
    _ = ((Fintype.card β).factorial : R) * ((W * Wᵀ).submatrix r s).permanent := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Sum-of-squares identity for the quadratic form of the permanent compound matrix of a Gram
matrix `W * Wᵀ`. -/
theorem factorial_mul_sum_permanent_submatrix_mul_transpose
    {α β γ κ R : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [Fintype κ] [CommSemiring R]
    (W : _root_.Matrix α κ R) (p : γ → β → α) (v : γ → R) :
    ((Fintype.card β).factorial : R) *
      ∑ i : γ, ∑ j : γ, v i * v j * ((W * Wᵀ).submatrix (p i) (p j)).permanent =
      ∑ f : β → κ,
        (∑ i : γ, v i * ∑ τ : Equiv.Perm β, ∏ t : β, W (p i (τ t)) (f t)) ^ 2 := by
  symm
  calc
    ∑ f : β → κ,
        (∑ i : γ, v i * ∑ τ : Equiv.Perm β, ∏ t : β, W (p i (τ t)) (f t)) ^ 2
        = ∑ f : β → κ, ∑ i : γ, ∑ j : γ,
            (v i * v j) *
              ((∑ τ : Equiv.Perm β, ∏ t : β, W (p i (τ t)) (f t)) *
               (∑ τ : Equiv.Perm β, ∏ t : β, W (p j (τ t)) (f t))) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ∑ i : γ, ∑ j : γ, (v i * v j) *
          ∑ f : β → κ,
            (∑ τ : Equiv.Perm β, ∏ t : β, W (p i (τ t)) (f t)) *
            (∑ τ : Equiv.Perm β, ∏ t : β, W (p j (τ t)) (f t)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
    _ = ∑ i : γ, ∑ j : γ,
          (v i * v j) *
            (((Fintype.card β).factorial : R) *
              ((W * Wᵀ).submatrix (p i) (p j)).permanent) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← factorial_mul_permanent_submatrix_mul_transpose W (p i) (p j)]
    _ = ((Fintype.card β).factorial : R) *
          ∑ i : γ, ∑ j : γ, v i * v j * ((W * Wᵀ).submatrix (p i) (p j)).permanent := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- Positive semidefiniteness of the permanent compound matrix: for any real positive semidefinite
matrix `B : Matrix ι ι ℝ` and any family of index maps `p : γ → β → ι` with finite `β`, the matrix
`(i, j) ↦ (B.submatrix (p i) (p j)).permanent` is positive semidefinite. -/
theorem PosSemidef.permanent_submatrix_posSemidef
    {ι β γ : Type*} [Fintype β] [DecidableEq β]
    {B : _root_.Matrix ι ι ℝ} (hB : B.PosSemidef) (p : γ → β → ι) :
    _root_.Matrix.PosSemidef (fun i j : γ ↦ (B.submatrix (p i) (p j)).permanent) := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · -- Step 1: Symmetry of the compound matrix from symmetry of `B` and transpose invariance.
    have hsym : Bᵀ = B := by
      rw [← _root_.Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hB.isHermitian.eq
    ext i j
    change star ((B.submatrix (p j) (p i)).permanent) = (B.submatrix (p i) (p j)).permanent
    rw [star_trivial, ← _root_.Matrix.permanent_transpose, _root_.Matrix.transpose_submatrix, hsym]
  · -- Step 2: Factor the principal compression on `x.support × β` as `W * Wᵀ` and apply Gram SOS.
    let q : x.support × β → ι := fun r ↦ p r.1.val r.2
    let B' : _root_.Matrix (x.support × β) (x.support × β) ℝ := B.submatrix q q
    obtain ⟨W, hW⟩ := posSemidef_exists_gram (hB.submatrix q)
    let p' : x.support → β → x.support × β := fun i t ↦ (i, t)
    have hsum_eq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * (B.submatrix (p i) (p j)).permanent * xj) =
          ∑ i : x.support, ∑ j : x.support,
            x i.val * x j.val * ((W * Wᵀ).submatrix (p' i) (p' j)).permanent := by
      simp only [Finsupp.sum, star_trivial]
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW]
      have hsub : B'.submatrix (p' i) (p' j) = B.submatrix (p i.val) (p j.val) := rfl
      rw [hsub]
      ring
    rw [hsum_eq]
    have hfact_pos : (0 : ℝ) < ((Fintype.card β).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (Fintype.card β)
    have hmul_nonneg :
        0 ≤ ((Fintype.card β).factorial : ℝ) *
          ∑ i : x.support, ∑ j : x.support,
            x i.val * x j.val * ((W * Wᵀ).submatrix (p' i) (p' j)).permanent := by
      rw [factorial_mul_sum_permanent_submatrix_mul_transpose W p' (fun i : x.support ↦ x i.val)]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right hmul_nonneg hfact_pos

end GramPermanent

/-! ### Section 3: Marcus's Permanent Dominance Inequality -/

section MarcusInequality

/-- One-step Marcus permanent dominance inequality on `Fin (n + 1)`: if `M` is real positive
semidefinite, then `M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent ≤ M.permanent`. -/
theorem PosSemidef.permanent_ge_diag_mul_submatrix {n : ℕ}
    {M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.PosSemidef) :
    M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent ≤ M.permanent := by
  cases n with
  | zero =>
    rw [_root_.Matrix.permanent_isEmpty, mul_one,
      _root_.Matrix.permanent_eq_elem_of_card_eq_one (by simp) 0]
  | succ m =>
    rw [permanent_succ_succ_expand]
    let B : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.submatrix Fin.succ Fin.succ
    let P : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun i j ↦ (B.submatrix i.succAbove j.succAbove).permanent
    have hP : P.PosSemidef :=
      PosSemidef.permanent_submatrix_posSemidef (hM.submatrix Fin.succ) Fin.succAbove
    let v : Fin (m + 1) → ℝ := fun i ↦ M 0 i.succ
    have hsym : ∀ i : Fin (m + 1), M i.succ 0 = v i := fun i ↦ hM.isHermitian.apply 0 i.succ
    have hquad : 0 ≤ star v ⬝ᵥ (P *ᵥ v) := hP.dotProduct_mulVec_nonneg v
    have hquad_eq :
        star v ⬝ᵥ (P *ᵥ v) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            M i.succ 0 * M 0 j.succ * (B.submatrix i.succAbove j.succAbove).permanent := by
      simp only [dotProduct, _root_.Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym i]
      dsimp only [P, v]
      ring
    linarith

/-- One-step Marcus permanent dominance inequality on an arbitrary finite index type `ι` at any
chosen index `i₀ : ι`. -/
theorem PosSemidef.permanent_ge_diag_mul_submatrix_subtype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : _root_.Matrix ι ι ℝ}
    (hM : M.PosSemidef) (i₀ : ι) :
    M i₀ i₀ *
      (M.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).permanent ≤
      M.permanent := by
  let n : ℕ := Fintype.card {i : ι // i ≠ i₀}
  let e' : Fin n ≃ {i : ι // i ≠ i₀} := (Fintype.equivFin {i : ι // i ≠ i₀}).symm
  let e : Fin (n + 1) ≃ ι :=
    (finSuccEquiv n).trans ((Equiv.optionCongr e').trans (Equiv.optionSubtypeNe i₀))
  have he0 : e 0 = i₀ := by
    simp [e]
  have hesucc : ∀ k : Fin n, e k.succ = (e' k).val := by
    intro k
    simp [e]
  have hstep := PosSemidef.permanent_ge_diag_mul_submatrix (hM.submatrix e)
  have hperm_all : (M.submatrix e e).permanent = M.permanent :=
    _root_.Matrix.permanent_submatrix_equiv M e e
  have hsub_eq :
      (M.submatrix e e).submatrix Fin.succ Fin.succ =
        (M.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).submatrix e' e' := by
    ext k l
    simp [hesucc]
  have hperm_sub :
      ((M.submatrix e e).submatrix Fin.succ Fin.succ).permanent =
        (M.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).permanent := by
    rw [hsub_eq]
    exact _root_.Matrix.permanent_submatrix_equiv _ e' e'
  simpa only [_root_.Matrix.submatrix_apply, he0, hperm_all, hperm_sub] using hstep

/-- Marcus's permanent dominance inequality: the permanent of any real positive semidefinite
matrix dominates the product of its diagonal entries. -/
theorem PosSemidef.permanent_ge_prod_diag
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : _root_.Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∏ i : ι, M i i ≤ M.permanent := by
  have hfin : ∀ (n : ℕ) (A : _root_.Matrix (Fin n) (Fin n) ℝ),
      A.PosSemidef → ∏ i : Fin n, A i i ≤ A.permanent := by
    intro n
    induction n with
    | zero =>
      intro A _
      rw [Finset.univ_eq_empty, Finset.prod_empty, _root_.Matrix.permanent_isEmpty]
    | succ n ih =>
      intro A hA
      rw [Fin.prod_univ_succ]
      calc
        A 0 0 * ∏ i : Fin n, A i.succ i.succ
            ≤ A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent :=
          mul_le_mul_of_nonneg_left (ih _ (hA.submatrix Fin.succ)) hA.diag_nonneg
        _ ≤ A.permanent := PosSemidef.permanent_ge_diag_mul_submatrix hA
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hprod : ∏ i : ι, M i i = ∏ k : Fin (Fintype.card ι), (M.submatrix e e) k k :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  rw [hprod, ← _root_.Matrix.permanent_submatrix_equiv M e e]
  exact hfin _ _ (hM.submatrix e)

/-- The permanent of any real positive definite matrix is strictly positive. -/
theorem PosDef.permanent_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : _root_.Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < M.permanent :=
  (Finset.prod_pos fun _ _ ↦ hM.diag_pos).trans_le
    (PosSemidef.permanent_ge_prod_diag hM.posSemidef)

end MarcusInequality

/-! ### Section 4: Strictness and Sharpness Examples -/

section Examples

-- Non-vacuity and strictness witness: the `2 × 2` positive definite correlation matrix with
-- diagonal `1` and off-diagonal `1 / 2` satisfies `∏ i, M i i = 1 < 5 / 4 = M.permanent`.
example :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      M.PosDef ∧ ∏ i : Fin 2, M i i = 1 ∧ M.permanent = 5 / 4 ∧
      ∏ i : Fin 2, M i i < M.permanent := by
  refine ⟨_root_.Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]], ?_, ?_, ?_, ?_⟩
  · refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hquad :
          star x ⬝ᵥ (_root_.Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] *ᵥ x) =
            (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 := by
        simp only [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
        ring
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact hx1
        rw [hx1]
        have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        linarith
      · have hsq1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        have hsq0 : 0 ≤ (x 0 + x 1 / 2) ^ 2 := sq_nonneg _
        linarith
  · simp [Fin.prod_univ_two]
  · rw [permanent_fin_two]
    norm_num
  · rw [Fin.prod_univ_two, permanent_fin_two]
    norm_num

-- Sharpness of positive semidefiniteness: the real symmetric `3 × 3` matrix with diagonal `1` and
-- off-diagonal `-2` has unit diagonal (`∏ i, M i i = 1`) and is indefinite, with
-- `M.permanent = -3 < 0 < 1 = ∏ i, M i i`.
example :
    ∃ M : _root_.Matrix (Fin 3) (Fin 3) ℝ,
      M.IsHermitian ∧ ¬ M.PosSemidef ∧ ∏ i : Fin 3, M i i = 1 ∧
      M.permanent = -3 ∧ M.permanent < 0 ∧ M.permanent < ∏ i : Fin 3, M i i := by
  let M : _root_.Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of ![![(1 : ℝ), -2, -2], ![-2, 1, -2], ![-2, -2, 1]]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro hM
    have hq := hM.dotProduct_mulVec_nonneg ![1, 1, 1]
    have hval : star (![1, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (M *ᵥ ![1, 1, 1]) = -9 := by
      simp only [M, dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_three, star_trivial,
        _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
        _root_.Matrix.cons_val]
      norm_num
    linarith
  · simp [M, Fin.prod_univ_three]
  · rw [permanent_fin_three]
    simp only [M, _root_.Matrix.of_apply, Fin.isValue, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val]
    norm_num
  · rw [permanent_fin_three]
    simp only [M, _root_.Matrix.of_apply, Fin.isValue, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val]
    norm_num
  · rw [permanent_fin_three, Fin.prod_univ_three]
    simp only [M, _root_.Matrix.of_apply, Fin.isValue, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val]
    norm_num

end Examples

end PaperLib.Matrix
