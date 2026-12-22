/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg
public import TauCeti.GroupTheory.Perm.Inversion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fintype.Order

/-!
# The $q$-Permanent of a Square Matrix and Inversion Length

This module defines the permutation inversion length `Equiv.Perm.invLength` and the $q$-permanent
`Matrix.qPermanent` of a square matrix over a commutative semiring, generalizing both the matrix
permanent ($q = 1$) and the determinant ($q = -1$).

## Main declarations

* `Equiv.Perm.invLength`: the number of inversions `#{p : α × α | p.1 < p.2 ∧ σ p.2 < σ p.1}` of a
  permutation `σ : Equiv.Perm α`.
* `Equiv.Perm.invLength_inv`, `Equiv.Perm.neg_one_pow_invLength`, `Equiv.Perm.invLength_revPerm`,
  `Equiv.Perm.invLength_mul_revPerm`, `Equiv.Perm.invLength_revPerm_mul`,
  `Equiv.Perm.invLength_conj_revPerm`: fundamental algebraic identities for inversion length.
* `Matrix.qPermanent`: the $q$-permanent $\mathrm{Per}_q(M) = \sum_{\sigma} q^{\ell(\sigma)}
  \prod_i M_{i, \sigma(i)}$.
* `Matrix.qPermanent_one_eq_permanent`, `Matrix.qPermanent_neg_one_eq_det`,
  `Matrix.qPermanent_transpose`, `Matrix.qPermanent_diagonal`, `Matrix.qPermanent_smul`,
  `Matrix.qPermanent_hadamard_rankOne`, `Matrix.qPermanent_mul_permMatrix_revPerm`,
  `Matrix.qPermanent_of_upperTriangular`, `Matrix.qPermanent_of_lowerTriangular`,
  `Matrix.qPermanent_fin_two`: specializations, symmetries, rank-one Hadamard scaling, and
  $2 \times 2$ explicit expansion.
* `Matrix.IsLowerHessenberg.invLength_eq_card_superdiag`,
  `Matrix.IsLowerHessenberg.qPermanent_eq_sum`: combinatorial inversion count and reduced sum
  formula for lower Hessenberg matrices.
* `Matrix.qPermanent_fin_two_witness`, `Matrix.qPermanent_fin_three_witness`,
  `Matrix.qPermanent_ne_permanent_sharpness`: non-vacuity evaluations and parameter sharpness
  witnesses.

## References

* Nour-Eddine Fahssi, *The limits of Schur multipliers in Pólya conversion problems for the
  $q$-permanent function*, arXiv:2605.24349 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Equiv.Perm

section InvLength

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The inversion length of a permutation `σ : Equiv.Perm α`, defined as the number of pairs
`(i, j)` with `i < j` and `σ j < σ i`. -/
@[expose] def invLength (σ : Equiv.Perm α) : ℕ :=
  #(Finset.univ.inversions σ)

/-- Definitional unfolding of `Equiv.Perm.invLength`. -/
theorem invLength_def (σ : Equiv.Perm α) :
    σ.invLength = #(Finset.univ.inversions σ) :=
  rfl

/-- The identity permutation has inversion length zero. -/
@[simp]
theorem invLength_one : (1 : Equiv.Perm α).invLength = 0 := by
  simp [invLength, Finset.inversions_id]

/-- Inverting a permutation preserves its inversion length. -/
@[simp]
theorem invLength_inv (σ : Equiv.Perm α) : σ⁻¹.invLength = σ.invLength := by
  classical
  simp only [invLength, Finset.inversions_univ]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩
    show σ (σ⁻¹ p.1) < σ (σ⁻¹ p.2)
    simpa using hp.1
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ q.2, σ q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hq.2, ?_⟩
    show σ⁻¹ (σ q.1) < σ⁻¹ (σ q.2)
    simpa using hq.1

/-- `(-1) ^ σ.invLength` equals the permutation sign `Equiv.Perm.sign σ`. -/
theorem neg_one_pow_invLength (σ : Equiv.Perm α) :
    (-1 : ℤˣ) ^ σ.invLength = Equiv.Perm.sign σ := by
  classical
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let τ : Equiv.Perm (Fin (Fintype.card α)) := e.toEquiv.permCongr σ
  have hcard : σ.invLength = #(Finset.univ.inversions τ) := by
    simp only [invLength, Finset.inversions_univ]
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨e.strictMono hp.1, ?_⟩
      simpa [τ, Equiv.permCongr_apply] using e.strictMono hp.2
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) (e.injective h.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨e.symm.strictMono hq.1, ?_⟩
      have h2 : τ q.2 < τ q.1 := hq.2
      rw [← e.lt_iff_lt]
      simpa [τ, Equiv.permCongr_apply] using h2
  rw [hcard, ← TauCeti.sign_eq_neg_one_pow_card_inversion τ,
    Equiv.Perm.sign_permCongr]

end InvLength

section FinRev

/-- Reversing `Fin n` has inversion length `n.choose 2`. -/
@[simp]
theorem invLength_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)).invLength = n.choose 2 := by
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (Fin.revPerm : Equiv.Perm (Fin n)) p.2 <
        (Fin.revPerm : Equiv.Perm (Fin n)) p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun p _ ↦ by simp
  rw [invLength, Finset.inversions_univ, h, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Composing on the right with the reversal permutation complements inversion length in
`n.choose 2`. -/
theorem invLength_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ * Fin.revPerm).invLength = n.choose 2 - σ.invLength := by
  classical
  let allPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hcardAll : allPairs.card = n.choose 2 := by
    simp [allPairs, Fintype.card_product_filter_lt]
  have hmap : Finset.univ.inversions (σ * (Fin.revPerm : Equiv.Perm (Fin n))) =
      (allPairs \ Finset.univ.inversions σ).image
        (fun p : Fin n × Fin n ↦ (Fin.rev p.2, Fin.rev p.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_sdiff, allPairs, mul_apply, Fin.revPerm_apply]
    constructor
    · rintro ⟨hij, hlt⟩
      refine ⟨(Fin.rev j, Fin.rev i), ⟨by simpa using hij, ?_⟩, by simp⟩
      rintro ⟨-, hgt⟩
      exact absurd hgt (lt_asymm hlt)
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨by simpa using hab, ?_⟩
      have hne : σ a ≠ σ b := fun h ↦ hab.ne (σ.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa using hlt
      · exact absurd ⟨hab, hgt⟩ hnot
  have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (Fin.rev p.2, Fin.rev p.1)) := by
    intro p₁ p₂ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.2 h.1
  have hsub : Finset.univ.inversions σ ⊆ allPairs := by
    intro p hp
    simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      allPairs] at hp ⊢
    exact hp.1
  rw [invLength, hmap, Finset.card_image_of_injective _ hinj, Finset.card_sdiff_of_subset hsub,
    hcardAll, invLength]

/-- Composing on the left with the reversal permutation complements inversion length in
`n.choose 2`. -/
theorem invLength_revPerm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ).invLength = n.choose 2 - σ.invLength := by
  have h := invLength_mul_revPerm σ⁻¹
  have hinv : (σ⁻¹ * Fin.revPerm)⁻¹ = Fin.revPerm * σ := by
    simp [mul_inv_rev, Equiv.Perm.inv_def]
  rw [← hinv, invLength_inv, h, invLength_inv]

/-- Conjugating by the reversal permutation preserves inversion length. -/
@[simp]
theorem invLength_conj_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).invLength = σ.invLength := by
  have hle : σ.invLength ≤ n.choose 2 := by
    rw [invLength, Finset.inversions_univ]
    have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
      fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    calc
      #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)
          ≤ #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) :=
        Finset.card_le_card hsub
      _ = (Fintype.card (Fin n)).choose 2 := Fintype.card_product_filter_lt
      _ = n.choose 2 := by rw [Fintype.card_fin]
  rw [invLength_mul_revPerm, invLength_revPerm_mul]
  omega

end FinRev

end Equiv.Perm

namespace Matrix

section QPermanent

variable {n R : Type*} [Fintype n] [LinearOrder n] [CommSemiring R]

/-- The $q$-permanent of a square matrix `M : Matrix n n R`, defined as
`∑ σ : Equiv.Perm n, q ^ σ.invLength * ∏ i : n, M i (σ i)`. -/
@[expose] def qPermanent (q : R) (M : Matrix n n R) : R :=
  ∑ σ : Equiv.Perm n, q ^ σ.invLength * ∏ i : n, M i (σ i)

/-- Definitional unfolding of `Matrix.qPermanent`. -/
theorem qPermanent_def (q : R) (M : Matrix n n R) :
    M.qPermanent q = ∑ σ : Equiv.Perm n, q ^ σ.invLength * ∏ i : n, M i (σ i) :=
  rfl

/-- At `q = 1`, the $q$-permanent reduces to `Matrix.permanent`. -/
@[simp]
theorem qPermanent_one_eq_permanent [hdec : DecidableEq n] (M : Matrix n n R) :
    M.qPermanent 1 = M.permanent := by
  obtain rfl : hdec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [qPermanent, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm n))
    (fun σ ↦ (1 : R) ^ σ.invLength * ∏ i : n, M i (σ i))
    (fun σ ↦ ∏ i : n, M (σ i) i) fun σ ↦ ?_
  simp only [Equiv.inv_apply, one_pow, one_mul]
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp

/-- Transposing a matrix preserves its $q$-permanent. -/
@[simp]
theorem qPermanent_transpose (q : R) (M : Matrix n n R) :
    Mᵀ.qPermanent q = M.qPermanent q := by
  simp only [qPermanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm n)) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.invLength_inv]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp

/-- The $q$-permanent of the zero matrix vanishes when `n` is nonempty. -/
@[simp]
theorem qPermanent_zero [Nonempty n] (q : R) :
    (0 : Matrix n n R).qPermanent q = 0 := by
  simp [qPermanent]

/-- The $q$-permanent of a diagonal matrix is the product of its diagonal entries. -/
@[simp]
theorem qPermanent_diagonal [hdec : DecidableEq n] (q : R) (d : n → R) :
    (diagonal d).qPermanent q = ∏ i : n, d i := by
  obtain rfl : hdec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [qPermanent]
  refine (Finset.sum_eq_single 1 (fun σ _ hσ ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · obtain ⟨x, hx⟩ := not_forall.mp (mt Equiv.ext hσ)
    have hprod : (∏ i : n, diagonal d i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (diagonal_apply_ne d (Ne.symm hx))
    rw [hprod, mul_zero]
  · simp

/-- The $q$-permanent of the identity matrix is `1`. -/
@[simp]
theorem qPermanent_one [DecidableEq n] (q : R) :
    (1 : Matrix n n R).qPermanent q = 1 := by
  rw [← diagonal_one, qPermanent_diagonal]
  simp

/-- Scaling a matrix by `c` scales its $q$-permanent by `c ^ Fintype.card n`. -/
@[simp]
theorem qPermanent_smul (q c : R) (M : Matrix n n R) :
    (c • M).qPermanent q = c ^ Fintype.card n * M.qPermanent q := by
  simp only [qPermanent, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Rank-one Hadamard scaling `((of fun i j ↦ u i * v j) ⊙ M)` multiplies the $q$-permanent by
`(∏ i, u i) * (∏ j, v j)`. -/
theorem qPermanent_hadamard_rankOne (q : R) (u v : n → R) (M : Matrix n n R) :
    ((Matrix.of fun i j ↦ u i * v j) ⊙ M).qPermanent q =
      (∏ i : n, u i) * (∏ j : n, v j) * M.qPermanent q := by
  simp only [qPermanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : (∏ i : n, ((Matrix.of fun a b ↦ u a * v b) ⊙ M) i (σ i)) =
      (∏ i : n, u i) * (∏ j : n, v j) * ∏ i : n, M i (σ i) := by
    simp only [Matrix.hadamard_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    have hv : (∏ i : n, v (σ i)) = ∏ j : n, v j :=
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    rw [hv]
  rw [hprod]
  ring

/-- The $q$-permanent of an upper triangular matrix is the product of its diagonal entries. -/
theorem qPermanent_of_upperTriangular {M : Matrix n n R}
    (hM : ∀ i j : n, j < i → M i j = 0) (q : R) :
    M.qPermanent q = ∏ i : n, M i i := by
  classical
  rw [qPermanent]
  refine (Finset.sum_eq_single 1 (fun σ _ hσ ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  · have hex : ∃ i : n, σ i < i := by
      by_contra hno
      push Not at hno
      have hle : ∀ i : n, i ≤ σ i := hno
      have heq : ∀ i : n, σ i = i := by
        intro i
        by_contra hne
        have hlt : ∀ k : ℕ, (σ ^ k) i < (σ ^ (k + 1)) i := by
          intro k
          induction k with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
            exact lt_of_le_of_ne (hle i) (Ne.symm hne)
          | succ k ih =>
            have h1 : (σ ^ (k + 1)) i = σ ((σ ^ k) i) := by rw [pow_succ']; rfl
            have h2 : (σ ^ (k + 1 + 1)) i = σ ((σ ^ (k + 1)) i) := by rw [pow_succ']; rfl
            rw [h2]
            refine lt_of_le_of_ne (hle _) ?_
            intro heq
            have hback : σ ((σ ^ k) i) = (σ ^ k) i := by
              apply σ.injective
              rw [← h1]
              exact heq.symm
            exact ih.ne (h1.trans hback).symm
        have hinj : Function.Injective (fun k : ℕ ↦ (σ ^ k) i) :=
          StrictMono.injective (strictMono_nat_of_lt_succ hlt)
        have hfin : Finite ℕ := Finite.of_injective _ hinj
        exact not_finite (α := ℕ)
      exact hσ (Equiv.ext heq)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ k : n, M k (σ k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hM i (σ i) hi)
    rw [hprod, mul_zero]
  · simp

/-- The $q$-permanent of a lower triangular matrix is the product of its diagonal entries. -/
theorem qPermanent_of_lowerTriangular {M : Matrix n n R}
    (hM : ∀ i j : n, i < j → M i j = 0) (q : R) :
    M.qPermanent q = ∏ i : n, M i i := by
  rw [← qPermanent_transpose]
  refine (qPermanent_of_upperTriangular (fun i j hij ↦ hM j i hij) q).trans ?_
  simp

/-- Explicit formula for the $q$-permanent of a `2 × 2` matrix. -/
theorem qPermanent_fin_two (q : R) (M : Matrix (Fin 2) (Fin 2) R) :
    M.qPermanent q = M 0 0 * M 1 1 + q * M 0 1 * M 1 0 := by
  classical
  let e : Bool ≃ Equiv.Perm (Fin 2) :=
    { toFun := fun b ↦ if b then 1 else Equiv.swap 0 1
      invFun := fun σ ↦ decide (σ 0 = 0)
      left_inv := fun b ↦ by cases b <;> simp
      right_inv := fun σ ↦ by
        have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
          have : (σ 0 : ℕ) < 2 := Fin.is_lt _
          rcases (by omega : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1) with hv | hv
          · left; exact Fin.ext hv
          · right; exact Fin.ext hv
        rcases h0 with h0 | h0
        · have h1 : σ 1 = 1 := by
            have : (σ 1 : ℕ) < 2 := Fin.is_lt _
            rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1) with hv | hv
            · exact absurd (σ.injective ((Fin.ext hv).trans h0.symm)) (by decide)
            · exact Fin.ext hv
          simp only [h0, decide_true, ↓reduceIte]
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        · have h1 : σ 1 = 0 := by
            have : (σ 1 : ℕ) < 2 := Fin.is_lt _
            rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1) with hv | hv
            · exact Fin.ext hv
            · exact absurd (σ.injective ((Fin.ext hv).trans h0.symm)) (by decide)
          have hne0 : σ 0 ≠ 0 := by rw [h0]; decide
          simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext i
          fin_cases i
          · simp [h0]
          · simp [h1] }
  rw [qPermanent, ← e.sum_comp]
  have hswap : (Equiv.swap (0 : Fin 2) 1).invLength = 1 := by
    rw [Equiv.Perm.invLength, Finset.inversions_univ]
    have hf : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        p.1 < p.2 ∧ Equiv.swap (0 : Fin 2) 1 p.2 < Equiv.swap (0 : Fin 2) 1 p.1) = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp
    rw [hf, Finset.card_singleton]
  have heT : e true = 1 := rfl
  have heF : e false = Equiv.swap 0 1 := rfl
  rw [Fintype.sum_bool, heT, heF]
  simp only [Equiv.Perm.invLength_one, pow_zero, one_mul, Equiv.Perm.coe_one, id_eq,
    Fin.prod_univ_two, hswap, pow_one, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

end QPermanent

section QPermanentRing

variable {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]

/-- At `q = -1` over a commutative ring, the $q$-permanent reduces to `Matrix.det`. -/
@[simp]
theorem qPermanent_neg_one_eq_det [hdec : DecidableEq n] (M : Matrix n n R) :
    M.qPermanent (-1) = M.det := by
  obtain rfl : hdec = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [← Matrix.det_transpose, Matrix.det_apply, qPermanent]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign : ((-1 : R) ^ σ.invLength) = ((Equiv.Perm.sign σ : ℤ) : R) := by
    have hs := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) (Equiv.Perm.neg_one_pow_invLength σ)
    simpa [Int.cast_pow] using hs
  rw [hsign, Units.smul_def, zsmul_eq_mul]
  rfl

end QPermanentRing

section FinReversal

/-- Right-multiplying by the reversal permutation matrix transforms the $q$-permanent into the
$q^{-1}$-permanent scaled by `q ^ n.choose 2`. -/
theorem qPermanent_mul_permMatrix_revPerm {n : ℕ} {R : Type*} [CommRing R]
    (q : Rˣ) (A : Matrix (Fin n) (Fin n) R) :
    (A * (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R).qPermanent (q : R) =
      (q : R) ^ n.choose 2 * A.qPermanent ((q⁻¹ : Rˣ) : R) := by
  classical
  simp only [qPermanent, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  have hentry : ∀ i : Fin n,
      (A * (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R) i (σ i) =
        A i (((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i) := by
    intro i
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single (((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i)
        (fun k _ hk ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hzero : (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R k (σ i) = 0 := by
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq, Fin.revPerm_apply]
        split_ifs with h
        · have hk' : k = ((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i := by
            simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
            rw [← h, Fin.rev_rev]
          exact absurd hk' hk
        · rfl
      rw [hzero, mul_zero]
    · have hone : (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R
          (((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i) (σ i) = 1 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      rw [hone, mul_one]
  have hprod :
      (∏ i : Fin n, (A * (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix R) i (σ i)) =
        ∏ i : Fin n, A i (((Fin.revPerm : Equiv.Perm (Fin n)) * σ) i) :=
    Finset.prod_congr rfl fun i _ ↦ hentry i
  simp only [Equiv.coe_mulLeft]
  rw [hprod, Equiv.Perm.invLength_revPerm_mul]
  have hle : σ.invLength ≤ n.choose 2 := by
    rw [Equiv.Perm.invLength, Finset.inversions_univ]
    have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
      fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    calc
      #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)
          ≤ #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) :=
        Finset.card_le_card hsub
      _ = (Fintype.card (Fin n)).choose 2 := Fintype.card_product_filter_lt
      _ = n.choose 2 := by rw [Fintype.card_fin]
  have hpow : (q : R) ^ σ.invLength =
      (q : R) ^ n.choose 2 * ((q⁻¹ : Rˣ) : R) ^ (n.choose 2 - σ.invLength) := by
    have hsplit : n.choose 2 = σ.invLength + (n.choose 2 - σ.invLength) :=
      (Nat.add_sub_cancel' hle).symm
    calc
      (q : R) ^ σ.invLength
          = (q : R) ^ σ.invLength *
              (((q : R) * ((q⁻¹ : Rˣ) : R)) ^ (n.choose 2 - σ.invLength)) := by
            rw [Units.mul_inv, one_pow, mul_one]
      _ = ((q : R) ^ σ.invLength * (q : R) ^ (n.choose 2 - σ.invLength)) *
            ((q⁻¹ : Rˣ) : R) ^ (n.choose 2 - σ.invLength) := by
            rw [mul_pow]; ring
      _ = (q : R) ^ n.choose 2 * ((q⁻¹ : Rˣ) : R) ^ (n.choose 2 - σ.invLength) := by
            rw [← pow_add, ← hsplit]
  rw [hpow, mul_assoc]

end FinReversal

section LowerHessenberg

private lemma card_inv_at_of_hessenberg {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1) (j : Fin n) :
    #{k : Fin n | j < k ∧ σ k < σ j} = if (σ j : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  classical
  split_ifs with hj
  · let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i < j
    let T : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ (y : ℕ) ≤ (j : ℕ)
    have hST : S.image σ ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      have hi' : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hi).2
      have hsi : (σ i : ℕ) ≤ (i : ℕ) + 1 := hσ i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcardS : S.card = (j : ℕ) := by
      have hS : S = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (j : ℕ) := by
        ext i; rfl
      rw [hS, Fin.card_filter_val_lt, Nat.min_eq_right (Fin.is_lt j).le]
    have hcardT : T.card = (j : ℕ) + 1 := by
      have hT : T = Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < (j : ℕ) + 1 := by
        ext y; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hT, Fin.card_filter_val_lt, Nat.min_eq_right (Fin.is_lt j)]
    have hdiff : (T \ S.image σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hST, Finset.card_image_of_injective _ σ.injective,
        hcardT, hcardS]
      omega
    have hmatch : (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ k < σ j) =
        (T \ S.image σ).image (⇑σ⁻¹) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff, T, S]
      constructor
      · rintro ⟨hjk, hskj⟩
        refine ⟨σ k, ⟨?_, ?_⟩, by simp⟩
        · change (σ k : ℕ) < (σ j : ℕ) at hskj
          omega
        · rintro ⟨i, hi, hik⟩
          have heq := σ.injective hik
          subst heq
          exact absurd hjk (lt_asymm hi)
      · rintro ⟨y, ⟨hy, hnot⟩, hky⟩
        have hsk : σ k = y := by rw [← hky]; simp
        have hlt : σ k < σ j := by
          change (σ k : ℕ) < (σ j : ℕ)
          rw [hsk, hj]
          exact Nat.lt_succ_of_le hy
        have hne_j : k ≠ j := by
          intro hkj
          subst hkj
          omega
        have hnot_lt : ¬ k < j := fun hkj ↦ hnot ⟨k, hkj, hsk⟩
        exact ⟨lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm hne_j), hlt⟩
    rw [hmatch, Finset.card_image_of_injective _ (σ⁻¹).injective, hdiff]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ ⟨hjk, hskj⟩
    have hle_j : (σ j : ℕ) ≤ (j : ℕ) := by have := hσ j; omega
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ j
    let B : Finset (Fin n) :=
      (Finset.univ.filter fun y : Fin n ↦ (y : ℕ) ≤ (j : ℕ) + 1).erase (σ k)
    have hAB : A.image σ ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      have hi' : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hi).2
      have hne : σ i ≠ σ k := fun h ↦ by
        have hik := σ.injective h
        subst hik
        exact absurd hjk (not_lt.mpr hi')
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := hσ i; omega⟩⟩
    have hcardA : A.card = (j : ℕ) + 1 := by
      have hA : A = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (j : ℕ) + 1 := by
        ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      rw [hA, Fin.card_filter_val_lt, Nat.min_eq_right (Fin.is_lt j)]
    have hsk_mem : σ k ∈ Finset.univ.filter fun y : Fin n ↦ (y : ℕ) ≤ (j : ℕ) + 1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (σ k : ℕ) < (σ j : ℕ) at hskj
      omega
    have hj1_lt_n : (j : ℕ) + 1 < n := by
      have hk_lt : (k : ℕ) < n := Fin.is_lt k
      have hj_lt_k : (j : ℕ) < (k : ℕ) := hjk
      omega
    have hcardB : B.card = (j : ℕ) + 1 := by
      have hF : (Finset.univ.filter fun y : Fin n ↦ (y : ℕ) ≤ (j : ℕ) + 1).card = (j : ℕ) + 2 := by
        have hF' : (Finset.univ.filter fun y : Fin n ↦ (y : ℕ) ≤ (j : ℕ) + 1) =
            Finset.univ.filter fun y : Fin n ↦ (y : ℕ) < (j : ℕ) + 2 := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hF', Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
      rw [Finset.card_erase_of_mem hsk_mem, hF]
      omega
    have heq : A.image σ = B := Finset.eq_of_subset_of_card_le hAB
      (by rw [Finset.card_image_of_injective _ σ.injective, hcardA, hcardB])
    let ytop : Fin n := ⟨(j : ℕ) + 1, hj1_lt_n⟩
    have hytop_B : ytop ∈ B := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ytop]⟩⟩
      intro h
      have hval : (ytop : ℕ) = (σ k : ℕ) := congrArg Fin.val h
      have htop_val : (ytop : ℕ) = (j : ℕ) + 1 := rfl
      change (σ k : ℕ) < (σ j : ℕ) at hskj
      omega
    rw [← heq] at hytop_B
    rcases Finset.mem_image.mp hytop_B with ⟨i, hi, hsi⟩
    have hi_le : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hi).2
    have hsi_val : (σ i : ℕ) = (j : ℕ) + 1 := congrArg Fin.val hsi
    have hsi_le := hσ i
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    exact hj hsi_val

/-- For a permutation `σ : Equiv.Perm (Fin n)` compatible with a lower Hessenberg matrix
(`∀ i, (σ i : ℕ) ≤ i + 1`), the inversion length equals the number of superdiagonal steps
`i` with `σ i = i + 1`. -/
theorem IsLowerHessenberg.invLength_eq_card_superdiag {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1) :
    σ.invLength = #{i : Fin n | (σ i : ℕ) = (i : ℕ) + 1} := by
  classical
  have hinv : Finset.univ.inversions σ =
      Finset.univ.biUnion
        (fun j : Fin n ↦ (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ k < σ j).image (j, ·)) := by
    ext ⟨j, k⟩
    simp [Finset.inversions_univ]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ k < σ j).image (j, ·)) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at ha hb
    rcases ha with ⟨k₁, -, rfl, -⟩
    rcases hb with ⟨k₂, -, h12, -⟩
    exact hne h12.symm
  have hcard1 : σ.invLength =
      ∑ j : Fin n, #{k : Fin n | j < k ∧ σ k < σ j} := by
    rw [Equiv.Perm.invLength, hinv, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective j)
  rw [hcard1]
  simp only [card_inv_at_of_hessenberg σ hσ, Finset.sum_boole, Nat.cast_id]

/-- The $q$-permanent of a lower Hessenberg matrix reduces to the sum over permutations satisfying
`∀ i, (σ i : ℕ) ≤ i + 1`, with inversion length equal to the number of superdiagonal entries. -/
theorem IsLowerHessenberg.qPermanent_eq_sum {n : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerHessenberg) (q : R) :
    A.qPermanent q =
      ∑ σ ∈ Finset.univ.filter
          (fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) + 1),
        q ^ #{i : Fin n | (σ i : ℕ) = (i : ℕ) + 1} * ∏ i : Fin n, A i (σ i) := by
  classical
  rw [qPermanent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [IsLowerHessenberg.invLength_eq_card_superdiag σ hσ]
  · push Not at hσ
    obtain ⟨i, hi⟩ := hσ
    have hprod : (∏ k : Fin n, A k (σ k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hA i (σ i) hi)
    rw [hprod, mul_zero]

end LowerHessenberg

section Witnesses

/-- Concrete `2 × 2` $q$-permanent evaluation witness over `ℤ`. -/
theorem qPermanent_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then 5 else 7)
    M.qPermanent 2 = 44 ∧ M.qPermanent 1 = M.permanent ∧ M.qPermanent (-1) = M.det := by
  refine ⟨?_, qPermanent_one_eq_permanent _, qPermanent_neg_one_eq_det _⟩
  rw [qPermanent_fin_two]
  norm_num

/-- Concrete `3 × 3` lower-Hessenberg $q$-permanent evaluation witness over `ℤ`. -/
theorem qPermanent_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 0)
      else if i = 1 then (if j = 0 then 3 else if j = 1 then 4 else 5)
      else (if j = 0 then 6 else if j = 1 then 7 else 8)
    M.IsLowerHessenberg ∧ M.qPermanent 3 = 821 := by
  dsimp only
  set M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 0)
    else if i = 1 then (if j = 0 then 3 else if j = 1 then 4 else 5)
    else (if j = 0 then 6 else if j = 1 then 7 else 8)
  have hH : M.IsLowerHessenberg := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [M]
  refine ⟨hH, ?_⟩
  rw [IsLowerHessenberg.qPermanent_eq_sum hH]
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc30 : c3 0 = 1 := by decide
  have hc31 : c3 1 = 2 := by decide
  have hc32 : c3 2 = 0 := by decide
  have hs12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hs01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hs01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hs01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hset : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 3) ↦ ∀ i : Fin 3, (σ i : ℕ) ≤ (i : ℕ) + 1) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, c3} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
        have := h 0; have : (σ 0 : ℕ) < 3 := Fin.is_lt _
        rcases (by omega : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1) with hv | hv
        · left; exact Fin.ext hv
        · right; exact Fin.ext hv
      rcases h0 with h0 | h0
      · have h1 : σ 1 = 1 ∨ σ 1 = 2 := by
          have : σ 1 ≠ 0 := fun h10 ↦ absurd (σ.injective (h10.trans h0.symm)) (by decide)
          have h10v : (σ 1 : ℕ) ≠ 0 := fun hv ↦ this (Fin.ext hv)
          have : (σ 1 : ℕ) < 3 := Fin.is_lt _
          rcases (by omega : (σ 1 : ℕ) = 1 ∨ (σ 1 : ℕ) = 2) with hv | hv
          · left; exact Fin.ext hv
          · right; exact Fin.ext hv
        rcases h1 with h1 | h1
        · left; ext i; fin_cases i
          · simp [h0]
          · simp [h1]
          · have : (σ 2 : ℕ) ≠ 0 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h0.symm))
              (by decide)
            have : (σ 2 : ℕ) ≠ 1 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h1.symm))
              (by decide)
            have : (σ 2 : ℕ) < 3 := Fin.is_lt _
            have h22 : σ 2 = 2 := Fin.ext (by omega)
            simp [h22]
        · right; left; ext i; fin_cases i
          · simp [h0, hs12_0]
          · simp [h1, hs12_1]
          · have : (σ 2 : ℕ) ≠ 0 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h0.symm))
              (by decide)
            have : (σ 2 : ℕ) ≠ 2 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h1.symm))
              (by decide)
            have : (σ 2 : ℕ) < 3 := Fin.is_lt _
            have h21 : σ 2 = 1 := Fin.ext (by omega)
            simp [h21, hs12_2]
      · have h1 : σ 1 = 0 ∨ σ 1 = 2 := by
          have : σ 1 ≠ 1 := fun h11 ↦ absurd (σ.injective (h11.trans h0.symm)) (by decide)
          have h11v : (σ 1 : ℕ) ≠ 1 := fun hv ↦ this (Fin.ext hv)
          have : (σ 1 : ℕ) < 3 := Fin.is_lt _
          rcases (by omega : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 2) with hv | hv
          · left; exact Fin.ext hv
          · right; exact Fin.ext hv
        rcases h1 with h1 | h1
        · right; right; left; ext i; fin_cases i
          · simp [h0, hs01_0]
          · simp [h1, hs01_1]
          · have : (σ 2 : ℕ) ≠ 1 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h0.symm))
              (by decide)
            have : (σ 2 : ℕ) ≠ 0 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h1.symm))
              (by decide)
            have : (σ 2 : ℕ) < 3 := Fin.is_lt _
            have h22 : σ 2 = 2 := Fin.ext (by omega)
            simp [h22, hs01_2]
        · right; right; right; ext i; fin_cases i
          · simp [h0, hc30]
          · simp [h1, hc31]
          · have : (σ 2 : ℕ) ≠ 1 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h0.symm))
              (by decide)
            have : (σ 2 : ℕ) ≠ 2 := fun hv ↦ absurd (σ.injective ((Fin.ext hv).trans h1.symm))
              (by decide)
            have : (σ 2 : ℕ) < 3 := Fin.is_lt _
            have h20 : σ 2 = 0 := Fin.ext (by omega)
            simp [h20, hc32]
    · rintro (rfl | rfl | rfl | rfl) <;> intro i <;> fin_cases i <;> decide
  rw [hset]
  have hd1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 1 2, Equiv.swap 0 1, c3} :
      Finset (Equiv.Perm (Fin 3))) := by decide
  have hd2 : (Equiv.swap (1 : Fin 3) 2) ∉ ({Equiv.swap 0 1, c3} :
      Finset (Equiv.Perm (Fin 3))) := by decide
  have hd3 : (Equiv.swap (0 : Fin 3) 1) ∉ ({c3} : Finset (Equiv.Perm (Fin 3))) := by decide
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
    Finset.sum_singleton]
  have hc1 : #{i : Fin 3 | ((1 : Equiv.Perm (Fin 3)) i : ℕ) = (i : ℕ) + 1} = 0 := by decide
  have hc2 : #{i : Fin 3 | ((Equiv.swap (1 : Fin 3) 2) i : ℕ) = (i : ℕ) + 1} = 1 := by decide
  have hc3 : #{i : Fin 3 | ((Equiv.swap (0 : Fin 3) 1) i : ℕ) = (i : ℕ) + 1} = 1 := by decide
  have hc4 : #{i : Fin 3 | (c3 i : ℕ) = (i : ℕ) + 1} = 2 := by decide
  rw [hc1, hc2, hc3, hc4]
  simp only [Fin.prod_univ_three, Equiv.Perm.coe_one, id_eq, hc30, hc31, hc32]
  rw [hs12_0, hs12_1, hs12_2, hs01_0, hs01_1, hs01_2]
  norm_num [M]

/-- Parameter sharpness witness: for `q ≠ 1`, the $q$-permanent differs from the permanent, and
for `q ≠ -1`, it differs from the determinant on a `2 × 2` matrix over `ℤ`. -/
theorem qPermanent_ne_permanent_sharpness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    M.qPermanent 2 = 3 ∧ M.permanent = 2 ∧ M.det = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qPermanent_fin_two]; norm_num
  · rw [← qPermanent_one_eq_permanent, qPermanent_fin_two]; norm_num
  · rw [← qPermanent_neg_one_eq_det, qPermanent_fin_two]; norm_num

end Witnesses

end Matrix
