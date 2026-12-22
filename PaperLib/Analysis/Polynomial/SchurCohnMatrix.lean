/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.PosDef

/-!
# The Schur–Cohn Hermitian Matrix Criterion and Companion Stein Identity

This module develops the real Schur–Cohn matrix `Polynomial.schurCohnMatrix n a` for
`Polynomial.schurCohnRecipPoly n a`, its multivariate lift `MvPolynomial.schurCohnPolyMatrix`,
its Bezoutian and Stein–Lyapunov identities, the positive-definiteness stability equivalence, and
topological and margin consequences.

## Main declarations

* Core objects: `Polynomial.schurCohnMatrix`, `Polynomial.schurCohnRecipPoly`,
  `Polynomial.schurCohnCompanion`, and `MvPolynomial.schurCohnPolyMatrix`.
* Identities & criterion: symmetry, persymmetry, Bezoutian and Stein identities,
  `Matrix.posDef_schurCohnMatrix_iff_hasRootsInUnitDisk`, margin openness/closedness, witnesses.

## References

* Mohamed Abdalmoaty, Jared Miller, Mingzhou Yin, Roy S. Smith, *Frequency-Domain Identification
  of Discrete-Time Systems using Sum-of-Rational Optimization*, arXiv:2312.15722 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial
open scoped Topology Matrix

private def coeffGen {R : Type*} [Zero R] [One R] (n : ℕ) (a : Fin n → R) (k : ℕ) : R :=
  if hk0 : k = 0 then 1 else if hk : k ≤ n then a ⟨k - 1, by omega⟩ else 0

private def upperGen {R : Type*} [Zero R] [One R] (n : ℕ) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then coeffGen n a (j.val - i.val) else 0

private def revGen {R : Type*} [Zero R] [One R] (n : ℕ) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then coeffGen n a (n - (j.val - i.val)) else 0

private def schurCohnGen {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R := (upperGen n a)ᵀ * upperGen n a - (revGen n a)ᵀ * revGen n a

private lemma schurCohnGen_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (a : Fin n → R) : (schurCohnGen n a).map φ = schurCohnGen n (fun i ↦ φ (a i)) := by
  ext i j; simp only [schurCohnGen, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, map_sub, map_sum, map_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [upperGen, revGen, Matrix.of_apply, coeffGen]; split_ifs <;> simp

private lemma schurCohnGen_isSymm {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    (schurCohnGen n a).IsSymm := by
  simp [Matrix.IsSymm, schurCohnGen, Matrix.transpose_sub, Matrix.transpose_mul]

/-! ### 1. Core definitions and multivariate polynomial lift -/

namespace Polynomial

/-- Indexed coefficient sequence for the Schur–Cohn Toeplitz factors of `a : Fin n → ℝ`. -/
noncomputable def schurCohnCoeff (n : ℕ) (a : Fin n → ℝ) (k : ℕ) : ℝ := coeffGen n a k

theorem schurCohnCoeff_def (n : ℕ) (a : Fin n → ℝ) : schurCohnCoeff n a = fun k ↦
    if hk0 : k = 0 then 1 else if hk : k ≤ n then a ⟨k - 1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem schurCohnCoeff_apply (n : ℕ) (a : Fin n → ℝ) (k : ℕ) :
    schurCohnCoeff n a k =
      if hk0 : k = 0 then 1 else if hk : k ≤ n then a ⟨k - 1, by omega⟩ else 0 := by rfl

/-- Upper triangular Toeplitz matrix `Θ(a)` associated with `a : Fin n → ℝ`. -/
noncomputable def schurCohnUpperToeplitz (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  upperGen n a

theorem schurCohnUpperToeplitz_def (n : ℕ) (a : Fin n → ℝ) : schurCohnUpperToeplitz n a =
    Matrix.of fun i j ↦ if i ≤ j then schurCohnCoeff n a (j.val - i.val) else 0 := by rfl

@[simp, grind =] theorem schurCohnUpperToeplitz_apply (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    schurCohnUpperToeplitz n a i j =
      if i ≤ j then schurCohnCoeff n a (j.val - i.val) else 0 := by rfl

/-- Reversed upper triangular Toeplitz matrix `Θ̃(a)` associated with `a : Fin n → ℝ`. -/
noncomputable def schurCohnRevToeplitz (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  revGen n a

theorem schurCohnRevToeplitz_def (n : ℕ) (a : Fin n → ℝ) : schurCohnRevToeplitz n a =
    Matrix.of fun i j ↦ if i ≤ j then schurCohnCoeff n a (n - (j.val - i.val)) else 0 := by rfl

@[simp, grind =] theorem schurCohnRevToeplitz_apply (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    schurCohnRevToeplitz n a i j =
      if i ≤ j then schurCohnCoeff n a (n - (j.val - i.val)) else 0 := by rfl

/-- Real Schur–Cohn matrix `Ξ(a) = Θ(a)ᵀ * Θ(a) - Θ̃(a)ᵀ * Θ̃(a)`. -/
noncomputable def schurCohnMatrix (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  schurCohnGen n a

theorem schurCohnMatrix_def (n : ℕ) (a : Fin n → ℝ) : schurCohnMatrix n a =
    (schurCohnUpperToeplitz n a)ᵀ * schurCohnUpperToeplitz n a -
      (schurCohnRevToeplitz n a)ᵀ * schurCohnRevToeplitz n a := by rfl

@[simp, grind =] theorem schurCohnMatrix_apply (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    schurCohnMatrix n a i j = ∑ r : Fin n,
      (schurCohnUpperToeplitz n a r i * schurCohnUpperToeplitz n a r j -
        schurCohnRevToeplitz n a r i * schurCohnRevToeplitz n a r j) := by
  rw [schurCohnMatrix_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_sub_distrib]

/-- Monic real polynomial `X^n + ∑ k, a k * X^(n - 1 - k)` associated with `a : Fin n → ℝ`. -/
noncomputable def schurCohnRecipPoly (n : ℕ) (a : Fin n → ℝ) : ℝ[X] :=
  X ^ n + ∑ k : Fin n, C (a k) * X ^ (n - 1 - k.val)

theorem schurCohnRecipPoly_def (n : ℕ) (a : Fin n → ℝ) :
    schurCohnRecipPoly n a = X ^ n + ∑ k : Fin n, C (a k) * X ^ (n - 1 - k.val) := by rfl

@[simp, grind =] theorem aeval_schurCohnRecipPoly {A : Type*} [CommRing A] [Algebra ℝ A] (n : ℕ)
    (a : Fin n → ℝ) (z : A) : aeval z (schurCohnRecipPoly n a) =
      z ^ n + ∑ k : Fin n, algebraMap ℝ A (a k) * z ^ (n - 1 - k.val) := by
  rw [schurCohnRecipPoly_def]; simp

/-- Reciprocal polynomial `1 + ∑ k, a k * X^(k + 1)` associated with `a : Fin n → ℝ`. -/
noncomputable def schurCohnAntiRecipPoly (n : ℕ) (a : Fin n → ℝ) : ℝ[X] :=
  1 + ∑ k : Fin n, C (a k) * X ^ (k.val + 1)

theorem schurCohnAntiRecipPoly_def (n : ℕ) (a : Fin n → ℝ) :
    schurCohnAntiRecipPoly n a = 1 + ∑ k : Fin n, C (a k) * X ^ (k.val + 1) := by rfl

@[simp, grind =] theorem aeval_schurCohnAntiRecipPoly {A : Type*} [CommRing A] [Algebra ℝ A]
    (n : ℕ) (a : Fin n → ℝ) (z : A) : aeval z (schurCohnAntiRecipPoly n a) =
      1 + ∑ k : Fin n, algebraMap ℝ A (a k) * z ^ (k.val + 1) := by
  rw [schurCohnAntiRecipPoly_def]; simp

/-- Companion matrix of `schurCohnRecipPoly n a`. -/
noncomputable def schurCohnCompanion (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else if i.val + 1 = n then -a (Fin.rev j) else 0

theorem schurCohnCompanion_def (n : ℕ) (a : Fin n → ℝ) : schurCohnCompanion n a = Matrix.of
    fun i j ↦ if i.val + 1 = j.val then 1 else if i.val + 1 = n then -a (Fin.rev j) else 0 := by rfl

@[simp, grind =] theorem schurCohnCompanion_apply (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    schurCohnCompanion n a i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = n then -a (Fin.rev j) else 0 := by rfl

end Polynomial

namespace MvPolynomial

variable {σ : Type*}

/-- Multivariate polynomial Schur–Cohn coefficient sequence. -/
noncomputable def schurCohnPolyCoeff (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) (k : ℕ) :
    MvPolynomial σ ℝ := coeffGen n a k

theorem schurCohnPolyCoeff_def (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) : schurCohnPolyCoeff n a =
    fun k ↦ if hk0 : k = 0 then 1 else if hk : k ≤ n then a ⟨k - 1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem schurCohnPolyCoeff_apply (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) (k : ℕ) :
    schurCohnPolyCoeff n a k =
      if hk0 : k = 0 then 1 else if hk : k ≤ n then a ⟨k - 1, by omega⟩ else 0 := by rfl

/-- Multivariate polynomial upper Toeplitz factor `Θ(a)` over `MvPolynomial σ ℝ`. -/
noncomputable def schurCohnPolyUpperToeplitz (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ) := upperGen n a

theorem schurCohnPolyUpperToeplitz_def (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) :
    schurCohnPolyUpperToeplitz n a =
      Matrix.of fun i j ↦ if i ≤ j then schurCohnPolyCoeff n a (j.val - i.val) else 0 := by rfl

@[simp, grind =] theorem schurCohnPolyUpperToeplitz_apply (n : ℕ)
    (a : Fin n → MvPolynomial σ ℝ) (i j : Fin n) : schurCohnPolyUpperToeplitz n a i j =
      if i ≤ j then schurCohnPolyCoeff n a (j.val - i.val) else 0 := by rfl

/-- Multivariate polynomial reversed Toeplitz factor `Θ̃(a)` over `MvPolynomial σ ℝ`. -/
noncomputable def schurCohnPolyRevToeplitz (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ) := revGen n a

theorem schurCohnPolyRevToeplitz_def (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) :
    schurCohnPolyRevToeplitz n a = Matrix.of fun i j ↦
      if i ≤ j then schurCohnPolyCoeff n a (n - (j.val - i.val)) else 0 := by rfl

@[simp, grind =] theorem schurCohnPolyRevToeplitz_apply (n : ℕ)
    (a : Fin n → MvPolynomial σ ℝ) (i j : Fin n) : schurCohnPolyRevToeplitz n a i j =
      if i ≤ j then schurCohnPolyCoeff n a (n - (j.val - i.val)) else 0 := by rfl

/-- Multivariate polynomial matrix version `Θ(a)ᵀ * Θ(a) - Θ̃(a)ᵀ * Θ̃(a)`. -/
noncomputable def schurCohnPolyMatrix (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ) := schurCohnGen n a

theorem schurCohnPolyMatrix_def (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) : schurCohnPolyMatrix n a =
    (schurCohnPolyUpperToeplitz n a)ᵀ * schurCohnPolyUpperToeplitz n a -
      (schurCohnPolyRevToeplitz n a)ᵀ * schurCohnPolyRevToeplitz n a := by rfl

@[simp, grind =] theorem schurCohnPolyMatrix_apply (n : ℕ) (a : Fin n → MvPolynomial σ ℝ)
    (i j : Fin n) : schurCohnPolyMatrix n a i j = ∑ r : Fin n,
      (schurCohnPolyUpperToeplitz n a r i * schurCohnPolyUpperToeplitz n a r j -
        schurCohnPolyRevToeplitz n a r i * schurCohnPolyRevToeplitz n a r j) := by
  rw [schurCohnPolyMatrix_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_sub_distrib]

/-- Entrywise evaluation of `schurCohnPolyMatrix n a` recovers `schurCohnMatrix`. -/
theorem map_eval_schurCohnPolyMatrix (n : ℕ) (a : Fin n → MvPolynomial σ ℝ) (x : σ → ℝ) :
    (schurCohnPolyMatrix n a).map (eval x) =
      Polynomial.schurCohnMatrix n (fun k ↦ eval x (a k)) := schurCohnGen_map (eval x) n a

/-- Every entry of `schurCohnPolyMatrix n a` has `totalDegree ≤ 2` if each `a k` has `≤ 1`. -/
theorem totalDegree_schurCohnPolyMatrix_le {n : ℕ} {a : Fin n → MvPolynomial σ ℝ}
    (ha : ∀ k : Fin n, (a k).totalDegree ≤ 1) (i j : Fin n) :
    (schurCohnPolyMatrix n a i j).totalDegree ≤ 2 := by
  have hc k : (schurCohnPolyCoeff n a k).totalDegree ≤ 1 := by
    rw [schurCohnPolyCoeff_apply]; split_ifs <;> simp [ha]
  rw [schurCohnPolyMatrix_apply]
  refine totalDegree_finsetSum_le fun r _ ↦ (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans (show _ + _ ≤ 1 + 1 from Nat.add_le_add ?_ ?_) <;>
    · simp only [schurCohnPolyUpperToeplitz_apply, schurCohnPolyRevToeplitz_apply]
      split_ifs <;> [exact hc _; simp]

end MvPolynomial

/-! ### 2. Symmetry, persymmetry, companion charpoly, and polynomial sums -/

namespace Polynomial

/-- `Polynomial.schurCohnMatrix n a` is symmetric. -/
theorem isSymm_schurCohnMatrix (n : ℕ) (a : Fin n → ℝ) : (schurCohnMatrix n a).IsSymm :=
  schurCohnGen_isSymm n a

/-- `Polynomial.schurCohnMatrix n a` is Hermitian. -/
theorem isHermitian_schurCohnMatrix (n : ℕ) (a : Fin n → ℝ) :
    (schurCohnMatrix n a).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_schurCohnMatrix n a)

private lemma aeval_schurCohnAntiRecipPoly_eq_sum_range {A : Type*} [CommRing A] [Algebra ℝ A]
    (n : ℕ) (a : Fin n → ℝ) (z : A) : aeval z (schurCohnAntiRecipPoly n a) =
      ∑ m ∈ Finset.range (n + 1), algebraMap ℝ A (schurCohnCoeff n a m) * z ^ m := by
  rw [aeval_schurCohnAntiRecipPoly, Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range]
  simp only [pow_zero, mul_one, schurCohnCoeff_apply, ↓reduceDIte, map_one]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs <;> first | contradiction | rfl | (have := k.isLt; omega)

private lemma aeval_schurCohnRecipPoly_eq_sum_range {A : Type*} [CommRing A] [Algebra ℝ A]
    (n : ℕ) (a : Fin n → ℝ) (z : A) : aeval z (schurCohnRecipPoly n a) =
      ∑ m ∈ Finset.range (n + 1), algebraMap ℝ A (schurCohnCoeff n a (n - m)) * z ^ m := by
  rw [aeval_schurCohnRecipPoly, Finset.sum_range_succ, add_comm]
  simp only [Nat.sub_self, schurCohnCoeff_apply, ↓reduceDIte, map_one, one_mul]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hrev : (Fin.revPerm k).val = n - 1 - k.val := by rw [Fin.revPerm_apply, Fin.val_rev]; omega
  split_ifs <;> first | omega |
    simp only [hrev, show n - (n - 1 - k.val) = k.val + 1 by omega, Nat.add_sub_cancel]

private lemma det_submatrix_charmatrix {m : ℕ} (a : Fin (m + 2) → ℝ) :
    (((schurCohnCompanion (m + 2) a).charmatrix).submatrix Fin.castSucc Fin.succ).det =
      (-1) ^ (m + 1) := by
  let S := ((schurCohnCompanion (m + 2) a).charmatrix).submatrix Fin.castSucc Fin.succ
  have hne : ∀ {i j : Fin (m + 1)}, i ≤ j → i.castSucc ≠ j.succ := fun {i j} hij h ↦
    absurd (congrArg Fin.val h) (by simp; have : i.val ≤ j.val := hij; omega)
  rw [Matrix.det_of_isLowerTriangular S fun i j hij ↦ by
    have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij; have hi := i.isLt
    change (schurCohnCompanion (m + 2) a).charmatrix i.castSucc j.succ = 0
    rw [Matrix.charmatrix_apply_ne _ _ _ (hne hij'.le), schurCohnCompanion_apply]
    simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> [omega; omega; simp]]
  simp [S, Matrix.charmatrix_apply_ne _ _ _ (hne le_rfl), schurCohnCompanion_apply]

/-- The characteristic polynomial of `schurCohnCompanion n a` is `schurCohnRecipPoly n a`. -/
theorem charpoly_schurCohnCompanion (n : ℕ) (a : Fin n → ℝ) :
    (schurCohnCompanion n a).charpoly = schurCohnRecipPoly n a := by
  induction n with
  | zero => simp [Matrix.charpoly_isEmpty, schurCohnRecipPoly_def]
  | succ m ih =>
    cases m with
    | zero =>
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, schurCohnRecipPoly_def]
      simp [schurCohnCompanion_apply]
    | succ d =>
      change (schurCohnCompanion (d + 2) a).charpoly = schurCohnRecipPoly (d + 2) a
      have hsub : (schurCohnCompanion (d + 2) a).charmatrix.submatrix Fin.succ Fin.succ =
          (schurCohnCompanion (d + 1) (a ∘ Fin.castSucc)).charmatrix := by
        ext i j : 2
        have hcomp : schurCohnCompanion (d + 2) a i.succ j.succ =
            schurCohnCompanion (d + 1) (a ∘ Fin.castSucc) i j := by
          simp only [schurCohnCompanion_apply, Fin.val_succ, Function.comp_apply]
          have hj : j.succ.rev = j.rev.castSucc := by ext; simp [Fin.val_rev]
          split_ifs <;> first | omega | simp [hj]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply_eq, hcomp]
        · simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ hij,
            Matrix.charmatrix_apply_ne _ _ _ ((Fin.succ_injective _).ne hij), hcomp]
      rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
        Fintype.sum_eq_zero _ fun k ↦ by
          have h0 : schurCohnCompanion (d + 2) a k.succ.castSucc 0 = 0 := by
            simp only [schurCohnCompanion_apply]
            split_ifs with h1 h2 <;>
              [exact absurd h1 (by simp); exact absurd h2 (by simp; omega); rfl]
          rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.ext_iff.ne.mpr (by simp)), h0]; simp,
        add_zero, Fin.val_castSucc, Fin.val_zero, pow_zero, one_mul, Fin.castSucc_zero,
        Matrix.charmatrix_apply_eq, show schurCohnCompanion (d + 2) a 0 0 = 0 by
          simp [schurCohnCompanion_apply], map_zero, sub_zero,
        show Fin.succAbove (0 : Fin (d + 2)) = Fin.succ from rfl, hsub, ← Matrix.charpoly,
        Matrix.charmatrix_apply_ne _ _ _ Fin.last_pos.ne',
        show schurCohnCompanion (d + 2) a (Fin.last (d + 1)) 0 = -a (Fin.rev 0) by
          simp [schurCohnCompanion_apply], map_neg, neg_neg, Fin.succAbove_last,
        det_submatrix_charmatrix, Fin.val_last, mul_right_comm, ← mul_pow,
        show (-1 : ℝ[X]) * -1 = 1 by ring, one_pow, one_mul, ih (a ∘ Fin.castSucc),
        schurCohnRecipPoly_def, schurCohnRecipPoly_def, mul_add, Finset.mul_sum]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [show ∑ k : Fin (d + 1), X * (C ((a ∘ Fin.castSucc) k) * X ^ (d + 1 - 1 - k.val)) =
          ∑ k : Fin (d + 1), C (a k.castSucc) * X ^ (d + 2 - 1 - k.castSucc.val) from
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show d + 2 - 1 - k.castSucc.val = (d + 1 - 1 - k.val) + 1 by
            simp only [Fin.val_castSucc]; omega, pow_succ, Function.comp_apply]; ring,
        show C (a (Fin.last (d + 1))) * X ^ (d + 2 - 1 - (Fin.last (d + 1) : ℕ)) =
          C (a (Fin.rev 0)) by rw [Fin.val_last, show d + 2 - 1 - (d + 1) = 0 by omega,
            pow_zero, mul_one, show Fin.rev (0 : Fin (d + 2)) = Fin.last (d + 1) by ext; simp],
        show X * (X : ℝ[X]) ^ (d + 1) = X ^ (d + 2) by ring]; ring

private lemma sum_ite_le_range {n : ℕ} {i j : Fin n} (hij : i ≤ j) (f : ℕ → ℝ) :
    ∑ r : Fin n, (if r ≤ i then f (i.val - r.val) else 0) *
        (if r ≤ j then f (j.val - r.val) else 0) =
      ∑ k ∈ Finset.range (i.val + 1), f k * f (k + (j.val - i.val)) := by
  rw [show ∑ r : Fin n, (if r ≤ i then f (i.val - r.val) else 0) *
      (if r ≤ j then f (j.val - r.val) else 0) = ∑ r ∈ Finset.range n,
        if r ≤ i.val then f (i.val - r) * f (j.val - r) else 0 by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ by
      by_cases hri : r ≤ i <;> simp [hri, (show r.val ≤ i.val ↔ r ≤ i from Iff.rfl),
        fun h ↦ le_trans h hij], ← Finset.sum_filter,
    show (Finset.range n).filter (· ≤ i.val) = Finset.range (i.val + 1) by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk; have : i.val ≤ j.val := hij
    rw [show i.val - (i.val + 1 - 1 - k) = k by omega,
      show j.val - (i.val + 1 - 1 - k) = k + (j.val - i.val) by omega]

private lemma schurCohnMatrix_entry_of_le (n : ℕ) (a : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    schurCohnMatrix n a i j = (∑ k ∈ Finset.range (i.val + 1),
        schurCohnCoeff n a k * schurCohnCoeff n a (k + (j.val - i.val))) -
      ∑ k ∈ Finset.Ico (n - j.val) (n - j.val + i.val + 1),
        schurCohnCoeff n a k * schurCohnCoeff n a (k + (j.val - i.val)) := by
  rw [schurCohnMatrix_apply, Finset.sum_sub_distrib,
    show ∑ r : Fin n, schurCohnUpperToeplitz n a r i * schurCohnUpperToeplitz n a r j =
      ∑ k ∈ Finset.range (i.val + 1),
        schurCohnCoeff n a k * schurCohnCoeff n a (k + (j.val - i.val))
      by simpa [schurCohnUpperToeplitz_apply] using sum_ite_le_range hij (schurCohnCoeff n a),
    show ∑ r : Fin n, schurCohnRevToeplitz n a r i * schurCohnRevToeplitz n a r j =
      ∑ k ∈ Finset.range (i.val + 1),
        schurCohnCoeff n a (n - k) * schurCohnCoeff n a (n - (k + (j.val - i.val))) by
      simpa [schurCohnRevToeplitz_apply] using
        sum_ite_le_range hij (fun d ↦ schurCohnCoeff n a (n - d))]
  have : i.val ≤ j.val := hij; have : j.val < n := j.isLt; congr 1
  exact Finset.sum_bij (fun k _ ↦ n - (k + (j.val - i.val)))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega)
    (fun _ hk₁ _ hk₂ _ ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨n - (j.val - i.val) - m,
      by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Ico] at hm; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [show n - (k + (j.val - i.val)) + (j.val - i.val) = n - k by omega, mul_comm])

private lemma schurCohnMatrix_rev_rev_of_le (n : ℕ) (a : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    schurCohnMatrix n a (Fin.rev j) (Fin.rev i) = schurCohnMatrix n a i j := by
  rw [schurCohnMatrix_entry_of_le n a hij,
    schurCohnMatrix_entry_of_le n a (Fin.rev_le_rev.mpr hij)]
  let d := j.val - i.val; let f : ℕ → ℝ := fun k ↦ schurCohnCoeff n a k * schurCohnCoeff n a (k + d)
  have : i.val < n := i.isLt; have : j.val < n := j.isLt; have : i.val ≤ j.val := hij
  have hs1 := Finset.sum_Ico_consecutive f (Nat.zero_le (i.val + 1))
    (by omega : i.val + 1 ≤ n - j.val + i.val + 1)
  have hs2 := Finset.sum_Ico_consecutive f (Nat.zero_le (n - j.val))
    (by omega : n - j.val ≤ n - j.val + i.val + 1)
  rw [Nat.Ico_zero_eq_range] at hs1 hs2
  rw [show (Fin.rev i).val = n - 1 - i.val by rw [Fin.val_rev]; omega, show (Fin.rev j).val =
      n - 1 - j.val by rw [Fin.val_rev]; omega, show n - 1 - i.val - (n - 1 - j.val) = d by omega,
    show n - 1 - j.val + 1 = n - j.val by omega, show n - (n - 1 - i.val) = i.val + 1 by omega,
    show i.val + 1 + (n - 1 - j.val) + 1 = n - j.val + i.val + 1 by omega]
  change (∑ k ∈ Finset.range (n - j.val), f k) - ∑ k ∈ Finset.Ico (i.val + 1) _, f k =
    (∑ k ∈ Finset.range (i.val + 1), f k) - ∑ k ∈ Finset.Ico (n - j.val) _, f k; linarith

/-- Persymmetry of `Polynomial.schurCohnMatrix`. -/
theorem schurCohnMatrix_rev_rev (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    schurCohnMatrix n a (Fin.rev i) (Fin.rev j) = schurCohnMatrix n a i j := by
  rcases le_total i j with hij | hji
  · rw [(isSymm_schurCohnMatrix n a).apply (Fin.rev j) (Fin.rev i)]
    exact schurCohnMatrix_rev_rev_of_le n a hij
  · rw [(isSymm_schurCohnMatrix n a).apply j i]; exact schurCohnMatrix_rev_rev_of_le n a hji

private lemma schurCohnMatrix_zero_apply {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (j : Fin n) :
    schurCohnMatrix n a ⟨0, hn⟩ j =
      schurCohnCoeff n a j.val - schurCohnCoeff n a n * schurCohnCoeff n a (n - j.val) := by
  rw [schurCohnMatrix_entry_of_le n a (Fin.mk_le_mk.mpr (Nat.zero_le j.val)),
    show (⟨0, hn⟩ : Fin n).val = 0 from rfl, zero_add, Finset.sum_range_one, tsub_zero, zero_add,
    Nat.Ico_succ_singleton, Finset.sum_singleton,
    show n - j.val + j.val = n by have := j.isLt; omega,
    show schurCohnCoeff n a 0 = 1 by simp [schurCohnCoeff_apply], one_mul, mul_comm]

private lemma schurCohnMatrix_last_apply {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (j : Fin n) :
    schurCohnMatrix n a ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ j =
      schurCohnCoeff n a (n - 1 - j.val) -
        schurCohnCoeff n a n * schurCohnCoeff n a (j.val + 1) := by
  conv_lhs => rw [show (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = Fin.rev ⟨0, hn⟩ by
    ext; simp, ← Fin.rev_rev j, schurCohnMatrix_rev_rev]
  rw [schurCohnMatrix_zero_apply hn]
  have := j.isLt; have hrv : (Fin.rev j).val = n - 1 - j.val := by rw [Fin.val_rev]; omega
  rw [hrv, show n - (n - 1 - j.val) = j.val + 1 by omega]

private lemma schurCohnMatrix_succ_succ_sub {n : ℕ} (a : Fin n → ℝ) {i j : ℕ}
    (hi : i + 1 < n) (hj : j + 1 < n) :
    schurCohnMatrix n a ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ -
        schurCohnMatrix n a ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ =
      schurCohnCoeff n a (i + 1) * schurCohnCoeff n a (j + 1) -
        schurCohnCoeff n a (n - (i + 1)) * schurCohnCoeff n a (n - (j + 1)) := by
  wlog hij : i ≤ j generalizing i j
  · rw [(isSymm_schurCohnMatrix n a).apply ⟨j + 1, hj⟩ ⟨i + 1, hi⟩,
      (isSymm_schurCohnMatrix n a).apply ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨i, Nat.lt_of_succ_lt hi⟩]
    linarith [this hj hi (le_of_not_ge hij)]
  rw [schurCohnMatrix_entry_of_le n a (show (⟨i + 1, hi⟩ : Fin n) ≤ ⟨j + 1, hj⟩ from
      Nat.add_le_add_right hij 1), schurCohnMatrix_entry_of_le n a (show
      (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ from hij),
    show j + 1 - (i + 1) = j - i by omega, Finset.sum_range_succ,
    show Finset.Ico (n - (j + 1)) (n - (j + 1) + (i + 1) + 1) = insert (n - (j + 1))
      (Finset.Ico (n - j) (n - j + i + 1)) by rw [show n - (j + 1) + (i + 1) + 1 = n - j + i + 1
        by omega, ← Finset.insert_Ico_succ_left_eq_Ico (by omega), Order.succ_eq_add_one,
        show n - (j + 1) + 1 = n - j by omega],
    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
    show i + 1 + (j - i) = j + 1 by omega, show n - (j + 1) + (j - i) = n - (i + 1) by omega,
    mul_comm (schurCohnCoeff n a (n - (j + 1)))]; linarith

/-! ### 3. Complex Bezoutian identity and unit-circle non-vanishing -/

private lemma schurCohnMatrix_ext_sub_shift (n : ℕ) (a : Fin n → ℝ) (i j : Fin (n + 1)) :
    (if hi : i.val < n then if hj : j.val < n then
        schurCohnMatrix n a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) -
      (if hi : 0 < i.val then if hj : 0 < j.val then
        schurCohnMatrix n a ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 0 else 0) =
      schurCohnCoeff n a i.val * schurCohnCoeff n a j.val -
        schurCohnCoeff n a (n - i.val) * schurCohnCoeff n a (n - j.val) := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [mul_comm (schurCohnCoeff n a i.val), mul_comm (schurCohnCoeff n a (n - i.val)),
      ← this j i (le_of_not_ge hij)]
    congr 1 <;> split_ifs <;> first | rfl | omega | exact (isSymm_schurCohnMatrix n a).apply _ _
  have hc0 : schurCohnCoeff n a 0 = 1 := by simp [schurCohnCoeff_apply]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · by_cases hjn : j.val < n
    · simp only [hi0, lt_irrefl, ↓reduceDIte, hjn, tsub_zero]
      split_ifs <;> [rw [schurCohnMatrix_zero_apply (by omega) a ⟨j.val, hjn⟩, hc0, one_mul]; omega]
    · simp only [hi0, lt_irrefl, ↓reduceDIte, show j.val = n by omega, tsub_zero, tsub_self, hc0]
      split_ifs <;> ring
  · by_cases hjn : j.val < n
    · simp only [lt_of_le_of_lt hij hjn, hjn, hi_pos, Nat.pos_of_ne_zero (by omega : j.val ≠ 0),
        ↓reduceDIte]
      simpa only [show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega] using
        schurCohnMatrix_succ_succ_sub a (i := i.val - 1) (j := j.val - 1) (by omega) (by omega)
    · have hn1 : 1 ≤ n := by omega
      simp only [↓reduceDIte, hi_pos, show j.val = n by omega, lt_irrefl, dite_eq_ite, ite_self,
        Nat.pos_of_ne_zero (by omega : n ≠ 0), tsub_self, zero_sub]
      rw [(isSymm_schurCohnMatrix n a).apply ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
          ⟨i.val - 1, by omega⟩, schurCohnMatrix_last_apply hn1 a ⟨i.val - 1, by omega⟩, hc0,
        show n - 1 - (i.val - 1) = n - i.val by omega, show i.val - 1 + 1 = i.val by omega]; ring

/-- **Complex Bezoutian identity** for `Polynomial.schurCohnMatrix`. -/
theorem one_sub_mul_star_dotProduct_schurCohnMatrix_mulVec (n : ℕ) (a : Fin n → ℝ)
    (z ζ : ℂ) : (1 - z * star ζ) * dotProduct (star (fun j : Fin n ↦ ζ ^ j.val))
        ((schurCohnMatrix n a).map (algebraMap ℝ ℂ) *ᵥ (fun j : Fin n ↦ z ^ j.val)) =
      star (aeval ζ (schurCohnAntiRecipPoly n a)) * aeval z (schurCohnAntiRecipPoly n a) -
        star (aeval ζ (schurCohnRecipPoly n a)) * aeval z (schurCohnRecipPoly n a) := by
  let w : ℂ := star ζ
  let Q : ℂ := ∑ i : Fin n, ∑ j : Fin n, (schurCohnMatrix n a i j : ℂ) * w ^ i.val * z ^ j.val
  have hQ : dotProduct (star (fun j : Fin n ↦ ζ ^ j.val))
      ((schurCohnMatrix n a).map (algebraMap ℝ ℂ) *ᵥ (fun j : Fin n ↦ z ^ j.val)) = Q := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.coe_algebraMap,
      Q, Finset.mul_sum, star_pow, w]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_ext : Q = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((if hi : i.val < n then
      if hj : j.val < n then schurCohnMatrix n a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 : ℝ) : ℂ) *
        w ^ i.val * z ^ j.val := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_castSucc, Fin.isLt]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_castSucc]; simp
  have hzwQ : (z * w) * Q = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((if hi : 0 < i.val then
      if hj : 0 < j.val then schurCohnMatrix n a ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      else 0 else 0 : ℝ) : ℂ) * w ^ i.val * z ^ j.val := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, Complex.ofReal_zero,
      zero_mul, Finset.sum_const_zero, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel,
      Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, Complex.ofReal_zero,
      zero_mul, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ha_z (x : ℂ) : aeval x (schurCohnAntiRecipPoly n a) =
      ∑ j : Fin (n + 1), (schurCohnCoeff n a j.val : ℂ) * x ^ j.val := by
    rw [aeval_schurCohnAntiRecipPoly_eq_sum_range, ← Fin.sum_univ_eq_sum_range]; rfl
  have hr_z (x : ℂ) : aeval x (schurCohnRecipPoly n a) =
      ∑ j : Fin (n + 1), (schurCohnCoeff n a (n - j.val) : ℂ) * x ^ j.val := by
    rw [aeval_schurCohnRecipPoly_eq_sum_range, ← Fin.sum_univ_eq_sum_range]; rfl
  rw [hQ, sub_mul, one_mul, hzwQ, hQ_ext, ← Finset.sum_sub_distrib,
    show star (aeval ζ (schurCohnAntiRecipPoly n a)) = ∑ i : Fin (n + 1),
      (schurCohnCoeff n a i.val : ℂ) * w ^ i.val by rw [ha_z, star_sum]; simp [w], ha_z z,
    show star (aeval ζ (schurCohnRecipPoly n a)) = ∑ i : Fin (n + 1),
      (schurCohnCoeff n a (n - i.val) : ℂ) * w ^ i.val by rw [hr_z, star_sum]; simp [w], hr_z z,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, schurCohnMatrix_ext_sub_shift]; push_cast
      ring

private lemma dotProduct_star_real_matrix_mulVec_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ dotProduct (star x) (M.map (algebraMap ℝ ℂ) *ᵥ x) = (q : ℂ) := by
  let xR : Fin n → ℝ := fun i ↦ (x i).re; let xI : Fin n → ℝ := fun i ↦ (x i).im
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hsplit : dotProduct (star x) (M.map (algebraMap ℝ ℂ) *ᵥ x) =
      ((dotProduct xR (M *ᵥ xR) + dotProduct xI (M *ᵥ xI) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        Complex.coe_algebraMap, Finset.mul_sum, Complex.re_sum, Complex.ofReal_add,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im, xR, xI]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        Complex.coe_algebraMap, Finset.mul_sum, Complex.im_sum, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        neg_mul]
      simp_rw [← sub_eq_add_neg, Finset.sum_sub_distrib]; refine sub_eq_zero.mpr ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        by rw [hsymm.apply j i]; ring
  have hne : xR ≠ 0 ∨ xI ≠ 0 := by_contra fun h ↦ hx <| by
    push Not at h; exact _root_.funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hnn (y : Fin n → ℝ) : 0 ≤ dotProduct y (M *ᵥ y) :=
    star_trivial y ▸ hM.posSemidef.dotProduct_mulVec_nonneg y
  have hpos {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < dotProduct y (M *ᵥ y) :=
    star_trivial y ▸ hM.dotProduct_mulVec_pos hy
  refine ⟨dotProduct xR (M *ᵥ xR) + dotProduct xI (M *ᵥ xI), ?_, hsplit⟩
  rcases hne with h | h <;> linarith [hnn xR, hnn xI, hpos h]

private lemma aeval_inv_recipPoly_eq_zero {n : ℕ} (a : Fin n → ℝ) {μ : ℂ} (hμ : μ ≠ 0)
    (hanti : aeval μ (schurCohnAntiRecipPoly n a) = 0) :
    aeval μ⁻¹ (schurCohnRecipPoly n a) = 0 := by
  have hpow : μ ^ n * aeval μ⁻¹ (schurCohnRecipPoly n a) =
      aeval μ (schurCohnAntiRecipPoly n a) := by
    rw [aeval_schurCohnRecipPoly, aeval_schurCohnAntiRecipPoly, mul_add, ← mul_pow,
      mul_inv_cancel₀ hμ, one_pow, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show μ ^ n * (algebraMap ℝ ℂ (a k) * (μ⁻¹) ^ (n - 1 - k.val)) =
          (a k : ℂ) * (μ ^ (k.val + 1) * (μ * μ⁻¹) ^ (n - 1 - k.val)) by
        rw [mul_pow, ← mul_assoc (μ ^ (k.val + 1)), ← pow_add, ← show n = (k.val + 1) +
          (n - 1 - k.val) by have := k.isLt; omega]; simp; ring,
        mul_inv_cancel₀ hμ, one_pow, mul_one, Complex.coe_algebraMap]
  rw [hanti] at hpow; exact (mul_eq_zero.mp hpow).resolve_left (pow_ne_zero n hμ)

/-- Quadratic-form vanishing on `‖z‖ = 1` for roots of `schurCohnAntiRecipPoly n a`. -/
theorem dotProduct_star_schurCohnMatrix_mulVec_unitCircle_eq_zero (n : ℕ) (a : Fin n → ℝ)
    {z : ℂ} (hz : ‖z‖ = 1) (hroot : aeval z (schurCohnAntiRecipPoly n a) = 0) :
    dotProduct (star (fun j : Fin n ↦ z ^ j.val))
        ((schurCohnMatrix n a).map (algebraMap ℝ ℂ) *ᵥ (fun j : Fin n ↦ z ^ j.val)) = 0 := by
  have hmul : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj', hz]; norm_num
  have hrecip : aeval z (schurCohnRecipPoly n a) = 0 := by
    rw [← star_eq_zero, show star (aeval z (schurCohnRecipPoly n a)) =
      aeval (star z) (schurCohnRecipPoly n a) by simp, ← inv_eq_of_mul_eq_one_right hmul]
    exact aeval_inv_recipPoly_eq_zero a (fun h ↦ by simp [h] at hz) hroot
  let f : ℝ → ℂ := fun r ↦ dotProduct (star (fun j : Fin n ↦ ((r : ℂ) * z) ^ j.val))
    ((schurCohnMatrix n a).map (algebraMap ℝ ℂ) *ᵥ (fun j : Fin n ↦ z ^ j.val))
  have hf_seq (k : ℕ) : f (1 - 1 / ((k : ℝ) + 1)) = 0 := by
    set r : ℝ := 1 - 1 / ((k : ℝ) + 1)
    have hbez := one_sub_mul_star_dotProduct_schurCohnMatrix_mulVec n a z ((r : ℂ) * z)
    rw [hroot, hrecip, mul_zero, mul_zero, sub_zero, show 1 - z * star ((r : ℂ) * z) =
      ((1 - r : ℝ) : ℂ) by rw [star_mul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, ← mul_assoc, hmul, one_mul]; push_cast; rfl] at hbez
    exact (mul_eq_zero.mp hbez).resolve_left
      (Complex.ofReal_ne_zero.mpr (by dsimp [r]; rw [sub_sub_cancel]; positivity))
  have hr : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf : Continuous f := by dsimp [f, dotProduct]; fun_prop
  simpa [f] using tendsto_nhds_unique (hf.continuousAt.tendsto.comp hr)
    (tendsto_const_nhds.congr fun k ↦ (hf_seq k).symm)

/-- **Unit-circle non-vanishing** from positive definiteness of `Polynomial.schurCohnMatrix`. -/
theorem ne_zero_unitCircle_of_posDef_schurCohnMatrix {n : ℕ} {a : Fin n → ℝ}
    (h : n = 0 ∨ (schurCohnMatrix n a).PosDef) {z : ℂ} (hz : ‖z‖ = 1) :
    1 + ∑ k : Fin n, (a k : ℂ) * z ^ (k.val + 1) ≠ 0 := by
  rcases h with rfl | hpos; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  intro hzero
  obtain ⟨q, _, hq_eq⟩ := dotProduct_star_real_matrix_mulVec_ofReal hpos
    (x := fun j : Fin n ↦ z ^ j.val) fun hv ↦ by have h0 := congrFun hv ⟨0, hn⟩; simp at h0
  rw [dotProduct_star_schurCohnMatrix_mulVec_unitCircle_eq_zero n a hz
    (by rw [aeval_schurCohnAntiRecipPoly]; simpa using hzero)] at hq_eq
  linarith [Complex.ofReal_inj.mp hq_eq.symm]

/-! ### 4. Stein–Lyapunov identity and Schur–Cohn stability equivalence -/

private lemma schurCohnMatrix_mulVec_single_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (i : Fin n) : (schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1) i =
      schurCohnCoeff n a i.val - schurCohnCoeff n a n * schurCohnCoeff n a (n - i.val) := by
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    (isSymm_schurCohnMatrix n a).apply ⟨0, hn⟩ i, schurCohnMatrix_zero_apply hn]

/-- **Rank-one Stein–Lyapunov identity** for `schurCohnCompanion` and `schurCohnMatrix`. -/
theorem schurCohnMatrix_sub_companion_transpose_mul {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    schurCohnMatrix n a -
        (schurCohnCompanion n a)ᵀ * schurCohnMatrix n a * schurCohnCompanion n a =
      Matrix.vecMulVec (schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1)
        (schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hMC : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (r j : Fin n),
      (M * schurCohnCompanion n a) r j = (if hj : 0 < j.val then M r ⟨j.val - 1, by omega⟩ else 0) -
        schurCohnCoeff n a (n - j.val) * M r last := fun M r j ↦ by
    have hc : schurCohnCoeff n a (n - j.val) = a (Fin.rev j) := by
      rw [schurCohnCoeff_apply]; split_ifs <;>
        [(have := j.isLt; omega); exact congrArg a (Fin.ext (by simp [Fin.val_rev]; omega)); omega]
    have hsl : ∀ s : Fin n, s = last ↔ s.val + 1 = n := fun s ↦ by
      simp [Fin.ext_iff, last]; omega
    have hlast1 : last.val + 1 = n := Nat.sub_add_cancel hn; have hne : n ≠ j.val := j.isLt.ne'
    rw [Matrix.mul_apply]; simp_rw [show ∀ s : Fin n, M r s * schurCohnCompanion n a s j =
        (if s.val + 1 = j.val then M r s else 0) -
          (if s = last then schurCohnCoeff n a (n - j.val) * M r s else 0) from fun s ↦ by
      rw [schurCohnCompanion_apply, hc]
      by_cases h1 : s.val + 1 = j.val <;> by_cases h2 : s = last
      · exact absurd ((hsl s).mp h2) (by omega)
      all_goals simp [h1, h2, hlast1, hne, mul_comm, ← hsl],
      Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; congr 1; split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩ (fun s _ hs ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext (by dsimp; omega)) hs) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [show j.val - 1 + 1 = j.val by omega]
    · exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hc0 : schurCohnCoeff n a 0 = 1 := by simp [schurCohnCoeff_apply]
  have hlast_val (k : Fin n) :
      (if hk : 0 < k.val then schurCohnMatrix n a last ⟨k.val - 1, by omega⟩ else 0) =
        schurCohnCoeff n a (n - k.val) - schurCohnCoeff n a n * schurCohnCoeff n a k.val := by
    split_ifs with hk
    · rw [schurCohnMatrix_last_apply hn]
      simp [show n - 1 - (k.val - 1) = n - k.val by omega, show k.val - 1 + 1 = k.val by omega]
    · rw [show k.val = 0 by omega, tsub_zero, hc0, mul_one, sub_self]
  have hll : schurCohnMatrix n a last last = 1 - schurCohnCoeff n a n ^ 2 := by
    rw [schurCohnMatrix_last_apply hn, show last.val = n - 1 from rfl, Nat.sub_self,
      Nat.sub_add_cancel hn, hc0, sq]
  ext i j
  rw [Matrix.sub_apply, Matrix.vecMulVec_apply, schurCohnMatrix_mulVec_single_zero hn,
    schurCohnMatrix_mulVec_single_zero hn,
    show ((schurCohnCompanion n a)ᵀ * schurCohnMatrix n a * schurCohnCompanion n a) i j =
      ((schurCohnMatrix n a * schurCohnCompanion n a)ᵀ * schurCohnCompanion n a) j i by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.transpose_apply, mul_comm], hMC]
  simp only [Matrix.transpose_apply, hMC]
  have hshift := schurCohnMatrix_ext_sub_shift n a i.castSucc j.castSucc
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta] at hshift
  have hsym_last : (if hi : 0 < i.val then schurCohnMatrix n a ⟨i.val - 1, by omega⟩ last else 0) =
      schurCohnCoeff n a (n - i.val) - schurCohnCoeff n a n * schurCohnCoeff n a i.val := by
    rw [← hlast_val i]; split_ifs <;> [exact (isSymm_schurCohnMatrix n a).apply last _; rfl]
  have hj_val := hlast_val j
  by_cases hi : 0 < i.val <;> by_cases hj : 0 < j.val <;>
    simp only [hi, hj, ↓reduceDIte] at hshift hsym_last hj_val ⊢ <;>
    rw [eq_add_of_sub_eq hshift, hll]
  · rw [hsym_last, hj_val]; ring
  · rw [hsym_last, sub_eq_zero.mp hj_val.symm]; ring
  · rw [sub_eq_zero.mp hsym_last.symm, hj_val]; ring
  · rw [sub_eq_zero.mp hsym_last.symm, sub_eq_zero.mp hj_val.symm]; ring

/-- Stein linear-map form of `Polynomial.schurCohnMatrix_sub_companion_transpose_mul`. -/
theorem steinLinearMap_schurCohnCompanion_schurCohnMatrix {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    Matrix.steinLinearMap (schurCohnCompanion n a) (schurCohnMatrix n a) =
      Matrix.vecMulVec (schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1)
        (schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1) := by
  rw [Matrix.steinLinearMap_apply]; exact schurCohnMatrix_sub_companion_transpose_mul hn a

private lemma dotProduct_vecMulVec_self {n : ℕ} (u y : Fin n → ℝ) :
    dotProduct y (Matrix.vecMulVec u u *ᵥ y) = (dotProduct u y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma aeval_recipPoly_of_companion_mulVec {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    {μ : ℂ} {w : Fin n → ℂ} (hw : w ≠ 0)
    (heig : (schurCohnCompanion n a).map (algebraMap ℝ ℂ) *ᵥ w = μ • w) :
    w ⟨0, hn⟩ ≠ 0 ∧ (∀ j : Fin n, w j = μ ^ j.val * w ⟨0, hn⟩) ∧
      aeval μ (schurCohnRecipPoly n a) = 0 := by
  have hstep : ∀ (m : ℕ) (hm : m < n), w ⟨m, hm⟩ = μ ^ m * w ⟨0, hn⟩ := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_lt hm
      have hrow := congrFun heig ⟨m, hm_lt⟩
      rw [show ((schurCohnCompanion n a).map (algebraMap ℝ ℂ) *ᵥ w) ⟨m, hm_lt⟩ = w ⟨m + 1, hm⟩ by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨m + 1, hm⟩ (fun j _ hj ↦ by
            simp [schurCohnCompanion_apply, show m + 1 ≠ j.val from fun h ↦ hj (Fin.ext h.symm),
              hm.ne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [schurCohnCompanion_apply],
        Pi.smul_apply, smul_eq_mul, ih hm_lt] at hrow; rw [hrow, pow_succ']; ring
  have hw0 : w ⟨0, hn⟩ ≠ 0 := fun h0 ↦ hw (_root_.funext fun j ↦ by simp [hstep j.val j.isLt, h0])
  refine ⟨hw0, fun j ↦ hstep j.val j.isLt, ?_⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hlast := congrFun heig last
  rw [show ((schurCohnCompanion n a).map (algebraMap ℝ ℂ) *ᵥ w) last =
      -∑ j : Fin n, (a (Fin.rev j) : ℂ) * w j by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.map_apply, schurCohnCompanion_apply]
        split_ifs with h1 h2 <;> [(exfalso; have := j.isLt; dsimp only [last] at h1; omega);
          simp [Complex.coe_algebraMap]; (exfalso; dsimp only [last] at h2; omega)],
    show (μ • w) last = μ ^ n * w ⟨0, hn⟩ by
      change μ * w last = _; rw [hstep last.val last.isLt, ← mul_assoc, ← pow_succ',
        show last.val + 1 = n from Nat.sub_add_cancel hn]] at hlast
  exact (mul_eq_zero.mp (by rw [aeval_schurCohnRecipPoly, add_mul, Finset.sum_mul,
    show ∑ k : Fin n, algebraMap ℝ ℂ (a k) * μ ^ (n - 1 - k.val) * w ⟨0, hn⟩ =
      ∑ j : Fin n, (a (Fin.rev j) : ℂ) * w j from Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
        rw [show Fin.revPerm k = Fin.rev k from rfl, Fin.rev_rev, hstep (Fin.rev k).val
          (Fin.rev k).isLt, Fin.val_rev, Complex.coe_algebraMap,
          show n - (k.val + 1) = n - 1 - k.val by omega]; ring, ← hlast]; ring)).resolve_right hw0

private lemma dotProduct_u_geom {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (μ : ℂ) :
    dotProduct (fun j : Fin n ↦ ((schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1) j : ℂ))
        (fun j : Fin n ↦ μ ^ j.val) =
      aeval μ (schurCohnAntiRecipPoly n a) -
        (schurCohnCoeff n a n : ℂ) * aeval μ (schurCohnRecipPoly n a) := by
  simp_rw [dotProduct, schurCohnMatrix_mulVec_single_zero hn, Complex.ofReal_sub,
    Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib]
  rw [show ∑ j : Fin n, (schurCohnCoeff n a j.val : ℂ) * μ ^ j.val =
      aeval μ (schurCohnAntiRecipPoly n a) - (schurCohnCoeff n a n : ℂ) * μ ^ n by
      rw [aeval_schurCohnAntiRecipPoly_eq_sum_range, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range]; simp,
    show ∑ j : Fin n, (schurCohnCoeff n a n : ℂ) * (schurCohnCoeff n a (n - j.val) : ℂ) *
        μ ^ j.val = (schurCohnCoeff n a n : ℂ) * (aeval μ (schurCohnRecipPoly n a) - μ ^ n) by
      rw [aeval_schurCohnRecipPoly_eq_sum_range, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range]
      simp only [Nat.sub_self, show schurCohnCoeff n a 0 = 1 by simp [schurCohnCoeff_apply],
        map_one, one_mul, add_sub_cancel_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]]; ring

end Polynomial

namespace Matrix

open Polynomial

/-- **Schur–Cohn positive-definiteness stability criterion**. -/
theorem posDef_schurCohnMatrix_iff_hasRootsInUnitDisk {n : ℕ} (a : Fin n → ℝ) :
    (schurCohnMatrix n a).PosDef ↔ (schurCohnRecipPoly n a).HasRootsInUnitDisk := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ z hz ↦ ?_, fun _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
        (isHermitian_schurCohnMatrix 0 a) fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    simp [schurCohnRecipPoly_def] at hz
  constructor
  · intro hpos z hz
    obtain ⟨q, _, hq_eq⟩ := dotProduct_star_real_matrix_mulVec_ofReal hpos
      (x := fun j : Fin n ↦ z ^ j.val) fun hv ↦ by have h0 := congrFun hv ⟨0, hn⟩; simp at h0
    have hbez := one_sub_mul_star_dotProduct_schurCohnMatrix_mulVec n a z z
    rw [show 1 - z * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl, hq_eq, hz, mul_zero, sub_zero,
      show star (aeval z (schurCohnAntiRecipPoly n a)) * aeval z (schurCohnAntiRecipPoly n a) =
        ((‖aeval z (schurCohnAntiRecipPoly n a)‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl] at hbez
    have hreal : (1 - ‖z‖ ^ 2) * q = ‖aeval z (schurCohnAntiRecipPoly n a)‖ ^ 2 :=
      Complex.ofReal_inj.mp (by simpa using hbez)
    have hle_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖aeval z (schurCohnAntiRecipPoly n a)‖]
    refine lt_of_le_of_ne (by nlinarith [norm_nonneg z]) fun hnorm ↦ ?_
    have ha0 : aeval z (schurCohnAntiRecipPoly n a) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp
      (by rw [← hreal, hnorm]; ring)
    exact ne_zero_unitCircle_of_posDef_schurCohnMatrix (Or.inr hpos) hnorm
      (by rw [aeval_schurCohnAntiRecipPoly] at ha0; simpa using ha0)
  · intro hstab
    have hC_stab : (schurCohnCompanion n a).IsSchurStable := by
      rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_schurCohnCompanion]
      exact hstab
    let C := schurCohnCompanion n a; let Ξ := schurCohnMatrix n a
    let u : Fin n → ℝ := Ξ *ᵥ Pi.single ⟨0, hn⟩ 1
    have hstein : Matrix.steinLinearMap C Ξ = Matrix.vecMulVec u u :=
      steinLinearMap_schurCohnCompanion_schurCohnMatrix hn a
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_schurCohnMatrix n a) fun x hx ↦ ?_
    have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (dotProduct u ((C ^ k) *ᵥ x)) ^ 2 =
        dotProduct x (Ξ *ᵥ x) - dotProduct ((C ^ N) *ᵥ x) (Ξ *ᵥ ((C ^ N) *ᵥ x)) := fun N ↦ by
      simpa only [hstein, dotProduct_vecMulVec_self] using
        Matrix.sum_dotProduct_steinLinearMap_pow_mulVec C Ξ x N
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (dotProduct u ((C ^ k) *ᵥ x)) ^ 2)
        atTop (𝓝 (dotProduct x (Ξ *ᵥ x))) := by
      simpa [Function.comp_def, C, Ξ] using ((tendsto_const_nhds
        (x := dotProduct x (Ξ *ᵥ x))).sub (((show Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
          dotProduct (M *ᵥ x) (Ξ *ᵥ (M *ᵥ x)) by fun_prop).tendsto 0).comp
            (Matrix.isSchurStable_iff.mp hC_stab))).congr fun N ↦ (htel N).symm
    rcases lt_or_eq_of_le (ge_of_tendsto hlim (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) with hpos | hzero; · simpa using hpos
    exfalso; have hall : ∀ k : ℕ, dotProduct u ((C ^ k) *ᵥ x) = 0 := fun k ↦ by
      refine sq_eq_zero_iff.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (hzero.symm ▸ hlim) ?_) (sq_nonneg _))
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (dotProduct u ((C ^ j) *ᵥ x)))
        (Finset.mem_range.mpr hN)
    let Cℂ : Matrix (Fin n) (Fin n) ℂ := C.map (algebraMap ℝ ℂ)
    let uℂ : Fin n → ℂ := fun i ↦ (u i : ℂ)
    let S : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {y : Fin n → ℂ | ∀ k : ℕ, dotProduct uℂ ((Cℂ ^ k) *ᵥ y) = 0}
        zero_mem' := fun _ ↦ by simp
        add_mem' := fun h₁ h₂ k ↦ by rw [Matrix.mulVec_add, dotProduct_add, h₁ k, h₂ k, add_zero]
        smul_mem' := fun _ _ h k ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, h k, smul_zero] }
    have hx_mem : (fun i ↦ (x i : ℂ)) ∈ S := fun k ↦ by
      rw [show (Cℂ ^ k) *ᵥ (fun i ↦ (x i : ℂ)) = fun i ↦ (((C ^ k) *ᵥ x) i : ℂ) by
        rw [show Cℂ = (algebraMap ℝ ℂ).mapMatrix C from rfl, ← map_pow]
        ext i; simp [Matrix.mulVec, dotProduct]]
      simpa [dotProduct, uℂ] using congrArg Complex.ofReal (hall k)
    have : Nontrivial S := ⟨⟨⟨fun i ↦ (x i : ℂ), hx_mem⟩, 0, fun h ↦
      hx (_root_.funext fun i ↦ Complex.ofReal_inj.mp (congrFun (congrArg Subtype.val h) i))⟩⟩
    have hS_inv : ∀ y ∈ S, Cℂ.mulVecLin y ∈ S := fun y hy k ↦ by
      change dotProduct uℂ ((Cℂ ^ k) *ᵥ (Cℂ *ᵥ y)) = 0
      rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hy (k + 1)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Cℂ.mulVecLin.restrict hS_inv)
    obtain ⟨w, hw_eig⟩ := hμ.exists_hasEigenvector
    have hwe : Cℂ *ᵥ (w : Fin n → ℂ) = μ • (w : Fin n → ℂ) := by
      simpa only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, Submodule.coe_smul] using
        congrArg Subtype.val hw_eig.apply_eq_smul
    obtain ⟨hw0, hw_pow, hrecip⟩ := aeval_recipPoly_of_companion_mulVec hn a
      (fun h ↦ hw_eig.2 (Subtype.ext h)) hwe
    have huw : dotProduct uℂ (w : Fin n → ℂ) = 0 := by simpa using w.property 0
    rw [show (w : Fin n → ℂ) = w.val ⟨0, hn⟩ • (fun j : Fin n ↦ μ ^ j.val) from
        _root_.funext fun j ↦ by simp [hw_pow j, mul_comm],
      dotProduct_smul, smul_eq_mul] at huw
    have hu_poly := dotProduct_u_geom hn a μ
    rw [show (fun j : Fin n ↦ ((schurCohnMatrix n a *ᵥ Pi.single ⟨0, hn⟩ 1) j : ℂ)) = uℂ from rfl,
      (mul_eq_zero.mp huw).resolve_left hw0, hrecip, mul_zero, sub_zero] at hu_poly
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by
      rw [h0, aeval_schurCohnAntiRecipPoly] at hu_poly; simp at hu_poly
    linarith [(one_lt_inv₀ (norm_pos_iff.mpr hμ_ne)).mpr (hstab μ hrecip),
      norm_inv μ ▸ hstab μ⁻¹ (aeval_inv_recipPoly_eq_zero a hμ_ne hu_poly.symm)]

/-! ### 5. Openness, closedness under margin, and non-vacuity witnesses -/

private lemma continuous_schurCohnMatrix (n : ℕ) : Continuous (schurCohnMatrix n) := by
  have hc : ∀ k, Continuous (fun a : Fin n → ℝ ↦ schurCohnCoeff n a k) := fun k ↦ by
    simp only [schurCohnCoeff_apply]
    split_ifs <;> [exact continuous_const; exact continuous_apply _; exact continuous_const]
  have htr : ∀ {F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}, Continuous F →
      Continuous fun a ↦ (F a)ᵀ := fun hF ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp hF)
  have hU : Continuous (schurCohnUpperToeplitz n) := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    by simp only [schurCohnUpperToeplitz_apply]; split_ifs; exacts [hc _, continuous_const]
  have hR : Continuous (schurCohnRevToeplitz n) := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    by simp only [schurCohnRevToeplitz_apply]; split_ifs; exacts [hc _, continuous_const]
  rw [_root_.funext (schurCohnMatrix_def n)]; exact ((htr hU).mul hU).sub ((htr hR).mul hR)

/-- `{a : Fin n → ℝ | (schurCohnMatrix n a).PosDef}` is open in `Fin n → ℝ`. -/
theorem isOpen_setOf_posDef_schurCohnMatrix (n : ℕ) :
    IsOpen {a : Fin n → ℝ | (schurCohnMatrix n a).PosDef} := by
  rw [show {a : Fin n → ℝ | (schurCohnMatrix n a).PosDef} = (schurCohnMatrix n) ⁻¹'
      {M | ∀ x : Fin n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_preimage, RCLike.re_to_real]
    exact ⟨fun h x hx ↦ by simpa using h.dotProduct_mulVec_pos hx, fun h ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_schurCohnMatrix n a) fun x hx ↦ by
        simpa using h x hx⟩]
  exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin n) (𝕜 := ℝ)).preimage
    (continuous_schurCohnMatrix n)

/-- Closedness of `{a : Fin n → ℝ | (schurCohnMatrix n a - δ • 1).PosSemidef}`. -/
theorem isClosed_setOf_posSemidef_schurCohnMatrix_sub (n : ℕ) (δ : ℝ) : IsClosed {a : Fin n → ℝ |
    (schurCohnMatrix n a - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage ((continuous_schurCohnMatrix n).sub continuous_const)

/-- A positive semidefinite margin `0 < δ` implies `(schurCohnMatrix n a).PosDef`. -/
theorem posDef_schurCohnMatrix_of_sub_smul_posSemidef {n : ℕ} {a : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : (schurCohnMatrix n a - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (schurCohnMatrix n a).PosDef := by
  refine Matrix.posDef_of_posDef_of_posSemidef_sub (Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.isHermitian_iff_isSymm]) fun x hx ↦ ?_) h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hδ (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

end Matrix

namespace Polynomial

/-- **Unit-circle non-vanishing under a positive semidefinite margin**. -/
theorem ne_zero_unitCircle_of_posSemidef_schurCohnMatrix_sub {n : ℕ} {a : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h : (schurCohnMatrix n a - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    {z : ℂ} (hz : ‖z‖ = 1) : 1 + ∑ k : Fin n, (a k : ℂ) * z ^ (k.val + 1) ≠ 0 :=
  ne_zero_unitCircle_of_posDef_schurCohnMatrix
    (Or.inr (Matrix.posDef_schurCohnMatrix_of_sub_smul_posSemidef hδ h)) hz

/-- **Non-vacuity and sharpness witnesses** for `Polynomial.schurCohnMatrix` (`n = 2, 3`). -/
theorem exists_posDef_schurCohnMatrix_witnesses :
    (schurCohnMatrix 2 ![(-1 / 2 : ℝ), 1 / 4]).PosDef ∧
      (schurCohnRecipPoly 2 ![(-1 / 2 : ℝ), 1 / 4]).HasRootsInUnitDisk ∧
      schurCohnMatrix 2 ![(0 : ℝ), -1] = 0 ∧ ¬ (schurCohnMatrix 2 ![(0 : ℝ), -1]).PosDef ∧
      aeval (1 : ℂ) (schurCohnRecipPoly 2 ![(0 : ℝ), -1]) = 0 ∧
      ¬ (schurCohnRecipPoly 2 ![(0 : ℝ), -1]).HasRootsInUnitDisk ∧
      (schurCohnMatrix 3 ![(-1 / 2 : ℝ), -1 / 4, 1 / 8]).PosDef ∧
      (schurCohnRecipPoly 3 ![(-1 / 2 : ℝ), -1 / 4, 1 / 8]).HasRootsInUnitDisk := by
  have hp2 : (schurCohnRecipPoly 2 ![(-1 / 2 : ℝ), 1 / 4]).HasRootsInUnitDisk := by
    rw [show schurCohnRecipPoly 2 ![(-1 / 2 : ℝ), 1 / 4] = X ^ 2 + C (-1 / 2 : ℝ) * X + C (1 / 4)
      by rw [schurCohnRecipPoly_def, Fin.sum_univ_two]; simp [add_assoc],
      Polynomial.hasRootsInUnitDisk_quadratic_iff]; norm_num
  have hb_mat : schurCohnMatrix 2 ![(0 : ℝ), -1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hb_root : aeval (1 : ℂ) (schurCohnRecipPoly 2 ![(0 : ℝ), -1]) = 0 := by
    rw [aeval_schurCohnRecipPoly, Fin.sum_univ_two]; norm_num
  have hp3 : (schurCohnRecipPoly 3 ![(-1 / 2 : ℝ), -1 / 4, 1 / 8]).HasRootsInUnitDisk := by
    rw [show schurCohnRecipPoly 3 ![(-1 / 2 : ℝ), -1 / 4, 1 / 8] =
      X ^ 3 + C (-1 / 2 : ℝ) * X ^ 2 + C (-1 / 4 : ℝ) * X + C (1 / 8 : ℝ) by
        rw [schurCohnRecipPoly_def, Fin.sum_univ_three]; simp [add_assoc],
      Polynomial.hasRootsInUnitDisk_cubic_iff]; norm_num
  exact ⟨(Matrix.posDef_schurCohnMatrix_iff_hasRootsInUnitDisk _).mpr hp2, hp2, hb_mat,
    fun h ↦ by have hd := h.diag_pos (i := 0); rw [hb_mat] at hd; simp at hd,
    hb_root, fun h ↦ by have hlt := h 1 hb_root; simp at hlt,
    (Matrix.posDef_schurCohnMatrix_iff_hasRootsInUnitDisk _).mpr hp3, hp3⟩

end Polynomial
