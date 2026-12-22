/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.TwoSidedDifference
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Casoratian Determinants for Two-Sided Linear Difference Equations

This module develops classical Casoratian determinants for a `d`-tuple of sequences
`F : Fin d → (ℤ → K)` associated to two-sided linear difference equations of order `d` over `ℤ`:
* `LinearDifference.casoratianMatrix d F m` is the `d × d` window matrix
  `(F j (m + i))_{0 ≤ i, j < d}`;
* `LinearDifference.casoratian d F m` is its determinant `(casoratianMatrix d F m).det`.

Over a commutative ring `K`, right multiplication of `F` by a `d × d` matrix `M` scales
`casoratian d F m` by `M.det`, any determinant with `d - 1` fixed initial rows and homogeneous
solutions `F j n` in the last row satisfies `IsHomSol d c` for `1 ≤ d` (with `d = 0` sharpness),
and homogeneous tuples obey Abel's Casoratian recurrence
$$c_0(m + d)\, C(F; m + 1) = (-1)^d\, c_d(m + d)\, C(F; m).$$
Over an integral domain, `casoratian d F m ≠ 0` characterizes `K`-linear independence of the window
columns at `m`. Over a field `K`, for `d` homogeneous solutions of a nondegenerate difference
equation, `casoratian d F m ≠ 0` is equivalent to `LinearIndependent K F`, any two fundamental
bases are related by an invertible basis-change matrix, and the two-node Casoratian ratio
`casoratian d F m₁ / casoratian d F m₂` is independent of the choice of fundamental basis.

All results are proved under standard Lean axioms.

## Main definitions

* `LinearDifference.casoratianMatrix`: the `d × d` Casoratian window matrix of `F` at base index
  `m : ℤ`.
* `LinearDifference.casoratian`: the Casoratian determinant `(casoratianMatrix d F m).det`.

## Main results

* `LinearDifference.casoratian_zero`, `LinearDifference.casoratian_one`,
  `LinearDifference.casoratian_two`: low-order determinant formulas at `d = 0, 1, 2`.
* `LinearDifference.casoratianMatrix_mul_matrix`, `LinearDifference.casoratian_mul_matrix`:
  matrix multiplication and determinant scaling under right matrix action on `F`.
* `LinearDifference.isHomSol_det_of_initRows_const`, `LinearDifference.not_isHomSol_det_zero`:
  last-row cofactor homogeneity for `1 ≤ d` and `d = 0` sharpness.
* `LinearDifference.mul_casoratian_add_one`, `LinearDifference.casoratian_add_one`:
  Abel's Casoratian identity over a commutative ring and explicit recurrence over a field.
* `LinearDifference.casoratianMatrix_canonBasis_zero`,
  `LinearDifference.casoratian_canonBasis_zero`: canonical-basis normalization `W(B; 0) = 1` and
  `C(B; 0) = 1`.
* `LinearDifference.casoratian_ne_zero_iff_linearIndependent_window`,
  `LinearDifference.casoratian_ne_zero_iff_linearIndependent`,
  `LinearDifference.casoratian_eq_zero_of_not_linearIndependent`:
  nonvanishing criteria over integral domains and fields.
* `LinearDifference.exists_basis_change_matrix`, `LinearDifference.casoratian_div_invariant`:
  invertible basis-change matrix existence and two-node Casoratian ratio invariance.
* `LinearDifference.casoratian_canonBasis_fibonacci`,
  `LinearDifference.casoratian_canonBasis_fibonacci_rat_ne_zero`,
  `LinearDifference.casoratian_canonBasis_quadVarCoeffs_one`,
  `LinearDifference.casoratian_canonBasis_quadVarCoeffs_ne_zero`,
  `LinearDifference.dependent_fibonacci_casoratian_zero`: Fibonacci `(-1) ^ m`,
  variable-coefficient, and linearly dependent zero-Casoratian witnesses.

## References

* Saber Elaydi, *An Introduction to Difference Equations*, 3rd ed., Undergraduate Texts in
  Mathematics, Springer, 2005, doi:10.1007/0-387-27602-5.
* Ravi P. Agarwal and Patricia J. Y. Wong, *Advanced Topics in Difference Equations*,
  Mathematics and Its Applications 404, Springer, 1997, doi:10.1007/978-94-015-8899-7,
  ISBN 9789048148394.
* Mihály Pituk, *More on Poincaré's and Perron's Theorems for Difference Equations*,
  J. Difference Equ. Appl. 8 (2002), 201–216, doi:10.1080/10236190211954.
* Mark van Hoeij, *Finite singularities and hypergeometric solutions of linear recurrence
  equations*, J. Pure Appl. Algebra 139 (1999), 109–131, doi:10.1016/s0022-4049(99)00008-0.
* S. R. Mane, *Solutions of inhomogeneous linear difference equations using Green's functions*,
  arXiv:2503.19231 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LinearDifference

section MatrixDefs

variable {K : Type*}

/-- The `d × d` Casoratian matrix of `F : Fin d → (ℤ → K)` at base index `m : ℤ`, with entry
`(i, j)` equal to `F j (m + i)`. -/
@[expose]
def casoratianMatrix (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ F j (m + i)

/-- Definitional unfolding of `LinearDifference.casoratianMatrix`. -/
theorem casoratianMatrix_def (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    casoratianMatrix d F m = Matrix.of fun (i j : Fin d) ↦ F j (m + i) := rfl

@[simp, grind =]
theorem casoratianMatrix_apply (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) (i j : Fin d) :
    casoratianMatrix d F m i j = F j (m + i) := rfl

end MatrixDefs

section CommRing

variable {K : Type*} [CommRing K]

/-- The Casoratian determinant `(casoratianMatrix d F m).det` of `F` at base index `m : ℤ`. -/
@[expose]
def casoratian (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) : K :=
  (casoratianMatrix d F m).det

/-- Definitional unfolding of `LinearDifference.casoratian`. -/
theorem casoratian_def (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    casoratian d F m = (casoratianMatrix d F m).det := rfl

/-- At order `d = 0`, the Casoratian determinant is `1`. -/
@[simp, grind =]
theorem casoratian_zero (F : Fin 0 → (ℤ → K)) (m : ℤ) : casoratian 0 F m = 1 :=
  Matrix.det_fin_zero

/-- At order `d = 1`, the Casoratian determinant at `m` equals `F 0 m`. -/
theorem casoratian_one (F : Fin 1 → (ℤ → K)) (m : ℤ) : casoratian 1 F m = F 0 m := by
  rw [casoratian_def, Matrix.det_fin_one, casoratianMatrix_apply, Fin.val_zero,
    CharP.cast_eq_zero, add_zero]

/-- At order `d = 2`, the Casoratian determinant at `m` equals
`F 0 m * F 1 (m + 1) - F 1 m * F 0 (m + 1)`. -/
theorem casoratian_two (F : Fin 2 → (ℤ → K)) (m : ℤ) :
    casoratian 2 F m = F 0 m * F 1 (m + 1) - F 1 m * F 0 (m + 1) := by
  rw [casoratian_def, Matrix.det_fin_two]
  simp

/-- Right multiplication of `F` by `M : Matrix (Fin d) (Fin d) K` multiplies `casoratianMatrix` on
the right by `M`. -/
theorem casoratianMatrix_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m : ℤ) :
    casoratianMatrix d (fun j n ↦ ∑ l, M l j * F l n) m = casoratianMatrix d F m * M := by
  ext i j
  simp only [casoratianMatrix_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm (M l j) (F l (m + i))

/-- Right multiplication of `F` by `M : Matrix (Fin d) (Fin d) K` multiplies `casoratian d F m` by
`M.det`. -/
theorem casoratian_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m : ℤ) :
    casoratian d (fun j n ↦ ∑ l, M l j * F l n) m = casoratian d F m * M.det := by
  rw [casoratian_def, casoratianMatrix_mul_matrix, Matrix.det_mul, ← casoratian_def]

/-- **Last-row cofactor homogeneity**: for `1 ≤ d` and any fixed `(d - 1) × d` initial-row entries
`G`, if every `F j` solves `IsHomSol d c`, then the determinant placing `G` in the first `d - 1`
rows and `F j n` in the last row solves `IsHomSol d c` as a function of `n`. -/
theorem isHomSol_det_of_initRows_const {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (G : Fin d → Fin d → K) {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) :
    IsHomSol d c (fun n ↦
      (Matrix.of fun i j : Fin d ↦ if (i : ℕ) + 1 < d then G i j else F j n).det) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let γ : Fin (k + 1) → K := fun j ↦
    (-1 : K) ^ ((Fin.last k : ℕ) + (j : ℕ)) *
      (Matrix.of fun r s : Fin k ↦ G ((Fin.last k).succAbove r) (j.succAbove s)).det
  have hexp : (fun n : ℤ ↦
      (Matrix.of fun i j : Fin (k + 1) ↦ if (i : ℕ) + 1 < k + 1 then G i j else F j n).det) =
      ∑ j : Fin (k + 1), γ j • F j := by
    ext n
    rw [Matrix.det_succ_row _ (Fin.last k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlast : ¬ (((Fin.last k : Fin (k + 1)) : ℕ) + 1 < k + 1) := by simp
    have hsub : ((Matrix.of fun i j' : Fin (k + 1) ↦
        if (i : ℕ) + 1 < k + 1 then G i j' else F j' n).submatrix
          (Fin.last k).succAbove j.succAbove) =
        Matrix.of fun r s : Fin k ↦ G ((Fin.last k).succAbove r) (j.succAbove s) := by
      ext r s
      have hr : (((Fin.last k).succAbove r : Fin (k + 1)) : ℕ) + 1 < k + 1 := by
        rw [Fin.succAbove_last, Fin.val_castSucc]; exact Nat.add_lt_add_right r.isLt 1
      simp only [Matrix.submatrix_apply, Matrix.of_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    simp only [Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlast, hsub,
      Pi.smul_apply, smul_eq_mul, γ]
    rw [mul_right_comm]
  rw [hexp]
  exact IsHomSol.sum fun j _ ↦ (hF j).smul (γ j)

/-- Sharpness of `1 ≤ d` in `isHomSol_det_of_initRows_const`: at order `d = 0`, the `0 × 0`
determinant is the constant sequence `1`, which fails `IsHomSol 0 c` whenever `c 0` is nonzero
somewhere on `ℤ`. -/
theorem not_isHomSol_det_zero {c : Fin 1 → ℤ → K} (hc0 : ∃ n, c 0 n ≠ 0)
    (G : Fin 0 → Fin 0 → K) (F : Fin 0 → (ℤ → K)) :
    ¬ IsHomSol 0 c (fun n ↦
      (Matrix.of fun i j : Fin 0 ↦ if (i : ℕ) + 1 < 0 then G i j else F j n).det) := by
  rcases hc0 with ⟨n, hn⟩
  intro h
  have hn0 := h n
  rw [evalOp_apply, Fin.sum_univ_one, Matrix.det_fin_zero, mul_one] at hn0
  exact hn hn0

private lemma det_updateRow_sum_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (r₀ : Fin n) {ι : Type*} (s : Finset ι)
    (coeff : ι → K) (rowIdx : ι → Fin n) (hrow : ∀ i ∈ s, rowIdx i ≠ r₀) :
    (M.updateRow r₀ (∑ i ∈ s, coeff i • M (rowIdx i))).det = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero r₀ fun j ↦ by simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Matrix.det_updateRow_add,
      ih (fun j hj ↦ hrow j (Finset.mem_insert_of_mem hj)), add_zero,
      Matrix.det_updateRow_smul,
      Matrix.det_updateRow_eq_zero (hrow i (Finset.mem_insert_self i t)), mul_zero]

/-- **Abel's Casoratian identity** over a commutative ring: for `1 ≤ d` and `d` homogeneous
solutions `F` of `(d, c)`,
`c 0 (m + d) * casoratian d F (m + 1) = (-1) ^ d * c (Fin.last d) (m + d) * casoratian d F m`. -/
theorem mul_casoratian_add_one {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (m : ℤ) :
    c 0 (m + d) * casoratian d F (m + 1) =
      (-1) ^ d * c (Fin.last d) (m + d) * casoratian d F m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  set N : ℤ := m + ((k + 1 : ℕ) : ℤ)
  set W₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K := casoratianMatrix (k + 1) F m
  set W₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) K := casoratianMatrix (k + 1) F (m + 1)
  -- Step 1: Express the scaled last row of `W₁` via the homogeneous difference relation.
  have hrow : c 0 N • W₁ (Fin.last k) =
      (-c (Fin.last (k + 1)) N) • W₀ 0 +
        ∑ s : Fin k, (-c s.castSucc.succ N) • W₁ ⟨k - 1 - s.val, by have := s.isLt; omega⟩ := by
    ext j
    have hj := hF j N
    rw [evalOp_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hj
    have h0 : N - ((0 : Fin (k + 2)) : ℤ) = m + 1 + ((Fin.last k : Fin (k + 1)) : ℤ) := by
      simp [N]; omega
    have hlast : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := by ext; simp
    have hlastIdx : N - ((Fin.last (k + 1) : Fin (k + 2)) : ℤ) = m + ((0 : Fin (k + 1)) : ℤ) := by
      simp [N]
    have hmid : (∑ s : Fin k, c s.castSucc.succ N * F j (N - s.castSucc.succ)) =
        ∑ s : Fin k, c s.castSucc.succ N *
          W₁ ⟨k - 1 - s.val, by have := s.isLt; omega⟩ j := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      have hs : s.val < k := s.isLt
      have hidx : N - ((s.castSucc.succ : Fin (k + 2)) : ℤ) =
          m + 1 + ((k - 1 - s.val : ℕ) : ℤ) := by
        simp only [N, Fin.val_succ, Fin.val_castSucc]; omega
      rw [hidx]; rfl
    rw [h0, hlast, hlastIdx, hmid] at hj
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply, neg_mul,
      Finset.sum_neg_distrib, W₀, W₁, casoratianMatrix_apply]
    have hj' : c 0 N * F j (m + 1 + ↑(Fin.last k)) +
        ((∑ x : Fin k, c x.castSucc.succ N * F j (m + 1 + ↑(k - 1 - ↑x))) +
          c (Fin.last (k + 1)) N * F j (m + ↑(0 : Fin (k + 1)))) = 0 := hj
    have heq := eq_neg_of_add_eq_zero_left hj'
    rw [heq, neg_add, add_comm]
  -- Step 2: Eliminate intermediate row multiples using multilinearity of the determinant.
  have hsmul : c 0 N * W₁.det = (W₁.updateRow (Fin.last k) (c 0 N • W₁ (Fin.last k))).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hsum_zero :
      (W₁.updateRow (Fin.last k)
        (∑ s : Fin k, (-c s.castSucc.succ N) •
          W₁ ⟨k - 1 - s.val, by have := s.isLt; omega⟩)).det = 0 := by
    refine det_updateRow_sum_eq_zero W₁ (Fin.last k) (Finset.univ : Finset (Fin k))
      (fun s : Fin k ↦ -c s.castSucc.succ N)
      (fun s : Fin k ↦ ⟨k - 1 - s.val, by have := s.isLt; omega⟩) fun s _ he ↦ ?_
    have hv := congrArg Fin.val he
    simp only [Fin.val_last] at hv
    have := s.isLt
    omega
  -- Step 3: Identify the remaining updated matrix as a cyclic row rotation of `W₀`.
  have hrot : W₁.updateRow (Fin.last k) (W₀ 0) = W₀.submatrix (finRotate (k + 1)) id := by
    ext i j
    rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
    · have hne : r.castSucc ≠ Fin.last k := Fin.castSucc_ne_last r
      have hrot_r : finRotate (k + 1) r.castSucc = r.succ := finRotate_of_lt r.isLt
      simp only [Matrix.updateRow_ne hne, Matrix.submatrix_apply, hrot_r, id_eq, W₀, W₁,
        casoratianMatrix_apply, Fin.val_castSucc, Fin.val_succ]
      congr 1; omega
    · simp [W₀]
  -- Step 4: Compute the sign of the cyclic permutation `finRotate (k + 1)`.
  rw [casoratian_def, casoratian_def]
  change c 0 N * W₁.det = (-1) ^ (k + 1) * c (Fin.last (k + 1)) N * W₀.det
  rw [hsmul, hrow, Matrix.det_updateRow_add, hsum_zero, add_zero, Matrix.det_updateRow_smul, hrot]
  have hperm : (W₀.submatrix (finRotate (k + 1)) id).det =
      Equiv.Perm.sign (finRotate (k + 1)) * W₀.det :=
    Matrix.det_permute (finRotate (k + 1)) W₀
  rw [hperm, sign_finRotate (k + 1), Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ]
  calc -c (Fin.last (k + 1)) N * ((-1 : K) ^ k * W₀.det)
      = ((-1 : K) ^ k * -1) * c (Fin.last (k + 1)) N * W₀.det := by
        rw [mul_neg, mul_one, neg_mul, neg_mul, ← mul_assoc, mul_comm (c (Fin.last (k + 1)) N),
          neg_mul]
    _ = ((-1 : K) ^ k * (-1 : K)) * c (Fin.last (k + 1)) N * W₀.det := rfl

end CommRing

section IsDomain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Over an integral domain `K`, `casoratian d F m ≠ 0` if and only if the `d` window vectors
`fun j (i : Fin d) ↦ F j (m + i)` are `K`-linearly independent. -/
theorem casoratian_ne_zero_iff_linearIndependent_window (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    casoratian d F m ≠ 0 ↔ LinearIndependent K (fun j (i : Fin d) ↦ F j (m + i)) := by
  rw [casoratian_def, ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  rfl

end IsDomain

section Field

variable {K : Type*} [Field K]

/-- At `m = 0`, the Casoratian matrix of `canonBasis d c` is the `d × d` identity matrix `1`. -/
theorem casoratianMatrix_canonBasis_zero (d : ℕ) (c : Fin (d + 1) → ℤ → K) :
    casoratianMatrix d (canonBasis d c) 0 = 1 := by
  ext i j
  rw [casoratianMatrix_apply, zero_add, canonBasis_apply_fin, Matrix.one_apply]

/-- At `m = 0`, the Casoratian determinant of `canonBasis d c` equals `1`. -/
@[simp, grind =]
theorem casoratian_canonBasis_zero (d : ℕ) (c : Fin (d + 1) → ℤ → K) :
    casoratian d (canonBasis d c) 0 = 1 := by
  rw [casoratian_def, casoratianMatrix_canonBasis_zero, Matrix.det_one]

/-- **Abel's Casoratian recurrence** over a field: when `1 ≤ d` and `c 0` is everywhere nonzero,
`casoratian d F (m + 1) = (-1) ^ d * (c (Fin.last d) (m + d) / c 0 (m + d)) * casoratian d F m`. -/
theorem casoratian_add_one {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (m : ℤ) :
    casoratian d F (m + 1) =
      (-1) ^ d * (c (Fin.last d) (m + d) / c 0 (m + d)) * casoratian d F m := by
  apply mul_left_cancel₀ (hc0 (m + d))
  rw [mul_casoratian_add_one hd hF m]
  calc (-1 : K) ^ d * c (Fin.last d) (m + d) * casoratian d F m
      = c 0 (m + d) * ((-1 : K) ^ d * (c (Fin.last d) (m + d) / c 0 (m + d))) *
          casoratian d F m := by
        rw [mul_left_comm (c 0 (m + d)), mul_div_cancel₀ _ (hc0 (m + d))]
    _ = c 0 (m + d) * ((-1 : K) ^ d * (c (Fin.last d) (m + d) / c 0 (m + d)) *
          casoratian d F m) := by
        rw [mul_assoc]

/-- **Casoratian nonvanishing criterion**: for `d` homogeneous solutions `F : Fin d → (ℤ → K)` of a
nondegenerate order-`d` difference equation over a field `K`, `casoratian d F m ≠ 0` if and only if
`F` is linearly independent over `K`. -/
theorem casoratian_ne_zero_iff_linearIndependent {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (m : ℤ)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) :
    casoratian d F m ≠ 0 ↔ LinearIndependent K F :=
  (casoratian_ne_zero_iff_linearIndependent_window d F m).trans
    (linearIndependent_window_iff hc0 hcd m hF)

/-- For a linearly dependent `d`-tuple `F` of homogeneous solutions of a nondegenerate difference
equation over a field `K`, `casoratian d F m = 0` at every `m : ℤ`. -/
theorem casoratian_eq_zero_of_not_linearIndependent {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hdep : ¬ LinearIndependent K F)
    (m : ℤ) :
    casoratian d F m = 0 := by
  by_contra hne
  exact hdep ((casoratian_ne_zero_iff_linearIndependent hc0 hcd m hF).mp hne)

/-- Any two linearly independent `d`-tuples `F, F'` of homogeneous solutions of a nondegenerate
difference equation over `K` are related by an invertible `d × d` basis-change matrix `M`
(`M.det ≠ 0`) via `F' j n = ∑ l, M l j * F l n`. -/
theorem exists_basis_change_matrix {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F') :
    ∃ M : Matrix (Fin d) (Fin d) K, M.det ≠ 0 ∧ F' = fun j n ↦ ∑ l, M l j * F l n := by
  choose β hβ using fun j ↦
    (existsUnique_linearCombination_of_linearIndependent hc0 hcd hF hli (hF' j)).exists
  let M : Matrix (Fin d) (Fin d) K := Matrix.of fun l j ↦ β j l
  have hF'_eq : F' = fun j n ↦ ∑ l, M l j * F l n := by ext j n; exact hβ j n
  have hdet : M.det ≠ 0 := by
    have hcas : casoratian d F' 0 ≠ 0 :=
      (casoratian_ne_zero_iff_linearIndependent hc0 hcd 0 hF').mpr hli'
    rw [hF'_eq, casoratian_mul_matrix] at hcas
    exact right_ne_zero_of_mul hcas
  exact ⟨M, hdet, hF'_eq⟩

/-- **Basis-change invariance of the Casoratian ratio**: for any two linearly independent `d`-tuples
`F, F'` of homogeneous solutions of a nondegenerate difference equation over `K` and any two nodes
`m₁, m₂ : ℤ`, `casoratian d F' m₁ / casoratian d F' m₂ = casoratian d F m₁ / casoratian d F m₂`. -/
theorem casoratian_div_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (m₁ m₂ : ℤ) :
    casoratian d F' m₁ / casoratian d F' m₂ =
      casoratian d F m₁ / casoratian d F m₂ := by
  obtain ⟨M, hM, rfl⟩ := exists_basis_change_matrix hc0 hcd hF hli hF' hli'
  rw [casoratian_mul_matrix, casoratian_mul_matrix, mul_div_mul_right _ _ hM]

end Field

section Witnesses

/-- **Cassini / Fibonacci Casoratian identity**: over any field `K`, the canonical basis of the
two-sided Fibonacci difference equation `constCoeffs 2 ![1, 1]` has Casoratian `(-1) ^ m` at every
`m : ℤ`. -/
theorem casoratian_canonBasis_fibonacci {K : Type*} [Field K] (m : ℤ) :
    casoratian 2 (canonBasis 2 (constCoeffs 2 (![1, 1] : Fin 2 → K))) m = (-1 : K) ^ m := by
  let c : Fin 3 → ℤ → K := constCoeffs 2 (![1, 1] : Fin 2 → K)
  have hc0 : ∀ n, c 0 n ≠ 0 := constCoeffs_zero_ne_zero 2 (![1, 1] : Fin 2 → K)
  have hcd : ∀ n, c (Fin.last 2) n ≠ 0 :=
    constCoeffs_last_ne_zero Nat.zero_lt_two (by simp)
  have hB : ∀ j, IsHomSol 2 c (canonBasis 2 c j) := isHomSol_canonBasis hc0 hcd
  have hstep : ∀ k : ℤ, casoratian 2 (canonBasis 2 c) (k + 1) =
      -casoratian 2 (canonBasis 2 c) k := by
    intro k
    rw [casoratian_add_one (by omega) hc0 hB k]
    dsimp only [c]
    rw [constCoeffs_last Nat.zero_lt_two, constCoeffs_zero]
    simp
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [hstep, ih, zpow_add_one₀ hneg1, mul_neg_one]
  | pred k ih =>
    have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    have hprev := hstep (-(k : ℤ) - 1)
    rw [hk] at hprev
    have heq : casoratian 2 (canonBasis 2 c) (-(k : ℤ) - 1) =
        -casoratian 2 (canonBasis 2 c) (-(k : ℤ)) := by
      rw [hprev, neg_neg]
    rw [heq, ih, zpow_sub_one₀ hneg1, inv_neg, inv_one, mul_neg_one]

/-- Over `ℚ`, the Fibonacci canonical basis has Casoratian `(-1) ^ m ≠ 0` at every `m : ℤ`. -/
theorem casoratian_canonBasis_fibonacci_rat_ne_zero (m : ℤ) :
    casoratian 2 (canonBasis 2 (constCoeffs 2 (![1, 1] : Fin 2 → ℚ))) m = (-1 : ℚ) ^ m ∧
      casoratian 2 (canonBasis 2 (constCoeffs 2 (![1, 1] : Fin 2 → ℚ))) m ≠ 0 := by
  refine ⟨casoratian_canonBasis_fibonacci m, ?_⟩
  rw [casoratian_canonBasis_fibonacci]
  exact zpow_ne_zero m (neg_ne_zero.mpr one_ne_zero)

/-- For the variable-coefficient operator `quadVarCoeffs` (`c₀ = 1`, `c₁ = 0`, `c₂ = -(n^2 + 1)`),
the canonical-basis Casoratian at `m = 1` equals `-5`. -/
theorem casoratian_canonBasis_quadVarCoeffs_one :
    casoratian 2 (canonBasis 2 quadVarCoeffs) 1 = -5 := by
  have h := casoratian_add_one (by omega) quadVarCoeffs_zero_ne_zero
    (isHomSol_canonBasis quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero) 0
  rw [zero_add, casoratian_canonBasis_zero] at h
  rw [h]
  change (-1 : ℚ) ^ 2 * (quadVarCoeffs 2 (0 + (2 : ℕ)) / quadVarCoeffs 0 (0 + (2 : ℕ))) * 1 = -5
  rw [quadVarCoeffs_two, quadVarCoeffs_zero]
  simp only [even_two, Even.neg_pow, one_pow, zero_add, Nat.cast_ofNat, Int.cast_ofNat, div_one,
    one_mul, mul_one]
  exact_mod_cast (rfl : -((2 : ℤ) ^ 2 + 1) = -5)

/-- The canonical-basis Casoratian of `quadVarCoeffs` is nonvanishing across all `m : ℤ`. -/
theorem casoratian_canonBasis_quadVarCoeffs_ne_zero (m : ℤ) :
    casoratian 2 (canonBasis 2 quadVarCoeffs) m ≠ 0 :=
  (casoratian_ne_zero_iff_linearIndependent quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero m
    (isHomSol_canonBasis quadVarCoeffs_zero_ne_zero quadVarCoeffs_last_ne_zero)).mpr
    linearIndependent_canonBasis_quadVarCoeffs

/-- Sharpness witness for linear independence: the proportional Fibonacci homogeneous pair
`![B₀, 2 • B₀]` satisfies `IsHomSol` componentwise, is linearly dependent over `ℚ`, and has
identically zero Casoratian across all `m : ℤ`. -/
theorem dependent_fibonacci_casoratian_zero :
    let c : Fin 3 → ℤ → ℚ := constCoeffs 2 (![1, 1] : Fin 2 → ℚ)
    let B₀ : ℤ → ℚ := canonBasis 2 c 0
    let F : Fin 2 → (ℤ → ℚ) := ![B₀, (2 : ℚ) • B₀]
    (∀ j, IsHomSol 2 c (F j)) ∧ ¬ LinearIndependent ℚ F ∧ ∀ m : ℤ, casoratian 2 F m = 0 := by
  intro c B₀ F
  have hc0 : ∀ n, c 0 n ≠ 0 := constCoeffs_zero_ne_zero 2 (![1, 1] : Fin 2 → ℚ)
  have hcd : ∀ n, c (Fin.last 2) n ≠ 0 :=
    constCoeffs_last_ne_zero Nat.zero_lt_two (by simp)
  have hB₀ : IsHomSol 2 c B₀ := isHomSol_canonBasis hc0 hcd 0
  have hF : ∀ j, IsHomSol 2 c (F j) := by
    intro j
    fin_cases j
    · exact hB₀
    · exact hB₀.smul 2
  have hdep : ¬ LinearIndependent ℚ F := by
    intro hli
    have hrel : ∑ j : Fin 2, (![(2 : ℚ), -1] j) • F j = 0 := by
      ext n
      simp [F, Fin.sum_univ_two, two_mul, neg_mul]
    have h0 := Fintype.linearIndependent_iff.mp hli ![(2 : ℚ), -1] hrel 0
    simp at h0
  refine ⟨hF, hdep, casoratian_eq_zero_of_not_linearIndependent hc0 hcd hF hdep⟩

end Witnesses

end LinearDifference
