module

public import PaperLib.KnotTheory.BraidWord.StrandPerm
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import PaperLib.KnotTheory.Burau.HeckeTower

/-!
# Reversal Symmetrizers, Mirror-Flip Conjugacy, and Squier's Sesquilinear Form

This module develops the orientation-reversal, mirror-reflection, and strand-flip matrix symmetries
of the unreduced and reduced Burau representations over arbitrary commutative rings, together with
the star-free reduced Burau bilinear pairing matrix, Craig Squier's 1984 Hermitian intersection
form over commutative involutive rings, its Chebyshev/geometric determinant formula and unit
characterization, and explicit definiteness, degeneracy, and indefiniteness witnesses over `ℝ` and
`ℂ`.

## Main declarations

- `TauCeti.KnotTheory.burauDiagGauge`, `TauCeti.KnotTheory.burauStrandRevPermMatrix`: diagonal
  symmetrizer `diag(1, t, ..., t ^ (n - 1))` and involutive anti-diagonal strand-reversal matrix in
  `GL (Fin n) R`.
- `TauCeti.KnotTheory.reducedBurauBilinearMatrix`,
  `TauCeti.KnotTheory.burauSquierMatrix`: tridiagonal `m × m` reduced Burau bilinear pairing
  matrix `Q_m(t)` and Squier's Hermitian matrix `J_m(s)` at `s : Rˣ`, with row/column
  characterizations, transpose scaling, star-free and unitary Hermitian braid invariance,
  Chebyshev determinant formulas, `IsUnit` criterion, and `ℝ`/`ℂ` definiteness and indefiniteness
  witnesses.
- `TauCeti.KnotTheory.transpose_burau_reverse`, `TauCeti.KnotTheory.trace_burau_reverse`,
  `TauCeti.KnotTheory.trace_reducedBurauCol_reverse`,
  `TauCeti.KnotTheory.burauStrandRevPermMatrix_conj_burau`,
  `TauCeti.KnotTheory.burauStrandRevPermMatrix_conj_burau_mirror`: diagonal-gauge transpose
  reversal symmetry, trace reversal invariance, and anti-diagonal mirror-flip conjugacy.
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.KnotTheory

/-! ### Symmetrizer gauges, bilinear reduced pairing, and Squier's Hermitian matrix -/

section DiagGauge

variable {R : Type*} [CommRing R]

private theorem diagonal_pow_mul_inv (n : ℕ) (t : Rˣ) :
    Matrix.diagonal (fun k : Fin n ↦ (t : R) ^ (k : ℕ)) *
      Matrix.diagonal (fun k : Fin n ↦ ((t⁻¹ : Rˣ) : R) ^ (k : ℕ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin n) (α := R) with k; rw [← mul_pow, Units.mul_inv, one_pow]

private theorem diagonal_inv_mul_pow (n : ℕ) (t : Rˣ) :
    Matrix.diagonal (fun k : Fin n ↦ ((t⁻¹ : Rˣ) : R) ^ (k : ℕ)) *
      Matrix.diagonal (fun k : Fin n ↦ (t : R) ^ (k : ℕ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin n) (α := R) with k; rw [← mul_pow, Units.inv_mul, one_pow]

/-- The geometric diagonal symmetrizer `diag(1, t, ..., t ^ (n - 1))` in `GL (Fin n) R`, with
explicit inverse `diag(1, t⁻¹, ..., t ^ (-(n - 1)))`. -/
def burauDiagGauge (n : ℕ) (t : Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal (fun k : Fin n ↦ (t : R) ^ (k : ℕ))
  inv := Matrix.diagonal (fun k : Fin n ↦ ((t⁻¹ : Rˣ) : R) ^ (k : ℕ))
  val_inv := diagonal_pow_mul_inv n t
  inv_val := diagonal_inv_mul_pow n t

/-- Defining characterization of `TauCeti.KnotTheory.burauDiagGauge`. -/
theorem burauDiagGauge_def (n : ℕ) (t : Rˣ) :
    (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) =
        Matrix.diagonal (fun k : Fin n ↦ (t : R) ^ (k : ℕ)) ∧
      (↑(burauDiagGauge n t)⁻¹ : Matrix (Fin n) (Fin n) R) =
        Matrix.diagonal (fun k : Fin n ↦ ((t⁻¹ : Rˣ) : R) ^ (k : ℕ)) := ⟨rfl, rfl⟩

/-- Underlying matrix of `TauCeti.KnotTheory.burauDiagGauge`. -/
@[simp, grind =]
theorem coe_burauDiagGauge (n : ℕ) (t : Rˣ) :
    (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun k : Fin n ↦ (t : R) ^ (k : ℕ)) := (rfl)

/-- Underlying matrix of `(burauDiagGauge n t)⁻¹`. -/
@[grind =]
theorem coe_burauDiagGauge_inv (n : ℕ) (t : Rˣ) :
    (↑(burauDiagGauge n t)⁻¹ : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun k : Fin n ↦ ((t⁻¹ : Rˣ) : R) ^ (k : ℕ)) := (rfl)

/-- The determinant of `burauDiagGauge n t` is `t ^ (n * (n - 1) / 2)`. -/
@[simp, grind =]
theorem det_burauDiagGauge (n : ℕ) (t : Rˣ) :
    Matrix.GeneralLinearGroup.det (burauDiagGauge n t) = t ^ (n * (n - 1) / 2) := by
  have hsum : (∑ i : Fin n, (i : ℕ)) = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_burauDiagGauge, Matrix.det_diagonal,
    Units.val_pow_eq_pow_val, Finset.prod_pow_eq_pow_sum, hsum]

end DiagGauge

section StrandRevPermMatrix

variable (R : Type*) [CommRing R]

private theorem strandRevMatrix_mul_self (n : ℕ) :
    Matrix.of (fun a b : Fin n ↦ if b = a.rev then (1 : R) else 0) *
      Matrix.of (fun a b : Fin n ↦ if b = a.rev then (1 : R) else 0) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.of_apply]
  have hsum : (∑ k : Fin n, (if k = a.rev then (1 : R) else 0) * (if b = k.rev then 1 else 0)) =
      if b = a then 1 else 0 := by
    rw [Finset.sum_eq_single a.rev]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  rw [hsum]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [hab, hab.symm]

/-- The involutive anti-diagonal strand-reversal permutation matrix `P_n` in `GL (Fin n) R`, with
`(a, b)`-entry `1` when `b = a.rev` and `0` otherwise. -/
def burauStrandRevPermMatrix (n : ℕ) : GL (Fin n) R where
  val := Matrix.of fun a b : Fin n ↦ if b = a.rev then 1 else 0
  inv := Matrix.of fun a b : Fin n ↦ if b = a.rev then 1 else 0
  val_inv := strandRevMatrix_mul_self R n
  inv_val := strandRevMatrix_mul_self R n

/-- Defining characterization of `TauCeti.KnotTheory.burauStrandRevPermMatrix`. -/
theorem burauStrandRevPermMatrix_def (n : ℕ) :
    (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) =
        Matrix.of (fun a b : Fin n ↦ if b = a.rev then 1 else 0) ∧
      (↑(burauStrandRevPermMatrix R n)⁻¹ : Matrix (Fin n) (Fin n) R) =
        Matrix.of (fun a b : Fin n ↦ if b = a.rev then 1 else 0) := ⟨rfl, rfl⟩

/-- Entry formula for `burauStrandRevPermMatrix R n`. -/
@[simp, grind =]
theorem coe_burauStrandRevPermMatrix_apply (n : ℕ) (a b : Fin n) :
    (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) a b =
      if b = a.rev then 1 else 0 := (rfl)

/-- The anti-diagonal strand-reversal matrix is an involution in `GL (Fin n) R`. -/
@[simp, grind =]
theorem burauStrandRevPermMatrix_mul_self (n : ℕ) :
    burauStrandRevPermMatrix R n * burauStrandRevPermMatrix R n = 1 :=
  Units.ext (strandRevMatrix_mul_self R n)

/-- The inverse of `burauStrandRevPermMatrix R n` in `GL (Fin n) R` is itself. -/
@[simp, grind =]
theorem burauStrandRevPermMatrix_inv (n : ℕ) :
    (burauStrandRevPermMatrix R n)⁻¹ = burauStrandRevPermMatrix R n := Units.ext rfl

end StrandRevPermMatrix

section RingBilinear

variable {R : Type*} [Ring R]

/-- The tridiagonal `m × m` bilinear form matrix `Q_m(t)` on the reduced Burau module, with entries
`t + 1` on the diagonal, `-t` on the superdiagonal `(i : ℕ) + 1 = j`, `-1` on the subdiagonal
`(j : ℕ) + 1 = i`, and `0` elsewhere. -/
def reducedBurauBilinearMatrix (m : ℕ) (t : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -t
    else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0

/-- Defining equation for `TauCeti.KnotTheory.reducedBurauBilinearMatrix`. -/
theorem reducedBurauBilinearMatrix_def (m : ℕ) (t : R) :
    reducedBurauBilinearMatrix m t =
      Matrix.of fun i j : Fin m ↦
        if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -t
        else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := (rfl)

/-- Entry formula for `TauCeti.KnotTheory.reducedBurauBilinearMatrix`. -/
theorem reducedBurauBilinearMatrix_apply (m : ℕ) (t : R) (i j : Fin m) :
    reducedBurauBilinearMatrix m t i j =
      if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -t
      else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := (rfl)

/-- Diagonal entry of `reducedBurauBilinearMatrix m t`. -/
@[simp, grind =]
theorem reducedBurauBilinearMatrix_apply_self (m : ℕ) (t : R) (i : Fin m) :
    reducedBurauBilinearMatrix m t i i = t + 1 := by simp [reducedBurauBilinearMatrix_apply]

/-- Superdiagonal entry of `reducedBurauBilinearMatrix m t` when `(i : ℕ) + 1 = (j : ℕ)`. -/
@[simp, grind =]
theorem reducedBurauBilinearMatrix_apply_of_succ (m : ℕ) (t : R) {i j : Fin m}
    (h : (i : ℕ) + 1 = (j : ℕ)) : reducedBurauBilinearMatrix m t i j = -t := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [reducedBurauBilinearMatrix_apply, hij, h]

/-- Subdiagonal entry of `reducedBurauBilinearMatrix m t` when `(j : ℕ) + 1 = (i : ℕ)`. -/
@[simp, grind =]
theorem reducedBurauBilinearMatrix_apply_of_succ_rev (m : ℕ) (t : R) {i j : Fin m}
    (h : (j : ℕ) + 1 = (i : ℕ)) : reducedBurauBilinearMatrix m t i j = -1 := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [reducedBurauBilinearMatrix_apply, hij, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega, h]

/-- Vanishing of `reducedBurauBilinearMatrix m t` away from the tridiagonal band. -/
@[simp, grind =]
theorem reducedBurauBilinearMatrix_apply_of_not_adjacent (m : ℕ) (t : R) {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) :
    reducedBurauBilinearMatrix m t i j = 0 := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [reducedBurauBilinearMatrix_apply, hij, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega,
    show ¬ ((j : ℕ) + 1 = (i : ℕ)) by omega]

private theorem fin_adjacent_or_not {k : ℕ} (i j : Fin k) :
    i = j ∨ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      ((i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inl rfl
  · have hv : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
    omega

/-- Multiplying the `i`-th standard basis row vector on the right by `Q_m(t)` yields the `i`-th
reduced Burau row vector `reducedBurauColRow t i` on `m + 1` strands. -/
theorem single_vecMul_reducedBurauBilinearMatrix (m : ℕ) (t : R) (i : Fin (m + 1 - 1)) :
    (Pi.single i 1 : Fin (m + 1 - 1) → R) ᵥ* reducedBurauBilinearMatrix (m + 1 - 1) t =
      reducedBurauColRow (n := m + 1) t i := by
  funext j; rw [Matrix.single_vecMul, Pi.smul_apply, one_smul, Matrix.row_apply]
  rcases fin_adjacent_or_not i j with rfl | h1 | h2 | hna
  · rw [reducedBurauBilinearMatrix_apply_self, reducedBurauColRow_self]
  · rw [reducedBurauBilinearMatrix_apply_of_succ _ t h1,
      reducedBurauColRow_of_succ (n := m + 1) t h1]
  · rw [reducedBurauBilinearMatrix_apply_of_succ_rev _ t h2,
      reducedBurauColRow_of_succ_rev (n := m + 1) t h2]
  · rw [reducedBurauBilinearMatrix_apply_of_not_adjacent _ t hna,
      reducedBurauColRow_of_not_adjacent (n := m + 1) t hna]

end RingBilinear

section CommRingSquier

variable {R : Type*} [CommRing R]

/-- Applying `Q_m(t)` to the `i`-th standard basis column vector yields `t` times the
mirror-parameter reduced Burau row vector `reducedBurauColRow (t⁻¹) i` on `m + 1` strands. -/
theorem reducedBurauBilinearMatrix_mulVec_single (m : ℕ) (t : Rˣ) (i : Fin (m + 1 - 1)) :
    reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *ᵥ (Pi.single i 1 : Fin (m + 1 - 1) → R) =
      (t : R) • reducedBurauColRow (n := m + 1) ((t⁻¹ : Rˣ) : R) i := by
  funext j; rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
  rcases fin_adjacent_or_not i j with rfl | h1 | h2 | hna
  · rw [reducedBurauBilinearMatrix_apply_self, reducedBurauColRow_self, mul_add, Units.mul_inv,
      mul_one, add_comm]
  · rw [reducedBurauBilinearMatrix_apply_of_succ_rev _ (t : R) h1,
      reducedBurauColRow_of_succ (n := m + 1) ((t⁻¹ : Rˣ) : R) h1, mul_neg, Units.mul_inv]
  · rw [reducedBurauBilinearMatrix_apply_of_succ _ (t : R) h2,
      reducedBurauColRow_of_succ_rev (n := m + 1) ((t⁻¹ : Rˣ) : R) h2, mul_neg, mul_one]
  · rw [reducedBurauBilinearMatrix_apply_of_not_adjacent _ (t : R) hna.symm,
      reducedBurauColRow_of_not_adjacent (n := m + 1) ((t⁻¹ : Rˣ) : R) hna, mul_zero]

/-- Squier's tridiagonal matrix `J_m(s)` in `Matrix (Fin m) (Fin m) R` at an invertible square-root
parameter `s : Rˣ`, with diagonal entries `s + s⁻¹`, superdiagonal `-s`, subdiagonal `-s⁻¹`, and
`0` elsewhere. -/
def burauSquierMatrix (m : ℕ) (s : Rˣ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if i = j then (s : R) + ((s⁻¹ : Rˣ) : R)
    else if (i : ℕ) + 1 = (j : ℕ) then -(s : R)
    else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0

/-- Defining equation for `TauCeti.KnotTheory.burauSquierMatrix`. -/
theorem burauSquierMatrix_def (m : ℕ) (s : Rˣ) :
    burauSquierMatrix m s =
      Matrix.of fun i j : Fin m ↦
        if i = j then (s : R) + ((s⁻¹ : Rˣ) : R)
        else if (i : ℕ) + 1 = (j : ℕ) then -(s : R)
        else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0 := (rfl)

/-- Entry formula for `TauCeti.KnotTheory.burauSquierMatrix`. -/
theorem burauSquierMatrix_apply (m : ℕ) (s : Rˣ) (i j : Fin m) :
    burauSquierMatrix m s i j =
      if i = j then (s : R) + ((s⁻¹ : Rˣ) : R)
      else if (i : ℕ) + 1 = (j : ℕ) then -(s : R)
      else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0 := (rfl)

/-- Diagonal entry of `burauSquierMatrix m s`. -/
@[simp, grind =]
theorem burauSquierMatrix_apply_self (m : ℕ) (s : Rˣ) (i : Fin m) :
    burauSquierMatrix m s i i = (s : R) + ((s⁻¹ : Rˣ) : R) := by simp [burauSquierMatrix_apply]

/-- Superdiagonal entry of `burauSquierMatrix m s` when `(i : ℕ) + 1 = (j : ℕ)`. -/
@[simp, grind =]
theorem burauSquierMatrix_apply_of_succ (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (i : ℕ) + 1 = (j : ℕ)) : burauSquierMatrix m s i j = -(s : R) := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [burauSquierMatrix_apply, hij, h]

/-- Subdiagonal entry of `burauSquierMatrix m s` when `(j : ℕ) + 1 = (i : ℕ)`. -/
@[simp, grind =]
theorem burauSquierMatrix_apply_of_succ_rev (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (j : ℕ) + 1 = (i : ℕ)) : burauSquierMatrix m s i j = -((s⁻¹ : Rˣ) : R) := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [burauSquierMatrix_apply, hij, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega, h]

/-- Vanishing of `burauSquierMatrix m s` away from the tridiagonal band. -/
@[simp, grind =]
theorem burauSquierMatrix_apply_of_not_adjacent (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) :
    burauSquierMatrix m s i j = 0 := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at h; omega
  simp [burauSquierMatrix_apply, hij, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega,
    show ¬ ((j : ℕ) + 1 = (i : ℕ)) by omega]

/-- Squier's matrix `J_m(s)` is obtained from `Q_m(s²)` by rescaling by `s⁻¹`. -/
theorem burauSquierMatrix_eq_smul_reducedBurauBilinearMatrix (m : ℕ) (s : Rˣ) :
    burauSquierMatrix m s =
      ((s⁻¹ : Rˣ) : R) • reducedBurauBilinearMatrix m ((s ^ 2 : Rˣ) : R) := by
  have hinv_sq : ((s⁻¹ : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = (s : R) := by
    rw [Units.val_pow_eq_pow_val, sq, ← mul_assoc, Units.inv_mul, one_mul]
  ext i j
  simp only [burauSquierMatrix_apply, Matrix.smul_apply, reducedBurauBilinearMatrix_apply,
    smul_eq_mul]
  split_ifs
  · rw [mul_add, hinv_sq, mul_one]
  · rw [mul_neg, hinv_sq]
  · rw [mul_neg, mul_one]
  · rw [mul_zero]

end CommRingSquier

/-! ### Transpose-reversal symmetry and mirror-flip conjugacy -/

section DualitySymmetries

variable {R : Type*} [CommRing R]

/-- Every elementary Burau matrix satisfies `B_i(t)ᵀ * D_n(t) = D_n(t) * B_i(t)`. -/
theorem transpose_burauMatrix_mul_burauDiagGauge (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    (burauMatrix (n := n) (t : R) i)ᵀ * (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) =
      (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) * burauMatrix (n := n) (t : R) i := by
  rw [coe_burauDiagGauge, burauMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec]
  congr 1; ext a b
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Matrix.vecMul_diagonal,
    Matrix.mulVec_diagonal, burauRow_apply, burauCol_apply, burauRow_apply, burauCol_apply]
  rcases eq_or_ne a (BraidGroup.strand i) with rfl | ha1
  · rcases eq_or_ne b (BraidGroup.strand i) with rfl | hb1
    · simp [BraidGroup.strand_ne_strandSucc i, mul_comm]
    · rcases eq_or_ne b (BraidGroup.strandSucc i) with rfl | hb2
      · simp [BraidGroup.strand_ne_strandSucc i, (BraidGroup.strand_ne_strandSucc i).symm,
          BraidGroup.val_strandSucc, pow_succ]
      · simp [BraidGroup.strand_ne_strandSucc i, hb1, hb2]
  · rcases eq_or_ne a (BraidGroup.strandSucc i) with rfl | ha2
    · rcases eq_or_ne b (BraidGroup.strand i) with rfl | hb1
      · simp [BraidGroup.strand_ne_strandSucc i, (BraidGroup.strand_ne_strandSucc i).symm,
          BraidGroup.val_strand, pow_succ]; ring
      · rcases eq_or_ne b (BraidGroup.strandSucc i) with rfl | hb2
        · simp [(BraidGroup.strand_ne_strandSucc i).symm]
        · simp [(BraidGroup.strand_ne_strandSucc i).symm, hb1, hb2]
    · simp [ha1, ha2]

/-- Every elementary Burau matrix satisfies `B_i(t)ᵀ = D_n(t) * B_i(t) * D_n(t)⁻¹`. -/
theorem transpose_burauMatrix_eq_conj_burauDiagGauge (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    (burauMatrix (n := n) (t : R) i)ᵀ =
      (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) * burauMatrix (n := n) (t : R) i *
        (↑(burauDiagGauge n t)⁻¹ : Matrix (Fin n) (Fin n) R) := by
  rw [← transpose_burauMatrix_mul_burauDiagGauge, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Orientation reversal on `BraidGroup n` intertwines with matrix transposition of `burau n t` via
conjugation by the diagonal symmetrizer `burauDiagGauge n t`. -/
theorem transpose_burau_reverse (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (burau n t (BraidGroup.reverse b) : Matrix (Fin n) (Fin n) R)ᵀ =
      (burauDiagGauge n t : Matrix (Fin n) (Fin n) R) *
        (burau n t b : Matrix (Fin n) (Fin n) R) *
        (↑(burauDiagGauge n t)⁻¹ : Matrix (Fin n) (Fin n) R) := by
  let D : Matrix (Fin n) (Fin n) R := burauDiagGauge n t
  let Dinv : Matrix (Fin n) (Fin n) R := ↑(burauDiagGauge n t)⁻¹
  have hDD : Dinv * D = 1 := Units.inv_mul (burauDiagGauge n t)
  have hconj (X Y : Matrix (Fin n) (Fin n) R) :
      (D * X * Dinv) * (D * Y * Dinv) = D * (X * Y) * Dinv := by
    calc
      (D * X * Dinv) * (D * Y * Dinv) = D * X * ((Dinv * D) * (Y * Dinv)) := by
        simp only [Matrix.mul_assoc]
      _ = D * (X * Y) * Dinv := by rw [hDD, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [BraidGroup.reverse_sigma, burau_sigma, coe_burauGL]
    exact transpose_burauMatrix_eq_conj_burauDiagGauge n t i
  | one =>
    rw [BraidGroup.reverse_one, map_one, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
    exact (Units.mul_inv (burauDiagGauge n t)).symm
  | mul a c ha hc =>
    rw [BraidGroup.reverse_mul, map_mul, Units.val_mul, Matrix.transpose_mul, ha, hc, hconj,
      ← Units.val_mul, ← map_mul]
  | inv a ha =>
    have hrhs :
        (D * (burau n t a⁻¹ : Matrix (Fin n) (Fin n) R) * Dinv) *
          (burau n t (BraidGroup.reverse a) : Matrix (Fin n) (Fin n) R)ᵀ = 1 := by
      rw [ha, hconj, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        Matrix.mul_one]
      exact Units.mul_inv (burauDiagGauge n t)
    have hinv :
        (burau n t (BraidGroup.reverse a) : Matrix (Fin n) (Fin n) R)ᵀ *
          (burau n t (BraidGroup.reverse a⁻¹) : Matrix (Fin n) (Fin n) R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, ← BraidGroup.reverse_mul,
        mul_inv_cancel, BraidGroup.reverse_one, map_one, Units.val_one, Matrix.transpose_one]
    calc
      (burau n t (BraidGroup.reverse a⁻¹) : Matrix (Fin n) (Fin n) R)ᵀ =
          1 * (burau n t (BraidGroup.reverse a⁻¹) : Matrix (Fin n) (Fin n) R)ᵀ := by
        rw [Matrix.one_mul]
      _ = _ := by rw [← hrhs, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- The matrix trace of the unreduced Burau representation is invariant under braid orientation
reversal. -/
theorem trace_burau_reverse (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    Matrix.trace (burau n t (BraidGroup.reverse b) : Matrix (Fin n) (Fin n) R) =
      Matrix.trace (burau n t b : Matrix (Fin n) (Fin n) R) := by
  rw [← Matrix.trace_transpose, transpose_burau_reverse, Matrix.trace_mul_cycle,
    Units.inv_mul, Matrix.one_mul]

/-- The matrix trace of the reduced Burau representation in the Burau-column basis is invariant
under braid orientation reversal. -/
theorem trace_reducedBurauCol_reverse (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    Matrix.trace (reducedBurauCol n t (BraidGroup.reverse b) :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
      Matrix.trace (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 := trace_burau_succ t (BraidGroup.reverse b)
    have h2 := trace_burau_succ t b
    exact add_right_cancel (h1.symm.trans ((trace_burau_reverse (m + 1) t b).trans h2))

private theorem rev_eq_strand_iff {n : ℕ} (a : Fin n) (i : Fin (n - 1)) :
    (a.rev = BraidGroup.strand i ↔ a = BraidGroup.strandSucc i.rev) ∧
      (a.rev = BraidGroup.strandSucc i ↔ a = BraidGroup.strand i.rev) := by
  have := i.isLt; have := a.isLt
  constructor <;>
    simp only [Fin.ext_iff, Fin.val_rev, BraidGroup.val_strand, BraidGroup.val_strandSucc] <;>
    omega

private theorem burauStrandRev_mulVec_burauCol (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) *ᵥ burauCol (t : R) i =
      (-(t : R)) • burauCol ((t⁻¹ : Rˣ) : R) i.rev := by
  funext a; rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ k : Fin n,
      (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) a k * burauCol (t : R) i k) =
      burauCol (t : R) i a.rev := by
    rw [Finset.sum_eq_single a.rev]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  rw [hsum, Pi.smul_apply, smul_eq_mul, burauCol_apply, burauCol_apply]
  simp only [(rev_eq_strand_iff a i).1, (rev_eq_strand_iff a i).2,
    BraidGroup.strand_rev, BraidGroup.strandSucc_rev]
  rcases eq_or_ne a (BraidGroup.strandSucc i).rev with rfl | ha1
  · simp [(BraidGroup.strand_ne_strandSucc i).symm, Units.mul_inv t]
  · rcases eq_or_ne a (BraidGroup.strand i).rev with rfl | ha2
    · simp [BraidGroup.strand_ne_strandSucc i]
    · simp [ha1, ha2]

private theorem burauRow_vecMul_burauStrandRev (n : ℕ) (i : Fin (n - 1)) :
    burauRow R i ᵥ* (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) =
      -burauRow R i.rev := by
  funext b; rw [Matrix.vecMul, dotProduct]
  have hsum : (∑ k : Fin n,
      burauRow R i k * (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) k b) =
      burauRow R i b.rev := by
    rw [Finset.sum_eq_single b.rev]
    · simp
    · intro k _ hk; simp [show b ≠ k.rev from fun h ↦ hk (by rw [h, Fin.rev_rev])]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  rw [hsum, Pi.neg_apply, burauRow_apply, burauRow_apply]
  simp only [(rev_eq_strand_iff b i).1, (rev_eq_strand_iff b i).2]; ring

/-- Conjugating an elementary Burau matrix `B_i(t)` by the anti-diagonal strand-reversal matrix
`P_n` produces `(B_{i.rev}(t⁻¹))⁻¹`. -/
theorem burauStrandRevPermMatrix_mul_burauMatrix_mul (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) *
        burauMatrix (n := n) (t : R) i *
        (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) =
      (burauMatrix (n := n) ((t⁻¹ : Rˣ) : R) i.rev)⁻¹ := by
  have hPP :
      (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) *
        (burauStrandRevPermMatrix R n : Matrix (Fin n) (Fin n) R) = 1 := by
    rw [← Units.val_mul, burauStrandRevPermMatrix_mul_self, Units.val_one]
  rw [burauMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, burauStrandRev_mulVec_burauCol,
    burauRow_vecMul_burauStrandRev, inv_burauMatrix, inv_inv, Matrix.vecMulVec_neg,
    Matrix.smul_vecMulVec, neg_smul, neg_neg]

/-- Conjugating `burau n t b` in `GL (Fin n) R` by the anti-diagonal strand-reversal matrix `P_n`
inverts the parameter `t ↦ t⁻¹` and applies `BraidGroup.mirror ∘ BraidGroup.flip` to the braid. -/
theorem burauStrandRevPermMatrix_conj_burau (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    burauStrandRevPermMatrix R n * burau n t b * burauStrandRevPermMatrix R n =
      burau n t⁻¹ (BraidGroup.mirror (BraidGroup.flip b)) := by
  let conjHom : BraidGroup n →* GL (Fin n) R :=
    { toFun := fun x ↦ burauStrandRevPermMatrix R n * burau n t x * burauStrandRevPermMatrix R n
      map_one' := by rw [map_one, mul_one, burauStrandRevPermMatrix_mul_self]
      map_mul' := fun x y ↦ by
        calc
          burauStrandRevPermMatrix R n * burau n t (x * y) * burauStrandRevPermMatrix R n =
              burauStrandRevPermMatrix R n * burau n t x *
                (burauStrandRevPermMatrix R n * burauStrandRevPermMatrix R n) *
                burau n t y * burauStrandRevPermMatrix R n := by
            rw [burauStrandRevPermMatrix_mul_self, mul_one, map_mul]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc] }
  have h : conjHom = (burau n t⁻¹).comp (BraidGroup.mirror.comp BraidGroup.flip) := by
    refine BraidGroup.hom_ext fun i ↦ Units.ext ?_
    simp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, burau_sigma, coe_burauGL,
      MonoidHom.comp_apply, BraidGroup.flip_sigma, BraidGroup.mirror_sigma, map_inv]
    rw [burauStrandRevPermMatrix_mul_burauMatrix_mul]
    exact Matrix.inv_eq_right_inv
      (by simpa only [coe_burauGL] using Units.mul_inv (burauGL t⁻¹ i.rev))
  exact DFunLike.congr_fun h b

/-- Conjugating `burau n t (BraidGroup.mirror b)` by `P_n` yields
`burau n t⁻¹ (BraidGroup.flip b)`. -/
theorem burauStrandRevPermMatrix_conj_burau_mirror (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    burauStrandRevPermMatrix R n * burau n t (BraidGroup.mirror b) *
        burauStrandRevPermMatrix R n =
      burau n t⁻¹ (BraidGroup.flip b) := by
  rw [burauStrandRevPermMatrix_conj_burau, ← BraidGroup.flip_mirror, BraidGroup.mirror_mirror]

end DualitySymmetries

/-! ### Squier's Hermitian invariance, Chebyshev determinant, and definiteness witnesses -/

section StarFreeAndDeterminant

variable {R : Type*} [CommRing R]

/-- Transposing the reduced Burau bilinear matrix `Q_m(t)` rescales `Q_m(t⁻¹)` by `t`. -/
theorem transpose_reducedBurauBilinearMatrix (m : ℕ) (t : Rˣ) :
    (reducedBurauBilinearMatrix m (t : R))ᵀ =
      (t : R) • reducedBurauBilinearMatrix m ((t⁻¹ : Rˣ) : R) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rcases fin_adjacent_or_not i j with rfl | h1 | h2 | hna
  · rw [reducedBurauBilinearMatrix_apply_self, reducedBurauBilinearMatrix_apply_self, mul_add,
      Units.mul_inv, mul_one, add_comm]
  · rw [reducedBurauBilinearMatrix_apply_of_succ_rev m (t : R) h1,
      reducedBurauBilinearMatrix_apply_of_succ m ((t⁻¹ : Rˣ) : R) h1, mul_neg, Units.mul_inv]
  · rw [reducedBurauBilinearMatrix_apply_of_succ m (t : R) h2,
      reducedBurauBilinearMatrix_apply_of_succ_rev m ((t⁻¹ : Rˣ) : R) h2, mul_neg, mul_one]
  · rw [reducedBurauBilinearMatrix_apply_of_not_adjacent m (t : R) hna.symm,
      reducedBurauBilinearMatrix_apply_of_not_adjacent m ((t⁻¹ : Rˣ) : R) hna, mul_zero]

/-- Elementary reduced Burau generators at `t` and `t⁻¹` preserve `Q_m(t)`:
`(B̄_i(t⁻¹))ᵀ * Q_m(t) * B̄_i(t) = Q_m(t)`. -/
theorem reducedBurauColMatrix_inv_transpose_mul_bilinear_mul (m : ℕ) (t : Rˣ)
    (i : Fin (m + 1 - 1)) :
    (reducedBurauColMatrix (n := m + 1) ((t⁻¹ : Rˣ) : R) i)ᵀ *
        reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
        reducedBurauColMatrix (n := m + 1) (t : R) i =
      reducedBurauBilinearMatrix (m + 1 - 1) (t : R) := by
  rw [reducedBurauColMatrix_def, reducedBurauColMatrix_def, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_vecMulVec]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    single_vecMul_reducedBurauBilinearMatrix, reducedBurauBilinearMatrix_mulVec_single,
    op_smul_eq_smul, dotProduct_single_one, reducedBurauColRow_self]
  have hsub :
      (t : R) • reducedBurauColRow (n := m + 1) ((t⁻¹ : Rˣ) : R) i -
          ((t : R) + 1) • reducedBurauColRow (n := m + 1) ((t⁻¹ : Rˣ) : R) i =
        -reducedBurauColRow (n := m + 1) ((t⁻¹ : Rˣ) : R) i := by module
  rw [hsub, Matrix.neg_vecMulVec, sub_neg_eq_add, sub_add_cancel]

/-- Star-free algebraic bilinear pairing invariance of the reduced Burau representation: for every
braid `b : BraidGroup (m + 1)`, `(β̄_{m + 1, t⁻¹}(b))ᵀ * Q_m(t) * β̄_{m + 1, t}(b) = Q_m(t)`. -/
theorem reducedBurauCol_inv_param_transpose_mul_bilinear_mul (m : ℕ) (t : Rˣ)
    (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) t⁻¹ b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
        reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
        (reducedBurauCol (m + 1) t b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      reducedBurauBilinearMatrix (m + 1 - 1) (t : R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [coe_reducedBurauCol_sigma, coe_reducedBurauCol_sigma]
    exact reducedBurauColMatrix_inv_transpose_mul_bilinear_mul m t i
  | one =>
    rw [map_one, map_one, Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  | mul a c ha hc =>
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.transpose_mul]
    calc
      _ = (reducedBurauCol (m + 1) t⁻¹ c : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
          ((reducedBurauCol (m + 1) t⁻¹ a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
            reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
            (reducedBurauCol (m + 1) t a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)) *
          (reducedBurauCol (m + 1) t c : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, hc]
  | inv a ha =>
    have hL :
        (reducedBurauCol (m + 1) t⁻¹ a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
          (reducedBurauCol (m + 1) t⁻¹ a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    have hR :
        (reducedBurauCol (m + 1) t a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) *
          (reducedBurauCol (m + 1) t a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    calc
      _ = (reducedBurauCol (m + 1) t⁻¹ a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
          ((reducedBurauCol (m + 1) t⁻¹ a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
            reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
            (reducedBurauCol (m + 1) t a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)) *
          (reducedBurauCol (m + 1) t a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) := by
        rw [ha]
      _ = ((reducedBurauCol (m + 1) t⁻¹ a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
            (reducedBurauCol (m + 1) t⁻¹ a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ) *
          reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
          ((reducedBurauCol (m + 1) t a : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) *
            (reducedBurauCol (m + 1) t a⁻¹ : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

/-- Base determinant of the empty `0 × 0` reduced Burau bilinear matrix. -/
@[grind =]
theorem det_reducedBurauBilinearMatrix_zero (t : R) :
    (reducedBurauBilinearMatrix 0 t).det = 1 := Matrix.det_fin_zero

/-- Base determinant of the `1 × 1` reduced Burau bilinear matrix `Q_1(t) = [t + 1]`. -/
@[grind =]
theorem det_reducedBurauBilinearMatrix_one (t : R) :
    (reducedBurauBilinearMatrix 1 t).det = t + 1 := by
  rw [Matrix.det_unique]; exact reducedBurauBilinearMatrix_apply_self 1 t default

private theorem submatrix_castSucc_reducedBurauBilinearMatrix (k : ℕ) (t : R) :
    (reducedBurauBilinearMatrix (k + 1) t).submatrix Fin.castSucc Fin.castSucc =
      reducedBurauBilinearMatrix k t := by
  ext i j; simp only [Matrix.submatrix_apply, reducedBurauBilinearMatrix_apply, Fin.castSucc_inj,
    Fin.val_castSucc]

/-- Two-step Laplace determinant recurrence for the tridiagonal reduced Burau bilinear matrix:
`det Q_{m + 2}(t) = (t + 1) * det Q_{m + 1}(t) - t * det Q_m(t)`. -/
theorem det_reducedBurauBilinearMatrix_succ_succ (m : ℕ) (t : R) :
    (reducedBurauBilinearMatrix (m + 2) t).det =
      (t + 1) * (reducedBurauBilinearMatrix (m + 1) t).det -
        t * (reducedBurauBilinearMatrix m t).det := by
  rw [Matrix.det_succ_row (reducedBurauBilinearMatrix (m + 2) t) (Fin.last (m + 1)),
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hvanish :
      ∑ j : Fin m,
        (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc.castSucc : ℕ)) *
          reducedBurauBilinearMatrix (m + 2) t (Fin.last (m + 1)) j.castSucc.castSucc *
          ((reducedBurauBilinearMatrix (m + 2) t).submatrix
            (Fin.last (m + 1)).succAbove j.castSucc.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hna : (j.castSucc.castSucc : ℕ) + 2 ≤ (Fin.last (m + 1) : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_last]; have := j.isLt; omega
    rw [reducedBurauBilinearMatrix_apply_of_not_adjacent (m + 2) t (Or.inr hna), mul_zero, zero_mul]
  rw [hvanish, zero_add]
  have hlast_entry :
      reducedBurauBilinearMatrix (m + 2) t (Fin.last (m + 1)) (Fin.last (m + 1)) = t + 1 :=
    reducedBurauBilinearMatrix_apply_self _ _ _
  have hlast_sign : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hlast_sub :
      (reducedBurauBilinearMatrix (m + 2) t).submatrix
          (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
        reducedBurauBilinearMatrix (m + 1) t := by
    rw [Fin.succAbove_last]; exact submatrix_castSucc_reducedBurauBilinearMatrix (m + 1) t
  have hpen_entry :
      reducedBurauBilinearMatrix (m + 2) t (Fin.last (m + 1)) (Fin.last m).castSucc = -1 :=
    reducedBurauBilinearMatrix_apply_of_succ_rev _ _ (by simp [Fin.val_castSucc, Fin.val_last])
  have hpen_sign : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 :=
    (show Odd ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) by
      simp only [Fin.val_last, Fin.val_castSucc]; exact ⟨m, by omega⟩).neg_one_pow
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (reducedBurauBilinearMatrix (m + 2) t).submatrix
      (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove
  have hM_det : M.det = -t * (reducedBurauBilinearMatrix m t).det := by
    rw [Matrix.det_succ_column M (Fin.last m), Fin.sum_univ_castSucc]
    have hM_vanish :
        ∑ i : Fin m,
          (-1 : R) ^ ((i.castSucc : ℕ) + (Fin.last m : ℕ)) * M i.castSucc (Fin.last m) *
            (M.submatrix i.castSucc.succAbove (Fin.last m).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hMi : M i.castSucc (Fin.last m) = 0 := by
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_last]
        have hsucc : ((Fin.last m).castSucc.succAbove (Fin.last m) : ℕ) = m + 1 := by
          rw [Fin.succAbove_of_le_castSucc] <;> simp
        apply reducedBurauBilinearMatrix_apply_of_not_adjacent
        left; rw [hsucc, Fin.val_castSucc, Fin.val_castSucc]; have := i.isLt; omega
      rw [hMi, mul_zero, zero_mul]
    rw [hM_vanish, zero_add]
    have hM_last : M (Fin.last m) (Fin.last m) = -t := by
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_last]
      apply reducedBurauBilinearMatrix_apply_of_succ
      rw [Fin.succAbove_of_le_castSucc] <;> simp
    have hM_sign : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hM_sub : M.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        reducedBurauBilinearMatrix m t := by
      ext i j
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_last]
      have hj : (Fin.last m).castSucc.succAbove j.castSucc = j.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _
          (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact j.isLt)
      rw [hj, reducedBurauBilinearMatrix_apply, reducedBurauBilinearMatrix_apply]
      simp [Fin.castSucc_inj, Fin.val_castSucc]
    rw [hM_last, hM_sign, hM_sub, one_mul]
  change (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) *
      reducedBurauBilinearMatrix (m + 2) t (Fin.last (m + 1)) (Fin.last m).castSucc * M.det +
    (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) *
      reducedBurauBilinearMatrix (m + 2) t (Fin.last (m + 1)) (Fin.last (m + 1)) *
      ((reducedBurauBilinearMatrix (m + 2) t).submatrix
        (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det = _
  rw [hpen_sign, hpen_entry, hM_det, hlast_sign, hlast_entry, hlast_sub]; ring

/-- Closed-form geometric-sum determinant of `reducedBurauBilinearMatrix m t`:
`det Q_m(t) = ∑ k ∈ range (m + 1), t ^ k`. -/
theorem det_reducedBurauBilinearMatrix (m : ℕ) (t : R) :
    (reducedBurauBilinearMatrix m t).det = ∑ k ∈ Finset.range (m + 1), t ^ k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [Finset.sum_range_succ, add_comm]
    · rw [det_reducedBurauBilinearMatrix_succ_succ, ih (m + 1) (by omega), ih m (by omega),
        Finset.sum_range_succ (fun k ↦ t ^ k) (m + 2),
        Finset.sum_range_succ (fun k ↦ t ^ k) (m + 1)]; ring

/-- Closed-form determinant of Squier's matrix `J_m(s)` in factored geometric-sum form:
`det J_m(s) = s ^ (-m) * ∑ k ∈ range (m + 1), s ^ (2k)`. -/
theorem det_burauSquierMatrix (m : ℕ) (s : Rˣ) :
    (burauSquierMatrix m s).det =
      ((s⁻¹ : Rˣ) : R) ^ m * ∑ k ∈ Finset.range (m + 1), ((s ^ 2 : Rˣ) : R) ^ k := by
  rw [burauSquierMatrix_eq_smul_reducedBurauBilinearMatrix, Matrix.det_smul, Fintype.card_fin,
    det_reducedBurauBilinearMatrix]

/-- Symmetric Laurent/Chebyshev expansion of the determinant of Squier's matrix:
`det J_m(s) = ∑ k ∈ range (m + 1), s ^ (m - 2k)`. -/
theorem det_burauSquierMatrix_eq_sum_zpow (m : ℕ) (s : Rˣ) :
    (burauSquierMatrix m s).det =
      ∑ k ∈ Finset.range (m + 1), ((s ^ ((m : ℤ) - 2 * (k : ℤ)) : Rˣ) : R) := by
  rw [det_burauSquierMatrix, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : (m : ℤ) - 2 * (k : ℤ) = -(m : ℤ) + (2 : ℕ) * ((m + 1 - 1 - k : ℕ) : ℤ) := by omega
  rw [hexp, _root_.zpow_add, Units.val_mul]
  congr 1
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  · rw [← Nat.cast_mul, zpow_natCast, pow_mul, ← Units.val_pow_eq_pow_val]

/-- Squier's matrix `J_m(s)` is invertible in `Matrix (Fin m) (Fin m) R` if and only if the
`(m + 1)`-strand geometric sum `∑ k ∈ range (m + 1), s ^ (2k)` is a unit in `R`. -/
theorem isUnit_burauSquierMatrix_iff (m : ℕ) (s : Rˣ) :
    IsUnit (burauSquierMatrix m s) ↔
      IsUnit (∑ k ∈ Finset.range (m + 1), ((s ^ 2 : Rˣ) : R) ^ k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_burauSquierMatrix, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Units.isUnit s⁻¹).pow m, h⟩⟩

end StarFreeAndDeterminant

section StarRingIsometry

variable {R : Type*} [CommRing R] [StarRing R]

private theorem unit_star_eq_inv_of_mem_unitary {s : Rˣ} (hs : (s : R) ∈ unitary R) :
    star (s : R) = ((s⁻¹ : Rˣ) : R) := by
  have hmul : star (s : R) * (s : R) = 1 := (Unitary.mem_iff.mp hs).1
  calc
    star (s : R) = star (s : R) * ((s : R) * ((s⁻¹ : Rˣ) : R)) := by rw [Units.mul_inv, mul_one]
    _ = (star (s : R) * (s : R)) * ((s⁻¹ : Rˣ) : R) := by rw [mul_assoc]
    _ = ((s⁻¹ : Rˣ) : R) := by rw [hmul, one_mul]

/-- Over a commutative involutive ring `(R, star)`, Squier's matrix `J_m(s)` is Hermitian whenever
`s : Rˣ` satisfies `star (s : R) = s⁻¹`. -/
theorem isHermitian_burauSquierMatrix (m : ℕ) (s : Rˣ) (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) :
    (burauSquierMatrix m s).IsHermitian := by
  have hsinv : star ((s⁻¹ : Rˣ) : R) = (s : R) := by rw [← hs, star_star]
  ext i j; rw [Matrix.conjTranspose_apply]
  rcases fin_adjacent_or_not i j with rfl | h1 | h2 | hna
  · simp [hs, hsinv, add_comm]
  · rw [burauSquierMatrix_apply_of_succ_rev m s h1, burauSquierMatrix_apply_of_succ m s h1,
      star_neg, hsinv]
  · rw [burauSquierMatrix_apply_of_succ m s h2, burauSquierMatrix_apply_of_succ_rev m s h2,
      star_neg, hs]
  · rw [burauSquierMatrix_apply_of_not_adjacent m s hna.symm,
      burauSquierMatrix_apply_of_not_adjacent m s hna, star_zero]

/-- Variant of `isHermitian_burauSquierMatrix` phrased in terms of Mathlib's `unitary R`
submonoid. -/
theorem isHermitian_burauSquierMatrix_of_mem_unitary (m : ℕ) (s : Rˣ) (hs : (s : R) ∈ unitary R) :
    (burauSquierMatrix m s).IsHermitian :=
  isHermitian_burauSquierMatrix m s (unit_star_eq_inv_of_mem_unitary hs)

/-- Squier's unitary Hermitian isometry theorem: over a commutative involutive ring `(R, star)` at
any unit `s : Rˣ` satisfying `star (s : R) = s⁻¹`, the reduced Burau representation at `t = s²`
preserves `burauSquierMatrix m s` under conjugate transposition. -/
theorem conjTranspose_reducedBurauCol_mul_burauSquierMatrix_mul (m : ℕ) (s : Rˣ)
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᴴ *
        burauSquierMatrix (m + 1 - 1) s *
        (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      burauSquierMatrix (m + 1 - 1) s := by
  have hconj :
      (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᴴ =
        (reducedBurauCol (m + 1) (s ^ 2)⁻¹ b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ := by
    have hmap := map_coe_reducedBurauCol_of_eq (starRingEnd R) (m + 1)
      (t := s ^ 2) (t' := (s ^ 2)⁻¹) (by
        rw [Units.val_pow_eq_pow_val, map_pow, starRingEnd_apply, hs, ← Units.val_pow_eq_pow_val,
          inv_pow]) b
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, ← hmap, Matrix.map_apply,
      starRingEnd_apply]
  rw [hconj, burauSquierMatrix_eq_smul_reducedBurauBilinearMatrix, Matrix.mul_smul, Matrix.smul_mul,
    reducedBurauCol_inv_param_transpose_mul_bilinear_mul m (s ^ 2) b]

/-- Variant of `conjTranspose_reducedBurauCol_mul_burauSquierMatrix_mul` for
`(s : R) ∈ unitary R`. -/
theorem conjTranspose_reducedBurauCol_mul_burauSquierMatrix_mul_of_mem_unitary (m : ℕ) (s : Rˣ)
    (hs : (s : R) ∈ unitary R) (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᴴ *
        burauSquierMatrix (m + 1 - 1) s *
        (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      burauSquierMatrix (m + 1 - 1) s :=
  conjTranspose_reducedBurauCol_mul_burauSquierMatrix_mul m s (unit_star_eq_inv_of_mem_unitary hs) b

end StarRingIsometry

section DefinitenessWitnesses

/-- Over `ℝ` at `s = 1`, `J_2(1) = [[2, -1], [-1, 2]]` has determinant `3`. -/
theorem det_burauSquierMatrix_two_one_real : (burauSquierMatrix 2 (1 : ℝˣ)).det = 3 := by
  rw [Matrix.det_fin_two]; simp; norm_num

/-- Over `ℝ` at `s = 1`, Squier's matrix `J_2(1)` is strictly positive definite on `Fin 2 → ℝ`. -/
theorem posDef_burauSquierMatrix_two_one_real {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (burauSquierMatrix 2 (1 : ℝˣ) *ᵥ v) := by
  have hval : v ⬝ᵥ (burauSquierMatrix 2 (1 : ℝˣ) *ᵥ v) = (v 0 - v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h0; exact hv (funext fun i ↦ by fin_cases i; exacts [h0.1, h0.2])
  rcases hne with h0 | h1
  · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
  · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1; positivity

/-- Over `ℝ` at `s = -1`, `J_2(-1) = [[-2, 1], [1, -2]]` has determinant `3`. -/
theorem det_burauSquierMatrix_two_neg_one_real : (burauSquierMatrix 2 (-1 : ℝˣ)).det = 3 := by
  rw [Matrix.det_fin_two]; simp; norm_num

/-- Over `ℝ` at `s = -1`, Squier's matrix `J_2(-1)` is strictly negative definite on `Fin 2 → ℝ`. -/
theorem negDef_burauSquierMatrix_two_neg_one_real {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (burauSquierMatrix 2 (-1 : ℝˣ) *ᵥ v) < 0 := by
  have hneg : burauSquierMatrix 2 (-1 : ℝˣ) = -burauSquierMatrix 2 (1 : ℝˣ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hneg, Matrix.neg_mulVec, dotProduct_neg, Left.neg_neg_iff]
  exact posDef_burauSquierMatrix_two_one_real hv

/-- Over `ℂ` at the unitary parameter `s = i` (`s² = -1`), `J_1(i)` has determinant `0`. -/
theorem det_burauSquierMatrix_one_I_complex :
    (burauSquierMatrix 1 (Units.mk0 Complex.I Complex.I_ne_zero)).det = 0 := by
  rw [Matrix.det_unique]; simp

/-- Over `ℂ` at `s = i`, `J_1(i)` is degenerate (not invertible in `Matrix (Fin 1) (Fin 1) ℂ`). -/
theorem not_isUnit_burauSquierMatrix_one_I_complex :
    ¬ IsUnit (burauSquierMatrix 1 (Units.mk0 Complex.I Complex.I_ne_zero)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_burauSquierMatrix_one_I_complex]; exact not_isUnit_zero

/-- Over `ℂ` at `s = i`, `J_2(i) = [[0, -i], [i, 0]]` has determinant `-1`. -/
theorem det_burauSquierMatrix_two_I_complex :
    (burauSquierMatrix 2 (Units.mk0 Complex.I Complex.I_ne_zero)).det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- Over `ℂ` at `s = i`, `J_2(i)` is invertible in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_burauSquierMatrix_two_I_complex :
    IsUnit (burauSquierMatrix 2 (Units.mk0 Complex.I Complex.I_ne_zero)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_burauSquierMatrix_two_I_complex]; exact isUnit_one.neg

/-- Over `ℂ` at `s = i`, the non-degenerate Hermitian form `J_2(i)` is indefinite, attaining both
`2` and `-2` as Hermitian values `star v ⬝ᵥ (J_2(i) *ᵥ v)` on `Fin 2 → ℂ`. -/
theorem indefinite_burauSquierMatrix_two_I_complex :
    (∃ u : Fin 2 → ℂ,
      star u ⬝ᵥ (burauSquierMatrix 2 (Units.mk0 Complex.I Complex.I_ne_zero) *ᵥ u) = 2) ∧
    (∃ w : Fin 2 → ℂ,
      star w ⬝ᵥ (burauSquierMatrix 2 (Units.mk0 Complex.I Complex.I_ne_zero) *ᵥ w) = -2) := by
  refine ⟨⟨![1, Complex.I], ?_⟩, ⟨![1, -Complex.I], ?_⟩⟩
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num

end DefinitenessWitnesses

end TauCeti.KnotTheory
