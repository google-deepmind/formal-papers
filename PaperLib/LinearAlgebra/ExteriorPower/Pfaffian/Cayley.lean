module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
public import Mathlib.LinearAlgebra.SymplecticGroup

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Characteristic-Free Pfaffians: Symplectic Normal Forms, Cayley's Identity, and Char-2 Sharpness

Building on `PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence`, this module evaluates
the Pfaffian on standard symplectic matrices and proves Cayley's determinant-square identity and
odd-dimension alternating determinant vanishing over every commutative ring:

* **Standard symplectic matrices**: the block-sum symplectic matrix `Matrix.altSymplectic R m`
  with `Pf = 1` and `det = 1`, the split-block symplectic matrix `Matrix.splitSymplectic R m`
  with `Pf = (-1) ^ m.choose 2` and `det = 1`, and Mathlib's reindexed `Matrix.J (Fin m) R` with
  `Pf = (-1) ^ (m + m.choose 2)` (`Matrix.pfaffian_J_reindex`).
* **Cayley's determinant-square identity and odd-size vanishing**: over every commutative ring `R`,
  every alternating `2m × 2m` matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`) satisfies
  `A.pfaffian ^ 2 = A.det` (`Matrix.pfaffian_sq_eq_det`), proved via the universal alternating
  matrix over `ℤ[X_{i<j}]` and symplectic normal form over its fraction field; every alternating
  `(2m + 1) × (2m + 1)` matrix satisfies `A.det = 0` (`Matrix.det_eq_zero_of_isAlt_odd`).
* **Characteristic-`2` separation and sharpness**: explicit witnesses over `ZMod 2` separating
  `Matrix.pfaffian` from raw exterior powers `AlternatingMap.wedgePow` and showing that the
  zero-diagonal hypothesis `∀ i, A i i = 0` cannot be omitted in `Matrix.pfaffian_sq_eq_det`.

## Main declarations

* `Matrix.altSymplectic`, `Matrix.altSymplectic_def`, `Matrix.altSymplectic_zero`,
  `Matrix.transpose_altSymplectic`, `Matrix.altSymplectic_apply_self`,
  `Matrix.pfaffian_altSymplectic`, `Matrix.det_altSymplectic`: block-sum standard symplectic
  matrix `J_{2m}^{alt}` with `Pf = 1` and `det = 1`.
* `Matrix.splitSymplectic`, `Matrix.splitSymplectic_def`, `Matrix.transpose_splitSymplectic`,
  `Matrix.splitSymplectic_apply_self`, `Matrix.det_splitSymplectic`,
  `Matrix.pfaffian_splitSymplectic`, `Matrix.pfaffian_J_reindex`: split-block symplectic matrices
  `J_m` and reindexed `Matrix.J` with their Pfaffian sign formulas.
* `Matrix.pfaffian_sq_eq_det`, `Matrix.det_eq_zero_of_isAlt_odd`: Cayley's identity
  `A.pfaffian ^ 2 = A.det` for alternating `2m × 2m` matrices and odd-dimension alternating
  determinant vanishing over every commutative ring.
* `Matrix.pfaffian_splitSymplectic_two_zmod_two`,
  `Matrix.wedgePow_two_splitSymplectic_two_zmod_two`,
  `Matrix.exists_zmod_two_pfaffian_ne_zero_and_wedgePow_eq_zero`,
  `Matrix.exists_zmod_two_transpose_eq_neg_pfaffian_sq_ne_det`: characteristic-`2` separation and
  zero-diagonal sharpness witnesses.
-/

@[expose] public section

/-! ### 1. Standard Symplectic Matrices and Their Pfaffians -/

namespace Matrix

section SymplecticMatrices

/-- The block-sum standard symplectic matrix `J_{2m}^{alt} : Matrix (Fin (2 * m)) (Fin (2 * m)) R`,
defined recursively as the `m`-fold block direct sum of the `2 × 2` hyperbolic block
`Matrix.of ![![0, 1], ![-1, 0]]`. -/
def altSymplectic (R : Type*) [CommRing R] : (m : ℕ) → Matrix (Fin (2 * m)) (Fin (2 * m)) R
  | 0 => 0
  | m + 1 =>
    (blockDiagFin (Matrix.of ![![(0 : R), 1], ![-1, 0]]) (altSymplectic R m)).submatrix
      (finCongr (Nat.add_comm (2 * m) 2)) (finCongr (Nat.add_comm (2 * m) 2))

/-- Recursive unfolding of `Matrix.altSymplectic` at `m + 1`. -/
theorem altSymplectic_def (R : Type*) [CommRing R] (m : ℕ) :
    altSymplectic R (m + 1) =
      (blockDiagFin (Matrix.of ![![(0 : R), 1], ![-1, 0]]) (altSymplectic R m)).submatrix
        (finCongr (Nat.add_comm (2 * m) 2)) (finCongr (Nat.add_comm (2 * m) 2)) :=
  rfl

/-- In degree `m = 0`, the `0 × 0` block-sum symplectic matrix `Matrix.altSymplectic R 0` is `0`. -/
@[simp, grind =]
theorem altSymplectic_zero (R : Type*) [CommRing R] :
    altSymplectic R 0 = 0 :=
  rfl

/-- The block-sum standard symplectic matrix `Matrix.altSymplectic R m` is skew-symmetric:
`(altSymplectic R m)ᵀ = -altSymplectic R m`. -/
@[simp]
theorem transpose_altSymplectic (R : Type*) [CommRing R] :
    ∀ m : ℕ, (altSymplectic R m)ᵀ = -altSymplectic R m
  | 0 => by simp
  | m + 1 => by
    have h2 : (Matrix.of ![![(0 : R), 1], ![-1, 0]])ᵀ = -Matrix.of ![![(0 : R), 1], ![-1, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    ext i j
    simp only [altSymplectic_def, blockDiagFin_def, transpose_apply, submatrix_apply,
      Matrix.neg_apply]
    rcases finSumFinEquiv.symm (finCongr (Nat.add_comm (2 * m) 2) j) with a | a <;>
      rcases finSumFinEquiv.symm (finCongr (Nat.add_comm (2 * m) 2) i) with b | b
    · simp only [fromBlocks_apply₁₁]
      exact congrFun (congrFun h2 b) a
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂]
      exact congrFun (congrFun (transpose_altSymplectic R m) b) a

/-- Every diagonal entry of `Matrix.altSymplectic R m` vanishes in arbitrary characteristic. -/
@[simp]
theorem altSymplectic_apply_self (R : Type*) [CommRing R] :
    ∀ (m : ℕ) (i : Fin (2 * m)), altSymplectic R m i i = 0
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    rw [altSymplectic_def, submatrix_apply, blockDiagFin_def, submatrix_apply]
    rcases finSumFinEquiv.symm (finCongr (Nat.add_comm (2 * m) 2) i) with a | a
    · simp only [fromBlocks_apply₁₁]
      fin_cases a <;> rfl
    · simp only [fromBlocks_apply₂₂]
      exact altSymplectic_apply_self R m a

/-- **Pfaffian of the block-sum standard symplectic matrix.** For every commutative ring `R` and
`m : ℕ`, `(Matrix.altSymplectic R m).pfaffian = 1`. -/
@[simp, grind =]
theorem pfaffian_altSymplectic (R : Type*) [CommRing R] :
    ∀ m : ℕ, (altSymplectic R m).pfaffian = 1
  | 0 => pfaffian_zero_dim _
  | m + 1 => by
    have hcongr_deg {m₁ m₂ : ℕ} (h : m₁ = m₂) (A : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
        (A.submatrix (finCongr (congrArg (2 * ·) h))
          (finCongr (congrArg (2 * ·) h))).pfaffian = A.pfaffian := by
      subst h
      rfl
    have hcongr :
        (altSymplectic R (m + 1)).pfaffian =
          ((blockDiagFin (Matrix.of ![![(0 : R), 1], ![-1, 0]]) (altSymplectic R m)).submatrix
            (finCongr (Nat.mul_add 2 1 m)) (finCongr (Nat.mul_add 2 1 m))).pfaffian := by
      have hmat :
          altSymplectic R (m + 1) =
            ((blockDiagFin (Matrix.of ![![(0 : R), 1], ![-1, 0]]) (altSymplectic R m)).submatrix
              (finCongr (Nat.mul_add 2 1 m)) (finCongr (Nat.mul_add 2 1 m))).submatrix
              (finCongr (congrArg (2 * ·) (Nat.add_comm m 1)))
              (finCongr (congrArg (2 * ·) (Nat.add_comm m 1))) := by
        ext i j
        simp [altSymplectic_def]
      rw [hmat, hcongr_deg (Nat.add_comm m 1)]
    rw [hcongr, pfaffian_blockDiagFin (p := 1) (q := m), pfaffian_fin_two,
      pfaffian_altSymplectic R m]
    simp

/-- **Determinant of the block-sum standard symplectic matrix.** For every commutative ring `R` and
`m : ℕ`, `(Matrix.altSymplectic R m).det = 1`. -/
@[simp, grind =]
theorem det_altSymplectic (R : Type*) [CommRing R] :
    ∀ m : ℕ, (altSymplectic R m).det = 1
  | 0 => by simp
  | m + 1 => by
    rw [altSymplectic_def]
    change ((blockDiagFin (Matrix.of ![![(0 : R), 1], ![-1, 0]]) (altSymplectic R m)).reindex
      (finCongr (Nat.add_comm (2 * m) 2)).symm
      (finCongr (Nat.add_comm (2 * m) 2)).symm).det = 1
    rw [det_reindex_self, det_blockDiagFin, det_altSymplectic R m, mul_one, Matrix.det_fin_two]
    simp

/-- The split-block standard symplectic matrix
`J_m = fromBlocks 0 I_m (-I_m) 0 : Matrix (Fin (2 * m)) (Fin (2 * m)) R`, obtained by reindexing
`-Matrix.J (Fin m) R` along `finSumFinEquiv.trans (finCongr (two_mul m).symm)`. -/
def splitSymplectic (R : Type*) [CommRing R] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  (-Matrix.J (Fin m) R).submatrix
    (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm
    (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm

/-- Definitional unfolding of `Matrix.splitSymplectic` via `Matrix.J` and `finSumFinEquiv`. -/
theorem splitSymplectic_def (R : Type*) [CommRing R] (m : ℕ) :
    splitSymplectic R m =
      (-Matrix.J (Fin m) R).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm :=
  rfl

private theorem splitSymplectic_apply_val {R : Type*} [CommRing R] {m : ℕ}
    (i j : Fin (2 * m)) :
    splitSymplectic R m i j =
      if (i : ℕ) + m = (j : ℕ) then 1
      else if (j : ℕ) + m = (i : ℕ) then -1
      else 0 := by
  have hnegJ : -Matrix.J (Fin m) R = Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) 1 (-1) 0 := by
    simp [Matrix.J, Matrix.fromBlocks_neg]
  let e := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  change (-Matrix.J (Fin m) R) (e.symm (e x)) (e.symm (e y)) = _
  rw [hnegJ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · have h1 : ¬ ((e (.inl a) : ℕ) + m = (e (.inl b) : ℕ)) := by simp [e]; omega
    have h2 : ¬ ((e (.inl b) : ℕ) + m = (e (.inl a) : ℕ)) := by simp [e]; omega
    simp [h1, h2]
  · have h1 : (e (.inl a) : ℕ) + m = (e (.inr b) : ℕ) ↔ a = b := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.ext_iff]
      omega
    have h2 : ¬ ((e (.inr b) : ℕ) + m = (e (.inl a) : ℕ)) := by simp [e]; omega
    simp [Matrix.one_apply, h1, h2]
  · have h1 : ¬ ((e (.inr a) : ℕ) + m = (e (.inl b) : ℕ)) := by simp [e]; omega
    have h2 : (e (.inl b) : ℕ) + m = (e (.inr a) : ℕ) ↔ a = b := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.ext_iff]
      omega
    simp only [fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply, h1, ↓reduceIte, h2]
    split_ifs <;> simp
  · have h1 : ¬ ((e (.inr a) : ℕ) + m = (e (.inr b) : ℕ)) := by simp [e]; omega
    have h2 : ¬ ((e (.inr b) : ℕ) + m = (e (.inr a) : ℕ)) := by simp [e]; omega
    simp [h1, h2]

/-- The split-block standard symplectic matrix `Matrix.splitSymplectic R m` is skew-symmetric:
`(splitSymplectic R m)ᵀ = -splitSymplectic R m`. -/
@[simp]
theorem transpose_splitSymplectic (R : Type*) [CommRing R] (m : ℕ) :
    (splitSymplectic R m)ᵀ = -splitSymplectic R m := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, splitSymplectic_apply_val]
  by_cases h1 : (j : ℕ) + m = (i : ℕ)
  · by_cases h2 : (i : ℕ) + m = (j : ℕ)
    · have hm : m = 0 := by omega
      subst hm
      exact Fin.elim0 i
    · simp [h1, h2]
  · by_cases h2 : (i : ℕ) + m = (j : ℕ) <;> simp [h1, h2]

/-- Every diagonal entry of `Matrix.splitSymplectic R m` vanishes in arbitrary characteristic. -/
@[simp]
theorem splitSymplectic_apply_self (R : Type*) [CommRing R] (m : ℕ) (i : Fin (2 * m)) :
    splitSymplectic R m i i = 0 := by
  rw [splitSymplectic_apply_val]
  have hm : m ≠ 0 := by intro h; subst h; exact Fin.elim0 i
  simp [hm]

/-- **Determinant of the split-block standard symplectic matrix.** For every commutative ring `R`
and `m : ℕ`, `(Matrix.splitSymplectic R m).det = 1`. -/
@[simp, grind =]
theorem det_splitSymplectic (R : Type*) [CommRing R] (m : ℕ) :
    (splitSymplectic R m).det = 1 := by
  change ((-Matrix.J (Fin m) R).reindex
    (finSumFinEquiv.trans (finCongr (two_mul m).symm))
    (finSumFinEquiv.trans (finCongr (two_mul m).symm))).det = 1
  rw [det_reindex_self, ← neg_one_smul R (Matrix.J (Fin m) R), det_smul, Fintype.card_sum,
    Fintype.card_fin, ← two_mul, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul, Matrix.det_J]

private theorem splitSymplectic_submatrix {R : Type*} [CommRing R] (m : ℕ) :
    let j₀ : Fin (2 * m + 1) := ⟨m, by omega⟩
    (splitSymplectic R (m + 1)).submatrix (Fin.succ ∘ j₀.succAbove) (Fin.succ ∘ j₀.succAbove) =
      splitSymplectic R m := by
  intro j₀
  have hval (r : Fin (2 * m)) :
      ((Fin.succ (j₀.succAbove r) : Fin (2 * (m + 1))) : ℕ) =
        if (r : ℕ) < m then (r : ℕ) + 1 else (r : ℕ) + 2 := by
    by_cases hr : (r : ℕ) < m
    · have hlt : r.castSucc < j₀ := by rw [Fin.lt_def]; simpa [j₀] using hr
      simp [Fin.succAbove_of_castSucc_lt _ _ hlt, hr]
    · have hle : j₀ ≤ r.castSucc := by rw [Fin.le_def]; dsimp [j₀]; omega
      simp [Fin.succAbove_of_le_castSucc _ _ hle, hr]
  ext r s
  simp only [submatrix_apply, Function.comp_apply, splitSymplectic_apply_val, hval]
  have hr_lt := r.isLt
  have hs_lt := s.isLt
  by_cases hr : (r : ℕ) < m <;> by_cases hs : (s : ℕ) < m
  · simp only [hr, ↓reduceIte, hs]
    have h1 : ¬ ((r : ℕ) + 1 + (m + 1) = (s : ℕ) + 1) := by omega
    have h2 : ¬ ((s : ℕ) + 1 + (m + 1) = (r : ℕ) + 1) := by omega
    have h3 : ¬ ((r : ℕ) + m = (s : ℕ)) := by omega
    have h4 : ¬ ((s : ℕ) + m = (r : ℕ)) := by omega
    simp [h1, h2, h3, h4]
  · simp only [hr, ↓reduceIte, hs]
    have h1 : ((r : ℕ) + 1 + (m + 1) = (s : ℕ) + 2) ↔ ((r : ℕ) + m = (s : ℕ)) := by omega
    have h2 : ¬ ((s : ℕ) + 2 + (m + 1) = (r : ℕ) + 1) := by omega
    have h3 : ¬ ((s : ℕ) + m = (r : ℕ)) := by omega
    simp [h1, h2, h3]
  · simp only [hr, ↓reduceIte, hs]
    have h1 : ¬ ((r : ℕ) + 2 + (m + 1) = (s : ℕ) + 1) := by omega
    have h2 : ((s : ℕ) + 1 + (m + 1) = (r : ℕ) + 2) ↔ ((s : ℕ) + m = (r : ℕ)) := by omega
    have h3 : ¬ ((r : ℕ) + m = (s : ℕ)) := by omega
    simp [h1, h2, h3]
  · simp only [hr, ↓reduceIte, hs]
    have h1 : ¬ ((r : ℕ) + 2 + (m + 1) = (s : ℕ) + 2) := by omega
    have h2 : ¬ ((s : ℕ) + 2 + (m + 1) = (r : ℕ) + 2) := by omega
    have h3 : ¬ ((r : ℕ) + m = (s : ℕ)) := by omega
    have h4 : ¬ ((s : ℕ) + m = (r : ℕ)) := by omega
    simp [h1, h2, h3, h4]

/-- **Pfaffian of the split-block standard symplectic matrix `J_m`.** For every commutative ring `R`
and `m : ℕ`, `(Matrix.splitSymplectic R m).pfaffian = (-1 : R) ^ m.choose 2`. -/
@[simp, grind =]
theorem pfaffian_splitSymplectic (R : Type*) [CommRing R] :
    ∀ m : ℕ, (splitSymplectic R m).pfaffian = (-1 : R) ^ m.choose 2
  | 0 => by simp
  | m + 1 => by
    rw [pfaffian_succ]
    let j₀ : Fin (2 * m + 1) := ⟨m, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have h0 : splitSymplectic R (m + 1) 0 j₀.succ = 1 := by
        rw [splitSymplectic_apply_val]
        simp [j₀]
      have hchoose : (m + 1).choose 2 = m + m.choose 2 := by
        simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ m 1
      rw [h0, mul_one, splitSymplectic_submatrix m, pfaffian_splitSymplectic R m, hchoose, pow_add]
    · intro j _ hj
      have h0 : splitSymplectic R (m + 1) 0 j.succ = 0 := by
        rw [splitSymplectic_apply_val]
        have h1 : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [h1]
      rw [h0, mul_zero, zero_mul]
    · simp

/-- **Pfaffian of Mathlib's `Matrix.J (Fin m) R` reindexed to `Fin (2 * m)`.** Because `Matrix.J`
places `-I_m` in the upper-right block (`Matrix.J = -splitSymplectic`), scalar homogeneity gives
`Pf(J) = (-1)^m * (-1)^(m.choose 2) = (-1)^(m + m.choose 2)`. -/
theorem pfaffian_J_reindex (R : Type*) [CommRing R] (m : ℕ) :
    ((Matrix.J (Fin m) R).submatrix
      (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm
      (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm).pfaffian =
      (-1 : R) ^ (m + m.choose 2) := by
  have hneg :
      (Matrix.J (Fin m) R).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul m).symm)).symm =
      (-1 : R) • splitSymplectic R m := by
    ext i j
    simp [splitSymplectic_def]
  rw [hneg, pfaffian_smul, pfaffian_splitSymplectic, pow_add]

end SymplecticMatrices

/-! ### 2. Cayley's Determinant-Square Identity, Odd Vanishing, and Characteristic-2 Separation -/

section CayleyAndCharTwo

private theorem pfaffian_sq_eq_det_field {K : Type*} [Field K] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : Mᵀ = -M) (hd : ∀ i, M i i = 0)
    (hdet : M.det ≠ 0) :
    M.pfaffian ^ 2 = M.det := by
  have halt : LinearMap.BilinForm.IsAlt (Matrix.toBilin' M) := isAlt_toBilin'_of_isAlt hM hd
  obtain ⟨k, b, hb⟩ := halt.exists_basis_toMatrix_eq_J
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet)
  have hcard : 2 * k = 2 * m := by
    have h1 := Fintype.card_congr (b.indexEquiv (Pi.basisFun K (Fin (2 * m))))
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using h1
  have hkm : k = m := by omega
  subst hkm
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (two_mul k).symm)
  let c : Module.Basis (Fin (2 * k)) K (Fin (2 * k) → K) := b.reindex e
  let J_re : Matrix (Fin (2 * k)) (Fin (2 * k)) K := (Matrix.J (Fin k) K).submatrix e.symm e.symm
  have hc_mat : LinearMap.BilinForm.toMatrix c (Matrix.toBilin' M) = J_re := by
    ext i j
    simp [c, J_re, LinearMap.BilinForm.toMatrix_apply, ← hb]
  let P : Matrix (Fin (2 * k)) (Fin (2 * k)) K := c.toMatrix (Pi.basisFun K (Fin (2 * k)))
  have hM_cong : M = Pᵀ * J_re * P := by
    have hmul := LinearMap.BilinForm.toMatrix_comp c (Pi.basisFun K (Fin (2 * k)))
      (Matrix.toBilin' M) LinearMap.id LinearMap.id
    rw [LinearMap.BilinForm.comp_id_id, LinearMap.toMatrix_id_eq_basis_toMatrix, hc_mat,
      LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at hmul
    exact hmul
  have hneg : J_re = (-1 : K) • splitSymplectic K k := by
    ext r s
    simp [J_re, e, splitSymplectic_def]
  have hJ_tr : J_reᵀ = -J_re := by
    rw [hneg, transpose_smul, transpose_splitSymplectic, smul_neg]
  have hJ_diag : ∀ i, J_re i i = 0 := by
    intro i
    rw [hneg]
    simp
  have hJ_det : J_re.det = 1 := by
    change ((Matrix.J (Fin k) K).reindex e e).det = 1
    rw [det_reindex_self, Matrix.det_J]
  have hJ_pf_sq : J_re.pfaffian ^ 2 = 1 := by
    rw [hneg, pfaffian_smul, pfaffian_splitSymplectic, ← pow_add, ← pow_mul, mul_comm, pow_mul,
      neg_one_sq, one_pow]
  conv_lhs => rw [hM_cong]
  conv_rhs => rw [hM_cong]
  rw [pfaffian_transpose_mul_mul hJ_tr hJ_diag P, mul_pow, hJ_pf_sq, mul_one,
    det_mul, det_mul, det_transpose, hJ_det, mul_one, sq]

private theorem map_ofStrictUpper_eval₂Hom {n : ℕ} {S : Type*} [CommRing S]
    (f : ℤ →+* S) (B : Matrix (Fin n) (Fin n) S) (hB : Bᵀ = -B) (hd : ∀ i, B i i = 0) :
    (ofStrictUpper
      (MvPolynomial.X : {p : Fin n × Fin n // p.1 < p.2} →
        MvPolynomial {p : Fin n × Fin n // p.1 < p.2} ℤ)).map
      (MvPolynomial.eval₂Hom f (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ B p.val.1 p.val.2)) =
          B := by
  have htr :
      (ofStrictUpper
        (MvPolynomial.X : {p : Fin n × Fin n // p.1 < p.2} →
          MvPolynomial {p : Fin n × Fin n // p.1 < p.2} ℤ))ᵀ =
        -ofStrictUpper MvPolynomial.X :=
    transpose_ofStrictUpper MvPolynomial.X
  refine ext_of_lt_of_transpose_eq_neg
    (transpose_map_of_transpose_eq_neg _ htr) hB
    (fun i ↦ by rw [Matrix.map_apply, ofStrictUpper_apply_diag, map_zero]) hd fun i j hij ↦ ?_
  rw [Matrix.map_apply]
  have hlt :
      ofStrictUpper
        (MvPolynomial.X : {p : Fin n × Fin n // p.1 < p.2} →
          MvPolynomial {p : Fin n × Fin n // p.1 < p.2} ℤ) i j =
        MvPolynomial.X ⟨(i, j), hij⟩ :=
    ofStrictUpper_apply_of_lt MvPolynomial.X ⟨(i, j), hij⟩
  rw [hlt]
  exact MvPolynomial.eval₂Hom_X' f (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ B p.val.1 p.val.2)
    ⟨(i, j), hij⟩

/-- **Cayley's determinant-square identity.** Over *every* commutative ring `R`, for every `m : ℕ`
and every alternating `2m × 2m` matrix `A` (`Aᵀ = -A` and `∀ i, A i i = 0`),
`A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq_eq_det {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  set U : Matrix (Fin (2 * m)) (Fin (2 * m))
      (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ) :=
    ofStrictUpper MvPolynomial.X
  have hU_tr : Uᵀ = -U := transpose_ofStrictUpper MvPolynomial.X
  have hU_diag : ∀ i, U i i = 0 := ofStrictUpper_apply_diag MvPolynomial.X
  have hU_det_ne : U.det ≠ 0 := by
    intro h0
    set ψ : MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ →+* ℤ :=
      MvPolynomial.eval₂Hom (RingHom.id ℤ)
        (fun p : {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ↦ altSymplectic ℤ m p.val.1 p.val.2)
    have hU_psi : U.map ψ = altSymplectic ℤ m :=
      map_ofStrictUpper_eval₂Hom (RingHom.id ℤ) (altSymplectic ℤ m)
        (transpose_altSymplectic ℤ m) (altSymplectic_apply_self ℤ m)
    have hdet1 : ψ U.det = 1 := by
      rw [ψ.map_det, RingHom.mapMatrix_apply, hU_psi, det_altSymplectic]
    rw [h0, map_zero] at hdet1
    exact zero_ne_one hdet1
  set ι : MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ →+*
      FractionRing (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ) :=
    algebraMap (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ)
      (FractionRing (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ))
  have hinj : Function.Injective ι :=
    IsFractionRing.injective (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ)
      (FractionRing (MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ))
  have hUF_tr : (U.map ι)ᵀ = -(U.map ι) := transpose_map_of_transpose_eq_neg ι hU_tr
  have hUF_diag : ∀ i, (U.map ι) i i = 0 := fun i ↦ by rw [Matrix.map_apply, hU_diag, map_zero]
  have hUF_det_ne : (U.map ι).det ≠ 0 := by
    have hdet_map : ι U.det = (U.map ι).det := by
      rw [ι.map_det, RingHom.mapMatrix_apply]
    rw [← hdet_map]
    exact fun h ↦ hU_det_ne (hinj (h.trans (map_zero ι).symm))
  have hUF_eq : (U.map ι).pfaffian ^ 2 = (U.map ι).det :=
    pfaffian_sq_eq_det_field hUF_tr hUF_diag hUF_det_ne
  have hU_eq : U.pfaffian ^ 2 = U.det := by
    apply hinj
    rw [map_pow, ι.map_pfaffian, ι.map_det, RingHom.mapMatrix_apply]
    exact hUF_eq
  set φ : MvPolynomial {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun p : {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ↦ A p.val.1 p.val.2)
  have hU_phi : U.map φ = A :=
    map_ofStrictUpper_eval₂Hom (Int.castRingHom R) A hA hd
  have hphi_eq := congrArg φ hU_eq
  rwa [map_pow, φ.map_pfaffian, φ.map_det, RingHom.mapMatrix_apply, hU_phi] at hphi_eq

/-- **Odd-size alternating determinant vanishing.** Over *every* commutative ring `R` (including
characteristic `2`), every `(2m + 1) × (2m + 1)` alternating matrix `A` (`Aᵀ = -A` and
`∀ i, A i i = 0`) satisfies `A.det = 0`. -/
theorem det_eq_zero_of_isAlt_odd {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R} (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.det = 0 := by
  set U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) :=
    ofStrictUpper MvPolynomial.X
  have hU_tr : Uᵀ = -U := transpose_ofStrictUpper MvPolynomial.X
  have hdet_neg : U.det = -U.det := by
    calc U.det = Uᵀ.det := (det_transpose U).symm
      _ = (-U).det := by rw [hU_tr]
      _ = ((-1 : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) • U).det :=
        by rw [neg_one_smul]
      _ = (-1 : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) ^
            (2 * m + 1) * U.det := by
        rw [det_smul, Fintype.card_fin]
      _ = -U.det := by rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  have h2_ne : (2 : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) ≠ 0 := by
    intro h2
    have h2z := congrArg
      (MvPolynomial.constantCoeff (R := ℤ)
        (σ := {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2})) h2
    rw [map_ofNat, map_zero] at h2z
    omega
  have hU_det : U.det = 0 := by
    have h2 :
        (2 : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) * U.det = 0 := by
      calc (2 : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ) * U.det
          = U.det + U.det := two_mul U.det
        _ = 0 := add_eq_zero_iff_eq_neg.mpr hdet_neg
    exact (mul_eq_zero.mp h2).resolve_left h2_ne
  set φ : MvPolynomial {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun p : {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2} ↦ A p.val.1 p.val.2)
  have hmap : U.map φ = A :=
    map_ofStrictUpper_eval₂Hom (Int.castRingHom R) A hA hd
  have hdet_map : φ U.det = A.det := by
    rw [φ.map_det, RingHom.mapMatrix_apply, hmap]
  rw [← hdet_map, hU_det, map_zero]

/-- Over `ZMod 2` in dimension `4`, the split-block symplectic matrix `splitSymplectic (ZMod 2) 2`
has Pfaffian `-1 = 1 ≠ 0`. -/
theorem pfaffian_splitSymplectic_two_zmod_two :
    (splitSymplectic (ZMod 2) 2).pfaffian = 1 := by
  rw [pfaffian_splitSymplectic]
  decide

/-- Over `ZMod 2` in dimension `4`, the raw `2`-fold exterior square `wedgePow ω 2` of the
alternating `2`-form of `splitSymplectic (ZMod 2) 2` vanishes identically. -/
theorem wedgePow_two_splitSymplectic_two_zmod_two :
    AlternatingMap.wedgePow
      (splitSymplectic (ZMod 2) 2).isAlt_upperAltBilinForm.toAlternatingMap 2 = 0 := by
  rw [AlternatingMap.wedgePow_two_eq_factorial_smul_dividedPow, Nat.factorial_two, two_smul]
  ext v
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  exact hz _

/-- **Characteristic-`2` separation between `Matrix.pfaffian` and raw exterior powers.** Over
`ZMod 2` in dimension `4`, there exists an alternating matrix `J` with `J.pfaffian = 1 ≠ 0` and
`J.det = 1`, whereas the raw exterior square `wedgePow ω_J 2` vanishes identically. -/
theorem exists_zmod_two_pfaffian_ne_zero_and_wedgePow_eq_zero :
    ∃ J : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2),
      Jᵀ = -J ∧ (∀ i, J i i = 0) ∧ J.pfaffian = 1 ∧ J.pfaffian ≠ 0 ∧ J.det = 1 ∧
        AlternatingMap.wedgePow J.isAlt_upperAltBilinForm.toAlternatingMap 2 = 0 :=
  ⟨splitSymplectic (ZMod 2) 2, transpose_splitSymplectic (ZMod 2) 2,
    splitSymplectic_apply_self (ZMod 2) 2, pfaffian_splitSymplectic_two_zmod_two,
    by rw [pfaffian_splitSymplectic_two_zmod_two]; exact one_ne_zero,
    det_splitSymplectic (ZMod 2) 2, wedgePow_two_splitSymplectic_two_zmod_two⟩

/-- **Sharpness of the zero-diagonal hypothesis in Cayley's identity.** Over `ZMod 2` in dimension
`4`, the identity matrix `1` satisfies `1ᵀ = -1` and `det 1 = 1`, while `pfaffian 1 = 0`, so
`pfaffian ^ 2 ≠ det` when `∀ i, A i i = 0` is omitted in characteristic `2`. -/
theorem exists_zmod_two_transpose_eq_neg_pfaffian_sq_ne_det :
    ∃ I : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2),
      Iᵀ = -I ∧ I.det = 1 ∧ I.pfaffian = 0 ∧ I.pfaffian ^ 2 ≠ I.det := by
  refine ⟨1, ?_, det_one, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  · rw [pfaffian_fin_four]
    decide
  · rw [det_one, pfaffian_fin_four]
    decide

end CayleyAndCharTwo

end Matrix
