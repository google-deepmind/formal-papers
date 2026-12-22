/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockCirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anti-Circulant Matrices, Row-Circulant Duality, and Two-Block Constant-Coupling Spectra

Algebraic and spectral theory of anti-circulant (Hankel-circulant) matrices `Matrix.antiCirculant`,
their duality via `Matrix.negPerm` with `Matrix.rowCirculant`, generalized Fourier eigenpairs and
explicit inversion over fields with a primitive `n`-th root of unity, and the full eigensystem,
eigenbasis, and determinant factorization of two-block constant-coupled matrices
`Matrix.twoBlockConst`.

## Main declarations

1. `Matrix.negPerm`, `Matrix.negPerm_mul_self`, `Matrix.det_negPerm`: negation permutation matrix
   and its determinant `(-1) ^ ((n - 1) / 2)`.
2. `Matrix.antiCirculant`, `Matrix.antiCirculant_isSymm`,
   `Matrix.antiCirculant_eq_negPerm_mul_rowCirculant`, `Matrix.det_antiCirculant`,
   `Matrix.antiCirculant_mul_antiCirculant_rev`, `Matrix.inv_antiCirculant_of_rowCirculant_mul`:
   anti-circulant duality and inversion.
3. `Matrix.eigenvec`, `Matrix.eigenval`, `Matrix.rowCirculant_mulVec_eigenvec`,
   `Matrix.linearIndependent_eigenvec`, `Matrix.rowCirculant_inv_of_eigenval_ne_zero`,
   `Matrix.antiCirculant_mul_antiCirculant_inv_eq_one`: Fourier eigensystem and explicit inverse.
4. `Matrix.twoBlockConst`, `Matrix.twoBlockEigenvec`, `Matrix.twoBlockEigenval`,
   `Matrix.twoBlockEigenbasis`, `Matrix.det_twoBlockConst`, `Matrix.det_twoBlockConst_rowCirculant`,
   `Matrix.det_twoBlockConst_antiCirculant`: two-block spectrum, eigenbasis, and determinant.
5. `Matrix.antiCirculant_fin3_det_witness`, `Matrix.antiCirculant_fin2_rat_inv_witness`,
   `Matrix.antiCirculant_fin3_rat_inv_witness`,
   `Matrix.antiCirculant_fin3_zmod7_spectral_inv_witness`, `Matrix.twoBlockConst_fin2_rat_witness`.

## References

* Elvira Lupoian, *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*,
  arXiv:2502.04084 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Matrix

/-! ### 1. The negation permutation matrix on `Fin n` -/

section NegPerm

/-- The `n × n` negation permutation matrix on `Fin n`, with `(i, j)` entry `1` if `j = -i` and
`0` otherwise. -/
@[expose] def negPerm (n : ℕ) {R : Type*} [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = -i then 1 else 0

theorem negPerm_def (n : ℕ) {R : Type*} [Zero R] [One R] :
    negPerm n (R := R) = Matrix.of fun i j ↦ if j = -i then 1 else 0 := rfl

@[simp, grind =]
theorem negPerm_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    negPerm n (R := R) i j = if j = -i then 1 else 0 := rfl

@[simp, grind =]
theorem negPerm_transpose (n : ℕ) {R : Type*} [Zero R] [One R] :
    (negPerm n (R := R))ᵀ = negPerm n := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j
    have h : (i = -j) ↔ (j = -i) := by rw [← neg_inj, neg_neg, eq_comm]
    simp only [transpose_apply, negPerm_apply, h]

/-- `Matrix.negPerm n` is symmetric over any type with `0` and `1`. -/
theorem negPerm_isSymm (n : ℕ) {R : Type*} [Zero R] [One R] : (negPerm n (R := R)).IsSymm :=
  negPerm_transpose n

/-- On `Fin 2`, `Matrix.negPerm 2` equals the identity matrix. -/
@[simp]
theorem negPerm_two {R : Type*} [Zero R] [One R] : negPerm 2 (R := R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [show -(0 : Fin 2) = 0 by decide, show -(1 : Fin 2) = 1 by decide]

/-- Left multiplication of a vector by `Matrix.negPerm n` negates its `Fin n` index. -/
theorem negPerm_mulVec {n : ℕ} {R : Type*} [Semiring R] (v : Fin n → R) :
    (negPerm n (R := R)) *ᵥ v = fun i ↦ v (-i) := by
  ext i; have : NeZero n := i.neZero
  simp only [mulVec, dotProduct, negPerm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (-i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Left multiplication by `Matrix.negPerm n` negates row indices. -/
theorem negPerm_mul_apply {n : ℕ} {m R : Type*} [Semiring R]
    (A : Matrix (Fin n) m R) (i : Fin n) (j : m) :
    ((negPerm n (R := R)) * A) i j = A (-i) j := by
  have : NeZero n := i.neZero
  simp only [Matrix.mul_apply, negPerm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (-i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Right multiplication by `Matrix.negPerm n` negates column indices. -/
theorem mul_negPerm_apply {m : Type*} {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix m (Fin n) R) (i : m) (j : Fin n) :
    (A * (negPerm n (R := R))) i j = A i (-j) := by
  have : NeZero n := j.neZero
  simp only [Matrix.mul_apply, negPerm_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro k _ hk; simp [show j ≠ -k from fun h ↦ hk (by rw [h, neg_neg])]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `Matrix.negPerm n` is an involution under matrix multiplication. -/
@[simp]
theorem negPerm_mul_self (n : ℕ) {R : Type*} [Semiring R] :
    (negPerm n (R := R)) * negPerm n = 1 := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j
    rw [negPerm_mul_apply, negPerm_apply, neg_neg, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

/-- `Matrix.negPerm n` is a unit over any semiring. -/
theorem isUnit_negPerm (n : ℕ) {R : Type*} [Semiring R] : IsUnit (negPerm n (R := R)) :=
  ⟨⟨negPerm n, negPerm n, negPerm_mul_self n, negPerm_mul_self n⟩, rfl⟩

/-- Over any commutative ring, `(negPerm n)⁻¹ = negPerm n`. -/
@[simp]
theorem inv_negPerm (n : ℕ) {R : Type*} [CommRing R] : (negPerm n (R := R))⁻¹ = negPerm n :=
  Matrix.inv_eq_right_inv (negPerm_mul_self n)

private def negPermBlockEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin 2 ≃ Fin (m + 3) where
  toFun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨k + 1, _⟩ => ⟨k + 2, by omega⟩
    | Sum.inr ⟨0, _⟩ => ⟨1, by omega⟩
    | Sum.inr ⟨_ + 1, _⟩ => ⟨m + 2, by omega⟩
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inr 0
    | ⟨k + 2, hk⟩ => if h : k = m then Sum.inr 1 else Sum.inl ⟨k + 1, by omega⟩
  left_inv z := by
    rcases z with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases i with _ | k
      · rfl
      · dsimp only; split_ifs with h
        · omega
        · rfl
    · rcases j with _ | j
      · rfl
      · obtain rfl : j = 0 := by omega
        dsimp only; split_ifs with h
        · rfl
        · exact absurd rfl h
  right_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with _ | _ | k
    · rfl
    · rfl
    · dsimp only
      split_ifs with h
      · subst h; rfl
      · rfl

private lemma neg_negPermBlockEquiv (m : ℕ) (z : Fin (m + 1) ⊕ Fin 2) :
    -(negPermBlockEquiv m z) =
      negPermBlockEquiv m (Sum.map Neg.neg (Equiv.swap 0 1) z) := by
  rcases z with ⟨i, hi⟩ | ⟨j, hj⟩
  · rcases i with _ | k
    · change -(0 : Fin (m + 3)) = negPermBlockEquiv m (Sum.inl (-(0 : Fin (m + 1))))
      rw [neg_zero]; simp only [neg_zero]; rfl
    · have hnv : ((-⟨k + 1, hi⟩ : Fin (m + 1)) : ℕ) = m - k := by
        rw [Fin.val_neg']
        change (m + 1 - (k + 1)) % (m + 1) = m - k
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hsucc : (-⟨k + 1, hi⟩ : Fin (m + 1)) = ⟨(m - k - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change -(⟨k + 2, by omega⟩ : Fin (m + 3)) = negPermBlockEquiv m (Sum.inl (-⟨k + 1, hi⟩))
      rw [hsucc]
      apply Fin.ext
      change (-⟨k + 2, by omega⟩ : Fin (m + 3)).val = (m - k - 1) + 2
      rw [Fin.val_neg']
      change (m + 3 - (k + 2)) % (m + 3) = (m - k - 1) + 2
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rcases j with _ | j
    · have hs : (Equiv.swap (0 : Fin 2) 1) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
      change -(⟨1, by omega⟩ : Fin (m + 3)) =
        negPermBlockEquiv m (Sum.inr (Equiv.swap 0 1 ⟨0, by decide⟩))
      rw [hs]; apply Fin.ext
      change (-⟨1, by omega⟩ : Fin (m + 3)).val = m + 2
      rw [Fin.val_neg']
      change (m + 3 - 1) % (m + 3) = m + 2
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · obtain rfl : j = 0 := by omega
      have hs : (Equiv.swap (0 : Fin 2) 1) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
      change -(⟨m + 2, by omega⟩ : Fin (m + 3)) =
        negPermBlockEquiv m (Sum.inr (Equiv.swap 0 1 ⟨1, by decide⟩))
      rw [hs]; apply Fin.ext
      change (-⟨m + 2, by omega⟩ : Fin (m + 3)).val = 1
      rw [Fin.val_neg']
      change (m + 3 - (m + 2)) % (m + 3) = 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma submatrix_negPerm_succ_three {R : Type*} [Zero R] [One R] (m : ℕ) :
    (negPerm (m + 3) (R := R)).submatrix (negPermBlockEquiv m) (negPermBlockEquiv m) =
      Matrix.fromBlocks (negPerm (m + 1)) 0 0
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1) := by
  ext z₁ z₂
  rw [Matrix.submatrix_apply, negPerm_apply, neg_negPermBlockEquiv]
  have hiff : negPermBlockEquiv m z₂ =
      negPermBlockEquiv m (Sum.map Neg.neg (Equiv.swap 0 1) z₁) ↔
      z₂ = Sum.map Neg.neg (Equiv.swap 0 1) z₁ :=
    (negPermBlockEquiv m).apply_eq_iff_eq
  rw [if_congr hiff rfl rfl]
  rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
  · simp [negPerm_apply]
  · simp
  · simp
  · fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- **Determinant of the negation permutation matrix**: over any commutative ring `R`,
`(negPerm n (R := R)).det = (-1) ^ ((n - 1) / 2)`. -/
theorem det_negPerm (n : ℕ) {R : Type*} [CommRing R] :
    (negPerm n (R := R)).det = (-1 : R) ^ ((n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · simp [Matrix.det_isEmpty]
    · simp
    · rw [negPerm_two, Matrix.det_one]; norm_num
    · have hdet : (negPerm (m + 3) (R := R)).det =
          (negPerm (m + 1) (R := R)).det *
            (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1).det := by
        rw [← Matrix.det_submatrix_equiv_self (negPermBlockEquiv m),
          submatrix_negPerm_succ_three, Matrix.det_fromBlocks_zero₁₂]
      have hB : (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1).det = -1 := by
        rw [Matrix.det_fin_two]; simp
      have hdiv : ((m + 3) - 1) / 2 = ((m + 1) - 1) / 2 + 1 := by omega
      rw [hdet, ih (m + 1) (by omega), hB, hdiv, pow_succ]

end NegPerm

/-! ### 2. Anti-circulant matrices and row-circulant duality -/

section AntiCirculant

/-- The `n × n` anti-circulant (Hankel-circulant) matrix generated by `c : Fin n → R`, whose
`(i, j)` entry is `c (i + j)`. -/
@[expose] def antiCirculant {n : ℕ} {R : Type*} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ c (i + j)

theorem antiCirculant_def {n : ℕ} {R : Type*} (c : Fin n → R) :
    antiCirculant c = Matrix.of fun i j ↦ c (i + j) := rfl

@[simp, grind =]
theorem antiCirculant_apply {n : ℕ} {R : Type*} (c : Fin n → R) (i j : Fin n) :
    antiCirculant c i j = c (i + j) := rfl

@[grind =]
theorem antiCirculant_row_zero {n : ℕ} [NeZero n] {R : Type*} (c : Fin n → R) (j : Fin n) :
    antiCirculant c 0 j = c j := by simp

@[simp, grind =]
theorem transpose_antiCirculant {n : ℕ} {R : Type*} (c : Fin n → R) :
    (antiCirculant c)ᵀ = antiCirculant c := by ext i j; simp [add_comm]

/-- Every anti-circulant matrix is symmetric. -/
theorem antiCirculant_isSymm {n : ℕ} {R : Type*} (c : Fin n → R) : (antiCirculant c).IsSymm :=
  transpose_antiCirculant c

theorem antiCirculant_injective {n : ℕ} {R : Type*} :
    Function.Injective (antiCirculant : (Fin n → R) → Matrix (Fin n) (Fin n) R) := by
  intro c d h; cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => ext j; simpa [antiCirculant_apply] using congrFun (congrFun h 0) j

@[simp]
theorem antiCirculant_inj {n : ℕ} {R : Type*} {c d : Fin n → R} :
    antiCirculant c = antiCirculant d ↔ c = d := antiCirculant_injective.eq_iff

@[simp, grind =]
theorem antiCirculant_zero {n : ℕ} {R : Type*} [Zero R] : antiCirculant (0 : Fin n → R) = 0 :=
  ext fun _ _ ↦ rfl

theorem antiCirculant_add {n : ℕ} {R : Type*} [Add R] (c d : Fin n → R) :
    antiCirculant (c + d) = antiCirculant c + antiCirculant d := ext fun _ _ ↦ rfl

theorem antiCirculant_sub {n : ℕ} {R : Type*} [Sub R] (c d : Fin n → R) :
    antiCirculant (c - d) = antiCirculant c - antiCirculant d := ext fun _ _ ↦ rfl

theorem antiCirculant_neg {n : ℕ} {R : Type*} [Neg R] (c : Fin n → R) :
    antiCirculant (-c) = -antiCirculant c := ext fun _ _ ↦ rfl

theorem antiCirculant_smul {n : ℕ} {S R : Type*} [SMul S R] (s : S) (c : Fin n → R) :
    antiCirculant (s • c) = s • antiCirculant c := ext fun _ _ ↦ rfl

theorem map_antiCirculant {n : ℕ} {R S : Type*} (c : Fin n → R) (f : R → S) :
    (antiCirculant c).map f = antiCirculant (fun k ↦ f (c k)) := ext fun _ _ ↦ rfl

/-- Fundamental duality `antiCirculant c = negPerm n * rowCirculant c`. -/
theorem antiCirculant_eq_negPerm_mul_rowCirculant {n : ℕ} {R : Type*} [Semiring R]
    (c : Fin n → R) : antiCirculant c = (negPerm n (R := R)) * rowCirculant c := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j
    rw [negPerm_mul_apply, antiCirculant_apply, rowCirculant_apply, sub_neg_eq_add, add_comm]

/-- Dual relation `negPerm n * antiCirculant c = rowCirculant c`. -/
theorem negPerm_mul_antiCirculant {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) :
    (negPerm n (R := R)) * antiCirculant c = rowCirculant c := by
  rw [antiCirculant_eq_negPerm_mul_rowCirculant, ← Matrix.mul_assoc, negPerm_mul_self,
    Matrix.one_mul]

/-- Reversed-generator anti-circulant equals `rowCirculant b * negPerm n`. -/
theorem antiCirculant_rev_eq_rowCirculant_mul_negPerm {n : ℕ} {R : Type*} [Semiring R]
    (b : Fin n → R) : antiCirculant (fun i ↦ b (-i)) = rowCirculant b * (negPerm n (R := R)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j; rw [mul_negPerm_apply, antiCirculant_apply, rowCirculant_apply]; congr 1; abel

/-- Right-multiplying `antiCirculant c` by `negPerm n` produces `Matrix.circulant c`. -/
theorem antiCirculant_mul_negPerm {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) :
    antiCirculant c * (negPerm n (R := R)) = Matrix.circulant c := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j; rw [mul_negPerm_apply, antiCirculant_apply, Matrix.circulant_apply, sub_eq_add_neg]

/-- **Determinant of an anti-circulant matrix**: over any commutative ring `R`,
`(antiCirculant c).det = (-1) ^ ((n - 1) / 2) * (rowCirculant c).det`. -/
theorem det_antiCirculant {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) :
    (antiCirculant c).det = (-1 : R) ^ ((n - 1) / 2) * (rowCirculant c).det := by
  rw [antiCirculant_eq_negPerm_mul_rowCirculant, Matrix.det_mul, det_negPerm]

/-- An anti-circulant matrix is a unit iff the associated row-circulant matrix is a unit. -/
theorem isUnit_antiCirculant_iff {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) :
    IsUnit (antiCirculant c) ↔ IsUnit (rowCirculant c) := by
  rw [antiCirculant_eq_negPerm_mul_rowCirculant]
  constructor
  · intro h
    have h' := (isUnit_negPerm n (R := R)).mul h
    rwa [← Matrix.mul_assoc, negPerm_mul_self, Matrix.one_mul] at h'
  · exact (isUnit_negPerm n (R := R)).mul

/-- **Anti-circulant right inversion via row-circulant inverse**: if
`rowCirculant c * rowCirculant b = 1`, then `antiCirculant c * antiCirculant (fun i ↦ b (-i)) = 1`.
-/
theorem antiCirculant_mul_antiCirculant_rev {n : ℕ} {R : Type*} [Semiring R]
    {c b : Fin n → R} (hcb : rowCirculant c * rowCirculant b = 1) :
    antiCirculant c * antiCirculant (fun i ↦ b (-i)) = 1 := by
  rw [antiCirculant_eq_negPerm_mul_rowCirculant, antiCirculant_rev_eq_rowCirculant_mul_negPerm]
  calc ((negPerm n (R := R)) * rowCirculant c) * (rowCirculant b * negPerm n)
      = (negPerm n (R := R)) * (rowCirculant c * rowCirculant b) * negPerm n := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hcb, Matrix.mul_one, negPerm_mul_self]

/-- **Anti-circulant left inversion via row-circulant inverse**: over a commutative ring, if
`rowCirculant c * rowCirculant b = 1`, then `antiCirculant (fun i ↦ b (-i)) * antiCirculant c = 1`.
-/
theorem antiCirculant_rev_mul_antiCirculant {n : ℕ} {R : Type*} [CommRing R]
    {c b : Fin n → R} (hcb : rowCirculant c * rowCirculant b = 1) :
    antiCirculant (fun i ↦ b (-i)) * antiCirculant c = 1 := by
  rw [antiCirculant_rev_eq_rowCirculant_mul_negPerm, antiCirculant_eq_negPerm_mul_rowCirculant]
  calc (rowCirculant b * (negPerm n (R := R))) * (negPerm n * rowCirculant c)
      = rowCirculant b * ((negPerm n (R := R)) * negPerm n) * rowCirculant c := by
          simp only [Matrix.mul_assoc]
    _ = rowCirculant c * rowCirculant b := by
          rw [negPerm_mul_self, Matrix.mul_one, rowCirculant_mul_comm]
    _ = 1 := hcb

/-- Over any commutative ring, if `rowCirculant c * rowCirculant b = 1`, then
`(antiCirculant c)⁻¹ = antiCirculant (fun i ↦ b (-i))`. -/
theorem inv_antiCirculant_of_rowCirculant_mul {n : ℕ} {R : Type*} [CommRing R]
    {c b : Fin n → R} (hcb : rowCirculant c * rowCirculant b = 1) :
    (antiCirculant c)⁻¹ = antiCirculant (fun i ↦ b (-i)) :=
  Matrix.inv_eq_right_inv (antiCirculant_mul_antiCirculant_rev hcb)

end AntiCirculant

/-! ### 3. Generalized row-circulant eigensystem and explicit Fourier inversion -/

section FourierEigensystem

/-- The `j`-th Fourier eigenvector `k ↦ (ω ^ (j : ℕ)) ^ (k : ℕ)` associated to `ω : R`. -/
@[expose] def eigenvec (n : ℕ) {R : Type*} [Monoid R] (ω : R) (j : Fin n) : Fin n → R :=
  fun k ↦ (ω ^ (j : ℕ)) ^ (k : ℕ)

theorem eigenvec_def (n : ℕ) {R : Type*} [Monoid R] (ω : R) (j : Fin n) :
    eigenvec n ω j = fun k : Fin n ↦ (ω ^ (j : ℕ)) ^ (k : ℕ) := rfl

@[simp, grind =]
theorem eigenvec_apply {n : ℕ} {R : Type*} [Monoid R] (ω : R) (j k : Fin n) :
    eigenvec n ω j k = (ω ^ (j : ℕ)) ^ (k : ℕ) := rfl

@[simp]
theorem eigenvec_zero (n : ℕ) [NeZero n] {R : Type*} [Monoid R] (ω : R) :
    eigenvec n ω 0 = fun _ ↦ 1 := by ext k; simp

@[grind =]
theorem eigenvec_apply_zero {n : ℕ} [NeZero n] {R : Type*} [Monoid R] (ω : R) (j : Fin n) :
    eigenvec n ω j 0 = 1 := by simp

/-- Every Fourier eigenvector `eigenvec n ω j` is nonzero over a nontrivial monoid with zero. -/
theorem eigenvec_ne_zero {n : ℕ} {R : Type*} [MonoidWithZero R] [Nontrivial R]
    (ω : R) (j : Fin n) : eigenvec n ω j ≠ 0 := by
  have : NeZero n := j.neZero; intro h; have h0 := congrFun h 0; simp at h0

/-- Over an integral domain `R`, if `ω` is a primitive `n`-th root of unity and `j ≠ 0`, then
the coordinates of `eigenvec n ω j` sum to zero. -/
theorem sum_eigenvec_eq_zero {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R] {ω : R}
    (hω : IsPrimitiveRoot ω n) {j : Fin n} (hj : j ≠ 0) :
    ∑ k : Fin n, eigenvec n ω j k = 0 := by
  have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
  have hne : ω ^ (j : ℕ) ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj0 j.isLt
  have hpow : (ω ^ (j : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hgeom : (∑ k : Fin n, eigenvec n ω j k) * (ω ^ (j : ℕ) - 1) = 0 := by
    simp only [eigenvec_apply]
    rw [← Finset.sum_range (fun k ↦ (ω ^ (j : ℕ)) ^ k), geom_sum_mul, hpow, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- The `j`-th row-circulant eigenvalue `∑ k : Fin n, c k * (ω ^ (j : ℕ)) ^ (k : ℕ)`. -/
@[expose] def eigenval {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) (ω : R) (j : Fin n) : R :=
  ∑ k : Fin n, c k * (ω ^ (j : ℕ)) ^ (k : ℕ)

theorem eigenval_def {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) (ω : R) (j : Fin n) :
    eigenval c ω j = ∑ k : Fin n, c k * (ω ^ (j : ℕ)) ^ (k : ℕ) := rfl

theorem eigenval_eq_eval_circulantPoly {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R)
    (ω : R) (j : Fin n) : eigenval c ω j = (circulantPoly c).eval (ω ^ (j : ℕ)) := by
  rw [eigenval_def, eval_circulantPoly]

@[simp]
theorem eigenval_zero {n : ℕ} [NeZero n] {R : Type*} [Semiring R] (c : Fin n → R) (ω : R) :
    eigenval c ω 0 = ∑ k : Fin n, c k := by simp [eigenval_def]

/-- **Generalized row-circulant eigenvector equation**: over any commutative ring `R`, if
`ω ^ n = 1`, then `rowCirculant c *ᵥ eigenvec n ω j = eigenval c ω j • eigenvec n ω j`. -/
theorem rowCirculant_mulVec_eigenvec {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R)
    {ω : R} (hω : ω ^ n = 1) (j : Fin n) :
    rowCirculant c *ᵥ eigenvec n ω j = eigenval c ω j • eigenvec n ω j := by
  have hpow : (ω ^ (j : ℕ)) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  rw [eigenvec_def, eigenval_eq_eval_circulantPoly]
  exact rowCirculant_mulVec_pow hpow c

private lemma fourierVandermonde_det_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} (hω : IsPrimitiveRoot ω n) :
    ((Matrix.vandermonde fun i : Fin n ↦ ω ^ (i : ℕ))ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  exact fun i j hij ↦ Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- Over any field `K` with a primitive `n`-th root of unity `ω`, the Fourier eigenvectors
`eigenvec n ω : Fin n → (Fin n → K)` are linearly independent over `K`. -/
theorem linearIndependent_eigenvec {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω n) : LinearIndependent K (eigenvec n ω) := by
  let V : Matrix (Fin n) (Fin n) K := (Matrix.vandermonde fun i : Fin n ↦ ω ^ (i : ℕ))ᵀ
  have hV_det : V.det ≠ 0 := fourierVandermonde_det_ne_zero hω
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmul : V *ᵥ a = 0 := by
    ext k
    have hsum := congrFun ha k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eigenvec_apply, Pi.zero_apply] at hsum
    simp only [mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have ha0 : a = 0 := calc
    a = (V⁻¹ * V) *ᵥ a := by rw [Matrix.nonsing_inv_mul _ hV_det.isUnit, one_mulVec]
    _ = V⁻¹ *ᵥ (V *ᵥ a) := (mulVec_mulVec a _ _).symm
    _ = 0 := by rw [hmul, mulVec_zero]
  intro i; simp [ha0]

private lemma natCast_ne_zero_of_isPrimitiveRoot {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω n) : (n : K) ≠ 0 := by
  intro hn0
  set p := ringChar K
  have hp_dvd : p ∣ n := (ringChar.spec K n).mp (by simpa using hn0)
  have hp_ne : p ≠ 0 := fun hp0 ↦ NeZero.ne n (zero_dvd_iff.mp (hp0 ▸ hp_dvd))
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨d, hd⟩ := hp_dvd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ NeZero.ne n (by simp [hd, hd0])
  have hd_lt : d < n := hd ▸ lt_mul_of_one_lt_left hd_pos hp_prime.one_lt
  have hpow : (ω ^ d - 1) ^ p = 0 := by
    rw [sub_pow_char, one_pow, ← pow_mul, mul_comm d p, ← hd, hω.pow_eq_one, sub_self]
  exact hω.pow_ne_one_of_pos_of_lt hd_pos.ne' hd_lt (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow))

/-- **Explicit Fourier inverse of `rowCirculant c`**: over any field `K` containing a primitive
`n`-th root of unity `ω`, if all eigenvalues `eigenval c ω i` are nonzero, then
`rowCirculant c * rowCirculant b = 1` where
`b j = (n : K)⁻¹ * ∑ i : Fin n, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))`. -/
theorem rowCirculant_inv_of_eigenval_ne_zero {n : ℕ} {K : Type*} [Field K]
    {c : Fin n → K} {ω : K} (hω : IsPrimitiveRoot ω n)
    (hEig : ∀ i : Fin n, eigenval c ω i ≠ 0) :
    rowCirculant c *
      rowCirculant (fun j : Fin n ↦
        (n : K)⁻¹ * ∑ i : Fin n, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))) = 1 := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    let b : Fin (m + 1) → K := fun j ↦
      ((m + 1 : ℕ) : K)⁻¹ *
        ∑ i : Fin (m + 1), (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))
    change rowCirculant c * rowCirculant b = 1
    have hn_ne : ((m + 1 : ℕ) : K) ≠ 0 := natCast_ne_zero_of_isPrimitiveRoot hω
    have hω_ne : ω ≠ 0 := hω.ne_zero (Nat.succ_ne_zero m)
    have hb_eig : ∀ i : Fin (m + 1), eigenval b ω i = (eigenval c ω i)⁻¹ := by
      intro i
      rw [eigenval_def]
      have hswap : (∑ k : Fin (m + 1), b k * (ω ^ (i : ℕ)) ^ (k : ℕ)) =
          ((m + 1 : ℕ) : K)⁻¹ * ∑ l : Fin (m + 1), (eigenval c ω l)⁻¹ *
            ∑ k : Fin (m + 1), ((ω⁻¹) ^ (l : ℕ) * ω ^ (i : ℕ)) ^ (k : ℕ) := by
        simp only [b, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (l : ℕ) (k : ℕ), mul_comm (i : ℕ) (k : ℕ)]
      have horth : ∀ l : Fin (m + 1),
          (∑ k : Fin (m + 1), ((ω⁻¹) ^ (l : ℕ) * ω ^ (i : ℕ)) ^ (k : ℕ)) =
            if l = i then ((m + 1 : ℕ) : K) else 0 := by
        intro l
        set r : K := (ω⁻¹) ^ (l : ℕ) * ω ^ (i : ℕ)
        by_cases hli : l = i
        · subst hli; simp [r, ← mul_pow, inv_mul_cancel₀ hω_ne]
        · simp only [hli, ↓reduceIte]
          have hr_ne : r ≠ 1 := fun hr1 ↦ hli <| Fin.ext <| hω.pow_inj l.isLt i.isLt <| by
            calc ω ^ (l : ℕ) = ω ^ (l : ℕ) * r := by rw [hr1, mul_one]
              _ = ω ^ (i : ℕ) := by
                simp only [r, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]
          have hr_pow : r ^ (m + 1) = 1 := by
            simp only [r, mul_pow, ← pow_mul, mul_comm (l : ℕ), mul_comm (i : ℕ)]
            rw [pow_mul, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
          have hgeom : (∑ k : Fin (m + 1), r ^ (k : ℕ)) * (r - 1) = 0 := by
            rw [← Finset.sum_range (fun k ↦ r ^ k), geom_sum_mul, hr_pow, sub_self]
          exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)
      rw [hswap]
      simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      have hn_ne' : (m : K) + 1 ≠ 0 := by simpa using hn_ne
      simp only [↓reduceIte]
      field_simp [hn_ne']
    let V : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      (Matrix.vandermonde fun i : Fin (m + 1) ↦ ω ^ (i : ℕ))ᵀ
    have hV_det : V.det ≠ 0 := fourierVandermonde_det_ne_zero hω
    have hMV : (rowCirculant c * rowCirculant b) * V = V := by
      ext k i
      have hmulvec : ((rowCirculant c * rowCirculant b) *ᵥ eigenvec (m + 1) ω i) k =
          eigenvec (m + 1) ω i k := by
        rw [← mulVec_mulVec, rowCirculant_mulVec_eigenvec b hω.pow_eq_one i, mulVec_smul,
          rowCirculant_mulVec_eigenvec c hω.pow_eq_one i, smul_smul, hb_eig i,
          inv_mul_cancel₀ (hEig i), one_smul]
      have hcol : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
          (M * V) k i = (M *ᵥ eigenvec (m + 1) ω i) k := fun M ↦ by
        simp [Matrix.mul_apply, mulVec, dotProduct, V]
      rw [hcol, hmulvec, ← one_mulVec (eigenvec (m + 1) ω i), ← hcol 1, Matrix.one_mul]
    calc rowCirculant c * rowCirculant b
        = ((rowCirculant c * rowCirculant b) * V) * V⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV_det.isUnit, Matrix.mul_one]
      _ = V * V⁻¹ := by rw [hMV]
      _ = 1 := Matrix.mul_nonsing_inv _ hV_det.isUnit

/-- Over any field `K` with a primitive `n`-th root of unity `ω`, if all `eigenval c ω i` are
nonzero, then `(rowCirculant c)⁻¹` equals `rowCirculant b` with Fourier inverse coefficients. -/
theorem inv_rowCirculant_of_eigenval_ne_zero {n : ℕ} {K : Type*} [Field K]
    {c : Fin n → K} {ω : K} (hω : IsPrimitiveRoot ω n)
    (hEig : ∀ i : Fin n, eigenval c ω i ≠ 0) :
    (rowCirculant c)⁻¹ =
      rowCirculant (fun j : Fin n ↦
        (n : K)⁻¹ * ∑ i : Fin n, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))) :=
  Matrix.inv_eq_right_inv (rowCirculant_inv_of_eigenval_ne_zero hω hEig)

/-- **Explicit Fourier inverse of `antiCirculant c`**: over any field `K` containing a primitive
`n`-th root of unity `ω`, if all `eigenval c ω i` are nonzero, then
`antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1`. -/
theorem antiCirculant_mul_antiCirculant_inv_eq_one {n : ℕ} {K : Type*} [Field K]
    {c : Fin n → K} {ω : K} (hω : IsPrimitiveRoot ω n)
    (hEig : ∀ i : Fin n, eigenval c ω i ≠ 0) :
    let b : Fin n → K := fun j ↦
      (n : K)⁻¹ * ∑ i : Fin n, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))
    antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 :=
  antiCirculant_mul_antiCirculant_rev (rowCirculant_inv_of_eigenval_ne_zero hω hEig)

/-- Over any field `K` with a primitive `n`-th root of unity `ω`, if all `eigenval c ω i` are
nonzero, then `(antiCirculant c)⁻¹ = antiCirculant (fun j ↦ b (-j))`. -/
theorem inv_antiCirculant_of_eigenval_ne_zero {n : ℕ} {K : Type*} [Field K]
    {c : Fin n → K} {ω : K} (hω : IsPrimitiveRoot ω n)
    (hEig : ∀ i : Fin n, eigenval c ω i ≠ 0) :
    let b : Fin n → K := fun j ↦
      (n : K)⁻¹ * ∑ i : Fin n, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))
    (antiCirculant c)⁻¹ = antiCirculant (fun j ↦ b (-j)) :=
  Matrix.inv_eq_right_inv (antiCirculant_mul_antiCirculant_inv_eq_one hω hEig)

end FourierEigensystem

/-! ### 4. Two-block constant-coupled matrices and their complete eigensystem -/

section TwoBlockConst

/-- The `2n × 2n` two-block matrix `fromBlocks M J_{n,a} J_{n,a} M`, where `J_{n,a}` is the
`n × n` all-`a` matrix. -/
@[expose] def twoBlockConst {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks M (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ a) M

theorem twoBlockConst_def {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R) :
    twoBlockConst M a =
      Matrix.fromBlocks M (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ a) M := rfl

@[simp, grind =]
theorem twoBlockConst_apply_inl_inl {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R)
    (i j : Fin n) : twoBlockConst M a (Sum.inl i) (Sum.inl j) = M i j := rfl

@[simp, grind =]
theorem twoBlockConst_apply_inl_inr {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R)
    (i j : Fin n) : twoBlockConst M a (Sum.inl i) (Sum.inr j) = a := rfl

@[simp, grind =]
theorem twoBlockConst_apply_inr_inl {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R)
    (i j : Fin n) : twoBlockConst M a (Sum.inr i) (Sum.inl j) = a := rfl

@[simp, grind =]
theorem twoBlockConst_apply_inr_inr {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R)
    (i j : Fin n) : twoBlockConst M a (Sum.inr i) (Sum.inr j) = M i j := rfl

@[simp, grind =]
theorem twoBlockConst_transpose {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R) :
    (twoBlockConst M a)ᵀ = twoBlockConst Mᵀ a := by ext (i | i) (j | j) <;> rfl

theorem twoBlockConst_isSymm_iff {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (a : R) :
    (twoBlockConst M a).IsSymm ↔ M.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Matrix.IsSymm, twoBlockConst_transpose, h.eq]⟩
  ext i j; simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)

/-- Block action of `twoBlockConst M a` on a split vector `Sum.elim u v`. -/
theorem twoBlockConst_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (a : R) (u v : Fin n → R) :
    twoBlockConst M a *ᵥ Sum.elim u v =
      Sum.elim (fun i ↦ (M *ᵥ u) i + a * ∑ j : Fin n, v j)
               (fun i ↦ a * ∑ j : Fin n, u j + (M *ᵥ v) i) := by
  ext (i | i) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum]

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin 2 × Fin n` bridging `twoBlockConst` and
`Matrix.completeBlockMatrix 2`. -/
theorem twoBlockConst_eq_completeBlockMatrix_reindex {n : ℕ} {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) (a : R) :
    let e : Fin n ⊕ Fin n ≃ Fin 2 × Fin n :=
      { toFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
        invFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := fun z ↦ by rcases z with i | i <;> simp
        right_inv := fun ⟨k, i⟩ ↦ by fin_cases k <;> simp }
    (twoBlockConst M a).reindex e e = completeBlockMatrix 2 M (Matrix.of fun _ _ ↦ a) := by
  intro e; ext ⟨k₁, i⟩ ⟨k₂, j⟩
  fin_cases k₁ <;> fin_cases k₂ <;> simp [e, completeBlockMatrix_apply]

/-- Block negation-permutation relation between `twoBlockConst (antiCirculant c) a` and
`twoBlockConst (rowCirculant c) a`. -/
theorem twoBlockConst_antiCirculant_eq_mul {n : ℕ} {R : Type*} [Semiring R]
    (c : Fin n → R) (a : R) :
    twoBlockConst (antiCirculant c) a =
      Matrix.fromBlocks (negPerm n (R := R)) 0 0 (negPerm n (R := R)) *
        twoBlockConst (rowCirculant c) a := by
  rw [twoBlockConst_def, twoBlockConst_def, Matrix.fromBlocks_multiply]
  have hJ : (negPerm n (R := R)) * Matrix.of (fun _ _ : Fin n ↦ a) = Matrix.of (fun _ _ ↦ a) := by
    ext i j; rw [negPerm_mul_apply]; rfl
  simp [← antiCirculant_eq_negPerm_mul_rowCirculant, hJ]

/-- **Unconditional block determinant reduction**: for any square matrix `M` and scalar `a` over a
commutative ring `R`,
`(twoBlockConst M a).det = (M + of fun _ _ ↦ a).det * (M - of fun _ _ ↦ a).det`. -/
theorem det_twoBlockConst {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (a : R) :
    (twoBlockConst M a).det =
      (M + Matrix.of fun _ _ ↦ a).det * (M - Matrix.of fun _ _ ↦ a).det := by
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ ↦ a
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 1 0 (-1) 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 1 0 1 1
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  have hprod : L * twoBlockConst M a * U = Matrix.fromBlocks (M + B) B 0 (M - B) := by
    rw [twoBlockConst_def]
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    congr 1
    · ext i j; simp [add_comm]
    · ext i j; simp [B]; ring
  calc (twoBlockConst M a).det
      = L.det * (twoBlockConst M a).det * U.det := by rw [hL, hU, one_mul, mul_one]
    _ = (L * twoBlockConst M a * U).det := by rw [← Matrix.det_mul, ← Matrix.det_mul]
    _ = (M + B).det * (M - B).det := by rw [hprod, Matrix.det_fromBlocks_zero₂₁]

private lemma rowCirculant_mulVec_const_one {n : ℕ} {R : Type*} [Semiring R] (c : Fin n → R) :
    rowCirculant c *ᵥ (fun _ : Fin n ↦ (1 : R)) = fun _ ↦ ∑ t : Fin n, c t := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i; simp only [mulVec, dotProduct, rowCirculant_apply, mul_one]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl

private lemma fromBlocks_negPerm_mulVec_const {n : ℕ} {R : Type*} [Semiring R] (x y : R) :
    Matrix.fromBlocks (negPerm n (R := R)) 0 0 (negPerm n (R := R)) *ᵥ
        Sum.elim (fun _ : Fin n ↦ x) (fun _ ↦ y) =
      Sum.elim (fun _ : Fin n ↦ x) (fun _ ↦ y) := by
  rw [Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    negPerm_mulVec, negPerm_mulVec]
  ext (i | i) <;> rfl

/-- First eigenvector family for `twoBlockConst (rowCirculant c) a`: `(1, ..., 1, 1, ..., 1)` with
eigenvalue `∑ t, c t + n * a`. -/
theorem twoBlockConst_rowCirculant_mulVec_ones {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → R) (a : R) :
    twoBlockConst (rowCirculant c) a *ᵥ (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) =
      (∑ t : Fin n, c t + (n : R) * a) • (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) := by
  have hsum : (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) =
      Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ : Fin n ↦ (1 : R)) := by ext (i | i) <;> rfl
  rw [hsum, twoBlockConst_mulVec, rowCirculant_mulVec_const_one]
  ext (i | i) <;> simp [nsmul_eq_mul, mul_comm, add_comm]

/-- Second eigenvector family for `twoBlockConst (rowCirculant c) a`: `(1, ..., 1, -1, ..., -1)`
with eigenvalue `∑ t, c t - n * a`. -/
theorem twoBlockConst_rowCirculant_mulVec_ones_neg_ones {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (a : R) :
    twoBlockConst (rowCirculant c) a *ᵥ Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ ↦ -1) =
      (∑ t : Fin n, c t - (n : R) * a) • Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ ↦ -1) := by
  rw [twoBlockConst_mulVec, rowCirculant_mulVec_const_one]
  have hneg : rowCirculant c *ᵥ (fun _ : Fin n ↦ (-1 : R)) = fun _ ↦ -∑ t : Fin n, c t := by
    have h : (fun _ : Fin n ↦ (-1 : R)) = (-1 : R) • (fun _ : Fin n ↦ (1 : R)) := by ext; simp
    rw [h, Matrix.mulVec_smul, rowCirculant_mulVec_const_one]; ext; simp
  rw [hneg]; ext (i | i) <;> simp [nsmul_eq_mul] <;> ring

/-- All-ones eigenvector `(1, ..., 1, 1, ..., 1)` for `twoBlockConst (antiCirculant c) a`. -/
theorem twoBlockConst_antiCirculant_mulVec_ones {n : ℕ} {R : Type*} [CommSemiring R]
    (c : Fin n → R) (a : R) :
    twoBlockConst (antiCirculant c) a *ᵥ (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) =
      (∑ t : Fin n, c t + (n : R) * a) • (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) := by
  have hsum : (fun _ : Fin n ⊕ Fin n ↦ (1 : R)) =
      Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ : Fin n ↦ (1 : R)) := by ext (i | i) <;> rfl
  rw [twoBlockConst_antiCirculant_eq_mul, ← mulVec_mulVec,
    twoBlockConst_rowCirculant_mulVec_ones, Matrix.mulVec_smul, hsum,
    fromBlocks_negPerm_mulVec_const]

/-- Alternating ones eigenvector `(1, ..., 1, -1, ..., -1)` for
`twoBlockConst (antiCirculant c) a`. -/
theorem twoBlockConst_antiCirculant_mulVec_ones_neg_ones {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (a : R) :
    twoBlockConst (antiCirculant c) a *ᵥ Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ ↦ -1) =
      (∑ t : Fin n, c t - (n : R) * a) • Sum.elim (fun _ : Fin n ↦ (1 : R)) (fun _ ↦ -1) := by
  rw [twoBlockConst_antiCirculant_eq_mul, ← mulVec_mulVec,
    twoBlockConst_rowCirculant_mulVec_ones_neg_ones, Matrix.mulVec_smul,
    fromBlocks_negPerm_mulVec_const]

/-- Third eigenvector family for `twoBlockConst (rowCirculant c) a`: `(e_i, 0)` for `i ≠ 0`
with eigenvalue `eigenval c ω i`. -/
theorem twoBlockConst_rowCirculant_mulVec_eigenvec_inl {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [IsDomain R] (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n)
    {i : Fin n} (hi : i ≠ 0) :
    twoBlockConst (rowCirculant c) a *ᵥ Sum.elim (eigenvec n ω i) (0 : Fin n → R) =
      eigenval c ω i • Sum.elim (eigenvec n ω i) (0 : Fin n → R) := by
  rw [twoBlockConst_mulVec, rowCirculant_mulVec_eigenvec c hω.pow_eq_one i,
    sum_eigenvec_eq_zero hω hi]
  ext (k | k) <;> simp

/-- Complement to the third eigenvector family: `(0, e_i)` for `i ≠ 0` with eigenvalue
`eigenval c ω i`. -/
theorem twoBlockConst_rowCirculant_mulVec_eigenvec_inr {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [IsDomain R] (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n)
    {i : Fin n} (hi : i ≠ 0) :
    twoBlockConst (rowCirculant c) a *ᵥ Sum.elim (0 : Fin n → R) (eigenvec n ω i) =
      eigenval c ω i • Sum.elim (0 : Fin n → R) (eigenvec n ω i) := by
  rw [twoBlockConst_mulVec, rowCirculant_mulVec_eigenvec c hω.pow_eq_one i,
    sum_eigenvec_eq_zero hω hi]
  ext (k | k) <;> simp

/-- Fourth eigenvector family for `twoBlockConst (rowCirculant c) a`: `(e_i, e_i)` for `i ≠ 0`
with eigenvalue `eigenval c ω i`. -/
theorem twoBlockConst_rowCirculant_mulVec_eigenvec_diag {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [IsDomain R] (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n)
    {i : Fin n} (hi : i ≠ 0) :
    twoBlockConst (rowCirculant c) a *ᵥ Sum.elim (eigenvec n ω i) (eigenvec n ω i) =
      eigenval c ω i • Sum.elim (eigenvec n ω i) (eigenvec n ω i) := by
  rw [twoBlockConst_mulVec, rowCirculant_mulVec_eigenvec c hω.pow_eq_one i,
    sum_eigenvec_eq_zero hω hi]
  ext (k | k) <;> simp

/-- The canonical `2n`-element eigenvector family for `twoBlockConst (rowCirculant c) a`:
`(1, 1)` at `Sum.inl 0`, `(1, -1)` at `Sum.inr 0`, `(e_i, 0)` at `Sum.inl i` (`i ≠ 0`), and
`(0, e_i)` at `Sum.inr i` (`i ≠ 0`). -/
@[expose] def twoBlockEigenvec (n : ℕ) {R : Type*} [Zero R] [Monoid R] [Neg R]
    (ω : R) : Fin n ⊕ Fin n → (Fin n ⊕ Fin n → R)
  | Sum.inl i =>
    if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) else Sum.elim (eigenvec n ω i) 0
  | Sum.inr i =>
    if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) else Sum.elim 0 (eigenvec n ω i)

theorem twoBlockEigenvec_def (n : ℕ) {R : Type*} [Zero R] [Monoid R] [Neg R]
    (ω : R) (q : Fin n ⊕ Fin n) :
    twoBlockEigenvec n ω q =
      match q with
      | Sum.inl i =>
        if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) else Sum.elim (eigenvec n ω i) 0
      | Sum.inr i =>
        if (i : ℕ) = 0 then Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
        else Sum.elim 0 (eigenvec n ω i) := by
  cases q <;> rfl

@[simp]
theorem twoBlockEigenvec_apply_inl_zero (n : ℕ) [NeZero n] {R : Type*} [Zero R] [Monoid R] [Neg R]
    (ω : R) : twoBlockEigenvec n ω (Sum.inl 0) = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by
  simp [twoBlockEigenvec_def]

@[simp]
theorem twoBlockEigenvec_apply_inr_zero (n : ℕ) [NeZero n] {R : Type*} [Zero R] [Monoid R] [Neg R]
    (ω : R) : twoBlockEigenvec n ω (Sum.inr 0) = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  simp [twoBlockEigenvec_def]

@[simp]
theorem twoBlockEigenvec_apply_inl_of_ne_zero {n : ℕ} [NeZero n] {R : Type*} [Zero R]
    [Monoid R] [Neg R] (ω : R) {i : Fin n} (hi : i ≠ 0) :
    twoBlockEigenvec n ω (Sum.inl i) = Sum.elim (eigenvec n ω i) (0 : Fin n → R) := by
  simp [twoBlockEigenvec_def, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]

@[simp]
theorem twoBlockEigenvec_apply_inr_of_ne_zero {n : ℕ} [NeZero n] {R : Type*} [Zero R]
    [Monoid R] [Neg R] (ω : R) {i : Fin n} (hi : i ≠ 0) :
    twoBlockEigenvec n ω (Sum.inr i) = Sum.elim (0 : Fin n → R) (eigenvec n ω i) := by
  simp [twoBlockEigenvec_def, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]

/-- The eigenvalues matching `Matrix.twoBlockEigenvec`: `∑ c + n * a` at `Sum.inl 0`,
`∑ c - n * a` at `Sum.inr 0`, and `eigenval c ω i` at `Sum.inl i` and `Sum.inr i` for `i ≠ 0`.
-/
@[expose] def twoBlockEigenval {n : ℕ} {R : Type*} [Ring R] (c : Fin n → R) (a ω : R) :
    Fin n ⊕ Fin n → R
  | Sum.inl i => if (i : ℕ) = 0 then ∑ t : Fin n, c t + (n : R) * a else eigenval c ω i
  | Sum.inr i => if (i : ℕ) = 0 then ∑ t : Fin n, c t - (n : R) * a else eigenval c ω i

theorem twoBlockEigenval_def {n : ℕ} {R : Type*} [Ring R] (c : Fin n → R) (a ω : R)
    (q : Fin n ⊕ Fin n) :
    twoBlockEigenval c a ω q =
      match q with
      | Sum.inl i => if (i : ℕ) = 0 then ∑ t : Fin n, c t + (n : R) * a else eigenval c ω i
      | Sum.inr i => if (i : ℕ) = 0 then ∑ t : Fin n, c t - (n : R) * a else eigenval c ω i := by
  cases q <;> rfl

@[simp]
theorem twoBlockEigenval_apply_inl_zero {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (c : Fin n → R) (a ω : R) :
    twoBlockEigenval c a ω (Sum.inl 0) = ∑ t : Fin n, c t + (n : R) * a := by
  simp [twoBlockEigenval_def]

@[simp]
theorem twoBlockEigenval_apply_inr_zero {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (c : Fin n → R) (a ω : R) :
    twoBlockEigenval c a ω (Sum.inr 0) = ∑ t : Fin n, c t - (n : R) * a := by
  simp [twoBlockEigenval_def]

@[simp]
theorem twoBlockEigenval_apply_inl_of_ne_zero {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (c : Fin n → R) (a ω : R) {i : Fin n} (hi : i ≠ 0) :
    twoBlockEigenval c a ω (Sum.inl i) = eigenval c ω i := by
  simp [twoBlockEigenval_def, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]

@[simp]
theorem twoBlockEigenval_apply_inr_of_ne_zero {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (c : Fin n → R) (a ω : R) {i : Fin n} (hi : i ≠ 0) :
    twoBlockEigenval c a ω (Sum.inr i) = eigenval c ω i := by
  simp [twoBlockEigenval_def, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]

/-- Unified eigenvector equation for `twoBlockConst (rowCirculant c) a` across all `2n` indices. -/
theorem twoBlockConst_rowCirculant_mulVec_twoBlockEigenvec {n : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n)
    (q : Fin n ⊕ Fin n) :
    twoBlockConst (rowCirculant c) a *ᵥ twoBlockEigenvec n ω q =
      twoBlockEigenval c a ω q • twoBlockEigenvec n ω q := by
  rcases q with i | i <;> have : NeZero n := i.neZero
  · by_cases hi : i = 0
    · subst hi
      simpa [twoBlockEigenvec_apply_inl_zero, twoBlockEigenval_apply_inl_zero] using
        twoBlockConst_rowCirculant_mulVec_ones c a
    · rw [twoBlockEigenvec_apply_inl_of_ne_zero _ hi,
        twoBlockEigenval_apply_inl_of_ne_zero _ _ _ hi]
      exact twoBlockConst_rowCirculant_mulVec_eigenvec_inl c a hω hi
  · by_cases hi : i = 0
    · subst hi
      simpa [twoBlockEigenvec_apply_inr_zero, twoBlockEigenval_apply_inr_zero] using
        twoBlockConst_rowCirculant_mulVec_ones_neg_ones c a
    · rw [twoBlockEigenvec_apply_inr_of_ne_zero _ hi,
        twoBlockEigenval_apply_inr_of_ne_zero _ _ _ hi]
      exact twoBlockConst_rowCirculant_mulVec_eigenvec_inr c a hω hi

private lemma sum_twoBlockEigenvec_proj {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ω : K} (g : Fin n ⊕ Fin n → K) (hg : ∑ i, g i • twoBlockEigenvec n ω i = 0) :
    (∑ i : Fin n, (if i = 0 then g (Sum.inl 0) + g (Sum.inr 0) else g (Sum.inl i)) •
        eigenvec n ω i = 0) ∧
      (∑ i : Fin n, (if i = 0 then g (Sum.inl 0) - g (Sum.inr 0) else g (Sum.inr i)) •
        eigenvec n ω i = 0) := by
  constructor <;> ext k
  · have hsum := congrFun hg (Sum.inl k)
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hsum ⊢
    rw [← Finset.sum_add_distrib] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, twoBlockEigenvec_apply_inl_of_ne_zero ω hi,
        twoBlockEigenvec_apply_inr_of_ne_zero ω hi]
  · have hsum := congrFun hg (Sum.inr k)
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hsum ⊢
    rw [← Finset.sum_add_distrib] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simp [sub_eq_add_neg]
    · simp [hi, twoBlockEigenvec_apply_inl_of_ne_zero ω hi,
        twoBlockEigenvec_apply_inr_of_ne_zero ω hi]

/-- Linear independence of the full `2n`-element eigenbasis `twoBlockEigenvec n ω` over any field
`K` of characteristic `≠ 2` containing a primitive `n`-th root of unity `ω` (`n ≥ 1`). -/
theorem linearIndependent_twoBlockEigenvec {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω n) (h2 : (2 : K) ≠ 0) :
    LinearIndependent K (twoBlockEigenvec n ω) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨hlin1, hlin2⟩ := sum_twoBlockEigenvec_proj g hg
  have hlin_ind := linearIndependent_eigenvec hω
  rw [Fintype.linearIndependent_iff] at hlin_ind
  let c₁ : Fin n → K := fun i ↦ if i = 0 then g (Sum.inl 0) + g (Sum.inr 0) else g (Sum.inl i)
  let c₂ : Fin n → K := fun i ↦ if i = 0 then g (Sum.inl 0) - g (Sum.inr 0) else g (Sum.inr i)
  have ha₁ : ∀ i, c₁ i = 0 := hlin_ind c₁ hlin1
  have ha₂ : ∀ i, c₂ i = 0 := hlin_ind c₂ hlin2
  have hadd0 : g (Sum.inl 0) + g (Sum.inr 0) = 0 := by simpa [c₁] using ha₁ 0
  have hsub0 : g (Sum.inl 0) - g (Sum.inr 0) = 0 := by simpa [c₂] using ha₂ 0
  have hinl0 : g (Sum.inl 0) = 0 :=
    (mul_eq_zero.mp (by linear_combination hadd0 + hsub0 : 2 * g (Sum.inl 0) = 0)).resolve_left h2
  have hinr0 : g (Sum.inr 0) = 0 := by linear_combination hadd0 - hinl0
  intro q; rcases q with i | i <;> by_cases hi : i = 0
  · subst hi; exact hinl0
  · simpa [c₁, hi] using ha₁ i
  · subst hi; exact hinr0
  · simpa [c₂, hi] using ha₂ i

/-- The explicit eigenbasis of `Fin n ⊕ Fin n → K` for `twoBlockConst (rowCirculant c) a` when
`n ≥ 1`, `ω : K` is a primitive `n`-th root of unity, and `(2 : K) ≠ 0`. -/
noncomputable def twoBlockEigenbasis {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω n) (h2 : (2 : K) ≠ 0) :
    Module.Basis (Fin n ⊕ Fin n) K (Fin n ⊕ Fin n → K) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_twoBlockEigenvec hω h2)
    (by rw [Module.finrank_fintype_fun_eq_card])

@[simp]
theorem twoBlockEigenbasis_apply {n : ℕ} [NeZero n] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω n) (h2 : (2 : K) ≠ 0) (q : Fin n ⊕ Fin n) :
    twoBlockEigenbasis hω h2 q = twoBlockEigenvec n ω q :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_twoBlockEigenvec hω h2) (by rw [Module.finrank_fintype_fun_eq_card])) q

/-- **Determinant product formula for `twoBlockConst (rowCirculant c) a`**: over any integral
domain `R` with `[NeZero n]` and a primitive `n`-th root of unity `ω`,
`(twoBlockConst (rowCirculant c) a).det` equals
`(∑ t, c t + n * a) * (∑ t, c t - n * a) * ∏ i ∈ Finset.univ.erase 0, (eigenval c ω i) ^ 2`. -/
theorem det_twoBlockConst_rowCirculant {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n) :
    (twoBlockConst (rowCirculant c) a).det =
      (∑ t : Fin n, c t + (n : R) * a) * (∑ t : Fin n, c t - (n : R) * a) *
        ∏ i ∈ Finset.univ.erase (0 : Fin n), (eigenval c ω i) ^ 2 := by
  have hadd : rowCirculant c + Matrix.of (fun _ _ ↦ a) = rowCirculant (fun k ↦ c k + a) := by
    ext i j; simp
  have hsub : rowCirculant c - Matrix.of (fun _ _ ↦ a) = rowCirculant (fun k ↦ c k - a) := by
    ext i j; simp
  have heval_nz : ∀ (s : R) (i : Fin n), i ≠ 0 →
      (circulantPoly (fun k ↦ c k + s)).eval (ω ^ (i : ℕ)) = eigenval c ω i := by
    intro s i hi
    rw [eval_circulantPoly, eigenval_def]
    simp only [add_mul, Finset.sum_add_distrib]
    have ha0 : (∑ k : Fin n, s * (ω ^ (i : ℕ)) ^ (k : ℕ)) = 0 := by
      rw [← Finset.mul_sum]
      simpa [eigenvec_apply] using congrArg (s * ·) (sum_eigenvec_eq_zero hω hi)
    rw [ha0, add_zero]
  rw [det_twoBlockConst, hadd, hsub, det_rowCirculant_eq_prod_eval hω,
    det_rowCirculant_eq_prod_eval hω,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  have h0a : (circulantPoly (fun k ↦ c k + a)).eval (ω ^ ((0 : Fin n) : ℕ)) =
      ∑ t : Fin n, c t + (n : R) * a := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have h0s : (circulantPoly (fun k ↦ c k - a)).eval (ω ^ ((0 : Fin n) : ℕ)) =
      ∑ t : Fin n, c t - (n : R) * a := by simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  have hpa : (∏ i ∈ Finset.univ.erase (0 : Fin n),
        (circulantPoly (fun k ↦ c k + a)).eval (ω ^ (i : ℕ))) =
      ∏ i ∈ Finset.univ.erase (0 : Fin n), eigenval c ω i :=
    Finset.prod_congr rfl fun i hi ↦ heval_nz a i (Finset.mem_erase.mp hi).1
  have hps : (∏ i ∈ Finset.univ.erase (0 : Fin n),
        (circulantPoly (fun k ↦ c k - a)).eval (ω ^ (i : ℕ))) =
      ∏ i ∈ Finset.univ.erase (0 : Fin n), eigenval c ω i :=
    Finset.prod_congr rfl fun i hi ↦ by
      simpa [sub_eq_add_neg] using heval_nz (-a) i (Finset.mem_erase.mp hi).1
  rw [h0a, h0s, hpa, hps]
  have hsq : (∏ i ∈ Finset.univ.erase (0 : Fin n), eigenval c ω i) *
        (∏ i ∈ Finset.univ.erase (0 : Fin n), eigenval c ω i) =
      ∏ i ∈ Finset.univ.erase (0 : Fin n), (eigenval c ω i) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (sq (eigenval c ω i)).symm
  linear_combination (∑ t : Fin n, c t + (n : R) * a) * (∑ t : Fin n, c t - (n : R) * a) * hsq

/-- **Determinant product formula for `twoBlockConst (antiCirculant c) a`**: identical to
`(twoBlockConst (rowCirculant c) a).det` because `(negPerm n).det ^ 2 = 1`. -/
theorem det_twoBlockConst_antiCirculant {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    (c : Fin n → R) (a : R) {ω : R} (hω : IsPrimitiveRoot ω n) :
    (twoBlockConst (antiCirculant c) a).det =
      (∑ t : Fin n, c t + (n : R) * a) * (∑ t : Fin n, c t - (n : R) * a) *
        ∏ i ∈ Finset.univ.erase (0 : Fin n), (eigenval c ω i) ^ 2 := by
  have hdet_eq : (twoBlockConst (antiCirculant c) a).det =
      (twoBlockConst (rowCirculant c) a).det := by
    rw [twoBlockConst_antiCirculant_eq_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      det_negPerm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hdet_eq, det_twoBlockConst_rowCirculant c a hω]

end TwoBlockConst

/-! ### 5. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

private lemma isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  by_contra hnot
  have hodd : l % 2 = 1 := by omega
  have h1 : (-1 : ℚ) ^ l = -1 := by
    rw [← Nat.div_add_mod l 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, hodd, pow_one]
  linarith

/-- Concrete `Fin 3` witness over `ℤ`: `negPerm 3 ≠ 1` has determinant `-1`, and for
`c = ![1, 2, 0]`, `antiCirculant c` is symmetric with `(antiCirculant c).det = -9`,
reversing the sign of `(rowCirculant c).det = 9`. -/
theorem antiCirculant_fin3_det_witness :
    let c : Fin 3 → ℤ := ![1, 2, 0]
    negPerm 3 (R := ℤ) ≠ 1 ∧ (negPerm 3 (R := ℤ)).det = -1 ∧ (antiCirculant c).IsSymm ∧
      (rowCirculant c).det = 9 ∧ (antiCirculant c).det = -9 := by
  intro c
  have hne : negPerm 3 (R := ℤ) ≠ 1 := fun h ↦ by
    have h12 := congrFun (congrFun h 1) 2
    have hneg : -(1 : Fin 3) = 2 := by decide
    simp [hneg] at h12
  have hdet_row : (rowCirculant c).det = 9 := by
    rw [det_rowCirculant, Matrix.det_fin_three]; simp [c]
  exact ⟨hne, by rw [det_negPerm]; norm_num, antiCirculant_isSymm c, hdet_row,
    by rw [det_antiCirculant, hdet_row]; norm_num⟩

/-- Concrete `Fin 2` spectral inverse witness over `ℚ` with `ω = -1` and `c = ![3, 1]`. -/
theorem antiCirculant_fin2_rat_inv_witness :
    let c : Fin 2 → ℚ := ![3, 1]
    let ω : ℚ := -1
    let b : Fin 2 → ℚ := ![3 / 8, -1 / 8]
    IsPrimitiveRoot ω 2 ∧ eigenval c ω 0 = 4 ∧ eigenval c ω 1 = 2 ∧
      antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 ∧
      (antiCirculant c)⁻¹ = antiCirculant (fun j ↦ b (-j)) := by
  intro c ω b
  have he0 : eigenval c ω 0 = 4 := by simp [eigenval_def, c, ω, Fin.sum_univ_two]; norm_num
  have he1 : eigenval c ω 1 = 2 := by simp [eigenval_def, c, ω, Fin.sum_univ_two]; norm_num
  have hEig : ∀ i : Fin 2, eigenval c ω i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [eigenval_def, c, ω, Fin.sum_univ_two] <;> norm_num
  have hb_eq : (fun j : Fin 2 ↦
      ((2 : ℕ) : ℚ)⁻¹ * ∑ i : Fin 2, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))) = b := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, he0, he1, ω, b] <;> norm_num
  have hmul : antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 := by
    have h := @antiCirculant_mul_antiCirculant_inv_eq_one 2 ℚ _ c ω isPrimitiveRoot_neg_one_rat hEig
    dsimp only at h
    rwa [show (fun j : Fin 2 ↦ ((2 : ℕ) : ℚ)⁻¹ *
        ∑ i : Fin 2, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * ((-j : Fin 2) : ℕ))) =
      fun j ↦ b (-j) from funext fun j ↦ congrFun hb_eq (-j)] at h
  exact ⟨isPrimitiveRoot_neg_one_rat, he0, he1, hmul, Matrix.inv_eq_right_inv hmul⟩

/-- Concrete `Fin 3` rational inverse witness demonstrating index reversal `b (-j)` (`b (-1) ≠ b 1`)
for `c = ![1, 2, 0]` and `b = ![1 / 9, -2 / 9, 4 / 9]`. -/
theorem antiCirculant_fin3_rat_inv_witness :
    let c : Fin 3 → ℚ := ![1, 2, 0]
    let b : Fin 3 → ℚ := ![1 / 9, -2 / 9, 4 / 9]
    b (-1) ≠ b 1 ∧ rowCirculant c * rowCirculant b = 1 ∧
      antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 ∧
      (antiCirculant c)⁻¹ = antiCirculant (fun j ↦ b (-j)) := by
  intro c b
  have hbne : b (-1) ≠ b 1 := by change b 2 ≠ b 1; simp [b]; norm_num
  have hrow : rowCirculant c * rowCirculant b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, c, b] <;> norm_num
  exact ⟨hbne, hrow, antiCirculant_mul_antiCirculant_rev hrow,
    inv_antiCirculant_of_rowCirculant_mul hrow⟩

/-- Concrete `Fin 3` spectral inverse witness over `ZMod 7` with primitive root `ω = 2` and
`c = ![1, 2, 0]`. -/
theorem antiCirculant_fin3_zmod7_spectral_inv_witness :
    let c : Fin 3 → ZMod 7 := ![1, 2, 0]
    let ω : ZMod 7 := 2
    let b : Fin 3 → ZMod 7 := fun j ↦
      (3 : ZMod 7)⁻¹ * ∑ i : Fin 3, (eigenval c ω i)⁻¹ * (ω⁻¹) ^ ((i : ℕ) * (j : ℕ))
    IsPrimitiveRoot ω 3 ∧ b (-1) ≠ b 1 ∧
      antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 ∧
      (antiCirculant c)⁻¹ = antiCirculant (fun j ↦ b (-j)) := by
  intro c ω b
  have hω : IsPrimitiveRoot ω 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hl3 : ω ^ (l % 3) = 1 := by
      calc ω ^ (l % 3) = (ω ^ 3) ^ (l / 3) * ω ^ (l % 3) := by
            rw [show ω ^ 3 = 1 by decide, one_pow, one_mul]
        _ = ω ^ l := by rw [← pow_mul, ← pow_add, Nat.div_add_mod l 3]
        _ = 1 := hl
    have hm : l % 3 < 3 := Nat.mod_lt l (by decide)
    interval_cases h : l % 3
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso; revert hl3; decide
    · exfalso; revert hl3; decide
  have he0 : eigenval c ω 0 = 3 := by
    rw [eigenval_def, Fin.sum_univ_three]; dsimp only [c, ω]; decide
  have he1 : eigenval c ω 1 = 5 := by
    rw [eigenval_def, Fin.sum_univ_three]; dsimp only [c, ω]; decide
  have he2 : eigenval c ω 2 = 2 := by
    rw [eigenval_def, Fin.sum_univ_three]; dsimp only [c, ω]; decide
  have hEig : ∀ i : Fin 3, eigenval c ω i ≠ 0 := fun i ↦ by
    fin_cases i <;> [change eigenval c ω 0 ≠ 0; change eigenval c ω 1 ≠ 0;
      change eigenval c ω 2 ≠ 0] <;> [rw [he0]; rw [he1]; rw [he2]] <;> decide
  have hi3 : (3 : ZMod 7)⁻¹ = 5 := ZMod.inv_eq_of_mul_eq_one 7 3 5 (by decide)
  have hi5 : (5 : ZMod 7)⁻¹ = 3 := ZMod.inv_eq_of_mul_eq_one 7 5 3 (by decide)
  have hi2 : (2 : ZMod 7)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide)
  have hbne : b (-1) ≠ b 1 := by
    change b 2 ≠ b 1
    simp only [b, Fin.sum_univ_three, he0, he1, he2, hi3, hi5, hi2, show ω⁻¹ = 4 from hi2]
    decide
  have hmul : antiCirculant c * antiCirculant (fun j ↦ b (-j)) = 1 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have h := antiCirculant_mul_antiCirculant_inv_eq_one hω hEig
    dsimp only at h
    rwa [show ((3 : ℕ) : ZMod 7) = 3 from Nat.cast_ofNat] at h
  exact ⟨hω, hbne, hmul, Matrix.inv_eq_right_inv hmul⟩

/-- Concrete `Fin 2` witness over `ℚ` for `twoBlockConst`: for `c = ![3, 1]`, `a = 5`, `ω = -1`,
verifies all four eigenpair values `(14, -6, 2, 2)`, `twoBlockEigenbasis`, and determinant `-336`
for both `rowCirculant` and `antiCirculant`. -/
theorem twoBlockConst_fin2_rat_witness :
    let c : Fin 2 → ℚ := ![3, 1]
    let a : ℚ := 5
    let ω : ℚ := -1
    IsPrimitiveRoot ω 2 ∧
      twoBlockEigenval c a ω (Sum.inl 0) = 14 ∧ twoBlockEigenval c a ω (Sum.inr 0) = -6 ∧
      twoBlockEigenval c a ω (Sum.inl 1) = 2 ∧ twoBlockEigenval c a ω (Sum.inr 1) = 2 ∧
      (∀ (hω : IsPrimitiveRoot ω 2) (h2 : (2 : ℚ) ≠ 0) (q : Fin 2 ⊕ Fin 2),
        twoBlockConst (rowCirculant c) a *ᵥ twoBlockEigenbasis hω h2 q =
          twoBlockEigenval c a ω q • twoBlockEigenbasis hω h2 q) ∧
      (twoBlockConst (rowCirculant c) a).det = -336 ∧
      (twoBlockConst (antiCirculant c) a).det = -336 := by
  intro c a ω
  have hω : IsPrimitiveRoot ω 2 := isPrimitiveRoot_neg_one_rat
  have he1 : eigenval c ω 1 = 2 := by simp [eigenval_def, c, ω, Fin.sum_univ_two]; norm_num
  have hsum : ∑ t : Fin 2, c t = 4 := by simp [c, Fin.sum_univ_two]; norm_num
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  refine ⟨hω, by simp [c, a, Fin.sum_univ_two]; norm_num,
    by simp [c, a, Fin.sum_univ_two]; norm_num,
    by rw [twoBlockEigenval_apply_inl_of_ne_zero _ _ _ (by decide), he1],
    by rw [twoBlockEigenval_apply_inr_of_ne_zero _ _ _ (by decide), he1],
    fun hω' _ q ↦ ?_, ?_, ?_⟩
  · rw [twoBlockEigenbasis_apply]
    exact twoBlockConst_rowCirculant_mulVec_twoBlockEigenvec c a hω' q
  · rw [det_twoBlockConst_rowCirculant c a hω, hsum, herase, Finset.prod_singleton, he1]; norm_num
  · rw [det_twoBlockConst_antiCirculant c a hω, hsum, herase, Finset.prod_singleton, he1]; norm_num

end Witnesses

end Matrix
