/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Spectral Theory of Block Circulant Matrices, Vandermonde--Lagrange Inversion, and Finite Sums

Complex Fourier spectral theory of row-circulant and block row-circulant matrices, Tee's real
symmetric block-circulant reduction for odd and even block counts, characteristic polynomial
factorization of complete-type block matrices `I_n ⊗ₖ P + (J_n - I_n) ⊗ₖ Q`, the explicit
Lagrange-coefficient inverse of Vandermonde matrices, and the arithmetic--geometric finite sum
identity.

## Main declarations

1. **Complex `n`-th roots of unity and row-circulant eigenpairs**: `Matrix.circulantRoot`,
   `Matrix.circulantRoot_pow_n`, `Matrix.star_circulantRoot`, `Matrix.circulantRoot_neg`,
   `Matrix.circulantRoot_injective`, `Matrix.sum_circulantRoot_pow_eq_ite`,
   `Matrix.circulantEigenvec`, `Matrix.circulantEigenval`,
   `Matrix.rowCirculant_mulVec_circulantEigenvec`, `Matrix.charpoly_rowCirculant_complex`,
   `Matrix.circulantEigenval_smul_add`, `Matrix.charpoly_smul_rowCirculant_add`.
2. **Block row-circulant matrices, block DFT diagonalization, and Tee's reduction**:
   `Matrix.blockRowCirculant`, `Matrix.isBlockCirculant_blockRowCirculant`,
   `Matrix.isBlockCirculant_iff_exists_blockRowCirculant`, `Matrix.blockRowCirculant_isSymm_iff`,
   `Matrix.blockRowCirculant_isHermitian_iff`, `Matrix.blockCirculantBlock`,
   `Matrix.circulantDFT`, `Matrix.blockCirculantDFT`, `Matrix.isUnit_blockCirculantDFT`,
   `Matrix.inv_blockCirculantDFT`, `Matrix.inv_blockCirculantDFT_mul_blockRowCirculant_mul`,
   `Matrix.charpoly_blockRowCirculant`, `Matrix.isRoot_charpoly_blockRowCirculant_iff`,
   `Matrix.isHermitian_blockCirculantBlock_of_isHermitian`,
   `Matrix.isHermitian_blockCirculantBlock_map_ofReal`, `Matrix.blockCirculantBlock_symm_odd`,
   `Matrix.blockCirculantBlock_symm_even`.
3. **Complete-type block matrices**: `Matrix.completeBlockMatrix`,
   `Matrix.completeBlockMatrix_eq_blockRowCirculant`, `Matrix.completeBlockMatrix_eq_kronecker`,
   `Matrix.blockCirculantBlock_complete_zero`, `Matrix.blockCirculantBlock_complete_of_ne_zero`,
   `Matrix.charpoly_completeBlockMatrix_complex`, `Matrix.charpoly_completeBlockMatrix_real`,
   `Matrix.isRoot_charpoly_completeBlockMatrix_real_iff`.
4. **Vandermonde--Lagrange inversion and arithmetic--geometric sums**:
   `Matrix.lagrangeCoeffMatrix`, `Matrix.vandermonde_mul_lagrangeCoeffMatrix`,
   `Matrix.lagrangeCoeffMatrix_mul_vandermonde`, `Matrix.inv_vandermonde_eq_lagrangeCoeffMatrix`,
   `Finset.sum_arithmetic_mul_geom`.
5. **Concrete witnesses**: `Matrix.completeBlockMatrix_fin3_real_witness`,
   `Matrix.blockRowCirculant_symm_odd_fin3_witness`,
   `Matrix.vandermonde_lagrange_fin3_rat_witness`, `Matrix.not_isBlockCirculant_fin2_witness`.

## References

* Priti Prasanna Mondal, Fouzul Atik, *On the distance spectrum of the Kronecker product of
  distance regular graphs*, arXiv:2411.19784 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Kronecker Polynomial

namespace Matrix

/-! ### 1. Complex `n`-th roots of unity and row-circulant eigenpairs -/

section CirculantRoots

/-- The `j`-th complex `n`-th root of unity `exp (2 * π * I * j / n)`. -/
noncomputable def circulantRoot (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n)

theorem circulantRoot_def (n : ℕ) (j : Fin n) :
    circulantRoot n j = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) := rfl

/-- `circulantRoot n j` is the `j`-th power of `Complex.exp (2 * Real.pi * Complex.I / n)`. -/
theorem circulantRoot_eq_pow (n : ℕ) (j : Fin n) :
    circulantRoot n j = (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ) := by
  rw [circulantRoot_def, ← Complex.exp_natCast_mul]; congr 1; ring

@[simp, grind =]
theorem circulantRoot_zero (n : ℕ) [NeZero n] : circulantRoot n 0 = 1 := by
  simp [circulantRoot_def]

@[simp, grind =]
theorem circulantRoot_pow_n (n : ℕ) (j : Fin n) : (circulantRoot n j) ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.neZero.ne
  rw [circulantRoot_def, ← Complex.exp_natCast_mul,
    show (n : ℂ) * (2 * Real.pi * Complex.I * (j : ℕ) / n) =
      (j : ℕ) * (2 * Real.pi * Complex.I) by field_simp [hn]]
  exact Complex.exp_nat_mul_two_pi_mul_I (j : ℕ)

theorem circulantRoot_ne_zero (n : ℕ) (j : Fin n) : circulantRoot n j ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every `circulantRoot n j` lies on the complex unit circle. -/
theorem norm_circulantRoot (n : ℕ) (j : Fin n) : ‖circulantRoot n j‖ = 1 := by
  rw [circulantRoot_def, show (2 * Real.pi * Complex.I * (j : ℕ) / (n : ℂ)) =
      ((2 * Real.pi * (j : ℕ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp, grind =]
theorem star_circulantRoot (n : ℕ) (j : Fin n) :
    star (circulantRoot n j) = (circulantRoot n j)⁻¹ := by
  have hnorm : (star (circulantRoot n j)) * circulantRoot n j = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', norm_circulantRoot,
      Complex.ofReal_one, one_pow]
  exact eq_inv_of_mul_eq_one_left hnorm

/-- Negating the `Fin n` index of `circulantRoot` inverts the root of unity. -/
theorem circulantRoot_neg (n : ℕ) (j : Fin n) :
    circulantRoot n (-j) = (circulantRoot n j)⁻¹ := by
  have : NeZero n := j.neZero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hj : (j : ℕ) = 0
  · obtain rfl : j = 0 := Fin.ext (by simpa using hj); simp
  · have hval : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by
      rw [Fin.val_neg' j]; exact Nat.mod_eq_of_lt (by omega)
    rw [circulantRoot_def, hval, Nat.cast_sub j.isLt.le, circulantRoot_def, ← Complex.exp_neg,
      show 2 * Real.pi * Complex.I * ((n : ℂ) - (j : ℂ)) / n =
        -(2 * Real.pi * Complex.I * (j : ℂ) / n) + 2 * Real.pi * Complex.I by
        field_simp [hn]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem circulantRoot_neg_eq_star (n : ℕ) (j : Fin n) :
    circulantRoot n (-j) = star (circulantRoot n j) := by
  rw [circulantRoot_neg, star_circulantRoot]

/-- Multiplying two `circulantRoot n` values adds their `Fin n` indices. -/
theorem circulantRoot_mul (n : ℕ) (j₁ j₂ : Fin n) :
    circulantRoot n j₁ * circulantRoot n j₂ = circulantRoot n (j₁ + j₂) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j₁.neZero.ne
  rw [circulantRoot_def, circulantRoot_def, circulantRoot_def, ← Complex.exp_add, Fin.val_add]
  have hcast : ((j₁ : ℕ) : ℂ) + ((j₂ : ℕ) : ℂ) =
      (((j₁ : ℕ) + (j₂ : ℕ)) / n : ℕ) * (n : ℂ) + (((j₁ : ℕ) + (j₂ : ℕ)) % n : ℕ) := by
    exact_mod_cast (show (j₁ : ℕ) + (j₂ : ℕ) =
      ((j₁ : ℕ) + (j₂ : ℕ)) / n * n + ((j₁ : ℕ) + (j₂ : ℕ)) % n by
      rw [mul_comm]; exact (Nat.div_add_mod _ n).symm)
  have hexp : 2 * Real.pi * Complex.I * (j₁ : ℕ) / n + 2 * Real.pi * Complex.I * (j₂ : ℕ) / n =
      2 * Real.pi * Complex.I * (((j₁ : ℕ) + (j₂ : ℕ)) % n : ℕ) / n +
        (((j₁ : ℕ) + (j₂ : ℕ)) / n : ℕ) * (2 * Real.pi * Complex.I) := by
    rw [show 2 * Real.pi * Complex.I * (j₁ : ℕ) / n + 2 * Real.pi * Complex.I * (j₂ : ℕ) / n =
        2 * Real.pi * Complex.I * (((j₁ : ℕ) : ℂ) + (j₂ : ℕ)) / n by ring, hcast]
    field_simp [hn]; ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Symmetry of Fourier matrix exponents: `(circulantRoot n j) ^ k = (circulantRoot n k) ^ j`. -/
theorem circulantRoot_pow_comm (n : ℕ) (j k : Fin n) :
    (circulantRoot n j) ^ (k : ℕ) = (circulantRoot n k) ^ (j : ℕ) := by
  rw [circulantRoot_def, circulantRoot_def, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  congr 1; ring

/-- Modular additivity in the exponent of `circulantRoot n j`. -/
theorem circulantRoot_pow_add (n : ℕ) (j a b : Fin n) :
    (circulantRoot n j) ^ ((a + b : Fin n) : ℕ) =
      (circulantRoot n j) ^ (a : ℕ) * (circulantRoot n j) ^ (b : ℕ) := by
  rw [circulantRoot_pow_comm, circulantRoot_pow_comm n j a, circulantRoot_pow_comm n j b,
    ← circulantRoot_mul, mul_pow]

/-- Negating the exponent of `(circulantRoot n j) ^ k` in `Fin n` takes the conjugate. -/
theorem circulantRoot_pow_neg (n : ℕ) (j k : Fin n) :
    (circulantRoot n j) ^ ((-k : Fin n) : ℕ) = star ((circulantRoot n j) ^ (k : ℕ)) := by
  rw [circulantRoot_pow_comm, circulantRoot_neg_eq_star, ← star_pow, circulantRoot_pow_comm]

/-- Distinct indices in `Fin n` yield distinct complex `n`-th roots of unity. -/
theorem circulantRoot_injective (n : ℕ) : Function.Injective (circulantRoot n) := by
  intro j₁ j₂ h
  have hprim := Complex.isPrimitiveRoot_exp n j₁.neZero.ne
  rw [circulantRoot_eq_pow, circulantRoot_eq_pow] at h
  exact Fin.ext (hprim.pow_inj j₁.isLt j₂.isLt h)

@[simp]
theorem circulantRoot_inj {n : ℕ} {j₁ j₂ : Fin n} :
    circulantRoot n j₁ = circulantRoot n j₂ ↔ j₁ = j₂ :=
  (circulantRoot_injective n).eq_iff

@[simp]
theorem circulantRoot_eq_one_iff {n : ℕ} [NeZero n] {j : Fin n} :
    circulantRoot n j = 1 ↔ j = 0 := by
  rw [← circulantRoot_zero n, circulantRoot_inj]

/-- Orthogonality sum of powers of `circulantRoot n j` over `Fin n`. -/
theorem sum_circulantRoot_pow_eq_ite (n : ℕ) [NeZero n] (j : Fin n) :
    ∑ k : Fin n, (circulantRoot n j) ^ (k : ℕ) = if j = 0 then (n : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte]
    have hne : circulantRoot n j ≠ 1 := fun h ↦ hj (circulantRoot_eq_one_iff.mp h)
    have hmul : (∑ k : Fin n, (circulantRoot n j) ^ (k : ℕ)) * (circulantRoot n j - 1) = 0 := by
      rw [← Finset.sum_range (fun k ↦ (circulantRoot n j) ^ k), geom_sum_mul,
        circulantRoot_pow_n, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

/-- For `n ≠ 0`, `circulantRoot n 1` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_circulantRoot_one (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (circulantRoot n 1) n := by
  by_cases hn1 : n = 1
  · subst hn1; rw [Subsingleton.elim (1 : Fin 1) 0, circulantRoot_zero]; exact IsPrimitiveRoot.one
  · have hlt : 1 < n := Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)
    rw [circulantRoot_def, show ((1 : Fin n) : ℕ) = 1 from Nat.mod_eq_of_lt hlt,
      Nat.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The `j`-th complex Fourier eigenvector `(1, ω_j, ω_j ^ 2, ..., ω_j ^ (n - 1))`. -/
noncomputable def circulantEigenvec (n : ℕ) (j : Fin n) : Fin n → ℂ :=
  fun k ↦ (circulantRoot n j) ^ (k : ℕ)

theorem circulantEigenvec_def (n : ℕ) (j : Fin n) :
    circulantEigenvec n j = fun (k : Fin n) ↦ (circulantRoot n j) ^ (k : ℕ) := rfl

@[simp, grind =] theorem circulantEigenvec_apply (n : ℕ) (j k : Fin n) :
    circulantEigenvec n j k = (circulantRoot n j) ^ (k : ℕ) := rfl

/-- Every Fourier eigenvector `circulantEigenvec n j` is nonzero. -/
theorem circulantEigenvec_ne_zero (n : ℕ) (j : Fin n) : circulantEigenvec n j ≠ 0 := by
  have : NeZero n := j.neZero; intro h; have h0 := congrFun h 0; simp at h0

/-- The `j`-th eigenvalue `∑ k, c k * (circulantRoot n j) ^ k` of `rowCirculant c`. -/
noncomputable def circulantEigenval {n : ℕ} (c : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k : Fin n, c k * (circulantRoot n j) ^ (k : ℕ)

theorem circulantEigenval_def {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    circulantEigenval c j = ∑ k : Fin n, c k * (circulantRoot n j) ^ (k : ℕ) := rfl

theorem circulantEigenval_eq_eval_circulantPoly {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    circulantEigenval c j = (circulantPoly c).eval (circulantRoot n j) := by
  rw [circulantEigenval_def, eval_circulantPoly]

@[simp, grind =] theorem circulantEigenval_add {n : ℕ} (a b : Fin n → ℂ) (j : Fin n) :
    circulantEigenval (a + b) j = circulantEigenval a j + circulantEigenval b j := by
  simp [circulantEigenval_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem circulantEigenval_smul {n : ℕ} (s : ℂ) (a : Fin n → ℂ) (j : Fin n) :
    circulantEigenval (s • a) j = s * circulantEigenval a j := by
  simp [circulantEigenval_def, mul_assoc, Finset.mul_sum]

/-- Linearity of `circulantEigenval` on linear combinations `s • a + t • b`. -/
theorem circulantEigenval_smul_add {n : ℕ} (s t : ℂ) (a b : Fin n → ℂ) (j : Fin n) :
    circulantEigenval (s • a + t • b) j =
      s * circulantEigenval a j + t * circulantEigenval b j := by
  rw [circulantEigenval_add, circulantEigenval_smul, circulantEigenval_smul]

/-- **Complex circulant eigenvector equation**: `circulantEigenvec n j` is an eigenvector of
`rowCirculant c` with eigenvalue `circulantEigenval c j`. -/
theorem rowCirculant_mulVec_circulantEigenvec {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    rowCirculant c *ᵥ circulantEigenvec n j = circulantEigenval c j • circulantEigenvec n j := by
  rw [circulantEigenvec_def, circulantEigenval_eq_eval_circulantPoly]
  exact rowCirculant_mulVec_pow (circulantRoot_pow_n n j) c

/-- **Complex circulant characteristic polynomial**: for `[NeZero n]`, `(rowCirculant c).charpoly`
splits into linear factors `∏ j : Fin n, (Polynomial.X - Polynomial.C (circulantEigenval c j))`. -/
theorem charpoly_rowCirculant_complex {n : ℕ} [NeZero n] (c : Fin n → ℂ) :
    (rowCirculant c).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (circulantEigenval c j)) := by
  let d : Fin n → ℂ[X] :=
    fun k ↦ if k = 0 then Polynomial.X - Polynomial.C (c 0) else -Polynomial.C (c k)
  have hchar : (rowCirculant c).charmatrix = rowCirculant d := by
    ext i j; rw [rowCirculant_apply]
    by_cases hij : i = j
    · subst hij; simp [d]
    · have hne : j - i ≠ 0 := fun h ↦ hij (sub_eq_zero.mp h).symm
      rw [Matrix.charmatrix_apply_ne _ _ _ hij, rowCirculant_apply]; simp [d, hne]
  let ω : ℂ[X] := Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / n))
  have hω : IsPrimitiveRoot ω n :=
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).map_of_injective Polynomial.C_injective
  rw [Matrix.charpoly, hchar, det_rowCirculant_eq_prod_eval hω d]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow : ω ^ (j : ℕ) = Polynomial.C (circulantRoot n j) := by
    rw [circulantRoot_eq_pow, map_pow]
  rw [eval_circulantPoly, hpow, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  have h0 : d 0 * Polynomial.C (circulantRoot n j) ^ ((0 : Fin n) : ℕ) =
      Polynomial.X - Polynomial.C (c 0 * (circulantRoot n j) ^ ((0 : Fin n) : ℕ)) := by simp [d]
  have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin n),
        d k * Polynomial.C (circulantRoot n j) ^ (k : ℕ) =
      -∑ k ∈ Finset.univ.erase (0 : Fin n),
        Polynomial.C (c k * (circulantRoot n j) ^ (k : ℕ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [d, (Finset.mem_erase.mp hk).1, map_pow, map_mul]
  rw [h0, hrest, circulantEigenval_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), map_add, map_sum]
  ring

/-- Characteristic polynomial of a complex linear combination
`s • rowCirculant a + t • rowCirculant b`. -/
theorem charpoly_smul_rowCirculant_add {n : ℕ} [NeZero n] (s t : ℂ) (a b : Fin n → ℂ) :
    (s • rowCirculant a + t • rowCirculant b).charpoly =
      ∏ j : Fin n,
        (Polynomial.X - Polynomial.C (s * circulantEigenval a j + t * circulantEigenval b j)) := by
  rw [← rowCirculant_smul, ← rowCirculant_smul, ← rowCirculant_add,
    charpoly_rowCirculant_complex]
  simp_rw [circulantEigenval_smul_add]

end CirculantRoots

/-! ### 2. Block row-circulant matrices, block DFT diagonalization, and Tee's reduction -/

section BlockRowCirculant

/-- The `n × n` block row-circulant matrix generated by `b : Fin n → Matrix α α R`, whose
`(i, j)`-th block is `b (j - i)`. -/
def blockRowCirculant {n : ℕ} {α R : Type*} (b : Fin n → Matrix α α R) :
    Matrix (Fin n × α) (Fin n × α) R :=
  Matrix.of fun p q ↦ b (q.1 - p.1) p.2 q.2

theorem blockRowCirculant_def {n : ℕ} {α R : Type*} (b : Fin n → Matrix α α R) :
    blockRowCirculant b = Matrix.of fun p q ↦ b (q.1 - p.1) p.2 q.2 := rfl

@[simp, grind =] theorem blockRowCirculant_apply {n : ℕ} {α R : Type*}
    (b : Fin n → Matrix α α R) (p q : Fin n × α) :
    blockRowCirculant b p q = b (q.1 - p.1) p.2 q.2 := rfl

/-- Every `blockRowCirculant b` satisfies `Matrix.IsBlockCirculant`. -/
theorem isBlockCirculant_blockRowCirculant {n : ℕ} {α R : Type*} (b : Fin n → Matrix α α R) :
    IsBlockCirculant (blockRowCirculant b) := fun i j k a c ↦ by
  have : NeZero n := i.neZero; simp [blockRowCirculant_apply]

/-- For `[NeZero n]`, a square block matrix is `IsBlockCirculant` iff it equals
`blockRowCirculant b` for some block tuple `b`. -/
theorem isBlockCirculant_iff_exists_blockRowCirculant {n : ℕ} [NeZero n] {α R : Type*}
    {A : Matrix (Fin n × α) (Fin n × α) R} :
    IsBlockCirculant A ↔ ∃ b : Fin n → Matrix α α R, A = blockRowCirculant b := by
  constructor
  · intro hA; refine ⟨fun k ↦ Matrix.of fun a c ↦ A (0, a) (k, c), ?_⟩
    ext ⟨i, a⟩ ⟨j, c⟩; rw [blockRowCirculant_apply, Matrix.of_apply]
    simpa [zero_add, sub_add_cancel] using hA 0 (j - i) i a c
  · rintro ⟨b, rfl⟩; exact isBlockCirculant_blockRowCirculant b

theorem blockRowCirculant_map {n : ℕ} {α R S : Type*} (b : Fin n → Matrix α α R) (f : R → S) :
    (blockRowCirculant b).map f = blockRowCirculant (fun k ↦ (b k).map f) := ext fun _ _ ↦ rfl

/-- A block row-circulant matrix `blockRowCirculant b` is symmetric iff `(b k)ᵀ = b (-k)` for
every `k : Fin n`. -/
@[simp, grind =]
theorem blockRowCirculant_isSymm_iff {n : ℕ} {α R : Type*} (b : Fin n → Matrix α α R) :
    (blockRowCirculant b).IsSymm ↔ ∀ k : Fin n, (b k)ᵀ = b (-k) := by
  constructor
  · intro h k; have : NeZero n := k.neZero; ext a c
    simpa [blockRowCirculant_apply] using (h.apply (0, c) (k, a)).symm
  · intro h; refine Matrix.IsSymm.ext fun ⟨i, a⟩ ⟨j, c⟩ ↦ ?_
    have : NeZero n := i.neZero; simp only [blockRowCirculant_apply]
    simpa [Matrix.transpose_apply, neg_sub] using congrFun (congrFun (h (i - j)) a) c

/-- A block row-circulant matrix `blockRowCirculant b` over a star type is Hermitian iff
`(b k)ᴴ = b (-k)` for every `k : Fin n`. -/
@[simp, grind =]
theorem blockRowCirculant_isHermitian_iff {n : ℕ} {α R : Type*} [Star R]
    (b : Fin n → Matrix α α R) :
    (blockRowCirculant b).IsHermitian ↔ ∀ k : Fin n, (b k)ᴴ = b (-k) := by
  constructor
  · intro h k; have : NeZero n := k.neZero; ext a c
    simpa [blockRowCirculant_apply, Matrix.conjTranspose_apply] using h.apply (k, a) (0, c)
  · intro h; refine Matrix.IsHermitian.ext fun ⟨i, a⟩ ⟨j, c⟩ ↦ ?_
    have : NeZero n := i.neZero; simp only [blockRowCirculant_apply]
    simpa [Matrix.conjTranspose_apply, neg_sub] using congrFun (congrFun (h (i - j)) a) c

/-- The `j`-th Fourier-reduced `α × α` block `∑ k, (circulantRoot n j) ^ k • b k` of
`blockRowCirculant b`. -/
noncomputable def blockCirculantBlock {n : ℕ} {α : Type*} (b : Fin n → Matrix α α ℂ)
    (j : Fin n) : Matrix α α ℂ :=
  ∑ k : Fin n, (circulantRoot n j) ^ (k : ℕ) • b k

theorem blockCirculantBlock_def {n : ℕ} {α : Type*} (b : Fin n → Matrix α α ℂ) (j : Fin n) :
    blockCirculantBlock b j = ∑ k : Fin n, (circulantRoot n j) ^ (k : ℕ) • b k := rfl

@[simp, grind =] theorem blockCirculantBlock_apply {n : ℕ} {α : Type*}
    (b : Fin n → Matrix α α ℂ) (j : Fin n) (a c : α) :
    blockCirculantBlock b j a c = ∑ k : Fin n, (circulantRoot n j) ^ (k : ℕ) * b k a c := by
  simp [blockCirculantBlock_def, Matrix.sum_apply]

/-- The unnormalized `n × n` complex DFT matrix `(F_n)_{r, j} = (circulantRoot n j) ^ r`. -/
noncomputable def circulantDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (r j : Fin n) ↦ (circulantRoot n j) ^ (r : ℕ)

theorem circulantDFT_def (n : ℕ) :
    circulantDFT n = Matrix.of fun (r j : Fin n) ↦ (circulantRoot n j) ^ (r : ℕ) := rfl

@[simp, grind =] theorem circulantDFT_apply (n : ℕ) (r j : Fin n) :
    circulantDFT n r j = (circulantRoot n j) ^ (r : ℕ) := rfl

/-- Orthogonality of columns of `circulantDFT n`: `(circulantDFT n)ᴴ * circulantDFT n = n • 1`. -/
theorem circulantDFT_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (circulantDFT n)ᴴ * circulantDFT n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ r : Fin n,
      (circulantDFT n)ᴴ j₁ r * circulantDFT n r j₂ =
        (circulantRoot n (j₂ - j₁)) ^ (r : ℕ) := fun r ↦ by
    rw [Matrix.conjTranspose_apply, circulantDFT_apply, circulantDFT_apply, star_pow,
      ← circulantRoot_neg_eq_star, ← mul_pow, circulantRoot_mul, sub_eq_add_neg, add_comm]
  simp_rw [hterm, sum_circulantRoot_pow_eq_ite]
  by_cases hij : j₁ = j₂
  · subst hij; simp
  · simp [hij, show j₂ - j₁ ≠ 0 from fun h ↦ hij (sub_eq_zero.mp h).symm]

/-- Explicit left inverse of `circulantDFT n`. -/
theorem inv_smul_circulantDFT_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    ((1 / (n : ℂ)) • (circulantDFT n)ᴴ) * circulantDFT n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.smul_mul, circulantDFT_conjTranspose_mul_self, smul_smul, one_div_mul_cancel hn,
    one_smul]

/-- Explicit right inverse of `circulantDFT n`. -/
theorem circulantDFT_mul_inv_smul_conjTranspose (n : ℕ) [NeZero n] :
    circulantDFT n * ((1 / (n : ℂ)) • (circulantDFT n)ᴴ) = 1 :=
  mul_eq_one_comm.mp (inv_smul_circulantDFT_conjTranspose_mul_self n)

/-- `circulantDFT n` is invertible whenever `[NeZero n]`. -/
theorem isUnit_circulantDFT (n : ℕ) [NeZero n] : IsUnit (circulantDFT n) :=
  ⟨⟨circulantDFT n, (1 / (n : ℂ)) • (circulantDFT n)ᴴ,
    circulantDFT_mul_inv_smul_conjTranspose n,
    inv_smul_circulantDFT_conjTranspose_mul_self n⟩, rfl⟩

/-- Explicit inverse formula `(circulantDFT n)⁻¹ = (1 / (n : ℂ)) • (circulantDFT n)ᴴ`. -/
theorem inv_circulantDFT (n : ℕ) [NeZero n] :
    (circulantDFT n)⁻¹ = (1 / (n : ℂ)) • (circulantDFT n)ᴴ :=
  Matrix.inv_eq_right_inv (circulantDFT_mul_inv_smul_conjTranspose n)

/-- The block DFT matrix `U = circulantDFT n ⊗ₖ (1 : Matrix α α ℂ)` on `Fin n × α`. -/
noncomputable def blockCirculantDFT (n : ℕ) (α : Type*) [DecidableEq α] :
    Matrix (Fin n × α) (Fin n × α) ℂ :=
  circulantDFT n ⊗ₖ (1 : Matrix α α ℂ)

theorem blockCirculantDFT_def (n : ℕ) (α : Type*) [DecidableEq α] :
    blockCirculantDFT n α = circulantDFT n ⊗ₖ (1 : Matrix α α ℂ) := rfl

@[simp, grind =] theorem blockCirculantDFT_apply (n : ℕ) (α : Type*) [DecidableEq α]
    (p q : Fin n × α) :
    blockCirculantDFT n α p q = circulantDFT n p.1 q.1 * (1 : Matrix α α ℂ) p.2 q.2 := rfl

private theorem inv_smul_blockDFT_mul_self (n : ℕ) [NeZero n] (α : Type*)
    [Fintype α] [DecidableEq α] :
    ((1 / (n : ℂ)) • ((circulantDFT n)ᴴ ⊗ₖ (1 : Matrix α α ℂ))) * blockCirculantDFT n α = 1 := by
  rw [blockCirculantDFT_def, ← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul,
    inv_smul_circulantDFT_conjTranspose_mul_self, Matrix.mul_one, Matrix.one_kronecker_one]

/-- `blockCirculantDFT n α` is invertible whenever `[NeZero n]`. -/
theorem isUnit_blockCirculantDFT (n : ℕ) [NeZero n] (α : Type*) [Fintype α] [DecidableEq α] :
    IsUnit (blockCirculantDFT n α) :=
  ⟨⟨blockCirculantDFT n α, (1 / (n : ℂ)) • ((circulantDFT n)ᴴ ⊗ₖ (1 : Matrix α α ℂ)),
    mul_eq_one_comm.mp (inv_smul_blockDFT_mul_self n α), inv_smul_blockDFT_mul_self n α⟩, rfl⟩

/-- Explicit inverse `(blockCirculantDFT n α)⁻¹ = (1 / (n : ℂ)) • ((circulantDFT n)ᴴ ⊗ₖ 1)`. -/
theorem inv_blockCirculantDFT (n : ℕ) [NeZero n] (α : Type*) [Fintype α] [DecidableEq α] :
    (blockCirculantDFT n α)⁻¹ = (1 / (n : ℂ)) • ((circulantDFT n)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) :=
  Matrix.inv_eq_left_inv (inv_smul_blockDFT_mul_self n α)

/-- Intertwining identity `blockRowCirculant b * U = U * blockDiagonal (blockCirculantBlock b)`
(reindexed along `Equiv.prodComm α (Fin n)`). -/
theorem blockRowCirculant_mul_blockCirculantDFT {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (b : Fin n → Matrix α α ℂ) :
    blockRowCirculant b * blockCirculantDFT n α =
      blockCirculantDFT n α *
        (Matrix.blockDiagonal (blockCirculantBlock b)).reindex
          (Equiv.prodComm α (Fin n)) (Equiv.prodComm α (Fin n)) := by
  ext ⟨i, a⟩ ⟨j, c⟩; have : NeZero n := i.neZero
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockRowCirculant_apply,
    blockCirculantDFT_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  have hlhs : (∑ r : Fin n, ∑ d : α, b (r - i) a d *
        (circulantDFT n r j * if d = c then 1 else 0)) =
      ∑ r : Fin n, b (r - i) a c * circulantDFT n r j :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [hdc])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  have hrhs : (∑ r : Fin n, ∑ d : α, (circulantDFT n i r * if a = d then 1 else 0) *
        if r = j then blockCirculantBlock b r d c else 0) =
      circulantDFT n i j * blockCirculantBlock b j a c := by
    rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single a (fun d _ hda ↦ by simp [hda.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  rw [hlhs, hrhs, show (∑ r : Fin n, b (r - i) a c * circulantDFT n r j) =
      ∑ k : Fin n, b k a c * circulantDFT n (k + i) j from
    (Fintype.sum_equiv (Equiv.addRight i) _ _ fun k ↦ by simp).symm,
    blockCirculantBlock_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [circulantDFT_apply, circulantRoot_pow_add]; ring

/-- **Block DFT diagonalization**: conjugating `blockRowCirculant b` by `blockCirculantDFT n α`
yields the reindexed `Matrix.blockDiagonal (blockCirculantBlock b)`. -/
theorem inv_blockCirculantDFT_mul_blockRowCirculant_mul {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (b : Fin n → Matrix α α ℂ) :
    (blockCirculantDFT n α)⁻¹ * blockRowCirculant b * blockCirculantDFT n α =
      (Matrix.blockDiagonal (blockCirculantBlock b)).reindex
        (Equiv.prodComm α (Fin n)) (Equiv.prodComm α (Fin n)) := by
  rw [Matrix.mul_assoc, blockRowCirculant_mul_blockCirculantDFT, ← Matrix.mul_assoc,
    inv_blockCirculantDFT, inv_smul_blockDFT_mul_self, Matrix.one_mul]

/-- Entrywise `Matrix.of` form of block DFT diagonalization on `Fin n × α`. -/
theorem inv_blockCirculantDFT_mul_blockRowCirculant_mul_eq_of {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (b : Fin n → Matrix α α ℂ) :
    (blockCirculantDFT n α)⁻¹ * blockRowCirculant b * blockCirculantDFT n α =
      Matrix.of fun p q ↦ if p.1 = q.1 then blockCirculantBlock b p.1 p.2 q.2 else 0 := by
  rw [inv_blockCirculantDFT_mul_blockRowCirculant_mul]
  ext ⟨j₁, a⟩ ⟨j₂, c⟩; simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply]

/-- **Characteristic polynomial of a complex block row-circulant matrix**:
`(blockRowCirculant b).charpoly = ∏ j : Fin n, (blockCirculantBlock b j).charpoly`. -/
theorem charpoly_blockRowCirculant {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (b : Fin n → Matrix α α ℂ) :
    (blockRowCirculant b).charpoly = ∏ j : Fin n, (blockCirculantBlock b j).charpoly := by
  have hU : (blockCirculantDFT n α).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (isUnit_blockCirculantDFT n α)).ne_zero
  have hcm : (Matrix.blockDiagonal (blockCirculantBlock b)).charmatrix =
      Matrix.blockDiagonal fun j ↦ (blockCirculantBlock b j).charmatrix := by
    ext ⟨a, i⟩ ⟨c, j⟩
    by_cases hi : i = j <;> by_cases ha : a = c <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi, ha]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hU (blockRowCirculant_mul_blockCirculantDFT b),
    Matrix.charpoly_reindex, Matrix.charpoly, hcm, Matrix.det_blockDiagonal]
  rfl

/-- Complex eigenvalues of `blockRowCirculant b` are precisely the union of the eigenvalues of
its reduced Fourier blocks `blockCirculantBlock b j`. -/
theorem isRoot_charpoly_blockRowCirculant_iff {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (b : Fin n → Matrix α α ℂ) (μ : ℂ) :
    (blockRowCirculant b).charpoly.IsRoot μ ↔
      ∃ j : Fin n, (blockCirculantBlock b j).charpoly.IsRoot μ := by
  simp only [charpoly_blockRowCirculant, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-- If a complex block row-circulant matrix is Hermitian, every reduced Fourier block
`blockCirculantBlock b j` is Hermitian. -/
theorem isHermitian_blockCirculantBlock_of_isHermitian {n : ℕ} {α : Type*}
    (b : Fin n → Matrix α α ℂ) (hb : (blockRowCirculant b).IsHermitian) (j : Fin n) :
    (blockCirculantBlock b j).IsHermitian := by
  have hsym := (blockRowCirculant_isHermitian_iff b).mp hb
  rw [Matrix.IsHermitian, blockCirculantBlock_def, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul, hsym, ← circulantRoot_pow_neg]
  exact Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ rfl

/-- If a real block row-circulant matrix is symmetric, every reduced Fourier block of its
complexification is Hermitian. -/
theorem isHermitian_blockCirculantBlock_map_ofReal {n : ℕ} {α : Type*}
    (b : Fin n → Matrix α α ℝ) (hb : (blockRowCirculant b).IsSymm) (j : Fin n) :
    (blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j).IsHermitian := by
  refine isHermitian_blockCirculantBlock_of_isHermitian _ ?_ j
  rw [blockRowCirculant_isHermitian_iff]
  have hsym := (blockRowCirculant_isSymm_iff b).mp hb
  intro k; ext a c
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun (hsym k) a) c)

private lemma sum_Ico_neg_eq {n h : ℕ} [NeZero n] (hn : h ≤ n)
    {M : Type*} [AddCommMonoid M] (g : Fin n → M) :
    ∑ m ∈ Finset.Ico (n + 1 - h) n, g (Fin.ofNat n m) =
      ∑ f ∈ Finset.Ico 1 h, g (-(Fin.ofNat n f)) := by
  symm
  refine Finset.sum_bij (fun f _ ↦ n - f) (fun f hf ↦ by rw [Finset.mem_Ico] at hf ⊢; omega)
    (fun f₁ hf₁ f₂ hf₂ heq ↦ by rw [Finset.mem_Ico] at hf₁ hf₂; omega)
    (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun f hf ↦ ?_
  rw [Finset.mem_Ico] at hf; refine congrArg g (Fin.ext ?_)
  have hval_f : (Fin.ofNat n f).val = f := Nat.mod_eq_of_lt (by omega)
  change (-(Fin.ofNat n f)).val = (n - f) % n
  rw [Fin.val_neg' (Fin.ofNat n f), hval_f, Nat.mod_eq_of_lt (by omega)]

private lemma sum_fin_eq_zero_add_Ico {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (g : Fin n → M) :
    ∑ k : Fin n, g k = g 0 + ∑ m ∈ Finset.Ico 1 n, g (Fin.ofNat n m) := by
  have hrange : ∑ k : Fin n, g k = ∑ m ∈ Finset.range n, g (Fin.ofNat n m) := by
    rw [Finset.sum_range (fun m ↦ g (Fin.ofNat n m))]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg g (Fin.ext (Nat.mod_eq_of_lt k.isLt).symm)
  rw [hrange, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (NeZero.pos n)),
    show Fin.ofNat n 0 = 0 from Fin.ext (Nat.zero_mod n)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp [Finset.mem_Ico]; omega

private lemma sum_symm_Ico_congr {n h : ℕ} [NeZero n] (hn : h ≤ n) {α : Type*}
    (b : Fin n → Matrix α α ℝ) (hb : (blockRowCirculant b).IsSymm) (j : Fin n) :
    ∑ f ∈ Finset.Ico 1 h,
        ((circulantRoot n j) ^ (Fin.ofNat n f).val • (b (Fin.ofNat n f)).map Complex.ofReal +
          (circulantRoot n j) ^ (-(Fin.ofNat n f)).val •
            (b (-(Fin.ofNat n f))).map Complex.ofReal) =
      ∑ f ∈ Finset.Ico 1 h,
        ((circulantRoot n j) ^ f • (b (Fin.ofNat n f)).map Complex.ofReal +
          star ((circulantRoot n j) ^ f) • ((b (Fin.ofNat n f))ᵀ).map Complex.ofReal) := by
  have hsym := (blockRowCirculant_isSymm_iff b).mp hb
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Finset.mem_Ico] at hf
  have hval : (Fin.ofNat n f).val = f := Nat.mod_eq_of_lt (by omega)
  rw [circulantRoot_pow_neg, hval, ← hsym (Fin.ofNat n f)]

/-- **Tee's real symmetric reduction (odd `n`)**: when `n = 2 * h - 1` (`1 ≤ h`) and
`blockRowCirculant b` is real symmetric, each Fourier block pairs `f` and `-f` into conjugate
transpose summands. -/
theorem blockCirculantBlock_symm_odd {n h : ℕ} [NeZero n] (hh : 1 ≤ h) (hn : n = 2 * h - 1)
    {α : Type*} (b : Fin n → Matrix α α ℝ) (hb : (blockRowCirculant b).IsSymm) (j : Fin n) :
    blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j =
      (b 0).map Complex.ofReal +
        ∑ f ∈ Finset.Ico 1 h,
          ((circulantRoot n j) ^ f • (b (Fin.ofNat n f)).map Complex.ofReal +
            star ((circulantRoot n j) ^ f) • ((b (Fin.ofNat n f))ᵀ).map Complex.ofReal) := by
  let g : Fin n → Matrix α α ℂ := fun k ↦ (circulantRoot n j) ^ (k : ℕ) • (b k).map Complex.ofReal
  change ∑ k : Fin n, g k = _
  rw [sum_fin_eq_zero_add_Ico g]
  have hsplit : Finset.Ico 1 n = Finset.Ico 1 h ∪ Finset.Ico (n + 1 - h) n := by
    rw [show n + 1 - h = h by omega]; exact (Finset.Ico_union_Ico_eq_Ico hh (by omega)).symm
  have hdisj : Disjoint (Finset.Ico 1 h) (Finset.Ico (n + 1 - h) n) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Ico] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_Ico_neg_eq (by omega) g, ← Finset.sum_add_distrib]
  simp only [g, Fin.val_zero, pow_zero, one_smul]
  rw [sum_symm_Ico_congr (by omega) b hb j]

/-- **Tee's real symmetric reduction (even `n`)**: when `n = 2 * h` (`1 ≤ h`) and
`blockRowCirculant b` is real symmetric, each Fourier block pairs `f` and `-f` and isolates the
alternating midpoint term `(-1) ^ j • b h`. -/
theorem blockCirculantBlock_symm_even {n h : ℕ} [NeZero n] (hh : 1 ≤ h) (hn : n = 2 * h)
    {α : Type*} (b : Fin n → Matrix α α ℝ) (hb : (blockRowCirculant b).IsSymm) (j : Fin n) :
    blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j =
      (b 0).map Complex.ofReal +
        ∑ f ∈ Finset.Ico 1 h,
          ((circulantRoot n j) ^ f • (b (Fin.ofNat n f)).map Complex.ofReal +
            star ((circulantRoot n j) ^ f) • ((b (Fin.ofNat n f))ᵀ).map Complex.ofReal) +
        ((-1 : ℂ) ^ (j : ℕ)) • (b (Fin.ofNat n h)).map Complex.ofReal := by
  let g : Fin n → Matrix α α ℂ := fun k ↦ (circulantRoot n j) ^ (k : ℕ) • (b k).map Complex.ofReal
  change ∑ k : Fin n, g k = _
  rw [sum_fin_eq_zero_add_Ico g]
  have hsplit1 : Finset.Ico 1 n = Finset.Ico 1 h ∪ Finset.Ico h n :=
    (Finset.Ico_union_Ico_eq_Ico hh (by omega)).symm
  have hdisj1 : Disjoint (Finset.Ico 1 h) (Finset.Ico h n) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Ico] at hm1 hm2; omega
  have herase_h : (Finset.Ico h n).erase h = Finset.Ico (n + 1 - h) n := by
    ext m; simp [Finset.mem_Ico]; omega
  rw [hsplit1, Finset.sum_union hdisj1,
    ← Finset.add_sum_erase (Finset.Ico h n) _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
    herase_h, sum_Ico_neg_eq (by omega) g, add_comm (g (Fin.ofNat n h)),
    ← add_assoc (∑ x ∈ Finset.Ico 1 h, g (Fin.ofNat n x)), ← add_assoc (g 0),
    ← Finset.sum_add_distrib]
  simp only [g, Fin.val_zero, pow_zero, one_smul]
  rw [sum_symm_Ico_congr (by omega) b hb j]
  congr 1
  have hval_h : (Fin.ofNat n h).val = h := Nat.mod_eq_of_lt (by omega)
  have hmid : (circulantRoot n j) ^ h = (-1 : ℂ) ^ (j : ℕ) := by
    have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnC : (n : ℂ) = 2 * (h : ℂ) := by exact_mod_cast hn
    rw [circulantRoot_def, ← Complex.exp_natCast_mul, hnC,
      show (h : ℂ) * (2 * Real.pi * Complex.I * (j : ℕ) / (2 * (h : ℂ))) =
        (j : ℕ) * (Real.pi * Complex.I) by field_simp [hh0],
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  rw [hval_h, hmid]

end BlockRowCirculant

/-! ### 3. Complete-type block matrices `I_n ⊗ₖ P + (J_n - I_n) ⊗ₖ Q` -/

section CompleteBlockMatrix

/-- The complete-type block matrix with diagonal blocks `P` and all off-diagonal blocks `Q`:
`I_n ⊗ₖ P + (J_n - I_n) ⊗ₖ Q`. -/
def completeBlockMatrix (n : ℕ) {α R : Type*} (P Q : Matrix α α R) :
    Matrix (Fin n × α) (Fin n × α) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then P p.2 q.2 else Q p.2 q.2

theorem completeBlockMatrix_def (n : ℕ) {α R : Type*} (P Q : Matrix α α R) :
    completeBlockMatrix n P Q =
      Matrix.of fun p q ↦ if p.1 = q.1 then P p.2 q.2 else Q p.2 q.2 := rfl

@[simp, grind =] theorem completeBlockMatrix_apply (n : ℕ) {α R : Type*} (P Q : Matrix α α R)
    (p q : Fin n × α) :
    completeBlockMatrix n P Q p q = if p.1 = q.1 then P p.2 q.2 else Q p.2 q.2 := rfl

theorem completeBlockMatrix_map (n : ℕ) {α R S : Type*} (P Q : Matrix α α R) (f : R → S) :
    (completeBlockMatrix n P Q).map f = completeBlockMatrix n (P.map f) (Q.map f) := by
  ext p q; simp only [Matrix.map_apply, completeBlockMatrix_apply]; split_ifs <;> rfl

/-- `completeBlockMatrix n P Q` is a `blockRowCirculant` matrix with `b 0 = P` and `b k = Q` for
`k ≠ 0`. -/
theorem completeBlockMatrix_eq_blockRowCirculant {n : ℕ} [NeZero n] {α R : Type*}
    (P Q : Matrix α α R) :
    completeBlockMatrix n P Q = blockRowCirculant (fun k ↦ if k = 0 then P else Q) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [completeBlockMatrix_apply, blockRowCirculant_apply, sub_eq_zero, eq_comm]
  split_ifs <;> rfl

/-- Every `completeBlockMatrix n P Q` is block circulant. -/
theorem isBlockCirculant_completeBlockMatrix (n : ℕ) {α R : Type*} (P Q : Matrix α α R) :
    IsBlockCirculant (completeBlockMatrix n P Q) := fun _ _ _ _ _ ↦ by
  simp [completeBlockMatrix_apply]

/-- Kronecker representation `completeBlockMatrix n P Q = I_n ⊗ₖ P + (J_n - I_n) ⊗ₖ Q`. -/
theorem completeBlockMatrix_eq_kronecker (n : ℕ) {α R : Type*} [Ring R] (P Q : Matrix α α R) :
    completeBlockMatrix n P Q =
      (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ P + (Matrix.of (fun _ _ ↦ (1 : R)) - 1) ⊗ₖ Q := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [completeBlockMatrix_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij]

/-- For `2 ≤ n`, `completeBlockMatrix n P Q` is symmetric iff both `P` and `Q` are symmetric. -/
@[simp, grind =]
theorem completeBlockMatrix_isSymm_iff {n : ℕ} (hn : 2 ≤ n) {α R : Type*} (P Q : Matrix α α R) :
    (completeBlockMatrix n P Q).IsSymm ↔ P.IsSymm ∧ Q.IsSymm := by
  have : NeZero n := ⟨by omega⟩
  rw [completeBlockMatrix_eq_blockRowCirculant, blockRowCirculant_isSymm_iff]
  constructor
  · intro h
    have h10 : (1 : Fin n) ≠ 0 := Fin.ne_of_val_ne <| by
      change 1 % n ≠ 0 % n; rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod]; omega
    exact ⟨by simpa [Matrix.IsSymm] using h 0,
      by simpa [Matrix.IsSymm, h10, neg_ne_zero.mpr h10] using h 1⟩
  · rintro ⟨hP, hQ⟩ k
    by_cases hk : k = 0
    · subst hk; simpa using hP.eq
    · simpa [hk, neg_ne_zero.mpr hk] using hQ.eq

/-- The `0`-th reduced block of `completeBlockMatrix n P Q` over `ℂ` is `P + (n - 1) • Q`. -/
theorem blockCirculantBlock_complete_zero {n : ℕ} [NeZero n] {α : Type*} (P Q : Matrix α α ℂ) :
    blockCirculantBlock (fun k : Fin n ↦ if k = 0 then P else Q) 0 =
      P + ((n - 1 : ℕ) : ℂ) • Q := by
  rw [blockCirculantBlock_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [circulantRoot_zero, one_pow, one_smul, ↓reduceIte]
  have hcongr : (∑ k ∈ Finset.univ.erase (0 : Fin n), (if k = 0 then P else Q)) =
      ∑ _k ∈ Finset.univ.erase (0 : Fin n), Q :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
    Finset.card_univ, Fintype.card_fin]
  congr 1; ext a c; simp

/-- Every nonzero-index reduced block of `completeBlockMatrix n P Q` over `ℂ` equals `P - Q`. -/
theorem blockCirculantBlock_complete_of_ne_zero {n : ℕ} [NeZero n] {α : Type*}
    (P Q : Matrix α α ℂ) {j : Fin n} (hj : j ≠ 0) :
    blockCirculantBlock (fun k : Fin n ↦ if k = 0 then P else Q) j = P - Q := by
  rw [blockCirculantBlock_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [Fin.val_zero, pow_zero, one_smul, ↓reduceIte]
  have hcongr : (∑ k ∈ Finset.univ.erase (0 : Fin n),
        (circulantRoot n j) ^ (k : ℕ) • (if k = 0 then P else Q)) =
      (∑ k ∈ Finset.univ.erase (0 : Fin n), (circulantRoot n j) ^ (k : ℕ)) • Q := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  have hgeom : (∑ k ∈ Finset.univ.erase (0 : Fin n), (circulantRoot n j) ^ (k : ℕ)) = -1 := by
    have htot := sum_circulantRoot_pow_eq_ite n j; simp only [hj, ↓reduceIte] at htot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
      Fin.val_zero, pow_zero] at htot
    exact eq_neg_of_add_eq_zero_right htot
  rw [hcongr, hgeom, neg_one_smul, sub_eq_add_neg]

/-- **Characteristic polynomial of a complex complete-type block matrix**:
`(completeBlockMatrix n P Q).charpoly = (P + (n - 1) • Q).charpoly * (P - Q).charpoly ^ (n - 1)`.
-/
theorem charpoly_completeBlockMatrix_complex (n : ℕ) [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (P Q : Matrix α α ℂ) :
    (completeBlockMatrix n P Q).charpoly =
      (P + ((n - 1 : ℕ) : ℂ) • Q).charpoly * (P - Q).charpoly ^ (n - 1) := by
  rw [completeBlockMatrix_eq_blockRowCirculant, charpoly_blockRowCirculant,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
    blockCirculantBlock_complete_zero]
  have hcongr : (∏ j ∈ Finset.univ.erase (0 : Fin n),
        (blockCirculantBlock (fun k : Fin n ↦ if k = 0 then P else Q) j).charpoly) =
      ∏ _j ∈ Finset.univ.erase (0 : Fin n), (P - Q).charpoly :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [blockCirculantBlock_complete_of_ne_zero P Q (Finset.mem_erase.mp hj).1]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
    Finset.card_univ, Fintype.card_fin]

/-- **Characteristic polynomial of a real complete-type block matrix**:
`(completeBlockMatrix n P Q).charpoly = (P + (n - 1) • Q).charpoly * (P - Q).charpoly ^ (n - 1)`.
-/
theorem charpoly_completeBlockMatrix_real (n : ℕ) [NeZero n] {α : Type*}
    [Fintype α] [DecidableEq α] (P Q : Matrix α α ℝ) :
    (completeBlockMatrix n P Q).charpoly =
      (P + ((n - 1 : ℕ) : ℝ) • Q).charpoly * (P - Q).charpoly ^ (n - 1) := by
  apply Polynomial.map_injective (Complex.ofRealHom : ℝ →+* ℂ) Complex.ofReal_injective
  rw [← Matrix.charpoly_map, Polynomial.map_mul, Polynomial.map_pow, ← Matrix.charpoly_map,
    ← Matrix.charpoly_map, completeBlockMatrix_map]
  have hadd : (P + ((n - 1 : ℕ) : ℝ) • Q).map Complex.ofRealHom =
      P.map Complex.ofReal + ((n - 1 : ℕ) : ℂ) • Q.map Complex.ofReal := by ext a c; simp
  have hsub : (P - Q).map Complex.ofRealHom = P.map Complex.ofReal - Q.map Complex.ofReal := by
    ext a c; simp
  change (completeBlockMatrix n (P.map Complex.ofReal) (Q.map Complex.ofReal)).charpoly = _
  rw [hadd, hsub]
  exact charpoly_completeBlockMatrix_complex n (P.map Complex.ofReal) (Q.map Complex.ofReal)

/-- Eigenvalue characterization for a complex complete-type block matrix when `2 ≤ n`. -/
theorem isRoot_charpoly_completeBlockMatrix_complex_iff {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] (P Q : Matrix α α ℂ) (μ : ℂ) :
    (completeBlockMatrix n P Q).charpoly.IsRoot μ ↔
      (P + ((n - 1 : ℕ) : ℂ) • Q).charpoly.IsRoot μ ∨ (P - Q).charpoly.IsRoot μ := by
  have : NeZero n := ⟨by omega⟩
  rw [charpoly_completeBlockMatrix_complex, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff (by omega)]; rfl

/-- Eigenvalue characterization for a real complete-type block matrix when `2 ≤ n`. -/
theorem isRoot_charpoly_completeBlockMatrix_real_iff {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] (P Q : Matrix α α ℝ) (μ : ℝ) :
    (completeBlockMatrix n P Q).charpoly.IsRoot μ ↔
      (P + ((n - 1 : ℕ) : ℝ) • Q).charpoly.IsRoot μ ∨ (P - Q).charpoly.IsRoot μ := by
  have : NeZero n := ⟨by omega⟩
  rw [charpoly_completeBlockMatrix_real, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff (by omega)]; rfl

end CompleteBlockMatrix

/-! ### 4. Vandermonde--Lagrange inverse identity -/

section VandermondeLagrange

/-- The `m × m` matrix whose `(i, j)` entry is the `X ^ i`-coefficient of the `j`-th Lagrange
basis polynomial `Lagrange.basis Finset.univ x j`. -/
noncomputable def lagrangeCoeffMatrix {m : ℕ} {K : Type*} [Field K] (x : Fin m → K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ x j).coeff i.val

theorem lagrangeCoeffMatrix_def {m : ℕ} {K : Type*} [Field K] (x : Fin m → K) :
    lagrangeCoeffMatrix x = Matrix.of fun i j ↦ (Lagrange.basis Finset.univ x j).coeff i.val := rfl

@[simp, grind =] theorem lagrangeCoeffMatrix_apply {m : ℕ} {K : Type*} [Field K]
    (x : Fin m → K) (i j : Fin m) :
    lagrangeCoeffMatrix x i j = (Lagrange.basis Finset.univ x j).coeff i.val := rfl

/-- **Vandermonde--Lagrange right inverse identity**: for injective `x : Fin m → K`,
`Matrix.vandermonde x * lagrangeCoeffMatrix x = 1`. -/
theorem vandermonde_mul_lagrangeCoeffMatrix {m : ℕ} {K : Type*} [Field K] {x : Fin m → K}
    (hx : Function.Injective x) :
    Matrix.vandermonde x * lagrangeCoeffMatrix x = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hdeg : (Lagrange.basis Finset.univ x j).natDegree < m := by
    rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt i.pos zero_lt_one
  have heval : (Lagrange.basis Finset.univ x j).eval (x i) =
      ∑ k : Fin m, x i ^ (k : ℕ) * (Lagrange.basis Finset.univ x j).coeff k.val := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [Matrix.vandermonde_apply, lagrangeCoeffMatrix_apply, ← heval]
  by_cases hij : i = j
  · subst hij; simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ i)]
  · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

/-- **Vandermonde--Lagrange left inverse identity**: for injective `x : Fin m → K`,
`lagrangeCoeffMatrix x * Matrix.vandermonde x = 1`. -/
theorem lagrangeCoeffMatrix_mul_vandermonde {m : ℕ} {K : Type*} [Field K] {x : Fin m → K}
    (hx : Function.Injective x) :
    lagrangeCoeffMatrix x * Matrix.vandermonde x = 1 :=
  mul_eq_one_comm.mp (vandermonde_mul_lagrangeCoeffMatrix hx)

/-- **Explicit inverse of the Vandermonde matrix**: `(Matrix.vandermonde x)⁻¹` equals
`lagrangeCoeffMatrix x` for injective `x : Fin m → K`. -/
theorem inv_vandermonde_eq_lagrangeCoeffMatrix {m : ℕ} {K : Type*} [Field K] {x : Fin m → K}
    (hx : Function.Injective x) :
    (Matrix.vandermonde x)⁻¹ = lagrangeCoeffMatrix x :=
  Matrix.inv_eq_right_inv (vandermonde_mul_lagrangeCoeffMatrix hx)

end VandermondeLagrange

end Matrix

/-! ### 5. Arithmetic--geometric finite sum identity -/

namespace Finset

/-- **Arithmetic--geometric finite sum identity**: over any field `K` and `r ≠ 1`,
`∑ k ∈ Finset.range n, (a + k * d) * r ^ k` equals
`(a + (n - 1) * d) * ((r ^ n - 1) / (r - 1)) - (d / (r - 1)) * ((r ^ n - 1) / (r - 1) - n)`. -/
theorem sum_arithmetic_mul_geom {K : Type*} [Field K] (a d r : K) (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a + (k : K) * d) * r ^ k =
      (a + ((n : K) - 1) * d) * ((r ^ n - 1) / (r - 1)) -
        (d / (r - 1)) * ((r ^ n - 1) / (r - 1) - (n : K)) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; field_simp [hr1]; ring

end Finset

/-! ### 6. Concrete `[Nontrivial]` and separation witnesses -/

namespace Matrix

section Witnesses

/-- Non-vacuity witness for `charpoly_completeBlockMatrix_real` on `Fin 3 × Fin 2`:
`P` and `Q` are non-commuting real `2 × 2` matrices whose complete-type `6 × 6` block matrix has
explicit factored characteristic polynomial `(X - 3)(X - 7)((X - 1)(X - 3)) ^ 2`. -/
theorem completeBlockMatrix_fin3_real_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![1, 3]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    P * Q ≠ Q * P ∧
      (completeBlockMatrix 3 P Q).charpoly =
        (Polynomial.X - 3) * (Polynomial.X - 7) * ((Polynomial.X - 1) * (Polynomial.X - 3)) ^ 2 ∧
      (completeBlockMatrix 3 P Q).charpoly.IsRoot 7 ∧
      (completeBlockMatrix 3 P Q).charpoly.IsRoot 1 ∧
      ¬ (completeBlockMatrix 3 P Q).charpoly.IsRoot 0 := by
  intro P Q
  have hnc : P * Q ≠ Q * P := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Q, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  have hadd : (P + ((3 - 1 : ℕ) : ℝ) • Q).charpoly = (Polynomial.X - 3) * (Polynomial.X - 7) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one,
      Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one.symm, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, P, Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; simp only [Polynomial.C_ofNat]; ring
  have hsub : (P - Q).charpoly = (Polynomial.X - 1) * (Polynomial.X - 3) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one,
      Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one.symm, Matrix.sub_apply, P, Q,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; simp only [Polynomial.C_ofNat]; ring
  refine ⟨hnc, by rw [charpoly_completeBlockMatrix_real 3 P Q, hadd, hsub], ?_, ?_, ?_⟩
  · rw [isRoot_charpoly_completeBlockMatrix_real_iff (by omega) P Q 7,
      Polynomial.IsRoot.def, hadd]; norm_num
  · rw [isRoot_charpoly_completeBlockMatrix_real_iff (by omega) P Q 1,
      Polynomial.IsRoot.def, hsub]; norm_num
  · rw [isRoot_charpoly_completeBlockMatrix_real_iff (by omega) P Q 0,
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, hadd, hsub]; norm_num

/-- Non-vacuity witness for Tee's odd real symmetric reduction on `Fin 3 × Fin 2` with a
non-symmetric off-diagonal generator `b 1`. -/
theorem blockRowCirculant_symm_odd_fin3_witness :
    let b : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![2, 1], ![1, 2]],
        Matrix.of ![![1, 2], ![0, -1]],
        Matrix.of ![![1, 0], ![2, -1]]]
    (b 1)ᵀ ≠ b 1 ∧ (blockRowCirculant b).IsSymm ∧
      ∀ j : Fin 3,
        (blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j).IsHermitian ∧
        blockCirculantBlock (fun k ↦ (b k).map Complex.ofReal) j =
          (b 0).map Complex.ofReal +
            ((circulantRoot 3 j) ^ 1 • (b 1).map Complex.ofReal +
              star ((circulantRoot 3 j) ^ 1) • ((b 1)ᵀ).map Complex.ofReal) := by
  intro b
  have hns : (b 1)ᵀ ≠ b 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.transpose_apply, b, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.of_apply] at h01
    norm_num at h01
  have hsym : (blockRowCirculant b).IsSymm := by
    rw [blockRowCirculant_isSymm_iff]; intro k
    fin_cases k <;> ext a c <;> fin_cases a <;> fin_cases c <;> simp [b, Matrix.transpose_apply]
  refine ⟨hns, hsym, fun j ↦ ⟨isHermitian_blockCirculantBlock_map_ofReal b hsym j, ?_⟩⟩
  have h := blockCirculantBlock_symm_odd (n := 3) (h := 2) (by omega) (by omega) b hsym j
  rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    show Fin.ofNat 3 1 = 1 from rfl] at h
  exact h

/-- Non-vacuity witness for `vandermonde_mul_lagrangeCoeffMatrix` on non-equispaced rational
nodes `![0, 1, 3] : Fin 3 → ℚ`. -/
theorem vandermonde_lagrange_fin3_rat_witness :
    let x : Fin 3 → ℚ := ![0, 1, 3]
    Function.Injective x ∧ Matrix.vandermonde x * lagrangeCoeffMatrix x = 1 ∧
      lagrangeCoeffMatrix x * Matrix.vandermonde x = 1 ∧
      (Matrix.vandermonde x)⁻¹ = lagrangeCoeffMatrix x := by
  intro x
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  exact ⟨hx, vandermonde_mul_lagrangeCoeffMatrix hx,
    lagrangeCoeffMatrix_mul_vandermonde hx, inv_vandermonde_eq_lagrangeCoeffMatrix hx⟩

/-- Concrete non-block-circulant witness on `Fin 2 × Fin 2` over `ℝ`. -/
theorem not_isBlockCirculant_fin2_witness :
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then 1 else 0
    ¬ IsBlockCirculant M ∧ ∀ b : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, M ≠ blockRowCirculant b := by
  intro M
  have hnot : ¬ IsBlockCirculant M := fun h ↦ by have h0 := h 0 0 1 0 0; simp [M] at h0
  exact ⟨hnot, fun b hb ↦ hnot (hb ▸ isBlockCirculant_blockRowCirculant b)⟩

end Witnesses

end Matrix

