/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Row-Circulant Matrix Algebras, DFT Diagonalization, and Γ-Dilation

This module develops the theory of `n × n` row-circulant matrix algebras, simultaneous unitary
discrete Fourier transform (DFT) diagonalization, and the `Γ`-dilation embedding into `n^2 × n^2`
row-circulant matrices under `namespace PaperLib.Matrix`:

1. **Row-circulant subalgebra and inverse-closedness**:
   - `PaperLib.Matrix.circulantSubalgebra`: the commutative unital subalgebra of `n × n`
     row-circulant matrices over a commutative ring `R`, shift-invariance and cyclic-shift
     commutativity characterizations, and inverse-closedness
     (`PaperLib.Matrix.isUnit_inv_mem_circulantSubalgebra`,
     `PaperLib.Matrix.inv_mem_circulantSubalgebra`).
2. **DFT eigenvalues, unitary DFT matrix, and simultaneous diagonalization**:
   - `PaperLib.Matrix.circulantEigenvalues` and `PaperLib.Matrix.dftUnitary`: the unitary DFT
     matrix `(unitaryDFT1D n)ᴴ`, simultaneous diagonalization
     `PaperLib.Matrix.dftUnitary_conjTranspose_mul_rowCirculant_mul`, spectral reconstruction
     `PaperLib.Matrix.rowCirculant_eq_dftUnitary_mul_diagonal_mul_conjTranspose`, and explicit
     `n = 2, 3` eigenvalue formulas.
3. **Γ-dilation, Hilbert–Schmidt adjoint, and 2×2 block decomposition**:
   - `PaperLib.Matrix.gammaCirculant` and `PaperLib.Matrix.gammaCirculantEquiv`: the `Γ`-dilation
     linear equivalence from `n × n` matrices onto `n^2 × n^2` row-circulant matrices, its
     Hilbert–Schmidt adjoint `PaperLib.Matrix.trace_conjTranspose_gammaCirculant_mul`, and the
     `n = 2` block decomposition into `2 × 2` Toeplitz blocks `Ψ₁₁` and `Ψ₂₂`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.circulantSubalgebra`: the commutative unital subalgebra of `n × n`
  row-circulant matrices over a commutative ring `R`.
* `PaperLib.Matrix.circulantEigenvalues`: the `k`-th DFT eigenvalue of `rowCirculant a`.
* `PaperLib.Matrix.dftUnitary`: the `n × n` unitary DFT matrix `(Matrix.unitaryDFT1D n)ᴴ`.
* `PaperLib.Matrix.gammaCirculant`: the `Γ`-dilation linear map `n × n` matrices to `n^2 × n^2`
  row-circulant matrices via row-major flattening.
* `PaperLib.Matrix.gammaCirculantEquiv`: the `Γ`-dilation linear equivalence onto
  `PaperLib.Matrix.circulantSubalgebra R (n * n)`.

## Main results

* `PaperLib.Matrix.mem_circulantSubalgebra_iff_shift`,
  `PaperLib.Matrix.mem_circulantSubalgebra_iff_commute_shift`: shift-invariance and cyclic-shift
  commutativity characterizations of row-circulant matrices.
* `PaperLib.Matrix.isUnit_inv_mem_circulantSubalgebra`,
  `PaperLib.Matrix.inv_mem_circulantSubalgebra`: inverse-closedness of `circulantSubalgebra`.
* `PaperLib.Matrix.dftUnitary_conjTranspose_mul_rowCirculant_mul`,
  `PaperLib.Matrix.rowCirculant_eq_dftUnitary_mul_diagonal_mul_conjTranspose`: simultaneous
  unitary DFT diagonalization and spectral reconstruction of complex row-circulant matrices.
* `PaperLib.Matrix.circulantEigenvalues_finTwo`, `PaperLib.Matrix.circulantEigenvalues_finThree`,
  `PaperLib.Matrix.circulantEigenvalues_finThree_explicit`: explicit `n = 2, 3` formulas.
* `PaperLib.Matrix.trace_conjTranspose_gammaCirculant_mul`: Hilbert–Schmidt adjoint of
  `gammaCirculant`.
* `PaperLib.Matrix.gammaCirculant_finTwo_eq_fromBlocks`: `2 × 2` block-circulant decomposition of
  `gammaCirculant 2 A`.

## References

* R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Now Publishers, 2005,
  doi:10.1561/9781933019680.
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 2006,
  doi:10.1007/3-540-32436-4.
* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).

## Tags

circulant matrix, row-circulant matrix, discrete Fourier transform, unitary diagonalization,
Gamma dilation, Hilbert-Schmidt adjoint
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Row-circulant subalgebra and inverse-closedness -/

section CirculantSubalgebra

private lemma rowCirculant_mul_rowCirculant {R : Type*} [CommSemiring R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * rowCirculant b = rowCirculant (circulant b *ᵥ a) := by
  rw [rowCirculant_def, rowCirculant_def,
    ← _root_.Matrix.transpose_mul (circulant b) (circulant a), Fin.circulant_mul, rowCirculant_def]

private lemma smul_one_eq_rowCirculant {R : Type*} [Semiring R] {n : ℕ} (r : R) :
    r • (1 : Matrix (Fin n) (Fin n) R) =
      rowCirculant (fun i : Fin n ↦ if i.val = 0 then r else 0) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) R) =
      circulant (fun i : Fin n ↦ if i.val = 0 then (1 : R) else 0) :=
    (Fin.circulant_ite R n).symm
  rw [rowCirculant_def]
  conv_lhs => rw [← transpose_one, h1, ← transpose_smul, ← circulant_smul]
  congr 2; ext i; simp [smul_eq_mul]

/-- The subalgebra of `n × n` row-circulant matrices over a commutative ring `R`. -/
@[expose] def circulantSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | ∃ a : Fin n → R, A = rowCirculant a}
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, rowCirculant_mul_rowCirculant a b⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (rowCirculant_add a b).symm⟩
  zero_mem' := ⟨0, rowCirculant_zero.symm⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact ⟨_, smul_one_eq_rowCirculant r⟩

/-- Definitional characterization of the carrier of `PaperLib.Matrix.circulantSubalgebra`. -/
theorem circulantSubalgebra_def (R : Type*) [CommRing R] (n : ℕ) :
    (circulantSubalgebra R n : Set (Matrix (Fin n) (Fin n) R)) =
      {A | ∃ a : Fin n → R, A = rowCirculant a} := rfl

/-- Membership characterization for `PaperLib.Matrix.circulantSubalgebra`. -/
@[grind =]
theorem mem_circulantSubalgebra_iff {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ circulantSubalgebra R n ↔ ∃ a : Fin n → R, A = rowCirculant a := Iff.rfl

/-- Every row-circulant matrix belongs to `PaperLib.Matrix.circulantSubalgebra`. -/
theorem rowCirculant_mem_circulantSubalgebra {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    rowCirculant a ∈ circulantSubalgebra R n := ⟨a, rfl⟩

/-- A matrix is row-circulant iff it is invariant under simultaneous cyclic shifts. -/
theorem mem_circulantSubalgebra_iff_shift {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ circulantSubalgebra R n ↔ ∀ i j k : Fin n, A (i + k) (j + k) = A i j := by
  rw [mem_circulantSubalgebra_iff]
  cases n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨Fin.elim0, Subsingleton.elim _ _⟩⟩
  | succ m =>
    refine ⟨by rintro ⟨a, rfl⟩ i j k; simp [rowCirculant_apply], fun h ↦ ⟨fun j ↦ A 0 j, ?_⟩⟩
    ext i j; rw [rowCirculant_apply]; simpa using h 0 (j - i) i

/-- For `n ≥ 1`, a matrix is row-circulant iff it commutes with every cyclic shift matrix. -/
theorem mem_circulantSubalgebra_iff_commute_shift {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ circulantSubalgebra R n ↔
      ∀ k : Fin n, Commute A (rowCirculant (Pi.single k (1 : R))) := by
  have hL (k i j : Fin n) : (rowCirculant (Pi.single k (1 : R)) * A) i j = A (i + k) j := by
    rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (i + k)]
    · simp [rowCirculant_apply]
    · intro m _ hm
      have hne : m - i ≠ k := fun h ↦ hm (by rw [← h, add_sub_cancel])
      simp [rowCirculant_apply, Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR (k i j : Fin n) : (A * rowCirculant (Pi.single k (1 : R))) i j = A i (j - k) := by
    rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (j - k)]
    · simp [rowCirculant_apply]
    · intro m _ hm
      have hne : j - m ≠ k := fun h ↦ hm (by rw [← h, sub_sub_cancel])
      simp [rowCirculant_apply, Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [mem_circulantSubalgebra_iff_shift]
  refine ⟨fun h k ↦ ?_, fun h i j k ↦ ?_⟩
  · rw [Commute, SemiconjBy]; ext i j; rw [hR, hL]; simpa using (h i (j - k) k).symm
  · have hk := congrFun (congrFun (h k).eq i) (j + k); rw [hR, hL] at hk; simpa using hk.symm

/-- Inverse-closedness of `PaperLib.Matrix.circulantSubalgebra`: the inverse of an invertible
row-circulant matrix over any commutative ring `R` is row-circulant. -/
theorem isUnit_inv_mem_circulantSubalgebra {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ circulantSubalgebra R n) (hu : IsUnit A) :
    (↑hu.unit⁻¹ : Matrix (Fin n) (Fin n) R) ∈ circulantSubalgebra R n := by
  cases n with
  | zero => exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  | succ m =>
    rw [mem_circulantSubalgebra_iff_commute_shift]
    intro k
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) R := rowCirculant (Pi.single k (1 : R))
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := ↑hu.unit⁻¹
    have hAS : A * S = S * A := by
      obtain ⟨a, rfl⟩ := (mem_circulantSubalgebra_iff).mp hA; exact rowCirculant_mul_comm a _
    change B * S = S * B
    calc B * S = B * S * (A * B) := by rw [hu.mul_val_inv, _root_.Matrix.mul_one]
      _ = B * (S * A) * B := by simp only [_root_.Matrix.mul_assoc]
      _ = (B * A) * S * B := by rw [← hAS]; simp only [_root_.Matrix.mul_assoc]
      _ = S * B := by rw [hu.val_inv_mul, _root_.Matrix.one_mul]

/-- The nonsingular inverse `A⁻¹` of any row-circulant matrix over a commutative ring (in
particular, over any field) is row-circulant. -/
theorem inv_mem_circulantSubalgebra {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ circulantSubalgebra R n) :
    A⁻¹ ∈ circulantSubalgebra R n := by
  by_cases hdet : IsUnit A.det
  · have hu : IsUnit A := (isUnit_iff_isUnit_det A).mpr hdet
    rw [show A⁻¹ = ↑hu.unit⁻¹ from
      left_inv_eq_right_inv (nonsing_inv_mul A hdet) hu.mul_val_inv]
    exact isUnit_inv_mem_circulantSubalgebra hA hu
  · rw [nonsing_inv_apply_not_isUnit A hdet]; exact zero_mem _

end CirculantSubalgebra

/-! ### DFT eigenvalues, unitary DFT matrix, and simultaneous diagonalization -/

section CirculantDFT

/-- The `k`-th DFT eigenvalue of a complex row-circulant matrix `rowCirculant a`. -/
@[expose] noncomputable def circulantEigenvalues {n : ℕ} (a : Fin n → ℂ) (k : Fin n) : ℂ :=
  ∑ j : Fin n,
    a j * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ))

/-- Definitional formula for `PaperLib.Matrix.circulantEigenvalues`. -/
theorem circulantEigenvalues_def {n : ℕ} (a : Fin n → ℂ) :
    circulantEigenvalues a = fun k ↦ ∑ j : Fin n, a j *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.circulantEigenvalues`. -/
@[grind =]
theorem circulantEigenvalues_apply {n : ℕ} (a : Fin n → ℂ) (k : Fin n) :
    circulantEigenvalues a k = ∑ j : Fin n, a j *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) := rfl

/-- The DFT eigenvalues of the zero vector vanish identically. -/
@[simp]
theorem circulantEigenvalues_zero {n : ℕ} :
    circulantEigenvalues (0 : Fin n → ℂ) = 0 := by ext k; simp [circulantEigenvalues_apply]

/-- `PaperLib.Matrix.circulantEigenvalues` preserves vector addition. -/
theorem circulantEigenvalues_add {n : ℕ} (a b : Fin n → ℂ) :
    circulantEigenvalues (a + b) = circulantEigenvalues a + circulantEigenvalues b := by
  ext k; simp [circulantEigenvalues_apply, add_mul, Finset.sum_add_distrib]

/-- `PaperLib.Matrix.circulantEigenvalues` preserves vector subtraction. -/
theorem circulantEigenvalues_sub {n : ℕ} (a b : Fin n → ℂ) :
    circulantEigenvalues (a - b) = circulantEigenvalues a - circulantEigenvalues b := by
  ext k; simp [circulantEigenvalues_apply, sub_mul, Finset.sum_sub_distrib]

/-- `PaperLib.Matrix.circulantEigenvalues` preserves vector negation. -/
theorem circulantEigenvalues_neg {n : ℕ} (a : Fin n → ℂ) :
    circulantEigenvalues (-a) = -circulantEigenvalues a := by
  ext k; simp [circulantEigenvalues_apply, Finset.sum_neg_distrib]

/-- `PaperLib.Matrix.circulantEigenvalues` commutes with complex scalar multiplication. -/
theorem circulantEigenvalues_smul {n : ℕ} (c : ℂ) (a : Fin n → ℂ) :
    circulantEigenvalues (c • a) = c • circulantEigenvalues a := by
  ext k; simp [circulantEigenvalues_apply, mul_assoc, Finset.mul_sum]

/-- Explicit formulas for the eigenvalues of a `2 × 2` complex row-circulant matrix. -/
theorem circulantEigenvalues_finTwo (a : Fin 2 → ℂ) :
    circulantEigenvalues a 0 = a 0 + a 1 ∧ circulantEigenvalues a 1 = a 0 - a 1 := by
  simp only [circulantEigenvalues_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 * ↑Real.pi * Complex.I * 0 * 0 / 2 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 1 * 0 / 2 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 0 * 1 / 2 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 1 * 1 / 2 : ℂ) = ↑Real.pi * Complex.I by ring,
    Complex.exp_zero, Complex.exp_pi_mul_I]
  exact ⟨by ring, by ring⟩

/-- Explicit exponential formulas for the eigenvalues of a `3 × 3` complex row-circulant matrix. -/
theorem circulantEigenvalues_finThree (a : Fin 3 → ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    circulantEigenvalues a 0 = a 0 + a 1 + a 2 ∧
    circulantEigenvalues a 1 = a 0 + a 1 * ω + a 2 * ω ^ 2 ∧
    circulantEigenvalues a 2 = a 0 + a 1 * ω ^ 2 + a 2 * ω := by
  intro ω
  simp only [circulantEigenvalues_apply, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 * ↑Real.pi * Complex.I * 0 * 0 / 3 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 1 * 0 / 3 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 2 * 0 / 3 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 0 * 1 / 3 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 1 * 1 / 3 : ℂ) = 2 * ↑Real.pi * Complex.I / 3 by ring,
    show (2 * ↑Real.pi * Complex.I * 2 * 1 / 3 : ℂ) =
      (2 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) by push_cast; ring,
    show (2 * ↑Real.pi * Complex.I * 0 * 2 / 3 : ℂ) = 0 by ring,
    show (2 * ↑Real.pi * Complex.I * 1 * 2 / 3 : ℂ) =
      (2 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) by push_cast; ring,
    show (2 * ↑Real.pi * Complex.I * 2 * 2 / 3 : ℂ) =
      2 * ↑Real.pi * Complex.I / 3 + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_zero, Complex.exp_natCast_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]
  exact ⟨by ring, by ring, by ring⟩

/-- Explicit radical formulas for the eigenvalues of a `3 × 3` complex row-circulant matrix. -/
theorem circulantEigenvalues_finThree_explicit (a : Fin 3 → ℂ) :
    let ω : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2
    let ωbar : ℂ := (-1 - Real.sqrt 3 * Complex.I) / 2
    circulantEigenvalues a 0 = a 0 + a 1 + a 2 ∧
    circulantEigenvalues a 1 = a 0 + a 1 * ω + a 2 * ωbar ∧
    circulantEigenvalues a 2 = a 0 + a 1 * ωbar + a 2 * ω := by
  have hω : Complex.exp (2 * Real.pi * Complex.I / 3) = (-1 + Real.sqrt 3 * Complex.I) / 2 := by
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring
  have hω2 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 =
      (-1 - Real.sqrt 3 * Complex.I) / 2 := by
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [hω, pow_two]; ring_nf; rw [h3, Complex.I_sq]; ring
  rcases circulantEigenvalues_finThree a with ⟨h0, h1, h2⟩
  rw [hω2] at h1 h2; rw [hω] at h1 h2; exact ⟨h0, h1, h2⟩

/-- The `n × n` unitary DFT matrix `dftUnitary n : Matrix.unitaryGroup (Fin n) ℂ`, defined as
`(Matrix.unitaryDFT1D n)ᴴ`, so that its `(j, k)` entry is `n^{-1/2} exp(2π i j k / n)`. -/
@[expose] noncomputable def dftUnitary (n : ℕ) [NeZero n] : _root_.Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(_root_.Matrix.unitaryDFT1D n)ᴴ, by
    rw [_root_.Matrix.mem_unitaryGroup_iff]
    change (_root_.Matrix.unitaryDFT1D n)ᴴ * ((_root_.Matrix.unitaryDFT1D n)ᴴ)ᴴ = 1
    rw [_root_.Matrix.conjTranspose_conjTranspose, _root_.Matrix.conjTranspose_mul_unitaryDFT1D]⟩

/-- Definitional characterization of `PaperLib.Matrix.dftUnitary` as `(unitaryDFT1D n)ᴴ`. -/
theorem dftUnitary_def (n : ℕ) [NeZero n] :
    (dftUnitary n : Matrix (Fin n) (Fin n) ℂ) = (_root_.Matrix.unitaryDFT1D n)ᴴ := rfl

/-- Entrywise formula for `PaperLib.Matrix.dftUnitary`. -/
@[simp, grind =]
theorem dftUnitary_apply (n : ℕ) [NeZero n] (j k : Fin n) :
    (dftUnitary n : Matrix (Fin n) (Fin n) ℂ) j k = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) := by
  rw [dftUnitary_def, conjTranspose_apply, unitaryDFT1D_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]; ring

private lemma exp_two_pi_I_mul_div_add (n : ℕ) [NeZero n] (a b k : Fin n) :
    Complex.exp
        (2 * Real.pi * Complex.I * (((a + b : Fin n).val : ℂ) * (k.val : ℂ)) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set q : ℕ := (a.val + b.val) / n
  have hdiv : a.val + b.val = (a + b).val + q * n := by
    rw [Fin.val_add, mul_comm q n]; exact (Nat.mod_add_div (a.val + b.val) n).symm
  have hcast : ((a + b : Fin n).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (q : ℂ) * (n : ℂ) := by
    exact_mod_cast (by linarith [hdiv] : ((a + b).val : ℤ) = a.val + b.val - q * n)
  rw [hcast, ← Complex.exp_add]
  have hexp :
      2 * ↑Real.pi * Complex.I * (((a.val : ℂ) + (b.val : ℂ) - (q : ℂ) * (n : ℂ)) *
          (k.val : ℂ)) / (n : ℂ) =
        (2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / (n : ℂ) +
          2 * ↑Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (n : ℂ)) +
          ((-((q * k.val : ℕ) : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp [hn]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Simultaneous DFT diagonalization of row-circulant matrices**:
`(dftUnitary n)ᴴ * rowCirculant a * dftUnitary n = diagonal (circulantEigenvalues a)`. -/
theorem dftUnitary_conjTranspose_mul_rowCirculant_mul {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    ((dftUnitary n : Matrix (Fin n) (Fin n) ℂ)ᴴ) * rowCirculant a *
        (dftUnitary n : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (circulantEigenvalues a) := by
  let U : Matrix (Fin n) (Fin n) ℂ := dftUnitary n
  have hmul : rowCirculant a * U = U * diagonal (circulantEigenvalues a) := by
    ext i k
    rw [_root_.Matrix.mul_diagonal, _root_.Matrix.mul_apply, circulantEigenvalues_apply,
      Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply, rowCirculant_apply, U]
    rw [dftUnitary_apply, dftUnitary_apply]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((j - i : Fin n).val : ℂ) * (k.val : ℂ) /
              (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (n : ℂ)) := by
      conv_lhs => rw [(sub_add_cancel j i).symm]
      simpa only [mul_assoc] using exp_two_pi_I_mul_div_add n (j - i) i k
    rw [hexp]; ring
  have hU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using
      (_root_.Matrix.mem_unitaryGroup_iff'.mp (dftUnitary n).property)
  rw [_root_.Matrix.mul_assoc, hmul, ← _root_.Matrix.mul_assoc, hU, _root_.Matrix.one_mul]

/-- Spectral reconstruction of a complex row-circulant matrix via
`PaperLib.Matrix.dftUnitary`. -/
theorem rowCirculant_eq_dftUnitary_mul_diagonal_mul_conjTranspose {n : ℕ} [NeZero n]
    (a : Fin n → ℂ) :
    rowCirculant a = (dftUnitary n : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (circulantEigenvalues a) * ((dftUnitary n : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := dftUnitary n
  have hU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using
      (_root_.Matrix.mem_unitaryGroup_iff.mp (dftUnitary n).property)
  calc rowCirculant a = (U * Uᴴ) * rowCirculant a * (U * Uᴴ) := by
        rw [hU, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
    _ = U * (Uᴴ * rowCirculant a * U) * Uᴴ := by simp only [_root_.Matrix.mul_assoc]
    _ = U * diagonal (circulantEigenvalues a) * Uᴴ := by
        rw [dftUnitary_conjTranspose_mul_rowCirculant_mul]

end CirculantDFT

/-! ### Γ-dilation, Hilbert–Schmidt adjoint, and 2×2 block decomposition -/

section GammaCirculant

/-- The `Γ`-dilation linear map embedding `n × n` matrices into `n^2 × n^2` row-circulant
matrices by flattening `A` row-major via `finProdFinEquiv.symm`. -/
@[expose] def gammaCirculant (n : ℕ) {R : Type*} [Semiring R] :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin (n * n)) (Fin (n * n)) R where
  toFun A := rowCirculant (fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Matrix.gammaCirculant` as a `rowCirculant` matrix. -/
theorem gammaCirculant_def (n : ℕ) {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) :
    gammaCirculant n A =
      rowCirculant (fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.gammaCirculant`. -/
@[grind =]
theorem gammaCirculant_apply (n : ℕ) {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (p q : Fin (n * n)) :
    gammaCirculant n A p q =
      A (finProdFinEquiv.symm (q - p)).1 (finProdFinEquiv.symm (q - p)).2 := rfl

/-- Every `gammaCirculant n A` lies in `PaperLib.Matrix.circulantSubalgebra R (n * n)`. -/
theorem gammaCirculant_mem_circulantSubalgebra (n : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    gammaCirculant n A ∈ circulantSubalgebra R (n * n) := rowCirculant_mem_circulantSubalgebra _

/-- The `Γ`-dilation linear equivalence from `n × n` matrices onto
`PaperLib.Matrix.circulantSubalgebra R (n * n)`. -/
@[expose] def gammaCirculantEquiv (n : ℕ) {R : Type*} [CommRing R] :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] circulantSubalgebra R (n * n) where
  toFun A := ⟨gammaCirculant n A, gammaCirculant_mem_circulantSubalgebra n A⟩
  invFun C := _root_.Matrix.of fun i j ↦ C.val ⟨0, Nat.mul_pos i.pos i.pos⟩ (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    have : NeZero (n * n) := ⟨(Nat.mul_pos i.pos i.pos).ne'⟩
    have h0 : (⟨0, Nat.mul_pos i.pos i.pos⟩ : Fin (n * n)) = 0 := rfl
    simp [h0, gammaCirculant_apply]
  right_inv C := by
    apply Subtype.ext; rcases C with ⟨_, c, rfl⟩; ext p q
    have : NeZero (n * n) := ⟨p.pos.ne'⟩
    dsimp only; rw [gammaCirculant_apply, _root_.Matrix.of_apply]
    change rowCirculant c 0 (finProdFinEquiv (finProdFinEquiv.symm (q - p))) = rowCirculant c p q
    rw [finProdFinEquiv.apply_symm_apply, rowCirculant_apply, rowCirculant_apply, sub_zero]

/-- Coercion of `PaperLib.Matrix.gammaCirculantEquiv n A` to a matrix equals
`PaperLib.Matrix.gammaCirculant n A`. -/
@[grind =]
theorem coe_gammaCirculantEquiv (n : ℕ) {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (gammaCirculantEquiv n A : Matrix (Fin (n * n)) (Fin (n * n)) R) = gammaCirculant n A := rfl

/-- Entrywise evaluation of the inverse `(PaperLib.Matrix.gammaCirculantEquiv n).symm`. -/
theorem gammaCirculantEquiv_symm_apply (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (C : circulantSubalgebra R (n * n)) (i j : Fin n) :
    (gammaCirculantEquiv n).symm C i j = C.val 0 (finProdFinEquiv (i, j)) := rfl

/-- **Hilbert–Schmidt adjoint of `gammaCirculant`**:
`((gammaCirculant n A)ᴴ * rowCirculant c).trace = (Aᴴ * ((n * n : ℂ) • M)).trace`,
where `M i j = c (finProdFinEquiv (i, j))`. -/
theorem trace_conjTranspose_gammaCirculant_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin (n * n) → ℂ) :
    ((gammaCirculant n A)ᴴ * rowCirculant c).trace =
      (Aᴴ * ((n * n : ℂ) • _root_.Matrix.of fun i j ↦ c (finProdFinEquiv (i, j)))).trace := by
  cases n with
  | zero => simp
  | succ m =>
    have hnn : NeZero ((m + 1) * (m + 1)) :=
      ⟨(Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)).ne'⟩
    simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, _root_.Matrix.mul_apply,
      conjTranspose_apply, gammaCirculant_apply, rowCirculant_apply]
    rw [Finset.sum_comm]
    have hcol (q : Fin ((m + 1) * (m + 1))) :
        ∑ p : Fin ((m + 1) * (m + 1)),
          star (A (finProdFinEquiv.symm (p - q)).1 (finProdFinEquiv.symm (p - q)).2) *
            c (p - q) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (A i j) * c (finProdFinEquiv (i, j)) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Equiv.subRight q) _ (fun k ↦
        star (A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * c k)
        fun _ ↦ rfl).trans ?_
      refine (finProdFinEquiv.sum_comp fun k ↦
        star (A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * c k).symm.trans ?_
      exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by simp
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [_root_.Matrix.smul_apply, _root_.Matrix.of_apply, smul_eq_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit `2 × 2` block decomposition of `gammaCirculant 2 A` into `2 × 2` Toeplitz blocks
`Ψ₁₁` and `Ψ₂₂` as a block-circulant matrix `[[Ψ₁₁, Ψ₂₂], [Ψ₂₂, Ψ₁₁]]`. -/
theorem gammaCirculant_finTwo_eq_fromBlocks {R : Type*} [Semiring R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    let Ψ₁₁ : Matrix (Fin 2) (Fin 2) R :=
      _root_.Matrix.of fun i j ↦ match i, j with
        | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 1, 0 => A 1 1 | 1, 1 => A 0 0
    let Ψ₂₂ : Matrix (Fin 2) (Fin 2) R :=
      _root_.Matrix.of fun i j ↦ match i, j with
        | 0, 0 => A 1 0 | 0, 1 => A 1 1 | 1, 0 => A 0 1 | 1, 1 => A 1 0
    _root_.Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (gammaCirculant 2 A) =
      _root_.Matrix.fromBlocks Ψ₁₁ Ψ₂₂ Ψ₂₂ Ψ₁₁ := by
  intro Ψ₁₁ Ψ₂₂
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl

end GammaCirculant

end PaperLib.Matrix
