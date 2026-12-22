/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Unitary Overlap Matrices, Ruhe's Trace Inequalities, and the Bushell–Trustrum Bound

For finite-dimensional Hermitian matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops:
1. The unitary overlap matrix `PaperLib.Matrix.unitaryOverlapMatrix U V` with entrywise squared
   moduli `‖(Uᴴ * V) i j‖ ^ 2`, its transposition and identity laws, row/column sum identities,
   and double stochasticity (`doublyStochastic ℝ n`).
2. The spectral trace overlap identity for pairs of unitarily diagonalized real-spectrum matrices.
3. Rearrangement and Birkhoff–von Neumann bilinear trace bounds for antitone and monotone
   sequences on `Fin m`.
4. Reality of `tr(A * B)` for Hermitian `A, B`, Ruhe's lower and upper Hermitian trace
   inequalities, and the Bushell–Trustrum inverse-product trace lower bound for positive-definite
   matrices.
5. Private `Fin 2` witnesses demonstrating attainment and strict separation for Ruhe's and
   Bushell–Trustrum's bounds, together with a private complex-phase witness showing why the squared
   modulus `‖(Uᴴ * V) i j‖ ^ 2` cannot be replaced by the algebraic square `((Uᴴ * V) i j) ^ 2`.

All results are proved under standard Lean axioms.

## Main declarations

- **Unitary overlap matrix (`UnitaryOverlap`)**: `PaperLib.Matrix.unitaryOverlapMatrix`,
  `PaperLib.Matrix.unitaryOverlapMatrix_def`, `PaperLib.Matrix.unitaryOverlapMatrix_apply`,
  `PaperLib.Matrix.unitaryOverlapMatrix_nonneg`, `PaperLib.Matrix.unitaryOverlapMatrix_transpose`,
  `PaperLib.Matrix.unitaryOverlapMatrix_self`, `PaperLib.Matrix.sum_row_unitaryOverlapMatrix`,
  `PaperLib.Matrix.sum_col_unitaryOverlapMatrix`,
  `PaperLib.Matrix.unitaryOverlapMatrix_mem_doublyStochastic`.
- **Spectral trace overlap (`SpectralTraceOverlap`)**:
  `PaperLib.Matrix.trace_mul_diagonal_unitary_eq_ofReal_sum_unitaryOverlap`,
  `PaperLib.Matrix.re_trace_mul_diagonal_unitary_eq_sum_unitaryOverlap`,
  `PaperLib.Matrix.re_trace_mul_diagonal_same_unitary`.
- **Rearrangement & Birkhoff–von Neumann (`BirkhoffRearrangement`)**:
  `PaperLib.Matrix.sum_mul_comp_perm_le_of_antitone`,
  `PaperLib.Matrix.sum_mul_le_sum_mul_comp_perm_of_antitone_monotone`,
  `PaperLib.Matrix.sum_mul_rev_le_sum_mul_comp_perm_of_antitone`,
  `PaperLib.Matrix.sum_doublyStochastic_mul_le_of_antitone`,
  `PaperLib.Matrix.sum_mul_le_sum_doublyStochastic_of_antitone_monotone`,
  `PaperLib.Matrix.sum_mul_rev_le_sum_doublyStochastic_of_antitone`.
- **Ruhe & Bushell–Trustrum (`RuheBushellTrustrum`)**:
  `PaperLib.Matrix.IsHermitian.trace_mul_eq_ofReal_re`,
  `PaperLib.Matrix.IsHermitian.sum_eigenvalues₀_mul_eigenvaluesInc_le_re_trace_mul`,
  `PaperLib.Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul`,
  `PaperLib.Matrix.PosDef.sum_eigenvalues₀_div_le_re_trace_inv_mul`,
  `PaperLib.Matrix.PosDef.sum_eigenvalues₀_div_le_re_trace_mul_inv`.

## References

- A. Horn, *Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix*,
  Amer. J. Math. (1954), `doi:10.2307/2372705`.
- A. Ruhe, *Perturbation bounds for means of eigenvalues and invariant subspaces*,
  BIT Numer. Math. (1970), `doi:10.1007/bf01934203`.
- T. Ando, *Majorization, doubly stochastic matrices, and comparison of eigenvalues*,
  Linear Algebra Appl. (1989), `doi:10.1016/0024-3795(89)90580-6`.
- R. Bhatia, *Matrix Analysis*, Springer, New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* Andreas A. Bock, Martin S. Andersen, *A New Matrix Truncation Method for Improving Approximate
  Factorisation Preconditioners*, arXiv:2312.06417 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Unitary Overlap Matrix -/

section UnitaryOverlap

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The **unitary overlap matrix** of two square matrices `U, V : Matrix n n 𝕜`, with entries
`‖(Uᴴ * V) i j‖ ^ 2`. When `U` and `V` are unitary, this matrix is doubly stochastic
(orthostochastic). -/
@[expose] noncomputable def unitaryOverlapMatrix (U V : Matrix n n 𝕜) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ‖(Uᴴ * V) i j‖ ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.unitaryOverlapMatrix`. -/
theorem unitaryOverlapMatrix_def (U V : Matrix n n 𝕜) :
    unitaryOverlapMatrix U V = Matrix.of fun i j ↦ ‖(Uᴴ * V) i j‖ ^ 2 := rfl

/-- Entrywise formula for `PaperLib.Matrix.unitaryOverlapMatrix`. -/
@[simp, grind =]
theorem unitaryOverlapMatrix_apply (U V : Matrix n n 𝕜) (i j : n) :
    unitaryOverlapMatrix U V i j = ‖(Uᴴ * V) i j‖ ^ 2 := rfl

/-- Every entry of a unitary overlap matrix is nonnegative. -/
theorem unitaryOverlapMatrix_nonneg (U V : Matrix n n 𝕜) (i j : n) :
    0 ≤ unitaryOverlapMatrix U V i j :=
  sq_nonneg _

/-- Transposing the unitary overlap matrix swaps its two matrix arguments. -/
theorem unitaryOverlapMatrix_transpose (U V : Matrix n n 𝕜) :
    (unitaryOverlapMatrix U V)ᵀ = unitaryOverlapMatrix V U := by
  ext i j
  have hentry : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
    have hconj : (Uᴴ * V)ᴴ = Vᴴ * U := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← hconj, conjTranspose_apply]
  rw [transpose_apply, unitaryOverlapMatrix_apply, unitaryOverlapMatrix_apply, hentry, norm_star]

section Unitary

variable [DecidableEq n]

/-- The overlap matrix of a unitary matrix with itself is the identity matrix. -/
theorem unitaryOverlapMatrix_self (U : unitaryGroup n 𝕜) :
    unitaryOverlapMatrix (U : Matrix n n 𝕜) (U : Matrix n n 𝕜) = 1 := by
  ext i j
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  rw [unitaryOverlapMatrix_apply, hU, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Every row of the unitary overlap matrix of two unitary matrices sums to `1`. -/
theorem sum_row_unitaryOverlapMatrix (U V : unitaryGroup n 𝕜) (i : n) :
    ∑ j : n, unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j = 1 := by
  set W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)
  have hWW : W * Wᴴ = 1 := by
    have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
    have hV : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := Unitary.coe_mul_star_self V
    calc W * Wᴴ = (U : Matrix n n 𝕜)ᴴ * ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) *
            (U : Matrix n n 𝕜) := by
          simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  have hcast :
      ((∑ j : n, unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j : ℝ) : 𝕜) =
        ((1 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum, RCLike.ofReal_one]
    calc ∑ j : n, ((unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j : ℝ) : 𝕜)
        = ∑ j : n, W i j * Wᴴ j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [unitaryOverlapMatrix_apply]
          change ((‖W i j‖ ^ 2 : ℝ) : 𝕜) = W i j * Wᴴ j i
          rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      _ = (W * Wᴴ) i i := (Matrix.mul_apply (M := W) (N := Wᴴ) (i := i) (k := i)).symm
      _ = 1 := by rw [hWW, Matrix.one_apply_eq]
  exact RCLike.ofReal_injective hcast

/-- Every column of the unitary overlap matrix of two unitary matrices sums to `1`. -/
theorem sum_col_unitaryOverlapMatrix (U V : unitaryGroup n 𝕜) (j : n) :
    ∑ i : n, unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j = 1 := by
  have hswap : ∀ i : n,
      unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j =
        unitaryOverlapMatrix (V : Matrix n n 𝕜) (U : Matrix n n 𝕜) j i := fun i ↦ by
    rw [← unitaryOverlapMatrix_transpose, transpose_apply]
  simp_rw [hswap]
  exact sum_row_unitaryOverlapMatrix V U j

/-- The unitary overlap matrix of two unitary matrices is doubly stochastic. -/
theorem unitaryOverlapMatrix_mem_doublyStochastic (U V : unitaryGroup n 𝕜) :
    unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) ∈ doublyStochastic ℝ n :=
  mem_doublyStochastic_iff_sum.mpr
    ⟨unitaryOverlapMatrix_nonneg _ _,
      sum_row_unitaryOverlapMatrix U V,
      sum_col_unitaryOverlapMatrix U V⟩

end Unitary

end UnitaryOverlap

/-! ### 2. Spectral Trace Overlap Identity -/

section SpectralTraceOverlap

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Spectral trace overlap identity**: for unitarily diagonalized matrices
`B = U * diag(b) * Uᴴ` and `A = V * diag(a) * Vᴴ` with real spectra `a, b`, the trace
`tr(B * A)` is real and equals the bilinear overlap sum
`∑ i, ∑ j, unitaryOverlapMatrix U V i j * (b i * a j)`. -/
theorem trace_mul_diagonal_unitary_eq_ofReal_sum_unitaryOverlap
    (U V : unitaryGroup n 𝕜) (a b : n → ℝ) :
    ((U : Matrix n n 𝕜) * diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ *
      ((V : Matrix n n 𝕜) * diagonal (fun j ↦ (a j : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)).trace =
      ((∑ i, ∑ j, unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j *
        (b i * a j) : ℝ) : 𝕜) := by
  set W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)
  have hWconj : Wᴴ = (V : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose]
  have htr :
      ((U : Matrix n n 𝕜) * diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ *
        ((V : Matrix n n 𝕜) * diagonal (fun j ↦ (a j : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)).trace =
        (diagonal (fun i ↦ (b i : 𝕜)) * W * diagonal (fun j ↦ (a j : 𝕜)) * Wᴴ).trace := by
    have hassoc :
        (U : Matrix n n 𝕜) * diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ *
          ((V : Matrix n n 𝕜) * diagonal (fun j ↦ (a j : 𝕜)) * (V : Matrix n n 𝕜)ᴴ) =
          (U : Matrix n n 𝕜) *
            (diagonal (fun i ↦ (b i : 𝕜)) * W * diagonal (fun j ↦ (a j : 𝕜)) *
              (V : Matrix n n 𝕜)ᴴ) := by
      simp only [W, Matrix.mul_assoc]
    rw [hassoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← hWconj,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [htr, Matrix.trace, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply, RCLike.star_def,
    unitaryOverlapMatrix_apply]
  change (b i : 𝕜) * W i j * (a j : 𝕜) * (starRingEnd 𝕜) (W i j) =
    ((‖W i j‖ ^ 2 * (b i * a j) : ℝ) : 𝕜)
  calc (b i : 𝕜) * W i j * (a j : 𝕜) * (starRingEnd 𝕜) (W i j)
      = (W i j * (starRingEnd 𝕜) (W i j)) * ((b i : 𝕜) * (a j : 𝕜)) := by ring
    _ = ((‖W i j‖ ^ 2 * (b i * a j) : ℝ) : 𝕜) := by
        rw [RCLike.mul_conj]; push_cast; rfl

/-- Real-part form of
`PaperLib.Matrix.trace_mul_diagonal_unitary_eq_ofReal_sum_unitaryOverlap`. -/
theorem re_trace_mul_diagonal_unitary_eq_sum_unitaryOverlap
    (U V : unitaryGroup n 𝕜) (a b : n → ℝ) :
    RCLike.re ((U : Matrix n n 𝕜) * diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ *
      ((V : Matrix n n 𝕜) * diagonal (fun j ↦ (a j : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)).trace =
      ∑ i, ∑ j, unitaryOverlapMatrix (U : Matrix n n 𝕜) (V : Matrix n n 𝕜) i j * (b i * a j) := by
  rw [trace_mul_diagonal_unitary_eq_ofReal_sum_unitaryOverlap, RCLike.ofReal_re]

/-- Simultaneous-diagonalization specialization (`U = V`) of the spectral trace overlap identity. -/
theorem re_trace_mul_diagonal_same_unitary (U : unitaryGroup n 𝕜) (a b : n → ℝ) :
    RCLike.re ((U : Matrix n n 𝕜) * diagonal (fun i ↦ (b i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ *
      ((U : Matrix n n 𝕜) * diagonal (fun j ↦ (a j : 𝕜)) * (U : Matrix n n 𝕜)ᴴ)).trace =
      ∑ i, b i * a i := by
  rw [re_trace_mul_diagonal_unitary_eq_sum_unitaryOverlap, unitaryOverlapMatrix_self]
  simp [Matrix.one_apply]

end SpectralTraceOverlap

/-! ### 3. Rearrangement and Birkhoff–von Neumann Bilinear Bounds -/

section BirkhoffRearrangement

/-- **Upper rearrangement inequality** for two antitone real sequences on `Fin m`. -/
theorem sum_mul_comp_perm_le_of_antitone {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (σ : Equiv.Perm (Fin m)) :
    ∑ i, a (σ i) * b i ≤ ∑ i, a i * b i :=
  (ha.monovary hb).sum_comp_perm_mul_le_sum_mul

/-- **Lower rearrangement inequality** for an antitone sequence paired with a monotone sequence
on `Fin m`. -/
theorem sum_mul_le_sum_mul_comp_perm_of_antitone_monotone {m : ℕ} {a c : Fin m → ℝ}
    (ha : Antitone a) (hc : Monotone c) (σ : Equiv.Perm (Fin m)) :
    ∑ i, a i * c i ≤ ∑ i, a (σ i) * c i :=
  (ha.antivary hc).sum_mul_le_sum_comp_perm_mul

/-- **Reversed-pairing lower rearrangement inequality** for two antitone real sequences on
`Fin m`. -/
theorem sum_mul_rev_le_sum_mul_comp_perm_of_antitone {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (σ : Equiv.Perm (Fin m)) :
    ∑ i, a i * b i.rev ≤ ∑ i, a (σ i) * b i := by
  have hc : Monotone (fun i : Fin m ↦ b i.rev) := fun _ _ hij ↦ hb (Fin.rev_le_rev.mpr hij)
  have h := sum_mul_le_sum_mul_comp_perm_of_antitone_monotone ha hc (Fin.revPerm.trans σ)
  refine h.trans_eq ?_
  simpa only [Equiv.trans_apply, Fin.revPerm_apply] using
    Equiv.sum_comp Fin.revPerm (fun j : Fin m ↦ a (σ j) * b j)

private lemma exists_convex_perm_sum_eq {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T ∈ doublyStochastic ℝ (Fin m)) (a b : Fin m → ℝ) :
    ∃ w : Equiv.Perm (Fin m) → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∑ i, ∑ j, T i j * (a j * b i) = ∑ σ, w σ * ∑ i, a (σ i) * b i := by
  obtain ⟨w, hw₀, hw₁, hTeq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hT
  refine ⟨w, hw₀, hw₁, ?_⟩
  have hlin : ∑ i, ∑ j, T i j * (a j * b i) = b ⬝ᵥ (T *ᵥ a) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, ← hTeq, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, permMatrix_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (b i) (a (σ i))

/-- **Birkhoff–von Neumann upper bilinear bound**: averaging against a doubly stochastic matrix
cannot exceed the aligned pairing of two antitone real sequences. -/
theorem sum_doublyStochastic_mul_le_of_antitone {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T ∈ doublyStochastic ℝ (Fin m)) {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) :
    ∑ i, ∑ j, T i j * (a j * b i) ≤ ∑ i, a i * b i := by
  obtain ⟨w, hw₀, hw₁, heq⟩ := exists_convex_perm_sum_eq hT a b
  rw [heq]
  calc ∑ σ, w σ * ∑ i, a (σ i) * b i
      ≤ ∑ σ, w σ * ∑ i, a i * b i :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (sum_mul_comp_perm_le_of_antitone ha hb σ) (hw₀ σ)
    _ = (∑ σ, w σ) * ∑ i, a i * b i := (Finset.sum_mul _ _ _).symm
    _ = ∑ i, a i * b i := by rw [hw₁, one_mul]

/-- **Birkhoff–von Neumann lower bilinear bound** for an antitone sequence paired with a monotone
sequence. -/
theorem sum_mul_le_sum_doublyStochastic_of_antitone_monotone {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T ∈ doublyStochastic ℝ (Fin m))
    {a c : Fin m → ℝ} (ha : Antitone a) (hc : Monotone c) :
    ∑ i, a i * c i ≤ ∑ i, ∑ j, T i j * (a j * c i) := by
  obtain ⟨w, hw₀, hw₁, heq⟩ := exists_convex_perm_sum_eq hT a c
  rw [heq]
  calc ∑ i, a i * c i
      = (∑ σ, w σ) * ∑ i, a i * c i := by rw [hw₁, one_mul]
    _ = ∑ σ, w σ * ∑ i, a i * c i := Finset.sum_mul _ _ _
    _ ≤ ∑ σ, w σ * ∑ i, a (σ i) * c i :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left
            (sum_mul_le_sum_mul_comp_perm_of_antitone_monotone ha hc σ) (hw₀ σ)

/-- **Birkhoff–von Neumann reversed-pairing lower bilinear bound** for two antitone real
sequences. -/
theorem sum_mul_rev_le_sum_doublyStochastic_of_antitone {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T ∈ doublyStochastic ℝ (Fin m))
    {a b : Fin m → ℝ} (ha : Antitone a) (hb : Antitone b) :
    ∑ i, a i * b i.rev ≤ ∑ i, ∑ j, T i j * (a j * b i) := by
  obtain ⟨w, hw₀, hw₁, heq⟩ := exists_convex_perm_sum_eq hT a b
  rw [heq]
  calc ∑ i, a i * b i.rev
      = (∑ σ, w σ) * ∑ i, a i * b i.rev := by rw [hw₁, one_mul]
    _ = ∑ σ, w σ * ∑ i, a i * b i.rev := Finset.sum_mul _ _ _
    _ ≤ ∑ σ, w σ * ∑ i, a (σ i) * b i :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (sum_mul_rev_le_sum_mul_comp_perm_of_antitone ha hb σ) (hw₀ σ)

end BirkhoffRearrangement

/-! ### 4. Ruhe's Hermitian Trace Inequalities and the Bushell–Trustrum Bound -/

section RuheBushellTrustrum

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The trace of the product of two Hermitian matrices is real. -/
theorem IsHermitian.trace_mul_eq_ofReal_re {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((RCLike.re (A * B).trace : ℝ) : 𝕜) := by
  have hconj : (starRingEnd 𝕜) (A * B).trace = (A * B).trace := by
    rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

section SpectralBounds

variable [DecidableEq n]

private lemma exists_doublyStochastic_re_trace_mul_eq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ T ∈ doublyStochastic ℝ (Fin (Fintype.card n)),
      RCLike.re (A * B).trace =
        ∑ i, ∑ j, T i j * (hA.eigenvalues₀ j * hB.eigenvalues₀ i) := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let T₀ : Matrix n n ℝ :=
    unitaryOverlapMatrix (hB.eigenvectorUnitary : Matrix n n 𝕜)
      (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hT₀ : T₀ ∈ doublyStochastic ℝ n :=
    unitaryOverlapMatrix_mem_doublyStochastic hB.eigenvectorUnitary hA.eigenvectorUnitary
  refine ⟨T₀.reindex e.symm e.symm, reindex_mem_doublyStochastic hT₀, ?_⟩
  have hAeq : A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun j ↦ (hA.eigenvalues j : 𝕜)) * (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hA.spectral_theorem
  have hBeq : B = (hB.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hB.eigenvalues i : 𝕜)) * (hB.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hB.spectral_theorem
  have htr : RCLike.re (A * B).trace =
      ∑ i : n, ∑ j : n, T₀ i j * (hB.eigenvalues i * hA.eigenvalues j) := by
    rw [trace_mul_comm]
    conv_lhs => rw [hBeq, hAeq]
    exact re_trace_mul_diagonal_unitary_eq_sum_unitaryOverlap
      hB.eigenvectorUnitary hA.eigenvectorUnitary hA.eigenvalues hB.eigenvalues
  rw [htr, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heA : hA.eigenvalues (e j) = hA.eigenvalues₀ j := hA.eigenvalues_apply_equivOfCardEq j
  have heB : hB.eigenvalues (e i) = hB.eigenvalues₀ i := hB.eigenvalues_apply_equivOfCardEq i
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, heA, heB]
  ring

/-- **Ruhe's lower Hermitian trace inequality**:
`∑ i, λᵢ↓(A) * λᵢ↑(B) ≤ Re tr(A * B)` for Hermitian matrices `A, B`. -/
theorem IsHermitian.sum_eigenvalues₀_mul_eigenvaluesInc_le_re_trace_mul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * hB.eigenvaluesInc i ≤
      RCLike.re (A * B).trace := by
  obtain ⟨T, hT, htr⟩ := exists_doublyStochastic_re_trace_mul_eq hA hB
  rw [htr]
  simpa only [IsHermitian.eigenvaluesInc_def] using
    sum_mul_rev_le_sum_doublyStochastic_of_antitone hT
      hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone

/-- **Ruhe's upper Hermitian trace inequality**:
`Re tr(A * B) ≤ ∑ i, λᵢ↓(A) * λᵢ↓(B)` for Hermitian matrices `A, B`. -/
theorem IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤
      ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * hB.eigenvalues₀ i := by
  obtain ⟨T, hT, htr⟩ := exists_doublyStochastic_re_trace_mul_eq hA hB
  rw [htr]
  exact sum_doublyStochastic_mul_le_of_antitone hT hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone

/-- **Bushell–Trustrum inverse-product trace lower bound** (`A * B⁻¹` form): for positive-definite
matrices `A, B`, `∑ i, λᵢ↓(A) / λᵢ↓(B) ≤ Re tr(A * B⁻¹)`. -/
theorem PosDef.sum_eigenvalues₀_div_le_re_trace_mul_inv {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∑ i : Fin (Fintype.card n),
        hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i ≤
      RCLike.re (A * B⁻¹).trace := by
  have h := IsHermitian.sum_eigenvalues₀_mul_eigenvaluesInc_le_re_trace_mul
    hA.isHermitian hB.inv.isHermitian
  simpa only [hB.eigenvaluesInc_inv, div_eq_mul_inv] using h

/-- **Bushell–Trustrum inverse-product trace lower bound** (`B⁻¹ * A` form): for positive-definite
matrices `A, B`, `∑ i, λᵢ↓(A) / λᵢ↓(B) ≤ Re tr(B⁻¹ * A)`. -/
theorem PosDef.sum_eigenvalues₀_div_le_re_trace_inv_mul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∑ i : Fin (Fintype.card n),
        hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i ≤
      RCLike.re (B⁻¹ * A).trace := by
  rw [trace_mul_comm]
  exact PosDef.sum_eigenvalues₀_div_le_re_trace_mul_inv hA hB

end SpectralBounds

end RuheBushellTrustrum

/-! ### 5. Private Concrete `Fin 2` Witnesses -/

section HermitianTraceWitnesses

private lemma eigenvalues₀_diagonal_antitone_real {k : ℕ} {d : Fin k → ℝ} (hd : Antitone d)
    (hD : (diagonal d).IsHermitian) (i : Fin (Fintype.card (Fin k))) :
    hD.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin k) i) := by
  have hmono : Monotone (-d) := fun _ _ hij ↦ neg_le_neg (hd hij)
  have hnegEq : -(diagonal d) = diagonal (-d) := by
    ext a b; simp only [Matrix.neg_apply, diagonal_apply, Pi.neg_apply]; split_ifs <;> simp
  have hnegHerm : (diagonal (-d)).IsHermitian := isHermitian_diagonal (-d)
  have hstep : hD.neg.eigenvaluesInc i = (-d) (Fin.cast (Fintype.card_fin k) i) := by
    rw [hD.neg.eigenvaluesInc_congr hnegEq hnegHerm]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hnegHerm.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono i
  have hrev := hD.eigenvaluesInc_neg i
  rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hrev
  simp only [Pi.neg_apply] at hstep
  linarith

private lemma sum_fin_card_two {f : Fin (Fintype.card (Fin 2)) → ℝ} :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two]
  rfl

/-- **Attainment witness on `Fin 2`**: `A = diag(4, 1)` and `B = diag(2, 1)` attain equality in
both Ruhe's upper trace inequality and the Bushell–Trustrum inverse-product lower bound. -/
private theorem ruhe_bushellTrustrum_attainment_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      RCLike.re (A * B).trace =
        ∑ i, hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i ∧
      ∑ i, hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i =
        RCLike.re (B⁻¹ * A).trace ∧
      ∑ i, hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i =
        RCLike.re (A * B⁻¹).trace := by
  dsimp only
  let dA : Fin 2 → ℝ := ![4, 1]
  let dB : Fin 2 → ℝ := ![2, 1]
  have hA : (diagonal dA).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dA]
  have hB : (diagonal dB).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dB]
  have hAanti : Antitone dA := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dA]
  have hBanti : Antitone dB := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dB]
  have heA : ∀ i, hA.isHermitian.eigenvalues₀ i = dA (Fin.cast (Fintype.card_fin 2) i) :=
    eigenvalues₀_diagonal_antitone_real hAanti hA.isHermitian
  have heB : ∀ i, hB.isHermitian.eigenvalues₀ i = dB (Fin.cast (Fintype.card_fin 2) i) :=
    eigenvalues₀_diagonal_antitone_real hBanti hB.isHermitian
  have hinvB : (diagonal dB)⁻¹ = diagonal ![1 / 2, 1] :=
    inv_eq_right_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i; fin_cases i <;> norm_num [dB])
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · rw [sum_fin_card_two]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real]
    norm_num
  · rw [sum_fin_card_two, hinvB]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real]
    norm_num
  · rw [sum_fin_card_two, hinvB]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real]
    norm_num

/-- **Strict separation witness on `Fin 2`**: `A = diag(4, 1)` and `B = diag(1, 2)` attain
Ruhe's lower trace inequality while strictly separating Ruhe's upper bound and the
Bushell–Trustrum inverse-product lower bound. -/
private theorem ruhe_bushellTrustrum_strict_separation_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      ∑ i, hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvaluesInc i =
        RCLike.re (A * B).trace ∧
      RCLike.re (A * B).trace <
        ∑ i, hA.isHermitian.eigenvalues₀ i * hB.isHermitian.eigenvalues₀ i ∧
      ∑ i, hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i <
        RCLike.re (B⁻¹ * A).trace ∧
      ∑ i, hA.isHermitian.eigenvalues₀ i / hB.isHermitian.eigenvalues₀ i <
        RCLike.re (A * B⁻¹).trace := by
  dsimp only
  let dA : Fin 2 → ℝ := ![4, 1]
  let dB : Fin 2 → ℝ := ![1, 2]
  have hA : (diagonal dA).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dA]
  have hB : (diagonal dB).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dB]
  have hAanti : Antitone dA := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dA]
  have hBmono : Monotone dB := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dB]
  have heA : ∀ i, hA.isHermitian.eigenvalues₀ i = dA (Fin.cast (Fintype.card_fin 2) i) :=
    eigenvalues₀_diagonal_antitone_real hAanti hA.isHermitian
  have heBinc : ∀ i, hB.isHermitian.eigenvaluesInc i = dB (Fin.cast (Fintype.card_fin 2) i) :=
    fun i ↦ by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        hB.isHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) hBmono i
  have heB : ∀ i, hB.isHermitian.eigenvalues₀ i = dB (Fin.cast (Fintype.card_fin 2) i.rev) :=
    fun i ↦ by rw [← hB.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, heBinc]
  have hinvB : (diagonal dB)⁻¹ = diagonal ![1, 1 / 2] :=
    inv_eq_right_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i; fin_cases i <;> norm_num [dB])
  refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin_card_two]
    simp only [heA, heBinc, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real]
    norm_num
  · rw [sum_fin_card_two]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real, Fin.rev]
    norm_num
  · rw [sum_fin_card_two, hinvB]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real, Fin.rev]
    norm_num
  · rw [sum_fin_card_two, hinvB]
    simp only [heA, heB, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, dA, dB,
      RCLike.re_to_real, Fin.rev]
    norm_num

/-- **Complex phase witness on `Fin 2`**: for `U = 1` and `V = i • 1`, both matrices are unitary
and `unitaryOverlapMatrix U V = 1 ∈ doublyStochastic ℝ (Fin 2)`, whereas the un-conjugated
algebraic square `((Uᴴ * V) 0 0) ^ 2` equals `-1`. -/
private theorem unitaryOverlapMatrix_complex_phase_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I : ℂ) • 1
    U ∈ unitaryGroup (Fin 2) ℂ ∧ V ∈ unitaryGroup (Fin 2) ℂ ∧
      unitaryOverlapMatrix U V = 1 ∧
      unitaryOverlapMatrix U V ∈ doublyStochastic ℝ (Fin 2) ∧
      ((Uᴴ * V) 0 0) ^ 2 = -1 := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 2) ℂ := 1
  let V : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I : ℂ) • 1
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _
  have hV : V ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    simp [V, smul_smul, Matrix.one_apply]
  have hOV : unitaryOverlapMatrix U V = 1 := by
    ext i j
    rw [unitaryOverlapMatrix_apply]
    simp only [U, V, conjTranspose_one, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  exact ⟨hU, hV, hOV, unitaryOverlapMatrix_mem_doublyStochastic ⟨U, hU⟩ ⟨V, hV⟩, by simp⟩

end HermitianTraceWitnesses

end PaperLib.Matrix
