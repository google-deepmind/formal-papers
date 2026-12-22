module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Matrices, Prony Toeplitz Matrices, and Exponential-Sum Rank

This module develops finite rectangular Hankel matrices `PaperLib.Matrix.hankel`, Prony Toeplitz
matrices `PaperLib.Matrix.pronyToeplitz`, and exponential-sum sequences `PaperLib.Matrix.expSumSeq`
over semirings, commutative rings, and fields:

- **Hankel and Prony Toeplitz API**: entrywise `@[simp, grind =]` evaluation, definitional
  expansions, linearity (`0`, `+`, `-`, `•`), Hankel transpose symmetry, column-reversal
  equivalence `(pronyToeplitz m n b) = (hankel m n b).submatrix id Fin.rev` (yielding
  `(pronyToeplitz m n b).rank = (hankel m n b).rank`), and window congruence on
  `Set.Iio (m + n - 1)`.
- **Vandermonde factorization and determinant**: rectangular factorization
  `hankel r s (expSumSeq α z) = V_r(z)ᵀ * diagonal α * V_s(z)` over any commutative ring and
  exact determinant `(∏ m, α m) * (∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)) ^ 2`.
- **Kronecker–Prony rank theorem and 1D Toeplitz kernel**: over any field `K`, if `z : Fin M → K`
  is injective and every amplitude `α m` is nonzero, then `(hankel R R (expSumSeq α z)).rank = M`
  for all `M ≤ R`, `(pronyToeplitz M (M + 1) (expSumSeq α z)).rank = M`, and
  `Module.finrank K (LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin) = 1`.

## Main definitions

- `PaperLib.Matrix.hankel`: the `m × n` Hankel matrix of a sequence `b : ℕ → R`.
- `PaperLib.Matrix.pronyToeplitz`: the `m × n` Prony Toeplitz matrix of a sequence `b : ℕ → R`.
- `PaperLib.Matrix.expSumSeq`: the exponential-sum sequence `k ↦ ∑ m, α m * z m ^ k`.

## Main results

- `PaperLib.Matrix.hankel_transpose`, `PaperLib.Matrix.hankel_eq_of_eqOn`,
  `PaperLib.Matrix.pronyToeplitz_eq_hankel_submatrix_rev`,
  `PaperLib.Matrix.rank_pronyToeplitz_eq_rank_hankel`, `PaperLib.Matrix.hankel_submatrix_castLE`.
- `PaperLib.Matrix.hankel_expSumSeq_eq`, `PaperLib.Matrix.det_hankel_expSumSeq`,
  `PaperLib.Matrix.det_hankel_expSumSeq_ne_zero`, `PaperLib.Matrix.rank_hankel_expSumSeq_le`,
  `PaperLib.Matrix.rank_hankel_expSumSeq_eq_of_le`, `PaperLib.Matrix.rank_hankel_expSumSeq_eq`,
  `PaperLib.Matrix.rank_pronyToeplitz_expSumSeq`,
  `PaperLib.Matrix.finrank_ker_pronyToeplitz_expSumSeq`.

## References

- G. Beylkin and L. Monzón, *On approximation of functions by exponential sums*, Appl. Comput.
  Harmon. Anal. **19** (2005), no. 1, 17–48, `doi:10.1016/j.acha.2005.01.003`.
- M. R. Osborne and G. K. Smyth, *A modified Prony algorithm for exponential function fitting*,
  SIAM J. Sci. Comput. **16** (1995), no. 1, 119–138, `doi:10.1137/0916008`.
- D. Potts and M. Tasche, *Parameter estimation for exponential sums by approximate Prony method*,
  Signal Processing **90** (2010), no. 5, 1631–1642, `doi:10.1016/j.sigpro.2009.11.012`.
- J. R. Partington, *An Introduction to Hankel Operators*, Cambridge University Press, 1989,
  `doi:10.1017/cbo9780511623769`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
* Ayush Bhandari, *Back in the US-SR: Unlimited Sampling and Sparse Super-Resolution with its
  Hardware Validation*, arXiv:2207.13230 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Hankel and Prony Toeplitz Matrices -/

section HankelAndPronyToeplitz

/-- The `m × n` Hankel matrix associated with a sequence `b : ℕ → R`, with `(i, j)`-th entry
`b (i.1 + j.1)`. -/
@[expose]
def hankel (m n : ℕ) {R : Type*} (b : ℕ → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ b (i.val + j.val)

/-- Definitional expansion of `PaperLib.Matrix.hankel`. -/
theorem hankel_def (m n : ℕ) {R : Type*} (b : ℕ → R) :
    hankel m n b = Matrix.of fun i j ↦ b (i.val + j.val) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankel`. -/
@[simp, grind =]
theorem hankel_apply (m n : ℕ) {R : Type*} (b : ℕ → R) (i : Fin m) (j : Fin n) :
    hankel m n b i j = b (i.val + j.val) :=
  rfl

/-- The `m × n` Prony Toeplitz matrix associated with a sequence `b : ℕ → R`, with `(i, j)`-th
entry `b (n - 1 + i.1 - j.1)`. -/
@[expose]
def pronyToeplitz (m n : ℕ) {R : Type*} (b : ℕ → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ b (n - 1 + i.val - j.val)

/-- Definitional expansion of `PaperLib.Matrix.pronyToeplitz`. -/
theorem pronyToeplitz_def (m n : ℕ) {R : Type*} (b : ℕ → R) :
    pronyToeplitz m n b = Matrix.of fun i j ↦ b (n - 1 + i.val - j.val) :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.pronyToeplitz`. -/
@[simp, grind =]
theorem pronyToeplitz_apply (m n : ℕ) {R : Type*} (b : ℕ → R) (i : Fin m) (j : Fin n) :
    pronyToeplitz m n b i j = b (n - 1 + i.val - j.val) :=
  rfl

/-- The Hankel matrix of the zero sequence vanishes. -/
@[simp]
theorem hankel_zero (m n : ℕ) {R : Type*} [Zero R] :
    hankel m n (0 : ℕ → R) = 0 :=
  rfl

/-- `PaperLib.Matrix.hankel` is additive in the generating sequence. -/
theorem hankel_add (m n : ℕ) {R : Type*} [Add R] (b₁ b₂ : ℕ → R) :
    hankel m n (b₁ + b₂) = hankel m n b₁ + hankel m n b₂ :=
  rfl

/-- `PaperLib.Matrix.hankel` commutes with negation of the generating sequence. -/
theorem hankel_neg (m n : ℕ) {R : Type*} [Neg R] (b : ℕ → R) :
    hankel m n (-b) = -hankel m n b :=
  rfl

/-- `PaperLib.Matrix.hankel` commutes with subtraction of generating sequences. -/
theorem hankel_sub (m n : ℕ) {R : Type*} [Sub R] (b₁ b₂ : ℕ → R) :
    hankel m n (b₁ - b₂) = hankel m n b₁ - hankel m n b₂ :=
  rfl

/-- `PaperLib.Matrix.hankel` is equivariant with respect to scalar multiplication. -/
theorem hankel_smul (m n : ℕ) {S R : Type*} [SMul S R] (c : S) (b : ℕ → R) :
    hankel m n (c • b) = c • hankel m n b :=
  rfl

/-- The Prony Toeplitz matrix of the zero sequence vanishes. -/
@[simp]
theorem pronyToeplitz_zero (m n : ℕ) {R : Type*} [Zero R] :
    pronyToeplitz m n (0 : ℕ → R) = 0 :=
  rfl

/-- `PaperLib.Matrix.pronyToeplitz` is additive in the generating sequence. -/
theorem pronyToeplitz_add (m n : ℕ) {R : Type*} [Add R] (b₁ b₂ : ℕ → R) :
    pronyToeplitz m n (b₁ + b₂) = pronyToeplitz m n b₁ + pronyToeplitz m n b₂ :=
  rfl

/-- `PaperLib.Matrix.pronyToeplitz` commutes with negation of the generating sequence. -/
theorem pronyToeplitz_neg (m n : ℕ) {R : Type*} [Neg R] (b : ℕ → R) :
    pronyToeplitz m n (-b) = -pronyToeplitz m n b :=
  rfl

/-- `PaperLib.Matrix.pronyToeplitz` commutes with subtraction of generating sequences. -/
theorem pronyToeplitz_sub (m n : ℕ) {R : Type*} [Sub R] (b₁ b₂ : ℕ → R) :
    pronyToeplitz m n (b₁ - b₂) = pronyToeplitz m n b₁ - pronyToeplitz m n b₂ :=
  rfl

/-- `PaperLib.Matrix.pronyToeplitz` is equivariant with respect to scalar multiplication. -/
theorem pronyToeplitz_smul (m n : ℕ) {S R : Type*} [SMul S R] (c : S) (b : ℕ → R) :
    pronyToeplitz m n (c • b) = c • pronyToeplitz m n b :=
  rfl

/-- Transposing an `m × n` Hankel matrix yields the `n × m` Hankel matrix of the same
sequence. -/
@[simp]
theorem hankel_transpose (m n : ℕ) {R : Type*} (b : ℕ → R) :
    (hankel m n b)ᵀ = hankel n m b := by
  ext i j
  simp [Nat.add_comm]

/-- Two sequences agreeing on `Set.Iio (m + n - 1)` define the same `m × n` Hankel matrix. -/
theorem hankel_eq_of_eqOn {m n : ℕ} {R : Type*} {b₁ b₂ : ℕ → R}
    (h : Set.EqOn b₁ b₂ (Set.Iio (m + n - 1))) :
    hankel m n b₁ = hankel m n b₂ := by
  ext i j
  exact h (by simp only [Set.mem_Iio]; omega)

/-- Two sequences agreeing on `Set.Iio (m + n - 1)` define the same `m × n` Prony Toeplitz
matrix. -/
theorem pronyToeplitz_eq_of_eqOn {m n : ℕ} {R : Type*} {b₁ b₂ : ℕ → R}
    (h : Set.EqOn b₁ b₂ (Set.Iio (m + n - 1))) :
    pronyToeplitz m n b₁ = pronyToeplitz m n b₂ := by
  ext i j
  exact h (by simp only [Set.mem_Iio]; omega)

/-- Reversing the column order transforms an `m × n` Hankel matrix into the `m × n` Prony
Toeplitz matrix of the same sequence. -/
theorem pronyToeplitz_eq_hankel_submatrix_rev (m n : ℕ) {R : Type*} (b : ℕ → R) :
    pronyToeplitz m n b = (hankel m n b).submatrix id Fin.rev := by
  ext i j
  simp only [pronyToeplitz_apply, submatrix_apply, id_eq, hankel_apply, Fin.val_rev]
  congr 1
  omega

/-- Reversing the columns of an `m × n` Prony Toeplitz matrix recovers the `m × n` Hankel
matrix of the same sequence. -/
theorem hankel_eq_pronyToeplitz_submatrix_rev (m n : ℕ) {R : Type*} (b : ℕ → R) :
    hankel m n b = (pronyToeplitz m n b).submatrix id Fin.rev := by
  ext i j
  simp only [hankel_apply, submatrix_apply, id_eq, pronyToeplitz_apply, Fin.val_rev]
  congr 1
  omega

/-- Over any commutative semiring, the `m × n` Prony Toeplitz matrix and `m × n` Hankel matrix
of a sequence have the same rank. -/
theorem rank_pronyToeplitz_eq_rank_hankel (m n : ℕ) {R : Type*} [CommSemiring R]
    (b : ℕ → R) :
    (pronyToeplitz m n b).rank = (hankel m n b).rank := by
  have h : pronyToeplitz m n b =
      (hankel m n b).submatrix (Equiv.refl (Fin m)) Fin.revPerm := by
    ext i j
    simp only [pronyToeplitz_apply, submatrix_apply, Equiv.refl_apply, Fin.revPerm_apply,
      hankel_apply, Fin.val_rev]
    congr 1
    omega
  rw [h, Matrix.rank_submatrix]

/-- For `r ≤ r'` and `s ≤ s'`, the `r × s` Hankel matrix is a leading submatrix of the
`r' × s'` Hankel matrix. -/
theorem hankel_submatrix_castLE {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s')
    {R : Type*} (b : ℕ → R) :
    (hankel r' s' b).submatrix (Fin.castLE hr) (Fin.castLE hs) = hankel r s b := by
  ext i j
  simp

end HankelAndPronyToeplitz

/-! ### 2. Exponential-Sum Sequences, Factorization, Determinant, and Rank -/

section ExpSumSeq

/-- The exponential-sum sequence `k ↦ ∑ m : Fin M, α m * z m ^ k` generated by amplitudes
`α : Fin M → R` and nodes `z : Fin M → R`. -/
@[expose]
def expSumSeq {M : ℕ} {R : Type*} [Semiring R] (α z : Fin M → R) (k : ℕ) : R :=
  ∑ m : Fin M, α m * z m ^ k

/-- Definitional expansion of `PaperLib.Matrix.expSumSeq`. -/
theorem expSumSeq_def {M : ℕ} {R : Type*} [Semiring R] (α z : Fin M → R) (k : ℕ) :
    expSumSeq α z k = ∑ m : Fin M, α m * z m ^ k :=
  rfl

/-- Evaluation of `PaperLib.Matrix.expSumSeq` at index `k`. -/
@[simp, grind =]
theorem expSumSeq_apply {M : ℕ} {R : Type*} [Semiring R] (α z : Fin M → R) (k : ℕ) :
    expSumSeq α z k = ∑ m : Fin M, α m * z m ^ k :=
  rfl

/-- An exponential sum with zero terms vanishes identically. -/
theorem expSumSeq_zero_dim {R : Type*} [Semiring R] (α z : Fin 0 → R) (k : ℕ) :
    expSumSeq α z k = 0 := by
  simp

/-- An exponential sum with identically zero amplitudes vanishes. -/
theorem expSumSeq_zero_left {M : ℕ} {R : Type*} [Semiring R] (z : Fin M → R) (k : ℕ) :
    expSumSeq (0 : Fin M → R) z k = 0 := by
  simp

/-- `PaperLib.Matrix.expSumSeq` is additive in the amplitude vector. -/
theorem expSumSeq_add_left {M : ℕ} {R : Type*} [Semiring R] (α₁ α₂ z : Fin M → R) (k : ℕ) :
    expSumSeq (α₁ + α₂) z k = expSumSeq α₁ z k + expSumSeq α₂ z k := by
  simp only [expSumSeq_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `PaperLib.Matrix.expSumSeq` scales linearly in the amplitude vector. -/
theorem expSumSeq_smul_left {M : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (α z : Fin M → R) (k : ℕ) :
    expSumSeq (c • α) z k = c * expSumSeq α z k := by
  simp only [expSumSeq_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Shifting an exponential-sum sequence by `s` steps scales each amplitude `α m` by
`z m ^ s`. -/
theorem expSumSeq_shift {M : ℕ} {R : Type*} [CommSemiring R]
    (α z : Fin M → R) (s k : ℕ) :
    expSumSeq α z (s + k) = expSumSeq (fun m ↦ α m * z m ^ s) z k := by
  simp only [expSumSeq_apply, pow_add, mul_assoc]

/-- Rectangular Vandermonde factorization of the `r × s` Hankel matrix of `expSumSeq α z`
over a commutative ring. -/
theorem hankel_expSumSeq_eq {M : ℕ} {R : Type*} [CommRing R]
    (r s : ℕ) (α z : Fin M → R) :
    hankel r s (expSumSeq α z) =
      (Matrix.of fun i : Fin r ↦ fun m : Fin M ↦ z m ^ i.val) *
        Matrix.diagonal α *
        (Matrix.of fun m : Fin M ↦ fun j : Fin s ↦ z m ^ j.val) := by
  ext i j
  simp only [hankel_apply, expSumSeq_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.of_apply]
  ring

/-- Shifted-window Hankel matrix of `expSumSeq α z` as a Hankel matrix with scaled amplitudes
`m ↦ α m * z m ^ t`. -/
theorem hankel_shift_expSumSeq {M : ℕ} {R : Type*} [CommSemiring R]
    (r s t : ℕ) (α z : Fin M → R) :
    hankel r s (fun k ↦ expSumSeq α z (t + k)) =
      hankel r s (expSumSeq (fun m ↦ α m * z m ^ t) z) := by
  ext i j
  simp only [hankel_apply, expSumSeq_shift]

/-- Shifted-window Prony Toeplitz matrix of `expSumSeq α z` as a Prony Toeplitz matrix with
scaled amplitudes `m ↦ α m * z m ^ t`. -/
theorem pronyToeplitz_shift_expSumSeq {M : ℕ} {R : Type*} [CommSemiring R]
    (r s t : ℕ) (α z : Fin M → R) :
    pronyToeplitz r s (fun k ↦ expSumSeq α z (t + k)) =
      pronyToeplitz r s (expSumSeq (fun m ↦ α m * z m ^ t) z) := by
  ext i j
  simp only [pronyToeplitz_apply, expSumSeq_shift]

/-- Exact determinant formula for the `M × M` Hankel matrix of `expSumSeq α z` over a
commutative ring. -/
theorem det_hankel_expSumSeq {M : ℕ} {R : Type*} [CommRing R] (α z : Fin M → R) :
    (hankel M M (expSumSeq α z)).det =
      (∏ m : Fin M, α m) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (z j - z i)) ^ 2 := by
  have hfac := hankel_expSumSeq_eq M M α z
  have hL : (Matrix.of fun i : Fin M ↦ fun m : Fin M ↦ z m ^ i.val) =
      (Matrix.vandermonde z)ᵀ := by
    ext i m
    simp [Matrix.vandermonde_apply]
  have hR : (Matrix.of fun m : Fin M ↦ fun j : Fin M ↦ z m ^ j.val) =
      Matrix.vandermonde z := by
    ext m j
    simp [Matrix.vandermonde_apply]
  rw [hfac, hL, hR, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_vandermonde]
  ring

/-- Exact determinant formula for the `t`-shifted `M × M` Hankel matrix of `expSumSeq α z`
over a commutative ring. -/
theorem det_hankel_shift_expSumSeq {M : ℕ} {R : Type*} [CommRing R]
    (t : ℕ) (α z : Fin M → R) :
    (hankel M M (fun k ↦ expSumSeq α z (t + k))).det =
      (∏ m : Fin M, α m * z m ^ t) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (z j - z i)) ^ 2 := by
  rw [hankel_shift_expSumSeq, det_hankel_expSumSeq]

/-- Over a field, the `M × M` Hankel matrix of `expSumSeq α z` has nonzero determinant when
the nodes `z` are pairwise distinct and all amplitudes `α m` are nonzero. -/
theorem det_hankel_expSumSeq_ne_zero {M : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    (hankel M M (expSumSeq α z)).det ≠ 0 := by
  rw [det_hankel_expSumSeq]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα m) ?_
  refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hj).ne')

/-- Over a field, the rank of any `r × s` Hankel matrix of an `M`-term exponential sum is at
most `M`. -/
theorem rank_hankel_expSumSeq_le {M : ℕ} {K : Type*} [Field K]
    (r s : ℕ) (α z : Fin M → K) :
    (hankel r s (expSumSeq α z)).rank ≤ M := by
  rw [hankel_expSumSeq_eq]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))

/-- Over a field, if `M ≤ r`, `M ≤ s`, `z : Fin M → K` is injective, and `α m ≠ 0` for all
`m`, then the `r × s` Hankel matrix of `expSumSeq α z` has rank `M`. -/
theorem rank_hankel_expSumSeq_eq_of_le {M r s : ℕ} {K : Type*} [Field K]
    {α z : Fin M → K} (hr : M ≤ r) (hs : M ≤ s)
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    (hankel r s (expSumSeq α z)).rank = M := by
  refine le_antisymm (rank_hankel_expSumSeq_le r s α z) ?_
  have hsub : (hankel r s (expSumSeq α z)).submatrix (Fin.castLE hr) (Fin.castLE hs) =
      hankel M M (expSumSeq α z) :=
    hankel_submatrix_castLE hr hs (expSumSeq α z)
  have hfull : (hankel M M (expSumSeq α z)).rank = M := by
    simpa using Matrix.rank_of_det_ne_zero (det_hankel_expSumSeq_ne_zero hz hα)
  calc
    M = (hankel M M (expSumSeq α z)).rank := hfull.symm
    _ = ((hankel r s (expSumSeq α z)).submatrix (Fin.castLE hr) (Fin.castLE hs)).rank := by
      rw [hsub]
    _ ≤ (hankel r s (expSumSeq α z)).rank := Matrix.rank_submatrix_le _ _ _

/-- **Kronecker–Prony rank theorem.** Over a field, if `M ≤ R`, the nodes `z : Fin M → K` are
pairwise distinct, and all amplitudes `α m` are nonzero, then the `R × R` Hankel matrix of
`expSumSeq α z` has rank `M`. -/
theorem rank_hankel_expSumSeq_eq {M R : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hMR : M ≤ R) (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    (hankel R R (expSumSeq α z)).rank = M :=
  rank_hankel_expSumSeq_eq_of_le hMR hMR hz hα

/-- Over a field, if the nodes `z : Fin M → K` are pairwise distinct and all amplitudes `α m`
are nonzero, then the `M × (M + 1)` Prony Toeplitz matrix of `expSumSeq α z` has rank
`M`. -/
theorem rank_pronyToeplitz_expSumSeq {M : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    (pronyToeplitz M (M + 1) (expSumSeq α z)).rank = M := by
  rw [rank_pronyToeplitz_eq_rank_hankel]
  exact rank_hankel_expSumSeq_eq_of_le le_rfl (Nat.le_succ M) hz hα

/-- Over a field, if the nodes `z : Fin M → K` are pairwise distinct and all amplitudes `α m`
are nonzero, then the kernel of the `M × (M + 1)` Prony Toeplitz matrix of `expSumSeq α z`
has dimension `1`. -/
theorem finrank_ker_pronyToeplitz_expSumSeq {M : ℕ} {K : Type*} [Field K] {α z : Fin M → K}
    (hz : Function.Injective z) (hα : ∀ m, α m ≠ 0) :
    Module.finrank K
      (LinearMap.ker (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin) = 1 := by
  have hrk := rank_pronyToeplitz_expSumSeq hz hα
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (pronyToeplitz M (M + 1) (expSumSeq α z)).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hrk, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

end ExpSumSeq

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Non-vacuity witness over `ℚ`: for `M = 2`, `α = ![1, 2]`, and `z = ![1, 3]`, the `2 × 2`
-- Hankel determinant is `8`, the `N × N` Hankel matrix has rank `2` for every `N ≥ 2`, the
-- `2 × 3` Prony Toeplitz matrix has rank `2` and `1`-dimensional kernel, and `![1, -4, 3]` lies
-- in its kernel.
private theorem hankel_expSumSeq_nonvacuity_witness :
    let α : Fin 2 → ℚ := ![1, 2]
    let z : Fin 2 → ℚ := ![1, 3]
    (hankel 2 2 (expSumSeq α z)).det = 8 ∧
      (∀ N : ℕ, 2 ≤ N → (hankel N N (expSumSeq α z)).rank = 2) ∧
      (pronyToeplitz 2 3 (expSumSeq α z)).rank = 2 ∧
      Module.finrank ℚ
        (LinearMap.ker (pronyToeplitz 2 3 (expSumSeq α z)).mulVecLin) = 1 ∧
      (pronyToeplitz 2 3 (expSumSeq α z)) *ᵥ ![1, -4, 3] = 0 := by
  intro α z
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [z]
  have hα : ∀ m, α m ≠ 0 := by
    intro m
    fin_cases m <;> norm_num [α]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [hankel_apply, expSumSeq_apply, Fin.sum_univ_two]
    norm_num [α, z]
  · intro N hN
    exact rank_hankel_expSumSeq_eq hN hz hα
  · exact rank_pronyToeplitz_expSumSeq hz hα
  · exact finrank_ker_pronyToeplitz_expSumSeq hz hα
  · ext i
    fin_cases i <;>
      simp [pronyToeplitz_apply, expSumSeq_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two, α, z] <;>
      norm_num

-- Sharpness witness for node injectivity: when `M = 2`, `α = ![1, 2]`, and `z = ![2, 2]`,
-- both amplitudes are nonzero but `z` is not injective; the `2 × 2` Hankel determinant vanishes
-- and `(hankel N N (expSumSeq α z)).rank = 1` for every `N ≥ 1`.
private theorem hankel_expSumSeq_coalescing_nodes_witness :
    let α : Fin 2 → ℚ := ![1, 2]
    let z : Fin 2 → ℚ := ![2, 2]
    (hankel 2 2 (expSumSeq α z)).det = 0 ∧
      (∀ N : ℕ, 1 ≤ N → (hankel N N (expSumSeq α z)).rank = 1) := by
  intro α z
  have hseq : expSumSeq α z = expSumSeq ![3] ![2] := by
    ext k
    simp only [expSumSeq_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, α, z]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [hankel_apply, expSumSeq_apply, Fin.sum_univ_two]
    norm_num [α, z]
  · intro N hN
    rw [hseq]
    exact rank_hankel_expSumSeq_eq hN (fun i j _ ↦ Subsingleton.elim i j)
      (fun m ↦ by fin_cases m; norm_num)

-- Sharpness witness for nonzero amplitudes: when `M = 2`, `α = ![3, 0]`, and `z = ![1, 5]`,
-- the nodes are distinct but `α 1 = 0`; the `2 × 2` Hankel determinant vanishes and
-- `(hankel N N (expSumSeq α z)).rank = 1` for every `N ≥ 1`.
private theorem hankel_expSumSeq_zero_amplitude_witness :
    let α : Fin 2 → ℚ := ![3, 0]
    let z : Fin 2 → ℚ := ![1, 5]
    (hankel 2 2 (expSumSeq α z)).det = 0 ∧
      (∀ N : ℕ, 1 ≤ N → (hankel N N (expSumSeq α z)).rank = 1) := by
  intro α z
  have hseq : expSumSeq α z = expSumSeq ![3] ![1] := by
    ext k
    simp only [expSumSeq_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, α, z]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [hankel_apply, expSumSeq_apply, Fin.sum_univ_two]
    norm_num [α, z]
  · intro N hN
    rw [hseq]
    exact rank_hankel_expSumSeq_eq hN (fun i j _ ↦ Subsingleton.elim i j)
      (fun m ↦ by fin_cases m; norm_num)

-- Sharpness witness for window shifting in the presence of a zero node: for `M = 2`,
-- `α = ![2, 5]`, and `z = ![3, 0]`, the unshifted `2 × 2` Hankel matrix has determinant `90` and
-- rank `2`, whereas shifting by `1` step drops the rank to `1` and determinant to `0`.
private theorem hankel_expSumSeq_zero_node_shift_witness :
    let α : Fin 2 → ℚ := ![2, 5]
    let z : Fin 2 → ℚ := ![3, 0]
    (hankel 2 2 (expSumSeq α z)).det = 90 ∧
      (hankel 2 2 (expSumSeq α z)).rank = 2 ∧
      (hankel 2 2 (fun k ↦ expSumSeq α z (k + 1))).det = 0 ∧
      (hankel 2 2 (fun k ↦ expSumSeq α z (k + 1))).rank = 1 := by
  intro α z
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [z]
  have hα : ∀ m, α m ≠ 0 := by
    intro m
    fin_cases m <;> norm_num [α]
  have hshift : (fun k ↦ expSumSeq α z (k + 1)) = expSumSeq ![6] ![3] := by
    ext k
    simp only [expSumSeq_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, α, z, zero_pow (Nat.succ_ne_zero k)]
    ring
  refine ⟨?_, rank_hankel_expSumSeq_eq le_rfl hz hα, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [hankel_apply, expSumSeq_apply, Fin.sum_univ_two]
    norm_num [α, z]
  · rw [Matrix.det_fin_two]
    simp only [hankel_apply, expSumSeq_apply, Fin.sum_univ_two]
    norm_num [α, z]
  · rw [hshift]
    exact rank_hankel_expSumSeq_eq (by omega : 1 ≤ 2)
      (fun i j _ ↦ Subsingleton.elim i j) (fun m ↦ by fin_cases m; norm_num)

-- Sharpness witness for the `2M` sample requirement: for `M = 1`, the sequences
-- `b₁ = expSumSeq ![1] ![2]` and `b₂ = expSumSeq ![1] ![3]` agree on `Set.Iio 1` (`2M - 1 = 1`
-- sample) and have identical `1 × 1` Hankel matrices, but distinct `1 × 2` Prony Toeplitz
-- kernels.
private theorem hankel_expSumSeq_sample_count_witness :
    let b₁ : ℕ → ℚ := expSumSeq ![1] ![2]
    let b₂ : ℕ → ℚ := expSumSeq ![1] ![3]
    Set.EqOn b₁ b₂ (Set.Iio 1) ∧
      hankel 1 1 b₁ = hankel 1 1 b₂ ∧
      pronyToeplitz 1 2 b₁ *ᵥ ![1, -2] = 0 ∧
      pronyToeplitz 1 2 b₂ *ᵥ ![1, -2] ≠ 0 := by
  intro b₁ b₂
  have heq : Set.EqOn b₁ b₂ (Set.Iio 1) := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [b₁, b₂]
  refine ⟨heq, hankel_eq_of_eqOn heq, ?_, ?_⟩
  · ext i
    fin_cases i
    simp [pronyToeplitz_apply, b₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hzero
    have h0 := congr_fun hzero 0
    simp [pronyToeplitz_apply, b₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0

end Witnesses

end PaperLib.Matrix

end

end
