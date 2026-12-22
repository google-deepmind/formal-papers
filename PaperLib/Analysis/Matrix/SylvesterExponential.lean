/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Sylvester–Lagrange Spectral Projectors and Matrix Exponential Formula

For a square matrix `A : Matrix ι ι K` annihilated by the Lagrange nodal polynomial
`Lagrange.nodal s v` on pairwise distinct scalar nodes `v : α → K`, this module constructs the
Frobenius–Sylvester spectral projectors `Matrix.sylvesterProjector s v A i` and establishes the
Sylvester–Lagrange interpolation formula for polynomials, matrix powers, and matrix exponentials.

## Main declarations

- `Matrix.sylvesterProjector`, `Matrix.sylvesterProjector_def`,
  `Matrix.sylvesterProjector_empty`, `Matrix.sylvesterProjector_singleton`,
  `Matrix.sylvesterProjector_pair_left`, `Matrix.sylvesterProjector_pair_right`,
  `Matrix.sylvesterProjector_transpose`, `Matrix.sylvesterProjector_diagonal`,
  `Matrix.sylvesterProjector_diagonal_apply`, `Matrix.isHermitian_sylvesterProjector`:
  Lagrange spectral projectors `aeval A (Lagrange.basis s v i)` and structural properties.
- `Matrix.sum_sylvesterProjector`, `Matrix.sylvesterProjector_mul_of_ne`,
  `Matrix.sylvesterProjector_mul_self`, `Matrix.sylvesterProjector_ne_zero`,
  `Matrix.mul_sylvesterProjector`, `Matrix.sylvesterProjector_mul`,
  `Matrix.aeval_eq_sum_sylvesterProjector`, `Matrix.eq_sum_sylvesterProjector`,
  `Matrix.pow_eq_sum_sylvesterProjector`, `Matrix.smul_pow_eq_sum_sylvesterProjector`:
  completeness, mutual orthogonality, idempotence, non-vanishing on characteristic roots,
  eigenvalue absorption, polynomial functional calculus, spectral resolution, and power
  interpolation.
- `Matrix.exp_smul_eq_sum_sylvesterProjector`, `Matrix.exp_eq_sum_sylvesterProjector`,
  `Matrix.charpoly_eq_nodal_of_isRoot`, `Matrix.aeval_nodal_univ_eq_zero_of_charpoly_eq_prod`,
  `Matrix.aeval_nodal_univ_eq_zero_of_isRoot_charpoly`,
  `Matrix.exp_smul_eq_sum_of_charpoly_eq_prod`, `Matrix.exp_smul_eq_sum_of_isRoot_charpoly`,
  `Matrix.exp_smul_apply_eq_sum_sylvesterProjector`,
  `Matrix.exp_smul_apply_eq_sum_of_charpoly_eq_prod`,
  `Matrix.exp_smul_apply_eq_sum_of_isRoot_charpoly`: Sylvester–Lagrange matrix exponential
  formulas over `RCLike` scalar fields and `ℝ`.
- `Matrix.charpoly_fin3_eq_prod_of_isRoot`, `Matrix.sylvesterProjector_fin3_zero`,
  `Matrix.sylvesterProjector_fin3_one`, `Matrix.sylvesterProjector_fin3_two`,
  `Matrix.exp_smul_fin3_eq_sum`, `Matrix.exp_smul_fin3_apply_eq_sum`: explicit closed-form `Fin 3`
  quadratic projectors and `3 × 3` real matrix exponential formulas.
- `Matrix.sylvesterWitnessFin2`, `Matrix.jordanNilpotentFin2`: non-normal `Fin 2` positive witness
  (both operator and closed-form entrywise verification) and Jordan-block repeated-eigenvalue
  sharpness counterexample.

## References

* Michał Jakubowski, Piotr Więcek, *Balancing cost and demand in a smart grid - a mean-field
  game analysis*, arXiv:2610.17477 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial NormedSpace
open scoped Matrix

namespace Matrix

/-! ### Frobenius–Sylvester Spectral Projectors and Polynomial Interpolation -/

section Algebraic

variable {α ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The Frobenius–Sylvester spectral projector of a square matrix `A : Matrix ι ι K` associated to
index `i` in a node set `s : Finset α` with node map `v : α → K`, defined by evaluating the
Lagrange basis polynomial `Lagrange.basis s v i` at `A`. -/
def sylvesterProjector (s : Finset α) (v : α → K) (A : Matrix ι ι K) (i : α) :
    Matrix ι ι K :=
  let _ : DecidableEq α := Classical.decEq α
  Polynomial.aeval A (Lagrange.basis s v i)

/-- Unfolding lemma for `Matrix.sylvesterProjector`. -/
theorem sylvesterProjector_def [DecidableEq α] (s : Finset α) (v : α → K) (A : Matrix ι ι K)
    (i : α) :
    sylvesterProjector s v A i = Polynomial.aeval A (Lagrange.basis s v i) := by
  simp only [sylvesterProjector]
  congr

@[simp, grind =]
theorem sylvesterProjector_empty (v : α → K) (A : Matrix ι ι K) (i : α) :
    sylvesterProjector ∅ v A i = 1 := by
  classical
  simp [sylvesterProjector_def]

@[simp, grind =]
theorem sylvesterProjector_singleton (v : α → K) (A : Matrix ι ι K) (i : α) :
    sylvesterProjector {i} v A i = 1 := by
  classical
  simp [sylvesterProjector_def]

/-- Closed-form expression for the first Frobenius–Sylvester projector on a two-element node set
`{i, j}` (`i ≠ j`). -/
theorem sylvesterProjector_pair_left [DecidableEq α] {v : α → K} {i j : α} (hij : i ≠ j)
    (A : Matrix ι ι K) :
    sylvesterProjector {i, j} v A i = (v i - v j)⁻¹ • (A - v j • 1) := by
  rw [sylvesterProjector_def, Lagrange.basis_pair_left hij, Lagrange.basisDivisor,
    ← Polynomial.smul_eq_C_mul, map_smul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]

/-- Closed-form expression for the second Frobenius–Sylvester projector on a two-element node set
`{i, j}` (`i ≠ j`). -/
theorem sylvesterProjector_pair_right [DecidableEq α] {v : α → K} {i j : α} (hij : i ≠ j)
    (A : Matrix ι ι K) :
    sylvesterProjector {i, j} v A j = (v j - v i)⁻¹ • (A - v i • 1) := by
  rw [Finset.pair_comm]
  exact sylvesterProjector_pair_left hij.symm A

private lemma aeval_transpose (A : Matrix ι ι K) (p : K[X]) :
    Polynomial.aeval Aᵀ p = (Polynomial.aeval A p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul,
      transpose_smul, transpose_pow]

/-- Transposition commutes with `Matrix.sylvesterProjector`. -/
@[simp]
theorem sylvesterProjector_transpose (s : Finset α) (v : α → K) (A : Matrix ι ι K) (i : α) :
    sylvesterProjector s v Aᵀ i = (sylvesterProjector s v A i)ᵀ := by
  classical
  rw [sylvesterProjector_def, sylvesterProjector_def, aeval_transpose]

private lemma aeval_diagonal (d : ι → K) (p : K[X]) :
    Polynomial.aeval (diagonal d) p = diagonal (fun j ↦ p.eval (d j)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    ext j k
    by_cases hjk : j = k <;> simp [hjk]
  | monomial n c =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      diagonal_pow, ← diagonal_smul, Pi.smul_def, Pi.pow_def, smul_eq_mul]

/-- Evaluating `Matrix.sylvesterProjector` at a diagonal matrix `diagonal d` produces the diagonal
matrix of scalar Lagrange basis evaluations `(Lagrange.basis s v i).eval (d j)`. -/
theorem sylvesterProjector_diagonal [DecidableEq α] (s : Finset α) (v : α → K) (d : ι → K)
    (i : α) :
    sylvesterProjector s v (diagonal d) i =
      diagonal (fun j ↦ (Lagrange.basis s v i).eval (d j)) := by
  rw [sylvesterProjector_def, aeval_diagonal]

@[simp, grind =]
theorem sylvesterProjector_diagonal_apply [DecidableEq α] (s : Finset α) (v : α → K) (d : ι → K)
    (i : α) (j k : ι) :
    sylvesterProjector s v (diagonal d) i j k =
      if j = k then (Lagrange.basis s v i).eval (d j) else 0 := by
  rw [sylvesterProjector_diagonal, diagonal_apply]

/-- **Completeness (partition of unity)** of Frobenius–Sylvester spectral projectors on a nonempty
node set `s` with pairwise distinct nodes `Set.InjOn v s`. -/
theorem sum_sylvesterProjector {s : Finset α} {v : α → K}
    (hv : Set.InjOn v s) (hs : s.Nonempty) (A : Matrix ι ι K) :
    ∑ i ∈ s, sylvesterProjector s v A i = 1 := by
  classical
  simp_rw [sylvesterProjector_def, ← map_sum, Lagrange.sum_basis hv hs, map_one]

/-- Key algebraic relation `(X - C (v i)) * Lagrange.basis s v i = C w_i * Lagrange.nodal s v`. -/
private lemma X_sub_C_mul_lagrange_basis [DecidableEq α] {s : Finset α} {v : α → K} {i : α}
    (hi : i ∈ s) :
    (X - C (v i)) * Lagrange.basis s v i = C (Lagrange.nodalWeight s v i) * Lagrange.nodal s v := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
    mul_left_comm, ← Lagrange.nodal_eq_mul_nodal_erase hi]

/-- Polynomial congruence modulo `Lagrange.nodal s v`: every polynomial `p` differs from its
Lagrange interpolant on `s` by a multiple of `Lagrange.nodal s v`. -/
private lemma nodal_dvd_sub_interpolate [DecidableEq α] {s : Finset α} {v : α → K}
    (hv : Set.InjOn v s) (p : K[X]) :
    Lagrange.nodal s v ∣ p - Lagrange.interpolate s v (fun i ↦ p.eval (v i)) := by
  rw [Lagrange.nodal_eq]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) fun i hi ↦ ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hv.ne hi hj hij)).isUnit
  · rw [dvd_iff_isRoot, IsRoot.def, eval_sub,
      Lagrange.eval_interpolate_at_node (fun j ↦ p.eval (v j)) hv hi, sub_self]

/-- **Eigenvalue absorption (left)** for `Matrix.sylvesterProjector`: when `Lagrange.nodal s v`
annihilates `A`, multiplying `sylvesterProjector s v A i` on the left by `A` scales by `v i`. -/
theorem mul_sylvesterProjector {s : Finset α} {v : α → K} {A : Matrix ι ι K}
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) {i : α} (hi : i ∈ s) :
    A * sylvesterProjector s v A i = v i • sylvesterProjector s v A i := by
  classical
  rw [sylvesterProjector_def]
  have h := congrArg (Polynomial.aeval A) (X_sub_C_mul_lagrange_basis (v := v) hi)
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul, smul_one_mul,
    map_mul, hann, mul_zero, sub_eq_zero] at h
  exact h

/-- **Eigenvalue absorption (right)** for `Matrix.sylvesterProjector`: when `Lagrange.nodal s v`
annihilates `A`, multiplying `sylvesterProjector s v A i` on the right by `A` scales by `v i`. -/
theorem sylvesterProjector_mul {s : Finset α} {v : α → K} {A : Matrix ι ι K}
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) {i : α} (hi : i ∈ s) :
    sylvesterProjector s v A i * A = v i • sylvesterProjector s v A i := by
  classical
  rw [sylvesterProjector_def]
  have h := congrArg (Polynomial.aeval A)
    (mul_comm (X - C (v i)) (Lagrange.basis s v i) ▸ X_sub_C_mul_lagrange_basis (v := v) hi)
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_one,
    map_mul, hann, mul_zero, sub_eq_zero] at h
  exact h

/-- **Polynomial functional calculus (Sylvester–Lagrange interpolation)**: if `Lagrange.nodal s v`
annihilates `A` and `v` is injective on `s`, then `aeval A p` expands in the spectral projectors
with coefficients `p.eval (v i)`. -/
theorem aeval_eq_sum_sylvesterProjector {s : Finset α} {v : α → K}
    {A : Matrix ι ι K} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) (p : K[X]) :
    Polynomial.aeval A p = ∑ i ∈ s, p.eval (v i) • sylvesterProjector s v A i := by
  classical
  obtain ⟨q, hq⟩ := nodal_dvd_sub_interpolate hv p
  have heq : p = Lagrange.interpolate s v (fun i ↦ p.eval (v i)) + Lagrange.nodal s v * q :=
    eq_add_of_sub_eq' hq
  conv_lhs => rw [heq]
  rw [map_add, map_mul, hann, zero_mul, add_zero, Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, sylvesterProjector_def]

/-- **Spectral resolution** of `A`: when `Lagrange.nodal s v` annihilates `A` and `v` is injective
on `s`, `A = ∑ i ∈ s, v i • sylvesterProjector s v A i`. -/
theorem eq_sum_sylvesterProjector {s : Finset α} {v : α → K}
    {A : Matrix ι ι K} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) :
    A = ∑ i ∈ s, v i • sylvesterProjector s v A i := by
  simpa only [aeval_X, eval_X] using aeval_eq_sum_sylvesterProjector hv hann X

/-- **Mutual orthogonality** of Frobenius–Sylvester spectral projectors at distinct indices. -/
theorem sylvesterProjector_mul_of_ne {s : Finset α} {v : α → K} {A : Matrix ι ι K}
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    sylvesterProjector s v A i * sylvesterProjector s v A j = 0 := by
  classical
  have hdvd : X - C (v j) ∣ Lagrange.basis s v i := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi]
    exact dvd_mul_of_dvd_right (Lagrange.X_sub_C_dvd_nodal v (Finset.mem_erase.mpr ⟨hij.symm, hj⟩))
      _
  obtain ⟨q, hq⟩ := hdvd
  have hmul : Lagrange.basis s v i * Lagrange.basis s v j =
      q * (C (Lagrange.nodalWeight s v j) * Lagrange.nodal s v) := by
    calc
      Lagrange.basis s v i * Lagrange.basis s v j
        = q * ((X - C (v j)) * Lagrange.basis s v j) := by rw [hq]; ring
      _ = q * (C (Lagrange.nodalWeight s v j) * Lagrange.nodal s v) := by
        rw [X_sub_C_mul_lagrange_basis hj]
  rw [sylvesterProjector_def s v A i, sylvesterProjector_def s v A j, ← map_mul, hmul,
    map_mul, map_mul, hann, mul_zero, mul_zero]

/-- **Idempotence** of Frobenius–Sylvester spectral projectors on `s`. -/
@[simp]
theorem sylvesterProjector_mul_self {s : Finset α} {v : α → K} {A : Matrix ι ι K}
    (hv : Set.InjOn v s) (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0)
    {i : α} (hi : i ∈ s) :
    sylvesterProjector s v A i * sylvesterProjector s v A i = sylvesterProjector s v A i := by
  calc
    sylvesterProjector s v A i * sylvesterProjector s v A i
      = sylvesterProjector s v A i * ∑ j ∈ s, sylvesterProjector s v A j := by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · intro j hj hji
          exact sylvesterProjector_mul_of_ne hann hi hj hji.symm
        · exact fun hni ↦ (hni hi).elim
    _ = sylvesterProjector s v A i := by
        rw [sum_sylvesterProjector hv ⟨i, hi⟩ A, Matrix.mul_one]

/-- Every Frobenius–Sylvester projector attached to an actual characteristic root `v i` (`i ∈ s`,
`Set.InjOn v s`) is nonzero. -/
theorem sylvesterProjector_ne_zero {s : Finset α} {v : α → K} {A : Matrix ι ι K}
    (hv : Set.InjOn v s) {i : α} (hi : i ∈ s) (hroot : A.charpoly.IsRoot (v i)) :
    sylvesterProjector s v A i ≠ 0 := by
  classical
  intro hzero
  have hdet0 : (v i • (1 : Matrix ι ι K) - A).det = 0 := by
    simpa [Matrix.eval_charpoly, Matrix.scalar_apply, smul_one_eq_diagonal] using hroot
  obtain ⟨u, hu0, huv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAu : A *ᵥ u = v i • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at huv
    exact huv.symm
  have haeval_mulVec : ∀ p : K[X], (Polynomial.aeval A p) *ᵥ u = p.eval (v i) • u := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, eval_add, Matrix.add_mulVec, hp, hq, add_smul]
    | monomial n c =>
      rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
        Matrix.smul_mulVec]
      have hpow : ∀ k : ℕ, (A ^ k) *ᵥ u = (v i) ^ k • u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [_root_.pow_succ, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, ih, smul_smul,
            _root_.pow_succ']
      rw [hpow n, smul_smul]
  have h1 := haeval_mulVec (Lagrange.basis s v i)
  rw [← sylvesterProjector_def, hzero, Matrix.zero_mulVec, Lagrange.eval_basis_self hv hi,
    one_smul] at h1
  exact hu0 h1.symm

/-- **Power formula**: when `Lagrange.nodal s v` annihilates `A` and `v` is injective on `s`,
`A ^ n = ∑ i ∈ s, (v i) ^ n • sylvesterProjector s v A i` for every `n : ℕ` (when `s = ∅`,
`Lagrange.nodal ∅ v = 1` forces `1 = 0` in `Matrix ι ι K`, so `n = 0` holds as well). -/
theorem pow_eq_sum_sylvesterProjector {s : Finset α} {v : α → K}
    {A : Matrix ι ι K} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) (n : ℕ) :
    A ^ n = ∑ i ∈ s, (v i) ^ n • sylvesterProjector s v A i := by
  simpa only [map_pow, aeval_X, eval_pow, eval_X] using
    aeval_eq_sum_sylvesterProjector hv hann (X ^ n)

/-- **Scaled power formula**: for every scalar `t : K` and `n : ℕ`, `(t • A) ^ n` expands as
`∑ i ∈ s, (t * v i) ^ n • sylvesterProjector s v A i`. -/
theorem smul_pow_eq_sum_sylvesterProjector {s : Finset α} {v : α → K}
    {A : Matrix ι ι K} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) (t : K) (n : ℕ) :
    (t • A) ^ n = ∑ i ∈ s, (t * v i) ^ n • sylvesterProjector s v A i := by
  rw [smul_pow, pow_eq_sum_sylvesterProjector hv hann n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_pow]

/-- If `v : ι → K` is an injective family of roots of `A.charpoly`, then `A.charpoly` factors as
`Lagrange.nodal Finset.univ v = ∏ i : ι, (X - C (v i))`. -/
theorem charpoly_eq_nodal_of_isRoot {A : Matrix ι ι K} {v : ι → K}
    (hv : Function.Injective v) (hroot : ∀ i, A.charpoly.IsRoot (v i)) :
    A.charpoly = Lagrange.nodal Finset.univ v := by
  have hdvd : Lagrange.nodal Finset.univ v ∣ A.charpoly := by
    rw [Lagrange.nodal_eq]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun i _ ↦ dvd_iff_isRoot.mpr (hroot i)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hv.ne hij)).isUnit
  refine eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic A.charpoly_monic hdvd ?_
  rw [charpoly_natDegree_eq_dim, Lagrange.natDegree_nodal, Finset.card_univ]

/-- Cayley–Hamilton specialization: if `A.charpoly = ∏ i : ι, (X - C (v i))`, then
`Lagrange.nodal Finset.univ v` annihilates `A`. -/
theorem aeval_nodal_univ_eq_zero_of_charpoly_eq_prod {A : Matrix ι ι K} {v : ι → K}
    (hchar : A.charpoly = ∏ i : ι, (X - C (v i))) :
    Polynomial.aeval A (Lagrange.nodal Finset.univ v) = 0 := by
  rw [Lagrange.nodal_eq, ← hchar]
  exact Matrix.aeval_self_charpoly A

/-- Cayley–Hamilton specialization: if `v : ι → K` is injective and every `v i` is a root of
`A.charpoly`, then `Lagrange.nodal Finset.univ v` annihilates `A`. -/
theorem aeval_nodal_univ_eq_zero_of_isRoot_charpoly {A : Matrix ι ι K} {v : ι → K}
    (hv : Function.Injective v) (hroot : ∀ i, A.charpoly.IsRoot (v i)) :
    Polynomial.aeval A (Lagrange.nodal Finset.univ v) = 0 :=
  aeval_nodal_univ_eq_zero_of_charpoly_eq_prod
    (by simpa only [Lagrange.nodal_eq] using charpoly_eq_nodal_of_isRoot hv hroot)

end Algebraic

/-! ### Hermitian Symmetry and Matrix Exponential Interpolation -/

section Exponential

variable {α ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- For a Hermitian matrix `A : Matrix ι ι 𝕜` and real nodes `v : α → ℝ` lifted to `𝕜`, every
Frobenius–Sylvester spectral projector `sylvesterProjector s (fun i ↦ (v i : 𝕜)) A i` is
Hermitian. -/
theorem isHermitian_sylvesterProjector (s : Finset α) (v : α → ℝ) {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (i : α) :
    (sylvesterProjector s (fun j ↦ (v j : 𝕜)) A i).IsHermitian := by
  classical
  have hmap : Lagrange.basis s (fun j ↦ (v j : 𝕜)) i =
      (Lagrange.basis s v i).map (algebraMap ℝ 𝕜) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, RCLike.algebraMap_eq_ofReal,
      map_inv₀, map_sub]
  rw [sylvesterProjector_def, hmap]
  induction (Lagrange.basis s v i) using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add]
    exact hp.add hq
  | monomial n c =>
    rw [Polynomial.map_monomial, aeval_monomial, RCLike.algebraMap_eq_ofReal,
      Algebra.algebraMap_eq_smul_one, smul_one_mul]
    rw [IsHermitian, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, (hA.pow n).eq]

/-- **Sylvester–Lagrange Matrix Exponential Formula** (`t • A` form): if `Lagrange.nodal s v`
annihilates `A : Matrix ι ι 𝕜` with `Set.InjOn v s`, then for every `t : 𝕜`,
`exp (t • A) = ∑ i ∈ s, exp (t * v i) • sylvesterProjector s v A i`. -/
theorem exp_smul_eq_sum_sylvesterProjector {s : Finset α} {v : α → 𝕜}
    {A : Matrix ι ι 𝕜} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) (t : 𝕜) :
    NormedSpace.exp (t • A) =
      ∑ i ∈ s, NormedSpace.exp (t * v i) • sylvesterProjector s v A i := by
  ext p q
  have hL := Matrix.exp_series_hasSum_exp_apply (t • A) p q
  have hsum : HasSum
      (fun n : ℕ ↦ ∑ i ∈ s, (n.factorial⁻¹ : ℚ) • ((t * v i) ^ n * sylvesterProjector s v A i p q))
      (∑ i ∈ s, NormedSpace.exp (t * v i) * sylvesterProjector s v A i p q) := by
    refine hasSum_sum fun i _ ↦ ?_
    have hi := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (t * v i)).mul_right
      (sylvesterProjector s v A i p q)
    refine HasSum.congr_fun hi fun n ↦ ?_
    exact (Algebra.smul_mul_assoc (n.factorial⁻¹ : ℚ)
      ((t * v i) ^ n) (sylvesterProjector s v A i p q)).symm
  have hR : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • ((t • A) ^ n) p q)
      (∑ i ∈ s, NormedSpace.exp (t * v i) * sylvesterProjector s v A i p q) := by
    refine HasSum.congr_fun hsum fun n ↦ ?_
    rw [← Finset.smul_sum, smul_pow_eq_sum_sylvesterProjector hv hann t n, Matrix.sum_apply]
    rfl
  rw [hL.unique hR, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- Unscaled **Sylvester–Lagrange Matrix Exponential Formula**: `exp A` as a linear combination of
spectral projectors `sylvesterProjector s v A i`. -/
theorem exp_eq_sum_sylvesterProjector {s : Finset α} {v : α → 𝕜}
    {A : Matrix ι ι 𝕜} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) :
    NormedSpace.exp A = ∑ i ∈ s, NormedSpace.exp (v i) • sylvesterProjector s v A i := by
  simpa only [one_smul, one_mul] using exp_smul_eq_sum_sylvesterProjector hv hann 1

/-- **Sylvester–Lagrange Matrix Exponential Formula** when `A.charpoly` splits into distinct linear
factors `∏ i : ι, (X - C (v i))`. -/
theorem exp_smul_eq_sum_of_charpoly_eq_prod {v : ι → 𝕜} {A : Matrix ι ι 𝕜}
    (hv : Function.Injective v) (hchar : A.charpoly = ∏ i : ι, (X - C (v i))) (t : 𝕜) :
    NormedSpace.exp (t • A) =
      ∑ i : ι, NormedSpace.exp (t * v i) • sylvesterProjector Finset.univ v A i :=
  exp_smul_eq_sum_sylvesterProjector hv.injOn
    (aeval_nodal_univ_eq_zero_of_charpoly_eq_prod hchar) t

/-- **Sylvester–Lagrange Matrix Exponential Formula** for a matrix `A : Matrix ι ι 𝕜` with an
injective family `v : ι → 𝕜` of characteristic roots. -/
theorem exp_smul_eq_sum_of_isRoot_charpoly {v : ι → 𝕜} {A : Matrix ι ι 𝕜}
    (hv : Function.Injective v) (hroot : ∀ i, A.charpoly.IsRoot (v i)) (t : 𝕜) :
    NormedSpace.exp (t • A) =
      ∑ i : ι, NormedSpace.exp (t * v i) • sylvesterProjector Finset.univ v A i :=
  exp_smul_eq_sum_of_charpoly_eq_prod hv
    (by simpa only [Lagrange.nodal_eq] using charpoly_eq_nodal_of_isRoot hv hroot) t

end Exponential

section RealExponential

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise **Sylvester–Lagrange Matrix Exponential Formula** over `ℝ`. -/
theorem exp_smul_apply_eq_sum_sylvesterProjector {s : Finset α} {v : α → ℝ}
    {A : Matrix ι ι ℝ} (hv : Set.InjOn v s)
    (hann : Polynomial.aeval A (Lagrange.nodal s v) = 0) (t : ℝ) (p q : ι) :
    NormedSpace.exp (t • A) p q =
      ∑ i ∈ s, Real.exp (t * v i) * sylvesterProjector s v A i p q := by
  rw [exp_smul_eq_sum_sylvesterProjector hv hann t, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Entrywise real **Sylvester–Lagrange Matrix Exponential Formula** when `A.charpoly` splits into
distinct linear factors `∏ i : ι, (X - C (v i))`. -/
theorem exp_smul_apply_eq_sum_of_charpoly_eq_prod {v : ι → ℝ} {A : Matrix ι ι ℝ}
    (hv : Function.Injective v) (hchar : A.charpoly = ∏ i : ι, (X - C (v i))) (t : ℝ) (p q : ι) :
    NormedSpace.exp (t • A) p q =
      ∑ i : ι, Real.exp (t * v i) * sylvesterProjector Finset.univ v A i p q :=
  exp_smul_apply_eq_sum_sylvesterProjector hv.injOn
    (aeval_nodal_univ_eq_zero_of_charpoly_eq_prod hchar) t p q

/-- Entrywise real **Sylvester–Lagrange Matrix Exponential Formula** for an injective family of
real characteristic roots `v : ι → ℝ`. -/
theorem exp_smul_apply_eq_sum_of_isRoot_charpoly {v : ι → ℝ} {A : Matrix ι ι ℝ}
    (hv : Function.Injective v) (hroot : ∀ i, A.charpoly.IsRoot (v i)) (t : ℝ) (p q : ι) :
    NormedSpace.exp (t • A) p q =
      ∑ i : ι, Real.exp (t * v i) * sylvesterProjector Finset.univ v A i p q :=
  exp_smul_apply_eq_sum_of_charpoly_eq_prod hv
    (by simpa only [Lagrange.nodal_eq] using charpoly_eq_nodal_of_isRoot hv hroot) t p q

end RealExponential

/-! ### Explicit `3 × 3` Sylvester–Lagrange Projectors and Exponential Formula -/

section Fin3

private lemma aeval_basisDivisor_mul_basisDivisor {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (a b c : K) :
    Polynomial.aeval A (Lagrange.basisDivisor a b * Lagrange.basisDivisor a c) =
      ((a - b) * (a - c))⁻¹ • (A ^ 2 - (b + c) • A + (b * c) • 1) := by
  have hpoly : Lagrange.basisDivisor a b * Lagrange.basisDivisor a c =
      ((a - b) * (a - c))⁻¹ • (X ^ 2 - (b + c) • X + (b * c) • (1 : K[X])) := by
    simp only [Lagrange.basisDivisor, Polynomial.smul_eq_C_mul, mul_one, mul_inv,
      C_mul, C_add]
    ring
  rw [hpoly, map_smul, map_add, map_sub, map_pow, map_smul, map_smul, aeval_X, map_one]

/-- If `μ₁, μ₂, μ₃ : K` are pairwise distinct roots of the characteristic polynomial of
`A : Matrix (Fin 3) (Fin 3) K`, then `A.charpoly = (X - C μ₁) * (X - C μ₂) * (X - C μ₃)`. -/
theorem charpoly_fin3_eq_prod_of_isRoot {K : Type*} [Field K] {A : Matrix (Fin 3) (Fin 3) K}
    {μ₁ μ₂ μ₃ : K} (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) (h23 : μ₂ ≠ μ₃)
    (hr1 : A.charpoly.IsRoot μ₁) (hr2 : A.charpoly.IsRoot μ₂) (hr3 : A.charpoly.IsRoot μ₃) :
    A.charpoly = (X - C μ₁) * (X - C μ₂) * (X - C μ₃) := by
  let v : Fin 3 → K := ![μ₁, μ₂, μ₃]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> tauto
  have hroot : ∀ i, A.charpoly.IsRoot (v i) := by
    intro i
    fin_cases i <;> simpa [v]
  rw [charpoly_eq_nodal_of_isRoot hv hroot, Lagrange.nodal_eq, Fin.prod_univ_three]
  simp [v, mul_assoc]

/-- Closed-form quadratic expression for the first `Fin 3` Frobenius–Sylvester projector `P₀`. -/
theorem sylvesterProjector_fin3_zero {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (μ₁ μ₂ μ₃ : K) :
    sylvesterProjector Finset.univ ![μ₁, μ₂, μ₃] A 0 =
      ((μ₁ - μ₂) * (μ₁ - μ₃))⁻¹ • (A ^ 2 - (μ₂ + μ₃) • A + (μ₂ * μ₃) • 1) := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [sylvesterProjector_def, Lagrange.basis, herase, Finset.prod_pair (by decide)]
  exact aeval_basisDivisor_mul_basisDivisor A μ₁ μ₂ μ₃

/-- Closed-form quadratic expression for the second `Fin 3` Frobenius–Sylvester projector `P₁`. -/
theorem sylvesterProjector_fin3_one {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (μ₁ μ₂ μ₃ : K) :
    sylvesterProjector Finset.univ ![μ₁, μ₂, μ₃] A 1 =
      ((μ₂ - μ₁) * (μ₂ - μ₃))⁻¹ • (A ^ 2 - (μ₁ + μ₃) • A + (μ₁ * μ₃) • 1) := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [sylvesterProjector_def, Lagrange.basis, herase, Finset.prod_pair (by decide)]
  exact aeval_basisDivisor_mul_basisDivisor A μ₂ μ₁ μ₃

/-- Closed-form quadratic expression for the third `Fin 3` Frobenius–Sylvester projector `P₂`. -/
theorem sylvesterProjector_fin3_two {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (μ₁ μ₂ μ₃ : K) :
    sylvesterProjector Finset.univ ![μ₁, μ₂, μ₃] A 2 =
      ((μ₃ - μ₁) * (μ₃ - μ₂))⁻¹ • (A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • 1) := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [sylvesterProjector_def, Lagrange.basis, herase, Finset.prod_pair (by decide)]
  exact aeval_basisDivisor_mul_basisDivisor A μ₃ μ₁ μ₂

/-- Explicit matrix-level `3 × 3` real matrix exponential formula in terms of the three quadratic
Lagrange projectors when `A : Matrix (Fin 3) (Fin 3) ℝ` has three distinct real eigenvalues
`μ₁, μ₂, μ₃`. -/
theorem exp_smul_fin3_eq_sum {A : Matrix (Fin 3) (Fin 3) ℝ} {μ₁ μ₂ μ₃ : ℝ}
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) (h23 : μ₂ ≠ μ₃)
    (hr1 : A.charpoly.IsRoot μ₁) (hr2 : A.charpoly.IsRoot μ₂) (hr3 : A.charpoly.IsRoot μ₃)
    (t : ℝ) :
    let P₁ := ((μ₁ - μ₂) * (μ₁ - μ₃))⁻¹ • (A ^ 2 - (μ₂ + μ₃) • A + (μ₂ * μ₃) • 1)
    let P₂ := ((μ₂ - μ₁) * (μ₂ - μ₃))⁻¹ • (A ^ 2 - (μ₁ + μ₃) • A + (μ₁ * μ₃) • 1)
    let P₃ := ((μ₃ - μ₁) * (μ₃ - μ₂))⁻¹ • (A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • 1)
    NormedSpace.exp (t • A) =
      Real.exp (t * μ₁) • P₁ + Real.exp (t * μ₂) • P₂ + Real.exp (t * μ₃) • P₃ := by
  dsimp only
  let v : Fin 3 → ℝ := ![μ₁, μ₂, μ₃]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> tauto
  have hroot : ∀ i, A.charpoly.IsRoot (v i) := by
    intro i
    fin_cases i <;> simpa [v]
  rw [exp_smul_eq_sum_of_isRoot_charpoly hv hroot t, Fin.sum_univ_three]
  have hv0 : v 0 = μ₁ := rfl
  have hv1 : v 1 = μ₂ := rfl
  have hv2 : v 2 = μ₃ := rfl
  rw [hv0, hv1, hv2]
  simp only [v, sylvesterProjector_fin3_zero, sylvesterProjector_fin3_one,
    sylvesterProjector_fin3_two, Real.exp_eq_exp_ℝ]

/-- Explicit entrywise `3 × 3` real matrix exponential formula in terms of the three quadratic
Lagrange projectors when `A : Matrix (Fin 3) (Fin 3) ℝ` has three distinct real eigenvalues
`μ₁, μ₂, μ₃`. -/
theorem exp_smul_fin3_apply_eq_sum {A : Matrix (Fin 3) (Fin 3) ℝ} {μ₁ μ₂ μ₃ : ℝ}
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) (h23 : μ₂ ≠ μ₃)
    (hr1 : A.charpoly.IsRoot μ₁) (hr2 : A.charpoly.IsRoot μ₂) (hr3 : A.charpoly.IsRoot μ₃)
    (t : ℝ) (p q : Fin 3) :
    let P₁ := ((μ₁ - μ₂) * (μ₁ - μ₃))⁻¹ • (A ^ 2 - (μ₂ + μ₃) • A + (μ₂ * μ₃) • 1)
    let P₂ := ((μ₂ - μ₁) * (μ₂ - μ₃))⁻¹ • (A ^ 2 - (μ₁ + μ₃) • A + (μ₁ * μ₃) • 1)
    let P₃ := ((μ₃ - μ₁) * (μ₃ - μ₂))⁻¹ • (A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • 1)
    NormedSpace.exp (t • A) p q =
      Real.exp (t * μ₁) * P₁ p q + Real.exp (t * μ₂) * P₂ p q + Real.exp (t * μ₃) * P₃ p q := by
  dsimp only
  have h := congrFun (congrFun (exp_smul_fin3_eq_sum h12 h13 h23 hr1 hr2 hr3 t) p) q
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h

end Fin3

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-normal `2 × 2` real upper-triangular matrix `[[1, 1], [0, 2]]` with distinct real
eigenvalues `1` and `2`. -/
def sylvesterWitnessFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 2]]

theorem sylvesterWitnessFin2_def :
    sylvesterWitnessFin2 = Matrix.of ![![1, 1], ![0, 2]] := by
  rfl

@[simp, grind =]
theorem sylvesterWitnessFin2_apply (i j : Fin 2) :
    sylvesterWitnessFin2 i j = ![![(1 : ℝ), 1], ![0, 2]] i j := by
  rfl

/-- `sylvesterWitnessFin2` is non-symmetric. -/
theorem not_isSymm_sylvesterWitnessFin2 : ¬ sylvesterWitnessFin2.IsSymm := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sylvesterWitnessFin2_apply] at h01

/-- `sylvesterWitnessFin2` is genuinely non-normal (`A * Aᵀ ≠ Aᵀ * A`). -/
theorem mul_transpose_ne_transpose_mul_sylvesterWitnessFin2 :
    sylvesterWitnessFin2 * sylvesterWitnessFin2ᵀ ≠
      sylvesterWitnessFin2ᵀ * sylvesterWitnessFin2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Positive non-vacuity witness: `sylvesterWitnessFin2` has distinct real characteristic roots `1`
and `2` and satisfies the Sylvester–Lagrange matrix exponential formula for every `t : ℝ`. -/
theorem exp_smul_sylvesterWitnessFin2_eq_sum (t : ℝ) :
    NormedSpace.exp (t • sylvesterWitnessFin2) =
      Real.exp t • sylvesterProjector Finset.univ ![1, 2] sylvesterWitnessFin2 0 +
        Real.exp (2 * t) • sylvesterProjector Finset.univ ![1, 2] sylvesterWitnessFin2 1 := by
  let v : Fin 2 → ℝ := ![1, 2]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
  have hroot : ∀ i, sylvesterWitnessFin2.charpoly.IsRoot (v i) := by
    intro i
    rw [Matrix.charpoly_fin_two, IsRoot.def]
    have htr : sylvesterWitnessFin2.trace = 3 := by
      simp [Matrix.trace, Fin.sum_univ_two]
      norm_num
    have hdet : sylvesterWitnessFin2.det = 2 := by
      simp [Matrix.det_fin_two]
    rw [htr, hdet]
    fin_cases i <;> simp [v] <;> norm_num
  simpa [Fin.sum_univ_two, v, Real.exp_eq_exp_ℝ, mul_comm t 2] using
    exp_smul_eq_sum_of_isRoot_charpoly hv hroot t

/-- Explicit closed-form evaluation of the off-diagonal entry `(exp (t • sylvesterWitnessFin2)) 0 1`
via the Sylvester–Lagrange projectors: `Real.exp (2 * t) - Real.exp t`. -/
theorem exp_smul_sylvesterWitnessFin2_apply_zero_one (t : ℝ) :
    NormedSpace.exp (t • sylvesterWitnessFin2) 0 1 = Real.exp (2 * t) - Real.exp t := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [exp_smul_sylvesterWitnessFin2_eq_sum, huniv,
    sylvesterProjector_pair_left (by decide) sylvesterWitnessFin2,
    sylvesterProjector_pair_right (by decide) sylvesterWitnessFin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, sylvesterWitnessFin2_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_eq_mul]
  ring

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]` with repeated eigenvalue `0`. -/
def jordanNilpotentFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, 0]]

theorem jordanNilpotentFin2_def :
    jordanNilpotentFin2 = Matrix.of ![![0, 1], ![0, 0]] := by
  rfl

@[simp, grind =]
theorem jordanNilpotentFin2_apply (i j : Fin 2) :
    jordanNilpotentFin2 i j = ![![(0 : ℝ), 1], ![0, 0]] i j := by
  rfl

/-- Sharpness witness (nodal non-annihilation): the simple-spectrum nodal polynomial
`Lagrange.nodal {0} id = X` does not annihilate the Jordan block `jordanNilpotentFin2`. -/
theorem aeval_nodal_jordanNilpotentFin2_ne_zero :
    Polynomial.aeval jordanNilpotentFin2 (Lagrange.nodal ({0} : Finset ℝ) id) ≠ 0 := by
  rw [Lagrange.nodal_eq, Finset.prod_singleton]
  simp only [id_eq, map_zero, sub_zero, aeval_X]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [jordanNilpotentFin2_apply] at h01

/-- Sharpness witness (failure of naive distinct-eigenvalue exponential interpolation): for `t ≠ 0`,
`exp (t • jordanNilpotentFin2)` has off-diagonal entry `t` and therefore differs from the single
projector sum `Real.exp (t * 0) • 1`. -/
theorem exp_smul_jordanNilpotentFin2_ne_smul_one {t : ℝ} (ht : t ≠ 0) :
    NormedSpace.exp (t • jordanNilpotentFin2) ≠
      Real.exp (t * 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsq : jordanNilpotentFin2 ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • jordanNilpotentFin2) ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpow2 : jordanNilpotentFin2 ^ (2 + k) = 0 := by
      rw [_root_.pow_add, hsq, Matrix.zero_mul]
    rw [smul_pow, hpow2, smul_zero]
  have hexp01 : NormedSpace.exp (t • jordanNilpotentFin2) 0 1 = t := by
    have hsum := Matrix.exp_series_hasSum_exp_apply (t • jordanNilpotentFin2) 0 1
    have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • jordanNilpotentFin2) ^ k) 0 1)
        (∑ k ∈ Finset.range 2,
          (k.factorial⁻¹ : ℚ) • ((t • jordanNilpotentFin2) ^ k) 0 1) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [hpow k hk, Matrix.zero_apply, smul_zero]
    rw [hsum.unique hfin, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  rw [hexp01, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero] at h01
  exact ht h01

end Witnesses

end Matrix
