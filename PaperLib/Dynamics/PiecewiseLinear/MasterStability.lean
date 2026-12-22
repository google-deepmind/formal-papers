/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Weighted Graph Laplacians, Kronecker Master Stability Reduction, and Network Spectra

This module develops the linear-algebraic and spectral foundations for synchronization and
master stability function (MSF) analysis of coupled dynamical systems, including piecewise-linear
(PWL) oscillator networks with saltation operators, building directly on canonical
`Matrix.outLaplacian`, `Matrix.blockDiagLeft`, and `Matrix.rowCirculant`:

1. **Out-Laplacian extensions and synchronization invariance**: row-sum vanishing
   (`Matrix.sum_outLaplacian_row`), additivity (`Matrix.outLaplacian_add`), homogeneity
   (`Matrix.outLaplacian_smul`), permutation-matrix equivariance
   (`Matrix.permMatrix_commute_iff`, `Matrix.outLaplacian_commute_permMatrix`), and diffusive /
   constant row-sum / balanced coupling laws (`Dynamics.sum_outLaplacian_smul_const`,
   `Dynamics.sum_coupling_const_rowSum`, `Dynamics.sum_coupling_balanced`).
2. **Block-diagonal extensions and Kronecker MSF monodromy**: equivalence of
   `Matrix.blockDiagLeft` with `Matrix.blockDiagonal`, injectivity, subtraction, powers, vector
   action, determinant factorization (`Matrix.det_blockDiagLeft`), exponential decoupling
   (`Matrix.exp_blockDiagLeft`), Kronecker similarity transformations for variational and saltation
   operators, cluster-synchrony block similarity, and `M`-stage PWL network monodromy decoupling
   (`Dynamics.msfMonodromy`, `Dynamics.msf_monodromy_blockDiag`,
   `Dynamics.det_msf_network_monodromy`).
3. **Canonical coupling spectra**: exact eigenvectors and eigenvalues of the global (all-to-all),
   star, and row-circulant coupling matrices and their out-Laplacians, linking
   `Dynamics.circulantEigval` to `Matrix.circulantPoly`, including reality and conjugate-index
   symmetry for symmetric circulant profiles.
4. **Concrete non-vacuity and sharpness witnesses**: explicit `N = 2` and `N = 3` verifications of
   global, star, and circulant spectra and Kronecker MSF decoupling.

## Main declarations

- `Matrix.sum_outLaplacian_row`, `Matrix.outLaplacian_add`, `Matrix.outLaplacian_smul`,
  `Matrix.permMatrix_commute_iff`, `Matrix.outLaplacian_commute_permMatrix`,
  `Dynamics.sum_outLaplacian_smul_const`, `Dynamics.sum_coupling_const_rowSum`,
  `Dynamics.sum_coupling_balanced`
- `Matrix.blockDiagLeft_eq_reindex_blockDiagonal`, `Matrix.blockDiagLeft_injective`,
  `Matrix.blockDiagLeft_sub`, `Matrix.blockDiagLeft_pow`, `Matrix.blockDiagLeft_mulVec`,
  `Matrix.det_blockDiagLeft`, `Matrix.exp_blockDiagLeft`
- `Dynamics.kronecker_variational_conj`, `Dynamics.kronecker_variational_diagonal_eq`,
  `Dynamics.kronecker_saltation_conj`, `Dynamics.cluster_variational_conj`,
  `Dynamics.cluster_saltation_conj`, `Dynamics.msfMonodromy`, `Dynamics.msf_monodromy_blockDiag`,
  `Dynamics.det_msf_network_monodromy`
- `Dynamics.globalCouplingMatrix`, `Dynamics.starCouplingMatrix`, `Dynamics.circulantRoot`,
  `Dynamics.circulantEigvec`, `Dynamics.circulantEigval`,
  `Dynamics.circulantEigval_eq_aeval_circulantPoly`,
  `Dynamics.outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero`,
  `Dynamics.outLaplacian_starCouplingMatrix_mulVec_alt`,
  `Dynamics.rowCirculant_mulVec_circulantEigvec`, `Dynamics.circulantEigval_real_of_symm`

## References

* Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, et al.,
  *Oscillatory networks: Insights from piecewise-linear modeling*, arXiv:2308.09655 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

/-! ### 1. Out-Laplacian and Block-Diagonal Matrix Extensions -/

namespace Matrix

section OutLaplacianExt

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Every row of `W.outLaplacian` sums to zero. -/
@[grind =]
theorem sum_outLaplacian_row [AddCommGroup R] (W : Matrix ι ι R) (i : ι) :
    ∑ j : ι, W.outLaplacian i j = 0 := by
  simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, Finset.sum_sub_distrib]

/-- `Matrix.outLaplacian` is additive in the weight matrix. -/
theorem outLaplacian_add [AddCommGroup R] (W₁ W₂ : Matrix ι ι R) :
    (W₁ + W₂).outLaplacian = W₁.outLaplacian + W₂.outLaplacian := by
  ext i j
  simp only [Matrix.outLaplacian_apply, Matrix.outWeight_def, Matrix.add_apply,
    Finset.sum_add_distrib]
  split_ifs <;> abel

/-- `Matrix.outLaplacian` is homogeneous with respect to scalar multiplication. -/
theorem outLaplacian_smul {S : Type*} [AddCommGroup R] [Monoid S] [DistribMulAction S R]
    (a : S) (W : Matrix ι ι R) :
    (a • W).outLaplacian = a • W.outLaplacian := by
  ext i j
  simp only [Matrix.outLaplacian_apply, Matrix.outWeight_def, Matrix.smul_apply,
    ← Finset.smul_sum, smul_sub]
  split_ifs <;> simp

/-- A permutation matrix commutes with `W` if and only if `W` is invariant under `γ`. -/
theorem permMatrix_commute_iff [Semiring R] (γ : Equiv.Perm ι) (W : Matrix ι ι R) :
    (∀ i j, W (γ i) (γ j) = W i j) ↔ γ.permMatrix R * W = W * γ.permMatrix R := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  constructor
  · intro h
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    simpa [Equiv.apply_symm_apply] using h i (γ.symm j)
  · intro h i j
    have hij := congrFun (congrFun h i) (γ j)
    simpa [Matrix.submatrix_apply, Equiv.symm_apply_apply] using hij

/-- If a permutation `γ` preserves the entries of `W`, its permutation matrix commutes with
`W.outLaplacian`. -/
theorem outLaplacian_commute_permMatrix [Ring R] {γ : Equiv.Perm ι} {W : Matrix ι ι R}
    (hγ : ∀ i j, W (γ i) (γ j) = W i j) :
    γ.permMatrix R * W.outLaplacian = W.outLaplacian * γ.permMatrix R := by
  rw [← permMatrix_commute_iff]
  intro i j
  simp only [Matrix.outLaplacian_apply, Matrix.outWeight_def, hγ i j, Equiv.apply_eq_iff_eq]
  congr 1
  split_ifs
  · exact Fintype.sum_equiv γ.symm _ _ fun k ↦ by
      simpa [Equiv.apply_symm_apply] using hγ i (γ.symm k)
  · rfl

end OutLaplacianExt

section BlockDiagLeftExt

variable {ι m R : Type*}

/-- `Matrix.blockDiagLeft B` agrees with Mathlib's `Matrix.blockDiagonal B` after swapping the
product factors `ι × m ≃ m × ι`. -/
theorem blockDiagLeft_eq_reindex_blockDiagonal [DecidableEq ι] [Zero R] (B : ι → Matrix m m R) :
    Matrix.blockDiagLeft B =
      Matrix.reindex (Equiv.prodComm m ι) (Equiv.prodComm m ι) (Matrix.blockDiagonal B) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply]

/-- `Matrix.blockDiagLeft` is injective. -/
theorem blockDiagLeft_injective [DecidableEq ι] [Zero R] :
    Function.Injective
      (Matrix.blockDiagLeft : (ι → Matrix m m R) → Matrix (ι × m) (ι × m) R) := by
  intro B₁ B₂ h
  funext l
  ext a b
  simpa using congrFun (congrFun h (l, a)) (l, b)

/-- `Matrix.blockDiagLeft` preserves blockwise subtraction. -/
theorem blockDiagLeft_sub [DecidableEq ι] [SubNegZeroMonoid R] (B₁ B₂ : ι → Matrix m m R) :
    Matrix.blockDiagLeft (fun l ↦ B₁ l - B₂ l) =
      Matrix.blockDiagLeft B₁ - Matrix.blockDiagLeft B₂ := by
  ext p q
  simp only [Matrix.blockDiagLeft_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- Powers of `Matrix.blockDiagLeft` are taken blockwise. -/
theorem blockDiagLeft_pow [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]
    [Semiring R] (B : ι → Matrix m m R) (k : ℕ) :
    Matrix.blockDiagLeft B ^ k = Matrix.blockDiagLeft (fun l ↦ B l ^ k) := by
  induction k with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.blockDiagLeft_mul]
    simp only [pow_succ]

/-- Action of `Matrix.blockDiagLeft B` on a product-indexed vector decouples block by block. -/
theorem blockDiagLeft_mulVec [Fintype ι] [Fintype m] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] (B : ι → Matrix m m R) (v : ι × m → R) (l : ι) (a : m) :
    (Matrix.blockDiagLeft B *ᵥ v) (l, a) = (B l *ᵥ fun b ↦ v (l, b)) a := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
    Matrix.blockDiagLeft_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ hkl
    simp [hkl.symm]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The determinant of `Matrix.blockDiagLeft B` is the product of the block determinants. -/
theorem det_blockDiagLeft [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]
    [CommRing R] (B : ι → Matrix m m R) :
    (Matrix.blockDiagLeft B).det = ∏ l : ι, (B l).det := by
  rw [blockDiagLeft_eq_reindex_blockDiagonal, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- The matrix exponential of `Matrix.blockDiagLeft B` is taken blockwise. -/
theorem exp_blockDiagLeft {𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]
    [RCLike 𝕜] (B : ι → Matrix m m 𝕜) :
    NormedSpace.exp (Matrix.blockDiagLeft B) =
      Matrix.blockDiagLeft (fun l ↦ NormedSpace.exp (B l)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagLeft_apply, ite_eq_left rfl]
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq (Matrix.blockDiagLeft B) (B i)
      (i, a) (i, b) a b fun k ↦ ?_
    rw [blockDiagLeft_pow, Matrix.blockDiagLeft_apply, ite_eq_left rfl]
  · rw [Matrix.blockDiagLeft_apply, ite_eq_right hij]
    have hzero : ∀ k : ℕ, (Matrix.blockDiagLeft B ^ k) (i, a) (j, b) = 0 := fun k ↦ by
      rw [blockDiagLeft_pow, Matrix.blockDiagLeft_apply, ite_eq_right hij]
    have hsum := Matrix.exp_series_hasSum_exp_apply (Matrix.blockDiagLeft B) (i, a) (j, b)
    simp only [hzero, smul_zero] at hsum
    exact hsum.unique hasSum_zero

end BlockDiagLeftExt

end Matrix

/-! ### 2. Synchronization Invariance and Kronecker MSF Decoupling -/

namespace Dynamics

section SynchronizationInvariance

variable {ι R E : Type*} [Fintype ι] [Ring R] [AddCommGroup E] [Module R E]

/-- Synchronization manifold invariance for diffusive coupling: for any `R`-module `E` and any
vector `x : E`, the out-Laplacian coupling sum against a synchronous profile vanishes. -/
theorem sum_outLaplacian_smul_const [DecidableEq ι] (W : Matrix ι ι R) (x : E) (i : ι) :
    ∑ j : ι, W.outLaplacian i j • x = 0 := by
  rw [← Finset.sum_smul, Matrix.sum_outLaplacian_row, zero_smul]

/-- Constant row-sum coupling identity: if every row of `W` sums to `c`, then the coupling sum
against a synchronous vector `x` equals `c • x`. -/
theorem sum_coupling_const_rowSum {W : Matrix ι ι R} {c : R}
    (hrow : ∀ i, ∑ j : ι, W i j = c) (x : E) (i : ι) :
    ∑ j : ι, W i j • x = c • x := by
  rw [← Finset.sum_smul, hrow i]

/-- Balanced-network synchronization invariance: if every row of `W` sums to zero, then the
coupling sum against a synchronous vector `x` vanishes. -/
theorem sum_coupling_balanced {W : Matrix ι ι R}
    (hrow : ∀ i, ∑ j : ι, W i j = 0) (x : E) (i : ι) :
    ∑ j : ι, W i j • x = 0 := by
  rw [sum_coupling_const_rowSum hrow x i, zero_smul]

end SynchronizationInvariance

section KroneckerDiagonal

variable {ι m R : Type*} [DecidableEq ι] [CommRing R]

/-- **Kronecker diagonal decoupling**: when the coupling matrix is diagonalized to `diag(lam)`,
the variational operator `I_ι ⊗ A - σ (diag(lam) ⊗ B)` equals `Matrix.blockDiagLeft` with
`l`-th block `A - (σ * lam l) • B`. -/
theorem kronecker_variational_diagonal_eq (lam : ι → R) (A B : Matrix m m R) (σ : R) :
    (1 : Matrix ι ι R) ⊗ₖ A - σ • (Matrix.diagonal lam ⊗ₖ B) =
      Matrix.blockDiagLeft (fun l ↦ A - (σ * lam l) • B) := by
  rw [Matrix.one_kronecker_eq_blockDiagLeft, Matrix.diagonal_kronecker_eq_blockDiagLeft,
    ← Matrix.blockDiagLeft_smul, ← Matrix.blockDiagLeft_sub]
  congr 1
  funext l
  rw [smul_smul]

end KroneckerDiagonal

section KroneckerClusterSaltation

variable {ι m κ R : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [CommRing R]

/-- **Cluster-state saltation similarity**: conjugating a cluster-decomposed saltation operator
by `Q ⊗ I_m` replaces each cluster indicator `E k` with `Q * E k * Qinv`. -/
theorem cluster_saltation_conj [Fintype κ] (Q Qinv : Matrix ι ι R)
    (E : κ → Matrix ι ι R) (S : κ → Matrix m m R) :
    (Q ⊗ₖ (1 : Matrix m m R)) * (∑ k : κ, E k ⊗ₖ S k) * (Qinv ⊗ₖ (1 : Matrix m m R)) =
      ∑ k : κ, (Q * E k * Qinv) ⊗ₖ S k := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end KroneckerClusterSaltation

section KroneckerMSF

variable {ι m κ R : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m] [CommRing R]

/-- **Kronecker variational similarity**: conjugating `I_ι ⊗ A - σ (L ⊗ B)` by `P ⊗ I_m`
replaces `L` with `P⁻¹ L P`. -/
theorem kronecker_variational_conj {P Pinv : Matrix ι ι R} (hPinv : Pinv * P = 1)
    (L : Matrix ι ι R) (A B : Matrix m m R) (σ : R) :
    (Pinv ⊗ₖ (1 : Matrix m m R)) *
        ((1 : Matrix ι ι R) ⊗ₖ A - σ • (L ⊗ₖ B)) * (P ⊗ₖ (1 : Matrix m m R)) =
      (1 : Matrix ι ι R) ⊗ₖ A - σ • ((Pinv * L * P) ⊗ₖ B) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [hPinv]

/-- **Kronecker saltation commutation**: `I_ι ⊗ S` commutes with `P ⊗ I_m`. -/
theorem kronecker_saltation_conj {P Pinv : Matrix ι ι R} (hPinv : Pinv * P = 1)
    (S : Matrix m m R) :
    (Pinv ⊗ₖ (1 : Matrix m m R)) * ((1 : Matrix ι ι R) ⊗ₖ S) * (P ⊗ₖ (1 : Matrix m m R)) =
      (1 : Matrix ι ι R) ⊗ₖ S := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [hPinv]

/-- **Cluster-state variational similarity**: conjugating a cluster-decomposed variational operator
by `Q ⊗ I_m` replaces each cluster indicator `E k` with `Q * E k * Qinv` and `L * E k` with
`(Q * L * Qinv) * (Q * E k * Qinv)`. -/
theorem cluster_variational_conj [Fintype κ] {Q Qinv : Matrix ι ι R} (hQinv : Qinv * Q = 1)
    (L : Matrix ι ι R) (E : κ → Matrix ι ι R) (Df DH : κ → Matrix m m R) (σ : R) :
    (Q ⊗ₖ (1 : Matrix m m R)) *
        (∑ k : κ, E k ⊗ₖ Df k - σ • ∑ k : κ, (L * E k) ⊗ₖ DH k) * (Qinv ⊗ₖ (1 : Matrix m m R)) =
      ∑ k : κ, (Q * E k * Qinv) ⊗ₖ Df k -
        σ • ∑ k : κ, ((Q * L * Qinv) * (Q * E k * Qinv)) ⊗ₖ DH k := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    calc
      Q * (L * E k) * Qinv = Q * L * (1 * E k) * Qinv := by simp [Matrix.mul_assoc]
      _ = Q * L * ((Qinv * Q) * E k) * Qinv := by rw [hQinv]
      _ = (Q * L * Qinv) * (Q * E k * Qinv) := by simp [Matrix.mul_assoc]

end KroneckerMSF

section MSFExponential

variable {ι m 𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m] [RCLike 𝕜]

/-- The `M`-stage Master Stability Function monodromy matrix at coupling parameter `β : 𝕜`,
ordered from stage `0` (rightmost) to stage `M - 1` (leftmost):
`Ψ(β) = S_{M-1} exp(T_{M-1} (A_{M-1} - β B)) ⋯ S_0 exp(T_0 (A_0 - β B))`. -/
noncomputable def msfMonodromy {M : ℕ} (A S : Fin M → Matrix m m 𝕜) (B : Matrix m m 𝕜)
    (T : Fin M → 𝕜) (β : 𝕜) : Matrix m m 𝕜 :=
  (List.ofFn fun i ↦ S i * NormedSpace.exp (T i • (A i - β • B))).reverse.prod

theorem msfMonodromy_def {M : ℕ} (A S : Fin M → Matrix m m 𝕜) (B : Matrix m m 𝕜)
    (T : Fin M → 𝕜) (β : 𝕜) :
    msfMonodromy A S B T β =
      (List.ofFn fun i ↦ S i * NormedSpace.exp (T i • (A i - β • B))).reverse.prod := rfl

private lemma blockDiagLeft_list_prod (L : List (ι → Matrix m m 𝕜)) :
    (L.map Matrix.blockDiagLeft).prod =
      Matrix.blockDiagLeft (fun l ↦ (L.map fun F ↦ F l).prod) := by
  induction L with
  | nil =>
    simp
  | cons F Fs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.blockDiagLeft_mul]

private lemma pow_conj_of_mul_eq_one {R : Type*} [Monoid R] {u uinv : R}
    (h1 : uinv * u = 1) (h2 : u * uinv = 1) (x : R) (k : ℕ) :
    (uinv * x * u) ^ k = uinv * x ^ k * u := by
  induction k with
  | zero =>
    simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      uinv * x ^ k * u * (uinv * x * u) = uinv * x ^ k * (u * uinv) * x * u := by
        simp only [mul_assoc]
      _ = uinv * (x ^ k * x) * u := by
        rw [h2, mul_one]
        simp only [mul_assoc]

private lemma exp_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U Uinv : Matrix n n 𝕜} (hUinv : Uinv * U = 1) (hU : U * Uinv = 1) (X : Matrix n n 𝕜) :
    Uinv * NormedSpace.exp X * U = NormedSpace.exp (Uinv * X * U) := by
  ext i j
  have hmul : ∀ Y : Matrix n n 𝕜, (Uinv * Y * U) i j =
      ∑ a : n, ∑ b : n, Uinv i a * Y a b * U b j := fun Y ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hL : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv * X ^ k * U) i j)
      ((Uinv * NormedSpace.exp X * U) i j) := by
    rw [hmul]
    have hterm : ∀ a b : n,
        HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv i a * (X ^ k) a b * U b j))
          (Uinv i a * NormedSpace.exp X a b * U b j) := fun a b ↦ by
      have h0 := ((Matrix.exp_series_hasSum_exp_apply X a b).mul_left (Uinv i a)).mul_right (U b j)
      have heq : (fun k : ℕ ↦ Uinv i a * ((k.factorial⁻¹ : ℚ) • (X ^ k) a b) * U b j) =
          fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv i a * (X ^ k) a b * U b j) := by
        funext k
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      rwa [heq] at h0
    have hsum := hasSum_sum (s := Finset.univ) fun a _ ↦
      hasSum_sum (s := Finset.univ) fun b _ ↦ hterm a b
    have heq : (fun k : ℕ ↦ ∑ a : n, ∑ b : n,
          (k.factorial⁻¹ : ℚ) • (Uinv i a * (X ^ k) a b * U b j)) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv * X ^ k * U) i j := by
      funext k
      rw [hmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
    rwa [heq] at hsum
  have hR : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv * X ^ k * U) i j)
      (NormedSpace.exp (Uinv * X * U) i j) := by
    have h0 := Matrix.exp_series_hasSum_exp_apply (Uinv * X * U) i j
    have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((Uinv * X * U) ^ k) i j) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Uinv * X ^ k * U) i j := by
      funext k
      rw [pow_conj_of_mul_eq_one hUinv hU X k]
    rwa [heq] at h0
  exact hL.unique hR

private lemma list_prod_conj {R : Type*} [Monoid R] {u uinv : R}
    (h1 : uinv * u = 1) (h2 : u * uinv = 1) (L : List R) :
    uinv * L.prod * u = (L.map fun x ↦ uinv * x * u).prod := by
  induction L with
  | nil =>
    simp [h1]
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons]
    calc
      uinv * (x * xs.prod) * u = uinv * x * (u * uinv) * xs.prod * u := by
        rw [h2, mul_one]
        simp only [mul_assoc]
      _ = (uinv * x * u) * (uinv * xs.prod * u) := by
        simp only [mul_assoc]
      _ = (uinv * x * u) * (xs.map fun y ↦ uinv * y * u).prod := by rw [ih]

/-- **Master Stability monodromy block-diagonalization**: if `Pinv * P = 1`, `P * Pinv = 1`, and
`Pinv * L * P = Matrix.diagonal lam`, then conjugating the full `M`-stage PWL network monodromy
matrix by `P ⊗ₖ 1` produces the `Matrix.blockDiagLeft` matrix whose `l`-th block is
`msfMonodromy A S B T (σ * lam l)`. -/
theorem msf_monodromy_blockDiag {M : ℕ} {P Pinv L : Matrix ι ι 𝕜}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : ι → 𝕜}
    (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A S : Fin M → Matrix m m 𝕜) (B : Matrix m m 𝕜) (T : Fin M → 𝕜) (σ : 𝕜) :
    (Pinv ⊗ₖ (1 : Matrix m m 𝕜)) *
        (List.ofFn fun i : Fin M ↦
          ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
            NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))).reverse.prod *
        (P ⊗ₖ (1 : Matrix m m 𝕜)) =
      Matrix.blockDiagLeft (fun l ↦ msfMonodromy A S B T (σ * lam l)) := by
  set U : Matrix (ι × m) (ι × m) 𝕜 := P ⊗ₖ (1 : Matrix m m 𝕜)
  set Uinv : Matrix (ι × m) (ι × m) 𝕜 := Pinv ⊗ₖ (1 : Matrix m m 𝕜)
  have hUinvU : Uinv * U = 1 := by
    simp only [Uinv, U, ← Matrix.mul_kronecker_mul, hPinv, Matrix.one_mul, Matrix.one_kronecker_one]
  have hUUinv : U * Uinv = 1 := by
    simp only [Uinv, U, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [list_prod_conj hUinvU hUUinv]
  have hstage : ∀ i : Fin M,
      Uinv * (((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
          NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))) * U =
        Matrix.blockDiagLeft (fun l ↦ S i * NormedSpace.exp (T i • (A i - (σ * lam l) • B))) := by
    intro i
    calc
      Uinv * (((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
          NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))) * U
        = Uinv * ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) * (U * Uinv) *
            NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B))) * U := by
          rw [hUUinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (Uinv * ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) * U) *
            (Uinv * NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B))) * U) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
            NormedSpace.exp (Uinv * (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B))) * U) := by
          rw [kronecker_saltation_conj hPinv (S i), exp_conj_of_mul_eq_one hUinvU hUUinv]
      _ = Matrix.blockDiagLeft (fun _ ↦ S i) *
            NormedSpace.exp (Matrix.blockDiagLeft (fun l ↦ T i • (A i - (σ * lam l) • B))) := by
          rw [Matrix.one_kronecker_eq_blockDiagLeft, Matrix.mul_smul, Matrix.smul_mul,
            kronecker_variational_conj hPinv L (A i) B σ, hdiag,
            kronecker_variational_diagonal_eq, ← Matrix.blockDiagLeft_smul]
      _ = Matrix.blockDiagLeft (fun l ↦ S i * NormedSpace.exp (T i • (A i - (σ * lam l) • B))) := by
          rw [Matrix.exp_blockDiagLeft, Matrix.blockDiagLeft_mul]
  rw [List.map_reverse, List.map_ofFn]
  simp only [Function.comp_def, hstage]
  rw [show (List.ofFn fun i : Fin M ↦ Matrix.blockDiagLeft
        (fun l ↦ S i * NormedSpace.exp (T i • (A i - (σ * lam l) • B)))).reverse =
      ((List.ofFn fun i : Fin M ↦ fun l : ι ↦
        S i * NormedSpace.exp (T i • (A i - (σ * lam l) • B))).reverse).map
          Matrix.blockDiagLeft by
    rw [List.map_reverse, List.map_ofFn]; rfl]
  rw [blockDiagLeft_list_prod]
  congr 1
  funext l
  rw [msfMonodromy_def, List.map_reverse, List.map_ofFn]
  rfl

/-- **Master Stability monodromy determinant factorization**: when `Pinv * L * P = diagonal lam`,
the determinant of the full `M`-stage PWL network monodromy matrix equals the product over modes
`l : ι` of `(msfMonodromy A S B T (σ * lam l)).det`. -/
theorem det_msf_network_monodromy {M : ℕ} {P Pinv L : Matrix ι ι 𝕜}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1) {lam : ι → 𝕜}
    (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A S : Fin M → Matrix m m 𝕜) (B : Matrix m m 𝕜) (T : Fin M → 𝕜) (σ : 𝕜) :
    ((List.ofFn fun i : Fin M ↦
        ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
          NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))).reverse.prod).det =
      ∏ l : ι, (msfMonodromy A S B T (σ * lam l)).det := by
  have hconj := msf_monodromy_blockDiag hPinv hP hdiag A S B T σ
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_blockDiagLeft] at hdet
  have hUinvU :
      (Pinv ⊗ₖ (1 : Matrix m m 𝕜)) * (P ⊗ₖ (1 : Matrix m m 𝕜)) = 1 := by
    simp only [← Matrix.mul_kronecker_mul, hPinv, Matrix.one_mul, Matrix.one_kronecker_one]
  have hdetU :
      (Pinv ⊗ₖ (1 : Matrix m m 𝕜)).det * (P ⊗ₖ (1 : Matrix m m 𝕜)).det = 1 := by
    rw [← Matrix.det_mul, hUinvU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  calc
    ((List.ofFn fun i : Fin M ↦
        ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
          NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))).reverse.prod).det
      = (Pinv ⊗ₖ (1 : Matrix m m 𝕜)).det *
          ((List.ofFn fun i : Fin M ↦
            ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
              NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))).reverse.prod).det
          * (P ⊗ₖ (1 : Matrix m m 𝕜)).det := by
        linear_combination
          -((List.ofFn fun i : Fin M ↦
            ((1 : Matrix ι ι 𝕜) ⊗ₖ S i) *
              NormedSpace.exp (T i • ((1 : Matrix ι ι 𝕜) ⊗ₖ A i - σ • (L ⊗ₖ B)))).reverse.prod).det
            * hdetU
    _ = ∏ l : ι, (msfMonodromy A S B T (σ * lam l)).det := hdet

end MSFExponential

/-! ### 3. Canonical Network Coupling Spectra -/

section GlobalCoupling

/-- The `N × N` normalized global (all-to-all) coupling matrix with every entry equal to `N⁻¹`. -/
noncomputable def globalCouplingMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

theorem globalCouplingMatrix_def (N : ℕ) :
    globalCouplingMatrix N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem globalCouplingMatrix_apply (N : ℕ) (i j : Fin N) :
    globalCouplingMatrix N i j = (N : ℝ)⁻¹ := rfl

/-- The all-ones vector is an eigenvector of `globalCouplingMatrix N` with eigenvalue `1` for
`N ≠ 0`. -/
theorem globalCouplingMatrix_mulVec_one {N : ℕ} (hN : N ≠ 0) :
    globalCouplingMatrix N *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext i
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [Matrix.mulVec, dotProduct, hN']

/-- Every zero-sum vector lies in the kernel of `globalCouplingMatrix N`. -/
theorem globalCouplingMatrix_mulVec_of_sum_eq_zero {N : ℕ} {u : Fin N → ℝ}
    (hu : ∑ j : Fin N, u j = 0) :
    globalCouplingMatrix N *ᵥ u = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hu]

/-- The all-ones vector lies in the kernel of `(globalCouplingMatrix N).outLaplacian`. -/
theorem outLaplacian_globalCouplingMatrix_mulVec_one (N : ℕ) :
    (globalCouplingMatrix N).outLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  Matrix.outLaplacian_mulVec_const (globalCouplingMatrix N) 1

/-- Every zero-sum vector is an eigenvector of `(globalCouplingMatrix N).outLaplacian` with
eigenvalue `1` for `N ≠ 0`. -/
theorem outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero {N : ℕ} (hN : N ≠ 0)
    {u : Fin N → ℝ} (hu : ∑ j : Fin N, u j = 0) :
    (globalCouplingMatrix N).outLaplacian *ᵥ u = u := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hrow : (globalCouplingMatrix N).outWeight = fun _ ↦ (1 : ℝ) := by
    funext i
    simp [Matrix.outWeight_def, hN']
  rw [Matrix.outLaplacian_def, hrow, Matrix.diagonal_one, Matrix.sub_mulVec, Matrix.one_mulVec,
    globalCouplingMatrix_mulVec_of_sum_eq_zero hu, sub_zero]

end GlobalCoupling

section StarCoupling

/-- The `(n + 1) × (n + 1)` star coupling matrix with hub `0` and `n` leaves `1, ..., n`:
the hub row has `0` on the diagonal and `K⁻¹` on every leaf, and each leaf row has `1` on the hub
and `0` elsewhere. -/
noncomputable def starCouplingMatrix (n : ℕ) (K : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else K⁻¹) else (if j = 0 then 1 else 0)

theorem starCouplingMatrix_def (n : ℕ) (K : ℝ) :
    starCouplingMatrix n K =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else K⁻¹)
        else (if j = 0 then 1 else 0) := rfl

@[simp, grind =]
theorem starCouplingMatrix_apply (n : ℕ) (K : ℝ) (i j : Fin (n + 1)) :
    starCouplingMatrix n K i j =
      if i = 0 then (if j = 0 then 0 else K⁻¹) else (if j = 0 then 1 else 0) := rfl

private lemma starCouplingMatrix_row_sum {n : ℕ} (hn : n ≠ 0) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), starCouplingMatrix n (n : ℝ) i j = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    simp [hn']
  · simp [hi]

/-- The all-ones vector is an eigenvector of `starCouplingMatrix n n` with eigenvalue `1` for
`n ≠ 0`. -/
theorem starCouplingMatrix_mulVec_one {n : ℕ} (hn : n ≠ 0) :
    starCouplingMatrix n (n : ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext i
  simpa [Matrix.mulVec, dotProduct] using starCouplingMatrix_row_sum hn i

/-- The alternating hub-vs-leaf vector `(-1, 1, ..., 1)` is an eigenvector of
`starCouplingMatrix n n` with eigenvalue `-1` for `n ≠ 0`. -/
theorem starCouplingMatrix_mulVec_alt {n : ℕ} (hn : n ≠ 0) :
    starCouplingMatrix n (n : ℝ) *ᵥ (fun i : Fin (n + 1) ↦ if i = 0 then (-1 : ℝ) else 1) =
      (-1 : ℝ) • (fun i : Fin (n + 1) ↦ if i = 0 then (-1 : ℝ) else 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    simp [hn']
  · simp [hi]

/-- Every vector vanishing at the hub with zero total sum lies in the kernel of
`starCouplingMatrix n n`. -/
theorem starCouplingMatrix_mulVec_of_leaf_sum_zero {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu0 : u 0 = 0) (hsum : ∑ j : Fin (n + 1), u j = 0) :
    starCouplingMatrix n (n : ℝ) *ᵥ u = 0 := by
  have hleaf : ∑ j : Fin n, u j.succ = 0 := by
    rw [Fin.sum_univ_succ, hu0, zero_add] at hsum
    exact hsum
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    simp [← Finset.mul_sum, hleaf]
  · simp [hi, hu0]

/-- The all-ones vector lies in the kernel of `(starCouplingMatrix n n).outLaplacian`. -/
theorem outLaplacian_starCouplingMatrix_mulVec_one (n : ℕ) :
    (starCouplingMatrix n (n : ℝ)).outLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  Matrix.outLaplacian_mulVec_const (starCouplingMatrix n (n : ℝ)) 1

/-- The alternating hub-vs-leaf vector `(-1, 1, ..., 1)` is an eigenvector of
`(starCouplingMatrix n n).outLaplacian` with eigenvalue `2` for `n ≠ 0`. -/
theorem outLaplacian_starCouplingMatrix_mulVec_alt {n : ℕ} (hn : n ≠ 0) :
    (starCouplingMatrix n (n : ℝ)).outLaplacian *ᵥ
        (fun i : Fin (n + 1) ↦ if i = 0 then (-1 : ℝ) else 1) =
      (2 : ℝ) • (fun i : Fin (n + 1) ↦ if i = 0 then (-1 : ℝ) else 1) := by
  have hrow : (starCouplingMatrix n (n : ℝ)).outWeight = fun _ ↦ (1 : ℝ) :=
    funext (starCouplingMatrix_row_sum hn)
  rw [Matrix.outLaplacian_def, hrow, Matrix.diagonal_one, Matrix.sub_mulVec, Matrix.one_mulVec,
    starCouplingMatrix_mulVec_alt hn]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every vector vanishing at the hub with zero total sum is an eigenvector of
`(starCouplingMatrix n n).outLaplacian` with eigenvalue `1` for `n ≠ 0`. -/
theorem outLaplacian_starCouplingMatrix_mulVec_of_leaf_sum_zero {n : ℕ} (hn : n ≠ 0)
    {u : Fin (n + 1) → ℝ} (hu0 : u 0 = 0) (hsum : ∑ j : Fin (n + 1), u j = 0) :
    (starCouplingMatrix n (n : ℝ)).outLaplacian *ᵥ u = u := by
  have hrow : (starCouplingMatrix n (n : ℝ)).outWeight = fun _ ↦ (1 : ℝ) :=
    funext (starCouplingMatrix_row_sum hn)
  rw [Matrix.outLaplacian_def, hrow, Matrix.diagonal_one, Matrix.sub_mulVec, Matrix.one_mulVec,
    starCouplingMatrix_mulVec_of_leaf_sum_zero hu0 hsum, sub_zero]

end StarCoupling

section CirculantCoupling

/-- The `l`-th `N`-th root of unity `exp(2πi l / N)` in `ℂ`. -/
noncomputable def circulantRoot (N : ℕ) (l : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (l : ℕ) / N)

theorem circulantRoot_def (N : ℕ) (l : Fin N) :
    circulantRoot N l = Complex.exp (2 * Real.pi * Complex.I * (l : ℕ) / N) := rfl

/-- The `l`-th Fourier eigenvector `(1, ω_l, ..., ω_l^{N-1})` of an `N × N` circulant matrix. -/
noncomputable def circulantEigvec (N : ℕ) (l : Fin N) : Fin N → ℂ :=
  fun k ↦ circulantRoot N l ^ (k : ℕ)

theorem circulantEigvec_def (N : ℕ) (l : Fin N) :
    circulantEigvec N l = fun k : Fin N ↦ circulantRoot N l ^ (k : ℕ) := rfl

@[simp, grind =]
theorem circulantEigvec_apply (N : ℕ) (l k : Fin N) :
    circulantEigvec N l k = circulantRoot N l ^ (k : ℕ) := rfl

/-- The `l`-th eigenvalue `∑_j w(j) ω_l^j` of the real row-circulant matrix with first row `w`. -/
noncomputable def circulantEigval {N : ℕ} (w : Fin N → ℝ) (l : Fin N) : ℂ :=
  ∑ j : Fin N, (w j : ℂ) * circulantRoot N l ^ (j : ℕ)

theorem circulantEigval_def {N : ℕ} (w : Fin N → ℝ) (l : Fin N) :
    circulantEigval w l = ∑ j : Fin N, (w j : ℂ) * circulantRoot N l ^ (j : ℕ) := rfl

/-- Evaluation representation relating `circulantEigval w l` to `Matrix.circulantPoly w`. -/
theorem circulantEigval_eq_aeval_circulantPoly {N : ℕ} (w : Fin N → ℝ) (l : Fin N) :
    circulantEigval w l = Polynomial.aeval (circulantRoot N l) (Matrix.circulantPoly w) := by
  rw [circulantEigval_def, Matrix.aeval_circulantPoly]
  rfl

/-- For `N ≠ 0`, `circulantRoot N l` is an `N`-th root of unity. -/
theorem circulantRoot_pow_eq_one {N : ℕ} (hN : N ≠ 0) (l : Fin N) :
    circulantRoot N l ^ N = 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [circulantRoot_def, ← Complex.exp_natCast_mul]
  have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (l : ℕ) / N) =
      ((l : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hN']
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I (l : ℕ)

/-- **Circulant spectral theorem**: for any real first row `w : Fin N → ℝ` with `N ≠ 0`,
`circulantEigvec N l` is an eigenvector of `(Matrix.rowCirculant w).map Complex.ofReal` with
eigenvalue `circulantEigval w l`. -/
theorem rowCirculant_mulVec_circulantEigvec {N : ℕ} (hN : N ≠ 0)
    (w : Fin N → ℝ) (l : Fin N) :
    (Matrix.rowCirculant w).map Complex.ofReal *ᵥ circulantEigvec N l =
      circulantEigval w l • circulantEigvec N l := by
  rw [Matrix.map_rowCirculant, circulantEigvec_def,
    Matrix.rowCirculant_mulVec_pow (circulantRoot_pow_eq_one hN l)]
  simp [Matrix.eval_circulantPoly, circulantEigval_def]

private lemma star_circulantRoot_pow {N : ℕ} [NeZero N] (l j : Fin N) :
    starRingEnd ℂ (circulantRoot N l ^ (j : ℕ)) = circulantRoot N l ^ ((-j : Fin N) : ℕ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [map_pow, circulantRoot_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have hmul : Complex.exp ((j : ℕ) * (2 * Real.pi * -Complex.I * (l : ℕ) / N)) =
      Complex.exp (((-j : Fin N) : ℕ) * (2 * Real.pi * Complex.I * (l : ℕ) / N)) := by
    by_cases hj : (j : ℕ) = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      simp
    · have hneg : ((-j : Fin N) : ℕ) = N - (j : ℕ) := by
        rw [Fin.val_neg']
        exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N))
          (Nat.pos_of_ne_zero hj))
      have hjle : (j : ℕ) ≤ N := Nat.le_of_lt j.isLt
      rw [hneg, Nat.cast_sub hjle]
      have hdiff : ((j : ℕ) : ℂ) * (2 * Real.pi * -Complex.I * (l : ℕ) / N) =
          (((N : ℂ) - (j : ℕ)) * (2 * Real.pi * Complex.I * (l : ℕ) / N)) +
            ((-((l : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN]
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact hmul

private lemma circulantRoot_neg_eq_conj {N : ℕ} [NeZero N] (l : Fin N) :
    circulantRoot N (-l) = starRingEnd ℂ (circulantRoot N l) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [circulantRoot_def, circulantRoot_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  by_cases hl : (l : ℕ) = 0
  · have hl0 : l = 0 := Fin.ext hl
    subst hl0
    simp
  · have hneg : ((-l : Fin N) : ℕ) = N - (l : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N))
        (Nat.pos_of_ne_zero hl))
    have hlle : (l : ℕ) ≤ N := Nat.le_of_lt l.isLt
    rw [hneg, Nat.cast_sub hlle]
    have hdiff : (2 * Real.pi * Complex.I * ((N : ℂ) - (l : ℕ)) / N) =
        (2 * Real.pi * -Complex.I * (l : ℕ) / N) +
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If a real circulant profile `w : Fin N → ℝ` is symmetric (`w (-j) = w j`), then every
eigenvalue `circulantEigval w l` is fixed by complex conjugation. -/
theorem star_circulantEigval_of_symm {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hsym : ∀ j : Fin N, w (-j) = w j) (l : Fin N) :
    starRingEnd ℂ (circulantEigval w l) = circulantEigval w l := by
  rw [circulantEigval_def, map_sum]
  simp only [map_mul, Complex.conj_ofReal, star_circulantRoot_pow]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun j ↦ ?_
  simp [hsym j]

/-- If a real circulant profile `w : Fin N → ℝ` is symmetric (`w (-j) = w j`), then every
eigenvalue `circulantEigval w l` has zero imaginary part. -/
theorem circulantEigval_real_of_symm {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hsym : ∀ j : Fin N, w (-j) = w j) (l : Fin N) :
    (circulantEigval w l).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_circulantEigval_of_symm hsym l)

/-- If a real circulant profile `w : Fin N → ℝ` is symmetric (`w (-j) = w j`), then the eigenvalues
at conjugate mode indices coincide: `circulantEigval w (-l) = circulantEigval w l`. -/
theorem circulantEigval_neg_of_symm {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hsym : ∀ j : Fin N, w (-j) = w j) (l : Fin N) :
    circulantEigval w (-l) = circulantEigval w l := by
  have hconj : circulantEigval w (-l) = starRingEnd ℂ (circulantEigval w l) := by
    rw [circulantEigval_def, circulantEigval_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, map_pow, circulantRoot_neg_eq_conj]
  rw [hconj, star_circulantEigval_of_symm hsym l]

end CirculantCoupling

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `N = 2` witness: global coupling out-Laplacian eigenvalues (`0` on `(1, 1)` and `1` on
`(1, -1)`), and 1-stage Kronecker MSF decoupling for the `2`-node global out-Laplacian. -/
theorem witness_global_two_node_msf :
    (globalCouplingMatrix 2).outLaplacian *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 ∧
    (globalCouplingMatrix 2).outLaplacian *ᵥ (fun i : Fin 2 ↦ if i = 0 then 1 else -1) =
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        (3 : ℝ) • (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ⊗ₖ
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Matrix.blockDiagLeft (fun l : Fin 2 ↦
        (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          (3 * (if l = 0 then (0 : ℝ) else 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine ⟨outLaplacian_globalCouplingMatrix_mulVec_one 2, ?_, ?_⟩
  · exact outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero (by decide)
      (by simp [Fin.sum_univ_two])
  · exact kronecker_variational_diagonal_eq _ _ _ _

/-- Concrete `N = 3` witness: star coupling out-Laplacian on `1` hub and `2` leaves has all three
eigenvalues `0`, `2`, `1`, and a symmetric `3`-node ring circulant matrix has real eigenvalues
satisfying `λ_{-1} = λ_1`. -/
theorem witness_star_and_circulant_three_node :
    let u₀ : Fin 3 → ℝ := fun _ ↦ 1
    let u₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let u₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else -1
    let w : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ)⁻¹
    (starCouplingMatrix 2 (2 : ℝ)).outLaplacian *ᵥ u₀ = 0 ∧
    (starCouplingMatrix 2 (2 : ℝ)).outLaplacian *ᵥ u₂ = (2 : ℝ) • u₂ ∧
    (starCouplingMatrix 2 (2 : ℝ)).outLaplacian *ᵥ u₁ = u₁ ∧
    (circulantEigval w (1 : Fin 3)).im = 0 ∧
    circulantEigval w (-(1 : Fin 3)) = circulantEigval w (1 : Fin 3) := by
  dsimp only
  have hsym : ∀ j : Fin 3, (if -j = 0 then (0 : ℝ) else (2 : ℝ)⁻¹) =
      if j = 0 then 0 else (2 : ℝ)⁻¹ := by
    intro j
    fin_cases j <;> simp
  refine ⟨outLaplacian_starCouplingMatrix_mulVec_one 2,
    outLaplacian_starCouplingMatrix_mulVec_alt (by decide), ?_,
    circulantEigval_real_of_symm hsym 1, circulantEigval_neg_of_symm hsym 1⟩
  exact outLaplacian_starCouplingMatrix_mulVec_of_leaf_sum_zero (by decide)
    (by simp) (by simp [Fin.sum_univ_three])

end Witnesses

end Dynamics
