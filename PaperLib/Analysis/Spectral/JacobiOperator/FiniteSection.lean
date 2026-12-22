/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.ConfiningOperators
public import PaperLib.Analysis.Spectral.JacobiOperator.TridiagonalInterlacing

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

/-!
# Finite-Section Spectral Convergence for Confining Half-Line Jacobi Operators

Zero-padded finite-to-infinite embeddings `Fin N → ℝ` into $\ell^2(\mathbb{N}; \mathbb{C})$,
two-sided Courant--Fischer spectral bounds, monotone downward convergence of finite-section
eigenvalues $\lambda_k(Q_N(a, b)) \downarrow \lambda_k(J_{\max}(a, b))$, boundary decay of
finite-section eigenvectors, and quantitative $O(N^{-7/2})$ sign-aligned eigenvector convergence
under quadratic potential growth $b_n \ge c_0 n^2 + c_1$.

## Main declarations

* `JacobiOperator.padFinVecToLp`, `JacobiOperator.padFinToLp`: zero-padded embedding from
  `Fin N → ℝ` into $\ell^2(\mathbb{N}; \mathbb{C})$, with coordinate, inner-product, norm,
  linearity, and `maximalHalfLineJacobi` action formulas.
* `JacobiOperator.finiteJacobiMatrix_mulVec_snoc_zero_of_eigenvector`: boundary-residual formula
  for `finiteJacobiMatrix a b (N + 1) *ᵥ Fin.snoc v 0`.
* `JacobiOperator.sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue`,
  `JacobiOperator.tendsto_finiteJacobiEigenvalue`,
  `JacobiOperator.finiteJacobiEigenvalue_down_tendsto`: monotone downward convergence
  $\lambda_k(Q_N(a, b)) \downarrow \lambda_k(J_{\max}(a, b))$ for confining unreduced half-line
  Jacobi operators.
* `JacobiOperator.abs_last_eigenvector_le`,
  `JacobiOperator.exists_sign_aligned_tendsto_finiteJacobiEigenvector`: boundary entry decay and
  quantitative $O(N^{-7/2})$ sign-aligned convergence of finite-section eigenvectors to an
  eigenfunction of $J_{\max}(a, b)$.
* `JacobiOperator.finiteSection_quadratic_witness`: concrete witness for $a \equiv -1$,
  $b_n = (n + 1)^2 + 2$.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, AMS (2000), Ch. 2, 4.
* P. Deift and T. Kriecherbauer, *Jacobi Matrices and Asymptotics*, Courant Inst. Lecture Notes.
* Mitchell Rimerman, Nate Strawn, *Numerical Approximation of Andrews Plots with Optimal
  Spatial-Spectral Smoothing*, arXiv:2304.13239 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Module Submodule
open scoped ENNReal InnerProductSpace LinearPMap Matrix Topology

namespace JacobiOperator

/-! ### Zero-Padded Embedding into $\ell^2(\mathbb{N}; \mathbb{C})$ -/

/-- Zero-padded embedding of a real finite vector `v : Fin N → ℝ` into
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
noncomputable def padFinVecToLp {N : ℕ} (v : Fin N → ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ i : Fin N, (v i : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.val (1 : ℂ)

/-- Definitional equality for `padFinVecToLp`. -/
theorem padFinVecToLp_def {N : ℕ} (v : Fin N → ℝ) :
    padFinVecToLp v =
      ∑ i : Fin N, (v i : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.val (1 : ℂ) := by
  unfold padFinVecToLp
  rfl

/-- Coordinate evaluation of `padFinVecToLp` inside the finite cutoff (`n < N`). -/
@[simp, grind =]
theorem padFinVecToLp_apply_lt {N : ℕ} (v : Fin N → ℝ) {n : ℕ} (hn : n < N) :
    padFinVecToLp v n = (v ⟨n, hn⟩ : ℂ) := by
  rw [padFinVecToLp_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin N)]
  · simp
  · intro i _ hin
    have hne : n ≠ i.val := fun h ↦ hin (Fin.ext h.symm)
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 i.val 1 hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin N)) hmem

/-- Coordinate evaluation of `padFinVecToLp` beyond the finite cutoff (`N ≤ n`). -/
@[simp, grind =]
theorem padFinVecToLp_apply_ge {N : ℕ} (v : Fin N → ℝ) {n : ℕ} (hn : N ≤ n) :
    padFinVecToLp v n = 0 := by
  rw [padFinVecToLp_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : n ≠ i.val := by omega
  rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 i.val 1 hne, mul_zero]

/-- Additivity of `padFinVecToLp`. -/
@[simp]
theorem padFinVecToLp_add {N : ℕ} (u v : Fin N → ℝ) :
    padFinVecToLp (u + v) = padFinVecToLp u + padFinVecToLp v := by
  ext n
  by_cases hn : n < N
  · simp [hn]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    simp [hge]

/-- Scalar homogeneity of `padFinVecToLp`. -/
@[simp]
theorem padFinVecToLp_smul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    padFinVecToLp (c • v) = (c : ℂ) • padFinVecToLp v := by
  ext n
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n < N
  · simp [hn]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    simp [hge]

/-- Inner product of two zero-padded real vectors in $\ell^2(\mathbb{N}; \mathbb{C})$. -/
@[simp]
theorem inner_padFinVecToLp {N : ℕ} (u v : Fin N → ℝ) :
    ⟪padFinVecToLp u, padFinVecToLp v⟫_ℂ = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  rw [padFinVecToLp_def u]
  simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, Fin.is_lt, padFinVecToLp_apply_lt, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The $\ell^2$-norm of `padFinVecToLp v` equals the Euclidean norm of `v`. -/
@[simp]
theorem norm_padFinVecToLp {N : ℕ} (v : Fin N → ℝ) :
    ‖padFinVecToLp v‖ = ‖WithLp.toLp 2 v‖ := by
  have h1 : ‖padFinVecToLp v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_padFinVecToLp, RCLike.re_to_complex,
      Complex.ofReal_re]
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
    simp
  nlinarith [norm_nonneg (padFinVecToLp v), norm_nonneg (WithLp.toLp 2 v)]

/-- The zero-padded embedding `padFinVecToLp` packaged as an $\mathbb{R}$-linear map. -/
noncomputable def padFinToLp (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun := padFinVecToLp
  map_add' := padFinVecToLp_add
  map_smul' c v := by
    rw [padFinVecToLp_smul]
    rfl

/-- Definitional equality for `padFinToLp`. -/
theorem padFinToLp_def (N : ℕ) :
    (padFinToLp N : (Fin N → ℝ) → lp (fun _ : ℕ ↦ ℂ) 2) = padFinVecToLp := by
  unfold padFinToLp
  rfl

/-- Application formula for `padFinToLp`. -/
@[simp, grind =]
theorem padFinToLp_apply (N : ℕ) (v : Fin N → ℝ) :
    padFinToLp N v = padFinVecToLp v := by
  unfold padFinToLp
  rfl

/-- Every zero-padded vector `padFinVecToLp v` lies in `finiteSupportSubmodule`. -/
theorem padFinVecToLp_mem_finiteSupportSubmodule {N : ℕ} (v : Fin N → ℝ) :
    padFinVecToLp v ∈ finiteSupportSubmodule := by
  rw [padFinVecToLp_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (single_mem_finiteSupportSubmodule i.val)

/-- Every zero-padded vector `padFinVecToLp v` lies in `(maximalHalfLineJacobi a b).domain`. -/
theorem padFinVecToLp_mem_maximalHalfLineJacobi_domain (a b : ℕ → ℝ) {N : ℕ} (v : Fin N → ℝ) :
    padFinVecToLp v ∈ (maximalHalfLineJacobi a b).domain :=
  (minimalHalfLineJacobi_le_maximalHalfLineJacobi a b).1
    ((minimalHalfLineJacobi_domain a b).symm ▸ padFinVecToLp_mem_finiteSupportSubmodule v)

private theorem maximalHalfLineJacobi_padFinVecToLp_eq (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → ℝ) (hv : padFinVecToLp v ∈ (maximalHalfLineJacobi a b).domain) :
    maximalHalfLineJacobi a b ⟨padFinVecToLp v, hv⟩ =
      padFinVecToLp (finiteJacobiMatrix a b N *ᵥ v) +
        (a (N - 1) * v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : ℂ) •
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ) := by
  ext n
  rw [maximalHalfLineJacobi_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  rcases lt_trichotomy n N with hn_lt | rfl | hn_gt
  · rw [padFinVecToLp_apply_lt _ hn_lt,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 N 1 hn_lt.ne, mul_zero, add_zero,
      finiteJacobiMatrix_mulVec]
    cases n with
    | zero =>
      simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add]
      rw [halfLineFormalDiff_zero, padFinVecToLp_apply_lt _ hn_lt]
      by_cases h1 : 1 < N
      · rw [dite_eq_left h1, padFinVecToLp_apply_lt _ h1]
        push_cast
        ring
      · rw [dite_eq_right h1, padFinVecToLp_apply_ge _ (Nat.le_of_not_lt h1)]
        push_cast
        ring
    | succ k =>
      have hk_lt : k < N := Nat.lt_of_succ_lt hn_lt
      rw [dite_eq_left (Nat.succ_pos k), halfLineFormalDiff_succ,
        padFinVecToLp_apply_lt _ hn_lt, padFinVecToLp_apply_lt _ hk_lt]
      simp only [Nat.add_sub_cancel]
      by_cases hk2 : k + 2 < N
      · rw [dite_eq_left hk2, padFinVecToLp_apply_lt _ hk2]
        push_cast
        ring
      · rw [dite_eq_right hk2, padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hk2)]
        push_cast
        ring
  · rw [padFinVecToLp_apply_ge _ le_rfl, lp.single_apply_self, zero_add, mul_one]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    rw [halfLineFormalDiff_succ, padFinVecToLp_apply_ge _ (Nat.le_succ _),
      padFinVecToLp_apply_ge _ le_rfl, padFinVecToLp_apply_lt _ (Nat.lt_succ_self m)]
    simp only [mul_zero, zero_add, Nat.succ_sub_one]
  · rw [padFinVecToLp_apply_ge _ hn_gt.le,
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 N 1 hn_gt.ne', mul_zero, add_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [halfLineFormalDiff_succ, padFinVecToLp_apply_ge _ (by omega),
      padFinVecToLp_apply_ge _ hn_gt.le, padFinVecToLp_apply_ge _ (by omega)]
    simp

/-- Action of `maximalHalfLineJacobi a b` in inner product on zero-padded vectors. -/
theorem inner_padFinVecToLp_maximalHalfLineJacobi (a b : ℕ → ℝ) {N : ℕ} (u v : Fin N → ℝ)
    (hv : padFinVecToLp v ∈ (maximalHalfLineJacobi a b).domain :=
      padFinVecToLp_mem_maximalHalfLineJacobi_domain a b v) :
    RCLike.re ⟪padFinVecToLp u, maximalHalfLineJacobi a b ⟨padFinVecToLp v, hv⟩⟫_ℂ =
      u ⬝ᵥ finiteJacobiMatrix a b N *ᵥ v := by
  by_cases hN : N = 0
  · subst hN
    have hv0 : padFinVecToLp v = 0 := by
      rw [padFinVecToLp_def]
      simp
    have hsub : (⟨padFinVecToLp v, hv⟩ : (maximalHalfLineJacobi a b).domain) = 0 :=
      Subtype.ext hv0
    rw [hsub, LinearPMap.map_zero, inner_zero_right, map_zero, Subsingleton.elim u 0,
      zero_dotProduct]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    rw [maximalHalfLineJacobi_padFinVecToLp_eq a b hN1 v hv, inner_add_right, inner_smul_right,
      inner_padFinVecToLp]
    have horth : ⟪padFinVecToLp u, lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, lp.inner_single_left, padFinVecToLp_apply_ge _ le_rfl]
      simp
    rw [horth, mul_zero, add_zero, RCLike.re_to_complex, Complex.ofReal_re]

/-- Action of `maximalHalfLineJacobi a b` on the zero-padded extension of a finite eigenvector of
`finiteJacobiMatrix a b N` (`N ≥ 1`), isolating the rank-one boundary discrepancy at site `N`. -/
theorem maximalHalfLineJacobi_padFinVecToLp_eigenvector (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ} {v : Fin N → ℝ} (hv_eig : finiteJacobiMatrix a b N *ᵥ v = μ • v)
    (hv : padFinVecToLp v ∈ (maximalHalfLineJacobi a b).domain :=
      padFinVecToLp_mem_maximalHalfLineJacobi_domain a b v) :
    maximalHalfLineJacobi a b ⟨padFinVecToLp v, hv⟩ =
      (μ : ℂ) • padFinVecToLp v +
        (a (N - 1) * v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : ℂ) •
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ) := by
  rw [maximalHalfLineJacobi_padFinVecToLp_eq a b hN v hv, hv_eig, padFinVecToLp_smul]

/-- Finite-vector boundary identity for `Fin.snoc v 0` when `v` is an eigenvector of `Q_N`. -/
theorem finiteJacobiMatrix_mulVec_snoc_zero_of_eigenvector (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ} {v : Fin N → ℝ} (hv_eig : finiteJacobiMatrix a b N *ᵥ v = μ • v) :
    finiteJacobiMatrix a b (N + 1) *ᵥ Fin.snoc v 0 =
      μ • Fin.snoc v 0 +
        (a (N - 1) * v ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) • Pi.single (Fin.last N) 1 := by
  ext i
  rw [finiteJacobiMatrix_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hpos : 0 < (Fin.last N : ℕ) := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hnot : ¬ (Fin.last N : ℕ) + 1 < N + 1 := by simp
    rw [dite_eq_left hpos, dite_eq_right hnot, Fin.snoc_last, Pi.single_eq_same]
    simp only [Fin.val_last, mul_zero, add_zero, zero_add, mul_one]
    have hcast : (⟨N - 1, by omega⟩ : Fin (N + 1)) =
        (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).castSucc := by
      ext; rfl
    rw [hcast, Fin.snoc_castSucc]
  · have hcast_lt : (j.castSucc : ℕ) + 1 < N + 1 := Nat.succ_lt_succ j.isLt
    rw [dite_eq_left hcast_lt, Fin.snoc_castSucc,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero, add_zero]
    have hrow := congrFun hv_eig j
    rw [finiteJacobiMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow]
    have hj_lt : (j : ℕ) < N := j.isLt
    have hprev :
        (if h₀ : 0 < (j.castSucc : ℕ) then
          a ((j.castSucc : ℕ) - 1) *
            Fin.snoc (α := fun _ ↦ ℝ) v 0 (⟨(j.castSucc : ℕ) - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.castSucc.isLt⟩ : Fin (N + 1))
         else 0) =
          (if h₀ : 0 < (j : ℕ) then a (j - 1) * v ⟨j - 1, by omega⟩ else 0) := by
      by_cases hj0 : 0 < (j : ℕ)
      · have hj0' : 0 < (j.castSucc : ℕ) := hj0
        rw [dite_eq_left hj0', dite_eq_left hj0]
        have hidx : (⟨(j.castSucc : ℕ) - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.castSucc.isLt⟩ : Fin (N + 1)) =
            (⟨j - 1, by omega⟩ : Fin N).castSucc := by
          ext; rfl
        rw [hidx, Fin.snoc_castSucc]; rfl
      · have hj0' : ¬ 0 < (j.castSucc : ℕ) := hj0
        rw [dite_eq_right hj0', dite_eq_right hj0]
    have hnext :
        a (j.castSucc : ℕ) *
            Fin.snoc (α := fun _ ↦ ℝ) v 0 ⟨(j.castSucc : ℕ) + 1, hcast_lt⟩ =
          if h₁ : (j : ℕ) + 1 < N then a j * v ⟨j + 1, h₁⟩ else 0 := by
      by_cases hj1 : (j : ℕ) + 1 < N
      · rw [dite_eq_left hj1]
        have hidx : (⟨(j.castSucc : ℕ) + 1, hcast_lt⟩ : Fin (N + 1)) =
            (⟨j + 1, hj1⟩ : Fin N).castSucc := by
          ext; rfl
        rw [hidx, Fin.snoc_castSucc]; rfl
      · rw [dite_eq_right hj1]
        have hidx : (⟨(j.castSucc : ℕ) + 1, hcast_lt⟩ : Fin (N + 1)) = Fin.last N := by
          ext; simp only [Fin.val_castSucc, Fin.val_last]; omega
        rw [hidx, Fin.snoc_last, mul_zero]
    rw [hprev, hnext]; rfl

/-! ### Two-Sided Courant--Fischer and Monotone Downward Eigenvalue Convergence -/

/-- **Lower Courant--Fischer bound:** for any confining half-line Jacobi operator
(`|a_n| ≤ C`, `b_n → +∞`) and any `k < N`, the `k`-th sorted eigenvalue of
`maximalHalfLineJacobi a b` is at most the `k`-th eigenvalue of the `N × N` finite section. -/
theorem sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue {a b : ℕ → ℝ}
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) {k N : ℕ} (hk : k < N) :
    (maximalHalfLineJacobi a b).sortedEigenvalue k ≤ finiteJacobiEigenvalue a b N k := by
  let J := maximalHalfLineJacobi a b
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_maximalHalfLineJacobi hC hb
  have hsa := (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC).isFormalAdjoint
  have hsort : J.sortedEigenvalue = lam := he.sortedEigenvalue_eq hsa
  obtain ⟨v, _, hv_eig⟩ := exists_orthonormal_eigenbasis_finiteJacobiMatrix a b N
  let φ : Fin (k + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun j ↦
    padFinVecToLp (v ⟨j.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hk⟩).ofLp
  have hφ_inner : ∀ i j : Fin (k + 1), ⟪φ i, φ j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [φ]
    have hdot : ∀ u w : Fin N, (v u).ofLp ⬝ᵥ (v w).ofLp = ⟪v u, v w⟫_ℝ := fun u w ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [inner_padFinVecToLp, hdot]
    by_cases hij : i = j
    · subst hij; simp [v.orthonormal.1 _]
    · have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      simp [hij, v.orthonormal.2 hne]
  have hφ_ortho : Orthonormal ℂ φ := orthonormal_iff_ite.mpr hφ_inner
  let S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ (Set.range φ)
  have _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  have hS_dim : Module.finrank ℂ S = k + 1 := by
    rw [finrank_span_eq_card hφ_ortho.linearIndependent, Fintype.card_fin]
  let T : S →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun y m ↦ e.repr y.val m.val
      map_add' := fun y₁ y₂ ↦ by ext m; simp
      map_smul' := fun c y ↦ by ext m; simp }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hr := LinearMap.finrank_range_add_finrank_ker T
    rw [hbot, finrank_bot, add_zero, hS_dim] at hr
    have hle : Module.finrank ℂ (LinearMap.range T) ≤ k := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)
    omega
  obtain ⟨y₀, hy₀_ker, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hy₀_ne' : (y₀ : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := fun h ↦ hy₀_ne (Subtype.ext h)
  have hnorm_pos : 0 < ‖(y₀ : lp (fun _ : ℕ ↦ ℂ) 2)‖ := norm_pos_iff.mpr hy₀_ne'
  let y : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ((‖(y₀ : lp (fun _ : ℕ ↦ ℂ) 2)‖⁻¹ : ℝ) : ℂ) • (y₀ : lp (fun _ : ℕ ↦ ℂ) 2)
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hy_mem_S : y ∈ S := Submodule.smul_mem S _ y₀.property
  have hy_orth : ∀ m : Fin k, ⟪e m.val, y⟫_ℂ = 0 := fun m ↦ by
    have hm : T y₀ = 0 := LinearMap.mem_ker.mp hy₀_ker
    have hm' : e.repr (y₀ : lp (fun _ : ℕ ↦ ℂ) 2) m.val = 0 := congrFun hm m
    rw [HilbertBasis.repr_apply_apply] at hm'
    simp only [y, inner_smul_right, hm', mul_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy_mem_S
  have hc_sum_sq : ∑ j : Fin (k + 1), ‖c j‖ ^ 2 = 1 := by
    have hnorm_sq : ‖y‖ ^ 2 = 1 := by rw [hy_norm, one_pow]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hc] at hnorm_sq
    have hinner_yy : ⟪∑ j : Fin (k + 1), c j • φ j, ∑ j : Fin (k + 1), c j • φ j⟫_ℂ =
        ((∑ j : Fin (k + 1), ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hφ_inner]
      simp only [mul_ite, mul_one, mul_zero]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Complex.mul_conj']
    rw [hinner_yy, RCLike.re_to_complex, Complex.ofReal_re] at hnorm_sq
    exact hnorm_sq
  have hy_dom : y ∈ J.domain := by
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (padFinVecToLp_mem_maximalHalfLineJacobi_domain a b _)
  let ψ : Fin (k + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := Fin.snoc (fun m : Fin k ↦ e m.val) y
  have hψ_ortho : Orthonormal ℂ ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases (fun j' ↦ ?_) (fun i' j' ↦ ?_) i j
    · refine Fin.lastCases ?_ (fun j'' ↦ ?_) j'
      · simp [ψ, inner_self_eq_norm_sq_to_K, hy_norm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.castSucc_ne_last j''))]
        simp only [ψ, Fin.snoc_last, Fin.snoc_castSucc]
        rw [← inner_conj_symm, hy_orth j'', map_zero]
    · refine Fin.lastCases ?_ (fun j'' ↦ ?_) j'
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last i'))]
        simp only [ψ, Fin.snoc_castSucc, Fin.snoc_last, hy_orth i']
      · simp only [ψ, Fin.snoc_castSucc, Fin.castSucc_inj]
        by_cases hij : i' = j''
        · subst hij; simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 _]
        · have hne : (i' : ℕ) ≠ (j'' : ℕ) := fun h ↦ hij (Fin.ext h)
          simp [hij, e.orthonormal.2 hne]
  have hψ_dom : ∀ i : Fin (k + 1), ψ i ∈ J.domain := fun i ↦ by
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · simpa only [ψ, Fin.snoc_last] using hy_dom
    · simpa only [ψ, Fin.snoc_castSucc] using he.mem_domain m.val
  have hky := LinearPMap.sum_sortedEigenvalue_le_sum_re_inner hsa he hψ_ortho hψ_dom
  have hsum_lhs : ∑ m ∈ Finset.range (k + 1), J.sortedEigenvalue m =
      (∑ m ∈ Finset.range k, J.sortedEigenvalue m) + J.sortedEigenvalue k :=
    Finset.sum_range_succ _ k
  have hsum_rhs :
      (∑ i : Fin (k + 1), RCLike.re ⟪ψ i, (J ⟨ψ i, hψ_dom i⟩)⟫_ℂ) =
        (∑ m ∈ Finset.range k, J.sortedEigenvalue m) + RCLike.re ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ := by
    rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsub : (⟨ψ m.castSucc, hψ_dom m.castSucc⟩ : J.domain) =
          ⟨e m.val, he.mem_domain m.val⟩ := by
        ext n; simp [ψ]
      rw [hsub, he.apply_eq m.val]
      dsimp only [ψ]
      rw [Fin.snoc_castSucc, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 _, hsort]
      simp
    · have hsub : (⟨ψ (Fin.last k), hψ_dom (Fin.last k)⟩ : J.domain) = ⟨y, hy_dom⟩ := by
        ext n; simp [ψ]
      rw [hsub]
      simp only [ψ, Fin.snoc_last]
  have hlam_le_re : J.sortedEigenvalue k ≤ RCLike.re ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ := by linarith
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hk
  have hφ_dom : ∀ j : Fin (k + 1), φ j ∈ J.domain := fun j ↦
    padFinVecToLp_mem_maximalHalfLineJacobi_domain a b _
  have hij_J : ∀ i j : Fin (k + 1),
      ⟪φ i, (J ⟨φ j, hφ_dom j⟩)⟫_ℂ =
        if i = j then (finiteJacobiEigenvalue a b N j.val : ℂ) else 0 := fun i j ↦ by
    have heig_j :
        J ⟨φ j, hφ_dom j⟩ =
          (finiteJacobiEigenvalue a b N j.val : ℂ) • φ j +
            (a (N - 1) *
                (v ⟨j.val, by omega⟩).ofLp ⟨N - 1, Nat.sub_lt hN1 Nat.one_pos⟩ : ℂ) •
              lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ) :=
      maximalHalfLineJacobi_padFinVecToLp_eigenvector a b hN1 (hv_eig ⟨j.val, by omega⟩) (hφ_dom j)
    have horth_single : ⟪φ i, lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, lp.inner_single_left, padFinVecToLp_apply_ge _ le_rfl]
      simp
    rw [heig_j, inner_add_right, inner_smul_right, inner_smul_right, horth_single, mul_zero,
      add_zero, hφ_inner i j]
    split_ifs <;> simp
  have hy_sub : (⟨y, hy_dom⟩ : J.domain) = ∑ j : Fin (k + 1), c j • ⟨φ j, hφ_dom j⟩ := by
    ext n
    simp [← hc]
  have hJ_y : J ⟨y, hy_dom⟩ = ∑ j : Fin (k + 1), c j • J ⟨φ j, hφ_dom j⟩ := by
    change J.toFun ⟨y, hy_dom⟩ = ∑ j : Fin (k + 1), c j • J.toFun ⟨φ j, hφ_dom j⟩
    rw [hy_sub, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ J.toFun.map_smul (c j) ⟨φ j, hφ_dom j⟩
  have hre_y : RCLike.re ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ =
      ∑ j : Fin (k + 1), ‖c j‖ ^ 2 * finiteJacobiEigenvalue a b N j.val := by
    have hinner_Jy : ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ =
        ((∑ j : Fin (k + 1), ‖c j‖ ^ 2 * finiteJacobiEigenvalue a b N j.val : ℝ) : ℂ) := by
      have hrewrite : ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ =
          ⟪∑ j : Fin (k + 1), c j • φ j, ∑ j : Fin (k + 1), c j • J ⟨φ j, hφ_dom j⟩⟫_ℂ := by
        rw [← hJ_y]
        exact congrArg (fun z ↦ ⟪z, J ⟨y, hy_dom⟩⟫_ℂ) hc.symm
      rw [hrewrite]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hij_J]
      simp only [mul_ite, mul_zero]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← mul_assoc, Complex.mul_conj']
    rw [hinner_Jy, RCLike.re_to_complex, Complex.ofReal_re]
  have hre_le : RCLike.re ⟪y, (J ⟨y, hy_dom⟩)⟫_ℂ ≤ finiteJacobiEigenvalue a b N k := by
    rw [hre_y]
    calc ∑ j : Fin (k + 1), ‖c j‖ ^ 2 * finiteJacobiEigenvalue a b N j.val
        ≤ ∑ j : Fin (k + 1), ‖c j‖ ^ 2 * finiteJacobiEigenvalue a b N k := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact finiteJacobiEigenvalue_mono_idx a b (Nat.lt_succ_iff.mp j.isLt) hk
      _ = (∑ j : Fin (k + 1), ‖c j‖ ^ 2) * finiteJacobiEigenvalue a b N k :=
          (Finset.sum_mul _ _ _).symm
      _ = finiteJacobiEigenvalue a b N k := by rw [hc_sum_sq, one_mul]
  exact hlam_le_re.trans hre_le

private lemma finiteJacobiMatrix_mulVec_trunc (a b : ℕ → ℝ) {f : ℕ → ℂ} {μ : ℝ}
    (hf_im : ∀ n, (f n).im = 0)
    (hf_eq : ∀ n, halfLineFormalDiff a b f n = (μ : ℂ) * f n)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    (finiteJacobiMatrix a b N *ᵥ (fun j : Fin N ↦ (f j.val).re)) i =
      μ * (f i.val).re - if (i : ℕ) + 1 = N then a (N - 1) * (f N).re else 0 := by
  have hre_eq : ∀ n : ℕ, (halfLineFormalDiff a b f n).re = μ * (f n).re := fun n ↦ by
    have h := congrArg Complex.re (hf_eq n)
    simpa [Complex.mul_re, hf_im n] using h
  rw [finiteJacobiMatrix_mulVec]
  by_cases hi0 : (i : ℕ) = 0
  · have h0 := hre_eq 0
    simp only [halfLineFormalDiff_zero, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h0
    have hnot0 : ¬ 0 < (i : ℕ) := by omega
    rw [dite_eq_right hnot0, zero_add]
    simp only [hi0]
    by_cases h1 : 1 < N
    · rw [dite_eq_left h1, ite_eq_right (by omega)]
      linarith
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [dite_eq_right h1, ite_eq_left (by omega)]
      simp only [Nat.sub_self, add_zero]
      linarith
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hreq := hre_eq (r + 1)
    simp only [halfLineFormalDiff_succ, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hreq
    have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    rw [dite_eq_left hipos]
    simp only [hr, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    by_cases h2 : r + 2 < N
    · rw [dite_eq_left (by omega : r + 1 + 1 < N), ite_eq_right (by omega)]
      have hr2 : r + 1 + 1 = r + 2 := by omega
      rw [hr2]
      linarith
    · rw [dite_eq_right (by omega : ¬ r + 1 + 1 < N), ite_eq_left (by omega)]
      have hN1 : N - 1 = r + 1 := by omega
      have hN2 : N = r + 2 := by omega
      rw [hN1, hN2]
      linarith

private lemma tendsto_lp_re_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n : ℕ ↦ (x n).re) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2) atTop (𝓝 0) := by
    have hhas : HasSum (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) (‖x‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using
        lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    have hcof := hhas.summable.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof
    simpa only [Real.rpow_two] using hcof
  have hnorm : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (x n))
    hnorm

private lemma sum_abs_mul_le_card_mul_dot {m : ℕ} (c : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, |c i * c j| ≤ (m : ℝ) * (c ⬝ᵥ c) := by
  have hpair : ∀ i j : Fin m, |c i * c j| ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 := fun i j ↦ by
    rw [abs_mul]
    nlinarith [sq_abs (c i), sq_abs (c j), sq_nonneg (|c i| - |c j|)]
  calc ∑ i : Fin m, ∑ j : Fin m, |c i * c j|
      ≤ ∑ i : Fin m, ∑ j : Fin m, ((c i) ^ 2 + (c j) ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    _ = (m : ℝ) * (c ⬝ᵥ c) := by
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, dotProduct]
        have hsq : ∑ i : Fin m, c i ^ 2 = ∑ i : Fin m, c i * c i :=
          Finset.sum_congr rfl fun i _ ↦ sq (c i)
        rw [hsq, ← Finset.mul_sum]
        ring_nf

/-- **Finite-section eigenvalue convergence:** for an unreduced confining half-line Jacobi
operator (`∀ n, a n ≠ 0`, `|a_n| ≤ C`, `b_n → +∞`), the `k`-th finite-section eigenvalue
converges to `(maximalHalfLineJacobi a b).sortedEigenvalue k`. -/
theorem tendsto_finiteJacobiEigenvalue {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) (k : ℕ) :
    Tendsto (fun N ↦ finiteJacobiEigenvalue a b N k) atTop
      (𝓝 ((maximalHalfLineJacobi a b).sortedEigenvalue k)) := by
  let J := maximalHalfLineJacobi a b
  obtain ⟨e, lam, he, him⟩ := exists_real_isOrderedEigenbasis_maximalHalfLineJacobi ha hC hb
  have hsa := (isSelfAdjoint_maximalHalfLineJacobi_of_bounded b hC).isFormalAdjoint
  have hsort : J.sortedEigenvalue = lam := he.sortedEigenvalue_eq hsa
  rw [hsort]
  let trunc : ℕ → ∀ N : ℕ, Fin N → ℝ := fun m N i ↦ (e m i.val).re
  have hdot_tend : ∀ m l : ℕ,
      Tendsto (fun N ↦ trunc m N ⬝ᵥ trunc l N) atTop (𝓝 (if m = l then (1 : ℝ) else 0)) := by
    intro m l
    have hinner : ⟪e m, e l⟫_ℂ = ((if m = l then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      by_cases hml : m = l
      · subst hml; simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 _]
      · simp [hml, e.orthonormal.2 hml]
    have hhas_c : HasSum (fun n : ℕ ↦ ⟪e m n, e l n⟫_ℂ) ⟪e m, e l⟫_ℂ := lp.hasSum_inner (e m) (e l)
    have hhas_r : HasSum (fun n : ℕ ↦ (e m n).re * (e l n).re)
        (if m = l then (1 : ℝ) else 0) := by
      have hre := Complex.reCLM.hasSum hhas_c
      rw [hinner, Complex.reCLM_apply, Complex.ofReal_re] at hre
      refine hre.congr_fun fun n ↦ ?_
      simp [Complex.reCLM_apply, RCLike.inner_apply, him m n, him l n, mul_comm]
    have heq : ∀ N : ℕ, trunc m N ⬝ᵥ trunc l N =
        ∑ n ∈ Finset.range N, (e m n).re * (e l n).re := fun N ↦
      Fin.sum_univ_eq_sum_range (fun n ↦ (e m n).re * (e l n).re) N
    simp_rw [heq]
    exact hhas_r.tendsto_sum_nat
  have hquad_tend : ∀ m l : ℕ,
      Tendsto (fun N ↦ trunc m N ⬝ᵥ finiteJacobiMatrix a b N *ᵥ trunc l N) atTop
        (𝓝 (lam l * (if m = l then (1 : ℝ) else 0))) := by
    intro m l
    have he_eq : ∀ n : ℕ, halfLineFormalDiff a b (e l : ℕ → ℂ) n = (lam l : ℂ) * e l n := by
      intro n
      have h := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) (he.apply_eq l)
      rw [maximalHalfLineJacobi_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have hform : ∀ N ≥ 1,
        trunc m N ⬝ᵥ finiteJacobiMatrix a b N *ᵥ trunc l N =
          lam l * (trunc m N ⬝ᵥ trunc l N) -
            a (N - 1) * (e m (N - 1)).re * (e l N).re := fun N hN ↦ by
      simp only [dotProduct]
      have hrow : ∀ i : Fin N,
          trunc m N i * (finiteJacobiMatrix a b N *ᵥ trunc l N) i =
            lam l * (trunc m N i * trunc l N i) -
              if (i : ℕ) + 1 = N then
                a (N - 1) * (e m (N - 1)).re * (e l N).re
              else 0 := fun i ↦ by
        rw [finiteJacobiMatrix_mulVec_trunc a b (him l) he_eq hN i]
        split_ifs with hi
        · have hi' : (i : ℕ) = N - 1 := by omega
          simp only [trunc, hi']; ring
        · simp only [trunc]; ring
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have hid : ∀ i : Fin N, ((i : ℕ) + 1 = N) ↔ i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
        fun i ↦ by simp only [Fin.ext_iff]; omega
      simp_rw [hid]
      simp
    have hbd_zero : Tendsto (fun N : ℕ ↦ a (N - 1) * (e m (N - 1)).re * (e l N).re) atTop
        (𝓝 0) := by
      have hm1 : Tendsto (fun N : ℕ ↦ (e m (N - 1)).re) atTop (𝓝 0) :=
        (tendsto_lp_re_zero (e m)).comp (tendsto_sub_atTop_nat 1)
      have hl0 : Tendsto (fun N : ℕ ↦ (e l N).re) atTop (𝓝 0) := tendsto_lp_re_zero (e l)
      have hprod : Tendsto (fun N : ℕ ↦ C * (|(e m (N - 1)).re| * |(e l N).re|)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul ((hm1.abs).mul (hl0.abs))
      refine squeeze_zero_norm (fun N ↦ ?_) hprod
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC (N - 1)) (by positivity)
    have ht : Tendsto (fun N : ℕ ↦ lam l * (trunc m N ⬝ᵥ trunc l N) -
        a (N - 1) * (e m (N - 1)).re * (e l N).re) atTop
        (𝓝 (lam l * (if m = l then (1 : ℝ) else 0) - 0)) :=
      ((tendsto_const_nhds.mul (hdot_tend m l)).sub hbd_zero)
    rw [sub_zero] at ht
    exact ht.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hform N hN).symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hle_ev : ∀ᶠ N in atTop, finiteJacobiEigenvalue a b N k ≤ lam k + ε / 2 := by
    have hgram_ev : ∀ (m l : Fin (k + 1)), ∀ᶠ N in atTop,
        |(trunc m.val N ⬝ᵥ trunc l.val N) - (if m = l then (1 : ℝ) else 0)| ≤
          1 / (2 * ((k : ℝ) + 1)) := fun m l ↦ by
      have hml : (if m = l then (1 : ℝ) else 0) = if m.val = l.val then 1 else 0 := by
        simp [Fin.ext_iff]
      rw [hml]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hdot_tend m.val l.val) (1 / (2 * ((k : ℝ) + 1)))
        (by positivity)
      exact eventually_atTop.mpr ⟨N₁, fun N hN ↦ (Real.dist_eq _ _ ▸ hN₁ N hN).le⟩
    have hnum_ev : ∀ (m l : Fin (k + 1)), ∀ᶠ N in atTop,
        |(trunc m.val N ⬝ᵥ finiteJacobiMatrix a b N *ᵥ trunc l.val N -
            lam k * (trunc m.val N ⬝ᵥ trunc l.val N)) -
          (lam l.val - lam k) * (if m = l then (1 : ℝ) else 0)| ≤
          ε / (4 * ((k : ℝ) + 1)) := fun m l ↦ by
      have hml : (if m = l then (1 : ℝ) else 0) = if m.val = l.val then 1 else 0 := by
        simp [Fin.ext_iff]
      rw [hml]
      have ht : Tendsto (fun N ↦ trunc m.val N ⬝ᵥ finiteJacobiMatrix a b N *ᵥ trunc l.val N -
            lam k * (trunc m.val N ⬝ᵥ trunc l.val N)) atTop
          (𝓝 ((lam l.val - lam k) * (if m.val = l.val then (1 : ℝ) else 0))) := by
        have hlim : lam l.val * (if m.val = l.val then (1 : ℝ) else 0) -
            lam k * (if m.val = l.val then (1 : ℝ) else 0) =
            (lam l.val - lam k) * (if m.val = l.val then (1 : ℝ) else 0) := by ring
        rw [← hlim]
        exact (hquad_tend m.val l.val).sub (tendsto_const_nhds.mul (hdot_tend m.val l.val))
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht (ε / (4 * ((k : ℝ) + 1))) (by positivity)
      exact eventually_atTop.mpr ⟨N₁, fun N hN ↦ (Real.dist_eq _ _ ▸ hN₁ N hN).le⟩
    have hall_gram := eventually_all.mpr fun m ↦ eventually_all.mpr fun l ↦ hgram_ev m l
    have hall_num := eventually_all.mpr fun m ↦ eventually_all.mpr fun l ↦ hnum_ev m l
    filter_upwards [eventually_gt_atTop k, hall_gram, hall_num] with N hkN hgram hnum
    let T : Fin (k + 1) → Fin N → ℝ := fun m ↦ trunc m.val N
    let Q := finiteJacobiMatrix a b N
    have hQ := isHermitian_finiteJacobiMatrix a b N
    have hquad_bounds : ∀ c : Fin (k + 1) → ℝ,
        (1 / 2) * (c ⬝ᵥ c) ≤ (∑ m : Fin (k + 1), c m • T m) ⬝ᵥ
          (∑ m : Fin (k + 1), c m • T m) ∧
        (∑ m : Fin (k + 1), c m • T m) ⬝ᵥ Q *ᵥ (∑ m : Fin (k + 1), c m • T m) -
            lam k * ((∑ m : Fin (k + 1), c m • T m) ⬝ᵥ (∑ m : Fin (k + 1), c m • T m)) ≤
          (ε / 4) * (c ⬝ᵥ c) := by
      intro c
      let y := ∑ m : Fin (k + 1), c m • T m
      have hy_dot : y ⬝ᵥ y = c ⬝ᵥ c + ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
          c m * c l * ((T m ⬝ᵥ T l) - (if m = l then (1 : ℝ) else 0)) := by
        have hcc : c ⬝ᵥ c = ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
            c m * c l * (if m = l then (1 : ℝ) else 0) := by
          simp [dotProduct]
        rw [hcc, ← Finset.sum_add_distrib]
        dsimp only [y]
        rw [sum_dotProduct]
        simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      have herr1 : |∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
          c m * c l * ((T m ⬝ᵥ T l) - (if m = l then (1 : ℝ) else 0))| ≤ (1 / 2) * (c ⬝ᵥ c) := by
        calc |∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              c m * c l * ((T m ⬝ᵥ T l) - (if m = l then (1 : ℝ) else 0))|
            ≤ ∑ m : Fin (k + 1), |∑ l : Fin (k + 1),
              c m * c l * ((T m ⬝ᵥ T l) - (if m = l then (1 : ℝ) else 0))| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              |c m * c l * ((T m ⬝ᵥ T l) - (if m = l then (1 : ℝ) else 0))| :=
              Finset.sum_le_sum fun m _ ↦ abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              |c m * c l| * (1 / (2 * ((k : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hgram m l) (abs_nonneg _)
          _ = (∑ m : Fin (k + 1), ∑ l : Fin (k + 1), |c m * c l|) * (1 / (2 * ((k : ℝ) + 1))) :=
              by simp_rw [← Finset.sum_mul]
          _ ≤ (((k + 1 : ℕ) : ℝ) * (c ⬝ᵥ c)) * (1 / (2 * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (sum_abs_mul_le_card_mul_dot c) (by positivity)
          _ = (1 / 2) * (c ⬝ᵥ c) := by
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              push_cast; field_simp
      have hy_low : (1 / 2) * (c ⬝ᵥ c) ≤ y ⬝ᵥ y := by
        linarith [(abs_le.mp herr1).1]
      have hy_num : y ⬝ᵥ Q *ᵥ y - lam k * (y ⬝ᵥ y) =
          ∑ m : Fin (k + 1), (c m) ^ 2 * (lam m.val - lam k) +
          ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
            c m * c l * ((T m ⬝ᵥ Q *ᵥ T l - lam k * (T m ⬝ᵥ T l)) -
              (lam l.val - lam k) * (if m = l then (1 : ℝ) else 0)) := by
        have hdiag : ∑ m : Fin (k + 1), (c m) ^ 2 * (lam m.val - lam k) =
            ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              c m * c l * ((lam l.val - lam k) * (if m = l then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [sq]
        rw [hdiag, ← Finset.sum_add_distrib]
        dsimp only [y]
        simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      have hdiag_nonpos : ∑ m : Fin (k + 1), (c m) ^ 2 * (lam m.val - lam k) ≤ 0 :=
        Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (sub_nonpos.mpr (he.monotone (Nat.lt_succ_iff.mp m.isLt)))
      have herr2 : ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
          c m * c l * ((T m ⬝ᵥ Q *ᵥ T l - lam k * (T m ⬝ᵥ T l)) -
            (lam l.val - lam k) * (if m = l then (1 : ℝ) else 0)) ≤ (ε / 4) * (c ⬝ᵥ c) := by
        calc ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              c m * c l * ((T m ⬝ᵥ Q *ᵥ T l - lam k * (T m ⬝ᵥ T l)) -
                (lam l.val - lam k) * (if m = l then (1 : ℝ) else 0))
            ≤ ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              |c m * c l * ((T m ⬝ᵥ Q *ᵥ T l - lam k * (T m ⬝ᵥ T l)) -
                (lam l.val - lam k) * (if m = l then (1 : ℝ) else 0))| :=
              Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ le_abs_self _
          _ ≤ ∑ m : Fin (k + 1), ∑ l : Fin (k + 1),
              |c m * c l| * (ε / (4 * ((k : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hnum m l) (abs_nonneg _)
          _ = (∑ m : Fin (k + 1), ∑ l : Fin (k + 1), |c m * c l|) * (ε / (4 * ((k : ℝ) + 1))) :=
              by simp_rw [← Finset.sum_mul]
          _ ≤ (((k + 1 : ℕ) : ℝ) * (c ⬝ᵥ c)) * (ε / (4 * ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (sum_abs_mul_le_card_mul_dot c) (by positivity)
          _ = (ε / 4) * (c ⬝ᵥ c) := by
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              push_cast; field_simp
      exact ⟨hy_low, by linarith⟩
    have hT_li : LinearIndependent ℝ T := by
      rw [Fintype.linearIndependent_iff]
      intro c hc m
      have h0 : (∑ i : Fin (k + 1), c i • T i) ⬝ᵥ (∑ i : Fin (k + 1), c i • T i) = 0 := by
        rw [hc, zero_dotProduct]
      have hle0 : (1 / 2) * (c ⬝ᵥ c) ≤ 0 := (hquad_bounds c).1.trans h0.le
      have hcc0 : c ⬝ᵥ c = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      exact congrFun (dotProduct_self_eq_zero.mp hcc0) m
    let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range T)
    have hW_dim : Module.finrank ℝ W = k + 1 := by
      rw [finrank_span_eq_card hT_li, Fintype.card_fin]
    have hW_ray : ∀ y ∈ W, y ≠ 0 → Matrix.rayleighQuotient Q y ≤ lam k + ε / 2 := by
      intro y hyW hy0
      rw [Matrix.rayleighQuotient_le_iff hy0]
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyW
      obtain ⟨hlow, hnum_le⟩ := hquad_bounds c
      have heps : (ε / 4) * (c ⬝ᵥ c) ≤
          (ε / 2) * ((∑ i : Fin (k + 1), c i • T i) ⬝ᵥ (∑ i : Fin (k + 1), c i • T i)) := by
        have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ ε / 2)
        have hcc_nonneg : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        nlinarith
      linarith
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW_dim; omega
    obtain ⟨y₀, hy₀W, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hsup_le : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient Q) W ≤ lam k + ε / 2 := by
      rw [Matrix.subspaceSupNonZero_def]
      exact csSup_le ⟨_, y₀, hy₀W, hy₀0, rfl⟩ fun _ ⟨y, hyW, hy0, hr⟩ ↦ hr ▸ hW_ray y hyW hy0
    have hmin_bdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (Fin N → ℝ),
        Module.finrank ℝ F = k + 1 ∧
          Matrix.subspaceSupNonZero (Matrix.rayleighQuotient Q) F = r} := by
      have _ : Nonempty (Fin N) := ⟨⟨0, Nat.zero_lt_of_lt hkN⟩⟩
      refine ⟨hQ.eigenvaluesInc ⟨0, Fintype.card_pos⟩, fun _ ⟨F, hFdim, hr⟩ ↦ hr ▸ ?_⟩
      have hFne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hFdim; omega
      obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
      exact (hQ.eigenvaluesInc_zero_le_rayleighQuotient hx0).trans
        (le_csSup (hQ.bddAbove_rayleighQuotient F) ⟨x, hxF, hx0, rfl⟩)
    rw [finiteJacobiEigenvalue_of_lt hkN, hQ.eigenvaluesInc_eq_minMaxFunctional]
    simp only [Matrix.minMaxFunctional_def]
    exact (csInf_le hmin_bdd ⟨W, hW_dim, rfl⟩).trans hsup_le
  rw [← Filter.eventually_atTop]
  filter_upwards [eventually_gt_atTop k, hle_ev] with N hkN hle
  have hge := sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue hC hb hkN
  rw [hsort] at hge
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- **Monotone downward convergence of finite-section eigenvalues:** for an unreduced confining
half-line Jacobi operator (`∀ n, a n ≠ 0`, `|a_n| ≤ C`, `b_n → +∞`), the `k`-th eigenvalue of
`Q_N(a, b)` is antitone in `N ≥ k + 1`, bounded below by
`(maximalHalfLineJacobi a b).sortedEigenvalue k`, and converges to it as `N → ∞`. -/
theorem finiteJacobiEigenvalue_down_tendsto {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop) (k : ℕ) :
    AntitoneOn (fun N ↦ finiteJacobiEigenvalue a b N k) {N : ℕ | k + 1 ≤ N} ∧
      Tendsto (fun N ↦ finiteJacobiEigenvalue a b N k) atTop
        (𝓝 ((maximalHalfLineJacobi a b).sortedEigenvalue k)) ∧
      ∀ N, k < N →
        (maximalHalfLineJacobi a b).sortedEigenvalue k ≤ finiteJacobiEigenvalue a b N k :=
  ⟨fun _ hN₁ _ _ h12 ↦ finiteJacobiEigenvalue_antitone_size a b hN₁ h12,
    tendsto_finiteJacobiEigenvalue ha hC hb k,
    fun _ hkN ↦ sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue hC hb hkN⟩

private lemma padFinVecToLp_snoc_zero {N : ℕ} (v : Fin N → ℝ) :
    padFinVecToLp (Fin.snoc v 0) = padFinVecToLp v := by
  ext n
  by_cases hn : n < N
  · rw [padFinVecToLp_apply_lt _ (Nat.lt_succ_of_lt hn), padFinVecToLp_apply_lt _ hn]
    have hcast :
        (⟨n, Nat.lt_succ_of_lt hn⟩ : Fin (N + 1)) = (⟨n, hn⟩ : Fin N).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · rw [padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hn)]
    by_cases hlt : n < N + 1
    · rw [padFinVecToLp_apply_lt _ hlt]
      have hlast : (⟨n, hlt⟩ : Fin (N + 1)) = Fin.last N := by
        ext; simp only [Fin.val_last]; omega
      rw [hlast, Fin.snoc_last, Complex.ofReal_zero]
    · rw [padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hlt)]

private lemma padFinVecToLp_sub {N : ℕ} (u v : Fin N → ℝ) :
    padFinVecToLp (u - v) = padFinVecToLp u - padFinVecToLp v := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by ext i; simp, padFinVecToLp_add,
    padFinVecToLp_smul]
  simp [sub_eq_add_neg]

private lemma abs_entry_le_one_of_norm_toLp_le_one {N : ℕ} {v : Fin N → ℝ}
    (hv : ‖WithLp.toLp 2 v‖ ≤ 1) (i : Fin N) : |v i| ≤ 1 := by
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin N, (v j) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  have hsum_le : ∑ j : Fin N, (v j) ^ 2 ≤ 1 := by
    rw [← h2]
    nlinarith [norm_nonneg (WithLp.toLp 2 v), hv]
  have hsq : (v i) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans hsum_le
  nlinarith [abs_nonneg (v i), sq_abs (v i)]

/-! ### Boundary Decay and Quantitative Sign-Aligned Eigenvector Convergence -/

/-- **Boundary entry decay for finite-section eigenvectors:** if `‖v‖₂ ≤ 1` satisfies
`Q_{m+2}(a, b) v = μ v` with `|a_n| ≤ C` and `b_{m+1} - μ, b_m - μ > 0`, then the last
coordinate obeys `|v_{m+1}| ≤ 2 C^2 / ((b_{m+1} - μ)(b_m - μ))`. -/
theorem abs_last_eigenvector_le {a b : ℕ → ℝ} {m : ℕ} {C : ℝ} (hC : ∀ n, |a n| ≤ C)
    {μ : ℝ} {v : Fin (m + 2) → ℝ}
    (hv_eig : finiteJacobiMatrix a b (m + 2) *ᵥ v = μ • v)
    (hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1)
    (h1 : 0 < b (m + 1) - μ) (h0 : 0 < b m - μ) :
    |v (Fin.last (m + 1))| ≤ (2 * C ^ 2) / ((b (m + 1) - μ) * (b m - μ)) := by
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  have hv_abs : ∀ i : Fin (m + 2), |v i| ≤ 1 := abs_entry_le_one_of_norm_toLp_le_one hv_norm
  have hrow1 := congrFun hv_eig (Fin.last (m + 1))
  rw [finiteJacobiMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hrow1
  have hm_lt : m < m + 2 := by omega
  have hnot1 : ¬ (Fin.last (m + 1) : ℕ) + 1 < m + 2 := by simp
  have hpos1 : 0 < (Fin.last (m + 1) : ℕ) := by simp
  rw [dite_eq_left hpos1, dite_eq_right hnot1, add_zero] at hrow1
  simp only [Fin.val_last, Nat.add_sub_cancel] at hrow1
  have hlast_eq : (b (m + 1) - μ) * v (Fin.last (m + 1)) = -(a m * v ⟨m, hm_lt⟩) := by
    linarith
  have hlast_bound : (b (m + 1) - μ) * |v (Fin.last (m + 1))| ≤ C * |v ⟨m, hm_lt⟩| := by
    have hmul :
        (b (m + 1) - μ) * |v (Fin.last (m + 1))| = |a m| * |v ⟨m, hm_lt⟩| := by
      rw [← abs_of_pos h1, ← abs_mul, hlast_eq, abs_neg, abs_mul]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (hC m) (abs_nonneg _)
  have hrow0 := congrFun hv_eig ⟨m, hm_lt⟩
  rw [finiteJacobiMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hrow0
  have hm1_lt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
  rw [dite_eq_left hm1_lt] at hrow0
  have hsucc_eq : (⟨m + 1, hm1_lt⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
    ext; simp
  rw [hsucc_eq] at hrow0
  have hmid_eq :
      (b m - μ) * v ⟨m, hm_lt⟩ =
        -((if hpos : 0 < m then
            a (m - 1) * v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩
          else 0) + a m * v (Fin.last (m + 1))) := by
    linarith
  have hprev_le :
      |(if hpos : 0 < m then
          a (m - 1) * v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩
        else 0)| ≤ C := by
    split_ifs with hpos
    · rw [abs_mul]
      calc |a (m - 1)| * |v _|
          ≤ C * 1 := mul_le_mul (hC (m - 1)) (hv_abs _) (abs_nonneg _) hC0
        _ = C := mul_one C
    · simpa using hC0
  have hnext_le : |a m * v (Fin.last (m + 1))| ≤ C := by
    rw [abs_mul]
    calc |a m| * |v (Fin.last (m + 1))|
        ≤ C * 1 := mul_le_mul (hC m) (hv_abs _) (abs_nonneg _) hC0
      _ = C := mul_one C
  have hmid_bound : (b m - μ) * |v ⟨m, hm_lt⟩| ≤ 2 * C := by
    have hmul :
        (b m - μ) * |v ⟨m, hm_lt⟩| =
          |(if hpos : 0 < m then
              a (m - 1) * v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩
            else 0) + a m * v (Fin.last (m + 1))| := by
      rw [← abs_of_pos h0, ← abs_mul, hmid_eq, abs_neg]
    rw [hmul]
    exact (abs_add_le _ _).trans (by linarith)
  rw [le_div_iff₀ (mul_pos h1 h0)]
  calc |v (Fin.last (m + 1))| * ((b (m + 1) - μ) * (b m - μ))
      = (b m - μ) * ((b (m + 1) - μ) * |v (Fin.last (m + 1))|) := by ring
    _ ≤ (b m - μ) * (C * |v ⟨m, hm_lt⟩|) :=
        mul_le_mul_of_nonneg_left hlast_bound h0.le
    _ = C * ((b m - μ) * |v ⟨m, hm_lt⟩|) := by ring
    _ ≤ C * (2 * C) := mul_le_mul_of_nonneg_left hmid_bound hC0
    _ = 2 * C ^ 2 := by ring

private lemma abs_last_eigenvector_le_nat {a b : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) {μ : ℝ} {v : Fin N → ℝ}
    (hv_eig : finiteJacobiMatrix a b N *ᵥ v = μ • v)
    (hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1)
    (h1 : 0 < b (N - 1) - μ) (h0 : 0 < b (N - 2) - μ) :
    |v ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩| ≤
      (2 * C ^ 2) / ((b (N - 1) - μ) * (b (N - 2) - μ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simpa [Fin.last] using abs_last_eigenvector_le hC hv_eig hv_norm h1 h0

private lemma one_sub_snoc_dot_sq_le {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {C : ℝ}
    (hC : ∀ n, |a n| ≤ C) {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {δ μ₀ B : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j : Fin (N + 1), j.val ≠ k → δ ≤ |finiteJacobiEigenvalue a b (N + 1) j.val - μ₀|)
    {v₀ : Fin N → ℝ} {v₁ : Fin (N + 1) → ℝ}
    (hv₀_norm : ‖WithLp.toLp 2 v₀‖ = 1) (hv₁_norm : ‖WithLp.toLp 2 v₁‖ = 1)
    (hv₀_eig : finiteJacobiMatrix a b N *ᵥ v₀ = μ₀ • v₀)
    (hv₁_eig : finiteJacobiMatrix a b (N + 1) *ᵥ v₁ = finiteJacobiEigenvalue a b (N + 1) k • v₁)
    (hlast : |v₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩| ≤ B) :
    1 - (Fin.snoc v₀ 0 ⬝ᵥ v₁) ^ 2 ≤ (N : ℝ) * (C * B / δ) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hlast
  obtain ⟨bN, hbN_eq, hbN_eig⟩ := exists_orthonormal_eigenbasis_finiteJacobiMatrix a b (N + 1)
  let u : Fin (N + 1) → ℝ := Fin.snoc v₀ 0
  let uLp : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 u
  have huLp_norm : ‖uLp‖ = 1 := by
    dsimp only [uLp, u]
    rw [← norm_padFinVecToLp, padFinVecToLp_snoc_zero, norm_padFinVecToLp, hv₀_norm]
  let kidx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hcol : ∃ c : ℝ, v₁ = c • (bN kidx).ofLp := by
    have hk_ne : (bN kidx).ofLp ≠ 0 := by
      intro h0
      have hb0 : bN kidx = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
      have hn : ‖bN kidx‖ = 1 := bN.orthonormal.1 kidx
      rw [hb0, norm_zero] at hn
      norm_num at hn
    exact finiteJacobiMatrix_eigenvector_collinear (fun i _ ↦ ha i) (hbN_eig kidx) hv₁_eig hk_ne
  obtain ⟨c, hc⟩ := hcol
  have hc_sq : c ^ 2 = 1 := by
    have hnorm : ‖WithLp.toLp 2 v₁‖ = |c| * ‖bN kidx‖ := by
      have hlp : WithLp.toLp 2 v₁ = c • bN kidx := by
        ext i; simp [hc]
      rw [hlp, norm_smul, Real.norm_eq_abs]
    rw [hv₁_norm, bN.orthonormal.1 kidx, mul_one] at hnorm
    calc c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      _ = 1 := by rw [← hnorm, one_pow]
  have hinner_dot : ∀ j : Fin (N + 1), ⟪bN j, uLp⟫_ℝ = (bN j).ofLp ⬝ᵥ u := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hk_sq : (u ⬝ᵥ v₁) ^ 2 = ⟪bN kidx, uLp⟫_ℝ ^ 2 := by
    rw [hc, dotProduct_smul, smul_eq_mul, mul_pow, hc_sq, one_mul, hinner_dot kidx, dotProduct_comm]
  have hparseval : ∑ j : Fin (N + 1), ⟪bN j, uLp⟫_ℝ ^ 2 = 1 := by
    rw [bN.sum_sq_inner_right uLp, huLp_norm, one_pow]
  have hsplit : 1 - (u ⬝ᵥ v₁) ^ 2 = ∑ j ∈ Finset.univ.erase kidx, ⟪bN j, uLp⟫_ℝ ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin (N + 1) ↦ ⟪bN j, uLp⟫_ℝ ^ 2)
      (Finset.mem_univ kidx)
    rw [hparseval] at hadd
    linarith [hk_sq]
  have hj_bound : ∀ j ∈ Finset.univ.erase kidx, |⟪bN j, uLp⟫_ℝ| ≤ C * B / δ := by
    intro j hj
    have hjne : j ≠ kidx := Finset.ne_of_mem_erase hj
    have hjne_val : j.val ≠ k := fun h ↦ hjne (Fin.ext h)
    let w : Fin (N + 1) → ℝ := (bN j).ofLp
    have hw_norm : ‖WithLp.toLp 2 w‖ ≤ 1 := by
      have hlp : WithLp.toLp 2 w = bN j := WithLp.toLp_ofLp 2 (bN j)
      rw [hlp, bN.orthonormal.1 j]
    have hw_last : |w (Fin.last N)| ≤ 1 := abs_entry_le_one_of_norm_toLp_le_one hw_norm _
    let Q := finiteJacobiMatrix a b (N + 1)
    have hQT : Qᵀ = Q := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_finiteJacobiMatrix a b (N + 1)).eq
    have hsym : (Q *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (Q *ᵥ u) := by
      rw [← Matrix.vecMul_transpose, hQT, ← Matrix.dotProduct_mulVec]
    have hQ_u : Q *ᵥ u =
        μ₀ • u + (a (N - 1) * v₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) •
          Pi.single (Fin.last N) 1 :=
      finiteJacobiMatrix_mulVec_snoc_zero_of_eigenvector a b hN hv₀_eig
    have hQ_w : Q *ᵥ w = finiteJacobiEigenvalue a b (N + 1) j.val • w := hbN_eig j
    have hlhs : (Q *ᵥ w) ⬝ᵥ u = finiteJacobiEigenvalue a b (N + 1) j.val * (w ⬝ᵥ u) := by
      rw [hQ_w, smul_dotProduct, smul_eq_mul]
    have hrhs : w ⬝ᵥ (Q *ᵥ u) =
        μ₀ * (w ⬝ᵥ u) + (a (N - 1) * v₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) * w (Fin.last N) := by
      rw [hQ_u, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_single, mul_one]
    have hdiff : (finiteJacobiEigenvalue a b (N + 1) j.val - μ₀) * (w ⬝ᵥ u) =
        a (N - 1) * v₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ * w (Fin.last N) := by
      linarith
    have hmul_abs : δ * |w ⬝ᵥ u| ≤ C * B := by
      calc δ * |w ⬝ᵥ u|
          ≤ |finiteJacobiEigenvalue a b (N + 1) j.val - μ₀| * |w ⬝ᵥ u| :=
            mul_le_mul_of_nonneg_right (hgap j hjne_val) (abs_nonneg _)
        _ = |a (N - 1)| * |v₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩| * |w (Fin.last N)| := by
            rw [← abs_mul, hdiff, abs_mul, abs_mul]
        _ ≤ C * B * 1 := by
            refine mul_le_mul (mul_le_mul (hC (N - 1)) hlast (abs_nonneg _) hC0) hw_last
              (abs_nonneg _) (mul_nonneg hC0 hB0)
        _ = C * B := mul_one _
    rw [hinner_dot j]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  rw [hsplit]
  calc ∑ j ∈ Finset.univ.erase kidx, ⟪bN j, uLp⟫_ℝ ^ 2
      ≤ ∑ _ ∈ Finset.univ.erase kidx, (C * B / δ) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [← sq_abs ⟪bN j, uLp⟫_ℝ]
        exact sq_le_sq' (by linarith [abs_nonneg ⟪bN j, uLp⟫_ℝ, hj_bound j hj]) (hj_bound j hj)
    _ = ((Finset.univ.erase kidx).card : ℝ) * (C * B / δ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) * (C * B / δ) ^ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ kidx), Finset.card_fin, Nat.add_sub_cancel]

private lemma norm_sub_sign_padFinVecToLp_sq {N : ℕ} {u v : Fin N → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ‖(s : ℂ) • padFinVecToLp v - padFinVecToLp u‖ ^ 2 = 2 * (1 - s * (u ⬝ᵥ v)) := by
  rw [← padFinVecToLp_smul, ← padFinVecToLp_sub, norm_padFinVecToLp]
  have hu_dot : u ⬝ᵥ u = 1 := by
    have h2 : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [← h2, hu, one_pow]
  have hv_dot : v ⬝ᵥ v = 1 := by
    have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [← h2, hv, one_pow]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖WithLp.toLp 2 (s • v - u)‖ ^ 2 = (s • v - u) ⬝ᵥ (s • v - u) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [hsq, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hv_dot, hu_dot, dotProduct_comm v u]
  linear_combination hs2

/-- **Quantitative sign-aligned finite-section eigenvector convergence:** for an unreduced
bounded-off-diagonal Jacobi operator (`∀ n, a n ≠ 0`, `|a_n| ≤ C`) with quadratic confining
diagonal growth `c₀ n^2 + c₁ ≤ b_n` (`c₀ > 0`), any sequence of unit `k`-th finite-section
eigenvectors admits signs `ξ N ∈ {1, -1}` such that `(ξ N : ℂ) • padFinVecToLp (vSeq N)`
converges in $\ell^2(\mathbb{N}; \mathbb{C})$ (with $O(N^{-7/2})$ step sizes) to a unit
eigenvector `v ∈ dom(J_{\max}(a, b))` for `(maximalHalfLineJacobi a b).sortedEigenvalue k`. -/
theorem exists_sign_aligned_tendsto_finiteJacobiEigenvector {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hb_quad : ∀ n : ℕ, c₀ * (n : ℝ) ^ 2 + c₁ ≤ b n) (k : ℕ)
    (vSeq : ∀ N : ℕ, Fin N → ℝ)
    (hv_norm : ∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1)
    (hv_eig : ∀ N : ℕ, k < N →
      finiteJacobiMatrix a b N *ᵥ vSeq N = finiteJacobiEigenvalue a b N k • vSeq N) :
    ∃ (ξ : ℕ → ℝ) (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (maximalHalfLineJacobi a b).domain),
      (∀ N, ξ N = 1 ∨ ξ N = -1) ∧
        ‖v‖ = 1 ∧
        Tendsto (fun N ↦ (ξ N : ℂ) • padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
        maximalHalfLineJacobi a b ⟨v, hv_dom⟩ =
          ((maximalHalfLineJacobi a b).sortedEigenvalue k : ℂ) • v := by
  have hb : Tendsto b atTop atTop := by
    have hq : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ 2 + c₁) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop |>.const_mul_atTop hc₀).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hb_quad hq
  let lam := (maximalHalfLineJacobi a b).sortedEigenvalue
  have hlam_strict : StrictMono lam := strictMono_maximalHalfLineJacobi_sortedEigenvalue ha hC hb
  let δ : ℝ :=
    if hk0 : k = 0 then (lam 1 - lam 0) / 3
    else min ((lam (k + 1) - lam k) / 3) ((lam k - lam (k - 1)) / 3)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    by_cases hk0 : k = 0
    · rw [dite_eq_left hk0]
      have h01 : lam 0 < lam 1 := hlam_strict Nat.zero_lt_one
      linarith
    · rw [dite_eq_right hk0]
      have hkm1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
      have hkp1 : k < k + 1 := Nat.lt_succ_self k
      exact lt_min (by linarith [hlam_strict hkp1]) (by linarith [hlam_strict hkm1])
  have hδ_le_succ : δ ≤ (lam (k + 1) - lam k) / 3 := by
    dsimp only [δ]
    by_cases hk0 : k = 0
    · rw [dite_eq_left hk0, hk0, zero_add]
    · rw [dite_eq_right hk0]; exact min_le_left _ _
  obtain ⟨M₁, hM₁⟩ :=
    Metric.tendsto_atTop.mp (tendsto_finiteJacobiEigenvalue ha hC hb k) δ hδ_pos
  obtain ⟨M₂, hM₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_finiteJacobiEigenvalue ha hC hb (k - 1)) δ hδ_pos
  obtain ⟨Mq, hMq⟩ := exists_nat_ge ((lam k + δ - c₁) / (c₀ / 4))
  let M : ℕ := max (max 7 (k + 2)) (max M₁ (max M₂ Mq))
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  let K₁ : ℝ := 32 * C ^ 2 / c₀ ^ 2
  have hK₁0 : 0 ≤ K₁ := by positivity
  let K₂ : ℝ := (C * K₁ / δ) ^ 2
  let K₃ : ℝ := Real.sqrt (2 * K₂)
  let s : ℕ → ℝ := fun N ↦ if 0 ≤ Fin.snoc (vSeq N) 0 ⬝ᵥ vSeq (N + 1) then 1 else -1
  have hs_pm : ∀ N, s N = 1 ∨ s N = -1 := fun N ↦ by
    dsimp only [s]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let ξ : ℕ → ℝ := Nat.rec 1 fun N prev ↦ if N < M then 1 else prev * s N
  have hξ_pm : ∀ N, ξ N = 1 ∨ ξ N = -1 := by
    intro N
    induction N with
    | zero => exact Or.inl rfl
    | succ N ih =>
      change (if N < M then 1 else ξ N * s N) = 1 ∨
        (if N < M then 1 else ξ N * s N) = -1
      split_ifs with hlt
      · exact Or.inl rfl
      · rcases ih with h1 | h1 <;> rcases hs_pm N with h2 | h2 <;> simp [h1, h2]
  let seq : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ Complex.ofReal (ξ N) • padFinVecToLp (vSeq N)
  have hdist_step : ∀ N, M ≤ N →
      dist (seq N) (seq (N + 1)) ≤ K₃ * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹ := by
    intro N hNM
    have hM_le : 7 ≤ N ∧ k + 2 ≤ N ∧ M₁ ≤ N ∧ M₂ ≤ N ∧ Mq ≤ N := by
      dsimp only [M] at hNM
      omega
    rcases hM_le with ⟨hN7, hk2N, hNM₁, hNM₂, hNMq⟩
    have hkN : k < N := by omega
    have hkN1 : k < N + 1 := by omega
    have hN1 : 1 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlam_N : finiteJacobiEigenvalue a b N k < lam k + δ := by
      have hd := hM₁ N hNM₁
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hgap : ∀ j : Fin (N + 1), j.val ≠ k →
        δ ≤ |finiteJacobiEigenvalue a b (N + 1) j.val - finiteJacobiEigenvalue a b N k| := by
      intro j hjne
      rcases lt_or_gt_of_ne hjne with hj_lt | hj_gt
      · have hk_ne : k ≠ 0 := by omega
        have hδ_le_pred : δ ≤ (lam k - lam (k - 1)) / 3 := by
          dsimp only [δ]
          rw [dite_eq_right hk_ne]
          exact min_le_right _ _
        have hj_le : finiteJacobiEigenvalue a b (N + 1) j.val ≤
            finiteJacobiEigenvalue a b (N + 1) (k - 1) :=
          finiteJacobiEigenvalue_mono_idx a b (Nat.le_pred_of_lt hj_lt) (by omega)
        have hpred_lt : finiteJacobiEigenvalue a b (N + 1) (k - 1) < lam (k - 1) + δ := by
          have hd := hM₂ (N + 1) (by omega)
          rw [Real.dist_eq, abs_lt] at hd
          linarith
        have hk_ge : lam k ≤ finiteJacobiEigenvalue a b N k :=
          sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue hC hb hkN
        have hsub : δ ≤ finiteJacobiEigenvalue a b N k -
            finiteJacobiEigenvalue a b (N + 1) j.val := by
          linarith
        exact hsub.trans (by rw [← neg_sub]; exact neg_le_abs _)
      · have hj_ge : finiteJacobiEigenvalue a b (N + 1) (k + 1) ≤
            finiteJacobiEigenvalue a b (N + 1) j.val :=
          finiteJacobiEigenvalue_mono_idx a b (Nat.succ_le_of_lt hj_gt) j.isLt
        have hsucc_ge : lam (k + 1) ≤ finiteJacobiEigenvalue a b (N + 1) (k + 1) :=
          sortedEigenvalue_maximalHalfLineJacobi_le_finiteJacobiEigenvalue hC hb (by omega)
        have hsub : δ ≤ finiteJacobiEigenvalue a b (N + 1) j.val -
            finiteJacobiEigenvalue a b N k := by
          linarith
        exact hsub.trans (le_abs_self _)
    let m : ℕ := N - 2
    have hm_eq : m + 2 = N := by omega
    have hb_quad_tail : ∀ j : ℕ, m ≤ j →
        (c₀ / 4) * (N : ℝ) ^ 2 ≤ b j - finiteJacobiEigenvalue a b N k := by
      intro j hmj
      have hN_ge7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
      have hMq_le : (lam k + δ - c₁) / (c₀ / 4) ≤ (N : ℝ) :=
        hMq.trans (by exact_mod_cast hNMq)
      have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hq_tail : lam k + δ - c₁ ≤ (c₀ / 4) * (N : ℝ) ^ 2 := by
        have h1 : lam k + δ - c₁ ≤ (c₀ / 4) * (N : ℝ) := by
          have hdiv := (div_le_iff₀ (by positivity : 0 < c₀ / 4)).mp hMq_le
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hN_le_sq (by positivity))
      have hm_cast : (m : ℝ) = (N : ℝ) - 2 := by
        have hcast : (m : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hm_eq
        linarith
      have hm_sq : (1 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [hm_cast]
        nlinarith [mul_nonneg (sub_nonneg.mpr hN_ge7) (by linarith : 0 ≤ (N : ℝ) - 1)]
      have hj_sq : (m : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
        have h1 : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hbj := hb_quad j
      nlinarith
    have hb_quad_m := hb_quad_tail m le_rfl
    have hb_quad_m1 := hb_quad_tail (m + 1) (Nat.le_succ m)
    have hpos_m : 0 < b (N - 2) - finiteJacobiEigenvalue a b N k :=
      lt_of_lt_of_le (by positivity) hb_quad_m
    have hpos_m1 : 0 < b (N - 1) - finiteJacobiEigenvalue a b N k := by
      have hm1 : N - 1 = m + 1 := by omega
      rw [hm1]
      exact lt_of_lt_of_le (by positivity) hb_quad_m1
    have hlast_est : |vSeq N ⟨N - 1, Nat.sub_lt hN1 Nat.one_pos⟩| ≤ K₁ / (N : ℝ) ^ 4 := by
      have hraw := abs_last_eigenvector_le_nat hN2 hC (hv_eig N hkN) (hv_norm N hkN).le
        hpos_m1 hpos_m
      have hm1 : N - 1 = m + 1 := by omega
      have hden_le :
          ((c₀ / 4) * (N : ℝ) ^ 2) * ((c₀ / 4) * (N : ℝ) ^ 2) ≤
            (b (N - 1) - finiteJacobiEigenvalue a b N k) *
              (b (N - 2) - finiteJacobiEigenvalue a b N k) := by
        rw [hm1]
        exact mul_le_mul hb_quad_m1 hb_quad_m (by positivity)
          ((by positivity : 0 ≤ (c₀ / 4) * (N : ℝ) ^ 2).trans hb_quad_m1)
      have hdiv_le :
          (2 * C ^ 2) / ((b (N - 1) - finiteJacobiEigenvalue a b N k) *
              (b (N - 2) - finiteJacobiEigenvalue a b N k)) ≤
            (2 * C ^ 2) / (((c₀ / 4) * (N : ℝ) ^ 2) * ((c₀ / 4) * (N : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hfrac :
          (2 * C ^ 2) / (((c₀ / 4) * (N : ℝ) ^ 2) * ((c₀ / 4) * (N : ℝ) ^ 2)) =
            K₁ / (N : ℝ) ^ 4 := by
        dsimp only [K₁]
        have hc0ne : c₀ ≠ 0 := hc₀.ne'
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp
        ring
      exact hraw.trans (hdiv_le.trans_eq hfrac)
    let uN : Fin (N + 1) → ℝ := Fin.snoc (vSeq N) 0
    have hone_sub := one_sub_snoc_dot_sq_le ha hC hN1 hkN hδ_pos hgap
      (hv_norm N hkN) (hv_norm (N + 1) hkN1) (hv_eig N hkN) (hv_eig (N + 1) hkN1) hlast_est
    have hone_sub' : 1 - (uN ⬝ᵥ vSeq (N + 1)) ^ 2 ≤ K₂ / (N : ℝ) ^ 7 := by
      have hsimp : (N : ℝ) * (C * (K₁ / (N : ℝ) ^ 4) / δ) ^ 2 = K₂ / (N : ℝ) ^ 7 := by
        dsimp only [K₂]; have hNne := hNpos.ne'; have hδne := hδ_pos.ne'; field_simp
      exact hone_sub.trans_eq hsimp
    have hdot_abs_le : |uN ⬝ᵥ vSeq (N + 1)| ≤ 1 := by
      let uLp := WithLp.toLp 2 uN
      have hu_norm : ‖uLp‖ = 1 := by
        dsimp only [uLp, uN]
        rw [← norm_padFinVecToLp, padFinVecToLp_snoc_zero, norm_padFinVecToLp, hv_norm N hkN]
      have hcs : |⟪uLp, WithLp.toLp 2 (vSeq (N + 1))⟫_ℝ| ≤
          ‖uLp‖ * ‖WithLp.toLp 2 (vSeq (N + 1))‖ :=
        abs_real_inner_le_norm _ _
      have hdot_eq : ⟪uLp, WithLp.toLp 2 (vSeq (N + 1))⟫_ℝ = uN ⬝ᵥ vSeq (N + 1) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hdot_eq, hu_norm, hv_norm (N + 1) hkN1, mul_one] at hcs
      exact hcs
    have hs_dot : s N * (uN ⬝ᵥ vSeq (N + 1)) = |uN ⬝ᵥ vSeq (N + 1)| := by
      dsimp only [s, uN]
      split_ifs with hnonneg
      · rw [one_mul, abs_of_nonneg hnonneg]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnonneg)]
    have hnot_lt : ¬ N < M := not_lt_of_ge hNM
    have hξ_succ : ξ (N + 1) = ξ N * s N := by
      change (if N < M then 1 else ξ N * s N) = ξ N * s N
      split_ifs; rfl
    have hdist_eq :
        dist (seq N) (seq (N + 1)) =
          ‖Complex.ofReal (s N) • padFinVecToLp (vSeq (N + 1)) - padFinVecToLp (vSeq N)‖ := by
      rw [dist_comm, dist_eq_norm]
      have hfactor : seq (N + 1) - seq N =
          Complex.ofReal (ξ N) •
            (Complex.ofReal (s N) • padFinVecToLp (vSeq (N + 1)) - padFinVecToLp (vSeq N)) := by
        dsimp only [seq]
        rw [hξ_succ, Complex.ofReal_mul, mul_smul, smul_sub]
      rw [hfactor, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hξ_abs : |ξ N| = 1 := by
        rcases hξ_pm N with h1 | h1 <;> simp [h1]
      rw [hξ_abs, one_mul]
    have hsq_bound : dist (seq N) (seq (N + 1)) ^ 2 ≤ (K₃ * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹) ^ 2 := by
      have hsnoc_norm : ‖WithLp.toLp 2 uN‖ = 1 := by
        dsimp only [uN]
        rw [← norm_padFinVecToLp, padFinVecToLp_snoc_zero, norm_padFinVecToLp, hv_norm N hkN]
      have hnorm_sq' := norm_sub_sign_padFinVecToLp_sq hsnoc_norm (hv_norm (N + 1) hkN1) (hs_pm N)
      dsimp only [uN] at hnorm_sq'
      rw [padFinVecToLp_snoc_zero] at hnorm_sq'
      rw [hdist_eq]
      change ‖(s N : ℂ) • padFinVecToLp (vSeq (N + 1)) - padFinVecToLp (vSeq N)‖ ^ 2 ≤ _
      rw [hnorm_sq']
      change 2 * (1 - s N * (uN ⬝ᵥ vSeq (N + 1))) ≤ _
      rw [hs_dot]
      have hr : 1 - |uN ⬝ᵥ vSeq (N + 1)| ≤ 1 - (uN ⬝ᵥ vSeq (N + 1)) ^ 2 := by
        have h0r : 0 ≤ |uN ⬝ᵥ vSeq (N + 1)| := abs_nonneg _
        rw [← sq_abs (uN ⬝ᵥ vSeq (N + 1))]
        nlinarith
      have h2K₂ : 2 * (1 - |uN ⬝ᵥ vSeq (N + 1)|) ≤ 2 * K₂ / (N : ℝ) ^ 7 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hr.trans hone_sub') (by norm_num)
      have hK₃_sq : (K₃ * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹) ^ 2 = 2 * K₂ / (N : ℝ) ^ 7 := by
        have hK₂0 : 0 ≤ 2 * K₂ := by positivity
        have hrpow : ((N : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 7 := by
          rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg N)]
          norm_num
        rw [mul_pow, Real.sq_sqrt hK₂0, inv_pow, hrpow, div_eq_mul_inv]
      exact h2K₂.trans_eq hK₃_sq.symm
    have hnonneg_rhs : 0 ≤ K₃ * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹ := by positivity
    nlinarith [dist_nonneg (x := seq N) (y := seq (N + 1))]
  have hsum_dist : Summable fun N : ℕ ↦ dist (seq N) (seq (N + 1)) := by
    have hbound : Summable fun N : ℕ ↦ K₃ * ((N : ℝ) ^ (7 / 2 : ℝ))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 7 / 2)).mul_left K₃
    refine Summable.of_norm_bounded_eventually_nat hbound ?_
    filter_upwards [eventually_ge_atTop M] with N hNM
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hdist_step N hNM
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hv_norm : ‖v‖ = 1 := by
    have ht1 : Tendsto (fun N ↦ ‖seq N‖) atTop (𝓝 ‖v‖) := hv_tend.norm
    have hev : ∀ᶠ N in atTop, ‖seq N‖ = 1 := by
      filter_upwards [eventually_gt_atTop k] with N hkN
      dsimp only [seq]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_padFinVecToLp, hv_norm N hkN,
        mul_one]
      rcases hξ_pm N with h1 | h1 <;> simp [h1]
    have ht2 : Tendsto (fun N ↦ ‖seq N‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique ht1 ht2
  have hcoord : ∀ n : ℕ, Tendsto (fun N ↦ seq N n) atTop (𝓝 (v n)) := fun n ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa [FunLike.coe_sub] using lp.norm_apply_le_norm (by norm_num) (seq N - v) n)
        (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend)
  have heig_coord : ∀ n : ℕ, halfLineFormalDiff a b (v : ℕ → ℂ) n = (lam k : ℂ) * v n := by
    intro n
    have heq_ev : ∀ᶠ N in atTop,
        halfLineFormalDiff a b (seq N : ℕ → ℂ) n =
          (finiteJacobiEigenvalue a b N k : ℂ) * seq N n := by
      filter_upwards [eventually_gt_atTop (max n k)] with N hNmax
      have hnN : n < N := (le_max_left n k).trans_lt hNmax
      have hkN : k < N := (le_max_right n k).trans_lt hNmax
      have hN1 : 1 ≤ N := Nat.one_le_of_lt hkN
      have hdomN := padFinVecToLp_mem_maximalHalfLineJacobi_domain a b (vSeq N)
      have hact := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n)
        (maximalHalfLineJacobi_padFinVecToLp_eigenvector a b hN1 (hv_eig N hkN) hdomN)
      rw [maximalHalfLineJacobi_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 N 1 hnN.ne, mul_zero, add_zero] at hact
      have hseq_fn :
          (seq N : ℕ → ℂ) = Complex.ofReal (ξ N) • (padFinVecToLp (vSeq N) : ℕ → ℂ) := by
        dsimp only [seq]
        rw [FunLike.coe_smul]
      rw [hseq_fn, halfLineFormalDiff_smul, hact, Pi.smul_apply, smul_eq_mul]
      ring
    have hlhs_tend : Tendsto (fun N ↦ halfLineFormalDiff a b (seq N : ℕ → ℂ) n) atTop
        (𝓝 (halfLineFormalDiff a b (v : ℕ → ℂ) n)) := by
      cases n with
      | zero =>
        simp_rw [halfLineFormalDiff_zero]
        exact ((tendsto_const_nhds.mul (hcoord 1)).add (tendsto_const_nhds.mul (hcoord 0)))
      | succ r =>
        simp_rw [halfLineFormalDiff_succ]
        exact ((tendsto_const_nhds.mul (hcoord (r + 2))).add
          (tendsto_const_nhds.mul (hcoord (r + 1)))).add (tendsto_const_nhds.mul (hcoord r))
    have hrhs_tend : Tendsto (fun N ↦ (finiteJacobiEigenvalue a b N k : ℂ) * seq N n) atTop
        (𝓝 ((lam k : ℂ) * v n)) := by
      have hlam_c : Tendsto (fun N ↦ (finiteJacobiEigenvalue a b N k : ℂ)) atTop (𝓝 (lam k : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (lam k)).comp (tendsto_finiteJacobiEigenvalue ha hC hb k)
      exact hlam_c.mul (hcoord n)
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (heq_ev.mono fun _ h ↦ h.symm))
  have hv_dom : v ∈ (maximalHalfLineJacobi a b).domain := by
    rw [mem_maximalHalfLineJacobi_domain_iff]
    have hmem := lp.memℓp ((lam k : ℂ) • v)
    have heq_fun : halfLineFormalDiff a b (v : ℕ → ℂ) = (((lam k : ℂ) • v : lp _ 2) : ℕ → ℂ) := by
      ext n
      rw [heig_coord n, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq_fun]
    exact hmem
  refine ⟨ξ, v, hv_dom, hξ_pm, hv_norm, hv_tend, ?_⟩
  ext n
  rw [maximalHalfLineJacobi_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heig_coord n]

/-- Concrete witness for finite-section eigenvalue and sign-aligned eigenvector convergence on
the quadratic confining model `a ≡ -1`, `b_n = (n + 1)^2 + 2` (`k = 0`). -/
theorem finiteSection_quadratic_witness :
    let a : ℕ → ℝ := fun _ ↦ -1
    let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ 2 + 2
    let vSeq : ∀ N : ℕ, Fin N → ℝ := fun N ↦
      if h : 0 < N then (finiteJacobiEigenvector a b N ⟨0, h⟩).ofLp else 0
    Tendsto (fun N ↦ finiteJacobiEigenvalue a b N 0) atTop
        (𝓝 ((maximalHalfLineJacobi a b).sortedEigenvalue 0)) ∧
      ∃ (ξ : ℕ → ℝ) (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (maximalHalfLineJacobi a b).domain),
        (∀ N, ξ N = 1 ∨ ξ N = -1) ∧
          ‖v‖ = 1 ∧
          Tendsto (fun N ↦ (ξ N : ℂ) • padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
          maximalHalfLineJacobi a b ⟨v, hv_dom⟩ =
            ((maximalHalfLineJacobi a b).sortedEigenvalue 0 : ℂ) • v := by
  intro a b vSeq
  have ha : ∀ n : ℕ, a n ≠ 0 := fun _ ↦ by norm_num
  have hC : ∀ n : ℕ, |a n| ≤ (1 : ℝ) := fun _ ↦ by simp [a]
  have hb_quad : ∀ n : ℕ, (1 : ℝ) * (n : ℝ) ^ 2 + 2 ≤ b n := fun n ↦ by
    dsimp only [b]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : Tendsto b atTop atTop := by
    have hq : Tendsto (fun n : ℕ ↦ (1 : ℝ) * (n : ℝ) ^ 2 + 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop |>.const_mul_atTop one_pos).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hb_quad hq
  have hv_norm : ∀ N : ℕ, 0 < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1 := fun N hN ↦ by
    dsimp only [vSeq]
    rw [dite_eq_left hN, WithLp.toLp_ofLp]
    exact (orthonormal_finiteJacobiEigenvector a b N).1 ⟨0, hN⟩
  have hv_eig : ∀ N : ℕ, 0 < N →
      finiteJacobiMatrix a b N *ᵥ vSeq N = finiteJacobiEigenvalue a b N 0 • vSeq N := fun N hN ↦ by
    dsimp only [vSeq]
    rw [dite_eq_left hN]
    exact finiteJacobiMatrix_mulVec_eigenvector a b N ⟨0, hN⟩
  exact ⟨tendsto_finiteJacobiEigenvalue ha hC hb 0,
    exists_sign_aligned_tendsto_finiteJacobiEigenvector ha hC one_pos hb_quad 0 vSeq
      hv_norm hv_eig⟩

end JacobiOperator

end
