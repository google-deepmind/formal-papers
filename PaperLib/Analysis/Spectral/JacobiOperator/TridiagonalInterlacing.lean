module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Finite Symmetric Jacobi Matrices, Boundary Rank-One Interlacing, and Bordered Tail Bounds

Finite symmetric tridiagonal Jacobi matrices $Q_N(a, b)$, their ascending eigenvalues, Cauchy
leading-principal interlacing, unreduced eigenvalue simplicity, rank-one boundary perturbations
$B_N(a, b, c)$ with weak and strict spectral interlacing, and the bordered rank-one lift
$\widetilde{Q}_N(a, b)$ together with tail-threshold monotone increase and Gershgorin-type
tail lower bounds.

## Main declarations

- `finiteJacobiMatrix`, `isHermitian_finiteJacobiMatrix`, `finiteJacobiMatrix_mulVec`,
  `finiteJacobiMatrix_submatrix_castSucc`, `finiteJacobiMatrix_eq_re_dirichletMatrix`,
  `finiteJacobiEigenvalue`, `finiteJacobiEigenvalue_mono_idx`,
  `finiteJacobiEigenvector`, `orthonormal_finiteJacobiEigenvector`,
  `finiteJacobiMatrix_mulVec_eigenvector`, `exists_orthonormal_eigenbasis_finiteJacobiMatrix`:
  real finite symmetric Jacobi matrices, bridge to `dirichletMatrix`, ascending eigenvalues,
  and orthonormal eigenbasis.
- `finiteJacobiMatrix_interlaces_succ`, `finiteJacobiEigenvalue_succ_le`,
  `finiteJacobiEigenvalue_le_succ_succ`, `finiteJacobiEigenvalue_antitone_size`: Cauchy
  leading-principal interlacing and monotone decrease of the $k$-th eigenvalue in the cutoff `N`.
- `eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero`,
  `eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_last`,
  `finiteJacobiMatrix_eigenvector_collinear`, `strictMono_finiteJacobiMatrix_eigenvaluesInc`,
  `finiteJacobiEigenvalue_strictMono_idx`: forward and backward three-term recurrence vanishing,
  one-dimensional eigenspaces, and strict eigenvalue simplicity in the unreduced regime.
- `boundaryPerturbedJacobi`, `boundaryPerturbedJacobi_eq_sub_vecMulVec`,
  `boundaryPerturbedEigenvalue`, `boundaryPerturbedEigenvalue_le`,
  `finiteJacobiEigenvalue_le_boundaryPerturbedEigenvalue_succ`,
  `ne_eigenvalue_boundaryPerturbedJacobi`,
  `boundaryPerturbedEigenvalue_lt_finiteJacobiEigenvalue`,
  `finiteJacobiEigenvalue_lt_boundaryPerturbedEigenvalue_succ`: boundary rank-one perturbation
  and weak/strict eigenvalue interlacing.
- `tildeJacobiMatrix`, `tildeJacobiEigenvalue`, `tildeJacobiMatrix_succ_dotProduct_mulVec`,
  `tildeJacobiEigenvalue_le_succ_of_le_tail`,
  `tildeJacobiEigenvalue_le_succ_of_finiteJacobi_le_tail`,
  `finiteJacobiEigenvalue_ge_of_forall_ge`: bordered rank-one lift, tail-threshold monotone
  increase, and tail lower bounds.
- `unreduced_fin_two_strict_interlacing_witness`, `reduced_fin_two_degenerate_counterexample`,
  `tildeJacobi_tail_monotone_witness`: concrete `Fin 2` and `Fin 3` witnesses and sharpness
  counterexamples.

## Source correspondence

- overview section.
- `finiteJacobiMatrix`, `finiteJacobiEigenvalue`,
  `finiteJacobiEigenvector`.
- `isHermitian_finiteJacobiMatrix`, `finiteJacobiMatrix_mulVec`,
  `finiteJacobiMatrix_submatrix_castSucc`, `finiteJacobiMatrix_eq_re_dirichletMatrix`,
  `finiteJacobiEigenvalue_mono_idx`, `orthonormal_finiteJacobiEigenvector`,
  `finiteJacobiMatrix_mulVec_eigenvector`, `exists_orthonormal_eigenbasis_finiteJacobiMatrix`,
  `finiteJacobiMatrix_interlaces_succ`, `finiteJacobiEigenvalue_succ_le`,
  `finiteJacobiEigenvalue_le_succ_succ`, `finiteJacobiEigenvalue_antitone_size`.
- `eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero`,
  `eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_last`,
  `finiteJacobiMatrix_eigenvector_collinear`, `strictMono_finiteJacobiMatrix_eigenvaluesInc`,
  `finiteJacobiEigenvalue_strictMono_idx`.
- `boundaryPerturbedJacobi`,
  `boundaryPerturbedEigenvalue`.
- `isHermitian_boundaryPerturbedJacobi`,
  `boundaryPerturbedJacobi_eq_sub_vecMulVec`, `boundaryPerturbedEigenvalue_le`,
  `finiteJacobiEigenvalue_le_boundaryPerturbedEigenvalue_succ`,
  `ne_eigenvalue_boundaryPerturbedJacobi`,
  `boundaryPerturbedEigenvalue_lt_finiteJacobiEigenvalue`,
  `finiteJacobiEigenvalue_lt_boundaryPerturbedEigenvalue_succ`.
- `tildeJacobiMatrix`, `tildeJacobiEigenvalue`.
- `tildeJacobiMatrix_succ_dotProduct_mulVec`,
  `tildeJacobiEigenvalue_le_succ_of_le_tail`,
  `tildeJacobiEigenvalue_le_succ_of_finiteJacobi_le_tail`,
  `finiteJacobiEigenvalue_ge_of_forall_ge`.
- `unreduced_fin_two_strict_interlacing_witness`,
  `reduced_fin_two_degenerate_counterexample`, `tildeJacobi_tail_monotone_witness`.

## References

* Mitchell Rimerman, Nate Strawn, *Numerical Approximation of Andrews Plots with Optimal
  Spatial-Spectral Smoothing*, arXiv:2304.13239 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace JacobiOperator

/-! ### Finite Symmetric Jacobi Matrices and Ascending Eigenvalues -/

/-- The `N × N` real symmetric finite Jacobi matrix `Q_N(a, b)` with diagonal `b` and
off-diagonal `a`. -/
def finiteJacobiMatrix (a b : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) = j then b i
    else if (i : ℕ) + 1 = j then a i
    else if (j : ℕ) + 1 = i then a j
    else 0

/-- Definitional equality for `finiteJacobiMatrix`. -/
theorem finiteJacobiMatrix_def (a b : ℕ → ℝ) (N : ℕ) :
    finiteJacobiMatrix a b N =
      Matrix.of fun i j : Fin N ↦
        if (i : ℕ) = j then b i
        else if (i : ℕ) + 1 = j then a i
        else if (j : ℕ) + 1 = i then a j
        else 0 := by
  unfold finiteJacobiMatrix
  rfl

/-- Coordinate evaluation of `finiteJacobiMatrix`. -/
@[simp, grind =]
theorem finiteJacobiMatrix_apply (a b : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    finiteJacobiMatrix a b N i j =
      if (i : ℕ) = j then b i
      else if (i : ℕ) + 1 = j then a i
      else if (j : ℕ) + 1 = i then a j
      else 0 := by
  unfold finiteJacobiMatrix
  rfl

/-- The finite Jacobi matrix `finiteJacobiMatrix a b N` is Hermitian (symmetric). -/
theorem isHermitian_finiteJacobiMatrix (a b : ℕ → ℝ) (N : ℕ) :
    (finiteJacobiMatrix a b N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, finiteJacobiMatrix_apply]
  split_ifs <;> first | rfl | omega | congr 1

/-- Coordinate formula for matrix-vector multiplication by `finiteJacobiMatrix a b N`. -/
theorem finiteJacobiMatrix_mulVec (a b : ℕ → ℝ) (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    (finiteJacobiMatrix a b N *ᵥ v) i =
      (if h₀ : 0 < (i : ℕ) then a (i - 1) * v ⟨i - 1, by omega⟩ else 0) +
        b i * v i +
        (if h₁ : (i : ℕ) + 1 < N then a i * v ⟨i + 1, h₁⟩ else 0) := by
  have hterm : ∀ j : Fin N, finiteJacobiMatrix a b N i j * v j =
      (if (j : ℕ) = i then b i * v j else 0) +
        (if (i : ℕ) + 1 = j then a i * v j else 0) +
        (if (j : ℕ) + 1 = i then a j * v j else 0) := fun j ↦ by
    simp only [finiteJacobiMatrix_apply]
    split_ifs <;> first | omega | simp_all
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin N, if (j : ℕ) = i then b i * v j else 0) = b i * v i := by
    have hid : ∀ j : Fin N, ((j : ℕ) = (i : ℕ)) ↔ j = i := fun j ↦ Fin.ext_iff.symm
    simp_rw [hid]
    simp
  have s2 : (∑ j : Fin N, if (i : ℕ) + 1 = j then a i * v j else 0) =
      if h₁ : (i : ℕ) + 1 < N then a i * v ⟨i + 1, h₁⟩ else 0 := by
    by_cases h₁ : (i : ℕ) + 1 < N
    · rw [dite_eq_left h₁]
      have hid : ∀ j : Fin N, ((i : ℕ) + 1 = (j : ℕ)) ↔ j = ⟨(i : ℕ) + 1, h₁⟩ :=
        fun j ↦ by simp only [Fin.ext_iff]; omega
      simp_rw [hid]
      simp
    · rw [dite_eq_right h₁]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have s3 : (∑ j : Fin N, if (j : ℕ) + 1 = i then a j * v j else 0) =
      if h₀ : 0 < (i : ℕ) then a (i - 1) * v ⟨i - 1, by omega⟩ else 0 := by
    by_cases h₀ : 0 < (i : ℕ)
    · rw [dite_eq_left h₀]
      have hid : ∀ j : Fin N, ((j : ℕ) + 1 = (i : ℕ)) ↔ j = ⟨(i : ℕ) - 1, by omega⟩ :=
        fun j ↦ by simp only [Fin.ext_iff]; omega
      simp_rw [hid]
      simp
    · rw [dite_eq_right h₀]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [s1, s2, s3]
  ring

/-- The leading `N × N` principal submatrix of `finiteJacobiMatrix a b (N + 1)` is
`finiteJacobiMatrix a b N`. -/
theorem finiteJacobiMatrix_submatrix_castSucc (a b : ℕ → ℝ) (N : ℕ) :
    (finiteJacobiMatrix a b (N + 1)).submatrix Fin.castSucc Fin.castSucc =
      finiteJacobiMatrix a b N := by
  ext i j
  simp

/-- The finite Jacobi matrix agrees entrywise with the real part of `dirichletMatrix` starting at
site `0`. -/
theorem finiteJacobiMatrix_eq_re_dirichletMatrix (a b : ℤ → ℝ) (N : ℕ) :
    finiteJacobiMatrix (fun n ↦ a n) (fun n ↦ b n) N =
      (dirichletMatrix a b 0 N).map Complex.re := by
  ext i j
  simp only [finiteJacobiMatrix_apply, Matrix.map_apply, dirichletMatrix_apply,
    Nat.cast_zero, zero_add]
  split_ifs <;> simp

/-- The `k`-th ascending eigenvalue of `finiteJacobiMatrix a b N` (padded by `0` for `N ≤ k`). -/
noncomputable def finiteJacobiEigenvalue (a b : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if h : k < N then (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc ⟨k, by simpa using h⟩
  else 0

/-- Definitional equality for `finiteJacobiEigenvalue`. -/
theorem finiteJacobiEigenvalue_def (a b : ℕ → ℝ) (N k : ℕ) :
    finiteJacobiEigenvalue a b N k =
      if h : k < N then (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc ⟨k, by simpa using h⟩
      else 0 := by
  unfold finiteJacobiEigenvalue
  rfl

/-- Evaluation of `finiteJacobiEigenvalue` in range (`k < N`). -/
@[simp, grind =]
theorem finiteJacobiEigenvalue_of_lt {a b : ℕ → ℝ} {N k : ℕ} (hk : k < N) :
    finiteJacobiEigenvalue a b N k =
      (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc ⟨k, by simpa using hk⟩ := by
  unfold finiteJacobiEigenvalue
  exact dite_eq_left hk

/-- Evaluation of `finiteJacobiEigenvalue` out of range (`N ≤ k`). -/
@[simp, grind =]
theorem finiteJacobiEigenvalue_of_ge {a b : ℕ → ℝ} {N k : ℕ} (hk : N ≤ k) :
    finiteJacobiEigenvalue a b N k = 0 := by
  unfold finiteJacobiEigenvalue
  exact dite_eq_right (not_lt.mpr hk)

/-- Ascending monotonicity of `finiteJacobiEigenvalue` in the eigenvalue index. -/
theorem finiteJacobiEigenvalue_mono_idx (a b : ℕ → ℝ) {N k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (h2 : k₂ < N) :
    finiteJacobiEigenvalue a b N k₁ ≤ finiteJacobiEigenvalue a b N k₂ := by
  rw [finiteJacobiEigenvalue_of_lt (h12.trans_lt h2), finiteJacobiEigenvalue_of_lt h2]
  exact (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc_mono h12

/-- The `i`-th normalized eigenvector of `finiteJacobiMatrix a b N` corresponding to the
ascending eigenvalue `finiteJacobiEigenvalue a b N i.1`. -/
noncomputable def finiteJacobiEigenvector (a b : ℕ → ℝ) (N : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin N) :=
  fun i ↦
    let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    (isHermitian_finiteJacobiMatrix a b N).eigenvectorBasis
      (e (Fin.cast (Fintype.card_fin N).symm i).rev)

/-- Definitional equality for `finiteJacobiEigenvector`. -/
theorem finiteJacobiEigenvector_def (a b : ℕ → ℝ) (N : ℕ) :
    finiteJacobiEigenvector a b N = fun i ↦
      let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
      (isHermitian_finiteJacobiMatrix a b N).eigenvectorBasis
        (e (Fin.cast (Fintype.card_fin N).symm i).rev) := by
  unfold finiteJacobiEigenvector
  rfl

/-- The family `finiteJacobiEigenvector a b N` is orthonormal in `EuclideanSpace ℝ (Fin N)`. -/
theorem orthonormal_finiteJacobiEigenvector (a b : ℕ → ℝ) (N : ℕ) :
    Orthonormal ℝ (finiteJacobiEigenvector a b N) := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hnorm : ∀ i : Fin N, ‖finiteJacobiEigenvector a b N i‖ = 1 := fun i ↦ by
    rw [finiteJacobiEigenvector_def]
    exact (isHermitian_finiteJacobiMatrix a b N).eigenvectorBasis.orthonormal.1 _
  have horth : ∀ i j : Fin N, i ≠ j →
      ⟪finiteJacobiEigenvector a b N i, finiteJacobiEigenvector a b N j⟫_ℝ = 0 := by
    intro i j hij
    rw [finiteJacobiEigenvector_def]
    refine (isHermitian_finiteJacobiMatrix a b N).eigenvectorBasis.orthonormal.2 ?_
    intro heq
    exact hij (Fin.ext (by
      have hrev := Fin.rev_inj.mp (e.injective heq)
      simpa using congrArg Fin.val hrev))
  exact ⟨hnorm, horth⟩

/-- Eigenvalue equation for `finiteJacobiEigenvector`: `Q_N v_i = λ_i(Q_N) v_i`. -/
theorem finiteJacobiMatrix_mulVec_eigenvector (a b : ℕ → ℝ) (N : ℕ) (i : Fin N) :
    finiteJacobiMatrix a b N *ᵥ (finiteJacobiEigenvector a b N i).ofLp =
      finiteJacobiEigenvalue a b N i.val • (finiteJacobiEigenvector a b N i).ofLp := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let hQ := isHermitian_finiteJacobiMatrix a b N
  let idx : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm i
  have hvec : finiteJacobiEigenvector a b N i = hQ.eigenvectorBasis (e idx.rev) := by
    rw [finiteJacobiEigenvector_def]
  rw [hvec, finiteJacobiEigenvalue_of_lt i.isLt]
  have heig : hQ.eigenvalues (e idx.rev) = hQ.eigenvaluesInc ⟨i.val, by simp⟩ := by
    dsimp only [e]
    simp only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvaluesInc_def,
      Equiv.symm_apply_apply]
    rfl
  rw [← heig]
  exact hQ.mulVec_eigenvectorBasis (e idx.rev)

/-- Existence of an orthonormal eigenbasis of `EuclideanSpace ℝ (Fin N)` for
`finiteJacobiMatrix a b N` ordered by `finiteJacobiEigenvalue a b N`. -/
theorem exists_orthonormal_eigenbasis_finiteJacobiMatrix (a b : ℕ → ℝ) (N : ℕ) :
    ∃ v : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)),
      (∀ i : Fin N, v i = finiteJacobiEigenvector a b N i) ∧
        ∀ i : Fin N,
          finiteJacobiMatrix a b N *ᵥ (v i).ofLp =
            finiteJacobiEigenvalue a b N i.val • (v i).ofLp := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let σ : Fin N ≃ Fin N :=
    ((finCongr (Fintype.card_fin N).symm).trans Fin.revPerm).trans e
  let v : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    (isHermitian_finiteJacobiMatrix a b N).eigenvectorBasis.reindex σ.symm
  have hv : ∀ i : Fin N, v i = finiteJacobiEigenvector a b N i := fun i ↦ by
    dsimp only [v, σ, e]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, finiteJacobiEigenvector_def]
    rfl
  refine ⟨v, hv, fun i ↦ ?_⟩
  rw [hv i]
  exact finiteJacobiMatrix_mulVec_eigenvector a b N i

/-! ### Cauchy Leading-Principal Interlacing and Size Monotonicity -/

/-- The `N × N` finite Jacobi matrix interlaces the `(N + 1) × (N + 1)` finite Jacobi matrix. -/
theorem finiteJacobiMatrix_interlaces_succ (a b : ℕ → ℝ) (N : ℕ) :
    Matrix.Interlaces (isHermitian_finiteJacobiMatrix a b N)
      (isHermitian_finiteJacobiMatrix a b (N + 1)) := by
  have hinter := Matrix.Interlaces.submatrix (isHermitian_finiteJacobiMatrix a b (N + 1))
    (⟨Fin.castSucc, Fin.castSucc_injective N⟩ : Fin N ↪ Fin (N + 1))
  rw [Matrix.interlaces_iff] at hinter ⊢
  rcases hinter with ⟨hcard, h⟩
  refine ⟨by simp, fun i ↦ ?_⟩
  have heq := Matrix.IsHermitian.eigenvaluesInc_congr
    (finiteJacobiMatrix_submatrix_castSucc a b N)
    ((isHermitian_finiteJacobiMatrix a b (N + 1)).submatrix Fin.castSucc)
    (isHermitian_finiteJacobiMatrix a b N)
  simpa only [← heq] using h i

/-- Lower Cauchy interlacing bound: `λ_k(Q_{N+1}) ≤ λ_k(Q_N)` for `k < N`. -/
theorem finiteJacobiEigenvalue_succ_le (a b : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    finiteJacobiEigenvalue a b (N + 1) k ≤ finiteJacobiEigenvalue a b N k := by
  rw [finiteJacobiEigenvalue_of_lt (Nat.lt_succ_of_lt hk), finiteJacobiEigenvalue_of_lt hk]
  have h := (finiteJacobiMatrix_interlaces_succ a b N).le_eigenvaluesInc ⟨k, by simpa using hk⟩
  exact (le_of_eq (congrArg _ (Fin.ext rfl))).trans h

/-- Upper Cauchy interlacing bound: `λ_k(Q_N) ≤ λ_{k+1}(Q_{N+1})` for `k < N`. -/
theorem finiteJacobiEigenvalue_le_succ_succ (a b : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    finiteJacobiEigenvalue a b N k ≤ finiteJacobiEigenvalue a b (N + 1) (k + 1) := by
  rw [finiteJacobiEigenvalue_of_lt hk, finiteJacobiEigenvalue_of_lt (Nat.succ_lt_succ hk)]
  have h := (finiteJacobiMatrix_interlaces_succ a b N).eigenvaluesInc_le ⟨k, by simpa using hk⟩
  exact h.trans (le_of_eq (congrArg _ (Fin.ext (by simp))))

/-- For fixed eigenvalue index `k`, `finiteJacobiEigenvalue a b N k` is antitone in `N ≥ k + 1`. -/
theorem finiteJacobiEigenvalue_antitone_size (a b : ℕ → ℝ) {k N₁ N₂ : ℕ}
    (hk : k < N₁) (hN : N₁ ≤ N₂) :
    finiteJacobiEigenvalue a b N₂ k ≤ finiteJacobiEigenvalue a b N₁ k := by
  induction hN with
  | refl => exact le_rfl
  | step hle ih => exact (finiteJacobiEigenvalue_succ_le a b (hk.trans_le hle)).trans ih

/-! ### Unreduced Recurrence Vanishing, Collinearity, and Strict Simplicity -/

/-- Forward recurrence vanishing: an eigenvector of an unreduced `Q_N` vanishing at index `0`
is identically zero. -/
theorem eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ i, i + 1 < N → a i ≠ 0) {μ : ℝ} {v : Fin N → ℝ}
    (hv : finiteJacobiMatrix a b N *ᵥ v = μ • v) (hN : 0 < N) (hv0 : v ⟨0, hN⟩ = 0) :
    v = 0 := by
  have hall : ∀ k : ℕ, ∀ hk : k < N, v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero => exact hv0
      | succ m =>
        have hmN : m < N := by omega
        have hrow := congrFun hv ⟨m, hmN⟩
        rw [finiteJacobiMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hrow
        have hvm : v ⟨m, hmN⟩ = 0 := ih m (Nat.lt_succ_self m) hmN
        have hprev : (if h₀ : 0 < m then a (m - 1) * v ⟨m - 1, by omega⟩ else 0) = 0 := by
          split_ifs with h₀
          · rw [ih (m - 1) (by omega) (by omega), mul_zero]
          · rfl
        rw [hprev, hvm, mul_zero, mul_zero, zero_add, zero_add, dite_eq_left hk] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (ha m hk)
  ext ⟨k, hk⟩
  exact hall k hk

/-- Backward recurrence vanishing: an eigenvector of an unreduced `Q_{N+1}` vanishing at index `N`
is identically zero. -/
theorem eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_last {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ i, i + 1 < N + 1 → a i ≠ 0) {μ : ℝ} {v : Fin (N + 1) → ℝ}
    (hv : finiteJacobiMatrix a b (N + 1) *ᵥ v = μ • v) (hlast : v (Fin.last N) = 0) :
    v = 0 := by
  have hall : ∀ d : ℕ, ∀ hd : d ≤ N, v ⟨N - d, by omega⟩ = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      cases d with
      | zero => simpa [Fin.last] using hlast
      | succ k =>
        let m : ℕ := N - k
        have hm1 : 0 < m := by omega
        have hmN : m < N + 1 := by omega
        have hrow := congrFun hv ⟨m, hmN⟩
        rw [finiteJacobiMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at hrow
        have hvm : v ⟨m, hmN⟩ = 0 := ih k (Nat.lt_succ_self k) (by omega)
        have hnext : (if h₁ : m + 1 < N + 1 then a m * v ⟨m + 1, h₁⟩ else 0) = 0 := by
          split_ifs with h₁
          · have hk1 : k - 1 < k + 1 := by omega
            have hm1eq : (⟨m + 1, h₁⟩ : Fin (N + 1)) = ⟨N - (k - 1), by omega⟩ := by
              ext; dsimp [m]; omega
            rw [hm1eq, ih (k - 1) hk1 (by omega), mul_zero]
          · rfl
        have heq : (⟨N - (k + 1), by omega⟩ : Fin (N + 1)) = ⟨m - 1, by omega⟩ := by
          ext; dsimp [m]; omega
        rw [dite_eq_left hm1, hvm, mul_zero, add_zero, hnext, add_zero, mul_zero] at hrow
        rw [heq]
        exact (mul_eq_zero.mp hrow).resolve_left (ha (m - 1) (by omega))
  ext ⟨j, hj⟩
  have heq : (⟨j, hj⟩ : Fin (N + 1)) = ⟨N - (N - j), by omega⟩ := by ext; simp; omega
  rw [heq]
  exact hall (N - j) (by omega)

/-- Any two eigenvectors of an unreduced finite Jacobi matrix sharing the same eigenvalue are
collinear. -/
theorem finiteJacobiMatrix_eigenvector_collinear {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ i, i + 1 < N → a i ≠ 0) {μ : ℝ} {v w : Fin N → ℝ}
    (hv : finiteJacobiMatrix a b N *ᵥ v = μ • v)
    (hw : finiteJacobiMatrix a b N *ᵥ w = μ • w) (hv0 : v ≠ 0) :
    ∃ c : ℝ, w = c • v := by
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    exact hv0 (Subsingleton.elim v 0)
  have hv0_entry : v ⟨0, hN⟩ ≠ 0 := fun hzero ↦
    hv0 (eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero ha hv hN hzero)
  refine ⟨w ⟨0, hN⟩ / v ⟨0, hN⟩, ?_⟩
  set c : ℝ := w ⟨0, hN⟩ / v ⟨0, hN⟩
  have hdiff : finiteJacobiMatrix a b N *ᵥ (w - c • v) = μ • (w - c • v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hv, smul_comm, smul_sub]
  have hz0 : (w - c • v) ⟨0, hN⟩ = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, div_mul_cancel₀ _ hv0_entry, sub_self]
  exact (sub_eq_zero.mp
    (eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero ha hdiff hN hz0))

private lemma exists_eigenvector_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin N))) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧ A *ᵥ v = hA.eigenvaluesInc i • v := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let b := hA.eigenvectorBasis (e i.rev)
  refine ⟨⇑b, ?_, ?_⟩
  · intro h0
    have hb0 : b = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    have hn : ‖b‖ = 1 := hA.eigenvectorBasis.orthonormal.1 (e i.rev)
    rw [hb0, norm_zero] at hn
    norm_num at hn
  · simpa [b, e, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply] using hA.mulVec_eigenvectorBasis (e i.rev)

private lemma exists_eigenvector_pair_of_ne {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {i j : Fin (Fintype.card (Fin N))} (hij : i ≠ j) :
    ∃ v w : Fin N → ℝ, v ≠ 0 ∧ w ≠ 0 ∧ v ⬝ᵥ w = 0 ∧
      A *ᵥ v = hA.eigenvaluesInc i • v ∧ A *ᵥ w = hA.eigenvaluesInc j • w := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let bi := hA.eigenvectorBasis (e i.rev)
  let bj := hA.eigenvectorBasis (e j.rev)
  have hne : e i.rev ≠ e j.rev := fun h ↦ hij (Fin.rev_inj.mp (e.injective h))
  refine ⟨⇑bi, ⇑bj, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hbi0 : bi = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    have hn : ‖bi‖ = 1 := hA.eigenvectorBasis.orthonormal.1 (e i.rev)
    rw [hbi0, norm_zero] at hn
    norm_num at hn
  · intro h0
    have hbj0 : bj = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    have hn : ‖bj‖ = 1 := hA.eigenvectorBasis.orthonormal.1 (e j.rev)
    rw [hbj0, norm_zero] at hn
    norm_num at hn
  · have hinner : ⟪bi, bj⟫_ℝ = 0 := hA.eigenvectorBasis.orthonormal.2 hne
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner
  · simpa [bi, e, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply] using hA.mulVec_eigenvectorBasis (e i.rev)
  · simpa [bj, e, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply] using hA.mulVec_eigenvectorBasis (e j.rev)

/-- The ascending eigenvalues of an unreduced finite Jacobi matrix are strictly increasing. -/
theorem strictMono_finiteJacobiMatrix_eigenvaluesInc {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ i, i + 1 < N → a i ≠ 0) :
    StrictMono (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc := by
  intro i j hij
  have hle := (isHermitian_finiteJacobiMatrix a b N).eigenvaluesInc_mono hij.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨v, w, hv0, hw0, hdot, hv, hw⟩ :=
    exists_eigenvector_pair_of_ne (isHermitian_finiteJacobiMatrix a b N) hij.ne
  rw [← heq] at hw
  obtain ⟨c, rfl⟩ := finiteJacobiMatrix_eigenvector_collinear ha hv hw hv0
  rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at hdot
  rcases hdot with rfl | rfl
  · exact hw0 (zero_smul ℝ v)
  · exact hv0 rfl

/-- Strict monotonicity of `finiteJacobiEigenvalue` in the eigenvalue index for unreduced `a`. -/
theorem finiteJacobiEigenvalue_strictMono_idx {a b : ℕ → ℝ} {N k₁ k₂ : ℕ}
    (ha : ∀ i, i + 1 < N → a i ≠ 0) (h12 : k₁ < k₂) (h2 : k₂ < N) :
    finiteJacobiEigenvalue a b N k₁ < finiteJacobiEigenvalue a b N k₂ := by
  rw [finiteJacobiEigenvalue_of_lt (h12.trans h2), finiteJacobiEigenvalue_of_lt h2]
  exact strictMono_finiteJacobiMatrix_eigenvaluesInc ha h12

/-! ### Boundary Rank-One Perturbation and Weak/Strict Interlacing -/

/-- The boundary rank-one perturbed Jacobi matrix `B_N(a, b, c)`, obtained by subtracting `c`
from the bottom-right diagonal entry `b (N - 1)`. -/
def boundaryPerturbedJacobi (a b : ℕ → ℝ) (c : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  finiteJacobiMatrix a (fun i ↦ if i + 1 = N then b i - c else b i) N

/-- Definitional equality for `boundaryPerturbedJacobi`. -/
theorem boundaryPerturbedJacobi_def (a b : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    boundaryPerturbedJacobi a b c N =
      finiteJacobiMatrix a (fun i ↦ if i + 1 = N then b i - c else b i) N := by
  unfold boundaryPerturbedJacobi
  rfl

/-- Coordinate evaluation of `boundaryPerturbedJacobi`. -/
@[simp, grind =]
theorem boundaryPerturbedJacobi_apply (a b : ℕ → ℝ) (c : ℝ) (N : ℕ) (i j : Fin N) :
    boundaryPerturbedJacobi a b c N i j =
      finiteJacobiMatrix a (fun k ↦ if k + 1 = N then b k - c else b k) N i j := by
  unfold boundaryPerturbedJacobi
  rfl

/-- The boundary-perturbed Jacobi matrix `boundaryPerturbedJacobi a b c N` is Hermitian. -/
theorem isHermitian_boundaryPerturbedJacobi (a b : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    (boundaryPerturbedJacobi a b c N).IsHermitian :=
  isHermitian_finiteJacobiMatrix _ _ _

/-- Rank-one decomposition `B_{N+1}(a, b, c) = Q_{N+1}(a, b) - c e_N e_Nᵀ`. -/
theorem boundaryPerturbedJacobi_eq_sub_vecMulVec (a b : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    boundaryPerturbedJacobi a b c (N + 1) =
      finiteJacobiMatrix a b (N + 1) -
        c • Matrix.vecMulVec (Pi.single (Fin.last N) 1) (Pi.single (Fin.last N) 1) := by
  ext i j
  simp only [boundaryPerturbedJacobi_apply, finiteJacobiMatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff,
    Fin.val_last]
  split_ifs <;> simp_all

/-- The `k`-th ascending eigenvalue of `boundaryPerturbedJacobi a b c N` (padded by `0` for
`N ≤ k`). -/
noncomputable def boundaryPerturbedEigenvalue (a b : ℕ → ℝ) (c : ℝ) (N k : ℕ) : ℝ :=
  if h : k < N then
    (isHermitian_boundaryPerturbedJacobi a b c N).eigenvaluesInc ⟨k, by simpa using h⟩
  else 0

/-- Definitional equality for `boundaryPerturbedEigenvalue`. -/
theorem boundaryPerturbedEigenvalue_def (a b : ℕ → ℝ) (c : ℝ) (N k : ℕ) :
    boundaryPerturbedEigenvalue a b c N k =
      if h : k < N then
        (isHermitian_boundaryPerturbedJacobi a b c N).eigenvaluesInc ⟨k, by simpa using h⟩
      else 0 := by
  unfold boundaryPerturbedEigenvalue
  rfl

/-- Evaluation of `boundaryPerturbedEigenvalue` in range (`k < N`). -/
@[simp, grind =]
theorem boundaryPerturbedEigenvalue_of_lt {a b : ℕ → ℝ} {c : ℝ} {N k : ℕ} (hk : k < N) :
    boundaryPerturbedEigenvalue a b c N k =
      (isHermitian_boundaryPerturbedJacobi a b c N).eigenvaluesInc ⟨k, by simpa using hk⟩ := by
  unfold boundaryPerturbedEigenvalue
  exact dite_eq_left hk

/-- Evaluation of `boundaryPerturbedEigenvalue` out of range (`N ≤ k`). -/
@[simp, grind =]
theorem boundaryPerturbedEigenvalue_of_ge {a b : ℕ → ℝ} {c : ℝ} {N k : ℕ} (hk : N ≤ k) :
    boundaryPerturbedEigenvalue a b c N k = 0 := by
  unfold boundaryPerturbedEigenvalue
  exact dite_eq_right (not_lt.mpr hk)

/-- Weak lower interlacing for `c ≥ 0`: `λ_k(B_N) ≤ λ_k(Q_N)` for all `k < N`. -/
theorem boundaryPerturbedEigenvalue_le {a b : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) {N k : ℕ}
    (hk : k < N) :
    boundaryPerturbedEigenvalue a b c N k ≤ finiteJacobiEigenvalue a b N k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [boundaryPerturbedEigenvalue_of_lt hk, finiteJacobiEigenvalue_of_lt hk]
  set B := boundaryPerturbedJacobi a b c (m + 1)
  set Q := finiteJacobiMatrix a b (m + 1)
  have hB := isHermitian_boundaryPerturbedJacobi a b c (m + 1)
  have hQ := isHermitian_finiteJacobiMatrix a b (m + 1)
  have hray : ∀ x : Fin (m + 1) → ℝ, x ≠ 0 →
      Matrix.rayleighQuotient B x ≤ Matrix.rayleighQuotient Q x := fun x hx0 ↦ by
    have hdot_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hdot_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hdot_nonneg
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx0))
    have hquad : x ⬝ᵥ B *ᵥ x ≤ x ⬝ᵥ Q *ᵥ x := by
      have hsub : B = Q -
          c • Matrix.vecMulVec (Pi.single (Fin.last m) 1) (Pi.single (Fin.last m) 1) :=
        boundaryPerturbedJacobi_eq_sub_vecMulVec a b c m
      rw [hsub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.vecMulVec_mulVec, dotProduct_smul, single_dotProduct, dotProduct_single,
        one_mul, mul_one, op_smul_eq_mul, smul_eq_mul]
      have hnonneg : 0 ≤ c * (x (Fin.last m) * x (Fin.last m)) :=
        mul_nonneg hc (mul_self_nonneg _)
      linarith
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    exact div_le_div_of_nonneg_right hquad hdot_pos.le
  rw [hB.eigenvaluesInc_eq_minMaxFunctional, hQ.eigenvaluesInc_eq_minMaxFunctional,
    ← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
  exact Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos k)
    (by simpa [Module.finrank_pi] using Nat.succ_le_of_lt hk)
    (fun x _ hx0 ↦ hray x hx0)
    (hB.bddBelow_rayleighQuotient ⊤) (hQ.bddAbove_rayleighQuotient ⊤)

/-- Weak upper interlacing for any `c : ℝ`: `λ_k(Q_N) ≤ λ_{k+1}(B_N)` for all `k + 1 < N`. -/
theorem finiteJacobiEigenvalue_le_boundaryPerturbedEigenvalue_succ (a b : ℕ → ℝ) (c : ℝ)
    {N k : ℕ} (hk : k + 1 < N) :
    finiteJacobiEigenvalue a b N k ≤ boundaryPerturbedEigenvalue a b c N (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [finiteJacobiEigenvalue_of_lt (by omega : k < m + 1),
    boundaryPerturbedEigenvalue_of_lt hk]
  set B := boundaryPerturbedJacobi a b c (m + 1)
  set Q := finiteJacobiMatrix a b (m + 1)
  have hB := isHermitian_boundaryPerturbedJacobi a b c (m + 1)
  have hQ := isHermitian_finiteJacobiMatrix a b (m + 1)
  have hsub : Q - B =
      Matrix.vecMulVec (c • Pi.single (Fin.last m) (1 : ℝ)) (Pi.single (Fin.last m) 1) := by
    dsimp only [B, Q]
    rw [boundaryPerturbedJacobi_eq_sub_vecMulVec a b c m, sub_sub_cancel, Matrix.smul_vecMulVec]
  have hrank : (Q - B).rank ≤ 1 := by
    rw [hsub]
    exact Matrix.rank_vecMulVec_le _ _
  have hres := hQ.eigenvalues₀_le_of_rank_sub_le hB hrank
    (i := (⟨k + 1, by simpa using hk⟩ : Fin (Fintype.card (Fin (m + 1)))).rev)
    (k := (⟨k, by simpa using (by omega : k < m + 1)⟩ : Fin (Fintype.card (Fin (m + 1)))).rev)
    (by simp only [Fin.val_rev, Fintype.card_fin]; omega)
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def] using hres

/-- Disjointness of spectra for `c ≠ 0` and unreduced `a`: no nonzero eigenvector of `Q_N` shares
an eigenvalue with a nonzero eigenvector of `B_N(a, b, c)`. -/
theorem ne_eigenvalue_boundaryPerturbedJacobi {a b : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) {N : ℕ}
    (ha : ∀ i, i + 1 < N → a i ≠ 0) {μ ν : ℝ} {v w : Fin N → ℝ}
    (hv : finiteJacobiMatrix a b N *ᵥ v = μ • v)
    (hw : boundaryPerturbedJacobi a b c N *ᵥ w = ν • w)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) :
    μ ≠ ν := by
  intro heq
  subst heq
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    exact hv0 (Subsingleton.elim v 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  set Q := finiteJacobiMatrix a b (m + 1)
  set B := boundaryPerturbedJacobi a b c (m + 1)
  have hQ := isHermitian_finiteJacobiMatrix a b (m + 1)
  have hsym : (Q *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Q *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      show Qᵀ = Q from by simpa using hQ.eq]
  have hdiff : v ⬝ᵥ ((Q - B) *ᵥ w) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← hsym, hv, hw, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, sub_self]
  have hform : v ⬝ᵥ ((Q - B) *ᵥ w) = c * v (Fin.last m) * w (Fin.last m) := by
    dsimp only [Q, B]
    rw [boundaryPerturbedJacobi_eq_sub_vecMulVec a b c m, sub_sub_cancel, Matrix.smul_mulVec,
      dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul, single_dotProduct,
      dotProduct_single, one_mul, mul_one, op_smul_eq_mul, smul_eq_mul]
    ring
  rw [hform] at hdiff
  rcases mul_eq_zero.mp hdiff with hcv | hwm
  · have hvm : v (Fin.last m) = 0 := (mul_eq_zero.mp hcv).resolve_left hc
    exact hv0 (eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_last ha hv hvm)
  · exact hw0 (eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_last ha hw hwm)

/-- Strict lower interlacing for `c > 0` and unreduced `a`: `λ_k(B_N) < λ_k(Q_N)` for `k < N`. -/
theorem boundaryPerturbedEigenvalue_lt_finiteJacobiEigenvalue {a b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) {N : ℕ} (ha : ∀ i, i + 1 < N → a i ≠ 0) {k : ℕ} (hk : k < N) :
    boundaryPerturbedEigenvalue a b c N k < finiteJacobiEigenvalue a b N k := by
  refine lt_of_le_of_ne (boundaryPerturbedEigenvalue_le hc.le hk) ?_
  rw [boundaryPerturbedEigenvalue_of_lt hk, finiteJacobiEigenvalue_of_lt hk]
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_eigenvaluesInc
    (isHermitian_boundaryPerturbedJacobi a b c N) ⟨k, by simpa using hk⟩
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_eigenvaluesInc
    (isHermitian_finiteJacobiMatrix a b N) ⟨k, by simpa using hk⟩
  exact (ne_eigenvalue_boundaryPerturbedJacobi hc.ne' ha hv hw hv0 hw0).symm

/-- Strict upper interlacing for `c > 0` and unreduced `a`: `λ_k(Q_N) < λ_{k+1}(B_N)` for
`k + 1 < N`. -/
theorem finiteJacobiEigenvalue_lt_boundaryPerturbedEigenvalue_succ {a b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) {N : ℕ} (ha : ∀ i, i + 1 < N → a i ≠ 0) {k : ℕ} (hk : k + 1 < N) :
    finiteJacobiEigenvalue a b N k < boundaryPerturbedEigenvalue a b c N (k + 1) := by
  refine lt_of_le_of_ne (finiteJacobiEigenvalue_le_boundaryPerturbedEigenvalue_succ a b c hk) ?_
  rw [finiteJacobiEigenvalue_of_lt (by omega : k < N), boundaryPerturbedEigenvalue_of_lt hk]
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_eigenvaluesInc
    (isHermitian_finiteJacobiMatrix a b N) ⟨k, by simpa using (by omega : k < N)⟩
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_eigenvaluesInc
    (isHermitian_boundaryPerturbedJacobi a b c N) ⟨k + 1, by simpa using hk⟩
  exact ne_eigenvalue_boundaryPerturbedJacobi hc.ne' ha hv hw hv0 hw0

/-! ### Bordered Rank-One Lift (`tildeJacobiMatrix`) and Tail Lower Bounds -/

/-- The bordered boundary-perturbed Jacobi matrix `Q̃_N(a, b) := B_N(a, b, |a_{N-1}|)`. -/
def tildeJacobiMatrix (a b : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  boundaryPerturbedJacobi a b |a (N - 1)| N

/-- Definitional equality for `tildeJacobiMatrix`. -/
theorem tildeJacobiMatrix_def (a b : ℕ → ℝ) (N : ℕ) :
    tildeJacobiMatrix a b N = boundaryPerturbedJacobi a b |a (N - 1)| N := by
  unfold tildeJacobiMatrix
  rfl

/-- Entrywise evaluation of `tildeJacobiMatrix`. -/
@[simp, grind =]
theorem tildeJacobiMatrix_apply (a b : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    tildeJacobiMatrix a b N i j = boundaryPerturbedJacobi a b |a (N - 1)| N i j := by
  unfold tildeJacobiMatrix
  rfl

/-- The matrix `tildeJacobiMatrix a b N` is Hermitian. -/
theorem isHermitian_tildeJacobiMatrix (a b : ℕ → ℝ) (N : ℕ) :
    (tildeJacobiMatrix a b N).IsHermitian :=
  isHermitian_boundaryPerturbedJacobi _ _ _ _

/-- The `k`-th ascending eigenvalue of `tildeJacobiMatrix a b N` (padded by `0` for `N ≤ k`). -/
noncomputable def tildeJacobiEigenvalue (a b : ℕ → ℝ) (N k : ℕ) : ℝ :=
  boundaryPerturbedEigenvalue a b |a (N - 1)| N k

/-- Definitional equality for `tildeJacobiEigenvalue`. -/
theorem tildeJacobiEigenvalue_def (a b : ℕ → ℝ) (N k : ℕ) :
    tildeJacobiEigenvalue a b N k = boundaryPerturbedEigenvalue a b |a (N - 1)| N k := by
  unfold tildeJacobiEigenvalue
  rfl

/-- Evaluation of `tildeJacobiEigenvalue` in range (`k < N`). -/
@[simp, grind =]
theorem tildeJacobiEigenvalue_of_lt {a b : ℕ → ℝ} {N k : ℕ} (hk : k < N) :
    tildeJacobiEigenvalue a b N k =
      (isHermitian_tildeJacobiMatrix a b N).eigenvaluesInc ⟨k, by simpa using hk⟩ := by
  unfold tildeJacobiEigenvalue
  exact boundaryPerturbedEigenvalue_of_lt hk

/-- Evaluation of `tildeJacobiEigenvalue` out of range (`N ≤ k`). -/
@[simp, grind =]
theorem tildeJacobiEigenvalue_of_ge {a b : ℕ → ℝ} {N k : ℕ} (hk : N ≤ k) :
    tildeJacobiEigenvalue a b N k = 0 := by
  unfold tildeJacobiEigenvalue
  exact boundaryPerturbedEigenvalue_of_ge hk

private lemma sq_sqrt_abs_mul_sign (r u v : ℝ) :
    |r| * u ^ 2 + 2 * r * u * v + |r| * v ^ 2 =
      (Real.sqrt |r| * u + (if 0 ≤ r then (1 : ℝ) else -1) * Real.sqrt |r| * v) ^ 2 := by
  have hs : Real.sqrt |r| ^ 2 = |r| := Real.sq_sqrt (abs_nonneg r)
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr] at hs
    rw [ite_eq_left hr, abs_of_nonneg hr]
    have hsq : (Real.sqrt r * u + 1 * Real.sqrt r * v) ^ 2 =
        Real.sqrt r ^ 2 * (u + v) ^ 2 := by ring
    rw [hsq, hs]
    ring
  · have hlt : r < 0 := lt_of_not_ge hr
    rw [abs_of_neg hlt] at hs
    rw [ite_eq_right hr, abs_of_neg hlt]
    have hsq : (Real.sqrt (-r) * u + (-1) * Real.sqrt (-r) * v) ^ 2 =
        Real.sqrt (-r) ^ 2 * (u - v) ^ 2 := by ring
    rw [hsq, hs]
    ring

/-- Exact rank-one bordered quadratic-form lift relating `Q̃_{m+2}(a, b)` to `Q̃_{m+1}(a, b)` and
the tail scalar `b (m + 1) - |a (m + 1)| - |a m|`. -/
theorem tildeJacobiMatrix_succ_dotProduct_mulVec (a b : ℕ → ℝ) (m : ℕ)
    (x : Fin (m + 2) → ℝ) :
    x ⬝ᵥ tildeJacobiMatrix a b (m + 2) *ᵥ x =
      Fin.init x ⬝ᵥ tildeJacobiMatrix a b (m + 1) *ᵥ Fin.init x +
        (b (m + 1) - |a (m + 1)| - |a m|) * (x (Fin.last (m + 1))) ^ 2 +
        (Real.sqrt |a m| * x (Fin.castSucc (Fin.last m)) +
          (if 0 ≤ a m then (1 : ℝ) else -1) * Real.sqrt |a m| * x (Fin.last (m + 1))) ^ 2 := by
  set M₂ := tildeJacobiMatrix a b (m + 2)
  set M₁ := tildeJacobiMatrix a b (m + 1)
  have hexpand : ∀ f : Fin (m + 2) → ℝ,
      (∑ i : Fin (m + 2), f i) = (∑ i : Fin (m + 1), f i.castSucc) + f (Fin.last (m + 1)) :=
    fun f ↦ Fin.sum_univ_castSucc f
  have hM₂_expand : x ⬝ᵥ M₂ *ᵥ x =
      (∑ i : Fin (m + 1), x i.castSucc *
        ∑ j : Fin (m + 1), M₂ i.castSucc j.castSucc * x j.castSucc) +
      (∑ i : Fin (m + 1), x i.castSucc *
        (M₂ i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1)))) +
      (∑ j : Fin (m + 1), x (Fin.last (m + 1)) *
        (M₂ (Fin.last (m + 1)) j.castSucc * x j.castSucc)) +
      x (Fin.last (m + 1)) *
        (M₂ (Fin.last (m + 1)) (Fin.last (m + 1)) * x (Fin.last (m + 1))) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hexpand]
    simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum (a := x (Fin.last (m + 1)))]
    ring
  have h1 : (∑ i : Fin (m + 1), x i.castSucc *
      ∑ j : Fin (m + 1), M₂ i.castSucc j.castSucc * x j.castSucc) =
      Fin.init x ⬝ᵥ M₁ *ᵥ Fin.init x + |a m| * (x (Fin.castSucc (Fin.last m))) ^ 2 := by
    have hdiff : ∀ i j : Fin (m + 1),
        M₂ i.castSucc j.castSucc =
          M₁ i j + if i = Fin.last m ∧ j = Fin.last m then |a m| else 0 := fun i j ↦ by
      simp only [M₂, M₁, tildeJacobiMatrix_apply, boundaryPerturbedJacobi_apply,
        finiteJacobiMatrix_apply, Fin.val_castSucc, Nat.add_sub_cancel, Fin.ext_iff,
        Fin.val_last]
      split_ifs <;> first | omega | ring
    have hsum : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), M₂ i.castSucc j.castSucc * x j.castSucc) =
          (∑ j : Fin (m + 1), M₁ i j * x j.castSucc) +
            (if i = Fin.last m then |a m| * x (Fin.castSucc (Fin.last m)) else 0) := fun i ↦ by
      simp_rw [hdiff, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases hi : i = Fin.last m
      · subst hi
        simp [Finset.sum_ite_eq']
      · simp [hi]
    simp only [hsum, mul_add, Finset.sum_add_distrib]
    congr 1
    simp
    ring
  have h2 : (∑ i : Fin (m + 1), x i.castSucc *
      (M₂ i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1)))) =
      a m * x (Fin.castSucc (Fin.last m)) * x (Fin.last (m + 1)) := by
    have hentry : ∀ i : Fin (m + 1),
        M₂ i.castSucc (Fin.last (m + 1)) = if i = Fin.last m then a m else 0 := fun i ↦ by
      simp only [M₂, tildeJacobiMatrix_apply, boundaryPerturbedJacobi_apply,
        finiteJacobiMatrix_apply, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    simp_rw [hentry]
    simp
    ring
  have h3 : (∑ j : Fin (m + 1), x (Fin.last (m + 1)) *
      (M₂ (Fin.last (m + 1)) j.castSucc * x j.castSucc)) =
      a m * x (Fin.castSucc (Fin.last m)) * x (Fin.last (m + 1)) := by
    have hentry : ∀ j : Fin (m + 1),
        M₂ (Fin.last (m + 1)) j.castSucc = if j = Fin.last m then a m else 0 := fun j ↦ by
      simp only [M₂, tildeJacobiMatrix_apply, boundaryPerturbedJacobi_apply,
        finiteJacobiMatrix_apply, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    simp_rw [hentry]
    simp
    ring
  have h4 : M₂ (Fin.last (m + 1)) (Fin.last (m + 1)) = b (m + 1) - |a (m + 1)| := by
    simp [M₂, tildeJacobiMatrix_apply, boundaryPerturbedJacobi_apply, finiteJacobiMatrix_apply]
  rw [hM₂_expand, h1, h2, h3, h4]
  have hsq := sq_sqrt_abs_mul_sign (a m) (x (Fin.castSucc (Fin.last m))) (x (Fin.last (m + 1)))
  linarith

/-- Tail-threshold monotone increase for `tildeJacobiEigenvalue`: if `k < m + 1` and
`λ_k(Q̃_{m+1}) ≤ b_{m+1} - |a_{m+1}| - |a_m|`, then `λ_k(Q̃_{m+1}) ≤ λ_k(Q̃_{m+2})`. -/
theorem tildeJacobiEigenvalue_le_succ_of_le_tail {a b : ℕ → ℝ} {m k : ℕ} (hk : k < m + 1)
    (htail : tildeJacobiEigenvalue a b (m + 1) k ≤ b (m + 1) - |a (m + 1)| - |a m|) :
    tildeJacobiEigenvalue a b (m + 1) k ≤ tildeJacobiEigenvalue a b (m + 2) k := by
  set M₁ := tildeJacobiMatrix a b (m + 1)
  set M₂ := tildeJacobiMatrix a b (m + 2)
  have hM₁ := isHermitian_tildeJacobiMatrix a b (m + 1)
  have hM₂ := isHermitian_tildeJacobiMatrix a b (m + 2)
  have hT₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM₁
  let j₁ : Fin (Fintype.card (Fin (m + 1))) := ⟨k, by simpa using hk⟩
  obtain ⟨V₀, hV₀dim, hV₀low⟩ :=
    hT₁.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j₁.rev
  let eLp : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)
  let F₁ : Submodule ℝ (Fin (m + 1) → ℝ) := V₀.map eLp.toLinearMap
  have hF₁dim : Module.finrank ℝ F₁ = m + 1 - k := by
    have hj₁ : (j₁ : ℕ) = k := rfl
    rw [LinearEquiv.finrank_map_eq, hV₀dim, Fin.val_rev, hj₁, Fintype.card_fin]
    omega
  have hF₁quad : ∀ y ∈ F₁, tildeJacobiEigenvalue a b (m + 1) k * (y ⬝ᵥ y) ≤ y ⬝ᵥ M₁ *ᵥ y := by
    intro y hyF
    by_cases hy0 : y = 0
    · subst hy0; simp
    · obtain ⟨v, hvV₀, rfl⟩ := Submodule.mem_map.mp hyF
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hy0 (by simp [h])
      set u : EuclideanSpace ℝ (Fin (m + 1)) := ‖v‖⁻¹ • v
      have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
      have hlam : tildeJacobiEigenvalue a b (m + 1) k ≤ Matrix.rayleighQuotient M₁ (eLp v) := by
        rw [tildeJacobiEigenvalue_of_lt hk,
          ← Matrix.rayleighQuotient_smul M₁ (inv_ne_zero hvn) (eLp v),
          show ‖v‖⁻¹ • (eLp v) = u.ofLp from rfl,
          Matrix.rayleighQuotient_eq_inner_of_norm_eq_one M₁ hu1]
        simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvaluesInc_def,
          Matrix.IsHermitian.eigenvalues₀, Fintype.card_fin] using
          hV₀low u (V₀.smul_mem _ hvV₀) hu1
      exact (Matrix.le_rayleighQuotient_iff hy0).mp hlam
  let emb : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) :=
    { toFun := fun y ↦ Fin.snoc y 0
      map_add' := fun y₁ y₂ ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
      map_smul' := fun c y ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp }
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦ by
    ext i
    have hi := congrFun h i.castSucc
    simpa [emb] using hi
  let eLast : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  let F : Submodule ℝ (Fin (m + 2) → ℝ) := F₁.map emb ⊔ Submodule.span ℝ {eLast}
  have hdisj : Disjoint (F₁.map emb) (Submodule.span ℝ {eLast}) := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hz₁
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz₂
    have hlast : c = 0 := by
      have hz := congrFun hc (Fin.last (m + 1))
      simpa [eLast, emb] using hz
    rw [← hc, hlast, zero_smul]
  have heLast_ne : eLast ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Fin.last (m + 1))
    simp [eLast] at h1
  have hFdim : Module.finrank ℝ F = m + 2 - k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F₁.map emb) (Submodule.span ℝ {eLast})
    change Module.finrank ℝ F +
      Module.finrank ℝ ↥(F₁.map emb ⊓ Submodule.span ℝ {eLast}) = _ at hsum
    rw [hdisj.eq_bot, finrank_bot, add_zero,
      ← (Submodule.equivMapOfInjective emb hemb_inj F₁).finrank_eq, hF₁dim,
      finrank_span_singleton heLast_ne] at hsum
    omega
  have hFquad : ∀ x ∈ F, tildeJacobiEigenvalue a b (m + 1) k * (x ⬝ᵥ x) ≤ x ⬝ᵥ M₂ *ᵥ x := by
    intro x hxF
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hxF
    obtain ⟨y, hyF₁, rfl⟩ := Submodule.mem_map.mp hz₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
    have hinit : Fin.init (emb y + c • eLast) = y := by
      ext i
      simp [emb, eLast, Fin.init]
    have hlast_val : (emb y + c • eLast) (Fin.last (m + 1)) = c := by
      simp [emb, eLast]
    have hnorm : (emb y + c • eLast) ⬝ᵥ (emb y + c • eLast) = y ⬝ᵥ y + c ^ 2 := by
      simp only [dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, emb, eLast, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_eq_same, mul_one,
        Pi.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
      ring
    have hform := tildeJacobiMatrix_succ_dotProduct_mulVec a b m (emb y + c • eLast)
    rw [hinit, hlast_val] at hform
    have hy_bound := hF₁quad y hyF₁
    have hc_bound : tildeJacobiEigenvalue a b (m + 1) k * c ^ 2 ≤
        (b (m + 1) - |a (m + 1)| - |a m|) * c ^ 2 :=
      mul_le_mul_of_nonneg_right htail (sq_nonneg c)
    have hsq_nonneg : 0 ≤ (Real.sqrt |a m| * (emb y + c • eLast) (Fin.castSucc (Fin.last m)) +
        (if 0 ≤ a m then (1 : ℝ) else -1) * Real.sqrt |a m| * c) ^ 2 := sq_nonneg _
    rw [hnorm, hform]
    linarith
  rw [tildeJacobiEigenvalue_of_lt (by omega : k < m + 2), hM₂.eigenvaluesInc_eq_maxMinFunctional]
  simp only [Fintype.card_fin]
  rw [Matrix.maxMinFunctional_def]
  have hFne : F ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hFdim
    omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
  have hinf : tildeJacobiEigenvalue a b (m + 1) k ≤
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient M₂) F := by
    rw [Matrix.subspaceInfNonZero_def]
    refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ ?_
    rw [← hr]
    exact (Matrix.le_rayleighQuotient_iff hx0).mpr (hFquad x hxF)
  obtain ⟨C, hC⟩ := hM₂.bddAbove_rayleighQuotient ⊤
  have hbddA : BddAbove {r : ℝ | ∃ G : Submodule ℝ (Fin (m + 2) → ℝ),
      Module.finrank ℝ G = m + 2 - k ∧
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient M₂) G = r} :=
    ⟨C, fun _ ⟨G, hGdim, hr⟩ ↦ by
      have hGne : G ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hGdim
        omega
      obtain ⟨xg, hxgG, hxg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGne
      rw [← hr, Matrix.subspaceInfNonZero_def]
      exact (csInf_le (hM₂.bddBelow_rayleighQuotient G) ⟨xg, hxgG, hxg0, rfl⟩).trans
        (hC ⟨xg, trivial, hxg0, rfl⟩)⟩
  exact hinf.trans (le_csSup hbddA ⟨F, hFdim, rfl⟩)

/-- Corollary of `tildeJacobiEigenvalue_le_succ_of_le_tail` when the unperturbed eigenvalue
`finiteJacobiEigenvalue a b (m + 1) k` already lies below the tail threshold. -/
theorem tildeJacobiEigenvalue_le_succ_of_finiteJacobi_le_tail {a b : ℕ → ℝ} {m k : ℕ}
    (hk : k < m + 1)
    (htail : finiteJacobiEigenvalue a b (m + 1) k ≤ b (m + 1) - |a (m + 1)| - |a m|) :
    tildeJacobiEigenvalue a b (m + 1) k ≤ tildeJacobiEigenvalue a b (m + 2) k :=
  tildeJacobiEigenvalue_le_succ_of_le_tail hk
    ((boundaryPerturbedEigenvalue_le (abs_nonneg _) hk).trans htail)

private lemma sum_shift_succ {N : ℕ} (g : ℕ → ℕ → ℝ) :
    (∑ i : Fin N, if (i : ℕ) + 1 < N then g i (i + 1) else 0) =
      ∑ j : Fin N, if 0 < (j : ℕ) then g (j - 1) j else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i + 1 < N then g i (i + 1) else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦ if 0 < j then g (j - 1) j else 0)]
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i < M := Finset.mem_range.mp hi
    simp [hiM]

private lemma gershgorin_offdiag_bound (a u v : ℝ) :
    -(|a| * (u ^ 2 + v ^ 2)) ≤ 2 * (a * u * v) := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    nlinarith [mul_nonneg ha (sq_nonneg (u + v))]
  · have hlt : a < 0 := lt_of_not_ge ha
    rw [abs_of_neg hlt]
    nlinarith [mul_nonneg (neg_nonneg.mpr hlt.le) (sq_nonneg (u - v))]

/-- Gershgorin-type tail lower bound: if every diagonal tail site `j ∈ [M, N)` satisfies
`R ≤ b j - |a j| - (if j = 0 then 0 else |a (j - 1)|)`, then `R ≤ finiteJacobiEigenvalue a b N k`
for every `k` with `M ≤ k < N`. -/
theorem finiteJacobiEigenvalue_ge_of_forall_ge {a b : ℕ → ℝ} {M N k : ℕ} {R : ℝ}
    (hMk : M ≤ k) (hkN : k < N)
    (htail : ∀ j, M ≤ j → j < N → R ≤ b j - |a j| - (if j = 0 then 0 else |a (j - 1)|)) :
    R ≤ finiteJacobiEigenvalue a b N k := by
  set Q := finiteJacobiMatrix a b N
  have hQ := isHermitian_finiteJacobiMatrix a b N
  let emb : (Fin (N - k) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y j ↦ if hj : k ≤ (j : ℕ) then y ⟨j - k, by omega⟩ else 0
      map_add' := fun y₁ y₂ ↦ by ext j; by_cases hj : k ≤ (j : ℕ) <;> simp [hj]
      map_smul' := fun c y ↦ by ext j; by_cases hj : k ≤ (j : ℕ) <;> simp [hj] }
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦ by
    ext i
    have hi := congrFun h ⟨k + i, by omega⟩
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at hi
    rw [dite_eq_left (by omega : k ≤ k + (i : ℕ)),
      dite_eq_left (by omega : k ≤ k + (i : ℕ))] at hi
    simpa [show (⟨k + (i : ℕ) - k, by omega⟩ : Fin (N - k)) = i by ext; simp] using hi
  let F : Submodule ℝ (Fin N → ℝ) := LinearMap.range emb
  have hFdim : Module.finrank ℝ F = N - k := by
    rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_pi, Fintype.card_fin]
  have hFzero : ∀ x ∈ F, ∀ j : Fin N, (j : ℕ) < M → x j = 0 := fun x hx j hjM ↦ by
    obtain ⟨y, rfl⟩ := hx
    exact dite_eq_right (by omega)
  have hFquad : ∀ x ∈ F, R * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x := fun x hxF ↦ by
    let x' : ℕ → ℝ := fun n ↦ if hn : n < N then x ⟨n, hn⟩ else 0
    have hx' : ∀ j : Fin N, x j = x' j := fun j ↦ by simp [x', j.isLt]
    have hdot_expand : x ⬝ᵥ Q *ᵥ x = (∑ i : Fin N, b i * (x' i) ^ 2) +
        2 * ∑ i : Fin N, (if (i : ℕ) + 1 < N then a i * x' i * x' (i + 1) else 0) := by
      have hterm : ∀ i : Fin N, x i * (Q *ᵥ x) i =
          (if 0 < (i : ℕ) then a (i - 1) * x' (i - 1) * x' i else 0) +
          b i * (x' i) ^ 2 +
          (if (i : ℕ) + 1 < N then a i * x' i * x' (i + 1) else 0) := fun i ↦ by
        rw [finiteJacobiMatrix_mulVec]
        have hxi : x i = x' i := hx' i
        have hxprev : ∀ h₀ : 0 < (i : ℕ), x ⟨i - 1, by omega⟩ = x' (i - 1) :=
          fun h₀ ↦ hx' ⟨i - 1, by omega⟩
        have hxnext : ∀ h₁ : (i : ℕ) + 1 < N, x ⟨i + 1, h₁⟩ = x' (i + 1) :=
          fun h₁ ↦ hx' ⟨i + 1, h₁⟩
        by_cases h₀ : 0 < (i : ℕ) <;> by_cases h₁ : (i : ℕ) + 1 < N
        · rw [dite_eq_left h₀, dite_eq_left h₁, ite_eq_left h₀, ite_eq_left h₁,
            hxi, hxprev h₀, hxnext h₁]
          ring
        · rw [dite_eq_left h₀, dite_eq_right h₁, ite_eq_left h₀, ite_eq_right h₁,
            hxi, hxprev h₀]
          ring
        · rw [dite_eq_right h₀, dite_eq_left h₁, ite_eq_right h₀, ite_eq_left h₁,
            hxi, hxnext h₁]
          ring
        · rw [dite_eq_right h₀, dite_eq_right h₁, ite_eq_right h₀, ite_eq_right h₁, hxi]
          ring
      simp only [dotProduct, hterm, Finset.sum_add_distrib]
      have hshift := sum_shift_succ (N := N) (fun i j ↦ a i * x' i * x' j)
      rw [← hshift]
      ring
    have hoff_bound : -(∑ i : Fin N,
        (if (i : ℕ) + 1 < N then |a i| * ((x' i) ^ 2 + (x' (i + 1)) ^ 2) else 0)) ≤
        2 * ∑ i : Fin N, (if (i : ℕ) + 1 < N then a i * x' i * x' (i + 1) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact gershgorin_offdiag_bound (a i) (x' i) (x' (i + 1))
      · norm_num
    have hsplit_abs : (∑ i : Fin N,
        (if (i : ℕ) + 1 < N then |a i| * ((x' i) ^ 2 + (x' (i + 1)) ^ 2) else 0)) =
        (∑ i : Fin N, (if (i : ℕ) + 1 < N then |a i| * (x' i) ^ 2 else 0)) +
        (∑ j : Fin N, (if (j : ℕ) = 0 then 0 else |a (j - 1)| * (x' j) ^ 2)) := by
      have hsplit : ∀ i : Fin N,
          (if (i : ℕ) + 1 < N then |a i| * ((x' i) ^ 2 + (x' (i + 1)) ^ 2) else 0) =
          (if (i : ℕ) + 1 < N then |a i| * (x' i) ^ 2 else 0) +
          (if (i : ℕ) + 1 < N then |a i| * (x' (i + 1)) ^ 2 else 0) := fun i ↦ by
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [sum_shift_succ (fun i j ↦ |a i| * (x' j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h1 h2 <;> try omega
      · rfl
      · rfl
    have hpoint : ∀ j : Fin N, R * (x' j) ^ 2 ≤
        b j * (x' j) ^ 2 - (if (j : ℕ) + 1 < N then |a j| * (x' j) ^ 2 else 0) -
          (if (j : ℕ) = 0 then 0 else |a (j - 1)| * (x' j) ^ 2) := fun j ↦ by
      by_cases hjM : (j : ℕ) < M
      · have hxj : x' j = 0 := by simpa [x', j.isLt] using hFzero x hxF j hjM
        simp [hxj]
      · have hMle : M ≤ (j : ℕ) := by omega
        have hjtail := htail j hMle j.isLt
        have hdrop : (if (j : ℕ) + 1 < N then |a j| else 0) ≤ |a j| := by
          split_ifs <;> simp [abs_nonneg]
        have hcoeff : R ≤ b j - (if (j : ℕ) + 1 < N then |a j| else 0) -
            (if (j : ℕ) = 0 then 0 else |a (j - 1)|) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (x' j))
        split_ifs at hmul ⊢ <;> linarith
    have hsum_point : R * (x ⬝ᵥ x) ≤
        (∑ j : Fin N, b j * (x' j) ^ 2) -
        (∑ j : Fin N, (if (j : ℕ) + 1 < N then |a j| * (x' j) ^ 2 else 0)) -
        (∑ j : Fin N, (if (j : ℕ) = 0 then 0 else |a (j - 1)| * (x' j) ^ 2)) := by
      have hxx : R * (x ⬝ᵥ x) = ∑ j : Fin N, R * (x' j) ^ 2 := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hx']
        ring
      rw [hxx, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hpoint j
    linarith
  rw [finiteJacobiEigenvalue_of_lt hkN, hQ.eigenvaluesInc_eq_maxMinFunctional]
  simp only [Fintype.card_fin]
  rw [Matrix.maxMinFunctional_def]
  have hFne : F ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hFdim
    omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
  have hinf : R ≤ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient Q) F := by
    rw [Matrix.subspaceInfNonZero_def]
    refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ ?_
    rw [← hr]
    exact (Matrix.le_rayleighQuotient_iff hx0).mpr (hFquad x hxF)
  obtain ⟨C, hC⟩ := hQ.bddAbove_rayleighQuotient ⊤
  have hbddA : BddAbove {r : ℝ | ∃ G : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ G = N - k ∧ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient Q) G = r} :=
    ⟨C, fun _ ⟨G, hGdim, hr⟩ ↦ by
      have hGne : G ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hGdim
        omega
      obtain ⟨xg, hxgG, hxg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGne
      rw [← hr, Matrix.subspaceInfNonZero_def]
      exact (csInf_le (hQ.bddBelow_rayleighQuotient G) ⟨xg, hxgG, hxg0, rfl⟩).trans
        (hC ⟨xg, trivial, hxg0, rfl⟩)⟩
  exact hinf.trans (le_csSup hbddA ⟨F, hFdim, rfl⟩)

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness on `Fin 2`: an unreduced Jacobi matrix (`a ≡ 1`, `b ≡ 0`) with `c = 1`
exhibits strict eigenvalue simplicity and strict interleaving with its boundary perturbation. -/
theorem unreduced_fin_two_strict_interlacing_witness :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun _ ↦ 0
    finiteJacobiEigenvalue a b 2 0 < finiteJacobiEigenvalue a b 2 1 ∧
      boundaryPerturbedEigenvalue a b 1 2 0 < finiteJacobiEigenvalue a b 2 0 ∧
      finiteJacobiEigenvalue a b 2 0 < boundaryPerturbedEigenvalue a b 1 2 1 ∧
      boundaryPerturbedEigenvalue a b 1 2 1 < finiteJacobiEigenvalue a b 2 1 := by
  intro a b
  have ha : ∀ i, i + 1 < 2 → a i ≠ 0 := fun _ _ ↦ one_ne_zero
  exact ⟨finiteJacobiEigenvalue_strictMono_idx ha (by norm_num) (by norm_num),
    boundaryPerturbedEigenvalue_lt_finiteJacobiEigenvalue one_pos ha (by norm_num),
    finiteJacobiEigenvalue_lt_boundaryPerturbedEigenvalue_succ one_pos ha (by norm_num),
    boundaryPerturbedEigenvalue_lt_finiteJacobiEigenvalue one_pos ha (by norm_num)⟩

private lemma mono_fin2 (u v : ℝ) (huv : u ≤ v) : Monotone (![u, v] : Fin 2 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- Sharpness counterexample on `Fin 2`: when `a 0 = 0` (the unreduced hypothesis fails),
`Q_2(0, 0)` has a repeated eigenvalue `0` and `B_2(0, ![0, 1], 1)` fails strict interlacing with
`Q_2(0, ![0, 1])`. -/
theorem reduced_fin_two_degenerate_counterexample :
    finiteJacobiEigenvalue (fun _ ↦ 0) (fun _ ↦ 0) 2 0 =
        finiteJacobiEigenvalue (fun _ ↦ 0) (fun _ ↦ 0) 2 1 ∧
      boundaryPerturbedEigenvalue (fun _ ↦ 0) (fun i ↦ if i = 0 then 0 else 1) 1 2 0 =
        finiteJacobiEigenvalue (fun _ ↦ 0) (fun i ↦ if i = 0 then 0 else 1) 2 0 ∧
      finiteJacobiEigenvalue (fun _ ↦ 0) (fun i ↦ if i = 0 then 0 else 1) 2 0 =
        boundaryPerturbedEigenvalue (fun _ ↦ 0) (fun i ↦ if i = 0 then 0 else 1) 1 2 1 := by
  let a0 : ℕ → ℝ := fun _ ↦ 0
  let b0 : ℕ → ℝ := fun _ ↦ 0
  let b1 : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hQ0 : finiteJacobiMatrix a0 b0 2 = Matrix.diagonal ![0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a0, b0]
  have hQ1 : finiteJacobiMatrix a0 b1 2 = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a0, b1]
  have hB1 : boundaryPerturbedJacobi a0 b1 1 2 = Matrix.diagonal ![0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a0, b1]
  have heig00 : finiteJacobiEigenvalue a0 b0 2 0 = 0 := by
    rw [finiteJacobiEigenvalue_of_lt (by norm_num)]
    have hc := Matrix.IsHermitian.eigenvaluesInc_congr hQ0
      (isHermitian_finiteJacobiMatrix a0 b0 2) (Matrix.isHermitian_diagonal _)
    rw [hc, Matrix.IsHermitian.eigenvaluesInc_diagonal (mono_fin2 0 0 le_rfl)]
    rfl
  have heig01 : finiteJacobiEigenvalue a0 b0 2 1 = 0 := by
    rw [finiteJacobiEigenvalue_of_lt (by norm_num)]
    have hc := Matrix.IsHermitian.eigenvaluesInc_congr hQ0
      (isHermitian_finiteJacobiMatrix a0 b0 2) (Matrix.isHermitian_diagonal _)
    rw [hc, Matrix.IsHermitian.eigenvaluesInc_diagonal (mono_fin2 0 0 le_rfl)]
    rfl
  have heig10 : finiteJacobiEigenvalue a0 b1 2 0 = 0 := by
    rw [finiteJacobiEigenvalue_of_lt (by norm_num)]
    have hc := Matrix.IsHermitian.eigenvaluesInc_congr hQ1
      (isHermitian_finiteJacobiMatrix a0 b1 2) (Matrix.isHermitian_diagonal _)
    rw [hc, Matrix.IsHermitian.eigenvaluesInc_diagonal (mono_fin2 0 1 zero_le_one)]
    rfl
  have heigB0 : boundaryPerturbedEigenvalue a0 b1 1 2 0 = 0 := by
    rw [boundaryPerturbedEigenvalue_of_lt (by norm_num)]
    have hc := Matrix.IsHermitian.eigenvaluesInc_congr hB1
      (isHermitian_boundaryPerturbedJacobi a0 b1 1 2) (Matrix.isHermitian_diagonal _)
    rw [hc, Matrix.IsHermitian.eigenvaluesInc_diagonal (mono_fin2 0 0 le_rfl)]
    rfl
  have heigB1 : boundaryPerturbedEigenvalue a0 b1 1 2 1 = 0 := by
    rw [boundaryPerturbedEigenvalue_of_lt (by norm_num)]
    have hc := Matrix.IsHermitian.eigenvaluesInc_congr hB1
      (isHermitian_boundaryPerturbedJacobi a0 b1 1 2) (Matrix.isHermitian_diagonal _)
    rw [hc, Matrix.IsHermitian.eigenvaluesInc_diagonal (mono_fin2 0 0 le_rfl)]
    rfl
  exact ⟨heig00.trans heig01.symm, heigB0.trans heig10.symm, heig10.trans heigB1.symm⟩

/-- Concrete witness for the bordered rank-one monotone lift and Gershgorin tail lower bound on
`a ≡ 1`, `b n = 3 * n`. -/
theorem tildeJacobi_tail_monotone_witness :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun n ↦ 3 * (n : ℝ)
    tildeJacobiEigenvalue a b 2 0 ≤ tildeJacobiEigenvalue a b 3 0 ∧
      1 ≤ finiteJacobiEigenvalue a b 3 1 := by
  intro a b
  have hQ0 : finiteJacobiEigenvalue a b 2 0 ≤ 0 := by
    rw [finiteJacobiEigenvalue_of_lt (by norm_num)]
    have hr := (isHermitian_finiteJacobiMatrix a b 2).eigenvaluesInc_zero_le_rayleighQuotient
      (x := Pi.single (0 : Fin 2) 1) (by
        intro h0
        have h1 := congrFun h0 0
        simp at h1)
    have hval :
        Matrix.rayleighQuotient (finiteJacobiMatrix a b 2) (Pi.single (0 : Fin 2) 1) = 0 := by
      simp [Matrix.rayleighQuotient_def, Matrix.mulVec_single, dotProduct_single, a, b]
    simpa [hval] using hr
  have htail : finiteJacobiEigenvalue a b 2 0 ≤ b 2 - |a 2| - |a 1| := by
    dsimp [a, b]
    norm_num at hQ0 ⊢
    linarith
  have hmono := tildeJacobiEigenvalue_le_succ_of_finiteJacobi_le_tail (m := 1) (k := 0)
    (by norm_num) htail
  have hge := finiteJacobiEigenvalue_ge_of_forall_ge (a := a) (b := b) (M := 1) (N := 3)
    (k := 1) (R := 1) le_rfl (by norm_num) fun j hj1 hj3 ↦ by
      have hjne : j ≠ 0 := by omega
      rw [ite_eq_right hjne]
      dsimp [a, b]
      have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      norm_num
      linarith
  exact ⟨hmono, hge⟩

end JacobiOperator
