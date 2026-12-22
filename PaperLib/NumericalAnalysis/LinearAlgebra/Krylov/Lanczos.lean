module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.IncompleteOrthogonalization

/-!
# Hermitian Three-Term Lanczos Tridiagonalization and Krylov Polynomial Exactness

Paper-independent numerical linear algebra infrastructure for symmetric and Hermitian tridiagonal
matrices, abstract $k$-step Lanczos decompositions, the constructive three-term Lanczos iteration
on `EuclideanSpace 𝕜 I`, unconditional Krylov polynomial exactness, coincidence with full Modified
Gram–Schmidt Arnoldi under Hermitian non-breakdown, prefix truncation invariance, and degree-bound
sharpness under standard Lean axioms:

1. **Symmetric and Hermitian Tridiagonal Matrices (`Matrix.symTridiagonal`)**: canonical
   $k \times k$ constructor from a main diagonal $\alpha : \mathbb{N} \to R$ and subdiagonal
   $\beta : \mathbb{N} \to R$ with conjugate superdiagonal $\beta_i^*$, entrywise simplification,
   tridiagonality, upper-Hessenberg structure, Hermitian and symmetric criteria, leading principal
   submatrix truncation, and tridiagonality of every Hermitian upper-Hessenberg matrix
   (`Matrix.IsUpperHessenberg.isTridiagonal_of_isHermitian`).
2. **Abstract $k$-Step Lanczos Decompositions (`Matrix.IsLanczosDecomp`)**: orthonormal Krylov
   basis factorization $A Q = Q T + \beta_{\mathrm{sub}} q_{\mathrm{next}} e_{k-1}^*$ with
   Hermitian tridiagonal $T$, two-way equivalence with `Matrix.IsArnoldiDecomp` when $A$ is
   Hermitian, Galerkin compression $Q^* A Q = T$, happy-breakdown polynomial intertwining, and
   Krylov polynomial exactness.
3. **Constructive Three-Term Lanczos Iteration (`Matrix.lanczosVec`, `Matrix.lanczosDiag`,
   `Matrix.lanczosRes`, `Matrix.lanczosSubdiag`, `Matrix.lanczosQ`, `Matrix.lanczosT`)**: standard
   three-term recurrence (Lanczos 1950; Saad 2011; Golub–Van Loan 2013), unconditional Rayleigh
   quotient identity $\alpha_r = \langle q_r, A q_r \rangle$, unconditional vector and matrix
   three-term relations (`Matrix.toEuclideanLin_lanczosVec_eq`, `Matrix.mul_lanczosQ_eq`,
   `Matrix.isArnoldiRelation_lanczos`), and unconditional monomial and polynomial Krylov exactness
   $p(A) v = \|v\| Q_k p(T_k) e_0$ for all $\deg(p) < k$ without non-breakdown or Hermiticity
   hypotheses (`Matrix.lanczos_pow_mulVec_eq`, `Matrix.lanczos_aeval_mulVec_eq`).
4. **Coincidence with Full Arnoldi and Orthonormality under Hermitian Non-Breakdown**: when
   $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the three-term Lanczos vectors,
   residuals, diagonal and subdiagonal entries, basis matrix $Q_k$, and tridiagonal compression
   $T_k$ coincide identically with Modified Gram–Schmidt Arnoldi (`Matrix.lanczosQ_eq_arnoldiQ`,
   `Matrix.lanczosT_eq_arnoldiH`), yielding non-breakdown equivalence in terms of
   `Matrix.lanczosSubdiag`, column orthonormality, Krylov span equality, and constructive
   realization of `Matrix.IsLanczosDecomp`.
5. **Prefix Truncation Invariance and `Fin 3` Sharpness**: leading $k' \le k$ submatrix stability
   of `Matrix.lanczosQ` and `Matrix.lanczosT` with exact prefix agreement of polynomial Krylov
   approximations for $\deg(p) < k'$, together with an explicit $3 \times 3$ real symmetric
   tridiagonal witness showing exactness at degree $1 < 2$ and inexactness at degree $2 = k$.

## Main declarations

- `Matrix.symTridiagonal`, `Matrix.isTridiagonal_symTridiagonal`,
  `Matrix.isUpperHessenberg_symTridiagonal`, `Matrix.isHermitian_symTridiagonal`,
  `Matrix.isSymm_symTridiagonal`, `Matrix.symTridiagonal_submatrix_castLE`,
  `Matrix.IsUpperHessenberg.isTridiagonal_of_isHermitian`.
- `Matrix.IsLanczosDecomp`, `Matrix.IsLanczosDecomp.isArnoldiDecomp`,
  `Matrix.IsArnoldiDecomp.isHermitian_of_isHermitian`,
  `Matrix.IsArnoldiDecomp.isTridiagonal_of_isHermitian`,
  `Matrix.IsArnoldiDecomp.isLanczosDecomp`, `Matrix.isLanczosDecomp_iff_isArnoldiDecomp`,
  `Matrix.IsLanczosDecomp.conjTranspose_mul_mul`,
  `Matrix.IsLanczosDecomp.pow_mulVec_single_zero`,
  `Matrix.IsLanczosDecomp.aeval_mulVec_single_zero`,
  `Matrix.IsLanczosDecomp.aeval_mulVec_eq_smul`.
- `Matrix.lanczosVec`, `Matrix.lanczosDiag`, `Matrix.lanczosRes`, `Matrix.lanczosSubdiag`,
  `Matrix.lanczosQ`, `Matrix.lanczosT`, `Matrix.lanczosDiag_eq_inner`,
  `Matrix.isHermitian_lanczosT`, `Matrix.toEuclideanLin_lanczosVec_eq`,
  `Matrix.mul_lanczosQ_eq`, `Matrix.isArnoldiRelation_lanczos`,
  `Matrix.lanczos_pow_mulVec_eq`, `Matrix.lanczos_aeval_mulVec_eq`,
  `Matrix.lanczos_aeval_mulVec_eq_of_natDegree_lt`.
- `Matrix.lanczosVec_eq_arnoldiVec`, `Matrix.lanczosDiag_eq_arnoldiColCoeff`,
  `Matrix.lanczosRes_eq_arnoldiRes`, `Matrix.lanczosSubdiag_eq_arnoldiSubdiag`,
  `Matrix.lanczosQ_eq_arnoldiQ`, `Matrix.lanczosT_eq_arnoldiH`,
  `Matrix.finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero`,
  `Matrix.finrank_krylovSubspace_eq_iff_lanczosSubdiag_pos`,
  `Matrix.orthonormal_lanczosVec`, `Matrix.conjTranspose_lanczosQ_mul_self`,
  `Matrix.span_lanczosVec_eq_krylovSubspace`, `Matrix.span_col_lanczosQ_eq_krylovSubspace`,
  `Matrix.isLanczosDecomp_lanczos`, `Matrix.conjTranspose_lanczosQ_mul_mul`.
- `Matrix.lanczosQ_submatrix_castLE`, `Matrix.lanczosT_submatrix_castLE`,
  `Matrix.lanczos_aeval_prefix_eq`, `Matrix.lanczos_norm_smul_aeval_prefix_eq`,
  `Matrix.exists_lanczos_exact_and_inexact_fin_three`.

## References

* Jin-Duk Park, Won-Yong Shin, *Memory Is No Longer a Bottleneck: Memory-Efficient Graph
  Filtering for Scalable Collaborative Filtering*, arXiv:2606.21540 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Symmetric and Hermitian Tridiagonal Matrices (`Matrix.symTridiagonal`) -/

section SymTridiagonal
variable {R : Type*}

/-- Canonical $k \times k$ conjugate-symmetric tridiagonal matrix with main diagonal
$\alpha : \mathbb{N} \to R$, subdiagonal $\beta : \mathbb{N} \to R$ at $(j + 1, j)$, and
conjugate superdiagonal $i \mapsto \mathrm{star}(\beta_i)$ at $(i, i + 1)$. -/
def symTridiagonal [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then α i
    else if (i : ℕ) = (j : ℕ) + 1 then β j
    else if (i : ℕ) + 1 = (j : ℕ) then star (β i)
    else 0

/-- Definitional expansion of `Matrix.symTridiagonal`. -/
theorem symTridiagonal_def [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) :
    symTridiagonal (k := k) α β = Matrix.of fun (i j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then α i
      else if (i : ℕ) = (j : ℕ) + 1 then β j
      else if (i : ℕ) + 1 = (j : ℕ) then star (β i)
      else 0 := by rfl

@[grind =]
theorem symTridiagonal_apply [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) (i j : Fin k) :
    symTridiagonal α β i j =
      if (i : ℕ) = (j : ℕ) then α i
      else if (i : ℕ) = (j : ℕ) + 1 then β j
      else if (i : ℕ) + 1 = (j : ℕ) then star (β i)
      else 0 := by rfl

/-- Main-diagonal evaluation of `Matrix.symTridiagonal`. -/
@[simp, grind =]
theorem symTridiagonal_apply_diag [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) (i : Fin k) :
    symTridiagonal α β i i = α i := by
  simp [symTridiagonal_apply]

/-- Subdiagonal evaluation of `Matrix.symTridiagonal` at $(j + 1, j)$. -/
theorem symTridiagonal_apply_subdiag [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) {i j : Fin k}
    (h : (i : ℕ) = (j : ℕ) + 1) : symTridiagonal α β i j = β j := by
  simp [symTridiagonal_apply, h]

/-- Superdiagonal evaluation of `Matrix.symTridiagonal` at $(i, i + 1)$. -/
theorem symTridiagonal_apply_superdiag [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) {i j : Fin k}
    (h : (i : ℕ) + 1 = (j : ℕ)) : symTridiagonal α β i j = star (β i) := by
  have hne1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [symTridiagonal_apply, hne1, hne2, h]

/-- Off-tridiagonal entries of `Matrix.symTridiagonal` vanish. -/
theorem symTridiagonal_apply_of_off_tridiag [Zero R] [Star R] {k : ℕ} (α β : ℕ → R)
    {i j : Fin k} (h : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) :
    symTridiagonal α β i j = 0 := by
  have hne1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  have hne3 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  simp [symTridiagonal_apply, hne1, hne2, hne3]

/-- Every `Matrix.symTridiagonal` matrix satisfies `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_symTridiagonal [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) :
    (symTridiagonal (k := k) α β).IsTridiagonal :=
  fun _ _ h ↦ symTridiagonal_apply_of_off_tridiag α β h

private lemma isUpperHessenberg_of_isTridiagonal [Zero R] {k : ℕ} {T : Matrix (Fin k) (Fin k) R}
    (hT : T.IsTridiagonal) : T.IsUpperHessenberg :=
  isUpperHessenberg_fin_iff.mpr fun i j hij ↦ isTridiagonal_iff.mp hT i j (Or.inr hij)

/-- Every `Matrix.symTridiagonal` matrix satisfies `Matrix.IsUpperHessenberg`. -/
theorem isUpperHessenberg_symTridiagonal [Zero R] [Star R] {k : ℕ} (α β : ℕ → R) :
    (symTridiagonal (k := k) α β).IsUpperHessenberg :=
  isUpperHessenberg_of_isTridiagonal (isTridiagonal_symTridiagonal α β)

/-- `Matrix.symTridiagonal α β` is Hermitian whenever its diagonal entries $\alpha_i$ ($i < k$)
are self-adjoint under `star`. -/
theorem isHermitian_symTridiagonal [AddMonoid R] [StarAddMonoid R] {k : ℕ} (α β : ℕ → R)
    (hα : ∀ i < k, star (α i) = α i) :
    (symTridiagonal (k := k) α β).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, symTridiagonal_apply]
  split_ifs <;> first
    | omega
    | (have hij : (i : ℕ) = (j : ℕ) := by assumption
       rw [hij]; exact hα j j.isLt)
    | exact star_star _
    | rfl
    | exact star_zero R

/-- Over any type with trivial `star`, `Matrix.symTridiagonal α β` is symmetric. -/
theorem isSymm_symTridiagonal [Zero R] [Star R] [TrivialStar R] {k : ℕ} (α β : ℕ → R) :
    (symTridiagonal (k := k) α β).IsSymm := by
  ext i j
  simp only [transpose_apply, symTridiagonal_apply, star_trivial]
  split_ifs <;> first
    | omega
    | (have hij : (i : ℕ) = (j : ℕ) := by assumption
       rw [hij])
    | rfl

/-- Restricting `Matrix.symTridiagonal α β` to its leading $k' \times k'$ principal block
($k' \le k$) yields `Matrix.symTridiagonal α β` of size $k' \times k'$. -/
@[simp, grind =]
theorem symTridiagonal_submatrix_castLE [Zero R] [Star R] {k' k : ℕ} (hk : k' ≤ k)
    (α β : ℕ → R) :
    (symTridiagonal (k := k) α β).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      symTridiagonal (k := k') α β := by
  ext i j
  simp [symTridiagonal_apply]

/-- Every Hermitian upper-Hessenberg matrix is tridiagonal. -/
theorem IsUpperHessenberg.isTridiagonal_of_isHermitian [AddMonoid R] [StarAddMonoid R] {k : ℕ}
    {H : Matrix (Fin k) (Fin k) R} (hH : H.IsUpperHessenberg) (hherm : H.IsHermitian) :
    H.IsTridiagonal := by
  rw [isTridiagonal_iff]
  intro i j hij
  rcases hij with hij | hij
  · have hji : H j i = 0 := isUpperHessenberg_fin_iff.mp hH j i hij
    calc
      H i j = Hᴴ i j := (congr_fun (congr_fun hherm.eq i) j).symm
      _ = star (H j i) := conjTranspose_apply H j i
      _ = 0 := by rw [hji, star_zero]
  · exact isUpperHessenberg_fin_iff.mp hH i j hij

end SymTridiagonal

/-! ### 2. Abstract $k$-Step Lanczos Decompositions (`Matrix.IsLanczosDecomp`) -/

section LanczosDecomp
variable {I 𝕜 : Type*} [RCLike 𝕜]

private lemma real_smul_pi_eq_coe_smul (r : ℝ) (u : I → 𝕜) : r • u = (r : 𝕜) • u := by
  ext i
  exact RCLike.real_smul_eq_coe_mul r (u i)

variable [Fintype I] [DecidableEq I]

/-- A $k$-step Lanczos decomposition
$A Q = Q T + \beta_{\mathrm{sub}} q_{\mathrm{next}} e_{k-1}^*$ with orthonormal columns
$Q^* Q = I_k$, orthogonal residual $Q^* q_{\mathrm{next}} = 0$ satisfying
$\|q_{\mathrm{next}}\|_2 \in \{0, 1\}$, and Hermitian tridiagonal $T$. -/
def IsLanczosDecomp (A : Matrix I I 𝕜) {k : ℕ} (Q : Matrix I (Fin k) 𝕜)
    (T : Matrix (Fin k) (Fin k) 𝕜) (β_sub : ℝ) (q_next : EuclideanSpace 𝕜 I) : Prop :=
  Qᴴ * Q = 1 ∧ Qᴴ.toEuclideanLin q_next = 0 ∧ (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧
    T.IsTridiagonal ∧ T.IsHermitian ∧ A * Q = Q * T + Matrix.of fun i (j : Fin k) ↦
      if (j : ℕ) + 1 = k then (β_sub : 𝕜) * q_next.ofLp i else 0

/-- Definitional expansion of `Matrix.IsLanczosDecomp`. -/
theorem isLanczosDecomp_def (A : Matrix I I 𝕜) {k : ℕ} (Q : Matrix I (Fin k) 𝕜)
    (T : Matrix (Fin k) (Fin k) 𝕜) (β_sub : ℝ) (q_next : EuclideanSpace 𝕜 I) :
    A.IsLanczosDecomp Q T β_sub q_next ↔
      Qᴴ * Q = 1 ∧ Qᴴ.toEuclideanLin q_next = 0 ∧ (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧
        T.IsTridiagonal ∧ T.IsHermitian ∧ A * Q = Q * T + Matrix.of fun i (j : Fin k) ↦
          if (j : ℕ) + 1 = k then (β_sub : 𝕜) * q_next.ofLp i else 0 := by rfl

/-- Simplification characterization of `Matrix.IsLanczosDecomp`. -/
@[simp, grind =]
theorem isLanczosDecomp_iff {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ} {q_next : EuclideanSpace 𝕜 I} :
    A.IsLanczosDecomp Q T β_sub q_next ↔
      Qᴴ * Q = 1 ∧ Qᴴ.toEuclideanLin q_next = 0 ∧ (‖q_next‖ = 0 ∨ ‖q_next‖ = 1) ∧
        T.IsTridiagonal ∧ T.IsHermitian ∧ A * Q = Q * T + Matrix.of fun i (j : Fin k) ↦
          if (j : ℕ) + 1 = k then (β_sub : 𝕜) * q_next.ofLp i else 0 := by rfl

/-- Every $k$-step Lanczos decomposition induces a $k$-step Arnoldi decomposition. -/
theorem IsLanczosDecomp.isArnoldiDecomp {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ} {q_next : EuclideanSpace 𝕜 I}
    (h : A.IsLanczosDecomp Q T β_sub q_next) :
    A.IsArnoldiDecomp Q T (β_sub : 𝕜) q_next := by
  rcases isLanczosDecomp_iff.mp h with ⟨hQ, hq, hnorm, hT_tri, -, hAQ⟩
  exact isArnoldiDecomp_iff.mpr ⟨hQ, hq, hnorm, isUpperHessenberg_of_isTridiagonal hT_tri, hAQ⟩

/-- Every $k$-step Lanczos decomposition satisfies the orthogonality-free Arnoldi relation. -/
theorem IsLanczosDecomp.isArnoldiRelation {A : Matrix I I 𝕜} {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ} {q_next : EuclideanSpace 𝕜 I}
    (h : A.IsLanczosDecomp Q T β_sub q_next) :
    A.IsArnoldiRelation Q T (β_sub : 𝕜) q_next.ofLp :=
  h.isArnoldiDecomp.isArnoldiRelation

/-- For Hermitian $A$, the compressed Hessenberg matrix $H = Q^* A Q$ of any $k$-step Arnoldi
decomposition is Hermitian. -/
theorem IsArnoldiDecomp.isHermitian_of_isHermitian {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsArnoldiDecomp Q H h_sub q_next)
    (hA : A.IsHermitian) : H.IsHermitian := by
  rw [← h.conjTranspose_mul_mul, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- For Hermitian $A$, the compressed Hessenberg matrix $H$ of any $k$-step Arnoldi decomposition
is tridiagonal. -/
theorem IsArnoldiDecomp.isTridiagonal_of_isHermitian {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsArnoldiDecomp Q H h_sub q_next)
    (hA : A.IsHermitian) : H.IsTridiagonal :=
  (isArnoldiDecomp_iff.mp h).2.2.2.1.isTridiagonal_of_isHermitian
    (h.isHermitian_of_isHermitian hA)

/-- Any $k$-step Arnoldi decomposition of a Hermitian matrix $A$ with real scalar subdiagonal
factor $\beta_{\mathrm{sub}}$ is a $k$-step Lanczos decomposition. -/
theorem IsArnoldiDecomp.isLanczosDecomp {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsArnoldiDecomp Q T (β_sub : 𝕜) q_next)
    (hA : A.IsHermitian) : A.IsLanczosDecomp Q T β_sub q_next := by
  have hherm := h.isHermitian_of_isHermitian hA
  have htri := h.isTridiagonal_of_isHermitian hA
  rcases isArnoldiDecomp_iff.mp h with ⟨hQ, hq, hnorm, -, hAQ⟩
  exact isLanczosDecomp_iff.mpr ⟨hQ, hq, hnorm, htri, hherm, hAQ⟩

/-- For Hermitian $A$, `Matrix.IsLanczosDecomp` is equivalent to `Matrix.IsArnoldiDecomp` with
real subdiagonal factor. -/
theorem isLanczosDecomp_iff_isArnoldiDecomp {A : Matrix I I 𝕜} (hA : A.IsHermitian) {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} :
    A.IsLanczosDecomp Q T β_sub q_next ↔ A.IsArnoldiDecomp Q T (β_sub : 𝕜) q_next :=
  ⟨fun h ↦ h.isArnoldiDecomp, fun h ↦ h.isLanczosDecomp hA⟩

/-- Galerkin tridiagonal compression identity: $Q^* A Q = T$. -/
theorem IsLanczosDecomp.conjTranspose_mul_mul {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next) : Qᴴ * A * Q = T :=
  h.isArnoldiDecomp.conjTranspose_mul_mul

/-- Invariant-subspace breakdown: if $\beta_{\mathrm{sub}} = 0$, then $A Q = Q T$. -/
theorem IsLanczosDecomp.mul_eq_of_eq_zero {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next) (hβ : β_sub = 0) :
    A * Q = Q * T :=
  h.isArnoldiDecomp.mul_eq_of_eq_zero (by simp [hβ])

/-- When $\beta_{\mathrm{sub}} = 0$, $p(A) Q = Q p(T)$ for all $p \in \mathbb{K}[X]$. -/
theorem IsLanczosDecomp.aeval_mul_of_eq_zero {A : Matrix I I 𝕜} {k : ℕ}
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next) (hβ : β_sub = 0)
    (p : 𝕜[X]) : aeval A p * Q = Q * aeval T p :=
  h.isArnoldiDecomp.aeval_mul_of_eq_zero (by simp [hβ]) p

/-- Monomial Lanczos exactness: for every $j < k$ ($k \ge 1$), $A^j (Q e_0) = Q (T^j e_0)$. -/
theorem IsLanczosDecomp.pow_mulVec_single_zero {A : Matrix I I 𝕜} {k : ℕ} [NeZero k]
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next) {j : ℕ} (hj : j < k) :
    (A ^ j) *ᵥ (Q *ᵥ Pi.single 0 1) = Q *ᵥ ((T ^ j) *ᵥ Pi.single 0 1) :=
  h.isArnoldiRelation.pow_mulVec_single_zero hj

/-- Polynomial Lanczos exactness: for $\deg(p) < k$ ($k \ge 1$), $p(A)(Q e_0) = Q (p(T) e_0)$. -/
theorem IsLanczosDecomp.aeval_mulVec_single_zero {A : Matrix I I 𝕜} {k : ℕ} [NeZero k]
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next)
    {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 k) :
    (aeval A p) *ᵥ (Q *ᵥ Pi.single 0 1) = Q *ᵥ ((aeval T p) *ᵥ Pi.single 0 1) :=
  h.isArnoldiRelation.aeval_mulVec_single_zero hp

/-- Scaled polynomial Lanczos exactness: if $\|v\| \cdot (Q e_0) = v$, then
$p(A) v = \|v\| \cdot Q (p(T) e_0)$ for every $p \in \mathbb{K}[X]$ of degree $< k$. -/
theorem IsLanczosDecomp.aeval_mulVec_eq_smul {A : Matrix I I 𝕜} {k : ℕ} [NeZero k]
    {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜} {β_sub : ℝ}
    {q_next v : EuclideanSpace 𝕜 I} (h : A.IsLanczosDecomp Q T β_sub q_next)
    (hv : (‖v‖ : 𝕜) • (Q *ᵥ Pi.single 0 1) = v.ofLp)
    {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 k) :
    (aeval A p) *ᵥ v.ofLp = ‖v‖ • (Q *ᵥ ((aeval T p) *ᵥ Pi.single 0 1)) := by
  rw [← hv, mulVec_smul, h.aeval_mulVec_single_zero hp, ← real_smul_pi_eq_coe_smul]

end LanczosDecomp

/-! ### 3. Constructive Three-Term Lanczos Iteration and Unconditional Polynomial Exactness -/

section LanczosIteration
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private noncomputable def lanczosState (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I × 𝕜 × EuclideanSpace 𝕜 I
  | 0 =>
    let q₀ := (‖v‖ : 𝕜)⁻¹ • v
    let w'₀ := A.toEuclideanLin q₀
    let α₀ := inner 𝕜 q₀ w'₀
    (q₀, α₀, w'₀ - α₀ • q₀)
  | r + 1 =>
    let state := lanczosState A v r
    let q_prev := state.1
    let w_prev := state.2.2
    let β_prev : ℝ := ‖w_prev‖
    let q_curr := (β_prev : 𝕜)⁻¹ • w_prev
    let w'_curr := A.toEuclideanLin q_curr - (β_prev : 𝕜) • q_prev
    let α_curr := inner 𝕜 q_curr w'_curr
    (q_curr, α_curr, w'_curr - α_curr • q_curr)

/-- Constructive three-term Lanczos basis vector sequence $(q_r)_{r \in \mathbb{N}}$ generated by
$A \in M_{I \times I}(\mathbb{K})$ and $v \in \ell^2(I, \mathbb{K})$. -/
noncomputable def lanczosVec (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  (lanczosState A v r).1

/-- Diagonal Rayleigh-projection coefficients $(\alpha_r)_{r \in \mathbb{N}}$ of the constructive
three-term Lanczos iteration. -/
noncomputable def lanczosDiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) : 𝕜 :=
  (lanczosState A v r).2.1

/-- Unnormalized three-term Lanczos residual vectors $(w_r)_{r \in \mathbb{N}}$. -/
noncomputable def lanczosRes (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  (lanczosState A v r).2.2

/-- Nonnegative subdiagonal residual norms $\beta_r = \|w_r\|_2 \in \mathbb{R}$ of the three-term
Lanczos iteration. -/
noncomputable def lanczosSubdiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) : ℝ :=
  ‖lanczosRes A v r‖

/-- Definitional expansion of `Matrix.lanczosSubdiag`. -/
theorem lanczosSubdiag_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    lanczosSubdiag A v r = ‖lanczosRes A v r‖ := by rfl

/-- Every Lanczos subdiagonal norm $\beta_r$ is nonnegative. -/
theorem lanczosSubdiag_nonneg (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    0 ≤ lanczosSubdiag A v r := norm_nonneg _

/-- `lanczosSubdiag A v r` vanishes if and only if `lanczosRes A v r = 0`. -/
@[simp, grind =]
theorem lanczosSubdiag_eq_zero_iff {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {r : ℕ} :
    lanczosSubdiag A v r = 0 ↔ lanczosRes A v r = 0 := norm_eq_zero

/-- Initial Lanczos vector $q_0 = \|v\|^{-1} v$. -/
@[simp, grind =]
theorem lanczosVec_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    lanczosVec A v 0 = (‖v‖ : 𝕜)⁻¹ • v := by rfl

/-- Stepwise Lanczos vector update $q_{r+1} = \beta_r^{-1} w_r$. -/
@[simp, grind =]
theorem lanczosVec_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    lanczosVec A v (r + 1) = (lanczosSubdiag A v r : 𝕜)⁻¹ • lanczosRes A v r := by rfl

/-- Breakdown-guarded `if`-form of the Lanczos vector recurrence: $q_{r+1} = 0$ when $\beta_r = 0$
and $q_{r+1} = \beta_r^{-1} w_r$ otherwise. -/
theorem lanczosVec_eq_ite (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    lanczosVec A v (r + 1) =
      if lanczosSubdiag A v r = 0 then 0
      else (lanczosSubdiag A v r : 𝕜)⁻¹ • lanczosRes A v r := by
  rw [lanczosVec_succ]
  split_ifs with h
  · simp [h]
  · rfl

/-- Initial Lanczos diagonal coefficient $\alpha_0 = \langle q_0, A q_0 \rangle$. -/
@[simp, grind =]
theorem lanczosDiag_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    lanczosDiag A v 0 = inner 𝕜 (lanczosVec A v 0) (A.toEuclideanLin (lanczosVec A v 0)) := by rfl

/-- Stepwise Lanczos diagonal coefficient
$\alpha_{r+1} = \langle q_{r+1}, A q_{r+1} - \beta_r q_r \rangle$. -/
@[simp, grind =]
theorem lanczosDiag_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    lanczosDiag A v (r + 1) =
      inner 𝕜 (lanczosVec A v (r + 1))
        (A.toEuclideanLin (lanczosVec A v (r + 1)) -
          (lanczosSubdiag A v r : 𝕜) • lanczosVec A v r) := by rfl

/-- Initial Lanczos residual $w_0 = A q_0 - \alpha_0 q_0$. -/
@[simp, grind =]
theorem lanczosRes_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    lanczosRes A v 0 =
      A.toEuclideanLin (lanczosVec A v 0) - lanczosDiag A v 0 • lanczosVec A v 0 := by rfl

/-- Stepwise three-term Lanczos residual
$w_{r+1} = A q_{r+1} - \beta_r q_r - \alpha_{r+1} q_{r+1}$. -/
@[simp, grind =]
theorem lanczosRes_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    lanczosRes A v (r + 1) =
      A.toEuclideanLin (lanczosVec A v (r + 1)) -
        (lanczosSubdiag A v r : 𝕜) • lanczosVec A v r -
        lanczosDiag A v (r + 1) • lanczosVec A v (r + 1) := by rfl

private lemma norm_lanczosVec_eq_zero_or_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ∀ r : ℕ, ‖lanczosVec A v r‖ = 0 ∨ ‖lanczosVec A v r‖ = 1
  | 0 => by
    rw [lanczosVec_zero]
    rcases eq_or_ne v 0 with rfl | hv
    · left; simp
    · right; exact norm_smul_inv_norm hv
  | r + 1 => by
    rw [lanczosVec_succ, lanczosSubdiag_def]
    rcases eq_or_ne (lanczosRes A v r) 0 with h0 | hne
    · left; simp [h0]
    · right; exact norm_smul_inv_norm hne

private lemma inner_lanczosVec_lanczosRes_eq_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (r : ℕ) : inner 𝕜 (lanczosVec A v r) (lanczosRes A v r) = 0 := by
  have hnorm := norm_lanczosVec_eq_zero_or_one A v r
  let w' : EuclideanSpace 𝕜 I :=
    match r with
    | 0 => A.toEuclideanLin (lanczosVec A v 0)
    | m + 1 => A.toEuclideanLin (lanczosVec A v (m + 1)) -
        (lanczosSubdiag A v m : 𝕜) • lanczosVec A v m
  have hw : lanczosRes A v r = w' - inner 𝕜 (lanczosVec A v r) w' • lanczosVec A v r := by
    cases r <;> rfl
  rw [hw, inner_sub_right, inner_smul_right]
  rcases hnorm with h0 | h1
  · simp [norm_eq_zero.mp h0]
  · have hself : inner 𝕜 (lanczosVec A v r) (lanczosVec A v r) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h1]
      simp
    rw [hself, mul_one, sub_self]

private lemma inner_lanczosVec_succ_left_eq_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (r : ℕ) : inner 𝕜 (lanczosVec A v (r + 1)) (lanczosVec A v r) = 0 := by
  rw [lanczosVec_succ, inner_smul_left, ← inner_conj_symm,
    inner_lanczosVec_lanczosRes_eq_zero, map_zero, mul_zero]

/-- Unconditional Rayleigh quotient formula: for all $r \in \mathbb{N}$ (even without Hermiticity
or non-breakdown), $\alpha_r = \langle q_r, A q_r \rangle$. -/
theorem lanczosDiag_eq_inner (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ∀ r : ℕ, lanczosDiag A v r = inner 𝕜 (lanczosVec A v r) (A.toEuclideanLin (lanczosVec A v r))
  | 0 => rfl
  | r + 1 => by
    rw [lanczosDiag_succ, inner_sub_right, inner_smul_right,
      inner_lanczosVec_succ_left_eq_zero, mul_zero, sub_zero]

/-- Matrix $Q_k \in M_{I \times k}(\mathbb{K})$ whose columns are the first $k$ Lanczos vectors
$q_0, \dots, q_{k-1}$. -/
noncomputable def lanczosQ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Matrix I (Fin k) 𝕜 :=
  Matrix.of fun i r ↦ (lanczosVec A v r).ofLp i

/-- Definitional expansion of `Matrix.lanczosQ`. -/
theorem lanczosQ_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    lanczosQ A v k = Matrix.of fun (i : I) (r : Fin k) ↦ (lanczosVec A v r).ofLp i := by rfl

@[simp, grind =]
theorem lanczosQ_apply (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) (i : I) (r : Fin k) :
    lanczosQ A v k i r = (lanczosVec A v r).ofLp i := by rfl

/-- Symmetric tridiagonal compression matrix $T_k \in M_{k \times k}(\mathbb{K})$ generated by $k$
steps of the constructive three-term Lanczos iteration. -/
noncomputable def lanczosT (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  symTridiagonal (lanczosDiag A v) (fun r ↦ (lanczosSubdiag A v r : 𝕜))

/-- Definitional expansion of `Matrix.lanczosT`. -/
theorem lanczosT_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    lanczosT A v k =
      symTridiagonal (lanczosDiag A v) (fun r ↦ (lanczosSubdiag A v r : 𝕜)) := by rfl

/-- Entrywise expansion of `Matrix.lanczosT` with real-cast sub- and superdiagonal entries. -/
@[grind =]
theorem lanczosT_apply (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) (i j : Fin k) :
    lanczosT A v k i j =
      if (i : ℕ) = (j : ℕ) then lanczosDiag A v i
      else if (i : ℕ) = (j : ℕ) + 1 then (lanczosSubdiag A v j : 𝕜)
      else if (i : ℕ) + 1 = (j : ℕ) then (lanczosSubdiag A v i : 𝕜)
      else 0 := by
  simp [lanczosT_def, symTridiagonal_apply]

/-- Main-diagonal evaluation of `Matrix.lanczosT`. -/
@[simp, grind =]
theorem lanczosT_apply_diag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) (i : Fin k) :
    lanczosT A v k i i = lanczosDiag A v i := by
  simp [lanczosT_def]

/-- Subdiagonal evaluation of `Matrix.lanczosT` at $(j + 1, j)$. -/
theorem lanczosT_apply_subdiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {k : ℕ} {i j : Fin k}
    (h : (i : ℕ) = (j : ℕ) + 1) : lanczosT A v k i j = (lanczosSubdiag A v j : 𝕜) :=
  symTridiagonal_apply_subdiag _ _ h

/-- Superdiagonal evaluation of `Matrix.lanczosT` at $(i, i + 1)$. -/
theorem lanczosT_apply_superdiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {k : ℕ} {i j : Fin k}
    (h : (i : ℕ) + 1 = (j : ℕ)) : lanczosT A v k i j = (lanczosSubdiag A v i : 𝕜) := by
  rw [lanczosT_def, symTridiagonal_apply_superdiag _ _ h, RCLike.star_def, RCLike.conj_ofReal]

/-- Off-tridiagonal entries of `Matrix.lanczosT` vanish. -/
theorem lanczosT_apply_of_off_tridiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {k : ℕ}
    {i j : Fin k} (h : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) :
    lanczosT A v k i j = 0 :=
  symTridiagonal_apply_of_off_tridiag _ _ h

/-- `Matrix.lanczosT A v k` is tridiagonal unconditionally. -/
theorem isTridiagonal_lanczosT (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    (lanczosT A v k).IsTridiagonal :=
  isTridiagonal_symTridiagonal _ _

/-- `Matrix.lanczosT A v k` is upper Hessenberg unconditionally. -/
theorem isUpperHessenberg_lanczosT (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    (lanczosT A v k).IsUpperHessenberg :=
  isUpperHessenberg_symTridiagonal _ _

private lemma inner_toEuclideanLin_eq_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (x y : EuclideanSpace 𝕜 I) :
    inner 𝕜 x (A.toEuclideanLin y) = inner 𝕜 (A.toEuclideanLin x) y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (A i j) = A j i := congr_fun (congr_fun hA.eq j) i
  rw [RCLike.star_def] at hij
  rw [hij]
  ring

/-- Whenever $A$ is Hermitian, `Matrix.lanczosT A v k` is Hermitian for every $v$ and $k$. -/
theorem isHermitian_lanczosT {A : Matrix I I 𝕜} (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 I)
    (k : ℕ) : (lanczosT A v k).IsHermitian := by
  refine isHermitian_symTridiagonal _ _ fun r _ ↦ ?_
  rw [lanczosDiag_eq_inner, RCLike.star_def, inner_conj_symm,
    inner_toEuclideanLin_eq_of_isHermitian hA]

/-- Over $\mathbb{R}$, `Matrix.lanczosT A v k` is symmetric unconditionally for any matrix $A$. -/
theorem isSymm_lanczosT (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosT A v k).IsSymm :=
  isSymm_symTridiagonal _ _

private lemma subdiag_smul_lanczosVec_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    (lanczosSubdiag A v r : 𝕜) • lanczosVec A v (r + 1) = lanczosRes A v r := by
  rw [lanczosVec_succ]
  rcases eq_or_ne (lanczosRes A v r) 0 with h0 | hne
  · simp [h0, lanczosSubdiag_def]
  · have hnorm : (lanczosSubdiag A v r : 𝕜) ≠ 0 := by
      rw [lanczosSubdiag_def, RCLike.ofReal_ne_zero, norm_ne_zero_iff]
      exact hne
    exact smul_inv_smul₀ hnorm _

/-- Unconditional vector-form three-term Lanczos identity: for every $r \in \mathbb{N}$ (with no
dimension, non-breakdown, or Hermiticity assumption),
$A q_r = \beta_{r-1} q_{r-1} + \alpha_r q_r + \beta_r q_{r+1}$ (omitting $\beta_{-1} q_{-1}$ at
$r = 0$). -/
theorem toEuclideanLin_lanczosVec_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    A.toEuclideanLin (lanczosVec A v r) =
      (if r = 0 then 0 else (lanczosSubdiag A v (r - 1) : 𝕜) • lanczosVec A v (r - 1)) +
        lanczosDiag A v r • lanczosVec A v r +
        (lanczosSubdiag A v r : 𝕜) • lanczosVec A v (r + 1) := by
  rw [subdiag_smul_lanczosVec_succ]
  rcases r with _ | m
  · simp only [↓reduceIte, zero_add, lanczosRes_zero]
    abel
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, lanczosRes_succ]
    abel

/-- Unconditional matrix-form three-term Lanczos relation: for all $A$, $v$, and $k$
(including post-breakdown steps), $A Q_k = Q_k T_k + \beta_{k-1} q_k e_{k-1}^*$. -/
theorem mul_lanczosQ_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    A * lanczosQ A v k = lanczosQ A v k * lanczosT A v k +
      Matrix.of fun i (c : Fin k) ↦
        if (c : ℕ) + 1 = k then (lanczosSubdiag A v (k - 1) : 𝕜) * (lanczosVec A v k).ofLp i
        else 0 := by
  ext i c
  have hcol : (A * lanczosQ A v k) i c = (A.toEuclideanLin (lanczosVec A v c)).ofLp i := by
    simp [Matrix.mul_apply, mulVec, dotProduct, toEuclideanLin, toLpLin_apply]
  rw [hcol, toEuclideanLin_lanczosVec_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    lanczosQ_apply, Matrix.of_apply]
  have hsub_term : (∑ s : Fin k,
      if (s : ℕ) + 1 = (c : ℕ) then
        (lanczosVec A v s).ofLp i * (lanczosSubdiag A v s : 𝕜) else 0) =
      (if (c : ℕ) = 0 then (0 : EuclideanSpace 𝕜 I)
        else (lanczosSubdiag A v ((c : ℕ) - 1) : 𝕜) • lanczosVec A v ((c : ℕ) - 1)).ofLp i := by
    rcases eq_or_ne (c : ℕ) 0 with hc0 | hc0
    · simp [hc0]
    · have hlt : (c : ℕ) - 1 < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.isLt
      let s₀ : Fin k := ⟨(c : ℕ) - 1, hlt⟩
      rw [Finset.sum_eq_single s₀]
      · have hs₀ : (s₀ : ℕ) + 1 = (c : ℕ) := Nat.sub_add_cancel (Nat.pos_of_ne_zero hc0)
        simp only [hs₀, ↓reduceIte, hc0, PiLp.smul_apply, smul_eq_mul]
        exact mul_comm _ _
      · intro s _ hsne
        rw [ite_eq_right_iff]
        intro hsc
        exact absurd (Fin.ext (by dsimp [s₀]; omega)) hsne
      · intro habs; exact absurd (Finset.mem_univ s₀) habs
  have hdiag_term : (∑ s : Fin k,
      if (s : ℕ) = (c : ℕ) then (lanczosVec A v s).ofLp i * lanczosDiag A v s else 0) =
      lanczosDiag A v c * (lanczosVec A v c).ofLp i := by
    rw [Finset.sum_eq_single c]
    · simp [mul_comm]
    · intro s _ hsne
      rw [ite_eq_right_iff]
      intro hsc
      exact absurd (Fin.ext hsc) hsne
    · intro habs; exact absurd (Finset.mem_univ c) habs
  have hnext_term : (∑ s : Fin k,
      if (s : ℕ) = (c : ℕ) + 1 then
        (lanczosVec A v s).ofLp i * (lanczosSubdiag A v c : 𝕜) else 0) +
      (if (c : ℕ) + 1 = k then (lanczosSubdiag A v (k - 1) : 𝕜) * (lanczosVec A v k).ofLp i
        else 0) =
      (lanczosSubdiag A v c : 𝕜) * (lanczosVec A v ((c : ℕ) + 1)).ofLp i := by
    by_cases hck : (c : ℕ) + 1 = k
    · have hzero : (∑ s : Fin k,
          if (s : ℕ) = (c : ℕ) + 1 then
            (lanczosVec A v s).ofLp i * (lanczosSubdiag A v c : 𝕜) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hs ↦ absurd hs (by omega)
      have hc_sub : k - 1 = (c : ℕ) := by omega
      rw [hzero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hck h, hc_sub]
      exact congrArg (fun n ↦ (lanczosSubdiag A v c : 𝕜) * (lanczosVec A v n).ofLp i) hck.symm
    · have hlt : (c : ℕ) + 1 < k := by omega
      let s₁ : Fin k := ⟨(c : ℕ) + 1, hlt⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hck, add_zero, Finset.sum_eq_single s₁]
      · simp only [s₁, ↓reduceIte]
        exact mul_comm _ _
      · intro s _ hsne
        rw [ite_eq_right_iff]
        intro hsc
        exact absurd (Fin.ext hsc) hsne
      · intro habs; exact absurd (Finset.mem_univ s₁) habs
  have hpoint : ∀ s : Fin k, (lanczosVec A v s).ofLp i * lanczosT A v k s c =
      (if (s : ℕ) + 1 = (c : ℕ) then
        (lanczosVec A v s).ofLp i * (lanczosSubdiag A v s : 𝕜) else 0) +
      (if (s : ℕ) = (c : ℕ) then (lanczosVec A v s).ofLp i * lanczosDiag A v s else 0) +
      (if (s : ℕ) = (c : ℕ) + 1 then
        (lanczosVec A v s).ofLp i * (lanczosSubdiag A v c : 𝕜) else 0) := by
    intro s
    rw [lanczosT_apply]
    split_ifs <;> first | omega | ring
  simp_rw [hpoint, Finset.sum_add_distrib, hsub_term, hdiag_term, add_assoc, hnext_term]

/-- Unconditional relaxed Arnoldi relation for the constructive three-term Lanczos iteration:
holds for all $A$, $v$, and $k \in \mathbb{N}$ without Hermiticity or non-breakdown hypotheses. -/
theorem isArnoldiRelation_lanczos (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.IsArnoldiRelation (lanczosQ A v k) (lanczosT A v k)
      (lanczosSubdiag A v (k - 1) : 𝕜) (lanczosVec A v k).ofLp :=
  ⟨isUpperHessenberg_lanczosT A v k, mul_lanczosQ_eq A v k⟩

/-- Applying `Matrix.lanczosQ A v k` ($k \ge 1$) to $e_0$ extracts the initial Lanczos vector
$q_0$. -/
@[grind =]
theorem lanczosQ_mulVec_single_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k : ℕ} [NeZero k] :
    lanczosQ A v k *ᵥ Pi.single 0 1 = (lanczosVec A v 0).ofLp := by
  ext i
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single (0 : Fin k) fun x hx ↦ by simp [Pi.single_eq_of_ne hx]]
  simp

/-- Scaling column $Q_k e_0$ of `Matrix.lanczosQ` by $\|v\|$ recovers $v$ unconditionally
(including when $v = 0$). -/
@[grind =]
theorem norm_smul_lanczosQ_mulVec_single_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k : ℕ} [NeZero k] :
    ‖v‖ • (lanczosQ A v k *ᵥ Pi.single 0 1) = v.ofLp := by
  rw [lanczosQ_mulVec_single_zero, lanczosVec_zero, real_smul_pi_eq_coe_smul]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnorm : (‖v‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    change (‖v‖ : 𝕜) • ((‖v‖ : 𝕜)⁻¹ • v.ofLp) = v.ofLp
    exact smul_inv_smul₀ hnorm v.ofLp

/-- **Unconditional Monomial Lanczos Krylov Exactness**: for all
$A \in M_{I \times I}(\mathbb{K})$, $v \in \ell^2(I, \mathbb{K})$, $k \ge 1$, and $j < k$,
$A^j v = \|v\| Q_k (T_k^j e_0)$. -/
theorem lanczos_pow_mulVec_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) :
    (A ^ j) *ᵥ v.ofLp = ‖v‖ • (lanczosQ A v k *ᵥ ((lanczosT A v k ^ j) *ᵥ Pi.single 0 1)) := by
  rw [← norm_smul_lanczosQ_mulVec_single_zero A v (k := k), real_smul_pi_eq_coe_smul, mulVec_smul,
    (isArnoldiRelation_lanczos A v k).pow_mulVec_single_zero hj, ← real_smul_pi_eq_coe_smul]

/-- **Unconditional Polynomial Lanczos Krylov Exactness**: for all
$A \in M_{I \times I}(\mathbb{K})$, $v \in \ell^2(I, \mathbb{K})$, $k \ge 1$, and
$p \in \mathbb{K}[X]$ with $\deg(p) < k$, $p(A) v = \|v\| Q_k (p(T_k) e_0)$. -/
theorem lanczos_aeval_mulVec_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k : ℕ} [NeZero k] {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 k) :
    (aeval A p) *ᵥ v.ofLp =
      ‖v‖ • (lanczosQ A v k *ᵥ ((aeval (lanczosT A v k) p) *ᵥ Pi.single 0 1)) := by
  rw [← norm_smul_lanczosQ_mulVec_single_zero A v (k := k), real_smul_pi_eq_coe_smul, mulVec_smul,
    (isArnoldiRelation_lanczos A v k).aeval_mulVec_single_zero hp, ← real_smul_pi_eq_coe_smul]

/-- `natDegree` form of unconditional polynomial Lanczos exactness: whenever $k \ge 1$ and
`p.natDegree < k`, $p(A) v = \|v\| Q_k (p(T_k) e_0)$. -/
theorem lanczos_aeval_mulVec_eq_of_natDegree_lt (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k : ℕ} [NeZero k] {p : 𝕜[X]} (hp : p.natDegree < k) :
    (aeval A p) *ᵥ v.ofLp =
      ‖v‖ • (lanczosQ A v k *ᵥ ((aeval (lanczosT A v k) p) *ᵥ Pi.single 0 1)) := by
  refine lanczos_aeval_mulVec_eq A v (Polynomial.mem_degreeLT.mpr ?_)
  exact p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)

/-! ### 4. Coincidence with Full Arnoldi and Orthonormality under Hermitian Non-Breakdown -/

private lemma arnoldiColCoeff_eq_zero_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k r : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    (hr : r < k) {s : Fin (r + 1)} (hs : (s : ℕ) + 1 < r) :
    arnoldiColCoeff A v r s = 0 := by
  have horth_k : Orthonormal 𝕜 (fun t : Fin k ↦ arnoldiVec A v t) := orthonormal_arnoldiVec hdim
  have horth_r : Orthonormal 𝕜 (fun t : Fin (r + 1) ↦ arnoldiVec A v t) :=
    horth_k.comp (Fin.castLE (Nat.succ_le_of_lt hr)) (Fin.castLE_injective _)
  rw [arnoldiColCoeff_apply,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth_r.2,
    inner_toEuclideanLin_eq_of_isHermitian hA, toEuclideanLin_arnoldiVec_eq,
    inner_add_left, sum_inner]
  have hsum : ∑ t : Fin ((s : ℕ) + 1),
      inner 𝕜 (arnoldiColCoeff A v s t • arnoldiVec A v t) (arnoldiVec A v r) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [inner_smul_left]
    have h0 : inner 𝕜 (arnoldiVec A v t) (arnoldiVec A v r) = 0 :=
      horth_k.2 (show (⟨(t : ℕ), by omega⟩ : Fin k) ≠ ⟨r, hr⟩ from
        Fin.ne_of_val_ne (by dsimp; omega))
    rw [h0, mul_zero]
  have hsub : inner 𝕜 ((arnoldiSubdiag A v s : 𝕜) • arnoldiVec A v ((s : ℕ) + 1))
      (arnoldiVec A v r) = 0 := by
    rw [inner_smul_left]
    have h0 : inner 𝕜 (arnoldiVec A v ((s : ℕ) + 1)) (arnoldiVec A v r) = 0 :=
      horth_k.2 (show (⟨(s : ℕ) + 1, by omega⟩ : Fin k) ≠ ⟨r, hr⟩ from
        Fin.ne_of_val_ne (by dsimp; omega))
    rw [h0, mul_zero]
  rw [hsum, hsub, add_zero]

private lemma arnoldiColCoeff_superdiag_of_isHermitian {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k s c : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    (hc : c < k) (hsup : s + 1 = c) :
    arnoldiColCoeff A v c ⟨s, by omega⟩ = (arnoldiSubdiag A v s : 𝕜) := by
  subst hsup
  have horth_k : Orthonormal 𝕜 (fun t : Fin k ↦ arnoldiVec A v t) := orthonormal_arnoldiVec hdim
  have horth_r : Orthonormal 𝕜 (fun t : Fin (s + 2) ↦ arnoldiVec A v t) :=
    horth_k.comp (Fin.castLE (Nat.succ_le_of_lt hc)) (Fin.castLE_injective _)
  rw [arnoldiColCoeff_apply,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth_r.2]
  dsimp only
  rw [inner_toEuclideanLin_eq_of_isHermitian hA, toEuclideanLin_arnoldiVec_eq,
    inner_add_left, sum_inner]
  have hsum : ∑ t : Fin (s + 1),
      inner 𝕜 (arnoldiColCoeff A v s t • arnoldiVec A v t) (arnoldiVec A v (s + 1)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [inner_smul_left]
    have h0 : inner 𝕜 (arnoldiVec A v t) (arnoldiVec A v (s + 1)) = 0 :=
      horth_k.2 (show (⟨(t : ℕ), by omega⟩ : Fin k) ≠ ⟨s + 1, hc⟩ from
        Fin.ne_of_val_ne (by dsimp; omega))
    rw [h0, mul_zero]
  have hunit : inner 𝕜 (arnoldiVec A v (s + 1)) (arnoldiVec A v (s + 1)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth_k.1 ⟨s + 1, hc⟩]
    simp
  rw [hsum, zero_add, inner_smul_left, hunit, mul_one, RCLike.conj_ofReal]

private lemma arnoldiColCoeff_last_of_isHermitian {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {k r : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    (hr : r < k) :
    arnoldiColCoeff A v r (Fin.last r) =
      inner 𝕜 (arnoldiVec A v r) (A.toEuclideanLin (arnoldiVec A v r)) := by
  have horth_k : Orthonormal 𝕜 (fun t : Fin k ↦ arnoldiVec A v t) := orthonormal_arnoldiVec hdim
  have horth_r : Orthonormal 𝕜 (fun t : Fin (r + 1) ↦ arnoldiVec A v t) :=
    horth_k.comp (Fin.castLE (Nat.succ_le_of_lt hr)) (Fin.castLE_injective _)
  rw [arnoldiColCoeff_apply,
    InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth_r.2, Fin.val_last]

private lemma lanczos_arnoldi_coincidence_step {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    ∀ r : ℕ, (r ≤ k → lanczosVec A v r = arnoldiVec A v r) ∧
      (r < k → lanczosDiag A v r = arnoldiColCoeff A v r (Fin.last r) ∧
        lanczosRes A v r = arnoldiRes A v r ∧
        lanczosSubdiag A v r = arnoldiSubdiag A v r) := by
  intro r
  induction r with
  | zero =>
    have hvec0 : lanczosVec A v 0 = arnoldiVec A v 0 := by rw [lanczosVec_zero, arnoldiVec_zero]
    refine ⟨fun _ ↦ hvec0, fun h0 ↦ ?_⟩
    have hdiag0 : lanczosDiag A v 0 = arnoldiColCoeff A v 0 (Fin.last 0) := by
      rw [lanczosDiag_zero, hvec0, arnoldiColCoeff_last_of_isHermitian hdim h0]
    have hres0 : lanczosRes A v 0 = arnoldiRes A v 0 := by
      rw [lanczosRes_zero, hvec0, hdiag0, arnoldiRes_def,
        InnerProductSpace.mgsFinalRes_eq_sub_sum, ← arnoldiColCoeff_def]
      simp [Fin.last]
    exact ⟨hdiag0, hres0, by rw [lanczosSubdiag_def, arnoldiSubdiag_def, hres0]⟩
  | succ m ih =>
    have hvec_succ : m + 1 ≤ k → lanczosVec A v (m + 1) = arnoldiVec A v (m + 1) := by
      intro hmk
      obtain ⟨_, hres_m, hsub_m⟩ := ih.2 (Nat.lt_of_succ_le hmk)
      rw [lanczosVec_succ, arnoldiVec_succ, hres_m, hsub_m]
    refine ⟨hvec_succ, fun hmk ↦ ?_⟩
    have hm_lt : m < k := Nat.lt_of_succ_lt hmk
    have hvec_m : lanczosVec A v m = arnoldiVec A v m := ih.1 hm_lt.le
    have hvec_m1 : lanczosVec A v (m + 1) = arnoldiVec A v (m + 1) := hvec_succ hmk.le
    obtain ⟨_, _, hsub_m⟩ := ih.2 hm_lt
    have hdiag_m1 : lanczosDiag A v (m + 1) = arnoldiColCoeff A v (m + 1) (Fin.last (m + 1)) := by
      rw [lanczosDiag_eq_inner, hvec_m1, arnoldiColCoeff_last_of_isHermitian hdim hmk]
    have hres_m1 : lanczosRes A v (m + 1) = arnoldiRes A v (m + 1) := by
      rw [lanczosRes_succ, hvec_m, hvec_m1, hsub_m, hdiag_m1, arnoldiRes_def,
        InnerProductSpace.mgsFinalRes_eq_sub_sum, ← arnoldiColCoeff_def,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hzero : ∑ s : Fin m,
          arnoldiColCoeff A v (m + 1) s.castSucc.castSucc •
            arnoldiVec A v s.castSucc.castSucc = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs_zero : arnoldiColCoeff A v (m + 1) s.castSucc.castSucc = 0 :=
          arnoldiColCoeff_eq_zero_of_isHermitian hA hdim hmk
            (by simp only [Fin.val_castSucc]; omega)
        rw [hs_zero, zero_smul]
      have hsup : arnoldiColCoeff A v (m + 1) (Fin.last m).castSucc =
          (arnoldiSubdiag A v m : 𝕜) :=
        arnoldiColCoeff_superdiag_of_isHermitian hA hdim hmk rfl
      rw [hzero, zero_add, hsup]
      simp only [Fin.val_castSucc, Fin.val_last]
      abel
    exact ⟨hdiag_m1, hres_m1, by rw [lanczosSubdiag_def, arnoldiSubdiag_def, hres_m1]⟩

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the three-term Lanczos
vectors coincide with the full Modified Gram–Schmidt Arnoldi vectors for all $r \le k$. -/
theorem lanczosVec_eq_arnoldiVec {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {r : ℕ} (hr : r ≤ k) :
    lanczosVec A v r = arnoldiVec A v r :=
  (lanczos_arnoldi_coincidence_step hA hdim r).1 hr

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the Lanczos diagonal
coefficients equal the diagonal Arnoldi coefficients for all $r < k$. -/
theorem lanczosDiag_eq_arnoldiColCoeff {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {r : ℕ} (hr : r < k) :
    lanczosDiag A v r = arnoldiColCoeff A v r (Fin.last r) :=
  ((lanczos_arnoldi_coincidence_step hA hdim r).2 hr).1

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the unnormalized three-term
Lanczos residuals coincide with the full MGS Arnoldi residuals for all $r < k$. -/
theorem lanczosRes_eq_arnoldiRes {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {r : ℕ} (hr : r < k) :
    lanczosRes A v r = arnoldiRes A v r :=
  ((lanczos_arnoldi_coincidence_step hA hdim r).2 hr).2.1

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the Lanczos subdiagonal norms
coincide with the Arnoldi subdiagonal norms for all $r < k$. -/
theorem lanczosSubdiag_eq_arnoldiSubdiag {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {r : ℕ} (hr : r < k) :
    lanczosSubdiag A v r = arnoldiSubdiag A v r :=
  ((lanczos_arnoldi_coincidence_step hA hdim r).2 hr).2.2

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the three-term Lanczos basis
matrix `lanczosQ A v k` equals `arnoldiQ A v k`. -/
theorem lanczosQ_eq_arnoldiQ {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    lanczosQ A v k = arnoldiQ A v k := by
  ext i r
  rw [lanczosQ_apply, arnoldiQ_apply, lanczosVec_eq_arnoldiVec hA hdim r.isLt.le]

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the tridiagonal Lanczos
matrix `lanczosT A v k` equals the upper-Hessenberg Arnoldi matrix `arnoldiH A v k`. -/
theorem lanczosT_eq_arnoldiH {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    lanczosT A v k = arnoldiH A v k := by
  ext s c
  by_cases hsc_eq : (s : ℕ) = (c : ℕ)
  · cases Fin.ext hsc_eq
    rw [lanczosT_apply_diag, arnoldiH_apply_diag, lanczosDiag_eq_arnoldiColCoeff hA hdim s.isLt]
  · by_cases hsub : (s : ℕ) = (c : ℕ) + 1
    · rw [lanczosT_apply_subdiag A v hsub, arnoldiH_apply_subdiag A v hsub,
        lanczosSubdiag_eq_arnoldiSubdiag hA hdim c.isLt]
    · by_cases hsup : (s : ℕ) + 1 = (c : ℕ)
      · rw [lanczosT_apply_superdiag A v hsup,
          arnoldiH_apply_of_le A v (by omega : (s : ℕ) ≤ (c : ℕ)),
          arnoldiColCoeff_superdiag_of_isHermitian hA hdim c.isLt hsup,
          lanczosSubdiag_eq_arnoldiSubdiag hA hdim s.isLt]
      · by_cases hlt : (s : ℕ) + 1 < (c : ℕ)
        · rw [lanczosT_apply_of_off_tridiag A v (Or.inl hlt),
            arnoldiH_apply_of_le A v (by omega : (s : ℕ) ≤ (c : ℕ)),
            arnoldiColCoeff_eq_zero_of_isHermitian hA hdim c.isLt hlt]
        · have hgt : (c : ℕ) + 1 < (s : ℕ) := by omega
          rw [lanczosT_apply_of_off_tridiag A v (Or.inr hgt), arnoldiH_apply_of_gt_succ A v hgt]

/-- Non-breakdown criterion for three-term Lanczos ($k \ge 1$, $A = A^*$):
$\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$ if and only if $v \ne 0$ and $\beta_r \ne 0$ for every
$r + 1 < k$. -/
theorem finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) {v : EuclideanSpace 𝕜 I} {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < k → lanczosSubdiag A v r ≠ 0 := by
  refine ⟨fun hdim ↦ ?_, fun ⟨hv, hsub⟩ ↦ ?_⟩
  · obtain ⟨hv, harn⟩ := (finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hk).mp hdim
    exact ⟨hv, fun r hr ↦ by
      rw [lanczosSubdiag_eq_arnoldiSubdiag hA hdim (Nat.lt_of_succ_lt hr)]
      exact harn r hr⟩
  · suffices ∀ j : ℕ, 1 ≤ j → j ≤ k →
        Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j from
      this k hk le_rfl
    intro j hj1 hjk
    induction j, hj1 using Nat.le_induction with
    | base =>
      exact (finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero le_rfl).mpr
        ⟨hv, fun r hr ↦ by omega⟩
    | succ j hj1 ih =>
      have hdim_j : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j :=
        ih (Nat.le_of_succ_le hjk)
      refine (finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero (by omega)).mpr ⟨hv, ?_⟩
      intro r hr
      have hrj : r < j := Nat.lt_of_succ_lt_succ hr
      rw [← lanczosSubdiag_eq_arnoldiSubdiag hA hdim_j hrj]
      exact hsub r (Nat.lt_of_lt_of_le hr hjk)

/-- Positivity form of the Hermitian Lanczos non-breakdown equivalence ($k \ge 1$, $A = A^*$):
$\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$ if and only if $v \ne 0$ and $0 < \beta_r$ for every
$r + 1 < k$. -/
theorem finrank_krylovSubspace_eq_iff_lanczosSubdiag_pos {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) {v : EuclideanSpace 𝕜 I} {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < k → 0 < lanczosSubdiag A v r := by
  rw [finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero hA hk]
  refine and_congr_right' (forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_)
  exact ⟨fun hne ↦ lt_of_le_of_ne (lanczosSubdiag_nonneg A v r) hne.symm, ne_of_gt⟩

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the first $k$ three-term
Lanczos vectors are orthonormal in `EuclideanSpace 𝕜 I`. -/
theorem orthonormal_lanczosVec {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    Orthonormal 𝕜 (fun r : Fin k ↦ lanczosVec A v r) := by
  have heq : (fun r : Fin k ↦ lanczosVec A v r) = fun r : Fin k ↦ arnoldiVec A v r :=
    funext fun r ↦ lanczosVec_eq_arnoldiVec hA hdim r.isLt.le
  rw [heq]
  exact orthonormal_arnoldiVec hdim

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the Lanczos basis matrix
satisfies $Q_k^* Q_k = I_k$. -/
theorem conjTranspose_lanczosQ_mul_self {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    (lanczosQ A v k)ᴴ * lanczosQ A v k = 1 := by
  rw [lanczosQ_eq_arnoldiQ hA hdim]
  exact conjTranspose_arnoldiQ_mul_self hdim

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the first $k$ three-term
Lanczos vectors span $\mathcal{K}_k(A, v)$ in `EuclideanSpace 𝕜 I`. -/
theorem span_lanczosVec_eq_krylovSubspace {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    Submodule.span 𝕜 (Set.range fun r : Fin k ↦ lanczosVec A v r) =
      Module.End.krylovSubspace A.toEuclideanLin v k := by
  have heq : (fun r : Fin k ↦ lanczosVec A v r) = fun r : Fin k ↦ arnoldiVec A v r :=
    funext fun r ↦ lanczosVec_eq_arnoldiVec hA hdim r.isLt.le
  rw [heq]
  exact span_arnoldiVec_eq_krylovSubspace hdim

/-- Under $A = A^*$ and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, the columns of
`lanczosQ A v k` span $\mathcal{K}_k(A_{\mathrm{mulVec}}, v)$ in $I \to \mathbb{K}$. -/
theorem span_col_lanczosQ_eq_krylovSubspace {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    Submodule.span 𝕜 (Set.range fun r : Fin k ↦ fun i : I ↦ lanczosQ A v k i r) =
      Module.End.krylovSubspace A.mulVecLin v.ofLp k := by
  rw [lanczosQ_eq_arnoldiQ hA hdim]
  exact span_col_arnoldiQ_eq_krylovSubspace hdim

/-- Constructive realization of `Matrix.IsLanczosDecomp`: under $A = A^*$ and
$\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, $(Q_k, T_k, \beta_{k-1}, q_k)$ forms a $k$-step
Lanczos decomposition of $A$. -/
theorem isLanczosDecomp_lanczos {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    A.IsLanczosDecomp (lanczosQ A v k) (lanczosT A v k)
      (lanczosSubdiag A v (k - 1)) (lanczosVec A v k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isLanczosDecomp_iff.mpr ⟨by ext r; exact r.elim0, ?_,
      norm_lanczosVec_eq_zero_or_one A v 0, isTridiagonal_lanczosT A v 0,
      isHermitian_lanczosT hA v 0, mul_lanczosQ_eq A v 0⟩
    apply WithLp.ofLp_injective 2
    ext r
    exact r.elim0
  · rw [lanczosQ_eq_arnoldiQ hA hdim, lanczosT_eq_arnoldiH hA hdim,
      lanczosSubdiag_eq_arnoldiSubdiag hA hdim (Nat.sub_lt hk Nat.one_pos),
      lanczosVec_eq_arnoldiVec hA hdim le_rfl]
    exact (isArnoldiDecomp_arnoldi hk hdim).isLanczosDecomp hA

/-- Galerkin tridiagonal compression identity for constructive three-term Lanczos: under $A = A^*$
and $\dim_{\mathbb{K}} \mathcal{K}_k(A, v) = k$, $Q_k^* A Q_k = T_k$. -/
theorem conjTranspose_lanczosQ_mul_mul {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 I} {k : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    (lanczosQ A v k)ᴴ * A * lanczosQ A v k = lanczosT A v k :=
  (isLanczosDecomp_lanczos hA hdim).conjTranspose_mul_mul

/-! ### 5. Prefix Truncation Invariance (`k' ≤ k`) -/

/-- Restricting `Matrix.lanczosQ A v k` to its leading $k'$ columns ($k' \le k$) yields
`Matrix.lanczosQ A v k'`. -/
@[simp, grind =]
theorem lanczosQ_submatrix_castLE (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k' k : ℕ} (hk : k' ≤ k) :
    (lanczosQ A v k).submatrix id (Fin.castLE hk) = lanczosQ A v k' := by
  ext i r
  simp

/-- Restricting `Matrix.lanczosT A v k` to its leading $k' \times k'$ principal block ($k' \le k$)
yields `Matrix.lanczosT A v k'`. -/
@[simp, grind =]
theorem lanczosT_submatrix_castLE (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k' k : ℕ} (hk : k' ≤ k) :
    (lanczosT A v k).submatrix (Fin.castLE hk) (Fin.castLE hk) = lanczosT A v k' :=
  symTridiagonal_submatrix_castLE hk _ _

/-- Prefix truncation invariance of unscaled Lanczos polynomial evaluation: for $1 \le k' \le k$
and $\deg(p) < k'$, evaluating $Q_{k'} (p(T_{k'}) e_0)$ in the truncated $k'$-dimensional prefix
equals the $k$-step evaluation $Q_k (p(T_k) e_0)$. -/
theorem lanczos_aeval_prefix_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k' k : ℕ} [NeZero k'] [NeZero k] (hk : k' ≤ k)
    {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 k') :
    lanczosQ A v k' *ᵥ ((aeval (lanczosT A v k') p) *ᵥ Pi.single 0 1) =
      lanczosQ A v k *ᵥ ((aeval (lanczosT A v k) p) *ᵥ Pi.single 0 1) := by
  have hp_k : p ∈ Polynomial.degreeLT 𝕜 k :=
    Polynomial.mem_degreeLT.mpr
      ((Polynomial.mem_degreeLT.mp hp).trans_le (WithBot.coe_le_coe.mpr hk))
  rw [← (isArnoldiRelation_lanczos A v k').aeval_mulVec_single_zero hp,
    ← (isArnoldiRelation_lanczos A v k).aeval_mulVec_single_zero hp_k,
    lanczosQ_mulVec_single_zero, lanczosQ_mulVec_single_zero]

/-- Prefix truncation invariance of scaled Lanczos polynomial filters: for $1 \le k' \le k$ and
$\deg(p) < k'$, the truncated $k'$-step filter $\|v\| Q_{k'} (p(T_{k'}) e_0)$ agrees identically
with both the $k$-step filter $\|v\| Q_k (p(T_k) e_0)$ and the exact matrix-polynomial action
$p(A) v$. -/
theorem lanczos_norm_smul_aeval_prefix_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {k' k : ℕ} [NeZero k'] [NeZero k] (hk : k' ≤ k)
    {p : 𝕜[X]} (hp : p ∈ Polynomial.degreeLT 𝕜 k') :
    ‖v‖ • (lanczosQ A v k' *ᵥ ((aeval (lanczosT A v k') p) *ᵥ Pi.single 0 1)) =
        ‖v‖ • (lanczosQ A v k *ᵥ ((aeval (lanczosT A v k) p) *ᵥ Pi.single 0 1)) ∧
      ‖v‖ • (lanczosQ A v k' *ᵥ ((aeval (lanczosT A v k') p) *ᵥ Pi.single 0 1)) =
        (aeval A p) *ᵥ v.ofLp :=
  ⟨by rw [lanczos_aeval_prefix_eq A v hk hp], (lanczos_aeval_mulVec_eq A v hp).symm⟩

end LanczosIteration

/-! ### 6. Nontrivial Base Case and Degree-Bound Sharpness Witness on `Fin 3` -/

section Witness

/-- Explicit $3 \times 3$ real symmetric tridiagonal witness on `Fin 3` showing both $2$-step
Lanczos realization and sharpness of $\deg(p) < k$: for the path-graph adjacency matrix $A$ and
$v = e_0$, $\dim_{\mathbb{R}} \mathcal{K}_2(A, v) = 2$, $p(A) v = \|v\| Q_2 p(T_2) e_0$ holds at
$p = X$ ($\deg X = 1 < 2$), and fails at $p = X^2$ ($\deg X^2 = 2 = k$). -/
theorem exists_lanczos_exact_and_inexact_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      A.IsHermitian ∧ A.IsTridiagonal ∧
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 ∧
      A.IsLanczosDecomp (lanczosQ A v 2) (lanczosT A v 2)
        (lanczosSubdiag A v 1) (lanczosVec A v 2) ∧
      (aeval A (X : ℝ[X])) *ᵥ v.ofLp =
        ‖v‖ • (lanczosQ A v 2 *ᵥ ((aeval (lanczosT A v 2) (X : ℝ[X])) *ᵥ Pi.single 0 1)) ∧
      (aeval A (X ^ 2 : ℝ[X])) *ᵥ v.ofLp ≠
        ‖v‖ • (lanczosQ A v 2 *ᵥ ((aeval (lanczosT A v 2) (X ^ 2 : ℝ[X])) *ᵥ Pi.single 0 1)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := symTridiagonal (fun _ ↦ 0) (fun _ ↦ 1)
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hA_herm : A.IsHermitian := isHermitian_symTridiagonal _ _ fun _ _ ↦ rfl
  have hA_tri : A.IsTridiagonal := isTridiagonal_symTridiagonal _ _
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    have : ‖v‖ = 0 := by simp [h0]
    linarith
  have hq0 : lanczosVec A v 0 = v := by
    rw [lanczosVec_zero, hv_norm]
    simp
  have hv_ofLp : v.ofLp = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [v]
  have hAv : A.toEuclideanLin v = EuclideanSpace.single 1 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, symTridiagonal_apply, toEuclideanLin, toLpLin_apply, hv_ofLp]
  have hα0 : lanczosDiag A v 0 = 0 := by
    rw [lanczosDiag_zero, hq0, hAv]
    simp [v, EuclideanSpace.inner_single_right]
  have hw0 : lanczosRes A v 0 = EuclideanSpace.single 1 1 := by
    rw [lanczosRes_zero, hq0, hAv, hα0, zero_smul, sub_zero]
  have hβ0 : lanczosSubdiag A v 0 = 1 := by
    rw [lanczosSubdiag_def, hw0]
    simp
  have hq1 : lanczosVec A v 1 = EuclideanSpace.single 1 1 := by
    rw [lanczosVec_succ, hβ0, hw0]
    simp
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 := by
    refine (finrank_krylovSubspace_eq_iff_lanczosSubdiag_pos hA_herm (by omega)).mpr ⟨hv_ne, ?_⟩
    intro r hr
    have hr0 : r = 0 := by omega
    rw [hr0, hβ0]
    exact zero_lt_one
  have hX_mem : (X : ℝ[X]) ∈ Polynomial.degreeLT ℝ 2 :=
    Polynomial.mem_degreeLT.mpr (degree_X_le.trans_lt (by norm_num))
  refine ⟨A, v, hA_herm, hA_tri, hdim, isLanczosDecomp_lanczos hA_herm hdim,
    lanczos_aeval_mulVec_eq A v hX_mem, ?_⟩
  intro heq
  have hlhs : ((aeval A (X ^ 2 : ℝ[X])) *ᵥ v.ofLp) 2 = 1 := by
    rw [aeval_X_pow, sq, ← mulVec_mulVec]
    have hAv_ofLp : A *ᵥ v.ofLp = Pi.single 1 (1 : ℝ) := by
      have h := congr_arg (WithLp.ofLp (p := 2)) hAv
      ext i
      have hi := congr_fun h i
      fin_cases i <;> simpa [toEuclideanLin, toLpLin_apply] using hi
    rw [hAv_ofLp]
    simp [A, symTridiagonal_apply]
  have hrhs : (‖v‖ • (lanczosQ A v 2 *ᵥ
      ((aeval (lanczosT A v 2) (X ^ 2 : ℝ[X])) *ᵥ Pi.single 0 1))) 2 = 0 := by
    have hrow0 : lanczosQ A v 2 2 0 = 0 := by
      rw [lanczosQ_apply]
      change (lanczosVec A v 0).ofLp 2 = 0
      rw [hq0, hv_ofLp]
      simp
    have hrow1 : lanczosQ A v 2 2 1 = 0 := by
      rw [lanczosQ_apply]
      change (lanczosVec A v 1).ofLp 2 = 0
      rw [hq1]
      simp
    rw [Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two, hrow0, hrow1]
    simp
  linarith [congr_fun heq 2]

end Witness

end Matrix
