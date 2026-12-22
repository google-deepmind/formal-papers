module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Flexible Arnoldi Decompositions and Flexible GMRES (FGMRES)

Algebraic and Euclidean foundations for Saad's (1993) Flexible GMRES (FGMRES) method with
iteration-dependent right preconditioning:

1. **Variable-preconditioned search-direction basis and flexible Arnoldi decompositions
   (`Matrix.varPrecondBasis`, `Matrix.IsFlexibleArnoldi`)**: columnwise preconditioned search
   directions $Z = [B_0 v_0, \dots, B_{m-1} v_{m-1}]$, flexible Arnoldi relation $A Z = V H$
   with orthonormal columns $V^* V = I_{m+1}$ and rectangular upper Hessenberg $H$, exact bridges
   from unpreconditioned (`Matrix.IsRectArnoldi`) and fixed right-preconditioned Arnoldi
   decompositions, Galerkin Hessenberg compression $V^* (A Z) = H$, and leading-prefix closure.
2. **Exact residual factorization, least-squares optimality, and canonical FGMRES iterate
   (`Matrix.fgmresCoeff`, `Matrix.fgmresUpdate`)**: exact Euclidean residual reduction
   $\|b - A(x_0 + Z y)\|_2 = \|\beta e_0 - H y\|_2$, equivalence between residual minimization over
   $x_0 + \mathrm{range}(Z)$ and the $(m+1) \times m$ Hessenberg least-squares problem, minimum-norm
   pseudoinverse coefficients $y_{\star} = H^+(\beta e_0)$, global optimality over all search
   coefficients, and inner-step monotonicity across prefixes $k \le m$.
3. **Exactness, lucky breakdown, normalized restarts, and multi-cycle monotonicity**: necessary and
   sufficient solvability criterion for exact convergence, Saad's lucky-breakdown theorem when
   $H_{[m]}$ is nonsingular and the trailing subdiagonal entry $h_{m, m-1}$ vanishes, unit-norm
   restart normalization of nonzero residuals, two-stage and arbitrary-cycle residual monotonicity,
   and concrete nontrivial witnesses with genuinely varying preconditioners $B_0 \ne B_1$.

## Main declarations

- `Matrix.varPrecondBasis`, `Matrix.varPrecondBasis_const`, `Matrix.varPrecondBasis_one`,
  `Matrix.submatrix_varPrecondBasis`.
- `Matrix.IsFlexibleArnoldi`, `Matrix.isFlexibleArnoldi_firstCols_iff_isRectArnoldi`,
  `Matrix.IsRectArnoldi.isFlexibleArnoldi`, `Matrix.IsFlexibleArnoldi.of_rightPrecond`,
  `Matrix.IsFlexibleArnoldi.of_varPrecond`, `Matrix.IsFlexibleArnoldi.conjTranspose_mul_mul`,
  `Matrix.IsFlexibleArnoldi.prefix`, `Matrix.exists_isFlexibleArnoldi_and_not_fin_two`.
- `Matrix.IsFlexibleArnoldi.linearResidual_eq`, `Matrix.IsFlexibleArnoldi.norm_linearResidual_eq`,
  `Matrix.IsFlexibleArnoldi.norm_linearResidual_initial`,
  `Matrix.IsFlexibleArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol`,
  `Matrix.IsFlexibleArnoldi.forall_norm_linearResidual_le_iff_normal_eq`.
- `Matrix.fgmresCoeff`, `Matrix.isLeastSquaresSol_fgmresCoeff`, `Matrix.norm_fgmresCoeff_le`,
  `Matrix.fgmresUpdate`, `Matrix.IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le`,
  `Matrix.IsFlexibleArnoldi.isLeast_norm_linearResidual_fgmresUpdate`,
  `Matrix.IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le_initial`,
  `Matrix.IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le_prefix`.
- `Matrix.IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_iff`,
  `Matrix.IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_exists`,
  `Matrix.IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_isUnit_topSquare`,
  `Matrix.IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_subdiag_eq_zero`,
  `Matrix.norm_inv_norm_smul_linearResidual_and_eq`,
  `Matrix.sub_toEuclideanLin_eq_norm_linearResidual_smul`,
  `Matrix.IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_two_stage`,
  `Matrix.antitone_norm_linearResidual_of_fgmresUpdate_step`,
  `Matrix.exists_isFlexibleArnoldi_varPrecond_and_not_fin_two`.
-/

public section

namespace Matrix

open scoped Matrix ComplexOrder

/-! ### 1. Variable-preconditioned search-direction basis -/

section VarPrecondBasis
variable {I R : Type*} [Fintype I] [NonUnitalNonAssocSemiring R]

/-- The variable-preconditioned search-direction matrix $Z \in M_{I \times m}(R)$ whose $j$-th
column is $B_j v_j$, where $v_j$ is the $j$-th column of `V : Matrix I (Fin (m + 1)) R`. -/
def varPrecondBasis {m : ℕ} (B : Fin m → Matrix I I R) (V : Matrix I (Fin (m + 1)) R) :
    Matrix I (Fin m) R :=
  Matrix.of fun i j ↦ (B j *ᵥ fun r ↦ V r j.castSucc) i

/-- Definitional expansion of `Matrix.varPrecondBasis`. -/
theorem varPrecondBasis_def {m : ℕ} (B : Fin m → Matrix I I R) (V : Matrix I (Fin (m + 1)) R) :
    varPrecondBasis B V = Matrix.of fun i j ↦ (B j *ᵥ fun r ↦ V r j.castSucc) i := by rfl

@[simp, grind =] theorem varPrecondBasis_apply {m : ℕ} (B : Fin m → Matrix I I R)
    (V : Matrix I (Fin (m + 1)) R) (i : I) (j : Fin m) :
    varPrecondBasis B V i j = (B j *ᵥ fun r ↦ V r j.castSucc) i := by rfl

@[simp, grind =] theorem varPrecondBasis_zero_left {m : ℕ} (V : Matrix I (Fin (m + 1)) R) :
    varPrecondBasis (fun _ : Fin m ↦ (0 : Matrix I I R)) V = 0 := by
  ext i j; simp [varPrecondBasis_apply]

@[simp, grind =] theorem varPrecondBasis_zero_right {m : ℕ} (B : Fin m → Matrix I I R) :
    varPrecondBasis B (0 : Matrix I (Fin (m + 1)) R) = 0 := by
  ext i j; simp [varPrecondBasis_apply, mulVec, dotProduct]

/-- For a constant preconditioner `B j = M`, `varPrecondBasis` reduces to `M * V.firstCols`. -/
theorem varPrecondBasis_const {m : ℕ} (M : Matrix I I R) (V : Matrix I (Fin (m + 1)) R) :
    varPrecondBasis (fun _ : Fin m ↦ M) V = M * V.firstCols := by
  ext i j; simp [varPrecondBasis_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- Restricting `varPrecondBasis B V` to the leading `k ≤ m` columns agrees with forming
`varPrecondBasis` from the leading `k` preconditioners and `k + 1` basis columns. -/
theorem submatrix_varPrecondBasis {k m : ℕ} (hkm : k ≤ m) (B : Fin m → Matrix I I R)
    (V : Matrix I (Fin (m + 1)) R) :
    (varPrecondBasis B V).submatrix id (Fin.castLE hkm) =
      varPrecondBasis (fun j : Fin k ↦ B (Fin.castLE hkm j))
        (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm))) := by
  ext i j; simp [varPrecondBasis_apply, Matrix.submatrix_apply]
end VarPrecondBasis

section VarPrecondBasisOne
variable {I R : Type*} [Fintype I] [DecidableEq I] [NonAssocSemiring R]

/-- For the identity preconditioner `B j = 1`, `varPrecondBasis` reduces to `V.firstCols`. -/
@[simp, grind =] theorem varPrecondBasis_one {m : ℕ} (V : Matrix I (Fin (m + 1)) R) :
    varPrecondBasis (fun _ : Fin m ↦ (1 : Matrix I I R)) V = V.firstCols := by
  ext i j; simp [varPrecondBasis_apply, one_mulVec]
end VarPrecondBasisOne

/-! ### 2. Flexible Arnoldi decompositions and algebraic bridges -/

section FlexibleArnoldiAlgebraic
variable {I R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- An $m$-step *flexible Arnoldi decomposition* `A * Z = V * H` with orthonormal basis columns
`V.IsUnitaryCols`, rectangular upper Hessenberg `H.IsRectUpperHessenberg`, and search-direction
matrix `Z : Matrix I (Fin m) R`. -/
def IsFlexibleArnoldi (A : Matrix I I R) {m : ℕ} (Z : Matrix I (Fin m) R)
    (V : Matrix I (Fin (m + 1)) R) (H : Matrix (Fin (m + 1)) (Fin m) R) : Prop :=
  V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H

/-- Definitional expansion of `Matrix.IsFlexibleArnoldi`. -/
theorem isFlexibleArnoldi_def (A : Matrix I I R) {m : ℕ} (Z : Matrix I (Fin m) R)
    (V : Matrix I (Fin (m + 1)) R) (H : Matrix (Fin (m + 1)) (Fin m) R) :
    A.IsFlexibleArnoldi Z V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H := by rfl

@[simp, grind =] theorem isFlexibleArnoldi_iff {A : Matrix I I R} {m : ℕ}
    {Z : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R}
    {H : Matrix (Fin (m + 1)) (Fin m) R} :
    A.IsFlexibleArnoldi Z V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H := by rfl

/-- When `Z = V.firstCols`, `Matrix.IsFlexibleArnoldi` coincides with `Matrix.IsRectArnoldi`. -/
theorem isFlexibleArnoldi_firstCols_iff_isRectArnoldi {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R} :
    A.IsFlexibleArnoldi V.firstCols V H ↔ A.IsRectArnoldi V H := by
  rw [isFlexibleArnoldi_iff, isRectArnoldi_iff]

/-- Every rectangular Arnoldi decomposition is a flexible Arnoldi decomposition with
`Z = V.firstCols`. -/
theorem IsRectArnoldi.isFlexibleArnoldi {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R}
    (h : A.IsRectArnoldi V H) : A.IsFlexibleArnoldi V.firstCols V H :=
  isFlexibleArnoldi_firstCols_iff_isRectArnoldi.mpr h

/-- A rectangular Arnoldi decomposition of the right-preconditioned matrix `A * M` induces a
flexible Arnoldi decomposition of `A` with search directions `Z = M * V.firstCols`. -/
theorem IsFlexibleArnoldi.of_rightPrecond {A M : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R}
    (h : (A * M).IsRectArnoldi V H) : A.IsFlexibleArnoldi (M * V.firstCols) V H := by
  rcases isRectArnoldi_iff.mp h with ⟨hV, hH, hAM⟩
  exact ⟨hV, hH, by rw [← Matrix.mul_assoc, hAM]⟩

/-- Columnwise constructor for a variable-preconditioned flexible Arnoldi decomposition:
if `V` has unitary columns, `H` is rectangular upper Hessenberg, and each column satisfies
`A *ᵥ (B j *ᵥ v_j) = V *ᵥ H_{·, j}`, then `A.IsFlexibleArnoldi (varPrecondBasis B V) V H`. -/
theorem IsFlexibleArnoldi.of_varPrecond {A : Matrix I I R} {m : ℕ}
    {B : Fin m → Matrix I I R} {V : Matrix I (Fin (m + 1)) R}
    {H : Matrix (Fin (m + 1)) (Fin m) R}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hcol : ∀ j : Fin m, A *ᵥ (B j *ᵥ fun r ↦ V r j.castSucc) = V *ᵥ fun r ↦ H r j) :
    A.IsFlexibleArnoldi (varPrecondBasis B V) V H := by
  refine ⟨hV, hH, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, mulVec, dotProduct, varPrecondBasis_apply] using congr_fun (hcol j) i

/-- Hessenberg compression identity: in any flexible Arnoldi decomposition, `Vᴴ * (A * Z) = H`. -/
theorem IsFlexibleArnoldi.conjTranspose_mul_mul {A : Matrix I I R} {m : ℕ}
    {Z : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R}
    {H : Matrix (Fin (m + 1)) (Fin m) R} (h : A.IsFlexibleArnoldi Z V H) :
    Vᴴ * (A * Z) = H := by
  rw [h.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.one_mul]

/-- Leading-prefix closure: for every `k ≤ m`, restricting `(Z, V, H)` to the first `k` steps
preserves `Matrix.IsFlexibleArnoldi`. -/
theorem IsFlexibleArnoldi.prefix {A : Matrix I I R} {k m : ℕ} (hkm : k ≤ m)
    {Z : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R}
    {H : Matrix (Fin (m + 1)) (Fin m) R} (h : A.IsFlexibleArnoldi Z V H) :
    A.IsFlexibleArnoldi (Z.submatrix id (Fin.castLE hkm))
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm)))
      (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) := by
  rcases h with ⟨hV, hH, hAZ⟩
  have hH' := isRectUpperHessenberg_iff.mp hH
  refine ⟨?_, ?_, ?_⟩
  · rw [isUnitaryCols_iff]; ext r s
    have hVV := congr_fun (congr_fun (isUnitaryCols_iff.mp hV)
      (Fin.castLE (Nat.succ_le_succ hkm) r)) (Fin.castLE (Nat.succ_le_succ hkm) s)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hVV
  · rw [isRectUpperHessenberg_iff]; intro i j hij
    exact hH' (Fin.castLE (Nat.succ_le_succ hkm) i) (Fin.castLE hkm j) (by simpa using hij)
  · ext i j
    have hij := congr_fun (congr_fun hAZ i) (Fin.castLE hkm j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at hij ⊢
    have hleft : ∑ r : I, A i r * (Z.submatrix id (Fin.castLE hkm)) r j =
        ∑ r : I, A i r * Z r (Fin.castLE hkm j) := rfl
    rw [hleft, hij]
    symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hkm))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : k + 1 ≤ (l : ℕ) := by
      by_contra hnot
      push Not at hnot
      exact hl ⟨⟨l.val, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hH' l (Fin.castLE hkm j) (by simp; omega), mul_zero]

/-- Concrete algebraic `[Nontrivial]` separation witnesses for `Matrix.IsFlexibleArnoldi` on
`Fin 2`. -/
theorem exists_isFlexibleArnoldi_and_not_fin_two [Nontrivial R] :
    (∃ (A : Matrix (Fin 2) (Fin 2) R) (Z : Matrix (Fin 2) (Fin 1) R)
      (V : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R),
      A.IsFlexibleArnoldi Z V H) ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) R) (Z : Matrix (Fin 2) (Fin 1) R)
        (V : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R),
        ¬ A.IsFlexibleArnoldi Z V H := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = j then 0 else 1
  let H : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨⟨A, (1 : Matrix (Fin 2) (Fin 2) R).firstCols, 1, H,
    isUnitaryCols_one, isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> omega, ?_⟩,
    ⟨1, (1 : Matrix (Fin 2) (Fin 2) R).firstCols, 1, 0, fun h ↦ ?_⟩⟩
  · rw [mul_firstCols, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H]
  · have h00 := congr_fun (congr_fun h.2.2 0) 0
    rw [Matrix.one_mul, Matrix.mul_zero, firstCols_apply, Matrix.zero_apply] at h00
    exact one_ne_zero ((Matrix.one_apply_eq (0 : Fin 2)).symm.trans h00)
end FlexibleArnoldiAlgebraic

/-! ### 3. FGMRES residual factorization, least-squares optimality, and canonical iterate -/

section FGMRESDefs
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical minimum-norm FGMRES coefficient vector
$y_{\star} = H^+ (\beta e_0) \in \ell^2(m, \mathbb{K})$. -/
noncomputable def fgmresCoeff {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    EuclideanSpace 𝕜 (Fin m) :=
  H.pinv.toEuclideanLin (β • EuclideanSpace.single 0 1)

/-- Definitional expansion of `Matrix.fgmresCoeff`. -/
theorem fgmresCoeff_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    fgmresCoeff H β = H.pinv.toEuclideanLin (β • EuclideanSpace.single 0 1) := by rfl

@[simp, grind =] theorem fgmresCoeff_zero {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    fgmresCoeff H (0 : 𝕜) = 0 := by simp [fgmresCoeff_def]

@[simp, grind =] theorem fgmresCoeff_zero_matrix {m : ℕ} (β : 𝕜) :
    fgmresCoeff (0 : Matrix (Fin (m + 1)) (Fin m) 𝕜) β = 0 := by
  simp [fgmresCoeff_def]

/-- `fgmresCoeff H β` is a Euclidean least-squares minimizer of `(H, β • e₀)`. -/
theorem isLeastSquaresSol_fgmresCoeff {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) (fgmresCoeff H β) :=
  isLeastSquaresSol_pinv H (β • EuclideanSpace.single 0 1)

/-- Among all least-squares minimizers of `(H, β • e₀)`, `fgmresCoeff H β` has minimal Euclidean
norm. -/
theorem norm_fgmresCoeff_le {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} {β : 𝕜}
    {y : EuclideanSpace 𝕜 (Fin m)}
    (hy : H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y) :
    ‖fgmresCoeff H β‖ ≤ ‖y‖ :=
  norm_pinv_toEuclideanLin_le hy

/-- The canonical FGMRES updated iterate $x_m = x_0 + Z y_{\star}$ with
$y_{\star} = H^+ (\beta e_0)$. -/
noncomputable def fgmresUpdate {I : Type*} {m : ℕ} (x₀ : EuclideanSpace 𝕜 I)
    (Z : Matrix I (Fin m) 𝕜) (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    EuclideanSpace 𝕜 I :=
  x₀ + Z.toEuclideanLin (fgmresCoeff H β)

/-- Definitional expansion of `Matrix.fgmresUpdate`. -/
theorem fgmresUpdate_def {I : Type*} {m : ℕ} (x₀ : EuclideanSpace 𝕜 I)
    (Z : Matrix I (Fin m) 𝕜) (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    fgmresUpdate x₀ Z H β = x₀ + Z.toEuclideanLin (fgmresCoeff H β) := by rfl

@[simp, grind =] theorem fgmresUpdate_zero {I : Type*} {m : ℕ} (x₀ : EuclideanSpace 𝕜 I)
    (Z : Matrix I (Fin m) 𝕜) (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    fgmresUpdate x₀ Z H (0 : 𝕜) = x₀ := by simp [fgmresUpdate_def]

@[simp, grind =] theorem fgmresUpdate_zero_basis {I : Type*} {m : ℕ} (x₀ : EuclideanSpace 𝕜 I)
    (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    fgmresUpdate x₀ (0 : Matrix I (Fin m) 𝕜) H β = x₀ := by simp [fgmresUpdate_def]
end FGMRESDefs

section FGMRESEuclidean
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Exact flexible Arnoldi residual factorization**:
`A.linearResidual b (x₀ + Z y) = V (β e₀ - H y)`. -/
theorem IsFlexibleArnoldi.linearResidual_eq {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    A.linearResidual b (x₀ + Z.toEuclideanLin y) =
      V.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) := by
  have hlin : A.toEuclideanLin (Z.toEuclideanLin y) = V.toEuclideanLin (H.toEuclideanLin y) := by
    have hcomp : (A * Z).toEuclideanLin y = (V * H).toEuclideanLin y := by rw [h.2.2]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  rw [linearResidual_def, map_add, sub_add_eq_sub_sub, hres₀, hlin, map_sub, map_smul]

/-- **Exact FGMRES Hessenberg residual norm identity**:
`‖A.linearResidual b (x₀ + Z y)‖ = ‖β e₀ - H y‖`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_eq {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ := by
  rw [h.linearResidual_eq hres₀ y, h.1.norm_toEuclideanLin]

/-- Under `hres₀`, the initial residual norm equals `‖β‖`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_initial {A : Matrix I I 𝕜} {m : ℕ}
    {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ‖A.linearResidual b x₀‖ = ‖β‖ := by
  have h0 := h.norm_linearResidual_eq hres₀ 0
  simpa [norm_smul] using h0

/-- **FGMRES Hessenberg least-squares equivalence**: minimizing `‖A.linearResidual b (x₀ + Z y)‖`
over `y` is equivalent to `H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y`. -/
theorem IsFlexibleArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    (∀ y' : EuclideanSpace 𝕜 (Fin m),
      ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ ≤
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖) ↔
      H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y := by
  simp only [h.norm_linearResidual_eq hres₀, isLeastSquaresSol_iff, norm_sub_rev]

/-- **FGMRES normal-equations equivalence**: minimizing `‖A.linearResidual b (x₀ + Z y)‖` over `y`
is equivalent to `(Hᴴ * H) y = Hᴴ (β e₀)`. -/
theorem IsFlexibleArnoldi.forall_norm_linearResidual_le_iff_normal_eq
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    (∀ y' : EuclideanSpace 𝕜 (Fin m),
      ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ ≤
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y')‖) ↔
      (Hᴴ * H).toEuclideanLin y = Hᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1) :=
  (h.forall_norm_linearResidual_le_iff_isLeastSquaresSol hres₀ y).trans
    isLeastSquaresSol_iff_normal_eq

/-- **FGMRES minimal-residual inequality**: `fgmresUpdate x₀ Z H β` achieves a residual norm at
most that of `x₀ + Z y` for every `y : EuclideanSpace 𝕜 (Fin m)`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ ≤
      ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖ :=
  (h.forall_norm_linearResidual_le_iff_isLeastSquaresSol hres₀ (fgmresCoeff H β)).mpr
    (isLeastSquaresSol_fgmresCoeff H β) y

/-- **`IsLeast` optimality of `Matrix.fgmresUpdate`**: `fgmresUpdate x₀ Z H β` attains the global
minimum residual norm over `x₀ + range(Z)`. -/
theorem IsFlexibleArnoldi.isLeast_norm_linearResidual_fgmresUpdate
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    IsLeast
      (Set.range fun y : EuclideanSpace 𝕜 (Fin m) ↦
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin y)‖)
      ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ :=
  ⟨⟨fgmresCoeff H β, rfl⟩,
    by rintro _ ⟨y, rfl⟩; exact h.norm_linearResidual_fgmresUpdate_le hres₀ y⟩

/-- **Single-cycle residual non-increase**: `‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ ≤
‖A.linearResidual b x₀‖`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le_initial
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ ≤ ‖A.linearResidual b x₀‖ := by
  simpa using h.norm_linearResidual_fgmresUpdate_le hres₀ 0

/-- **Inner-iteration residual monotonicity**: for every `k ≤ m`, the `m`-step FGMRES residual norm
is at most the `k`-step prefix FGMRES residual norm. -/
theorem IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_le_prefix
    {A : Matrix I I 𝕜} {k m : ℕ} (hkm : k ≤ m) {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ‖A.linearResidual b (fgmresUpdate x₀ Z H β)‖ ≤
      ‖A.linearResidual b
        (fgmresUpdate x₀ (Z.submatrix id (Fin.castLE hkm))
          (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β)‖ := by
  let y_pad : EuclideanSpace 𝕜 (Fin m) :=
    WithLp.toLp 2 fun j : Fin m ↦
      if hj : (j : ℕ) < k then
        (fgmresCoeff (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β).ofLp
          ⟨j.val, hj⟩
      else 0
  have hZpad : Z.toEuclideanLin y_pad =
      (Z.submatrix id (Fin.castLE hkm)).toEuclideanLin
        (fgmresCoeff (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β) := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp, Matrix.submatrix_apply, id_eq]
    symm
    refine Finset.sum_of_injOn (Fin.castLE hkm)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
    · have hnot : ¬ (j : ℕ) < k := fun hlt ↦ hj ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [y_pad, hnot]
    · simp [y_pad, j.isLt]
  rw [fgmresUpdate_def x₀ (Z.submatrix id (Fin.castLE hkm)), ← hZpad]
  exact h.norm_linearResidual_fgmresUpdate_le hres₀ y_pad

/-! ### 4. Exactness, lucky breakdown, normalized restarts, and restart monotonicity -/

/-- **Necessary and sufficient exactness criterion for FGMRES**:
`A.linearResidual b (fgmresUpdate x₀ Z H β) = 0` if and only if `β • e₀` lies in the range of
`H.toEuclideanLin`. -/
theorem IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_iff
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    A.linearResidual b (fgmresUpdate x₀ Z H β) = 0 ↔
      ∃ y : EuclideanSpace 𝕜 (Fin m), H.toEuclideanLin y = β • EuclideanSpace.single 0 1 := by
  constructor
  · intro hzero
    refine ⟨fgmresCoeff H β, ?_⟩
    have hnorm := h.norm_linearResidual_eq hres₀ (fgmresCoeff H β)
    rw [← fgmresUpdate_def, hzero, norm_zero] at hnorm
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)).symm
  · rintro ⟨y, hy⟩
    have hle := h.norm_linearResidual_fgmresUpdate_le hres₀ y
    rw [h.norm_linearResidual_eq hres₀ y, hy, sub_self, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **FGMRES exactness**: if `∃ y, H y = β e₀`, then `fgmresUpdate x₀ Z H β` has zero residual. -/
theorem IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_exists
    {A : Matrix I I 𝕜} {m : ℕ} {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hex : ∃ y : EuclideanSpace 𝕜 (Fin m), H.toEuclideanLin y = β • EuclideanSpace.single 0 1) :
    A.linearResidual b (fgmresUpdate x₀ Z H β) = 0 :=
  (h.linearResidual_fgmresUpdate_eq_zero_iff hres₀).mpr hex

/-- **FGMRES lucky breakdown (vanishing bottom row)**: for `[NeZero m]`, if `IsUnit H.topSquare`
and the last row of `H` vanishes (`∀ j, H (Fin.last m) j = 0`), then `fgmresUpdate x₀ Z H β`
solves `A x = b` exactly (`A.linearResidual b (fgmresUpdate x₀ Z H β) = 0`). -/
theorem IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_isUnit_topSquare
    {A : Matrix I I 𝕜} {m : ℕ} [NeZero m] {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hunit : IsUnit H.topSquare) (hbot : ∀ j : Fin m, H (Fin.last m) j = 0) :
    A.linearResidual b (fgmresUpdate x₀ Z H β) = 0 := by
  refine h.linearResidual_fgmresUpdate_eq_zero_of_exists hres₀ ?_
  have hdet : IsUnit H.topSquare.det := H.topSquare.isUnit_iff_isUnit_det.mp hunit
  let rhs : EuclideanSpace 𝕜 (Fin m) := β • EuclideanSpace.single (0 : Fin m) 1
  let y : EuclideanSpace 𝕜 (Fin m) := H.topSquare⁻¹.toEuclideanLin rhs
  have hy_top : H.topSquare.toEuclideanLin y = rhs := by
    simp only [y, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv H.topSquare hdet, toLpLin_one, LinearMap.id_apply]
  refine ⟨y, ?_⟩
  apply WithLp.ofLp_injective 2; ext i
  cases i using Fin.lastCases with
  | last =>
    have hne : Fin.last m ≠ (0 : Fin (m + 1)) := by
      intro h0
      have hm := congr_arg Fin.val h0
      simp only [Fin.val_last, Fin.val_zero] at hm
      exact NeZero.ne m hm
    simp only [toLpLin_apply, mulVec, dotProduct, hbot, zero_mul, Finset.sum_const_zero,
      WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      hne, ↓reduceIte, smul_zero]
  | cast r =>
    have hr := congr_fun (congr_arg WithLp.ofLp hy_top) r
    have h0 : (0 : Fin (m + 1)) = (0 : Fin m).castSucc := Fin.ext rfl
    simp only [toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_toLp, topSquare_apply, rhs,
      WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply] at hr ⊢
    rw [hr, h0]
    simp only [Fin.castSucc_inj]

/-- **Saad's lucky-breakdown theorem (vanishing trailing subdiagonal entry)**: for `[NeZero m]`,
if `IsUnit H.topSquare` and the single trailing subdiagonal entry
`H (Fin.last m) ⟨m - 1, _⟩ = 0`, then `A.linearResidual b (fgmresUpdate x₀ Z H β) = 0`. -/
theorem IsFlexibleArnoldi.linearResidual_fgmresUpdate_eq_zero_of_subdiag_eq_zero
    {A : Matrix I I 𝕜} {m : ℕ} [NeZero m] {Z : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hunit : IsUnit H.topSquare)
    (hsub : H (Fin.last m) ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ = 0) :
    A.linearResidual b (fgmresUpdate x₀ Z H β) = 0 := by
  refine h.linearResidual_fgmresUpdate_eq_zero_of_isUnit_topSquare hres₀ hunit fun j ↦ ?_
  by_cases hj : (j : ℕ) + 1 < m
  · exact isRectUpperHessenberg_iff.mp h.2.1 (Fin.last m) j (by simpa using hj)
  · have hjeq : j = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq, hsub]

/-- **Normalized restart vector**: whenever `r₀ = A.linearResidual b x₀ ≠ 0`, setting
`v₁ = ((‖r₀‖ : 𝕜)⁻¹) • r₀` yields a unit vector `‖v₁‖ = 1` with `r₀ = (‖r₀‖ : 𝕜) • v₁`. -/
theorem norm_inv_norm_smul_linearResidual_and_eq {A : Matrix I I 𝕜}
    {b x₀ : EuclideanSpace 𝕜 I} (hr₀ : A.linearResidual b x₀ ≠ 0) :
    let r₀ := A.linearResidual b x₀
    let v₁ := ((‖r₀‖ : 𝕜)⁻¹) • r₀
    ‖v₁‖ = 1 ∧ r₀ = (‖r₀‖ : 𝕜) • v₁ := by
  dsimp only
  have hpos : 0 < ‖A.linearResidual b x₀‖ := norm_pos_iff.mpr hr₀
  have hneK : (‖A.linearResidual b x₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hneK, one_smul]

/-- **Restart initialization bridge**: if column `0` of `V` equals the unit-normalized residual
`((‖r₀‖ : 𝕜)⁻¹) • r₀` whenever `r₀ ≠ 0`, then
`b - A.toEuclideanLin x₀ = (‖A.linearResidual b x₀‖ : 𝕜) • V.toEuclideanLin (single 0 1)`. -/
theorem sub_toEuclideanLin_eq_norm_linearResidual_smul {A : Matrix I I 𝕜} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    (hcol₀ : A.linearResidual b x₀ ≠ 0 →
      V.toEuclideanLin (EuclideanSpace.single 0 1) =
        ((‖A.linearResidual b x₀‖ : 𝕜)⁻¹) • A.linearResidual b x₀) :
    b - A.toEuclideanLin x₀ =
      (‖A.linearResidual b x₀‖ : 𝕜) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
  by_cases hr₀ : A.linearResidual b x₀ = 0
  · rw [hr₀, norm_zero, RCLike.ofReal_zero, zero_smul]; exact linearResidual_def A b x₀ ▸ hr₀
  · rw [hcol₀ hr₀, ← linearResidual_def]
    exact (norm_inv_norm_smul_linearResidual_and_eq hr₀).2

/-- **Two-stage restarted FGMRES residual monotonicity**: restarting stage 2 from the stage-1
FGMRES update `x₁ = fgmresUpdate x₀ Z₁ H₁ β₁` satisfies
`‖A.linearResidual b x₂‖ ≤ ‖A.linearResidual b x₁‖ ≤ ‖A.linearResidual b x₀‖`. -/
theorem IsFlexibleArnoldi.norm_linearResidual_fgmresUpdate_two_stage
    {A : Matrix I I 𝕜} {m₁ m₂ : ℕ}
    {Z₁ : Matrix I (Fin m₁) 𝕜} {V₁ : Matrix I (Fin (m₁ + 1)) 𝕜}
    {H₁ : Matrix (Fin (m₁ + 1)) (Fin m₁) 𝕜}
    {Z₂ : Matrix I (Fin m₂) 𝕜} {V₂ : Matrix I (Fin (m₂ + 1)) 𝕜}
    {H₂ : Matrix (Fin (m₂ + 1)) (Fin m₂) 𝕜}
    (h₁ : A.IsFlexibleArnoldi Z₁ V₁ H₁) (h₂ : A.IsFlexibleArnoldi Z₂ V₂ H₂)
    {b x₀ : EuclideanSpace 𝕜 I} {β₁ β₂ : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β₁ • V₁.toEuclideanLin (EuclideanSpace.single 0 1))
    (hres₁ : b - A.toEuclideanLin (fgmresUpdate x₀ Z₁ H₁ β₁) =
      β₂ • V₂.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let x₁ := fgmresUpdate x₀ Z₁ H₁ β₁
    let x₂ := fgmresUpdate x₁ Z₂ H₂ β₂
    ‖A.linearResidual b x₂‖ ≤ ‖A.linearResidual b x₁‖ ∧
      ‖A.linearResidual b x₁‖ ≤ ‖A.linearResidual b x₀‖ :=
  ⟨h₂.norm_linearResidual_fgmresUpdate_le_initial hres₁,
    h₁.norm_linearResidual_fgmresUpdate_le_initial hres₀⟩

/-- **Multi-cycle restarted FGMRES residual monotonicity**: any sequence of iterates generated by
successive flexible Arnoldi restarts has antitone Euclidean residual norms. -/
theorem antitone_norm_linearResidual_of_fgmresUpdate_step
    {A : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜 I}
    {m : ℕ → ℕ} {Z : ∀ q, Matrix I (Fin (m q)) 𝕜}
    {V : ∀ q, Matrix I (Fin (m q + 1)) 𝕜} {H : ∀ q, Matrix (Fin (m q + 1)) (Fin (m q)) 𝕜}
    {β : ℕ → 𝕜}
    (hflex : ∀ q, A.IsFlexibleArnoldi (Z q) (V q) (H q))
    (hres : ∀ q, b - A.toEuclideanLin (x q) =
      β q • (V q).toEuclideanLin (EuclideanSpace.single 0 1))
    (hstep : ∀ q, x (q + 1) = fgmresUpdate (x q) (Z q) (H q) (β q)) :
    Antitone fun q ↦ ‖A.linearResidual b (x q)‖ :=
  antitone_nat_of_succ_le fun q ↦ by
    rw [hstep q]
    exact (hflex q).norm_linearResidual_fgmresUpdate_le_initial (hres q)

/-! ### 5. Concrete variable-preconditioned `[Nontrivial]` separation witnesses -/

/-- Concrete 2-step (`Fin 2` preconditioner family) separation witnesses in dimension `Fin 3` over
any `[RCLike 𝕜]`: exhibits a non-identity matrix `A`, genuinely varying preconditioners
`B 0 ≠ B 1` with `varPrecondBasis B V ≠ V.firstCols`, a flexible Arnoldi decomposition with nonzero
initial right-hand side `b` achieving exact residual zero via `Matrix.fgmresUpdate`, and a negative
witness failing `Matrix.IsFlexibleArnoldi`. -/
theorem exists_isFlexibleArnoldi_varPrecond_and_not_fin_two :
    (∃ (A : Matrix (Fin 3) (Fin 3) 𝕜) (B : Fin 2 → Matrix (Fin 3) (Fin 3) 𝕜)
      (V : Matrix (Fin 3) (Fin 3) 𝕜) (H : Matrix (Fin 3) (Fin 2) 𝕜)
      (b : EuclideanSpace 𝕜 (Fin 3)),
      B 0 ≠ B 1 ∧ varPrecondBasis B V ≠ V.firstCols ∧ b ≠ 0 ∧
        A.IsFlexibleArnoldi (varPrecondBasis B V) V H ∧
        b - A.toEuclideanLin 0 = (1 : 𝕜) • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        A.linearResidual b (fgmresUpdate 0 (varPrecondBasis B V) H 1) = 0) ∧
      ∃ (A : Matrix (Fin 3) (Fin 3) 𝕜) (Z : Matrix (Fin 3) (Fin 2) 𝕜)
        (V : Matrix (Fin 3) (Fin 3) 𝕜) (H : Matrix (Fin 3) (Fin 2) 𝕜),
        ¬ A.IsFlexibleArnoldi Z V H := by
  let A : Matrix (Fin 3) (Fin 3) 𝕜 :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let B0 : Matrix (Fin 3) (Fin 3) 𝕜 := 1
  let B1 : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![1, (2 : 𝕜), 1]
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) 𝕜 := fun j ↦ if j = 0 then B0 else B1
  let V : Matrix (Fin 3) (Fin 3) 𝕜 := 1
  let H : Matrix (Fin 3) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let b : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 1
  have hBne : B 0 ≠ B 1 := fun heq ↦ by
    have h11 := congr_fun (congr_fun heq 1) 1
    simp only [B, B0, B1, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
    have h12 : (1 : 𝕜) ≠ 2 := by
      intro h; exact one_ne_zero (by linear_combination -h : (1 : 𝕜) = 0)
    exact h12 h11
  have hZne : varPrecondBasis B V ≠ V.firstCols := fun heq ↦ by
    have h11 := congr_fun (congr_fun heq 1) 1
    simp only [varPrecondBasis_apply, firstCols_apply, B, B1, V, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, mulVec_diagonal, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h11
    have h11' : (1 : Matrix (Fin 3) (Fin 3) 𝕜) 1 (Fin.castSucc (1 : Fin 2)) = 1 := rfl
    rw [h11'] at h11
    simp at h11
  have hbne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [b] at h00
  have hflex : A.IsFlexibleArnoldi (varPrecondBasis B V) V H := by
    refine IsFlexibleArnoldi.of_varPrecond isUnitaryCols_one ?_ ?_
    · rw [isRectUpperHessenberg_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [H]
    · intro j; ext i
      fin_cases j <;> fin_cases i <;>
        simp [A, B, B0, B1, V, H, mulVec, dotProduct, Fin.sum_univ_three]
  have hres₀ : b - A.toEuclideanLin 0 = (1 : 𝕜) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simp [b, V]
  have hzero : A.linearResidual b (fgmresUpdate 0 (varPrecondBasis B V) H 1) = 0 := by
    refine hflex.linearResidual_fgmresUpdate_eq_zero_of_exists hres₀ ?_
    refine ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹), ?_⟩
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [H, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨A, B, V, H, b, hBne, hZne, hbne, hflex, hres₀, hzero⟩,
    ⟨1, (1 : Matrix (Fin 3) (Fin 3) 𝕜).firstCols, 1, 0, fun h ↦ ?_⟩⟩
  have h00 := congr_fun (congr_fun h.2.2 0) 0
  rw [Matrix.one_mul, Matrix.mul_zero, firstCols_apply, Matrix.zero_apply] at h00
  exact one_ne_zero ((Matrix.one_apply_eq (0 : Fin 3)).symm.trans h00)
end FGMRESEuclidean

end Matrix
