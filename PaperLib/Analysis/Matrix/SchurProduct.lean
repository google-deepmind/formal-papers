module

public import PaperLib.Analysis.Matrix.HadamardProduct

/-!
# The Schur Product Theorem, Spectral Compression, and Row-Sum Identities

For finite square matrices over a semiring $R$ or an `RCLike` scalar field $\mathbb{K}$, this
module develops:

1. **Row-sum and diagonal-multiplication identities**:
   $(A \odot B) v = \mathrm{diag}(A\,\mathrm{diag}(v)\,B^{\mathsf{T}})$ and
   $(A \odot B)\mathbf{1} = \mathrm{diag}(A B^{\mathsf{T}})$ (simplifying to
   $\mathrm{diag}(A B)$ when $B$ is symmetric), together with trace pairings
   $\mathbf{1}^{\mathsf{T}}(A \odot B)\mathbf{1} = \mathrm{tr}(A B^{\mathsf{T}})$.
2. **Spectral Kronecker factorization and diagonal compression**: if
   $A, B \in M_{n \times n}(\mathbb{K})$ are positive semidefinite, their spectral decompositions
   $A = U_A D_A U_A^*$ and $B = U_B D_B U_B^*$ yield
   $A \otimes B = (U_A \otimes U_B)(D_A \otimes D_B)(U_A \otimes U_B)^* \ge 0$, and diagonal
   selection $A \odot B = J_n^*(A \otimes B)J_n$ recovers the positive-semidefinite Schur product
   theorem.
3. **Minimal-eigenvalue diagonal shift and strict positive definiteness**: for nonempty $n$ and
   $c = \min_{i \in n} \lambda_i(A)$, $A - c I_n \ge 0$ gives
   $c\,\mathrm{diag}(B_{ii})_{i \in n} \le A \odot B$, proving that $A \odot B > 0$ whenever
   $A > 0$ and $B \ge 0$ has strictly positive diagonal entries (and whenever $A, B > 0$).
4. **Non-degenerate $2 \times 2$ witnesses**: concrete non-diagonal positive-definite matrices
   over $\mathbb{K}$ whose Hadamard product is strictly positive definite and satisfies the
   symmetric row-sum identity.

## Main declarations

- `Matrix.hadamard_mulVec_eq_diag_mul_diagonal_mul_transpose`,
  `Matrix.IsSymm.hadamard_mulVec_eq_diag_mul_diagonal_mul`,
  `Matrix.hadamard_mulVec_one_eq_diag_mul_transpose`, `Matrix.hadamard_mulVec_one_apply`,
  `Matrix.IsSymm.hadamard_mulVec_one`, `Matrix.dotProduct_one_hadamard_mulVec_one`,
  `Matrix.IsSymm.dotProduct_one_hadamard_mulVec_one`.
- `Matrix.PosSemidef.kronecker_of_spectral`,
  `Matrix.PosSemidef.hadamard_of_kronecker_compression`, `Matrix.PosDef.inf'_eigenvalues_pos`,
  `Matrix.PosSemidef.sub_minEigenvalue_smul_one`,
  `Matrix.PosSemidef.minEigenvalue_smul_diagonal_diag_le_hadamard`,
  `Matrix.PosDef.hadamard_posSemidef_of_diag_pos`,
  `Matrix.PosSemidef.hadamard_posDef_of_diag_pos_rclike`,
  `Matrix.PosDef.hadamard_of_minEigenvalue_shift`.
- `Matrix.schurWitnessLeft`, `Matrix.schurWitnessRight`, `Matrix.posDef_schurWitnessLeft`,
  `Matrix.posDef_schurWitnessRight`, `Matrix.hadamard_schurWitnessLeft_schurWitnessRight`,
  `Matrix.posDef_hadamard_witness_fin_two`.

## Source correspondence

- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis* (Cambridge University Press, 1991),
  Chapter 5, Section 5.1 (Lemma 5.1.3) and Section 5.2 (Theorem 5.2.1 and Corollary 5.2.2).

## References

* Ilya Archakov, Peter Reinhard Hansen, *Fast inversion of the generalized Fisher transformation
  of correlation matrices*, arXiv:2609.19028 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker MatrixOrder ComplexOrder

namespace Matrix

/-! ### Row-Sum and Diagonal-Multiplication Identities for the Hadamard Product -/

section HadamardMulVec

/-- Diagonal-multiplication identity for the Hadamard product over a commutative semiring:
`(A ⊙ B) *ᵥ v = (A * diagonal v * Bᵀ).diag`. -/
theorem hadamard_mulVec_eq_diag_mul_diagonal_mul_transpose {R n : Type*} [CommSemiring R]
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (v : n → R) :
    (A ⊙ B) *ᵥ v = (A * diagonal v * Bᵀ).diag := by
  ext i
  simp only [mulVec, dotProduct, hadamard_apply, diag_apply, Matrix.mul_apply, transpose_apply,
    diagonal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun j₁ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  ring

/-- Symmetric specialization of the Hadamard diagonal-multiplication identity: when `B.IsSymm`,
`(A ⊙ B) *ᵥ v = (A * diagonal v * B).diag`. -/
theorem IsSymm.hadamard_mulVec_eq_diag_mul_diagonal_mul {R n : Type*} [CommSemiring R]
    [Fintype n] [DecidableEq n] {A B : Matrix n n R} (hB : B.IsSymm) (v : n → R) :
    (A ⊙ B) *ᵥ v = (A * diagonal v * B).diag := by
  rw [hadamard_mulVec_eq_diag_mul_diagonal_mul_transpose, hB.eq]

/-- Row-sum identity for the Hadamard product over any non-associative semiring:
`(A ⊙ B) *ᵥ 1 = (A * Bᵀ).diag`. -/
theorem hadamard_mulVec_one_eq_diag_mul_transpose {R n : Type*} [NonAssocSemiring R] [Fintype n]
    (A B : Matrix n n R) :
    (A ⊙ B) *ᵥ 1 = (A * Bᵀ).diag := by
  ext i
  simp only [mulVec, dotProduct, hadamard_apply, Pi.one_apply, mul_one, diag_apply,
    Matrix.mul_apply, transpose_apply]

/-- Entrywise row-sum evaluation for the Hadamard product: `((A ⊙ B) *ᵥ 1) i = (A * Bᵀ) i i`. -/
@[simp] theorem hadamard_mulVec_one_apply {R n : Type*} [NonAssocSemiring R] [Fintype n]
    (A B : Matrix n n R) (i : n) :
    ((A ⊙ B) *ᵥ 1) i = (A * Bᵀ) i i :=
  congrFun (hadamard_mulVec_one_eq_diag_mul_transpose A B) i

/-- Symmetric row-sum identity for the Hadamard product: when `B.IsSymm`,
`(A ⊙ B) *ᵥ 1 = (A * B).diag`. -/
theorem IsSymm.hadamard_mulVec_one {R n : Type*} [NonAssocSemiring R] [Fintype n]
    {A B : Matrix n n R} (hB : B.IsSymm) :
    (A ⊙ B) *ᵥ 1 = (A * B).diag := by
  rw [hadamard_mulVec_one_eq_diag_mul_transpose, hB.eq]

/-- Total entry sum of the Hadamard product as a matrix trace:
`(1 : n → R) ⬝ᵥ ((A ⊙ B) *ᵥ 1) = (A * Bᵀ).trace`. -/
theorem dotProduct_one_hadamard_mulVec_one {R n : Type*} [NonAssocSemiring R] [Fintype n]
    (A B : Matrix n n R) :
    (1 : n → R) ⬝ᵥ ((A ⊙ B) *ᵥ 1) = (A * Bᵀ).trace := by
  rw [hadamard_mulVec_one_eq_diag_mul_transpose]
  simp [dotProduct, trace]

/-- Symmetric total entry sum of the Hadamard product: when `B.IsSymm`,
`(1 : n → R) ⬝ᵥ ((A ⊙ B) *ᵥ 1) = (A * B).trace`. -/
theorem IsSymm.dotProduct_one_hadamard_mulVec_one {R n : Type*} [NonAssocSemiring R] [Fintype n]
    {A B : Matrix n n R} (hB : B.IsSymm) :
    (1 : n → R) ⬝ᵥ ((A ⊙ B) *ᵥ 1) = (A * B).trace := by
  rw [hB.hadamard_mulVec_one]
  simp [dotProduct, trace]

end HadamardMulVec

/-! ### Spectral Kronecker Factorization and Schur Product Theorem -/

section SpectralSchur

private lemma spectral_factorization {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- Spectral proof that the Kronecker product of two positive-semidefinite matrices over
`RCLike 𝕜` is positive semidefinite: diagonalizing `A = U_A D_A U_Aᴴ` and `B = U_B D_B U_Bᴴ`
gives `A ⊗ₖ B = (U_A ⊗ₖ U_B) (D_A ⊗ₖ D_B) (U_A ⊗ₖ U_B)ᴴ` with nonnegative eigenvalues. -/
theorem PosSemidef.kronecker_of_spectral {n 𝕜 : Type*} [Finite n] [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  let UA : Matrix n n 𝕜 := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix n n 𝕜 := hB.isHermitian.eigenvectorUnitary
  let dA : n → 𝕜 := RCLike.ofReal ∘ hA.isHermitian.eigenvalues
  let dB : n → 𝕜 := RCLike.ofReal ∘ hB.isHermitian.eigenvalues
  have hAB : A ⊗ₖ B = (UA ⊗ₖ UB) * diagonal (fun p : n × n ↦ dA p.1 * dB p.2) * (UA ⊗ₖ UB)ᴴ := by
    rw [spectral_factorization hA.isHermitian, spectral_factorization hB.isHermitian]
    change (UA * diagonal dA * UAᴴ) ⊗ₖ (UB * diagonal dB * UBᴴ) =
      (UA ⊗ₖ UB) * diagonal (fun p : n × n ↦ dA p.1 * dB p.2) * (UA ⊗ₖ UB)ᴴ
    rw [mul_kronecker_mul, mul_kronecker_mul, conjTranspose_kronecker,
      diagonal_kronecker_diagonal]
  have hdiag : (diagonal (fun p : n × n ↦ dA p.1 * dB p.2)).PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun p ↦ ?_
    exact mul_nonneg (RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg p.1))
      (RCLike.ofReal_nonneg.mpr (hB.eigenvalues_nonneg p.2))
  rw [hAB]
  exact hdiag.mul_mul_conjTranspose_same (UA ⊗ₖ UB)

/-- **Schur product theorem** (positive-semidefinite case) via Kronecker spectral compression:
`A ⊙ B = (diagSelect 𝕜 n)ᴴ * (A ⊗ₖ B) * diagSelect 𝕜 n` is positive semidefinite whenever `A` and
`B` are positive semidefinite. -/
theorem PosSemidef.hadamard_of_kronecker_compression {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  rw [hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul]
  exact (hA.kronecker_of_spectral hB).conjTranspose_mul_mul_same (diagSelect 𝕜 n)

/-- On a nonempty finite index type `n`, the minimum eigenvalue of a positive-definite matrix `A`
is strictly positive. -/
theorem PosDef.inf'_eigenvalues_pos {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    0 < Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i

/-- Subtracting the minimum eigenvalue times the identity from a positive-semidefinite matrix on a
nonempty finite index type yields a positive-semidefinite matrix `A - c • 1`. -/
theorem PosSemidef.sub_minEigenvalue_smul_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (A - (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues) •
      (1 : Matrix n n 𝕜)).PosSemidef := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  let UA : Matrix n n 𝕜 := hA.isHermitian.eigenvectorUnitary
  have hUA : UA * UAᴴ = 1 := by
    simpa [UA, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hdiag_c : diagonal (fun _ : n ↦ (c : 𝕜)) = c • (1 : Matrix n n 𝕜) := by
    ext i j
    simp [diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Algebra.smul_def]
  have hsub : A - c • (1 : Matrix n n 𝕜) =
      UA * diagonal (fun i : n ↦ ((hA.isHermitian.eigenvalues i - c : ℝ) : 𝕜)) * UAᴴ := by
    have hc_conj : c • (1 : Matrix n n 𝕜) = UA * diagonal (fun _ : n ↦ (c : 𝕜)) * UAᴴ := by
      rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUA]
    conv_lhs => rw [spectral_factorization hA.isHermitian, hc_conj]
    change UA * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * UAᴴ -
      UA * diagonal (fun _ : n ↦ (c : 𝕜)) * UAᴴ = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, diagonal_apply, Function.comp_apply, RCLike.ofReal_sub]
    split_ifs <;> simp
  have hdiag :
      (diagonal (fun i : n ↦ ((hA.isHermitian.eigenvalues i - c : ℝ) : 𝕜))).PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
  rw [hsub]
  exact hdiag.mul_mul_conjTranspose_same UA

/-- Lower diagonal Loewner bound for the Hadamard product: on a nonempty finite index type `n`,
`λ_min(A) • diagonal B.diag ≤ A ⊙ B` for all positive-semidefinite `A, B`. -/
theorem PosSemidef.minEigenvalue_smul_diagonal_diag_le_hadamard {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues) • diagonal B.diag ≤
      A ⊙ B := by
  refine hB.smul_diagonal_diag_le_hadamard ?_
  rw [Matrix.le_iff]
  exact hA.sub_minEigenvalue_smul_one

private lemma hadamard_decomp_smul_one {R m : Type*} [Ring R] [DecidableEq m]
    (A B : Matrix m m R) (c : ℝ) [Module ℝ R] [IsScalarTower ℝ R R] :
    A ⊙ B = (A - c • (1 : Matrix m m R)) ⊙ B + c • diagonal B.diag := by
  ext i j
  simp only [Matrix.add_apply, hadamard_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, diagonal_apply, diag_apply]
  by_cases hij : i = j
  · subst hij
    simp [sub_mul, smul_mul_assoc]
  · simp [hij]

/-- **Sharp Schur product theorem** (positive-definite × positive-semidefinite with positive
diagonal): if `A` is positive definite and `B` is positive semidefinite with `0 < B i i` for all
`i : n`, then `A ⊙ B` is positive definite. -/
theorem PosDef.hadamard_posSemidef_of_diag_pos {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) (hdiag : ∀ i : n, 0 < B i i) :
    (A ⊙ B).PosDef := by
  have := Fintype.ofFinite n
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨hA.isHermitian.hadamard hB.isHermitian,
      fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    have hc : 0 < c := hA.inf'_eigenvalues_pos
    have hfirst : ((A - c • (1 : Matrix n n 𝕜)) ⊙ B).PosSemidef :=
      hA.posSemidef.sub_minEigenvalue_smul_one.hadamard_of_kronecker_compression hB
    have hsecond : (c • diagonal B.diag).PosDef :=
      (posDef_diagonal_iff.mpr hdiag).smul hc
    rw [hadamard_decomp_smul_one A B c]
    exact PosDef.posSemidef_add hfirst hsecond

/-- Symmetric sharp Schur product theorem: if `A` is positive semidefinite with `0 < A i i` for
all `i : n` and `B` is positive definite, then `A ⊙ B` is positive definite. -/
theorem PosSemidef.hadamard_posDef_of_diag_pos_rclike {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hdiag : ∀ i : n, 0 < A i i) (hB : B.PosDef) :
    (A ⊙ B).PosDef := by
  rw [hadamard_comm]
  exact hB.hadamard_posSemidef_of_diag_pos hA hdiag

/-- **Schur product theorem** (positive-definite case) via the minimal-eigenvalue diagonal shift:
for positive-definite `A` and `B`, `A ⊙ B` is positive definite. -/
theorem PosDef.hadamard_of_minEigenvalue_shift {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) : (A ⊙ B).PosDef :=
  hA.hadamard_posSemidef_of_diag_pos hB.posSemidef fun _ ↦ hB.diag_pos

end SpectralSchur

/-! ### Non-Degenerate $2 \times 2$ Witnesses -/

section Witnesses

/-- Non-diagonal positive-definite $2 \times 2$ witness matrix
$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ over `𝕜`. -/
def schurWitnessLeft (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]

/-- Definitional expansion of `Matrix.schurWitnessLeft`. -/
theorem schurWitnessLeft_def (𝕜 : Type*) [RCLike 𝕜] :
    schurWitnessLeft 𝕜 = Matrix.of ![![(2 : 𝕜), 1], ![1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.schurWitnessLeft`. -/
@[simp, grind =] theorem schurWitnessLeft_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    schurWitnessLeft 𝕜 i j = ![![(2 : 𝕜), 1], ![1, 2]] i j := by rfl

/-- Non-diagonal positive-definite $2 \times 2$ witness matrix
$\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ over `𝕜`. -/
def schurWitnessRight (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(2 : 𝕜), -1], ![-1, 2]]

/-- Definitional expansion of `Matrix.schurWitnessRight`. -/
theorem schurWitnessRight_def (𝕜 : Type*) [RCLike 𝕜] :
    schurWitnessRight 𝕜 = Matrix.of ![![(2 : 𝕜), -1], ![-1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.schurWitnessRight`. -/
@[simp, grind =] theorem schurWitnessRight_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    schurWitnessRight 𝕜 i j = ![![(2 : 𝕜), -1], ![-1, 2]] i j := by rfl

/-- `Matrix.schurWitnessLeft 𝕜` is strictly positive definite (`A > 0`). -/
theorem posDef_schurWitnessLeft (𝕜 : Type*) [RCLike 𝕜] :
    (schurWitnessLeft 𝕜).PosDef := by
  have hpsd : (schurWitnessLeft 𝕜).PosSemidef := by
    have hsplit : schurWitnessLeft 𝕜 = (Matrix.of (1 : Fin 2 → Fin 2 → 𝕜)) + 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [schurWitnessLeft_apply] <;> norm_num
    rw [hsplit]
    exact posSemidef_of_one.add PosSemidef.one
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [schurWitnessLeft_def, det_fin_two_of]
  norm_num

/-- `Matrix.schurWitnessRight 𝕜` is strictly positive definite (`B > 0`). -/
theorem posDef_schurWitnessRight (𝕜 : Type*) [RCLike 𝕜] :
    (schurWitnessRight 𝕜).PosDef := by
  have hpsd : (schurWitnessRight 𝕜).PosSemidef := by
    let v : Fin 2 → 𝕜 := ![1, -1]
    have hsplit : schurWitnessRight 𝕜 = vecMulVec v (star v) + 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, schurWitnessRight_apply]
      fin_cases i <;> fin_cases j <;> simp [v] <;> norm_num
    rw [hsplit]
    exact (posSemidef_vecMulVec_self_star v).add PosSemidef.one
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [schurWitnessRight_def, det_fin_two_of]
  norm_num

/-- Explicit entrywise form of `schurWitnessLeft 𝕜 ⊙ schurWitnessRight 𝕜`:
$\begin{pmatrix} 4 & -1 \\ -1 & 4 \end{pmatrix}$. -/
theorem hadamard_schurWitnessLeft_schurWitnessRight (𝕜 : Type*) [RCLike 𝕜] :
    schurWitnessLeft 𝕜 ⊙ schurWitnessRight 𝕜 = Matrix.of ![![(4 : 𝕜), -1], ![-1, 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schurWitnessLeft_apply, schurWitnessRight_apply] <;> norm_num

/-- Non-degenerate $2 \times 2$ witness on `Fin 2` over any `RCLike 𝕜`: `schurWitnessLeft 𝕜`
and `schurWitnessRight 𝕜` are non-diagonal positive-definite matrices whose Hadamard product is
strictly positive definite, non-diagonal, and satisfies the symmetric row-sum identity. -/
theorem posDef_hadamard_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    (schurWitnessLeft 𝕜).PosDef ∧
      (schurWitnessRight 𝕜).PosDef ∧
      (schurWitnessLeft 𝕜 ⊙ schurWitnessRight 𝕜).PosDef ∧
      schurWitnessLeft 𝕜 0 1 ≠ 0 ∧
      schurWitnessRight 𝕜 0 1 ≠ 0 ∧
      (schurWitnessLeft 𝕜 ⊙ schurWitnessRight 𝕜) 0 1 ≠ 0 ∧
      (schurWitnessLeft 𝕜 ⊙ schurWitnessRight 𝕜) *ᵥ 1 =
        (schurWitnessLeft 𝕜 * schurWitnessRight 𝕜).diag := by
  have hA : (schurWitnessLeft 𝕜).PosDef := posDef_schurWitnessLeft 𝕜
  have hB : (schurWitnessRight 𝕜).PosDef := posDef_schurWitnessRight 𝕜
  have hB_symm : (schurWitnessRight 𝕜).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [schurWitnessRight_apply]
  refine ⟨hA, hB, hA.hadamard_of_minEigenvalue_shift hB, ?_, ?_, ?_,
    hB_symm.hadamard_mulVec_one⟩
  · simp [schurWitnessLeft_apply]
  · simp [schurWitnessRight_apply]
  · simp [schurWitnessLeft_apply, schurWitnessRight_apply]

end Witnesses

end Matrix
