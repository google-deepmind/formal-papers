module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Complex Autonne--Takagi Factorization and Skew-Hermitian Ordered Diagonalization

This module develops the complex Autonne--Takagi factorization for complex symmetric matrices
(`Aᵀ = A`) and ordered unitary diagonalization for complex skew-Hermitian matrices (`Mᴴ = -M`).

Every nonempty complex symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` admits a unit Takagi
vector `u` and a nonnegative scalar `σ ≥ 0` satisfying `A *ᵥ u = (σ : ℂ) • star u`, obtained from
an eigendecomposition of the $2n \times 2n$ real symmetric block matrix
`Matrix.fromBlocks (A.map Complex.re) (A.map Complex.im) (A.map Complex.im) (-(A.map Complex.re))`.
Completing `u` to a unitary matrix and inducting on the dimension yields unitary congruence
diagonalization `Uᵀ * A * U = diagonal (fun i ↦ (d i : ℂ))` with `0 ≤ d i`, monotone ordering
via `Tuple.sort d`, the conjugate-transpose factorization `A = U.map star * D * Uᴴ`, uniqueness of
the monotone nonnegative singular-value diagonal, and ordered unitary diagonalization of complex
skew-Hermitian matrices `U * M * Uᴴ = diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)` with `Monotone ρ`.

## Main declarations

- `Matrix.IsSymm.exists_unit_mulVec_conj_eq_smul`: existence of a unit Takagi vector and
  nonnegative singular value for any nonempty complex symmetric `Fin n × Fin n` matrix.
- `Matrix.IsSymm.exists_unitaryGroup_transpose_mul_mul_eq_diagonal`: Autonne--Takagi unitary
  congruence diagonalization on arbitrary finite index types.
- `Matrix.IsSymm.exists_unitaryGroup_transpose_mul_mul_eq_diagonal_monotone`: ordered
  Autonne--Takagi diagonalization with `Monotone d`.
- `Matrix.isSymm_of_unitaryGroup_transpose_mul_mul_eq_diagonal`,
  `Matrix.IsSymm.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose`,
  `Matrix.IsSymm.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose_monotone`,
  `Matrix.IsSymm.exists_unitaryGroup_mul_diagonal_mul_transpose`,
  `Matrix.IsSymm.exists_unitaryGroup_mul_diagonal_mul_transpose_monotone`,
  `Matrix.isSymm_iff_exists_unitaryGroup_transpose_mul_mul_eq_diagonal`,
  `Matrix.isSymm_iff_exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose`,
  `Matrix.IsSymm.conjTranspose_mul_self_of_unitaryGroup_transpose_mul_mul_eq_diagonal`,
  `Matrix.IsSymm.eq_of_unitaryGroup_transpose_mul_mul_eq_diagonal_monotone`: factorization
  variants, `IsSymm` equivalences, relation to `Aᴴ * A`, and uniqueness of the monotone Takagi
  diagonal.
- `Matrix.exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I`,
  `Matrix.exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone`,
  `Matrix.exists_unitaryGroup_conjTranspose_mul_mul_eq_diagonal_I_monotone`,
  `Matrix.conjTranspose_eq_neg_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I`,
  `Matrix.conjTranspose_eq_neg_iff_exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I`,
  `Matrix.eq_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone`: unitary
  diagonalization of skew-Hermitian matrices with monotone purely imaginary spectrum and
  uniqueness of the ordered eigenvalues.
- `Matrix.exists_autonneTakagi_nondiag_complex_fin_two`,
  `Matrix.exists_not_isSymm_autonneTakagi_fin_two`,
  `Matrix.exists_skewHermitian_nondiag_fin_two`,
  `Matrix.exists_not_skewHermitian_diag_I_fin_two`: non-vacuity and sharpness witnesses on
  `Fin 2`.

## References

* Cailing Yao, Bingzhe Hou, *Diagonalization of skew-Hermitian dual quaternion matrices and
  $ϕ$-Hermitian dual quaternion matrices*, arXiv:2610.14692 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace Matrix

/-! ### Unit Takagi Vectors -/

section TakagiVector

/-- Every nonempty complex symmetric matrix `A` admits a unit vector `u` and a nonnegative real
scalar `σ ≥ 0` such that `A *ᵥ u = (σ : ℂ) • star u`. -/
theorem IsSymm.exists_unit_mulVec_conj_eq_smul {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (σ : ℝ) (u : Fin n → ℂ),
      0 ≤ σ ∧ star u ⬝ᵥ u = 1 ∧ A *ᵥ u = (σ : ℂ) • star u := by
  let B : Matrix (Fin n) (Fin n) ℝ := A.map Complex.re
  let C : Matrix (Fin n) (Fin n) ℝ := A.map Complex.im
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks B C C (-B)
  have hR_symm : R.IsSymm :=
    Matrix.IsSymm.fromBlocks (hA.map Complex.re) (hA.map Complex.im).eq (hA.map Complex.re).neg
  have hR : R.IsHermitian := isHermitian_iff_isSymm.mpr hR_symm
  let b0 : EuclideanSpace ℝ (Fin n ⊕ Fin n) := hR.eigenvectorBasis (Sum.inl 0)
  let w : Fin n ⊕ Fin n → ℝ := ⇑b0
  let μ : ℝ := hR.eigenvalues (Sum.inl 0)
  let x : Fin n → ℝ := w ∘ Sum.inl
  let y : Fin n → ℝ := w ∘ Sum.inr
  have hnorm_sum : (∑ i : Fin n, x i ^ 2) + (∑ i : Fin n, y i ^ 2) = 1 := by
    have hinner : ⟪b0, b0⟫_ℝ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hR.eigenvectorBasis.orthonormal.norm_eq_one (Sum.inl 0)]
      norm_num
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at hinner
    simpa [w, x, y, RCLike.inner_apply, sq] using hinner
  have hw : R *ᵥ w = μ • w := hR.mulVec_eigenvectorBasis (Sum.inl 0)
  have hRw : R *ᵥ w = Sum.elim (B *ᵥ x + C *ᵥ y) (C *ᵥ x + (-B) *ᵥ y) :=
    fromBlocks_mulVec B C C (-B) w
  have hx_eq : ∀ i, (B *ᵥ x + C *ᵥ y) i = μ * x i := fun i ↦ by
    have hi := congrFun (hRw.symm.trans hw) (Sum.inl i)
    simpa [x] using hi
  have hy_eq : ∀ i, (C *ᵥ x + (-B) *ᵥ y) i = μ * y i := fun i ↦ by
    have hi := congrFun (hRw.symm.trans hw) (Sum.inr i)
    simpa [y] using hi
  let v : Fin n → ℂ := fun i ↦ ⟨x i, y i⟩
  let u0 : Fin n → ℂ := star v
  have hu0_norm : star u0 ⬝ᵥ u0 = 1 := by
    have hv_mul_star (i : Fin n) : v i * star (v i) = ((x i ^ 2 + y i ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, v] <;>
        ring
    have hsum_norm : star u0 ⬝ᵥ u0 = ∑ i : Fin n, v i * star (v i) := by
      simp only [u0, dotProduct, Pi.star_apply, star_star]
    rw [hsum_norm]
    simp_rw [hv_mul_star, Complex.ofReal_add, Finset.sum_add_distrib, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_add, hnorm_sum, Complex.ofReal_one]
  have hu0_mul : A *ᵥ u0 = (μ : ℂ) • star u0 := by
    have hsu (i : Fin n) : star (u0 i) = v i := by simp [u0]
    have hre_i (i j : Fin n) : (A i j * u0 j).re = (A i j).re * x j + (A i j).im * y j := by
      simp only [u0, Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, v]
      ring
    have him_i (i j : Fin n) : (A i j * u0 j).im = (A i j).im * x j - (A i j).re * y j := by
      simp only [u0, Pi.star_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, v]
      ring
    funext i
    apply Complex.ext
    · have hre := hx_eq i
      simp only [Pi.add_apply, mulVec, dotProduct, B, C, map_apply] at hre
      simp only [mulVec, dotProduct, Complex.re_sum, hre_i, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, hsu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, v]
      rw [Finset.sum_add_distrib, hre]
    · have him := hy_eq i
      rw [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, mulVec, mulVec, dotProduct,
        dotProduct] at him
      simp only [B, C, map_apply] at him
      simp only [mulVec, dotProduct, Complex.im_sum, him_i, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, hsu, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, v]
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, him]
  by_cases hμ : 0 ≤ μ
  · exact ⟨μ, u0, hμ, hu0_norm, hu0_mul⟩
  · refine ⟨-μ, (-Complex.I) • u0, by linarith, ?_, ?_⟩
    · calc
        star ((-Complex.I) • u0) ⬝ᵥ ((-Complex.I) • u0)
          = ∑ i : Fin n, Complex.I * star (u0 i) * (-Complex.I * u0 i) := by
            simp [dotProduct]
        _ = (Complex.I * -Complex.I) * ∑ i : Fin n, star (u0 i) * u0 i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 * (star u0 ⬝ᵥ u0) := by
            rw [mul_neg, Complex.I_mul_I, neg_neg]
            rfl
        _ = 1 := by rw [one_mul, hu0_norm]
    · funext i
      have hmul : (A *ᵥ ((-Complex.I) • u0)) i = (-Complex.I) * (A *ᵥ u0) i := by
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hmul, hu0_mul]
      have hI : star (-Complex.I) = Complex.I := by simp
      simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', hI, Complex.ofReal_neg]
      ring

end TakagiVector

/-! ### Autonne--Takagi Factorization -/

section AutonneTakagi

private def liftFirstOne {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp]
private lemma liftFirstOne_zero_zero {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    liftFirstOne U 0 0 = 1 := rfl

@[simp]
private lemma liftFirstOne_zero_succ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    liftFirstOne U 0 j.succ = 0 := rfl

@[simp]
private lemma liftFirstOne_succ_zero {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    liftFirstOne U i.succ 0 = 0 := rfl

@[simp]
private lemma liftFirstOne_succ_succ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    liftFirstOne U i.succ j.succ = U i j := rfl

private lemma liftFirstOne_star {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    star (liftFirstOne U) = liftFirstOne (star U) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftFirstOne_transpose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    (liftFirstOne U)ᵀ = liftFirstOne Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftFirstOne_mul {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) :
    liftFirstOne U * liftFirstOne V = liftFirstOne (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftFirstOne_one {d : ℕ} :
    liftFirstOne (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftFirstOne_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    liftFirstOne U ∈ unitaryGroup (Fin (d + 1)) ℂ := by
  rw [mem_unitaryGroup_iff', liftFirstOne_star, liftFirstOne_mul,
    mem_unitaryGroup_iff'.mp hU, liftFirstOne_one]

private lemma liftFirstOne_transpose_mul_mul_liftFirstOne {d : ℕ}
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (h0 : ∀ j : Fin d, B 0 j.succ = 0) (h1 : ∀ i : Fin d, B i.succ 0 = 0) :
    (liftFirstOne U)ᵀ * B * liftFirstOne U =
      of fun i j ↦
        Fin.cases (Fin.cases (B 0 0) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (Uᵀ * B.submatrix Fin.succ Fin.succ * U) i' j') j)
          i := by
  rw [liftFirstOne_transpose]
  have hL0 (k : Fin (d + 1)) : (liftFirstOne Uᵀ * B) 0 k = B 0 k := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp
  have hLs (i' : Fin d) (k : Fin (d + 1)) :
      (liftFirstOne Uᵀ * B) i'.succ k = ∑ l' : Fin d, Uᵀ i' l' * B l'.succ k := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [hL0]
  · simp [hL0, h0]
  · simp [hLs, h1]
  · simp [hLs, Matrix.mul_apply]

private lemma autonneTakagi_fin :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), A.IsSymm →
      ∃ (U : unitaryGroup (Fin d) ℂ) (δ : Fin d → ℝ),
        (∀ i, 0 ≤ δ i) ∧
          (U : Matrix (Fin d) (Fin d) ℂ)ᵀ * A * (U : Matrix (Fin d) (Fin d) ℂ) =
            diagonal (fun i ↦ (δ i : ℂ)) := by
  intro d
  induction d with
  | zero =>
    intro _ _
    refine ⟨1, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ d ih =>
    intro A hA
    have : NeZero (d + 1) := ⟨Nat.succ_ne_zero d⟩
    obtain ⟨σ, u, hσ, hu_norm, hu_mul⟩ := hA.exists_unit_mulVec_conj_eq_smul
    let u0 : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 u
    have hu0_inner : ⟪u0, u0⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hu_norm
    have horth : Orthonormal ℂ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u0) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simpa using hu0_inner
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb0 : b 0 = u0 := hb 0 (Set.mem_singleton 0)
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis.toMatrix b.toBasis
    have hQ : Q ∈ unitaryGroup (Fin (d + 1)) ℂ :=
      (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
    have hQ_apply (j k) : Q j k = (b k).ofLp j := by simp [Q, Module.Basis.toMatrix_apply]
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Qᵀ * A * Q
    have hB_symm : B.IsSymm := by
      dsimp only [B]
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
    have hAQ_col0 (j : Fin (d + 1)) : (A * Q) j 0 = (σ : ℂ) * star (u j) := by
      rw [Matrix.mul_apply]
      have hvec : (∑ k : Fin (d + 1), A j k * Q k 0) = (A *ᵥ u) j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hQ_apply, hb0]
      simpa only [Pi.smul_apply, Pi.star_apply, smul_eq_mul] using hvec.trans (congrFun hu_mul j)
    have hB_col0 (i : Fin (d + 1)) : B i 0 = (σ : ℂ) * ⟪b 0, b i⟫_ℂ := by
      rw [show B = Qᵀ * (A * Q) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [transpose_apply, hAQ_col0 k, hQ_apply, hb0]
      change (b i).ofLp k * ((σ : ℂ) * star (u k)) = (σ : ℂ) * ((b i).ofLp k * star (u k))
      ring
    have hB_00 : B 0 0 = (σ : ℂ) := by
      have h00 : ⟪b 0, b 0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one 0]
        norm_num
      rw [hB_col0 0, h00, mul_one]
    have hB_s0 (i : Fin d) : B i.succ 0 = 0 := by
      have h0i : ⟪b 0, b i.succ⟫_ℂ = 0 := b.orthonormal.2 (Fin.succ_ne_zero i).symm
      rw [hB_col0 i.succ, h0i, mul_zero]
    have hB_0s (j : Fin d) : B 0 j.succ = 0 :=
      (hB_symm.apply j.succ 0).trans (hB_s0 j)
    let A1 : Matrix (Fin d) (Fin d) ℂ := B.submatrix Fin.succ Fin.succ
    obtain ⟨U1, d1, hd1_nonneg, hU1_diag⟩ := ih A1 (hB_symm.submatrix Fin.succ)
    let Uext : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      liftFirstOne (U1 : Matrix (Fin d) (Fin d) ℂ)
    let U : unitaryGroup (Fin (d + 1)) ℂ :=
      ⟨Q, hQ⟩ * ⟨Uext, liftFirstOne_mem_unitaryGroup U1.property⟩
    refine ⟨U, Fin.cases σ d1, fun i ↦ Fin.cases hσ hd1_nonneg i, ?_⟩
    have hconj : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)ᵀ * A *
        (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) = Uextᵀ * B * Uext := by
      change (Q * Uext)ᵀ * A * (Q * Uext) = Uextᵀ * (Qᵀ * A * Q) * Uext
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hconj, liftFirstOne_transpose_mul_mul_liftFirstOne B _ hB_0s hB_s0, hB_00, hU1_diag]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [diagonal_apply, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma transpose_permMatrix_mul_mul_permMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (τ : Equiv.Perm ι) (M : Matrix ι ι R) :
    ((τ⁻¹).permMatrix R)ᵀ * M * ((τ⁻¹).permMatrix R) = M.submatrix τ τ := by
  rw [transpose_permMatrix, inv_inv, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

private lemma permMatrix_mul_mul_conjTranspose_permMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] (τ : Equiv.Perm ι) (M : Matrix ι ι R) :
    τ.permMatrix R * M * (τ.permMatrix R)ᴴ = M.submatrix τ τ := by
  rw [conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

private lemma permMatrix_mem_unitary {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [StarRing R] (τ : Equiv.Perm ι) :
    τ.permMatrix R ∈ unitaryGroup ι R := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

private lemma unitaryGroup_map_star_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ).map star * (U : Matrix n n ℂ)ᵀ = 1 := by
  have h1 : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  have h2 := congrArg Matrix.transpose h1
  rw [transpose_mul, transpose_one, conjTranspose_transpose] at h2
  exact h2

private lemma unitaryGroup_transpose_mul_map_star {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᵀ * (U : Matrix n n ℂ).map star = 1 := by
  have h1 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property
  have h2 := congrArg Matrix.transpose h1
  rw [transpose_mul, transpose_one, conjTranspose_transpose] at h2
  exact h2

private lemma transpose_map_star_eq_conjTranspose {n : Type*} (U : Matrix n n ℂ) :
    (U.map star)ᵀ = Uᴴ := by
  ext i j
  rfl

private lemma eq_conj_mul_diagonal_mul_conjTranspose_of_transpose {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} {U : unitaryGroup n ℂ} {d : n → ℂ}
    (h : (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = diagonal d) :
    A = (U : Matrix n n ℂ).map star * diagonal d * (U : Matrix n n ℂ)ᴴ := by
  have hU_mul : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  calc
    A = ((U : Matrix n n ℂ).map star * (U : Matrix n n ℂ)ᵀ) * A *
          ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) := by
        rw [unitaryGroup_map_star_mul_transpose, hU_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix n n ℂ).map star * ((U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ).map star * diagonal d * (U : Matrix n n ℂ)ᴴ := by rw [h]

private lemma eq_of_charpoly_diagonal_eq_of_monotone {n : ℕ} {r₁ r₂ : Fin n → ℝ}
    (hr₁ : Monotone r₁) (hr₂ : Monotone r₂)
    (hchar : (diagonal (fun i ↦ (r₁ i : ℂ))).charpoly =
      (diagonal (fun i ↦ (r₂ i : ℂ))).charpoly) :
    r₁ = r₂ := by
  have hroots :
      (diagonal (fun i ↦ (r₁ i : ℂ))).charpoly.roots =
        (diagonal (fun i ↦ (r₂ i : ℂ))).charpoly.roots := congrArg Polynomial.roots hchar
  have hdiag_roots (r : Fin n → ℝ) :
      (diagonal (fun i ↦ (r i : ℂ))).charpoly.roots =
        Finset.univ.val.map fun i ↦ (r i : ℂ) := by
    rw [charpoly_diagonal]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i : ℂ))) =
        ((Finset.univ.val.map fun i : Fin n ↦ (r i : ℂ)).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hdiag_roots r₁, hdiag_roots r₂] at hroots
  have hre : Multiset.map r₁ Finset.univ.val = Multiset.map r₂ Finset.univ.val := by
    have hmap := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hmap
  have hperm : List.Perm (List.ofFn r₁) (List.ofFn r₂) := by
    rw [← Multiset.coe_eq_coe]
    simpa [Fin.univ_val_map, List.map_ofFn, Function.comp_def] using hre
  exact List.ofFn_inj.mp
    (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      hr₁.sortedLE_ofFn.pairwise hr₂.sortedLE_ofFn.pairwise)

/-- **Complex Autonne--Takagi factorization**: every complex symmetric square matrix `A` (`Aᵀ = A`)
on a finite index type admits a unitary matrix `U` and nonnegative real scalars `d : n → ℝ` such
that `Uᵀ * A * U = diagonal (fun i ↦ (d i : ℂ))`. -/
theorem IsSymm.exists_unitaryGroup_transpose_mul_mul_eq_diagonal {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup n ℂ) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧
        (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = diagonal (fun i ↦ (d i : ℂ)) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Afin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e A
  obtain ⟨Ufin, dfin, hdfin, hdiag⟩ := autonneTakagi_fin (Fintype.card n) Afin (hA.reindex e)
  let Umat : Matrix n n ℂ :=
    (Ufin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ).submatrix e e
  have hU : Umat ∈ unitaryGroup n ℂ := submatrix_equiv_mem_unitary.mpr Ufin.property
  refine ⟨⟨Umat, hU⟩, dfin ∘ e, fun i ↦ hdfin (e i), ?_⟩
  have hA_eq : A = Afin.submatrix e e := by
    ext i j
    simp [Afin]
  have hconj : Umatᵀ * A * Umat =
      ((Ufin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)ᵀ * Afin *
        (Ufin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)).submatrix e e := by
    conv_lhs => rw [hA_eq]
    rw [transpose_submatrix, submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e]
  rw [hconj, hdiag]
  ext i j
  simp [diagonal_apply, e.injective.eq_iff]

/-- **Ordered complex Autonne--Takagi factorization**: every complex symmetric matrix
`A : Matrix (Fin n) (Fin n) ℂ` admits a unitary matrix `U` and monotone nonnegative real scalars
`d : Fin n → ℝ` such that `Uᵀ * A * U = diagonal (fun i ↦ (d i : ℂ))`. -/
theorem IsSymm.exists_unitaryGroup_transpose_mul_mul_eq_diagonal_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
      Monotone d ∧ (∀ i, 0 ≤ d i) ∧
        (U : Matrix (Fin n) (Fin n) ℂ)ᵀ * A * (U : Matrix (Fin n) (Fin n) ℂ) =
          diagonal (fun i ↦ (d i : ℂ)) := by
  obtain ⟨U, d, hd_nonneg, hdiag⟩ := hA.exists_unitaryGroup_transpose_mul_mul_eq_diagonal
  let τ : Equiv.Perm (Fin n) := Tuple.sort d
  let P : unitaryGroup (Fin n) ℂ := ⟨(τ⁻¹).permMatrix ℂ, permMatrix_mem_unitary τ⁻¹⟩
  refine ⟨U * P, d ∘ τ, Tuple.monotone_sort d, fun i ↦ hd_nonneg (τ i), ?_⟩
  calc
    ((U * P : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ * A *
        ((U * P : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      = (P : Matrix (Fin n) (Fin n) ℂ)ᵀ * ((U : Matrix (Fin n) (Fin n) ℂ)ᵀ * A *
          (U : Matrix (Fin n) (Fin n) ℂ)) * (P : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [UnitaryGroup.mul_val, transpose_mul, Matrix.mul_assoc]
    _ = ((τ⁻¹).permMatrix ℂ)ᵀ * diagonal (fun i ↦ (d i : ℂ)) * ((τ⁻¹).permMatrix ℂ) := by
          rw [hdiag]
    _ = (diagonal (fun i ↦ (d i : ℂ))).submatrix τ τ :=
          transpose_permMatrix_mul_mul_permMatrix τ _
    _ = diagonal (fun i ↦ (d (τ i) : ℂ)) := by
          ext i j; simp [diagonal_apply, τ.injective.eq_iff]

/-- If a complex square matrix satisfies `Uᵀ * A * U = diagonal d` for some unitary `U`, then
`A` is complex symmetric (`A.IsSymm`). -/
theorem isSymm_of_unitaryGroup_transpose_mul_mul_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {U : unitaryGroup n ℂ} {d : n → ℂ}
    (h : (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = diagonal d) :
    A.IsSymm := by
  have hA := eq_conj_mul_diagonal_mul_conjTranspose_of_transpose h
  rw [hA, IsSymm, transpose_mul, transpose_mul, conjTranspose_transpose, diagonal_transpose,
    ← Matrix.mul_assoc, transpose_map_star_eq_conjTranspose]

/-- **Complex Autonne--Takagi factorization (factorized form)**: every complex symmetric matrix `A`
equals `U.map star * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ` for some unitary `U` and nonnegative real
scalars `d`. -/
theorem IsSymm.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup n ℂ) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧
        A = (U : Matrix n n ℂ).map star * diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  obtain ⟨U, d, hd_nonneg, hdiag⟩ := hA.exists_unitaryGroup_transpose_mul_mul_eq_diagonal
  exact ⟨U, d, hd_nonneg, eq_conj_mul_diagonal_mul_conjTranspose_of_transpose hdiag⟩

/-- **Ordered complex Autonne--Takagi factorization (factorized form)**: every complex symmetric
matrix `A : Matrix (Fin n) (Fin n) ℂ` equals `U.map star * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ`
for some unitary `U` and monotone nonnegative `d`. -/
theorem IsSymm.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
      Monotone d ∧ (∀ i, 0 ≤ d i) ∧
        A = (U : Matrix (Fin n) (Fin n) ℂ).map star * diagonal (fun i ↦ (d i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  obtain ⟨U, d, hd_mono, hd_nonneg, hdiag⟩ :=
    hA.exists_unitaryGroup_transpose_mul_mul_eq_diagonal_monotone
  exact ⟨U, d, hd_mono, hd_nonneg, eq_conj_mul_diagonal_mul_conjTranspose_of_transpose hdiag⟩

/-- **Complex Autonne--Takagi factorization (`V * D * Vᵀ` form)**: every complex symmetric matrix
`A` equals `V * diagonal (fun i ↦ (d i : ℂ)) * Vᵀ` for some unitary `V` and nonnegative real
scalars `d`. -/
theorem IsSymm.exists_unitaryGroup_mul_diagonal_mul_transpose {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsSymm) :
    ∃ (V : unitaryGroup n ℂ) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧
        A = (V : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix n n ℂ)ᵀ := by
  obtain ⟨U, d, hd_nonneg, hfac⟩ :=
    hA.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose
  refine ⟨UnitaryGroup.map_star U, d, hd_nonneg, ?_⟩
  change A = (U : Matrix n n ℂ).map star * diagonal (fun i ↦ (d i : ℂ)) *
    ((U : Matrix n n ℂ).map star)ᵀ
  rwa [transpose_map_star_eq_conjTranspose]

/-- **Ordered complex Autonne--Takagi factorization (`V * D * Vᵀ` form)**: every complex symmetric
`Fin n × Fin n` matrix `A` equals `V * diagonal (fun i ↦ (d i : ℂ)) * Vᵀ` for some unitary `V`
and monotone nonnegative `d`. -/
theorem IsSymm.exists_unitaryGroup_mul_diagonal_mul_transpose_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
      Monotone d ∧ (∀ i, 0 ≤ d i) ∧
        A = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  obtain ⟨U, d, hd_mono, hd_nonneg, hfac⟩ :=
    hA.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose_monotone
  refine ⟨UnitaryGroup.map_star U, d, hd_mono, hd_nonneg, ?_⟩
  change A = (U : Matrix (Fin n) (Fin n) ℂ).map star * diagonal (fun i ↦ (d i : ℂ)) *
    ((U : Matrix (Fin n) (Fin n) ℂ).map star)ᵀ
  rwa [transpose_map_star_eq_conjTranspose]

/-- A complex square matrix is symmetric if and only if it admits a unitary congruence
diagonalization `Uᵀ * A * U = diagonal (fun i ↦ (d i : ℂ))` with `0 ≤ d i`. -/
theorem isSymm_iff_exists_unitaryGroup_transpose_mul_mul_eq_diagonal {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    A.IsSymm ↔
      ∃ (U : unitaryGroup n ℂ) (d : n → ℝ),
        (∀ i, 0 ≤ d i) ∧
          (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = diagonal (fun i ↦ (d i : ℂ)) :=
  ⟨fun hA ↦ hA.exists_unitaryGroup_transpose_mul_mul_eq_diagonal,
    fun ⟨_, _, _, hdiag⟩ ↦ isSymm_of_unitaryGroup_transpose_mul_mul_eq_diagonal hdiag⟩

/-- A complex square matrix is symmetric if and only if it admits an Autonne--Takagi factorization
`A = U.map star * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ` with `0 ≤ d i`. -/
theorem isSymm_iff_exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    A.IsSymm ↔
      ∃ (U : unitaryGroup n ℂ) (d : n → ℝ),
        (∀ i, 0 ≤ d i) ∧
          A = (U : Matrix n n ℂ).map star * diagonal (fun i ↦ (d i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ := by
  constructor
  · exact fun hA ↦ hA.exists_unitaryGroup_conj_mul_diagonal_mul_conjTranspose
  · rintro ⟨U, d, _, hA⟩
    rw [hA, IsSymm, transpose_mul, transpose_mul, conjTranspose_transpose, diagonal_transpose,
      ← Matrix.mul_assoc, transpose_map_star_eq_conjTranspose]

/-- Any Autonne--Takagi congruence diagonalizer `Uᵀ * A * U = diagonal (fun i ↦ (d i : ℂ))`
simultaneously diagonalizes the Hermitian Gram matrix `Aᴴ * A` to `diagonal (d ^ 2)`. -/
theorem IsSymm.conjTranspose_mul_self_of_unitaryGroup_transpose_mul_mul_eq_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {U : unitaryGroup n ℂ} {d : n → ℝ}
    (hdiag : (U : Matrix n n ℂ)ᵀ * A * (U : Matrix n n ℂ) = diagonal (fun i ↦ (d i : ℂ))) :
    (U : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (U : Matrix n n ℂ) =
      diagonal (fun i ↦ ((d i ^ 2 : ℝ) : ℂ)) := by
  have hA := eq_conj_mul_diagonal_mul_conjTranspose_of_transpose hdiag
  let D : Matrix n n ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hD_conj : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hUmap : ((U : Matrix n n ℂ).map star)ᴴ = (U : Matrix n n ℂ)ᵀ := by
    ext i j
    simp
  have hA_conj : Aᴴ = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᵀ := by
    conv_lhs => rw [hA]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD_conj, hUmap,
      Matrix.mul_assoc]
  have hU_star_mul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  calc
    (U : Matrix n n ℂ)ᴴ * (Aᴴ * A) * (U : Matrix n n ℂ)
      = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * D *
          ((U : Matrix n n ℂ)ᵀ * (U : Matrix n n ℂ).map star) * D *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by
          rw [hA_conj, hA]
          simp only [D, Matrix.mul_assoc]
    _ = D * D := by
          rw [hU_star_mul, unitaryGroup_transpose_mul_map_star, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_one]
    _ = diagonal (fun i ↦ ((d i ^ 2 : ℝ) : ℂ)) := by
          rw [diagonal_mul_diagonal]
          ext i j
          simp [sq]

/-- Uniqueness of the monotone nonnegative Autonne--Takagi singular values: any two ordered
unitary congruences of `A` to nonnegative real diagonals yield the same diagonal tuple `d`. -/
theorem IsSymm.eq_of_unitaryGroup_transpose_mul_mul_eq_diagonal_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {U₁ U₂ : unitaryGroup (Fin n) ℂ} {d₁ d₂ : Fin n → ℝ}
    (hd₁_mono : Monotone d₁) (hd₂_mono : Monotone d₂)
    (hd₁_nonneg : ∀ i, 0 ≤ d₁ i) (hd₂_nonneg : ∀ i, 0 ≤ d₂ i)
    (h₁ : (U₁ : Matrix (Fin n) (Fin n) ℂ)ᵀ * A * (U₁ : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (fun i ↦ (d₁ i : ℂ)))
    (h₂ : (U₂ : Matrix (Fin n) (Fin n) ℂ)ᵀ * A * (U₂ : Matrix (Fin n) (Fin n) ℂ) =
      diagonal (fun i ↦ (d₂ i : ℂ))) :
    d₁ = d₂ := by
  have hg₁ := IsSymm.conjTranspose_mul_self_of_unitaryGroup_transpose_mul_mul_eq_diagonal h₁
  have hg₂ := IsSymm.conjTranspose_mul_self_of_unitaryGroup_transpose_mul_mul_eq_diagonal h₂
  have hchar_eq (U : unitaryGroup (Fin n) ℂ) :
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Aᴴ * A) * (U : Matrix (Fin n) (Fin n) ℂ)).charpoly =
        (Aᴴ * A).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hUU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
    rw [hUU, Matrix.one_mul]
  have hchar : (diagonal (fun i ↦ ((d₁ i ^ 2 : ℝ) : ℂ))).charpoly =
      (diagonal (fun i ↦ ((d₂ i ^ 2 : ℝ) : ℂ))).charpoly := by
    rw [← hg₁, ← hg₂, hchar_eq U₁, hchar_eq U₂]
  have hsq : (fun i ↦ d₁ i ^ 2) = (fun i ↦ d₂ i ^ 2) :=
    eq_of_charpoly_diagonal_eq_of_monotone
      (fun i j hij ↦ (sq_le_sq₀ (hd₁_nonneg i) (hd₁_nonneg j)).mpr (hd₁_mono hij))
      (fun i j hij ↦ (sq_le_sq₀ (hd₂_nonneg i) (hd₂_nonneg j)).mpr (hd₂_mono hij))
      hchar
  funext i
  have hi : d₁ i ^ 2 = d₂ i ^ 2 := congrFun hsq i
  nlinarith [hd₁_nonneg i, hd₂_nonneg i]

end AutonneTakagi

/-! ### Skew-Hermitian Ordered Unitary Diagonalization -/

section SkewHermitianDiagonalization

/-- Every complex skew-Hermitian square matrix `M` (`Mᴴ = -M`) on a finite index type is unitarily
diagonalizable with purely imaginary diagonal entries `(ρ i : ℂ) * Complex.I`. -/
theorem exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : Mᴴ = -M) :
    ∃ (U : unitaryGroup n ℂ) (ρ : n → ℝ),
      (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ =
        diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
  let H : Matrix n n ℂ := (-Complex.I) • M
  have hH : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hM]
    have hI : star (-Complex.I) = Complex.I := by simp
    rw [hI, smul_neg, ← neg_smul]
  let V : unitaryGroup n ℂ := hH.eigenvectorUnitary
  have hV_diag :
      (V : Matrix n n ℂ)ᴴ * H * (V : Matrix n n ℂ) =
        diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
      Function.comp_def] using hH.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨V⁻¹, hH.eigenvalues, ?_⟩
  have hM_eq : M = Complex.I • H := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  calc
    ((V⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) * M *
        ((V⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ
      = (V : Matrix n n ℂ)ᴴ * (Complex.I • H) * (V : Matrix n n ℂ) := by
          simp [UnitaryGroup.inv_val, star_eq_conjTranspose, hM_eq]
    _ = Complex.I • ((V : Matrix n n ℂ)ᴴ * H * (V : Matrix n n ℂ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = diagonal (fun i ↦ (hH.eigenvalues i : ℂ) * Complex.I) := by
          rw [hV_diag, ← diagonal_smul]
          congr 1
          funext i
          simp [smul_eq_mul, mul_comm]

/-- **Ordered skew-Hermitian unitary diagonalization**: every complex skew-Hermitian matrix
`M : Matrix (Fin n) (Fin n) ℂ` (`Mᴴ = -M`) admits a unitary matrix `U` and a monotone real tuple
`ρ : Fin n → ℝ` such that `U * M * Uᴴ = diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)`. -/
theorem exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ = -M) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (ρ : Fin n → ℝ),
      Monotone ρ ∧
        (U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ =
          diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
  obtain ⟨V, μ, hdiag⟩ := exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I hM
  let τ : Equiv.Perm (Fin n) := Tuple.sort μ
  let P : unitaryGroup (Fin n) ℂ := ⟨τ.permMatrix ℂ, permMatrix_mem_unitary τ⟩
  refine ⟨P * V, μ ∘ τ, Tuple.monotone_sort μ, ?_⟩
  calc
    ((P * V : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M *
        ((P * V : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ
      = (P : Matrix (Fin n) (Fin n) ℂ) * ((V : Matrix (Fin n) (Fin n) ℂ) * M *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) * (P : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          simp only [UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]
    _ = τ.permMatrix ℂ * diagonal (fun i ↦ (μ i : ℂ) * Complex.I) * (τ.permMatrix ℂ)ᴴ := by
          rw [hdiag]
    _ = (diagonal (fun i ↦ (μ i : ℂ) * Complex.I)).submatrix τ τ :=
          permMatrix_mul_mul_conjTranspose_permMatrix τ _
    _ = diagonal (fun i ↦ (μ (τ i) : ℂ) * Complex.I) := by
          ext i j; simp [diagonal_apply, τ.injective.eq_iff]

/-- Conjugating on the left by `Uᴴ` and on the right by `U`: every complex skew-Hermitian
`Fin n × Fin n` matrix admits a unitary `U` and monotone `ρ` with
`Uᴴ * M * U = diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)`. -/
theorem exists_unitaryGroup_conjTranspose_mul_mul_eq_diagonal_I_monotone {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ = -M) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (ρ : Fin n → ℝ),
      Monotone ρ ∧
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (U : Matrix (Fin n) (Fin n) ℂ) =
          diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
  obtain ⟨V, ρ, hmono, hdiag⟩ :=
    exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone hM
  refine ⟨V⁻¹, ρ, hmono, ?_⟩
  simpa [UnitaryGroup.inv_val, star_eq_conjTranspose] using hdiag

/-- Any matrix unitarily diagonalizable to `diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)` with real
`ρ` is skew-Hermitian (`Mᴴ = -M`). -/
theorem conjTranspose_eq_neg_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {U : unitaryGroup n ℂ} {ρ : n → ℝ}
    (h : (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ =
      diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)) :
    Mᴴ = -M := by
  have hU2 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hM : M = (U : Matrix n n ℂ)ᴴ * diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) *
      (U : Matrix n n ℂ) := by
    calc
      M = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * M *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by
          rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ) *
            (U : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ)ᴴ * diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) *
            (U : Matrix n n ℂ) := by
          rw [h]
  have hD_conj : (diagonal (fun i ↦ (ρ i : ℂ) * Complex.I))ᴴ =
      -diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
    rw [diagonal_conjTranspose]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  conv_lhs => rw [hM]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD_conj, Matrix.neg_mul,
    Matrix.mul_neg]
  simp only [← Matrix.mul_assoc, ← hM]

/-- A complex square matrix is skew-Hermitian (`Mᴴ = -M`) if and only if it is unitarily
diagonalizable with purely imaginary diagonal entries `(ρ i : ℂ) * Complex.I`. -/
theorem conjTranspose_eq_neg_iff_exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    Mᴴ = -M ↔
      ∃ (U : unitaryGroup n ℂ) (ρ : n → ℝ),
        (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ =
          diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) :=
  ⟨fun hM ↦ exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I hM,
    fun ⟨_, _, h⟩ ↦ conjTranspose_eq_neg_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I h⟩

/-- Uniqueness of the monotone imaginary spectrum for skew-Hermitian matrices: any two ordered
unitary diagonalizations of `M` to `diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)` produce the same
real tuple `ρ`. -/
theorem eq_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {U₁ U₂ : unitaryGroup (Fin n) ℂ} {ρ₁ ρ₂ : Fin n → ℝ}
    (hρ₁ : Monotone ρ₁) (hρ₂ : Monotone ρ₂)
    (h₁ : (U₁ : Matrix (Fin n) (Fin n) ℂ) * M * (U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      diagonal (fun i ↦ (ρ₁ i : ℂ) * Complex.I))
    (h₂ : (U₂ : Matrix (Fin n) (Fin n) ℂ) * M * (U₂ : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      diagonal (fun i ↦ (ρ₂ i : ℂ) * Complex.I)) :
    ρ₁ = ρ₂ := by
  have hdiag (U : unitaryGroup (Fin n) ℂ) (ρ : Fin n → ℝ)
      (h : (U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)) :
      ((U : Matrix (Fin n) (Fin n) ℂ) * ((-Complex.I) • M) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).charpoly =
        (diagonal (fun i ↦ (ρ i : ℂ))).charpoly := by
    have hsmul : (U : Matrix (Fin n) (Fin n) ℂ) * ((-Complex.I) • M) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = diagonal (fun i ↦ (ρ i : ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, h, ← diagonal_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        (-Complex.I) * ((ρ i : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (ρ i : ℂ) := by ring
        _ = (ρ i : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsmul]
  have hchar_eq (U : unitaryGroup (Fin n) ℂ) :
      ((U : Matrix (Fin n) (Fin n) ℂ) * ((-Complex.I) • M) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).charpoly = ((-Complex.I) • M).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hUU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    rw [hUU, Matrix.one_mul]
  have hchar : (diagonal (fun i ↦ (ρ₁ i : ℂ))).charpoly =
      (diagonal (fun i ↦ (ρ₂ i : ℂ))).charpoly := by
    rw [← hdiag U₁ ρ₁ h₁, ← hdiag U₂ ρ₂ h₂, hchar_eq U₁, hchar_eq U₂]
  exact eq_of_charpoly_diagonal_eq_of_monotone hρ₁ hρ₂ hchar

end SkewHermitianDiagonalization

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def witnessUnitaryFinTwoMat : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 5 else 4 / 5)
    else (if j = 0 then 4 * Complex.I / 5 else -3 * Complex.I / 5)

private lemma witnessUnitaryFinTwoMat_mem :
    witnessUnitaryFinTwoMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [witnessUnitaryFinTwoMat, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; norm_num)

/-- Concrete non-vacuity witness on `Fin 2`: there exists a non-diagonal, non-Hermitian complex
symmetric matrix admitting an explicit ordered Autonne--Takagi factorization with strictly
positive distinct singular values. -/
theorem exists_autonneTakagi_nondiag_complex_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (U : unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℝ),
      A.IsSymm ∧ ¬ A.IsDiag ∧ ¬ A.IsHermitian ∧ Monotone d ∧ d 0 < d 1 ∧ (∀ i, 0 < d i) ∧
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * A * (U : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal (fun i ↦ (d i : ℂ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    of fun i j ↦
      if i = 0 then (if j = 0 then 17 else 12 * Complex.I)
      else (if j = 0 then 12 * Complex.I else -10)
  let U : unitaryGroup (Fin 2) ℂ := ⟨witnessUnitaryFinTwoMat, witnessUnitaryFinTwoMat_mem⟩
  let d : Fin 2 → ℝ := ![1, 26]
  refine ⟨A, U, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    simp [A] at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [conjTranspose_apply, A] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  · norm_num [d]
  · intro i
    fin_cases i <;> norm_num [d]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [U, witnessUnitaryFinTwoMat, A, d, Matrix.mul_apply, Fin.sum_univ_two];
        ring_nf; norm_num)

/-- Concrete sharpness witness on `Fin 2`: complex symmetry (`A.IsSymm`) cannot be dropped in
Autonne--Takagi factorization; there exists a skew-symmetric `Fin 2 × Fin 2` matrix admitting no
unitary congruence diagonalization `Uᵀ * A * U = diagonal d`. -/
theorem exists_not_isSymm_autonneTakagi_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ A.IsSymm ∧
        ¬ ∃ (U : unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * A * (U : Matrix (Fin 2) (Fin 2) ℂ) = diagonal d := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1
  refine ⟨A, ?_, ?_⟩
  · intro h
    have h01 := h.apply 0 1
    simp [A] at h01
    norm_num at h01
  · rintro ⟨U, d, hdiag⟩
    have hsymm := isSymm_of_unitaryGroup_transpose_mul_mul_eq_diagonal hdiag
    have h01 := hsymm.apply 0 1
    simp [A] at h01
    norm_num at h01

/-- Concrete non-vacuity witness on `Fin 2`: there exists a non-diagonal complex skew-Hermitian
matrix admitting an explicit ordered unitary diagonalization to purely imaginary eigenvalues. -/
theorem exists_skewHermitian_nondiag_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (U : unitaryGroup (Fin 2) ℂ) (ρ : Fin 2 → ℝ),
      Mᴴ = -M ∧ ¬ M.IsDiag ∧ Monotone ρ ∧ ρ 0 < ρ 1 ∧
        (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
          diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    of fun i j ↦
      if i = 0 then (if j = 0 then 7 * Complex.I else -24 * Complex.I)
      else (if j = 0 then -24 * Complex.I else -7 * Complex.I)
  let U : unitaryGroup (Fin 2) ℂ := ⟨witnessUnitaryFinTwoMat, witnessUnitaryFinTwoMat_mem⟩
  let ρ : Fin 2 → ℝ := ![-25, 25]
  refine ⟨M, U, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    simp [M] at h01
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ρ]
  · norm_num [ρ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, witnessUnitaryFinTwoMat, M, ρ, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    norm_num

/-- Concrete sharpness witness on `Fin 2`: the skew-Hermitian condition `Mᴴ = -M` cannot be
dropped in purely imaginary unitary diagonalization; the identity matrix `1` admits no unitary
diagonalization `U * 1 * Uᴴ = diagonal (fun i ↦ (ρ i : ℂ) * Complex.I)`. -/
theorem exists_not_skewHermitian_diag_I_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      Mᴴ ≠ -M ∧
        ¬ ∃ (U : unitaryGroup (Fin 2) ℂ) (ρ : Fin 2 → ℝ),
          (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
            diagonal (fun i ↦ (ρ i : ℂ) * Complex.I) := by
  refine ⟨1, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    norm_num at h00
  · rintro ⟨U, ρ, hdiag⟩
    have hskew :=
      conjTranspose_eq_neg_of_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I hdiag
    have h00 := congrFun (congrFun hskew 0) 0
    simp at h00
    norm_num at h00

end Witnesses

end Matrix
