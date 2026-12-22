/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Complex Symmetric Unitary Matrices and Autonne–Takagi Square Roots

This module develops the structure theory of complex symmetric unitary matrices
(`M ∈ unitaryGroup ι ℂ` with `M.IsSymm`), their equivalence with unitary conjugate-involutions
`M * M.map star = 1`, simultaneous real orthogonal diagonalization of commuting real symmetric
matrices, explicit unimodular complex square roots, the Autonne–Takagi symmetric unitary
square-root factorization `M = U * U` with `Uᴴ * M * U.map star = 1`, the orthonormal fixed-basis
normal form for anti-unitary involutions, and explicit low-dimensional witnesses.

## Main declarations

* **Unitary symmetric vs conjugate-involution characterization and real/imaginary parts**:
  `Matrix.isSymm_iff_mul_map_star_eq_one`,
  `Matrix.isSymm_of_mem_unitaryGroup_of_mul_map_star_eq_one`,
  `Matrix.mul_map_star_eq_one_of_isSymm`, `Matrix.isHermitian_map_re_of_isSymm`,
  `Matrix.isHermitian_map_im_of_isSymm`, `Matrix.realPart_add_I_smul_imagPart`,
  `Matrix.commute_map_re_map_im_of_isSymm`, `Matrix.map_re_sq_add_map_im_sq_eq_one`.
* **Simultaneous real orthogonal diagonalization**:
  `Matrix.exists_orthogonal_diagonal_of_commute`,
  `Matrix.IsSymm.exists_realOrthogonal_diagonal`.
* **Unimodular square roots and Autonne–Takagi square-root factorization**:
  `Matrix.exists_sq_eq_of_mem_unitary`, `Matrix.IsSymm.exists_symm_unitary_sq_eq`,
  `Matrix.UnitaryGroup.exists_isSymm_sq_eq`.
* **Anti-unitary involution normal form**:
  `Matrix.exists_orthonormalBasis_mulVec_conj_eq_self`.
* **Benchmarks and witnesses**:
  `Matrix.neg_one_mem_unitaryGroup`, `Matrix.neg_one_isSymm`,
  `Matrix.fin_two_neg_one_takagi_witness`,
  `Matrix.exists_nonDiagonal_unitarySymmetric_fin_two_witness`.

## References

* Zhen-Yuan Yang, Jian Yang, Chen Fang, Zheng-Xin Liu, *A Hamiltonian Approach for Obtaining
  Irreducible Projective Representations and the $k\cdot p$ Perturbation for Anti-unitary
  Symmetry Groups*, arXiv:2101.01830 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Unitary Symmetric Matrices and Conjugate-Involutions -/

section Characterization

variable {ι : Type*}

/-- A unitary matrix `M` over a commutative `*`-ring is symmetric if and only if
`M * M.map star = 1`. -/
theorem isSymm_iff_mul_map_star_eq_one [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [StarRing R]
    {M : Matrix ι ι R} (hM : M ∈ unitaryGroup ι R) :
    M.IsSymm ↔ M * M.map star = 1 := by
  constructor
  · intro hS
    have hmap : M.map star = star M := by
      ext i j
      simp [hS.apply i j]
    rw [hmap]
    exact mem_unitaryGroup_iff.mp hM
  · intro h
    have hleft : star M * M = 1 := mem_unitaryGroup_iff'.mp hM
    have hmap : M.map star = star M := by
      calc
        M.map star = 1 * M.map star := (Matrix.one_mul _).symm
        _ = (star M * M) * M.map star := by rw [hleft]
        _ = star M * (M * M.map star) := Matrix.mul_assoc _ _ _
        _ = star M * 1 := by rw [h]
        _ = star M := Matrix.mul_one _
    ext i j
    have hij := congrFun (congrFun hmap j) i
    simp only [map_apply, star_apply] at hij
    exact star_injective hij

/-- A unitary matrix `M` satisfying `M * M.map star = 1` is symmetric. -/
theorem isSymm_of_mem_unitaryGroup_of_mul_map_star_eq_one [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [StarRing R]
    {M : Matrix ι ι R} (hM : M ∈ unitaryGroup ι R) (h : M * M.map star = 1) :
    M.IsSymm :=
  (isSymm_iff_mul_map_star_eq_one hM).mpr h

/-- A symmetric unitary matrix `M` satisfies `M * M.map star = 1`. -/
theorem mul_map_star_eq_one_of_isSymm [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [StarRing R]
    {M : Matrix ι ι R} (hM : M ∈ unitaryGroup ι R) (hS : M.IsSymm) :
    M * M.map star = 1 :=
  (isSymm_iff_mul_map_star_eq_one hM).mp hS

/-- The entrywise real part of a complex symmetric matrix is real symmetric (`IsHermitian`). -/
theorem isHermitian_map_re_of_isSymm {M : Matrix ι ι ℂ} (hS : M.IsSymm) :
    (M.map Complex.re).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hS.apply i j]

/-- The entrywise imaginary part of a complex symmetric matrix is real symmetric (`IsHermitian`). -/
theorem isHermitian_map_im_of_isSymm {M : Matrix ι ι ℂ} (hS : M.IsSymm) :
    (M.map Complex.im).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hS.apply i j]

/-- Decomposition of a complex matrix into its real and imaginary parts. -/
theorem realPart_add_I_smul_imagPart {m n : Type*} (M : Matrix m n ℂ) :
    (M.map Complex.re).map ((↑) : ℝ → ℂ) +
      Complex.I • (M.map Complex.im).map ((↑) : ℝ → ℂ) = M := by
  ext i j
  simp [Complex.re_add_im, mul_comm Complex.I]

private lemma mul_map_star_re [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    ((M * M.map star) i j).re =
      (M.map Complex.re * M.map Complex.re + M.map Complex.im * M.map Complex.im) i j := by
  simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_add_distrib]

private lemma mul_map_star_im [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    ((M * M.map star) i j).im =
      (M.map Complex.im * M.map Complex.re - M.map Complex.re * M.map Complex.im) i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Complex.im_sum,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The real and imaginary parts of a complex symmetric unitary matrix commute. -/
theorem commute_map_re_map_im_of_isSymm [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) (hS : M.IsSymm) :
    Commute (M.map Complex.re) (M.map Complex.im) := by
  have hmul : M * M.map star = 1 := mul_map_star_eq_one_of_isSymm hM hS
  rw [commute_iff_eq]
  ext i j
  have him := congrArg (fun X : Matrix ι ι ℂ ↦ (X i j).im) hmul
  rw [mul_map_star_im] at him
  have hone : ((1 : Matrix ι ι ℂ) i j).im = 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [one_apply_ne hij]
  rw [hone] at him
  exact (sub_eq_zero.mp him).symm

/-- The real and imaginary parts of a complex symmetric unitary matrix satisfy
`Re(M)² + Im(M)² = 1`. -/
theorem map_re_sq_add_map_im_sq_eq_one [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) (hS : M.IsSymm) :
    (M.map Complex.re) * (M.map Complex.re) + (M.map Complex.im) * (M.map Complex.im) = 1 := by
  have hmul : M * M.map star = 1 := mul_map_star_eq_one_of_isSymm hM hS
  ext i j
  have hre := congrArg (fun X : Matrix ι ι ℂ ↦ (X i j).re) hmul
  rw [mul_map_star_re] at hre
  by_cases hij : i = j
  · subst hij; simpa using hre
  · simpa [hij] using hre

end Characterization

/-! ### 2. Simultaneous Real Orthogonal Diagonalization -/

section SimultaneousDiagonalization

private lemma exists_orthonormalBasis_joint_eigenvectors_of_commute
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (TA TB : E →ₗ[ℝ] E) (hTA : TA.IsSymmetric) (hTB : TB.IsSymmetric) (hTAB : Commute TA TB)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ E) :
    ∃ (b : OrthonormalBasis ι ℝ E) (d₁ d₂ : ι → ℝ),
      ∀ j, TA (b j) = d₁ j • b j ∧ TB (b j) = d₂ j • b j := by
  classical
  let V : ℝ × ℝ → Submodule ℝ E := fun p ↦
    Module.End.eigenspace TA p.2 ⊓ Module.End.eigenspace TB p.1
  have hV : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hTA hTB hTAB
  have hO := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hTA hTB
  let J := {p : ℝ × ℝ // V p ≠ ⊥}
  let _ : Fintype J := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal (fun p : J ↦ V p) := DirectSum.isInternal_ne_bot_iff.mpr hV
  have hOJ := hO.comp (Subtype.val_injective (p := fun p ↦ V p ≠ ⊥))
  let b₀ := hVJ.subordinateOrthonormalBasis rfl hOJ
  let e : ι ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq hι
  let p : Fin (Module.finrank ℝ E) → J := fun k ↦
    hVJ.subordinateOrthonormalBasisIndex rfl k hOJ
  refine ⟨b₀.reindex e.symm, fun j ↦ (p (e j)).val.2, fun j ↦ (p (e j)).val.1, fun j ↦ ?_⟩
  have hmem := hVJ.subordinateOrthonormalBasis_subordinate rfl (e j) hOJ
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact ⟨Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hmem).1,
    Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hmem).2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_mul_diagonal_mul_transpose_of_forall_mulVec
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hb : ∀ j, A *ᵥ ⇑(b j) = d j • ⇑(b j)) :
    let Q := (EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b.toBasis
    A = Q * diagonal d * Qᵀ := by
  intro Q
  let s := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hQ : Q ∈ orthogonalGroup ι ℝ :=
    (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  have hQ_mul : Q * Qᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hQ
  have hQT_mul : Qᵀ * Q = 1 := by rwa [mem_orthogonalGroup_iff'] at hQ
  have hQT : Qᵀ = b.toBasis.toMatrix s := by
    calc
      Qᵀ = Qᵀ * (Q * b.toBasis.toMatrix s) := by
          rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one]
      _ = (Qᵀ * Q) * b.toBasis.toMatrix s := (Matrix.mul_assoc _ _ _).symm
      _ = b.toBasis.toMatrix s := by rw [hQT_mul, Matrix.one_mul]
  have hA : A = LinearMap.toMatrix s s (toEuclideanLin A) := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hdiag : Qᵀ * A * Q = diagonal d := by
    rw [hQT, hA, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    ext i j
    have hT : toEuclideanLin A (b j) = d j • b j := by
      apply PiLp.ext
      intro k
      simpa [toLpLin_apply] using congrFun (hb j) k
    by_cases hij : i = j
    · subst hij
      simp [LinearMap.toMatrix_apply, hT]
    · simp [LinearMap.toMatrix_apply, hT, hij]
  calc
    A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQ_mul, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * diagonal d * Qᵀ := by rw [hdiag]

/-- Two commuting real symmetric (`IsHermitian`) matrices are simultaneously diagonalizable by a
real orthogonal matrix `Q ∈ orthogonalGroup ι ℝ`. -/
theorem exists_orthogonal_diagonal_of_commute (A B : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (Q : Matrix ι ι ℝ) (d₁ d₂ : ι → ℝ),
      Q ∈ orthogonalGroup ι ℝ ∧ A = Q * diagonal d₁ * Qᵀ ∧ B = Q * diagonal d₂ * Qᵀ := by
  let TA := toEuclideanLin A
  let TB := toEuclideanLin B
  have hTA : TA.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB : TB.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hTAB : Commute TA TB := by
    rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    change toLpLin 2 2 A ∘ₗ toLpLin 2 2 B = toLpLin 2 2 B ∘ₗ toLpLin 2 2 A
    rw [← toLpLin_mul_same, ← toLpLin_mul_same, hAB.eq]
  obtain ⟨b, d₁, d₂, hb⟩ :=
    exists_orthonormalBasis_joint_eigenvectors_of_commute TA TB hTA hTB hTAB
      finrank_euclideanSpace.symm
  have hAb : ∀ j, A *ᵥ ⇑(b j) = d₁ j • ⇑(b j) := fun j ↦ by
    ext k
    simpa [TA, toLpLin_apply] using congrFun (congrArg WithLp.ofLp (hb j).1) k
  have hBb : ∀ j, B *ᵥ ⇑(b j) = d₂ j • ⇑(b j) := fun j ↦ by
    ext k
    simpa [TB, toLpLin_apply] using congrFun (congrArg WithLp.ofLp (hb j).2) k
  refine ⟨(EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b.toBasis, d₁, d₂, ?_, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  · exact eq_mul_diagonal_mul_transpose_of_forall_mulVec b A d₁ hAb
  · exact eq_mul_diagonal_mul_transpose_of_forall_mulVec b B d₂ hBb

/-- Every complex symmetric unitary matrix is diagonalizable by a real orthogonal matrix:
`M = Q * diagonal d * Qᵀ` with `Q ∈ orthogonalGroup ι ℝ` and `d i ∈ unitary ℂ`. -/
theorem IsSymm.exists_realOrthogonal_diagonal {M : Matrix ι ι ℂ} (hS : M.IsSymm)
    (hM : M ∈ unitaryGroup ι ℂ) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℂ),
      Q ∈ orthogonalGroup ι ℝ ∧ (∀ i, d i ∈ unitary ℂ) ∧
        M = Q.map ((↑) : ℝ → ℂ) * diagonal d * (Q.map ((↑) : ℝ → ℂ))ᵀ := by
  let A := M.map Complex.re
  let B := M.map Complex.im
  obtain ⟨Q, d₁, d₂, hQ, hA_eq, hB_eq⟩ := exists_orthogonal_diagonal_of_commute A B
    (isHermitian_map_re_of_isSymm hS) (isHermitian_map_im_of_isSymm hS)
    (commute_map_re_map_im_of_isSymm hM hS)
  let Qc : Matrix ι ι ℂ := Q.map ((↑) : ℝ → ℂ)
  let d : ι → ℂ := fun i ↦ (d₁ i : ℂ) + Complex.I * (d₂ i : ℂ)
  have hQT_mul : Qᵀ * Q = 1 := by rwa [mem_orthogonalGroup_iff'] at hQ
  have hd_sq : ∀ i, d₁ i ^ 2 + d₂ i ^ 2 = 1 := by
    have hsum : A * A + B * B = 1 := map_re_sq_add_map_im_sq_eq_one hM hS
    have hAA : A * A = Q * diagonal (fun i ↦ d₁ i ^ 2) * Qᵀ := by
      calc
        A * A = (Q * diagonal d₁ * Qᵀ) * (Q * diagonal d₁ * Qᵀ) := by rw [hA_eq]
        _ = Q * diagonal d₁ * (Qᵀ * Q) * diagonal d₁ * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (diagonal d₁ * diagonal d₁) * Qᵀ := by
            rw [hQT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * diagonal (fun i ↦ d₁ i ^ 2) * Qᵀ := by
            simp only [diagonal_mul_diagonal, sq]
    have hBB : B * B = Q * diagonal (fun i ↦ d₂ i ^ 2) * Qᵀ := by
      calc
        B * B = (Q * diagonal d₂ * Qᵀ) * (Q * diagonal d₂ * Qᵀ) := by rw [hB_eq]
        _ = Q * diagonal d₂ * (Qᵀ * Q) * diagonal d₂ * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (diagonal d₂ * diagonal d₂) * Qᵀ := by
            rw [hQT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * diagonal (fun i ↦ d₂ i ^ 2) * Qᵀ := by
            simp only [diagonal_mul_diagonal, sq]
    have hdiag : Q * diagonal (fun i ↦ d₁ i ^ 2 + d₂ i ^ 2) * Qᵀ = 1 := by
      rw [← hsum, hAA, hBB, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
    have hdiag' : diagonal (fun i ↦ d₁ i ^ 2 + d₂ i ^ 2) = 1 := by
      calc
        diagonal (fun i ↦ d₁ i ^ 2 + d₂ i ^ 2)
            = (Qᵀ * Q) * diagonal (fun i ↦ d₁ i ^ 2 + d₂ i ^ 2) * (Qᵀ * Q) := by
              rw [hQT_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * diagonal (fun i ↦ d₁ i ^ 2 + d₂ i ^ 2) * Qᵀ) * Q := by
              simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hdiag]
        _ = 1 := by rw [Matrix.mul_one, hQT_mul]
    intro i
    simpa using congrFun (congrFun hdiag' i) i
  refine ⟨Q, d, hQ, fun i ↦ ?_, ?_⟩
  · rw [Unitary.mem_iff]
    have h1 : star (d i) * d i = 1 := by
      apply Complex.ext
      · simp [d]
        linarith [hd_sq i]
      · simp [d]
        ring
    exact ⟨h1, by rw [mul_comm, h1]⟩
  · have hAc : A.map ((↑) : ℝ → ℂ) = Qc * diagonal (fun i ↦ (d₁ i : ℂ)) * Qcᵀ := by
      rw [hA_eq, map_ofReal_mul, map_ofReal_mul]
      simp [Qc, diagonal_map, transpose_map]
    have hBc : B.map ((↑) : ℝ → ℂ) = Qc * diagonal (fun i ↦ (d₂ i : ℂ)) * Qcᵀ := by
      rw [hB_eq, map_ofReal_mul, map_ofReal_mul]
      simp [Qc, diagonal_map, transpose_map]
    calc
      M = A.map ((↑) : ℝ → ℂ) + Complex.I • B.map ((↑) : ℝ → ℂ) :=
          (realPart_add_I_smul_imagPart M).symm
      _ = Qc * diagonal (fun i ↦ (d₁ i : ℂ)) * Qcᵀ +
            Complex.I • (Qc * diagonal (fun i ↦ (d₂ i : ℂ)) * Qcᵀ) := by rw [hAc, hBc]
      _ = Qc * (diagonal (fun i ↦ (d₁ i : ℂ)) +
            Complex.I • diagonal (fun i ↦ (d₂ i : ℂ))) * Qcᵀ := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
      _ = Qc * diagonal d * Qcᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [d, hij]

end SimultaneousDiagonalization

/-! ### 3. Unimodular Square Roots and Autonne–Takagi Factorization -/

section AutonneTakagi

/-- Every element `z ∈ unitary ℂ` has a square root `u ∈ unitary ℂ` with `u ^ 2 = z`, constructed
algebraically without trigonometry. -/
theorem exists_sq_eq_of_mem_unitary {z : ℂ} (hz : z ∈ unitary ℂ) :
    ∃ u : ℂ, u ∈ unitary ℂ ∧ u ^ 2 = z := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hmul : star z * z = 1 := hz.1
    have hre := congrArg Complex.re hmul
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      neg_mul, sub_neg_eq_add] at hre
    linarith
  have hre_le : z.re ≤ 1 := by nlinarith
  have hneg_re_le : -1 ≤ z.re := by nlinarith
  by_cases hsign : 0 ≤ z.re
  · let a : ℝ := Real.sqrt ((1 + z.re) / 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha_sq : a ^ 2 = (1 + z.re) / 2 := Real.sq_sqrt (by linarith)
    let b : ℝ := z.im / (2 * a)
    have hb_sq : b ^ 2 = (1 - z.re) / 2 := by
      have hne : 1 + z.re ≠ 0 := by linarith
      calc
        b ^ 2 = z.im ^ 2 / (4 * a ^ 2) := by simp only [b]; ring
        _ = (1 - z.re ^ 2) / (4 * ((1 + z.re) / 2)) := by rw [ha_sq]; congr 1; linarith
        _ = ((1 - z.re) * (1 + z.re)) / (2 * (1 + z.re)) := by ring
        _ = (1 - z.re) / 2 := by field_simp [hne]
    let u : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    refine ⟨u, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      have h1 : star u * u = 1 := by
        apply Complex.ext
        · simp only [u, Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
            neg_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
            Complex.mul_im, Complex.one_re]
          linarith [ha_sq, hb_sq]
        · simp only [u, Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
            neg_mul, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
            Complex.mul_re, Complex.one_im]
          ring
      exact ⟨h1, by rw [mul_comm, h1]⟩
    · apply Complex.ext
      · simp only [u, sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        linarith [ha_sq, hb_sq]
      · simp only [u, sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_re]
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        dsimp only [b]
        field_simp [ha_ne]
        ring
  · have hsign' : z.re < 0 := lt_of_not_ge hsign
    let b : ℝ := Real.sqrt ((1 - z.re) / 2)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hb_sq : b ^ 2 = (1 - z.re) / 2 := Real.sq_sqrt (by linarith)
    let a : ℝ := z.im / (2 * b)
    have ha_sq : a ^ 2 = (1 + z.re) / 2 := by
      have hne : 1 - z.re ≠ 0 := by linarith
      calc
        a ^ 2 = z.im ^ 2 / (4 * b ^ 2) := by simp only [a]; ring
        _ = (1 - z.re ^ 2) / (4 * ((1 - z.re) / 2)) := by rw [hb_sq]; congr 1; linarith
        _ = ((1 + z.re) * (1 - z.re)) / (2 * (1 - z.re)) := by ring
        _ = (1 + z.re) / 2 := by field_simp [hne]
    let u : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    refine ⟨u, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      have h1 : star u * u = 1 := by
        apply Complex.ext
        · simp only [u, Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
            neg_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
            Complex.mul_im, Complex.one_re]
          linarith [ha_sq, hb_sq]
        · simp only [u, Complex.star_def, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
            neg_mul, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im,
            Complex.mul_re, Complex.one_im]
          ring
      exact ⟨h1, by rw [mul_comm, h1]⟩
    · apply Complex.ext
      · simp only [u, sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        linarith [ha_sq, hb_sq]
      · simp only [u, sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_re]
        have hb_ne : b ≠ 0 := ne_of_gt hb_pos
        dsimp only [a]
        field_simp [hb_ne]
        ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma conjTranspose_mul_sq_mul_map_star {U M : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hUS : U.IsSymm) (hUU : U * U = M) :
    Uᴴ * M * U.map star = 1 := by
  have hL : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hR : U * U.map star = 1 := mul_map_star_eq_one_of_isSymm hU hUS
  calc
    Uᴴ * M * U.map star = Uᴴ * (U * U) * U.map star := by rw [hUU]
    _ = (Uᴴ * U) * (U * U.map star) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [hL, hR]
    _ = 1 := Matrix.one_mul 1

/-- **Autonne–Takagi square-root factorization**: every complex symmetric unitary matrix `M`
admits a complex symmetric unitary square root `U` satisfying `U * U = M` and
`Uᴴ * M * U.map star = 1`. -/
theorem IsSymm.exists_symm_unitary_sq_eq {M : Matrix ι ι ℂ} (hS : M.IsSymm)
    (hM : M ∈ unitaryGroup ι ℂ) :
    ∃ U : Matrix ι ι ℂ,
      U ∈ unitaryGroup ι ℂ ∧ U.IsSymm ∧ U * U = M ∧ Uᴴ * M * U.map star = 1 := by
  classical
  obtain ⟨Q, d, hQ, hd, hM_eq⟩ := hS.exists_realOrthogonal_diagonal hM
  choose u hu_mem hu_sq using fun i ↦ exists_sq_eq_of_mem_unitary (hd i)
  let Qc : Matrix ι ι ℂ := Q.map ((↑) : ℝ → ℂ)
  have hQc : Qc ∈ unitaryGroup ι ℂ := map_ofReal_mem_unitaryGroup hQ
  have hQcT : Qcᵀ ∈ unitaryGroup ι ℂ := transpose_mem_unitaryGroup_iff.mpr hQc
  have hdiag : diagonal u ∈ unitaryGroup ι ℂ :=
    diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr hu_mem)
  have hQTQ : Qcᵀ * Qc = 1 := by
    have h1 : Qᵀ * Q = 1 := by rwa [mem_orthogonalGroup_iff'] at hQ
    have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
    rw [map_ofReal_mul, transpose_map] at h2
    simpa [Qc] using h2
  let U : Matrix ι ι ℂ := Qc * diagonal u * Qcᵀ
  have hU_mem : U ∈ unitaryGroup ι ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hQc hdiag) hQcT
  have hU_symm : U.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    exact (Matrix.mul_assoc Qc (diagonal u) Qcᵀ).symm
  have hU_sq : U * U = M := by
    calc
      U * U = (Qc * diagonal u * Qcᵀ) * (Qc * diagonal u * Qcᵀ) := rfl
      _ = Qc * diagonal u * (Qcᵀ * Qc) * diagonal u * Qcᵀ := by simp only [Matrix.mul_assoc]
      _ = Qc * (diagonal u * diagonal u) * Qcᵀ := by
          rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qc * diagonal d * Qcᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [← sq, hu_sq i]
          · simp [hij]
      _ = M := hM_eq.symm
  exact ⟨U, hU_mem, hU_symm, hU_sq, conjTranspose_mul_sq_mul_map_star hU_mem hU_symm hU_sq⟩

/-- Bundled unitary-group form of the Autonne–Takagi square-root factorization for a unitary
conjugate-involution `M : unitaryGroup ι ℂ` with `M * M.map star = 1`. -/
theorem UnitaryGroup.exists_isSymm_sq_eq (M : unitaryGroup ι ℂ)
    (hM : (M : Matrix ι ι ℂ) * (M : Matrix ι ι ℂ).map star = 1) :
    ∃ U : unitaryGroup ι ℂ,
      (U : Matrix ι ι ℂ).IsSymm ∧
      (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = (M : Matrix ι ι ℂ) ∧
      (star U : Matrix ι ι ℂ) * (M : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).map star = 1 := by
  have hS : (M : Matrix ι ι ℂ).IsSymm :=
    isSymm_of_mem_unitaryGroup_of_mul_map_star_eq_one M.property hM
  obtain ⟨U, hU_mem, hU_symm, hU_sq, hTak⟩ := hS.exists_symm_unitary_sq_eq M.property
  refine ⟨⟨U, hU_mem⟩, hU_symm, hU_sq, ?_⟩
  simpa [star_eq_conjTranspose] using hTak

end AutonneTakagi

/-! ### 4. Anti-Unitary Involution Normal Form -/

section AntiUnitaryNormalForm

/-- **Anti-unitary involution normal form**: for any unitary matrix `M` satisfying
`M * M.map star = 1`, there exists an orthonormal basis `b` of `EuclideanSpace ℂ ι` fixed by the
anti-unitary involution `v ↦ M *ᵥ (star ∘ v)`. -/
theorem exists_orthonormalBasis_mulVec_conj_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : unitaryGroup ι ℂ)
    (hM : (M : Matrix ι ι ℂ) * (M : Matrix ι ι ℂ).map star = 1) :
    ∃ b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι),
      ∀ j : ι, (M : Matrix ι ι ℂ) *ᵥ (star ∘ ⇑(b j)) = ⇑(b j) := by
  obtain ⟨U, _, _, hTak⟩ := UnitaryGroup.exists_isSymm_sq_eq M hM
  have hMU : (M : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).map star = (U : Matrix ι ι ℂ) := by
    have hUU : (U : Matrix ι ι ℂ) * (star U : Matrix ι ι ℂ) = 1 :=
      mem_unitaryGroup_iff.mp U.property
    calc
      (M : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).map star
          = ((U : Matrix ι ι ℂ) * (star U : Matrix ι ι ℂ)) *
              ((M : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).map star) := by
            rw [hUU, Matrix.one_mul]
      _ = (U : Matrix ι ι ℂ) *
            ((star U : Matrix ι ι ℂ) * (M : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ).map star) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * 1 := by rw [hTak]
      _ = (U : Matrix ι ι ℂ) := Matrix.mul_one _
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).map (UnitaryGroup.toLinearIsometryEquiv U)
  refine ⟨b, fun j ↦ ?_⟩
  have hbj : ⇑(b j) = (U : Matrix ι ι ℂ).col j := by
    have hb0 : b j = UnitaryGroup.toLinearIsometryEquiv U (EuclideanSpace.basisFun ι ℂ j) := by
      simp [b]
    rw [hb0, EuclideanSpace.basisFun_apply, UnitaryGroup.toLinearIsometryEquiv_single]
  rw [hbj]
  ext i
  have hij := congrFun (congrFun hMU i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hij

end AntiUnitaryNormalForm

/-! ### 5. Nontrivial Benchmarks and Low-Dimensional Witnesses -/

section Witnesses

/-- The negated identity matrix `-1` belongs to the unitary group. -/
theorem neg_one_mem_unitaryGroup {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] :
    -(1 : Matrix ι ι R) ∈ unitaryGroup ι R := by
  rw [mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, Matrix.one_mul]

/-- The negated identity matrix `-1` is symmetric. -/
theorem neg_one_isSymm {ι R : Type*} [DecidableEq ι] [Zero R] [One R] [Neg R] :
    (-(1 : Matrix ι ι R)).IsSymm :=
  (isSymm_one (n := ι) (α := R)).neg

/-- Explicit Autonne–Takagi square-root witness for `-1 : Matrix (Fin 2) (Fin 2) ℂ`:
`U = Complex.I • 1` is symmetric, unitary, satisfies `U * U = -1`, and satisfies
`Uᴴ * (-1) * U.map star = 1`. -/
theorem fin_two_neg_one_takagi_witness :
    let U : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    U ∈ unitaryGroup (Fin 2) ℂ ∧
    U.IsSymm ∧
    U * U = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Uᴴ * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * U.map star = 1 := by
  intro U
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    have hstar : star U = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, Complex.star_def,
        Complex.conj_I]
    rw [hstar]
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hU_symm : U.IsSymm := (isSymm_one (n := Fin 2) (α := ℂ)).smul Complex.I
  have hU_sq : U * U = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show U = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact ⟨hU_mem, hU_symm, hU_sq, conjTranspose_mul_sq_mul_map_star hU_mem hU_symm hU_sq⟩

/-- Non-vacuity witness outside diagonal matrices: `M = Complex.I • σ_x` (with `σ_x` the
`2 × 2` swap matrix) is a non-diagonal complex symmetric unitary matrix with explicit non-diagonal
symmetric unitary square root `U = (Real.sqrt 2)⁻¹ • (1 + M)`. -/
theorem exists_nonDiagonal_unitarySymmetric_fin_two_witness :
    ∃ (M U : Matrix (Fin 2) (Fin 2) ℂ),
      M ∈ unitaryGroup (Fin 2) ℂ ∧
      M.IsSymm ∧
      (∀ d : Fin 2 → ℂ, M ≠ diagonal d) ∧
      M 0 1 ≠ 0 ∧
      U ∈ unitaryGroup (Fin 2) ℂ ∧
      U.IsSymm ∧
      U * U = M ∧
      Uᴴ * M * U.map star = 1 := by
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  let M : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • σ
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let U : Matrix (Fin 2) (Fin 2) ℂ := c • (1 + M)
  have hσ_symm : σ.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ]
  have hσ_sq : σ * σ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, Matrix.mul_apply]
  have hM_sq : M * M = -1 := by
    rw [show M = Complex.I • σ from rfl, Matrix.smul_mul, Matrix.mul_smul, hσ_sq, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hM_symm : M.IsSymm := hσ_symm.smul Complex.I
  have hM_conj : Mᴴ = -M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, σ]
  have hM_mem : M ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hM_conj, Matrix.mul_neg, hM_sq, neg_neg]
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      calc
        (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = ((Real.sqrt 2) ^ 2)⁻¹ := by ring
        _ = (2 : ℝ)⁻¹ := by rw [h2]
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹
    rw [← Complex.ofReal_mul, hinv, Complex.ofReal_inv]
    norm_num
  have hU_symm : U.IsSymm := ((isSymm_one (n := Fin 2) (α := ℂ)).add hM_symm).smul c
  have hU_sq : U * U = M := by
    calc
      U * U = (c * c) • ((1 + M) * (1 + M)) := by
          simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (2 : ℂ)⁻¹ • (1 + M + M + M * M) := by
          rw [hc_sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.one_mul, Matrix.mul_one, add_assoc]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • M) := by
          rw [hM_sq]
          congr 1
          abel_nf
          simp [two_smul]
      _ = M := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hU_conj : Uᴴ = c • (1 - M) := by
    have hc_star : star c = c := by simp [c]
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hM_conj, hc_star, sub_eq_add_neg]
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU_conj]
    calc
      (c • (1 + M)) * (c • (1 - M))
          = (c * c) • ((1 + M) * (1 - M)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (2 : ℂ)⁻¹ • (1 - M * M) := by
          rw [hc_sq]
          congr 1
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [hM_sq, sub_neg_eq_add, two_smul]
      _ = 1 := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hM01 : M 0 1 ≠ 0 := by
    simp [M, σ]
  refine ⟨M, U, hM_mem, hM_symm, ?_, hM01, hU_mem, hU_symm, hU_sq,
    conjTranspose_mul_sq_mul_map_star hU_mem hU_symm hU_sq⟩
  intro d hd
  have h01 := congrFun (congrFun hd 0) 1
  simp [M, σ] at h01

end Witnesses

end Matrix
