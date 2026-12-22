module

public import PaperLib.LinearAlgebra.Quaternion.SVD
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Order.Monotone.FiberCard

/-!
# Quaternionic Hermitian Eigenvalues, Cauchy Interlacing, and Arrow Polynomials

This module develops the canonical decreasingly ordered spectrum of a quaternionic Hermitian matrix
`Matrix.quatHermitianEigenvalues` via the symplectic complex adjoint representation
`Matrix.quatToComplex`, proves its continuity and unitary-orbit characterization via characteristic
polynomials, establishes the **quaternionic Cauchy interlacing theorem** and trace identity for
leading principal submatrices, computes the characteristic polynomial of the complex adjoint of a
quaternionic arrow matrix, and determines the nonnegative interlacing residue weights.

These results form the spectral and polynomial foundation for connectedness of quaternionic
Schur–Horn fibers in `PaperLib.LinearAlgebra.Quaternion.Eigensteps`.

## Main declarations

* `Matrix.exists_unitary_mul_diagonal_comp_perm`: unitary permutation conjugation of real
  diagonal quaternionic matrices.
* `Matrix.quatHermitianEigenvalues`, `Matrix.quatHermitianEigenvalues_def`,
  `Matrix.quatHermitianEigenvalues_antitone`,
  `Matrix.quatHermitianEigenvalues_eq_of_eq_unitary_mul_diagonal`,
  `Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues`,
  `Matrix.continuous_quatHermitianEigenvalues`,
  `Matrix.mem_quatOrbit_iff_charpoly_quatToComplex`: canonical antitone eigenvalues of a
  quaternionic Hermitian matrix via the complex adjoint embedding, Weyl continuity, and unitary
  orbit characterization via `Matrix.charpoly`.
* `Matrix.quatHermitianEigenvalues_interlace_submatrix`,
  `Matrix.sum_quatHermitianEigenvalues_eq_sum_re_diag`,
  `Matrix.sum_quatHermitianEigenvalues_submatrix_add_re_last`: **quaternionic Cauchy interlacing**
  for the leading `n × n` principal submatrix and the associated trace identity.
* `Matrix.quatHermitianExtend`, `Matrix.quatHermitianExtend_def`, `Matrix.quatArrow`,
  `Matrix.quatArrow_def`, `Matrix.charpoly_quatToComplex_arrow`,
  `Matrix.charpoly_quatToComplex_extend_eq_arrow`: principal-block extension and quaternionic arrow
  matrices, and the exact squared characteristic polynomial formula for
  `(quatArrow α w dn).quatToComplex`.
* `Matrix.exists_nonneg_weights_charpoly_quatArrow_eq_iff`: unique nonnegative residue weights for
  an interlacing eigenstep and characterization of the spectral fiber in terms of block norms.

## References

* Tom Needham, Clayton Shonkwiler, *Admissibility and Frame Homotopy for Quaternionic Frames*,
  arXiv:2108.02275 (2021) (source licensed under CC BY 4.0).
-/

open scoped Quaternion Matrix ComplexConjugate InnerProductSpace

namespace Matrix

private lemma unitary_conjTranspose_mul {n : ℕ} {R : Type*} [Ring R] [StarRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) R)) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private def interleaveFin (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
  invFun j := if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv s := by
    rcases s with i | i
    · simp
    · simp [Fin.ext_iff]; omega
  right_inv j := by
    by_cases h : j.val % 2 = 0 <;> simp only [h, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
      exact Fin.ext (by dsimp; omega)

private lemma quatToComplex_diagonal_real' {n : ℕ} (d : Fin n → ℝ) :
    (diagonal fun i : Fin n ↦ (d i : ℍ[ℝ])).quatToComplex =
      diagonal (Sum.elim (fun i ↦ (d i : ℂ)) (fun i ↦ (d i : ℂ))) := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> by_cases hij : i = j <;>
    simp [hij, Quaternion.cFst_coe, Quaternion.cSnd_coe]

private lemma continuous_quatToComplex {m n : Type*} :
    Continuous (quatToComplex (m := m) (n := n)) := by
  have hc1 : Continuous Quaternion.cFst :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := Quaternion.cFst, map_add' := Quaternion.cFst_add,
         map_smul' := Quaternion.cFst_smul } : ℍ[ℝ] →ₗ[ℝ] ℂ)
  have hc2 : Continuous Quaternion.cSnd :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := Quaternion.cSnd, map_add' := Quaternion.cSnd_add,
         map_smul' := Quaternion.cSnd_smul } : ℍ[ℝ] →ₗ[ℝ] ℂ)
  refine continuous_matrix fun r s ↦ ?_
  rcases r with i | i <;> rcases s with j | j
  · simp_rw [quatToComplex_inl_inl]; exact hc1.comp (continuous_id.matrix_elem i j)
  · simp_rw [quatToComplex_inl_inr]; exact hc2.comp (continuous_id.matrix_elem i j)
  · simp_rw [quatToComplex_inr_inl]; exact (hc2.comp (continuous_id.matrix_elem i j)).star.neg
  · simp_rw [quatToComplex_inr_inr]; exact (hc1.comp (continuous_id.matrix_elem i j)).star

private def permQuatMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

private lemma permQuatMatrix_mem_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permQuatMatrix σ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  constructor <;> apply Matrix.ext <;> intro i j
  · simp only [Matrix.mul_apply, conjTranspose_apply, permQuatMatrix, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk]) (by simp)]
    by_cases hij : i = j <;> simp [hij, σ.injective.ne]
  · simp only [Matrix.mul_apply, conjTranspose_apply, permQuatMatrix, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i) (fun k _ hk ↦ by
      simp [show i ≠ σ k from fun h ↦ hk (σ.symm_apply_eq.mpr h).symm]) (by simp)]
    by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma permQuatMatrix_conj_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℝ) :
    permQuatMatrix σ * diagonal (fun i ↦ (μ (σ i) : ℍ[ℝ])) * (permQuatMatrix σ)ᴴ =
      diagonal (fun i ↦ (μ i : ℍ[ℝ])) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, permQuatMatrix, of_apply, diagonal_apply]
  rw [Finset.sum_eq_single (σ.symm i) (fun k _ hk ↦ by
    simp [show i ≠ σ k from fun h ↦ hk (σ.symm_apply_eq.mpr h).symm]) (by simp)]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

end Matrix

public section

namespace Matrix

/-- For any permutation `σ : Equiv.Perm (Fin n)` and real tuple `μ`, there is a quaternionic
unitary matrix `P` conjugating `diagonal μ` to `diagonal (μ ∘ σ)`. -/
theorem exists_unitary_mul_diagonal_comp_perm {n : ℕ} (μ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∃ P ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      P * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Pᴴ = diagonal (fun i ↦ (μ (σ i) : ℍ[ℝ])) := by
  refine ⟨(permQuatMatrix σ)ᴴ, Unitary.star_mem (permQuatMatrix_mem_unitary σ), ?_⟩
  have h1 := permQuatMatrix_conj_diagonal σ μ
  have hU := unitary_conjTranspose_mul (permQuatMatrix_mem_unitary σ)
  rw [conjTranspose_conjTranspose]
  calc
    (permQuatMatrix σ)ᴴ * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * permQuatMatrix σ
        = ((permQuatMatrix σ)ᴴ * permQuatMatrix σ) * diagonal (fun i ↦ (μ (σ i) : ℍ[ℝ])) *
            ((permQuatMatrix σ)ᴴ * permQuatMatrix σ) := by
          conv_lhs => rw [← h1]
          simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (μ (σ i) : ℍ[ℝ])) := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-! ### 1. Canonical antitone eigenvalues of a quaternionic Hermitian matrix -/

section CanonicalEigenvalues

/-- The canonical decreasingly ordered eigenvalues of a quaternionic Hermitian matrix
`H : Matrix (Fin n) (Fin n) ℍ[ℝ]`, obtained by taking the even-indexed eigenvalues of the
complex adjoint matrix `H.quatToComplex`. -/
@[expose]
noncomputable def quatHermitianEigenvalues {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hH : H.IsHermitian) (i : Fin n) : ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr hH)).eigenvalues
    (n := 2 * n) (by rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul])
    ⟨2 * i.val, by omega⟩

/-- Defining formula for `Matrix.quatHermitianEigenvalues`. -/
theorem quatHermitianEigenvalues_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hH : H.IsHermitian) (i : Fin n) :
    quatHermitianEigenvalues H hH i =
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr hH)).eigenvalues
        (n := 2 * n) (by rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul])
        ⟨2 * i.val, by omega⟩ :=
  rfl

/-- `Matrix.quatHermitianEigenvalues H hH` is antitone (nonincreasing). -/
theorem quatHermitianEigenvalues_antitone {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hH : H.IsHermitian) : Antitone (quatHermitianEigenvalues H hH) := by
  intro _ _ hij
  rw [quatHermitianEigenvalues_def, quatHermitianEigenvalues_def]
  exact LinearMap.IsSymmetric.eigenvalues_antitone _ _
    (Fin.mk_le_mk.mpr (Nat.mul_le_mul_left 2 hij))

private lemma eigenvalues_quatToComplex_of_eq_unitary_mul_diagonal {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) {μ : Fin n → ℝ} (hμ : Antitone μ)
    (heq : H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) (k : Fin (2 * n)) :
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr hH)).eigenvalues
        (n := 2 * n) (by rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul])
        k =
      μ ⟨k.val / 2, by omega⟩ := by
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) = 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  let hSym := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr hH)
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := U.quatToComplex
  have hM : M ∈ unitaryGroup (Fin n ⊕ Fin n) ℂ := quatToComplex_mem_unitaryGroup hU
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M, hM⟩
  let b : OrthonormalBasis (Fin (2 * n)) ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) :=
    ((EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℂ).map L).reindex (interleaveFin n)
  let μ2 : Fin (2 * n) → ℝ := fun j ↦ μ ⟨j.val / 2, by omega⟩
  have hμ2 : Antitone μ2 := fun _ _ hab ↦ hμ (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))
  have hHc : H.quatToComplex =
      M * diagonal (Sum.elim (fun i ↦ (μ i : ℂ)) (fun i ↦ (μ i : ℂ))) * Mᴴ := by
    rw [heq, quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose,
      quatToComplex_diagonal_real']
  have heig : ∀ j : Fin (2 * n), toEuclideanLin H.quatToComplex (b j) = (μ2 j : ℂ) • b j := by
    intro j
    let s : Fin n ⊕ Fin n := (interleaveFin n).symm j
    have hsval : Sum.elim (fun i ↦ (μ i : ℂ)) (fun i ↦ (μ i : ℂ)) s = (μ2 j : ℂ) := by
      cases hs : (interleaveFin n).symm j with
      | inl a | inr a =>
        have hj := congrArg Fin.val ((Equiv.symm_apply_eq (interleaveFin n)).mp hs)
        dsimp [interleaveFin] at hj
        have ha : a = ⟨j.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [s, hs, μ2, ha]
    have hbj_ofLp : (b j).ofLp = M *ᵥ Pi.single s 1 := by
      have hbj : b j = L (EuclideanSpace.single s 1) := by
        simp [b, L, s, EuclideanSpace.basisFun_apply]
      rw [hbj, Matrix.UnitaryGroup.toLinearIsometryEquiv_single, WithLp.ofLp_toLp]
      exact (Matrix.mulVec_single_one M s).symm
    have hMM : Mᴴ * M = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM
    apply WithLp.ofLp_injective
    change H.quatToComplex *ᵥ (b j).ofLp = (μ2 j : ℂ) • (b j).ofLp
    rw [hbj_ofLp, hHc, Matrix.mulVec_mulVec, Matrix.mul_assoc _ Mᴴ M, hMM, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, hsval, mul_one,
      show Pi.single s (μ2 j : ℂ) = (μ2 j : ℂ) • Pi.single s 1 from by
        ext t; by_cases ht : t = s <;> simp [ht], Matrix.mulVec_smul]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hSym hn b.toBasis hμ2 heig) k

/-- If `H` is unitarily diagonalized with antitone real eigenvalues `μ`, then
`Matrix.quatHermitianEigenvalues H hH = μ`. -/
theorem quatHermitianEigenvalues_eq_of_eq_unitary_mul_diagonal {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) {μ : Fin n → ℝ} (hμ : Antitone μ)
    (heq : H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) :
    quatHermitianEigenvalues H hH = μ := by
  funext i
  rw [quatHermitianEigenvalues_def,
    eigenvalues_quatToComplex_of_eq_unitary_mul_diagonal hH hU hμ heq]
  exact congrArg μ (Fin.ext (by dsimp; omega))

/-- Every quaternionic Hermitian matrix `H` is unitarily diagonalizable with diagonal entries
`Matrix.quatHermitianEigenvalues H hH`. -/
theorem exists_unitary_mul_diagonal_quatHermitianEigenvalues {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hH : H.IsHermitian) :
    ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      H = U * diagonal (fun i ↦ (quatHermitianEigenvalues H hH i : ℍ[ℝ])) * Uᴴ := by
  obtain ⟨U, d, hU, hd, hHd⟩ := hH.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion
  rw [← quatHermitianEigenvalues_eq_of_eq_unitary_mul_diagonal hH hU hd hHd] at hHd
  exact ⟨U, hU, hHd⟩

/-- `Matrix.quatHermitianEigenvalues` depends continuously on Hermitian quaternionic matrices. -/
theorem continuous_quatHermitianEigenvalues (n : ℕ) :
    Continuous (fun H : {H : Matrix (Fin n) (Fin n) ℍ[ℝ] // H.IsHermitian} ↦
      quatHermitianEigenvalues H.val H.property) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun H₁ ↦ ?_
  let g : {H : Matrix (Fin n) (Fin n) ℍ[ℝ] // H.IsHermitian} →
      EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
    fun H ↦ toEuclideanCLM (𝕜 := ℂ) H.val.quatToComplex
  have hg : Continuous g :=
    continuous_toEuclideanCLM.comp (continuous_quatToComplex.comp continuous_subtypeVal)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hg_t := (hg.continuousAt (x := H₁)).tendsto
  rw [Metric.tendsto_nhds] at hg_t
  filter_upwards [hg_t ε hε] with H₂ hH₂
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) = 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hweyl := LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm (T := g H₂) (S := g H₁)
    (by simpa only [g, coe_toEuclideanCLM_eq_toEuclideanLin] using
      isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr H₂.property))
    (by simpa only [g, coe_toEuclideanCLM_eq_toEuclideanLin] using
      isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr H₁.property))
    hn ⟨2 * i.val, by omega⟩
  rw [Real.dist_eq, quatHermitianEigenvalues_def, quatHermitianEigenvalues_def]
  exact hweyl.trans_lt (by simpa [dist_eq_norm] using hH₂)

private lemma charpoly_quatToComplex_eq_of_eq_unitary_mul_diagonal {n : ℕ}
    {H U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (μ : Fin n → ℝ) (heq : H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) :
    H.quatToComplex.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i : ℂ)) ^ 2 := by
  have hHc : H.quatToComplex =
      U.quatToComplex * diagonal (Sum.elim (fun i ↦ (μ i : ℂ)) (fun i ↦ (μ i : ℂ))) *
        U.quatToComplexᴴ := by
    rw [heq, quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose,
      quatToComplex_diagonal_real']
  have hUU : U.quatToComplexᴴ * U.quatToComplex = 1 := by
    rw [← quatToComplex_conjTranspose, ← quatToComplex_mul, unitary_conjTranspose_mul hU,
      quatToComplex_one]
  rw [hHc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp [sq, Finset.prod_mul_distrib]

/-- For a quaternionic Hermitian matrix `H`, membership in the unitary orbit of `diagonal μ` is
equivalent to `H.quatToComplex.charpoly = ∏ i, (X - C (μ i : ℂ)) ^ 2`. -/
theorem mem_quatOrbit_iff_charpoly_quatToComplex {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.IsHermitian) (μ : Fin n → ℝ) :
    (∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
        H = U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ) ↔
      H.quatToComplex.charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i : ℂ)) ^ 2 := by
  refine ⟨fun ⟨U, hU, hEq⟩ ↦ charpoly_quatToComplex_eq_of_eq_unitary_mul_diagonal hU μ hEq, ?_⟩
  intro hchar
  obtain ⟨U, hU, hEq⟩ := exists_unitary_mul_diagonal_quatHermitianEigenvalues H hH
  let α := quatHermitianEigenvalues H hH
  have hcharα := charpoly_quatToComplex_eq_of_eq_unitary_mul_diagonal hU α hEq
  let μ' : Fin n → ℝ := μ ∘ Tuple.sortDesc μ
  have hprod_eq :
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : ℂ)) ^ 2) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ' i : ℂ)) ^ 2 := by
    rw [← hcharα, hchar]; exact (Fintype.prod_equiv (Tuple.sortDesc μ) _ _ fun _ ↦ rfl).symm
  have hroots := congrArg Polynomial.roots hprod_eq
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))] at hroots
  have hα_eq : α = μ' := by
    classical
    apply (quatHermitianEigenvalues_antitone H hH).eq_of_card_filter_eq (Tuple.antitone_sortDesc μ)
    intro r
    have hcount := congrArg (Multiset.count (r : ℂ)) hroots
    simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.count_bind] at hcount
    have hcard_eq : ∀ f : Fin n → ℝ,
        2 * (Finset.univ.filter fun i : Fin n ↦ f i = r).card =
          (Finset.univ.val.map fun x : Fin n ↦
            Multiset.count (r : ℂ) (Multiset.replicate 2 (f x : ℂ))).sum := fun f ↦ by
      rw [← Finset.sum_eq_multiset_sum, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Multiset.count_replicate]
      by_cases hfi : f i = r
      · simp [hfi]
      · have hne : (f i : ℂ) ≠ (r : ℂ) := fun h ↦ hfi (Complex.ofReal_injective h)
        simp [hfi, hne]
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by
      rw [hcard_eq α, hcard_eq (μ ∘ Tuple.sortDesc μ)]
      exact hcount)
  obtain ⟨P, hP, hP_eq⟩ := exists_unitary_mul_diagonal_comp_perm μ (Tuple.sortDesc μ)
  refine ⟨U * P, mul_mem hU hP, ?_⟩
  calc
    H = U * diagonal (fun i ↦ (α i : ℍ[ℝ])) * Uᴴ := hEq
    _ = U * (P * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Pᴴ) * Uᴴ := by rw [hP_eq, hα_eq]; rfl
    _ = (U * P) * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * (U * P)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

end CanonicalEigenvalues

/-! ### 2. Quaternionic Cauchy interlacing and trace identity -/

section CauchyInterlacing

/-- **Quaternionic Cauchy interlacing theorem**: for any Hermitian matrix `H` of size
`(n + 1) × (n + 1)`, the canonical antitone eigenvalues of the leading `n × n` principal submatrix
`A = H.submatrix Fin.castSucc Fin.castSucc` interlace those of `H`:
`μ_{i+1}(H) ≤ α_i(A) ≤ μ_i(H)`. -/
theorem quatHermitianEigenvalues_interlace_submatrix {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (hH : H.IsHermitian) (i : Fin n) :
    quatHermitianEigenvalues H hH i.succ ≤
        quatHermitianEigenvalues (H.submatrix Fin.castSucc Fin.castSucc)
          (hH.submatrix Fin.castSucc) i ∧
      quatHermitianEigenvalues (H.submatrix Fin.castSucc Fin.castSucc)
          (hH.submatrix Fin.castSucc) i ≤
        quatHermitianEigenvalues H hH i.castSucc := by
  let A := H.submatrix Fin.castSucc Fin.castSucc
  let f : Fin n ⊕ Fin n ↪ Fin (n + 1) ⊕ Fin (n + 1) :=
    Fin.castSuccEmb.sumMap Fin.castSuccEmb
  let ι : EuclideanSpace ℂ (Fin n ⊕ Fin n) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ f
  have hsub : H.quatToComplex.submatrix f f = A.quatToComplex :=
    (quatToComplex_submatrix H Fin.castSucc Fin.castSucc).symm
  have hST : ∀ x, ⟪toEuclideanLin A.quatToComplex x, x⟫_ℂ =
      ⟪toEuclideanLin H.quatToComplex (ι x), ι x⟫_ℂ := fun x ↦ by
    rw [Matrix.inner_toEuclideanLin_piLpExtendByZero H.quatToComplex f x, hsub]
  have hH_sym := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_quatToComplex_iff.mpr hH)
  have hA_sym := isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_quatToComplex_iff.mpr (hH.submatrix Fin.castSucc))
  have hnH : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1))) = 2 * (n + 1) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hnA : Module.finrank ℂ (EuclideanSpace ℂ (Fin n ⊕ Fin n)) = 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hmn : 2 * n ≤ 2 * (n + 1) := by omega
  let k : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  rw [quatHermitianEigenvalues_def, quatHermitianEigenvalues_def, quatHermitianEigenvalues_def]
  refine ⟨?_, ?_⟩
  · have hlow := hH_sym.eigenvalues_le_eigenvalues_of_isometry' hA_sym hnH hnA ι hST hmn k
    have hidx : Fin.cast (Nat.add_sub_of_le hmn) (k.addNat (2 * (n + 1) - 2 * n)) =
        ⟨2 * i.succ.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rwa [hidx] at hlow
  · have hup := hH_sym.eigenvalues_le_eigenvalues_of_isometry hA_sym hnH hnA ι hST hmn k
    have hidx : Fin.castLE hmn k = ⟨2 * i.castSucc.val, by omega⟩ := Fin.ext rfl
    rwa [hidx] at hup

/-- The sum of the canonical eigenvalues of a quaternionic Hermitian matrix equals the sum of the
real parts of its diagonal entries. -/
theorem sum_quatHermitianEigenvalues_eq_sum_re_diag {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (hH : H.IsHermitian) :
    ∑ i : Fin n, quatHermitianEigenvalues H hH i = ∑ i : Fin n, (H i i).re := by
  let d := quatHermitianEigenvalues H hH
  obtain ⟨U, hU, hEq⟩ := exists_unitary_mul_diagonal_quatHermitianEigenvalues H hH
  have htr : H.quatToComplex.trace =
      (diagonal (Sum.elim (fun i ↦ (d i : ℂ)) (fun i ↦ (d i : ℂ)))).trace := by
    have hHc : H.quatToComplex =
        U.quatToComplex * diagonal (Sum.elim (fun i ↦ (d i : ℂ)) (fun i ↦ (d i : ℂ))) *
          U.quatToComplexᴴ := by
      conv_lhs => rw [hEq]
      rw [quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose,
        quatToComplex_diagonal_real']
    have hUU : U.quatToComplexᴴ * U.quatToComplex = 1 := by
      rw [← quatToComplex_conjTranspose, ← quatToComplex_mul, unitary_conjTranspose_mul hU,
        quatToComplex_one]
    rw [hHc, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [trace_quatToComplex, trace_diagonal, Fintype.sum_sum_type] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum, Sum.elim_inl, Sum.elim_inr] at hre
  dsimp [d] at hre
  linarith

/-- Trace identity relating the eigenvalues of `H` and its leading `n × n` principal submatrix. -/
theorem sum_quatHermitianEigenvalues_submatrix_add_re_last {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (hH : H.IsHermitian) :
    ∑ i : Fin n, quatHermitianEigenvalues (H.submatrix Fin.castSucc Fin.castSucc)
        (hH.submatrix Fin.castSucc) i + (H (Fin.last n) (Fin.last n)).re =
      ∑ j : Fin (n + 1), quatHermitianEigenvalues H hH j := by
  rw [sum_quatHermitianEigenvalues_eq_sum_re_diag, sum_quatHermitianEigenvalues_eq_sum_re_diag,
    Fin.sum_univ_castSucc]
  rfl

end CauchyInterlacing

/-! ### 3. Quaternionic arrow matrices and characteristic polynomial -/

section ArrowMatrix

/-- Extending an `n × n` quaternionic matrix `A` by a column `v : Fin n → ℍ[ℝ]`, conjugate
transpose row `star v`, and bottom-right real entry `dn` into a `(n + 1) × (n + 1)` matrix. -/
@[expose]
def quatHermitianExtend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) (v : Fin n → ℍ[ℝ])
    (dn : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (dn : ℍ[ℝ]) (fun j' ↦ star (v j')) j)
      (fun i' ↦ Fin.lastCases (v i') (fun j' ↦ A i' j') j)
      i

/-- Defining formula for `Matrix.quatHermitianExtend`. -/
theorem quatHermitianExtend_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) (v : Fin n → ℍ[ℝ])
    (dn : ℝ) :
    quatHermitianExtend A v dn =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (dn : ℍ[ℝ]) (fun j' ↦ star (v j')) j)
          (fun i' ↦ Fin.lastCases (v i') (fun j' ↦ A i' j') j)
          i :=
  rfl

@[simp, grind =]
theorem quatHermitianExtend_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : Fin n → ℍ[ℝ]) (dn : ℝ) (i j : Fin n) :
    quatHermitianExtend A v dn i.castSucc j.castSucc = A i j := by simp [quatHermitianExtend_def]

@[simp, grind =]
theorem quatHermitianExtend_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : Fin n → ℍ[ℝ]) (dn : ℝ) (i : Fin n) :
    quatHermitianExtend A v dn i.castSucc (Fin.last n) = v i := by simp [quatHermitianExtend_def]

@[simp, grind =]
theorem quatHermitianExtend_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : Fin n → ℍ[ℝ]) (dn : ℝ) (j : Fin n) :
    quatHermitianExtend A v dn (Fin.last n) j.castSucc = star (v j) := by
  simp [quatHermitianExtend_def]

@[simp, grind =]
theorem quatHermitianExtend_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : Fin n → ℍ[ℝ]) (dn : ℝ) :
    quatHermitianExtend A v dn (Fin.last n) (Fin.last n) = (dn : ℍ[ℝ]) := by
  simp [quatHermitianExtend_def]

@[simp, grind =]
theorem quatHermitianExtend_submatrix_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (v : Fin n → ℍ[ℝ]) (dn : ℝ) :
    (quatHermitianExtend A v dn).submatrix Fin.castSucc Fin.castSucc = A := by
  apply Matrix.ext; intro i j; simp

/-- `Matrix.quatHermitianExtend A v dn` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_quatHermitianExtend {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : A.IsHermitian) (v : Fin n → ℍ[ℝ]) (dn : ℝ) :
    (quatHermitianExtend A v dn).IsHermitian := by
  apply Matrix.ext; intro i j
  rw [conjTranspose_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp only [quatHermitianExtend_castSucc_castSucc]
    exact congr_fun₂ hA.eq i' j'

/-- Every Hermitian `(n + 1) × (n + 1)` matrix is recovered by `Matrix.quatHermitianExtend` from
its leading `n × n` submatrix, last column, and real bottom-right entry. -/
theorem quatHermitianExtend_eq_self {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (hH : H.IsHermitian) :
    quatHermitianExtend (H.submatrix Fin.castSucc Fin.castSucc)
      (fun i ↦ H i.castSucc (Fin.last n)) (H (Fin.last n) (Fin.last n)).re = H := by
  apply Matrix.ext; intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [quatHermitianExtend_last_last]
    have hdiag := congr_fun₂ hH.eq (Fin.last n) (Fin.last n)
    rw [conjTranspose_apply] at hdiag
    apply Quaternion.ext
    · rfl
    · have hi : -(H (Fin.last n) (Fin.last n)).imI = (H (Fin.last n) (Fin.last n)).imI :=
        congrArg QuaternionAlgebra.imI hdiag
      rw [Quaternion.imI_coe]; exact (eq_zero_of_neg_eq hi).symm
    · have hj : -(H (Fin.last n) (Fin.last n)).imJ = (H (Fin.last n) (Fin.last n)).imJ :=
        congrArg QuaternionAlgebra.imJ hdiag
      rw [Quaternion.imJ_coe]; exact (eq_zero_of_neg_eq hj).symm
    · have hk : -(H (Fin.last n) (Fin.last n)).imK = (H (Fin.last n) (Fin.last n)).imK :=
        congrArg QuaternionAlgebra.imK hdiag
      rw [Quaternion.imK_coe]; exact (eq_zero_of_neg_eq hk).symm
  · rw [quatHermitianExtend_last_castSucc]
    simpa [conjTranspose_apply] using congr_fun₂ hH.eq (Fin.last n) j'.castSucc
  · simp
  · simp

/-- The `(n + 1) × (n + 1)` quaternionic Hermitian arrow matrix with real diagonal `α` in the
top-left `n × n` block, last column `w`, last row `star w`, and bottom-right real entry `dn`. -/
@[expose]
def quatArrow {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  quatHermitianExtend (diagonal fun i ↦ (α i : ℍ[ℝ])) w dn

/-- Defining formula for `Matrix.quatArrow`. -/
theorem quatArrow_def {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ) :
    quatArrow α w dn = quatHermitianExtend (diagonal fun i ↦ (α i : ℍ[ℝ])) w dn := rfl

@[simp, grind =]
theorem quatArrow_castSucc_castSucc {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ)
    (i j : Fin n) :
    quatArrow α w dn i.castSucc j.castSucc = if i = j then (α i : ℍ[ℝ]) else 0 := by
  simp [quatArrow_def, diagonal_apply]

@[simp, grind =]
theorem quatArrow_castSucc_last {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ)
    (i : Fin n) : quatArrow α w dn i.castSucc (Fin.last n) = w i := by simp [quatArrow_def]

@[simp, grind =]
theorem quatArrow_last_castSucc {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ)
    (j : Fin n) : quatArrow α w dn (Fin.last n) j.castSucc = star (w j) := by simp [quatArrow_def]

@[simp, grind =]
theorem quatArrow_last_last {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ) :
    quatArrow α w dn (Fin.last n) (Fin.last n) = (dn : ℍ[ℝ]) := by simp [quatArrow_def]

private def blockLiftQuat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ U i' j') j) i

private lemma blockLiftQuat_mem_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    blockLiftQuat U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := by
  have h1 := unitary_conjTranspose_mul hU
  have h2 := Unitary.mul_star_self_of_mem hU
  rw [Matrix.star_eq_conjTranspose] at h2
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  constructor <;> apply Matrix.ext <;> intro i j <;>
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [blockLiftQuat]
    · simp [blockLiftQuat, (Fin.castSucc_lt_last j').ne']
    · simp [blockLiftQuat, (Fin.castSucc_lt_last i').ne]
    · simp only [blockLiftQuat, conjTranspose_apply, of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, Matrix.one_apply, Fin.castSucc_inj]
      first
      | simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using congr_fun₂ h1 i' j'
      | simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using congr_fun₂ h2 i' j'

/-- Conjugating a quaternionic arrow matrix `quatArrow α w dn` by the block-diagonal unitary
`diag(U, 1)` yields `quatHermitianExtend (U * diagonal α * Uᴴ) (U *ᵥ w) dn`, so their
complex-adjoint characteristic polynomials coincide. -/
theorem charpoly_quatToComplex_extend_eq_arrow {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ) :
    (quatHermitianExtend (U * diagonal (fun i ↦ (α i : ℍ[ℝ])) * Uᴴ)
        (U *ᵥ w) dn).quatToComplex.charpoly =
      (quatArrow α w dn).quatToComplex.charpoly := by
  have hconj : blockLiftQuat U * quatArrow α w dn * (blockLiftQuat U)ᴴ =
      quatHermitianExtend (U * diagonal (fun i ↦ (α i : ℍ[ℝ])) * Uᴴ) (U *ᵥ w) dn := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, conjTranspose_apply]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [blockLiftQuat]
    · simp [blockLiftQuat, Matrix.mulVec, dotProduct, star_mul]
    · simp [blockLiftQuat, Matrix.mulVec, dotProduct]
    · simp only [blockLiftQuat, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        add_zero, zero_mul, star_zero, mul_zero, quatHermitianExtend_castSucc_castSucc,
        Matrix.mul_apply, conjTranspose_apply, diagonal_apply, quatArrow_castSucc_castSucc]
  have hUL : (blockLiftQuat U).quatToComplexᴴ * (blockLiftQuat U).quatToComplex = 1 := by
    rw [← quatToComplex_conjTranspose, ← quatToComplex_mul,
      unitary_conjTranspose_mul (blockLiftQuat_mem_unitary hU), quatToComplex_one]
  rw [← hconj, quatToComplex_mul, quatToComplex_mul, quatToComplex_conjTranspose,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]

/-- **Characteristic polynomial of the complex adjoint of a quaternionic arrow matrix**:
`charpoly (quatArrow α w dn).quatToComplex` equals the square of
`(X - C dn) * ∏ i, (X - C (α i)) - ∑ i, C (‖w i‖ ^ 2) * ∏ j ≠ i, (X - C (α j))`. -/
theorem charpoly_quatToComplex_arrow {n : ℕ} (α : Fin n → ℝ) (w : Fin n → ℍ[ℝ]) (dn : ℝ) :
    (quatArrow α w dn).quatToComplex.charpoly =
      ((Polynomial.X - Polynomial.C (dn : ℂ)) *
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : ℂ)) -
        ∑ i : Fin n, Polynomial.C ((‖w i‖ ^ 2 : ℝ) : ℂ) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j : ℂ))) ^ 2 := by
  let A₀ : Matrix (Fin n) (Fin n) ℍ[ℝ] := diagonal (fun i ↦ (α i : ℍ[ℝ]))
  let B₀ : Matrix (Fin n) (Fin 1) ℍ[ℝ] := Matrix.of fun i _ ↦ w i
  let C₀ : Matrix (Fin 1) (Fin n) ℍ[ℝ] := Matrix.of fun _ j ↦ star (w j)
  let D₀ : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ (dn : ℍ[ℝ])
  have harrow : quatArrow α w dn =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₀ B₀ C₀ D₀) := by
    apply Matrix.ext; intro i j
    obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hinl (x : Fin n) : finSumFinEquiv (Sum.inl x) = x.castSucc := Fin.ext rfl
    have hinr (x : Fin 1) : finSumFinEquiv (Sum.inr x) = Fin.last n :=
      Fin.ext (by simp [Fin.fin_one_eq_zero])
    rcases si with i' | i' <;> rcases sj with j' | j'
    · rw [hinl, hinl, quatArrow_castSucc_castSucc]; by_cases hij : i' = j' <;> simp [A₀, hij]
    · rw [hinl, hinr, quatArrow_castSucc_last]; simp [B₀]
    · rw [hinr, hinl, quatArrow_last_castSucc]; simp [C₀]
    · rw [hinr, hinr, quatArrow_last_last]; simp [D₀]
  have hchar_blocks : (quatArrow α w dn).quatToComplex.charpoly =
      (Matrix.fromBlocks A₀.quatToComplex B₀.quatToComplex
        C₀.quatToComplex D₀.quatToComplex).charpoly := by
    rw [harrow, quatToComplex_reindex, Matrix.charpoly_reindex,
      ← reindex_sumSumSumComm_quatToComplex_fromBlocks, Matrix.charpoly_reindex]
  let lhsP : Polynomial ℂ := (quatArrow α w dn).quatToComplex.charpoly
  let rhsP : Polynomial ℂ :=
    ((Polynomial.X - Polynomial.C (dn : ℂ)) *
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : ℂ)) -
      ∑ i : Fin n, Polynomial.C ((‖w i‖ ^ 2 : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j : ℂ))) ^ 2
  change lhsP = rhsP
  by_contra hne
  have hsub : lhsP - rhsP ≠ 0 := sub_ne_zero.mpr hne
  let bound : ℝ := 1 + ∑ i : Fin n, |α i|
  have heval : ∀ k : ℕ, (lhsP - rhsP).eval (((bound + k : ℝ) : ℂ)) = 0 := by
    intro k
    let t : ℝ := bound + k
    have ht_gt : ∀ i : Fin n, α i < t := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j ↦ |α j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
      have := le_abs_self (α i); have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp [t, bound]; linarith
    have ht_ne : ∀ i : Fin n, (t : ℂ) - (α i : ℂ) ≠ 0 := fun i h ↦
      (ht_gt i).ne (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [lhsP, hchar_blocks, Matrix.eval_charpoly]
    let d_diag : Fin n ⊕ Fin n → ℂ :=
      Sum.elim (fun i ↦ ((t - α i : ℝ) : ℂ)) (fun i ↦ ((t - α i : ℝ) : ℂ))
    have hmat :
        Matrix.scalar ((Fin n ⊕ Fin n) ⊕ (Fin 1 ⊕ Fin 1)) (t : ℂ) -
          Matrix.fromBlocks A₀.quatToComplex B₀.quatToComplex
            C₀.quatToComplex D₀.quatToComplex =
        Matrix.fromBlocks (diagonal d_diag) (-B₀.quatToComplex) (-C₀.quatToComplex)
          (((t - dn : ℝ) : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)) := by
      have hD₀ : D₀.quatToComplex =
          ((dn : ℝ) : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
        ext (a | a) (b | b) <;> simp [D₀, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b,
          Quaternion.cFst_coe, Quaternion.cSnd_coe]
      rw [show A₀.quatToComplex = diagonal (Sum.elim (fun i ↦ (α i : ℂ)) (fun i ↦ (α i : ℂ)))
        from quatToComplex_diagonal_real' α, hD₀]
      ext (r | r) (s | s)
      · rcases r with a | a <;> rcases s with b | b <;> by_cases hab : a = b <;>
          simp [Matrix.scalar_apply, d_diag, hab]
      · simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply]
      · rcases r with a | a <;> rcases s with b | b <;> by_cases hab : a = b <;>
          simp [Matrix.scalar_apply, hab]
    rw [hmat]
    let d_inv : Fin n ⊕ Fin n → ℂ := fun s ↦ (d_diag s)⁻¹
    have hd_mul : diagonal d_inv * diagonal d_diag = 1 := by
      rw [diagonal_mul_diagonal]
      ext s t; by_cases hst : s = t
      · subst hst
        simp [d_inv, show d_diag s ≠ 0 by rcases s with i | i <;> simpa [d_diag] using ht_ne i]
      · simp [hst]
    let : Invertible (diagonal d_diag) := invertibleOfLeftInverse _ (diagonal d_inv) hd_mul
    rw [Matrix.det_fromBlocks₁₁]
    let R : Matrix (Fin n) (Fin n) ℍ[ℝ] := diagonal (fun i ↦ (((t - α i)⁻¹ : ℝ) : ℍ[ℝ]))
    have hinv_diag : ⅟(diagonal d_diag) = R.quatToComplex := by
      change diagonal d_inv = R.quatToComplex; rw [quatToComplex_diagonal_real']
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [d_inv, d_diag, hij]
    have hCRBc : C₀.quatToComplex * R.quatToComplex * B₀.quatToComplex =
        ((∑ i : Fin n, ‖w i‖ ^ 2 / (t - α i) : ℝ) : ℂ) •
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
      have hCRB : C₀ * R * B₀ =
          Matrix.of fun _ _ : Fin 1 ↦ ((∑ i : Fin n, ‖w i‖ ^ 2 / (t - α i) : ℝ) : ℍ[ℝ]) := by
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, C₀, R, B₀, of_apply, diagonal_apply,
          ← Quaternion.algebraMap_def, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single m (fun l _ hl ↦ by simp [hl]) (by simp)]
        simp only [↓reduceIte]
        rw [← Algebra.commutes ((t - α m)⁻¹) (star (w m)), mul_assoc, Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, ← sq, Quaternion.algebraMap_def, ← Quaternion.coe_mul,
          mul_comm (t - α m)⁻¹, ← div_eq_mul_inv]
      rw [← quatToComplex_mul, ← quatToComplex_mul, hCRB]
      ext (a | a) (b | b) <;> simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b,
        Quaternion.cFst_coe, Quaternion.cSnd_coe]
    have hschur :
        (((t - dn : ℝ) : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) -
            (-C₀.quatToComplex) * ⅟(diagonal d_diag) * (-B₀.quatToComplex)) =
          ((t - dn - ∑ i : Fin n, ‖w i‖ ^ 2 / (t - α i) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
      rw [hinv_diag, show (-C₀.quatToComplex) * R.quatToComplex * (-B₀.quatToComplex) =
          C₀.quatToComplex * R.quatToComplex * B₀.quatToComplex by simp, hCRBc, ← sub_smul]
      push_cast; ring_nf
    rw [hschur, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_diagonal,
      Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin]
    have hprod_mul :
        (∏ i : Fin n, ((t - α i : ℝ) : ℂ)) *
            ((t - dn - ∑ i : Fin n, ‖w i‖ ^ 2 / (t - α i) : ℝ) : ℂ) =
          (((t : ℂ) - (dn : ℂ)) * ∏ i : Fin n, ((t : ℂ) - (α i : ℂ)) -
            ∑ i : Fin n, ((‖w i‖ ^ 2 : ℝ) : ℂ) *
              ∏ j ∈ Finset.univ.erase i, ((t : ℂ) - (α j : ℂ))) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sum]
      simp only [Complex.ofReal_div, Complex.ofReal_pow, mul_sub, Finset.mul_sum]
      have hterm (i : Fin n) :
          (∏ j : Fin n, ((t : ℂ) - (α j : ℂ))) * (((‖w i‖ : ℂ) ^ 2) / ((t : ℂ) - (α i : ℂ))) =
            ((‖w i‖ : ℂ) ^ 2) * ∏ j ∈ Finset.univ.erase i, ((t : ℂ) - (α j : ℂ)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((t : ℂ) - (α j : ℂ)))
          (Finset.mem_univ i)]
        field_simp [ht_ne i]
      simp_rw [Complex.ofReal_sub, hterm]; ring
    have hrhs_ev : rhsP.eval ((bound + k : ℝ) : ℂ) =
        (((t : ℂ) - (dn : ℂ)) * ∏ i : Fin n, ((t : ℂ) - (α i : ℂ)) -
          ∑ i : Fin n, ((‖w i‖ ^ 2 : ℝ) : ℂ) *
            ∏ j ∈ Finset.univ.erase i, ((t : ℂ) - (α j : ℂ))) ^ 2 := by
      dsimp only [rhsP, t]
      rw [← Polynomial.coe_evalRingHom ((bound + k : ℝ) : ℂ), map_pow, map_sub, map_mul, map_sub,
        map_prod, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [hrhs_ev, ← hprod_mul]
    simp only [Complex.ofReal_sub, d_diag, Sum.elim_inl, Sum.elim_inr]; ring
  let f : ℕ → ℂ := fun k ↦ ((bound + k : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun a b hab ↦
    Nat.cast_injective (by linarith [Complex.ofReal_injective hab] : (a : ℝ) = b)
  exact (Set.infinite_range_of_injective hf_inj)
    (((lhsP - rhsP).roots.toFinset.finite_toSet).subset (by
      rintro _ ⟨k, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr (heval k))))

end ArrowMatrix

/-! ### 4. Interlacing residue weights -/

section ResidueWeights

private lemma prod_X_sub_C_natDegree {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree = s.card := by
  rw [Polynomial.natDegree_prod' _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
    simp [Polynomial.monic_X_sub_C])]
  simp

private lemma prod_X_sub_C_monic {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma monic_real_poly_sq_eq_iff {P Q : Polynomial ℝ} (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : P.natDegree = Q.natDegree) :
    (P.map (algebraMap ℝ ℂ)) ^ 2 = (Q.map (algebraMap ℝ ℂ)) ^ 2 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmul : (P.map (algebraMap ℝ ℂ) - Q.map (algebraMap ℝ ℂ)) *
      (P.map (algebraMap ℝ ℂ) + Q.map (algebraMap ℝ ℂ)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact Polynomial.map_injective _ (algebraMap ℝ ℂ).injective (sub_eq_zero.mp h1)
  · have hPm := hP.map (algebraMap ℝ ℂ)
    have hQm := hQ.map (algebraMap ℝ ℂ)
    have hdegm : (P.map (algebraMap ℝ ℂ)).natDegree = (Q.map (algebraMap ℝ ℂ)).natDegree := by
      rw [hP.natDegree_map, hQ.natDegree_map, hdeg]
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (Q.map (algebraMap ℝ ℂ)).natDegree) h2
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, ← hdegm, ← Polynomial.leadingCoeff,
      hPm.leadingCoeff, hdegm, ← Polynomial.leadingCoeff, hQm.leadingCoeff] at hc
    norm_num at hc

private lemma exists_reduced_interlacing :
    ∀ {n : ℕ} {μ : Fin (n + 1) → ℝ} {α : Fin n → ℝ} {dn : ℝ},
      Antitone μ → Antitone α → (∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc) →
      ∑ i : Fin n, α i + dn = ∑ j : Fin (n + 1), μ j →
      ∃ (r : ℕ) (b : Fin r → ℝ) (μ' : Fin (r + 1) → ℝ) (q : Polynomial ℝ),
        StrictAnti b ∧ Antitone μ' ∧ q.Monic ∧
        Finset.univ.image b = Finset.univ.image α ∧
        (∀ s : Fin r, μ' s.succ ≤ b s ∧ b s ≤ μ' s.castSucc) ∧
        (∑ s : Fin r, b s + dn = ∑ t : Fin (r + 1), μ' t) ∧
        (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (μ j))) =
          q * ∏ t : Fin (r + 1), (Polynomial.X - Polynomial.C (μ' t)) ∧
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) =
          q * ∏ s : Fin r, (Polynomial.X - Polynomial.C (b s))
  | n, μ, α, dn, hμ, hα, hint, htrace => by
    classical
    by_cases hstrict : StrictAnti α
    · exact ⟨n, α, μ, 1, hstrict, hμ, Polynomial.monic_one, rfl, hint, htrace,
        (one_mul _).symm, (one_mul _).symm⟩
    · have hex : ∃ k : Fin n, ∃ hk : k.val + 1 < n, α k = α ⟨k.val + 1, hk⟩ := by
        have hnot : ¬ ∀ i j : Fin n, i < j → α j < α i := hstrict
        push Not at hnot
        obtain ⟨i, j, hij, hle⟩ := hnot
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        have hj_lt : j.val < n := j.isLt
        have hi1_lt : i.val + 1 < n := lt_of_le_of_lt hij' hj_lt
        let i1 : Fin n := ⟨i.val + 1, hi1_lt⟩
        have h1 : α i1 ≤ α i := hα (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
        have h2 : α i ≤ α i1 := hle.trans (hα (Fin.mk_le_mk.mpr hij'))
        exact ⟨i, hi1_lt, le_antisymm h2 h1⟩
      obtain ⟨k, hk, heq_k⟩ := hex
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have heq_k' : α k = α ⟨k.val + 1, hk⟩ := heq_k
      let k1 : Fin (m + 1) := ⟨k.val + 1, hk⟩
      have hk1_eq : k1.castSucc = k.succ := Fin.ext rfl
      have hμ_eq : μ k.succ = α k :=
        le_antisymm (hint k).1 (hk1_eq ▸ heq_k'.symm ▸ (hint k1).2)
      let α' : Fin m → ℝ := α ∘ k.succAbove
      let μ'' : Fin (m + 1) → ℝ := μ ∘ k.succ.succAbove
      have hα' : Antitone α' := hα.comp_monotone (Fin.strictMono_succAbove k).monotone
      have hμ'' : Antitone μ'' := hμ.comp_monotone (Fin.strictMono_succAbove k.succ).monotone
      have hint' : ∀ i : Fin m, μ'' i.succ ≤ α' i ∧ α' i ≤ μ'' i.castSucc := by
        intro i
        by_cases hik : i.castSucc < k
        · have hik' : i.val < k.val := Fin.lt_def.mp hik
          have hs1 : k.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt k i hik
          have hs2 : k.succ.succAbove i.castSucc = i.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt k.succ i.castSucc (Fin.mk_lt_mk.mpr (by dsimp; omega))
          have hs3 : k.succ.succAbove i.succ = i.succ.castSucc :=
            Fin.succAbove_of_castSucc_lt k.succ i.succ (Fin.mk_lt_mk.mpr (by dsimp; omega))
          simpa only [α', μ'', Function.comp_apply, hs1, hs2, hs3, Fin.succ_castSucc] using
            hint i.castSucc
        · have hik' : k ≤ i.castSucc := not_lt.mp hik
          have hik_nat : k.val ≤ i.val := Fin.le_def.mp hik'
          have hs1 : k.succAbove i = i.succ := Fin.succAbove_of_le_castSucc k i hik'
          have hs3 : k.succ.succAbove i.succ = i.succ.succ :=
            Fin.succAbove_of_le_castSucc k.succ i.succ (Fin.succ_le_succ_iff.mpr hik')
          refine ⟨by simpa only [α', μ'', Function.comp_apply, hs1, hs3] using (hint i.succ).1, ?_⟩
          rcases hik_nat.eq_or_lt with heq_ik | hlt_ik
          · have hs2 : k.succ.succAbove i.castSucc = k.castSucc := by
              rw [Fin.succAbove_of_castSucc_lt k.succ i.castSucc
                (Fin.mk_lt_mk.mpr (by dsimp; omega))]
              exact Fin.ext (by dsimp; omega)
            have hi_eq : i.succ = k1 := Fin.ext (by dsimp [k1]; omega)
            simpa only [α', μ'', Function.comp_apply, hs1, hs2, hi_eq, heq_k'] using (hint k).2
          · have hs2 : k.succ.succAbove i.castSucc = i.succ.castSucc :=
              Fin.succAbove_of_le_castSucc k.succ i.castSucc (Fin.mk_le_mk.mpr (by dsimp; omega))
            simpa only [α', μ'', Function.comp_apply, hs1, hs2] using (hint i.succ).2
      have htrace' : ∑ i : Fin m, α' i + dn = ∑ j : Fin (m + 1), μ'' j := by
        have h1 := Fin.sum_univ_succAbove α k
        have h2 := Fin.sum_univ_succAbove μ k.succ
        dsimp [α', μ'']
        rw [hμ_eq] at h2
        linarith
      obtain ⟨r, b, μ', q', hb, hμ', hq', himg', hinter', htr', hprodμ', hprodα'⟩ :=
        exists_reduced_interlacing hμ'' hα' hint' htrace'
      refine ⟨r, b, μ', (Polynomial.X - Polynomial.C (α k)) * q', hb, hμ',
        (Polynomial.monic_X_sub_C _).mul hq', ?_, hinter', htr', ?_, ?_⟩
      · rw [himg']
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, α', Function.comp_apply]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨k.succAbove i, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
        by_cases hjk : j = k
        · have hk1_mem : k.succAbove ⟨k.val, by omega⟩ = k1 := by
            rw [Fin.succAbove_of_le_castSucc k ⟨k.val, by omega⟩ (Fin.le_def.mpr le_rfl)]; rfl
          exact ⟨⟨k.val, by omega⟩, by rw [hk1_mem, ← heq_k', ← hjk, hj]⟩
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
          exact ⟨i, hj⟩
      · rw [Fin.prod_univ_succAbove (fun j ↦ Polynomial.X - Polynomial.C (μ j)) k.succ,
          hμ_eq, show (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (μ (k.succ.succAbove i)))) =
            ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (μ'' j)) from rfl, hprodμ', mul_assoc]
      · rw [Fin.prod_univ_succAbove (fun i ↦ Polynomial.X - Polynomial.C (α i)) k,
          show (∏ i : Fin m, (Polynomial.X - Polynomial.C (α (k.succAbove i)))) =
            ∏ i : Fin m, (Polynomial.X - Polynomial.C (α' i)) from rfl, hprodα', mul_assoc]

private lemma residue_weights_nonneg {r : ℕ} {b : Fin r → ℝ} {μ' : Fin (r + 1) → ℝ}
    (hb : StrictAnti b) (hμ' : Antitone μ')
    (hinter : ∀ s : Fin r, μ' s.succ ≤ b s ∧ b s ≤ μ' s.castSucc) (s : Fin r) :
    0 ≤ -(∏ t : Fin (r + 1), (b s - μ' t)) / ∏ t ∈ Finset.univ.erase s, (b s - b t) := by
  let L := Finset.univ.filter fun t : Fin r ↦ t < s
  let U := Finset.univ.filter fun t : Fin r ↦ s < t
  have hpart : Finset.univ.erase s = L ∪ U := by
    ext t
    rw [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, and_true, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L U :=
    Finset.disjoint_left.mpr fun _ htL htU ↦
      lt_asymm (Finset.mem_filter.mp htL).2 (Finset.mem_filter.mp htU).2
  have hL_card : L.card = s.val := by
    rw [show L = Finset.Iio s from by ext; simp [L], Fin.card_Iio]
  have hneg_L : (-1 : ℝ) ^ s.val * ∏ t ∈ L, (b s - b t) = ∏ t ∈ L, (b t - b s) := by
    rw [← hL_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hdenom_pos : 0 < (-1 : ℝ) ^ s.val * ∏ t ∈ Finset.univ.erase s, (b s - b t) := by
    rw [hpart, Finset.prod_union hdisj, ← mul_assoc, hneg_L]
    exact mul_pos (Finset.prod_pos fun t ht ↦ sub_pos.mpr (hb (Finset.mem_filter.mp ht).2))
      (Finset.prod_pos fun t ht ↦ sub_pos.mpr (hb (Finset.mem_filter.mp ht).2))
  let L' := Finset.univ.filter fun k : Fin (r + 1) ↦ k ≤ s.castSucc
  let U' := Finset.univ.filter fun k : Fin (r + 1) ↦ s.castSucc < k
  have hpart' : (Finset.univ : Finset (Fin (r + 1))) = L' ∪ U' := by
    ext k; simp [L', U', le_or_gt]
  have hdisj' : Disjoint L' U' :=
    Finset.disjoint_left.mpr fun _ hkL hkU ↦
      not_le_of_gt (Finset.mem_filter.mp hkU).2 (Finset.mem_filter.mp hkL).2
  have hL'_card : L'.card = s.val + 1 := by
    rw [show L' = Finset.Iic s.castSucc from by ext; simp [L'], Fin.card_Iic]; rfl
  have hneg_L' : (-1 : ℝ) ^ (s.val + 1) * ∏ k ∈ L', (b s - μ' k) = ∏ k ∈ L', (μ' k - b s) := by
    rw [← hL'_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hnum_nonneg : 0 ≤ (-1 : ℝ) ^ (s.val + 1) * ∏ k : Fin (r + 1), (b s - μ' k) := by
    rw [hpart', Finset.prod_union hdisj', ← mul_assoc, hneg_L']
    exact mul_nonneg
      (Finset.prod_nonneg fun k hk ↦
        sub_nonneg.mpr ((hinter s).2.trans (hμ' (Finset.mem_filter.mp hk).2)))
      (Finset.prod_nonneg fun k hk ↦
        sub_nonneg.mpr ((hμ' (Fin.mk_le_mk.mpr
          (Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2))).trans (hinter s).1))
  have hpow_ne : ((-1 : ℝ) ^ s.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show -(∏ t : Fin (r + 1), (b s - μ' t)) / ∏ t ∈ Finset.univ.erase s, (b s - b t) =
      ((-1 : ℝ) ^ (s.val + 1) * ∏ t : Fin (r + 1), (b s - μ' t)) /
        ((-1 : ℝ) ^ s.val * ∏ t ∈ Finset.univ.erase s, (b s - b t)) by
    rw [pow_succ, mul_assoc, mul_div_mul_left _ _ hpow_ne]; ring]
  exact div_nonneg hnum_nonneg hdenom_pos.le

private lemma reduced_poly_eval_at {r : ℕ} (b : Fin r → ℝ) (dn : ℝ) (wV : Fin r → ℝ) (s : Fin r) :
    ((Polynomial.X - Polynomial.C dn) * (∏ t : Fin r, (Polynomial.X - Polynomial.C (b t))) -
        ∑ t : Fin r, Polynomial.C (wV t) *
          ∏ u ∈ Finset.univ.erase t, (Polynomial.X - Polynomial.C (b u))).eval (b s) =
      -wV s * ∏ u ∈ Finset.univ.erase s, (b s - b u) := by
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod]
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp), mul_zero, zero_sub,
    ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single s
      (fun t _ ht ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ s⟩)
          (sub_self (b s)), mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  ring

private lemma reduced_poly_eq_iff {r : ℕ} {b : Fin r → ℝ} {μ' : Fin (r + 1) → ℝ} {dn : ℝ}
    (hb : StrictAnti b) (htrace : ∑ s : Fin r, b s + dn = ∑ t : Fin (r + 1), μ' t)
    (wV : Fin r → ℝ) :
    (Polynomial.X - Polynomial.C dn) * (∏ s : Fin r, (Polynomial.X - Polynomial.C (b s))) -
        ∑ s : Fin r, Polynomial.C (wV s) *
          ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t)) =
      ∏ t : Fin (r + 1), (Polynomial.X - Polynomial.C (μ' t)) ↔
      ∀ s : Fin r, wV s =
        -(∏ t : Fin (r + 1), (b s - μ' t)) / ∏ t ∈ Finset.univ.erase s, (b s - b t) := by
  let L_red :=
    (Polynomial.X - Polynomial.C dn) * (∏ s : Fin r, (Polynomial.X - Polynomial.C (b s))) -
      ∑ s : Fin r, Polynomial.C (wV s) *
        ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t))
  let R_red := ∏ t : Fin (r + 1), (Polynomial.X - Polynomial.C (μ' t))
  change L_red = R_red ↔ _
  constructor
  · intro hLR s
    have hev := congrArg (Polynomial.eval (b s)) hLR
    rw [reduced_poly_eval_at, show R_red.eval (b s) = ∏ t : Fin (r + 1), (b s - μ' t) by
      simp [R_red, Polynomial.eval_prod]] at hev
    have hdenom_ne : ∏ t ∈ Finset.univ.erase s, (b s - b t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht ↦
        sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp ht).1 (hb.injective h.symm))
    rw [eq_div_iff hdenom_ne]; linarith
  · intro hw
    cases r with
    | zero =>
      have hdn : dn = μ' 0 := by simpa using htrace
      simp [L_red, R_red, hdn]
    | succ m =>
      let D : Polynomial ℝ := L_red - R_red
      have hD_eval : ∀ s : Fin (m + 1), D.eval (b s) = 0 := fun s ↦ by
        have hdenom_ne : ∏ t ∈ Finset.univ.erase s, (b s - b t) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht ↦
            sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp ht).1 (hb.injective h.symm))
        have hR_ev : R_red.eval (b s) = ∏ t : Fin (m + 1 + 1), (b s - μ' t) := by
          simp [R_red, Polynomial.eval_prod]
        rw [Polynomial.eval_sub, reduced_poly_eval_at, hR_ev, hw s]
        field_simp [hdenom_ne]; ring
      have hD_coeff : ∀ k : ℕ, m + 1 ≤ k → D.coeff k = 0 := by
        intro k hk
        let Q₀ := (Polynomial.X - Polynomial.C dn) *
          ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (b s))
        let Q₁ := ∑ s : Fin (m + 1), Polynomial.C (wV s) *
          ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t))
        have hQ₁_coeff : Q₁.coeff k = 0 := by
          dsimp [Q₁]; rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
          rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem (Finset.mem_univ s),
            Finset.card_univ, Fintype.card_fin]; omega
        have hQ₀_deg : Q₀.natDegree = m + 1 + 1 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero dn)
            (prod_X_sub_C_monic _ _).ne_zero, Polynomial.natDegree_X_sub_C,
            prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin, add_comm]
        have hR_deg' : R_red.natDegree = m + 1 + 1 := by
          dsimp [R_red]; rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
        rcases Nat.lt_or_eq_of_le hk with hgt | rfl
        · rcases Nat.lt_or_eq_of_le hgt with hk_gt | rfl
          · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hQ₁_coeff, sub_zero,
              Polynomial.coeff_eq_zero_of_natDegree_lt (hQ₀_deg.symm ▸ hk_gt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg'.symm ▸ hk_gt), sub_zero]
          · have hQ₀_m : Q₀.Monic := (Polynomial.monic_X_sub_C dn).mul (prod_X_sub_C_monic _ _)
            have hR_m : R_red.Monic := prod_X_sub_C_monic _ _
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hQ₁_coeff, sub_zero,
              show (m + 1).succ = m + 1 + 1 from rfl, ← hQ₀_deg, ← Polynomial.leadingCoeff,
              hQ₀_m.leadingCoeff, hQ₀_deg, ← hR_deg', ← Polynomial.leadingCoeff, hR_m.leadingCoeff,
              sub_self]
        · let P_b := ∏ s : Fin (m + 1), (Polynomial.X - Polynomial.C (b s))
          have hPb_coeff_r : P_b.coeff (m + 1) = 1 := by
            have hdeg : P_b.natDegree = m + 1 := by
              dsimp [P_b]; rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
            rw [← hdeg, ← Polynomial.leadingCoeff]
            exact (prod_X_sub_C_monic Finset.univ b).leadingCoeff
          have hPb_coeff_pred : P_b.coeff m = -∑ s : Fin (m + 1), b s := by
            simpa [P_b, Finset.card_univ] using
              Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ b (by simp)
          have hQ₀_coeff_r : Q₀.coeff (m + 1) = -(∑ s : Fin (m + 1), b s + dn) := by
            rw [show Q₀ = Polynomial.X * P_b - Polynomial.C dn * P_b by dsimp [Q₀, P_b]; ring,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
              hPb_coeff_pred, hPb_coeff_r]; ring
          have hR_coeff_r : R_red.coeff (m + 1) = -∑ t : Fin (m + 1 + 1), μ' t := by
            simpa [R_red, Finset.card_univ] using
              Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (m + 1 + 1))) μ'
                (by simp)
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hQ₁_coeff, sub_zero, hQ₀_coeff_r,
            hR_coeff_r, htrace, sub_self]
      by_contra hD_ne
      have hD_ne' : D ≠ 0 := sub_ne_zero.mpr hD_ne
      have hD_deg_lt : D.natDegree < m + 1 := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne' (hD_coeff D.natDegree (not_lt.mp hge))
      let S_b := Finset.univ.image b
      have hSb_card : S_b.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hb.injective, Finset.card_fin]
      have hSb_sub : S_b.val ≤ D.roots := by
        rw [Multiset.le_iff_subset S_b.nodup]
        intro a ha
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
        exact (Polynomial.mem_roots hD_ne').mpr (hD_eval s)
      have hcard_le := (Multiset.card_le_card hSb_sub).trans (Polynomial.card_roots' D)
      rw [Finset.card_val, hSb_card] at hcard_le
      exact not_lt_of_ge hcard_le hD_deg_lt

/-- **Interlacing residue weights**: given antitone `μ : Fin (n + 1) → ℝ`, antitone `α : Fin n → ℝ`,
and `dn : ℝ` satisfying the Cauchy interlacing inequalities and trace identity, there exist
nonnegative residue weights `c` on `V = Finset.univ.image α` such that `quatArrow α w dn` lies in
the unitary orbit of `μ` if and only if each block squared norm `∑ i ∈ I_a, ‖w i‖ ^ 2` equals
`c a`. -/
theorem exists_nonneg_weights_charpoly_quatArrow_eq_iff {n : ℕ}
    {μ : Fin (n + 1) → ℝ} {α : Fin n → ℝ} {dn : ℝ}
    (hμ : Antitone μ) (hα : Antitone α)
    (hint : ∀ i : Fin n, μ i.succ ≤ α i ∧ α i ≤ μ i.castSucc)
    (htrace : ∑ i : Fin n, α i + dn = ∑ j : Fin (n + 1), μ j) :
    ∃ c : {a : ℝ // a ∈ Finset.univ.image α} → ℝ, (∀ a, 0 ≤ c a) ∧
      ∀ w : Fin n → ℍ[ℝ],
        (quatArrow α w dn).quatToComplex.charpoly =
            ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (μ j : ℂ)) ^ 2 ↔
          ∀ a : {a : ℝ // a ∈ Finset.univ.image α},
            ∑ i ∈ Finset.univ.filter (fun i ↦ α i = a.val), ‖w i‖ ^ 2 = c a := by
  classical
  obtain ⟨r, b, μ', q, hb, hμ', hq_monic, himg, hinter, htrace_red, hprodμ, hprodα⟩ :=
    exists_reduced_interlacing hμ hα hint htrace
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  let V : Finset ℝ := Finset.univ.image α
  have hb_mem : ∀ s : Fin r, b s ∈ V := fun s ↦ by
    dsimp [V]; rw [← himg]; exact Finset.mem_image_of_mem b (Finset.mem_univ s)
  have hb_surj : ∀ a : V, ∃ s : Fin r, b s = a.val := fun a ↦ by
    have ha : a.val ∈ Finset.univ.image α := a.property; rw [← himg] at ha
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ha; exact ⟨s, hs⟩
  let sOf : V → Fin r := fun a ↦ Classical.choose (hb_surj a)
  have hsOf_spec : ∀ a : V, b (sOf a) = a.val := fun a ↦ Classical.choose_spec (hb_surj a)
  let c : V → ℝ := fun a ↦
    -(∏ t : Fin (r + 1), (b (sOf a) - μ' t)) / ∏ t ∈ Finset.univ.erase (sOf a), (b (sOf a) - b t)
  refine ⟨c, fun a ↦ residue_weights_nonneg hb hμ' hinter (sOf a), fun w ↦ ?_⟩
  let P₁ : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C dn) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
  let P₂ : Polynomial ℝ := ∑ i : Fin n, Polynomial.C (‖w i‖ ^ 2) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))
  let L_R : Polynomial ℝ := P₁ - P₂
  let R_R : Polynomial ℝ := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (μ j))
  have hP₁_monic : P₁.Monic := (Polynomial.monic_X_sub_C dn).mul (prod_X_sub_C_monic _ _)
  have hP₁_deg : P₁.natDegree = n + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero dn) (prod_X_sub_C_monic _ _).ne_zero,
      Polynomial.natDegree_X_sub_C, prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin,
      add_comm]
  have hP₂_deg_lt : P₂.degree < P₁.degree := by
    rw [Polynomial.degree_eq_natDegree hP₁_monic.ne_zero, hP₁_deg]
    refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦ ?_).trans_lt
      (Nat.lt_succ_self n)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, prod_X_sub_C_natDegree,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le n 1
  have hL_monic : L_R.Monic := hP₁_monic.sub_of_left hP₂_deg_lt
  have hL_deg : L_R.natDegree = n + 1 := by
    have hdeg_eq : L_R.degree = P₁.degree := Polynomial.degree_sub_eq_left_of_degree_lt hP₂_deg_lt
    rw [Polynomial.degree_eq_natDegree hL_monic.ne_zero,
      Polynomial.degree_eq_natDegree hP₁_monic.ne_zero] at hdeg_eq
    exact (WithBot.coe_injective hdeg_eq).trans hP₁_deg
  have hR_deg : R_R.natDegree = n + 1 := by
    dsimp [R_R]; rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
  have hL_map : (L_R.map (algebraMap ℝ ℂ)) ^ 2 = (quatArrow α w dn).quatToComplex.charpoly := by
    rw [charpoly_quatToComplex_arrow]
    simp only [L_R, P₁, P₂, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sum, Complex.coe_algebraMap]
  have hR_map : (R_R.map (algebraMap ℝ ℂ)) ^ 2 =
      ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (μ j : ℂ)) ^ 2 := by
    simp only [R_R, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Finset.prod_pow, Complex.coe_algebraMap]
  rw [← hL_map, ← hR_map,
    monic_real_poly_sq_eq_iff hL_monic (prod_X_sub_C_monic _ _) (hL_deg.trans hR_deg.symm)]
  let wV : Fin r → ℝ := fun s ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ α i = b s), ‖w i‖ ^ 2
  let sIdx : Fin n → Fin r := fun i ↦ sOf ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩
  have hsIdx : ∀ i : Fin n, b (sIdx i) = α i := fun i ↦ hsOf_spec _
  have herase : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))) =
        q * ∏ t ∈ Finset.univ.erase (sIdx i), (Polynomial.X - Polynomial.C (b t)) := fun i ↦ by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (α i))
    rw [Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (α j))
      (Finset.mem_univ i), hprodα, mul_left_comm, ← hsIdx i,
      Finset.mul_prod_erase Finset.univ (fun t ↦ Polynomial.X - Polynomial.C (b t))
        (Finset.mem_univ (sIdx i))]
  have hP₂_eq : P₂ = q * ∑ s : Fin r, Polynomial.C (wV s) *
      ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t)) := by
    have hfib : ∑ s : Fin r, ∑ i ∈ Finset.univ.filter (fun i ↦ sIdx i = s),
          Polynomial.C (‖w i‖ ^ 2) *
            (q * ∏ t ∈ Finset.univ.erase (sIdx i), (Polynomial.X - Polynomial.C (b t))) =
        ∑ i : Fin n, Polynomial.C (‖w i‖ ^ 2) *
          (q * ∏ t ∈ Finset.univ.erase (sIdx i), (Polynomial.X - Polynomial.C (b t))) :=
      Finset.sum_fiberwise Finset.univ sIdx _
    dsimp [P₂]; simp_rw [herase, ← hfib]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ sIdx i = s) =
        Finset.univ.filter (fun i : Fin n ↦ α i = b s) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by rw [← hsIdx i, h], fun h ↦ hb.injective ((hsIdx i).trans h)⟩
    rw [hfilt, show ∑ i ∈ Finset.univ.filter (fun i ↦ α i = b s), Polynomial.C (‖w i‖ ^ 2) *
          (q * ∏ t ∈ Finset.univ.erase (sIdx i), (Polynomial.X - Polynomial.C (b t))) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ α i = b s), q * (Polynomial.C (‖w i‖ ^ 2) *
          ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t))) from
      Finset.sum_congr rfl fun i hi ↦ by
        rw [show sIdx i = s from hb.injective ((hsIdx i).trans (Finset.mem_filter.mp hi).2)]
        ring]
    rw [← Finset.mul_sum, ← Finset.sum_mul,
      show wV s = ∑ i ∈ Finset.univ.filter (fun i ↦ α i = b s), ‖w i‖ ^ 2 from rfl, map_sum]
  have hL_eq : L_R = q * ((Polynomial.X - Polynomial.C dn) *
      (∏ s : Fin r, (Polynomial.X - Polynomial.C (b s))) -
      ∑ s : Fin r, Polynomial.C (wV s) *
        ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (b t))) := by
    dsimp [L_R, P₁]; rw [hprodα, hP₂_eq]; ring
  rw [hL_eq, hprodμ, mul_right_inj' hq_ne, reduced_poly_eq_iff hb htrace_red wV]
  exact ⟨fun h a ↦ by dsimp [c]; simpa [wV, hsOf_spec a] using h (sOf a), fun h s ↦ by
    have ha := h ⟨b s, hb_mem s⟩
    dsimp [c] at ha
    simpa [wV, show sOf ⟨b s, hb_mem s⟩ = s from hb.injective (hsOf_spec _)] using ha⟩

end ResidueWeights

end Matrix
