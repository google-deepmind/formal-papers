module

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Basic
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Univariate
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.UnivariateJacobi

/-!
# Classical Multivariate Hermite, Laguerre, and Jacobi Polynomials and Transition Formulas

This module defines the multivariate Hermite, Laguerre, and Jacobi polynomials via
`MvPolynomial.multivariateMonicPoly` and establishes their exact transition formulas with Schur
polynomials (`TauCeti.diagramSchurPoly`) and elementary symmetric polynomials
(`MvPolynomial.esymm`).

## Main declarations

- **Classical multivariate families**:
  `MvPolynomial.multivariateHermite`, `MvPolynomial.multivariateHermite_def`,
  `MvPolynomial.multivariateHermite_bot`, `MvPolynomial.isSymmetric_multivariateHermite`,
  `MvPolynomial.multivariateLaguerre`, `MvPolynomial.multivariateLaguerre_def`,
  `MvPolynomial.multivariateLaguerre_bot`, `MvPolynomial.isSymmetric_multivariateLaguerre`,
  `MvPolynomial.multivariateJacobi`, `MvPolynomial.multivariateJacobi_def`,
  `MvPolynomial.multivariateJacobi_bot`, `MvPolynomial.isSymmetric_multivariateJacobi`.
- **Hermite, Laguerre, and Jacobi transitions**:
  `MvPolynomial.hermiteTransDet`, `MvPolynomial.hermitePsiCoeff`, `MvPolynomial.hermiteUpsCoeff`,
  `MvPolynomial.diagramSchurPoly_eq_sum_multivariateHermite`,
  `MvPolynomial.multivariateHermite_eq_sum_diagramSchurPoly`,
  `MvPolynomial.esymm_eq_sum_multivariateHermite_ones`, `MvPolynomial.laguerreTransDet`,
  `MvPolynomial.laguerrePsiCoeff`, `MvPolynomial.laguerreUpsCoeff`,
  `MvPolynomial.diagramSchurPoly_eq_sum_multivariateLaguerre`,
  `MvPolynomial.multivariateLaguerre_eq_sum_diagramSchurPoly`,
  `MvPolynomial.esymm_eq_sum_multivariateLaguerre_ones`, `MvPolynomial.jacobiPsiDet`,
  `MvPolynomial.jacobiUpsDet`, `MvPolynomial.jacobiPsiCoeff`, `MvPolynomial.jacobiUpsCoeff`,
  `MvPolynomial.diagramSchurPoly_eq_sum_multivariateJacobi`,
  `MvPolynomial.multivariateJacobi_eq_sum_diagramSchurPoly`.

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset MvPolynomial TauCeti
open scoped Polynomial

public section

namespace MvPolynomial

/-! ### Classical Multivariate Polynomial Families -/

section MultivariateClassicalDefs

/-- **Multivariate Hermite polynomial** $H_\mu^{(N)}(x_0, \dots, x_{n-1})$. -/
noncomputable def multivariateHermite {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ : YoungDiagram) : MvPolynomial (Fin n) K :=
  multivariateMonicPoly (Polynomial.monicScaledHermite N) n μ

/-- Definitional expansion of `MvPolynomial.multivariateHermite`. -/
theorem multivariateHermite_def {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ : YoungDiagram) :
    multivariateHermite N n μ = multivariateMonicPoly (Polynomial.monicScaledHermite N) n μ := (rfl)

@[simp]
theorem multivariateHermite_bot {K : Type*} [Field K] [CharZero K] (N : K) (n : ℕ) :
    multivariateHermite N n ⊥ = 1 :=
  multivariateMonicPoly_bot _ (Polynomial.monic_monicScaledHermite N)
    (Polynomial.natDegree_monicScaledHermite N) n

theorem isSymmetric_multivariateHermite {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ : YoungDiagram) : (multivariateHermite N n μ).IsSymmetric :=
  isSymmetric_multivariateMonicPoly _ n μ

/-- **Multivariate Laguerre polynomial** $L_\mu^{(N, \gamma)}(x_0, \dots, x_{n-1})$. -/
noncomputable def multivariateLaguerre {K : Type*} [Field K] [CharZero K] (N γ : K) (n : ℕ)
    (μ : YoungDiagram) : MvPolynomial (Fin n) K :=
  multivariateMonicPoly (Polynomial.monicScaledLaguerre N γ) n μ

/-- Definitional expansion of `MvPolynomial.multivariateLaguerre`. -/
theorem multivariateLaguerre_def {K : Type*} [Field K] [CharZero K] (N γ : K) (n : ℕ)
    (μ : YoungDiagram) :
    multivariateLaguerre N γ n μ =
      multivariateMonicPoly (Polynomial.monicScaledLaguerre N γ) n μ := (rfl)

@[simp]
theorem multivariateLaguerre_bot {K : Type*} [Field K] [CharZero K] {N : K} (hN : N ≠ 0) (γ : K)
    (n : ℕ) : multivariateLaguerre N γ n ⊥ = 1 :=
  multivariateMonicPoly_bot _ (Polynomial.monic_monicScaledLaguerre hN γ)
    (Polynomial.natDegree_monicScaledLaguerre hN γ) n

theorem isSymmetric_multivariateLaguerre {K : Type*} [Field K] [CharZero K] (N γ : K) (n : ℕ)
    (μ : YoungDiagram) : (multivariateLaguerre N γ n μ).IsSymmetric :=
  isSymmetric_multivariateMonicPoly _ n μ

/-- **Multivariate shifted Jacobi polynomial**
$J_\mu^{(\gamma_1, \gamma_2)}(x_0, \dots, x_{n-1})$. -/
noncomputable def multivariateJacobi (γ₁ γ₂ : ℝ) (n : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin n) ℝ :=
  multivariateMonicPoly (Polynomial.monicUnitJacobi γ₁ γ₂) n μ

/-- Definitional expansion of `MvPolynomial.multivariateJacobi`. -/
theorem multivariateJacobi_def (γ₁ γ₂ : ℝ) (n : ℕ) (μ : YoungDiagram) :
    multivariateJacobi γ₁ γ₂ n μ =
      multivariateMonicPoly (Polynomial.monicUnitJacobi γ₁ γ₂) n μ := (rfl)

@[simp]
theorem multivariateJacobi_bot {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (n : ℕ) :
    multivariateJacobi γ₁ γ₂ n ⊥ = 1 :=
  multivariateMonicPoly_bot _ (Polynomial.monic_monicUnitJacobi hγ₁ hγ₂)
    (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂) n

theorem isSymmetric_multivariateJacobi (γ₁ γ₂ : ℝ) (n : ℕ) (μ : YoungDiagram) :
    (multivariateJacobi γ₁ γ₂ n μ).IsSymmetric :=
  isSymmetric_multivariateMonicPoly _ n μ

end MultivariateClassicalDefs

/-! ### Shared determinant scaling, block stabilization, and Toeplitz helpers -/

section Helpers

private lemma betaNumber_sub_eq {n : ℕ} (μ ν : YoungDiagram) (j k : Fin n) :
    (μ.betaNumber n j : ℤ) - ν.betaNumber n k = (μ.rowLen j : ℤ) - ν.rowLen k - j + k := by
  have hj := j.isLt; have hk := k.isLt
  rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]; omega

private lemma prod_factorial_betaNumber_div {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    (∏ j : Fin n, (Nat.factorial (μ.betaNumber n j) : K)) /
        (∏ k : Fin n, (Nat.factorial (ν.betaNumber n k) : K)) =
      (μ.shiftedContentProd n : K) / (ν.shiftedContentProd n : K) := by
  have hq (ξ : YoungDiagram) (hξ : ξ.colLen 0 ≤ n) :
      (ξ.shiftedContentProd n : K) =
        ∏ j : Fin n, (Nat.factorial (ξ.betaNumber n j) : K) / (Nat.factorial (n - 1 - j) : K) := by
    have h1 := congrArg (algebraMap ℚ K) (YoungDiagram.cast_shiftedContentProd_eq_prod_fin hξ)
    simp only [map_intCast, map_prod, map_div₀, map_natCast] at h1
    refine h1.trans (prod_congr rfl fun j _ ↦ ?_)
    have hj := j.isLt; rw [YoungDiagram.betaNumber_def,
      show ξ.rowLen j + (n - 1 - j) = ξ.rowLen j + n - 1 - j by omega]
  rw [hq μ hμ, hq ν hν, prod_div_distrib, prod_div_distrib]
  have hden : (∏ j : Fin n, (Nat.factorial (n - 1 - j) : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hν_ne : (∏ j : Fin n, (Nat.factorial (ν.betaNumber n j) : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hden, hν_ne]

private lemma prod_gamma_betaNumber_div {n : ℕ} (γ : ℝ) {μ ν : YoungDiagram} :
    (∏ j : Fin n, Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1)) /
        (∏ k : Fin n, Real.Gamma ((ν.betaNumber n k : ℝ) + γ + 1)) =
      μ.shiftedGammaProd n γ / ν.shiftedGammaProd n γ := by
  have hg (ξ : YoungDiagram) :
      (∏ j : Fin n, Real.Gamma ((ξ.betaNumber n j : ℝ) + γ + 1)) = ξ.shiftedGammaProd n γ := by
    rw [YoungDiagram.shiftedGammaProd_def]
    refine prod_congr rfl fun j _ ↦ ?_
    have hj := j.isLt; rw [YoungDiagram.betaNumber_def]
    congr 1; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hg μ, hg ν]

private lemma prod_gamma_betaNumber_mul_factorial_div {n : ℕ} (γ : ℝ)
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    (∏ j : Fin n,
        Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1) * (Nat.factorial (μ.betaNumber n j) : ℝ)) /
        (∏ k : Fin n,
          Real.Gamma ((ν.betaNumber n k : ℝ) + γ + 1) * (Nat.factorial (ν.betaNumber n k) : ℝ)) =
      (μ.shiftedGammaProd n γ * μ.shiftedGammaProd n 0) /
        (ν.shiftedGammaProd n γ * ν.shiftedGammaProd n 0) := by
  simp_rw [prod_mul_distrib, mul_div_mul_comm, prod_gamma_betaNumber_div γ,
    prod_factorial_betaNumber_div hμ hν]
  rw [← YoungDiagram.shiftedGammaProd_zero_div_bot hμ,
    ← YoungDiagram.shiftedGammaProd_zero_div_bot hν]
  have hbot : (⊥ : YoungDiagram).shiftedGammaProd n 0 ≠ 0 :=
    (YoungDiagram.shiftedGammaProd_pos n (by norm_num) ⊥).ne'
  field_simp [hbot]

private lemma card_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    ν.card ≤ μ.card := by
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le h 0).trans hμ
  rw [YoungDiagram.card_eq_sum_range_rowLen ν hν_col, YoungDiagram.card_eq_sum_range_rowLen μ hμ]
  exact sum_le_sum fun i _ ↦ YoungDiagram.rowLen_le_of_le h i

private theorem det_betaNumber_block_reduce {F : ℤ → ℚ} (hF_neg : ∀ d < 0, F d = 0)
    (hF_zero : F 0 = 1) {μ ν : YoungDiagram} (hle : ν ≤ μ) {r : ℕ} (hμ : μ.colLen 0 ≤ r) :
    (Matrix.of fun j k : Fin r ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k)).det =
      (Matrix.of fun j k : Fin (μ.colLen 0) ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k)).det := by
  let c := μ.colLen 0
  let e : Fin c ⊕ Fin (r - c) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hμ))
  rw [← Matrix.det_submatrix_equiv_self e]
  let M : Matrix (Fin c ⊕ Fin (r - c)) (Fin c ⊕ Fin (r - c)) ℚ :=
    (Matrix.of fun j k : Fin r ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k)).submatrix e e
  have hM_blocks : M = Matrix.fromBlocks
      (Matrix.of fun j k : Fin c ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k))
      (M.submatrix Sum.inl Sum.inr) 0
      (Matrix.of fun j k : Fin (r - c) ↦ F ((k : ℤ) - j)) := by
    ext (j₁ | j₂) (k₁ | k₂)
    · simp [M, e]
    · simp [M]
    · have hj_val : (e (Sum.inr j₂) : ℕ) = c + j₂ := by simp [e]
      have hk_val : (e (Sum.inl k₁) : ℕ) = k₁ := by simp [e]
      have hμ0 : μ.rowLen (c + j₂) = 0 := by
        rw [← hj_val]; exact YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
      have hnot : (μ.rowLen (e (Sum.inr j₂)) : ℤ) - ν.rowLen (e (Sum.inl k₁)) -
          (e (Sum.inr j₂) : ℕ) + (e (Sum.inl k₁) : ℕ) < 0 := by
        rw [hj_val, hk_val, hμ0]
        have hk := k₁.isLt; have hν_nonneg : (0 : ℤ) ≤ ν.rowLen k₁ := Nat.cast_nonneg _
        omega
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      exact hF_neg _ hnot
    · have hj_val : (e (Sum.inr j₂) : ℕ) = c + j₂ := by simp [e]
      have hk_val : (e (Sum.inr k₂) : ℕ) = c + k₂ := by simp [e]
      have hμ0 : μ.rowLen (c + j₂) = 0 := by
        rw [← hj_val]; exact YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
      have hν0 : ν.rowLen (c + k₂) = 0 := by
        rw [← hk_val]; exact Nat.eq_zero_of_le_zero ((YoungDiagram.rowLen_le_of_le hle _).trans
          (YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)).le)
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
      rw [hj_val, hk_val, hμ0, hν0]; congr 1; push_cast; ring
  change M.det = _
  have hU : (Matrix.of fun j k : Fin (r - c) ↦ F ((k : ℤ) - j)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (by
      intro j k hkj; have hlt : (k : ℕ) < j := Fin.lt_def.mp hkj; exact hF_neg _ (by omega))]
    exact prod_eq_one fun j _ ↦ by simp [hF_zero]
  rw [hM_blocks, Matrix.det_fromBlocks_zero₂₁, hU, mul_one]

private theorem det_betaNumber_diag_scale {K : Type*} [Field K] {n : ℕ}
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν ≤ μ)
    (c : K) (hc : c ≠ 0) (f : ℕ → K)
    (rowW colW : Fin n → K) (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ j k : Fin n, μ.betaNumber n j < ν.betaNumber n k → A j k = 0) :
    (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          c ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (rowW j * A j k * colW k)
        else 0).det =
      c ^ (μ.card - ν.card) *
        ((∏ j : Fin n, f (μ.betaNumber n j)) / (∏ k : Fin n, f (ν.betaNumber n k))) *
        (∏ j : Fin n, rowW j) * (∏ k : Fin n, colW k) * A.det := by
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν 0).trans hμ
  let L : Fin n → K := fun j ↦ c ^ (μ.betaNumber n j) * f (μ.betaNumber n j) * rowW j
  let R : Fin n → K := fun k ↦ (c ^ (ν.betaNumber n k))⁻¹ * (f (ν.betaNumber n k))⁻¹ * colW k
  have hmat :
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          c ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (rowW j * A j k * colW k)
        else 0) =
        Matrix.diagonal L * A * Matrix.diagonal R := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_eq]
    split_ifs with hle
    · have hpow : c ^ (μ.betaNumber n j) * (c ^ (ν.betaNumber n k))⁻¹ =
          c ^ (μ.betaNumber n j - ν.betaNumber n k) := (pow_sub₀ c hc hle).symm
      calc c ^ (μ.betaNumber n j - ν.betaNumber n k) *
              (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (rowW j * A j k * colW k)
          = (c ^ (μ.betaNumber n j) * (c ^ (ν.betaNumber n k))⁻¹) *
              (f (μ.betaNumber n j) * (f (ν.betaNumber n k))⁻¹) * (rowW j * A j k * colW k) := by
            rw [hpow, div_eq_mul_inv]
        _ = _ := by ring
    · rw [hA j k (not_le.mp hle), mul_zero, zero_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hsum_μ := YoungDiagram.sum_betaNumber μ hμ
  have hsum_ν := YoungDiagram.sum_betaNumber ν hν_col
  have hcard : ν.card ≤ μ.card := card_le_of_le hν hμ
  have hsum_eq : ∑ j : Fin n, μ.betaNumber n j =
      (μ.card - ν.card) + ∑ k : Fin n, ν.betaNumber n k := by omega
  have hprod_c :
      (∏ j : Fin n, c ^ (μ.betaNumber n j)) * (∏ k : Fin n, c ^ (ν.betaNumber n k))⁻¹ =
        c ^ (μ.card - ν.card) := by
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hsum_eq, pow_add,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]
  simp_rw [L, R, prod_mul_distrib]
  simp only [prod_inv_distrib, div_eq_mul_inv]
  rw [← hprod_c]; ring

private theorem det_betaNumber_hermite_scale {K : Type*} [Field K] {n : ℕ}
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν ≤ μ)
    (c : K) (f : ℕ → K) (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ j k : Fin n, ¬ (ν.betaNumber n k ≤ μ.betaNumber n j ∧
      Even (μ.betaNumber n j - ν.betaNumber n k)) → A j k = 0) :
    (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
          c ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * A j k
        else 0).det =
      if Even (μ.card - ν.card) then
        c ^ ((μ.card - ν.card) / 2) *
          ((∏ j : Fin n, f (μ.betaNumber n j)) / (∏ k : Fin n, f (ν.betaNumber n k))) * A.det
      else 0 := by
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν 0).trans hμ
  have hsum_μ := YoungDiagram.sum_betaNumber μ hμ
  have hsum_ν := YoungDiagram.sum_betaNumber ν hν_col
  have hcard : ν.card ≤ μ.card := card_le_of_le hν hμ
  rw [Matrix.det_apply, Matrix.det_apply]
  split_ifs with hev
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    by_cases hall : ∀ j : Fin n,
        ν.betaNumber n j ≤ μ.betaNumber n (σ j) ∧ Even (μ.betaNumber n (σ j) - ν.betaNumber n j)
    · have hsum_half : ∑ j : Fin n, (μ.betaNumber n (σ j) - ν.betaNumber n j) / 2 =
          (μ.card - ν.card) / 2 := by
        have hsum_sub : ∑ j : Fin n, (μ.betaNumber n (σ j) - ν.betaNumber n j) =
            μ.card - ν.card := by
          have hσ := Equiv.sum_comp σ (fun k : Fin n ↦ μ.betaNumber n k)
          rw [Finset.sum_tsub_distrib _ (fun j _ ↦ (hall j).1), hσ]; omega
        have h2 : 2 * ∑ j : Fin n, (μ.betaNumber n (σ j) - ν.betaNumber n j) / 2 =
            2 * ((μ.card - ν.card) / 2) := by
          rw [Finset.mul_sum, ← hsum_sub,
            Nat.mul_div_cancel' (by obtain ⟨a, ha⟩ := hev; exact ⟨a, by omega⟩)]
          refine sum_congr rfl fun j _ ↦ ?_
          obtain ⟨a, ha⟩ := (hall j).2; omega
        omega
      have hprod_f : (∏ j : Fin n, f (μ.betaNumber n (σ j)) / f (ν.betaNumber n j)) =
          (∏ j : Fin n, f (μ.betaNumber n j)) / (∏ k : Fin n, f (ν.betaNumber n k)) := by
        rw [prod_div_distrib, Equiv.prod_comp σ (fun k : Fin n ↦ f (μ.betaNumber n k))]
      have hLHS :
          (∏ i : Fin n,
            Matrix.of (fun j k : Fin n ↦
              if ν.betaNumber n k ≤ μ.betaNumber n j ∧
                  Even (μ.betaNumber n j - ν.betaNumber n k) then
                c ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
                  (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * A j k
              else 0) (σ i) i) =
            c ^ ((μ.card - ν.card) / 2) *
              ((∏ j : Fin n, f (μ.betaNumber n j)) / (∏ k : Fin n, f (ν.betaNumber n k))) *
              ∏ i : Fin n, A (σ i) i := by
        calc (∏ i : Fin n,
              Matrix.of (fun j k : Fin n ↦
                if ν.betaNumber n k ≤ μ.betaNumber n j ∧
                    Even (μ.betaNumber n j - ν.betaNumber n k) then
                  c ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
                    (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * A j k
                else 0) (σ i) i)
            = ∏ i : Fin n, (c ^ ((μ.betaNumber n (σ i) - ν.betaNumber n i) / 2) *
                (f (μ.betaNumber n (σ i)) / f (ν.betaNumber n i)) * A (σ i) i) :=
              prod_congr rfl fun i _ ↦ by simp only [Matrix.of_apply]; exact ite_eq_left (hall i)
          _ = (∏ i : Fin n, c ^ ((μ.betaNumber n (σ i) - ν.betaNumber n i) / 2)) *
                (∏ i : Fin n, f (μ.betaNumber n (σ i)) / f (ν.betaNumber n i)) *
                ∏ i : Fin n, A (σ i) i := by simp_rw [prod_mul_distrib]
          _ = _ := by rw [prod_pow_eq_pow_sum, hsum_half, hprod_f]
      rw [hLHS, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
      have h1 : (∏ i : Fin n, Matrix.of (fun j k : Fin n ↦
          if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
            c ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
              (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * A j k
          else 0) (σ i) i) = 0 :=
        prod_eq_zero (mem_univ j₀) (by simp only [Matrix.of_apply]; exact ite_eq_right hj₀)
      have h2 : (∏ i : Fin n, A (σ i) i) = 0 :=
        prod_eq_zero (mem_univ j₀) (hA (σ j₀) j₀ hj₀)
      rw [h1, h2, smul_zero, mul_zero]
  · refine sum_eq_zero fun σ _ ↦ ?_
    by_cases hall : ∀ j : Fin n,
        ν.betaNumber n j ≤ μ.betaNumber n (σ j) ∧ Even (μ.betaNumber n (σ j) - ν.betaNumber n j)
    · exfalso; apply hev
      have hsum_even : Even (∑ j : Fin n, (μ.betaNumber n (σ j) - ν.betaNumber n j)) :=
        Finset.sum_induction _ Even (fun _ _ ↦ Even.add) (⟨0, rfl⟩) fun j _ ↦ (hall j).2
      have hσ := Equiv.sum_comp σ (fun k : Fin n ↦ μ.betaNumber n k)
      rw [Finset.sum_tsub_distrib _ (fun j _ ↦ (hall j).1), hσ] at hsum_even
      rwa [show ∑ x : Fin n, μ.betaNumber n x - ∑ x : Fin n, ν.betaNumber n x = μ.card - ν.card by
        omega] at hsum_even
    · obtain ⟨j₀, hj₀'⟩ := not_forall.mp hall
      rw [prod_eq_zero (mem_univ j₀) (by simp only [Matrix.of_apply]; exact ite_eq_right hj₀'),
        smul_zero]

end Helpers

/-! ### Hermite Transition Formulas -/

section HermiteTransitions

/-- **Hermite transition determinant** $D_{\mu, \nu}^{(H)}(r)$ over `ℚ`. -/
def hermiteTransDet (μ ν : YoungDiagram) (r : ℕ) : ℚ :=
  (Matrix.of fun j k : Fin r ↦
    if (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j ∧
        Even (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat) then
      ((Nat.factorial (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat / 2) : ℚ))⁻¹
    else 0).det

/-- Definitional expansion of `MvPolynomial.hermiteTransDet`. -/
theorem hermiteTransDet_def (μ ν : YoungDiagram) (r : ℕ) :
    hermiteTransDet μ ν r =
      (Matrix.of fun j k : Fin r ↦
        if (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j ∧
            Even (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat) then
          ((Nat.factorial (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat / 2) : ℚ))⁻¹
        else 0).det := (rfl)

/-- Stabilization of `hermiteTransDet`: once `μ.colLen 0 ≤ r` and `ν ≤ μ`, `hermiteTransDet μ ν r`
equals `hermiteTransDet μ ν (μ.colLen 0)`. -/
theorem hermiteTransDet_eq_of_colLen_le {μ ν : YoungDiagram} (hν : ν ≤ μ) {r : ℕ}
    (hμ : μ.colLen 0 ≤ r) :
    hermiteTransDet μ ν r = hermiteTransDet μ ν (μ.colLen 0) := by
  let F : ℤ → ℚ := fun d ↦
    if 0 ≤ d ∧ Even d.toNat then ((Nat.factorial (d.toNat / 2) : ℚ))⁻¹ else 0
  have hF_neg : ∀ d < 0, F d = 0 := fun d hd ↦ ite_eq_right (fun h ↦ (not_le.mpr hd) h.1)
  have hF_zero : F 0 = 1 := by simp [F]
  have hrew (m : ℕ) : hermiteTransDet μ ν m =
      (Matrix.of fun j k : Fin m ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k)).det := by
    rw [hermiteTransDet_def]; congr 1; ext j k
    simp only [Matrix.of_apply, F]
    exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hrew r, hrew (μ.colLen 0)]
  exact det_betaNumber_block_reduce hF_neg hF_zero hν hμ

/-- **Parity vanishing** of `hermiteTransDet`: if `Odd (μ.card - ν.card)`, then
`hermiteTransDet μ ν r = 0` for all `r ≥ μ.colLen 0` (`ν ≤ μ`). -/
theorem hermiteTransDet_eq_zero_of_odd_sub {μ ν : YoungDiagram} (hν : ν ≤ μ) {r : ℕ}
    (hμ : μ.colLen 0 ≤ r) (hodd : Odd (μ.card - ν.card)) :
    hermiteTransDet μ ν r = 0 := by
  rw [hermiteTransDet_def, Matrix.det_apply]
  refine sum_eq_zero fun σ _ ↦ ?_
  have hν_col : ν.colLen 0 ≤ r := (YoungDiagram.colLen_le_of_le hν 0).trans hμ
  have hsum_d : ∑ j : Fin r, ((μ.rowLen (σ j) : ℤ) - ν.rowLen j - σ j + j) =
      ((μ.card - ν.card : ℕ) : ℤ) := by
    have hcard : ν.card ≤ μ.card := card_le_of_le hν hμ
    have hμc := YoungDiagram.card_eq_sum_range_rowLen μ hμ
    have hνc := YoungDiagram.card_eq_sum_range_rowLen ν hν_col
    rw [← Fin.sum_univ_eq_sum_range] at hμc hνc
    have hμz : (∑ j : Fin r, (μ.rowLen j : ℤ)) = μ.card := by exact_mod_cast hμc.symm
    have hνz : (∑ j : Fin r, (ν.rowLen j : ℤ)) = ν.card := by exact_mod_cast hνc.symm
    have hσ : ∑ j : Fin r, (μ.rowLen (σ j) : ℤ) = ∑ j : Fin r, (μ.rowLen j : ℤ) :=
      Equiv.sum_comp σ (fun j : Fin r ↦ (μ.rowLen j : ℤ))
    have hσj : ∑ j : Fin r, ((σ j : ℕ) : ℤ) = ∑ j : Fin r, ((j : ℕ) : ℤ) :=
      Equiv.sum_comp σ (fun j : Fin r ↦ ((j : ℕ) : ℤ))
    simp only [sum_add_distrib, sum_sub_distrib, hσ, hσj, hμz, hνz]; omega
  by_cases hall : ∀ j : Fin r, (ν.rowLen j : ℤ) - j ≤ (μ.rowLen (σ j) : ℤ) - σ j ∧
      Even (((μ.rowLen (σ j) : ℤ) - ν.rowLen j - σ j + j).toNat)
  · exfalso
    have h1 : ∀ j : Fin r, Even ((μ.rowLen (σ j) : ℤ) - ν.rowLen j - σ j + j) := fun j ↦ by
      obtain ⟨a, ha⟩ := (hall j).2; have h := (hall j).1; exact ⟨a, by omega⟩
    have heven_sum : Even (∑ j : Fin r, ((μ.rowLen (σ j) : ℤ) - ν.rowLen j - σ j + j)) :=
      Finset.sum_induction _ Even (fun _ _ ↦ Even.add) (⟨0, rfl⟩) fun j _ ↦ h1 j
    rw [hsum_d] at heven_sum
    obtain ⟨m, hm⟩ := heven_sum; obtain ⟨k, hk⟩ := hodd; omega
  · obtain ⟨j₀, hj₀'⟩ := not_forall.mp hall
    rw [prod_eq_zero (mem_univ j₀) (by simp only [Matrix.of_apply]; exact ite_eq_right hj₀'),
      smul_zero]

/-- **Hermite Schur-to-Hermite coefficient** $\Psi^{(H)}_{\mu,\nu}(n)$. -/
noncomputable def hermitePsiCoeff {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ ν : YoungDiagram) : K :=
  if Even (μ.card - ν.card) then
    (2 * N) ^ (-(((μ.card - ν.card) / 2 : ℕ) : ℤ)) *
      ((μ.shiftedContentProd n : K) / (ν.shiftedContentProd n : K)) *
      (hermiteTransDet μ ν n : K)
  else 0

theorem hermitePsiCoeff_def {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ ν : YoungDiagram) :
    hermitePsiCoeff N n μ ν =
      if Even (μ.card - ν.card) then
        (2 * N) ^ (-(((μ.card - ν.card) / 2 : ℕ) : ℤ)) *
          ((μ.shiftedContentProd n : K) / (ν.shiftedContentProd n : K)) *
          (hermiteTransDet μ ν n : K)
      else 0 := (rfl)

/-- **Hermite-to-Schur coefficient** $\Upsilon^{(H)}_{\mu,\nu}(n)$. -/
noncomputable def hermiteUpsCoeff {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ ν : YoungDiagram) : K :=
  if Even (μ.card - ν.card) then
    (-1 : K) ^ ((μ.card - ν.card) / 2) *
      (2 * N) ^ (-(((μ.card - ν.card) / 2 : ℕ) : ℤ)) *
      ((μ.shiftedContentProd n : K) / (ν.shiftedContentProd n : K)) *
      (hermiteTransDet μ ν n : K)
  else 0

theorem hermiteUpsCoeff_def {K : Type*} [Field K] (N : K) (n : ℕ)
    (μ ν : YoungDiagram) :
    hermiteUpsCoeff N n μ ν =
      if Even (μ.card - ν.card) then
        (-1 : K) ^ ((μ.card - ν.card) / 2) *
          (2 * N) ^ (-(((μ.card - ν.card) / 2 : ℕ) : ℤ)) *
          ((μ.shiftedContentProd n : K) / (ν.shiftedContentProd n : K)) *
          (hermiteTransDet μ ν n : K)
      else 0 := (rfl)

private lemma cast_hermiteTransDet_eq_betaNumber {K : Type*} [Field K] [CharZero K]
    (μ ν : YoungDiagram) (n : ℕ) :
    (hermiteTransDet μ ν n : K) =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
          ((Nat.factorial ((μ.betaNumber n j - ν.betaNumber n k) / 2) : K))⁻¹
        else 0).det := by
  rw [hermiteTransDet_def, Rat.cast_det]
  congr 1; ext j k; simp only [Matrix.map_apply, Matrix.of_apply, ← betaNumber_sub_eq μ ν j k]
  have hj := j.isLt; have hk := k.isLt
  have h12 : (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j ↔
      ν.betaNumber n k ≤ μ.betaNumber n j := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]; omega
  by_cases hle : ν.betaNumber n k ≤ μ.betaNumber n j
  · have hnat : ((μ.betaNumber n j : ℤ) - ν.betaNumber n k).toNat =
        μ.betaNumber n j - ν.betaNumber n k := by omega
    rw [hnat]
    by_cases hev : Even (μ.betaNumber n j - ν.betaNumber n k)
    · rw [ite_eq_left ⟨h12.mpr hle, hev⟩, ite_eq_left ⟨hle, hev⟩]; push_cast; rfl
    · rw [ite_eq_right (not_and.mpr fun _ h ↦ hev h),
        ite_eq_right (not_and.mpr fun _ h ↦ hev h)]; simp
  · rw [ite_eq_right (not_and.mpr fun h _ ↦ hle (h12.mp h)),
      ite_eq_right (not_and.mpr fun h _ ↦ hle h)]; simp

/-- **Schur-to-Hermite expansion**: `s_μ = ∑_{ν ⊆ μ} Ψ^{(H)}_{μ,ν}(n) • H_ν^{(N)}`. -/
theorem diagramSchurPoly_eq_sum_multivariateHermite {K : Type*} [Field K] [CharZero K]
    {N : K} (hN : N ≠ 0) {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    diagramSchurPoly n K μ =
      ∑ ν ∈ μ.subdiagrams, hermitePsiCoeff N n μ ν • multivariateHermite N n ν := by
  let T : ℕ → ℕ → K := fun m r ↦
    if r ≤ m ∧ Even (m - r) then
      (Nat.factorial m : K) /
        ((2 * N) ^ ((m - r) / 2) * (Nat.factorial ((m - r) / 2) : K) * (Nat.factorial r : K))
    else 0
  have hT (m : ℕ) : (Polynomial.X : K[X]) ^ m =
      ∑ r ∈ range (m + 1), Polynomial.C (T m r) * Polynomial.monicScaledHermite N r := by
    rw [Polynomial.X_pow_eq_sum_monicScaledHermite hN m]
    exact sum_congr rfl fun r hr ↦ by simp [T, Nat.lt_succ_iff.mp (mem_range.mp hr)]
  rw [diagramSchurPoly_eq_sum_multivariateMonicPoly (Polynomial.monicScaledHermite N)
    (fun k ↦ (Polynomial.natDegree_monicScaledHermite N k).le) T hT
    (fun m r h ↦ by simp [T, not_le.mpr h]) hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  rw [multivariateHermite_def]; congr 1
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
      ((Nat.factorial ((μ.betaNumber n j - ν.betaNumber n k) / 2) : K))⁻¹
    else 0
  have hdet := det_betaNumber_hermite_scale hμ hν_le (2 * N)⁻¹ (fun m ↦ (Nat.factorial m : K)) A
    (fun j k hnot ↦ by simp [A, ite_eq_right hnot])
  have hlhs : (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
          (2 * N)⁻¹ ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
            ((Nat.factorial (μ.betaNumber n j) : K) / (Nat.factorial (ν.betaNumber n k) : K)) *
            A j k
        else 0).det := by
    congr 1; ext j k; simp only [Matrix.of_apply, T, A]
    split_ifs with h
    · rw [inv_pow]; ring
    · rfl
  rw [hlhs, hdet, hermitePsiCoeff_def]
  split_ifs with hev
  · rw [prod_factorial_betaNumber_div hμ hν_col, ← cast_hermiteTransDet_eq_betaNumber, zpow_neg,
      zpow_natCast, ← inv_pow]
  · rfl

/-- **Hermite-to-Schur expansion**: `H_μ^{(N)} = ∑_{ν ⊆ μ} Υ^{(H)}_{μ,ν}(n) • s_ν`. -/
theorem multivariateHermite_eq_sum_diagramSchurPoly {K : Type*} [Field K] [CharZero K]
    (N : K) {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    multivariateHermite N n μ =
      ∑ ν ∈ μ.subdiagrams, hermiteUpsCoeff N n μ ν • diagramSchurPoly n K ν := by
  rw [multivariateHermite_def, multivariateMonicPoly_def, ite_eq_left hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  congr 1
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
      ((Nat.factorial ((μ.betaNumber n j - ν.betaNumber n k) / 2) : K))⁻¹
    else 0
  have hdet := det_betaNumber_hermite_scale hμ hν_le (-(2 * N)⁻¹) (fun m ↦ (Nat.factorial m : K)) A
    (fun j k hnot ↦ by simp [A, ite_eq_right hnot])
  have hlhs : (Matrix.of fun j k : Fin n ↦
        (Polynomial.monicScaledHermite N (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j ∧ Even (μ.betaNumber n j - ν.betaNumber n k) then
          (-(2 * N)⁻¹) ^ ((μ.betaNumber n j - ν.betaNumber n k) / 2) *
            ((Nat.factorial (μ.betaNumber n j) : K) / (Nat.factorial (ν.betaNumber n k) : K)) *
            A j k
        else 0).det := by
    congr 1; ext j k; simp only [Matrix.of_apply, Polynomial.coeff_monicScaledHermite, A]
    split_ifs with h
    · rw [neg_eq_neg_one_mul ((2 * N)⁻¹)]; simp only [mul_pow, inv_pow]; ring
    · rfl
  rw [hlhs, hdet, hermiteUpsCoeff_def]
  split_ifs with hev
  · rw [prod_factorial_betaNumber_div hμ hν_col, ← cast_hermiteTransDet_eq_betaNumber,
      zpow_neg, zpow_natCast, ← inv_pow, neg_eq_neg_one_mul ((2 * N)⁻¹), mul_pow]
  · rfl

/-- **Elementary symmetric expansion in multivariate Hermite polynomials**:
for `r ≤ n`, `esymm (Fin n) K r` expands over subdiagrams of the one-column diagram `(1^r)`. -/
theorem esymm_eq_sum_multivariateHermite_ones {K : Type*} [Field K] [CharZero K]
    {N : K} (hN : N ≠ 0) {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.esymm (Fin n) K r =
      ∑ ν ∈ (YoungDiagram.ofPartition (Nat.Partition.ones r)).subdiagrams,
        hermitePsiCoeff N n (YoungDiagram.ofPartition (Nat.Partition.ones r)) ν •
          multivariateHermite N n ν := by
  have hrow : (YoungDiagram.ofPartition (Nat.Partition.ones r)).rowLen 0 ≤ 1 :=
    YoungDiagram.rowLen_ofPartition_ones_le_one r 0
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.ones r)).colLen 0 ≤ n := by
    rwa [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
  nth_rw 1 [← YoungDiagram.card_ofPartition (Nat.Partition.ones r)]
  rw [← diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow]
  exact diagramSchurPoly_eq_sum_multivariateHermite hN hcol

end HermiteTransitions

/-! ### Laguerre Transition Formulas -/

section LaguerreTransitions

/-- **Laguerre transition determinant** $D_{\mu, \nu}^{(L)}(r)$ over `ℚ`. -/
def laguerreTransDet (μ ν : YoungDiagram) (r : ℕ) : ℚ :=
  (Matrix.of fun j k : Fin r ↦
    if (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j then
      ((Nat.factorial (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat) : ℚ))⁻¹
    else 0).det

/-- Definitional expansion of `MvPolynomial.laguerreTransDet`. -/
theorem laguerreTransDet_def (μ ν : YoungDiagram) (r : ℕ) :
    laguerreTransDet μ ν r =
      (Matrix.of fun j k : Fin r ↦
        if (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j then
          ((Nat.factorial (((μ.rowLen j : ℤ) - ν.rowLen k - j + k).toNat) : ℚ))⁻¹
        else 0).det := (rfl)

/-- Stabilization of `laguerreTransDet`: once `μ.colLen 0 ≤ r` and `ν ≤ μ`, `laguerreTransDet μ ν r`
equals `laguerreTransDet μ ν (μ.colLen 0)`. -/
theorem laguerreTransDet_eq_of_colLen_le {μ ν : YoungDiagram} (hν : ν ≤ μ) {r : ℕ}
    (hμ : μ.colLen 0 ≤ r) :
    laguerreTransDet μ ν r = laguerreTransDet μ ν (μ.colLen 0) := by
  let F : ℤ → ℚ := fun d ↦ if 0 ≤ d then ((Nat.factorial d.toNat : ℚ))⁻¹ else 0
  have hF_neg : ∀ d < 0, F d = 0 := fun d hd ↦ ite_eq_right (not_le.mpr hd)
  have hF_zero : F 0 = 1 := by simp [F]
  have hrew (m : ℕ) : laguerreTransDet μ ν m =
      (Matrix.of fun j k : Fin m ↦ F ((μ.rowLen j : ℤ) - ν.rowLen k - j + k)).det := by
    rw [laguerreTransDet_def]; congr 1; ext j k; simp only [Matrix.of_apply, F]
    exact ite_congr (propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hrew r, hrew (μ.colLen 0)]
  exact det_betaNumber_block_reduce hF_neg hF_zero hν hμ

/-- **Laguerre Schur-to-Laguerre coefficient** $\Psi^{(L)}_{\mu,\nu}(n)$. -/
noncomputable def laguerrePsiCoeff (N γ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (2 * N) ^ (-((μ.card - ν.card : ℕ) : ℤ)) *
    ((μ.shiftedGammaProd n γ * μ.shiftedGammaProd n 0) /
      (ν.shiftedGammaProd n γ * ν.shiftedGammaProd n 0)) *
    (laguerreTransDet μ ν n : ℝ)

theorem laguerrePsiCoeff_def (N γ : ℝ) (n : ℕ) (μ ν : YoungDiagram) :
    laguerrePsiCoeff N γ n μ ν =
      (2 * N) ^ (-((μ.card - ν.card : ℕ) : ℤ)) *
        ((μ.shiftedGammaProd n γ * μ.shiftedGammaProd n 0) /
          (ν.shiftedGammaProd n γ * ν.shiftedGammaProd n 0)) *
        (laguerreTransDet μ ν n : ℝ) := (rfl)

/-- **Laguerre-to-Schur coefficient** $\Upsilon^{(L)}_{\mu,\nu}(n)$. -/
noncomputable def laguerreUpsCoeff (N γ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (-1 : ℝ) ^ (μ.card - ν.card) * (2 * N) ^ (-((μ.card - ν.card : ℕ) : ℤ)) *
    ((μ.shiftedGammaProd n γ * μ.shiftedGammaProd n 0) /
      (ν.shiftedGammaProd n γ * ν.shiftedGammaProd n 0)) *
    (laguerreTransDet μ ν n : ℝ)

theorem laguerreUpsCoeff_def (N γ : ℝ) (n : ℕ) (μ ν : YoungDiagram) :
    laguerreUpsCoeff N γ n μ ν =
      (-1 : ℝ) ^ (μ.card - ν.card) * (2 * N) ^ (-((μ.card - ν.card : ℕ) : ℤ)) *
        ((μ.shiftedGammaProd n γ * μ.shiftedGammaProd n 0) /
          (ν.shiftedGammaProd n γ * ν.shiftedGammaProd n 0)) *
        (laguerreTransDet μ ν n : ℝ) := (rfl)

private lemma cast_laguerreTransDet_eq_betaNumber (μ ν : YoungDiagram) (n : ℕ) :
    (laguerreTransDet μ ν n : ℝ) =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ))⁻¹
        else 0).det := by
  rw [laguerreTransDet_def, Rat.cast_det]
  congr 1; ext j k; simp only [Matrix.map_apply, Matrix.of_apply, ← betaNumber_sub_eq μ ν j k]
  have hj := j.isLt; have hk := k.isLt
  have h12 : (ν.rowLen k : ℤ) - k ≤ (μ.rowLen j : ℤ) - j ↔
      ν.betaNumber n k ≤ μ.betaNumber n j := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def]; omega
  by_cases hle : ν.betaNumber n k ≤ μ.betaNumber n j
  · have hnat : ((μ.betaNumber n j : ℤ) - ν.betaNumber n k).toNat =
        μ.betaNumber n j - ν.betaNumber n k := by omega
    rw [ite_eq_left (h12.mpr hle), ite_eq_left hle, hnat]; push_cast; rfl
  · rw [ite_eq_right (fun h ↦ hle (h12.mp h)), ite_eq_right hle]; simp

/-- **Schur-to-Laguerre expansion**: `s_μ = ∑_{ν ⊆ μ} Ψ^{(L)}_{μ,ν}(n) • L_ν^{(N, γ)}`. -/
theorem diagramSchurPoly_eq_sum_multivariateLaguerre {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    diagramSchurPoly n ℝ μ =
      ∑ ν ∈ μ.subdiagrams, laguerrePsiCoeff N γ n μ ν • multivariateLaguerre N γ n ν := by
  let T : ℕ → ℕ → ℝ := fun m r ↦
    if r ≤ m then
      (Nat.factorial m : ℝ) * Ring.choose (γ + m) (m - r) /
        ((2 * N) ^ (m - r) * (Nat.factorial r : ℝ))
    else 0
  have hT (m : ℕ) : (Polynomial.X : ℝ[X]) ^ m =
      ∑ r ∈ range (m + 1), Polynomial.C (T m r) * Polynomial.monicScaledLaguerre N γ r := by
    rw [Polynomial.X_pow_eq_sum_monicScaledLaguerre hN γ m]
    exact sum_congr rfl fun r hr ↦ by simp [T, Nat.lt_succ_iff.mp (mem_range.mp hr)]
  rw [diagramSchurPoly_eq_sum_multivariateMonicPoly (Polynomial.monicScaledLaguerre N γ)
    (fun k ↦ (Polynomial.natDegree_monicScaledLaguerre hN γ k).le) T hT
    (fun m r h ↦ by simp [T, not_le.mpr h]) hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  rw [multivariateLaguerre_def]; congr 1
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ + 1) * (Nat.factorial m : ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ))⁻¹
    else 0
  have h2N : (2 * N)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hN)
  have hdet := det_betaNumber_diag_scale hμ hν_le (2 * N)⁻¹ h2N f
    (fun _ ↦ 1) (fun _ ↦ 1) A (fun j k hlt ↦ by simp [A, ite_eq_right (not_le.mpr hlt)])
  have hlhs : (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          (2 * N)⁻¹ ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (1 * A j k * 1)
        else 0).det := by
    congr 1; ext j k; simp only [Matrix.of_apply, T, A]
    split_ifs with hle
    · have hrc : Ring.choose (γ + ↑(μ.betaNumber n j)) (μ.betaNumber n j - ν.betaNumber n k) =
          Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1) /
            ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ) *
              Real.Gamma ((ν.betaNumber n k : ℝ) + γ + 1)) := by
        have hp : 0 < (ν.betaNumber n k : ℝ) + γ + 1 :=
          by linarith [Nat.cast_nonneg (α := ℝ) (ν.betaNumber n k)]
        have hch := Polynomial.coeff_monicScaledLaguerre_real hN hγ
          (μ.betaNumber n j) (ν.betaNumber n k)
        rw [Polynomial.coeff_monicScaledLaguerre hN] at hch
        simp only [hle, ↓reduceIte] at hch
        have hfac_ne : (Nat.factorial (μ.betaNumber n j) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_k : (Nat.factorial (ν.betaNumber n k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2N' : (2 * N) ^ (μ.betaNumber n j - ν.betaNumber n k) ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero two_ne_zero hN)
        have hpow_neg : (-1 : ℝ) ^ (μ.betaNumber n j - ν.betaNumber n k) ≠ 0 :=
          pow_ne_zero _ (by norm_num)
        field_simp [hfac_ne, hfac_k, h2N', hpow_neg, hp.ne'] at hch ⊢
        linear_combination hch
      rw [hrc, inv_pow, one_mul, mul_one]; simp only [f]; ring
    · rfl
  rw [hlhs, hdet, prod_const_one, mul_one, mul_one, ← cast_laguerreTransDet_eq_betaNumber,
    laguerrePsiCoeff_def, inv_pow, ← zpow_natCast, ← zpow_neg,
    prod_gamma_betaNumber_mul_factorial_div γ hμ hν_col]

/-- **Laguerre-to-Schur expansion**: `L_μ^{(N, γ)} = ∑_{ν ⊆ μ} Υ^{(L)}_{μ,ν}(n) • s_ν`. -/
theorem multivariateLaguerre_eq_sum_diagramSchurPoly {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    multivariateLaguerre N γ n μ =
      ∑ ν ∈ μ.subdiagrams, laguerreUpsCoeff N γ n μ ν • diagramSchurPoly n ℝ ν := by
  rw [multivariateLaguerre_def, multivariateMonicPoly_def, ite_eq_left hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  congr 1
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ + 1) * (Nat.factorial m : ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ))⁻¹
    else 0
  have hc : -(2 * N)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hN))
  have hdet := det_betaNumber_diag_scale hμ hν_le (-(2 * N)⁻¹) hc f
    (fun _ ↦ 1) (fun _ ↦ 1) A (fun j k hlt ↦ by simp [A, ite_eq_right (not_le.mpr hlt)])
  have hlhs : (Matrix.of fun j k : Fin n ↦
        (Polynomial.monicScaledLaguerre N γ (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          (-(2 * N)⁻¹) ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (1 * A j k * 1)
        else 0).det := by
    congr 1; ext j k
    simp only [Matrix.of_apply, Polynomial.coeff_monicScaledLaguerre_real hN hγ, A]
    split_ifs with hle
    · rw [neg_eq_neg_one_mul ((2 * N)⁻¹)]; simp only [mul_pow, inv_pow, f]; ring
    · rfl
  rw [hlhs, hdet, prod_const_one, mul_one, mul_one, ← cast_laguerreTransDet_eq_betaNumber,
    laguerreUpsCoeff_def, neg_eq_neg_one_mul ((2 * N)⁻¹), mul_pow, inv_pow,
    prod_gamma_betaNumber_mul_factorial_div γ hμ hν_col, zpow_neg, zpow_natCast, ← inv_pow]

/-- **Elementary symmetric expansion in multivariate Laguerre polynomials**. -/
theorem esymm_eq_sum_multivariateLaguerre_ones {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ)
    {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.esymm (Fin n) ℝ r =
      ∑ ν ∈ (YoungDiagram.ofPartition (Nat.Partition.ones r)).subdiagrams,
        laguerrePsiCoeff N γ n (YoungDiagram.ofPartition (Nat.Partition.ones r)) ν •
          multivariateLaguerre N γ n ν := by
  have hrow : (YoungDiagram.ofPartition (Nat.Partition.ones r)).rowLen 0 ≤ 1 :=
    YoungDiagram.rowLen_ofPartition_ones_le_one r 0
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.ones r)).colLen 0 ≤ n := by
    rwa [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
  nth_rw 1 [← YoungDiagram.card_ofPartition (Nat.Partition.ones r)]
  rw [← diagramSchurPoly_eq_esymm_of_rowLen_le_one hrow]
  exact diagramSchurPoly_eq_sum_multivariateLaguerre hN hγ hcol

end LaguerreTransitions

/-! ### Jacobi Transition Formulas -/

section JacobiTransitions

/-- **Jacobi Schur-to-Jacobi core determinant**
$\mathcal{D}^{(J)}_{\mu,\nu}(\gamma_1,\gamma_2,n)$. -/
noncomputable def jacobiPsiDet (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (Matrix.of fun j k : Fin n ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ) *
        Real.Gamma ((μ.betaNumber n j : ℝ) + ν.betaNumber n k + γ₁ + γ₂ + 2))⁻¹
    else 0).det

/-- **Jacobi-to-Schur core determinant**
$\tilde{\mathcal{D}}^{(J)}_{\mu,\nu}(\gamma_1,\gamma_2,n)$. -/
noncomputable def jacobiUpsDet (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (Matrix.of fun j k : Fin n ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      Real.Gamma ((μ.betaNumber n j : ℝ) + ν.betaNumber n k + γ₁ + γ₂ + 1) /
        (Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ)
    else 0).det

/-- **Jacobi Schur-to-Jacobi coefficient** $\Psi^{(J)}_{\mu,\nu}(\gamma_1,\gamma_2,n)$. -/
noncomputable def jacobiPsiCoeff (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  ((μ.shiftedGammaProd n γ₁ * μ.shiftedGammaProd n 0) /
      (ν.shiftedGammaProd n γ₁ * ν.shiftedGammaProd n 0)) *
    (∏ k : Fin n, Real.Gamma (2 * (ν.betaNumber n k : ℝ) + γ₁ + γ₂ + 2)) *
    jacobiPsiDet γ₁ γ₂ n μ ν

theorem jacobiPsiCoeff_def (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) :
    jacobiPsiCoeff γ₁ γ₂ n μ ν =
      ((μ.shiftedGammaProd n γ₁ * μ.shiftedGammaProd n 0) /
          (ν.shiftedGammaProd n γ₁ * ν.shiftedGammaProd n 0)) *
        (∏ k : Fin n, Real.Gamma (2 * (ν.betaNumber n k : ℝ) + γ₁ + γ₂ + 2)) *
        jacobiPsiDet γ₁ γ₂ n μ ν := (rfl)

/-- **Jacobi-to-Schur coefficient** $\Upsilon^{(J)}_{\mu,\nu}(\gamma_1,\gamma_2,n)$. -/
noncomputable def jacobiUpsCoeff (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) : ℝ :=
  (-1 : ℝ) ^ (μ.card + ν.card) *
    (∏ j : Fin n, (Real.Gamma (2 * (μ.betaNumber n j : ℝ) + γ₁ + γ₂ + 1))⁻¹) *
    ((μ.shiftedGammaProd n γ₁ * μ.shiftedGammaProd n 0) /
      (ν.shiftedGammaProd n γ₁ * ν.shiftedGammaProd n 0)) *
    jacobiUpsDet γ₁ γ₂ n μ ν

theorem jacobiUpsCoeff_def (γ₁ γ₂ : ℝ) (n : ℕ) (μ ν : YoungDiagram) :
    jacobiUpsCoeff γ₁ γ₂ n μ ν =
      (-1 : ℝ) ^ (μ.card + ν.card) *
        (∏ j : Fin n, (Real.Gamma (2 * (μ.betaNumber n j : ℝ) + γ₁ + γ₂ + 1))⁻¹) *
        ((μ.shiftedGammaProd n γ₁ * μ.shiftedGammaProd n 0) /
          (ν.shiftedGammaProd n γ₁ * ν.shiftedGammaProd n 0)) *
        jacobiUpsDet γ₁ γ₂ n μ ν := (rfl)

/-- **Schur-to-Jacobi expansion**:
`s_μ = ∑_{ν ⊆ μ} Ψ^{(J)}_{μ,ν}(γ₁, γ₂, n) • J_ν^{(γ₁, γ₂)}`. -/
theorem diagramSchurPoly_eq_sum_multivariateJacobi {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    diagramSchurPoly n ℝ μ =
      ∑ ν ∈ μ.subdiagrams, jacobiPsiCoeff γ₁ γ₂ n μ ν • multivariateJacobi γ₁ γ₂ n ν := by
  let T : ℕ → ℕ → ℝ := fun m r ↦
    if r ≤ m then
      ((Real.Gamma (m + γ₁ + 1) * (Nat.factorial m : ℝ)) /
          (Real.Gamma (r + γ₁ + 1) * (Nat.factorial r : ℝ))) *
        Real.Gamma (2 * r + γ₁ + γ₂ + 2) /
        ((Nat.factorial (m - r) : ℝ) * Real.Gamma (m + r + γ₁ + γ₂ + 2))
    else 0
  have hT (m : ℕ) : (Polynomial.X : ℝ[X]) ^ m =
      ∑ r ∈ range (m + 1), Polynomial.C (T m r) * Polynomial.monicUnitJacobi γ₁ γ₂ r := by
    rw [Polynomial.X_pow_eq_sum_monicUnitJacobi hγ₁ hγ₂ m]
    exact sum_congr rfl fun r hr ↦ by simp [T, Nat.lt_succ_iff.mp (mem_range.mp hr)]
  rw [diagramSchurPoly_eq_sum_multivariateMonicPoly (Polynomial.monicUnitJacobi γ₁ γ₂)
    (fun k ↦ (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k).le) T hT
    (fun m r h ↦ by simp [T, not_le.mpr h]) hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  rw [multivariateJacobi_def]; congr 1
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ₁ + 1) * (Nat.factorial m : ℝ)
  let colW : Fin n → ℝ := fun k ↦ Real.Gamma (2 * (ν.betaNumber n k : ℝ) + γ₁ + γ₂ + 2)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      ((Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ) *
        Real.Gamma ((μ.betaNumber n j : ℝ) + ν.betaNumber n k + γ₁ + γ₂ + 2))⁻¹
    else 0
  have hdet := det_betaNumber_diag_scale hμ hν_le 1 one_ne_zero f (fun _ ↦ 1) colW A
    (fun j k hlt ↦ by simp [A, ite_eq_right (not_le.mpr hlt)])
  have hlhs : (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          (1 : ℝ) ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (1 * A j k * colW k)
        else 0).det := by
    congr 1; ext j k; simp only [Matrix.of_apply, T, A, colW, f]
    split_ifs with hle
    · rw [one_pow, one_mul, one_mul, div_eq_mul_inv]; ring
    · rfl
  rw [hlhs, hdet, one_pow, one_mul, prod_const_one, mul_one, jacobiPsiCoeff_def,
    prod_gamma_betaNumber_mul_factorial_div γ₁ hμ hν_col]; rfl

/-- **Jacobi-to-Schur expansion**:
`J_μ^{(γ₁, γ₂)} = ∑_{ν ⊆ μ} Υ^{(J)}_{μ,ν}(γ₁, γ₂, n) • s_ν`,
under the non-pole condition `∀ j : Fin n, 1 ≤ μ.betaNumber n j ∨ γ₁ + γ₂ + 1 ≠ 0`. -/
theorem multivariateJacobi_eq_sum_diagramSchurPoly {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (hμ_nonpole : ∀ j : Fin n, 1 ≤ μ.betaNumber n j ∨ γ₁ + γ₂ + 1 ≠ 0) :
    multivariateJacobi γ₁ γ₂ n μ =
      ∑ ν ∈ μ.subdiagrams, jacobiUpsCoeff γ₁ γ₂ n μ ν • diagramSchurPoly n ℝ ν := by
  rw [multivariateJacobi_def, multivariateMonicPoly_def, ite_eq_left hμ]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hν_le 0).trans hμ
  congr 1
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ₁ + 1) * (Nat.factorial m : ℝ)
  let rowW : Fin n → ℝ := fun j ↦ (Real.Gamma (2 * (μ.betaNumber n j : ℝ) + γ₁ + γ₂ + 1))⁻¹
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦
    if ν.betaNumber n k ≤ μ.betaNumber n j then
      Real.Gamma ((μ.betaNumber n j : ℝ) + ν.betaNumber n k + γ₁ + γ₂ + 1) /
        (Nat.factorial (μ.betaNumber n j - ν.betaNumber n k) : ℝ)
    else 0
  have hdet := det_betaNumber_diag_scale hμ hν_le (-1) (by norm_num) f rowW (fun _ ↦ 1) A
    (fun j k hlt ↦ by simp [A, ite_eq_right (not_le.mpr hlt)])
  have hlhs : (Matrix.of fun j k : Fin n ↦
        (Polynomial.monicUnitJacobi γ₁ γ₂ (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det =
      (Matrix.of fun j k : Fin n ↦
        if ν.betaNumber n k ≤ μ.betaNumber n j then
          (-1 : ℝ) ^ (μ.betaNumber n j - ν.betaNumber n k) *
            (f (μ.betaNumber n j) / f (ν.betaNumber n k)) * (rowW j * A j k * 1)
        else 0).det := by
    congr 1; ext j k; simp only [Matrix.of_apply]
    by_cases hle : ν.betaNumber n k ≤ μ.betaNumber n j
    · rw [ite_eq_left hle, Polynomial.coeff_monicUnitJacobi hγ₁ hγ₂ hle (hμ_nonpole j)]
      simp only [f, rowW, A, Matrix.of_apply, ite_eq_left hle]; ring
    · rw [ite_eq_right hle, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ _).trans_lt (not_le.mp hle))]
  rw [hlhs, hdet, prod_const_one, mul_one, jacobiUpsCoeff_def,
    prod_gamma_betaNumber_mul_factorial_div γ₁ hμ hν_col]
  have hsign : (-1 : ℝ) ^ (μ.card - ν.card) = (-1 : ℝ) ^ (μ.card + ν.card) := by
    have hle : ν.card ≤ μ.card := card_le_of_le hν_le hμ
    rw [show μ.card + ν.card = (μ.card - ν.card) + 2 * ν.card by omega, pow_add, pow_mul]; simp
  rw [hsign]
  change _ = (-1 : ℝ) ^ (μ.card + ν.card) * (∏ j : Fin n, rowW j) *
    ((μ.shiftedGammaProd n γ₁ * μ.shiftedGammaProd n 0) /
      (ν.shiftedGammaProd n γ₁ * ν.shiftedGammaProd n 0)) * A.det
  ring

end JacobiTransitions

end MvPolynomial
