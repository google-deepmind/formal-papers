module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Unitary Dilations of Rectangular Contractions and Gram Equivalence

This module develops three foundational tools for rectangular matrices over an `[RCLike 𝕜]` scalar
field (`ℝ` or `ℂ`) indexed by arbitrary finite types `ι` and `μ`:

1. **Rectangular unitary singular value decomposition**: every `F : Matrix ι μ 𝕜` factors as
   `F = U * Σ * Vᴴ` with `U : unitaryGroup ι 𝕜`, `V : unitaryGroup μ 𝕜`, index bijections
   `eι : ι ≃ Fin (Fintype.card ι)`, `eμ : μ ≃ Fin (Fintype.card μ)`, and nonnegative real singular
   values `σ : ℕ → ℝ`; moreover `(1 - Fᴴ * F).PosSemidef` forces `σ k ≤ 1` for every
   `k < min (Fintype.card ι) (Fintype.card μ)`.
2. **Symmetric unitary dilation of rectangular contractions**: a matrix `F : Matrix ι μ 𝕜`
   satisfies `(1 - Fᴴ * F).PosSemidef` (equivalently `‖F‖ ≤ 1` in `Matrix.Norms.L2Operator`) if
   and only if there exists a transpose-symmetric unitary matrix `Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜`
   (`Θ = Θᵀ` and `Θᴴ * Θ = 1`) whose lower-left block `Θ.toBlocks₂₁` equals `F`.
3. **Gram-matrix unitary equivalence (rectangular polar / Douglas characterization)**:
   `X * Xᴴ = Y * Yᴴ` holds for `X, Y : Matrix ι μ 𝕜` if and only if `X = Y * Q` for some
   `Q : unitaryGroup μ 𝕜`. In particular, for a positive semidefinite `Rx : Matrix ι ι 𝕜`,
   `X * Xᴴ = Rx` if and only if `X = CFC.sqrt Rx * Q` for some `Q : unitaryGroup ι 𝕜`.
4. **Non-vacuity and sharpness checks**: a concrete non-square complex strict contraction
   admitting a symmetric unitary dilation, a sharpness counterexample `2 • 1` admitting no unitary
   dilation, and a non-square Gram-equivalent pair.

All results are proved under standard Lean axioms.

## Main declarations

- **Rectangular SVD**: `Matrix.exists_unitary_rectangular_svd`,
  `Matrix.svd_sigma_le_one_of_posSemidef_one_sub`,
  `Matrix.exists_unitary_rectangular_svd_of_posSemidef_one_sub`.
- **Symmetric unitary dilation**:
  `Matrix.posSemidef_one_sub_conjTranspose_mul_self_of_unitary_toBlocks₂₁`,
  `Matrix.exists_isSymm_unitary_toBlocks₂₁_of_posSemidef_one_sub`,
  `Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary`,
  `Matrix.l2_opNorm_le_one_iff_exists_isSymm_unitary`.
- **Gram-matrix unitary equivalence**:
  `Matrix.exists_unitary_mul_right_of_mul_conjTranspose_eq`,
  `Matrix.mul_conjTranspose_eq_iff_exists_unitary_mul_right`,
  `Matrix.mul_conjTranspose_eq_iff_exists_sqrt_mul_unitary`.
- **Sanity and sharpness checks**: `Matrix.exists_isSymm_unitary_dilation_witness_fin_two_one`,
  `Matrix.not_exists_unitary_dilation_two_smul_one_fin_two`,
  `Matrix.exists_unitary_mul_right_witness_fin_one_two`.

## References

* Ziang Liu, Zheyu Wu, Bruno Clerckx, *Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar
  Sensing: Transmit Beamforming Design and DoA Estimation*, arXiv:2605.21020 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Rectangular Unitary Singular Value Decomposition -/

section RectangularSVD

variable {𝕜 ι μ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

private lemma unitaryGroup_toLinearIsometryEquiv_toLinearMap (U : unitaryGroup ι 𝕜) :
    ((UnitaryGroup.toLinearIsometryEquiv U :
      EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :
      EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) = (U : Matrix ι ι 𝕜).toEuclideanLin := by
  ext x i
  simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]

omit [DecidableEq ι] in
private lemma toLin_reindex_eq_toEuclideanLin (eι : ι ≃ Fin (Fintype.card ι))
    (eμ : μ ≃ Fin (Fintype.card μ)) (σ : ℕ → ℝ) :
    Matrix.toLin ((EuclideanSpace.basisFun μ 𝕜).reindex eμ).toBasis
      ((EuclideanSpace.basisFun ι 𝕜).reindex eι).toBasis
      (Matrix.of fun (j : Fin (Fintype.card ι)) (i : Fin (Fintype.card μ)) ↦
        if (j : ℕ) = (i : ℕ) then (σ i : 𝕜) else 0) =
      (Matrix.of fun i j ↦
        if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0).toEuclideanLin := by
  refine ((EuclideanSpace.basisFun μ 𝕜).reindex eμ).toBasis.ext fun k ↦ ?_
  rw [Matrix.toLin_self, toEuclideanLin_eq_toLin_orthonormal]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply]
  rw [← (EuclideanSpace.basisFun μ 𝕜).coe_toBasis, Matrix.toLin_self]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [← eι.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [of_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- **Rectangular unitary singular value decomposition**: every finite matrix `F : Matrix ι μ 𝕜`
over `[RCLike 𝕜]` factors as `F = U * Σ * Vᴴ`, where `U` and `V` are unitary matrices, `eι` and
`eμ` enumerate `ι` and `μ`, and `Σ` has nonnegative real singular values `σ : ℕ → ℝ` on its main
diagonal. -/
theorem exists_unitary_rectangular_svd (F : Matrix ι μ 𝕜) :
    ∃ (U : unitaryGroup ι 𝕜) (V : unitaryGroup μ 𝕜) (σ : ℕ → ℝ)
      (eι : ι ≃ Fin (Fintype.card ι)) (eμ : μ ≃ Fin (Fintype.card μ)),
      (∀ k, 0 ≤ σ k) ∧
      F = (U : Matrix ι ι 𝕜) *
        (Matrix.of fun i j ↦ if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0) *
        (V : Matrix μ μ 𝕜)ᴴ := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
  let bι := (EuclideanSpace.basisFun ι 𝕜).reindex eι
  let bμ := (EuclideanSpace.basisFun μ 𝕜).reindex eμ
  let A : EuclideanSpace 𝕜 μ →ₗ[𝕜] EuclideanSpace 𝕜 ι := F.toEuclideanLin
  obtain ⟨U_lin, V_lin, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp bμ bι
  obtain ⟨U, hU⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective U_lin
  obtain ⟨V', hV'⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective V_lin
  let V : unitaryGroup μ 𝕜 := V'⁻¹
  have hVh : (V : Matrix μ μ 𝕜)ᴴ = (V' : Matrix μ μ 𝕜) := by
    change ((V'⁻¹ : unitaryGroup μ 𝕜) : Matrix μ μ 𝕜)ᴴ = (V' : Matrix μ μ 𝕜)
    simp [star_eq_conjTranspose]
  refine ⟨U, V, fun k ↦ A.singularValues k, eι, eμ, fun k ↦ A.singularValues_nonneg k, ?_⟩
  apply toEuclideanLin.injective
  have hS := toLin_reindex_eq_toEuclideanLin (𝕜 := 𝕜) eι eμ (fun k ↦ A.singularValues k)
  have hmul : (((U : Matrix ι ι 𝕜) *
        (Matrix.of fun i j ↦
          if (eι i : ℕ) = (eμ j : ℕ) then (A.singularValues (eι i) : 𝕜) else 0)) *
        (V : Matrix μ μ 𝕜)ᴴ).toEuclideanLin =
      (U : Matrix ι ι 𝕜).toEuclideanLin ∘ₗ
        (Matrix.of fun i j ↦
          if (eι i : ℕ) = (eμ j : ℕ) then (A.singularValues (eι i) : 𝕜) else 0).toEuclideanLin ∘ₗ
        ((V : Matrix μ μ 𝕜)ᴴ).toEuclideanLin := by
    ext x i
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, hVh, ← unitaryGroup_toLinearIsometryEquiv_toLinearMap U,
    ← unitaryGroup_toLinearIsometryEquiv_toLinearMap V', hU, hV', ← hS]
  exact hA

/-- If `F` has a rectangular SVD with nonnegative singular values `σ` and `1 - Fᴴ * F` is positive
semidefinite, then `σ k ≤ 1` for every `k < min (Fintype.card ι) (Fintype.card μ)`. -/
theorem svd_sigma_le_one_of_posSemidef_one_sub {F : Matrix ι μ 𝕜}
    {U : unitaryGroup ι 𝕜} {V : unitaryGroup μ 𝕜} {σ : ℕ → ℝ}
    {eι : ι ≃ Fin (Fintype.card ι)} {eμ : μ ≃ Fin (Fintype.card μ)}
    (hσ : ∀ k, 0 ≤ σ k)
    (hF : F = (U : Matrix ι ι 𝕜) *
      (Matrix.of fun i j ↦ if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0) *
      (V : Matrix μ μ 𝕜)ᴴ)
    (hpsd : (1 - Fᴴ * F).PosSemidef) :
    ∀ k < min (Fintype.card ι) (Fintype.card μ), σ k ≤ 1 := by
  intro k hk
  have hkι : k < Fintype.card ι := lt_of_lt_of_le hk (min_le_left _ _)
  have hkμ : k < Fintype.card μ := lt_of_lt_of_le hk (min_le_right _ _)
  let S : Matrix ι μ 𝕜 :=
    Matrix.of fun i j ↦ if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0
  have hF_eq : F = (U : Matrix ι ι 𝕜) * S * (V : Matrix μ μ 𝕜)ᴴ := hF
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hV : (V : Matrix μ μ 𝕜)ᴴ * (V : Matrix μ μ 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hconj : (V : Matrix μ μ 𝕜)ᴴ * (1 - Fᴴ * F) * (V : Matrix μ μ 𝕜) = 1 - Sᴴ * S := by
    rw [hF_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    rw [hV, Matrix.mul_one, ← Matrix.mul_assoc (U : Matrix ι ι 𝕜)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (V : Matrix μ μ 𝕜)ᴴ, hV, Matrix.one_mul]
  have hpsdS : (1 - Sᴴ * S).PosSemidef := by
    rw [← hconj]
    exact hpsd.conjTranspose_mul_mul_same (V : Matrix μ μ 𝕜)
  let j₀ : μ := eμ.symm ⟨k, hkμ⟩
  let i₀ : ι := eι.symm ⟨k, hkι⟩
  have hdiag : (0 : 𝕜) ≤ (1 - Sᴴ * S : Matrix μ μ 𝕜) j₀ j₀ := hpsdS.diag_nonneg
  have hSentry : (Sᴴ * S) j₀ j₀ = ((σ k ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [S, conjTranspose_apply, of_apply, i₀, j₀, Equiv.apply_symm_apply, ↓reduceIte,
        RCLike.star_def, RCLike.conj_ofReal, sq, RCLike.ofReal_mul]
    · intro i _ hi
      have hne : (eι i : ℕ) ≠ (eμ j₀ : ℕ) := by
        intro heq
        apply hi
        apply eι.injective
        apply Fin.ext
        simpa [i₀, j₀] using heq
      simp [S, hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [Matrix.sub_apply, one_apply_eq, hSentry] at hdiag
  have hreal : (0 : ℝ) ≤ 1 - σ k ^ 2 := by
    have : (0 : 𝕜) ≤ ((1 - σ k ^ 2 : ℝ) : 𝕜) := by
      simpa only [RCLike.ofReal_sub, RCLike.ofReal_one] using hdiag
    exact RCLike.ofReal_nonneg.mp this
  have hsq : σ k ^ 2 ≤ 1 ^ 2 := by linarith
  exact (sq_le_sq₀ (hσ k) zero_le_one).mp hsq

/-- Rectangular unitary SVD of a contraction `F` (`(1 - Fᴴ * F).PosSemidef`) with singular values
satisfying `0 ≤ σ k ≤ 1` for all `k : ℕ` and `σ k = 0` for `min (card ι) (card μ) ≤ k`. -/
theorem exists_unitary_rectangular_svd_of_posSemidef_one_sub {F : Matrix ι μ 𝕜}
    (hF : (1 - Fᴴ * F).PosSemidef) :
    ∃ (U : unitaryGroup ι 𝕜) (V : unitaryGroup μ 𝕜) (σ : ℕ → ℝ)
      (eι : ι ≃ Fin (Fintype.card ι)) (eμ : μ ≃ Fin (Fintype.card μ)),
      (∀ k, 0 ≤ σ k ∧ σ k ≤ 1) ∧
      (∀ k, min (Fintype.card ι) (Fintype.card μ) ≤ k → σ k = 0) ∧
      F = (U : Matrix ι ι 𝕜) *
        (Matrix.of fun i j ↦ if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0) *
        (V : Matrix μ μ 𝕜)ᴴ := by
  obtain ⟨U, V, σ, eι, eμ, hσ0, hfac⟩ := exists_unitary_rectangular_svd F
  have hσ1 := svd_sigma_le_one_of_posSemidef_one_sub hσ0 hfac hF
  let σ' : ℕ → ℝ := fun k ↦ if k < min (Fintype.card ι) (Fintype.card μ) then σ k else 0
  refine ⟨U, V, σ', eι, eμ, ?_, ?_, ?_⟩
  · intro k
    dsimp [σ']
    split_ifs with hk
    · exact ⟨hσ0 k, hσ1 k hk⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro k hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)
  · rw [hfac]
    congr 2
    ext i j
    simp only [of_apply, σ']
    split_ifs with hij hlt
    · rfl
    · exfalso
      apply hlt
      exact lt_min (eι i).isLt (hij ▸ (eμ j).isLt)
    · rfl

end RectangularSVD

/-! ### 2. Symmetric Unitary Dilation of Rectangular Contractions -/

section SymmetricUnitaryDilation

variable {𝕜 ι μ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

private lemma map_star_eq_conjTranspose_transpose {α β : Type*} (M : Matrix α β 𝕜) :
    M.map star = (Mᴴ)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma map_star_transpose {α β : Type*} (M : Matrix α β 𝕜) :
    (M.map star)ᵀ = Mᴴ := by
  ext i j; simp [conjTranspose_apply]

private lemma map_star_conjTranspose {α β : Type*} (M : Matrix α β 𝕜) :
    (M.map star)ᴴ = Mᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma transpose_conjTranspose_eq_map_star {α β : Type*} (M : Matrix α β 𝕜) :
    (Mᵀ)ᴴ = M.map star := by
  ext i j; simp [conjTranspose_apply]

private lemma transpose_mul_map_star_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (W : unitaryGroup α 𝕜) :
    (W : Matrix α α 𝕜)ᵀ * (W : Matrix α α 𝕜).map star = 1 := by
  have hW : (W : Matrix α α 𝕜)ᴴ * (W : Matrix α α 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp W.property
  rw [map_star_eq_conjTranspose_transpose, ← Matrix.transpose_mul, hW, Matrix.transpose_one]

private lemma map_star_mul_transpose_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (W : unitaryGroup α 𝕜) :
    (W : Matrix α α 𝕜).map star * (W : Matrix α α 𝕜)ᵀ = 1 := by
  have hW : (W : Matrix α α 𝕜) * (W : Matrix α α 𝕜)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.property
  rw [map_star_eq_conjTranspose_transpose, ← Matrix.transpose_mul, hW, Matrix.transpose_one]

/-- If `Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜` is unitary (`Θᴴ * Θ = 1`) and its lower-left block equals
`F`, then `1 - Fᴴ * F` is positive semidefinite. -/
theorem posSemidef_one_sub_conjTranspose_mul_self_of_unitary_toBlocks₂₁
    {F : Matrix ι μ 𝕜} {Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜}
    (hunit : Θᴴ * Θ = 1) (h21 : Θ.toBlocks₂₁ = F) :
    (1 - Fᴴ * F).PosSemidef := by
  have h11 : Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ + Θ.toBlocks₂₁ᴴ * Θ.toBlocks₂₁ = 1 := by
    have hblock : (Θᴴ * Θ).toBlocks₁₁ = (1 : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜).toBlocks₁₁ := by
      rw [hunit]
    have hdecomp : Θ = fromBlocks Θ.toBlocks₁₁ Θ.toBlocks₁₂ Θ.toBlocks₂₁ Θ.toBlocks₂₂ :=
      (fromBlocks_toBlocks Θ).symm
    conv_lhs at hblock => rw [hdecomp]
    simpa [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] using hblock
  rw [h21] at h11
  rw [show 1 - Fᴴ * F = Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ by rw [← h11, add_sub_cancel_right]]
  exact posSemidef_conjTranspose_mul_self Θ.toBlocks₁₁

/-- **Symmetric unitary dilation of a rectangular contraction**: if `(1 - Fᴴ * F).PosSemidef`,
then `F : Matrix ι μ 𝕜` embeds as the lower-left block `Θ.toBlocks₂₁` of a transpose-symmetric
unitary matrix `Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜` (`Θ = Θᵀ` and `Θᴴ * Θ = 1`). -/
theorem exists_isSymm_unitary_toBlocks₂₁_of_posSemidef_one_sub {F : Matrix ι μ 𝕜}
    (hF : (1 - Fᴴ * F).PosSemidef) :
    ∃ Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜, Θ = Θᵀ ∧ Θᴴ * Θ = 1 ∧ Θ.toBlocks₂₁ = F := by
  obtain ⟨U, V, σ, eι, eμ, hσ01, hσzero, hfac⟩ :=
    exists_unitary_rectangular_svd_of_posSemidef_one_sub hF
  let Um : Matrix ι ι 𝕜 := (U : Matrix ι ι 𝕜)
  let Vm : Matrix μ μ 𝕜 := (V : Matrix μ μ 𝕜)
  have hUhU : Umᴴ * Um = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hVVh : Vm * Vmᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  have hVtVs : Vmᵀ * Vm.map star = 1 := transpose_mul_map_star_of_unitary V
  have hUsUt : Um.map star * Umᵀ = 1 := map_star_mul_transpose_of_unitary U
  let S : Matrix ι μ 𝕜 :=
    Matrix.of fun i j ↦ if (eι i : ℕ) = (eμ j : ℕ) then (σ (eι i) : 𝕜) else 0
  have hF_eq : F = Um * S * Vmᴴ := hfac
  let dμ : μ → ℝ := fun j ↦ Real.sqrt (1 - σ (eμ j) ^ 2)
  let dι : ι → ℝ := fun i ↦ -Real.sqrt (1 - σ (eι i) ^ 2)
  let Dμ : Matrix μ μ 𝕜 := diagonal fun j ↦ (dμ j : 𝕜)
  let Dι : Matrix ι ι 𝕜 := diagonal fun i ↦ (dι i : 𝕜)
  let A : Matrix μ μ 𝕜 := Vm.map star * Dμ * Vmᴴ
  let D : Matrix ι ι 𝕜 := Um * Dι * Umᵀ
  let Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜 := fromBlocks A Fᵀ F D
  have hSh : Sᴴ = Sᵀ := by
    ext j i
    simp only [S, conjTranspose_apply, transpose_apply, of_apply]
    split_ifs <;> simp [RCLike.star_def]
  have hSstar : S.map star = S := by
    ext i j
    simp only [S, map_apply, of_apply]
    split_ifs <;> simp [RCLike.star_def]
  have hDμh : Dμᴴ = Dμ := by
    ext j₁ j₂; simp only [Dμ, conjTranspose_apply, diagonal_apply]
    by_cases h : j₂ = j₁
    · subst h; simp [RCLike.star_def]
    · simp [h, Ne.symm h]
  have hDιh : Dιᴴ = Dι := by
    ext i₁ i₂; simp only [Dι, conjTranspose_apply, diagonal_apply]
    by_cases h : i₂ = i₁
    · subst h; simp [RCLike.star_def]
    · simp [h, Ne.symm h]
  have hsq_nonneg : ∀ k, 0 ≤ 1 - σ k ^ 2 := fun k ↦ by have hk := hσ01 k; nlinarith
  have hDμ_sq_add : Dμ * Dμ + Sᵀ * S = 1 := by
    ext j₁ j₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hdiag : ∑ k, Dμ j₁ k * Dμ k j₂ =
        if j₁ = j₂ then ((1 - σ (eμ j₁) ^ 2 : ℝ) : 𝕜) else 0 := by
      rw [Finset.sum_eq_single j₁]
      · simp only [Dμ, diagonal_apply_eq, diagonal_apply]
        split_ifs with h
        · subst h; rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hsq_nonneg _)]
        · simp
      · intro k _ hk; simp [Dμ, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
    have hgram : ∑ i, Sᵀ j₁ i * S i j₂ =
        if j₁ = j₂ then ((σ (eμ j₁) ^ 2 : ℝ) : 𝕜) else 0 := by
      by_cases hlt : (eμ j₁ : ℕ) < Fintype.card ι
      · let i₀ : ι := eι.symm ⟨eμ j₁, hlt⟩
        rw [Finset.sum_eq_single i₀]
        · simp only [S, transpose_apply, of_apply, i₀, Equiv.apply_symm_apply, ↓reduceIte]
          by_cases hj : j₁ = j₂
          · subst hj; simp [sq, RCLike.ofReal_mul]
          · have hne : (eμ j₁ : ℕ) ≠ (eμ j₂ : ℕ) :=
              fun heq ↦ hj (eμ.injective (Fin.ext heq))
            simp [hj, hne]
        · intro i _ hi
          have hne : (eι i : ℕ) ≠ (eμ j₁ : ℕ) := fun heq ↦ hi (eι.injective (Fin.ext (by
            simpa [i₀] using heq)))
          simp [S, hne]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      · have hzero : σ (eμ j₁) = 0 :=
          hσzero _ (le_trans (min_le_left _ _) (not_lt.mp hlt))
        rw [Finset.sum_eq_zero]
        · split_ifs <;> simp [hzero]
        · intro i _
          have hne : (eι i : ℕ) ≠ (eμ j₁ : ℕ) :=
            ne_of_lt (lt_of_lt_of_le (eι i).isLt (not_lt.mp hlt))
          simp [S, hne]
    rw [hdiag, hgram]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, one_apply_eq, ← RCLike.ofReal_add, sub_add_cancel, RCLike.ofReal_one]
    · simp [hj, one_apply_ne hj]
  have hDι_sq_add : S * Sᵀ + Dι * Dι = 1 := by
    ext i₁ i₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hdiag : ∑ k, Dι i₁ k * Dι k i₂ =
        if i₁ = i₂ then ((1 - σ (eι i₁) ^ 2 : ℝ) : 𝕜) else 0 := by
      rw [Finset.sum_eq_single i₁]
      · simp only [Dι, diagonal_apply_eq, diagonal_apply]
        split_ifs with h
        · subst h
          rw [← RCLike.ofReal_mul]
          simp only [dι, neg_mul_neg, Real.mul_self_sqrt (hsq_nonneg _)]
        · simp
      · intro k _ hk; simp [Dι, Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
    have hgram : ∑ j, S i₁ j * Sᵀ j i₂ =
        if i₁ = i₂ then ((σ (eι i₁) ^ 2 : ℝ) : 𝕜) else 0 := by
      by_cases hlt : (eι i₁ : ℕ) < Fintype.card μ
      · let j₀ : μ := eμ.symm ⟨eι i₁, hlt⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [S, transpose_apply, of_apply, j₀, Equiv.apply_symm_apply, ↓reduceIte]
          by_cases hi : i₁ = i₂
          · subst hi; simp [sq, RCLike.ofReal_mul]
          · have hne : (eι i₂ : ℕ) ≠ (eι i₁ : ℕ) :=
              fun heq ↦ hi (eι.injective (Fin.ext heq)).symm
            simp [hi, hne]
        · intro j _ hj
          have hne : (eι i₁ : ℕ) ≠ (eμ j : ℕ) := fun heq ↦ hj (eμ.injective (Fin.ext (by
            simpa [j₀] using heq.symm)))
          simp [S, hne]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · have hzero : σ (eι i₁) = 0 :=
          hσzero _ (le_trans (min_le_right _ _) (not_lt.mp hlt))
        rw [Finset.sum_eq_zero]
        · split_ifs <;> simp [hzero]
        · intro j _
          have hne : (eι i₁ : ℕ) ≠ (eμ j : ℕ) :=
            ne_of_gt (lt_of_lt_of_le (eμ j).isLt (not_lt.mp hlt))
          simp [S, hne]
    rw [hgram, hdiag]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte, one_apply_eq, ← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one]
    · simp [hi, one_apply_ne hi]
  have hcross : Dμ * Sᵀ + Sᵀ * Dι = 0 := by
    ext j i
    rw [Matrix.add_apply, Matrix.zero_apply, diagonal_mul, mul_diagonal]
    simp only [S, transpose_apply, of_apply]
    split_ifs with h
    · rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
      simp [dμ, dι, h, mul_comm]
    · simp
  have hAh : Aᴴ = Vm * Dμ * Vmᵀ := by
    simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hDμh,
      map_star_conjTranspose, Matrix.mul_assoc]
  have hDh : Dᴴ = Um.map star * Dι * Umᴴ := by
    simp only [D, conjTranspose_mul, hDιh, transpose_conjTranspose_eq_map_star, Matrix.mul_assoc]
  have hFh : Fᴴ = Vm * Sᵀ * Umᴴ := by
    rw [hF_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hSh, Matrix.mul_assoc]
  have hFt : Fᵀ = Vm.map star * Sᵀ * Umᵀ := by
    rw [hF_eq]
    simp only [Matrix.transpose_mul, ← map_star_eq_conjTranspose_transpose, Matrix.mul_assoc]
  have hFth : (Fᵀ)ᴴ = Um.map star * S * Vmᵀ := by
    rw [hFt]
    simp only [conjTranspose_mul, transpose_conjTranspose_eq_map_star, map_star_conjTranspose,
      hSstar, Matrix.mul_assoc]
  have hblock11 : Aᴴ * A + Fᴴ * F = 1 := by
    have h1 : Aᴴ * A = Vm * (Dμ * Dμ) * Vmᴴ := by
      rw [hAh]
      calc Vm * Dμ * Vmᵀ * (Vm.map star * Dμ * Vmᴴ)
          = Vm * Dμ * (Vmᵀ * Vm.map star) * Dμ * Vmᴴ := by simp [Matrix.mul_assoc]
        _ = Vm * (Dμ * Dμ) * Vmᴴ := by rw [hVtVs]; simp [Matrix.mul_assoc]
    have h2 : Fᴴ * F = Vm * (Sᵀ * S) * Vmᴴ := by
      rw [hFh, hF_eq]
      calc Vm * Sᵀ * Umᴴ * (Um * S * Vmᴴ)
          = Vm * Sᵀ * (Umᴴ * Um) * S * Vmᴴ := by simp [Matrix.mul_assoc]
        _ = Vm * (Sᵀ * S) * Vmᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hDμ_sq_add, Matrix.mul_one, hVVh]
  have hblock12 : Aᴴ * Fᵀ + Fᴴ * D = 0 := by
    have h1 : Aᴴ * Fᵀ = Vm * (Dμ * Sᵀ) * Umᵀ := by
      rw [hAh, hFt]
      calc Vm * Dμ * Vmᵀ * (Vm.map star * Sᵀ * Umᵀ)
          = Vm * Dμ * (Vmᵀ * Vm.map star) * Sᵀ * Umᵀ := by simp [Matrix.mul_assoc]
        _ = Vm * (Dμ * Sᵀ) * Umᵀ := by rw [hVtVs]; simp [Matrix.mul_assoc]
    have h2 : Fᴴ * D = Vm * (Sᵀ * Dι) * Umᵀ := by
      rw [hFh]
      calc Vm * Sᵀ * Umᴴ * (Um * Dι * Umᵀ)
          = Vm * Sᵀ * (Umᴴ * Um) * Dι * Umᵀ := by simp [Matrix.mul_assoc]
        _ = Vm * (Sᵀ * Dι) * Umᵀ := by rw [hUhU]; simp [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hcross, Matrix.mul_zero, Matrix.zero_mul]
  have hblock21 : (Fᵀ)ᴴ * A + Dᴴ * F = 0 := by
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_zero] using congrArg conjTranspose hblock12
  have hblock22 : (Fᵀ)ᴴ * Fᵀ + Dᴴ * D = 1 := by
    have h1 : (Fᵀ)ᴴ * Fᵀ = Um.map star * (S * Sᵀ) * Umᵀ := by
      rw [hFth, hFt]
      calc Um.map star * S * Vmᵀ * (Vm.map star * Sᵀ * Umᵀ)
          = Um.map star * S * (Vmᵀ * Vm.map star) * Sᵀ * Umᵀ := by simp [Matrix.mul_assoc]
        _ = Um.map star * (S * Sᵀ) * Umᵀ := by rw [hVtVs]; simp [Matrix.mul_assoc]
    have h2 : Dᴴ * D = Um.map star * (Dι * Dι) * Umᵀ := by
      rw [hDh]
      calc Um.map star * Dι * Umᴴ * (Um * Dι * Umᵀ)
          = Um.map star * Dι * (Umᴴ * Um) * Dι * Umᵀ := by simp [Matrix.mul_assoc]
        _ = Um.map star * (Dι * Dι) * Umᵀ := by rw [hUhU]; simp [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hDι_sq_add, Matrix.mul_one, hUsUt]
  refine ⟨Θ, ?_, ?_, ?_⟩
  · have hAt : Aᵀ = A := by
      have hDμt : Dμᵀ = Dμ := by simp [Dμ]
      simp only [A, Matrix.transpose_mul, hDμt, map_star_transpose,
        ← map_star_eq_conjTranspose_transpose, Matrix.mul_assoc]
    have hDt : Dᵀ = D := by
      have hDιt : Dιᵀ = Dι := by simp [Dι]
      simp only [D, Matrix.transpose_mul, transpose_transpose, hDιt, Matrix.mul_assoc]
    simp only [Θ, fromBlocks_transpose, transpose_transpose, hAt, hDt]
  · simp only [Θ, fromBlocks_conjTranspose, fromBlocks_multiply, hblock11, hblock12, hblock21,
      hblock22, fromBlocks_one]
  · simp [Θ]

/-- A rectangular matrix `F : Matrix ι μ 𝕜` satisfies `(1 - Fᴴ * F).PosSemidef` if and only if
there exists a transpose-symmetric unitary matrix `Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜` with lower-left
block `Θ.toBlocks₂₁ = F`. -/
theorem posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary (F : Matrix ι μ 𝕜) :
    (1 - Fᴴ * F).PosSemidef ↔
      ∃ Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜, Θ = Θᵀ ∧ Θᴴ * Θ = 1 ∧ Θ.toBlocks₂₁ = F :=
  ⟨exists_isSymm_unitary_toBlocks₂₁_of_posSemidef_one_sub,
    fun ⟨_, _, hunit, h21⟩ ↦
      posSemidef_one_sub_conjTranspose_mul_self_of_unitary_toBlocks₂₁ hunit h21⟩

open scoped Matrix.Norms.L2Operator in
/-- A rectangular matrix `F : Matrix ι μ 𝕜` is an `ℓ²` operator contraction (`‖F‖ ≤ 1`) if and
only if there exists a transpose-symmetric unitary matrix `Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜` with
lower-left block `Θ.toBlocks₂₁ = F`. -/
theorem l2_opNorm_le_one_iff_exists_isSymm_unitary (F : Matrix ι μ 𝕜) :
    ‖F‖ ≤ 1 ↔
      ∃ Θ : Matrix (μ ⊕ ι) (μ ⊕ ι) 𝕜, Θ = Θᵀ ∧ Θᴴ * Θ = 1 ∧ Θ.toBlocks₂₁ = F := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  exact posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary F

end SymmetricUnitaryDilation

/-! ### 3. Gram-Matrix Unitary Equivalence -/

section GramEquivalence

variable {𝕜 ι μ : Type*} [RCLike 𝕜] [Fintype μ] [DecidableEq μ]

/-- **Gram-matrix unitary equivalence (rectangular Douglas / polar lemma)**: if `X * Xᴴ = Y * Yᴴ`
for `X, Y : Matrix ι μ 𝕜`, then `X = Y * Q` for some unitary matrix `Q : unitaryGroup μ 𝕜`. -/
theorem exists_unitary_mul_right_of_mul_conjTranspose_eq {X Y : Matrix ι μ 𝕜}
    (h : X * Xᴴ = Y * Yᴴ) :
    ∃ Q : unitaryGroup μ 𝕜, X = Y * (Q : Matrix μ μ 𝕜) := by
  let u : ι → EuclideanSpace 𝕜 μ := fun i ↦ WithLp.toLp 2 (star (Y i))
  let v : ι → EuclideanSpace 𝕜 μ := fun i ↦ WithLp.toLp 2 (star (X i))
  have hinner : ∀ i j, ⟪u i, u j⟫_𝕜 = ⟪v i, v j⟫_𝕜 := by
    intro i j
    have hij := congrFun (congrFun h i) j
    have hu : ⟪u i, u j⟫_𝕜 = (Y * Yᴴ) i j := by
      simp only [u, PiLp.inner_apply, Pi.star_apply, RCLike.inner_apply, RCLike.star_def,
        starRingEnd_self_apply, Matrix.mul_apply, conjTranspose_apply, mul_comm]
    have hv : ⟪v i, v j⟫_𝕜 = (X * Xᴴ) i j := by
      simp only [v, PiLp.inner_apply, Pi.star_apply, RCLike.inner_apply, RCLike.star_def,
        starRingEnd_self_apply, Matrix.mul_apply, conjTranspose_apply, mul_comm]
    rw [hu, hv, hij]
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
  obtain ⟨P, hP⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective e
  refine ⟨P⁻¹, ?_⟩
  ext i k
  have hik : ((P : Matrix μ μ 𝕜) *ᵥ star (Y i)) k = star (X i k) := by
    have hi := congrArg (fun x : EuclideanSpace 𝕜 μ ↦ x.ofLp k) (hP ▸ he i)
    simpa [u, v, UnitaryGroup.toLinearIsometryEquiv_apply] using hi
  have hstar := congrArg star hik
  rw [star_star] at hstar
  rw [← hstar, Matrix.mul_apply, mulVec, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mul_comm]

/-- Two matrices `X, Y : Matrix ι μ 𝕜` have equal Gram matrices `X * Xᴴ = Y * Yᴴ` if and only if
they differ by right multiplication by a unitary matrix `Q : unitaryGroup μ 𝕜`. -/
theorem mul_conjTranspose_eq_iff_exists_unitary_mul_right (X Y : Matrix ι μ 𝕜) :
    X * Xᴴ = Y * Yᴴ ↔ ∃ Q : unitaryGroup μ 𝕜, X = Y * (Q : Matrix μ μ 𝕜) := by
  constructor
  · exact exists_unitary_mul_right_of_mul_conjTranspose_eq
  · rintro ⟨Q, rfl⟩
    have hQ : (Q : Matrix μ μ 𝕜) * (Q : Matrix μ μ 𝕜)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q : Matrix μ μ 𝕜),
      hQ, Matrix.one_mul]

/-- For a positive semidefinite matrix `Rx : Matrix ι ι 𝕜`, a square matrix `X : Matrix ι ι 𝕜`
satisfies `X * Xᴴ = Rx` if and only if `X = CFC.sqrt Rx * Q` for some unitary `Q`. -/
theorem mul_conjTranspose_eq_iff_exists_sqrt_mul_unitary [Fintype ι] [DecidableEq ι]
    {Rx : Matrix ι ι 𝕜} (hRx : Rx.PosSemidef) (X : Matrix ι ι 𝕜) :
    X * Xᴴ = Rx ↔ ∃ Q : unitaryGroup ι 𝕜, X = CFC.sqrt Rx * (Q : Matrix ι ι 𝕜) := by
  have hsqrt_psd : (CFC.sqrt Rx).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rx)
  have hsqrt_gram : CFC.sqrt Rx * (CFC.sqrt Rx)ᴴ = Rx := by
    rw [hsqrt_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Rx hRx.nonneg
  conv_lhs => rw [← hsqrt_gram]
  exact mul_conjTranspose_eq_iff_exists_unitary_mul_right X (CFC.sqrt Rx)

end GramEquivalence

/-! ### 4. Concrete Sanity and Sharpness Checks -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete non-square complex contraction witness: `F = [1/2; i/2]` is a strict `ℓ²`
contraction (`‖F‖ < 1`) and admits a transpose-symmetric unitary dilation in
`Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ`. -/
theorem exists_isSymm_unitary_dilation_witness_fin_two_one :
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 / 2 : ℂ)], ![Complex.I / 2]]
    ‖F‖ < 1 ∧
      ∃ Θ : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ,
        Θ = Θᵀ ∧ Θᴴ * Θ = 1 ∧ Θ.toBlocks₂₁ = F := by
  intro F
  have hlt : ‖F‖ < 1 := by
    have hle : ‖F‖ ≤ (3 / 4 : ℝ) := by
      rw [l2_opNorm_def, LinearEquiv.trans_apply,
        ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      intro x
      have hsq : ‖F.toEuclideanLin x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖x‖) ^ 2 := by
        have hFx : ‖F.toEuclideanLin x‖ ^ 2 = (1 / 2 : ℝ) * ‖x 0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [F, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
            of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_div,
            Complex.norm_I, norm_one, Complex.norm_ofNat]
          ring
        have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        rw [hFx, mul_pow, hx]
        nlinarith [sq_nonneg ‖x 0‖]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
    linarith
  exact ⟨hlt, (l2_opNorm_le_one_iff_exists_isSymm_unitary F).mp hlt.le⟩

/-- Sharpness counterexample: `2 • 1 : Matrix (Fin 2) (Fin 2) ℂ` has operator norm `2 > 1` and
admits no unitary dilation (symmetric or otherwise). -/
theorem not_exists_unitary_dilation_two_smul_one_fin_two :
    ¬ ∃ Θ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      Θᴴ * Θ = 1 ∧ Θ.toBlocks₂₁ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨Θ, hunit, h21⟩
  have hpsd := posSemidef_one_sub_conjTranspose_mul_self_of_unitary_toBlocks₂₁ hunit h21
  have hdiag : (0 : ℂ) ≤ (1 - ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0 := hpsd.diag_nonneg
  have hval : (1 - ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0 = ((-3 : ℝ) : ℂ) := by
    simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, star_ofNat]
    norm_num
  rw [hval] at hdiag
  have hreal : (0 : ℝ) ≤ -3 := RCLike.ofReal_nonneg.mp hdiag
  linarith

/-- Non-square complex Gram-equivalence witness: distinct `1 × 2` complex row vectors with equal
Gram matrix `1` differ by a `2 × 2` unitary matrix on the right. -/
theorem exists_unitary_mul_right_witness_fin_one_two :
    let X : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0]]
    let Y : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![0, Complex.I]]
    X ≠ Y ∧ ∃ Q : unitaryGroup (Fin 2) ℂ, X = Y * (Q : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro X Y
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [X, Y] at h0
  · apply exists_unitary_mul_right_of_mul_conjTranspose_eq
    ext i j
    fin_cases i; fin_cases j
    simp [X, Y, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]

end Witnesses

end Matrix
