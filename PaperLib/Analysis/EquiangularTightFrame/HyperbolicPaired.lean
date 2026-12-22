module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Mutually Unbiased Equiangular Tight Frames and Hyperbolic-Symplectic Paired Difference Sets

Cross-coherence rigidity for mutually unbiased frame matrices over `RCLike` scalar fields, the
spectral equivalence between real unit-norm mutually unbiased equiangular tight frames (MUETFs) and
paired bi-equiangular `±1` sign matrices together with parameter integrality conditions, and the
infinite family of real MUETFs constructed from the hyperbolic quadratic form and its symplectic
polar form on `Fin (2 * s) → ZMod 2`.

## Main declarations

- Mutually unbiased frame matrices (`Matrix`): `Matrix.IsMutuallyUnbiased`,
  `Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply`,
  `Matrix.IsMutuallyUnbiased.card_mul_coherence_sq_eq`,
  `Matrix.IsMutuallyUnbiased.coherence_sq_eq_of_isETF`,
  `Matrix.IsMutuallyUnbiased.coherence_eq_inv_sqrt_of_unit`,
  `Matrix.isMutuallyUnbiased_one_hadamard_fin_two`,
  `Matrix.not_exists_isMutuallyUnbiased_one_self_fin_two`.
- Paired bi-equiangular sign matrices and MUETF equivalence (`Matrix`):
  `Matrix.IsPairedBiEquiangularSignMatrix`, `Matrix.IsPairedBiEquiangularSignMatrix.reindex`,
  `Matrix.unit_muetf_signMatrix_mul_transpose`, `Matrix.transpose_mul_unit_muetf_signMatrix`,
  `Matrix.isPairedBiEquiangularSignMatrix_of_unit_muetf`,
  `Matrix.exists_unit_muetf_of_isPairedBiEquiangularSignMatrix`,
  `Matrix.exists_unit_muetf_iff_exists_isPairedBiEquiangularSignMatrix`,
  `Matrix.IsPairedBiEquiangularSignMatrix.integrality`,
  `Matrix.isPairedBiEquiangularSignMatrix_hadamard_fin_two`,
  `Matrix.not_isPairedBiEquiangularSignMatrix_one_fin_two`.
- Hyperbolic-symplectic infinite family (`Matrix`): `Matrix.hyperbolicQuadForm`,
  `Matrix.hyperbolicSymplecticForm`, `Matrix.hyperbolicQuadForm_add`, `Matrix.zmodTwoSign`,
  `Matrix.one_add_zmodTwoSign_div_two`, `Matrix.one_sub_zmodTwoSign_div_two`,
  `Matrix.sum_zmodTwoSign_hyperbolicSymplecticForm`,
  `Matrix.sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic`, `Matrix.HyperbolicOneSet`,
  `Matrix.HyperbolicZeroSet`, `Matrix.card_hyperbolicOneSet`, `Matrix.card_hyperbolicZeroSet`,
  `Matrix.hyperbolicPairedMatrix`, `Matrix.hyperbolicPairedMatrix_mul_transpose`,
  `Matrix.transpose_mul_hyperbolicPairedMatrix`,
  `Matrix.hyperbolicPairedMatrix_mul_transpose_mul_self`,
  `Matrix.three_dvd_two_pow_two_mul_sub_one`, `Matrix.rank_hyperbolicPairedMatrix`,
  `Matrix.isPairedBiEquiangularSignMatrix_hyperbolicPairedMatrix`,
  `Matrix.exists_hyperbolic_unit_muetf`.

## References

* Beata Derȩgowska, Matthew Fickus, Simon Foucart, Barbara Lewandowska, *On the value of the
  fifth maximal projection constant*, arXiv:2206.01596 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Matrix

/-! ### Mutually unbiased frame matrices and cross-coherence rigidity -/

section MutuallyUnbiased

section GeneralField

variable {𝕜 I J₁ J₂ : Type*} [RCLike 𝕜] [Fintype I]

private lemma inner_frameCol_eq_conjTranspose_mul_other (Φ : Matrix I J₁ 𝕜) (Ψ : Matrix I J₂ 𝕜)
    (j₁ : J₁) (j₂ : J₂) : ⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜 = (Φᴴ * Ψ) j₁ j₂ := by
  simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- Two matrices `Φ : Matrix I J₁ 𝕜` and `Ψ : Matrix I J₂ 𝕜` are mutually unbiased with
cross-coherence `c` if `0 ≤ c` and every pair of columns `frameCol Φ j₁` and `frameCol Ψ j₂` has
inner-product norm `c`. -/
def IsMutuallyUnbiased (Φ : Matrix I J₁ 𝕜) (Ψ : Matrix I J₂ 𝕜) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ j₁ j₂, ‖⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜‖ = c

theorem isMutuallyUnbiased_def (Φ : Matrix I J₁ 𝕜) (Ψ : Matrix I J₂ 𝕜) (c : ℝ) :
    IsMutuallyUnbiased Φ Ψ c =
      (0 ≤ c ∧ ∀ j₁ j₂, ‖⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜‖ = c) := rfl

@[simp, grind =]
theorem isMutuallyUnbiased_iff {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {c : ℝ} :
    IsMutuallyUnbiased Φ Ψ c ↔
      0 ≤ c ∧ ∀ j₁ j₂, ‖⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜‖ = c := by rfl

/-- The cross-coherence `c` of mutually unbiased matrices is nonnegative. -/
theorem IsMutuallyUnbiased.coherence_nonneg {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {c : ℝ}
    (h : IsMutuallyUnbiased Φ Ψ c) : 0 ≤ c := h.1

/-- Every cross-inner product between columns of mutually unbiased matrices has norm `c`. -/
theorem IsMutuallyUnbiased.norm_inner_frameCol {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {c : ℝ}
    (h : IsMutuallyUnbiased Φ Ψ c) (j₁ : J₁) (j₂ : J₂) :
    ‖⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜‖ = c := h.2 j₁ j₂

/-- Symmetry of mutual unbiasedness with cross-coherence `c`. -/
theorem IsMutuallyUnbiased.symm {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {c : ℝ}
    (h : IsMutuallyUnbiased Φ Ψ c) : IsMutuallyUnbiased Ψ Φ c :=
  ⟨h.1, fun j₂ j₁ ↦ by rw [norm_inner_symm, h.2 j₁ j₂]⟩

/-- Entrywise cross-Gram characterization of `Matrix.IsMutuallyUnbiased`: `0 ≤ c` and every entry
of `Φᴴ * Ψ` has norm `c`. -/
theorem isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜}
    {c : ℝ} : IsMutuallyUnbiased Φ Ψ c ↔ 0 ≤ c ∧ ∀ j₁ j₂, ‖(Φᴴ * Ψ) j₁ j₂‖ = c := by
  simp_rw [isMutuallyUnbiased_iff, inner_frameCol_eq_conjTranspose_mul_other]

section TightRigidity

variable [DecidableEq I] [Fintype J₁]

/-- If `Φ` is an `A₁`-tight frame matrix and `Φ, Ψ` are mutually unbiased with cross-coherence `c`,
then `(Fintype.card J₁ : ℝ) * c ^ 2 = A₁ * ‖frameCol Ψ j₂‖ ^ 2` for every `j₂ : J₂`. -/
theorem IsMutuallyUnbiased.card_mul_coherence_sq_eq {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜}
    {A₁ c : ℝ} (hΦ : IsTightFrameMatrix Φ A₁) (hμ : IsMutuallyUnbiased Φ Ψ c) (j₂ : J₂) :
    (Fintype.card J₁ : ℝ) * c ^ 2 = A₁ * ‖frameCol Ψ j₂‖ ^ 2 := by
  have hTF := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp
      (isTightFrame_frameCol_iff_isTightFrameMatrix.mpr hΦ))).2.2 (frameCol Ψ j₂)
  have hsum : (∑ j₁ : J₁, ‖⟪frameCol Φ j₁, frameCol Ψ j₂⟫_𝕜‖ ^ 2) =
      A₁ * ‖frameCol Ψ j₂‖ ^ 2 := by
    simpa [tsum_fintype] using le_antisymm hTF.2.2 hTF.2.1
  simpa [hμ.norm_inner_frameCol] using hsum

/-- Cross-coherence rigidity: if `Φ` is an `(A₁, b₁, a₁)`-ETF on a nonempty ambient index type `I`,
`Ψ` is `(b₂, a₂)`-equiangular on a nonempty index type `J₂`, and `Φ, Ψ` are mutually unbiased with
cross-coherence `c`, then `c ^ 2 = b₁ * b₂ / Fintype.card I`. -/
theorem IsMutuallyUnbiased.coherence_sq_eq_of_isETF [Nonempty I] [Nonempty J₂]
    {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {A₁ b₁ a₁ b₂ a₂ c : ℝ}
    (hΦ : IsETF Φ A₁ b₁ a₁) (hΨ : IsEquiangular Ψ b₂ a₂) (hμ : IsMutuallyUnbiased Φ Ψ c) :
    c ^ 2 = b₁ * b₂ / Fintype.card I := by
  obtain ⟨j₂⟩ := ‹Nonempty J₂›
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hJ₁ : (0 : ℝ) < Fintype.card J₁ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos hΦ.card_le_card)
  have hcard := hμ.card_mul_coherence_sq_eq hΦ.isTightFrameMatrix j₂
  rw [hΨ.norm_frameCol_sq j₂] at hcard
  have htr := hΦ.card_mul_bound_eq_card_mul_sq_norm
  have hmul : (Fintype.card J₁ : ℝ) * (c ^ 2 * Fintype.card I) =
      (Fintype.card J₁ : ℝ) * (b₁ * b₂) := by
    calc (Fintype.card J₁ : ℝ) * (c ^ 2 * Fintype.card I)
        = ((Fintype.card J₁ : ℝ) * c ^ 2) * Fintype.card I := by ring
      _ = (A₁ * b₂) * Fintype.card I := by rw [hcard]
      _ = ((Fintype.card I : ℝ) * A₁) * b₂ := by ring
      _ = ((Fintype.card J₁ : ℝ) * b₁) * b₂ := by rw [htr]
      _ = (Fintype.card J₁ : ℝ) * (b₁ * b₂) := by ring
  exact eq_div_of_mul_eq hd.ne' (mul_left_cancel₀ hJ₁.ne' hmul)

/-- For unit-norm (`b₁ = b₂ = 1`) mutually unbiased systems where `Φ` is an ETF on `[Nonempty I]`
and `Ψ` is equiangular on `[Nonempty J₂]`, the cross-coherence equals
`1 / Real.sqrt (Fintype.card I)`. -/
theorem IsMutuallyUnbiased.coherence_eq_inv_sqrt_of_unit [Nonempty I] [Nonempty J₂]
    {Φ : Matrix I J₁ 𝕜} {Ψ : Matrix I J₂ 𝕜} {A₁ a₁ a₂ c : ℝ}
    (hΦ : IsETF Φ A₁ 1 a₁) (hΨ : IsEquiangular Ψ 1 a₂) (hμ : IsMutuallyUnbiased Φ Ψ c) :
    c = 1 / Real.sqrt (Fintype.card I) := by
  have hsq := hμ.coherence_sq_eq_of_isETF hΦ hΨ
  have hrhs_nonneg : 0 ≤ 1 / Real.sqrt (Fintype.card I) := by positivity
  have hsq' : c ^ 2 = (1 / Real.sqrt (Fintype.card I)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq, mul_one]
  exact (sq_eq_sq₀ hμ.coherence_nonneg hrhs_nonneg).mp hsq'

end TightRigidity

end GeneralField

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 2` over `ℝ`: the standard basis `(1 : Matrix (Fin 2)
(Fin 2) ℝ)` and the normalized `2 × 2` Hadamard matrix are mutually unbiased with cross-coherence
`1 / Real.sqrt 2`. -/
theorem isMutuallyUnbiased_one_hadamard_fin_two :
    IsMutuallyUnbiased (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / Real.sqrt 2) • Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1))
      (1 / Real.sqrt 2) := by
  rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
  refine ⟨by positivity, fun j₁ j₂ ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative `[Nontrivial]` witness on `Fin 2` over `ℝ`: `(1 : Matrix (Fin 2) (Fin 2) ℝ)` is not
mutually unbiased with itself for any cross-coherence `c`. -/
theorem not_exists_isMutuallyUnbiased_one_self_fin_two :
    ¬ ∃ c : ℝ, IsMutuallyUnbiased (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) c := by
  rintro ⟨c, h⟩
  rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply] at h
  have h00 := h.2 0 0
  have h01 := h.2 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  linarith

end Witnesses

end MutuallyUnbiased

/-! ### Paired bi-equiangular sign matrices and real unit-norm MUETF equivalence -/

section PairedBiEquiangular

/-- A real matrix `X : Matrix J₁ J₂ ℝ` is a paired bi-equiangular sign matrix of rank `m` if all
entries of `X` lie in `{1, -1}`, `X * Xᵀ * X = a • X` for some `a : ℝ`, both `X * Xᵀ` and `Xᵀ * X`
have constant off-diagonal entry absolute values, and `X.rank = m`. -/
def IsPairedBiEquiangularSignMatrix {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (X : Matrix J₁ J₂ ℝ) (m : ℕ) : Prop :=
  (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∃ a : ℝ, X * Xᵀ * X = a • X) ∧
    (∃ α : ℝ, ∀ i₁ i₂, i₁ ≠ i₂ → |(X * Xᵀ) i₁ i₂| = α) ∧
    (∃ β : ℝ, ∀ j₁ j₂, j₁ ≠ j₂ → |(Xᵀ * X) j₁ j₂| = β) ∧ X.rank = m

theorem isPairedBiEquiangularSignMatrix_def {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (X : Matrix J₁ J₂ ℝ) (m : ℕ) :
    IsPairedBiEquiangularSignMatrix X m =
      ((∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∃ a : ℝ, X * Xᵀ * X = a • X) ∧
        (∃ α : ℝ, ∀ i₁ i₂, i₁ ≠ i₂ → |(X * Xᵀ) i₁ i₂| = α) ∧
        (∃ β : ℝ, ∀ j₁ j₂, j₁ ≠ j₂ → |(Xᵀ * X) j₁ j₂| = β) ∧ X.rank = m) := rfl

@[simp, grind =]
theorem isPairedBiEquiangularSignMatrix_iff {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {X : Matrix J₁ J₂ ℝ} {m : ℕ} :
    IsPairedBiEquiangularSignMatrix X m ↔
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧ (∃ a : ℝ, X * Xᵀ * X = a • X) ∧
        (∃ α : ℝ, ∀ i₁ i₂, i₁ ≠ i₂ → |(X * Xᵀ) i₁ i₂| = α) ∧
        (∃ β : ℝ, ∀ j₁ j₂, j₁ ≠ j₂ → |(Xᵀ * X) j₁ j₂| = β) ∧ X.rank = m := by rfl

/-- Reindexing rows and columns along equivalences preserves
`Matrix.IsPairedBiEquiangularSignMatrix`. -/
theorem IsPairedBiEquiangularSignMatrix.reindex {J₁ J₂ J₁' J₂' : Type*}
    [Fintype J₁] [Fintype J₂] [Fintype J₁'] [Fintype J₂']
    {X : Matrix J₁ J₂ ℝ} {m : ℕ} (hX : IsPairedBiEquiangularSignMatrix X m)
    (e₁ : J₁ ≃ J₁') (e₂ : J₂ ≃ J₂') :
    IsPairedBiEquiangularSignMatrix (X.reindex e₁ e₂) m := by
  obtain ⟨hpm, ⟨a, ha⟩, ⟨α, hα⟩, ⟨β, hβ⟩, hrk⟩ := hX
  have hmul1 : (X.reindex e₁ e₂) * (X.reindex e₁ e₂)ᵀ = (X * Xᵀ).submatrix e₁.symm e₁.symm := by
    simp [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have hmul2 : (X.reindex e₁ e₂)ᵀ * (X.reindex e₁ e₂) = (Xᵀ * X).submatrix e₂.symm e₂.symm := by
    simp [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  refine ⟨fun i j ↦ hpm (e₁.symm i) (e₂.symm j), ⟨a, ?_⟩, ⟨α, ?_⟩, ⟨β, ?_⟩, ?_⟩
  · calc (X.reindex e₁ e₂) * (X.reindex e₁ e₂)ᵀ * (X.reindex e₁ e₂)
        = ((X * Xᵀ).submatrix e₁.symm e₁.symm) * (X.submatrix e₁.symm e₂.symm) := by
            rw [hmul1]; rfl
      _ = (X * Xᵀ * X).submatrix e₁.symm e₂.symm :=
            Matrix.submatrix_mul_equiv (X * Xᵀ) X e₁.symm e₁.symm e₂.symm
      _ = a • (X.reindex e₁ e₂) := by rw [ha]; rfl
  · intro i₁ i₂ hi; rw [hmul1, Matrix.submatrix_apply]; exact hα _ _ (e₁.symm.injective.ne hi)
  · intro j₁ j₂ hj; rw [hmul2, Matrix.submatrix_apply]; exact hβ _ _ (e₂.symm.injective.ne hj)
  · rw [Matrix.rank_reindex, hrk]

section Forward

/-- Left Gram identity `X * Xᵀ = (Fintype.card J₂ : ℝ) • (Vᵀ * V)` for
`X = Real.sqrt (Fintype.card I) • (Vᵀ * W)` whenever `W` is a real unit-norm ETF. -/
theorem unit_muetf_signMatrix_mul_transpose {I J₁ J₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype J₂] (V : Matrix I J₁ ℝ) {W : Matrix I J₂ ℝ} {A₂ a₂ : ℝ} (hW : IsETF W A₂ 1 a₂) :
    (Real.sqrt (Fintype.card I) • (Vᵀ * W)) * (Real.sqrt (Fintype.card I) • (Vᵀ * W))ᵀ =
      (Fintype.card J₂ : ℝ) • (Vᵀ * V) := by
  have hWW : W * Wᵀ = A₂ • (1 : Matrix I I ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isTightFrameMatrix.2
  have hcard : (Fintype.card I : ℝ) * A₂ = Fintype.card J₂ := by
    simpa using hW.card_mul_bound_eq_card_mul_sq_norm
  calc (Real.sqrt (Fintype.card I) • (Vᵀ * W)) * (Real.sqrt (Fintype.card I) • (Vᵀ * W))ᵀ
      = (Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card I)) • (Vᵀ * (W * Wᵀ) * V) := by
          simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
    _ = ((Fintype.card I : ℝ) * A₂) • (Vᵀ * V) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hWW, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, smul_smul]
    _ = (Fintype.card J₂ : ℝ) • (Vᵀ * V) := by rw [hcard]

/-- Right Gram identity `Xᵀ * X = (Fintype.card J₁ : ℝ) • (Wᵀ * W)` for
`X = Real.sqrt (Fintype.card I) • (Vᵀ * W)` whenever `V` is a real unit-norm ETF. -/
theorem transpose_mul_unit_muetf_signMatrix {I J₁ J₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype J₁] {V : Matrix I J₁ ℝ} (W : Matrix I J₂ ℝ) {A₁ a₁ : ℝ} (hV : IsETF V A₁ 1 a₁) :
    (Real.sqrt (Fintype.card I) • (Vᵀ * W))ᵀ * (Real.sqrt (Fintype.card I) • (Vᵀ * W)) =
      (Fintype.card J₁ : ℝ) • (Wᵀ * W) := by
  have hVV : V * Vᵀ = A₁ • (1 : Matrix I I ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isTightFrameMatrix.2
  have hcard : (Fintype.card I : ℝ) * A₁ = Fintype.card J₁ := by
    simpa using hV.card_mul_bound_eq_card_mul_sq_norm
  calc (Real.sqrt (Fintype.card I) • (Vᵀ * W))ᵀ * (Real.sqrt (Fintype.card I) • (Vᵀ * W))
      = (Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card I)) • (Wᵀ * (V * Vᵀ) * W) := by
          simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
    _ = ((Fintype.card I : ℝ) * A₁) • (Wᵀ * W) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hVV, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, smul_smul]
    _ = (Fintype.card J₁ : ℝ) • (Wᵀ * W) := by rw [hcard]

/-- Forward direction of the MUETF / sign-matrix correspondence: if `V : Matrix I J₁ ℝ` and
`W : Matrix I J₂ ℝ` are real unit-norm mutually unbiased ETFs on a nonempty ambient space `I`, then
`Real.sqrt (Fintype.card I) • (Vᵀ * W)` is a paired bi-equiangular sign matrix of rank
`Fintype.card I`. -/
theorem isPairedBiEquiangularSignMatrix_of_unit_muetf {I J₁ J₂ : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype J₁] [Fintype J₂] {V : Matrix I J₁ ℝ} {W : Matrix I J₂ ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ} (hV : IsETF V A₁ 1 a₁) (hW : IsETF W A₂ 1 a₂)
    (hμ : IsMutuallyUnbiased V W c) :
    IsPairedBiEquiangularSignMatrix (Real.sqrt (Fintype.card I) • (Vᵀ * W))
      (Fintype.card I) := by
  have hneJ₂ : Nonempty J₂ :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hW.card_le_card)
  have hc : c = 1 / Real.sqrt (Fintype.card I) :=
    hμ.coherence_eq_inv_sqrt_of_unit hV hW.isEquiangular
  have hd_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hsd_pos : 0 < Real.sqrt (Fintype.card I) := Real.sqrt_pos.mpr hd_pos
  have hXXT := unit_muetf_signMatrix_mul_transpose V hW
  have hXTX := transpose_mul_unit_muetf_signMatrix W hV
  have hVV : V * Vᵀ = A₁ • (1 : Matrix I I ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isTightFrameMatrix.2
  have hWW : W * Wᵀ = A₂ • (1 : Matrix I I ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isTightFrameMatrix.2
  refine ⟨?_, ⟨(Fintype.card J₂ : ℝ) * A₁, ?_⟩,
    ⟨(Fintype.card J₂ : ℝ) * a₁, ?_⟩, ⟨(Fintype.card J₁ : ℝ) * a₂, ?_⟩, ?_⟩
  · intro i j
    have hnorm := (isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp hμ).2 i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Real.norm_eq_abs, hc] at hnorm
    have habs : |(Real.sqrt (Fintype.card I) • (Vᵀ * W)) i j| = 1 := by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hsd_pos, hnorm]
      exact mul_one_div_cancel hsd_pos.ne'
    exact abs_eq (by norm_num) |>.mp habs
  · rw [hXXT]
    calc ((Fintype.card J₂ : ℝ) • (Vᵀ * V)) * (Real.sqrt (Fintype.card I) • (Vᵀ * W))
        = (Real.sqrt (Fintype.card I) * Fintype.card J₂) • (Vᵀ * ((V * Vᵀ) * W)) := by
            simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm]
      _ = ((Fintype.card J₂ : ℝ) * A₁) • (Real.sqrt (Fintype.card I) • (Vᵀ * W)) := by
            rw [hVV, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, smul_smul]
            congr 1; ring
  · intro i₁ i₂ hi
    have hinner := hV.isEquiangular.norm_inner_frameCol_of_ne hi
    rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Real.norm_eq_abs] at hinner
    rw [hXXT, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinner]
  · intro j₁ j₂ hj
    have hinner := hW.isEquiangular.norm_inner_frameCol_of_ne hj
    rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Real.norm_eq_abs] at hinner
    rw [hXTX, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinner]
  · apply le_antisymm
    · rw [ ← Matrix.smul_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
    · let X : Matrix J₁ J₂ ℝ := Real.sqrt (Fintype.card I) • (Vᵀ * W)
      have hcomp : V * X * Wᵀ =
          (Real.sqrt (Fintype.card I) * A₁ * A₂) • (1 : Matrix I I ℝ) := by
        calc V * X * Wᵀ
            = Real.sqrt (Fintype.card I) • ((V * Vᵀ) * (W * Wᵀ)) := by
                simp [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (Real.sqrt (Fintype.card I) * A₁ * A₂) • (1 : Matrix I I ℝ) := by
                rw [hVV, hWW, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
                  smul_smul, mul_assoc]
      have hs_ne : Real.sqrt (Fintype.card I) * A₁ * A₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hsd_pos.ne' hV.isTightFrameMatrix.1.ne')
          hW.isTightFrameMatrix.1.ne'
      have hrk1 : (V * X * Wᵀ).rank = Fintype.card I := by
        rw [hcomp, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs_ne),
          Matrix.rank_one]
      calc Fintype.card I = (V * X * Wᵀ).rank := hrk1.symm
        _ ≤ (V * X).rank := Matrix.rank_mul_le_left (V * X) Wᵀ
        _ ≤ X.rank := Matrix.rank_mul_le_right V X

end Forward

section Reverse

private lemma unitary_real_transpose_mul {J : Type*} [Fintype J] [DecidableEq J]
    (U : Matrix.unitaryGroup J ℝ) : U.valᵀ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp U.property)

private lemma rank_mul_eq_card_mul_card_of_sign_cubic {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {X : Matrix J₁ J₂ ℝ} {a : ℝ} {m : ℕ} (hpm : ∀ i j, X i j = 1 ∨ X i j = -1)
    (haX : X * Xᵀ * X = a • X) (ha_pos : 0 < a) (hrank : X.rank = m) :
    (m : ℝ) * a = (Fintype.card J₁ : ℝ) * (Fintype.card J₂ : ℝ) ∧
      ∃ P : Matrix J₁ (Fin m) ℝ, Pᵀ * P = 1 ∧ a • (P * Pᵀ) = X * Xᵀ := by
  classical
  have hsq (i : J₁) (j : J₂) : X i j * X i j = 1 := by rcases hpm i j with h | h <;> simp [h]
  have hGdiag (i : J₁) : (X * Xᵀ) i i = Fintype.card J₂ := by simp [Matrix.mul_apply, hsq]
  have hGtr : (X * Xᵀ).trace = (Fintype.card J₁ : ℝ) * (Fintype.card J₂ : ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply, hGdiag]
  have hGherm : (X * Xᵀ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hGidem : (X * Xᵀ) * (X * Xᵀ) = a • (X * Xᵀ) := by
    rw [← Matrix.mul_assoc, haX, Matrix.smul_mul]
  have heig_dich (i : J₁) : hGherm.eigenvalues i = 0 ∨ hGherm.eigenvalues i = a := by
    let v := hGherm.eigenvectorBasis i
    have hv1 : (X * Xᵀ) *ᵥ ⇑v = (hGherm.eigenvalues i) • ⇑v := hGherm.mulVec_eigenvectorBasis i
    have hdiff : ((hGherm.eigenvalues i) ^ 2 - a * hGherm.eigenvalues i) • (⇑v : J₁ → ℝ) = 0 := by
      rw [sub_smul,
        show ((hGherm.eigenvalues i) ^ 2 : ℝ) • (⇑v : J₁ → ℝ) = ((X * Xᵀ) * (X * Xᵀ)) *ᵥ ⇑v by
          rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, sq],
        hGidem, Matrix.smul_mulVec, hv1, smul_smul, sub_self]
    have hvne : (⇑v : J₁ → ℝ) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ‖v‖ = 1 := hGherm.eigenvectorBasis.orthonormal.1 i
      rwa [show v = 0 from PiLp.ext fun k ↦ congrFun h0 k, norm_zero] at h1
    have hscalar := (smul_eq_zero.mp hdiff).resolve_right hvne
    exact (mul_eq_zero.mp (show hGherm.eigenvalues i * (hGherm.eigenvalues i - a) = 0 by
      linarith)).imp id sub_eq_zero.mp
  have hcard_nz : Fintype.card {i : J₁ // hGherm.eigenvalues i ≠ 0} = m := by
    rw [← hGherm.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_transpose, hrank]
  have hsum_eigs : (∑ i : J₁, hGherm.eigenvalues i) = (m : ℝ) * a := by
    let S : Finset J₁ := Finset.univ.filter fun i ↦ hGherm.eigenvalues i ≠ 0
    have hScard : S.card = m := by simpa [S, Fintype.card_subtype] using hcard_nz
    have h1 : (∑ i : J₁, hGherm.eigenvalues i) = ∑ i : J₁, if i ∈ S then a else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases heig_dich i with h0 | ha'
        · simp [h0]
        · simp [ha', ha_pos.ne']
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hScard]
  have htr_eq : (m : ℝ) * a = (Fintype.card J₁ : ℝ) * (Fintype.card J₂ : ℝ) := by
    simpa [hGtr, hsum_eigs] using hGherm.trace_eq_sum_eigenvalues.symm
  let e : Fin m ≃ {i : J₁ // hGherm.eigenvalues i ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_nz])
  let U : Matrix.unitaryGroup J₁ ℝ := hGherm.eigenvectorUnitary
  refine ⟨htr_eq, Matrix.of fun i r ↦ U.val i (e r).val, ?_, ?_⟩
  · ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hU := congrFun (congrFun (unitary_real_transpose_mul U) (e r₁).val) (e r₂).val
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    simpa [Matrix.transpose_apply, Subtype.ext_iff.symm, e.injective.eq_iff] using hU
  · have hspec : X * Xᵀ = U.val * Matrix.diagonal hGherm.eigenvalues * U.valᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hGherm.spectral_theorem
    ext i₁ i₂
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hlhs : (∑ r : Fin m, a * (U.val i₁ (e r).val * U.val i₂ (e r).val)) =
        ∑ s ∈ Finset.univ.filter (fun i ↦ hGherm.eigenvalues i ≠ 0),
          a * (U.val i₁ s * U.val i₂ s) := by
      rw [Equiv.sum_comp e fun s ↦ a * (U.val i₁ s.val * U.val i₂ s.val)]
      exact (Finset.sum_subtype (Finset.univ.filter fun i ↦ hGherm.eigenvalues i ≠ 0)
        (fun _ ↦ by simp) fun s ↦ a * (U.val i₁ s * U.val i₂ s)).symm
    rw [hlhs]
    have hrhs : (X * Xᵀ) i₁ i₂ = ∑ s : J₁, U.val i₁ s * (hGherm.eigenvalues s * U.val i₂ s) := by
      rw [congrFun (congrFun hspec i₁) i₂, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Matrix.mul_diagonal]; simp [Matrix.transpose_apply, mul_assoc]
    rw [hrhs, ← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(heig_dich s).resolve_left (Finset.mem_filter.mp hs).2]; ring
    · intro s _ hs
      have hz : hGherm.eigenvalues s = 0 := by
        by_contra hns; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hns⟩)
      simp [hz]

private lemma exists_etf_and_gram_of_isPairedBiEquiangularSignMatrix {J₁ J₂ : Type*}
    [Fintype J₁] [Fintype J₂] {X : Matrix J₁ J₂ ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hX : IsPairedBiEquiangularSignMatrix X m) :
    X * Xᵀ * X = (((Fintype.card J₁ * Fintype.card J₂ : ℕ) : ℝ) / m) • X ∧
    ∃ (V : Matrix (Fin m) J₁ ℝ) (W : Matrix (Fin m) J₂ ℝ) (A₁ a₁ A₂ a₂ : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧ IsMutuallyUnbiased V W (1 / Real.sqrt m) ∧
      X * Xᵀ = (Fintype.card J₂ : ℝ) • (Vᵀ * V) ∧
      Xᵀ * X = (Fintype.card J₁ : ℝ) • (Wᵀ * W) := by
  classical
  obtain ⟨hpm, ⟨a, haX⟩, ⟨α, hα⟩, ⟨β, hβ⟩, hrank⟩ := hX
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmJ₁ : m ≤ Fintype.card J₁ := hrank ▸ Matrix.rank_le_card_height X
  have hmJ₂ : m ≤ Fintype.card J₂ := hrank ▸ Matrix.rank_le_card_width X
  have hneJ₁ : Nonempty J₁ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm hmJ₁)
  have hneJ₂ : Nonempty J₂ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm hmJ₂)
  have hJ₁_pos : (0 : ℝ) < Fintype.card J₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hJ₂_pos : (0 : ℝ) < Fintype.card J₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hsq (i : J₁) (j : J₂) : X i j * X i j = 1 := by rcases hpm i j with h | h <;> simp [h]
  have hGdiag (i : J₁) : (X * Xᵀ) i i = Fintype.card J₂ := by simp [Matrix.mul_apply, hsq]
  have hXTXdiag (j : J₂) : (Xᵀ * X) j j = Fintype.card J₁ := by simp [Matrix.mul_apply, hsq]
  have ha_pos : 0 < a := by
    obtain ⟨i₀⟩ := hneJ₁
    have htrGG : ((X * Xᵀ) * (X * Xᵀ)).trace = ∑ i₁ : J₁, ∑ i₂ : J₁, ((X * Xᵀ) i₁ i₂) ^ 2 := by
      have hsym (i₁ i₂ : J₁) : (X * Xᵀ) i₂ i₁ = (X * Xᵀ) i₁ i₂ := by
        simp [Matrix.mul_apply, mul_comm]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [hsym i₁ i₂, sq]
    have hposGG : 0 < ((X * Xᵀ) * (X * Xᵀ)).trace := by
      rw [htrGG]
      have hterm : 0 < ((X * Xᵀ) i₀ i₀) ^ 2 := by rw [hGdiag i₀]; positivity
      have hrow : ((X * Xᵀ) i₀ i₀) ^ 2 ≤ ∑ i₂ : J₁, ((X * Xᵀ) i₀ i₂) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le hterm (hrow.trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)))
    have htr_smul : ((X * Xᵀ) * (X * Xᵀ)).trace =
        a * ((Fintype.card J₁ : ℝ) * (Fintype.card J₂ : ℝ)) := by
      rw [← Matrix.mul_assoc, haX, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp [Matrix.trace, Matrix.diag_apply, hGdiag]
    exact pos_of_mul_pos_left (htr_smul ▸ hposGG) (mul_pos hJ₁_pos hJ₂_pos).le
  obtain ⟨htr_eq, P, hP_orth, hP_proj⟩ :=
    rank_mul_eq_card_mul_card_of_sign_cubic hpm haX ha_pos hrank
  have ha_val : a = ((Fintype.card J₁ * Fintype.card J₂ : ℕ) : ℝ) / m := by
    rw [Nat.cast_mul]; exact eq_div_of_mul_eq hm_pos.ne' (by linarith)
  have hPP : P * Pᵀ = a⁻¹ • (X * Xᵀ) := by
    rw [← hP_proj, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
  have hGP : (X * Xᵀ) * P = a • P := by
    calc (X * Xᵀ) * P = (a • (P * Pᵀ)) * P := by rw [hP_proj]
      _ = a • (P * (Pᵀ * P)) := by simp [Matrix.smul_mul, Matrix.mul_assoc]
      _ = a • P := by rw [hP_orth, Matrix.mul_one]
  let Q : Matrix J₂ (Fin m) ℝ := (Real.sqrt a)⁻¹ • (Xᵀ * P)
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hQ_orth : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) • (Pᵀ * ((X * Xᵀ) * P)) := by
            simp [Q, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
      _ = (a⁻¹ * a) • (Pᵀ * P) := by
            rw [← mul_inv, Real.mul_self_sqrt ha_pos.le, hGP, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ ha_pos.ne', one_smul, hP_orth]
  have hQQ : Q * Qᵀ = a⁻¹ • (Xᵀ * X) := by
    calc Q * Qᵀ = ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) • (Xᵀ * (P * Pᵀ) * X) := by
            simp [Q, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
      _ = (a⁻¹ * a⁻¹) • (Xᵀ * (X * Xᵀ * X)) := by
            rw [← mul_inv, Real.mul_self_sqrt ha_pos.le, hPP, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = a⁻¹ • (Xᵀ * X) := by
            rw [haX, Matrix.mul_smul, smul_smul]; congr 1; field_simp [ha_pos.ne']
  have hPQT : Real.sqrt a • (P * Qᵀ) = X := by
    calc Real.sqrt a • (P * Qᵀ)
        = (Real.sqrt a * (Real.sqrt a)⁻¹) • ((P * Pᵀ) * X) := by
            simp [Q, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_smul, smul_smul,
              Matrix.mul_assoc]
      _ = a⁻¹ • (X * Xᵀ * X) := by
            rw [mul_inv_cancel₀ hsa_pos.ne', one_smul, hPP, Matrix.smul_mul]
      _ = X := by rw [haX, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
  let A₁ : ℝ := (Fintype.card J₁ : ℝ) / m
  let A₂ : ℝ := (Fintype.card J₂ : ℝ) / m
  have hA₁_pos : 0 < A₁ := div_pos hJ₁_pos hm_pos
  have hA₂_pos : 0 < A₂ := div_pos hJ₂_pos hm_pos
  let V : Matrix (Fin m) J₁ ℝ := Real.sqrt A₁ • Pᵀ
  let W : Matrix (Fin m) J₂ ℝ := Real.sqrt A₂ • Qᵀ
  have hVTV : Vᵀ * V = (Fintype.card J₂ : ℝ)⁻¹ • (X * Xᵀ) := by
    have hscal : A₁ * a⁻¹ = (Fintype.card J₂ : ℝ)⁻¹ := by
      have ha' : a = A₁ * Fintype.card J₂ := by simp only [A₁, ha_val, Nat.cast_mul]; ring
      rw [ha']; field_simp [hA₁_pos.ne', hJ₂_pos.ne']
    calc Vᵀ * V = (Real.sqrt A₁ * Real.sqrt A₁) • (P * Pᵀ) := by
            simp [V, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (A₁ * a⁻¹) • (X * Xᵀ) := by rw [Real.mul_self_sqrt hA₁_pos.le, hPP, smul_smul]
      _ = (Fintype.card J₂ : ℝ)⁻¹ • (X * Xᵀ) := by rw [hscal]
  have hWTW : Wᵀ * W = (Fintype.card J₁ : ℝ)⁻¹ • (Xᵀ * X) := by
    have hscal : A₂ * a⁻¹ = (Fintype.card J₁ : ℝ)⁻¹ := by
      have ha' : a = A₂ * Fintype.card J₁ := by simp only [A₂, ha_val, Nat.cast_mul]; ring
      rw [ha']; field_simp [hA₂_pos.ne', hJ₁_pos.ne']
    calc Wᵀ * W = (Real.sqrt A₂ * Real.sqrt A₂) • (Q * Qᵀ) := by
            simp [W, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (A₂ * a⁻¹) • (Xᵀ * X) := by rw [Real.mul_self_sqrt hA₂_pos.le, hQQ, smul_smul]
      _ = (Fintype.card J₁ : ℝ)⁻¹ • (Xᵀ * X) := by rw [hscal]
  have hVTW : Vᵀ * W = (1 / Real.sqrt m) • X := by
    have hprod : Real.sqrt A₁ * Real.sqrt A₂ = (1 / Real.sqrt m) * Real.sqrt a := by
      rw [← Real.sqrt_mul hA₁_pos.le]
      have hA₁A₂ : A₁ * A₂ = a / m := by
        simp only [A₁, A₂, ha_val, Nat.cast_mul]; field_simp [hm_pos.ne']
      rw [hA₁A₂, Real.sqrt_div ha_pos.le]; ring
    calc Vᵀ * W = (Real.sqrt A₁ * Real.sqrt A₂) • (P * Qᵀ) := by
            simp [V, W, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm]
      _ = (1 / Real.sqrt m) • (Real.sqrt a • (P * Qᵀ)) := by rw [hprod, smul_smul]
      _ = (1 / Real.sqrt m) • X := by rw [hPQT]
  let a₁ : ℝ := |α| / Fintype.card J₂
  let a₂ : ℝ := |β| / Fintype.card J₁
  have hV_etf : IsETF V A₁ 1 a₁ := by
    refine ⟨⟨hA₁_pos, ?_⟩, ⟨by norm_num, by positivity, ?_, ?_⟩⟩
    · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      calc V * Vᵀ = (Real.sqrt A₁ * Real.sqrt A₁) • (Pᵀ * P) := by
              simp [V, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (A₁ : ℝ) • 1 := by rw [Real.mul_self_sqrt hA₁_pos.le, hP_orth]
    · intro j₁
      have hd := congrFun (congrFun hVTV j₁) j₁
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A := V),
        ← inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq, Matrix.smul_apply,
        smul_eq_mul, hGdiag j₁, inv_mul_cancel₀ hJ₂_pos.ne'] at hd
      exact hd
    · intro i₁ i₂ hi
      rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Real.norm_eq_abs, hVTV, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hJ₂_pos)]
      have hα_pos : 0 ≤ α := by rw [← hα i₁ i₂ hi]; exact abs_nonneg _
      rw [hα i₁ i₂ hi, ← abs_of_nonneg hα_pos]; ring
  have hW_etf : IsETF W A₂ 1 a₂ := by
    refine ⟨⟨hA₂_pos, ?_⟩, ⟨by norm_num, by positivity, ?_, ?_⟩⟩
    · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      calc W * Wᵀ = (Real.sqrt A₂ * Real.sqrt A₂) • (Qᵀ * Q) := by
              simp [W, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (A₂ : ℝ) • 1 := by rw [Real.mul_self_sqrt hA₂_pos.le, hQ_orth]
    · intro j₂
      have hd := congrFun (congrFun hWTW j₂) j₂
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A := W),
        ← inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq, Matrix.smul_apply,
        smul_eq_mul, hXTXdiag j₂, inv_mul_cancel₀ hJ₁_pos.ne'] at hd
      exact hd
    · intro j₁ j₂ hj
      rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Real.norm_eq_abs, hWTW, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hJ₁_pos)]
      have hβ_pos : 0 ≤ β := by rw [← hβ j₁ j₂ hj]; exact abs_nonneg _
      rw [hβ j₁ j₂ hj, ← abs_of_nonneg hβ_pos]; ring
  have hVW_mu : IsMutuallyUnbiased V W (1 / Real.sqrt m) := by
    rw [isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
    refine ⟨by positivity, fun j₁ j₂ ↦ ?_⟩
    have hxabs : |X j₁ j₂| = 1 := by rcases hpm j₁ j₂ with h | h <;> simp [h]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hVTW, Matrix.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), hxabs, mul_one]
  refine ⟨ha_val ▸ haX, V, W, A₁, a₁, A₂, a₂, hV_etf, hW_etf, hVW_mu, ?_, ?_⟩
  · rw [hVTV, smul_smul, mul_inv_cancel₀ hJ₂_pos.ne', one_smul]
  · rw [hWTW, smul_smul, mul_inv_cancel₀ hJ₁_pos.ne', one_smul]

/-- Reverse direction of the MUETF / sign-matrix correspondence: every paired bi-equiangular sign
matrix `X : Matrix J₁ J₂ ℝ` of rank `m ≥ 1` factors into real unit-norm mutually unbiased ETFs
`V : Matrix (Fin m) J₁ ℝ` and `W : Matrix (Fin m) J₂ ℝ` with cross-coherence `1 / Real.sqrt m`. -/
theorem exists_unit_muetf_of_isPairedBiEquiangularSignMatrix {J₁ J₂ : Type*}
    [Fintype J₁] [Fintype J₂] {X : Matrix J₁ J₂ ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hX : IsPairedBiEquiangularSignMatrix X m) :
    ∃ (V : Matrix (Fin m) J₁ ℝ) (W : Matrix (Fin m) J₂ ℝ) (A₁ a₁ A₂ a₂ : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧ IsMutuallyUnbiased V W (1 / Real.sqrt m) := by
  obtain ⟨_, V, W, A₁, a₁, A₂, a₂, hV, hW, hμ, _, _⟩ :=
    exists_etf_and_gram_of_isPairedBiEquiangularSignMatrix hm hX
  exact ⟨V, W, A₁, a₁, A₂, a₂, hV, hW, hμ⟩

/-- Spectral equivalence between real unit-norm mutually unbiased ETFs in `ℝ^m` (`m ≥ 1`) and
paired bi-equiangular `±1` sign matrices of rank `m`. -/
theorem exists_unit_muetf_iff_exists_isPairedBiEquiangularSignMatrix {J₁ J₂ : Type*}
    [Fintype J₁] [Fintype J₂] {m : ℕ} (hm : 1 ≤ m) :
    (∃ (V : Matrix (Fin m) J₁ ℝ) (W : Matrix (Fin m) J₂ ℝ) (A₁ a₁ A₂ a₂ c : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧ IsMutuallyUnbiased V W c) ↔
    ∃ X : Matrix J₁ J₂ ℝ, IsPairedBiEquiangularSignMatrix X m := by
  constructor
  · rintro ⟨V, W, A₁, a₁, A₂, a₂, c, hV, hW, hμ⟩
    have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    refine ⟨Real.sqrt m • (Vᵀ * W), ?_⟩
    have hmain := isPairedBiEquiangularSignMatrix_of_unit_muetf hV hW hμ
    rwa [Fintype.card_fin] at hmain
  · rintro ⟨X, hX⟩
    obtain ⟨V, W, A₁, a₁, A₂, a₂, hV, hW, hμ⟩ :=
      exists_unit_muetf_of_isPairedBiEquiangularSignMatrix hm hX
    exact ⟨V, W, A₁, a₁, A₂, a₂, 1 / Real.sqrt m, hV, hW, hμ⟩

/-- Parameter integrality conditions for a paired bi-equiangular sign matrix `X : Matrix J₁ J₂ ℝ`
of rank `m ≥ 1`: `(card J₁ * card J₂) / m` is an integer, and whenever `1 < card J₁` (resp.
`1 < card J₂`), the scaled Welch coherence `card J₂ * √((card J₁ - m) / (m * (card J₁ - 1)))`
(resp. `card J₁ * √((card J₂ - m) / (m * (card J₂ - 1)))`) is an integer. -/
theorem IsPairedBiEquiangularSignMatrix.integrality {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    {X : Matrix J₁ J₂ ℝ} {m : ℕ} (hm : 1 ≤ m) (hX : IsPairedBiEquiangularSignMatrix X m) :
    ((Fintype.card J₁ * Fintype.card J₂ : ℕ) : ℝ) / m ∈ Set.range Int.cast ∧
      (1 < Fintype.card J₁ →
        (Fintype.card J₂ : ℝ) *
          Real.sqrt (((Fintype.card J₁ : ℝ) - m) /
            ((m : ℝ) * ((Fintype.card J₁ : ℝ) - 1))) ∈ Set.range Int.cast) ∧
      (1 < Fintype.card J₂ →
        (Fintype.card J₁ : ℝ) *
          Real.sqrt (((Fintype.card J₂ : ℝ) - m) /
            ((m : ℝ) * ((Fintype.card J₂ : ℝ) - 1))) ∈ Set.range Int.cast) := by
  obtain ⟨haX, V, W, A₁, a₁, A₂, a₂, hV, hW, _, hXXT, hXTX⟩ :=
    exists_etf_and_gram_of_isPairedBiEquiangularSignMatrix hm hX
  have hpm := hX.1
  let S : Subring ℝ := (Int.castRingHom ℝ).range
  have hmem_iff (r : ℝ) : r ∈ Set.range (Int.cast : ℤ → ℝ) ↔ r ∈ S := Iff.rfl
  have hX_mem (i : J₁) (j : J₂) : X i j ∈ S := by
    rcases hpm i j with h | h
    · rw [h]; exact S.one_mem
    · rw [h]; exact S.neg_mem S.one_mem
  have hXXT_mem (i₁ i₂ : J₁) : (X * Xᵀ) i₁ i₂ ∈ S := by
    rw [Matrix.mul_apply]; exact S.sum_mem fun j _ ↦ S.mul_mem (hX_mem i₁ j) (hX_mem i₂ j)
  have hXTX_mem (j₁ j₂ : J₂) : (Xᵀ * X) j₁ j₂ ∈ S := by
    rw [Matrix.mul_apply]; exact S.sum_mem fun i _ ↦ S.mul_mem (hX_mem i j₁) (hX_mem i j₂)
  have habs_mem {r : ℝ} (hr : r ∈ S) : |r| ∈ S := by
    rcases hr with ⟨z, rfl⟩; exact ⟨|z|, Int.cast_abs⟩
  have hne_m : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hmJ₁ : m ≤ Fintype.card J₁ := hX.2.2.2.2 ▸ Matrix.rank_le_card_height X
  have hmJ₂ : m ≤ Fintype.card J₂ := hX.2.2.2.2 ▸ Matrix.rank_le_card_width X
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm hmJ₁)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hm hmJ₂)
  refine ⟨?_, ?_, ?_⟩
  · rw [hmem_iff]
    have hcubic_mem : (X * Xᵀ * X) i₀ j₀ ∈ S := by
      rw [Matrix.mul_apply]; exact S.sum_mem fun i _ ↦ S.mul_mem (hXXT_mem i₀ i) (hX_mem i j₀)
    have heq : ((Fintype.card J₁ * Fintype.card J₂ : ℕ) : ℝ) / m =
        (X * Xᵀ * X) i₀ j₀ * X i₀ j₀ := by
      rw [haX, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rcases hpm i₀ j₀ with h | h <;> simp [h]
    rw [heq]; exact S.mul_mem hcubic_mem (hX_mem i₀ j₀)
  · intro hJ₁; rw [hmem_iff]
    obtain ⟨i₁, i₂, hi⟩ := Fintype.exists_pair_of_one_lt_card hJ₁
    have ha₁_sq := hV.coherence_sq_eq hJ₁
    rw [Fintype.card_fin, one_pow, one_mul] at ha₁_sq
    have ha₁_eq : a₁ = Real.sqrt (((Fintype.card J₁ : ℝ) - m) /
        ((m : ℝ) * ((Fintype.card J₁ : ℝ) - 1))) := by
      rw [← ha₁_sq, Real.sqrt_sq hV.isEquiangular.coherence_nonneg]
    have hoff : |(X * Xᵀ) i₁ i₂| = (Fintype.card J₂ : ℝ) * a₁ := by
      have hinner := hV.isEquiangular.norm_inner_frameCol_of_ne hi
      rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Real.norm_eq_abs] at hinner
      rw [hXXT, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinner]
    rw [← ha₁_eq, ← hoff]; exact habs_mem (hXXT_mem i₁ i₂)
  · intro hJ₂; rw [hmem_iff]
    obtain ⟨j₁, j₂, hj⟩ := Fintype.exists_pair_of_one_lt_card hJ₂
    have ha₂_sq := hW.coherence_sq_eq hJ₂
    rw [Fintype.card_fin, one_pow, one_mul] at ha₂_sq
    have ha₂_eq : a₂ = Real.sqrt (((Fintype.card J₂ : ℝ) - m) /
        ((m : ℝ) * ((Fintype.card J₂ : ℝ) - 1))) := by
      rw [← ha₂_sq, Real.sqrt_sq hW.isEquiangular.coherence_nonneg]
    have hoff : |(Xᵀ * X) j₁ j₂| = (Fintype.card J₁ : ℝ) * a₂ := by
      have hinner := hW.isEquiangular.norm_inner_frameCol_of_ne hj
      rw [inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Real.norm_eq_abs] at hinner
      rw [hXTX, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hinner]
    rw [← ha₂_eq, ← hoff]; exact habs_mem (hXTX_mem j₁ j₂)

end Reverse

section SignWitnesses

/-- Positive `[Nontrivial]` witness on `Fin 2`: the `2 × 2` Hadamard sign matrix is a paired
bi-equiangular sign matrix of rank `2`. -/
theorem isPairedBiEquiangularSignMatrix_hadamard_fin_two :
    IsPairedBiEquiangularSignMatrix
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1) 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have h1 : IsETF (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 0 :=
    ⟨⟨by norm_num, by simp⟩, ⟨by norm_num, le_rfl,
      fun j ↦ by fin_cases j <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two],
      fun j k hjk ↦ by
        fin_cases j <;> fin_cases k <;> simp_all [PiLp.inner_apply, Fin.sum_univ_two]⟩⟩
  have hH : IsETF ((1 / Real.sqrt 2) • H) 1 1 0 := by
    have hsq2 : (1 / Real.sqrt 2) ^ 2 * 2 = (1 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, le_rfl, ?_, ?_⟩⟩
    · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> linear_combination hsq2
    · intro j
      fin_cases j <;> simp [H, EuclideanSpace.norm_sq_eq]
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp_all [H, PiLp.inner_apply, Fin.sum_univ_two]
  have hmain := isPairedBiEquiangularSignMatrix_of_unit_muetf h1 hH
    isMutuallyUnbiased_one_hadamard_fin_two
  have hsmul : Real.sqrt (Fintype.card (Fin 2)) •
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ((1 / Real.sqrt 2) • H)) = H := by
    have hs2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Fintype.card_fin, Nat.cast_ofNat, Matrix.transpose_one, Matrix.one_mul, smul_smul, hs2,
      one_smul]
  rwa [hsmul, Fintype.card_fin] at hmain

/-- Negative `[Nontrivial]` witness on `Fin 2`: `(1 : Matrix (Fin 2) (Fin 2) ℝ)` is not a paired
bi-equiangular sign matrix for any rank `m` because its off-diagonal entries vanish. -/
theorem not_isPairedBiEquiangularSignMatrix_one_fin_two (m : ℕ) :
    ¬ IsPairedBiEquiangularSignMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) m := by
  intro h; have h01 := h.1 0 1; simp at h01

end SignWitnesses

end PairedBiEquiangular

/-! ### Hyperbolic-symplectic paired difference sets and infinite real MUETF family -/

section HyperbolicFamily

/-- The hyperbolic quadratic form `Q(x) = ∑_{r < s} x_{2r} x_{2r + 1}` on
`Fin (2 * s) → ZMod 2`. -/
def hyperbolicQuadForm (s : ℕ) (x : Fin (2 * s) → ZMod 2) : ZMod 2 :=
  ∑ r : Fin s, x ⟨2 * r.val, by omega⟩ * x ⟨2 * r.val + 1, by omega⟩

theorem hyperbolicQuadForm_def (s : ℕ) (x : Fin (2 * s) → ZMod 2) :
    hyperbolicQuadForm s x =
      ∑ r : Fin s, x ⟨2 * r.val, by omega⟩ * x ⟨2 * r.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem hyperbolicQuadForm_zero (s : ℕ) : hyperbolicQuadForm s 0 = 0 := by
  simp [hyperbolicQuadForm_def]

/-- The hyperbolic-symplectic bilinear polar form
`B(x, y) = ∑_{r < s} (x_{2r} y_{2r + 1} + x_{2r + 1} y_{2r})` on `Fin (2 * s) → ZMod 2`. -/
def hyperbolicSymplecticForm (s : ℕ) (x y : Fin (2 * s) → ZMod 2) : ZMod 2 :=
  ∑ r : Fin s, (x ⟨2 * r.val, by omega⟩ * y ⟨2 * r.val + 1, by omega⟩ +
    x ⟨2 * r.val + 1, by omega⟩ * y ⟨2 * r.val, by omega⟩)

theorem hyperbolicSymplecticForm_def (s : ℕ) (x y : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s x y =
      ∑ r : Fin s, (x ⟨2 * r.val, by omega⟩ * y ⟨2 * r.val + 1, by omega⟩ +
        x ⟨2 * r.val + 1, by omega⟩ * y ⟨2 * r.val, by omega⟩) := rfl

@[simp, grind =]
theorem hyperbolicSymplecticForm_zero_left (s : ℕ) (y : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s 0 y = 0 := by simp [hyperbolicSymplecticForm_def]

@[simp, grind =]
theorem hyperbolicSymplecticForm_zero_right (s : ℕ) (x : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s x 0 = 0 := by simp [hyperbolicSymplecticForm_def]

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

@[simp, grind =]
theorem hyperbolicSymplecticForm_self (s : ℕ) (x : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s x x = 0 := by
  rw [hyperbolicSymplecticForm_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [mul_comm (x ⟨2 * r.val + 1, by omega⟩)]
  exact zmod_two_add_self _

/-- Symmetry of the hyperbolic-symplectic form `B(x, y) = B(y, x)` over `ZMod 2`. -/
theorem hyperbolicSymplecticForm_comm (s : ℕ) (x y : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s x y = hyperbolicSymplecticForm s y x := by
  rw [hyperbolicSymplecticForm_def, hyperbolicSymplecticForm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left additivity of `Matrix.hyperbolicSymplecticForm`. -/
theorem hyperbolicSymplecticForm_add_left (s : ℕ) (x₁ x₂ y : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s (x₁ + x₂) y =
      hyperbolicSymplecticForm s x₁ y + hyperbolicSymplecticForm s x₂ y := by
  simp only [hyperbolicSymplecticForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `Matrix.hyperbolicSymplecticForm`. -/
theorem hyperbolicSymplecticForm_add_right (s : ℕ) (x y₁ y₂ : Fin (2 * s) → ZMod 2) :
    hyperbolicSymplecticForm s x (y₁ + y₂) =
      hyperbolicSymplecticForm s x y₁ + hyperbolicSymplecticForm s x y₂ := by
  simp only [hyperbolicSymplecticForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Polar identity `Q(x + y) = Q(x) + Q(y) + B(x, y)` for the hyperbolic quadratic form on
`Fin (2 * s) → ZMod 2`. -/
theorem hyperbolicQuadForm_add (s : ℕ) (x y : Fin (2 * s) → ZMod 2) :
    hyperbolicQuadForm s (x + y) =
      hyperbolicQuadForm s x + hyperbolicQuadForm s y + hyperbolicSymplecticForm s x y := by
  simp only [hyperbolicQuadForm_def, hyperbolicSymplecticForm_def, Pi.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The additive sign character `a ↦ (-1) ^ a.val` on `ZMod 2`. -/
def zmodTwoSign (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

theorem zmodTwoSign_def (a : ZMod 2) : zmodTwoSign a = (-1 : ℝ) ^ a.val := rfl

@[simp, grind =]
theorem zmodTwoSign_zero : zmodTwoSign 0 = 1 := by simp [zmodTwoSign_def]

@[simp, grind =]
theorem zmodTwoSign_one : zmodTwoSign 1 = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [zmodTwoSign_def, h1]


/-- Multiplicativity `(-1)^{(a + b).val} = (-1)^{a.val} (-1)^{b.val}` of `Matrix.zmodTwoSign`. -/
@[simp, grind =]
theorem zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

@[simp, grind =]
theorem zmodTwoSign_sq (a : ZMod 2) : zmodTwoSign a ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num

private lemma zmodTwoSign_eq_one_or_neg_one (a : ZMod 2) :
    zmodTwoSign a = 1 ∨ zmodTwoSign a = -1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

private lemma abs_zmodTwoSign (a : ZMod 2) : |zmodTwoSign a| = 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- Indicator identity `(1 + zmodTwoSign a) / 2 = if a = 0 then 1 else 0` on `ZMod 2`. -/
theorem one_add_zmodTwoSign_div_two (a : ZMod 2) :
    (1 + zmodTwoSign a) / 2 = if a = 0 then 1 else 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- Indicator identity `(1 - zmodTwoSign a) / 2 = if a = 1 then 1 else 0` on `ZMod 2`. -/
theorem one_sub_zmodTwoSign_div_two (a : ZMod 2) :
    (1 - zmodTwoSign a) / 2 = if a = 1 then 1 else 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> norm_num

private def splitHyperbolicEquiv (s : ℕ) :
    (Fin (2 * (s + 1)) → ZMod 2) ≃ (Fin (2 * s) → ZMod 2) × ZMod 2 × ZMod 2 where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, x ⟨2 * s, by omega⟩, x ⟨2 * s + 1, by omega⟩)
  invFun p k :=
    if hk : k.val < 2 * s then p.1 ⟨k.val, hk⟩
    else if k.val = 2 * s then p.2.1
    else p.2.2
  left_inv x := by
    ext k; dsimp
    have hk := k.isLt
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; exact h2.symm
    · congr 1; ext; dsimp; omega
  right_inv := by
    rintro ⟨x', u, v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [i.isLt]
    · simp
    · have h1 : ¬ 2 * s + 1 < 2 * s := by omega
      simp [h1]

private lemma hyperbolicQuadForm_split_symm (s : ℕ) (x' : Fin (2 * s) → ZMod 2) (u v : ZMod 2) :
    hyperbolicQuadForm (s + 1) ((splitHyperbolicEquiv s).symm (x', u, v)) =
      hyperbolicQuadForm s x' + u * v := by
  rw [hyperbolicQuadForm_def, Fin.sum_univ_castSucc, hyperbolicQuadForm_def]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h0 : 2 * r.val < 2 * s := by omega
    have h1 : 2 * r.val + 1 < 2 * s := by omega
    simp [splitHyperbolicEquiv, h0, h1]
  · simp [splitHyperbolicEquiv, show ¬ 2 * s + 1 < 2 * s by omega]

private lemma hyperbolicSymplecticForm_split_symm (s : ℕ)
    (x' z' : Fin (2 * s) → ZMod 2) (u v a b : ZMod 2) :
    hyperbolicSymplecticForm (s + 1)
        ((splitHyperbolicEquiv s).symm (x', u, v))
        ((splitHyperbolicEquiv s).symm (z', a, b)) =
      hyperbolicSymplecticForm s x' z' + (u * b + v * a) := by
  rw [hyperbolicSymplecticForm_def, Fin.sum_univ_castSucc, hyperbolicSymplecticForm_def]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h0 : 2 * r.val < 2 * s := by omega
    have h1 : 2 * r.val + 1 < 2 * s := by omega
    simp [splitHyperbolicEquiv, h0, h1]
  · simp [splitHyperbolicEquiv, show ¬ 2 * s + 1 < 2 * s by omega]

private lemma splitHyperbolicEquiv_symm_eq_zero_iff (s : ℕ)
    (z' : Fin (2 * s) → ZMod 2) (a b : ZMod 2) :
    (splitHyperbolicEquiv s).symm (z', a, b) = 0 ↔ z' = 0 ∧ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hp := congrArg (splitHyperbolicEquiv s) h
    rw [Equiv.apply_symm_apply] at hp
    have h0 : splitHyperbolicEquiv s 0 = (0, 0, 0) := rfl
    rw [h0, Prod.mk.injEq, Prod.mk.injEq] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext k; simp only [splitHyperbolicEquiv, Equiv.coe_fn_symm_mk, Pi.zero_apply]
    split_ifs <;> rfl

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : (∑ a : ZMod 2, f a) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- Character orthogonality for the nondegenerate symplectic form `Matrix.hyperbolicSymplecticForm`
on `Fin (2 * s) → ZMod 2`: the character sum over `x` equals `4 ^ s` at `z = 0` and `0`
otherwise. -/
theorem sum_zmodTwoSign_hyperbolicSymplecticForm (s : ℕ) (z : Fin (2 * s) → ZMod 2) :
    (∑ x : Fin (2 * s) → ZMod 2, zmodTwoSign (hyperbolicSymplecticForm s x z)) =
      if z = 0 then (4 : ℝ) ^ s else 0 := by
  induction s with
  | zero =>
    have hz : z = 0 := funext fun i ↦ nomatch i
    have huniv : (Finset.univ : Finset (Fin (2 * 0) → ZMod 2)) = {0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ nomatch i
    subst hz; rw [huniv]; simp
  | succ s ih =>
    obtain ⟨z', a, b, hz_eq⟩ : ∃ z' a b, z = (splitHyperbolicEquiv s).symm (z', a, b) :=
      ⟨(splitHyperbolicEquiv s z).1, (splitHyperbolicEquiv s z).2.1,
        (splitHyperbolicEquiv s z).2.2, ((splitHyperbolicEquiv s).symm_apply_apply z).symm⟩
    rw [hz_eq, ← Equiv.sum_comp (splitHyperbolicEquiv s).symm]
    simp only [Fintype.sum_prod_type, hyperbolicSymplecticForm_split_symm, zmodTwoSign_add,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have h1d (c : ZMod 2) : (∑ u : ZMod 2, zmodTwoSign (u * c)) = if c = 0 then 2 else 0 := by
      rw [sum_zmod_two]; rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> norm_num
    rw [h1d b, h1d a, ih z']
    simp only [splitHyperbolicEquiv_symm_eq_zero_iff]
    by_cases hz' : z' = 0 <;> by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [hz', ha, hb, pow_succ]; ring

/-- Hyperbolic Gauss sum on `Fin (2 * s) → ZMod 2`:
`∑ x, (-1)^{Q(x) + B(x, z)} = 2 ^ s * (-1)^{Q(z)}`. -/
theorem sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic (s : ℕ) (z : Fin (2 * s) → ZMod 2) :
    (∑ x : Fin (2 * s) → ZMod 2,
      zmodTwoSign (hyperbolicQuadForm s x + hyperbolicSymplecticForm s x z)) =
      (2 : ℝ) ^ s * zmodTwoSign (hyperbolicQuadForm s z) := by
  induction s with
  | zero =>
    have hz : z = 0 := funext fun i ↦ nomatch i
    have huniv : (Finset.univ : Finset (Fin (2 * 0) → ZMod 2)) = {0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ nomatch i
    subst hz; rw [huniv]; simp
  | succ s ih =>
    obtain ⟨z', a, b, hz_eq⟩ : ∃ z' a b, z = (splitHyperbolicEquiv s).symm (z', a, b) :=
      ⟨(splitHyperbolicEquiv s z).1, (splitHyperbolicEquiv s z).2.1,
        (splitHyperbolicEquiv s z).2.2, ((splitHyperbolicEquiv s).symm_apply_apply z).symm⟩
    rw [hz_eq, ← Equiv.sum_comp (splitHyperbolicEquiv s).symm]
    have hsplit (x' : Fin (2 * s) → ZMod 2) (u v : ZMod 2) :
        zmodTwoSign (hyperbolicQuadForm (s + 1) ((splitHyperbolicEquiv s).symm (x', u, v)) +
          hyperbolicSymplecticForm (s + 1) ((splitHyperbolicEquiv s).symm (x', u, v))
            ((splitHyperbolicEquiv s).symm (z', a, b))) =
        zmodTwoSign (hyperbolicQuadForm s x' + hyperbolicSymplecticForm s x' z') *
          zmodTwoSign (u * v + (u * b + v * a)) := by
      rw [hyperbolicQuadForm_split_symm, hyperbolicSymplecticForm_split_symm, ← zmodTwoSign_add]
      congr 1; ring
    simp only [Fintype.sum_prod_type, hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hplane : (∑ u : ZMod 2, ∑ v : ZMod 2, zmodTwoSign (u * v + (u * b + v * a))) =
        2 * zmodTwoSign (a * b) := by
      simp_rw [sum_zmod_two]
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp <;> norm_num
    rw [hplane, ih z', hyperbolicQuadForm_split_symm, zmodTwoSign_add, pow_succ]
    ring

/-- The level set `D₁ = {x : Fin (2 * s) → ZMod 2 // hyperbolicQuadForm s x = 1}`. -/
abbrev HyperbolicOneSet (s : ℕ) : Type :=
  {x : Fin (2 * s) → ZMod 2 // hyperbolicQuadForm s x = 1}

/-- The level set `D₀ = {y : Fin (2 * s) → ZMod 2 // hyperbolicQuadForm s y = 0}`. -/
abbrev HyperbolicZeroSet (s : ℕ) : Type :=
  {y : Fin (2 * s) → ZMod 2 // hyperbolicQuadForm s y = 0}

private lemma sum_zmodTwoSign_hyperbolicQuadForm (s : ℕ) :
    (∑ x : Fin (2 * s) → ZMod 2, zmodTwoSign (hyperbolicQuadForm s x)) = (2 : ℝ) ^ s := by
  simpa using sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic s 0

private lemma card_fin_two_mul_zmod_two (s : ℕ) :
    (Fintype.card (Fin (2 * s) → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 * s) := by
  simp [ZMod.card]

/-- For `1 ≤ s`, `HyperbolicOneSet s` has cardinality `2 ^ (s - 1) * (2 ^ s - 1)`. -/
theorem card_hyperbolicOneSet {s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (HyperbolicOneSet s) = 2 ^ (s - 1) * (2 ^ s - 1) := by
  have hreal : (Fintype.card (HyperbolicOneSet s) : ℝ) =
      ((2 ^ (s - 1) * (2 ^ s - 1) : ℕ) : ℝ) := by
    have hcard : (Fintype.card (HyperbolicOneSet s) : ℝ) =
        ∑ x : Fin (2 * s) → ZMod 2, if hyperbolicQuadForm s x = 1 then (1 : ℝ) else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole]
    simp_rw [← one_sub_zmodTwoSign_div_two] at hcard
    rw [hcard, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_fin_two_mul_zmod_two, sum_zmodTwoSign_hyperbolicQuadForm]
    have h1s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
    rw [Nat.cast_mul, Nat.cast_sub h1s]; push_cast
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (2 * (t + 1)) = 2 * (2 : ℝ) ^ t * (2 : ℝ) ^ (t + 1) := by
      rw [show 2 * (t + 1) = 1 + t + (t + 1) by omega, pow_add, pow_add, pow_one]
    have h3 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ, mul_comm]
    rw [h2]; linarith
  exact_mod_cast hreal

/-- For `1 ≤ s`, `HyperbolicZeroSet s` has cardinality `2 ^ (s - 1) * (2 ^ s + 1)`. -/
theorem card_hyperbolicZeroSet {s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (HyperbolicZeroSet s) = 2 ^ (s - 1) * (2 ^ s + 1) := by
  have hreal : (Fintype.card (HyperbolicZeroSet s) : ℝ) =
      ((2 ^ (s - 1) * (2 ^ s + 1) : ℕ) : ℝ) := by
    have hcard : (Fintype.card (HyperbolicZeroSet s) : ℝ) =
        ∑ y : Fin (2 * s) → ZMod 2, if hyperbolicQuadForm s y = 0 then (1 : ℝ) else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole]
    simp_rw [← one_add_zmodTwoSign_div_two] at hcard
    rw [hcard, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, card_fin_two_mul_zmod_two, sum_zmodTwoSign_hyperbolicQuadForm]
    push_cast
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (2 * (t + 1)) = 2 * (2 : ℝ) ^ t * (2 : ℝ) ^ (t + 1) := by
      rw [show 2 * (t + 1) = 1 + t + (t + 1) by omega, pow_add, pow_add, pow_one]
    have h3 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ, mul_comm]
    rw [h2]; linarith
  exact_mod_cast hreal

/-- The hyperbolic-symplectic paired sign matrix on `HyperbolicOneSet s × HyperbolicZeroSet s`
with `(x, y)`-entry `(-1)^{B(x, y)}`. -/
def hyperbolicPairedMatrix (s : ℕ) : Matrix (HyperbolicOneSet s) (HyperbolicZeroSet s) ℝ :=
  Matrix.of fun x y ↦ zmodTwoSign (hyperbolicSymplecticForm s x.val y.val)

theorem hyperbolicPairedMatrix_def (s : ℕ) :
    hyperbolicPairedMatrix s =
      Matrix.of fun x y ↦ zmodTwoSign (hyperbolicSymplecticForm s x.val y.val) := rfl

@[simp, grind =]
theorem hyperbolicPairedMatrix_apply (s : ℕ) (x : HyperbolicOneSet s) (y : HyperbolicZeroSet s) :
    hyperbolicPairedMatrix s x y = zmodTwoSign (hyperbolicSymplecticForm s x.val y.val) := rfl

private lemma add_eq_zero_iff_eq_zmod_two {n : ℕ} (u v : Fin n → ZMod 2) :
    u + v = 0 ↔ u = v := by
  simp_rw [funext_iff, Pi.add_apply, Pi.zero_apply, zmod_two_add_eq_zero_iff]

private lemma sum_subtype_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ x : {x : α // p x}, f x.val) = ∑ x : α, (if p x then 1 else 0) * f x := by
  have h1 : (∑ x : {x : α // p x}, f x.val) = ∑ x ∈ Finset.univ.filter p, f x :=
    (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f).symm
  rw [h1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

private lemma half_mul_four_pow {s : ℕ} (hs : 1 ≤ s) :
    (1 / 2 : ℝ) * (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
    show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow_succ]
  ring

private lemma half_mul_two_pow_mul {s : ℕ} (hs : 1 ≤ s) (r : ℝ) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ s * r) = (2 : ℝ) ^ (s - 1) * r := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Left Gram formula for `Matrix.hyperbolicPairedMatrix` (`1 ≤ s`):
`(X * Xᵀ)_{x, x'} = 2^{2s - 1} δ_{x, x'} + 2^{s - 1} (-1)^{Q(x + x')}`. -/
theorem hyperbolicPairedMatrix_mul_transpose {s : ℕ} (hs : 1 ≤ s)
    (x x' : HyperbolicOneSet s) :
    (hyperbolicPairedMatrix s * (hyperbolicPairedMatrix s)ᵀ) x x' =
      (if x = x' then (2 : ℝ) ^ (2 * s - 1) else 0) +
        (2 : ℝ) ^ (s - 1) * zmodTwoSign (hyperbolicQuadForm s (x.val + x'.val)) := by
  rw [Matrix.mul_apply]
  have hterm (y : HyperbolicZeroSet s) :
      hyperbolicPairedMatrix s x y * (hyperbolicPairedMatrix s)ᵀ y x' =
        zmodTwoSign (hyperbolicSymplecticForm s y.val (x.val + x'.val)) := by
    simp only [Matrix.transpose_apply, hyperbolicPairedMatrix_apply, ← zmodTwoSign_add]
    rw [← hyperbolicSymplecticForm_add_left, hyperbolicSymplecticForm_comm]
  simp_rw [hterm]
  rw [sum_subtype_indicator (fun y ↦ hyperbolicQuadForm s y = 0)
    (fun y ↦ zmodTwoSign (hyperbolicSymplecticForm s y (x.val + x'.val)))]
  have hind (y : Fin (2 * s) → ZMod 2) :
      (if hyperbolicQuadForm s y = 0 then (1 : ℝ) else 0) *
          zmodTwoSign (hyperbolicSymplecticForm s y (x.val + x'.val)) =
        (1 / 2 : ℝ) * zmodTwoSign (hyperbolicSymplecticForm s y (x.val + x'.val)) +
          (1 / 2 : ℝ) * zmodTwoSign (hyperbolicQuadForm s y +
            hyperbolicSymplecticForm s y (x.val + x'.val)) := by
    rw [← one_add_zmodTwoSign_div_two, zmodTwoSign_add]; ring
  simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_zmodTwoSign_hyperbolicSymplecticForm,
    sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic]
  simp only [add_eq_zero_iff_eq_zmod_two, Subtype.ext_iff.symm]
  rw [half_mul_two_pow_mul hs]
  by_cases hxx' : x = x'
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hxx').elim, ite_eq_left_iff.mpr fun h ↦ (h hxx').elim,
      half_mul_four_pow hs]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hxx' h).elim, ite_eq_right_iff.mpr fun h ↦ (hxx' h).elim,
      mul_zero]

/-- Right Gram formula for `Matrix.hyperbolicPairedMatrix` (`1 ≤ s`):
`(Xᵀ * X)_{y, y'} = 2^{2s - 1} δ_{y, y'} - 2^{s - 1} (-1)^{Q(y + y')}`. -/
theorem transpose_mul_hyperbolicPairedMatrix {s : ℕ} (hs : 1 ≤ s)
    (y y' : HyperbolicZeroSet s) :
    ((hyperbolicPairedMatrix s)ᵀ * hyperbolicPairedMatrix s) y y' =
      (if y = y' then (2 : ℝ) ^ (2 * s - 1) else 0) -
        (2 : ℝ) ^ (s - 1) * zmodTwoSign (hyperbolicQuadForm s (y.val + y'.val)) := by
  rw [Matrix.mul_apply]
  have hterm (x : HyperbolicOneSet s) :
      (hyperbolicPairedMatrix s)ᵀ y x * hyperbolicPairedMatrix s x y' =
        zmodTwoSign (hyperbolicSymplecticForm s x.val (y.val + y'.val)) := by
    simp only [Matrix.transpose_apply, hyperbolicPairedMatrix_apply, ← zmodTwoSign_add]
    rw [← hyperbolicSymplecticForm_add_right]
  simp_rw [hterm]
  rw [sum_subtype_indicator (fun x ↦ hyperbolicQuadForm s x = 1)
    (fun x ↦ zmodTwoSign (hyperbolicSymplecticForm s x (y.val + y'.val)))]
  have hind (x : Fin (2 * s) → ZMod 2) :
      (if hyperbolicQuadForm s x = 1 then (1 : ℝ) else 0) *
          zmodTwoSign (hyperbolicSymplecticForm s x (y.val + y'.val)) =
        (1 / 2 : ℝ) * zmodTwoSign (hyperbolicSymplecticForm s x (y.val + y'.val)) -
          (1 / 2 : ℝ) * zmodTwoSign (hyperbolicQuadForm s x +
            hyperbolicSymplecticForm s x (y.val + y'.val)) := by
    rw [← one_sub_zmodTwoSign_div_two, zmodTwoSign_add]; ring
  simp_rw [hind, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_zmodTwoSign_hyperbolicSymplecticForm,
    sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic]
  simp only [add_eq_zero_iff_eq_zmod_two, Subtype.ext_iff.symm]
  rw [half_mul_two_pow_mul hs]
  by_cases hyy' : y = y'
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hyy').elim, ite_eq_left_iff.mpr fun h ↦ (h hyy').elim,
      half_mul_four_pow hs]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hyy' h).elim, ite_eq_right_iff.mpr fun h ↦ (hyy' h).elim,
      mul_zero]

/-- Cubic partial-isometry identity `X * Xᵀ * X = (3 * 2^{2s - 2}) • X` for
`Matrix.hyperbolicPairedMatrix` (`1 ≤ s`). -/
theorem hyperbolicPairedMatrix_mul_transpose_mul_self {s : ℕ} (hs : 1 ≤ s) :
    hyperbolicPairedMatrix s * (hyperbolicPairedMatrix s)ᵀ * hyperbolicPairedMatrix s =
      (3 * (2 : ℝ) ^ (2 * s - 2)) • hyperbolicPairedMatrix s := by
  refine Matrix.ext fun x y ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hyperbolicPairedMatrix_mul_transpose hs x, add_mul]
  rw [Finset.sum_add_distrib]
  have hdiag : (∑ x' : HyperbolicOneSet s,
      (if x = x' then (2 : ℝ) ^ (2 * s - 1) else 0) * hyperbolicPairedMatrix s x' y) =
      (2 : ℝ) ^ (2 * s - 1) * hyperbolicPairedMatrix s x y := by
    rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'.symm]) (by simp)]; simp
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hinner (x' : HyperbolicOneSet s) :
      (2 : ℝ) ^ (s - 1) * zmodTwoSign (hyperbolicQuadForm s (x.val + x'.val)) *
          hyperbolicPairedMatrix s x' y =
        (2 : ℝ) ^ (s - 1) * zmodTwoSign (hyperbolicSymplecticForm s x'.val (x.val + y.val)) := by
    rw [hyperbolicPairedMatrix_apply, mul_assoc]; congr 1
    rw [← zmodTwoSign_add, hyperbolicQuadForm_add, x.property, x'.property, h11, zero_add,
      hyperbolicSymplecticForm_comm s x.val x'.val, ← hyperbolicSymplecticForm_add_right]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_subtype_indicator (fun u ↦ hyperbolicQuadForm s u = 1)
    (fun u ↦ zmodTwoSign (hyperbolicSymplecticForm s u (x.val + y.val)))]
  have hind (u : Fin (2 * s) → ZMod 2) :
      (if hyperbolicQuadForm s u = 1 then (1 : ℝ) else 0) *
          zmodTwoSign (hyperbolicSymplecticForm s u (x.val + y.val)) =
        (1 / 2 : ℝ) * zmodTwoSign (hyperbolicSymplecticForm s u (x.val + y.val)) -
          (1 / 2 : ℝ) * zmodTwoSign (hyperbolicQuadForm s u +
            hyperbolicSymplecticForm s u (x.val + y.val)) := by
    rw [← one_sub_zmodTwoSign_div_two, zmodTwoSign_add]; ring
  simp_rw [hind, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hxy_ne : x.val + y.val ≠ 0 := fun h0 ↦ by
    have hq := x.property
    rw [(add_eq_zero_iff_eq_zmod_two x.val y.val).mp h0, y.property] at hq
    exact zero_ne_one hq
  have hQxy : zmodTwoSign (hyperbolicQuadForm s (x.val + y.val)) =
      -hyperbolicPairedMatrix s x y := by
    rw [hyperbolicQuadForm_add, x.property, y.property, add_zero, zmodTwoSign_add, zmodTwoSign_one,
      hyperbolicPairedMatrix_apply, neg_one_mul]
  rw [sum_zmodTwoSign_hyperbolicSymplecticForm, ite_eq_right_iff.mpr fun h0 ↦ (hxy_ne h0).elim,
    mul_zero, zero_sub, sum_zmodTwoSign_hyperbolicQuadForm_add_symplectic, hQxy, hdiag]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  simp only [Nat.add_sub_cancel]
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, show 2 * (t + 1) - 2 = 2 * t by omega,
    pow_succ (2 : ℝ) (2 * t), pow_succ (2 : ℝ) t, pow_mul 2 2 t]
  have h4 : ((2 : ℝ) ^ 2) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
  rw [h4]; ring

/-- For every natural number `s`, `3` divides `2 ^ (2 * s) - 1`. -/
theorem three_dvd_two_pow_two_mul_sub_one (s : ℕ) : 3 ∣ 2 ^ (2 * s) - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow _ 2 (by omega)
    have hstep : 2 ^ (2 * (s + 1)) - 1 = 3 * 2 ^ (2 * s) + (2 ^ (2 * s) - 1) := by
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; omega
    rw [hstep]; exact dvd_add (dvd_mul_right 3 _) ih

/-- For `1 ≤ s`, `Matrix.hyperbolicPairedMatrix s` has rank `(2 ^ (2 * s) - 1) / 3`. -/
theorem rank_hyperbolicPairedMatrix {s : ℕ} (hs : 1 ≤ s) :
    (hyperbolicPairedMatrix s).rank = (2 ^ (2 * s) - 1) / 3 := by
  have ha_pos : 0 < 3 * (2 : ℝ) ^ (2 * s - 2) := by positivity
  have hpm (x : HyperbolicOneSet s) (y : HyperbolicZeroSet s) :
      hyperbolicPairedMatrix s x y = 1 ∨ hyperbolicPairedMatrix s x y = -1 :=
    zmodTwoSign_eq_one_or_neg_one _
  obtain ⟨htr, _⟩ := rank_mul_eq_card_mul_card_of_sign_cubic hpm
    (hyperbolicPairedMatrix_mul_transpose_mul_self hs) ha_pos rfl
  rw [card_hyperbolicOneSet hs, card_hyperbolicZeroSet hs] at htr
  have h1s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
  have h12s : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by omega)
  have hrhs : (2 ^ (s - 1) * (2 ^ s - 1) : ℝ) * (2 ^ (s - 1) * (2 ^ s + 1) : ℝ) =
      (2 : ℝ) ^ (2 * s - 2) * ((2 : ℝ) ^ (2 * s) - 1) := by
    have hpow : (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (2 * s - 2) := by
      rw [← pow_add, show s - 1 + (s - 1) = 2 * s - 2 by omega]
    have hsq : ((2 : ℝ) ^ s - 1) * ((2 : ℝ) ^ s + 1) = (2 : ℝ) ^ (2 * s) - 1 := by
      rw [show (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ s by rw [← pow_add, two_mul]]; ring
    calc (2 ^ (s - 1) * (2 ^ s - 1) : ℝ) * (2 ^ (s - 1) * (2 ^ s + 1) : ℝ)
        = ((2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (s - 1)) * (((2 : ℝ) ^ s - 1) * ((2 : ℝ) ^ s + 1)) := by
            ring
      _ = (2 : ℝ) ^ (2 * s - 2) * ((2 : ℝ) ^ (2 * s) - 1) := by rw [hpow, hsq]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1s] at htr
  push_cast at htr; rw [hrhs] at htr
  have hnat : ((2 ^ (2 * s) - 1) / 3) * 3 = 2 ^ (2 * s) - 1 :=
    Nat.div_mul_cancel (three_dvd_two_pow_two_mul_sub_one s)
  have hdiv_real : (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) * (3 * (2 : ℝ) ^ (2 * s - 2)) =
      (2 : ℝ) ^ (2 * s - 2) * ((2 : ℝ) ^ (2 * s) - 1) := by
    have hcast : (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) * 3 = (2 : ℝ) ^ (2 * s) - 1 := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h12s, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at this
    calc (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) * (3 * (2 : ℝ) ^ (2 * s - 2))
        = ((((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) * 3) * (2 : ℝ) ^ (2 * s - 2) := by ring
      _ = (2 : ℝ) ^ (2 * s - 2) * ((2 : ℝ) ^ (2 * s) - 1) := by rw [hcast]; ring
  exact_mod_cast mul_right_cancel₀ ha_pos.ne' (htr.trans hdiv_real.symm)

/-- For every `1 ≤ s`, `Matrix.hyperbolicPairedMatrix s` is a paired bi-equiangular sign matrix of
rank `(2 ^ (2 * s) - 1) / 3`. -/
theorem isPairedBiEquiangularSignMatrix_hyperbolicPairedMatrix {s : ℕ} (hs : 1 ≤ s) :
    IsPairedBiEquiangularSignMatrix (hyperbolicPairedMatrix s) ((2 ^ (2 * s) - 1) / 3) := by
  refine ⟨fun _ _ ↦ zmodTwoSign_eq_one_or_neg_one _,
    ⟨3 * (2 : ℝ) ^ (2 * s - 2), hyperbolicPairedMatrix_mul_transpose_mul_self hs⟩,
    ⟨(2 : ℝ) ^ (s - 1), ?_⟩, ⟨(2 : ℝ) ^ (s - 1), ?_⟩, rank_hyperbolicPairedMatrix hs⟩
  · intro x x' hxx'
    rw [hyperbolicPairedMatrix_mul_transpose hs]
    simp [hxx', abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (s - 1) by positivity), abs_zmodTwoSign]
  · intro y y' hyy'
    rw [transpose_mul_hyperbolicPairedMatrix hs]
    simp [hyy', abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (s - 1) by positivity), abs_zmodTwoSign]

/-- Infinite family of real unit-norm mutually unbiased ETFs arising from the hyperbolic-symplectic
paired difference sets on `Fin (2 * s) → ZMod 2` (`1 ≤ s`): in ambient dimension
`m = (2 ^ (2 * s) - 1) / 3`, there exist unit-norm ETFs of sizes `2 ^ (s - 1) * (2 ^ s - 1)` and
`2 ^ (s - 1) * (2 ^ s + 1)` with cross-coherence `1 / Real.sqrt m`. -/
theorem exists_hyperbolic_unit_muetf {s : ℕ} (hs : 1 ≤ s) :
    ∃ (V : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (2 ^ (s - 1) * (2 ^ s - 1))) ℝ)
      (W : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (2 ^ (s - 1) * (2 ^ s + 1))) ℝ)
      (A₁ a₁ A₂ a₂ : ℝ),
      IsETF V A₁ 1 a₁ ∧ IsETF W A₂ 1 a₂ ∧
        IsMutuallyUnbiased V W (1 / Real.sqrt ((2 ^ (2 * s) - 1) / 3 : ℕ)) := by
  have hm : 1 ≤ (2 ^ (2 * s) - 1) / 3 := by
    have h4 : 4 ≤ 2 ^ (2 * s) :=
      calc 4 = 2 ^ (2 * 1) := by norm_num
        _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let e₁ : HyperbolicOneSet s ≃ Fin (2 ^ (s - 1) * (2 ^ s - 1)) :=
    Fintype.equivFinOfCardEq (card_hyperbolicOneSet hs)
  let e₂ : HyperbolicZeroSet s ≃ Fin (2 ^ (s - 1) * (2 ^ s + 1)) :=
    Fintype.equivFinOfCardEq (card_hyperbolicZeroSet hs)
  exact exists_unit_muetf_of_isPairedBiEquiangularSignMatrix hm
    ((isPairedBiEquiangularSignMatrix_hyperbolicPairedMatrix hs).reindex e₁ e₂)

end HyperbolicFamily

end Matrix
