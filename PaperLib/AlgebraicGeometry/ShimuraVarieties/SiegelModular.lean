module

public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.PeriodDomain
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.ThetaCharacteristic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Matrix.PosDef

/-!
# The Siegel Modular Action, Automorphy Factors, and Period Equivariance

For a finite index type `I`, this module develops the fractional linear action of
`TauCeti.GLSymplectic I ℝ` on `Matrix.SiegelUpperHalfSpace I`, the `GL I ℂ`-valued factor of
automorphy and its `1`-cocycle law, transitivity and unitary stabilizer `Matrix.unitaryGroup I ℂ`
at `Complex.I • 1`, and `Sp_{2I}(ℤ)`-equivariance of `StandardWeightOne.siegelPeriodEquiv I`.

## Main declarations

- `Matrix.siegelNumer`, `Matrix.siegelDenom`, `Matrix.siegelTransform`: automorphy blocks `A τ + B`,
  `C τ + D`, and fractional linear transform `(A τ + B)(C τ + D)⁻¹`.
- `Matrix.siegelDenom_transpose_mul_siegelNumer`, `Matrix.isUnit_siegelDenom`,
  `Matrix.isSiegelUpperHalf_siegelTransform`: symplectic Hermitian identities, invertibility of
  `C τ + D`, imaginary-part transformation, and preservation of Siegel space.
- `Matrix.SiegelUpperHalfSpace.siegelAct`,
  `Matrix.SiegelUpperHalfSpace.instMulAction`, `Matrix.SiegelUpperHalfSpace.automorphyFactor`:
  left action, `1`-cocycle law, and standard generator formulas.
- `Matrix.PosDef.sqrtGL`, `Matrix.SiegelUpperHalfSpace.transitivityElem`,
  `Matrix.SiegelUpperHalfSpace.instIsPretransitive`,
  `Matrix.SiegelUpperHalfSpace.stabilizerImagOneMulEquivUnitary`: positive-definite square root in
  `GL I ℝ`, transitivity on Siegel space, and unitary basepoint stabilizer `U_I(ℂ)`.
- `TauCeti.Hodge.StandardWeightOne.spIntEquivIsometryGroup`,
  `TauCeti.Hodge.StandardWeightOne.siegelPeriodEquiv_map_intCast_smul`,
  `TauCeti.Hodge.StandardWeightOne.stabilizerSpIntEquiv`,
  `TauCeti.Hodge.StandardWeightOne.finite_stabilizer_spInt`: `Sp_{2I}(ℤ) ≃* Aut(ℤ^{I ⊕ I}, Q_I)`,
  period-domain equivariance, and finite arithmetic isotropy.
-/

public section

namespace Matrix

/-! ### 1. Siegel Automorphy Blocks and Fractional Linear Transform -/

private lemma map_ofReal_add {m n : Type*} (M N : Matrix m n ℝ) :
    (M + N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by ext; simp

private lemma map_ofReal_sub {m n : Type*} (M N : Matrix m n ℝ) :
    (M - N).map Complex.ofReal = M.map Complex.ofReal - N.map Complex.ofReal := by ext; simp

private lemma map_ofReal_zero {m n : Type*} :
    (0 : Matrix m n ℝ).map Complex.ofReal = (0 : Matrix m n ℂ) := by ext; simp

private lemma map_ofReal_one {I : Type*} [DecidableEq I] :
    (1 : Matrix I I ℝ).map Complex.ofReal = (1 : Matrix I I ℂ) := by
  ext i j; rcases eq_or_ne i j with rfl | hij; · simp
  · simp [hij]

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext; simp [Matrix.mul_apply]

private lemma conjTranspose_map_ofReal {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ := by ext; simp

private lemma matrix_sub_map_conj {m n : Type*} (M : Matrix m n ℂ) :
    M - M.map (starRingEnd ℂ) = (2 * Complex.I) • (M.map Complex.im).map Complex.ofReal := by
  ext i j; apply Complex.ext; · simp
  · simp; ring

section AutomorphyBlocks

variable {I : Type*} [Fintype I]

/-- Automorphy numerator `N(g, τ) = A_ℂ * τ + B_ℂ` of `g = fromBlocks A B C D` at `τ`. -/
noncomputable def siegelNumer (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) : Matrix I I ℂ :=
  g.toBlocks₁₁.map Complex.ofReal * τ + g.toBlocks₁₂.map Complex.ofReal

/-- Definitional unfolding of `Matrix.siegelNumer` into its upper block components. -/
theorem siegelNumer_def (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    g.siegelNumer τ = g.toBlocks₁₁.map Complex.ofReal * τ + g.toBlocks₁₂.map Complex.ofReal := (rfl)

/-- Evaluation of `Matrix.siegelNumer` on an explicit block matrix `fromBlocks A B C D`. -/
@[simp, grind =] theorem siegelNumer_fromBlocks (A B C D : Matrix I I ℝ) (τ : Matrix I I ℂ) :
    (fromBlocks A B C D).siegelNumer τ = A.map Complex.ofReal * τ + B.map Complex.ofReal := (rfl)

/-- Siegel factor of automorphy `J(g, τ) = C_ℂ * τ + D_ℂ` of `g = fromBlocks A B C D` at `τ`. -/
noncomputable def siegelDenom (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) : Matrix I I ℂ :=
  g.toBlocks₂₁.map Complex.ofReal * τ + g.toBlocks₂₂.map Complex.ofReal

/-- Definitional unfolding of `Matrix.siegelDenom` into its lower block components. -/
theorem siegelDenom_def (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    g.siegelDenom τ = g.toBlocks₂₁.map Complex.ofReal * τ + g.toBlocks₂₂.map Complex.ofReal := (rfl)

/-- Evaluation of `Matrix.siegelDenom` on an explicit block matrix `fromBlocks A B C D`. -/
@[simp, grind =] theorem siegelDenom_fromBlocks (A B C D : Matrix I I ℝ) (τ : Matrix I I ℂ) :
    (fromBlocks A B C D).siegelDenom τ = C.map Complex.ofReal * τ + D.map Complex.ofReal := (rfl)

private lemma fromBlocks_mul_toBlocks (g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    g₁ * g₂ = fromBlocks (g₁.toBlocks₁₁ * g₂.toBlocks₁₁ + g₁.toBlocks₁₂ * g₂.toBlocks₂₁)
      (g₁.toBlocks₁₁ * g₂.toBlocks₁₂ + g₁.toBlocks₁₂ * g₂.toBlocks₂₂)
      (g₁.toBlocks₂₁ * g₂.toBlocks₁₁ + g₁.toBlocks₂₂ * g₂.toBlocks₂₁)
      (g₁.toBlocks₂₁ * g₂.toBlocks₁₂ + g₁.toBlocks₂₂ * g₂.toBlocks₂₂) := by
  conv_lhs => rw [← g₁.fromBlocks_toBlocks, ← g₂.fromBlocks_toBlocks, fromBlocks_multiply]

private lemma siegelNumer_mul_eq (g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    (g₁ * g₂).siegelNumer τ = g₁.toBlocks₁₁.map Complex.ofReal * g₂.siegelNumer τ +
      g₁.toBlocks₁₂.map Complex.ofReal * g₂.siegelDenom τ := by
  rw [fromBlocks_mul_toBlocks, siegelNumer_fromBlocks, siegelNumer_def, siegelDenom_def,
    map_ofReal_add, map_ofReal_add, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
  noncomm_ring

private lemma siegelDenom_mul_eq (g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    (g₁ * g₂).siegelDenom τ = g₁.toBlocks₂₁.map Complex.ofReal * g₂.siegelNumer τ +
      g₁.toBlocks₂₂.map Complex.ofReal * g₂.siegelDenom τ := by
  rw [fromBlocks_mul_toBlocks, siegelDenom_fromBlocks, siegelNumer_def, siegelDenom_def,
    map_ofReal_add, map_ofReal_add, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul]
  noncomm_ring

private lemma posDef_re_star_dotProduct_pos {Y : Matrix I I ℝ} (hY : Y.PosDef) {z : I → ℂ}
    (hz : z ≠ 0) : 0 < (star z ⬝ᵥ (Y.map Complex.ofReal *ᵥ z)).re := by
  let u : I → ℝ := fun i ↦ (z i).re; let v : I → ℝ := fun i ↦ (z i).im
  have hre : (star z ⬝ᵥ (Y.map Complex.ofReal *ᵥ z)).re = u ⬝ᵥ (Y *ᵥ u) + v ⬝ᵥ (Y *ᵥ v) := by
    simp only [u, v, dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hre]
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h; exact hz (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (hY.dotProduct_mulVec_pos hu)
      (hY.posSemidef.dotProduct_mulVec_nonneg v)
  · exact add_pos_of_nonneg_of_pos (hY.posSemidef.dotProduct_mulVec_nonneg u)
      (hY.dotProduct_mulVec_pos hv)

private lemma star_dotProduct_conjTranspose_mul_mulVec (P Q : Matrix I I ℂ) (v : I → ℂ) :
    star v ⬝ᵥ ((Pᴴ * Q) *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

end AutomorphyBlocks

section SiegelTransform

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The identity matrix has automorphy numerator `τ` at any complex matrix `τ`. -/
@[simp, grind =] theorem siegelNumer_one (τ : Matrix I I ℂ) :
    (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelNumer τ = τ := by
  rw [← fromBlocks_one, siegelNumer_fromBlocks, map_ofReal_one, map_ofReal_zero, Matrix.one_mul,
    add_zero]

/-- The identity matrix has Siegel factor of automorphy `1` at any complex matrix `τ`. -/
@[simp, grind =] theorem siegelDenom_one (τ : Matrix I I ℂ) :
    (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelDenom τ = 1 := by
  rw [← fromBlocks_one, siegelDenom_fromBlocks, map_ofReal_zero, map_ofReal_one, Matrix.zero_mul,
    zero_add]

/-- Siegel fractional linear transform `g · τ = (A_ℂ τ + B_ℂ)(C_ℂ τ + D_ℂ)⁻¹`. -/
noncomputable def siegelTransform (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    Matrix I I ℂ := g.siegelNumer τ * (g.siegelDenom τ)⁻¹

/-- Definitional unfolding of `Matrix.siegelTransform` via `siegelNumer` and `siegelDenom`. -/
theorem siegelTransform_def (g : Matrix (I ⊕ I) (I ⊕ I) ℝ) (τ : Matrix I I ℂ) :
    g.siegelTransform τ = g.siegelNumer τ * (g.siegelDenom τ)⁻¹ := (rfl)

/-- The identity matrix acts trivially under `Matrix.siegelTransform`. -/
@[simp, grind =] theorem siegelTransform_one (τ : Matrix I I ℂ) :
    (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelTransform τ = τ := by
  rw [siegelTransform_def, siegelNumer_one, siegelDenom_one, inv_one, Matrix.mul_one]

/-! ### 2. Symplectic Hermitian Identities, Invertibility, and Upper Half-Space Preservation -/

private lemma symplectic_complex_block_relations {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) :
    let A := g.toBlocks₁₁.map Complex.ofReal; let B := g.toBlocks₁₂.map Complex.ofReal
    let C := g.toBlocks₂₁.map Complex.ofReal; let D := g.toBlocks₂₂.map Complex.ofReal
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 ∧ Dᵀ * A - Bᵀ * C = 1 := by
  have hg' : fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂ ∈
      symplecticGroup I ℝ := by rwa [g.fromBlocks_toBlocks]
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp hg'
  have h4 : g.toBlocks₂₂ᵀ * g.toBlocks₁₁ - g.toBlocks₁₂ᵀ * g.toBlocks₂₁ = 1 := by
    simpa only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] using
      congrArg transpose h3
  have hc1 := congrArg (fun M : Matrix I I ℝ ↦ M.map Complex.ofReal) h1
  have hc2 := congrArg (fun M : Matrix I I ℝ ↦ M.map Complex.ofReal) h2
  have hc3 := congrArg (fun M : Matrix I I ℝ ↦ M.map Complex.ofReal) h3
  have hc4 := congrArg (fun M : Matrix I I ℝ ↦ M.map Complex.ofReal) h4
  simp only [map_ofReal_mul, map_ofReal_sub, map_ofReal_one] at hc1 hc2 hc3 hc4
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- First symplectic identity: for `g ∈ Matrix.symplecticGroup I ℝ` and symmetric `τ`,
`(g.siegelDenom τ)ᵀ * g.siegelNumer τ = (g.siegelNumer τ)ᵀ * g.siegelDenom τ`. -/
theorem siegelDenom_transpose_mul_siegelNumer {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSymm) :
    (g.siegelDenom τ)ᵀ * g.siegelNumer τ = (g.siegelNumer τ)ᵀ * g.siegelDenom τ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_complex_block_relations hg
  set A := g.toBlocks₁₁.map Complex.ofReal; set B := g.toBlocks₁₂.map Complex.ofReal
  set C := g.toBlocks₂₁.map Complex.ofReal; set D := g.toBlocks₂₂.map Complex.ofReal
  have hCB : Cᵀ * B - Aᵀ * D = -1 := by rw [← neg_sub, h3]
  rw [← sub_eq_zero, siegelDenom_def, siegelNumer_def, transpose_add, transpose_add,
    transpose_mul, transpose_mul, hτ.eq]
  calc (τ * Cᵀ + Dᵀ) * (A * τ + B) - (τ * Aᵀ + Bᵀ) * (C * τ + D)
      = τ * (Cᵀ * A - Aᵀ * C) * τ + τ * (Cᵀ * B - Aᵀ * D) +
          (Dᵀ * A - Bᵀ * C) * τ + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = 0 := by rw [sub_eq_zero.mpr h1.symm, hCB, h4, sub_eq_zero.mpr h2.symm]; noncomm_ring

/-- Second (Hermitian) symplectic identity: for `g ∈ Matrix.symplecticGroup I ℝ` and symmetric `τ`,
`(g.siegelDenom τ)ᴴ * g.siegelNumer τ - (g.siegelNumer τ)ᴴ * g.siegelDenom τ = 2i • Im(τ)`. -/
theorem siegelDenom_conjTranspose_mul_siegelNumer_sub {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSymm) :
    (g.siegelDenom τ)ᴴ * g.siegelNumer τ - (g.siegelNumer τ)ᴴ * g.siegelDenom τ =
      (2 * Complex.I) • (τ.map Complex.im).map Complex.ofReal := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_complex_block_relations hg
  set A := g.toBlocks₁₁.map Complex.ofReal; set B := g.toBlocks₁₂.map Complex.ofReal
  set C := g.toBlocks₂₁.map Complex.ofReal; set D := g.toBlocks₂₂.map Complex.ofReal
  have hCB : Cᵀ * B - Aᵀ * D = -1 := by rw [← neg_sub, h3]
  have hτ_conj : τᴴ = τ.map (starRingEnd ℂ) := by rw [conjTranspose, hτ.eq]; rfl
  rw [siegelDenom_def, siegelNumer_def, conjTranspose_add, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hτ_conj, conjTranspose_map_ofReal, conjTranspose_map_ofReal,
    conjTranspose_map_ofReal, conjTranspose_map_ofReal]
  set τb := τ.map (starRingEnd ℂ)
  calc (τb * Cᵀ + Dᵀ) * (A * τ + B) - (τb * Aᵀ + Bᵀ) * (C * τ + D)
      = τb * (Cᵀ * A - Aᵀ * C) * τ + τb * (Cᵀ * B - Aᵀ * D) +
          (Dᵀ * A - Bᵀ * C) * τ + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - τb := by rw [sub_eq_zero.mpr h1.symm, hCB, h4, sub_eq_zero.mpr h2.symm]; noncomm_ring
    _ = (2 * Complex.I) • (τ.map Complex.im).map Complex.ofReal := matrix_sub_map_conj τ

/-- Left matrix-vector multiplication by `g.siegelDenom τ = C τ + D` is injective on `I → ℂ` for
`g ∈ Matrix.symplecticGroup I ℝ` and `τ` in the Siegel upper half-space. -/
theorem mulVec_siegelDenom_injective {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    Function.Injective (g.siegelDenom τ).mulVec := by
  intro v₁ v₂ hv; by_contra hne
  let v : I → ℂ := v₁ - v₂
  have hJv : g.siegelDenom τ *ᵥ v = 0 := by simp only [v, mulVec_sub, hv, sub_self]
  have hpair : star v ⬝ᵥ
      (((g.siegelDenom τ)ᴴ * g.siegelNumer τ - (g.siegelNumer τ)ᴴ * g.siegelDenom τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, dotProduct_sub, star_dotProduct_conjTranspose_mul_mulVec,
      star_dotProduct_conjTranspose_mul_mulVec, hJv, star_zero, zero_dotProduct, dotProduct_zero,
      sub_self]
  rw [siegelDenom_conjTranspose_mul_siegelNumer_sub hg hτ.isSymm, smul_mulVec,
    dotProduct_smul, smul_eq_mul] at hpair
  have hzero := (mul_eq_zero.mp hpair).resolve_left (by simp)
  have hpos := posDef_re_star_dotProduct_pos hτ.posDef_im (sub_ne_zero.mpr hne)
  rw [hzero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Invertibility of `g.siegelDenom τ` on the Siegel upper half-space. -/
theorem isUnit_siegelDenom {g : Matrix (I ⊕ I) (I ⊕ I) ℝ} (hg : g ∈ symplecticGroup I ℝ)
    {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) : IsUnit (g.siegelDenom τ) :=
  mulVec_injective_iff_isUnit.mp (mulVec_siegelDenom_injective hg hτ)

/-- Unit determinant of `g.siegelDenom τ` on the Siegel upper half-space. -/
theorem isUnit_det_siegelDenom {g : Matrix (I ⊕ I) (I ⊕ I) ℝ} (hg : g ∈ symplecticGroup I ℝ)
    {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) : IsUnit (g.siegelDenom τ).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_siegelDenom hg hτ)

/-- Symmetry of `g.siegelTransform τ` on the Siegel upper half-space. -/
theorem isSymm_siegelTransform {g : Matrix (I ⊕ I) (I ⊕ I) ℝ} (hg : g ∈ symplecticGroup I ℝ)
    {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) : (g.siegelTransform τ).IsSymm := by
  have hdet := isUnit_det_siegelDenom hg hτ
  have hdet_t : IsUnit (g.siegelDenom τ)ᵀ.det := by rw [det_transpose]; exact hdet
  rw [IsSymm, siegelTransform_def, transpose_mul, transpose_nonsing_inv]
  calc ((g.siegelDenom τ)ᵀ)⁻¹ * (g.siegelNumer τ)ᵀ
      = ((g.siegelDenom τ)ᵀ)⁻¹ * ((g.siegelNumer τ)ᵀ * g.siegelDenom τ) * (g.siegelDenom τ)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdet]
    _ = ((g.siegelDenom τ)ᵀ)⁻¹ * ((g.siegelDenom τ)ᵀ * g.siegelNumer τ) * (g.siegelDenom τ)⁻¹ := by
        rw [siegelDenom_transpose_mul_siegelNumer hg hτ.isSymm]
    _ = g.siegelNumer τ * (g.siegelDenom τ)⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hdet_t]

/-- Hermitian conjugate-difference formula
`(g · τ) - conj(g · τ) = (2 * Complex.I) • ((J(g, τ)ᴴ)⁻¹ * Im(τ) * J(g, τ)⁻¹)`. -/
theorem siegelTransform_sub_conj {g : Matrix (I ⊕ I) (I ⊕ I) ℝ} (hg : g ∈ symplecticGroup I ℝ)
    {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    g.siegelTransform τ - (g.siegelTransform τ).map (starRingEnd ℂ) = (2 * Complex.I) •
      (((g.siegelDenom τ)ᴴ)⁻¹ * (τ.map Complex.im).map Complex.ofReal * (g.siegelDenom τ)⁻¹) := by
  have hdet := isUnit_det_siegelDenom hg hτ
  have hdet_h : IsUnit (g.siegelDenom τ)ᴴ.det := by
    rw [det_conjTranspose]; exact (starRingEnd ℂ).isUnit_map hdet
  have hconj : (g.siegelTransform τ).map (starRingEnd ℂ) =
      ((g.siegelDenom τ)ᴴ)⁻¹ * (g.siegelNumer τ)ᴴ := by
    calc (g.siegelTransform τ).map (starRingEnd ℂ)
        = (g.siegelTransform τ)ᴴ := by rw [conjTranspose, (isSymm_siegelTransform hg hτ).eq]; rfl
      _ = ((g.siegelDenom τ)ᴴ)⁻¹ * (g.siegelNumer τ)ᴴ := by
          rw [siegelTransform_def, conjTranspose_mul, conjTranspose_nonsing_inv]
  rw [hconj, siegelTransform_def]
  calc g.siegelNumer τ * (g.siegelDenom τ)⁻¹ - ((g.siegelDenom τ)ᴴ)⁻¹ * (g.siegelNumer τ)ᴴ
      = ((g.siegelDenom τ)ᴴ)⁻¹ * ((g.siegelDenom τ)ᴴ * g.siegelNumer τ) * (g.siegelDenom τ)⁻¹ -
          ((g.siegelDenom τ)ᴴ)⁻¹ * ((g.siegelNumer τ)ᴴ * g.siegelDenom τ) *
            (g.siegelDenom τ)⁻¹ := by
        rw [nonsing_inv_mul_cancel_left _ _ hdet_h, Matrix.mul_assoc,
          mul_nonsing_inv_cancel_right _ _ hdet]
    _ = ((g.siegelDenom τ)ᴴ)⁻¹ *
          ((g.siegelDenom τ)ᴴ * g.siegelNumer τ - (g.siegelNumer τ)ᴴ * g.siegelDenom τ) *
          (g.siegelDenom τ)⁻¹ := by noncomm_ring
    _ = (2 * Complex.I) • (((g.siegelDenom τ)ᴴ)⁻¹ * (τ.map Complex.im).map Complex.ofReal *
          (g.siegelDenom τ)⁻¹) := by
        rw [siegelDenom_conjTranspose_mul_siegelNumer_sub hg hτ.isSymm, Matrix.mul_smul,
          Matrix.smul_mul]

/-- Complexified imaginary-part transformation law
`Im(g · τ)_ℂ = (J(g, τ)ᴴ)⁻¹ * Im(τ)_ℂ * J(g, τ)⁻¹`. -/
theorem map_ofReal_im_siegelTransform {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    ((g.siegelTransform τ).map Complex.im).map Complex.ofReal =
      ((g.siegelDenom τ)ᴴ)⁻¹ * (τ.map Complex.im).map Complex.ofReal * (g.siegelDenom τ)⁻¹ := by
  have h := siegelTransform_sub_conj hg hτ
  rw [matrix_sub_map_conj] at h
  exact smul_right_injective _ (by simp : (2 : ℂ) * Complex.I ≠ 0) h

/-- Positive definiteness of `Im(g · τ)` on the Siegel upper half-space. -/
theorem posDef_im_siegelTransform {g : Matrix (I ⊕ I) (I ⊕ I) ℝ} (hg : g ∈ symplecticGroup I ℝ)
    {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    ((g.siegelTransform τ).map Complex.im).PosDef := by
  have hsymm := (isSymm_siegelTransform hg hτ).map Complex.im
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ ((g.siegelTransform τ).map Complex.im *ᵥ x)
  have hdet := isUnit_det_siegelDenom hg hτ
  let xc : I → ℂ := fun i ↦ (x i : ℂ); let w : I → ℂ := (g.siegelDenom τ)⁻¹ *ᵥ xc
  have hw_ne : w ≠ 0 := fun hw0 ↦ hx <| funext fun i ↦ Complex.ofReal_injective <| by
    have hJw : g.siegelDenom τ *ᵥ w = xc := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    simpa [xc, hw0] using (congrFun hJw i).symm
  have hquad : x ⬝ᵥ ((g.siegelTransform τ).map Complex.im *ᵥ x) =
      (star w ⬝ᵥ ((τ.map Complex.im).map Complex.ofReal *ᵥ w)).re := by
    have hxc : x ⬝ᵥ ((g.siegelTransform τ).map Complex.im *ᵥ x) =
        (star xc ⬝ᵥ (((g.siegelTransform τ).map Complex.im).map Complex.ofReal *ᵥ xc)).re := by
      simp [xc, dotProduct, mulVec]
    rw [hxc, map_ofReal_im_siegelTransform hg hτ, Matrix.mul_assoc, ← conjTranspose_nonsing_inv,
      star_dotProduct_conjTranspose_mul_mulVec, ← mulVec_mulVec]
  rw [hquad]; exact posDef_re_star_dotProduct_pos hτ.posDef_im hw_ne

/-- Preservation of the Siegel upper half-space under `g.siegelTransform`. -/
theorem isSiegelUpperHalf_siegelTransform {g : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg : g ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (g.siegelTransform τ).IsSiegelUpperHalf :=
  isSiegelUpperHalf_iff.mpr ⟨isSymm_siegelTransform hg hτ, posDef_im_siegelTransform hg hτ⟩

/-- Matrix-level `1`-cocycle identity `J(g₁ * g₂, τ) = J(g₁, g₂ · τ) * J(g₂, τ)` on Siegel space. -/
theorem siegelDenom_mul (g₁ : Matrix (I ⊕ I) (I ⊕ I) ℝ) {g₂ : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg₂ : g₂ ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (g₁ * g₂).siegelDenom τ = g₁.siegelDenom (g₂.siegelTransform τ) * g₂.siegelDenom τ := by
  have hJ₂ := isUnit_det_siegelDenom hg₂ hτ
  rw [siegelDenom_mul_eq, siegelDenom_def g₁, add_mul, Matrix.mul_assoc, siegelTransform_def,
    Matrix.mul_assoc, nonsing_inv_mul _ hJ₂, Matrix.mul_one]

/-- Matrix-level composition law `(g₁ * g₂) · τ = g₁ · (g₂ · τ)` on Siegel space. -/
theorem siegelTransform_mul (g₁ : Matrix (I ⊕ I) (I ⊕ I) ℝ) {g₂ : Matrix (I ⊕ I) (I ⊕ I) ℝ}
    (hg₂ : g₂ ∈ symplecticGroup I ℝ) {τ : Matrix I I ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (g₁ * g₂).siegelTransform τ = g₁.siegelTransform (g₂.siegelTransform τ) := by
  have hJ₂ := isUnit_det_siegelDenom hg₂ hτ
  have hN : (g₁ * g₂).siegelNumer τ = g₁.siegelNumer (g₂.siegelTransform τ) * g₂.siegelDenom τ := by
    rw [siegelNumer_mul_eq, siegelNumer_def g₁, add_mul, Matrix.mul_assoc, siegelTransform_def,
      Matrix.mul_assoc, nonsing_inv_mul _ hJ₂, Matrix.mul_one]
  rw [siegelTransform_def, hN, siegelDenom_mul g₁ hg₂ hτ, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_right _ _ hJ₂, ← siegelTransform_def]

end SiegelTransform

end Matrix

namespace Matrix

/-! ### 4. Positive-Definite Square Root, Group Action, Transitivity, and `U_I(ℂ)` Stabilizer -/

namespace PosDef

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma unitary_mul_diagonal_mul_star_mul {U : Matrix I I ℝ} (hU : star U * U = 1)
    (f g : I → ℝ) : U * diagonal f * star U * (U * diagonal g * star U) =
      U * diagonal (fun i ↦ f i * g i) * star U := by
  calc U * diagonal f * star U * (U * diagonal g * star U)
      = U * (diagonal f * ((star U * U) * diagonal g)) * star U := by noncomm_ring
    _ = U * diagonal (fun i ↦ f i * g i) * star U := by
        rw [hU, Matrix.one_mul, diagonal_mul_diagonal]

/-- Symmetric invertible square root `Y^{1/2} ∈ GL I ℝ` of a real positive definite matrix `Y`. -/
noncomputable def sqrtGL {Y : Matrix I I ℝ} (hY : Y.PosDef) : GL I ℝ :=
  let U : Matrix I I ℝ := (IsHermitian.eigenvectorUnitary hY.1 : Matrix I I ℝ)
  let d : I → ℝ := fun i ↦ Real.sqrt (IsHermitian.eigenvalues hY.1 i)
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self (IsHermitian.eigenvectorUnitary hY.1)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self (IsHermitian.eigenvectorUnitary hY.1)
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hY.eigenvalues_pos i)).ne'
  ⟨U * diagonal d * star U, U * diagonal (fun i ↦ (d i)⁻¹) * star U, by
    rw [unitary_mul_diagonal_mul_star_mul hU_star]
    have hdiag : diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij; · simp [mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul], by
    rw [unitary_mul_diagonal_mul_star_mul hU_star]
    have hdiag : diagonal (fun i ↦ (d i)⁻¹ * d i) = 1 := by
      ext i j; rcases eq_or_ne i j with rfl | hij; · simp [inv_mul_cancel₀ (hd_ne i)]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul]⟩

/-- Spectral formula for the underlying matrix of `Matrix.PosDef.sqrtGL`. -/
theorem sqrtGL_def {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (hY.sqrtGL : Matrix I I ℝ) = (IsHermitian.eigenvectorUnitary hY.1 : Matrix I I ℝ) *
      diagonal (fun i ↦ Real.sqrt (IsHermitian.eigenvalues hY.1 i)) *
      star (IsHermitian.eigenvectorUnitary hY.1 : Matrix I I ℝ) := (rfl)

/-- Symmetry of the positive-definite square root `hY.sqrtGL`. -/
theorem isSymm_sqrtGL {Y : Matrix I I ℝ} (hY : Y.PosDef) : (hY.sqrtGL : Matrix I I ℝ).IsSymm := by
  rw [IsSymm, sqrtGL_def, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The positive-definite square root `hY.sqrtGL` satisfies `R * R = Y`. -/
@[simp] theorem sqrtGL_mul_self {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (hY.sqrtGL : Matrix I I ℝ) * (hY.sqrtGL : Matrix I I ℝ) = Y := by
  have hU_star : star (IsHermitian.eigenvectorUnitary hY.1 : Matrix I I ℝ) *
      (IsHermitian.eigenvectorUnitary hY.1 : Matrix I I ℝ) = 1 :=
    Unitary.coe_star_mul_self (IsHermitian.eigenvectorUnitary hY.1)
  rw [sqrtGL_def, unitary_mul_diagonal_mul_star_mul hU_star]
  have hd_sq : diagonal (fun i ↦ Real.sqrt (IsHermitian.eigenvalues hY.1 i) *
        Real.sqrt (IsHermitian.eigenvalues hY.1 i)) =
      diagonal (RCLike.ofReal ∘ IsHermitian.eigenvalues hY.1) := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [Real.mul_self_sqrt (hY.eigenvalues_pos i).le]
    · simp [hij]
  rw [hd_sq]; exact (IsHermitian.spectral_theorem hY.1).symm

/-- The square root `hY.sqrtGL` satisfies `R * Rᵀ = Y`. -/
@[simp] theorem sqrtGL_mul_transpose {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (hY.sqrtGL : Matrix I I ℝ) * (hY.sqrtGL : Matrix I I ℝ)ᵀ = Y := by
  rw [hY.isSymm_sqrtGL.eq, hY.sqrtGL_mul_self]

end PosDef

namespace SiegelUpperHalfSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Bundled Siegel fractional linear transform `g • τ` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable def siegelAct (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    SiegelUpperHalfSpace I :=
  ofIsSiegelUpperHalf (isSiegelUpperHalf_siegelTransform
    (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property) τ.isSiegelUpperHalf)

/-- Definitional unfolding of `Matrix.SiegelUpperHalfSpace.siegelAct`. -/
theorem siegelAct_def (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    siegelAct g τ = ofIsSiegelUpperHalf (isSiegelUpperHalf_siegelTransform
      (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property) τ.isSiegelUpperHalf) := (rfl)

/-- Scalar action of `TauCeti.GLSymplectic I ℝ` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable instance instSMul : SMul (TauCeti.GLSymplectic I ℝ) (SiegelUpperHalfSpace I) where
  smul := siegelAct

/-- Underlying complex matrix of `g • τ` is given by `Matrix.siegelTransform`. -/
@[simp, grind =] theorem val_smul (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    (g • τ).val = ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelTransform τ.val :=
  val_ofIsSiegelUpperHalf _

/-- Explicit fractional linear formula `(g • τ).val = (A_ℂ τ + B_ℂ)(C_ℂ τ + D_ℂ)⁻¹`. -/
theorem val_smul_eq_mul_inv (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    (g • τ).val = ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelNumer τ.val *
      (((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelDenom τ.val)⁻¹ := by
  rw [val_smul, siegelTransform_def]

/-- Left group action of `TauCeti.GLSymplectic I ℝ` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable instance instMulAction :
    MulAction (TauCeti.GLSymplectic I ℝ) (SiegelUpperHalfSpace I) where
  one_smul τ := by ext1; rw [val_smul, Subgroup.coe_one, Units.val_one, siegelTransform_one]
  mul_smul g₁ g₂ τ := by
    ext1; simp only [val_smul, Subgroup.coe_mul, Units.val_mul]
    exact siegelTransform_mul _ (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g₂.property)
      τ.isSiegelUpperHalf

/-- Bundled `GL I ℂ`-valued Siegel factor of automorphy `J(g, τ) = C_ℂ τ + D_ℂ`. -/
noncomputable def automorphyFactor (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    GL I ℂ :=
  let M := ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelDenom τ.val
  have hdet := isUnit_det_siegelDenom
    (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property) τ.isSiegelUpperHalf
  ⟨M, M⁻¹, mul_nonsing_inv M hdet, nonsing_inv_mul M hdet⟩

/-- Underlying complex matrix of `automorphyFactor g τ` is `siegelDenom` at `τ.val`. -/
@[simp, grind =] theorem coe_automorphyFactor (g : TauCeti.GLSymplectic I ℝ)
    (τ : SiegelUpperHalfSpace I) : (automorphyFactor g τ : Matrix I I ℂ) =
      ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelDenom τ.val := (rfl)

/-- Identity normalization `J(1, τ) = 1` of the bundled Siegel factor of automorphy. -/
@[simp] theorem automorphyFactor_one (τ : SiegelUpperHalfSpace I) : automorphyFactor 1 τ = 1 := by
  ext1; rw [coe_automorphyFactor, Subgroup.coe_one, Units.val_one, siegelDenom_one, Units.val_one]

/-- The `1`-cocycle law `J(g₁ * g₂, τ) = J(g₁, g₂ • τ) * J(g₂, τ)` in `GL I ℂ`. -/
theorem automorphyFactor_mul (g₁ g₂ : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    automorphyFactor (g₁ * g₂) τ = automorphyFactor g₁ (g₂ • τ) * automorphyFactor g₂ τ := by
  apply Units.ext; simp only [coe_automorphyFactor, val_smul, Subgroup.coe_mul, Units.val_mul]
  exact siegelDenom_mul _ (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g₂.property)
    τ.isSiegelUpperHalf

/-- Conjugate-difference transformation formula for `(g • τ).val`. -/
theorem val_smul_sub_conj (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    (g • τ).val - (g • τ).val.map (starRingEnd ℂ) =
      (2 * Complex.I) • (((automorphyFactor g τ : Matrix I I ℂ)ᴴ)⁻¹ * τ.im.map Complex.ofReal *
        (automorphyFactor g τ : Matrix I I ℂ)⁻¹) := by
  rw [val_smul, coe_automorphyFactor, τ.im_def]
  exact siegelTransform_sub_conj (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property)
    τ.isSiegelUpperHalf

/-- Complexified imaginary-part transformation formula for `(g • τ).im`. -/
theorem map_ofReal_im_smul (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    (g • τ).im.map Complex.ofReal = ((automorphyFactor g τ : Matrix I I ℂ)ᴴ)⁻¹ *
      τ.im.map Complex.ofReal * (automorphyFactor g τ : Matrix I I ℂ)⁻¹ := by
  rw [im_def, val_smul, coe_automorphyFactor, τ.im_def]
  exact map_ofReal_im_siegelTransform
      (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property)
    τ.isSiegelUpperHalf

/-- Real imaginary-part transformation formula for `(g • τ).im`. -/
theorem im_smul (g : TauCeti.GLSymplectic I ℝ) (τ : SiegelUpperHalfSpace I) :
    (g • τ).im = (((automorphyFactor g τ : Matrix I I ℂ)ᴴ)⁻¹ * τ.im.map Complex.ofReal *
      (automorphyFactor g τ : Matrix I I ℂ)⁻¹).map Complex.re := by
  rw [← map_ofReal_im_smul g τ]; ext; simp

/-- Upper Siegel unipotent elements `upperUnipotent S hS` act by translation `τ ↦ τ + S`. -/
@[simp] theorem upperUnipotent_smul (S : Matrix I I ℝ) (hS : S.IsSymm)
    (τ : SiegelUpperHalfSpace I) :
    TauCeti.GLSymplectic.upperUnipotent S hS • τ = τ.vaddSymm S hS := by
  ext1; rw [val_smul, TauCeti.GLSymplectic.coe_upperUnipotent, siegelTransform_def,
    siegelNumer_fromBlocks, siegelDenom_fromBlocks, map_ofReal_zero, map_ofReal_one, Matrix.one_mul,
    Matrix.zero_mul, zero_add, inv_one, Matrix.mul_one, val_vaddSymm]

/-- Upper Siegel unipotent elements have trivial factor of automorphy `1`. -/
@[simp] theorem automorphyFactor_upperUnipotent (S : Matrix I I ℝ) (hS : S.IsSymm)
    (τ : SiegelUpperHalfSpace I) :
    automorphyFactor (TauCeti.GLSymplectic.upperUnipotent S hS) τ = 1 := by
  apply Units.ext; rw [coe_automorphyFactor, TauCeti.GLSymplectic.coe_upperUnipotent,
    siegelDenom_fromBlocks, map_ofReal_zero, map_ofReal_one, Matrix.zero_mul, zero_add,
    Units.val_one]

/-- Siegel Levi elements `leviHom A` have automorphy factor `((A⁻¹ : GL I ℝ) : Matrix _ _ ℝ)ᵀ`. -/
theorem coe_automorphyFactor_leviHom (A : GL I ℝ) (τ : SiegelUpperHalfSpace I) :
    (automorphyFactor (TauCeti.GLSymplectic.leviHom A) τ : Matrix I I ℂ) =
      (((A⁻¹ : GL I ℝ) : Matrix I I ℝ)ᵀ).map Complex.ofReal := by
  rw [coe_automorphyFactor, TauCeti.GLSymplectic.coe_leviHom, siegelDenom_fromBlocks,
    map_ofReal_zero, Matrix.zero_mul, zero_add]

/-- Siegel Levi elements `leviHom A` act by real congruence `τ ↦ A τ Aᵀ`. -/
@[simp] theorem leviHom_smul (A : GL I ℝ) (τ : SiegelUpperHalfSpace I) :
    TauCeti.GLSymplectic.leviHom A • τ = τ.conjGL A := by
  ext1
  have hinv : ((((A⁻¹ : GL I ℝ) : Matrix I I ℝ)ᵀ).map Complex.ofReal)⁻¹ =
      (A : Matrix I I ℝ)ᵀ.map Complex.ofReal := inv_eq_right_inv <| by
    rw [← map_ofReal_mul, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, map_ofReal_one]
  rw [val_smul, TauCeti.GLSymplectic.coe_leviHom, siegelTransform_def, siegelNumer_fromBlocks,
    siegelDenom_fromBlocks, map_ofReal_zero, add_zero, Matrix.zero_mul, zero_add, hinv, val_conjGL]

/-- The standard symplectic element `symJ I ℝ` has factor of automorphy `τ`. -/
theorem coe_automorphyFactor_symJ (τ : SiegelUpperHalfSpace I) :
    (automorphyFactor (TauCeti.GLSymplectic.symJ I ℝ) τ : Matrix I I ℂ) = τ.val := by
  rw [coe_automorphyFactor, TauCeti.GLSymplectic.coe_symJ, J, siegelDenom_fromBlocks,
    map_ofReal_one, map_ofReal_zero, Matrix.one_mul, add_zero]

/-- The standard symplectic element `symJ I ℝ` acts by Weyl inversion `τ ↦ -τ⁻¹`. -/
@[simp] theorem symJ_smul (τ : SiegelUpperHalfSpace I) :
    TauCeti.GLSymplectic.symJ I ℝ • τ = τ.weylInv := by
  ext1
  have hneg : (-1 : Matrix I I ℝ).map Complex.ofReal = (-1 : Matrix I I ℂ) := by
    ext i j; rcases eq_or_ne i j with rfl | hij; · simp
    · simp [hij]
  rw [val_smul, TauCeti.GLSymplectic.coe_symJ, J, siegelTransform_def, siegelNumer_fromBlocks,
    siegelDenom_fromBlocks, map_ofReal_zero, map_ofReal_one, hneg, Matrix.zero_mul, zero_add,
    Matrix.one_mul, add_zero, Matrix.neg_mul, Matrix.one_mul, val_weylInv]

/-- Symplectic element `upperUnipotent Re(τ) * leviHom (Im(τ)^{1/2})` sending `imagOne` to `τ`. -/
noncomputable def transitivityElem (τ : SiegelUpperHalfSpace I) : TauCeti.GLSymplectic I ℝ :=
  TauCeti.GLSymplectic.upperUnipotent τ.re τ.isSymm_re *
    TauCeti.GLSymplectic.leviHom τ.posDef_im.sqrtGL

/-- Definitional unfolding of `Matrix.SiegelUpperHalfSpace.transitivityElem`. -/
theorem transitivityElem_def (τ : SiegelUpperHalfSpace I) :
    transitivityElem τ = TauCeti.GLSymplectic.upperUnipotent τ.re τ.isSymm_re *
      TauCeti.GLSymplectic.leviHom τ.posDef_im.sqrtGL := (rfl)

/-- Acting on `imagOne = Complex.I • 1` by `transitivityElem τ` yields `τ`. -/
@[simp] theorem transitivityElem_smul_imagOne (τ : SiegelUpperHalfSpace I) :
    transitivityElem τ • imagOne = τ := by
  rw [transitivityElem_def, mul_smul, leviHom_smul, upperUnipotent_smul]; ext1
  rw [val_vaddSymm, val_conjGL, val_imagOne, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← map_ofReal_mul, τ.posDef_im.sqrtGL_mul_transpose]
  ext i j; simp [add_comm, mul_comm Complex.I]

/-- Every point `τ` lies in the `Sp_{2I}(ℝ)`-orbit of `imagOne`. -/
theorem exists_smul_imagOne_eq (τ : SiegelUpperHalfSpace I) :
    ∃ g : TauCeti.GLSymplectic I ℝ, g • imagOne = τ :=
  ⟨transitivityElem τ, transitivityElem_smul_imagOne τ⟩

/-- Transitivity of the `TauCeti.GLSymplectic I ℝ` action on `Matrix.SiegelUpperHalfSpace I`. -/
instance instIsPretransitive :
    MulAction.IsPretransitive (TauCeti.GLSymplectic I ℝ) (SiegelUpperHalfSpace I) where
  exists_smul_eq τ₁ τ₂ := ⟨transitivityElem τ₂ * (transitivityElem τ₁)⁻¹, by
    rw [mul_smul, inv_smul_eq_iff.mpr (transitivityElem_smul_imagOne τ₁).symm,
      transitivityElem_smul_imagOne]⟩

private lemma commute_J_iff_blocks {M : Matrix (I ⊕ I) (I ⊕ I) ℝ} :
    Commute (J I ℝ) M ↔ M.toBlocks₁₁ = M.toBlocks₂₂ ∧ M.toBlocks₁₂ = -M.toBlocks₂₁ := by
  conv_lhs => rw [Commute, SemiconjBy, ← M.fromBlocks_toBlocks]
  rw [J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_neg,
    Matrix.mul_one, zero_add, add_zero]
  exact ⟨fun ⟨h1, _, h3, _⟩ ↦ ⟨h3, h1.symm⟩, fun ⟨hAD, hBC⟩ ↦ ⟨hBC.symm, by rw [hAD], hAD, hBC⟩⟩

/-- Block characterization of the stabilizer of `imagOne`: `A = D` and `B = -C`. -/
theorem smul_imagOne_eq_imagOne_iff_blocks (g : TauCeti.GLSymplectic I ℝ) :
    g • (imagOne : SiegelUpperHalfSpace I) = imagOne ↔
      ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₁₁ =
          ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₂₂ ∧
        ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₁₂ =
          -((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₂₁ := by
  let M : Matrix (I ⊕ I) (I ⊕ I) ℝ := (g : GL (I ⊕ I) ℝ)
  have hdet := isUnit_det_siegelDenom
    (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property) IsSiegelUpperHalf.I_smul_one
  rw [← coe_inj, val_smul, val_imagOne, siegelTransform_def]
  have hcancel : M.siegelNumer (Complex.I • 1) * (M.siegelDenom (Complex.I • 1))⁻¹ = Complex.I • 1 ↔
      M.siegelNumer (Complex.I • 1) = (Complex.I • 1) * M.siegelDenom (Complex.I • 1) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]⟩
    have h' := congrArg (· * M.siegelDenom (Complex.I • 1)) h
    rwa [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one] at h'
  rw [hcancel, siegelNumer_def, siegelDenom_def, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul]
  refine ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, fun ⟨hAD, hBC⟩ ↦ ?_⟩
  · simpa using congrArg Complex.im (congrFun (congrFun h i) j)
  · simpa using congrArg Complex.re (congrFun (congrFun h i) j)
  · ext i j; apply Complex.ext
    · simpa using congrFun (congrFun hBC i) j
    · simpa using congrFun (congrFun hAD i) j

/-- Orthogonality characterization of the stabilizer of `imagOne`: `gᵀ * g = 1`. -/
theorem smul_imagOne_eq_imagOne_iff_transpose_mul_self (g : TauCeti.GLSymplectic I ℝ) :
    g • (imagOne : SiegelUpperHalfSpace I) = imagOne ↔
      ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ)ᵀ *
        ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ) = 1 := by
  have hM := TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.property
  rw [smul_imagOne_eq_imagOne_iff_blocks, ← commute_J_iff_blocks, ← mem_orthogonalGroup_iff']
  exact ⟨fun hcomm ↦ (SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute hcomm).mp hM,
    SymplecticGroup.commute_J_of_mem_orthogonalGroup hM⟩

private noncomputable def blocksToComplex (M : Matrix (I ⊕ I) (I ⊕ I) ℝ) : Matrix I I ℂ :=
  M.toBlocks₁₁.map Complex.ofReal + Complex.I • M.toBlocks₂₁.map Complex.ofReal

private lemma realify_blocksToComplex_of_mem_stabilizer {g : TauCeti.GLSymplectic I ℝ}
    (hg : g ∈ MulAction.stabilizer (TauCeti.GLSymplectic I ℝ) (imagOne : SiegelUpperHalfSpace I)) :
    (blocksToComplex ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ)).realify =
      ((g : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
  obtain ⟨hAD, hBC⟩ :=
    (smul_imagOne_eq_imagOne_iff_blocks g).mp (MulAction.mem_stabilizer_iff.mp hg)
  ext p q; rcases p with i | i <;> rcases q with j | j
  · simp [blocksToComplex, toBlocks₁₁]
  · simpa [blocksToComplex, toBlocks₁₂, toBlocks₂₁] using congrFun (congrFun hBC.symm i) j
  · simp [blocksToComplex, toBlocks₂₁]
  · simpa [blocksToComplex, toBlocks₁₁, toBlocks₂₂] using congrFun (congrFun hAD i) j

variable (I) in
/-- Canonical group isomorphism identifying the stabilizer of `imagOne = Complex.I • 1` in
`TauCeti.GLSymplectic I ℝ` with `Matrix.unitaryGroup I ℂ` via `g ↦ A + i C`. -/
noncomputable def stabilizerImagOneMulEquivUnitary :
    MulAction.stabilizer (TauCeti.GLSymplectic I ℝ) (imagOne : SiegelUpperHalfSpace I) ≃*
      unitaryGroup I ℂ where
  toFun g := ⟨blocksToComplex ((g.val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ), by
    rw [← realify_mem_symplecticGroup_iff, realify_blocksToComplex_of_mem_stabilizer g.property]
    exact TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp g.val.property⟩
  invFun U := ⟨⟨GeneralLinearGroup.realify I ℂ (Unitary.toUnits U), by
      rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, GeneralLinearGroup.coe_realify,
        Unitary.val_toUnits_apply, realify_mem_symplecticGroup_iff]; exact U.property⟩, by
    rw [MulAction.mem_stabilizer_iff, smul_imagOne_eq_imagOne_iff_blocks]
    exact ⟨Matrix.ext fun i j ↦ by simp [GeneralLinearGroup.coe_realify, toBlocks₁₁, toBlocks₂₂],
      Matrix.ext fun i j ↦ by simp [GeneralLinearGroup.coe_realify, toBlocks₁₂, toBlocks₂₁]⟩⟩
  left_inv g := Subtype.ext <| Subtype.ext <| Units.ext <| by
    simpa only [GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply] using
      realify_blocksToComplex_of_mem_stabilizer g.property
  right_inv U := Subtype.ext <| realify_injective <| by
    ext p q; rcases p with i | i <;> rcases q with j | j <;>
      simp [blocksToComplex, GeneralLinearGroup.coe_realify, toBlocks₁₁, toBlocks₂₁]
  map_mul' g₁ g₂ := Subtype.ext <| realify_injective <| by
    change (blocksToComplex (((g₁ * g₂).val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ)).realify =
      (blocksToComplex ((g₁.val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ) *
        blocksToComplex ((g₂.val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ)).realify
    rw [realify_mul, realify_blocksToComplex_of_mem_stabilizer (g₁ * g₂).property,
      realify_blocksToComplex_of_mem_stabilizer g₁.property,
      realify_blocksToComplex_of_mem_stabilizer g₂.property]; rfl

/-- Underlying complex matrix of `stabilizerImagOneMulEquivUnitary I g` is `A_ℂ + i C_ℂ`. -/
@[simp, grind =] theorem coe_stabilizerImagOneMulEquivUnitary_apply
    (g : MulAction.stabilizer (TauCeti.GLSymplectic I ℝ) (imagOne : SiegelUpperHalfSpace I)) :
    ((stabilizerImagOneMulEquivUnitary I g : unitaryGroup I ℂ) : Matrix I I ℂ) =
      ((g.val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₁₁.map Complex.ofReal +
        Complex.I •
          ((g.val : GL (I ⊕ I) ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ).toBlocks₂₁.map Complex.ofReal := (rfl)

/-- Underlying `GL (I ⊕ I) ℝ` matrix of `(stabilizerImagOneMulEquivUnitary I).symm U` is the
realification of `U`. -/
@[simp, grind =] theorem coe_stabilizerImagOneMulEquivUnitary_symm_apply (U : unitaryGroup I ℂ) :
    ((((stabilizerImagOneMulEquivUnitary I).symm U :
        MulAction.stabilizer (TauCeti.GLSymplectic I ℝ) (imagOne : SiegelUpperHalfSpace I)) :
      TauCeti.GLSymplectic I ℝ) : GL (I ⊕ I) ℝ) =
      GeneralLinearGroup.realify I ℂ (Unitary.toUnits U) := (rfl)

/-- Arithmetic scalar action of `TauCeti.GLSymplectic I ℤ` on `Matrix.SiegelUpperHalfSpace I`. -/
noncomputable instance instSMulInt : SMul (TauCeti.GLSymplectic I ℤ) (SiegelUpperHalfSpace I) where
  smul γ τ := TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ • τ

/-- Definitional unfolding of the `TauCeti.GLSymplectic I ℤ` action via `ℤ →+* ℝ`. -/
theorem int_smul_def (γ : TauCeti.GLSymplectic I ℤ) (τ : SiegelUpperHalfSpace I) :
    γ • τ = TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ • τ := (rfl)

/-- Arithmetic left group action of `TauCeti.GLSymplectic I ℤ` on Siegel space. -/
noncomputable instance instMulActionInt :
    MulAction (TauCeti.GLSymplectic I ℤ) (SiegelUpperHalfSpace I) where
  one_smul τ := by rw [int_smul_def, map_one, one_smul]
  mul_smul γ₁ γ₂ τ := by rw [int_smul_def, map_mul, mul_smul, ← int_smul_def, ← int_smul_def]

/-- Weyl inversion fixes the basepoint `imagOne = Complex.I • 1`. -/
@[simp] theorem weylInv_imagOne : (imagOne : SiegelUpperHalfSpace I).weylInv = imagOne := by
  ext1; rw [val_weylInv, val_imagOne]
  have hinv : (Complex.I • (1 : Matrix I I ℂ))⁻¹ = -(Complex.I • (1 : Matrix I I ℂ)) :=
    inv_eq_right_inv <| by
      rw [Matrix.mul_neg, smul_mul_smul, Matrix.one_mul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [hinv, neg_neg]

end SiegelUpperHalfSpace

end Matrix

/-! ### 5. Integral Symplectic Isometries, Period-Domain Equivariance, and Finite Stabilizers -/

namespace TauCeti.Hodge.StandardWeightOne

open IsBaseChange Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

variable (I) in
private noncomputable def glIntEquivAutLattice :
    GL (I ⊕ I) ℤ ≃* (Lattice I ≃ₗ[ℤ] Lattice I) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ _)

private lemma mem_isometryGroup_riemannForm_iff_glSymplectic (γ : GL (I ⊕ I) ℤ) :
    glIntEquivAutLattice I γ ∈ LinearMap.isometryGroup (riemannForm I) ↔
      γ ∈ GLSymplectic I ℤ := by
  rw [LinearMap.mem_isometryGroup_iff, GLSymplectic.mem_iff']
  have hcomp : (∀ x y : Lattice I,
      riemannForm I (glIntEquivAutLattice I γ x) (glIntEquivAutLattice I γ y) =
        riemannForm I x y) ↔ (riemannForm I).comp (Matrix.mulVecLin (γ : Matrix (I ⊕ I) (I ⊕ I) ℤ))
          (Matrix.mulVecLin (γ : Matrix (I ⊕ I) (I ⊕ I) ℤ)) = riemannForm I :=
    ⟨fun h ↦ LinearMap.BilinForm.ext fun x y ↦ h x y,
      fun h x y ↦ DFunLike.congr_fun (DFunLike.congr_fun h x) y⟩
  rw [hcomp, riemannForm_def, Matrix.toBilin'_comp, Matrix.toBilin'.injective.eq_iff]

variable (I) in
/-- Canonical isomorphism `Sp_{2I}(ℤ) ≃* Aut(ℤ^{I ⊕ I}, Q_I)` via `v ↦ γ *ᵥ v`. -/
noncomputable def spIntEquivIsometryGroup :
    GLSymplectic I ℤ ≃* LinearMap.isometryGroup (riemannForm I) where
  toFun γ := ⟨glIntEquivAutLattice I γ.val,
    (mem_isometryGroup_riemannForm_iff_glSymplectic γ.val).mpr γ.property⟩
  invFun e := ⟨(glIntEquivAutLattice I).symm e.val, by
    rw [← mem_isometryGroup_riemannForm_iff_glSymplectic, MulEquiv.apply_symm_apply]
    exact e.property⟩
  left_inv γ := Subtype.ext ((glIntEquivAutLattice I).symm_apply_apply γ.val)
  right_inv e := Subtype.ext ((glIntEquivAutLattice I).apply_symm_apply e.val)
  map_mul' γ₁ γ₂ := Subtype.ext (map_mul (glIntEquivAutLattice I) γ₁.val γ₂.val)

/-- Definitional unfolding of `spIntEquivIsometryGroup I γ` as a `ℤ`-linear equivalence. -/
theorem spIntEquivIsometryGroup_def (γ : GLSymplectic I ℤ) :
    (spIntEquivIsometryGroup I γ : Lattice I ≃ₗ[ℤ] Lattice I) =
      (Matrix.GeneralLinearGroup.toLin.trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Lattice I))) γ.val := (rfl)

/-- Evaluation of `spIntEquivIsometryGroup I γ` on a lattice vector `x` by left matrix
multiplication. -/
@[simp, grind =] theorem spIntEquivIsometryGroup_apply (γ : GLSymplectic I ℤ) (x : Lattice I) :
    (spIntEquivIsometryGroup I γ : Lattice I ≃ₗ[ℤ] Lattice I) x =
      ((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) *ᵥ x := (rfl)

/-- Underlying `ℤ`-linear map of `spIntEquivIsometryGroup I γ` as `Matrix.toLin'`. -/
theorem coe_spIntEquivIsometryGroup_toLinearMap (γ : GLSymplectic I ℤ) :
    ((spIntEquivIsometryGroup I γ : Lattice I ≃ₗ[ℤ] Lattice I) : Lattice I →ₗ[ℤ] Lattice I) =
      Matrix.toLin' ((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) := (rfl)

/-- Underlying matrix of `(spIntEquivIsometryGroup I).symm e` is `LinearMap.toMatrix' e`. -/
@[simp, grind =] theorem coe_spIntEquivIsometryGroup_symm_apply
    (e : LinearMap.isometryGroup (riemannForm I)) :
    ((((spIntEquivIsometryGroup I).symm e : GLSymplectic I ℤ) : GL (I ⊕ I) ℤ) :
      Matrix (I ⊕ I) (I ⊕ I) ℤ) = LinearMap.toMatrix' (e : Lattice I →ₗ[ℤ] Lattice I) := (rfl)

private lemma integralMapToComplex_toLin'_intMatrix (M : Matrix (I ⊕ I) (I ⊕ I) ℤ) :
    integralMapToComplex (isBaseChange_latticeToComplex I) (latticeToComplex I) (toLin' M) =
      toLin' (M.map (Int.castRingHom ℂ)) := by
  refine (isBaseChange_latticeToComplex I).algHom_ext _ _ fun x ↦ ?_
  rw [integralMapToComplex_apply_ι]
  change latticeToComplex I ((toLin' M) x) =
    (toLin' (M.map (Int.castRingHom ℂ))) (latticeToComplex I x)
  have h1 : toLin' M = Matrix.mulVecLin M := rfl
  have h2 : toLin' (M.map (Int.castRingHom ℂ)) = Matrix.mulVecLin (M.map (Int.castRingHom ℂ)) :=
    rfl
  rw [h1, h2, mulVecLin_apply, mulVecLin_apply]
  have hx : latticeToComplex I x = (Int.castRingHom ℂ) ∘ x := by ext; simp
  rw [hx]; ext k
  simpa only [latticeToComplex_apply, Int.coe_castRingHom] using
    RingHom.map_mulVec (Int.castRingHom ℂ) M x k

private lemma map_int_mulVec_siegelGraphMap (γ : GLSymplectic I ℤ) (τ : Matrix I I ℂ) (v : I → ℂ) :
    (((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ).map (Int.castRingHom ℂ)) *ᵥ
        siegelGraphMap τ v =
      Sum.elim (((GLSymplectic.map I (Int.castRingHom ℝ) γ : GL (I ⊕ I) ℝ) :
          Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelNumer τ *ᵥ v)
        (((GLSymplectic.map I (Int.castRingHom ℝ) γ : GL (I ⊕ I) ℝ) :
          Matrix (I ⊕ I) (I ⊕ I) ℝ).siegelDenom τ *ᵥ v) := by
  let Mℝ : Matrix (I ⊕ I) (I ⊕ I) ℝ := (GLSymplectic.map I (Int.castRingHom ℝ) γ : GL (I ⊕ I) ℝ)
  have hMℂ : (((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ).map (Int.castRingHom ℂ)) =
      fromBlocks (Mℝ.toBlocks₁₁.map Complex.ofReal) (Mℝ.toBlocks₁₂.map Complex.ofReal)
        (Mℝ.toBlocks₂₁.map Complex.ofReal) (Mℝ.toBlocks₂₂.map Complex.ofReal) := by
    ext p q; rcases p with i | i <;> rcases q with j | j <;>
      simp [Mℝ, GLSymplectic.coe_map, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  rw [hMℂ, siegelGraphMap_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    siegelNumer_def, siegelDenom_def, add_mulVec, add_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- **Period-domain equivariance of `siegelPeriodEquiv`**: for every `γ : TauCeti.GLSymplectic I ℤ`
and `τ : Matrix.SiegelUpperHalfSpace I`, `siegelPeriodEquiv I` intertwines the fractional linear
action of `γ` (via `ℤ →+* ℝ`) with the arithmetic action of `spIntEquivIsometryGroup I γ`. -/
theorem siegelPeriodEquiv_map_intCast_smul (γ : GLSymplectic I ℤ) (τ : SiegelUpperHalfSpace I) :
    siegelPeriodEquiv I (GLSymplectic.map I (Int.castRingHom ℝ) γ • τ) =
      spIntEquivIsometryGroup I γ • siegelPeriodEquiv I τ := by
  let γℝ : GLSymplectic I ℝ := GLSymplectic.map I (Int.castRingHom ℝ) γ
  let Mℝ : Matrix (I ⊕ I) (I ⊕ I) ℝ := (γℝ : GL (I ⊕ I) ℝ)
  have hdet :=
    isUnit_det_siegelDenom (GLSymplectic.mem_iff_mem_symplecticGroup.mp γℝ.property)
      τ.isSiegelUpperHalf
  ext1; refine HodgeStructureOn.ext (funext fun p ↦ ?_)
  rw [siegelPeriodEquiv_apply, siegelPeriodEquiv_apply, PeriodDomain.Point.smul_hs_F,
    siegelToPeriodPoint_hs, siegelToPeriodPoint_hs, siegelHodgeStructure_F, siegelHodgeStructure_F]
  rcases le_or_gt p 0 with hp0 | hp_pos
  · rw [siegelFiltration_of_nonpos _ hp0, siegelFiltration_of_nonpos _ hp0,
      ← integralEquivToComplex_def, Submodule.map_top, eq_comm, LinearEquiv.range]
  · rw [coe_spIntEquivIsometryGroup_toLinearMap]
    rcases (show 1 ≤ p by omega).eq_or_lt with rfl | hp2
    · rw [siegelFiltration_one, siegelFiltration_one, integralMapToComplex_toLin'_intMatrix]
      ext z; rw [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨w, rfl⟩
        let v : I → ℂ := (Mℝ.siegelDenom τ.val)⁻¹ *ᵥ w
        refine ⟨siegelGraphMap τ.val v, ⟨v, rfl⟩, ?_⟩
        have hmul : toLin' (((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ).map
            (Int.castRingHom ℂ)) = Matrix.mulVecLin _ := rfl
        rw [hmul, mulVecLin_apply, map_int_mulVec_siegelGraphMap]
        change Sum.elim (Mℝ.siegelNumer τ.val *ᵥ v) (Mℝ.siegelDenom τ.val *ᵥ v) =
          siegelGraphMap (γℝ • τ).val w
        have hJw : Mℝ.siegelDenom τ.val *ᵥ v = w := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
        have hNw : Mℝ.siegelNumer τ.val *ᵥ v = (γℝ • τ).val *ᵥ w := by
          rw [SiegelUpperHalfSpace.val_smul, siegelTransform_def, mulVec_mulVec]
        rw [hJw, hNw, siegelGraphMap_def]
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨Mℝ.siegelDenom τ.val *ᵥ v, ?_⟩
        have hmul : toLin' (((γ : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ).map
            (Int.castRingHom ℂ)) = Matrix.mulVecLin _ := rfl
        rw [hmul, mulVecLin_apply, map_int_mulVec_siegelGraphMap, siegelGraphMap_def,
          SiegelUpperHalfSpace.val_smul, siegelTransform_def, mulVec_mulVec, Matrix.mul_assoc,
          nonsing_inv_mul _ hdet, Matrix.mul_one]
    · rw [siegelFiltration_of_two_le _ hp2, siegelFiltration_of_two_le _ hp2, Submodule.map_bot]

/-- Period-domain equivariance of `siegelPeriodEquiv I` for the `SMul` of `GLSymplectic I ℤ`. -/
theorem siegelPeriodEquiv_smul (γ : GLSymplectic I ℤ) (τ : SiegelUpperHalfSpace I) :
    siegelPeriodEquiv I (γ • τ) = spIntEquivIsometryGroup I γ • siegelPeriodEquiv I τ :=
  siegelPeriodEquiv_map_intCast_smul γ τ

/-- Period-domain equivariance of `siegelToPeriodPoint I` for the `GLSymplectic I ℤ` action. -/
@[simp] theorem siegelToPeriodPoint_smul (γ : GLSymplectic I ℤ) (τ : SiegelUpperHalfSpace I) :
    siegelToPeriodPoint I (γ • τ) = spIntEquivIsometryGroup I γ • siegelToPeriodPoint I τ := by
  simpa only [siegelPeriodEquiv_apply] using siegelPeriodEquiv_smul γ τ

/-- Group isomorphism between the `Sp_{2I}(ℤ)` and `Aut(ℤ^{I ⊕ I}, Q_I)` stabilizers of `τ`. -/
noncomputable def stabilizerSpIntEquiv (τ : SiegelUpperHalfSpace I) :
    MulAction.stabilizer (GLSymplectic I ℤ) τ ≃*
      MulAction.stabilizer (LinearMap.isometryGroup (riemannForm I))
        (siegelPeriodEquiv I τ) where
  toFun γ := ⟨spIntEquivIsometryGroup I γ.val, by
    rw [MulAction.mem_stabilizer_iff, ← siegelPeriodEquiv_smul,
      MulAction.mem_stabilizer_iff.mp γ.property]⟩
  invFun g := ⟨(spIntEquivIsometryGroup I).symm g.val, by
    rw [MulAction.mem_stabilizer_iff, ← (siegelPeriodEquiv I).injective.eq_iff,
      siegelPeriodEquiv_smul, MulEquiv.apply_symm_apply]
    exact MulAction.mem_stabilizer_iff.mp g.property⟩
  left_inv γ := Subtype.ext ((spIntEquivIsometryGroup I).symm_apply_apply γ.val)
  right_inv g := Subtype.ext ((spIntEquivIsometryGroup I).apply_symm_apply g.val)
  map_mul' γ₁ γ₂ := Subtype.ext (map_mul (spIntEquivIsometryGroup I) γ₁.val γ₂.val)

/-- Underlying isometry of `stabilizerSpIntEquiv τ γ` is `spIntEquivIsometryGroup I γ.1`. -/
@[simp, grind =] theorem coe_stabilizerSpIntEquiv_apply (τ : SiegelUpperHalfSpace I)
    (γ : MulAction.stabilizer (GLSymplectic I ℤ) τ) :
    (stabilizerSpIntEquiv τ γ : LinearMap.isometryGroup (riemannForm I)) =
      spIntEquivIsometryGroup I γ.val := (rfl)

/-- Underlying symplectic matrix of `(stabilizerSpIntEquiv τ).symm g` is
`(spIntEquivIsometryGroup I).symm g.1`. -/
@[simp, grind =] theorem coe_stabilizerSpIntEquiv_symm_apply (τ : SiegelUpperHalfSpace I)
    (g : MulAction.stabilizer (LinearMap.isometryGroup (riemannForm I))
      (siegelPeriodEquiv I τ)) :
    ((stabilizerSpIntEquiv τ).symm g : GLSymplectic I ℤ) =
      (spIntEquivIsometryGroup I).symm g.val := (rfl)

/-- Finiteness of the `TauCeti.GLSymplectic I ℤ` stabilizer of `τ`. -/
theorem finite_stabilizer_spInt (τ : SiegelUpperHalfSpace I) :
    Finite (MulAction.stabilizer (GLSymplectic I ℤ) τ) :=
  Finite.of_equiv _ (stabilizerSpIntEquiv τ).toEquiv.symm

/-- Typeclass instance witnessing finiteness of the `Sp_{2I}(ℤ)` stabilizer of `τ`. -/
instance instFiniteStabilizerSpInt (τ : SiegelUpperHalfSpace I) :
    Finite (MulAction.stabilizer (GLSymplectic I ℤ) τ) := finite_stabilizer_spInt τ

/-- The integral standard symplectic element `symJ I ℤ` fixes `imagOne`. -/
theorem symJ_mem_stabilizer_imagOne :
    GLSymplectic.symJ I ℤ ∈ MulAction.stabilizer (GLSymplectic I ℤ)
      (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace I) := by
  rw [MulAction.mem_stabilizer_iff, SiegelUpperHalfSpace.int_smul_def]
  have hmap : GLSymplectic.map I (Int.castRingHom ℝ) (GLSymplectic.symJ I ℤ) =
      GLSymplectic.symJ I ℝ := by
    apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro a b
    rw [GLSymplectic.coe_map, Matrix.GeneralLinearGroup.map_apply, GLSymplectic.coe_symJ,
      GLSymplectic.coe_symJ]
    simpa using congrFun (congrFun (Matrix.map_J I (Int.castRingHom ℝ)) a) b
  rw [hmap, SiegelUpperHalfSpace.symJ_smul, SiegelUpperHalfSpace.weylInv_imagOne]

/-- On any nonempty finite index set `I`, the `Sp_{2I}(ℤ)`-stabilizer of `imagOne` is nontrivial. -/
scoped instance instNontrivialStabilizerImagOne [Nonempty I] :
    Nontrivial (MulAction.stabilizer (GLSymplectic I ℤ)
      (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace I)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨1, ⟨GLSymplectic.symJ I ℤ, symJ_mem_stabilizer_imagOne⟩, fun h ↦ ?_⟩
  have hij := congrArg (fun g : MulAction.stabilizer (GLSymplectic I ℤ) _ ↦
    (((g.val : GL (I ⊕ I) ℤ) : Matrix (I ⊕ I) (I ⊕ I) ℤ) (.inl i₀) (.inl i₀))) h
  simp [GLSymplectic.coe_symJ, J] at hij

/-- On any nonempty finite index set `I`, `upperUnipotent 1 isSymm_one` does not fix `imagOne`. -/
theorem upperUnipotent_one_notMem_stabilizer_imagOne [Nonempty I] :
    GLSymplectic.upperUnipotent (1 : Matrix I I ℤ) isSymm_one ∉
      MulAction.stabilizer (GLSymplectic I ℤ)
        (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace I) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  rw [MulAction.mem_stabilizer_iff, SiegelUpperHalfSpace.int_smul_def,
    GLSymplectic.map_upperUnipotent]
  have hone : (1 : Matrix I I ℤ).map (Int.castRingHom ℝ) = (1 : Matrix I I ℝ) := by
    ext i j; rcases eq_or_ne i j with rfl | hij; · simp
    · simp [hij]
  intro h
  have hval := congrArg (fun τ : SiegelUpperHalfSpace I ↦ (τ.val i₀ i₀).re) h
  rw [SiegelUpperHalfSpace.upperUnipotent_smul, SiegelUpperHalfSpace.val_vaddSymm, hone] at hval
  simp at hval

/-- Non-vacuity witness on `I = Fin 1`: the `Sp_2(ℤ)` stabilizer of `imagOne` is nontrivial. -/
theorem nontrivial_stabilizer_spInt_fin_one : Nontrivial
    (MulAction.stabilizer (GLSymplectic (Fin 1) ℤ)
      (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace (Fin 1))) := inferInstance

/-- Non-tautology witness on `I = Fin 1`: an element of `Sp_2(ℤ)` not fixing `imagOne`. -/
theorem exists_spInt_fin_one_notMem_stabilizer_imagOne : ∃ γ : GLSymplectic (Fin 1) ℤ,
    γ ∉ MulAction.stabilizer (GLSymplectic (Fin 1) ℤ)
      (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace (Fin 1)) :=
  ⟨GLSymplectic.upperUnipotent 1 isSymm_one, upperUnipotent_one_notMem_stabilizer_imagOne⟩

end TauCeti.Hodge.StandardWeightOne
