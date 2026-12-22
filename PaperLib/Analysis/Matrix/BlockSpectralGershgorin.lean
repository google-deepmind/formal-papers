module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Block Gershgorin Theorem, Block Spectral Dominance, and Ostrowski Congruence Bounds

For finite block-partitioned matrices `ofSigmaBlocks B` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) equipped with
the Euclidean `L²` operator norm (`Matrix.Norms.L2Operator`), this module develops:

1. **Spectral block lower bound** (`Matrix.blockSpectralLowerBound`): the unit-sphere minimum-gain
   quantity `inf { ‖X x‖₂ : ‖x‖₂ = 1 }`, which satisfies `X.blockSpectralLowerBound * ‖x‖ ≤
   ‖X.toEuclideanLin x‖`, equals `‖X⁻¹‖⁻¹` when `X` is invertible on a nonempty index type (and
   unconditionally on `[Nonempty κ]` with `0` for singular matrices), and evaluates to `‖c‖` on
   `c • 1`.
2. **Feingold–Varga spectral block Gershgorin theorem** (`Matrix.blockSpectralGershgorinSet`):
   every eigenvalue `lam` of `(ofSigmaBlocks B).toEuclideanLin` (and `Matrix.toLin'`, as well as
   Hermitian eigenvalues `hM.eigenvalues k`) satisfies
   `(B i i - lam • 1).blockSpectralLowerBound ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖` for some
   block index `i`, yielding inverse-norm and scalar-diagonal specializations.
3. **Block spectral diagonal dominance** (`Matrix.IsBlockSpectralDiagDominant`,
   `Matrix.IsBlockStrictSpectralDiagDominant`): strict block spectral diagonal dominance implies
   `IsUnit (ofSigmaBlocks B)`, and for Hermitian block matrices with positive-definite diagonal
   blocks on nonempty fibers it implies `(ofSigmaBlocks B).PosDef` (and weak dominance implies
   `PosSemidef`).
4. **Ostrowski congruence bounds and constant block-diagonal specialization**: for `A.PosSemidef`
   and `C : Matrix n m 𝕜`, `λ_min(A) * λ_min(Cᴴ * C) ≤ λ_min(Cᴴ * A * C)` and
   `λ_max(Cᴴ * A * C) ≤ λ_max(A) * ‖C‖ ^ 2`, together with real `dotProduct` corollaries and exact
   block-diagonal norm and minimum Gram-eigenvalue reduction for `Ψ = ⨁ i, D`.
5. **Non-vacuity and sharpness `Fin 2` witnesses**: a `4 × 4` block-partitioned positive-definite
   matrix strictly satisfying block spectral diagonal dominance while failing scalar strict row
   diagonal dominance, and a simultaneous Ostrowski congruence and threshold sharpness witness.

## Main declarations

- `Matrix.blockSpectralLowerBound`, `Matrix.blockSpectralLowerBound_def`,
  `Matrix.blockSpectralLowerBound_nonneg`, `Matrix.blockSpectralLowerBound_zero`,
  `Matrix.blockSpectralLowerBound_one`, `Matrix.blockSpectralLowerBound_le_norm_toEuclideanLin`,
  `Matrix.blockSpectralLowerBound_mul_norm_le`,
  `Matrix.blockSpectralLowerBound_eq_zero_of_toEuclideanLin_eq_zero`,
  `Matrix.blockSpectralLowerBound_eq_zero_of_not_isUnit`,
  `Matrix.blockSpectralLowerBound_le_l2_opNorm`,
  `Matrix.inv_l2_opNorm_le_blockSpectralLowerBound`,
  `Matrix.blockSpectralLowerBound_eq_inv_l2_opNorm_of_isUnit`,
  `Matrix.blockSpectralLowerBound_eq_inv_l2_opNorm`, `Matrix.blockSpectralLowerBound_smul_one`.
- `Matrix.blockSpectralGershgorinSet`, `Matrix.blockSpectralGershgorinSet_def`,
  `Matrix.mem_blockSpectralGershgorinSet_iff`,
  `Matrix.exists_mem_blockSpectralGershgorinSet_of_mulVec_eq_smul`,
  `Matrix.exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue`,
  `Matrix.exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue_toLin'`,
  `Matrix.exists_isUnit_imp_inv_l2_opNorm_le_of_hasEigenvalue`,
  `Matrix.exists_inv_l2_opNorm_le_of_hasEigenvalue`,
  `Matrix.exists_norm_sub_le_of_hasEigenvalue_of_diag_eq_smul`,
  `Matrix.IsHermitian.exists_blockSpectralLowerBound_le_eigenvalues`,
  `Matrix.IsHermitian.exists_blockSpectralLowerBound_le_eigenvalues_real`,
  `Matrix.IsHermitian.exists_abs_eigenvalues_sub_le_of_diag_smul_one`.
- `Matrix.IsBlockSpectralDiagDominant`, `Matrix.isBlockSpectralDiagDominant_def`,
  `Matrix.isBlockSpectralDiagDominant_iff`, `Matrix.IsBlockStrictSpectralDiagDominant`,
  `Matrix.isBlockStrictSpectralDiagDominant_def`, `Matrix.isBlockStrictSpectralDiagDominant_iff`,
  `Matrix.IsBlockStrictSpectralDiagDominant.isBlockSpectralDiagDominant`,
  `Matrix.IsBlockStrictSpectralDiagDominant.isUnit_ofSigmaBlocks`,
  `Matrix.IsBlockStrictSpectralDiagDominant.posDef_ofSigmaBlocks_of_posDef_diag`,
  `Matrix.IsBlockSpectralDiagDominant.posSemidef_ofSigmaBlocks_of_posDef_diag`.
- `Matrix.PosSemidef.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same`,
  `Matrix.PosSemidef.maxEigenvalue_conjTranspose_mul_mul_same_le`,
  `Matrix.PosSemidef.minEigenvalue_mul_le_eigenvalues_conjTranspose_mul`,
  `Matrix.PosSemidef.eigenvalues_conjTranspose_mul_le_maxEigenvalue_mul`,
  `Matrix.PosSemidef.minEigenvalue_mul_re_inner_le_conjTranspose_mul`,
  `Matrix.PosSemidef.re_inner_conjTranspose_mul_le_maxEigenvalue_mul`,
  `Matrix.PosSemidef.minEigenvalue_mul_dotProduct_le_transpose_mul`,
  `Matrix.PosSemidef.dotProduct_transpose_mul_le_maxEigenvalue_mul`,
  `Matrix.l2_opNorm_blockDiag_const`,
  `Matrix.minEigenvalue_conjTranspose_mul_self_blockDiag_const`,
  `Matrix.PosSemidef.minEigenvalue_mul_le_blockDiag_const_congruence`,
  `Matrix.PosSemidef.maxEigenvalue_blockDiag_const_congruence_le`.
- `Matrix.blockSpectralGershgorin_fin_two_witness`,
  `Matrix.ostrowski_congruence_sharpness_witness_fin_two`.

## References

* Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao, *Quadratic Truncated Random Return in
  Distributional LQR: Positive Definiteness, Density, and Log-Concavity*, arXiv:2510.23332
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Spectral Block Lower Bound -/

section SpectralLowerBound

variable {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]

/-- The spectral block lower bound `inf { ‖X x‖₂ : ‖x‖₂ = 1 }` of a square matrix `X`. -/
noncomputable def blockSpectralLowerBound (X : Matrix κ κ 𝕜) : ℝ :=
  sInf { r : ℝ | ∃ x : EuclideanSpace 𝕜 κ, ‖x‖ = 1 ∧ r = ‖X.toEuclideanLin x‖ }

/-- Definitional expansion of `Matrix.blockSpectralLowerBound`. -/
theorem blockSpectralLowerBound_def (X : Matrix κ κ 𝕜) :
    X.blockSpectralLowerBound =
      sInf { r : ℝ | ∃ x : EuclideanSpace 𝕜 κ, ‖x‖ = 1 ∧ r = ‖X.toEuclideanLin x‖ } := by rfl

private lemma bddBelow_spectralLowerSet (X : Matrix κ κ 𝕜) :
    BddBelow { r : ℝ | ∃ x : EuclideanSpace 𝕜 κ, ‖x‖ = 1 ∧ r = ‖X.toEuclideanLin x‖ } :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

/-- Every matrix has nonnegative `blockSpectralLowerBound`. -/
theorem blockSpectralLowerBound_nonneg (X : Matrix κ κ 𝕜) : 0 ≤ X.blockSpectralLowerBound :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- The zero matrix has `blockSpectralLowerBound = 0`. -/
@[simp]
theorem blockSpectralLowerBound_zero : (0 : Matrix κ κ 𝕜).blockSpectralLowerBound = 0 := by
  by_cases hκ : Nonempty κ
  · obtain ⟨i₀⟩ := hκ
    let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single i₀ 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hle : (0 : Matrix κ κ 𝕜).blockSpectralLowerBound ≤ 0 :=
      csInf_le (bddBelow_spectralLowerSet 0) ⟨e, he, by simp⟩
    exact le_antisymm hle (blockSpectralLowerBound_nonneg 0)
  · have hEmpty :
        { r : ℝ | ∃ x : EuclideanSpace 𝕜 κ, ‖x‖ = 1 ∧
          r = ‖(0 : Matrix κ κ 𝕜).toEuclideanLin x‖ } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      have h0 : x = 0 := by
        ext j
        exact False.elim (hκ ⟨j⟩)
      rw [h0, norm_zero] at hx
      exact zero_ne_one hx
    rw [blockSpectralLowerBound_def, hEmpty, Real.sInf_empty]

/-- On unit vectors `‖x‖ = 1`, `X.blockSpectralLowerBound ≤ ‖X.toEuclideanLin x‖`. -/
theorem blockSpectralLowerBound_le_norm_toEuclideanLin {X : Matrix κ κ 𝕜}
    {x : EuclideanSpace 𝕜 κ} (hx : ‖x‖ = 1) :
    X.blockSpectralLowerBound ≤ ‖X.toEuclideanLin x‖ :=
  csInf_le (bddBelow_spectralLowerSet X) ⟨x, hx, rfl⟩

/-- Homogeneous lower-gain inequality `X.blockSpectralLowerBound * ‖x‖ ≤ ‖X.toEuclideanLin x‖`. -/
theorem blockSpectralLowerBound_mul_norm_le (X : Matrix κ κ 𝕜) (x : EuclideanSpace 𝕜 κ) :
    X.blockSpectralLowerBound * ‖x‖ ≤ ‖X.toEuclideanLin x‖ := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hne : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
    let u : EuclideanSpace 𝕜 κ := (‖x‖ : 𝕜)⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle := blockSpectralLowerBound_le_norm_toEuclideanLin (X := X) hu
    have hlin : ‖X.toEuclideanLin u‖ = ‖x‖⁻¹ * ‖X.toEuclideanLin x‖ := by
      simp only [u, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
    rw [hlin, le_inv_mul_iff₀ hpos] at hle
    simpa only [mul_comm] using hle

/-- If a nonzero Euclidean vector lies in the kernel of `X`, then
`X.blockSpectralLowerBound = 0`. -/
theorem blockSpectralLowerBound_eq_zero_of_toEuclideanLin_eq_zero {X : Matrix κ κ 𝕜}
    {x : EuclideanSpace 𝕜 κ} (hx : x ≠ 0) (hXx : X.toEuclideanLin x = 0) :
    X.blockSpectralLowerBound = 0 := by
  have hle : X.blockSpectralLowerBound * ‖x‖ ≤ 0 := by
    simpa only [hXx, norm_zero] using blockSpectralLowerBound_mul_norm_le X x
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (norm_pos_iff.mpr hx))
    (blockSpectralLowerBound_nonneg X)

/-- Every singular matrix (`¬ IsUnit X`) has `X.blockSpectralLowerBound = 0`. -/
theorem blockSpectralLowerBound_eq_zero_of_not_isUnit {X : Matrix κ κ 𝕜} (hX : ¬ IsUnit X) :
    X.blockSpectralLowerBound = 0 := by
  have hdet : X.det = 0 := by
    by_contra hne
    exact hX (X.isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
  obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace 𝕜 κ := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hXx : X.toEuclideanLin x = 0 := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, x, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hXv
  exact blockSpectralLowerBound_eq_zero_of_toEuclideanLin_eq_zero hx hXx

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [toLpLin_apply]
  exact A.l2_opNorm_mulVec x

variable [Nonempty κ]

private lemma l2_opNorm_one_self : ‖(1 : Matrix κ κ 𝕜)‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  exact le_antisymm l2_opNorm_one_le (by
    simpa only [Matrix.one_apply_eq, norm_one] using
      norm_apply_le_l2_opNorm (1 : Matrix κ κ 𝕜) i₀ i₀)

/-- On a nonempty index type, `X.blockSpectralLowerBound ≤ ‖X‖`. -/
theorem blockSpectralLowerBound_le_l2_opNorm (X : Matrix κ κ 𝕜) :
    X.blockSpectralLowerBound ≤ ‖X‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  calc
    X.blockSpectralLowerBound ≤ ‖X.toEuclideanLin e‖ :=
      blockSpectralLowerBound_le_norm_toEuclideanLin he
    _ ≤ ‖X‖ * ‖e‖ := norm_toEuclideanLin_le_l2_opNorm X e
    _ = ‖X‖ := by rw [he, mul_one]

/-- On a nonempty index type, for any invertible matrix `X`, `‖X⁻¹‖⁻¹ ≤ X.blockSpectralLowerBound`.
-/
theorem inv_l2_opNorm_le_blockSpectralLowerBound {X : Matrix κ κ 𝕜} (hX : IsUnit X) :
    ‖X⁻¹‖⁻¹ ≤ X.blockSpectralLowerBound := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have h1 : (1 : ℝ) ≤ ‖X‖ * ‖X⁻¹‖ := by
    calc
      (1 : ℝ) = ‖(1 : Matrix κ κ 𝕜)‖ := l2_opNorm_one_self.symm
      _ = ‖X * X⁻¹‖ := by rw [mul_nonsing_inv X hdet]
      _ ≤ ‖X‖ * ‖X⁻¹‖ := l2_opNorm_mul X X⁻¹
  have hXinv_pos : 0 < ‖X⁻¹‖ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (norm_nonneg X⁻¹), mul_zero] at h1
    linarith
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  refine le_csInf ⟨‖X.toEuclideanLin e‖, e, he, rfl⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  have hinvx : X⁻¹.toEuclideanLin (X.toEuclideanLin x) = x := by
    apply WithLp.ofLp_injective 2
    change X⁻¹ *ᵥ (X *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, nonsing_inv_mul X hdet, one_mulVec]
  have hnorm : 1 ≤ ‖X⁻¹‖ * ‖X.toEuclideanLin x‖ := by
    calc
      (1 : ℝ) = ‖x‖ := hx.symm
      _ = ‖X⁻¹.toEuclideanLin (X.toEuclideanLin x)‖ := by rw [hinvx]
      _ ≤ ‖X⁻¹‖ * ‖X.toEuclideanLin x‖ := norm_toEuclideanLin_le_l2_opNorm X⁻¹ _
  exact (inv_le_iff_one_le_mul₀' hXinv_pos).mpr hnorm

/-- On a nonempty index type, every invertible matrix satisfies `X.blockSpectralLowerBound =
‖X⁻¹‖⁻¹`. -/
theorem blockSpectralLowerBound_eq_inv_l2_opNorm_of_isUnit {X : Matrix κ κ 𝕜} (hX : IsUnit X) :
    X.blockSpectralLowerBound = ‖X⁻¹‖⁻¹ := by
  refine le_antisymm ?_ (inv_l2_opNorm_le_blockSpectralLowerBound hX)
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have h1 : (1 : ℝ) ≤ ‖X‖ * ‖X⁻¹‖ := by
    calc
      (1 : ℝ) = ‖(1 : Matrix κ κ 𝕜)‖ := l2_opNorm_one_self.symm
      _ = ‖X * X⁻¹‖ := by rw [mul_nonsing_inv X hdet]
      _ ≤ ‖X‖ * ‖X⁻¹‖ := l2_opNorm_mul X X⁻¹
  have hXinv_pos : 0 < ‖X⁻¹‖ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (norm_nonneg X⁻¹), mul_zero] at h1
    linarith
  obtain ⟨v, hv_norm, -, hv_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self X⁻¹
  let y : EuclideanSpace 𝕜 κ := X⁻¹.toEuclideanLin v
  have hy_norm : ‖y‖ = ‖X⁻¹‖ := hv_att
  have hXy : X.toEuclideanLin y = v := by
    apply WithLp.ofLp_injective 2
    change X *ᵥ (X⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec, mul_nonsing_inv X hdet, one_mulVec]
  have hlow := blockSpectralLowerBound_mul_norm_le X y
  rw [hy_norm, hXy, hv_norm] at hlow
  rw [← mul_one ‖X⁻¹‖⁻¹, le_inv_mul_iff₀ hXinv_pos, mul_comm]
  exact hlow

/-- On a nonempty index type, `X.blockSpectralLowerBound = ‖X⁻¹‖⁻¹` unconditionally (both sides
vanish when `X` is singular). -/
theorem blockSpectralLowerBound_eq_inv_l2_opNorm (X : Matrix κ κ 𝕜) :
    X.blockSpectralLowerBound = ‖X⁻¹‖⁻¹ := by
  by_cases hX : IsUnit X
  · exact blockSpectralLowerBound_eq_inv_l2_opNorm_of_isUnit hX
  · have hnot : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    rw [blockSpectralLowerBound_eq_zero_of_not_isUnit hX,
      nonsing_inv_apply_not_isUnit X hnot, norm_zero]
    norm_num

/-- On a nonempty index type, `(c • (1 : Matrix κ κ 𝕜)).blockSpectralLowerBound = ‖c‖`. -/
theorem blockSpectralLowerBound_smul_one (c : 𝕜) :
    (c • (1 : Matrix κ κ 𝕜)).blockSpectralLowerBound = ‖c‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hact : ∀ x : EuclideanSpace 𝕜 κ,
      (c • (1 : Matrix κ κ 𝕜)).toEuclideanLin x = c • x := fun x ↦ by
    apply WithLp.ofLp_injective 2
    simp
  refine le_antisymm ?_ ?_
  · calc
      (c • (1 : Matrix κ κ 𝕜)).blockSpectralLowerBound
          ≤ ‖(c • (1 : Matrix κ κ 𝕜)).toEuclideanLin e‖ :=
        blockSpectralLowerBound_le_norm_toEuclideanLin he
      _ = ‖c • e‖ := by rw [hact e]
      _ = ‖c‖ := by rw [norm_smul, he, mul_one]
  · refine le_csInf ⟨‖(c • (1 : Matrix κ κ 𝕜)).toEuclideanLin e‖, e, he, rfl⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [hact x, norm_smul, hx, mul_one]

/-- On a nonempty index type, `(1 : Matrix κ κ 𝕜).blockSpectralLowerBound = 1`. -/
@[simp]
theorem blockSpectralLowerBound_one :
    (1 : Matrix κ κ 𝕜).blockSpectralLowerBound = 1 := by
  simpa only [one_smul, norm_one] using blockSpectralLowerBound_smul_one (𝕜 := 𝕜) (κ := κ) 1

end SpectralLowerBound

/-! ### 2. Spectral Feingold–Varga Block Gershgorin Theorem -/

section BlockSpectralGershgorin

private def blockSlice {𝕜 α : Type*} {ρ : α → Type*}
    (x : EuclideanSpace 𝕜 (Σ a, ρ a)) (i : α) : EuclideanSpace 𝕜 (ρ i) :=
  WithLp.toLp 2 (fun u : ρ i ↦ x.ofLp ⟨i, u⟩)

private lemma blockSlice_apply {𝕜 α : Type*} {ρ : α → Type*}
    (x : EuclideanSpace 𝕜 (Σ a, ρ a)) (i : α) (u : ρ i) :
    blockSlice x i u = x ⟨i, u⟩ := rfl

variable {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
variable {ρ : α → Type*} [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]

omit [Fintype α] [DecidableEq α] [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)] in
private lemma blockSlice_ne_zero_of_ne_zero
    {x : EuclideanSpace 𝕜 (Σ a, ρ a)} (hx : x ≠ 0) :
    ∃ i : α, blockSlice x i ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  ext ⟨i, u⟩
  have hi := congrArg (fun y : EuclideanSpace 𝕜 (ρ i) ↦ y u) (h i)
  simpa only [blockSlice_apply, WithLp.ofLp_zero, Pi.zero_apply] using hi

/-- The `i`-th Feingold–Varga spectral block Gershgorin set of a block family
`B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜`:
`{ lam : 𝕜 | (B i i - lam • 1).blockSpectralLowerBound ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ }`.
-/
noncomputable def blockSpectralGershgorinSet (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (i : α) :
    Set 𝕜 :=
  { lam : 𝕜 |
    (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound ≤
      ∑ j ∈ Finset.univ.erase i, ‖B i j‖ }

/-- Definitional unfolding of `Matrix.blockSpectralGershgorinSet`. -/
theorem blockSpectralGershgorinSet_def (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (i : α) :
    blockSpectralGershgorinSet B i =
      { lam : 𝕜 |
        (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound ≤
          ∑ j ∈ Finset.univ.erase i, ‖B i j‖ } := by rfl

/-- Membership characterization for `Matrix.blockSpectralGershgorinSet`. -/
@[simp, grind =]
theorem mem_blockSpectralGershgorinSet_iff {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜}
    {i : α} {lam : 𝕜} :
    lam ∈ blockSpectralGershgorinSet B i ↔
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound ≤
        ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by rfl

private lemma blockSlice_toEuclideanLin_ofSigmaBlocks
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (x : EuclideanSpace 𝕜 (Σ a, ρ a)) (i : α) :
    blockSlice ((ofSigmaBlocks B).toEuclideanLin x) i =
      ∑ j : α, (B i j).toEuclideanLin (blockSlice x j) := by
  ext u
  simp only [blockSlice_apply, toLpLin_apply, mulVec, dotProduct, ofSigmaBlocks_apply,
    Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply]

/-- **Feingold–Varga spectral block Gershgorin theorem (`mulVec` form)**: if
`(ofSigmaBlocks B) *ᵥ v = lam • v` with `v ≠ 0`, then `lam ∈ blockSpectralGershgorinSet B i` for
some block index `i : α`. -/
theorem exists_mem_blockSpectralGershgorinSet_of_mulVec_eq_smul
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {v : (Σ a, ρ a) → 𝕜} {lam : 𝕜}
    (hv_eig : (ofSigmaBlocks B) *ᵥ v = lam • v) (hv : v ≠ 0) :
    ∃ i : α, lam ∈ blockSpectralGershgorinSet B i := by
  let x : EuclideanSpace 𝕜 (Σ a, ρ a) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hx_eig : (ofSigmaBlocks B).toEuclideanLin x = lam • x := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, x, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hv_eig
  obtain ⟨i₀, hi₀⟩ := blockSlice_ne_zero_of_ne_zero hx_ne
  have hα : (Finset.univ : Finset α).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i, -, hi_max⟩ := Finset.exists_mem_eq_sup' hα (fun j : α ↦ ‖blockSlice x j‖)
  have hle_i : ∀ j : α, ‖blockSlice x j‖ ≤ ‖blockSlice x i‖ := fun j ↦
    hi_max ▸ Finset.le_sup' (fun k : α ↦ ‖blockSlice x k‖) (Finset.mem_univ j)
  have hi_pos : 0 < ‖blockSlice x i‖ :=
    (norm_pos_iff.mpr hi₀).trans_le (hle_i i₀)
  have hrow_eq : ∑ j : α, (B i j).toEuclideanLin (blockSlice x j) = lam • blockSlice x i := by
    rw [← blockSlice_toEuclideanLin_ofSigmaBlocks B x i, hx_eig]
    ext u
    simp [blockSlice_apply]
  have hsplit : ((B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).toEuclideanLin) (blockSlice x i) =
      - ∑ j ∈ Finset.univ.erase i, (B i j).toEuclideanLin (blockSlice x j) := by
    have h1 : (1 : Matrix (ρ i) (ρ i) 𝕜).toEuclideanLin (blockSlice x i) = blockSlice x i := by
      rw [toLpLin_one, LinearMap.id_apply]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (B i j).toEuclideanLin (blockSlice x j))
      (Finset.mem_univ i)] at hrow_eq
    exact eq_neg_iff_add_eq_zero.mpr (by
      calc (B i i).toEuclideanLin (blockSlice x i) - lam • blockSlice x i +
            ∑ j ∈ Finset.univ.erase i, (B i j).toEuclideanLin (blockSlice x j)
          = ((B i i).toEuclideanLin (blockSlice x i) +
              ∑ j ∈ Finset.univ.erase i, (B i j).toEuclideanLin (blockSlice x j)) -
              lam • blockSlice x i := by abel
        _ = 0 := by rw [hrow_eq, sub_self])
  have hlhs :
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound * ‖blockSlice x i‖ ≤
        (∑ j ∈ Finset.univ.erase i, ‖B i j‖) * ‖blockSlice x i‖ := by
    calc
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound * ‖blockSlice x i‖
          ≤ ‖(B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).toEuclideanLin (blockSlice x i)‖ :=
        blockSpectralLowerBound_mul_norm_le _ _
      _ = ‖∑ j ∈ Finset.univ.erase i, (B i j).toEuclideanLin (blockSlice x j)‖ := by
        rw [hsplit, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(B i j).toEuclideanLin (blockSlice x j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ * ‖blockSlice x j‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_toEuclideanLin_le_l2_opNorm (B i j) (blockSlice x j)
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ * ‖blockSlice x i‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_i j) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖B i j‖) * ‖blockSlice x i‖ :=
        (Finset.sum_mul _ _ _).symm
  exact ⟨i, mem_blockSpectralGershgorinSet_iff.mpr (le_of_mul_le_mul_right hlhs hi_pos)⟩

/-- **Feingold–Varga spectral block Gershgorin theorem (`toEuclideanLin` `HasEigenvalue` form)**:
every eigenvalue `lam` of `(ofSigmaBlocks B).toEuclideanLin` lies in
`blockSpectralGershgorinSet B i` for some `i : α`. -/
theorem exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (ofSigmaBlocks B).toEuclideanLin lam) :
    ∃ i : α, lam ∈ blockSpectralGershgorinSet B i := by
  obtain ⟨x, hx_eig, hx_ne⟩ := hlam.exists_hasEigenvector
  have hx_mul : (ofSigmaBlocks B) *ᵥ x.ofLp = lam • x.ofLp := by
    have h := Module.End.mem_eigenspace_iff.mp hx_eig
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp h
  exact exists_mem_blockSpectralGershgorinSet_of_mulVec_eq_smul hx_mul
    (fun h0 ↦ hx_ne (WithLp.ofLp_injective 2 h0))

/-- **Feingold–Varga spectral block Gershgorin theorem (`Matrix.toLin'` `HasEigenvalue` form)**:
every eigenvalue `lam` of `Matrix.toLin' (ofSigmaBlocks B)` lies in
`blockSpectralGershgorinSet B i` for some `i : α`. -/
theorem exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue_toLin'
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (ofSigmaBlocks B)) lam) :
    ∃ i : α, lam ∈ blockSpectralGershgorinSet B i := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
  have hv_mul : (ofSigmaBlocks B) *ᵥ v = lam • v := by
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
      Module.End.mem_eigenspace_iff.mp hv_eig
  exact exists_mem_blockSpectralGershgorinSet_of_mulVec_eq_smul hv_mul hv_ne

/-- **Inverse-norm Feingold–Varga theorem (guarded `IsUnit` form)**: if `lam` is an eigenvalue of
`(ofSigmaBlocks B).toEuclideanLin`, then some block index `i : α` satisfies
`IsUnit (B i i - lam • 1) → ‖(B i i - lam • 1)⁻¹‖⁻¹ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖`. -/
theorem exists_isUnit_imp_inv_l2_opNorm_le_of_hasEigenvalue
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (ofSigmaBlocks B).toEuclideanLin lam) :
    ∃ i : α, IsUnit (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)) →
      ‖(B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜))⁻¹‖⁻¹ ≤
        ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  obtain ⟨i, hi⟩ := exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue hlam
  rw [mem_blockSpectralGershgorinSet_iff] at hi
  refine ⟨i, fun hunit ↦ ?_⟩
  by_cases hρ : Nonempty (ρ i)
  · exact (inv_l2_opNorm_le_blockSpectralLowerBound hunit).trans hi
  · have hzero : (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜))⁻¹ = 0 := by
      ext u _
      exact False.elim (hρ ⟨u⟩)
    rw [hzero, norm_zero]
    exact le_trans (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Inverse-norm Feingold–Varga theorem** on nonempty block fibers: if `lam` is an eigenvalue of
`(ofSigmaBlocks B).toEuclideanLin`, then some block index `i : α` satisfies
`‖(B i i - lam • 1)⁻¹‖⁻¹ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖` (with `0 ≤ ∑ ...` when
`B i i - lam • 1` is singular). -/
theorem exists_inv_l2_opNorm_le_of_hasEigenvalue [∀ i, Nonempty (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (ofSigmaBlocks B).toEuclideanLin lam) :
    ∃ i : α, ‖(B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜))⁻¹‖⁻¹ ≤
      ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  obtain ⟨i, hi⟩ := exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue hlam
  rw [mem_blockSpectralGershgorinSet_iff, blockSpectralLowerBound_eq_inv_l2_opNorm] at hi
  exact ⟨i, hi⟩

/-- **Scalar-diagonal block Gershgorin specialization**: when every diagonal block is a scalar
multiple `B i i = c i • 1` on nonempty fibers, every eigenvalue `lam` satisfies
`‖lam - c i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖` for some `i : α`. -/
theorem exists_norm_sub_le_of_hasEigenvalue_of_diag_eq_smul [∀ i, Nonempty (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {c : α → 𝕜}
    (hdiag : ∀ i : α, B i i = c i • (1 : Matrix (ρ i) (ρ i) 𝕜)) {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (ofSigmaBlocks B).toEuclideanLin lam) :
    ∃ i : α, ‖lam - c i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  obtain ⟨i, hi⟩ := exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue hlam
  rw [mem_blockSpectralGershgorinSet_iff, hdiag i, ← sub_smul,
    blockSpectralLowerBound_smul_one, norm_sub_rev] at hi
  exact ⟨i, hi⟩

/-- **Hermitian Feingold–Varga localization over `[RCLike 𝕜]`**: for a Hermitian block matrix
`M = ofSigmaBlocks B` and any `k : Σ a, ρ a`, some block index `i : α` satisfies
`(B i i - (hM.eigenvalues k : 𝕜) • 1).blockSpectralLowerBound ≤ ∑ j ≠ i, ‖B i j‖`. -/
theorem IsHermitian.exists_blockSpectralLowerBound_le_eigenvalues
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} (hM : (ofSigmaBlocks B).IsHermitian)
    (k : Σ a, ρ a) :
    ∃ i : α,
      (B i i - (hM.eigenvalues k : 𝕜) • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound ≤
        ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  have heig : (ofSigmaBlocks B) *ᵥ (hM.eigenvectorBasis k).ofLp =
      (hM.eigenvalues k : 𝕜) • (hM.eigenvectorBasis k).ofLp := by
    have h := hM.mulVec_eigenvectorBasis k
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h
    exact h
  have hne : (hM.eigenvectorBasis k).ofLp ≠ 0 := by
    intro h0
    have hnorm := hM.eigenvectorBasis.norm_eq_one k
    rw [show hM.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨i, hi⟩ := exists_mem_blockSpectralGershgorinSet_of_mulVec_eq_smul heig hne
  exact ⟨i, mem_blockSpectralGershgorinSet_iff.mp hi⟩

/-- **Real Hermitian Feingold–Varga localization**: for a real symmetric block matrix
`M = ofSigmaBlocks B` and any `k : Σ a, ρ a`, some block index `i : α` satisfies
`(B i i - hM.eigenvalues k • 1).blockSpectralLowerBound ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖`.
-/
theorem IsHermitian.exists_blockSpectralLowerBound_le_eigenvalues_real
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) ℝ} (hM : (ofSigmaBlocks B).IsHermitian)
    (k : Σ a, ρ a) :
    ∃ i : α,
      (B i i - hM.eigenvalues k • (1 : Matrix (ρ i) (ρ i) ℝ)).blockSpectralLowerBound ≤
        ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    hM.exists_blockSpectralLowerBound_le_eigenvalues k

/-- **Scalar-diagonal real Hermitian block Gershgorin localization**: when every diagonal block of
a real symmetric block matrix satisfies `B i i = c i • 1` on nonempty fibers, every eigenvalue
`hM.eigenvalues k` satisfies `|hM.eigenvalues k - c i| ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖` for
some `i : α`. -/
theorem IsHermitian.exists_abs_eigenvalues_sub_le_of_diag_smul_one [∀ i, Nonempty (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) ℝ} (hM : (ofSigmaBlocks B).IsHermitian)
    {c : α → ℝ} (hdiag : ∀ i : α, B i i = c i • (1 : Matrix (ρ i) (ρ i) ℝ)) (k : Σ a, ρ a) :
    ∃ i : α, |hM.eigenvalues k - c i| ≤ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ := by
  obtain ⟨i, hi⟩ := hM.exists_blockSpectralLowerBound_le_eigenvalues_real k
  rw [hdiag i, ← sub_smul, blockSpectralLowerBound_smul_one, Real.norm_eq_abs, abs_sub_comm] at hi
  exact ⟨i, hi⟩

end BlockSpectralGershgorin

/-! ### 3. Block Spectral Diagonal Dominance -/

section BlockSpectralDiagDominance

variable {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
variable {ρ : α → Type*} [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]

/-- A block matrix family `B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜` is (weakly) block spectrally
diagonally dominant if every diagonal block `B i i` is invertible and
`∑ j ∈ Finset.univ.erase i, ‖B i j‖ ≤ ‖(B i i)⁻¹‖⁻¹`. -/
def IsBlockSpectralDiagDominant (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) : Prop :=
  ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ≤ ‖(B i i)⁻¹‖⁻¹

/-- Definitional unfolding of `Matrix.IsBlockSpectralDiagDominant`. -/
theorem isBlockSpectralDiagDominant_def (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) :
    IsBlockSpectralDiagDominant B ↔
      ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ≤ ‖(B i i)⁻¹‖⁻¹ := by rfl

/-- Characterization of `Matrix.IsBlockSpectralDiagDominant`. -/
@[simp, grind =]
theorem isBlockSpectralDiagDominant_iff {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} :
    IsBlockSpectralDiagDominant B ↔
      ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ≤ ‖(B i i)⁻¹‖⁻¹ := by rfl

/-- A block matrix family `B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜` is strictly block spectrally
diagonally dominant if every diagonal block `B i i` is invertible and
`∑ j ∈ Finset.univ.erase i, ‖B i j‖ < ‖(B i i)⁻¹‖⁻¹`. -/
def IsBlockStrictSpectralDiagDominant (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) : Prop :=
  ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ < ‖(B i i)⁻¹‖⁻¹

/-- Definitional unfolding of `Matrix.IsBlockStrictSpectralDiagDominant`. -/
theorem isBlockStrictSpectralDiagDominant_def (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) :
    IsBlockStrictSpectralDiagDominant B ↔
      ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ < ‖(B i i)⁻¹‖⁻¹ := by rfl

/-- Characterization of `Matrix.IsBlockStrictSpectralDiagDominant`. -/
@[simp, grind =]
theorem isBlockStrictSpectralDiagDominant_iff {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} :
    IsBlockStrictSpectralDiagDominant B ↔
      ∀ i : α, IsUnit (B i i) ∧ ∑ j ∈ Finset.univ.erase i, ‖B i j‖ < ‖(B i i)⁻¹‖⁻¹ := by rfl

/-- Every strictly block spectrally diagonally dominant matrix family is weakly block spectrally
diagonally dominant. -/
theorem IsBlockStrictSpectralDiagDominant.isBlockSpectralDiagDominant
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} (hB : IsBlockStrictSpectralDiagDominant B) :
    IsBlockSpectralDiagDominant B :=
  fun i ↦ ⟨(hB i).1, (hB i).2.le⟩

/-- **Feingold–Varga nonsingularity criterion**: if `B` is strictly block spectrally diagonally
dominant, then `ofSigmaBlocks B` is invertible (`IsUnit (ofSigmaBlocks B)`). -/
theorem IsBlockStrictSpectralDiagDominant.isUnit_ofSigmaBlocks
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} (hB : IsBlockStrictSpectralDiagDominant B) :
    IsUnit (ofSigmaBlocks B) := by
  by_contra hnot
  have hdet : (ofSigmaBlocks B).det = 0 := by
    by_contra hne
    exact hnot ((ofSigmaBlocks B).isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace 𝕜 (Σ a, ρ a) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  have hx_eig : Module.End.HasEigenvalue (ofSigmaBlocks B).toEuclideanLin (0 : 𝕜) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hx_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, x, WithLp.ofLp_toLp, zero_smul, WithLp.ofLp_zero] using hv0
  obtain ⟨i, hi⟩ := exists_isUnit_imp_inv_l2_opNorm_le_of_hasEigenvalue hx_eig
  simp only [zero_smul, sub_zero] at hi
  exact (hB i).2.not_ge (hi (hB i).1)

private lemma inv_l2_opNorm_inv_le_blockSpectralLowerBound_sub_of_posDef
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {D : Matrix κ κ 𝕜} (hD : D.PosDef) {lam : ℝ} (hlam : lam ≤ 0) :
    ‖D⁻¹‖⁻¹ ≤ (D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).blockSpectralLowerBound := by
  obtain ⟨u₀⟩ := ‹Nonempty κ›
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single u₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnorm_inv : ‖D⁻¹‖⁻¹ = hD.isHermitian.minEigenvalue := by
    rw [hD.l2_opNorm_inv_eq_inv_minEigenvalue, inv_inv]
  rw [hnorm_inv]
  refine le_csInf ⟨‖(D - (lam : 𝕜) • 1).toEuclideanLin e‖, e, he, rfl⟩ ?_
  rintro r ⟨y, hy, rfl⟩
  have hre : hD.isHermitian.minEigenvalue ≤
      RCLike.re ⟪y, (D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y⟫_𝕜 := by
    have h1 : (1 : Matrix κ κ 𝕜).toEuclideanLin y = y := by
      rw [toLpLin_one, LinearMap.id_apply]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, mul_one,
      map_sub, RCLike.ofReal_re]
    have hquad := hD.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
    rw [hy, one_pow, mul_one] at hquad
    linarith
  have hcs : RCLike.re ⟪y, (D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y⟫_𝕜 ≤
      ‖(D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y‖ := by
    calc
      RCLike.re ⟪y, (D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y⟫_𝕜
          ≤ ‖⟪y, (D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y⟫_𝕜‖ :=
        RCLike.re_le_norm _
      _ ≤ ‖y‖ * ‖(D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y‖ :=
        norm_inner_le_norm _ _
      _ = ‖(D - (lam : 𝕜) • (1 : Matrix κ κ 𝕜)).toEuclideanLin y‖ := by rw [hy, one_mul]
  exact hre.trans hcs

/-- **Hermitian block spectral diagonal dominance implies positive definiteness**: if
`M = ofSigmaBlocks B` is Hermitian on nonempty block fibers, every diagonal block `B i i` is
positive definite, and `B` is strictly block spectrally diagonally dominant, then
`(ofSigmaBlocks B).PosDef`. -/
theorem IsBlockStrictSpectralDiagDominant.posDef_ofSigmaBlocks_of_posDef_diag
    [∀ i, Nonempty (ρ i)] {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜}
    (hB : IsBlockStrictSpectralDiagDominant B) (hM : (ofSigmaBlocks B).IsHermitian)
    (hdiag : ∀ i : α, (B i i).PosDef) : (ofSigmaBlocks B).PosDef := by
  refine hM.posDef_iff_eigenvalues_pos.mpr fun k ↦ ?_
  by_contra hle
  push Not at hle
  obtain ⟨i, hi⟩ := hM.exists_blockSpectralLowerBound_le_eigenvalues k
  have hlow := inv_l2_opNorm_inv_le_blockSpectralLowerBound_sub_of_posDef (hdiag i) hle
  exact (hB i).2.not_ge (hlow.trans hi)

/-- **Weak block spectral diagonal dominance implies positive semidefiniteness**: if
`M = ofSigmaBlocks B` is Hermitian on nonempty block fibers, every diagonal block `B i i` is
positive definite, and `B` is weakly block spectrally diagonally dominant, then
`(ofSigmaBlocks B).PosSemidef`. -/
theorem IsBlockSpectralDiagDominant.posSemidef_ofSigmaBlocks_of_posDef_diag
    [∀ i, Nonempty (ρ i)] {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜}
    (hB : IsBlockSpectralDiagDominant B) (hM : (ofSigmaBlocks B).IsHermitian)
    (hdiag : ∀ i : α, (B i i).PosDef) : (ofSigmaBlocks B).PosSemidef := by
  refine hM.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ ?_
  by_contra hlt
  push Not at hlt
  change hM.eigenvalues k < 0 at hlt
  obtain ⟨i, hi⟩ := hM.exists_blockSpectralLowerBound_le_eigenvalues k
  obtain ⟨u₀⟩ := ‹∀ i, Nonempty (ρ i)› i
  let e : EuclideanSpace 𝕜 (ρ i) := EuclideanSpace.single u₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hnorm_inv : ‖(B i i)⁻¹‖⁻¹ = (hdiag i).isHermitian.minEigenvalue := by
    rw [(hdiag i).l2_opNorm_inv_eq_inv_minEigenvalue, inv_inv]
  have hstrict : ‖(B i i)⁻¹‖⁻¹ <
      (B i i - (hM.eigenvalues k : 𝕜) • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockSpectralLowerBound := by
    rw [hnorm_inv]
    have hdiag_pos := (hdiag i).minEigenvalue_pos
    have hlt_min : (hdiag i).isHermitian.minEigenvalue <
        (hdiag i).isHermitian.minEigenvalue - hM.eigenvalues k := by linarith
    refine hlt_min.trans_le (le_csInf ⟨‖(B i i - (hM.eigenvalues k : 𝕜) • 1).toEuclideanLin e‖,
      e, he, rfl⟩ ?_)
    rintro r ⟨y, hy, rfl⟩
    have hre : (hdiag i).isHermitian.minEigenvalue - hM.eigenvalues k ≤
        RCLike.re ⟪y, (B i i - (hM.eigenvalues k : 𝕜) •
          (1 : Matrix (ρ i) (ρ i) 𝕜)).toEuclideanLin y⟫_𝕜 := by
      have h1 : (1 : Matrix (ρ i) (ρ i) 𝕜).toEuclideanLin y = y := by
        rw [toLpLin_one, LinearMap.id_apply]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, inner_sub_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, mul_one,
        map_sub, RCLike.ofReal_re]
      have hquad := (hdiag i).isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
      rw [hy, one_pow, mul_one] at hquad
      linarith
    have hcs : RCLike.re ⟪y, (B i i - (hM.eigenvalues k : 𝕜) •
          (1 : Matrix (ρ i) (ρ i) 𝕜)).toEuclideanLin y⟫_𝕜 ≤
        ‖(B i i - (hM.eigenvalues k : 𝕜) • (1 : Matrix (ρ i) (ρ i) 𝕜)).toEuclideanLin y‖ :=
      (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hy, one_mul]))
    exact hre.trans hcs
  exact (hstrict.trans_le hi).not_ge (hB i).2

end BlockSpectralDiagDominance

/-! ### 4. Ostrowski Congruence Bounds and Block-Diagonal Specialization -/

section OstrowskiCongruence

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Nonempty m]

omit [DecidableEq n] [Nonempty n] [Nonempty m] in
private lemma re_inner_conjTranspose_mul_self_eq_norm_sq (C : Matrix n m 𝕜)
    (x : EuclideanSpace 𝕜 m) :
    RCLike.re ⟪x, (Cᴴ * C).toEuclideanLin x⟫_𝕜 = ‖C.toEuclideanLin x‖ ^ 2 := by
  classical
  have h1 : ⟪C.toEuclideanLin x, C.toEuclideanLin x⟫_𝕜 =
      ⟪x, (Cᴴ * C).toEuclideanLin x⟫_𝕜 := by
    simpa only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      C.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x
  rw [← h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Ostrowski lower congruence bound**: for `A.PosSemidef` and `C : Matrix n m 𝕜`,
`λ_min(A) * λ_min(Cᴴ * C) ≤ λ_min(Cᴴ * A * C)`. -/
theorem PosSemidef.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) :
    hA.isHermitian.minEigenvalue * (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue ≤
      (hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue := by
  let hCAC := (hA.conjTranspose_mul_mul_same C).isHermitian
  let hCC := (posSemidef_conjTranspose_mul_self C).isHermitian
  obtain ⟨k, hk⟩ := hCAC.isLeast_range_eigenvalues_minEigenvalue.1
  let x : EuclideanSpace 𝕜 m := hCAC.eigenvectorBasis k
  have hx_norm : ‖x‖ = 1 := hCAC.eigenvectorBasis.norm_eq_one k
  have hx_eig : (Cᴴ * A * C).toEuclideanLin x = (hCAC.minEigenvalue : 𝕜) • x := by
    apply WithLp.ofLp_injective 2
    have h := hCAC.mulVec_eigenvectorBasis k
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h
    simpa only [toLpLin_apply, x, hk, WithLp.ofLp_smul] using h
  have hquad_CAC : RCLike.re ⟪x, (Cᴴ * A * C).toEuclideanLin x⟫_𝕜 = hCAC.minEigenvalue := by
    rw [hx_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm, RCLike.ofReal_one,
      one_pow, mul_one, RCLike.ofReal_re]
  have hinner_pull :
      RCLike.re ⟪C.toEuclideanLin x, A.toEuclideanLin (C.toEuclideanLin x)⟫_𝕜 =
        hCAC.minEigenvalue := by
    rw [C.inner_toEuclideanLin_toEuclideanLin A x, hquad_CAC]
  have hA_low :
      hA.isHermitian.minEigenvalue * ‖C.toEuclideanLin x‖ ^ 2 ≤ hCAC.minEigenvalue := by
    simpa only [hinner_pull] using hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner
      (C.toEuclideanLin x)
  have hCC_low : hCC.minEigenvalue ≤ ‖C.toEuclideanLin x‖ ^ 2 := by
    have hq := hCC.minEigenvalue_mul_norm_sq_le_re_inner x
    rw [hx_norm, one_pow, mul_one, re_inner_conjTranspose_mul_self_eq_norm_sq] at hq
    exact hq
  have hA_nonneg : 0 ≤ hA.isHermitian.minEigenvalue :=
    hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA
  exact (mul_le_mul_of_nonneg_left hCC_low hA_nonneg).trans hA_low

/-- **Ostrowski upper congruence bound**: for `A.PosSemidef` and `C : Matrix n m 𝕜`,
`λ_max(Cᴴ * A * C) ≤ λ_max(A) * ‖C‖ ^ 2`. -/
theorem PosSemidef.maxEigenvalue_conjTranspose_mul_mul_same_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) :
    (hA.conjTranspose_mul_mul_same C).isHermitian.maxEigenvalue ≤
      hA.isHermitian.maxEigenvalue * ‖C‖ ^ 2 := by
  rw [← (hA.conjTranspose_mul_mul_same C).l2_opNorm_eq_maxEigenvalue,
    ← hA.l2_opNorm_eq_maxEigenvalue]
  calc
    ‖Cᴴ * A * C‖ ≤ ‖Cᴴ * A‖ * ‖C‖ := l2_opNorm_mul (Cᴴ * A) C
    _ ≤ (‖Cᴴ‖ * ‖A‖) * ‖C‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul Cᴴ A) (norm_nonneg C)
    _ = ‖A‖ * ‖C‖ ^ 2 := by rw [l2_opNorm_conjTranspose]; ring

/-- Lower Ostrowski eigenvalue bound for every individual eigenvalue of `Cᴴ * A * C`. -/
theorem PosSemidef.minEigenvalue_mul_le_eigenvalues_conjTranspose_mul
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) (k : m) :
    hA.isHermitian.minEigenvalue * (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue ≤
      (hA.conjTranspose_mul_mul_same C).isHermitian.eigenvalues k :=
  (hA.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same C).trans
    ((hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue_le_eigenvalues k)

/-- Upper Ostrowski eigenvalue bound for every individual eigenvalue of `Cᴴ * A * C`. -/
theorem PosSemidef.eigenvalues_conjTranspose_mul_le_maxEigenvalue_mul
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) (k : m) :
    (hA.conjTranspose_mul_mul_same C).isHermitian.eigenvalues k ≤
      hA.isHermitian.maxEigenvalue * ‖C‖ ^ 2 :=
  ((hA.conjTranspose_mul_mul_same C).isHermitian.eigenvalues_le_maxEigenvalue k).trans
    (hA.maxEigenvalue_conjTranspose_mul_mul_same_le C)

/-- Lower Ostrowski congruence quadratic-form bound over `[RCLike 𝕜]`. -/
theorem PosSemidef.minEigenvalue_mul_re_inner_le_conjTranspose_mul
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) (x : EuclideanSpace 𝕜 m) :
    hA.isHermitian.minEigenvalue *
        (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue * ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, (Cᴴ * A * C).toEuclideanLin x⟫_𝕜 :=
  (mul_le_mul_of_nonneg_right
    (hA.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same C) (sq_nonneg ‖x‖)).trans
    ((hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x)

/-- Upper Ostrowski congruence quadratic-form bound over `[RCLike 𝕜]`. -/
theorem PosSemidef.re_inner_conjTranspose_mul_le_maxEigenvalue_mul
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (C : Matrix n m 𝕜) (x : EuclideanSpace 𝕜 m) :
    RCLike.re ⟪x, (Cᴴ * A * C).toEuclideanLin x⟫_𝕜 ≤
      hA.isHermitian.maxEigenvalue * ‖C‖ ^ 2 * ‖x‖ ^ 2 :=
  ((hA.conjTranspose_mul_mul_same C).isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x).trans
    (mul_le_mul_of_nonneg_right (hA.maxEigenvalue_conjTranspose_mul_mul_same_le C) (sq_nonneg ‖x‖))

private lemma dotProduct_self_nonneg {m' : Type*} [Fintype m'] (x : m' → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- Real `dotProduct` lower Ostrowski congruence bound for `Cᵀ * A * C`. -/
theorem PosSemidef.minEigenvalue_mul_dotProduct_le_transpose_mul
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (C : Matrix n m ℝ) (x : m → ℝ) :
    hA.isHermitian.minEigenvalue *
        (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (Cᵀ * A * C) *ᵥ x := by
  have hle :=
    (mul_le_mul_of_nonneg_right
      (hA.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same C)
      (dotProduct_self_nonneg x)).trans
      ((hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue_mul_dotProduct_le x)
  simpa only [conjTranspose_eq_transpose_of_trivial] using hle

/-- Real `dotProduct` upper Ostrowski congruence bound for `Cᵀ * A * C`. -/
theorem PosSemidef.dotProduct_transpose_mul_le_maxEigenvalue_mul
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (C : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (Cᵀ * A * C) *ᵥ x ≤ hA.isHermitian.maxEigenvalue * ‖C‖ ^ 2 * (x ⬝ᵥ x) := by
  have hle :=
    ((hA.conjTranspose_mul_mul_same C).isHermitian.dotProduct_le_maxEigenvalue_mul x).trans
      (mul_le_mul_of_nonneg_right (hA.maxEigenvalue_conjTranspose_mul_mul_same_le C)
        (dotProduct_self_nonneg x))
  simpa only [conjTranspose_eq_transpose_of_trivial] using hle

end OstrowskiCongruence

section BlockDiagCongruence

variable {𝕜 α κ : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [Fintype κ] [DecidableEq κ] [Nonempty α]

private def blockEmbed (i₀ : α) (y : EuclideanSpace 𝕜 κ) : EuclideanSpace 𝕜 (Σ _ : α, κ) :=
  WithLp.toLp 2 (fun p ↦ if p.1 = i₀ then y.ofLp p.2 else 0)

omit [Fintype α] [Fintype κ] [DecidableEq κ] [Nonempty α] in
private lemma blockSlice_blockEmbed (i₀ i : α) (y : EuclideanSpace 𝕜 κ) :
    blockSlice (blockEmbed i₀ y) i = if i = i₀ then y else 0 := by
  ext u
  by_cases hi : i = i₀
  · subst hi; simp [blockSlice, blockEmbed]
  · simp [blockSlice, blockEmbed, hi]

omit [DecidableEq κ] [Nonempty α] in
private lemma norm_blockEmbed (i₀ : α) (y : EuclideanSpace 𝕜 κ) :
    ‖blockEmbed i₀ y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
    Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun u _ ↦ by
      simp [blockEmbed, hi]) (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [blockEmbed]

omit [Nonempty α] in
private lemma blockSlice_toEuclideanLin_blockDiag_const (D : Matrix κ κ 𝕜)
    (x : EuclideanSpace 𝕜 (Σ _ : α, κ)) (i : α) :
    blockSlice ((ofSigmaBlocks (fun a b : α ↦ if a = b then D else 0)).toEuclideanLin x) i =
      D.toEuclideanLin (blockSlice x i) := by
  rw [blockSlice_toEuclideanLin_ofSigmaBlocks]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    have hji : i ≠ j := hj.symm
    simp [hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

omit [DecidableEq α] [DecidableEq κ] [Nonempty α] in
private lemma norm_sq_eq_sum_norm_sq_blockSlice (x : EuclideanSpace 𝕜 (Σ _ : α, κ)) :
    ‖x‖ ^ 2 = ∑ i : α, ‖blockSlice x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Exact Euclidean operator norm of a constant block-diagonal matrix:
`‖ofSigmaBlocks (fun i j : α ↦ if i = j then D else 0)‖ = ‖D‖` on `[Nonempty α]`. -/
theorem l2_opNorm_blockDiag_const (D : Matrix κ κ 𝕜) :
    ‖ofSigmaBlocks (fun i j : α ↦ if i = j then D else (0 : Matrix κ κ 𝕜))‖ = ‖D‖ := by
  let Ψ := ofSigmaBlocks (fun i j : α ↦ if i = j then D else (0 : Matrix κ κ 𝕜))
  refine le_antisymm ?_ ?_
  · rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg D) (norm_nonneg x))).mp ?_
    rw [toEuclideanCLM_apply, norm_sq_eq_sum_norm_sq_blockSlice, mul_pow,
      norm_sq_eq_sum_norm_sq_blockSlice x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [blockSlice_toEuclideanLin_blockDiag_const, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm D (blockSlice x i)) 2
  · obtain ⟨i₀⟩ := ‹Nonempty α›
    rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ψ) fun y ↦ ?_
    have hnorm : ‖D.toEuclideanLin y‖ = ‖Ψ.toEuclideanLin (blockEmbed i₀ y)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_sum_norm_sq_blockSlice (Ψ.toEuclideanLin (blockEmbed i₀ y))]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
        rw [blockSlice_toEuclideanLin_blockDiag_const, blockSlice_blockEmbed, ite_eq_right hj,
          map_zero, norm_zero, zero_pow two_ne_zero]) (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
      rw [blockSlice_toEuclideanLin_blockDiag_const, blockSlice_blockEmbed, ite_eq_left rfl]
    calc
      ‖(toEuclideanCLM (𝕜 := 𝕜) D) y‖ = ‖D.toEuclideanLin y‖ := by rw [toEuclideanCLM_apply]
      _ = ‖Ψ.toEuclideanLin (blockEmbed i₀ y)‖ := hnorm
      _ ≤ ‖Ψ‖ * ‖blockEmbed i₀ y‖ := norm_toEuclideanLin_le_l2_opNorm Ψ (blockEmbed i₀ y)
      _ = ‖Ψ‖ * ‖y‖ := by rw [norm_blockEmbed]

variable [Nonempty κ]

local instance instNonemptySigmaConst {α' κ' : Type*}
    [hα : Nonempty α'] [hκ : Nonempty κ'] : Nonempty (Σ _ : α', κ') :=
  hα.elim fun a ↦ hκ.elim fun b ↦ ⟨⟨a, b⟩⟩

/-- Exact Gram minimum-eigenvalue reduction for a constant block-diagonal matrix:
`λ_min(Ψᴴ * Ψ) = λ_min(Dᴴ * D)` on `[Nonempty α] [Nonempty κ]`. -/
theorem minEigenvalue_conjTranspose_mul_self_blockDiag_const (D : Matrix κ κ 𝕜) :
    (posSemidef_conjTranspose_mul_self
        (ofSigmaBlocks (fun i j : α ↦
          if i = j then D else (0 : Matrix κ κ 𝕜)))).isHermitian.minEigenvalue =
      (posSemidef_conjTranspose_mul_self D).isHermitian.minEigenvalue := by
  let Ψ := ofSigmaBlocks (fun i j : α ↦ if i = j then D else (0 : Matrix κ κ 𝕜))
  let hΨ := (posSemidef_conjTranspose_mul_self Ψ).isHermitian
  let hD := (posSemidef_conjTranspose_mul_self D).isHermitian
  have hquad : ∀ x : EuclideanSpace 𝕜 (Σ _ : α, κ),
      RCLike.re ⟪x, (Ψᴴ * Ψ).toEuclideanLin x⟫_𝕜 =
        ∑ i : α, RCLike.re ⟪blockSlice x i, (Dᴴ * D).toEuclideanLin (blockSlice x i)⟫_𝕜 := by
    intro x
    rw [re_inner_conjTranspose_mul_self_eq_norm_sq, norm_sq_eq_sum_norm_sq_blockSlice]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [blockSlice_toEuclideanLin_blockDiag_const, ← re_inner_conjTranspose_mul_self_eq_norm_sq]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty α›
    obtain ⟨k, hk⟩ := hD.isLeast_range_eigenvalues_minEigenvalue.1
    let y : EuclideanSpace 𝕜 κ := hD.eigenvectorBasis k
    have hy_norm : ‖y‖ = 1 := hD.eigenvectorBasis.norm_eq_one k
    have hy_eig : (Dᴴ * D).toEuclideanLin y = (hD.minEigenvalue : 𝕜) • y := by
      apply WithLp.ofLp_injective 2
      have h := hD.mulVec_eigenvectorBasis k
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h
      simpa only [toLpLin_apply, y, hk, WithLp.ofLp_smul] using h
    let x : EuclideanSpace 𝕜 (Σ _ : α, κ) := blockEmbed i₀ y
    have hx_norm : ‖x‖ = 1 := by rw [norm_blockEmbed, hy_norm]
    have hlow := hΨ.minEigenvalue_mul_norm_sq_le_re_inner x
    rw [hx_norm, one_pow, mul_one, hquad x,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        simp [x, blockSlice_blockEmbed, hi]) (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀),
      show blockSlice x i₀ = y by simp [x, blockSlice_blockEmbed],
      hy_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hy_norm, RCLike.ofReal_one, one_pow,
      mul_one, RCLike.ofReal_re] at hlow
    exact hlow
  · obtain ⟨k, hk⟩ := hΨ.isLeast_range_eigenvalues_minEigenvalue.1
    let x : EuclideanSpace 𝕜 (Σ _ : α, κ) := hΨ.eigenvectorBasis k
    have hx_norm : ‖x‖ = 1 := hΨ.eigenvectorBasis.norm_eq_one k
    have hx_eig : (Ψᴴ * Ψ).toEuclideanLin x = (hΨ.minEigenvalue : 𝕜) • x := by
      apply WithLp.ofLp_injective 2
      have h := hΨ.mulVec_eigenvectorBasis k
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h
      simpa only [toLpLin_apply, x, hk, WithLp.ofLp_smul] using h
    have hval : RCLike.re ⟪x, (Ψᴴ * Ψ).toEuclideanLin x⟫_𝕜 = hΨ.minEigenvalue := by
      rw [hx_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm, RCLike.ofReal_one,
        one_pow, mul_one, RCLike.ofReal_re]
    calc
      hD.minEigenvalue = hD.minEigenvalue * ‖x‖ ^ 2 := by rw [hx_norm, one_pow, mul_one]
      _ = ∑ i : α, hD.minEigenvalue * ‖blockSlice x i‖ ^ 2 := by
        rw [norm_sq_eq_sum_norm_sq_blockSlice, Finset.mul_sum]
      _ ≤ ∑ i : α, RCLike.re ⟪blockSlice x i, (Dᴴ * D).toEuclideanLin (blockSlice x i)⟫_𝕜 :=
        Finset.sum_le_sum fun i _ ↦ hD.minEigenvalue_mul_norm_sq_le_re_inner (blockSlice x i)
      _ = RCLike.re ⟪x, (Ψᴴ * Ψ).toEuclideanLin x⟫_𝕜 := (hquad x).symm
      _ = hΨ.minEigenvalue := hval

/-- **Constant block-diagonal Ostrowski lower congruence bound**: for `A.PosSemidef` on
`Σ _ : α, κ` and `Ψ = ofSigmaBlocks (fun i j : α ↦ if i = j then D else 0)`,
`λ_min(A) * λ_min(Dᴴ * D) ≤ λ_min(Ψᴴ * A * Ψ)`. -/
theorem PosSemidef.minEigenvalue_mul_le_blockDiag_const_congruence
    {A : Matrix (Σ _ : α, κ) (Σ _ : α, κ) 𝕜} (hA : A.PosSemidef) (D : Matrix κ κ 𝕜) :
    hA.isHermitian.minEigenvalue * (posSemidef_conjTranspose_mul_self D).isHermitian.minEigenvalue ≤
      (hA.conjTranspose_mul_mul_same
        (ofSigmaBlocks (fun i j : α ↦
          if i = j then D else (0 : Matrix κ κ 𝕜)))).isHermitian.minEigenvalue := by
  rw [← minEigenvalue_conjTranspose_mul_self_blockDiag_const (α := α) D]
  exact hA.minEigenvalue_mul_minEigenvalue_le_conjTranspose_mul_mul_same _

/-- **Constant block-diagonal Ostrowski upper congruence bound**: for `A.PosSemidef` on
`Σ _ : α, κ` and `Ψ = ofSigmaBlocks (fun i j : α ↦ if i = j then D else 0)`,
`λ_max(Ψᴴ * A * Ψ) ≤ λ_max(A) * ‖D‖ ^ 2`. -/
theorem PosSemidef.maxEigenvalue_blockDiag_const_congruence_le
    {A : Matrix (Σ _ : α, κ) (Σ _ : α, κ) 𝕜} (hA : A.PosSemidef) (D : Matrix κ κ 𝕜) :
    (hA.conjTranspose_mul_mul_same
        (ofSigmaBlocks (fun i j : α ↦
          if i = j then D else (0 : Matrix κ κ 𝕜)))).isHermitian.maxEigenvalue ≤
      hA.isHermitian.maxEigenvalue * ‖D‖ ^ 2 := by
  rw [← l2_opNorm_blockDiag_const (α := α) D]
  exact hA.maxEigenvalue_conjTranspose_mul_mul_same_le _

end BlockDiagCongruence

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma maxEigenvalue_congr {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- **Block Gershgorin `Fin 2` witness separating block and scalar dominance**: on
`Σ _ : Fin 2, Fin 2`, the symmetric `4 × 4` block matrix with diagonal blocks `[![2, 1], ![1, 2]]`
(`‖(B i i)⁻¹‖⁻¹ = 1`) and nonzero off-diagonal blocks `[![1/2, 1/2], ![1/2, -1/2]]` (`‖B i j‖ =
√(1/2) < 1`) is Hermitian, has positive-definite diagonal blocks, is strictly block spectrally
diagonally dominant (`M.PosDef` and `IsUnit M`), yet fails scalar strict row diagonal dominance at
row `⟨0, 0⟩` (`2 ≤ 1 + 1/2 + 1/2`). -/
theorem blockSpectralGershgorin_fin_two_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]]
    let B : ∀ _ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then A₀ else C₀
    let M : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := ofSigmaBlocks B
    B 0 1 ≠ 0 ∧ M.IsHermitian ∧ (∀ i : Fin 2, (B i i).PosDef) ∧
      IsBlockStrictSpectralDiagDominant B ∧ M.PosDef ∧ IsUnit M ∧
      ∃ r : Σ _ : Fin 2, Fin 2, |M r r| ≤ ∑ s ∈ Finset.univ.erase r, |M r s| := by
  dsimp only
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]]
  set B : ∀ _ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then A₀ else C₀
  set M : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := ofSigmaBlocks B
  have hA₀_symm : A₀.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₀_pd : A₀.PosDef := hA₀_symm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by
    constructor
    · simp [A₀, trace_fin_two]
    · simp [A₀, det_fin_two]; norm_num)
  have hA₀_min : hA₀_pd.isHermitian.minEigenvalue = 1 := by
    have htr : A₀.trace = 4 := by simp [A₀, trace_fin_two]; norm_num
    have hdet : A₀.det = 3 := by simp [A₀, det_fin_two]; norm_num
    have hsq : Real.sqrt (4 ^ 2 - 4 * 3) = 2 := by
      rw [show (4 : ℝ) ^ 2 - 4 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hA₀_pd.isHermitian.minEigenvalue_fin_two, RCLike.re_to_real, RCLike.re_to_real, htr, hdet,
      hsq]
    norm_num
  have hA₀_inv_norm : ‖A₀⁻¹‖⁻¹ = 1 := by
    rw [hA₀_pd.l2_opNorm_inv_eq_inv_minEigenvalue, hA₀_min, inv_one, inv_one]
  have hC₀_sq : C₀ᴴ * C₀ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC₀_norm_sq : ‖C₀‖ ^ 2 = 1 / 2 := by
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hC₀_sq, norm_smul, Real.norm_of_nonneg (by
      norm_num), l2_opNorm_one_self, mul_one]
  have hC₀_lt_one : ‖C₀‖ < 1 := by
    have hlt : ‖C₀‖ ^ 2 < 1 ^ 2 := by rw [hC₀_norm_sq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg C₀) zero_le_one).mp hlt
  have hC₀_ne : C₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp [C₀] at h00
  have hM_herm : M.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> simp [M, B, A₀, C₀]
  have hdiag : ∀ i : Fin 2, (B i i).PosDef := fun i ↦ by
    simpa [B] using hA₀_pd
  have hdom : IsBlockStrictSpectralDiagDominant B := by
    intro i
    refine ⟨(hdiag i).isUnit, ?_⟩
    fin_cases i
    · have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖B 0 j‖ = ‖C₀‖ := by
        simp [B, Fin.univ_succ]
      simpa [B, hA₀_inv_norm, hsum] using hC₀_lt_one
    · have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖B 1 j‖ = ‖C₀‖ := by
        simp [B, Fin.univ_succ]
      simpa [B, hA₀_inv_norm, hsum] using hC₀_lt_one
  have hM_pd : M.PosDef := hdom.posDef_ofSigmaBlocks_of_posDef_diag hM_herm hdiag
  have hrow0 : |M ⟨0, 0⟩ ⟨0, 0⟩| ≤ ∑ s ∈ Finset.univ.erase ⟨0, 0⟩, |M ⟨0, 0⟩ s| := by
    have hsum : ∑ s ∈ Finset.univ.erase (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2), |M ⟨0, 0⟩ s| =
        |M ⟨0, 0⟩ ⟨0, 1⟩| + |M ⟨0, 0⟩ ⟨1, 0⟩| + |M ⟨0, 0⟩ ⟨1, 1⟩| := by
      have huniv :
          (Finset.univ.erase (⟨0, 0⟩ : Σ _ : Fin 2, Fin 2)) =
            {⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩} := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    rw [hsum]
    simp only [M, ofSigmaBlocks_apply, B, A₀, C₀, ↓reduceIte, Fin.reduceEq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨by simpa [B] using hC₀_ne, hM_herm, hdiag, hdom, hM_pd, hM_pd.isUnit, ⟨⟨0, 0⟩, hrow0⟩⟩

/-- **Ostrowski congruence and block-dominance threshold sharpness witness (`Fin 2`)**:
1. Taking `A = 1` and `C = diagonal ![2, 1]` on `Fin 2` yields `λ_min(Cᴴ * A * C) = 1 =
   λ_min(A) * λ_min(Cᴴ * C) < 4 = λ_min(A) * ‖C‖ ^ 2 = λ_max(Cᴴ * A * C)`, showing `λ_min` in
   congruence strictly tracks `λ_min(Cᴴ * C)` rather than `‖C‖ ^ 2`.
2. Taking the `Fin 2` block matrix with `Fin 1` blocks `B₀ i j = 1` gives a Hermitian matrix with
   positive-definite diagonal blocks satisfying weak block spectral diagonal dominance with
   equality (`∑ j ≠ i, ‖B₀ i j‖ = 1 = ‖(B₀ i i)⁻¹‖⁻¹`), while failing strict dominance, unit
   invertibility, and positive definiteness. -/
theorem ostrowski_congruence_sharpness_witness_fin_two :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := 1
     let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
     ∃ (hA : A.PosSemidef),
       hA.isHermitian.minEigenvalue = 1 ∧ ‖C‖ ^ 2 = 4 ∧
       (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue = 1 ∧
       (hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue =
         hA.isHermitian.minEigenvalue *
           (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue ∧
       (hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue <
         hA.isHermitian.minEigenvalue * ‖C‖ ^ 2 ∧
       (hA.conjTranspose_mul_mul_same C).isHermitian.maxEigenvalue =
         hA.isHermitian.maxEigenvalue * ‖C‖ ^ 2) ∧
    (let B₀ : ∀ _ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
     (ofSigmaBlocks B₀).IsHermitian ∧ (∀ i : Fin 2, (B₀ i i).PosDef) ∧
       IsBlockSpectralDiagDominant B₀ ∧ ¬ IsBlockStrictSpectralDiagDominant B₀ ∧
       ¬ IsUnit (ofSigmaBlocks B₀) ∧ ¬ (ofSigmaBlocks B₀).PosDef) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set A : Matrix (Fin 2) (Fin 2) ℝ := 1
    set C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    have hA : A.PosSemidef := PosSemidef.one
    have hAmin : hA.isHermitian.minEigenvalue = 1 :=
      (hA.isHermitian.minEigenvalue_congr rfl isHermitian_one).trans IsHermitian.minEigenvalue_one
    have hAmax : hA.isHermitian.maxEigenvalue = 1 :=
      (maxEigenvalue_congr rfl hA.isHermitian isHermitian_one).trans IsHermitian.maxEigenvalue_one
    have hCnorm : ‖C‖ = 2 := by
      rw [l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_) ?_
      · fin_cases i <;> simp
      · simpa using norm_le_pi_norm (![(2 : ℝ), 1]) 0
    have hCnorm_sq : ‖C‖ ^ 2 = 4 := by rw [hCnorm]; norm_num
    have hCC_eq : Cᴴ * C = diagonal ![4, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hCC_symm : (Cᴴ * C).IsSymm := by
      rw [hCC_eq]; exact isSymm_diagonal _
    have hCC_min : (posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue = 1 := by
      have htr : (Cᴴ * C).trace = 5 := by rw [hCC_eq]; simp; norm_num
      have hdet : (Cᴴ * C).det = 4 := by rw [hCC_eq]; simp
      have hsq : Real.sqrt (5 ^ 2 - 4 * 4) = 3 := by
        rw [show (5 : ℝ) ^ 2 - 4 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [(posSemidef_conjTranspose_mul_self C).isHermitian.minEigenvalue_congr rfl
        (isHermitian_iff_isSymm.mpr hCC_symm),
        minEigenvalue_fin_two_of_isSymm hCC_symm, htr, hdet, hsq]
      norm_num
    have hCC_max : (posSemidef_conjTranspose_mul_self C).isHermitian.maxEigenvalue = 4 := by
      have htr : (Cᴴ * C).trace = 5 := by rw [hCC_eq]; simp; norm_num
      have hdet : (Cᴴ * C).det = 4 := by rw [hCC_eq]; simp
      have hsq : Real.sqrt (5 ^ 2 - 4 * 4) = 3 := by
        rw [show (5 : ℝ) ^ 2 - 4 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [maxEigenvalue_congr rfl (posSemidef_conjTranspose_mul_self C).isHermitian
        (isHermitian_iff_isSymm.mpr hCC_symm),
        maxEigenvalue_fin_two_of_isSymm hCC_symm, htr, hdet, hsq]
      norm_num
    have hCAC_eq : Cᴴ * A * C = Cᴴ * C := by simp [A]
    have hCAC_min : (hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue = 1 :=
      ((hA.conjTranspose_mul_mul_same C).isHermitian.minEigenvalue_congr hCAC_eq
        (posSemidef_conjTranspose_mul_self C).isHermitian).trans hCC_min
    have hCAC_max : (hA.conjTranspose_mul_mul_same C).isHermitian.maxEigenvalue = 4 :=
      (maxEigenvalue_congr hCAC_eq (hA.conjTranspose_mul_mul_same C).isHermitian
        (posSemidef_conjTranspose_mul_self C).isHermitian).trans hCC_max
    refine ⟨hA, hAmin, hCnorm_sq, hCC_min, ?_, ?_, ?_⟩
    · rw [hCAC_min, hAmin, hCC_min, mul_one]
    · rw [hCAC_min, hAmin, hCnorm_sq]; norm_num
    · rw [hCAC_max, hAmax, hCnorm_sq, one_mul]
  · dsimp only
    set B₀ : ∀ _ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    have hM_herm : (ofSigmaBlocks B₀).IsHermitian := by
      rw [isHermitian_iff_isSymm]
      ext ⟨i, u⟩ ⟨j, v⟩
      fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> simp [B₀]
    have hdiag : ∀ i : Fin 2, (B₀ i i).PosDef := fun _ ↦ PosDef.one
    have hinv1 : ‖((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)‖⁻¹ = 1 := by
      rw [inv_one, l2_opNorm_one_self, inv_one]
    have hdom : IsBlockSpectralDiagDominant B₀ := by
      intro i
      refine ⟨isUnit_one, ?_⟩
      fin_cases i <;> dsimp
      · have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖B₀ 0 j‖ = 1 := by
          simp [B₀, Fin.univ_succ]
        rw [hsum, show B₀ 0 0 = 1 from rfl, hinv1]
      · have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖B₀ 1 j‖ = 1 := by
          simp [B₀, Fin.univ_succ]
        rw [hsum, show B₀ 1 1 = 1 from rfl, hinv1]
    have hnot_strict : ¬ IsBlockStrictSpectralDiagDominant B₀ := by
      intro hs
      have h0 := (hs 0).2
      have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖B₀ 0 j‖ = 1 := by
        simp [B₀, Fin.univ_succ]
      rw [hsum, show B₀ 0 0 = 1 from rfl, hinv1] at h0
      exact lt_irrefl 1 h0
    have hnot_unit : ¬ IsUnit (ofSigmaBlocks B₀) := by
      intro hu
      let x : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        have hx0 := congrFun h0 ⟨0, 0⟩
        simp [x] at hx0
      have hmul : (ofSigmaBlocks B₀) *ᵥ x = 0 := by
        ext ⟨i, u⟩
        fin_cases i <;> fin_cases u <;>
          simp [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, B₀, x]
      have hinj := mulVec_injective_of_isUnit hu
      exact hx_ne (hinj (hmul.trans (mulVec_zero _).symm))
    exact ⟨hM_herm, hdiag, hdom, hnot_strict, hnot_unit, fun hpd ↦ hnot_unit hpd.isUnit⟩

end Witnesses

end Matrix
