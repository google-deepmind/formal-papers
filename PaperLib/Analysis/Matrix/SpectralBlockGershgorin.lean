module

public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Block Gershgorin Localization and Schur Norm Invertibility

This module formalizes the Euclidean spectral-norm block Gershgorin localization theorem of
Echeverría–Liesen–Nabben and the resulting block diagonal-dominance and `2 × 2` block Schur
complement nonsingularity criteria over `RCLike` scalar fields (`ℝ` and `ℂ`), using the induced
Euclidean operator norm (`Matrix.Norms.L2Operator`):

1. **Spectral block Gershgorin regions**: `Matrix.spectralBlockGershgorinSet B i`, collecting
   scalars `μ : 𝕜` for which either `B i i - μ • 1` fails to be invertible or
   `1 ≤ ∑ j ≠ i, ‖(B i i - μ • 1)⁻¹ * B i j‖`.
2. **Spectral localization (`Matrix.ofSigmaBlocks`)**: every eigenvalue, every characteristic
   polynomial root, and the entire spectrum of `Matrix.ofSigmaBlocks B` lie in
   `⋃ i, Matrix.spectralBlockGershgorinSet B i`.
3. **Spectral block diagonal-dominance nonsingularity**: left-inverse and right-inverse strict
   block diagonal dominance criteria guaranteeing `IsUnit (Matrix.ofSigmaBlocks B)`.
4. **`2 × 2` block Schur spectral-norm nonsingularity**: sharp product and individual-norm bounds
   on `A⁻¹ * B`, `D⁻¹ * C` (and conjugate-dual `C * A⁻¹`, `B * D⁻¹`) ensuring
   `IsUnit (Matrix.fromBlocks A B C D)`.
5. **Concrete examples and sharpness**: an explicit non-diagonal `2 × 2` block nonsingular
   example and a singular counterexample showing that replacing `A⁻¹ * B` and `D⁻¹ * C` by
   `A⁻¹ * C` and `D⁻¹ * B` breaks invertibility.

## Main declarations

- `Matrix.spectralBlockGershgorinSet`, `Matrix.spectralBlockGershgorinSet_def`,
  `Matrix.mem_spectralBlockGershgorinSet_iff`.
- `Matrix.exists_mem_spectralBlockGershgorinSet_of_mulVec_eq_smul`,
  `Matrix.exists_mem_spectralBlockGershgorinSet_of_hasEigenvalue`,
  `Matrix.isRoot_charpoly_mem_iUnion_spectralBlockGershgorinSet`,
  `Matrix.spectrum_subset_iUnion_spectralBlockGershgorinSet`.
- `Matrix.isUnit_ofSigmaBlocks_of_sum_l2_opNorm_inv_mul_lt_one`,
  `Matrix.isUnit_ofSigmaBlocks_of_sum_l2_opNorm_mul_inv_lt_one`.
- `Matrix.isUnit_fromBlocks_of_l2_opNorm_inv_mul_prod_lt_one`,
  `Matrix.isUnit_fromBlocks_of_l2_opNorm_inv_mul_lt_one`,
  `Matrix.isUnit_fromBlocks_of_l2_opNorm_mul_inv_prod_lt_one`,
  `Matrix.isUnit_fromBlocks_of_l2_opNorm_mul_inv_lt_one`.
- `Matrix.exists_isUnit_fromBlocks_l2_opNorm_lt_one`,
  `Matrix.exists_not_isUnit_fromBlocks_l2_opNorm_inv_mul_swap_lt_one`.

## References

* Samuel Talkington, Santiago Grijalva, *Phase Retrieval via Model-Free Power Flow Jacobian
  Recovery*, arXiv:2305.09661 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Spectral block Gershgorin sets and localization -/

section SpectralBlockGershgorin

open scoped Matrix.Norms.L2Operator

variable {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]
variable {ρ : α → Type*} [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]

/-- The `i`-th spectral block Gershgorin region of `B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜`,
consisting of scalars `μ : 𝕜` for which either `B i i - μ • 1` is non-invertible or
`1 ≤ ∑ j ≠ i, ‖(B i i - μ • 1)⁻¹ * B i j‖` in the Euclidean operator norm. -/
noncomputable def spectralBlockGershgorinSet
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (i : α) : Set 𝕜 :=
  { μ : 𝕜 | ¬ IsUnit (B i i - μ • 1) ∨
    1 ≤ ∑ j ∈ Finset.univ.erase i, ‖(B i i - μ • 1)⁻¹ * B i j‖ }

/-- Definitional unfolding of `Matrix.spectralBlockGershgorinSet`. -/
theorem spectralBlockGershgorinSet_def
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (i : α) :
    spectralBlockGershgorinSet B i =
      { μ : 𝕜 | ¬ IsUnit (B i i - μ • 1) ∨
        1 ≤ ∑ j ∈ Finset.univ.erase i, ‖(B i i - μ • 1)⁻¹ * B i j‖ } := by
  rfl

/-- Membership characterization for `Matrix.spectralBlockGershgorinSet`. -/
@[simp, grind =]
theorem mem_spectralBlockGershgorinSet_iff
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {i : α} {μ : 𝕜} :
    μ ∈ spectralBlockGershgorinSet B i ↔
      ¬ IsUnit (B i i - μ • 1) ∨
        1 ≤ ∑ j ∈ Finset.univ.erase i, ‖(B i i - μ • 1)⁻¹ * B i j‖ := by
  rfl

omit [DecidableEq α] [∀ i, DecidableEq (ρ i)] in
private theorem mulVec_ofSigmaBlocks_block
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (v : (Σ i, ρ i) → 𝕜) (i : α) :
    (fun r : ρ i ↦ ((ofSigmaBlocks B) *ᵥ v) ⟨i, r⟩) =
      ∑ j : α, B i j *ᵥ (fun s : ρ j ↦ v ⟨j, s⟩) := by
  ext r
  simp only [mulVec, dotProduct, ofSigmaBlocks_apply, Finset.sum_apply, Fintype.sum_sigma]

/-- **Echeverría–Liesen–Nabben spectral block Gershgorin localization (eigenvector form)**:
if `v ≠ 0` satisfies `(ofSigmaBlocks B) *ᵥ v = μ • v`, then `μ` belongs to
`spectralBlockGershgorinSet B i` for some block index `i : α`. -/
theorem exists_mem_spectralBlockGershgorinSet_of_mulVec_eq_smul
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {v : (Σ i, ρ i) → 𝕜} {μ : 𝕜}
    (hv : (ofSigmaBlocks B) *ᵥ v = μ • v) (hv_ne : v ≠ 0) :
    ∃ i : α, μ ∈ spectralBlockGershgorinSet B i := by
  have hnonempty : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv_ne (funext fun ⟨i, _⟩ ↦ (h.false i).elim)
  let x : ∀ j : α, EuclideanSpace 𝕜 (ρ j) := fun j ↦ WithLp.toLp 2 (fun r ↦ v ⟨j, r⟩)
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : α ↦ ‖x j‖) Finset.univ_nonempty
  have hxi_pos : 0 < ‖x i‖ := by
    by_contra hle
    have hxi0 : ‖x i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv_ne
    ext ⟨j, r⟩
    have hxj0 : ‖x j‖ = 0 :=
      le_antisymm ((hi_max j (Finset.mem_univ j)).trans hxi0.le) (norm_nonneg _)
    have hxj : x j = 0 := norm_eq_zero.mp hxj0
    exact congrArg (fun u : EuclideanSpace 𝕜 (ρ j) ↦ u.ofLp r) hxj
  by_cases hunit : IsUnit (B i i - μ • (1 : Matrix (ρ i) (ρ i) 𝕜))
  · refine ⟨i, mem_spectralBlockGershgorinSet_iff.mpr (Or.inr ?_)⟩
    set D : Matrix (ρ i) (ρ i) 𝕜 := B i i - μ • 1
    have hblock_eq :
        D *ᵥ (x i).ofLp = - ∑ j ∈ Finset.univ.erase i, B i j *ᵥ (x j).ofLp := by
      have hrow_i : ∑ j : α, B i j *ᵥ (x j).ofLp = μ • (x i).ofLp := by
        rw [← mulVec_ofSigmaBlocks_block B v i, hv]
        rfl
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow_i
      rw [show D = B i i - μ • 1 from rfl, sub_mulVec, smul_mulVec, one_mulVec]
      refine eq_neg_of_add_eq_zero_left ?_
      calc
        (B i i *ᵥ (x i).ofLp - μ • (x i).ofLp) +
            ∑ j ∈ Finset.univ.erase i, B i j *ᵥ (x j).ofLp
          = (B i i *ᵥ (x i).ofLp + ∑ j ∈ Finset.univ.erase i, B i j *ᵥ (x j).ofLp) -
              μ • (x i).ofLp := by abel
        _ = 0 := sub_eq_zero.mpr hrow_i
    have hxi_eq :
        (x i).ofLp = - ∑ j ∈ Finset.univ.erase i, (D⁻¹ * B i j) *ᵥ (x j).ofLp := by
      have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D ((isUnit_iff_isUnit_det D).mp hunit)
      calc
        (x i).ofLp = (D⁻¹ * D) *ᵥ (x i).ofLp := by rw [hinv, one_mulVec]
        _ = D⁻¹ *ᵥ (D *ᵥ (x i).ofLp) := (Matrix.mulVec_mulVec _ D⁻¹ D).symm
        _ = D⁻¹ *ᵥ (- ∑ j ∈ Finset.univ.erase i, B i j *ᵥ (x j).ofLp) := by rw [hblock_eq]
        _ = - (D⁻¹ *ᵥ ∑ j ∈ Finset.univ.erase i, B i j *ᵥ (x j).ofLp) := Matrix.mulVec_neg _ _
        _ = - ∑ j ∈ Finset.univ.erase i, D⁻¹ *ᵥ (B i j *ᵥ (x j).ofLp) := by
          rw [Matrix.mulVec_sum]
        _ = - ∑ j ∈ Finset.univ.erase i, (D⁻¹ * B i j) *ᵥ (x j).ofLp := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec_mulVec]
    let e : (ρ i → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (ρ i) :=
      (EuclideanSpace.equiv (ρ i) 𝕜).symm.toLinearEquiv
    have hxi_lp : x i = - ∑ j ∈ Finset.univ.erase i,
        (EuclideanSpace.equiv (ρ i) 𝕜).symm ((D⁻¹ * B i j) *ᵥ (x j).ofLp) := by
      have hcongr := congrArg e hxi_eq
      simpa [e, x, map_neg, map_sum] using hcongr
    have hbound : 1 * ‖x i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖D⁻¹ * B i j‖) * ‖x i‖ := by
      calc
        1 * ‖x i‖ = ‖x i‖ := one_mul _
        _ = ‖∑ j ∈ Finset.univ.erase i,
              (EuclideanSpace.equiv (ρ i) 𝕜).symm ((D⁻¹ * B i j) *ᵥ (x j).ofLp)‖ := by
          rw [hxi_lp, norm_neg]
        _ ≤ ∑ j ∈ Finset.univ.erase i,
              ‖(EuclideanSpace.equiv (ρ i) 𝕜).symm ((D⁻¹ * B i j) *ᵥ (x j).ofLp)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖D⁻¹ * B i j‖ * ‖x j‖ :=
          Finset.sum_le_sum fun j _ ↦ (D⁻¹ * B i j).l2_opNorm_mulVec (x j)
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖D⁻¹ * B i j‖ * ‖x i‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, ‖D⁻¹ * B i j‖) * ‖x i‖ :=
          (Finset.sum_mul _ _ _).symm
    exact le_of_mul_le_mul_right hbound hxi_pos
  · exact ⟨i, mem_spectralBlockGershgorinSet_iff.mpr (Or.inl hunit)⟩

/-- **Echeverría–Liesen–Nabben spectral block Gershgorin localization (eigenvalue form)**:
every eigenvalue `μ : 𝕜` of `(Matrix.ofSigmaBlocks B).mulVecLin` lies in
`Matrix.spectralBlockGershgorinSet B i` for some `i : α`. -/
theorem exists_mem_spectralBlockGershgorinSet_of_hasEigenvalue
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (ofSigmaBlocks B).mulVecLin μ) :
    ∃ i : α, μ ∈ spectralBlockGershgorinSet B i := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : (ofSigmaBlocks B) *ᵥ v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hv.left
  exact exists_mem_spectralBlockGershgorinSet_of_mulVec_eq_smul hv_eq hv.right

/-- **Echeverría–Liesen–Nabben spectral block Gershgorin localization (characteristic polynomial
root form)**: every root `μ : 𝕜` of `(Matrix.ofSigmaBlocks B).charpoly` belongs to
`⋃ i, Matrix.spectralBlockGershgorinSet B i`. -/
theorem isRoot_charpoly_mem_iUnion_spectralBlockGershgorinSet
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {μ : 𝕜}
    (hμ : (ofSigmaBlocks B).charpoly.IsRoot μ) :
    μ ∈ ⋃ i : α, spectralBlockGershgorinSet B i := by
  have hmem_spec : μ ∈ spectrum 𝕜 (ofSigmaBlocks B).mulVecLin := by
    rw [(ofSigmaBlocks B).spectrum_mulVecLin]
    exact (ofSigmaBlocks B).mem_spectrum_iff_isRoot_charpoly.mpr hμ
  exact Set.mem_iUnion.mpr
    (exists_mem_spectralBlockGershgorinSet_of_hasEigenvalue
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem_spec))

/-- **Echeverría–Liesen–Nabben spectral block Gershgorin localization (spectrum inclusion)**:
`spectrum 𝕜 (Matrix.ofSigmaBlocks B) ⊆ ⋃ i, Matrix.spectralBlockGershgorinSet B i`. -/
theorem spectrum_subset_iUnion_spectralBlockGershgorinSet
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) :
    spectrum 𝕜 (ofSigmaBlocks B) ⊆ ⋃ i : α, spectralBlockGershgorinSet B i := by
  intro μ hμ
  rw [← (ofSigmaBlocks B).spectrum_mulVecLin] at hμ
  exact Set.mem_iUnion.mpr
    (exists_mem_spectralBlockGershgorinSet_of_hasEigenvalue
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ))

/-! ### 2. Spectral block diagonal dominance invertibility -/

/-- **Left-inverse spectral block diagonal dominance**: if every diagonal block `B i i` is
invertible and `∑ j ≠ i, ‖(B i i)⁻¹ * B i j‖ < 1` for every `i : α`, then
`Matrix.ofSigmaBlocks B` is invertible. -/
theorem isUnit_ofSigmaBlocks_of_sum_l2_opNorm_inv_mul_lt_one
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜}
    (hdiag : ∀ i : α, IsUnit (B i i))
    (hdom : ∀ i : α, ∑ j ∈ Finset.univ.erase i, ‖(B i i)⁻¹ * B i j‖ < 1) :
    IsUnit (ofSigmaBlocks B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  by_contra hinj
  have hex : ∃ v : (Σ i, ρ i) → 𝕜, (ofSigmaBlocks B) *ᵥ v = (0 : 𝕜) • v ∧ v ≠ 0 := by
    obtain ⟨v₁, v₂, hv_eq, hv_ne⟩ := Function.not_injective_iff.mp hinj
    refine ⟨v₁ - v₂, ?_, sub_ne_zero.mpr hv_ne⟩
    rw [Matrix.mulVec_sub, hv_eq, sub_self, zero_smul]
  obtain ⟨v, hv, hv_ne⟩ := hex
  obtain ⟨i, hi⟩ := exists_mem_spectralBlockGershgorinSet_of_mulVec_eq_smul hv hv_ne
  rw [mem_spectralBlockGershgorinSet_iff, zero_smul, sub_zero] at hi
  rcases hi with hnot | hge
  · exact hnot (hdiag i)
  · exact not_lt_of_ge hge (hdom i)

/-- **Right-inverse spectral block diagonal dominance**: if every diagonal block `B i i` is
invertible and `∑ j ≠ i, ‖B j i * (B i i)⁻¹‖ < 1` for every `i : α`, then
`Matrix.ofSigmaBlocks B` is invertible. -/
theorem isUnit_ofSigmaBlocks_of_sum_l2_opNorm_mul_inv_lt_one
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜}
    (hdiag : ∀ i : α, IsUnit (B i i))
    (hdom : ∀ i : α, ∑ j ∈ Finset.univ.erase i, ‖B j i * (B i i)⁻¹‖ < 1) :
    IsUnit (ofSigmaBlocks B) := by
  let B' : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜 := fun i j ↦ (B j i)ᴴ
  have hconj : (ofSigmaBlocks B)ᴴ = ofSigmaBlocks B' := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rfl
  rw [← Matrix.isUnit_conjTranspose, hconj]
  refine isUnit_ofSigmaBlocks_of_sum_l2_opNorm_inv_mul_lt_one
    (fun i ↦ (Matrix.isUnit_conjTranspose (B i i)).mpr (hdiag i)) fun i ↦ ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖(B' i i)⁻¹ * B' i j‖ =
      ∑ j ∈ Finset.univ.erase i, ‖B j i * (B i i)⁻¹‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ‖(B' i i)⁻¹ * B' i j‖ = ‖((B i i)⁻¹)ᴴ * (B j i)ᴴ‖ := by
        simp [B', Matrix.conjTranspose_nonsing_inv]
      _ = ‖(B j i * (B i i)⁻¹)ᴴ‖ := by rw [← Matrix.conjTranspose_mul]
      _ = ‖B j i * (B i i)⁻¹‖ := Matrix.l2_opNorm_conjTranspose _
  rw [hsum]
  exact hdom i

end SpectralBlockGershgorin

/-! ### 3. `2 × 2` block Schur spectral-norm nonsingularity -/

section BlockSchurNonsingularity

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem isUnit_one_sub_of_l2_opNorm_lt_one
    {M : Matrix n n 𝕜} (hM : ‖M‖ < 1) : IsUnit (1 - M) := by
  have hT : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M‖ < 1 := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using hM
  have hu : IsUnit (1 - Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M) :=
    _root_.isUnit_one_sub_of_norm_lt_one hT
  have hmap :
      (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm
          (1 - Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M) = 1 - M := by
    simp
  simpa [hmap] using hu.map (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm

/-- **`2 × 2` block Schur spectral-norm nonsingularity (left-inverse product bound)**: if `A` and
`D` are invertible and `‖A⁻¹ * B‖ * ‖D⁻¹ * C‖ < 1`, then `Matrix.fromBlocks A B C D` is
invertible. -/
theorem isUnit_fromBlocks_of_l2_opNorm_inv_mul_prod_lt_one
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n m 𝕜} {D : Matrix n n 𝕜}
    (hA : IsUnit A) (hD : IsUnit D) (hnorm : ‖A⁻¹ * B‖ * ‖D⁻¹ * C‖ < 1) :
    IsUnit (fromBlocks A B C D) := by
  cases hA.nonempty_invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv]
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hD)
  have hfac : D - C * A⁻¹ * B = D * (1 - (D⁻¹ * C) * (A⁻¹ * B)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc D D⁻¹ C, hDDinv, Matrix.one_mul, Matrix.mul_assoc]
  rw [hfac]
  refine hD.mul (isUnit_one_sub_of_l2_opNorm_lt_one ?_)
  calc
    ‖(D⁻¹ * C) * (A⁻¹ * B)‖ ≤ ‖D⁻¹ * C‖ * ‖A⁻¹ * B‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖A⁻¹ * B‖ * ‖D⁻¹ * C‖ := mul_comm _ _
    _ < 1 := hnorm

/-- **`2 × 2` block Schur spectral-norm nonsingularity (left-inverse unit bounds)**: if `A` and
`D` are invertible with `‖A⁻¹ * B‖ < 1` and `‖D⁻¹ * C‖ < 1`, then `Matrix.fromBlocks A B C D`
is invertible. -/
theorem isUnit_fromBlocks_of_l2_opNorm_inv_mul_lt_one
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n m 𝕜} {D : Matrix n n 𝕜}
    (hA : IsUnit A) (hD : IsUnit D) (hAB : ‖A⁻¹ * B‖ < 1) (hDC : ‖D⁻¹ * C‖ < 1) :
    IsUnit (fromBlocks A B C D) := by
  refine isUnit_fromBlocks_of_l2_opNorm_inv_mul_prod_lt_one hA hD ?_
  calc
    ‖A⁻¹ * B‖ * ‖D⁻¹ * C‖ ≤ 1 * ‖D⁻¹ * C‖ :=
      mul_le_mul_of_nonneg_right hAB.le (norm_nonneg _)
    _ = ‖D⁻¹ * C‖ := one_mul _
    _ < 1 := hDC

/-- **`2 × 2` block Schur spectral-norm nonsingularity (right-inverse product bound)**: if `A` and
`D` are invertible and `‖C * A⁻¹‖ * ‖B * D⁻¹‖ < 1`, then `Matrix.fromBlocks A B C D` is
invertible. -/
theorem isUnit_fromBlocks_of_l2_opNorm_mul_inv_prod_lt_one
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n m 𝕜} {D : Matrix n n 𝕜}
    (hA : IsUnit A) (hD : IsUnit D) (hnorm : ‖C * A⁻¹‖ * ‖B * D⁻¹‖ < 1) :
    IsUnit (fromBlocks A B C D) := by
  rw [← Matrix.isUnit_conjTranspose, Matrix.fromBlocks_conjTranspose]
  refine isUnit_fromBlocks_of_l2_opNorm_inv_mul_prod_lt_one
    ((Matrix.isUnit_conjTranspose A).mpr hA) ((Matrix.isUnit_conjTranspose D).mpr hD) ?_
  have h1 : ‖(Aᴴ)⁻¹ * Cᴴ‖ = ‖C * A⁻¹‖ := by
    calc
      ‖(Aᴴ)⁻¹ * Cᴴ‖ = ‖(A⁻¹)ᴴ * Cᴴ‖ := by rw [Matrix.conjTranspose_nonsing_inv]
      _ = ‖(C * A⁻¹)ᴴ‖ := by rw [← Matrix.conjTranspose_mul]
      _ = ‖C * A⁻¹‖ := Matrix.l2_opNorm_conjTranspose _
  have h2 : ‖(Dᴴ)⁻¹ * Bᴴ‖ = ‖B * D⁻¹‖ := by
    calc
      ‖(Dᴴ)⁻¹ * Bᴴ‖ = ‖(D⁻¹)ᴴ * Bᴴ‖ := by rw [Matrix.conjTranspose_nonsing_inv]
      _ = ‖(B * D⁻¹)ᴴ‖ := by rw [← Matrix.conjTranspose_mul]
      _ = ‖B * D⁻¹‖ := Matrix.l2_opNorm_conjTranspose _
  rwa [h1, h2]

/-- **`2 × 2` block Schur spectral-norm nonsingularity (right-inverse unit bounds)**: if `A` and
`D` are invertible with `‖C * A⁻¹‖ < 1` and `‖B * D⁻¹‖ < 1`, then `Matrix.fromBlocks A B C D`
is invertible. -/
theorem isUnit_fromBlocks_of_l2_opNorm_mul_inv_lt_one
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n m 𝕜} {D : Matrix n n 𝕜}
    (hA : IsUnit A) (hD : IsUnit D) (hCA : ‖C * A⁻¹‖ < 1) (hBD : ‖B * D⁻¹‖ < 1) :
    IsUnit (fromBlocks A B C D) := by
  refine isUnit_fromBlocks_of_l2_opNorm_mul_inv_prod_lt_one hA hD ?_
  calc
    ‖C * A⁻¹‖ * ‖B * D⁻¹‖ ≤ 1 * ‖B * D⁻¹‖ :=
      mul_le_mul_of_nonneg_right hCA.le (norm_nonneg _)
    _ = ‖B * D⁻¹‖ := one_mul _
    _ < 1 := hBD

end BlockSchurNonsingularity

/-! ### 4. Concrete examples and sharpness -/

section Examples

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_singleEntry_fin_two (c : ℝ) (r₀ c₀ : Fin 2) :
    ‖Matrix.of (fun i j : Fin 2 ↦ if i = r₀ ∧ j = c₀ then c else 0)‖ ≤ ‖c‖ := by
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = r₀ ∧ j = c₀ then c else 0
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg c) (norm_nonneg x))).mp ?_
  have hMx : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x‖ ^ 2 =
      ‖c‖ ^ 2 * ‖x.ofLp c₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hentry : ∀ i : Fin 2,
        ‖((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x).ofLp i)‖ ^ 2 =
          if i = r₀ then ‖c‖ ^ 2 * ‖x.ofLp c₀‖ ^ 2 else 0 := by
      intro i
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      by_cases hi : i = r₀
      · subst hi
        simp [norm_mul, mul_pow]
      · simp [hi]
    simp_rw [hentry, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hx_bound : ‖x.ofLp c₀‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ c₀)
  calc
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x‖ ^ 2
      = ‖c‖ ^ 2 * ‖x.ofLp c₀‖ ^ 2 := hMx
    _ ≤ ‖c‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hx_bound (sq_nonneg _)
    _ = (‖c‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

/-- Explicit example of a non-diagonal `2 × 2` real block matrix `fromBlocks A B C D` with
`B ≠ 0`, `C ≠ 0`, invertible diagonal blocks `A, D`, `‖A⁻¹ * B‖ < 1`, `‖D⁻¹ * C‖ < 1`, and
`IsUnit (fromBlocks A B C D)`. -/
theorem exists_isUnit_fromBlocks_l2_opNorm_lt_one :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      B ≠ 0 ∧ C ≠ 0 ∧ IsUnit A ∧ IsUnit D ∧
        ‖A⁻¹ * B‖ < 1 ∧ ‖D⁻¹ * C‖ < 1 ∧ IsUnit (fromBlocks A B C D) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hBne : B ≠ 0 := by
    intro h
    have h01 : B 0 1 = 0 := congrFun₂ h 0 1
    simp [B] at h01
  have hCne : C ≠ 0 := one_ne_zero
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 4 := by
      simp [A]
      norm_num
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : D.det = 9 := by
      simp [D]
      norm_num
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hAinv : A⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp [A, Matrix.mul_apply, Matrix.one_apply]
  have hDinv : D⁻¹ = (1 / 3 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp [D, Matrix.mul_apply, Matrix.one_apply]
  have hAB : ‖A⁻¹ * B‖ < 1 := by
    have hmul : A⁻¹ * B =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by
      ext i j
      rw [hAinv, Matrix.smul_mul, Matrix.one_mul]
      simp [B]
    rw [hmul]
    calc
      ‖Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0)‖
        ≤ ‖(1 / 2 : ℝ)‖ := l2_opNorm_singleEntry_fin_two (1 / 2 : ℝ) 0 1
      _ = 1 / 2 := by norm_num
      _ < 1 := by norm_num
  have hDC : ‖D⁻¹ * C‖ < 1 := by
    have hmul : D⁻¹ * C = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hDinv]
      simp [C]
    rw [hmul, norm_smul]
    have h13 : ‖(1 / 3 : ℝ)‖ = 1 / 3 := by norm_num
    rw [h13]
    calc
      (1 / 3 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖
        ≤ (1 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)
      _ < 1 := by norm_num
  exact ⟨A, B, C, D, hBne, hCne, hA, hD, hAB, hDC,
    isUnit_fromBlocks_of_l2_opNorm_inv_mul_lt_one hA hD hAB hDC⟩

/-- Sharpness counterexample: swapping the off-diagonal factors in `A⁻¹ * B` and `D⁻¹ * C` breaks
block invertibility; there exist `2 × 2` real matrices `A, B, C, D` with `IsUnit A`, `IsUnit D`,
`‖A⁻¹ * C‖ < 1`, and `‖D⁻¹ * B‖ < 1` such that `Matrix.fromBlocks A B C D` is singular. -/
theorem exists_not_isUnit_fromBlocks_l2_opNorm_inv_mul_swap_lt_one :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A ∧ IsUnit D ∧ ‖A⁻¹ * C‖ < 1 ∧ ‖D⁻¹ * B‖ < 1 ∧
        ¬ IsUnit (fromBlocks A B C D) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 2 := by
      simp [A]
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : D.det = 2 := by
      simp [D]
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hAinv : A⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hDinv : D⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply]
  have hAC : ‖A⁻¹ * C‖ < 1 := by
    have hmul : A⁻¹ * C =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by
      ext i j
      rw [hAinv]
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
    rw [hmul]
    calc
      ‖Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0)‖
        ≤ ‖(1 / 2 : ℝ)‖ := l2_opNorm_singleEntry_fin_two (1 / 2 : ℝ) 0 1
      _ = 1 / 2 := by norm_num
      _ < 1 := by norm_num
  have hDB : ‖D⁻¹ * B‖ < 1 := by
    have hmul : D⁻¹ * B =
        Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0 := by
      ext i j
      rw [hDinv]
      fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
    rw [hmul]
    calc
      ‖Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0)‖
        ≤ ‖(1 / 2 : ℝ)‖ := l2_opNorm_singleEntry_fin_two (1 / 2 : ℝ) 1 0
      _ = 1 / 2 := by norm_num
      _ < 1 := by norm_num
  have hsing : ¬ IsUnit (fromBlocks A B C D) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro hinj
    let v : Fin 2 ⊕ Fin 2 → ℝ := fun p ↦ match p with
      | Sum.inl 1 => -1
      | Sum.inr 0 => 1
      | _ => 0
    have hv_mul : (fromBlocks A B C D) *ᵥ v = (fromBlocks A B C D) *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      ext p
      rcases p with i | i <;> fin_cases i <;>
        simp [v, fromBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, B, C, D]
    have hv0 : v = 0 := hinj hv_mul
    have h1 : v (Sum.inr 0) = 0 := congrFun hv0 (Sum.inr 0)
    simp [v] at h1
  exact ⟨A, B, C, D, hA, hD, hAC, hDB, hsing⟩

end Examples

end Matrix
