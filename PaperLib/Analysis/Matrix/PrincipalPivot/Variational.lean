module

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Variational Principles and Loewner Concavity of the Principal Pivot Transform

This module establishes the quadratic variational minimization characterizations, block-swapped
linear-system characterization, and Loewner concavity/monotonicity on fixed-kernel positive
semidefinite cones for the generalized Schur complement `Matrix.schurComplement₂₂`, the
signed principal pivot transform `Matrix.signedPrincipalPivot`, and the Moore–Penrose
pseudoinverse `Matrix.pinv` over any `RCLike` scalar field `𝕜`:

1. **Hermitian quadratic-form uniqueness**: `Matrix.IsHermitian.eq_of_re_dotProduct_eq`.
2. **Schur-complement variational principle**:
   `Matrix.quadForm_sumElim_eq_schurComplement₂₂_add`,
   `Matrix.isLeast_re_dotProduct_schurComplement₂₂`,
   `Matrix.mem_minimizers_schurComplement₂₂_iff`,
   `Matrix.minimizers_schurComplement₂₂_eq`,
   `Matrix.eq_schurComplement₂₂_of_isLeast_re_dotProduct`.
3. **Block-swapped linear system characterization and sharpness**:
   `Matrix.mulVec_sumElim_eq_sumElim_iff`, `Matrix.signedPrincipalPivot_mulVec_sumElim`,
   `Matrix.mulVec_particular_sol_eq`, `Matrix.exists_not_mulVec_sumElim_iff_of_notMem_range`.
4. **Signed principal pivot variational principle**:
   `Matrix.isLeast_re_dotProduct_signedPrincipalPivot`,
   `Matrix.mem_minimizers_signedPrincipalPivot_iff`,
   `Matrix.minimizers_signedPrincipalPivot_eq`,
   `Matrix.eq_signedPrincipalPivot_of_isLeast_re_dotProduct`.
5. **Fixed-kernel PSD Loewner concavity and monotonicity**:
   `Matrix.PosSemidef.ker_convex_combo_eq`, `Matrix.PosSemidef.mul_pinv_convex_combo_eq`,
   `Matrix.PosSemidef.signedPrincipalPivot_concave_of_ker_eq`,
   `Matrix.PosSemidef.schurComplement₂₂_concave_of_ker_eq`,
   `Matrix.PosSemidef.pinv_convex_of_ker_eq`,
   `Matrix.PosSemidef.signedPrincipalPivot_mono_of_ker_eq`.
6. **Singular PSD fixed-kernel witness**:
   `Matrix.exists_fin_one_two_singular_psd_variational_witness`.

## Main declarations

- `Matrix.IsHermitian.eq_of_re_dotProduct_eq`
- `Matrix.quadForm_sumElim_eq_schurComplement₂₂_add`,
  `Matrix.isLeast_re_dotProduct_schurComplement₂₂`,
  `Matrix.mem_minimizers_schurComplement₂₂_iff`,
  `Matrix.minimizers_schurComplement₂₂_eq`,
  `Matrix.eq_schurComplement₂₂_of_isLeast_re_dotProduct`
- `Matrix.mulVec_sumElim_eq_sumElim_iff`, `Matrix.signedPrincipalPivot_mulVec_sumElim`,
  `Matrix.mulVec_particular_sol_eq`, `Matrix.exists_not_mulVec_sumElim_iff_of_notMem_range`
- `Matrix.isLeast_re_dotProduct_signedPrincipalPivot`,
  `Matrix.mem_minimizers_signedPrincipalPivot_iff`,
  `Matrix.minimizers_signedPrincipalPivot_eq`,
  `Matrix.eq_signedPrincipalPivot_of_isLeast_re_dotProduct`
- `Matrix.PosSemidef.ker_convex_combo_eq`, `Matrix.PosSemidef.mul_pinv_convex_combo_eq`,
  `Matrix.PosSemidef.mul_pinv_convex_combo_eq_right`,
  `Matrix.PosSemidef.mul_pinv_convex_combo_eq_convex`,
  `Matrix.PosSemidef.signedPrincipalPivot_concave_of_ker_eq`,
  `Matrix.PosSemidef.schurComplement₂₂_concave_of_ker_eq`,
  `Matrix.PosSemidef.pinv_convex_of_ker_eq`,
  `Matrix.PosSemidef.signedPrincipalPivot_mono_of_ker_eq`
- `Matrix.exists_fin_one_two_singular_psd_variational_witness`

## References

* Kenneth Beard, Aaron Welters, *Matrix monotonicity and concavity of the principal pivot
  transform*, arXiv:2302.04293 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Hermitian Quadratic-Form Uniqueness -/

section HermitianQuadForm

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private theorem posSemidef_of_re_dotProduct_nonneg {D : Matrix m m 𝕜} (hD : D.IsHermitian)
    (h : ∀ x : m → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ D *ᵥ x)) : D.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hD fun x ↦
    RCLike.nonneg_iff.mpr ⟨h x, hD.im_star_dotProduct_mulVec_self x⟩

/-- Two Hermitian matrices with identical real quadratic forms are equal, including on empty
index types. -/
theorem IsHermitian.eq_of_re_dotProduct_eq {S T : Matrix m m 𝕜} (hS : S.IsHermitian)
    (hT : T.IsHermitian)
    (h : ∀ x : m → 𝕜, RCLike.re (star x ⬝ᵥ S *ᵥ x) = RCLike.re (star x ⬝ᵥ T *ᵥ x)) :
    S = T := by
  have hST : (S - T).PosSemidef := posSemidef_of_re_dotProduct_nonneg (hS.sub hT) fun x ↦ by
    rw [sub_mulVec, dotProduct_sub, map_sub, h x, sub_self]
  have hTS : (T - S).PosSemidef := posSemidef_of_re_dotProduct_nonneg (hT.sub hS) fun x ↦ by
    rw [sub_mulVec, dotProduct_sub, map_sub, h x, sub_self]
  exact le_antisymm (Matrix.le_iff.mpr hTS) (Matrix.le_iff.mpr hST)

end HermitianQuadForm

/-! ### 2. Schur-Complement Variational Minimization (`lem:an-pp-schur-min`) -/

section SchurMin

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private theorem IsHermitian.range_toBlocks₂₁_le_of_ker_le {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin) :
    LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin := by
  simpa only [hA.eq] using (ker_toBlocks₂₂_le_ker_toBlocks₁₂_iff_range_conjTranspose A).mp hker

private theorem posSemidef_re_dotProduct_eq_zero_iff_mem_ker {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ M *ᵥ v) = 0 ↔ v ∈ LinearMap.ker M.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, ← hM.dotProduct_mulVec_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  exact RCLike.ext (by simpa only [map_zero] using h)
    (by simpa only [map_zero] using hM.isHermitian.im_star_dotProduct_mulVec_self v)

/-- Aitken-factored quadratic-form identity for a Hermitian block matrix satisfying
`ker A.toBlocks₂₂.mulVecLin ≤ ker A.toBlocks₁₂.mulVecLin`. -/
theorem quadForm_sumElim_eq_schurComplement₂₂_add {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) (x₂ : n → 𝕜) :
    RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) =
      RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁) +
        RCLike.re (star (x₂ + A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) ⬝ᵥ
          A.toBlocks₂₂ *ᵥ (x₂ + A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁))) := by
  classical
  have hrange := hA.range_toBlocks₂₁_le_of_ker_le hker
  have haitken := eq_blockUpperShear_mul_fromBlocks_mul_blockLowerShear_of_ker_le_of_range_le
    hker hrange
  rcases isHermitian_fromBlocks_iff.mp (by rwa [fromBlocks_toBlocks]) with
    ⟨_, _, h21H, h22H⟩
  let L : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := blockLowerShear (A.toBlocks₂₂.pinv * A.toBlocks₂₁)
  have hLH : Lᴴ = blockUpperShear (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) := by
    dsimp only [L]
    simp only [blockLowerShear_def, blockUpperShear_def, fromBlocks_conjTranspose,
      conjTranspose_one, conjTranspose_zero, conjTranspose_mul, ← pinv_conjTranspose, h21H,
      h22H.eq]
  have hA_eq : A = Lᴴ * fromBlocks A.schurComplement₂₂ 0 0 A.toBlocks₂₂ * L := by
    rw [hLH]; exact haitken
  have hLvec : L *ᵥ Sum.elim x₁ x₂ =
      Sum.elim x₁ (x₂ + A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) := by
    dsimp only [L]
    rw [blockLowerShear_def, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero,
      mulVec_mulVec]
    congr 1; exact add_comm _ x₂
  have hdot :
      star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂ =
        star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁ +
          star (x₂ + A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) ⬝ᵥ
            A.toBlocks₂₂ *ᵥ (x₂ + A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) := by
    calc star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂
        = (star (Sum.elim x₁ x₂) ᵥ* Lᴴ) ⬝ᵥ
            (fromBlocks A.schurComplement₂₂ 0 0 A.toBlocks₂₂ *ᵥ (L *ᵥ Sum.elim x₁ x₂)) := by
          conv_lhs => rw [hA_eq]
          simp only [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec]
      _ = star (L *ᵥ Sum.elim x₁ x₂) ⬝ᵥ
            (fromBlocks A.schurComplement₂₂ 0 0 A.toBlocks₂₂ *ᵥ (L *ᵥ Sum.elim x₁ x₂)) := by
          rw [star_mulVec]
      _ = _ := by
          rw [hLvec, fromBlocks_mulVec, dotProduct_block]
          simp [Function.star_sumElim]
  rw [hdot, map_add]

/-- Variational minimization principle for `A.schurComplement₂₂`. -/
theorem isLeast_re_dotProduct_schurComplement₂₂ {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) :
    IsLeast
      {r : ℝ | ∃ x₂ : n → 𝕜, r = RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂)}
      (RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁)) := by
  refine ⟨⟨-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)), ?_⟩, ?_⟩
  · rw [quadForm_sumElim_eq_schurComplement₂₂_add hA hker]
    simp
  · rintro _ ⟨x₂, rfl⟩
    rw [quadForm_sumElim_eq_schurComplement₂₂_add hA hker]
    exact le_add_of_nonneg_right (h22.re_dotProduct_nonneg _)

/-- Characterization of minimizers achieving `A.schurComplement₂₂` in the quadratic variational
problem. -/
theorem mem_minimizers_schurComplement₂₂_iff {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) (x₂ : n → 𝕜) :
    RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) =
        RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁) ↔
      x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁))) ∈
        LinearMap.ker A.toBlocks₂₂.mulVecLin := by
  rw [quadForm_sumElim_eq_schurComplement₂₂_add hA hker, add_eq_left, sub_neg_eq_add]
  exact posSemidef_re_dotProduct_eq_zero_iff_mem_ker h22 _

/-- Affine-subspace description of the minimizer set for `A.schurComplement₂₂`. -/
theorem minimizers_schurComplement₂₂_eq {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) :
    {x₂ : n → 𝕜 | RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) =
        RCLike.re (star x₁ ⬝ᵥ A.schurComplement₂₂ *ᵥ x₁)} =
      Set.image (fun z ↦ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + z)
        (LinearMap.ker A.toBlocks₂₂.mulVecLin : Set (n → 𝕜)) := by
  ext x₂
  simp only [Set.mem_ofPred_eq, mem_minimizers_schurComplement₂₂_iff hA h22 hker, Set.mem_image,
    SetLike.mem_coe]
  refine ⟨fun h ↦ ⟨x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁))), h, ?_⟩, ?_⟩
  · abel
  · rintro ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_left] using hz

/-- Uniqueness of the Hermitian matrix representing the Schur-complement variational minimum. -/
theorem eq_schurComplement₂₂_of_isLeast_re_dotProduct {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    {S : Matrix m m 𝕜} (hS : S.IsHermitian)
    (hleast : ∀ x₁ : m → 𝕜, IsLeast
      {r : ℝ | ∃ x₂ : n → 𝕜,
        r = RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂)}
      (RCLike.re (star x₁ ⬝ᵥ S *ᵥ x₁))) :
    S = A.schurComplement₂₂ :=
  hS.eq_of_re_dotProduct_eq hA.schurComplement₂₂ fun x₁ ↦
    (hleast x₁).unique (isLeast_re_dotProduct_schurComplement₂₂ hA h22 hker x₁)

end SchurMin

/-! ### 3. Block-Swapped Linear System (`prop:an-pp-block-system`) -/

section BlockSystem

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Block-swapped linear system characterization under `ran A₂₁ ≤ ran A₂₂`, `ker A₂₂ ≤ ker A₁₂`,
and `y₂ ∈ ran A₂₂`. -/
theorem mulVec_sumElim_eq_sumElim_iff {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hrange : LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    {x₁ : m → 𝕜} {x₂ : n → 𝕜} {y₁ : m → 𝕜} {y₂ : n → 𝕜}
    (hy₂ : y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin) :
    A *ᵥ Sum.elim x₁ x₂ = Sum.elim y₁ y₂ ↔
      (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
          LinearMap.ker A.toBlocks₂₂.mulVecLin) ∧
        y₁ = A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂ := by
  have hrange_eq := range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hrange
  obtain ⟨z₂, hz₂⟩ := hy₂
  have hy₂_fix : A.toBlocks₂₂ *ᵥ (A.toBlocks₂₂.pinv *ᵥ y₂) = y₂ := by
    rw [← hz₂, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
  have hA_mul : A *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (A.toBlocks₁₁ *ᵥ x₁ + A.toBlocks₁₂ *ᵥ x₂)
        (A.toBlocks₂₁ *ᵥ x₁ + A.toBlocks₂₂ *ᵥ x₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_mulVec]
    simp
  have h22_u :
      A.toBlocks₂₂ *ᵥ
          (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂)) =
        A.toBlocks₂₁ *ᵥ x₁ + A.toBlocks₂₂ *ᵥ x₂ - y₂ := by
    rw [mulVec_sub, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, hrange_eq, hy₂_fix]
    abel
  have h12_u :
      A.toBlocks₁₂ *ᵥ
          (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂)) =
        A.toBlocks₁₁ *ᵥ x₁ + A.toBlocks₁₂ *ᵥ x₂ -
          (A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂) := by
    rw [schurComplement₂₂_def, sub_mulVec, Matrix.mul_assoc A.toBlocks₁₂, ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hA_mul]
  have helim : ∀ (u₁ : m → 𝕜) (u₂ : n → 𝕜),
      Sum.elim u₁ u₂ = Sum.elim y₁ y₂ ↔ u₁ = y₁ ∧ u₂ = y₂ := by
    intro u₁ u₂
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    · ext i; exact congrFun h (Sum.inl i)
    · ext i; exact congrFun h (Sum.inr i)
  rw [helim]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hker_u, hy1⟩ ↦ ?_⟩
  · have hker_u :
        x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
          LinearMap.ker A.toBlocks₂₂.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, h22_u, h2, sub_self]
    have h12_0 := hker hker_u
    rw [LinearMap.mem_ker, mulVecLin_apply, h12_u, h1, sub_eq_zero] at h12_0
    exact ⟨hker_u, h12_0⟩
  · have h2 : A.toBlocks₂₁ *ᵥ x₁ + A.toBlocks₂₂ *ᵥ x₂ = y₂ := by
      rw [LinearMap.mem_ker, mulVecLin_apply, h22_u, sub_eq_zero] at hker_u
      exact hker_u
    have h12_0 := hker hker_u
    rw [LinearMap.mem_ker, mulVecLin_apply, h12_u, sub_eq_zero] at h12_0
    exact ⟨h12_0.trans hy1.symm, h2⟩

/-- Action of `A.signedPrincipalPivot` on `Sum.elim x₁ y₂`, giving `(y₁⁰, -x₂⁰)`. -/
theorem signedPrincipalPivot_mulVec_sumElim (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜)
    (x₁ : m → 𝕜) (y₂ : n → 𝕜) :
    A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂ =
      Sum.elim (A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂)
        (-(-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂)) := by
  rw [signedPrincipalPivot_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, neg_mulVec]
  congr 1; abel

/-- The distinguished particular vector `Sum.elim x₁ x₂⁰` solves the block-swapped system. -/
theorem mulVec_particular_sol_eq {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hrange : LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin)
    (x₁ : m → 𝕜) {y₂ : n → 𝕜}
    (hy₂ : y₂ ∈ LinearMap.range A.toBlocks₂₂.mulVecLin) :
    A *ᵥ Sum.elim x₁ (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) =
      Sum.elim (A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂) y₂ := by
  have hrange_eq := range_mulVecLin_le_iff_mul_pinv_mul_eq_self.mp hrange
  obtain ⟨z₂, hz₂⟩ := hy₂
  have hy₂_fix : A.toBlocks₂₂ *ᵥ (A.toBlocks₂₂.pinv *ᵥ y₂) = y₂ := by
    rw [← hz₂, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
  conv_lhs => enter [1]; rw [← fromBlocks_toBlocks A]
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [schurComplement₂₂_def, sub_mulVec, Matrix.mul_assoc A.toBlocks₁₂, ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_add, mulVec_neg, ← mulVec_mulVec]
    abel
  · rw [mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, hrange_eq, hy₂_fix]
    abel

end BlockSystem

/-- Sharpness witness on `Fin 1 ⊕ Fin 1` (`rem:an-pp-block-system-sharp`): `y₂ ∈ ran A₂₂` cannot
be omitted in `mulVec_sumElim_eq_sumElim_iff`. -/
theorem exists_not_mulVec_sumElim_iff_of_notMem_range {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜) (x₁ x₂ y₁ y₂ : Fin 1 → 𝕜),
      LinearMap.range A.toBlocks₂₁.mulVecLin ≤ LinearMap.range A.toBlocks₂₂.mulVecLin ∧
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ∧
      y₂ ∉ LinearMap.range A.toBlocks₂₂.mulVecLin ∧
      (x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
          LinearMap.ker A.toBlocks₂₂.mulVecLin ∧
        y₁ = A.schurComplement₂₂ *ᵥ x₁ + (A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *ᵥ y₂) ∧
      A *ᵥ Sum.elim x₁ x₂ ≠ Sum.elim y₁ y₂ := by
  have h12 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).toBlocks₁₂ = 0 := rfl
  have h22 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜).toBlocks₂₂ = 0 := rfl
  refine ⟨0, 0, 0, 0, (fun _ ↦ 1), le_rfl, le_rfl, ?_, by simp [h12, h22], ?_⟩
  · rintro ⟨v, hv⟩; simpa [h22] using congrFun hv 0
  · intro h; simpa using congrFun h (Sum.inr 0)

/-! ### 4. Signed Principal Pivot Variational Minimization (`thm:an-pp-min-var`) -/

section SignedPrincipalPivotMin

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem ker_principalPivotLift_le {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin) :
    LinearMap.ker A.principalPivotLift.toBlocks₂₂.mulVecLin ≤
      LinearMap.ker A.principalPivotLift.toBlocks₁₂.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply, principalPivotLift_toBlocks₂₂] at hv
  rw [LinearMap.mem_ker, mulVecLin_apply, principalPivotLift_toBlocks₁₂, fromRows_mulVec,
    neg_mulVec, ← mulVec_mulVec, hv, mulVec_zero, neg_zero]
  have h12 : A.toBlocks₁₂ *ᵥ v = 0 := by
    have hv' : v ∈ LinearMap.ker A.toBlocks₂₂.mulVecLin := by
      rwa [LinearMap.mem_ker, mulVecLin_apply]
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using hker hv'
  rw [h12]
  ext (_ | _) <;> rfl

private theorem re_dotProduct_principalPivotLift {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (x₁ : m → 𝕜) (y₂ x₂ : n → 𝕜) :
    RCLike.re (star (Sum.elim (Sum.elim x₁ y₂) x₂) ⬝ᵥ
        A.principalPivotLift *ᵥ Sum.elim (Sum.elim x₁ y₂) x₂) =
      RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
        2 * RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) := by
  have h22H : A.toBlocks₂₂.IsHermitian :=
    (isHermitian_fromBlocks_iff.mp (by rwa [fromBlocks_toBlocks])).2.2.2
  have hproj : A.toBlocks₂₂.pinv * A.toBlocks₂₂ = A.toBlocks₂₂ * A.toBlocks₂₂.pinv :=
    h22H.isEP.eq.symm
  have hP_herm : (A.toBlocks₂₂ * A.toBlocks₂₂.pinv).IsHermitian := isHermitian_mul_pinv _
  have hsymm :
      star x₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ y₂ =
        star (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) :=
    (hP_herm.star_dotProduct_mulVec_comm y₂ x₂).symm
  have hA_quad :
      star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂ =
        star x₁ ⬝ᵥ (A.toBlocks₁₁ *ᵥ x₁ + A.toBlocks₁₂ *ᵥ x₂) +
          star x₂ ⬝ᵥ (A.toBlocks₂₁ *ᵥ x₁ + A.toBlocks₂₂ *ᵥ x₂) := by
    conv_lhs => enter [2, 1]; rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_mulVec, dotProduct_block]
    simp [Function.star_sumElim]
  have hlhs :
      star (Sum.elim (Sum.elim x₁ y₂) x₂) ⬝ᵥ
          A.principalPivotLift *ᵥ Sum.elim (Sum.elim x₁ y₂) x₂ =
        star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂ -
          (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂ +
            star (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)) := by
    rw [hA_quad, principalPivotLift_def, fromBlocks_mulVec, dotProduct_block]
    simp only [Function.star_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, fromBlocks_mulVec,
      fromRows_mulVec, fromCols_mulVec, dotProduct_block, zero_mulVec, add_zero, dotProduct_zero,
      neg_mulVec, dotProduct_neg, dotProduct_add, hproj, ← hsymm]
    abel
  have hre_conj : ∀ z : 𝕜, RCLike.re (z + star z) = 2 * RCLike.re z := fun z ↦ by
    rw [map_add, RCLike.star_def, RCLike.conj_re, two_mul]
  rw [hlhs, map_sub, hre_conj]

private theorem principalPivotLift_pinv_mulVec {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (x₁ : m → 𝕜) (y₂ : n → 𝕜) :
    -(A.principalPivotLift.toBlocks₂₂.pinv *ᵥ
        (A.principalPivotLift.toBlocks₂₁ *ᵥ Sum.elim x₁ y₂)) =
      -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ := by
  rw [principalPivotLift_toBlocks₂₂, principalPivotLift_toBlocks₂₁, fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, mulVec_add, mulVec_neg,
    mulVec_mulVec]
  rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  abel

/-- Variational minimization principle for `A.signedPrincipalPivot`. -/
theorem isLeast_re_dotProduct_signedPrincipalPivot {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) (y₂ : n → 𝕜) :
    IsLeast
      {r : ℝ | ∃ x₂ : n → 𝕜,
        r = (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)}
      ((1 / 2 : ℝ) *
        RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)) := by
  have h22' : A.principalPivotLift.toBlocks₂₂.PosSemidef := by
    rwa [principalPivotLift_toBlocks₂₂]
  have hleast := isLeast_re_dotProduct_schurComplement₂₂ hA.principalPivotLift h22'
    (ker_principalPivotLift_le hker) (Sum.elim x₁ y₂)
  rw [← signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift] at hleast
  refine ⟨?_, ?_⟩
  · obtain ⟨x₂, hx₂⟩ := hleast.1
    refine ⟨x₂, ?_⟩
    have hq := re_dotProduct_principalPivotLift hA x₁ y₂ x₂
    linarith
  · rintro _ ⟨x₂, rfl⟩
    have hlb := hleast.2 ⟨x₂, rfl⟩
    have hq := re_dotProduct_principalPivotLift hA x₁ y₂ x₂
    linarith

/-- Characterization of minimizers for `A.signedPrincipalPivot`. -/
theorem mem_minimizers_signedPrincipalPivot_iff {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) (y₂ x₂ : n → 𝕜) :
    (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
        RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
      (1 / 2 : ℝ) *
        RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂) ↔
      x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂) ∈
        LinearMap.ker A.toBlocks₂₂.mulVecLin := by
  have h22' : A.principalPivotLift.toBlocks₂₂.PosSemidef := by
    rwa [principalPivotLift_toBlocks₂₂]
  have hm := mem_minimizers_schurComplement₂₂_iff hA.principalPivotLift h22'
    (ker_principalPivotLift_le hker) (Sum.elim x₁ y₂) x₂
  rw [← signedPrincipalPivot_eq_schurComplement₂₂_principalPivotLift,
    principalPivotLift_pinv_mulVec, principalPivotLift_toBlocks₂₂,
    re_dotProduct_principalPivotLift hA] at hm
  rw [← hm]
  constructor <;> intro h <;> linarith

/-- Affine-subspace description of the minimizer set for `A.signedPrincipalPivot`. -/
theorem minimizers_signedPrincipalPivot_eq {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    (x₁ : m → 𝕜) (y₂ : n → 𝕜) :
    {x₂ : n → 𝕜 |
      (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
        (1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)} =
      Set.image
        (fun z ↦ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ + z)
        (LinearMap.ker A.toBlocks₂₂.mulVecLin : Set (n → 𝕜)) := by
  ext x₂
  simp only [Set.mem_ofPred_eq, mem_minimizers_signedPrincipalPivot_iff hA h22 hker, Set.mem_image,
    SetLike.mem_coe]
  refine ⟨fun h ↦ ⟨x₂ - (-(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) +
      A.toBlocks₂₂.pinv *ᵥ y₂), h, ?_⟩, ?_⟩
  · abel
  · rintro ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_left] using hz

/-- Uniqueness of the Hermitian matrix representing the `signedPrincipalPivot` variational
minimum. -/
theorem eq_signedPrincipalPivot_of_isLeast_re_dotProduct {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (h22 : A.toBlocks₂₂.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin)
    {S : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hS : S.IsHermitian)
    (hleast : ∀ (x₁ : m → 𝕜) (y₂ : n → 𝕜), IsLeast
      {r : ℝ | ∃ x₂ : n → 𝕜,
        r = (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂)}
      ((1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ S *ᵥ Sum.elim x₁ y₂))) :
    S = A.signedPrincipalPivot := by
  refine hS.eq_of_re_dotProduct_eq hA.signedPrincipalPivot fun z ↦ ?_
  have hz : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := Sum.elim_comp_inl_inr z
  have hu := (hleast (z ∘ Sum.inl) (z ∘ Sum.inr)).unique
    (isLeast_re_dotProduct_signedPrincipalPivot hA h22 hker (z ∘ Sum.inl) (z ∘ Sum.inr))
  rw [hz] at hu
  linarith

end SignedPrincipalPivotMin

/-! ### 5. Fixed-Kernel PSD Loewner Concavity and Monotonicity (`thm:an-pp-concavity`) -/

section Concavity

section SquareFixedKernel

variable {𝕜 m : Type*} [RCLike 𝕜]

private theorem IsHermitian.real_smul {C : Matrix m m 𝕜} (hC : C.IsHermitian) (c : ℝ) :
    (c • C).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hC.smul (by simp [isSelfAdjoint_iff])

private theorem PosSemidef.real_smul [Finite m] {C : Matrix m m 𝕜} (hC : C.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) : (c • C).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hC.isHermitian.real_smul c) fun x ↦ ?_
  rw [smul_mulVec, dotProduct_smul]
  exact smul_nonneg hc (hC.dotProduct_mulVec_nonneg x)

variable [Fintype m]

private theorem IsHermitian.mul_pinv_eq_of_ker_eq {C D : Matrix m m 𝕜}
    (hC : C.IsHermitian) (hD : D.IsHermitian)
    (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin) :
    C * C.pinv = D * D.pinv := by
  rw [hC.isEP.eq, hD.isEP.eq]
  exact pinv_mul_eq_of_ker_eq hker

private theorem PosSemidef.re_dotProduct_eq_zero_iff_mem_ker {C : Matrix m m 𝕜}
    (hC : C.PosSemidef) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ C *ᵥ v) = 0 ↔ v ∈ LinearMap.ker C.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, ← hC.dotProduct_mulVec_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  exact RCLike.ext (by simpa only [map_zero] using h)
    (by simpa only [map_zero] using hC.isHermitian.im_star_dotProduct_mulVec_self v)

/-- A convex combination of two positive semidefinite matrices with equal kernels preserves that
common kernel. -/
theorem PosSemidef.ker_convex_combo_eq {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LinearMap.ker ((1 - t) • C + t • D).mulVecLin = LinearMap.ker C.mulVecLin := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · intro v hv
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa [hker] using hv
    · have hs : 0 < 1 - t := sub_pos.mpr ht1
      rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, smul_mulVec, smul_mulVec] at hv
      have hre : RCLike.re (star v ⬝ᵥ ((1 - t) • (C *ᵥ v) + t • (D *ᵥ v))) = 0 := by
        rw [hv, dotProduct_zero, map_zero]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, map_add, RCLike.smul_re,
        RCLike.smul_re] at hre
      have ha : 0 ≤ RCLike.re (star v ⬝ᵥ C *ᵥ v) := hC.re_dotProduct_nonneg v
      have hb : 0 ≤ RCLike.re (star v ⬝ᵥ D *ᵥ v) := hD.re_dotProduct_nonneg v
      have hmul : (1 - t) * RCLike.re (star v ⬝ᵥ C *ᵥ v) = 0 := by
        linarith [mul_nonneg hs.le ha, mul_nonneg ht.1 hb]
      have hCa : RCLike.re (star v ⬝ᵥ C *ᵥ v) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hs.ne'
      exact (hC.re_dotProduct_eq_zero_iff_mem_ker v).mp hCa
  · have hvD : v ∈ LinearMap.ker D.mulVecLin := hker ▸ hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv hvD ⊢
    rw [add_mulVec, smul_mulVec, smul_mulVec, hv, hvD, smul_zero, smul_zero, add_zero]

/-- On fixed-kernel positive semidefinite matrices, the orthogonal range projector `K * K.pinv`
along any convex combination equals `C * C.pinv`. -/
theorem PosSemidef.mul_pinv_convex_combo_eq {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • C + t • D) * ((1 - t) • C + t • D).pinv = C * C.pinv := by
  have hK : ((1 - t) • C + t • D).IsHermitian :=
    (hC.isHermitian.real_smul (1 - t)).add (hD.isHermitian.real_smul t)
  exact hK.mul_pinv_eq_of_ker_eq hC.isHermitian (hC.ker_convex_combo_eq hD hker ht)

/-- On fixed-kernel positive semidefinite matrices, the orthogonal range projector `K * K.pinv`
along any convex combination equals `D * D.pinv`. -/
theorem PosSemidef.mul_pinv_convex_combo_eq_right {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • C + t • D) * ((1 - t) • C + t • D).pinv = D * D.pinv := by
  rw [hC.mul_pinv_convex_combo_eq hD hker ht]
  exact hC.isHermitian.mul_pinv_eq_of_ker_eq hD.isHermitian hker

/-- On fixed-kernel positive semidefinite matrices, `K * K.pinv` equals the convex combination
`(1 - t) • (C * C.pinv) + t • (D * D.pinv)`. -/
theorem PosSemidef.mul_pinv_convex_combo_eq_convex {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • C + t • D) * ((1 - t) • C + t • D).pinv =
      (1 - t) • (C * C.pinv) + t • (D * D.pinv) := by
  rw [hC.mul_pinv_convex_combo_eq hD hker ht,
    ← hC.isHermitian.mul_pinv_eq_of_ker_eq hD.isHermitian hker, ← add_smul, sub_add_cancel,
    one_smul]

end SquareFixedKernel

section BlockConcavity

variable {𝕜 m n : Type*} [RCLike 𝕜]

private theorem re_dotProduct_real_smul_add [Fintype m] (c d : ℝ) (M N : Matrix m m 𝕜)
    (x : m → 𝕜) :
    RCLike.re (star x ⬝ᵥ (c • M + d • N) *ᵥ x) =
      c * RCLike.re (star x ⬝ᵥ M *ᵥ x) + d * RCLike.re (star x ⬝ᵥ N *ᵥ x) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    map_add, RCLike.smul_re, RCLike.smul_re]

private theorem ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef [Fintype n]
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.PosSemidef) :
    LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin := fun _ hx ↦ by
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  exact hA.toBlocks₁₂_mulVec_eq_zero hx

private theorem toBlocks₂₂_real_smul_add (c d : ℝ) (A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜) :
    (c • A + d • B).toBlocks₂₂ = c • A.toBlocks₂₂ + d • B.toBlocks₂₂ := by
  ext i j; rfl

/-- Loewner concavity of `Matrix.signedPrincipalPivot` on fixed-kernel positive semidefinite
block matrices. -/
theorem PosSemidef.signedPrincipalPivot_concave_of_ker_eq [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • A.signedPrincipalPivot + t • B.signedPrincipalPivot ≤
      ((1 - t) • A + t • B).signedPrincipalPivot := by
  classical
  let _ := Fintype.ofFinite m
  let K : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := (1 - t) • A + t • B
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hK : K.PosSemidef := (hA.real_smul ht1).add (hB.real_smul ht0)
  have hkerA := ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hA
  have hkerB := ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hB
  have hkerK := ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hK
  have hK22_eq : K.toBlocks₂₂ = (1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂ :=
    toBlocks₂₂_real_smul_add (1 - t) t A B
  have hPK : K.toBlocks₂₂ * K.toBlocks₂₂.pinv = A.toBlocks₂₂ * A.toBlocks₂₂.pinv := by
    rw [hK22_eq]
    exact hA.toBlocks₂₂.mul_pinv_convex_combo_eq hB.toBlocks₂₂ hker ht
  have hPB : B.toBlocks₂₂ * B.toBlocks₂₂.pinv = A.toBlocks₂₂ * A.toBlocks₂₂.pinv :=
    hB.toBlocks₂₂.isHermitian.mul_pinv_eq_of_ker_eq hA.toBlocks₂₂.isHermitian hker.symm
  have hD_herm :
      (K.signedPrincipalPivot -
          ((1 - t) • A.signedPrincipalPivot + t • B.signedPrincipalPivot)).IsHermitian :=
    hK.isHermitian.signedPrincipalPivot.sub
      ((hA.isHermitian.signedPrincipalPivot.real_smul (1 - t)).add
        (hB.isHermitian.signedPrincipalPivot.real_smul t))
  rw [Matrix.le_iff]
  refine posSemidef_of_re_dotProduct_nonneg hD_herm fun z ↦ ?_
  let x₁ : m → 𝕜 := z ∘ Sum.inl
  let y₂ : n → 𝕜 := z ∘ Sum.inr
  have hz : Sum.elim x₁ y₂ = z := Sum.elim_comp_inl_inr z
  obtain ⟨x₂, hx₂⟩ := (isLeast_re_dotProduct_signedPrincipalPivot
    hK.isHermitian hK.toBlocks₂₂ hkerK x₁ y₂).1
  have hA_lb := (isLeast_re_dotProduct_signedPrincipalPivot
    hA.isHermitian hA.toBlocks₂₂ hkerA x₁ y₂).2 ⟨x₂, rfl⟩
  have hB_lb := (isLeast_re_dotProduct_signedPrincipalPivot
    hB.isHermitian hB.toBlocks₂₂ hkerB x₁ y₂).2 ⟨x₂, rfl⟩
  have hK_split :
      RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ K *ᵥ Sum.elim x₁ x₂) =
        (1 - t) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) +
          t * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ B *ᵥ Sum.elim x₁ x₂) :=
    re_dotProduct_real_smul_add (1 - t) t A B (Sum.elim x₁ x₂)
  have hP_split :
      RCLike.re (star y₂ ⬝ᵥ (K.toBlocks₂₂ * K.toBlocks₂₂.pinv) *ᵥ x₂) =
        (1 - t) * RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) +
          t * RCLike.re (star y₂ ⬝ᵥ (B.toBlocks₂₂ * B.toBlocks₂₂.pinv) *ᵥ x₂) := by
    rw [hPK, hPB, ← add_mul, sub_add_cancel, one_mul]
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
    re_dotProduct_real_smul_add (1 - t) t A.signedPrincipalPivot B.signedPrincipalPivot z, ← hz]
  have hcomb :
      (1 - t) * ((1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)) +
        t * ((1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ B.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)) ≤
      (1 / 2 : ℝ) *
        RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ K.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂) := by
    have h1 := mul_le_mul_of_nonneg_left hA_lb ht1
    have h2 := mul_le_mul_of_nonneg_left hB_lb ht0
    linarith
  linarith

/-- Loewner concavity of `Matrix.schurComplement₂₂` on fixed-kernel positive semidefinite
block matrices. -/
theorem PosSemidef.schurComplement₂₂_concave_of_ker_eq [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • A.schurComplement₂₂ + t • B.schurComplement₂₂ ≤
      ((1 - t) • A + t • B).schurComplement₂₂ := by
  classical
  let _ := Fintype.ofFinite m
  have hblk := (Matrix.le_iff.mp (hA.signedPrincipalPivot_concave_of_ker_eq hB hker ht)).toBlocks₁₁
  have heq :
      (((1 - t) • A + t • B).signedPrincipalPivot -
          ((1 - t) • A.signedPrincipalPivot + t • B.signedPrincipalPivot)).toBlocks₁₁ =
        ((1 - t) • A + t • B).schurComplement₂₂ -
          ((1 - t) • A.schurComplement₂₂ + t • B.schurComplement₂₂) := by
    ext i j
    change (((1 - t) • A + t • B).signedPrincipalPivot.toBlocks₁₁ i j -
      ((1 - t) • A.signedPrincipalPivot.toBlocks₁₁ i j +
        t • B.signedPrincipalPivot.toBlocks₁₁ i j)) = _
    rw [toBlocks₁₁_signedPrincipalPivot, toBlocks₁₁_signedPrincipalPivot,
      toBlocks₁₁_signedPrincipalPivot]
    rfl
  rw [Matrix.le_iff, ← heq]
  exact hblk

/-- Loewner monotonicity of `Matrix.signedPrincipalPivot` on fixed-kernel positive semidefinite
block matrices. -/
theorem PosSemidef.signedPrincipalPivot_mono_of_ker_eq [Finite m] [Fintype n]
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.PosSemidef) (hAB : A ≤ B)
    (hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot := by
  classical
  let _ := Fintype.ofFinite m
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hAB)
  have hBA_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hkerA := ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hA
  have hkerB := ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hB
  have hPB : B.toBlocks₂₂ * B.toBlocks₂₂.pinv = A.toBlocks₂₂ * A.toBlocks₂₂.pinv :=
    hB.toBlocks₂₂.isHermitian.mul_pinv_eq_of_ker_eq hA.toBlocks₂₂.isHermitian hker.symm
  rw [Matrix.le_iff]
  refine posSemidef_of_re_dotProduct_nonneg
    (hB.isHermitian.signedPrincipalPivot.sub hA.isHermitian.signedPrincipalPivot) fun z ↦ ?_
  let x₁ : m → 𝕜 := z ∘ Sum.inl
  let y₂ : n → 𝕜 := z ∘ Sum.inr
  have hz : Sum.elim x₁ y₂ = z := Sum.elim_comp_inl_inr z
  obtain ⟨x₂, hx₂⟩ := (isLeast_re_dotProduct_signedPrincipalPivot
    hB.isHermitian hB.toBlocks₂₂ hkerB x₁ y₂).1
  have hA_lb := (isLeast_re_dotProduct_signedPrincipalPivot
    hA.isHermitian hA.toBlocks₂₂ hkerA x₁ y₂).2 ⟨x₂, rfl⟩
  have hBA_nonneg : 0 ≤ RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ (B - A) *ᵥ Sum.elim x₁ x₂) :=
    hBA_psd.re_dotProduct_nonneg _
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hBA_nonneg
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, ← hz]
  rw [hPB] at hx₂
  linarith

end BlockConcavity

section PinvConvex

variable {𝕜 m : Type*} [RCLike 𝕜]

private theorem posSemidef_fromBlocks_zero_unit [Finite m] {C : Matrix m m 𝕜}
    (hC : C.PosSemidef) :
    (fromBlocks (0 : Matrix Unit Unit 𝕜) 0 0 C).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.fromBlocks isHermitian_zero conjTranspose_zero hC.isHermitian) fun x ↦ ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, dotProduct_zero, zero_add]
  exact hC.dotProduct_mulVec_nonneg _

/-- Loewner convexity of `Matrix.pinv` on fixed-kernel positive semidefinite matrices. -/
theorem PosSemidef.pinv_convex_of_ker_eq [Fintype m] {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (hker : LinearMap.ker C.mulVecLin = LinearMap.ker D.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • C + t • D).pinv ≤ (1 - t) • C.pinv + t • D.pinv := by
  let A : Matrix (Unit ⊕ m) (Unit ⊕ m) 𝕜 := fromBlocks 0 0 0 C
  let B : Matrix (Unit ⊕ m) (Unit ⊕ m) 𝕜 := fromBlocks 0 0 0 D
  have hA : A.PosSemidef := posSemidef_fromBlocks_zero_unit hC
  have hB : B.PosSemidef := posSemidef_fromBlocks_zero_unit hD
  have hker' : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin := hker
  have hblk := (Matrix.le_iff.mp (hA.signedPrincipalPivot_concave_of_ker_eq hB hker' ht)).toBlocks₂₂
  have h22_K : ((1 - t) • A + t • B).toBlocks₂₂ = (1 - t) • C + t • D := by
    ext i j; rfl
  have heq :
      (((1 - t) • A + t • B).signedPrincipalPivot -
          ((1 - t) • A.signedPrincipalPivot + t • B.signedPrincipalPivot)).toBlocks₂₂ =
        (1 - t) • C.pinv + t • D.pinv - ((1 - t) • C + t • D).pinv := by
    ext i j
    change (((1 - t) • A + t • B).signedPrincipalPivot.toBlocks₂₂ i j -
      ((1 - t) • A.signedPrincipalPivot.toBlocks₂₂ i j +
        t • B.signedPrincipalPivot.toBlocks₂₂ i j)) = _
    rw [toBlocks₂₂_signedPrincipalPivot, toBlocks₂₂_signedPrincipalPivot,
      toBlocks₂₂_signedPrincipalPivot, h22_K]
    change -((1 - t) • C + t • D).pinv i j -
        ((1 - t) • (-C.pinv i j) + t • (-D.pinv i j)) =
      ((1 - t) • C.pinv i j + t • D.pinv i j) - ((1 - t) • C + t • D).pinv i j
    rw [smul_neg, smul_neg]
    abel
  rw [Matrix.le_iff, ← heq]
  exact hblk

end PinvConvex

end Concavity

/-! ### 6. Singular PSD Fixed-Kernel Witness -/

section Witnesses

private theorem pinv_diagonal_fin_two {𝕜 : Type*} [RCLike 𝕜] (d : Fin 2 → 𝕜) :
    (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]

/-- Positive singular PSD fixed-kernel witness on `Fin 1 ⊕ Fin 2`: `A ≤ B` are positive
semidefinite with singular `(2,2)` blocks (`det = 0`), active off-diagonal coupling, shared
nontrivial kernel `ker A₂₂ = ker B₂₂ ≠ ⊥`, strict concavity at `t = 1 / 2` for
`signedPrincipalPivot`, `schurComplement₂₂`, and `pinv`, and variational minimizer attainment with
a nonzero kernel shift even when `y₂ ∉ ran A₂₂`. -/
theorem exists_fin_one_two_singular_psd_variational_witness {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜)
      (x₁ : Fin 1 → 𝕜) (y₂ x₂ : Fin 2 → 𝕜),
      A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧
      A.toBlocks₂₂.det = 0 ∧ B.toBlocks₂₂.det = 0 ∧
      LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin ∧
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≠ ⊥ ∧
      A.toBlocks₁₂ ≠ 0 ∧ B.toBlocks₁₂ ≠ 0 ∧
      ((1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot + (1 / 2 : ℝ) • B.signedPrincipalPivot ≤
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).signedPrincipalPivot ∧
        (1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot + (1 / 2 : ℝ) • B.signedPrincipalPivot ≠
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).signedPrincipalPivot) ∧
      ((1 - (1 / 2 : ℝ)) • A.schurComplement₂₂ + (1 / 2 : ℝ) • B.schurComplement₂₂ ≠
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).schurComplement₂₂) ∧
      (((1 - (1 / 2 : ℝ)) • A.toBlocks₂₂ + (1 / 2 : ℝ) • B.toBlocks₂₂).pinv ≠
          (1 - (1 / 2 : ℝ)) • A.toBlocks₂₂.pinv + (1 / 2 : ℝ) • B.toBlocks₂₂.pinv) ∧
      y₂ ∉ LinearMap.range A.toBlocks₂₂.mulVecLin ∧
      x₂ ≠ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ ∧
      (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
        (1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂) := by
  let u₁ : Fin 1 ⊕ Fin 2 → 𝕜 := Sum.elim (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else 0)
  let u₂ : Fin 1 ⊕ Fin 2 → 𝕜 := Sum.elim 0 (fun i ↦ if i = 0 then 1 else 0)
  let A : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 := vecMulVec (star u₁) u₁
  let B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 := A + vecMulVec (star u₂) u₂
  let x₁ : Fin 1 → 𝕜 := fun _ ↦ 1
  let y₂ : Fin 2 → 𝕜 := fun i ↦ if i = 0 then 2 else 7
  let x₂ : Fin 2 → 𝕜 := fun i ↦ if i = 0 then 1 else 5
  have hA : A.PosSemidef := posSemidef_vecMulVec_star_self u₁
  have hB : B.PosSemidef := hA.add (posSemidef_vecMulVec_star_self u₂)
  have hAB : A ≤ B := by
    rw [Matrix.le_iff, show B - A = vecMulVec (star u₂) u₂ by simp [B]]
    exact posSemidef_vecMulVec_star_self u₂
  have hA11 : A.toBlocks₁₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A, u₁, toBlocks₁₁, vecMulVec_apply]
  have hA12 : A.toBlocks₁₂ = Matrix.of (fun _ (j : Fin 2) ↦ if j = 0 then (1 : 𝕜) else 0) := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, u₁, toBlocks₁₂, vecMulVec_apply]
  have hA21 : A.toBlocks₂₁ = Matrix.of (fun (i : Fin 2) _ ↦ if i = 0 then (1 : 𝕜) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, u₁, toBlocks₂₁, vecMulVec_apply]
  have hA22 : A.toBlocks₂₂ = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, u₁, toBlocks₂₂, vecMulVec_apply]
  have hB11 : B.toBlocks₁₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B, A, u₁, u₂, toBlocks₁₁, vecMulVec_apply]
  have hB12 : B.toBlocks₁₂ = A.toBlocks₁₂ := by
    ext i j; fin_cases i; fin_cases j <;> simp [B, A, u₁, u₂, toBlocks₁₂, vecMulVec_apply]
  have hB21 : B.toBlocks₂₁ = A.toBlocks₂₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, u₁, u₂, toBlocks₂₁, vecMulVec_apply]
  have hB22 : B.toBlocks₂₂ = diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : 𝕜) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, u₁, u₂, toBlocks₂₂, vecMulVec_apply]
    norm_num
  have hdetA : A.toBlocks₂₂.det = 0 := by rw [hA22, det_diagonal, Fin.prod_univ_two]; simp
  have hdetB : B.toBlocks₂₂.det = 0 := by rw [hB22, det_diagonal, Fin.prod_univ_two]; simp
  have hkerA_mem : ∀ v : Fin 2 → 𝕜, v ∈ LinearMap.ker A.toBlocks₂₂.mulVecLin ↔ v 0 = 0 := by
    intro v; rw [LinearMap.mem_ker, mulVecLin_apply, hA22]
    exact ⟨fun h ↦ by simpa [mulVec_diagonal] using congrFun h 0,
      fun h ↦ by ext i; fin_cases i <;> simp [mulVec_diagonal, h]⟩
  have hkerB_mem : ∀ v : Fin 2 → 𝕜, v ∈ LinearMap.ker B.toBlocks₂₂.mulVecLin ↔ v 0 = 0 := by
    intro v; rw [LinearMap.mem_ker, mulVecLin_apply, hB22]
    exact ⟨fun h ↦ by simpa [mulVec_diagonal] using congrFun h 0,
      fun h ↦ by ext i; fin_cases i <;> simp [mulVec_diagonal, h]⟩
  have hker_eq : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin := by
    ext v; rw [hkerA_mem, hkerB_mem]
  have hker_ne : LinearMap.ker A.toBlocks₂₂.mulVecLin ≠ ⊥ := fun h ↦ by
    have hv : (fun i : Fin 2 ↦ if i = 1 then (1 : 𝕜) else 0) ∈
        LinearMap.ker A.toBlocks₂₂.mulVecLin := (hkerA_mem _).mpr (by simp)
    rw [h, Submodule.mem_bot] at hv; simpa using congrFun hv 1
  have hA12_ne : A.toBlocks₁₂ ≠ 0 := fun h ↦ by simpa [hA12] using congrFun (congrFun h 0) 0
  have hB12_ne : B.toBlocks₁₂ ≠ 0 := fun h ↦ by simpa [hB12, hA12] using congrFun (congrFun h 0) 0
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA22_pinv : A.toBlocks₂₂.pinv = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0) := by
    rw [hA22, pinv_diagonal_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB22_pinv :
      B.toBlocks₂₂.pinv = diagonal (fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : 𝕜) else 0) := by
    rw [hB22, pinv_diagonal_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  let M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜 := (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B
  have hM11 : M.toBlocks₁₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    change (1 - (1 / 2 : ℝ)) • A.toBlocks₁₁ 0 0 + (1 / 2 : ℝ) • B.toBlocks₁₁ 0 0 = 1
    rw [hA11, hB11]; simp [RCLike.real_smul_eq_coe_mul]
  have hM12 : M.toBlocks₁₂ = A.toBlocks₁₂ := by
    ext i j; fin_cases i
    change (1 - (1 / 2 : ℝ)) • A.toBlocks₁₂ 0 j + (1 / 2 : ℝ) • B.toBlocks₁₂ 0 j = A.toBlocks₁₂ 0 j
    rw [hB12, ← add_smul, sub_add_cancel, one_smul]
  have hM21 : M.toBlocks₂₁ = A.toBlocks₂₁ := by
    ext i j; fin_cases j
    change (1 - (1 / 2 : ℝ)) • A.toBlocks₂₁ i 0 + (1 / 2 : ℝ) • B.toBlocks₂₁ i 0 = A.toBlocks₂₁ i 0
    rw [hB21, ← add_smul, sub_add_cancel, one_smul]
  have hM22 : M.toBlocks₂₂ = diagonal (fun i : Fin 2 ↦ if i = 0 then (3 / 2 : 𝕜) else 0) := by
    ext i j
    change (1 - (1 / 2 : ℝ)) • A.toBlocks₂₂ i j + (1 / 2 : ℝ) • B.toBlocks₂₂ i j = _
    rw [hA22, hB22]
    fin_cases i <;> fin_cases j <;> simp only [diagonal_apply, Fin.isValue, ↓reduceIte,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_div, RCLike.ofReal_one,
      RCLike.ofReal_ofNat] <;> norm_num
  have hM22_pinv :
      M.toBlocks₂₂.pinv = diagonal (fun i : Fin 2 ↦ if i = 0 then ((3 / 2 : 𝕜)⁻¹) else 0) := by
    rw [hM22, pinv_diagonal_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hSA00 : A.schurComplement₂₂ 0 0 = 0 := by
    rw [schurComplement₂₂_def, Matrix.sub_apply, hA11, hA12, hA22_pinv, hA21]
    simp [Matrix.mul_apply]
  have hSB00 : B.schurComplement₂₂ 0 0 = (1 / 2 : 𝕜) := by
    rw [schurComplement₂₂_def, Matrix.sub_apply, hB11, hB12, hA12, hB22_pinv, hB21, hA21]
    simp [Matrix.mul_apply]; norm_num
  have hSM00 : M.schurComplement₂₂ 0 0 = (1 / 3 : 𝕜) := by
    rw [schurComplement₂₂_def, Matrix.sub_apply, hM11, hM12, hA12, hM22_pinv, hM21, hA21]
    simp [Matrix.mul_apply]; norm_num
  have hschur_ne :
      (1 - (1 / 2 : ℝ)) • A.schurComplement₂₂ + (1 / 2 : ℝ) • B.schurComplement₂₂ ≠
        M.schurComplement₂₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, hSA00, hSB00, hSM00,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_div, RCLike.ofReal_one,
      RCLike.ofReal_ofNat] at h00
    norm_num at h00
  have hppt_ne :
      (1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot + (1 / 2 : ℝ) • B.signedPrincipalPivot ≠
        M.signedPrincipalPivot := fun h ↦ hschur_ne <| by
    ext i j
    have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    change (1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot.toBlocks₁₁ i j +
      (1 / 2 : ℝ) • B.signedPrincipalPivot.toBlocks₁₁ i j =
      M.signedPrincipalPivot.toBlocks₁₁ i j at hij
    simp only [toBlocks₁₁_signedPrincipalPivot] at hij
    simpa only [Matrix.add_apply, Matrix.smul_apply] using hij
  have hpinv_ne :
      ((1 - (1 / 2 : ℝ)) • A.toBlocks₂₂ + (1 / 2 : ℝ) • B.toBlocks₂₂).pinv ≠
        (1 - (1 / 2 : ℝ)) • A.toBlocks₂₂.pinv + (1 / 2 : ℝ) • B.toBlocks₂₂.pinv := fun h ↦ by
    rw [← toBlocks₂₂_real_smul_add, show (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B = M from rfl,
      hM22_pinv, hA22_pinv, hB22_pinv] at h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, Fin.isValue, ↓reduceIte,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_div, RCLike.ofReal_one,
      RCLike.ofReal_ofNat] at h00
    norm_num at h00
  have hy₂_notMem : y₂ ∉ LinearMap.range A.toBlocks₂₂.mulVecLin := by
    rintro ⟨v, hv⟩; simpa [hA22, mulVec_diagonal, y₂] using congrFun hv 1
  have hx₂_ne :
      x₂ ≠ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ := fun h ↦ by
    simpa [hA22_pinv, hA21, x₁, x₂, y₂, mulVec, dotProduct] using congrFun h 1
  have hx₂_min :
      (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
        (1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂) := by
    refine (mem_minimizers_signedPrincipalPivot_iff hA.isHermitian hA.toBlocks₂₂
      (ker_toBlocks₂₂_le_toBlocks₁₂_of_posSemidef hA) x₁ y₂ x₂).mpr ?_
    rw [hkerA_mem]; simp [hA22_pinv, hA21, x₁, y₂, x₂, mulVec, dotProduct]; norm_num
  exact ⟨A, B, x₁, y₂, x₂, hA, hB, hAB, hdetA, hdetB, hker_eq, hker_ne, hA12_ne, hB12_ne,
    ⟨hA.signedPrincipalPivot_concave_of_ker_eq hB hker_eq ht, hppt_ne⟩,
    hschur_ne, hpinv_ne, hy₂_notMem, hx₂_ne, hx₂_min⟩

end Witnesses

end Matrix
