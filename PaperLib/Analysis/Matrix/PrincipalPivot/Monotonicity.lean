module

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

import PaperLib.Analysis.Matrix.PseudoinverseOrder
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Albert Nonnegativity and Loewner Monotonicity of the Signed Principal Pivot Transform

This module establishes Albert's block nonnegative definiteness criterion for Hermitian matrices,
its difference characterization for the Loewner order
`A.signedPrincipalPivot ≤ B.signedPrincipalPivot`, and the main Loewner monotonicity equivalence
for the generalized principal pivot transform over any `RCLike` scalar field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$):

1. **Albert nonnegativity & difference criterion**:
   `Matrix.IsHermitian.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂` and
   `Matrix.IsHermitian.signedPrincipalPivot_le_iff`.
2. **Matrix monotonicity of `Matrix.signedPrincipalPivot`**:
   Under `A.IsHermitian`, `B.IsHermitian`, and `A ≤ B`, the three conditions
   `A.signedPrincipalPivot ≤ B.signedPrincipalPivot`,
   `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`, and constant rank of
   `((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)` on `[0, 1]` are equivalent
   (`Matrix.IsHermitian.tfae_signedPrincipalPivot_le`), and any of them implies
   `A.schurComplement₂₂ ≤ B.schurComplement₂₂`.
3. **Obstruction and degenerate kernel-mismatch witnesses**:
   a `Fin 1 ⊕ Fin 1` rank-drop obstruction witness and a `Fin 2 ⊕ Fin 2` degenerate witness where
   `¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin` yet monotonicity
   holds.

## Main declarations

- `Matrix.IsHermitian.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂`,
  `Matrix.IsHermitian.signedPrincipalPivot_le_iff`.
- `Matrix.IsHermitian.tfae_signedPrincipalPivot_le`,
  `Matrix.IsHermitian.signedPrincipalPivot_le_iff_pinv_le`,
  `Matrix.IsHermitian.signedPrincipalPivot_le_iff_rank_convex_combo_eq`,
  `Matrix.IsHermitian.signedPrincipalPivot_le_iff_rank_convex_combo_const`,
  `Matrix.schurComplement₂₂_le_of_signedPrincipalPivot_le`,
  `Matrix.IsHermitian.schurComplement₂₂_le_of_pinv_le`,
  `Matrix.IsHermitian.schurComplement₂₂_le_of_rank_convex_combo_const`.
- `Matrix.exists_rankDrop_obstruction_signedPrincipalPivot`,
  `Matrix.exists_degenerate_kernel_mismatch_signedPrincipalPivot`.

## References

* Kenneth Beard, Aaron Welters, *Matrix monotonicity and concavity of the principal pivot
  transform*, arXiv:2302.04293 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Albert Nonnegativity and Difference Criterion (`lem:an-pp-albert`) -/

section AlbertCriterion

variable {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]

/-- **Albert's nonnegative definiteness criterion**: a Hermitian partitioned matrix `A` is positive
semidefinite if and only if `A.toBlocks₂₂` is positive semidefinite,
`LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin`, and
`A.schurComplement₂₂` is positive semidefinite. -/
theorem IsHermitian.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂
    {A : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔
      A.toBlocks₂₂.PosSemidef ∧
        LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin ∧
        A.schurComplement₂₂.PosSemidef := by
  classical
  have hA₂₂ : A.toBlocks₂₂.IsHermitian :=
    IsHermitian.ext fun i j ↦ hA.apply (Sum.inr i) (Sum.inr j)
  conv_lhs => rw [← hA.fromBlocks_toBlocks]
  rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂, ← hA₂₂.pinv_eq_hermitianPseudoInverse,
    hA₂₂.isEP.eq, ← ker_mulVecLin_le_iff_mul_one_sub_pinv_mul_eq_zero, ← hA.toBlocks₂₁_eq,
    ← schurComplement₂₂_def]

/-- **Difference criterion for `Matrix.signedPrincipalPivot`**: for Hermitian `A` and `B`,
`A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds if and only if
`B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`, the kernel inclusion
`ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv) ≤`
`ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv)`,
and positivity of the generalized Schur complement of
`B.signedPrincipalPivot - A.signedPrincipalPivot`. -/
theorem IsHermitian.signedPrincipalPivot_le_iff {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
        LinearMap.ker (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).mulVecLin ≤
          LinearMap.ker (B.toBlocks₁₂ * B.toBlocks₂₂.pinv -
            A.toBlocks₁₂ * A.toBlocks₂₂.pinv).mulVecLin ∧
        0 ≤ B.schurComplement₂₂ - A.schurComplement₂₂ -
          (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
            (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
            (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) := by
  have hBA : (B.signedPrincipalPivot - A.signedPrincipalPivot).IsHermitian :=
    hB.signedPrincipalPivot.sub hA.signedPrincipalPivot
  have h11 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₁₁ =
      B.schurComplement₂₂ - A.schurComplement₂₂ := by
    rw [← toBlocks₁₁_signedPrincipalPivot B, ← toBlocks₁₁_signedPrincipalPivot A]
    rfl
  have h12 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₁₂ =
      B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv := by
    rw [← toBlocks₁₂_signedPrincipalPivot B, ← toBlocks₁₂_signedPrincipalPivot A]
    rfl
  have h21 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₂₁ =
      B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁ := by
    rw [← toBlocks₂₁_signedPrincipalPivot B, ← toBlocks₂₁_signedPrincipalPivot A]
    rfl
  have h22 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₂₂ =
      A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv := by
    have hsub : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₂₂ =
        B.signedPrincipalPivot.toBlocks₂₂ - A.signedPrincipalPivot.toBlocks₂₂ := rfl
    rw [hsub, toBlocks₂₂_signedPrincipalPivot, toBlocks₂₂_signedPrincipalPivot, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg]
  rw [Matrix.le_iff, hBA.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂,
    schurComplement₂₂_def, h11, h12, h21, h22, ← Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]

end AlbertCriterion

/-! ### 2. Loewner Monotonicity of `signedPrincipalPivot` (`thm:an-pp-monotonicity`) -/

section Monotonicity

section SchurOnly

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]

/-- Monotonicity of the signed principal pivot transform implies monotonicity of the generalized
`(2,2)` Schur complement: `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` yields
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem schurComplement₂₂_le_of_signedPrincipalPivot_le {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (h : A.signedPrincipalPivot ≤ B.signedPrincipalPivot) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ := by
  rw [Matrix.le_iff] at h ⊢
  have h11 : (B.signedPrincipalPivot - A.signedPrincipalPivot).toBlocks₁₁ =
      B.schurComplement₂₂ - A.schurComplement₂₂ := by
    rw [← toBlocks₁₁_signedPrincipalPivot B, ← toBlocks₁₁_signedPrincipalPivot A]
    rfl
  exact h11 ▸ h.toBlocks₁₁

end SchurOnly

variable {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]

/-- **Matrix monotonicity of the generalized principal pivot transform**: for Hermitian `A ≤ B`,
the following are equivalent:
1. `A.signedPrincipalPivot ≤ B.signedPrincipalPivot`;
2. `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`;
3. `((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = A.toBlocks₂₂.rank` for every `t ∈ [0, 1]`. -/
theorem IsHermitian.tfae_signedPrincipalPivot_le {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    List.TFAE [
      A.signedPrincipalPivot ≤ B.signedPrincipalPivot,
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)).rank = A.toBlocks₂₂.rank
    ] := by
  classical
  have := Fintype.ofFinite m
  have hBA_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hA₂₂ : A.toBlocks₂₂.IsHermitian :=
    IsHermitian.ext fun i j ↦ hA.apply (Sum.inr i) (Sum.inr j)
  have hB₂₂ : B.toBlocks₂₂.IsHermitian :=
    IsHermitian.ext fun i j ↦ hB.apply (Sum.inr i) (Sum.inr j)
  have hAB₂₂ : A.toBlocks₂₂ ≤ B.toBlocks₂₂ := by
    rw [Matrix.le_iff]
    exact hBA_psd.toBlocks₂₂
  tfae_have 1 → 2 := fun h ↦ ((hA.signedPrincipalPivot_le_iff hB).mp h).1
  tfae_have 2 → 1 := fun hpinv ↦ by
    have hker : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin :=
      ((hA₂₂.pinv_le_pinv_iff_ker_eq_and_negInertia_eq hB₂₂ hAB₂₂).mp hpinv).1
    have hrange :
        LinearMap.range A.toBlocks₂₂.mulVecLin = LinearMap.range B.toBlocks₂₂.mulVecLin := by
      have hkerAB :=
        (ker_mulVecLin_le_iff_range_conjTranspose_le (A := B.toBlocks₂₂) (B := A.toBlocks₂₂)).mp
          hker.symm.le
      have hkerBA :=
        (ker_mulVecLin_le_iff_range_conjTranspose_le (A := A.toBlocks₂₂) (B := B.toBlocks₂₂)).mp
          hker.le
      rw [hA₂₂.eq, hB₂₂.eq] at hkerAB hkerBA
      exact le_antisymm hkerAB hkerBA
    obtain ⟨_, hker_diff, hschur_diff⟩ :=
      (hBA_psd.isHermitian.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂).mp hBA_psd
    have hker_diff' : LinearMap.ker (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin ≤
        LinearMap.ker (B.toBlocks₁₂ - A.toBlocks₁₂).mulVecLin := hker_diff
    have hrange_diff : LinearMap.range (B.toBlocks₂₁ - A.toBlocks₂₁).mulVecLin ≤
        LinearMap.range (B.toBlocks₂₂ - A.toBlocks₂₂).mulVecLin := by
      have hr := (ker_toBlocks₂₂_le_ker_toBlocks₁₂_iff_range_conjTranspose (B - A)).mp hker_diff
      rwa [hBA_psd.isHermitian.eq] at hr
    have hschur_nonneg : 0 ≤ B.schurComplement₂₂ - A.schurComplement₂₂ -
        (B.toBlocks₁₂ * B.toBlocks₂₂.pinv - A.toBlocks₁₂ * A.toBlocks₂₂.pinv) *
          (A.toBlocks₂₂.pinv - B.toBlocks₂₂.pinv).pinv *
          (B.toBlocks₂₂.pinv * B.toBlocks₂₁ - A.toBlocks₂₂.pinv * A.toBlocks₂₁) := by
      rw [← schurComplement₂₂_sub_eq_sub_schurComplement₂₂ hker hrange hker_diff' hrange_diff]
      exact Matrix.nonneg_iff_posSemidef.mpr hschur_diff
    exact (hA.signedPrincipalPivot_le_iff hB).mpr
      ⟨hpinv, ker_pinv_sub_pinv_le_of_ker_eq hrange hker_diff', hschur_nonneg⟩
  tfae_have 2 ↔ 3 := hA₂₂.pinv_le_pinv_iff_rank_convex_combo_eq hB₂₂ hAB₂₂
  tfae_finish

/-- Under `A ≤ B` for Hermitian `A, B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds
if and only if `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`. -/
theorem IsHermitian.signedPrincipalPivot_le_iff_pinv_le {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv :=
  (hA.tfae_signedPrincipalPivot_le hB hAB).out 1 2

/-- Under `A ≤ B` for Hermitian `A, B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds
if and only if `((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank = A.toBlocks₂₂.rank` for all
`t ∈ [0, 1]`. -/
theorem IsHermitian.signedPrincipalPivot_le_iff_rank_convex_combo_eq
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)).rank = A.toBlocks₂₂.rank :=
  (hA.tfae_signedPrincipalPivot_le hB hAB).out 1 3

/-- Under `A ≤ B` for Hermitian `A, B`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` holds
if and only if `t ↦ ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂).rank` is constant on `[0, 1]`. -/
theorem IsHermitian.signedPrincipalPivot_le_iff_rank_convex_combo_const
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    A.signedPrincipalPivot ≤ B.signedPrincipalPivot ↔
      ∃ r : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)).rank = r := by
  have hA₂₂ : A.toBlocks₂₂.IsHermitian :=
    IsHermitian.ext fun i j ↦ hA.apply (Sum.inr i) (Sum.inr j)
  have hB₂₂ : B.toBlocks₂₂.IsHermitian :=
    IsHermitian.ext fun i j ↦ hB.apply (Sum.inr i) (Sum.inr j)
  have hAB₂₂ : A.toBlocks₂₂ ≤ B.toBlocks₂₂ := by
    rw [Matrix.le_iff]
    exact (Matrix.le_iff.mp hAB).toBlocks₂₂
  rw [hA.signedPrincipalPivot_le_iff_pinv_le hB hAB,
    hA₂₂.pinv_le_pinv_iff_rank_convex_combo_const hB₂₂ hAB₂₂]

/-- Under `A ≤ B` for Hermitian `A, B`, `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv` implies
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem IsHermitian.schurComplement₂₂_le_of_pinv_le {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (hpinv : B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
  schurComplement₂₂_le_of_signedPrincipalPivot_le
    ((hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mpr hpinv)

/-- Under `A ≤ B` for Hermitian `A, B`, constant rank of
`t ↦ ((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)` on `[0, 1]` implies
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem IsHermitian.schurComplement₂₂_le_of_rank_convex_combo_const
    {A B : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (hrank : ∃ r : ℕ,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • A.toBlocks₂₂ + t • B.toBlocks₂₂)).rank = r) :
    A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
  schurComplement₂₂_le_of_signedPrincipalPivot_le
    ((hA.signedPrincipalPivot_le_iff_rank_convex_combo_const hB hAB).mpr hrank)

end Monotonicity

/-! ### 3. Rank-Drop Obstruction and Degenerate Kernel-Mismatch Witnesses (`ex:an-pp-witnesses`) -/

section Witnesses

/-- **Rank-drop obstruction witness on `Fin 1 ⊕ Fin 1`**: `A = diag(0, -1)` and `B = diag(0, 1)`
are Hermitian with `A ≤ B`, yet `A.toBlocks₂₂` drops rank from `1` to `0` at `t = 1/2`, violating
both `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv` and `A.signedPrincipalPivot ≤ B.signedPrincipalPivot`.
-/
theorem exists_rankDrop_obstruction_signedPrincipalPivot {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜,
      A.IsHermitian ∧ B.IsHermitian ∧ A ≤ B ∧
        ¬ A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∧
        ¬ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
        A.toBlocks₂₂.rank = 1 ∧
        (((1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂)).rank = 0 := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 := Matrix.fromBlocks 0 0 0 (-1)
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 := Matrix.fromBlocks 0 0 0 1
  have hA : A.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, conjTranspose_zero, conjTranspose_zero, isHermitian_one.neg⟩
  have hB : B.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, conjTranspose_zero, conjTranspose_zero, isHermitian_one⟩
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff : B - A = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (1 + 1) := by
      ext (i | i) (j | j) <;> simp [A, B, sub_eq_add_neg]
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, PosSemidef.one.add PosSemidef.one⟩
  have hpinvA : A.toBlocks₂₂.pinv = -1 := by
    rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, pinv_neg, pinv_one]
  have hpinvB : B.toBlocks₂₂.pinv = 1 := by
    rw [show B.toBlocks₂₂ = (1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, pinv_one]
  have hnot_pinv : ¬ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv := by
    intro h
    have hdiag := (Matrix.le_iff.mp h).diag_nonneg (i := 0)
    rw [hpinvA, hpinvB] at hdiag
    have hreal : ((-2 : ℝ) : 𝕜) = ((-1 - 1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) := by
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq]
      norm_cast
    rw [← hreal, RCLike.ofReal_nonneg] at hdiag
    norm_num at hdiag
  have hnot_ppt : ¬ A.signedPrincipalPivot ≤ B.signedPrincipalPivot := fun h ↦
    hnot_pinv ((hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mp h)
  have hrankA : A.toBlocks₂₂.rank = 1 := by
    rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, rank_neg, rank_one,
      Fintype.card_fin]
  have hrank_mid : (((1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂)).rank = 0 := by
    have hzero : (1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂ = 0 := by
      rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl,
        show B.toBlocks₂₂ = (1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl,
        smul_neg, ← neg_smul, ← add_smul]
      norm_num
    rw [hzero, rank_zero]
  exact ⟨A, B, hA, hB, hAB, hnot_ppt, hnot_pinv, hrankA, hrank_mid⟩

/-- **Degenerate kernel-mismatch positive witness on `Fin 2 ⊕ Fin 2`**: for
`A = [[0, 0, 1, -1/2], [0, 0, 0, 0], [1, 0, 1/2, 1/2], [-1/2, 0, 1/2, 1/2]]` and
`B = [[1/2, 0, 1, -1/2], [0, 0, 0, 0], [1, 0, 1, 1], [-1/2, 0, 1, 1]]`, one has `A ≤ B`,
`B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot`, and
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`, even though
`¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin`. -/
theorem exists_degenerate_kernel_mismatch_signedPrincipalPivot {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜,
      A.IsHermitian ∧ B.IsHermitian ∧ A ≤ B ∧
        B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
        A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∧
        A.schurComplement₂₂ ≤ B.schurComplement₂₂ ∧
        ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin := by
  let A₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := 0
  let B₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    diagonal (fun i : Fin 2 ↦ if i = 0 then ((2 : ℝ)⁻¹ : 𝕜) else 0)
  let C₁₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else -((2 : ℝ)⁻¹ : 𝕜)) else 0
  let J₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ : Fin 2 ↦ 1
  let A₂₂ : Matrix (Fin 2) (Fin 2) 𝕜 := ((2 : ℝ)⁻¹ : 𝕜) • J₂
  let B₂₂ : Matrix (Fin 2) (Fin 2) 𝕜 := J₂
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromBlocks A₁₁ C₁₂ C₁₂ᴴ A₂₂
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromBlocks B₁₁ C₁₂ C₁₂ᴴ B₂₂
  let r : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 1 else 0
  have hJ₂_eq : J₂ = rᴴ * r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J₂, r, Matrix.mul_apply, conjTranspose_apply]
  have hB₂₂_psd : B₂₂.PosSemidef :=
    show J₂.PosSemidef from hJ₂_eq ▸ posSemidef_conjTranspose_mul_self r
  have hA₂₂_psd : A₂₂.PosSemidef := by
    have hsmul : A₂₂ = (2 : ℝ)⁻¹ • B₂₂ := by
      simp [A₂₂, B₂₂, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [hsmul]
    exact hB₂₂_psd.smul (by positivity)
  have hB₁₁_psd : B₁₁.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i
    · dsimp
      rw [← RCLike.ofReal_inv, RCLike.ofReal_nonneg]
      norm_num
    · simp
  have hA : A.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, rfl, conjTranspose_conjTranspose C₁₂, hA₂₂_psd.isHermitian⟩
  have hB : B.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨hB₁₁_psd.isHermitian, rfl, conjTranspose_conjTranspose C₁₂, hB₂₂_psd.isHermitian⟩
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff₂₂ : B₂₂ - A₂₂ = A₂₂ := by
      have h1 : B₂₂ = (1 : ℝ) • J₂ := by simp [B₂₂]
      have h2 : A₂₂ = (2 : ℝ)⁻¹ • J₂ := by simp [A₂₂, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rw [h1, h2, ← sub_smul]
      norm_num
    have hdiff : B - A = Matrix.fromBlocks B₁₁ 0 0 A₂₂ := by
      ext (i | i) (j | j)
      · simp [B, A, A₁₁]
      · simp [B, A]
      · simp [B, A]
      · simpa [B, A] using congrFun (congrFun hdiff₂₂ i) j
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨hB₁₁_psd, hA₂₂_psd⟩
  have hAB₂₂ : A.toBlocks₂₂ ≤ B.toBlocks₂₂ := by
    rw [Matrix.le_iff]
    exact (Matrix.le_iff.mp hAB).toBlocks₂₂
  have hker₂₂ : LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    change A₂₂ *ᵥ x = 0 ↔ B₂₂ *ᵥ x = 0
    have hsmul : A₂₂ = (2 : ℝ)⁻¹ • B₂₂ := by
      simp [A₂₂, B₂₂, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [hsmul, smul_mulVec, smul_eq_zero_iff_right (by norm_num)]
  have hpinv : B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv :=
    (hA₂₂_psd.pinv_le_pinv_iff_ker_eq hAB₂₂).mpr hker₂₂
  have hppt : A.signedPrincipalPivot ≤ B.signedPrincipalPivot :=
    (hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mpr hpinv
  have hschur : A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
    schurComplement₂₂_le_of_signedPrincipalPivot_le hppt
  have hnot_ker :
      ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin := by
    intro hle
    let v : Fin 2 → 𝕜 := ![-1, 1]
    have hv_in : v ∈ LinearMap.ker B.toBlocks₂₂.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i
      fin_cases i <;>
        simp [B, B₂₂, J₂, v, mulVec, dotProduct, Fin.sum_univ_two]
    have hv_out := LinearMap.mem_ker.mp (hle hv_in)
    have h0 := congrFun hv_out 0
    have h0' : (1 : 𝕜) * (-1) + (-((2 : ℝ)⁻¹ : 𝕜)) * 1 = 0 := by
      simpa [mulVecLin_apply, toBlocks_fromBlocks₁₂, mulVec, dotProduct, Fin.sum_univ_two,
        B, C₁₂, v] using h0
    have h0R : ((-1 + -(2 : ℝ)⁻¹ : ℝ) : 𝕜) = 0 := by
      simpa [RCLike.ofReal_add, RCLike.ofReal_neg, RCLike.ofReal_one] using h0'
    rw [RCLike.ofReal_eq_zero] at h0R
    norm_num at h0R
  exact ⟨A, B, hA, hB, hAB, hpinv, hppt, hschur, hnot_ker⟩

end Witnesses

end Matrix
