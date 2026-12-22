module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block Gershgorin Localization Theorem (Feingold–Varga)

This module formalizes Feingold and Varga's block generalization of Gershgorin's circle theorem
for finite block-partitioned square matrices (`Matrix.ofSigmaBlocks`) over normed fields and
`ℝ`/`ℂ`:

1. **Supremum vector norm and induced `ℓ_∞` matrix norm**: `Matrix.vecLinftyNorm` and
   `Matrix.blockLinftyNorm`, with nonnegativity, submultiplicativity under `Matrix.mulVec` and
   matrix multiplication, and triangle inequalities.
2. **Feingold–Varga block lower bound**: `Matrix.blockLowerBound X` defined as
   `inf { ‖X *ᵥ x‖_∞ : ‖x‖_∞ = 1 }`, with lower-bound inequality
   `X.blockLowerBound * vecLinftyNorm x ≤ vecLinftyNorm (X *ᵥ x)`, vanishing on singular
   matrices, and exact identification with `‖X⁻¹‖_∞⁻¹` for invertible matrices over `RCLike`
   fields (`ℝ`, `ℂ`).
3. **Block Gershgorin sets and spectral localization**: `Matrix.blockGershgorinSet B i`,
   proving that every eigenvalue and every characteristic-polynomial root of
   `Matrix.ofSigmaBlocks B` lies in `⋃ i, Matrix.blockGershgorinSet B i` (Feingold–Varga,
   1962, Theorem 1), together with a sufficient block-Gershgorin criterion for
   `Matrix.IsHurwitzStable`.
4. **Two-block witness and sharpness**: concrete `2 × 2` real block-matrix witness showing
   strict left-half-plane localization and Hurwitz stability, and a sharpness counterexample where
   a block Gershgorin set reaches the imaginary axis.

## Main declarations

- `Matrix.vecLinftyNorm`, `Matrix.blockLinftyNorm`, `Matrix.blockLowerBound`.
- `Matrix.blockGershgorinSet`, `Matrix.mem_blockGershgorinSet_iff`,
  `Matrix.exists_mem_blockGershgorinSet_of_hasEigenvalue`,
  `Matrix.isRoot_charpoly_mem_iUnion_blockGershgorinSet`.
- `Matrix.isHurwitzStable_ofSigmaBlocks_of_blockGershgorinSet_subset_leftHalfPlane`.
- `Matrix.exists_isHurwitzStable_of_blockGershgorinSet_witness`,
  `Matrix.exists_zero_mem_blockGershgorinSet_counterexample`.

## References

* Yangzhou Chen, Lanhao Zhao, *Decentralized design of consensus protocols with minimal
  communication links based on directed spanning tree*, arXiv:2603.16182 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section LinftyNorm

variable {κ κ₁ κ₂ 𝕜 : Type*} [NormedAddCommGroup 𝕜]

/-- The `ℓ_∞` supremum norm `max_i ‖x i‖` of a finitely indexed vector (with `0` on empty index
types). -/
noncomputable def vecLinftyNorm [Fintype κ] (x : κ → 𝕜) : ℝ :=
  ((Finset.univ.sup fun i : κ ↦ ‖x i‖₊ : NNReal) : ℝ)

theorem vecLinftyNorm_def [Fintype κ] (x : κ → 𝕜) :
    vecLinftyNorm x = ((Finset.univ.sup fun i : κ ↦ ‖x i‖₊ : NNReal) : ℝ) :=
  rfl

theorem vecLinftyNorm_nonneg [Fintype κ] (x : κ → 𝕜) : 0 ≤ vecLinftyNorm x :=
  NNReal.coe_nonneg _

theorem norm_apply_le_vecLinftyNorm [Fintype κ] (x : κ → 𝕜) (i : κ) :
    ‖x i‖ ≤ vecLinftyNorm x := by
  have hle : ‖x i‖₊ ≤ Finset.univ.sup (fun j : κ ↦ ‖x j‖₊) :=
    Finset.le_sup (f := fun j : κ ↦ ‖x j‖₊) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.mpr hle

theorem vecLinftyNorm_le_iff [Fintype κ] {x : κ → 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    vecLinftyNorm x ≤ r ↔ ∀ i : κ, ‖x i‖ ≤ r := by
  lift r to NNReal using hr
  rw [vecLinftyNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i ↦ NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ NNReal.coe_le_coe.mp (h i)⟩

theorem vecLinftyNorm_zero [Fintype κ] : vecLinftyNorm (0 : κ → 𝕜) = 0 := by
  apply le_antisymm _ (vecLinftyNorm_nonneg _)
  rw [vecLinftyNorm_le_iff (x := (0 : κ → 𝕜)) le_rfl]
  intro i
  simp

theorem vecLinftyNorm_eq_zero_iff [Fintype κ] (x : κ → 𝕜) :
    vecLinftyNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ vecLinftyNorm_zero⟩
  exact norm_le_zero_iff.mp (h ▸ norm_apply_le_vecLinftyNorm x i)

theorem exists_apply_norm_eq_vecLinftyNorm [Fintype κ] [Nonempty κ] (x : κ → 𝕜) :
    ∃ i : κ, ‖x i‖ = vecLinftyNorm x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : κ ↦ ‖x j‖₊)
  exact ⟨i, congrArg NNReal.toReal hi.symm⟩

theorem vecLinftyNorm_add_le [Fintype κ] (x y : κ → 𝕜) :
    vecLinftyNorm (x + y) ≤ vecLinftyNorm x + vecLinftyNorm y := by
  rw [vecLinftyNorm_le_iff (x := x + y)
    (add_nonneg (vecLinftyNorm_nonneg x) (vecLinftyNorm_nonneg y))]
  intro i
  exact (norm_add_le (x i) (y i)).trans
    (add_le_add (norm_apply_le_vecLinftyNorm x i) (norm_apply_le_vecLinftyNorm y i))

theorem vecLinftyNorm_neg [Fintype κ] (x : κ → 𝕜) :
    vecLinftyNorm (-x) = vecLinftyNorm x := by
  simp [vecLinftyNorm_def]

theorem vecLinftyNorm_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] [Fintype κ]
    (c : 𝕜') (x : κ → 𝕜) :
    vecLinftyNorm (c • x) = ‖c‖ * vecLinftyNorm x := by
  apply le_antisymm
  · rw [vecLinftyNorm_le_iff (x := c • x) (mul_nonneg (norm_nonneg c) (vecLinftyNorm_nonneg x))]
    intro i
    simp only [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_vecLinftyNorm x i) (norm_nonneg c)
  · by_cases hne : Nonempty κ
    · obtain ⟨i, hi⟩ := exists_apply_norm_eq_vecLinftyNorm x
      rw [← hi, ← norm_smul]
      exact norm_apply_le_vecLinftyNorm (c • x) i
    · rw [not_nonempty_iff] at hne
      have hx0 : x = 0 := funext fun i ↦ (hne.false i).elim
      subst hx0
      simp [vecLinftyNorm_zero]

/-- The induced `ℓ_∞` matrix operator norm `max_i ∑_j ‖A i j‖` (with `0` when the row index type
is empty). -/
noncomputable def blockLinftyNorm [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) : ℝ :=
  ((Finset.univ.sup fun i : κ₁ ↦ ∑ j : κ₂, ‖A i j‖₊ : NNReal) : ℝ)

theorem blockLinftyNorm_def [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) :
    A.blockLinftyNorm = ((Finset.univ.sup fun i : κ₁ ↦ ∑ j : κ₂, ‖A i j‖₊ : NNReal) : ℝ) :=
  rfl

theorem blockLinftyNorm_nonneg [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) :
    0 ≤ A.blockLinftyNorm :=
  NNReal.coe_nonneg _

theorem rowSum_norm_le_blockLinftyNorm [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) (i : κ₁) :
    ∑ j : κ₂, ‖A i j‖ ≤ A.blockLinftyNorm := by
  have hle : (∑ j : κ₂, ‖A i j‖₊) ≤ Finset.univ.sup (fun r : κ₁ ↦ ∑ j : κ₂, ‖A r j‖₊) :=
    Finset.le_sup (f := fun r : κ₁ ↦ ∑ j : κ₂, ‖A r j‖₊) (Finset.mem_univ i)
  simpa [blockLinftyNorm_def, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle

theorem blockLinftyNorm_le_iff [Fintype κ₁] [Fintype κ₂] {A : Matrix κ₁ κ₂ 𝕜} {r : ℝ}
    (hr : 0 ≤ r) :
    A.blockLinftyNorm ≤ r ↔ ∀ i : κ₁, ∑ j : κ₂, ‖A i j‖ ≤ r := by
  lift r to NNReal using hr
  rw [blockLinftyNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : ((∑ j : κ₂, ‖A i j‖₊ : NNReal) : ℝ) ≤ (r : ℝ) :=
      NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
    simpa [NNReal.coe_sum] using hi
  · rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    exact h i

@[simp]
theorem blockLinftyNorm_zero [Fintype κ₁] [Fintype κ₂] :
    (0 : Matrix κ₁ κ₂ 𝕜).blockLinftyNorm = 0 := by
  apply le_antisymm _ (blockLinftyNorm_nonneg _)
  rw [blockLinftyNorm_le_iff (A := (0 : Matrix κ₁ κ₂ 𝕜)) le_rfl]
  intro i
  simp

@[simp]
theorem blockLinftyNorm_neg [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) :
    (-A).blockLinftyNorm = A.blockLinftyNorm := by
  simp [blockLinftyNorm_def, Matrix.neg_apply]

theorem blockLinftyNorm_add_le [Fintype κ₁] [Fintype κ₂] (A B : Matrix κ₁ κ₂ 𝕜) :
    (A + B).blockLinftyNorm ≤ A.blockLinftyNorm + B.blockLinftyNorm := by
  rw [blockLinftyNorm_le_iff (A := A + B)
    (add_nonneg (blockLinftyNorm_nonneg A) (blockLinftyNorm_nonneg B))]
  intro i
  calc
    ∑ j : κ₂, ‖(A + B) i j‖ ≤ ∑ j : κ₂, (‖A i j‖ + ‖B i j‖) :=
      Finset.sum_le_sum fun j _ ↦ norm_add_le (A i j) (B i j)
    _ = (∑ j : κ₂, ‖A i j‖) + ∑ j : κ₂, ‖B i j‖ := Finset.sum_add_distrib
    _ ≤ A.blockLinftyNorm + B.blockLinftyNorm :=
      add_le_add (rowSum_norm_le_blockLinftyNorm A i) (rowSum_norm_le_blockLinftyNorm B i)

theorem blockLinftyNorm_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜]
    [Fintype κ₁] [Fintype κ₂] (c : 𝕜') (A : Matrix κ₁ κ₂ 𝕜) :
    (c • A).blockLinftyNorm = ‖c‖ * A.blockLinftyNorm := by
  apply le_antisymm
  · rw [blockLinftyNorm_le_iff (A := c • A)
      (mul_nonneg (norm_nonneg c) (blockLinftyNorm_nonneg A))]
    intro i
    simp only [Matrix.smul_apply, norm_smul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rowSum_norm_le_blockLinftyNorm A i) (norm_nonneg c)
  · by_cases hne : Nonempty κ₁
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun r : κ₁ ↦ ∑ j : κ₂, ‖A r j‖₊)
      have hAnorm : A.blockLinftyNorm = ∑ j : κ₂, ‖A i j‖ := by
        have hcoe : ((Finset.univ.sup fun r : κ₁ ↦ ∑ j : κ₂, ‖A r j‖₊ : NNReal) : ℝ) =
            ((∑ j : κ₂, ‖A i j‖₊ : NNReal) : ℝ) := congrArg NNReal.toReal hi
        simpa [blockLinftyNorm_def, NNReal.coe_sum] using hcoe
      rw [hAnorm, Finset.mul_sum]
      have hsum : ∑ j : κ₂, ‖c‖ * ‖A i j‖ = ∑ j : κ₂, ‖(c • A) i j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [norm_smul]
      rw [hsum]
      exact rowSum_norm_le_blockLinftyNorm (c • A) i
    · rw [not_nonempty_iff] at hne
      have hA0 : A = 0 := Matrix.ext fun i _ ↦ (hne.false i).elim
      subst hA0
      simp only [smul_zero, blockLinftyNorm_zero, mul_zero, le_rfl]

end LinftyNorm

section NormedFieldOps

variable {κ κ₁ κ₂ κ₃ 𝕜 : Type*} [NormedField 𝕜]

/-- Submultiplicativity of the `ℓ_∞` induced matrix norm on matrix-vector products. -/
theorem vecLinftyNorm_mulVec_le [Fintype κ₁] [Fintype κ₂] (A : Matrix κ₁ κ₂ 𝕜) (x : κ₂ → 𝕜) :
    vecLinftyNorm (A *ᵥ x) ≤ A.blockLinftyNorm * vecLinftyNorm x := by
  rw [vecLinftyNorm_le_iff (x := A *ᵥ x)
    (mul_nonneg (blockLinftyNorm_nonneg A) (vecLinftyNorm_nonneg x))]
  intro i
  calc
    ‖(A *ᵥ x) i‖ = ‖∑ j : κ₂, A i j * x j‖ := rfl
    _ ≤ ∑ j : κ₂, ‖A i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : κ₂, ‖A i j‖ * ‖x j‖ := by simp [norm_mul]
    _ ≤ ∑ j : κ₂, ‖A i j‖ * vecLinftyNorm x :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_apply_le_vecLinftyNorm x j) (norm_nonneg _)
    _ = (∑ j : κ₂, ‖A i j‖) * vecLinftyNorm x := (Finset.sum_mul _ _ _).symm
    _ ≤ A.blockLinftyNorm * vecLinftyNorm x :=
      mul_le_mul_of_nonneg_right (rowSum_norm_le_blockLinftyNorm A i) (vecLinftyNorm_nonneg x)

/-- Submultiplicativity of the `ℓ_∞` induced matrix norm on matrix products. -/
theorem blockLinftyNorm_mul_le [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (A : Matrix κ₁ κ₂ 𝕜) (B : Matrix κ₂ κ₃ 𝕜) :
    (A * B).blockLinftyNorm ≤ A.blockLinftyNorm * B.blockLinftyNorm := by
  rw [blockLinftyNorm_le_iff (A := A * B)
    (mul_nonneg (blockLinftyNorm_nonneg A) (blockLinftyNorm_nonneg B))]
  intro i
  calc
    ∑ k : κ₃, ‖(A * B) i k‖ = ∑ k : κ₃, ‖∑ j : κ₂, A i j * B j k‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply]
    _ ≤ ∑ k : κ₃, ∑ j : κ₂, ‖A i j * B j k‖ := Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
    _ = ∑ j : κ₂, ∑ k : κ₃, ‖A i j‖ * ‖B j k‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
    _ = ∑ j : κ₂, ‖A i j‖ * ∑ k : κ₃, ‖B j k‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : κ₂, ‖A i j‖ * B.blockLinftyNorm :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (rowSum_norm_le_blockLinftyNorm B j) (norm_nonneg _)
    _ = (∑ j : κ₂, ‖A i j‖) * B.blockLinftyNorm := (Finset.sum_mul _ _ _).symm
    _ ≤ A.blockLinftyNorm * B.blockLinftyNorm :=
      mul_le_mul_of_nonneg_right (rowSum_norm_le_blockLinftyNorm A i) (blockLinftyNorm_nonneg B)

theorem blockLinftyNorm_one [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    (1 : Matrix κ κ 𝕜).blockLinftyNorm = 1 := by
  apply le_antisymm
  · rw [blockLinftyNorm_le_iff (A := (1 : Matrix κ κ 𝕜)) zero_le_one]
    intro i
    have hrow : ∑ j : κ, ‖(1 : Matrix κ κ 𝕜) i j‖ = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    exact hrow.le
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    have hrow : ∑ j : κ, ‖(1 : Matrix κ κ 𝕜) i₀ j‖ = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact (hi (Finset.mem_univ i₀)).elim
    exact hrow ▸ rowSum_norm_le_blockLinftyNorm (1 : Matrix κ κ 𝕜) i₀

/-- Feingold–Varga's lower-bound quantity `inf { ‖X *ᵥ x‖_∞ : ‖x‖_∞ = 1 }` (denoted
`(\|X⁻¹\|)⁻¹` when `X` is invertible, and `0` when `X` is singular or `κ` is empty). -/
noncomputable def blockLowerBound [Fintype κ] (X : Matrix κ κ 𝕜) : ℝ :=
  sInf { r : ℝ | ∃ x : κ → 𝕜, vecLinftyNorm x = 1 ∧ r = vecLinftyNorm (X *ᵥ x) }

theorem blockLowerBound_def [Fintype κ] (X : Matrix κ κ 𝕜) :
    X.blockLowerBound =
      sInf { r : ℝ | ∃ x : κ → 𝕜, vecLinftyNorm x = 1 ∧ r = vecLinftyNorm (X *ᵥ x) } :=
  rfl

theorem blockLowerBound_nonneg [Fintype κ] (X : Matrix κ κ 𝕜) :
    0 ≤ X.blockLowerBound := by
  rw [blockLowerBound_def]
  refine Real.sInf_nonneg fun r hr ↦ ?_
  rcases hr with ⟨x, _, rfl⟩
  exact vecLinftyNorm_nonneg _

theorem blockLowerBound_le_vecLinftyNorm_mulVec [Fintype κ] (X : Matrix κ κ 𝕜)
    {x : κ → 𝕜} (hx : vecLinftyNorm x = 1) :
    X.blockLowerBound ≤ vecLinftyNorm (X *ᵥ x) := by
  rw [blockLowerBound_def]
  refine csInf_le ⟨0, fun r ⟨y, _, hy⟩ ↦ hy ▸ vecLinftyNorm_nonneg _⟩ ?_
  exact ⟨x, hx, rfl⟩

/-- Fundamental lower-bound inequality `X.blockLowerBound * ‖x‖_∞ ≤ ‖X *ᵥ x‖_∞`. -/
theorem blockLowerBound_mul_vecLinftyNorm_le [Fintype κ] (X : Matrix κ κ 𝕜) (x : κ → 𝕜) :
    X.blockLowerBound * vecLinftyNorm x ≤ vecLinftyNorm (X *ᵥ x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [vecLinftyNorm_zero]
  · have hnonempty : Nonempty κ := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hx0 (funext fun i ↦ (h.false i).elim)
    obtain ⟨i₀, hi₀⟩ := exists_apply_norm_eq_vecLinftyNorm x
    have hxi₀ : x i₀ ≠ 0 := by
      intro h0
      apply hx0
      rw [← vecLinftyNorm_eq_zero_iff, ← hi₀, h0, norm_zero]
    let u : κ → 𝕜 := (x i₀)⁻¹ • x
    have hu : vecLinftyNorm u = 1 := by
      rw [vecLinftyNorm_smul, norm_inv, hi₀, inv_mul_cancel₀]
      rw [← hi₀]
      exact norm_ne_zero_iff.mpr hxi₀
    have hlb : X.blockLowerBound ≤ vecLinftyNorm (X *ᵥ u) :=
      blockLowerBound_le_vecLinftyNorm_mulVec X hu
    have hmul : X *ᵥ u = (x i₀)⁻¹ • (X *ᵥ x) := mulVec_smul X (x i₀)⁻¹ x
    rw [hmul, vecLinftyNorm_smul, norm_inv, hi₀] at hlb
    have hpos : 0 < vecLinftyNorm x := by
      rw [← hi₀]
      exact norm_pos_iff.mpr hxi₀
    calc
      X.blockLowerBound * vecLinftyNorm x
        ≤ ((vecLinftyNorm x)⁻¹ * vecLinftyNorm (X *ᵥ x)) * vecLinftyNorm x :=
          mul_le_mul_of_nonneg_right hlb hpos.le
      _ = vecLinftyNorm (X *ᵥ x) := by
          rw [mul_assoc, mul_comm (vecLinftyNorm (X *ᵥ x)), ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul]

/-- If `X` has a nontrivial null vector, then `X.blockLowerBound = 0`. -/
theorem blockLowerBound_eq_zero_of_mulVec_eq_zero [Fintype κ] {X : Matrix κ κ 𝕜}
    {x : κ → 𝕜} (hx : x ≠ 0) (hXx : X *ᵥ x = 0) :
    X.blockLowerBound = 0 := by
  have hle := blockLowerBound_mul_vecLinftyNorm_le X x
  rw [hXx, vecLinftyNorm_zero] at hle
  have hnorm : vecLinftyNorm x ≠ 0 := mt (vecLinftyNorm_eq_zero_iff x).mp hx
  have hpos : 0 < vecLinftyNorm x := lt_of_le_of_ne (vecLinftyNorm_nonneg x) hnorm.symm
  have hnonpos : X.blockLowerBound ≤ 0 := nonpos_of_mul_nonpos_left hle hpos
  exact le_antisymm hnonpos (blockLowerBound_nonneg X)

theorem inv_blockLinftyNorm_le_blockLowerBound [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {X : Matrix κ κ 𝕜} (hX : IsUnit X) :
    X⁻¹.blockLinftyNorm⁻¹ ≤ X.blockLowerBound := by
  rcases isUnit_iff_exists_inv.mp hX with ⟨Y, hXY⟩
  have hY : X⁻¹ = Y := inv_eq_right_inv hXY
  have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
  have hYpos : 0 < Y.blockLinftyNorm := by
    by_contra hle
    have hY0 : Y.blockLinftyNorm = 0 :=
      le_antisymm (not_lt.mp hle) (blockLinftyNorm_nonneg Y)
    have h1 : (1 : Matrix κ κ 𝕜).blockLinftyNorm ≤ Y.blockLinftyNorm * X.blockLinftyNorm := by
      rw [← hYX]
      exact blockLinftyNorm_mul_le Y X
    rw [blockLinftyNorm_one, hY0, zero_mul] at h1
    linarith
  rw [hY, blockLowerBound_def]
  refine le_csInf ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    refine ⟨vecLinftyNorm (X *ᵥ Pi.single i₀ 1), Pi.single i₀ 1, ?_, rfl⟩
    apply le_antisymm
    · rw [vecLinftyNorm_le_iff (x := Pi.single i₀ (1 : 𝕜)) zero_le_one]
      intro i
      by_cases hi : i = i₀ <;> simp [hi]
    · exact le_trans (by simp) (norm_apply_le_vecLinftyNorm (Pi.single i₀ (1 : 𝕜)) i₀)
  · rintro r ⟨u, hu, rfl⟩
    have h1 : 1 ≤ Y.blockLinftyNorm * vecLinftyNorm (X *ᵥ u) := by
      calc
        1 = vecLinftyNorm u := hu.symm
        _ = vecLinftyNorm ((Y * X) *ᵥ u) := by rw [hYX, one_mulVec]
        _ = vecLinftyNorm (Y *ᵥ (X *ᵥ u)) := by rw [mulVec_mulVec]
        _ ≤ Y.blockLinftyNorm * vecLinftyNorm (X *ᵥ u) := vecLinftyNorm_mulVec_le Y (X *ᵥ u)
    have hXu_pos : 0 < vecLinftyNorm (X *ᵥ u) := by
      by_contra h0
      have heq : vecLinftyNorm (X *ᵥ u) = 0 :=
        le_antisymm (not_lt.mp h0) (vecLinftyNorm_nonneg _)
      rw [heq, mul_zero] at h1
      linarith
    rw [inv_le_comm₀ hYpos hXu_pos]
    calc
      (vecLinftyNorm (X *ᵥ u))⁻¹ = 1 * (vecLinftyNorm (X *ᵥ u))⁻¹ := (one_mul _).symm
      _ ≤ (Y.blockLinftyNorm * vecLinftyNorm (X *ᵥ u)) * (vecLinftyNorm (X *ᵥ u))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hXu_pos.le)
      _ = Y.blockLinftyNorm := by
          rw [mul_assoc, mul_inv_cancel₀ hXu_pos.ne', mul_one]

end NormedFieldOps

section RCLikeExact

variable {κ 𝕜 : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Over `RCLike` scalar fields (`ℝ` or `ℂ`), Feingold–Varga's lower bound for an invertible
matrix `X` equals `(X⁻¹.blockLinftyNorm)⁻¹` exactly. -/
theorem blockLowerBound_eq_inv_blockLinftyNorm_of_isUnit {X : Matrix κ κ 𝕜} (hX : IsUnit X) :
    X.blockLowerBound = X⁻¹.blockLinftyNorm⁻¹ := by
  apply le_antisymm _ (inv_blockLinftyNorm_le_blockLowerBound hX)
  rcases isUnit_iff_exists_inv.mp hX with ⟨Y, hXY⟩
  have hY : X⁻¹ = Y := inv_eq_right_inv hXY
  have hYX : Y * X = 1 := mul_eq_one_comm.mp hXY
  rw [hY]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun r : κ ↦ ∑ j : κ, ‖Y r j‖₊)
  have hYnorm : Y.blockLinftyNorm = ∑ j : κ, ‖Y i₀ j‖ := by
    have hcoe : ((Finset.univ.sup fun r : κ ↦ ∑ j : κ, ‖Y r j‖₊ : NNReal) : ℝ) =
        ((∑ j : κ, ‖Y i₀ j‖₊ : NNReal) : ℝ) := congrArg NNReal.toReal hi₀
    simpa [blockLinftyNorm_def, NNReal.coe_sum] using hcoe
  let y : κ → 𝕜 := fun j ↦
    if h : Y i₀ j = 0 then 1 else RCLike.ofReal ‖Y i₀ j‖ / Y i₀ j
  have hy_norm : ∀ j : κ, ‖y j‖ = 1 := by
    intro j
    dsimp only [y]
    split_ifs with h
    · simp
    · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hy_linfty : vecLinftyNorm y = 1 := by
    apply le_antisymm
    · rw [vecLinftyNorm_le_iff (x := y) zero_le_one]
      intro j
      exact (hy_norm j).le
    · obtain ⟨j₀⟩ := ‹Nonempty κ›
      exact (hy_norm j₀).symm.le.trans (norm_apply_le_vecLinftyNorm y j₀)
  have hYy_ge : Y.blockLinftyNorm ≤ vecLinftyNorm (Y *ᵥ y) := by
    rw [hYnorm]
    have hrow : (Y *ᵥ y) i₀ = RCLike.ofReal (∑ j : κ, ‖Y i₀ j‖) := by
      simp only [mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [y]
      split_ifs with h
      · simp [h]
      · rw [mul_div_cancel₀ _ h]
    calc
      ∑ j : κ, ‖Y i₀ j‖ = ‖(RCLike.ofReal (∑ j : κ, ‖Y i₀ j‖) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
      _ = ‖(Y *ᵥ y) i₀‖ := by rw [hrow]
      _ ≤ vecLinftyNorm (Y *ᵥ y) := norm_apply_le_vecLinftyNorm (Y *ᵥ y) i₀
  have hYpos : 0 < Y.blockLinftyNorm := by
    by_contra hle
    have hY0 : Y.blockLinftyNorm = 0 :=
      le_antisymm (not_lt.mp hle) (blockLinftyNorm_nonneg Y)
    have h1 : (1 : Matrix κ κ 𝕜).blockLinftyNorm ≤ Y.blockLinftyNorm * X.blockLinftyNorm := by
      rw [← hYX]
      exact blockLinftyNorm_mul_le Y X
    rw [blockLinftyNorm_one, hY0, zero_mul] at h1
    linarith
  have hlb : X.blockLowerBound * vecLinftyNorm (Y *ᵥ y) ≤ 1 := by
    calc
      X.blockLowerBound * vecLinftyNorm (Y *ᵥ y)
        ≤ vecLinftyNorm (X *ᵥ (Y *ᵥ y)) := blockLowerBound_mul_vecLinftyNorm_le X (Y *ᵥ y)
      _ = vecLinftyNorm ((X * Y) *ᵥ y) := by rw [mulVec_mulVec]
      _ = vecLinftyNorm y := by rw [hXY, one_mulVec]
      _ = 1 := hy_linfty
  have hlb2 : X.blockLowerBound * Y.blockLinftyNorm ≤ 1 :=
    (mul_le_mul_of_nonneg_left hYy_ge (blockLowerBound_nonneg X)).trans hlb
  have hlb3 : X.blockLowerBound ≤ Y.blockLinftyNorm⁻¹ := by
    calc
      X.blockLowerBound = (X.blockLowerBound * Y.blockLinftyNorm) * Y.blockLinftyNorm⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hYpos.ne', mul_one]
      _ ≤ 1 * Y.blockLinftyNorm⁻¹ :=
        mul_le_mul_of_nonneg_right hlb2 (inv_nonneg.mpr hYpos.le)
      _ = Y.blockLinftyNorm⁻¹ := one_mul _
  exact hlb3

end RCLikeExact

section BlockGershgorin

variable {α 𝕜 : Type*} [Fintype α] [NormedField 𝕜]
variable {ρ : α → Type*} [∀ i, Fintype (ρ i)]

/-- The `i`-th Feingold–Varga block Gershgorin region of a square block-partitioned matrix
`B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜`: the set of scalars `lam : 𝕜` for which
`blockLowerBound (B i i - lam • 1) ≤ ∑ j ≠ i, blockLinftyNorm (B i j)`. -/
def blockGershgorinSet [DecidableEq α] [∀ i, DecidableEq (ρ i)]
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (i : α) : Set 𝕜 :=
  { lam : 𝕜 |
    (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockLowerBound ≤
      ∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm }

theorem mem_blockGershgorinSet_iff [DecidableEq α] [∀ i, DecidableEq (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {i : α} {lam : 𝕜} :
    lam ∈ blockGershgorinSet B i ↔
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockLowerBound ≤
        ∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm :=
  Iff.rfl

private theorem mulVec_ofSigmaBlocks_block
    (B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜) (v : (Σ i, ρ i) → 𝕜) (i : α) :
    (fun r : ρ i ↦ ((ofSigmaBlocks B) *ᵥ v) ⟨i, r⟩) =
      ∑ j : α, B i j *ᵥ (fun s : ρ j ↦ v ⟨j, s⟩) := by
  ext r
  simp only [mulVec, dotProduct, ofSigmaBlocks_apply, Finset.sum_apply, Fintype.sum_sigma]

/-- **Feingold–Varga Block Gershgorin Theorem (eigenvalue form)**: every eigenvalue `lam : 𝕜` of
`Matrix.ofSigmaBlocks B` lies in `blockGershgorinSet B i` for some block index `i : α`. -/
theorem exists_mem_blockGershgorinSet_of_hasEigenvalue [DecidableEq α] [∀ i, DecidableEq (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (ofSigmaBlocks B)) lam) :
    ∃ i : α, lam ∈ blockGershgorinSet B i := by
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.right
  have hv_eq : (ofSigmaBlocks B) *ᵥ v = lam • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hv.left
  have hnonempty : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv_ne (funext fun ⟨i, _⟩ ↦ (h.false i).elim)
  let blockVec (j : α) : ρ j → 𝕜 := fun s ↦ v ⟨j, s⟩
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : α ↦ vecLinftyNorm (blockVec j))
      Finset.univ_nonempty
  have hvi_pos : 0 < vecLinftyNorm (blockVec i) := by
    by_contra hle
    have hvi0 : vecLinftyNorm (blockVec i) = 0 :=
      le_antisymm (not_lt.mp hle) (vecLinftyNorm_nonneg _)
    apply hv_ne
    ext ⟨j, s⟩
    have hvj0 : vecLinftyNorm (blockVec j) = 0 :=
      le_antisymm ((hi_max j (Finset.mem_univ j)).trans hvi0.le) (vecLinftyNorm_nonneg _)
    have hjs := (vecLinftyNorm_eq_zero_iff (blockVec j)).mp hvj0
    exact congrFun hjs s
  have hblock_eq :
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)) *ᵥ blockVec i =
        - ∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j := by
    have hrow_i : ∑ j : α, B i j *ᵥ blockVec j = lam • blockVec i := by
      rw [← mulVec_ofSigmaBlocks_block B v i, hv_eq]
      rfl
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow_i
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    have hsum_eq : (B i i *ᵥ blockVec i - lam • blockVec i) +
        ∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j = 0 := by
      calc
        (B i i *ᵥ blockVec i - lam • blockVec i) +
            ∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j
          = (B i i *ᵥ blockVec i + ∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j) -
              lam • blockVec i := by abel
        _ = 0 := sub_eq_zero.mpr hrow_i
    exact eq_neg_of_add_eq_zero_left hsum_eq
  have hbound :
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockLowerBound * vecLinftyNorm (blockVec i) ≤
        (∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm) * vecLinftyNorm (blockVec i) := by
    calc
      (B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)).blockLowerBound * vecLinftyNorm (blockVec i)
        ≤ vecLinftyNorm ((B i i - lam • (1 : Matrix (ρ i) (ρ i) 𝕜)) *ᵥ blockVec i) :=
          blockLowerBound_mul_vecLinftyNorm_le _ _
      _ = vecLinftyNorm (- ∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j) := by rw [hblock_eq]
      _ = vecLinftyNorm (∑ j ∈ Finset.univ.erase i, B i j *ᵥ blockVec j) := vecLinftyNorm_neg _
      _ ≤ ∑ j ∈ Finset.univ.erase i, vecLinftyNorm (B i j *ᵥ blockVec j) := by
          refine Finset.induction_on (Finset.univ.erase i) ?_ ?_
          · simp [vecLinftyNorm_zero]
          · intro a s ha ih
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (vecLinftyNorm_add_le _ _).trans (add_le_add_right ih _)
      _ ≤ ∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm * vecLinftyNorm (blockVec j) :=
          Finset.sum_le_sum fun j _ ↦ vecLinftyNorm_mulVec_le (B i j) (blockVec j)
      _ ≤ ∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm * vecLinftyNorm (blockVec i) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (blockLinftyNorm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, (B i j).blockLinftyNorm) * vecLinftyNorm (blockVec i) :=
          (Finset.sum_mul _ _ _).symm
  refine ⟨i, ?_⟩
  rw [mem_blockGershgorinSet_iff]
  exact le_of_mul_le_mul_right hbound hvi_pos

/-- **Feingold–Varga Block Gershgorin Theorem (characteristic polynomial root form)**: every root
`lam : 𝕜` of `(Matrix.ofSigmaBlocks B).charpoly` belongs to `⋃ i, Matrix.blockGershgorinSet B i`. -/
theorem isRoot_charpoly_mem_iUnion_blockGershgorinSet [DecidableEq α] [∀ i, DecidableEq (ρ i)]
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) 𝕜} {lam : 𝕜}
    (hlam : (ofSigmaBlocks B).charpoly.IsRoot lam) :
    lam ∈ ⋃ i : α, blockGershgorinSet B i := by
  have hmem_spec : lam ∈ spectrum 𝕜 (Matrix.toLin' (ofSigmaBlocks B)) := by
    simpa [(ofSigmaBlocks B).spectrum_mulVecLin] using
      (ofSigmaBlocks B).mem_spectrum_iff_isRoot_charpoly.mpr hlam
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (ofSigmaBlocks B)) lam :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem_spec
  obtain ⟨i, hi⟩ := exists_mem_blockGershgorinSet_of_hasEigenvalue heig
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

end BlockGershgorin

section BlockGershgorinHurwitz

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {ρ : α → Type*} [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]

/-- **Block-Gershgorin Hurwitz Stability Criterion**: if every complex block Gershgorin region of
a real block-partitioned matrix `Matrix.ofSigmaBlocks B` lies strictly in the open left
half-plane `{ lam : ℂ | lam.re < 0 }`, then `Matrix.ofSigmaBlocks B` is Hurwitz stable. -/
theorem isHurwitzStable_ofSigmaBlocks_of_blockGershgorinSet_subset_leftHalfPlane
    {B : ∀ i j : α, Matrix (ρ i) (ρ j) ℝ}
    (hB : ∀ (i : α) (lam : ℂ),
      lam ∈ blockGershgorinSet (fun a b ↦ (B a b).map Complex.ofReal) i → lam.re < 0) :
    (ofSigmaBlocks B).IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  intro lam hlam
  have hmap : ((ofSigmaBlocks B).map (algebraMap ℝ ℂ)) =
      ofSigmaBlocks (fun a b ↦ (B a b).map Complex.ofReal) := by
    ext ⟨a, r⟩ ⟨b, s⟩
    simp
  have hroot : (ofSigmaBlocks (fun a b ↦ (B a b).map Complex.ofReal)).charpoly.IsRoot lam := by
    rw [Polynomial.IsRoot.def, ← hmap, Matrix.charpoly_map, Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hlam
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (isRoot_charpoly_mem_iUnion_blockGershgorinSet hroot)
  exact hB i lam hi

end BlockGershgorinHurwitz

section Witnesses

/-- Concrete `2 × 2` symmetric real block matrix `[[d₀, c], [c, d₁]]` with `1 × 1` blocks used
for non-vacuity and sharpness witnesses. -/
def blockGershgorinWitnessBlocks (d₀ d₁ c : ℝ) (i j : Fin 2) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  match i, j with
  | 0, 0 => Matrix.of fun _ _ ↦ d₀
  | 0, 1 => Matrix.of fun _ _ ↦ c
  | 1, 0 => Matrix.of fun _ _ ↦ c
  | 1, 1 => Matrix.of fun _ _ ↦ d₁

private theorem blockLowerBound_finOne_complex (w : ℂ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ w).blockLowerBound = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    have hzero : (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℂ)).blockLowerBound = 0 := by
      apply blockLowerBound_eq_zero_of_mulVec_eq_zero (x := fun _ : Fin 1 ↦ (1 : ℂ))
      · exact fun h ↦ one_ne_zero (congrFun h 0)
      · ext i; fin_cases i; simp [mulVec, dotProduct]
    simpa using hzero
  · have hunit : IsUnit (Matrix.of fun (_ _ : Fin 1) ↦ w) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa using Ne.isUnit hw
    rw [blockLowerBound_eq_inv_blockLinftyNorm_of_isUnit hunit]
    have hinv : (Matrix.of fun (_ _ : Fin 1) ↦ w)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹ := by
      apply inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hw]
    rw [hinv]
    have hnorm : (Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹).blockLinftyNorm = ‖w⁻¹‖ := by
      apply le_antisymm
      · rw [blockLinftyNorm_le_iff (A := Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹) (norm_nonneg _)]
        intro i; fin_cases i; simp
      · exact (by simp : ‖w⁻¹‖ ≤ ∑ j : Fin 1, ‖(Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹) 0 j‖).trans
          (rowSum_norm_le_blockLinftyNorm (Matrix.of fun (_ _ : Fin 1) ↦ w⁻¹) 0)
    rw [hnorm, norm_inv, inv_inv]

private lemma offDiagSum_blockGershgorinWitness_zero (d₀ d₁ c : ℝ) :
    ∑ j ∈ Finset.univ.erase (0 : Fin 2),
      ((blockGershgorinWitnessBlocks d₀ d₁ c 0 j).map Complex.ofReal).blockLinftyNorm = ‖c‖ := by
  have herase : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [herase, Finset.sum_singleton]
  let M := (blockGershgorinWitnessBlocks d₀ d₁ c 0 1).map Complex.ofReal
  change M.blockLinftyNorm = ‖c‖
  apply le_antisymm
  · rw [blockLinftyNorm_le_iff (A := M) (norm_nonneg _)]
    intro i; fin_cases i; simp [M, blockGershgorinWitnessBlocks]
  · exact (by simp [M, blockGershgorinWitnessBlocks] : ‖c‖ ≤ ∑ j : Fin 1, ‖M 0 j‖).trans
      (rowSum_norm_le_blockLinftyNorm M 0)

private lemma offDiagSum_blockGershgorinWitness_one (d₀ d₁ c : ℝ) :
    ∑ j ∈ Finset.univ.erase (1 : Fin 2),
      ((blockGershgorinWitnessBlocks d₀ d₁ c 1 j).map Complex.ofReal).blockLinftyNorm = ‖c‖ := by
  have herase : Finset.univ.erase (1 : Fin 2) = ({0} : Finset (Fin 2)) := by decide
  rw [herase, Finset.sum_singleton]
  let M := (blockGershgorinWitnessBlocks d₀ d₁ c 1 0).map Complex.ofReal
  change M.blockLinftyNorm = ‖c‖
  apply le_antisymm
  · rw [blockLinftyNorm_le_iff (A := M) (norm_nonneg _)]
    intro i; fin_cases i; simp [M, blockGershgorinWitnessBlocks]
  · exact (by simp [M, blockGershgorinWitnessBlocks] : ‖c‖ ≤ ∑ j : Fin 1, ‖M 0 j‖).trans
      (rowSum_norm_le_blockLinftyNorm M 0)

/-- Non-vacuity witness: the `2 × 2` real matrix `[-3, 1; 1, -4]` has block Gershgorin discs
`‖-3 - λ‖ ≤ 1` and `‖-4 - λ‖ ≤ 1` strictly in `{ Re λ < 0 }`, hence is Hurwitz stable. -/
theorem exists_isHurwitzStable_of_blockGershgorinSet_witness :
    ∃ M : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ,
      M.IsHurwitzStable ∧ M ⟨0, 0⟩ ⟨1, 0⟩ = 1 := by
  refine ⟨ofSigmaBlocks (blockGershgorinWitnessBlocks (-3) (-4) 1), ?_, rfl⟩
  apply isHurwitzStable_ofSigmaBlocks_of_blockGershgorinSet_subset_leftHalfPlane
  intro i lam hlam
  rw [mem_blockGershgorinSet_iff] at hlam
  fin_cases i
  · have hsum := offDiagSum_blockGershgorinWitness_zero (-3) (-4) 1
    have hdiag : ((blockGershgorinWitnessBlocks (-3) (-4) 1 0 0).map Complex.ofReal -
        lam • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        Matrix.of fun (_ _ : Fin 1) ↦ ((-3 : ℝ) : ℂ) - lam := by
      ext a b; fin_cases a; fin_cases b; simp [blockGershgorinWitnessBlocks]
    have hle : (Matrix.of fun (_ _ : Fin 1) ↦ ((-3 : ℝ) : ℂ) - lam).blockLowerBound ≤ 1 := by
      calc
        (Matrix.of fun (_ _ : Fin 1) ↦ ((-3 : ℝ) : ℂ) - lam).blockLowerBound
          ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 2),
              ((blockGershgorinWitnessBlocks (-3) (-4) 1 0 j).map Complex.ofReal).blockLinftyNorm :=
            by simpa [hdiag] using hlam
        _ = 1 := by simpa using hsum
    rw [blockLowerBound_finOne_complex] at hle
    have hre : |-3 - lam.re| ≤ ‖((-3 : ℝ) : ℂ) - lam‖ := by
      simpa using Complex.abs_re_le_norm (((-3 : ℝ) : ℂ) - lam)
    linarith [(abs_le.mp (hre.trans hle)).1]
  · have hsum := offDiagSum_blockGershgorinWitness_one (-3) (-4) 1
    have hdiag : ((blockGershgorinWitnessBlocks (-3) (-4) 1 1 1).map Complex.ofReal -
        lam • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        Matrix.of fun (_ _ : Fin 1) ↦ ((-4 : ℝ) : ℂ) - lam := by
      ext a b; fin_cases a; fin_cases b; simp [blockGershgorinWitnessBlocks]
    have hle : (Matrix.of fun (_ _ : Fin 1) ↦ ((-4 : ℝ) : ℂ) - lam).blockLowerBound ≤ 1 := by
      calc
        (Matrix.of fun (_ _ : Fin 1) ↦ ((-4 : ℝ) : ℂ) - lam).blockLowerBound
          ≤ ∑ j ∈ Finset.univ.erase (1 : Fin 2),
              ((blockGershgorinWitnessBlocks (-3) (-4) 1 1 j).map Complex.ofReal).blockLinftyNorm :=
            by simpa [hdiag] using hlam
        _ = 1 := by simpa using hsum
    rw [blockLowerBound_finOne_complex] at hle
    have hre : |-4 - lam.re| ≤ ‖((-4 : ℝ) : ℂ) - lam‖ := by
      simpa using Complex.abs_re_le_norm (((-4 : ℝ) : ℂ) - lam)
    linarith [(abs_le.mp (hre.trans hle)).1]

/-- Sharpness counterexample: for `[-1, 1; 1, -1]`, `0` belongs to the `0`-th block Gershgorin
set (`‖-1 - 0‖ ≤ 1`), illustrating that strict inclusion of block Gershgorin regions in the open
left half-plane is needed to exclude imaginary-axis eigenvalues. -/
theorem exists_zero_mem_blockGershgorinSet_counterexample :
    (0 : ℂ) ∈ blockGershgorinSet
      (fun i j : Fin 2 ↦
        (blockGershgorinWitnessBlocks (-1) (-1) 1 i j).map Complex.ofReal) 0 := by
  rw [mem_blockGershgorinSet_iff]
  have hsum := offDiagSum_blockGershgorinWitness_zero (-1) (-1) 1
  have hdiag : ((blockGershgorinWitnessBlocks (-1) (-1) 1 0 0).map Complex.ofReal -
      (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.of fun (_ _ : Fin 1) ↦ ((-1 : ℝ) : ℂ) - 0 := by
    ext a b; fin_cases a; fin_cases b; simp [blockGershgorinWitnessBlocks]
  rw [hdiag, blockLowerBound_finOne_complex]
  calc
    ‖((-1 : ℝ) : ℂ) - 0‖ = 1 := by simp
    _ ≤ ∑ j ∈ Finset.univ.erase (0 : Fin 2),
          ((blockGershgorinWitnessBlocks (-1) (-1) 1 0 j).map Complex.ofReal).blockLinftyNorm := by
      simpa using hsum.symm.le

end Witnesses

end Matrix
