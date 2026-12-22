/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.FKPHardy
public import PaperLib.Analysis.SequenceSpace.LpMatrixClass
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Cesàro-Type Sequence Spaces `GammaSpace` ($\Gamma_p$)

This module develops the weighted Cesàro-type Banach sequence spaces `GammaSpace 𝕜 p γ q hγ hq`
defined by positive weight sequences `γ, q : ℕ → ℝ` (`γ_n > 0`, `q_n > 0`) as the triangular
matrix domain `(ℓ^p)_G` associated with `G_{nk} = γ_n^{1/p} q_k` (`k ≤ n`) and `0` (`k > n`),
over real or complex scalars `[RCLike 𝕜]`:

* **Triangular matrix, explicit inverse, and Banach BK-space**: construction of `gammaMatrix` and
  its exact inverse `gammaInvMatrix`, `GammaSpace` as a `MatrixDomain` over `lp _ p`, canonical
  sequence membership `MemGammaSeq`, linear isometric equivalence `gammaSpaceEquivLp : Γ_p ≃ₗᵢ[𝕜]
  ℓ^p`, BK-space structure, and completeness.
* **Hilbert structure (`p = 2`) and non-Hilbert witness (`p ≠ 2`)**: `InnerProductSpace 𝕜`
  structure and parallelogram law at `p = 2`, together with the explicit basis counterexample
  showing failure of the parallelogram law whenever `p ≠ 2`.
* **Schauder basis and separability (`1 ≤ p < ∞`)**: transported basis `gammaSpaceBasis` (`u_n`,
  with `‖u_n‖ = 1` and exact coordinate functionals), plus separability of `GammaSpace` via
  `lp.separableSpace`.
* **Concrete specializations and strict inclusions**: `CesaroSpace` ($X_p$, `γ_n = (n + 1)^{-p}`,
  `q_n = 1`), `FKPSpace` ($W_p$, `γ_n = fkpHardyWeight p (n + 1)`, `q_n = 1`), the strict
  inclusions `ℓ^p ⊊ W_p ⊆ X_p` (`1 < p < ∞`), and `ℓ_∞ ⊊ Γ_p` for every `(γ, q)` satisfying
  `Summable (fun n ↦ γ n * (∑ k ≤ n, q k)^p)`.

## Main declarations

* `SequenceSpace.gammaMatrix`, `SequenceSpace.gammaInvMatrix`,
  `SequenceSpace.isTriangleMatrix_gammaMatrix`, `SequenceSpace.triMatrixInv_gammaMatrix`,
  `SequenceSpace.norm_gammaMatrix_transform_rpow`.
* `SequenceSpace.GammaSpace`, `SequenceSpace.MemGammaSeq`, `SequenceSpace.gammaSpaceToSeqLM`,
  `SequenceSpace.range_gammaSpaceToSeqLM`, `SequenceSpace.gammaSpaceEquivLp`,
  `SequenceSpace.isBKSpace_gammaSpace`, `SequenceSpace.norm_gammaSpace_rpow_eq_tsum`,
  `SequenceSpace.norm_gammaSpace_eq_tsum_rpow`.
* `SequenceSpace.instInnerProductSpaceGammaSpace`, `SequenceSpace.parallelogram_gammaSpace_two`,
  `SequenceSpace.exists_parallelogram_ne_gammaSpace`.
* `SequenceSpace.gammaSpaceBasis`, `SequenceSpace.norm_gammaSpaceBasis`,
  `SequenceSpace.gammaSpaceToSeqLM_gammaSpaceBasis`, `SequenceSpace.gammaSpaceBasis_coord`,
  `SequenceSpace.gammaSpace_separable`.
* `SequenceSpace.cesaroGamma`, `SequenceSpace.fkpGamma`, `SequenceSpace.CesaroSpace`,
  `SequenceSpace.FKPSpace`, `SequenceSpace.memGammaSeq_fkp_of_lp`,
  `SequenceSpace.memGammaSeq_cesaro_of_fkp`, `SequenceSpace.exists_memGammaSeq_fkp_not_lp`,
  `SequenceSpace.memGammaSeq_of_memLInftySeq`, `SequenceSpace.exists_memGammaSeq_not_memLInftySeq`.

## References

* Bikram Das, Atanu Manna, *On the improvements of Hardy and Copson inequalities*,
  arXiv:2209.02612 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal BigOperators InnerProductSpace

namespace SequenceSpace

/-! ### Section 1: Gamma matrices and exact triangular inverse -/

section GammaMatrix

/-- Weighted Cesàro-type lower-triangular infinite matrix `G_{nk} = γ_n^{1/p} q_k` for `k ≤ n`
and `0` for `k > n`. -/
noncomputable def gammaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n k : ℕ) : 𝕜 :=
  if k ≤ n then (((γ n) ^ (1 / p) * q k : ℝ) : 𝕜) else 0

theorem gammaMatrix_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n k : ℕ) :
    gammaMatrix 𝕜 p γ q n k =
      if k ≤ n then (((γ n) ^ (1 / p) * q k : ℝ) : 𝕜) else 0 := (rfl)

@[simp]
theorem gammaMatrix_apply_of_le (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    gammaMatrix 𝕜 p γ q n k = (((γ n) ^ (1 / p) * q k : ℝ) : 𝕜) := by
  simp [gammaMatrix, hk]

@[simp]
theorem gammaMatrix_apply_of_gt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) {n k : ℕ}
    (hk : n < k) : gammaMatrix 𝕜 p γ q n k = 0 := by
  simp [gammaMatrix, not_le.2 hk]

/-- Explicit triangular inverse `G⁻¹` of `gammaMatrix`: diagonal entries `γ_n^{-1/p} / q_n`,
subdiagonal entries `-γ_{n-1}^{-1/p} / q_n` (`k + 1 = n`), and `0` elsewhere. -/
noncomputable def gammaInvMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n k : ℕ) : 𝕜 :=
  if k = n then (((γ n) ^ (-(1 / p)) / q n : ℝ) : 𝕜)
  else if k + 1 = n then (-(((γ k) ^ (-(1 / p)) / q n : ℝ) : 𝕜))
  else 0

theorem gammaInvMatrix_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n k : ℕ) :
    gammaInvMatrix 𝕜 p γ q n k =
      if k = n then (((γ n) ^ (-(1 / p)) / q n : ℝ) : 𝕜)
      else if k + 1 = n then (-(((γ k) ^ (-(1 / p)) / q n : ℝ) : 𝕜))
      else 0 := (rfl)

@[simp]
theorem gammaInvMatrix_diag (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n : ℕ) :
    gammaInvMatrix 𝕜 p γ q n n = (((γ n) ^ (-(1 / p)) / q n : ℝ) : 𝕜) := by
  simp [gammaInvMatrix]

@[simp]
theorem gammaInvMatrix_subdiag (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) (n : ℕ) :
    gammaInvMatrix 𝕜 p γ q (n + 1) n = (-(((γ n) ^ (-(1 / p)) / q (n + 1) : ℝ) : 𝕜)) := by
  simp [gammaInvMatrix]

theorem gammaInvMatrix_apply_of_ne (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) {n k : ℕ}
    (h1 : k ≠ n) (h2 : k + 1 ≠ n) : gammaInvMatrix 𝕜 p γ q n k = 0 := by
  simp [gammaInvMatrix, h1, h2]

/-- Whenever `γ_n > 0` and `q_n > 0` for all `n`, `gammaMatrix 𝕜 p γ q` is a triangle matrix. -/
theorem isTriangleMatrix_gammaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) : IsTriangleMatrix (gammaMatrix 𝕜 p γ q) := by
  rw [isTriangleMatrix_def, isLowerTriangularMatrix_def]
  refine ⟨fun n k hk ↦ gammaMatrix_apply_of_gt 𝕜 p γ q hk, fun n ↦ ?_⟩
  rw [gammaMatrix_apply_of_le 𝕜 p γ q le_rfl]
  have hpos : 0 < (γ n) ^ (1 / p) * q n :=
    mul_pos (Real.rpow_pos_of_pos (hγ n) (1 / p)) (hq n)
  exact RCLike.ofReal_ne_zero.2 hpos.ne'

private lemma gammaInvMatrix_isLowerTriangular (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ) :
    IsLowerTriangularMatrix (gammaInvMatrix 𝕜 p γ q) :=
  (isLowerTriangularMatrix_def _).2 fun n k hk ↦
    gammaInvMatrix_apply_of_ne 𝕜 p γ q (by omega) (by omega)

/-- Formula for the coordinate `matrixTransform (gammaInvMatrix 𝕜 p γ q) x n`. -/
theorem matrixTransform_gammaInvMatrix_zero (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ)
    (x : ℕ → 𝕜) :
    matrixTransform (gammaInvMatrix 𝕜 p γ q) x 0 =
      (((γ 0) ^ (-(1 / p)) / q 0 : ℝ) : 𝕜) * x 0 := by
  rw [(gammaInvMatrix_isLowerTriangular 𝕜 p γ q).matrixTransform_apply]
  simp

/-- Formula for `matrixTransform (gammaInvMatrix 𝕜 p γ q) x (n + 1)`. -/
theorem matrixTransform_gammaInvMatrix_succ (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ)
    (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (gammaInvMatrix 𝕜 p γ q) x (n + 1) =
      (((γ (n + 1)) ^ (-(1 / p)) / q (n + 1) : ℝ) : 𝕜) * x (n + 1) -
        (((γ n) ^ (-(1 / p)) / q (n + 1) : ℝ) : 𝕜) * x n := by
  rw [(gammaInvMatrix_isLowerTriangular 𝕜 p γ q).matrixTransform_apply,
    Finset.sum_range_succ, gammaInvMatrix_diag, Finset.sum_range_succ, gammaInvMatrix_subdiag,
    Finset.sum_eq_zero, zero_add]
  · simp [sub_eq_add_neg, add_comm]
  · intro k hk
    have hkn : k < n := Finset.mem_range.1 hk
    rw [gammaInvMatrix_apply_of_ne 𝕜 p γ q (by omega) (by omega), zero_mul]

/-- Explicit matrix transform formula for `gammaMatrix 𝕜 p γ q`. -/
theorem matrixTransform_gammaMatrix_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) (γ q : ℕ → ℝ)
    (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform (gammaMatrix 𝕜 p γ q) x n =
      (((γ n) ^ (1 / p) : ℝ) : 𝕜) * ∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * x k := by
  have hlt : IsLowerTriangularMatrix (gammaMatrix 𝕜 p γ q) :=
    (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ gammaMatrix_apply_of_gt 𝕜 p γ q h
  rw [hlt.matrixTransform_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [gammaMatrix_apply_of_le 𝕜 p γ q hkn, RCLike.ofReal_mul, mul_assoc]

/-- Right-inverse identity `G * G⁻¹ = I` on all sequences `ℕ → 𝕜`. -/
theorem matrixTransform_gammaMatrix_gammaInvMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (x : ℕ → 𝕜) :
    matrixTransform (gammaMatrix 𝕜 p γ q) (matrixTransform (gammaInvMatrix 𝕜 p γ q) x) = x := by
  let y : ℕ → 𝕜 := matrixTransform (gammaInvMatrix 𝕜 p γ q) x
  let f : ℕ → 𝕜 := fun j ↦ (((γ j) ^ (-(1 / p)) : ℝ) : 𝕜) * x j
  have hsum_eq : ∀ n, ∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * y k = f n := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      dsimp [y, f]
      rw [matrixTransform_gammaInvMatrix_zero, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_div_cancel₀ _ (hq 0).ne']
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [y, f]
      rw [matrixTransform_gammaInvMatrix_succ, mul_sub, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_div_cancel₀ _ (hq (m + 1)).ne', ← mul_assoc, ← RCLike.ofReal_mul,
        mul_div_cancel₀ _ (hq (m + 1)).ne']
      ring
  ext n
  change matrixTransform (gammaMatrix 𝕜 p γ q) y n = x n
  rw [matrixTransform_gammaMatrix_apply, hsum_eq n]
  dsimp [f]
  rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.rpow_add (hγ n), add_neg_cancel, Real.rpow_zero,
    RCLike.ofReal_one, one_mul]

/-- The recursive triangular inverse of `gammaMatrix` coincides with `gammaInvMatrix`. -/
theorem triMatrixInv_gammaMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    triMatrixInv (gammaMatrix 𝕜 p γ q) = gammaInvMatrix 𝕜 p γ q :=
  ((isTriangleMatrix_gammaMatrix 𝕜 p hγ hq).eq_triMatrixInv_of_matrixTransform_right
    (matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p hγ hq)).symm

end GammaMatrix

/-! ### Section 2: The weighted Cesàro-type Banach BK-space `GammaSpace` ($\Gamma_p$) -/

section GammaSpaceDef

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Weighted Cesàro-type Banach sequence space `Γ_p = (ℓ^p)_G` associated with positive weights
`γ, q : ℕ → ℝ`, realized canonically as a `MatrixDomain` over `lp (fun _ : ℕ ↦ 𝕜) p`. -/
abbrev GammaSpace (p : ℝ≥0∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) : Type _ :=
  MatrixDomain (gammaMatrix 𝕜 p.toReal γ q) (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

/-- Sequence membership predicate for `Γ_p` (`∑_n γ_n ‖∑_{k ≤ n} q_k a_k‖^p < ∞`). -/
def MemGammaSeq (p : ℝ) (γ q : ℕ → ℝ) (a : ℕ → 𝕜) : Prop :=
  Summable fun n : ℕ ↦ γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p

theorem memGammaSeq_def (p : ℝ) (γ q : ℕ → ℝ) (a : ℕ → 𝕜) :
    MemGammaSeq 𝕜 p γ q a ↔
      Summable fun n : ℕ ↦ γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p :=
  Iff.rfl

/-- Canonical linear embedding of `GammaSpace 𝕜 p γ q hγ hq` into scalar sequences `ℕ → 𝕜`. -/
noncomputable def gammaSpaceToSeqLM (p : ℝ≥0∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    GammaSpace 𝕜 p γ q hγ hq →ₗ[𝕜] (ℕ → 𝕜) :=
  matrixDomainToSeqLM (gammaMatrix 𝕜 p.toReal γ q)
    (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

/-- Isometric linear equivalence `GammaSpace 𝕜 p γ q hγ hq ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p`
(`x ↦ G x`). -/
noncomputable def gammaSpaceEquivLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    GammaSpace 𝕜 p γ q hγ hq ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  matrixDomainLinearIsometryEquiv (gammaMatrix 𝕜 p.toReal γ q)
    (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

/-- `GammaSpace 𝕜 p γ q hγ hq` is a Banach BK-space for all `1 ≤ p ≤ ∞`. -/
theorem isBKSpace_gammaSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    IsBKSpace (gammaSpaceToSeqLM 𝕜 p γ q hγ hq) :=
  isBKSpace_matrixDomain (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq) (isBKSpace_lp 𝕜 p)

variable {𝕜}

theorem gammaSpaceToSeqLM_apply {p : ℝ≥0∞} {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (x : GammaSpace 𝕜 p γ q hγ hq) :
    gammaSpaceToSeqLM 𝕜 p γ q hγ hq x =
      matrixTransform (gammaInvMatrix 𝕜 p.toReal γ q) ⇑x.toTarget := by
  rw [gammaSpaceToSeqLM, matrixDomainToSeqLM_apply,
    triMatrixInv_gammaMatrix 𝕜 p.toReal hγ hq, FunLike.coeLinearMap_apply]

@[simp]
theorem matrixTransform_gammaSpaceToSeqLM {p : ℝ≥0∞} {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (x : GammaSpace 𝕜 p γ q hγ hq) :
    matrixTransform (gammaMatrix 𝕜 p.toReal γ q) (gammaSpaceToSeqLM 𝕜 p γ q hγ hq x) =
      ⇑x.toTarget :=
  matrixTransform_matrixDomainToSeqLM (gammaMatrix 𝕜 p.toReal γ q)
    (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) x

@[simp]
theorem gammaSpaceEquivLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (x : GammaSpace 𝕜 p γ q hγ hq) :
    gammaSpaceEquivLp 𝕜 p γ q hγ hq x = x.toTarget :=
  matrixDomainLinearIsometryEquiv_apply _ _ _ x

@[simp]
theorem gammaSpaceEquivLp_symm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    (gammaSpaceEquivLp 𝕜 p γ q hγ hq).symm y = ⟨y⟩ :=
  matrixDomainLinearIsometryEquiv_symm_apply _ _ _ y

/-- Weighted `p`-th power identity `‖(G a)_n‖^p = γ_n * ‖∑_{k ≤ n} q_k a_k‖^p` for `p ≠ 0` and
`γ_n > 0`. -/
theorem norm_gammaMatrix_transform_rpow {p : ℝ} (hp0 : p ≠ 0) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (a : ℕ → 𝕜) (n : ℕ) :
    ‖matrixTransform (gammaMatrix 𝕜 p γ q) a n‖ ^ p =
      γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p := by
  rw [matrixTransform_gammaMatrix_apply, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (Real.rpow_pos_of_pos (hγ n) (1 / p)),
    Real.mul_rpow (Real.rpow_pos_of_pos (hγ n) (1 / p)).le (norm_nonneg _),
    ← Real.rpow_mul (hγ n).le, one_div_mul_cancel hp0, Real.rpow_one]

private lemma range_coeLinearMap_lp_eq_summable {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) =
      {x : ℕ → 𝕜 | Summable fun n ↦ ‖x n‖ ^ p.toReal} := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, memℓp_gen hx⟩, rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact (memℓp_gen_iff hp_pos).1 f.memℓp

/-- For finite positive `p`, the sequence range of `gammaSpaceToSeqLM 𝕜 p γ q hγ hq` coincides with
`{a | MemGammaSeq 𝕜 p.toReal γ q a}`. -/
theorem range_gammaSpaceToSeqLM {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq) = {a : ℕ → 𝕜 | MemGammaSeq 𝕜 p.toReal γ q a} := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [gammaSpaceToSeqLM, range_matrixDomainToSeqLM, range_coeLinearMap_lp_eq_summable hp0 hp]
  ext a
  rw [mem_matrixDomain_iff,
    and_iff_right (((isTriangleMatrix_def _).1
      (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)).1.memCSSeq_mul a)]
  simp only [Set.mem_ofPred_eq, MemGammaSeq, norm_gammaMatrix_transform_rpow hp_pos.ne' hγ]

/-- Power-norm formula `‖x‖ ^ p.toReal = ∑' n, γ n * ‖∑ k ≤ n, q k * x_k‖ ^ p.toReal` on
`GammaSpace` (`1 ≤ p < ∞`). -/
theorem norm_gammaSpace_rpow_eq_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (x : GammaSpace 𝕜 p γ q hγ hq) :
    ‖x‖ ^ p.toReal =
      ∑' n : ℕ, γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) *
        gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [MatrixDomain.norm_def, lp.norm_rpow_eq_tsum hp_pos]
  refine tsum_congr fun n ↦ ?_
  have hcoord : x.toTarget n =
      matrixTransform (gammaMatrix 𝕜 p.toReal γ q) (gammaSpaceToSeqLM 𝕜 p γ q hγ hq x) n :=
    (congrFun (matrixTransform_gammaSpaceToSeqLM x) n).symm
  rw [hcoord, norm_gammaMatrix_transform_rpow hp_pos.ne' hγ]

/-- Norm formula `‖x‖ = (∑' n, γ n * ‖∑ k ≤ n, q k * x_k‖ ^ p.toReal) ^ (1 / p.toReal)` on
`GammaSpace` (`1 ≤ p < ∞`). -/
theorem norm_gammaSpace_eq_tsum_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} (x : GammaSpace 𝕜 p γ q hγ hq) :
    ‖x‖ =
      (∑' n : ℕ, γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) *
        gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← norm_gammaSpace_rpow_eq_tsum hp x, ← Real.rpow_mul (norm_nonneg x),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end GammaSpaceDef

/-! ### Section 3: Hilbert structure at `p = 2` and non-Hilbert witness for `p ≠ 2` -/

section HilbertAndNonHilbert

variable {𝕜 : Type*} [RCLike 𝕜]

/-- At `p = 2`, `GammaSpace 𝕜 2 γ q hγ hq` is a Hilbert space (`InnerProductSpace 𝕜`), with inner
product transported from `lp _ 2` along `x ↦ x.toTarget` without changing the norm or normed-space
instances. -/
noncomputable instance instInnerProductSpaceGammaSpace {γ q : ℕ → ℝ}
    {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n} :
    InnerProductSpace 𝕜 (GammaSpace 𝕜 2 γ q hγ hq) where
  toNormedSpace := MatrixDomain.instNormedSpace
  inner x y := ⟪x.toTarget, y.toTarget⟫_𝕜
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toTarget
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toTarget y.toTarget
  add_left x y z := InnerProductSpace.add_left x.toTarget y.toTarget z.toTarget
  smul_left x y r := InnerProductSpace.smul_left x.toTarget y.toTarget r

/-- Explicit inner product formula on `GammaSpace 𝕜 2 γ q hγ hq`. -/
theorem gammaSpace_inner_eq {γ q : ℕ → ℝ} {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n}
    (x y : GammaSpace 𝕜 2 γ q hγ hq) :
    ⟪x, y⟫_𝕜 = ∑' n : ℕ, ⟪x.toTarget n, y.toTarget n⟫_𝕜 :=
  lp.inner_eq_tsum x.toTarget y.toTarget

/-- At `p = 2`, `GammaSpace 𝕜 2 γ q hγ hq` satisfies the parallelogram identity. -/
theorem parallelogram_gammaSpace_two {γ q : ℕ → ℝ} {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n}
    (x y : GammaSpace 𝕜 2 γ q hγ hq) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_law_with_norm 𝕜 x y

/-- For `1 ≤ p < ∞` with `p ≠ 2`, the parallelogram law fails on `GammaSpace 𝕜 p γ q hγ hq`, so it
is not a Hilbert space. -/
theorem exists_parallelogram_ne_gammaSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hp2 : p ≠ 2)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    ∃ x y : GammaSpace 𝕜 p γ q hγ hq,
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_ne2 : p.toReal ≠ 2 := fun h ↦ hp2 ((ENNReal.toReal_eq_toReal_iff' hp (by simp)).1
    (by simpa using h))
  let e0 : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p 0 1
  let e1 : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p 1 1
  let u0 : GammaSpace 𝕜 p γ q hγ hq := ⟨e0⟩
  let u1 : GammaSpace 𝕜 p γ q hγ hq := ⟨e1⟩
  refine ⟨u0 + u1, u0 - u1, ?_⟩
  have he01 : (u0 + u1) + (u0 - u1) = (2 : 𝕜) • u0 := by
    apply MatrixDomain.ext
    ext n
    simp only [u0, MatrixDomain.toTarget_add, MatrixDomain.toTarget_sub, FunLike.coe_add,
      FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
    change (e0 n + e1 n) + (e0 n - e1 n) = ((2 : 𝕜) • e0) n
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_mul]
    ring
  have he01_sub : (u0 + u1) - (u0 - u1) = (2 : 𝕜) • u1 := by
    apply MatrixDomain.ext
    ext n
    simp only [u1, MatrixDomain.toTarget_add, MatrixDomain.toTarget_sub, FunLike.coe_add,
      FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
    change (e0 n + e1 n) - (e0 n - e1 n) = ((2 : 𝕜) • e1) n
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_mul]
    ring
  have hnorm_u0 : ‖u0‖ = 1 := by
    rw [MatrixDomain.norm_def]
    simp [u0, e0, lp.norm_single (pos_iff_ne_zero.2 hp0)]
  have hnorm_u1 : ‖u1‖ = 1 := by
    rw [MatrixDomain.norm_def]
    simp [u1, e1, lp.norm_single (pos_iff_ne_zero.2 hp0)]
  have hnorm_add : ‖(u0 + u1) + (u0 - u1)‖ = 2 := by
    rw [he01, norm_smul, (by norm_num : ‖(2 : 𝕜)‖ = 2), hnorm_u0, mul_one]
  have hnorm_sub : ‖(u0 + u1) - (u0 - u1)‖ = 2 := by
    rw [he01_sub, norm_smul, (by norm_num : ‖(2 : 𝕜)‖ = 2), hnorm_u1, mul_one]
  have hnorm_rpow_plus : ‖u0 + u1‖ ^ p.toReal = 2 := by
    have h1 : (u0 + u1).toTarget = e0 + e1 := MatrixDomain.toTarget_add u0 u1
    rw [MatrixDomain.norm_def, lp.norm_rpow_eq_tsum hp_pos, h1]
    have hzero : ∀ n ∉ ({0, 1} : Finset ℕ), ‖(e0 + e1) n‖ ^ p.toReal = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [e0, e1, lp.single_apply, hn.1, hn.2, hp_pos.ne']
    rw [tsum_eq_sum hzero, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp [e0, e1, lp.single_apply, Real.one_rpow]
    norm_num
  have hnorm_rpow_minus : ‖u0 - u1‖ ^ p.toReal = 2 := by
    have h1 : (u0 - u1).toTarget = e0 - e1 := MatrixDomain.toTarget_sub u0 u1
    rw [MatrixDomain.norm_def, lp.norm_rpow_eq_tsum hp_pos, h1]
    have hzero : ∀ n ∉ ({0, 1} : Finset ℕ), ‖(e0 - e1) n‖ ^ p.toReal = 0 := fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [e0, e1, lp.single_apply, hn.1, hn.2, hp_pos.ne']
    rw [tsum_eq_sum hzero, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp [e0, e1, lp.single_apply, Real.one_rpow]
    norm_num
  have hx2 : ‖u0 + u1‖ ^ 2 = (2 : ℝ) ^ (2 / p.toReal) := by
    rw [show ‖u0 + u1‖ = (2 : ℝ) ^ (1 / p.toReal) by
      rw [← hnorm_rpow_plus, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, one_div_mul_eq_div]
  have hy2 : ‖u0 - u1‖ ^ 2 = (2 : ℝ) ^ (2 / p.toReal) := by
    rw [show ‖u0 - u1‖ = (2 : ℝ) ^ (1 / p.toReal) by
      rw [← hnorm_rpow_minus, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, one_div_mul_eq_div]
  rw [hnorm_add, hnorm_sub, hx2, hy2]
  intro heq
  have hpow2 : (2 : ℝ) ^ (2 / p.toReal) = (2 : ℝ) ^ (1 : ℝ) := by linarith [Real.rpow_one (2 : ℝ)]
  have hexp : 2 / p.toReal = 1 :=
    Real.rpow_right_inj (by norm_num) (by norm_num) |>.1 hpow2
  exact hp_ne2 (by rw [div_eq_one_iff_eq hp_pos.ne'] at hexp; exact hexp.symm)

end HilbertAndNonHilbert

/-! ### Section 4: Schauder basis `u_n` and separability (`1 ≤ p < ∞`) -/

section BasisAndSeparability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical Schauder basis `(u_n)` of `GammaSpace 𝕜 p γ q hγ hq` (`1 ≤ p < ∞`), transported
from the unit coordinate basis of `lp _ p` along `G⁻¹`. -/
noncomputable def gammaSpaceBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    SchauderBasis 𝕜 (GammaSpace 𝕜 p γ q hγ hq) :=
  matrixDomainSchauderBasis (isTriangleMatrix_gammaMatrix 𝕜 p.toReal hγ hq)
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (lp.unconditionalBasis hp).toSchauderBasis

/-- Every basis vector `gammaSpaceBasis` has norm `1`. -/
theorem norm_gammaSpaceBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (n : ℕ) :
    ‖gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq n‖ = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [gammaSpaceBasis, matrixDomainSchauderBasis_apply, MatrixDomain.norm_def]
  simp [lp.norm_single hp0]

/-- Exact coordinate representation of the basis vector `u_n` in sequence form:
`u_n(n) = γ_n^{-1/p} / q_n`, `u_n(n + 1) = -γ_n^{-1/p} / q_{n + 1}`, and `0` elsewhere. -/
theorem gammaSpaceToSeqLM_gammaSpaceBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (n k : ℕ) :
    gammaSpaceToSeqLM 𝕜 p γ q hγ hq (gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq n) k =
      if k = n then (((γ n) ^ (-(1 / p.toReal)) / q n : ℝ) : 𝕜)
      else if k = n + 1 then (-(((γ n) ^ (-(1 / p.toReal)) / q (n + 1) : ℝ) : 𝕜))
      else 0 := by
  rw [gammaSpaceToSeqLM_apply, gammaSpaceBasis, matrixDomainSchauderBasis_apply]
  have hsingle : ⇑((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis n) = unitSeq n := by
    ext j
    simp [lp.single_apply, Pi.single_apply, unitSeq_apply]
  rw [hsingle, matrixTransform_unitSeq]
  dsimp only
  by_cases hkn : k = n
  · subst hkn; simp
  · by_cases hk1 : k = n + 1
    · subst hk1
      rw [gammaInvMatrix_subdiag]
      simp
    · rw [gammaInvMatrix_apply_of_ne 𝕜 p.toReal γ q (Ne.symm hkn) (Ne.symm hk1)]
      simp [hkn, hk1]

/-- Exact coordinate functional formula for `gammaSpaceBasis`:
`coord i x = γ_i^{1/p} * ∑ k ≤ i, q_k x_k`. -/
theorem gammaSpaceBasis_coord {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (i : ℕ) (x : GammaSpace 𝕜 p γ q hγ hq) :
    (gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq).coord i x =
      (((γ i) ^ (1 / p.toReal) : ℝ) : 𝕜) *
        ∑ k ∈ Finset.range (i + 1), (q k : 𝕜) * gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k := by
  rw [gammaSpaceBasis, matrixDomainSchauderBasis_coord_apply]
  simp only [UnconditionalSchauderBasis.toSchauderBasis_coord, lp.unconditionalBasis_coord,
    lp.evalCLM_apply]
  have h := congrFun (matrixTransform_gammaSpaceToSeqLM x) i
  rw [matrixTransform_gammaMatrix_apply] at h
  exact h.symm

/-- Every `GammaSpace 𝕜 p γ q hγ hq` (`1 ≤ p < ∞`) is separable. -/
theorem gammaSpace_separable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    TopologicalSpace.SeparableSpace (GammaSpace 𝕜 p γ q hγ hq) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) p) := lp.separableSpace hp
  let e := gammaSpaceEquivLp 𝕜 p γ q hγ hq
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

end BasisAndSeparability

/-! ### Section 5: Concrete specializations (`X_p`, `W_p`) and inclusion relations -/

section ConcreteAndInclusions

/-- Cesàro weight sequence `γ_n = (n + 1) ^ (-p)` (corresponding to 1-based `n^{-p}`). -/
noncomputable def cesaroGamma (p : ℝ) (n : ℕ) : ℝ := ((n + 1 : ℝ) ^ p)⁻¹

theorem cesaroGamma_def (p : ℝ) (n : ℕ) : cesaroGamma p n = ((n + 1 : ℝ) ^ p)⁻¹ := (rfl)

theorem cesaroGamma_pos (p : ℝ) (n : ℕ) : 0 < cesaroGamma p n := by
  rw [cesaroGamma, inv_pos]
  exact Real.rpow_pos_of_pos (by positivity) p

/-- FKP Hardy weight sequence `γ_n = fkpHardyWeight p (n + 1)`. -/
noncomputable def fkpGamma (p : ℝ) (n : ℕ) : ℝ := fkpHardyWeight p (n + 1)

theorem fkpGamma_def (p : ℝ) (n : ℕ) : fkpGamma p n = fkpHardyWeight p (n + 1) := (rfl)

theorem fkpGamma_pos {p : ℝ} (hp : 1 < p) (n : ℕ) : 0 < fkpGamma p n :=
  fkpHardyWeight_pos hp (n := n + 1) (by omega)

/-- The non-absolute Cesàro sequence space `X_p` (`γ_n = (n + 1)^{-p}`, `q_n = 1`). -/
abbrev CesaroSpace (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) : Type _ :=
  GammaSpace 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1) (cesaroGamma_pos p.toReal)
    (fun _ ↦ zero_lt_one)

/-- The FKP improved Hardy sequence space `W_p` (`γ_n = fkpHardyWeight p (n + 1)`, `q_n = 1`,
`1 < p < ∞`). -/
abbrev FKPSpace (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (hp : 1 < p.toReal) : Type _ :=
  GammaSpace 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1) (fkpGamma_pos hp) (fun _ ↦ zero_lt_one)

/-- Pointwise comparison `((p - 1) / p) ^ p * cesaroGamma p n < fkpGamma p n` for `p > 1`. -/
theorem cesaroGamma_lt_fkpGamma {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ((p - 1) / p) ^ p * cesaroGamma p n < fkpGamma p n := by
  rw [cesaroGamma, fkpGamma, ← div_eq_mul_inv]
  simpa using fkpHardyWeight_gt hp (n := n + 1) (by omega)

/-- Continuous inclusion `ℓ^p ⊆ W_p` via the infinite-series FKP Hardy inequality (`p > 1`). -/
theorem memGammaSeq_fkp_of_lp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) {a : ℕ → 𝕜}
    (ha : Summable fun n : ℕ ↦ ‖a n‖ ^ p) :
    MemGammaSeq 𝕜 p (fkpGamma p) (fun _ ↦ 1) a := by
  let A : ℕ → 𝕜 := fun m ↦ ∑ k ∈ Finset.range m, a k
  have hA0 : A 0 = 0 := by simp [A]
  have hdiff : ∀ n : ℕ, A (n + 1) - A n = a n := fun n ↦ by
    dsimp [A]; rw [Finset.sum_range_succ]; ring
  have hsum_diff : Summable fun n : ℕ ↦ ‖A (n + 1) - A n‖ ^ p := by
    simpa only [hdiff] using ha
  have hres := summable_fkpHardyWeight_mul hp hA0 hsum_diff
  refine hres.congr fun n ↦ ?_
  dsimp [fkpGamma, A]
  simp only [RCLike.ofReal_one, one_mul]

/-- Inclusion `W_p ⊆ X_p` (`p > 1`). -/
theorem memGammaSeq_cesaro_of_fkp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) {a : ℕ → 𝕜}
    (ha : MemGammaSeq 𝕜 p (fkpGamma p) (fun _ ↦ 1) a) :
    MemGammaSeq 𝕜 p (cesaroGamma p) (fun _ ↦ 1) a := by
  have hp0 : 0 < p := by linarith
  have hcoeff : 0 < ((p - 1) / p) ^ p := Real.rpow_pos_of_pos (div_pos (by linarith) hp0) p
  have hle : ∀ n : ℕ,
      cesaroGamma p n * ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : 𝕜) * a k‖ ^ p ≤
        (((p - 1) / p) ^ p)⁻¹ *
          (fkpGamma p n * ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : 𝕜) * a k‖ ^ p) := fun n ↦ by
    have hgt := (cesaroGamma_lt_fkpGamma hp n).le
    rw [← le_inv_mul_iff₀ hcoeff] at hgt
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgt (Real.rpow_nonneg (norm_nonneg _) p)
  exact (ha.mul_left (((p - 1) / p) ^ p)⁻¹).of_nonneg_of_le
    (fun n ↦ mul_nonneg (cesaroGamma_pos p n).le (Real.rpow_nonneg (norm_nonneg _) p)) hle

/-- Strict separation `ℓ^p ⊊ W_p` (`p > 1`): the alternating sequence `n ↦ (-1)^n` lies in `W_p`
but not in `ℓ^p`. -/
theorem exists_memGammaSeq_fkp_not_lp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p (fkpGamma p) (fun _ ↦ 1) a ∧
      ¬ Summable fun n : ℕ ↦ ‖a n‖ ^ p := by
  let a : ℕ → 𝕜 := fun n ↦ ((-1 : 𝕜) ^ n)
  refine ⟨a, ?_, ?_⟩
  · have hbound : ∀ n : ℕ, ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : 𝕜) * a k‖ ≤ 1 := fun n ↦ by
      induction n with
      | zero => simp [a]
      | succ m _ =>
        have hpair : ∀ r : ℕ,
            ∑ k ∈ Finset.range (2 * r + 2), (-1 : 𝕜) ^ k = 0 ∧
              ∑ k ∈ Finset.range (2 * r + 1), (-1 : 𝕜) ^ k = 1 := fun r ↦ by
          induction r with
          | zero => simp
          | succ r ih =>
            have h2r : (-1 : 𝕜) ^ (2 * r + 2) = 1 := by
              rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]
              norm_num
            have h2r1 : (-1 : 𝕜) ^ (2 * r + 3) = -1 := by
              rw [show 2 * r + 3 = (2 * r + 2) + 1 by ring, pow_succ, h2r, one_mul]
            refine ⟨?_, ?_⟩
            · rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 1 + 1 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ, ih.1, h2r, h2r1]
              ring
            · rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by ring,
                Finset.sum_range_succ, ih.1, h2r, zero_add]
        have heq : ∑ k ∈ Finset.range (m + 2), ((1 : ℝ) : 𝕜) * a k =
            ∑ k ∈ Finset.range (m + 2), (-1 : 𝕜) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ by simp [a]
        rw [heq]
        rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hm2 : m + 2 = 2 * r + 1 := by omega
          rw [hm2, (hpair r).2, norm_one]
        · have hm2 : m + 2 = 2 * r + 2 := by omega
          rw [hm2, (hpair r).1, norm_zero]
          exact zero_le_one
    have hdom : ∀ n : ℕ,
        fkpGamma p n * ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : 𝕜) * a k‖ ^ p ≤
          fkpGamma p n := fun n ↦ by
      have hp0 : 0 ≤ p := by linarith
      have hpow : ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : 𝕜) * a k‖ ^ p ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (hbound n) hp0
      simpa using mul_le_mul_of_nonneg_left hpow (fkpGamma_pos hp n).le
    exact (summable_fkpHardyWeight hp).of_nonneg_of_le
      (fun n ↦ mul_nonneg (fkpGamma_pos hp n).le (Real.rpow_nonneg (norm_nonneg _) p)) hdom
  · intro hsum
    have hconst : (fun n : ℕ ↦ ‖a n‖ ^ p) = fun _ ↦ (1 : ℝ) := by
      ext n; simp [a, norm_pow]
    rw [hconst] at hsum
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
    exact one_ne_zero h10

/-- Sequence-range form of `ℓ^p ⊊ W_p ⊆ X_p` for `1 < p < ∞`. -/
theorem range_lp_ssubset_fkp_subset_cesaro (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hp1 : 1 < p.toReal) :
    Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) ⊂
        Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1) (fkpGamma_pos hp1)
          (fun _ ↦ zero_lt_one)) ∧
      Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1) (fkpGamma_pos hp1)
          (fun _ ↦ zero_lt_one)) ⊆
        Set.range (gammaSpaceToSeqLM 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1)
          (cesaroGamma_pos p.toReal) (fun _ ↦ zero_lt_one)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [range_coeLinearMap_lp_eq_summable hp0 hp,
    range_gammaSpaceToSeqLM hp0 hp (fkpGamma p.toReal) (fun _ ↦ 1),
    range_gammaSpaceToSeqLM hp0 hp (cesaroGamma p.toReal) (fun _ ↦ 1)]
  refine ⟨⟨fun a ha ↦ memGammaSeq_fkp_of_lp 𝕜 hp1 ha, fun hsub ↦ ?_⟩,
    fun a ha ↦ memGammaSeq_cesaro_of_fkp 𝕜 hp1 ha⟩
  obtain ⟨a, haW, hnlp⟩ := exists_memGammaSeq_fkp_not_lp 𝕜 hp1
  exact hnlp (hsub haW)

/-- Inclusion `ℓ_∞ ⊆ Γ_p` whenever `∑_n γ_n (∑_{k ≤ n} q_k)^p < ∞` (`p > 0`). -/
theorem memGammaSeq_of_memLInftySeq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (hQ : Summable fun n : ℕ ↦ γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p)
    {a : ℕ → 𝕜} (ha : MemLInftySeq a) : MemGammaSeq 𝕜 p γ q a := by
  obtain ⟨M, hM⟩ := (memLInftySeq_def a).1 ha
  have hM0 : 0 ≤ M := (norm_nonneg (a 0)).trans (hM ⟨0, rfl⟩)
  have hdom : ∀ n : ℕ, γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p ≤
      M ^ p * (γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p) := fun n ↦ by
    have htri : ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ≤
        M * ∑ k ∈ Finset.range (n + 1), q k := by
      calc ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖(q k : 𝕜) * a k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), q k * M := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hq k)]
            exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (hq k).le
        _ = M * ∑ k ∈ Finset.range (n + 1), q k := by rw [← Finset.sum_mul, mul_comm]
    have hpow : ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p ≤
        M ^ p * (∑ k ∈ Finset.range (n + 1), q k) ^ p := by
      rw [← Real.mul_rpow hM0 (Finset.sum_nonneg fun k _ ↦ (hq k).le)]
      exact Real.rpow_le_rpow (norm_nonneg _) htri hp.le
    calc γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) * a k‖ ^ p
        ≤ γ n * (M ^ p * (∑ k ∈ Finset.range (n + 1), q k) ^ p) :=
          mul_le_mul_of_nonneg_left hpow (hγ n).le
      _ = M ^ p * (γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p) := by ring
  exact (hQ.mul_left (M ^ p)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (hγ n).le (Real.rpow_nonneg (norm_nonneg _) p)) hdom

private noncomputable def sparseIdx {p : ℝ} (hp : 0 < p) {γ q : ℕ → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) atTop (𝓝 0)) : ℕ → ℕ
  | 0 => ((Metric.tendsto_atTop.1 htend (1 / 4 : ℝ) (by norm_num)).choose)
  | m + 1 =>
    let N := (Metric.tendsto_atTop.1 htend ((1 / 4 : ℝ) ^ (m + 2)) (by positivity)).choose
    max (sparseIdx hp htend m + 2) N

private lemma sparseIdx_step_ge {p : ℝ} (hp : 0 < p) {γ q : ℕ → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) atTop (𝓝 0)) (m : ℕ) :
    sparseIdx hp htend m + 2 ≤ sparseIdx hp htend (m + 1) :=
  le_max_left _ _

private lemma sparseIdx_strictMono {p : ℝ} (hp : 0 < p) {γ q : ℕ → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) atTop (𝓝 0)) :
    StrictMono (sparseIdx hp htend) :=
  strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (by omega) (sparseIdx_step_ge hp htend m)

private lemma sparseIdx_bound {p : ℝ} (hp : 0 < p) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (htend : Tendsto (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) atTop (𝓝 0)) (m : ℕ) :
    (γ (sparseIdx hp htend m)) ^ (1 / p) * q (sparseIdx hp htend m) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
  have hpos : ∀ n, 0 ≤ (γ n) ^ (1 / p) * q n :=
    fun n ↦ mul_nonneg (Real.rpow_nonneg (hγ n).le _) (hq n).le
  cases m with
  | zero =>
    have h := (Metric.tendsto_atTop.1 htend (1 / 4 : ℝ) (by norm_num)).choose_spec
      (sparseIdx hp htend 0) le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos _)] at h
    simpa using h.le
  | succ m =>
    have h := (Metric.tendsto_atTop.1 htend ((1 / 4 : ℝ) ^ (m + 2)) (by positivity)).choose_spec
      (sparseIdx hp htend (m + 1)) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos _)] at h
    simpa [Nat.add_assoc] using h.le

/-- Whenever positive `(γ, q)` satisfy `∑_n γ_n (∑_{k ≤ n} q_k)^p < ∞` (`p > 0`), the inclusion
`ℓ_∞ ⊊ Γ_p` is always strict (`∃ a ∈ Γ_p, a ∉ ℓ_∞`). -/
theorem exists_memGammaSeq_not_memLInftySeq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (hQ : Summable fun n : ℕ ↦ γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p) :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 p γ q a ∧ ¬ MemLInftySeq a := by
  have hqQ : ∀ n : ℕ, γ n * (q n) ^ p ≤ γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p := fun n ↦ by
    have hle : q n ≤ ∑ k ∈ Finset.range (n + 1), q k :=
      Finset.single_le_sum (fun k _ ↦ (hq k).le) (Finset.mem_range.2 (Nat.lt_succ_self n))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hq n).le hle hp.le) (hγ n).le
  have hsum_q : Summable fun n : ℕ ↦ γ n * (q n) ^ p :=
    hQ.of_nonneg_of_le (fun n ↦ mul_nonneg (hγ n).le (Real.rpow_nonneg (hq n).le p)) hqQ
  have htend_p : Tendsto (fun n : ℕ ↦ γ n * (q n) ^ p) atTop (𝓝 0) :=
    hsum_q.tendsto_atTop_zero
  have htend : Tendsto (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ (γ n) ^ (1 / p) * q n) =
        fun n ↦ (γ n * (q n) ^ p) ^ (1 / p) := by
      ext n
      rw [Real.mul_rpow (hγ n).le (Real.rpow_nonneg (hq n).le p),
        ← Real.rpow_mul (hq n).le, mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hfun]
    simpa [one_div, Real.zero_rpow (inv_ne_zero hp.ne')] using
      htend_p.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))
  let idx := sparseIdx hp htend
  have hstrict := sparseIdx_strictMono hp htend
  have hstep := sparseIdx_step_ge hp htend
  let b : ℕ → 𝕜 := fun n ↦
    ∑ m ∈ Finset.range (n + 1), if idx m = n then (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : 𝕜) else 0
  have hb_idx : ∀ k : ℕ, b (idx k) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : 𝕜) := fun k ↦ by
    have hk_le : k ≤ idx k := hstrict.id_le k
    dsimp [b]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      have hne : idx m ≠ idx k := hstrict.injective.ne hmk
      simp [hne]
    · intro hk_mem
      exact (hk_mem (Finset.mem_range.2 (Nat.lt_succ_of_le hk_le))).elim
  have hb_of_ne : ∀ n : ℕ, (∀ m, idx m ≠ n) → b n = 0 := fun n hn ↦ by
    dsimp [b]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [hn m]
  have hb_prev_zero : ∀ k : ℕ, 1 ≤ idx k → b (idx k - 1) = 0 := fun k hk1 ↦ by
    refine hb_of_ne (idx k - 1) fun m hm ↦ ?_
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have hm_succ : m + 1 ≤ k := hmk
      have h1 : idx m + 2 ≤ idx (m + 1) := hstep m
      have h2 : idx (m + 1) ≤ idx k := hstrict.monotone hm_succ
      omega
    · omega
    · have h1 : idx k < idx m := hstrict hkm
      omega
  have hb_norm_rpow_le : ∀ n : ℕ, ‖b n‖ ^ p ≤
      ∑ m ∈ Finset.range (n + 1), if idx m = n then ((1 / 2 : ℝ) ^ p) ^ (m + 1) else 0 :=
    fun n ↦ by
      by_cases hex : ∃ m ∈ Finset.range (n + 1), idx m = n
      · obtain ⟨m, hm_mem, hm_eq⟩ := hex
        have h1 : b n = (((1 / 2 : ℝ) ^ (m + 1) : ℝ) : 𝕜) := by
          rw [← hm_eq]; exact hb_idx m
        have h2 : ∑ j ∈ Finset.range (n + 1),
            (if idx j = n then ((1 / 2 : ℝ) ^ p) ^ (j + 1) else 0) =
            ((1 / 2 : ℝ) ^ p) ^ (m + 1) := by
          rw [Finset.sum_eq_single m]
          · simp [hm_eq]
          · intro j _ hjm
            have hne : idx j ≠ n := by rw [← hm_eq]; exact hstrict.injective.ne hjm
            simp [hne]
          · intro hmem; exact (hmem hm_mem).elim
        rw [h1, h2, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ p), ← Real.rpow_mul (by norm_num), mul_comm]
      · push Not at hex
        have hbn : b n = 0 := by
          dsimp [b]; exact Finset.sum_eq_zero fun m hm ↦ by simp [hex m hm]
        have hsum0 : ∑ m ∈ Finset.range (n + 1),
            (if idx m = n then ((1 / 2 : ℝ) ^ p) ^ (m + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by simp [hex m hm]
        rw [hbn, hsum0, norm_zero, Real.zero_rpow hp.ne']
  have hgeom : Summable fun m : ℕ ↦ ((1 / 2 : ℝ) ^ p) ^ (m + 1) := by
    have hlt1 : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
    exact (summable_geometric_of_lt_one (by positivity) hlt1).comp_injective
      (fun _ _ h ↦ by omega)
  have hb_sum : Summable fun n : ℕ ↦ ‖b n‖ ^ p := by
    refine summable_of_sum_range_le (c := ∑' m : ℕ, ((1 / 2 : ℝ) ^ p) ^ (m + 1))
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, ‖b n‖ ^ p
        ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1),
            if idx m = n then ((1 / 2 : ℝ) ^ p) ^ (m + 1) else 0 :=
          Finset.sum_le_sum fun n _ ↦ hb_norm_rpow_le n
      _ ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            if idx m = n then ((1 / 2 : ℝ) ^ p) ^ (m + 1) else 0 :=
          Finset.sum_le_sum fun n hn ↦ by
            have hnN : n + 1 ≤ N := Finset.mem_range.1 hn
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN) fun _ _ _ ↦ by
              split_ifs <;> positivity
      _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            if idx m = n then ((1 / 2 : ℝ) ^ p) ^ (m + 1) else 0 := Finset.sum_comm
      _ ≤ ∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ p) ^ (m + 1) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [Finset.sum_ite_eq (Finset.range N) (idx m) (fun _ ↦ ((1 / 2 : ℝ) ^ p) ^ (m + 1))]
            split_ifs
            · exact le_rfl
            · positivity
      _ ≤ ∑' m : ℕ, ((1 / 2 : ℝ) ^ p) ^ (m + 1) :=
          hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  let a : ℕ → 𝕜 := matrixTransform (gammaInvMatrix 𝕜 p γ q) b
  refine ⟨a, ?_, ?_⟩
  · have htrans : matrixTransform (gammaMatrix 𝕜 p γ q) a = b :=
      matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p hγ hq b
    refine hb_sum.congr fun n ↦ ?_
    have h1 := congrFun htrans n
    rw [← h1, norm_gammaMatrix_transform_rpow hp.ne' hγ a n]
  · intro ha_linfty
    obtain ⟨M, hM⟩ := (memLInftySeq_def a).1 ha_linfty
    have ha_norm : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ ‖a (idx k)‖ := fun k ↦ by
      have ha_eq : a (idx k) =
          (((γ (idx k)) ^ (-(1 / p)) / q (idx k) : ℝ) : 𝕜) *
            (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : 𝕜) := by
        by_cases h0 : idx k = 0
        · have hb0 : b 0 = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : 𝕜) := by simpa [h0] using hb_idx k
          rw [h0]; dsimp [a]; rw [matrixTransform_gammaInvMatrix_zero, hb0]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hprev0 : b m = 0 := by simpa [hm] using hb_prev_zero k (by omega)
          have hbm1 : b (m + 1) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : 𝕜) := by
            simpa [hm] using hb_idx k
          rw [hm]; dsimp [a]
          rw [matrixTransform_gammaInvMatrix_succ, hprev0, mul_zero, sub_zero, hbm1]
      rw [ha_eq, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos (hγ _) _) (hq _)),
        abs_of_pos (by positivity)]
      have hbd := sparseIdx_bound hp hγ hq htend k
      have hden_pos : 0 < (γ (idx k)) ^ (1 / p) * q (idx k) :=
        mul_pos (Real.rpow_pos_of_pos (hγ _) _) (hq _)
      have heq_inv : (γ (idx k)) ^ (-(1 / p)) / q (idx k) =
          ((γ (idx k)) ^ (1 / p) * q (idx k))⁻¹ := by
        rw [Real.rpow_neg (hγ _).le, div_eq_mul_inv, mul_inv, mul_comm]
      have hinv : (4 : ℝ) ^ (k + 1) ≤ (γ (idx k)) ^ (-(1 / p)) / q (idx k) := by
        rw [heq_inv]
        calc (4 : ℝ) ^ (k + 1) = ((1 / 4 : ℝ) ^ (k + 1))⁻¹ := by
              rw [one_div, inv_pow, inv_inv]
          _ ≤ ((γ (idx k)) ^ (1 / p) * q (idx k))⁻¹ := inv_anti₀ hden_pos hbd
      have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))
      calc (2 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
        _ ≤ ((γ (idx k)) ^ (-(1 / p)) / q (idx k)) * (1 / 2 : ℝ) ^ (k + 1) := hmul
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hpow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have hk_nat : k < 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k)).trans
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      exact_mod_cast hk_nat
    linarith [hM ⟨idx k, rfl⟩, ha_norm k]

end ConcreteAndInclusions

end SequenceSpace
