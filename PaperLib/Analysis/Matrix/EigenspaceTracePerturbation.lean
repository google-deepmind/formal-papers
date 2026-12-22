/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Spectral-Spread Ritz-Residual and Kovač-Striko–Veselić Trace-Gap Bounds

For finite matrices over an `RCLike` scalar field `𝕜 ∈ {ℝ, ℂ}`, this module develops perturbation
and residual estimates for invariant and extremal eigenspaces of Hermitian matrices:

1. **Hermitian midpoint spectral shift**:
   exact midpoint shift norm `‖H - ξ • 1‖ = (λ_max(H) - λ_min(H)) / 2` for
   `ξ = (λ_max(H) + λ_min(H)) / 2`.
2. **Ritz-residual spectral-spread bound**:
   for any Hermitian `H : Matrix m m 𝕜` and unitary-column frames `P, P_star : Matrix m n 𝕜` with
   `ran P_star` `H`-invariant,
   `‖H P - P (Pᴴ H P)‖_F ≤ (λ_max(H) - λ_min(H)) * sinThetaFrobenius(ran P, ran P_star)`.
3. **Kovač-Striko–Veselić (1991) top-`k` eigenspace trace-gap bound**:
   for `0 < k < |m|` and `ran P_star` spanning the top-`k` eigenspace of `H`,
   `(λ_{k-1}(H) - λ_k(H)) * sinThetaFrobenius(ran P, ran P_star) ^ 2 ≤ re (tr(P_starᴴ H P_star)
   - tr(Pᴴ H P))`, together with its Procrustes-aligned frame-distance corollary.
4. **Concrete `Fin 2` `ℂ` hypothesis-necessity witness**:
   strict sign reversal of Kovač-Striko–Veselić when `P_star` spans the bottom eigenspace of
   `diag(2, 0)`.

## Main declarations

- `Matrix.IsHermitian.l2_opNorm_sub_midpoint_smul_one`,
  `Matrix.IsHermitian.l2_opNorm_sub_midpoint_smul_one_le`,
  `Matrix.IsHermitian.matrixFrobNorm_ritzResidual_le_spectralSpread_mul_sinThetaFrobenius`,
  `Matrix.IsHermitian.im_trace_eq_zero`,
  `Matrix.IsHermitian.im_trace_conjTranspose_mul_mul_eq_zero`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub`,
  `Matrix.IsHermitian.exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_div_re_trace_sub`.
- `Matrix.kovac_striko_veselic_bottom_eigenspace_counterexample_fin_two_complex`.

## References

* Ren-Cang Li, *Approximations of extremal eigenspace and orthonormal polar factor*,
  arXiv:2601.04479 (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix ComplexOrder

namespace Matrix

section EigenspaceTracePerturbation

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Spectral norm of a midpoint-shifted Hermitian matrix.**
For a Hermitian matrix `H : Matrix m m 𝕜` on a nonempty finite index type `m` with midpoint
`ξ = (λ_0(H) + λ_{|m|-1}(H)) / 2`, the Euclidean operator norm of `H - (ξ : 𝕜) • 1` equals half
the spectral spread `(λ_0(H) - λ_{|m|-1}(H)) / 2`. -/
theorem IsHermitian.l2_opNorm_sub_midpoint_smul_one
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    ‖H - (((hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
          hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2 : ℝ) :
            𝕜) • (1 : Matrix m m 𝕜)‖ =
      (hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2 := by
  let lamMax := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamMin := hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let ξ : ℝ := (lamMax + lamMin) / 2
  let r : ℝ := (lamMax - lamMin) / 2
  have hr_nonneg : 0 ≤ r := by
    have hle : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card m)) ≤
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.zero_le _
    have := hH.eigenvalues₀_antitone hle
    dsimp [r]; linarith
  let U := hH.eigenvectorUnitary
  let Us : Matrix m m 𝕜 := (star U : Matrix.unitaryGroup m 𝕜)
  have hshift : H - (ξ : 𝕜) • (1 : Matrix m m 𝕜) =
      (U : Matrix m m 𝕜) * diagonal (fun i : m ↦ ((hH.eigenvalues i - ξ : ℝ) : 𝕜)) * Us := by
    have hspec : H = (U : Matrix m m 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
      simpa only [U, Us, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
    have hdiag_const : diagonal (fun _ : m ↦ (ξ : 𝕜)) = (ξ : 𝕜) • (1 : Matrix m m 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hone : (ξ : 𝕜) • (1 : Matrix m m 𝕜) =
        (U : Matrix m m 𝕜) * diagonal (fun _ : m ↦ (ξ : 𝕜)) * Us := by
      have hmul : (U : Matrix m m 𝕜) * Us = 1 := Unitary.mul_star_self_of_mem U.property
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul]
    conv_lhs => rw [hspec, hone]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, RCLike.ofReal_sub]
  have hU_cols : (U : Matrix m m 𝕜).IsUnitaryCols := IsUnitaryCols.of_mem_unitaryGroup U.property
  have hnorm : ‖(U : Matrix m m 𝕜) *
      diagonal (fun i : m ↦ ((hH.eigenvalues i - ξ : ℝ) : 𝕜)) * Us‖ =
      ‖fun i : m ↦ ((hH.eigenvalues i - ξ : ℝ) : 𝕜)‖ := by
    rw [Matrix.mul_assoc, hU_cols.l2_opNorm_mul, ← l2_opNorm_conjTranspose, conjTranspose_mul,
      show Usᴴ = (U : Matrix m m 𝕜) from conjTranspose_conjTranspose _, hU_cols.l2_opNorm_mul,
      l2_opNorm_conjTranspose, l2_opNorm_diagonal]
  rw [hshift, hnorm]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hr_nonneg).mpr fun i ↦ ?_
    rw [RCLike.norm_ofReal, abs_le]
    have hhi : hH.eigenvalues i ≤ lamMax := by
      rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq]
      exact hH.eigenvalues₀_antitone (Fin.zero_le _)
    have hlo : lamMin ≤ hH.eigenvalues i := by
      rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq]
      exact hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e.symm i).isLt))
    constructor <;> dsimp [ξ, r] <;> linarith
  · let i₀ : m := e ⟨0, Fintype.card_pos⟩
    have hi₀ : hH.eigenvalues i₀ = lamMax := by
      simpa only [i₀, e] using hH.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
    have hval : r = ‖((hH.eigenvalues i₀ - ξ : ℝ) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, hi₀, show lamMax - ξ = r by dsimp [ξ, r]; ring,
        abs_of_nonneg hr_nonneg]
    change r ≤ _
    exact hval.trans_le (norm_le_pi_norm (fun i : m ↦ ((hH.eigenvalues i - ξ : ℝ) : 𝕜)) i₀)

/-- Inequality corollary of `Matrix.IsHermitian.l2_opNorm_sub_midpoint_smul_one`:
`‖H - (ξ : 𝕜) • 1‖ ≤ (λ_0(H) - λ_{|m|-1}(H)) / 2`. -/
theorem IsHermitian.l2_opNorm_sub_midpoint_smul_one_le
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    ‖H - (((hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
          hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2 : ℝ) :
            𝕜) • (1 : Matrix m m 𝕜)‖ ≤
      (hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2 :=
  hH.l2_opNorm_sub_midpoint_smul_one.le

private lemma matrixFrobNorm_one_sub_colProj_mul_colProj_eq_sinThetaFrobenius
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (A : Matrix m n₁ 𝕜) (B : Matrix m n₂ 𝕜) :
    ((1 - colProj B) * colProj A).matrixFrobNorm =
      (LinearMap.range A.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range B.toEuclideanLin) := by
  rw [matrixFrobNorm_eq_tauCeti_frobenius, Submodule.sinThetaFrobenius_def]
  congr 1
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul, map_sub, map_one,
    toEuclideanCLM_colProj, toEuclideanCLM_colProj, ContinuousLinearMap.one_def,
    ← Submodule.starProjection_orthogonal, Submodule.sinThetaMap_def]
  rfl

/-- **Ritz-residual spectral-spread bound for Hermitian matrices.**
Let `H : Matrix m m 𝕜` be Hermitian on a nonempty finite index type `m`, and let
`P, P_star : Matrix m n 𝕜` satisfy `P.IsUnitaryCols` and `P_star.IsUnitaryCols` with `ran P_star`
invariant under `H.toEuclideanLin`. Then
`(H * P - P * (Pᴴ * H * P)).matrixFrobNorm ≤ (λ_0(H) - λ_{|m|-1}(H)) *
  sinThetaFrobenius(ran P, ran P_star)`. -/
theorem IsHermitian.matrixFrobNorm_ritzResidual_le_spectralSpread_mul_sinThetaFrobenius
    {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {P P_star : Matrix m n 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    (hinv : LinearMap.range P_star.toEuclideanLin ∈ Module.End.invtSubmodule H.toEuclideanLin) :
    (H * P - P * (Pᴴ * H * P)).matrixFrobNorm ≤
      (hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      (LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range P_star.toEuclideanLin) := by
  have hdim : Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.range P_star.toEuclideanLin) := by
    rw [hP.finrank_range_toEuclideanLin, hP_star.finrank_range_toEuclideanLin]
  let U := LinearMap.range P.toEuclideanLin
  let U_star := LinearMap.range P_star.toEuclideanLin
  let projP := colProj P
  let projP_star := colProj P_star
  let lamMax := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let lamMin := hH.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let ξ : ℝ := (lamMax + lamMin) / 2
  let H₀ : Matrix m m 𝕜 := H - (ξ : 𝕜) • (1 : Matrix m m 𝕜)
  have hP_norm : ‖P‖ ≤ 1 := PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one hP
  have hcomm_H : H * projP_star = projP_star * H := by
    have hleft : projP_star * H * projP_star = H * projP_star := by
      apply toEuclideanLin.injective; refine LinearMap.ext fun x ↦ ?_
      have h1 := toLpLin_mul (p := 2) (q := 2) (r := 2) projP_star (H * projP_star)
      have h2 := toLpLin_mul (p := 2) (q := 2) (r := 2) H projP_star
      rw [Matrix.mul_assoc, congrArg (fun L : _ →ₗ[𝕜] _ ↦ L x) (h1.trans (congrArg _ h2)),
        congrArg (fun L : _ →ₗ[𝕜] _ ↦ L x) h2, toEuclideanLin_colProj]
      have hinv' := hinv; rw [Module.End.mem_invtSubmodule] at hinv'
      exact U_star.starProjection_eq_self_iff.mpr
        (Submodule.mem_comap.mp (hinv' (U_star.starProjection_apply_mem x)))
    calc H * projP_star = projP_star * H * projP_star := hleft.symm
      _ = (projP_star * H * projP_star)ᴴ := by
          simp only [projP_star, conjTranspose_mul, conjTranspose_colProj, hH.eq, Matrix.mul_assoc]
      _ = (H * projP_star)ᴴ := by rw [hleft]
      _ = projP_star * H := by
          simp only [projP_star, conjTranspose_mul, conjTranspose_colProj, hH.eq]
  have hcomm_H₀ : H₀ * projP_star = projP_star * H₀ := by
    simp only [H₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hcomm_H]
  have hres_eq : H * P - P * (Pᴴ * H * P) =
      ((1 - projP) * projP_star) * (H₀ * projP_star * P) +
        ((1 - projP) * H₀) * ((1 - projP_star) * P) := by
    have h1 : H * P - P * (Pᴴ * H * P) = (1 - projP) * (H * P) := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      dsimp only [projP]
      rw [← hP.mul_conjTranspose_eq_colProj]
      simp only [Matrix.mul_assoc]
    have h2 : (1 - projP) * (H * P) = (1 - projP) * (H₀ * P) := by
      have hH₀P : H₀ * P = H * P - (ξ : 𝕜) • P := by
        dsimp only [H₀]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [hH₀P, Matrix.mul_sub, Matrix.mul_smul, one_sub_colProj_mul_self, smul_zero, sub_zero]
    have hsplit : P = projP_star * P + (1 - projP_star) * P := by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    have hterm1 : (1 - projP) * (H₀ * (projP_star * P)) =
        ((1 - projP) * projP_star) * (H₀ * projP_star * P) := by
      calc (1 - projP) * (H₀ * (projP_star * P))
          = (1 - projP) * ((H₀ * projP_star) * P) := by simp only [Matrix.mul_assoc]
        _ = (1 - projP) * ((projP_star * projP_star) * H₀ * P) := by
            rw [hcomm_H₀, colProj_mul_self]
        _ = (1 - projP) * (projP_star * (projP_star * H₀) * P) := by simp only [Matrix.mul_assoc]
        _ = ((1 - projP) * projP_star) * (H₀ * projP_star * P) := by
            rw [← hcomm_H₀]; simp only [Matrix.mul_assoc]
    rw [h1, h2]; conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, Matrix.mul_add, hterm1]; simp only [Matrix.mul_assoc]
  have hsin1 : ((1 - projP) * projP_star).matrixFrobNorm = U.sinThetaFrobenius U_star := by
    rw [matrixFrobNorm_one_sub_colProj_mul_colProj_eq_sinThetaFrobenius]
    exact (U.sinThetaFrobenius_comm U_star hdim).symm
  have hsin2 : ((1 - projP_star) * P).matrixFrobNorm ≤ U.sinThetaFrobenius U_star := by
    have hfact : (1 - projP_star) * P = ((1 - projP_star) * projP) * P := by
      rw [Matrix.mul_assoc, colProj_mul_self_matrix]
    calc ((1 - projP_star) * P).matrixFrobNorm
        ≤ ((1 - projP_star) * projP).matrixFrobNorm * ‖P‖ := by
          rw [hfact]; exact matrixFrobNorm_mul_le_mul_l2_opNorm _ P
      _ ≤ ((1 - projP_star) * projP).matrixFrobNorm * 1 :=
          mul_le_mul_of_nonneg_left hP_norm (matrixFrobNorm_nonneg _)
      _ = U.sinThetaFrobenius U_star := by
          rw [mul_one, matrixFrobNorm_one_sub_colProj_mul_colProj_eq_sinThetaFrobenius]
  have hop1 : ‖H₀ * projP_star * P‖ ≤ ‖H₀‖ := calc
    ‖H₀ * projP_star * P‖ ≤ (‖H₀‖ * ‖projP_star‖) * 1 :=
      (l2_opNorm_mul _ _).trans
        (mul_le_mul (l2_opNorm_mul H₀ projP_star) hP_norm (norm_nonneg _) (by positivity))
    _ ≤ (‖H₀‖ * 1) * 1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_colProj_le_one P_star) (norm_nonneg H₀)) zero_le_one
    _ = ‖H₀‖ := by ring
  have hop2 : ‖(1 - projP) * H₀‖ ≤ ‖H₀‖ :=
    (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_one_sub_colProj_le_one P) (norm_nonneg H₀)).trans_eq (one_mul _))
  calc (H * P - P * (Pᴴ * H * P)).matrixFrobNorm
      ≤ ((1 - projP) * projP_star).matrixFrobNorm * ‖H₀ * projP_star * P‖ +
          ‖(1 - projP) * H₀‖ * ((1 - projP_star) * P).matrixFrobNorm := by
        rw [hres_eq]
        exact (matrixFrobNorm_add_le _ _).trans (add_le_add
          (matrixFrobNorm_mul_le_mul_l2_opNorm _ _) (matrixFrobNorm_mul_le_l2_opNorm_mul _ _))
    _ ≤ U.sinThetaFrobenius U_star * ‖H₀‖ + ‖H₀‖ * U.sinThetaFrobenius U_star := by
        rw [hsin1]
        exact add_le_add (mul_le_mul_of_nonneg_left hop1 (Submodule.sinThetaFrobenius_nonneg _ _))
          (mul_le_mul hop2 hsin2 (matrixFrobNorm_nonneg _) (norm_nonneg H₀))
    _ = (lamMax - lamMin) * U.sinThetaFrobenius U_star := by
        rw [hH.l2_opNorm_sub_midpoint_smul_one]; ring

/-- Every Hermitian matrix over `[RCLike 𝕜]` has real trace (`RCLike.im M.trace = 0`). -/
theorem IsHermitian.im_trace_eq_zero {n : Type*} [Fintype n] {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) : RCLike.im M.trace = 0 := by
  change RCLike.im (∑ i, M i i) = 0; rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdiag : star (M i i) = M i i := by
    simpa only [conjTranspose_apply] using congrArg (fun X ↦ X i i) hM.eq
  exact RCLike.conj_eq_iff_im.mp hdiag

/-- The trace of a Hermitian congruence compression `Pᴴ * H * P` has zero imaginary part. -/
theorem IsHermitian.im_trace_conjTranspose_mul_mul_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) (P : Matrix m n 𝕜) :
    RCLike.im (Pᴴ * H * P).trace = 0 :=
  (isHermitian_conjTranspose_mul_mul P hH).im_trace_eq_zero

private lemma filter_lt_eq_map_fin {k n : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.univ.map ⟨fun j : Fin k ↦ ⟨j.val, j.isLt.trans_le hkn⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩

private lemma re_trace_conjTranspose_mul_mul_eq_sum_eigenbasis
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) (P : Matrix m (Fin k) 𝕜)
    {b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)}
    (hb : ∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i) :
    RCLike.re (Pᴴ * H * P).trace =
      ∑ i : Fin (Fintype.card m),
        hH.eigenvalues₀ i *
          ∑ j : Fin k, ‖⟪b i, P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)⟫_𝕜‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  have hdiag (j : Fin k) : RCLike.re ((Pᴴ * H * P) j j) =
      RCLike.re ⟪H.toEuclideanLin (P.toEuclideanLin (e j)), P.toEuclideanLin (e j)⟫_𝕜 := by
    have h1 (M : Matrix (Fin k) (Fin k) 𝕜) : M j j = ⟪e j, M.toEuclideanLin (e j)⟫_𝕜 := by
      rw [EuclideanSpace.basisFun_inner]
      simp [e, EuclideanSpace.basisFun_apply, toEuclideanLin, Matrix.mulVec_single]
    rw [h1 (Pᴴ * H * P), ← P.inner_toEuclideanLin_toEuclideanLin H (e j), inner_re_symm]
  change RCLike.re (∑ j : Fin k, (Pᴴ * H * P) j j) = _; rw [map_sum]
  calc ∑ j : Fin k, RCLike.re ((Pᴴ * H * P) j j)
      = ∑ j : Fin k, ∑ i : Fin (Fintype.card m),
          hH.eigenvalues₀ i * ‖b.repr (P.toEuclideanLin (e j)) i‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hdiag j, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis H.toEuclideanLin b hb]
    _ = ∑ i : Fin (Fintype.card m),
          hH.eigenvalues₀ i * ∑ j : Fin k, ‖⟪b i, P.toEuclideanLin (e j)⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [b.repr_apply_apply]

private lemma eigenbasis_overlap_weight_identities
    {m : Type*} [Fintype m] {k : ℕ} (hkm : k ≤ Fintype.card m)
    {P : Matrix m (Fin k) 𝕜} (hP : P.IsUnitaryCols)
    (b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)) :
    let s : Finset (Fin (Fintype.card m)) :=
      Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k
    let w : Fin (Fintype.card m) → ℝ := fun i ↦
      ∑ j : Fin k, ‖⟪b i, P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)⟫_𝕜‖ ^ 2
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
      ∑ i ∈ sᶜ, w i =
        ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (b.spanIndices (↑s : Set (Fin (Fintype.card m))))) ^ 2 ∧
      ∑ i ∈ s, (1 - w i) =
        ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (b.spanIndices (↑s : Set (Fin (Fintype.card m))))) ^ 2 := by
  classical
  intro s w
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have hspan_v : Submodule.span 𝕜 (Set.range v) = LinearMap.range P.toEuclideanLin := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hw_nonneg (i : Fin (Fintype.card m)) : 0 ≤ w i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le_one (i : Fin (Fintype.card m)) : w i ≤ 1 := by
    have hbessel := hv.sum_inner_products_le (s := Finset.univ) (x := b i)
    rw [b.orthonormal.1 i, one_pow] at hbessel
    exact (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm])).trans hbessel
  have hsum_compl : ∑ i ∈ sᶜ, w i =
      ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (b.spanIndices (↑s : Set (Fin (Fintype.card m))))) ^ 2 := by
    rw [Submodule.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal _ _ hv hspan_v]
    simp_rw [b.norm_starProjection_orthogonal_spanIndices_sq s]
    exact Finset.sum_comm
  have hcard_s : s.card = k := by
    dsimp only [s]; rw [filter_lt_eq_map_fin hkm, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have htotal : ∑ i : Fin (Fintype.card m), w i = (k : ℝ) := calc
    ∑ i : Fin (Fintype.card m), w i
      = ∑ j : Fin k, ∑ i : Fin (Fintype.card m), ‖b.repr (v j) i‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [b.repr_apply_apply]
    _ = ∑ j : Fin k, ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
    _ = (k : ℝ) := by simp [hv.1]
  have hsum_s : ∑ i ∈ s, (1 - w i) = ∑ i ∈ sᶜ, w i := by
    have hsplit := Finset.sum_add_sum_compl s w
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_s, nsmul_eq_mul, mul_one, ← htotal,
      ← hsplit]
    ring
  exact ⟨hw_nonneg, hw_le_one, hsum_compl, hsum_s.trans hsum_compl⟩

/-- **Top-`k` eigenspace compression trace formula.**
If `H : Matrix m m 𝕜` is Hermitian with orthonormal eigenbasis `b` for `hH.eigenvalues₀` and
`P_star : Matrix m (Fin k) 𝕜` satisfies `P_star.IsUnitaryCols` and spans the top-`k` eigenspace
`b.spanIndices {i | i < k}` (`k ≤ Fintype.card m`), then
`RCLike.re (P_starᴴ * H * P_star).trace = ∑ i : Fin k, hH.eigenvalues₀ ⟨i, by omega⟩`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} (hkm : k ≤ Fintype.card m)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {P_star : Matrix m (Fin k) 𝕜}
    (hP_star : P_star.IsUnitaryCols)
    {b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)}
    (hb : ∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i)
    (hU : LinearMap.range P_star.toEuclideanLin =
      b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
        Set (Fin (Fintype.card m)))) :
    RCLike.re (P_starᴴ * H * P_star).trace = ∑ i : Fin k, hH.eigenvalues₀ ⟨i, by omega⟩ := by
  let s : Finset (Fin (Fintype.card m)) :=
    Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k
  let w : Fin (Fintype.card m) → ℝ := fun i ↦
    ∑ j : Fin k, ‖⟪b i, P_star.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)⟫_𝕜‖ ^ 2
  obtain ⟨hw0, hw1, hcompl, hs⟩ := eigenbasis_overlap_weight_identities hkm hP_star b
  rw [← hU, Submodule.sinThetaFrobenius_self, zero_pow two_ne_zero] at hcompl hs
  have hw_zero : ∀ i ∈ sᶜ, w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).mp hcompl
  have hw_one : ∀ i ∈ s, w i = 1 := fun i hi ↦ by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hw1 j)).mp hs i hi]
  have h1 : ∑ i ∈ s, hH.eigenvalues₀ i * w i = ∑ i ∈ s, hH.eigenvalues₀ i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hw_one i hi, mul_one]
  have h2 : ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, mul_zero]
  rw [re_trace_conjTranspose_mul_mul_eq_sum_eigenbasis hH P_star hb,
    ← Finset.sum_add_sum_compl s (fun i ↦ hH.eigenvalues₀ i * w i), h1, h2, add_zero]
  dsimp only [s]; rw [filter_lt_eq_map_fin hkm, Finset.sum_map]; rfl

/-- **Kovač-Striko–Veselić (1991) top-`k` eigenspace trace-gap bound.**
Let `H : Matrix m m 𝕜` be Hermitian with orthonormal eigenbasis `b` for `hH.eigenvalues₀`, let
`0 < k < Fintype.card m`, and let `P, P_star : Matrix m (Fin k) 𝕜` satisfy `P.IsUnitaryCols` and
`P_star.IsUnitaryCols`, where `ran P_star` spans the top-`k` eigenspace
`b.spanIndices {i | i < k}`. Then
`(λ_{k-1}(H) - λ_k(H)) * sinThetaFrobenius(ran P, ran P_star) ^ 2 ≤
  RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace)`. -/
theorem IsHermitian.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} (hk : 0 < k) (hkm : k < Fintype.card m)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    {b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)}
    (hb : ∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i)
    (hU : LinearMap.range P_star.toEuclideanLin =
      b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
        Set (Fin (Fintype.card m)))) :
    (hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hkm⟩) *
        ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2 ≤
      RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) := by
  let s : Finset (Fin (Fintype.card m)) :=
    Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k
  let w : Fin (Fintype.card m) → ℝ := fun i ↦
    ∑ j : Fin k, ‖⟪b i, P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)⟫_𝕜‖ ^ 2
  obtain ⟨hw0, hw1, hcompl, hs⟩ := eigenbasis_overlap_weight_identities hkm.le hP b
  rw [← hU] at hcompl hs
  have htr_star : RCLike.re (P_starᴴ * H * P_star).trace = ∑ i ∈ s, hH.eigenvalues₀ i := by
    rw [hH.re_trace_conjTranspose_mul_mul_eq_sum_eigenvalues₀ hkm.le hP_star hb hU]
    dsimp only [s]; rw [filter_lt_eq_map_fin hkm.le, Finset.sum_map]; rfl
  have htr_P : RCLike.re (Pᴴ * H * P).trace =
      ∑ i ∈ s, hH.eigenvalues₀ i * w i + ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i := by
    rw [re_trace_conjTranspose_mul_mul_eq_sum_eigenbasis hH P hb,
      ← Finset.sum_add_sum_compl s (fun i ↦ hH.eigenvalues₀ i * w i)]
  have hlow_s : hH.eigenvalues₀ ⟨k - 1, by omega⟩ * ∑ i ∈ s, (1 - w i) ≤
      ∑ i ∈ s, hH.eigenvalues₀ i * (1 - w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_right
      (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))) (sub_nonneg.mpr (hw1 i))
  have hupp_compl : ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i ≤
      hH.eigenvalues₀ ⟨k, hkm⟩ * ∑ i ∈ sᶜ, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hki : k ≤ i.val := by
      simpa only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
        hi
    exact mul_le_mul_of_nonneg_right
      (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hki)) (hw0 i)
  have hdiff : (∑ i ∈ s, hH.eigenvalues₀ i) -
      (∑ i ∈ s, hH.eigenvalues₀ i * w i + ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i) =
      ∑ i ∈ s, hH.eigenvalues₀ i * (1 - w i) - ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i := by
    have : ∑ i ∈ s, hH.eigenvalues₀ i * (1 - w i) =
        ∑ i ∈ s, hH.eigenvalues₀ i - ∑ i ∈ s, hH.eigenvalues₀ i * w i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [map_sub, htr_star, htr_P, hdiff]
  calc (hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hkm⟩) *
          ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
            (LinearMap.range P_star.toEuclideanLin)) ^ 2
      = hH.eigenvalues₀ ⟨k - 1, by omega⟩ * ∑ i ∈ s, (1 - w i) -
          hH.eigenvalues₀ ⟨k, hkm⟩ * ∑ i ∈ sᶜ, w i := by rw [hs, hcompl]; ring
    _ ≤ ∑ i ∈ s, hH.eigenvalues₀ i * (1 - w i) - ∑ i ∈ sᶜ, hH.eigenvalues₀ i * w i :=
        sub_le_sub hlow_s hupp_compl

private lemma exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq_aux
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 ≤
        2 * ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2 := by
  classical
  let A : Matrix (Fin k) (Fin k) 𝕜 := P_starᴴ * P
  let σ : Fin k → ℝ := fun i ↦ A.toEuclideanLin.singularValues i
  let D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  change A = (U : Matrix (Fin k) (Fin k) 𝕜) * D * (V : Matrix (Fin k) (Fin k) 𝕜) at hSVD
  have hU_mul : (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hV_mul : (V : Matrix (Fin k) (Fin k) 𝕜) * (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem V.property
  have hD_eq : D = (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * A * (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ := by
    rw [hSVD]
    calc D = 1 * D * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜)) * D *
            ((V : Matrix (Fin k) (Fin k) 𝕜) * (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ) := by
          rw [hU_mul, hV_mul]
      _ = (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ *
            ((U : Matrix (Fin k) (Fin k) 𝕜) * D * (V : Matrix (Fin k) (Fin k) 𝕜)) *
            (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
  have hσ_nonneg (i : Fin k) : 0 ≤ σ i := A.toEuclideanLin.singularValues_nonneg i
  have hσ_le_one (i : Fin k) : σ i ≤ 1 := by
    have hD_norm : ‖D‖ ≤ 1 := by
      have hU_le : ‖(U : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        exact PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one
          (IsUnitaryCols.of_mem_unitaryGroup U.property)
      have hV_le : ‖(V : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        exact PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one
          (IsUnitaryCols.of_mem_unitaryGroup V.property)
      have hA_le : ‖A‖ ≤ 1 := by
        have hP_le : ‖P‖ ≤ 1 := PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one hP
        have hPs_le : ‖P_starᴴ‖ ≤ 1 := by
          rw [l2_opNorm_conjTranspose]
          exact PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one hP_star
        calc ‖A‖ ≤ ‖P_starᴴ‖ * ‖P‖ := l2_opNorm_mul P_starᴴ P
          _ ≤ 1 * 1 := mul_le_mul hPs_le hP_le (norm_nonneg P) zero_le_one
          _ = 1 := one_mul 1
      rw [hD_eq]
      calc ‖(U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * A * (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖
          ≤ ‖(U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * A‖ * ‖(V : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖ :=
            l2_opNorm_mul _ _
        _ ≤ (‖(U : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖ * ‖A‖) * ‖(V : Matrix (Fin k) (Fin k) 𝕜)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := mul_le_mul
            (mul_le_mul hU_le hA_le (norm_nonneg A) zero_le_one) hV_le (norm_nonneg _)
            (by positivity)
        _ = 1 := by ring
    have hnorm_i : σ i = ‖(σ i : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (hσ_nonneg i)]
    rw [hnorm_i]
    exact (norm_le_pi_norm (fun j : Fin k ↦ (σ j : 𝕜)) i).trans
      (by simpa only [D, l2_opNorm_diagonal] using hD_norm)
  let Q : Matrix.unitaryGroup (Fin k) 𝕜 := star V * star U
  refine ⟨Q, ?_⟩
  have hQ_coe : (Q : Matrix (Fin k) (Fin k) 𝕜) =
      (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ := rfl
  have hQ_mul : (Q : Matrix (Fin k) (Fin k) 𝕜) * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem Q.property
  have hQA_trace : ((Q : Matrix (Fin k) (Fin k) 𝕜) * A).trace = ∑ i : Fin k, (σ i : 𝕜) := by
    have hQA : (Q : Matrix (Fin k) (Fin k) 𝕜) * A =
        (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * D * (V : Matrix (Fin k) (Fin k) 𝕜) := by
      rw [hQ_coe, hSVD]
      calc (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ *
            ((U : Matrix (Fin k) (Fin k) 𝕜) * D * (V : Matrix (Fin k) (Fin k) 𝕜))
          = (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ *
              ((U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜)) *
              D * (V : Matrix (Fin k) (Fin k) 𝕜) := by simp only [Matrix.mul_assoc]
        _ = (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * D * (V : Matrix (Fin k) (Fin k) 𝕜) := by
            rw [hU_mul, Matrix.mul_one]
    rw [hQA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hlhs : (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 =
      2 * ∑ i : Fin k, (1 - σ i) := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    have hexpand : (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ)ᴴ *
        (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ) =
        (1 : Matrix (Fin k) (Fin k) 𝕜) - ((Q : Matrix (Fin k) (Fin k) 𝕜) * A)ᴴ -
          (Q : Matrix (Fin k) (Fin k) 𝕜) * A + 1 := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, isUnitaryCols_iff.mp hP,
        show (Q : Matrix (Fin k) (Fin k) 𝕜) * P_starᴴ *
              (P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ) =
            (Q : Matrix (Fin k) (Fin k) 𝕜) * (P_starᴴ * P_star) *
              (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ by simp only [Matrix.mul_assoc],
        isUnitaryCols_iff.mp hP_star, Matrix.mul_one, hQ_mul,
        show Pᴴ * (P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ) =
            ((Q : Matrix (Fin k) (Fin k) 𝕜) * A)ᴴ by
          simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
        show (Q : Matrix (Fin k) (Fin k) 𝕜) * P_starᴴ * P =
            (Q : Matrix (Fin k) (Fin k) 𝕜) * A by simp only [A, Matrix.mul_assoc]]
      abel
    rw [hexpand, trace_add, trace_sub, trace_sub, trace_one, trace_conjTranspose,
      map_add, map_sub, map_sub, RCLike.star_def, RCLike.conj_re, hQA_trace, map_sum,
      show RCLike.re (Fintype.card (Fin k) : 𝕜) = (k : ℝ) by simp]
    simp_rw [RCLike.ofReal_re]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have hrhs : ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range P_star.toEuclideanLin)) ^ 2 = ∑ i : Fin k, (1 - σ i ^ 2) := by
    rw [← matrixFrobNorm_one_sub_colProj_mul_colProj_eq_sinThetaFrobenius,
      ← hP.mul_conjTranspose_eq_colProj, ← hP_star.mul_conjTranspose_eq_colProj,
      matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    have hproj_herm : (1 - P_star * P_starᴴ)ᴴ = 1 - P_star * P_starᴴ := by
      simp [conjTranspose_sub, conjTranspose_mul]
    have hproj_idem : (1 - P_star * P_starᴴ) * (1 - P_star * P_starᴴ) = 1 - P_star * P_starᴴ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [show P_star * P_starᴴ * (P_star * P_starᴴ) = P_star * (P_starᴴ * P_star) * P_starᴴ by
          simp only [Matrix.mul_assoc],
        isUnitaryCols_iff.mp hP_star, Matrix.mul_one]
      abel
    have htr : (((1 - P_star * P_starᴴ) * (P * Pᴴ))ᴴ *
        ((1 - P_star * P_starᴴ) * (P * Pᴴ))).trace =
        ((1 : Matrix (Fin k) (Fin k) 𝕜) - Aᴴ * A).trace := by
      calc (((1 - P_star * P_starᴴ) * (P * Pᴴ))ᴴ *
            ((1 - P_star * P_starᴴ) * (P * Pᴴ))).trace
          = (P * Pᴴ * ((1 - P_star * P_starᴴ) * (1 - P_star * P_starᴴ)) * (P * Pᴴ)).trace := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, hproj_herm, Matrix.mul_assoc]
        _ = (P * (Pᴴ * (1 - P_star * P_starᴴ) * P) * Pᴴ).trace := by
            rw [hproj_idem]; simp only [Matrix.mul_assoc]
        _ = (Pᴴ * (P * (Pᴴ * (1 - P_star * P_starᴴ) * P))).trace := Matrix.trace_mul_comm _ _
        _ = ((Pᴴ * P) * (Pᴴ * (1 - P_star * P_starᴴ) * P)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Pᴴ * (1 - P_star * P_starᴴ) * P).trace := by
            rw [isUnitaryCols_iff.mp hP, Matrix.one_mul]
        _ = ((1 : Matrix (Fin k) (Fin k) 𝕜) - Aᴴ * A).trace := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, isUnitaryCols_iff.mp hP]
            congr 2
            simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hAhA : (Aᴴ * A).trace = ∑ i : Fin k, ((σ i ^ 2 : ℝ) : 𝕜) := by
      have hDh : Dᴴ = D := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij, Ne.symm hij]
      have hmul : Aᴴ * A =
          (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (D * D) * (V : Matrix (Fin k) (Fin k) 𝕜) := by
        rw [hSVD]
        calc ((U : Matrix (Fin k) (Fin k) 𝕜) * D * (V : Matrix (Fin k) (Fin k) 𝕜))ᴴ *
              ((U : Matrix (Fin k) (Fin k) 𝕜) * D * (V : Matrix (Fin k) (Fin k) 𝕜))
            = (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * Dᴴ *
                ((U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜)) *
                D * (V : Matrix (Fin k) (Fin k) 𝕜) := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = (V : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (D * D) * (V : Matrix (Fin k) (Fin k) 𝕜) := by
              rw [hU_mul, hDh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_mul, Matrix.one_mul,
        show D * D = diagonal fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜) by
          simp only [D, diagonal_mul_diagonal, sq, RCLike.ofReal_mul],
        Matrix.trace_diagonal]
    rw [htr, trace_sub, trace_one, hAhA, map_sub, map_sum,
      show RCLike.re (Fintype.card (Fin k) : 𝕜) = (k : ℝ) by simp]
    simp_rw [RCLike.ofReal_re]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
  nlinarith [hσ_nonneg i, hσ_le_one i]

/-- **Procrustes-aligned Kovač-Striko–Veselić perturbation corollary.**
Under the hypotheses of `eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub`, if the
spectral gap `λ_{k-1}(H) - λ_k(H)` is strictly positive, there exists a unitary matrix
`Q : Matrix.unitaryGroup (Fin k) 𝕜` such that
`(P - P_star * Qᴴ).matrixFrobNorm ^ 2 ≤ 2 * re (tr(P_starᴴ H P_star) - tr(Pᴴ H P)) /
  (λ_{k-1}(H) - λ_k(H))`. -/
theorem IsHermitian.exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_div_re_trace_sub
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} (hk : 0 < k) (hkm : k < Fintype.card m)
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols)
    {b : OrthonormalBasis (Fin (Fintype.card m)) 𝕜 (EuclideanSpace 𝕜 m)}
    (hb : ∀ i, H.toEuclideanLin (b i) = (hH.eigenvalues₀ i : 𝕜) • b i)
    (hU : LinearMap.range P_star.toEuclideanLin =
      b.spanIndices (↑(Finset.univ.filter fun i : Fin (Fintype.card m) ↦ (i : ℕ) < k) :
        Set (Fin (Fintype.card m))))
    (hgap : hH.eigenvalues₀ ⟨k, hkm⟩ < hH.eigenvalues₀ ⟨k - 1, by omega⟩) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 ≤
        2 * RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) /
          (hH.eigenvalues₀ ⟨k - 1, by omega⟩ - hH.eigenvalues₀ ⟨k, hkm⟩) := by
  obtain ⟨Q, hQ⟩ :=
    exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq_aux hP hP_star
  refine ⟨Q, hQ.trans ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr hgap)]
  linarith [hH.eigenvalues₀_gap_mul_sinThetaFrobenius_sq_le_re_trace_sub hk hkm hP hP_star hb hU]

end EigenspaceTracePerturbation

/-! ### 4. Concrete `Fin 2` `ℂ` Hypothesis-Necessity Witness -/

section FinTwoComplexWitness

/-- **Hypothesis-necessity counterexample for Kovač-Striko–Veselić on `Matrix (Fin 2) (Fin 2) ℂ`.**
For `H = diagonal ![2, 0]` (`λ_0(H) = 2`, `λ_1(H) = 0`), when `P_star` spans the *bottom*
eigenspace (`ker H`, which is `H`-invariant) instead of the top eigenspace and `P` has column
`![Complex.I, 0]`, both `P` and `P_star` satisfy `IsUnitaryCols`, the left-hand side
`(λ_0(H) - λ_1(H)) * sinThetaFrobenius(ran P, ran P_star) ^ 2 = 2 > 0`, whereas the trace
difference `re (tr(P_starᴴ H P_star) - tr(Pᴴ H P)) = -2 < 0`, violating the
Kovač-Striko–Veselić inequality. -/
theorem kovac_striko_veselic_bottom_eigenspace_counterexample_fin_two_complex :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (P P_star : Matrix (Fin 2) (Fin 1) ℂ),
      H = diagonal ![(2 : ℂ), 0] ∧
      P.IsUnitaryCols ∧ P_star.IsUnitaryCols ∧
      LinearMap.range P_star.toEuclideanLin ∈ Module.End.invtSubmodule H.toEuclideanLin ∧
      (hH.eigenvalues₀ ⟨0, by simp⟩ - hH.eigenvalues₀ ⟨1, by simp⟩) *
        ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2 = 2 ∧
      RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) = -2 ∧
      ¬ ((hH.eigenvalues₀ ⟨0, by simp⟩ - hH.eigenvalues₀ ⟨1, by simp⟩) *
          ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
            (LinearMap.range P_star.toEuclideanLin)) ^ 2 ≤
        RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace)) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 0]
  have hH_psd : H.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hH : H.IsHermitian := hH_psd.isHermitian
  let P : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then Complex.I else 0
  let P_star : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hP : P.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [P, Matrix.mul_apply]
  have hP_star : P_star.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [P_star, Matrix.mul_apply]
  have hHP_star : H * P_star = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, P_star, diagonal_mul]
  have hinv :
      LinearMap.range P_star.toEuclideanLin ∈ Module.End.invtSubmodule H.toEuclideanLin := by
    rw [Module.End.mem_invtSubmodule]; rintro _ ⟨x, rfl⟩; rw [Submodule.mem_comap]
    have hzero : H.toEuclideanLin (P_star.toEuclideanLin x) = 0 := by
      change (H.toEuclideanLin ∘ₗ P_star.toEuclideanLin) x = 0
      rw [← toLpLin_mul (p := 2) (q := 2) (r := 2) H P_star, hHP_star]; simp
    rw [hzero]; exact Submodule.zero_mem _
  have heig0 : hH.eigenvalues₀ ⟨0, by simp⟩ = 2 := by
    rw [← hH_psd.l2_opNorm_eq_eigenvalues₀_zero,
      show H = diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H],
      l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 0) 0)
  have heig1 : hH.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    have hrank : H.rank ≤ 1 := by
      rw [H.rank_eq_finrank_range_toEuclideanLin]
      have hle : LinearMap.range H.toEuclideanLin ≤
          Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} := by
        rintro _ ⟨x, rfl⟩; rw [Submodule.mem_span_singleton]
        refine ⟨2 * x 0, ?_⟩; ext i; fin_cases i <;> simp [H, toEuclideanLin, mulVec_diagonal]
      exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _)
    exact hH_psd.eigenvalues₀_eq_zero_of_rank_le hrank ⟨1, by simp⟩ le_rfl
  have hsin_sq : ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range P_star.toEuclideanLin)) ^ 2 = 1 := by
    rw [← matrixFrobNorm_one_sub_colProj_mul_colProj_eq_sinThetaFrobenius,
      ← hP.mul_conjTranspose_eq_colProj, ← hP_star.mul_conjTranspose_eq_colProj, matrixFrobNorm_sq]
    have hprod : (1 - P_star * P_starᴴ) * (P * Pᴴ) =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, P_star, Matrix.mul_apply]
    rw [hprod, Fin.sum_univ_two]; simp [Fin.sum_univ_two]
  have htr_diff : RCLike.re ((P_starᴴ * H * P_star).trace - (Pᴴ * H * P).trace) = -2 := by
    have h1 : (P_starᴴ * H * P_star).trace = 0 := by
      rw [Matrix.mul_assoc, hHP_star, Matrix.mul_zero, trace_zero]
    have h2 : (Pᴴ * H * P).trace = 2 := by
      change ∑ j : Fin 1, (Pᴴ * H * P) j j = 2; rw [Fin.sum_univ_one]
      have h00 : (Pᴴ * H * P) 0 0 = -Complex.I * 2 * Complex.I := by
        simp [P, H, Matrix.mul_apply]
      rw [h00]; linear_combination -2 * Complex.I_sq
    rw [h1, h2]; norm_num
  refine ⟨H, hH, P, P_star, rfl, hP, hP_star, hinv, ?_, htr_diff, ?_⟩
  · rw [heig0, heig1, hsin_sq]; norm_num
  · rw [heig0, heig1, hsin_sq, htr_diff]; norm_num

end FinTwoComplexWitness

end Matrix
