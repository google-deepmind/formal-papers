/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.BlockSparse
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.Perturbation
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Feingold–Varga Block Gershgorin Theory and Block Varah Bounds

For block-partitioned matrices `A : Matrix (α × ι) (α × ι) 𝕜` over `[RCLike 𝕜]` with uniform
square blocks `Matrix.prodBlock A i j : Matrix ι ι 𝕜`, this module develops:
1. Euclidean minimum modulus `‖M⁻¹‖⁻¹`, smallest singular value bridge, unit-sphere attainment,
   Hermitian spectral distance `‖(M - μ • 1)⁻¹‖⁻¹ = min_k ‖μ - λ_k(M)‖`, and `1 × 1` reduction.
2. `Matrix.offDiagBlockRowSum`, `Matrix.offDiagBlockColSum`, `Matrix.blockRowDomMargin`,
   `Matrix.blockColDomMargin`, `Matrix.l2BlockGershgorinSet`, weak/strict block dominance, and
   Feingold–Varga eigenvalue localization (`mulVec`, `HasEigenvalue`, `spectrum`, transpose/adjoint,
   Hermitian spectral balls, and `1 × 1` disks).
3. Mixed block norms `Matrix.blockL2MaxNorm` and `Matrix.blockL2SumNorm`, block-`ℓ∞`/`ℓ₁`
   coercivity, nonsingularity, mixed-norm `ℓ₂` interpolation, and block Varah inverse bounds.

## Main declarations

- `Matrix.inv_l2_opNorm_inv_nonneg`, `Matrix.inv_l2_opNorm_inv_eq_zero_of_not_isUnit`,
  `Matrix.inv_l2_opNorm_inv_of_isEmpty`, `Matrix.inv_l2_opNorm_inv_pos_iff`,
  `Matrix.inv_l2_opNorm_inv_mul_norm_le`, `Matrix.inv_l2_opNorm_inv_eq_singularValues_last`,
  `Matrix.exists_unit_norm_toEuclideanLin_eq_inv_l2_opNorm_inv`,
  `Matrix.isLeast_unit_norm_toEuclideanLin_inv_l2_opNorm_inv`,
  `Matrix.inv_l2_opNorm_inv_eq_sInf_unitSphere`, `Matrix.inv_l2_opNorm_inv_le_iff`,
  `Matrix.lt_inv_l2_opNorm_inv_iff`, `Matrix.inv_l2_opNorm_inv_conjTranspose`,
  `Matrix.inv_l2_opNorm_inv_transpose`, `Matrix.inv_l2_opNorm_inv_sub_smul_one_of_isHermitian`,
  `Matrix.inv_l2_opNorm_inv_unique`, `Matrix.inv_l2_opNorm_inv_smul_one`.
- `Matrix.offDiagBlockRowSum`, `Matrix.offDiagBlockColSum`, `Matrix.blockRowDomMargin`,
  `Matrix.blockColDomMargin`, `Matrix.l2BlockGershgorinSet`, `Matrix.IsBlockRowDiagDominant`,
  `Matrix.IsStrictlyBlockRowDiagDominant`, `Matrix.IsBlockColDiagDominant`,
  `Matrix.IsStrictlyBlockColDiagDominant`,
  `Matrix.exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul`,
  `Matrix.exists_mem_l2BlockGershgorinSet_of_hasEigenvalue`,
  `Matrix.exists_mem_l2BlockGershgorinSet_of_mem_spectrum`,
  `Matrix.exists_mem_l2BlockGershgorinSet_transpose_of_mulVec_eq_smul`,
  `Matrix.exists_star_mem_l2BlockGershgorinSet_conjTranspose_of_mulVec_eq_smul`,
  `Matrix.mem_l2BlockGershgorinSet_iff_of_isHermitian`,
  `Matrix.l2BlockGershgorinSet_unique_eq_closedBall`.
- `Matrix.blockL2MaxNorm`, `Matrix.blockL2SumNorm`,
  `Matrix.mul_blockL2MaxNorm_le_blockL2MaxNorm_mulVec`,
  `Matrix.IsStrictlyBlockRowDiagDominant.isUnit`,
  `Matrix.blockL2MaxNorm_inv_mulVec_le_of_pos_le_blockRowDomMargin`,
  `Matrix.l2_opNorm_inv_le_sqrt_card_div_of_pos_le_blockRowDomMargin`,
  `Matrix.mul_blockL2SumNorm_le_blockL2SumNorm_mulVec`,
  `Matrix.IsStrictlyBlockColDiagDominant.isUnit`,
  `Matrix.l2_opNorm_le_sqrt_of_blockL2Max_blockL2Sum`,
  `Matrix.l2_opNorm_inv_le_inv_sqrt_of_pos_le_blockDomMargin`,
  `Matrix.l2_opNorm_inv_le_of_pos_le_blockDomMargin`,
  `Matrix.IsHermitian.l2_opNorm_inv_le_of_pos_le_blockRowDomMargin`.

## References

* Ernesto Araya, Hemant Tyagi, *Matching correlated VAR time series*, arXiv:2511.18553 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Matrix

/-! ### 1. Euclidean Minimum Modulus, Smallest Singular Value, and Hermitian Distance -/

section MinModulus

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_one_eq [Nonempty ι] : ‖(1 : Matrix ι ι 𝕜)‖ = 1 := by
  refine le_antisymm l2_opNorm_one_le ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [Matrix.one_apply_eq, norm_one] using
    norm_apply_le_l2_opNorm (1 : Matrix ι ι 𝕜) i₀ i₀

/-- Nonnegativity of the Euclidean minimum modulus `‖M⁻¹‖⁻¹`. -/
theorem inv_l2_opNorm_inv_nonneg (M : Matrix ι ι 𝕜) : 0 ≤ ‖M⁻¹‖⁻¹ :=
  inv_nonneg.mpr (norm_nonneg M⁻¹)

/-- When `M` is not a unit, its totalized inverse is zero and `‖M⁻¹‖⁻¹ = 0`. -/
theorem inv_l2_opNorm_inv_eq_zero_of_not_isUnit {M : Matrix ι ι 𝕜} (hM : ¬ IsUnit M) :
    ‖M⁻¹‖⁻¹ = 0 := by
  simp [nonsing_inv_apply_not_isUnit M (mt M.isUnit_iff_isUnit_det.mpr hM)]

/-- When `ι` is empty, `‖M⁻¹‖⁻¹ = 0`. -/
theorem inv_l2_opNorm_inv_of_isEmpty [IsEmpty ι] (M : Matrix ι ι 𝕜) :
    ‖M⁻¹‖⁻¹ = 0 := by simp [Subsingleton.elim M⁻¹ 0]

private lemma l2_opNorm_inv_pos_of_isUnit [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M) :
    0 < ‖M⁻¹‖ := by
  have h1 : 1 ≤ M.l2CondNumber := one_le_l2CondNumber hM; rw [l2CondNumber_def] at h1
  by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg M⁻¹), mul_zero] at h1; linarith

/-- The Euclidean minimum modulus `‖M⁻¹‖⁻¹` is strictly positive iff `ι` is nonempty and
`M` is a unit. -/
theorem inv_l2_opNorm_inv_pos_iff (M : Matrix ι ι 𝕜) :
    0 < ‖M⁻¹‖⁻¹ ↔ Nonempty ι ∧ IsUnit M := by
  constructor
  · intro hpos
    refine ⟨?_, by_contra fun hnot ↦ hpos.ne' (inv_l2_opNorm_inv_eq_zero_of_not_isUnit hnot)⟩
    by_contra hE; have : IsEmpty ι := not_nonempty_iff.mp hE
    exact hpos.ne' (inv_l2_opNorm_inv_of_isEmpty M)
  · rintro ⟨hne, hM⟩; let : Nonempty ι := hne; exact inv_pos.mpr (l2_opNorm_inv_pos_of_isUnit hM)

/-- **Minimum-modulus coercivity**: `‖M⁻¹‖⁻¹ * ‖v‖ ≤ ‖M.toEuclideanLin v‖`. -/
theorem inv_l2_opNorm_inv_mul_norm_le (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    ‖M⁻¹‖⁻¹ * ‖v‖ ≤ ‖M.toEuclideanLin v‖ := by
  by_cases hE : IsEmpty ι
  · have : IsEmpty ι := hE; rw [inv_l2_opNorm_inv_of_isEmpty, zero_mul]; exact norm_nonneg _
  · rw [not_isEmpty_iff] at hE; let : Nonempty ι := hE
    by_cases hM : IsUnit M
    · have hid : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
        apply WithLp.ofLp_injective 2; change M⁻¹ *ᵥ (M *ᵥ v.ofLp) = v.ofLp
        rw [mulVec_mulVec, nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), one_mulVec]
      exact (inv_mul_le_iff₀ (l2_opNorm_inv_pos_of_isUnit hM)).mpr
        (by simpa only [hid] using M⁻¹.norm_toEuclideanLin_le (M.toEuclideanLin v))
    · rw [inv_l2_opNorm_inv_eq_zero_of_not_isUnit hM, zero_mul]; exact norm_nonneg _

private lemma singularValues_last_mul_norm_le (M : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    M.toEuclideanLin.singularValues (Fintype.card ι - 1) * ‖v‖ ≤ ‖M.toEuclideanLin v‖ := by
  refine M.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi; exfalso; apply hi
  have hlt : (i : ℕ) < Fintype.card ι := by simpa [finrank_euclideanSpace] using i.isLt
  exact Nat.le_sub_one_of_lt hlt

/-- **Smallest singular value bridge**: `‖M⁻¹‖⁻¹ = M.toEuclideanLin.singularValues (card ι - 1)`. -/
theorem inv_l2_opNorm_inv_eq_singularValues_last (M : Matrix ι ι 𝕜) :
    ‖M⁻¹‖⁻¹ = M.toEuclideanLin.singularValues (Fintype.card ι - 1) := by
  by_cases hE : IsEmpty ι
  · have : IsEmpty ι := hE; rw [inv_l2_opNorm_inv_of_isEmpty]; symm
    exact M.toEuclideanLin.singularValues_of_finrank_le (by simp [finrank_euclideanSpace])
  · rw [not_isEmpty_iff] at hE; let : Nonempty ι := hE
    by_cases hM : IsUnit M
    · have hpos : 0 < ‖M⁻¹‖ := l2_opNorm_inv_pos_of_isUnit hM
      refine le_antisymm ?_ ?_
      · let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 ι)) :=
          ⟨Fintype.card ι - 1, by
            rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
        let v := M.toEuclideanLin.rightSingularBasis i₀
        have hv : ‖v‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
        have hMv : ‖M.toEuclideanLin v‖ = M.toEuclideanLin.singularValues (Fintype.card ι - 1) := by
          simp [i₀, v]
        have hle := inv_l2_opNorm_inv_mul_norm_le M v
        rw [hv, mul_one, hMv] at hle; exact hle
      · obtain ⟨u, hu_norm, -, hu_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self M⁻¹
        let v : EuclideanSpace 𝕜 ι := ((‖M⁻¹‖⁻¹ : ℝ) : 𝕜) • M⁻¹.toEuclideanLin u
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), hu_att,
            inv_mul_cancel₀ hpos.ne']
        have hMv : M.toEuclideanLin v = ((‖M⁻¹‖⁻¹ : ℝ) : 𝕜) • u := by
          apply WithLp.ofLp_injective 2
          change M *ᵥ (((‖M⁻¹‖⁻¹ : ℝ) : 𝕜) • (M⁻¹ *ᵥ u.ofLp)) = ((‖M⁻¹‖⁻¹ : ℝ) : 𝕜) • u.ofLp
          rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
            one_mulVec]
        have hle := singularValues_last_mul_norm_le M v
        rwa [hv, mul_one, hMv, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hpos), hu_norm, mul_one] at hle
    · rw [inv_l2_opNorm_inv_eq_zero_of_not_isUnit hM]; symm
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      have hinj : ¬ Function.Injective M.toEuclideanLin := fun hinj ↦ hM <| by
        rw [← mulVec_injective_iff_isUnit]
        exact fun _ _ hxy ↦ congrArg WithLp.ofLp (hinj (WithLp.ofLp_injective 2 hxy))
      have hlt : Module.finrank 𝕜 (LinearMap.range M.toEuclideanLin) < Fintype.card ι := by
        by_contra! hge
        have hker : Module.finrank 𝕜 (LinearMap.ker M.toEuclideanLin) = 0 := by
          have := LinearMap.finrank_range_add_finrank_ker M.toEuclideanLin
          have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card ι :=
            finrank_euclideanSpace
          omega
        exact hinj ((LinearMap.ker_eq_bot).mp (Submodule.finrank_eq_zero.mp hker))
      omega

/-- Existence of a unit vector attaining `‖M.toEuclideanLin v‖ = ‖M⁻¹‖⁻¹` on `[Nonempty ι]`. -/
theorem exists_unit_norm_toEuclideanLin_eq_inv_l2_opNorm_inv [Nonempty ι] (M : Matrix ι ι 𝕜) :
    ∃ v : EuclideanSpace 𝕜 ι, ‖v‖ = 1 ∧ ‖M.toEuclideanLin v‖ = ‖M⁻¹‖⁻¹ := by
  let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 ι)) :=
    ⟨Fintype.card ι - 1, by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨M.toEuclideanLin.rightSingularBasis i₀,
    M.toEuclideanLin.rightSingularBasis.norm_eq_one i₀, ?_⟩
  rw [inv_l2_opNorm_inv_eq_singularValues_last]; simp [i₀]

/-- `‖M⁻¹‖⁻¹` is the least value of `‖M.toEuclideanLin v‖` over the Euclidean unit sphere. -/
theorem isLeast_unit_norm_toEuclideanLin_inv_l2_opNorm_inv [Nonempty ι] (M : Matrix ι ι 𝕜) :
    IsLeast ((fun v : EuclideanSpace 𝕜 ι ↦ ‖M.toEuclideanLin v‖) '' {v | ‖v‖ = 1}) ‖M⁻¹‖⁻¹ := by
  obtain ⟨v₀, hv₀, hMv₀⟩ := exists_unit_norm_toEuclideanLin_eq_inv_l2_opNorm_inv M
  refine ⟨⟨v₀, hv₀, hMv₀⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hle := inv_l2_opNorm_inv_mul_norm_le M v; rwa [hv, mul_one] at hle

/-- Infimum variational characterization of `‖M⁻¹‖⁻¹` over the unit sphere. -/
theorem inv_l2_opNorm_inv_eq_sInf_unitSphere [Nonempty ι] (M : Matrix ι ι 𝕜) :
    ‖M⁻¹‖⁻¹ = sInf ((fun v : EuclideanSpace 𝕜 ι ↦ ‖M.toEuclideanLin v‖) '' {v | ‖v‖ = 1}) :=
  (isLeast_unit_norm_toEuclideanLin_inv_l2_opNorm_inv M).csInf_eq.symm

/-- Sublevel equivalence for `‖M⁻¹‖⁻¹ ≤ r` on `[Nonempty ι]` when `0 ≤ r`. -/
theorem inv_l2_opNorm_inv_le_iff [Nonempty ι] (M : Matrix ι ι 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    ‖M⁻¹‖⁻¹ ≤ r ↔ ¬ IsUnit M ∨ (IsUnit M ∧ 1 ≤ r * ‖M⁻¹‖) := by
  by_cases hM : IsUnit M
  · simp only [hM, not_true_eq_false, false_or, true_and]
    rw [inv_le_iff_one_le_mul₀' (l2_opNorm_inv_pos_of_isUnit hM), mul_comm]
  · simp only [hM, not_false_eq_true, true_or, iff_true]
    rw [inv_l2_opNorm_inv_eq_zero_of_not_isUnit hM]; exact hr

/-- Strict lower-bound equivalence for `r < ‖M⁻¹‖⁻¹` when `0 ≤ r`. -/
theorem lt_inv_l2_opNorm_inv_iff (M : Matrix ι ι 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    r < ‖M⁻¹‖⁻¹ ↔ Nonempty ι ∧ IsUnit M ∧ r * ‖M⁻¹‖ < 1 := by
  constructor
  · intro hlt
    obtain ⟨hne, hM⟩ := (inv_l2_opNorm_inv_pos_iff M).mp (hr.trans_lt hlt)
    let : Nonempty ι := hne
    rw [inv_eq_one_div, lt_div_iff₀ (l2_opNorm_inv_pos_of_isUnit hM)] at hlt; exact ⟨hne, hM, hlt⟩
  · rintro ⟨hne, hM, hlt⟩; let : Nonempty ι := hne
    rw [inv_eq_one_div, lt_div_iff₀ (l2_opNorm_inv_pos_of_isUnit hM)]; exact hlt

@[simp, grind =] theorem inv_l2_opNorm_inv_conjTranspose (M : Matrix ι ι 𝕜) :
    ‖(Mᴴ)⁻¹‖⁻¹ = ‖M⁻¹‖⁻¹ := by rw [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose]

@[simp, grind =] theorem inv_l2_opNorm_inv_transpose (M : Matrix ι ι 𝕜) :
    ‖(Mᵀ)⁻¹‖⁻¹ = ‖M⁻¹‖⁻¹ := by rw [← transpose_nonsing_inv, l2_opNorm_transpose]

/-- For Hermitian `M` on `[Nonempty ι]`,
`‖(M - μ • 1)⁻¹‖⁻¹ = inf'_k ‖μ - (hM.eigenvalues k : 𝕜)‖`. -/
theorem inv_l2_opNorm_inv_sub_smul_one_of_isHermitian [Nonempty ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) (μ : 𝕜) :
    ‖(M - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ =
      Finset.univ.inf' Finset.univ_nonempty (fun k : ι ↦ ‖μ - ((hM.eigenvalues k : ℝ) : 𝕜)‖) := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  let d : ι → 𝕜 := fun k ↦ ((hM.eigenvalues k : ℝ) : 𝕜) - μ
  have hU : U * star U = 1 := by
    dsimp [U]; rw [← Unitary.coe_star, Unitary.coe_mul_star_self hM.eigenvectorUnitary]
  have hUstar : star U * U = 1 := by
    dsimp [U]; exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M - μ • (1 : Matrix ι ι 𝕜) = U * diagonal d * star U := by
    have hMspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
      simpa only [Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
    calc M - μ • (1 : Matrix ι ι 𝕜)
        = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U - U * (μ • 1) * star U := by
          conv_lhs =>
            rw [hMspec, show (1 : Matrix ι ι 𝕜) = U * 1 * star U by rw [Matrix.mul_one, hU]]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (diagonal (RCLike.ofReal ∘ hM.eigenvalues) - μ • 1) * star U := by
          simp only [Matrix.sub_mul, Matrix.mul_sub]
      _ = U * diagonal d * star U := by
          congr 2; ext i j
          simp only [d, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply,
            Function.comp_apply]; split_ifs with hij <;> simp [hij]
  by_cases hmem : ∃ k : ι, μ = ((hM.eigenvalues k : ℝ) : 𝕜)
  · obtain ⟨k, hk⟩ := hmem
    have hnot : ¬ IsUnit (M - μ • (1 : Matrix ι ι 𝕜)) := fun hu ↦
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) <| by
        rw [hspec, det_mul, det_mul, det_diagonal,
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [d, hk]), mul_zero, zero_mul]
    rw [inv_l2_opNorm_inv_eq_zero_of_not_isUnit hnot]; symm
    exact le_antisymm ((Finset.inf'_le (fun r : ι ↦ ‖μ - ((hM.eigenvalues r : ℝ) : 𝕜)‖)
      (Finset.mem_univ k)).trans_eq (by simp [hk]))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ norm_nonneg _)
  · push Not at hmem
    have hd_ne : ∀ k : ι, d k ≠ 0 := fun k ↦ sub_ne_zero.mpr (Ne.symm (hmem k))
    let invM : Matrix ι ι 𝕜 := U * diagonal (fun k ↦ (d k)⁻¹) * star U
    have hmul_right : (M - μ • (1 : Matrix ι ι 𝕜)) * invM = 1 := by
      dsimp only [invM]
      calc (M - μ • (1 : Matrix ι ι 𝕜)) * (U * diagonal (fun k ↦ (d k)⁻¹) * star U)
          = U * diagonal d * (star U * U) * diagonal (fun k ↦ (d k)⁻¹) * star U := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (diagonal d * diagonal (fun k ↦ (d k)⁻¹)) * star U := by
            rw [hUstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * star U := by
            rw [diagonal_mul_diagonal]; congr 2; ext i j
            by_cases hij : i = j <;> [subst hij; simp [hij]]
            simp [mul_inv_cancel₀ (hd_ne i)]
        _ = 1 := by rw [Matrix.mul_one, hU]
    have hnorm_inv : ‖(M - μ • (1 : Matrix ι ι 𝕜))⁻¹‖ = ‖fun k : ι ↦ (d k)⁻¹‖ := by
      rw [Matrix.inv_eq_right_inv hmul_right]; dsimp only [invM]
      rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
        l2_opNorm_diagonal]
    have hnorm_sup : ‖fun k : ι ↦ (d k)⁻¹‖ =
        Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ ‖(d k)⁻¹‖) := by
      obtain ⟨k₀⟩ := ‹Nonempty ι›
      refine le_antisymm ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans
        (Finset.le_sup' (fun r : ι ↦ ‖(d r)⁻¹‖) (Finset.mem_univ k₀)))).mpr fun k ↦
        Finset.le_sup' (fun r : ι ↦ ‖(d r)⁻¹‖) (Finset.mem_univ k))
        (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ norm_le_pi_norm (fun r ↦ (d r)⁻¹) k)
    obtain ⟨k_inf, -, hk_inf⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : ι ↦ ‖μ - ((hM.eigenvalues k : ℝ) : 𝕜)‖)
    have hk_inf_pos : 0 < ‖μ - ((hM.eigenvalues k_inf : ℝ) : 𝕜)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hmem k_inf))
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ ‖(d k)⁻¹‖) =
        (Finset.univ.inf' Finset.univ_nonempty
          (fun k : ι ↦ ‖μ - ((hM.eigenvalues k : ℝ) : 𝕜)‖))⁻¹ := by
      rw [hk_inf]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
        (by simpa only [d, norm_inv, norm_sub_rev] using
          Finset.le_sup' (fun r : ι ↦ ‖(d r)⁻¹‖) (Finset.mem_univ k_inf))
      rw [norm_inv]; refine inv_anti₀ hk_inf_pos ?_
      have := Finset.inf'_le (fun r : ι ↦ ‖μ - ((hM.eigenvalues r : ℝ) : 𝕜)‖) (Finset.mem_univ k)
      rw [hk_inf] at this; simpa only [d, norm_sub_rev] using this
    rw [hnorm_inv, hnorm_sup, hsup_eq, inv_inv]

/-- On a singleton index type `[Unique ι]`, `‖M⁻¹‖⁻¹ = ‖M default default‖`. -/
theorem inv_l2_opNorm_inv_unique [Unique ι] (M : Matrix ι ι 𝕜) :
    ‖M⁻¹‖⁻¹ = ‖M default default‖ := by
  have hM_diag : M = diagonal (fun _ ↦ M default default) := by
    ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp
  by_cases h0 : M default default = 0
  · have hM0 : M = 0 := by rw [hM_diag, h0]; simp
    simp [hM0]
  · have hinv : M⁻¹ = diagonal (fun _ ↦ (M default default)⁻¹) := Matrix.inv_eq_right_inv <| by
      rw [hM_diag, diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j <;> [subst hij; simp [hij]]; simp [mul_inv_cancel₀ h0]
    rw [hinv, l2_opNorm_diagonal]
    have hnorm : ‖(fun _ : ι ↦ (M default default)⁻¹)‖ = ‖(M default default)⁻¹‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
        (norm_le_pi_norm (fun _ : ι ↦ (M default default)⁻¹) default)
    rw [hnorm, norm_inv, inv_inv]

/-- On `[Nonempty ι]`, the Euclidean minimum modulus of `c • 1` is `‖c‖`. -/
theorem inv_l2_opNorm_inv_smul_one [Nonempty ι] (c : 𝕜) :
    ‖(c • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hinv : (c • (1 : Matrix ι ι 𝕜))⁻¹ = c⁻¹ • (1 : Matrix ι ι 𝕜) := Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ hc, one_smul])
    rw [hinv, norm_smul, l2_opNorm_one_eq, mul_one, norm_inv, inv_inv]

end MinModulus

/-! ### 2. Block Off-Diagonal Sums, Feingold–Varga Sets, and Block Diagonal Dominance -/

section BlockGershgorinDefs

variable {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Deleted block row `ℓ₁`-of-`ℓ₂` operator-norm sum. -/
@[expose]
noncomputable def offDiagBlockRowSum (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖

theorem offDiagBlockRowSum_def (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    A.offDiagBlockRowSum i = ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ := rfl

/-- Deleted block column `ℓ₁`-of-`ℓ₂` operator-norm sum. -/
@[expose]
noncomputable def offDiagBlockColSum (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ‖prodBlock A i j‖

theorem offDiagBlockColSum_def (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    A.offDiagBlockColSum j = ∑ i ∈ Finset.univ.erase j, ‖prodBlock A i j‖ := rfl

/-- Nonnegativity of deleted block row sums. -/
theorem offDiagBlockRowSum_nonneg (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    0 ≤ A.offDiagBlockRowSum i := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of deleted block column sums. -/
theorem offDiagBlockColSum_nonneg (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    0 ≤ A.offDiagBlockColSum j := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem offDiagBlockRowSum_zero (i : α) :
    (0 : Matrix (α × ι) (α × ι) 𝕜).offDiagBlockRowSum i = 0 := by simp [offDiagBlockRowSum_def]

@[simp, grind =] theorem offDiagBlockColSum_zero (j : α) :
    (0 : Matrix (α × ι) (α × ι) 𝕜).offDiagBlockColSum j = 0 := by simp [offDiagBlockColSum_def]

@[simp, grind =] theorem offDiagBlockRowSum_transpose (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    Aᵀ.offDiagBlockRowSum j = A.offDiagBlockColSum j := by
  simp [offDiagBlockRowSum_def, offDiagBlockColSum_def, l2_opNorm_transpose]

@[simp, grind =] theorem offDiagBlockColSum_transpose (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    Aᵀ.offDiagBlockColSum i = A.offDiagBlockRowSum i := by
  rw [← offDiagBlockRowSum_transpose, transpose_transpose]

@[simp, grind =] theorem offDiagBlockRowSum_conjTranspose (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    Aᴴ.offDiagBlockRowSum j = A.offDiagBlockColSum j := by
  simp [offDiagBlockRowSum_def, offDiagBlockColSum_def, l2_opNorm_conjTranspose]

@[simp, grind =] theorem offDiagBlockColSum_conjTranspose (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    Aᴴ.offDiagBlockColSum i = A.offDiagBlockRowSum i := by
  rw [← offDiagBlockRowSum_conjTranspose, conjTranspose_conjTranspose]

/-- For a Hermitian block matrix, deleted block column and row sums agree. -/
theorem IsHermitian.offDiagBlockColSum_eq_offDiagBlockRowSum {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsHermitian) (i : α) : A.offDiagBlockColSum i = A.offDiagBlockRowSum i := by
  rw [← offDiagBlockRowSum_conjTranspose, hA.eq]

/-- Block row diagonal-dominance margin `‖(prodBlock A i i)⁻¹‖⁻¹ - A.offDiagBlockRowSum i`. -/
@[expose]
noncomputable def blockRowDomMargin (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) : ℝ :=
  ‖(prodBlock A i i)⁻¹‖⁻¹ - A.offDiagBlockRowSum i

theorem blockRowDomMargin_def (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    A.blockRowDomMargin i = ‖(prodBlock A i i)⁻¹‖⁻¹ - A.offDiagBlockRowSum i := rfl

/-- Block column diagonal-dominance margin `‖(prodBlock A j j)⁻¹‖⁻¹ - A.offDiagBlockColSum j`. -/
@[expose]
noncomputable def blockColDomMargin (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) : ℝ :=
  ‖(prodBlock A j j)⁻¹‖⁻¹ - A.offDiagBlockColSum j

theorem blockColDomMargin_def (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    A.blockColDomMargin j = ‖(prodBlock A j j)⁻¹‖⁻¹ - A.offDiagBlockColSum j := rfl

/-- Block column dominance margin of `A` equals block row dominance margin of `Aᵀ`. -/
theorem blockColDomMargin_eq_blockRowDomMargin_transpose (A : Matrix (α × ι) (α × ι) 𝕜) (j : α) :
    A.blockColDomMargin j = Aᵀ.blockRowDomMargin j := by
  simp [blockColDomMargin_def, blockRowDomMargin_def]

/-- Block column dominance margin of `A` equals block row dominance margin of `Aᴴ`. -/
theorem blockColDomMargin_eq_blockRowDomMargin_conjTranspose (A : Matrix (α × ι) (α × ι) 𝕜)
    (j : α) : A.blockColDomMargin j = Aᴴ.blockRowDomMargin j := by
  simp [blockColDomMargin_def, blockRowDomMargin_def]

/-- For Hermitian `A`, block column and row dominance margins coincide. -/
theorem IsHermitian.blockColDomMargin_eq_blockRowDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsHermitian) (i : α) : A.blockColDomMargin i = A.blockRowDomMargin i := by
  rw [blockColDomMargin_eq_blockRowDomMargin_conjTranspose, hA.eq]

/-- The `i`-th Feingold–Varga block Gershgorin set. -/
@[expose]
def l2BlockGershgorinSet (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) : Set 𝕜 :=
  {μ : 𝕜 | ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ ≤ A.offDiagBlockRowSum i}

theorem l2BlockGershgorinSet_def (A : Matrix (α × ι) (α × ι) 𝕜) (i : α) :
    A.l2BlockGershgorinSet i =
      {μ : 𝕜 | ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ ≤ A.offDiagBlockRowSum i} := rfl

@[simp, grind =] theorem mem_l2BlockGershgorinSet_iff {A : Matrix (α × ι) (α × ι) 𝕜} {i : α}
    {μ : 𝕜} : μ ∈ A.l2BlockGershgorinSet i ↔
      ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ ≤ A.offDiagBlockRowSum i := Iff.rfl

/-- When the diagonal block `prodBlock A i i` is Hermitian, the `i`-th Feingold–Varga set is
a union of closed balls centered at its eigenvalues. -/
theorem mem_l2BlockGershgorinSet_iff_of_isHermitian [Nonempty ι] {A : Matrix (α × ι) (α × ι) 𝕜}
    {i : α} (hii : (prodBlock A i i).IsHermitian) (μ : 𝕜) :
    μ ∈ A.l2BlockGershgorinSet i ↔
      ∃ k : ι, ‖μ - ((hii.eigenvalues k : ℝ) : 𝕜)‖ ≤ A.offDiagBlockRowSum i := by
  rw [mem_l2BlockGershgorinSet_iff, inv_l2_opNorm_inv_sub_smul_one_of_isHermitian hii μ]
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : ι ↦ ‖μ - ((hii.eigenvalues k : ℝ) : 𝕜)‖)
  exact ⟨fun hle ↦ ⟨k₀, hk₀ ▸ hle⟩, fun ⟨k, hk⟩ ↦
    (Finset.inf'_le (fun r : ι ↦ ‖μ - ((hii.eigenvalues r : ℝ) : 𝕜)‖) (Finset.mem_univ k)).trans hk⟩

/-- For `1 × 1` blocks (`[Unique ι]`), Feingold–Varga sets reduce to scalar Gershgorin closed
balls. -/
theorem l2BlockGershgorinSet_unique_eq_closedBall [Unique ι] (A : Matrix (α × ι) (α × ι) 𝕜)
    (i : α) :
    A.l2BlockGershgorinSet i =
      Metric.closedBall (A (i, default) (i, default))
        (∑ j ∈ Finset.univ.erase i, ‖A (i, default) (j, default)‖) := by
  ext μ
  rw [mem_l2BlockGershgorinSet_iff, inv_l2_opNorm_inv_unique, Metric.mem_closedBall, dist_eq_norm,
    offDiagBlockRowSum_def]
  have hdiag : ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜)) default default‖ =
      ‖μ - A (i, default) (i, default)‖ := by simp [norm_sub_rev]
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖) =
      ∑ j ∈ Finset.univ.erase i, ‖A (i, default) (j, default)‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : prodBlock A i j = (A (i, default) (j, default)) • (1 : Matrix ι ι 𝕜) := by
      ext r s; rw [Unique.eq_default r, Unique.eq_default s]; simp [prodBlock_apply]
    rw [heq, norm_smul, l2_opNorm_one_eq, mul_one]
  rw [hdiag, hoff]

/-- Weak block row diagonal dominance. -/
@[expose]
def IsBlockRowDiagDominant (A : Matrix (α × ι) (α × ι) 𝕜) : Prop :=
  ∀ i : α, IsUnit (prodBlock A i i) ∧ ‖(prodBlock A i i)⁻¹‖ * A.offDiagBlockRowSum i ≤ 1

theorem isBlockRowDiagDominant_def (A : Matrix (α × ι) (α × ι) 𝕜) :
    A.IsBlockRowDiagDominant ↔
      ∀ i : α, IsUnit (prodBlock A i i) ∧ ‖(prodBlock A i i)⁻¹‖ * A.offDiagBlockRowSum i ≤ 1 :=
  Iff.rfl

/-- Strict block row diagonal dominance. -/
@[expose]
def IsStrictlyBlockRowDiagDominant (A : Matrix (α × ι) (α × ι) 𝕜) : Prop :=
  ∀ i : α, A.offDiagBlockRowSum i < ‖(prodBlock A i i)⁻¹‖⁻¹

theorem isStrictlyBlockRowDiagDominant_def (A : Matrix (α × ι) (α × ι) 𝕜) :
    A.IsStrictlyBlockRowDiagDominant ↔
      ∀ i : α, A.offDiagBlockRowSum i < ‖(prodBlock A i i)⁻¹‖⁻¹ := Iff.rfl

/-- Strict block row diagonal dominance is equivalent to positivity of every block row margin. -/
theorem isStrictlyBlockRowDiagDominant_iff_blockRowDomMargin_pos {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsStrictlyBlockRowDiagDominant ↔ ∀ i : α, 0 < A.blockRowDomMargin i := by
  simp [isStrictlyBlockRowDiagDominant_def, blockRowDomMargin_def, sub_pos]

/-- On `[Nonempty ι]`, strict block row dominance holds iff each diagonal block is invertible
with `‖(prodBlock A i i)⁻¹‖ * A.offDiagBlockRowSum i < 1`. -/
theorem isStrictlyBlockRowDiagDominant_iff_norm_inv_mul_lt_one [Nonempty ι]
    {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsStrictlyBlockRowDiagDominant ↔
      ∀ i : α, IsUnit (prodBlock A i i) ∧ ‖(prodBlock A i i)⁻¹‖ * A.offDiagBlockRowSum i < 1 := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨_, hunit, hmul⟩ :=
      (lt_inv_l2_opNorm_inv_iff (prodBlock A i i) (A.offDiagBlockRowSum_nonneg i)).mp (h i)
    exact ⟨hunit, by simpa [mul_comm] using hmul⟩
  · obtain ⟨hunit, hmul⟩ := h i
    exact (lt_inv_l2_opNorm_inv_iff (prodBlock A i i) (A.offDiagBlockRowSum_nonneg i)).mpr
      ⟨‹Nonempty ι›, hunit, by simpa [mul_comm] using hmul⟩

/-- Strict block row dominance implies weak block row dominance. -/
theorem IsStrictlyBlockRowDiagDominant.isBlockRowDiagDominant {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockRowDiagDominant) : A.IsBlockRowDiagDominant := fun i ↦ by
  obtain ⟨_, hunit, hmul⟩ :=
    (lt_inv_l2_opNorm_inv_iff (prodBlock A i i) (A.offDiagBlockRowSum_nonneg i)).mp (hA i)
  exact ⟨hunit, by simpa [mul_comm] using hmul.le⟩

/-- Weak block column diagonal dominance. -/
@[expose]
def IsBlockColDiagDominant (A : Matrix (α × ι) (α × ι) 𝕜) : Prop :=
  ∀ j : α, IsUnit (prodBlock A j j) ∧ ‖(prodBlock A j j)⁻¹‖ * A.offDiagBlockColSum j ≤ 1

theorem isBlockColDiagDominant_def (A : Matrix (α × ι) (α × ι) 𝕜) :
    A.IsBlockColDiagDominant ↔
      ∀ j : α, IsUnit (prodBlock A j j) ∧ ‖(prodBlock A j j)⁻¹‖ * A.offDiagBlockColSum j ≤ 1 :=
  Iff.rfl

/-- Weak block column dominance of `A` is equivalent to weak block row dominance of `Aᵀ`. -/
theorem isBlockColDiagDominant_iff_transpose {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsBlockColDiagDominant ↔ Aᵀ.IsBlockRowDiagDominant := by
  simp [isBlockColDiagDominant_def, isBlockRowDiagDominant_def, Matrix.isUnit_transpose,
    ← transpose_nonsing_inv, l2_opNorm_transpose]

/-- Weak block column dominance of `A` is equivalent to weak block row dominance of `Aᴴ`. -/
theorem isBlockColDiagDominant_iff_conjTranspose {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsBlockColDiagDominant ↔ Aᴴ.IsBlockRowDiagDominant := by
  simp [isBlockColDiagDominant_def, isBlockRowDiagDominant_def, Matrix.isUnit_conjTranspose,
    ← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose]

/-- Strict block column diagonal dominance. -/
@[expose]
def IsStrictlyBlockColDiagDominant (A : Matrix (α × ι) (α × ι) 𝕜) : Prop :=
  ∀ j : α, A.offDiagBlockColSum j < ‖(prodBlock A j j)⁻¹‖⁻¹

theorem isStrictlyBlockColDiagDominant_def (A : Matrix (α × ι) (α × ι) 𝕜) :
    A.IsStrictlyBlockColDiagDominant ↔
      ∀ j : α, A.offDiagBlockColSum j < ‖(prodBlock A j j)⁻¹‖⁻¹ := Iff.rfl

/-- Strict block column dominance holds iff every block column margin is positive. -/
theorem isStrictlyBlockColDiagDominant_iff_blockColDomMargin_pos {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsStrictlyBlockColDiagDominant ↔ ∀ j : α, 0 < A.blockColDomMargin j := by
  simp [isStrictlyBlockColDiagDominant_def, blockColDomMargin_def, sub_pos]

/-- Strict block column dominance of `A` is equivalent to strict block row dominance of `Aᵀ`. -/
theorem isStrictlyBlockColDiagDominant_iff_transpose {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsStrictlyBlockColDiagDominant ↔ Aᵀ.IsStrictlyBlockRowDiagDominant := by
  simp [isStrictlyBlockColDiagDominant_def, isStrictlyBlockRowDiagDominant_def]

/-- Strict block column dominance of `A` is equivalent to strict block row dominance of `Aᴴ`. -/
theorem isStrictlyBlockColDiagDominant_iff_conjTranspose {A : Matrix (α × ι) (α × ι) 𝕜} :
    A.IsStrictlyBlockColDiagDominant ↔ Aᴴ.IsStrictlyBlockRowDiagDominant := by
  simp [isStrictlyBlockColDiagDominant_def, isStrictlyBlockRowDiagDominant_def]

/-- Strict block column dominance implies weak block column dominance. -/
theorem IsStrictlyBlockColDiagDominant.isBlockColDiagDominant {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockColDiagDominant) : A.IsBlockColDiagDominant :=
  isBlockColDiagDominant_iff_transpose.mpr
    (isStrictlyBlockColDiagDominant_iff_transpose.mp hA).isBlockRowDiagDominant

/-- For Hermitian `A`, weak block column dominance coincides with weak block row dominance. -/
theorem IsHermitian.isBlockColDiagDominant_iff {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsHermitian) : A.IsBlockColDiagDominant ↔ A.IsBlockRowDiagDominant := by
  rw [isBlockColDiagDominant_iff_conjTranspose, hA.eq]

/-- For Hermitian `A`, strict block column dominance coincides with strict block row dominance. -/
theorem IsHermitian.isStrictlyBlockColDiagDominant_iff {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsHermitian) :
    A.IsStrictlyBlockColDiagDominant ↔ A.IsStrictlyBlockRowDiagDominant := by
  rw [isStrictlyBlockColDiagDominant_iff_conjTranspose, hA.eq]

end BlockGershgorinDefs

/-! ### 3. Feingold–Varga Block Gershgorin Eigenvalue Localization -/

section FeingoldVarga

variable {α ι 𝕜 : Type*}

private noncomputable def blockSlice (x : α × ι → 𝕜) (i : α) : EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 fun r : ι ↦ x (i, r)

private lemma blockSlice_apply (x : α × ι → 𝕜) (i : α) (r : ι) :
    (blockSlice x i).ofLp r = x (i, r) := rfl

private lemma blockSlice_smul [SMul 𝕜 𝕜] (c : 𝕜) (x : α × ι → 𝕜) (i : α) :
    blockSlice (c • x) i = c • blockSlice x i := by ext r; simp [blockSlice]

variable [RCLike 𝕜]

private lemma blockSlice_mulVec [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Matrix (α × ι) (α × ι) 𝕜) (x : α × ι → 𝕜) (i : α) :
    blockSlice (A *ᵥ x) i = ∑ j : α, (prodBlock A i j).toEuclideanLin (blockSlice x j) := by
  apply WithLp.ofLp_injective 2; ext r
  rw [blockSlice_apply, mulVec, dotProduct, Fintype.sum_prod_type, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toLpLin_apply, mulVec, dotProduct, blockSlice, prodBlock_apply]

private lemma norm_sq_euclideanSpace_prod [Fintype α] [Fintype ι]
    (x : EuclideanSpace 𝕜 (α × ι)) : ‖x‖ ^ 2 = ∑ i : α, ‖blockSlice x.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma exists_max_norm_blockSlice_of_ne_zero [Finite α] [Fintype ι]
    {x : α × ι → 𝕜} (hx : x ≠ 0) :
    ∃ i : α, 0 < ‖blockSlice x i‖ ∧ ∀ j : α, ‖blockSlice x j‖ ≤ ‖blockSlice x i‖ := by
  have := Fintype.ofFinite α
  obtain ⟨⟨i₀, r₀⟩, hr₀⟩ := Function.ne_iff.mp hx
  let : Nonempty α := ⟨i₀⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : α ↦ ‖blockSlice x j‖)
  have hmax : ∀ j : α, ‖blockSlice x j‖ ≤ ‖blockSlice x i‖ := fun j ↦
    hi ▸ Finset.le_sup' (fun k : α ↦ ‖blockSlice x k‖) (Finset.mem_univ j)
  have hpos_i0 : 0 < ‖blockSlice x i₀‖ := by
    by_contra hle
    exact hr₀ (congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp r₀)
      (norm_le_zero_iff.mp (not_lt.mp hle)))
  exact ⟨i, hpos_i0.trans_le (hmax i₀), hmax⟩

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

private lemma blockSlice_diag_eq_sub (A : Matrix (α × ι) (α × ι) 𝕜) (x : α × ι → 𝕜) (i : α) :
    (prodBlock A i i).toEuclideanLin (blockSlice x i) =
      blockSlice (A *ᵥ x) i -
        ∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j) :=
  eq_sub_of_add_eq ((Finset.add_sum_erase Finset.univ
    (fun j ↦ (prodBlock A i j).toEuclideanLin (blockSlice x j)) (Finset.mem_univ i)).trans
    (blockSlice_mulVec A x i).symm)

/-- **Feingold–Varga block Gershgorin theorem (`mulVec` form)**. -/
theorem exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul {A : Matrix (α × ι) (α × ι) 𝕜}
    {x : α × ι → 𝕜} {μ : 𝕜} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : α, μ ∈ A.l2BlockGershgorinSet i := by
  obtain ⟨i, hi_pos, hmax⟩ := exists_max_norm_blockSlice_of_ne_zero hx
  refine ⟨i, ?_⟩; rw [mem_l2BlockGershgorinSet_iff]
  have heq : (prodBlock A i i - μ • (1 : Matrix ι ι 𝕜)).toEuclideanLin (blockSlice x i) =
      -∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j) := by
    have hslice : blockSlice (A *ᵥ x) i = μ • blockSlice x i := by rw [hAx, blockSlice_smul]
    rw [blockSlice_mulVec, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ (prodBlock A i j).toEuclideanLin (blockSlice x j)) (Finset.mem_univ i)] at hslice
    have hsub : (prodBlock A i i).toEuclideanLin (blockSlice x i) - μ • blockSlice x i =
        -∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j) := by
      rw [← hslice]; abel
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin,
      toLpLin_one, LinearMap.id_apply]; exact hsub
  have hle : ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ * ‖blockSlice x i‖ ≤
      A.offDiagBlockRowSum i * ‖blockSlice x i‖ := by
    calc ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜))⁻¹‖⁻¹ * ‖blockSlice x i‖
        ≤ ‖(prodBlock A i i - μ • (1 : Matrix ι ι 𝕜)).toEuclideanLin (blockSlice x i)‖ :=
          inv_l2_opNorm_inv_mul_norm_le _ _
      _ = ‖∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j)‖ := by
          rw [heq, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(prodBlock A i j).toEuclideanLin (blockSlice x j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x i‖ :=
          Finset.sum_le_sum fun j _ ↦ ((prodBlock A i j).norm_toEuclideanLin_le _).trans
            (mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _))
      _ = A.offDiagBlockRowSum i * ‖blockSlice x i‖ := by
          rw [offDiagBlockRowSum_def, Finset.sum_mul]
  exact le_of_mul_le_mul_right hle hi_pos

/-- **Feingold–Varga block Gershgorin theorem (`HasEigenvalue` form)**. -/
theorem exists_mem_l2BlockGershgorinSet_of_hasEigenvalue {A : Matrix (α × ι) (α × ι) 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ∃ i : α, μ ∈ A.l2BlockGershgorinSet i :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Feingold–Varga block Gershgorin theorem (`spectrum` form)**. -/
theorem exists_mem_l2BlockGershgorinSet_of_mem_spectrum {A : Matrix (α × ι) (α × ι) 𝕜} {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 A) : ∃ i : α, μ ∈ A.l2BlockGershgorinSet i := by
  have hnot : ¬ IsUnit (μ • (1 : Matrix (α × ι) (α × ι) 𝕜) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
  have hdet0 : (A - μ • (1 : Matrix (α × ι) (α × ι) 𝕜)).det = 0 := by
    by_contra hne; apply hnot
    rw [show μ • (1 : Matrix (α × ι) (α × ι) 𝕜) - A = -(A - μ • 1) by abel]
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)).neg
  obtain ⟨x, hx_ne, hAx0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  exact exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul
    (by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hAx0; exact hAx0) hx_ne

/-- Column-form Feingold–Varga eigenvalue localization via the transpose matrix `Aᵀ`. -/
theorem exists_mem_l2BlockGershgorinSet_transpose_of_mulVec_eq_smul {A : Matrix (α × ι) (α × ι) 𝕜}
    {x : α × ι → 𝕜} {μ : 𝕜} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ j : α, μ ∈ Aᵀ.l2BlockGershgorinSet j := by
  have hdet0 : (Aᵀ - μ • (1 : Matrix (α × ι) (α × ι) 𝕜)).det = 0 := by
    rw [← det_transpose, transpose_sub, transpose_transpose, transpose_smul, transpose_one]
    exact exists_mulVec_eq_zero_iff.mp
      ⟨x, hx, by rw [sub_mulVec, smul_mulVec, one_mulVec, hAx, sub_self]⟩
  obtain ⟨y, hy_ne, hAy0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  exact exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul
    (by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hAy0; exact hAy0) hy_ne

/-- Conjugate-column Feingold–Varga eigenvalue localization via `Aᴴ`. -/
theorem exists_star_mem_l2BlockGershgorinSet_conjTranspose_of_mulVec_eq_smul
    {A : Matrix (α × ι) (α × ι) 𝕜} {x : α × ι → 𝕜} {μ : 𝕜} (hAx : A *ᵥ x = μ • x)
    (hx : x ≠ 0) : ∃ j : α, star μ ∈ Aᴴ.l2BlockGershgorinSet j := by
  have hdet0 : (Aᴴ - star μ • (1 : Matrix (α × ι) (α × ι) 𝕜)).det = 0 := by
    rw [show Aᴴ - star μ • (1 : Matrix (α × ι) (α × ι) 𝕜) = (A - μ • 1)ᴴ by
      simp [conjTranspose_sub, conjTranspose_smul, conjTranspose_one], det_conjTranspose]
    have h0 : (A - μ • (1 : Matrix (α × ι) (α × ι) 𝕜)).det = 0 :=
      exists_mulVec_eq_zero_iff.mp
        ⟨x, hx, by rw [sub_mulVec, smul_mulVec, one_mulVec, hAx, sub_self]⟩
    simp [h0]
  obtain ⟨y, hy_ne, hAy0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  exact exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul
    (by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hAy0; exact hAy0) hy_ne

/-- Explicit eigenvalue-distance localization when every diagonal block `prodBlock A i i` is
Hermitian. -/
theorem exists_eigenvalue_block_dist_le_of_isHermitian [Nonempty ι]
    {A : Matrix (α × ι) (α × ι) 𝕜} (hdiag : ∀ i : α, (prodBlock A i i).IsHermitian)
    {x : α × ι → 𝕜} {μ : 𝕜} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ (i : α) (k : ι),
      ‖μ - (((hdiag i).eigenvalues k : ℝ) : 𝕜)‖ ≤ A.offDiagBlockRowSum i := by
  obtain ⟨i, hi⟩ := exists_mem_l2BlockGershgorinSet_of_mulVec_eq_smul hAx hx
  exact ⟨i, (mem_l2BlockGershgorinSet_iff_of_isHermitian (hdiag i) μ).mp hi⟩

end FeingoldVarga

/-! ### 4. Block Diagonal Dominance Invertibility and Block Varah Inverse Bounds -/

section BlockVarah

variable {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype ι]

/-- Mixed block `(2, ∞)` norm `sup_i ‖WithLp.toLp 2 (fun r ↦ x (i, r))‖` on `α × ι → 𝕜`. -/
@[expose]
noncomputable def blockL2MaxNorm (x : α × ι → 𝕜) : ℝ :=
  ↑(Finset.univ.sup fun i : α ↦ (⟨‖WithLp.toLp 2 fun r : ι ↦ x (i, r)‖, norm_nonneg _⟩ : ℝ≥0))

theorem blockL2MaxNorm_def (x : α × ι → 𝕜) :
    blockL2MaxNorm x = ↑(Finset.univ.sup fun i : α ↦
      (⟨‖WithLp.toLp 2 fun r : ι ↦ x (i, r)‖, norm_nonneg _⟩ : ℝ≥0)) := rfl

/-- Mixed block `(2, 1)` norm `∑ i : α, ‖WithLp.toLp 2 (fun r ↦ x (i, r))‖` on `α × ι → 𝕜`. -/
@[expose]
noncomputable def blockL2SumNorm (x : α × ι → 𝕜) : ℝ :=
  ∑ i : α, ‖WithLp.toLp 2 fun r : ι ↦ x (i, r)‖

theorem blockL2SumNorm_def (x : α × ι → 𝕜) :
    blockL2SumNorm x = ∑ i : α, ‖WithLp.toLp 2 fun r : ι ↦ x (i, r)‖ := rfl

/-- Nonnegativity of `blockL2MaxNorm`. -/
theorem blockL2MaxNorm_nonneg (x : α × ι → 𝕜) : 0 ≤ blockL2MaxNorm x := by
  rw [blockL2MaxNorm_def]; exact NNReal.coe_nonneg _

/-- Nonnegativity of `blockL2SumNorm`. -/
theorem blockL2SumNorm_nonneg (x : α × ι → 𝕜) : 0 ≤ blockL2SumNorm x := by
  rw [blockL2SumNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem blockL2MaxNorm_zero : blockL2MaxNorm (0 : α × ι → 𝕜) = 0 := by
  refine le_antisymm ?_ (blockL2MaxNorm_nonneg 0)
  rw [blockL2MaxNorm_def]
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le (a := (0 : ℝ≥0)) fun i _ ↦
    NNReal.coe_le_coe.mp <| le_of_eq <| by
      change ‖blockSlice (0 : α × ι → 𝕜) i‖ = 0
      rw [show blockSlice (0 : α × ι → 𝕜) i = 0 from rfl, norm_zero])).trans_eq NNReal.coe_zero

@[simp, grind =] theorem blockL2SumNorm_zero : blockL2SumNorm (0 : α × ι → 𝕜) = 0 := by
  simp [blockL2SumNorm_def, show (WithLp.toLp 2 fun _ : ι ↦ (0 : 𝕜)) = 0 from rfl]

private lemma norm_blockSlice_le_blockL2MaxNorm (x : α × ι → 𝕜) (i : α) :
    ‖blockSlice x i‖ ≤ blockL2MaxNorm x :=
  NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : α ↦ (⟨‖blockSlice x r‖, norm_nonneg _⟩ : ℝ≥0)) (Finset.mem_univ i))

private lemma exists_norm_blockSlice_eq_blockL2MaxNorm [Nonempty α] (x : α × ι → 𝕜) :
    ∃ i : α, ‖blockSlice x i‖ = blockL2MaxNorm x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun r : α ↦ (⟨‖blockSlice x r‖, norm_nonneg _⟩ : ℝ≥0))
  refine ⟨i, ?_⟩
  rw [blockL2MaxNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact congrArg NNReal.toReal hi.symm

private lemma blockL2MaxNorm_le_iff (x : α × ι → 𝕜) {R : ℝ} :
    blockL2MaxNorm x ≤ R ↔ 0 ≤ R ∧ ∀ i : α, ‖blockSlice x i‖ ≤ R := by
  refine ⟨fun h ↦ ⟨(blockL2MaxNorm_nonneg x).trans h,
      fun i ↦ (norm_blockSlice_le_blockL2MaxNorm x i).trans h⟩, fun ⟨hR, hi⟩ ↦ ?_⟩
  rw [blockL2MaxNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le (a := (⟨R, hR⟩ : ℝ≥0)) fun i _ ↦ ?_)
  exact NNReal.coe_le_coe.mp (hi i)

@[simp, grind =] theorem blockL2MaxNorm_smul (c : 𝕜) (x : α × ι → 𝕜) :
    blockL2MaxNorm (c • x) = ‖c‖ * blockL2MaxNorm x := by
  refine le_antisymm ((blockL2MaxNorm_le_iff _).mpr
    ⟨mul_nonneg (norm_nonneg c) (blockL2MaxNorm_nonneg x), fun i ↦ by
      rw [blockSlice_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_blockSlice_le_blockL2MaxNorm x i) (norm_nonneg c)⟩) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← le_div_iff₀' hcpos]
    refine (blockL2MaxNorm_le_iff x).mpr ⟨div_nonneg (blockL2MaxNorm_nonneg _) hcpos.le, fun i ↦ ?_⟩
    rw [le_div_iff₀' hcpos, ← norm_smul, ← blockSlice_smul]
    exact norm_blockSlice_le_blockL2MaxNorm (c • x) i

@[simp, grind =] theorem blockL2SumNorm_smul (c : 𝕜) (x : α × ι → 𝕜) :
    blockL2SumNorm (c • x) = ‖c‖ * blockL2SumNorm x := by
  simp only [blockL2SumNorm_def, show ∀ i : α,
      (WithLp.toLp 2 fun r : ι ↦ (c • x) (i, r)) = c • (WithLp.toLp 2 fun r : ι ↦ x (i, r)) from
      fun _ ↦ rfl, norm_smul, Finset.mul_sum]

@[simp, grind =] theorem blockL2MaxNorm_eq_zero_iff {x : α × ι → 𝕜} :
    blockL2MaxNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun ⟨i, r⟩ ↦ ?_, fun h ↦ by rw [h, blockL2MaxNorm_zero]⟩
  have h0 : blockSlice x i = 0 := norm_eq_zero.mp
    (le_antisymm ((norm_blockSlice_le_blockL2MaxNorm x i).trans_eq h) (norm_nonneg _))
  exact congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp r) h0

@[simp, grind =] theorem blockL2SumNorm_eq_zero_iff {x : α × ι → 𝕜} :
    blockL2SumNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun ⟨i, r⟩ ↦ ?_, fun h ↦ by rw [h, blockL2SumNorm_zero]⟩
  rw [blockL2SumNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at h
  have h0 : WithLp.toLp 2 (fun s : ι ↦ x (i, s)) = 0 := norm_eq_zero.mp (h i (Finset.mem_univ i))
  exact congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v.ofLp r) h0

/-- The mixed `(2, ∞)` block norm is bounded above by the Euclidean `ℓ₂` norm. -/
theorem blockL2MaxNorm_le_norm_toLp (x : α × ι → 𝕜) :
    blockL2MaxNorm x ≤ ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 (α × ι))‖ := by
  refine (blockL2MaxNorm_le_iff x).mpr ⟨norm_nonneg _, fun i ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_euclideanSpace_prod]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖blockSlice x j‖)) (Finset.mem_univ i)

/-- The Euclidean `ℓ₂` norm is bounded by `√(card α) * blockL2MaxNorm x`. -/
theorem norm_toLp_le_sqrt_card_mul_blockL2MaxNorm (x : α × ι → 𝕜) :
    ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 (α × ι))‖ ≤
      Real.sqrt (Fintype.card α) * blockL2MaxNorm x := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (blockL2MaxNorm_nonneg _))).mp ?_
  rw [norm_sq_euclideanSpace_prod, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : α, ‖blockSlice x i‖ ^ 2
      ≤ ∑ _ : α, blockL2MaxNorm x ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_blockSlice_le_blockL2MaxNorm x i) 2
    _ = (Fintype.card α : ℝ) * blockL2MaxNorm x ^ 2 := by simp

variable [DecidableEq α] [DecidableEq ι]

/-- **Block-`ℓ∞` Varah lower bound**. -/
theorem mul_blockL2MaxNorm_le_blockL2MaxNorm_mulVec {A : Matrix (α × ι) (α × ι) 𝕜} {δ : ℝ}
    (hA : ∀ i : α, δ ≤ A.blockRowDomMargin i) (x : α × ι → 𝕜) :
    δ * blockL2MaxNorm x ≤ blockL2MaxNorm (A *ᵥ x) := by
  rcases isEmpty_or_nonempty α with _ | _
  · rw [Subsingleton.elim x 0, Subsingleton.elim (A *ᵥ 0) 0, blockL2MaxNorm_zero, mul_zero]
  · obtain ⟨i, hi⟩ := exists_norm_blockSlice_eq_blockL2MaxNorm x
    have hdiag : ‖(prodBlock A i i)⁻¹‖⁻¹ * blockL2MaxNorm x ≤
        blockL2MaxNorm (A *ᵥ x) + A.offDiagBlockRowSum i * blockL2MaxNorm x := by
      calc ‖(prodBlock A i i)⁻¹‖⁻¹ * blockL2MaxNorm x
          = ‖(prodBlock A i i)⁻¹‖⁻¹ * ‖blockSlice x i‖ := by rw [hi]
        _ ≤ ‖(prodBlock A i i).toEuclideanLin (blockSlice x i)‖ :=
            inv_l2_opNorm_inv_mul_norm_le _ _
        _ = ‖blockSlice (A *ᵥ x) i -
              ∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j)‖ := by
            rw [blockSlice_diag_eq_sub]
        _ ≤ ‖blockSlice (A *ᵥ x) i‖ +
              ‖∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j)‖ :=
            norm_sub_le _ _
        _ ≤ blockL2MaxNorm (A *ᵥ x) +
              ∑ j ∈ Finset.univ.erase i, ‖(prodBlock A i j).toEuclideanLin (blockSlice x j)‖ :=
            add_le_add (norm_blockSlice_le_blockL2MaxNorm (A *ᵥ x) i) (norm_sum_le _ _)
        _ ≤ blockL2MaxNorm (A *ᵥ x) +
              ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * blockL2MaxNorm x :=
            add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
              ((prodBlock A i j).norm_toEuclideanLin_le (blockSlice x j)).trans
                (mul_le_mul_of_nonneg_left (norm_blockSlice_le_blockL2MaxNorm x j)
                  (norm_nonneg _)))
        _ = blockL2MaxNorm (A *ᵥ x) + A.offDiagBlockRowSum i * blockL2MaxNorm x := by
            rw [offDiagBlockRowSum_def, Finset.sum_mul]
    have hmargin : A.blockRowDomMargin i * blockL2MaxNorm x ≤ blockL2MaxNorm (A *ᵥ x) := by
      rw [blockRowDomMargin_def, sub_mul]; linarith
    exact (mul_le_mul_of_nonneg_right (hA i) (blockL2MaxNorm_nonneg x)).trans hmargin

private lemma inv_l2_opNorm_inv_mul_blockSlice_le (A : Matrix (α × ι) (α × ι) 𝕜)
    (x : α × ι → 𝕜) (i : α) :
    ‖(prodBlock A i i)⁻¹‖⁻¹ * ‖blockSlice x i‖ ≤
      ‖blockSlice (A *ᵥ x) i‖ +
        ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x j‖ := by
  calc ‖(prodBlock A i i)⁻¹‖⁻¹ * ‖blockSlice x i‖
      ≤ ‖(prodBlock A i i).toEuclideanLin (blockSlice x i)‖ :=
        inv_l2_opNorm_inv_mul_norm_le _ _
    _ = ‖blockSlice (A *ᵥ x) i -
          ∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j)‖ := by
        rw [blockSlice_diag_eq_sub]
    _ ≤ ‖blockSlice (A *ᵥ x) i‖ +
          ‖∑ j ∈ Finset.univ.erase i, (prodBlock A i j).toEuclideanLin (blockSlice x j)‖ :=
        norm_sub_le _ _
    _ ≤ ‖blockSlice (A *ᵥ x) i‖ +
          ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x j‖ :=
        add_le_add le_rfl ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (prodBlock A i j).norm_toEuclideanLin_le _))

/-- **Block-`ℓ₁` Varah lower bound**. -/
theorem mul_blockL2SumNorm_le_blockL2SumNorm_mulVec {A : Matrix (α × ι) (α × ι) 𝕜} {δ : ℝ}
    (hA : ∀ j : α, δ ≤ A.blockColDomMargin j) (x : α × ι → 𝕜) :
    δ * blockL2SumNorm x ≤ blockL2SumNorm (A *ᵥ x) := by
  have hsum : ∑ i : α, ‖(prodBlock A i i)⁻¹‖⁻¹ * ‖blockSlice x i‖ ≤
      (∑ i : α, ‖blockSlice (A *ᵥ x) i‖) +
        ∑ i : α, ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x j‖ :=
    (Finset.sum_le_sum fun i _ ↦ inv_l2_opNorm_inv_mul_blockSlice_le A x i).trans_eq
      (Finset.sum_add_distrib ..)
  have hswap : (∑ i : α, ∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x j‖) =
      ∑ j : α, A.offDiagBlockColSum j * ‖blockSlice x j‖ := by
    have hite : ∀ i : α, (∑ j ∈ Finset.univ.erase i, ‖prodBlock A i j‖ * ‖blockSlice x j‖) =
        ∑ j : α, if j = i then 0 else ‖prodBlock A i j‖ * ‖blockSlice x j‖ := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ if j = i then (0 : ℝ) else ‖prodBlock A i j‖ * ‖blockSlice x j‖)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    simp_rw [hite]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [offDiagBlockColSum_def, Finset.sum_mul, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ if j = i then (0 : ℝ) else ‖prodBlock A i j‖ * ‖blockSlice x j‖)
      (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]
  rw [hswap] at hsum
  have hmargin : ∑ j : α, A.blockColDomMargin j * ‖blockSlice x j‖ ≤ blockL2SumNorm (A *ᵥ x) := by
    simp_rw [blockColDomMargin_def, sub_mul, Finset.sum_sub_distrib]
    exact sub_le_iff_le_add.mpr (by simpa [blockL2SumNorm_def, blockSlice] using hsum)
  calc δ * blockL2SumNorm x = ∑ j : α, δ * ‖blockSlice x j‖ := by
        rw [blockL2SumNorm_def, Finset.mul_sum]; rfl
    _ ≤ ∑ j : α, A.blockColDomMargin j * ‖blockSlice x j‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _)
    _ ≤ blockL2SumNorm (A *ᵥ x) := hmargin

/-- Uniform positive block row dominance margin implies invertibility. -/
theorem isUnit_of_pos_le_blockRowDomMargin {A : Matrix (α × ι) (α × ι) 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i : α, δ ≤ A.blockRowDomMargin i) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]; intro u w huw
  have hle := mul_blockL2MaxNorm_le_blockL2MaxNorm_mulVec hA (u - w)
  rw [show A *ᵥ (u - w) = 0 by simp [mulVec_sub, huw], blockL2MaxNorm_zero] at hle
  exact sub_eq_zero.mp (blockL2MaxNorm_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hδ) (blockL2MaxNorm_nonneg _)))

/-- Strictly block row diagonally dominant matrices are invertible. -/
theorem IsStrictlyBlockRowDiagDominant.isUnit {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockRowDiagDominant) : IsUnit A := by
  rcases isEmpty_or_nonempty α with _ | _
  · rw [← mulVec_injective_iff_isUnit]; exact fun u w _ ↦ Subsingleton.elim u w
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty A.blockRowDomMargin
    exact isUnit_of_pos_le_blockRowDomMargin
      (isStrictlyBlockRowDiagDominant_iff_blockRowDomMargin_pos.mp hA i₀)
      fun i ↦ hi₀ ▸ Finset.inf'_le A.blockRowDomMargin (Finset.mem_univ i)

/-- Determinant of a strictly block row diagonally dominant matrix is nonzero. -/
theorem IsStrictlyBlockRowDiagDominant.det_ne_zero {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockRowDiagDominant) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA.isUnit)

/-- Strictly block column diagonally dominant matrices are invertible. -/
theorem IsStrictlyBlockColDiagDominant.isUnit {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockColDiagDominant) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, ← det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact (isStrictlyBlockColDiagDominant_iff_transpose.mp hA).isUnit

/-- Determinant of a strictly block column diagonally dominant matrix is nonzero. -/
theorem IsStrictlyBlockColDiagDominant.det_ne_zero {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsStrictlyBlockColDiagDominant) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA.isUnit)

/-- Block-`ℓ∞` inverse operator bound under uniform positive block row dominance margin. -/
theorem blockL2MaxNorm_inv_mulVec_le_of_pos_le_blockRowDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    {δ : ℝ} (hδ : 0 < δ) (hA : ∀ i : α, δ ≤ A.blockRowDomMargin i) (y : α × ι → 𝕜) :
    blockL2MaxNorm (A⁻¹ *ᵥ y) ≤ δ⁻¹ * blockL2MaxNorm y := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (isUnit_of_pos_le_blockRowDomMargin hδ hA)
  have hlow := mul_blockL2MaxNorm_le_blockL2MaxNorm_mulVec hA (A⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec] at hlow
  exact (le_inv_mul_iff₀ hδ).mpr (by simpa [mul_comm] using hlow)

/-- Euclidean operator-norm bound `‖A⁻¹‖ ≤ √(card α) / δ` from row-only block Varah margin `δ`. -/
theorem l2_opNorm_inv_le_sqrt_card_div_of_pos_le_blockRowDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    {δ : ℝ} (hδ : 0 < δ) (hA : ∀ i : α, δ ≤ A.blockRowDomMargin i) :
    ‖A⁻¹‖ ≤ Real.sqrt (Fintype.card α) * δ⁻¹ := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le
    (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hδ.le)) fun y ↦ ?_
  calc ‖A⁻¹.toEuclideanLin y‖
      = ‖(WithLp.toLp 2 (A⁻¹ *ᵥ y.ofLp) : EuclideanSpace 𝕜 (α × ι))‖ := rfl
    _ ≤ Real.sqrt (Fintype.card α) * blockL2MaxNorm (A⁻¹ *ᵥ y.ofLp) :=
        norm_toLp_le_sqrt_card_mul_blockL2MaxNorm _
    _ ≤ Real.sqrt (Fintype.card α) * (δ⁻¹ * blockL2MaxNorm y.ofLp) :=
        mul_le_mul_of_nonneg_left
          (blockL2MaxNorm_inv_mulVec_le_of_pos_le_blockRowDomMargin hδ hA y.ofLp)
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card α) * (δ⁻¹ * ‖y‖) := by gcongr; exact blockL2MaxNorm_le_norm_toLp _
    _ = (Real.sqrt (Fintype.card α) * δ⁻¹) * ‖y‖ := by ring

/-- Block-`ℓ₁` inverse operator bound under uniform positive block column dominance margin. -/
theorem blockL2SumNorm_inv_mulVec_le_of_pos_le_blockColDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    {δ : ℝ} (hδ : 0 < δ) (hA : ∀ j : α, δ ≤ A.blockColDomMargin j) (y : α × ι → 𝕜) :
    blockL2SumNorm (A⁻¹ *ᵥ y) ≤ δ⁻¹ * blockL2SumNorm y := by
  have hunitT : IsUnit Aᵀ := isUnit_of_pos_le_blockRowDomMargin hδ fun j ↦ by
    simpa only [← blockColDomMargin_eq_blockRowDomMargin_transpose] using hA j
  have hdet : IsUnit A.det := by rw [← det_transpose]; exact Aᵀ.isUnit_iff_isUnit_det.mp hunitT
  have hlow := mul_blockL2SumNorm_le_blockL2SumNorm_mulVec hA (A⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec] at hlow
  exact (le_inv_mul_iff₀ hδ).mpr (by simpa [mul_comm] using hlow)

/-- **Mixed-norm block Schur/Riesz–Thorin `ℓ₂` bound**: `‖M‖ ≤ Real.sqrt (Cinf * C1)`. -/
theorem l2_opNorm_le_sqrt_of_blockL2Max_blockL2Sum (M : Matrix (α × ι) (α × ι) 𝕜)
    {Cinf C1 : ℝ} (_ : 0 ≤ Cinf) (hC1 : 0 ≤ C1)
    (hmax : ∀ x : α × ι → 𝕜, blockL2MaxNorm (M *ᵥ x) ≤ Cinf * blockL2MaxNorm x)
    (hsum : ∀ x : α × ι → 𝕜, blockL2SumNorm (M *ᵥ x) ≤ C1 * blockL2SumNorm x) :
    ‖M‖ ≤ Real.sqrt (Cinf * C1) := by
  by_cases hE : IsEmpty (α × ι)
  · have : IsEmpty (α × ι) := hE; rw [Subsingleton.elim M 0, norm_zero]; exact Real.sqrt_nonneg _
  · rw [not_isEmpty_iff] at hE; let : Nonempty (α × ι) := hE
    have hconj_max : ∀ z : α × ι → 𝕜, blockL2MaxNorm (Mᴴ *ᵥ z) ≤ C1 * blockL2MaxNorm z := by
      intro z
      refine (blockL2MaxNorm_le_iff _).mpr ⟨mul_nonneg hC1 (blockL2MaxNorm_nonneg z), fun j ↦ ?_⟩
      let u : EuclideanSpace 𝕜 ι := blockSlice (Mᴴ *ᵥ z) j
      let ej : EuclideanSpace 𝕜 (α × ι) :=
        WithLp.toLp 2 fun p : α × ι ↦ if h : p.1 = j then u.ofLp p.2 else 0
      have hej_slice : ∀ k : α, blockSlice ej.ofLp k = if k = j then u else 0 := fun k ↦ by
        ext r; by_cases hk : k = j <;> simp [ej, blockSlice, hk]
      have hsum_ej : blockL2SumNorm ej.ofLp = ‖u‖ := by
        rw [blockL2SumNorm_def, Finset.sum_eq_single j]
        · change ‖blockSlice ej.ofLp j‖ = ‖u‖; simp [hej_slice j]
        · intro k _ hk; change ‖blockSlice ej.ofLp k‖ = 0; simp [hej_slice k, hk]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hinner_eq : ((‖u‖ ^ 2 : ℝ) : 𝕜) =
          ⟪M.toEuclideanLin ej, (WithLp.toLp 2 z : EuclideanSpace 𝕜 (α × ι))⟫_𝕜 := by
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
        have hdot : ⟪ej, Mᴴ.toEuclideanLin (WithLp.toLp 2 z)⟫_𝕜 =
            ∑ k : α, ⟪blockSlice ej.ofLp k, blockSlice (Mᴴ *ᵥ z) k⟫_𝕜 := by
          simp only [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product]; rfl
        rw [hdot, Finset.sum_eq_single j]
        · simp only [hej_slice j, ↓reduceIte]; push_cast
          exact (inner_self_eq_norm_sq_to_K u).symm
        · intro k _ hk; simp [hej_slice k, hk]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hre : ‖u‖ ^ 2 ≤ C1 * blockL2MaxNorm z * ‖u‖ := by
        have hnorm_inner : ‖u‖ ^ 2 =
            ‖⟪M.toEuclideanLin ej, (WithLp.toLp 2 z : EuclideanSpace 𝕜 (α × ι))⟫_𝕜‖ := by
          rw [← hinner_eq, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
        have hcs : ⟪M.toEuclideanLin ej, (WithLp.toLp 2 z : EuclideanSpace 𝕜 (α × ι))⟫_𝕜 =
            ∑ i : α, ⟪blockSlice (M *ᵥ ej.ofLp) i, blockSlice z i⟫_𝕜 := by
          simp only [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product]; rfl
        rw [hnorm_inner, hcs]
        calc ‖∑ i : α, ⟪blockSlice (M *ᵥ ej.ofLp) i, blockSlice z i⟫_𝕜‖
            ≤ ∑ i : α, ‖⟪blockSlice (M *ᵥ ej.ofLp) i, blockSlice z i⟫_𝕜‖ := norm_sum_le _ _
          _ ≤ ∑ i : α, ‖blockSlice (M *ᵥ ej.ofLp) i‖ * blockL2MaxNorm z :=
              Finset.sum_le_sum fun i _ ↦ (norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_blockSlice_le_blockL2MaxNorm z i) (norm_nonneg _))
          _ = blockL2SumNorm (M *ᵥ ej.ofLp) * blockL2MaxNorm z := by
              rw [blockL2SumNorm_def, Finset.sum_mul]; rfl
          _ ≤ (C1 * blockL2SumNorm ej.ofLp) * blockL2MaxNorm z :=
              mul_le_mul_of_nonneg_right (hsum ej.ofLp) (blockL2MaxNorm_nonneg z)
          _ = C1 * blockL2MaxNorm z * ‖u‖ := by rw [hsum_ej]; ring
      by_cases hu0 : ‖u‖ = 0
      · change ‖u‖ ≤ C1 * blockL2MaxNorm z
        rw [hu0]; exact mul_nonneg hC1 (blockL2MaxNorm_nonneg z)
      · exact le_of_mul_le_mul_right (by linarith : ‖u‖ * ‖u‖ ≤ (C1 * blockL2MaxNorm z) * ‖u‖)
          (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))
    obtain ⟨v, hv_norm, hv_eig, -⟩ := exists_unit_eigenvector_conjTranspose_mul_self M
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      rw [show v = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hv_norm; norm_num at hv_norm
    have hv_max_pos : 0 < blockL2MaxNorm v.ofLp :=
      lt_of_le_of_ne (blockL2MaxNorm_nonneg v.ofLp)
        (Ne.symm (mt blockL2MaxNorm_eq_zero_iff.mp hv_ne))
    have hmul_eq : (Mᴴ * M) *ᵥ v.ofLp = ((‖M‖ ^ 2 : ℝ) : 𝕜) • v.ofLp := by
      simpa only [ofLp_toEuclideanCLM, toLpLin_apply, WithLp.ofLp_smul] using
        congrArg WithLp.ofLp hv_eig
    have hsq : ‖M‖ ^ 2 * blockL2MaxNorm v.ofLp ≤ Cinf * C1 * blockL2MaxNorm v.ofLp := by
      calc ‖M‖ ^ 2 * blockL2MaxNorm v.ofLp
          = ‖((‖M‖ ^ 2 : ℝ) : 𝕜)‖ * blockL2MaxNorm v.ofLp := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
        _ = blockL2MaxNorm (((‖M‖ ^ 2 : ℝ) : 𝕜) • v.ofLp) := (blockL2MaxNorm_smul _ _).symm
        _ = blockL2MaxNorm (Mᴴ *ᵥ (M *ᵥ v.ofLp)) := by rw [← hmul_eq, mulVec_mulVec]
        _ ≤ C1 * blockL2MaxNorm (M *ᵥ v.ofLp) := hconj_max (M *ᵥ v.ofLp)
        _ ≤ C1 * (Cinf * blockL2MaxNorm v.ofLp) := mul_le_mul_of_nonneg_left (hmax v.ofLp) hC1
        _ = Cinf * C1 * blockL2MaxNorm v.ofLp := by ring
    exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right hsq hv_max_pos)

/-- **Two-sided block Varah bound**: `‖A⁻¹‖ ≤ (Real.sqrt (δR * δC))⁻¹`. -/
theorem l2_opNorm_inv_le_inv_sqrt_of_pos_le_blockDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    {δR δC : ℝ} (hδR : 0 < δR) (hδC : 0 < δC) (hrow : ∀ i : α, δR ≤ A.blockRowDomMargin i)
    (hcol : ∀ j : α, δC ≤ A.blockColDomMargin j) : ‖A⁻¹‖ ≤ (Real.sqrt (δR * δC))⁻¹ := by
  refine (l2_opNorm_le_sqrt_of_blockL2Max_blockL2Sum A⁻¹ (inv_nonneg.mpr hδR.le)
    (inv_nonneg.mpr hδC.le) (blockL2MaxNorm_inv_mulVec_le_of_pos_le_blockRowDomMargin hδR hrow)
    (blockL2SumNorm_inv_mulVec_le_of_pos_le_blockColDomMargin hδC hcol)).trans_eq ?_
  rw [← Real.sqrt_inv (δR * δC), mul_inv]

/-- **Symmetric two-sided block Varah bound**: `‖A⁻¹‖ ≤ δ⁻¹`. -/
theorem l2_opNorm_inv_le_of_pos_le_blockDomMargin {A : Matrix (α × ι) (α × ι) 𝕜} {δ : ℝ}
    (hδ : 0 < δ) (hrow : ∀ i : α, δ ≤ A.blockRowDomMargin i)
    (hcol : ∀ j : α, δ ≤ A.blockColDomMargin j) : ‖A⁻¹‖ ≤ δ⁻¹ :=
  (l2_opNorm_inv_le_inv_sqrt_of_pos_le_blockDomMargin hδ hδ hrow hcol).trans_eq
    (by rw [Real.sqrt_mul_self hδ.le])

/-- For Hermitian `A`, uniform positive block row dominance margin `δ` implies `‖A⁻¹‖ ≤ δ⁻¹`. -/
theorem IsHermitian.l2_opNorm_inv_le_of_pos_le_blockRowDomMargin {A : Matrix (α × ι) (α × ι) 𝕜}
    (hA : A.IsHermitian) {δ : ℝ} (hδ : 0 < δ) (hrow : ∀ i : α, δ ≤ A.blockRowDomMargin i) :
    ‖A⁻¹‖ ≤ δ⁻¹ :=
  l2_opNorm_inv_le_of_pos_le_blockDomMargin hδ hrow fun j ↦
    (hA.blockColDomMargin_eq_blockRowDomMargin j).symm ▸ hrow j

end BlockVarah

end Matrix
