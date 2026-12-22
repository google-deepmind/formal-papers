/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Spectral Partition Matrix Foundations

Foundational matrix-analytic identities for spectral graph partitioning and outer-product barrier
methods: real scalar homogeneity of `Matrix.hermitianPseudoInverse` and scale invariance of
`Matrix.hermitianRangeProj`, range and kernel characterizations under the Loewner order,
same-range Loewner antitonicity of the Hermitian Moore–Penrose pseudoinverse via Albert's
generalized Schur complement, sums of rank-one Hermitian outer products (`Matrix.sumVecMulVec` and
`Matrix.finsetSumVecMulVec`), leverage-score bounds in `[0, 1]` and rank-trace leverage sum
identities, and edge-subset restrictions (`ElectricalNetwork.ResistorNetwork.restrictEdges`) of
finite resistor networks.

## Main declarations

* `Matrix.hermitianPseudoInverse_smul`, `Matrix.hermitianRangeProj_smul_of_ne_zero`: real scalar
  homogeneity `(c • A)⁺ = c⁻¹ • A⁺` and nonzero scale invariance `(c • A).hermitianRangeProj =
  A.hermitianRangeProj`.
* `Matrix.IsHermitian.hermitianRangeProj_eq_iff_range_eq`,
  `Matrix.IsHermitian.range_toEuclideanLin_eq_iff_ker_eq`,
  `Matrix.IsHermitian.hermitianRangeProj_eq_iff_ker_eq`,
  `Matrix.PosDef.hermitianRangeProj_eq_one`, `Matrix.PosDef.range_toEuclideanLin_eq_top`,
  `Matrix.PosSemidef.ker_toEuclideanLin_le_of_le`,
  `Matrix.PosSemidef.range_toEuclideanLin_le_of_le`,
  `Matrix.PosSemidef.of_le_smul`, `Matrix.PosSemidef.ker_toEuclideanLin_le_of_le_smul`,
  `Matrix.PosSemidef.range_toEuclideanLin_le_of_le_smul`,
  `Matrix.PosSemidef.range_toEuclideanLin_eq_of_smul_le_of_le`,
  `Matrix.range_toEuclideanLin_eq_of_smul_le_of_le`,
  `Matrix.ker_toEuclideanLin_eq_of_smul_le_of_le`,
  `Matrix.hermitianRangeProj_eq_of_smul_le_of_le`,
  `Matrix.PosSemidef.hermitianPseudoInverse_le_of_range_eq`,
  `Matrix.PosSemidef.hermitianPseudoInverse_le_of_ker_eq`,
  `Matrix.PosSemidef.hermitianPseudoInverse_bounds_of_smul_le_of_le`,
  `Matrix.hermitianPseudoInverse_bounds_of_smul_le_of_le`: range/kernel equivalence
  for Hermitian matrices, one-sided and two-sided Loewner sandwich range/kernel invariance, and
  same-range Loewner antitonicity `A ≤ B → B⁺ ≤ A⁺` with general Hermitian two-sided bounds.
* `Matrix.sumVecMulVec`, `Matrix.finsetSumVecMulVec`, `Matrix.posSemidef_sumVecMulVec`,
  `Matrix.posSemidef_finsetSumVecMulVec`, `Matrix.finsetSumVecMulVec_mono`,
  `Matrix.finsetSumVecMulVec_le_sumVecMulVec`, `Matrix.vecMulVec_le_finsetSumVecMulVec`,
  `Matrix.vecMulVec_le_sumVecMulVec`, `Matrix.dotProduct_vecMulVec_mulVec`,
  `Matrix.dotProduct_finsetSumVecMulVec_mulVec`, `Matrix.dotProduct_sumVecMulVec_mulVec`,
  `Matrix.inner_toEuclideanLin_sumVecMulVec`, `Matrix.inner_toEuclideanLin_finsetSumVecMulVec`:
  sums of rank-one outer products, Loewner monotonicity, and quadratic-form expansions.
* `Matrix.posSemidef_of_vecMulVec_le`, `Matrix.mem_range_toEuclideanLin_of_vecMulVec_le`,
  `Matrix.hermitianRangeProj_mulVec_of_vecMulVec_le`,
  `Matrix.range_toEuclideanLin_finsetSumVecMulVec_eq_span`,
  `Matrix.range_toEuclideanLin_sumVecMulVec_eq_span`,
  `Matrix.im_star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero`,
  `Matrix.ofReal_re_star_dotProduct_hermitianPseudoInverse_mulVec`,
  `Matrix.re_star_dotProduct_hermitianPseudoInverse_mulVec_nonneg`,
  `Matrix.re_star_dotProduct_hermitianPseudoInverse_mulVec_le_one`,
  `Matrix.star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero_iff`,
  `Matrix.star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_zero_iff`,
  `Matrix.star_dotProduct_hermitianPseudoInverse_sumVecMulVec_eq_zero_iff`,
  `Matrix.dotProduct_hermitianPseudoInverse_mulVec_nonneg_of_vecMulVec_le`,
  `Matrix.dotProduct_hermitianPseudoInverse_mulVec_le_one_of_vecMulVec_le`,
  `Matrix.dotProduct_hermitianPseudoInverse_sumVecMulVec_eq_zero_iff`,
  `Matrix.inner_toEuclideanLin_hermitianPseudoInverse_nonneg_of_vecMulVec_le`,
  `Matrix.inner_toEuclideanLin_hermitianPseudoInverse_le_one_of_vecMulVec_le`,
  `Matrix.trace_hermitianRangeProj_eq_rank`,
  `Matrix.sum_star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank`,
  `Matrix.sum_star_dotProduct_hermitianPseudoInverse_eq_rank`,
  `Matrix.sum_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank`,
  `Matrix.sum_dotProduct_hermitianPseudoInverse_eq_rank`: span characterization, range inclusion,
  reality and `[0, 1]` leverage bounds from `u uᴴ ≤ A`, zero-leverage characterization,
  trace-equals-rank for `Matrix.hermitianRangeProj`, and general `[RCLike 𝕜]` leverage sum.
* `ElectricalNetwork.ResistorNetwork.restrictEdges`,
  `ElectricalNetwork.ResistorNetwork.restrictEdges_le_conductance`,
  `ElectricalNetwork.ResistorNetwork.restrictEdges_mono`,
  `ElectricalNetwork.ResistorNetwork.restrictEdges_restrictEdges`,
  `ElectricalNetwork.ResistorNetwork.restrictEdges_supportGraph_edgeFinset`,
  `ElectricalNetwork.ResistorNetwork.restrictEdges_add_of_disjoint`,
  `ElectricalNetwork.ResistorNetwork.laplacianMatrix_restrictEdges`,
  `ElectricalNetwork.ResistorNetwork.laplacianMatrix_restrictEdges_mono`,
  `ElectricalNetwork.ResistorNetwork.laplacianMatrix_restrictEdges_le`,
  `ElectricalNetwork.ResistorNetwork.laplacianMatrix_eq_sum_supportGraph_edgeFinset`: restriction of
  resistor networks to edge subsets `E : Finset (Sym2 V)` and rank-one Laplacian decompositions.

## References

* Phevos Paschalidis, Ashley Zhuang, *Linear-Sized Spectral Sparsifiers and the Kadison-Singer
  Problem*, arXiv:2308.12483 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Real Scalar Scaling for Pseudoinverse and Range Projector -/

section Scaling

private lemma isHermitian_real_smul {𝕜 ι : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Real scalar homogeneity of the Hermitian Moore–Penrose pseudoinverse:
`(c • A).hermitianPseudoInverse = c⁻¹ • A.hermitianPseudoInverse` for every `c : ℝ` (including
`c = 0` and non-Hermitian `A`). -/
@[simp]
theorem hermitianPseudoInverse_smul (c : ℝ) (A : Matrix ι ι 𝕜) :
    (c • A).hermitianPseudoInverse = c⁻¹ • A.hermitianPseudoInverse := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hA : A.IsHermitian
    · symm
      refine eq_hermitianPseudoInverse_of_penrose (isHermitian_real_smul hA c) ?_ ?_ ?_ ?_
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ hc, one_smul, mul_hermitianPseudoInverse_mul hA]
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hc, one_smul, hermitianPseudoInverse_mul_self_mul A]
      · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact isHermitian_mul_hermitianPseudoInverse A
      · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
        exact isHermitian_hermitianPseudoInverse_mul A
    · have hcA : ¬ (c • A).IsHermitian := fun h ↦
        hA (by simpa [smul_smul, inv_mul_cancel₀ hc] using isHermitian_real_smul h c⁻¹)
      rw [hermitianPseudoInverse_of_not_isHermitian hcA,
        hermitianPseudoInverse_of_not_isHermitian hA, smul_zero]

/-- Nonzero real scalar invariance of the Hermitian orthogonal range projector:
`(c • A).hermitianRangeProj = A.hermitianRangeProj` for `c ≠ 0`. -/
theorem hermitianRangeProj_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix ι ι 𝕜) :
    (c • A).hermitianRangeProj = A.hermitianRangeProj := by
  rw [hermitianRangeProj_def, hermitianRangeProj_def, hermitianPseudoInverse_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Scaling

/-! ### 2. Range/Kernel Equalities and Same-Range Loewner Antitonicity -/

section LoewnerAntitone

/-- If `0 ≤ B ≤ C • A` with `0 < C` and `B` is positive semidefinite, then `A` is positive
semidefinite. -/
theorem PosSemidef.of_le_smul {𝕜 ι : Type*} [RCLike 𝕜] {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) {C : ℝ} (hC : 0 < C) (hle : B ≤ C • A) : A.PosSemidef := by
  have hCA : (C • A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hB.nonneg.trans hle)
  simpa [smul_smul, inv_mul_cancel₀ hC.ne'] using hCA.smul (inv_nonneg.mpr hC.le)

private lemma posSemidef_of_smul_le_of_le_smul {𝕜 ι : Type*} [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} {c C : ℝ} (hc : 0 ≤ c) (hlt : c < C)
    (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    A.PosSemidef ∧ B.PosSemidef := by
  have hdiff : (0 : Matrix ι ι 𝕜) ≤ (C - c) • A := by
    have hle : c • A ≤ C • A := hlo.trans hhi
    rwa [← sub_nonneg, ← sub_smul] at hle
  have hpos : 0 < C - c := sub_pos.mpr hlt
  have hCA : ((C - c) • A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hdiff
  have hA : A.PosSemidef := by
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using hCA.smul (inv_nonneg.mpr hpos.le)
  exact ⟨hA, Matrix.nonneg_iff_posSemidef.mp ((hA.smul hc).nonneg.trans hlo)⟩

private lemma posSemidef_neg_of_smul_le_of_le_smul {𝕜 ι : Type*} [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} {c C : ℝ} (hC : 0 ≤ C) (hgt : C < c)
    (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    (-A).PosSemidef ∧ (-B).PosSemidef := by
  have hlo' : C • (-A) ≤ -B := by simpa only [smul_neg] using neg_le_neg hhi
  have hhi' : -B ≤ c • (-A) := by simpa only [smul_neg] using neg_le_neg hlo
  exact posSemidef_of_smul_le_of_le_smul hC hgt hlo' hhi'

private lemma isHermitian_of_smul_le_of_le_of_ne {𝕜 ι : Type*} [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hne : c ≠ C)
    (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    A.IsHermitian ∧ B.IsHermitian := by
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨hA, hB⟩ := posSemidef_of_smul_le_of_le_smul hc hlt hlo hhi
    exact ⟨hA.isHermitian, hB.isHermitian⟩
  · obtain ⟨hA, hB⟩ := posSemidef_neg_of_smul_le_of_le_smul hC hgt hlo hhi
    exact ⟨neg_neg A ▸ hA.isHermitian.neg, neg_neg B ▸ hB.isHermitian.neg⟩

private lemma toEuclideanLin_real_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι 𝕜) :
    (c • A).toEuclideanLin = (c : 𝕜) • A.toEuclideanLin := by
  ext x i
  simp [toEuclideanLin, toLpLin_apply, Matrix.smul_mulVec]

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Two Hermitian matrices have the same orthogonal range projector if and only if their induced
Euclidean linear maps have the same range. -/
theorem IsHermitian.hermitianRangeProj_eq_iff_range_eq {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.hermitianRangeProj = B.hermitianRangeProj ↔
      LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin := by
  refine ⟨fun h ↦ Submodule.ext fun x ↦ ?_, fun hr ↦ ?_⟩
  · rw [← toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA,
      ← toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hB, h]
  · have hAB : A.hermitianRangeProj * B.hermitianRangeProj = B.hermitianRangeProj := by
      rw [hermitianRangeProj_def B, ← Matrix.mul_assoc,
        (range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self hA).mp hr.ge]
    have hBA : B.hermitianRangeProj * A.hermitianRangeProj = A.hermitianRangeProj := by
      rw [hermitianRangeProj_def A, ← Matrix.mul_assoc,
        (range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self hB).mp hr.le]
    calc A.hermitianRangeProj
        = (B.hermitianRangeProj * A.hermitianRangeProj)ᴴ := by
          rw [hBA, (isHermitian_hermitianRangeProj A).eq]
      _ = A.hermitianRangeProj * B.hermitianRangeProj := by
          rw [conjTranspose_mul, (isHermitian_hermitianRangeProj A).eq,
            (isHermitian_hermitianRangeProj B).eq]
      _ = B.hermitianRangeProj := hAB

/-- Two Hermitian matrices have the same Euclidean range if and only if they have the same
Euclidean kernel. -/
theorem IsHermitian.range_toEuclideanLin_eq_iff_ker_eq {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin ↔
      LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [LinearMap.orthogonal_range, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.eq, hB.eq] using congrArg Submodule.orthogonal h
  · simpa only [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.eq, hB.eq] using congrArg Submodule.orthogonal h

/-- Two Hermitian matrices have the same orthogonal range projector if and only if their induced
Euclidean linear maps have the same kernel. -/
theorem IsHermitian.hermitianRangeProj_eq_iff_ker_eq {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.hermitianRangeProj = B.hermitianRangeProj ↔
      LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin :=
  (hA.hermitianRangeProj_eq_iff_range_eq hB).trans (hA.range_toEuclideanLin_eq_iff_ker_eq hB)

/-- For a positive-definite matrix `A`, the orthogonal range projector equals `1`. -/
theorem PosDef.hermitianRangeProj_eq_one {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    A.hermitianRangeProj = 1 := by
  rw [hermitianRangeProj_def, hermitianPseudoInverse_of_posDef hA,
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit)]

/-- For a positive-definite matrix `A`, the induced Euclidean linear map has full range `⊤`. -/
theorem PosDef.range_toEuclideanLin_eq_top {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    LinearMap.range A.toEuclideanLin = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian,
    hA.hermitianRangeProj_eq_one]
  simp

/-- Kernel antitonicity under the Loewner order: if `0 ≤ A ≤ B`, then `ker B ⊆ ker A`. -/
theorem PosSemidef.ker_toEuclideanLin_le_of_le {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hle : A ≤ B) :
    LinearMap.ker B.toEuclideanLin ≤ LinearMap.ker A.toEuclideanLin := by
  intro x hx
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.toLp_eq_zero] at hx ⊢
  exact hA.mulVec_eq_zero_of_posSemidef_sub (Matrix.le_iff.mp hle) hx

/-- Range monotonicity under the Loewner order: if `0 ≤ A ≤ B`, then `range A ⊆ range B`. -/
theorem PosSemidef.range_toEuclideanLin_le_of_le {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hle : A ≤ B) :
    LinearMap.range A.toEuclideanLin ≤ LinearMap.range B.toEuclideanLin := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hle)
  simpa only [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint,
    hA.isHermitian.eq, hB.isHermitian.eq] using
    Submodule.orthogonal_le (hA.ker_toEuclideanLin_le_of_le hle)

/-- One-sided kernel inclusion for scalar-dominated Loewner bounds: if `B` is positive
semidefinite and `B ≤ C • A`, then `ker A ⊆ ker B`. -/
theorem PosSemidef.ker_toEuclideanLin_le_of_le_smul {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) {C : ℝ} (hle : B ≤ C • A) :
    LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker B.toEuclideanLin := by
  refine le_trans (fun x hx ↦ ?_) (hB.ker_toEuclideanLin_le_of_le hle)
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.toLp_eq_zero] at hx ⊢
  rw [smul_mulVec, hx, smul_zero]

/-- One-sided range inclusion for scalar-dominated Loewner bounds: if `0 ≤ B ≤ C • A` with
`0 < C`, then `range B ⊆ range A`. -/
theorem PosSemidef.range_toEuclideanLin_le_of_le_smul {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) {C : ℝ} (hC : 0 < C) (hle : B ≤ C • A) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
  have hA : A.PosSemidef := hB.of_le_smul hC hle
  simpa only [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint,
    hA.isHermitian.eq, hB.isHermitian.eq] using
    Submodule.orthogonal_le (hB.ker_toEuclideanLin_le_of_le_smul hle)

/-- Two-sided Loewner sandwich for positive-semidefinite `A`: if `A` is positive semidefinite
and `c • A ≤ B ≤ C • A` with `0 < c`, then `range B = range A`. -/
theorem PosSemidef.range_toEuclideanLin_eq_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) {c C : ℝ} (hc : 0 < c)
    (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    LinearMap.range B.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp ((hA.smul hc.le).nonneg.trans hlo)
  refine le_antisymm ?_ ?_
  · refine (hB.range_toEuclideanLin_le_of_le hhi).trans ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨C • x, by simp [toEuclideanLin_real_smul]⟩
  · refine le_trans ?_ ((hA.smul hc.le).range_toEuclideanLin_le_of_le hlo)
    rintro _ ⟨x, rfl⟩
    refine ⟨((c⁻¹ : ℝ) : 𝕜) • x, ?_⟩
    rw [toEuclideanLin_real_smul, LinearMap.smul_apply, map_smul, smul_smul,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ hc.ne', RCLike.ofReal_one, one_smul]

/-- Two-sided Loewner sandwich for matrices `A, B` (including arbitrary Hermitian matrices): if
`c • A ≤ B ≤ C • A` with `0 < c` and `0 < C`, then `range B = range A`. -/
theorem range_toEuclideanLin_eq_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    LinearMap.range B.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  rcases lt_trichotomy c C with hlt | rfl | hgt
  · obtain ⟨hA_psd, -⟩ := posSemidef_of_smul_le_of_le_smul hc.le hlt hlo hhi
    exact hA_psd.range_toEuclideanLin_eq_of_smul_le_of_le hc hlo hhi
  · rw [le_antisymm hhi hlo, toEuclideanLin_real_smul,
      LinearMap.range_smul A.toEuclideanLin (c : 𝕜) (RCLike.ofReal_ne_zero.mpr hc.ne')]
  · obtain ⟨hA_psd, -⟩ := posSemidef_neg_of_smul_le_of_le_smul hC.le hgt hlo hhi
    have hrange_neg := hA_psd.range_toEuclideanLin_eq_of_smul_le_of_le hC
      (by simpa only [smul_neg] using neg_le_neg hhi)
      (by simpa only [smul_neg] using neg_le_neg hlo)
    simpa only [map_neg, LinearMap.range_neg] using hrange_neg

/-- Kernel invariance under a two-sided Loewner sandwich for matrices `A, B` (including arbitrary
Hermitian matrices): if `c • A ≤ B ≤ C • A` with `0 < c` and `0 < C`, then `ker B = ker A`. -/
theorem ker_toEuclideanLin_eq_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    LinearMap.ker B.toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  by_cases hne : c = C
  · subst hne
    rw [le_antisymm hhi hlo, toEuclideanLin_real_smul,
      LinearMap.ker_smul A.toEuclideanLin (c : 𝕜) (RCLike.ofReal_ne_zero.mpr hc.ne')]
  · obtain ⟨hA, hB⟩ := isHermitian_of_smul_le_of_le_of_ne hc.le hC.le hne hlo hhi
    exact (hB.range_toEuclideanLin_eq_iff_ker_eq hA).mp
      (range_toEuclideanLin_eq_of_smul_le_of_le hc hC hlo hhi)

/-- Range-projector invariance under a two-sided Loewner sandwich for matrices `A, B` (including
arbitrary Hermitian matrices): if `c • A ≤ B ≤ C • A` with `0 < c` and `0 < C`, then
`B.hermitianRangeProj = A.hermitianRangeProj`. -/
theorem hermitianRangeProj_eq_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    B.hermitianRangeProj = A.hermitianRangeProj := by
  by_cases hne : c = C
  · subst hne
    rw [le_antisymm hhi hlo, hermitianRangeProj_smul_of_ne_zero hc.ne' A]
  · obtain ⟨hA, hB⟩ := isHermitian_of_smul_le_of_le_of_ne hc.le hC.le hne hlo hhi
    exact (hB.hermitianRangeProj_eq_iff_range_eq hA).mpr
      (range_toEuclideanLin_eq_of_smul_le_of_le hc hC hlo hhi)

/-- **Same-range Loewner antitonicity of the Hermitian pseudoinverse.** If `A` and `B` are
positive semidefinite with `A ≤ B` and equal Euclidean ranges, then
`B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse`. -/
theorem PosSemidef.hermitianPseudoInverse_le_of_range_eq {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B)
    (hrange : LinearMap.range A.toEuclideanLin = LinearMap.range B.toEuclideanLin) :
    B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse := by
  let P : Matrix ι ι 𝕜 := A.hermitianRangeProj
  have hPB : P = B.hermitianRangeProj :=
    (hA.isHermitian.hermitianRangeProj_eq_iff_range_eq hB.isHermitian).mpr hrange
  have hconj (M : Matrix ι ι 𝕜) :
      M.hermitianRangeProjᴴ * M.hermitianPseudoInverse * M.hermitianRangeProj =
        M.hermitianPseudoInverse := by
    calc M.hermitianRangeProjᴴ * M.hermitianPseudoInverse * M.hermitianRangeProj
        = (M.hermitianPseudoInverse * M) * M.hermitianPseudoInverse *
            M.hermitianRangeProj := by
          rw [(isHermitian_hermitianRangeProj M).eq]
          nth_rw 1 [hermitianRangeProj_def M]
          rw [(commute_hermitianPseudoInverse M).eq]
      _ = M.hermitianPseudoInverse * (M * M.hermitianPseudoInverse) := by
          rw [hermitianPseudoInverse_mul_self_mul, hermitianRangeProj_def M]
      _ = M.hermitianPseudoInverse := by
          rw [← Matrix.mul_assoc, hermitianPseudoInverse_mul_self_mul]
  have hblkA : (fromBlocks A P Pᴴ A.hermitianPseudoInverse).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_hermitianRangeProj₁₁]
    refine ⟨hA, hermitianRangeProj_mul_self A, ?_⟩
    rw [hconj A, sub_self]
    exact PosSemidef.zero
  have hblkDiff :
      (fromBlocks (B - A) (0 : Matrix ι ι 𝕜) (0 : Matrix ι ι 𝕜) (0 : Matrix ι ι 𝕜)).PosSemidef :=
    posSemidef_fromBlocks_zero_iff.mpr ⟨Matrix.le_iff.mp hle, PosSemidef.zero⟩
  have hblkB : (fromBlocks B P Pᴴ A.hermitianPseudoInverse).PosSemidef := by
    have hsum := hblkA.add hblkDiff
    rwa [fromBlocks_add, add_sub_cancel, add_zero, add_zero, add_zero] at hsum
  have hschur := (posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp hblkB).2.2
  rw [hPB, hconj B] at hschur
  exact Matrix.le_iff.mpr hschur

/-- Kernel-equality form of `Matrix.PosSemidef.hermitianPseudoInverse_le_of_range_eq`: if `A` and
`B` are positive semidefinite with `A ≤ B` and equal Euclidean kernels, then
`B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse`. -/
theorem PosSemidef.hermitianPseudoInverse_le_of_ker_eq {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B)
    (hker : LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin) :
    B.hermitianPseudoInverse ≤ A.hermitianPseudoInverse :=
  hA.hermitianPseudoInverse_le_of_range_eq hB hle
    ((hA.isHermitian.range_toEuclideanLin_eq_iff_ker_eq hB.isHermitian).mpr hker)

/-- Two-sided spectral sandwich bounds for the Hermitian pseudoinverse: if `A` and `B` are
positive semidefinite and `c • A ≤ B ≤ C • A` with `0 < c` and `0 < C`, then
`C⁻¹ • A.hermitianPseudoInverse ≤ B.hermitianPseudoInverse` and
`B.hermitianPseudoInverse ≤ c⁻¹ • A.hermitianPseudoInverse`. -/
theorem PosSemidef.hermitianPseudoInverse_bounds_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    C⁻¹ • A.hermitianPseudoInverse ≤ B.hermitianPseudoInverse ∧
      B.hermitianPseudoInverse ≤ c⁻¹ • A.hermitianPseudoInverse := by
  have hrangeBA : LinearMap.range B.toEuclideanLin = LinearMap.range A.toEuclideanLin :=
    hA.range_toEuclideanLin_eq_of_smul_le_of_le hc hlo hhi
  have hrange_smul {r : ℝ} (hr : r ≠ 0) :
      LinearMap.range (r • A).toEuclideanLin = LinearMap.range A.toEuclideanLin :=
    ((isHermitian_real_smul hA.isHermitian r).hermitianRangeProj_eq_iff_range_eq
      hA.isHermitian).mp (hermitianRangeProj_smul_of_ne_zero hr A)
  refine ⟨?_, ?_⟩
  · simpa only [hermitianPseudoInverse_smul] using
      hB.hermitianPseudoInverse_le_of_range_eq (hA.smul hC.le) hhi
        (hrangeBA.trans (hrange_smul hC.ne').symm)
  · simpa only [hermitianPseudoInverse_smul] using
      (hA.smul hc.le).hermitianPseudoInverse_le_of_range_eq hB hlo
        ((hrange_smul hc.ne').trans hrangeBA.symm)

/-- Two-sided spectral sandwich bounds for the Hermitian pseudoinverse of matrices `A, B`
(including arbitrary Hermitian matrices): if `c • A ≤ B ≤ C • A` with `0 < c` and `0 < C`, then
`C⁻¹ • A.hermitianPseudoInverse ≤ B.hermitianPseudoInverse` and
`B.hermitianPseudoInverse ≤ c⁻¹ • A.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_bounds_of_smul_le_of_le {A B : Matrix ι ι 𝕜}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hlo : c • A ≤ B) (hhi : B ≤ C • A) :
    C⁻¹ • A.hermitianPseudoInverse ≤ B.hermitianPseudoInverse ∧
      B.hermitianPseudoInverse ≤ c⁻¹ • A.hermitianPseudoInverse := by
  rcases lt_trichotomy c C with hlt | rfl | hgt
  · obtain ⟨hA_psd, hB_psd⟩ := posSemidef_of_smul_le_of_le_smul hc.le hlt hlo hhi
    exact hA_psd.hermitianPseudoInverse_bounds_of_smul_le_of_le hB_psd hc hC hlo hhi
  · rw [le_antisymm hhi hlo, hermitianPseudoInverse_smul]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hA_psd, hB_psd⟩ := posSemidef_neg_of_smul_le_of_le_smul hC.le hgt hlo hhi
    obtain ⟨h1, h2⟩ := hA_psd.hermitianPseudoInverse_bounds_of_smul_le_of_le hB_psd hC hc
      (by simpa only [smul_neg] using neg_le_neg hhi)
      (by simpa only [smul_neg] using neg_le_neg hlo)
    have hneg_pinv (M : Matrix ι ι 𝕜) :
        (-M).hermitianPseudoInverse = -M.hermitianPseudoInverse := by
      rw [← neg_one_smul ℝ M, hermitianPseudoInverse_smul, inv_neg, inv_one, neg_one_smul]
    simp only [hneg_pinv, smul_neg] at h1 h2
    exact ⟨neg_le_neg_iff.mp h2, neg_le_neg_iff.mp h1⟩

end LoewnerAntitone

/-! ### 3. Rank-One Outer Product Sums and Leverage Bounds -/

section OuterProductSums

/-- Sum of rank-one Hermitian outer products `∑ i : ι, vecMulVec (v i) (star (v i))` over a finite
index type `ι`. -/
def sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) : Matrix d d 𝕜 :=
  ∑ i : ι, Matrix.vecMulVec (v i) (star (v i))

/-- Definitional expansion of `Matrix.sumVecMulVec`. -/
theorem sumVecMulVec_def {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    sumVecMulVec v = ∑ i : ι, Matrix.vecMulVec (v i) (star (v i)) := by
  rw [sumVecMulVec]

@[simp, grind =]
theorem sumVecMulVec_apply {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) (a b : d) :
    sumVecMulVec v a b = ∑ i : ι, v i a * star (v i b) := by
  simp [sumVecMulVec_def, Matrix.sum_apply, vecMulVec_apply]

/-- Sum of rank-one Hermitian outer products `∑ i ∈ s, vecMulVec (v i) (star (v i))` over a finite
set `s : Finset ι`. -/
def finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    Matrix d d 𝕜 :=
  ∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i))

/-- Definitional expansion of `Matrix.finsetSumVecMulVec`. -/
theorem finsetSumVecMulVec_def {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v = ∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i)) := by
  rw [finsetSumVecMulVec]

@[simp, grind =]
theorem finsetSumVecMulVec_apply {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜)
    (a b : d) :
    finsetSumVecMulVec s v a b = ∑ i ∈ s, v i a * star (v i b) := by
  simp [finsetSumVecMulVec_def, Matrix.sum_apply, vecMulVec_apply]

@[simp, grind =]
theorem finsetSumVecMulVec_univ {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    finsetSumVecMulVec Finset.univ v = sumVecMulVec v := by
  rw [finsetSumVecMulVec_def, sumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_empty {𝕜 ι d : Type*} [RCLike 𝕜] (v : ι → d → 𝕜) :
    finsetSumVecMulVec (∅ : Finset ι) v = 0 := by
  simp [finsetSumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_singleton {𝕜 ι d : Type*} [RCLike 𝕜] (i : ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec ({i} : Finset ι) v = Matrix.vecMulVec (v i) (star (v i)) := by
  simp [finsetSumVecMulVec_def]

@[simp, grind =]
theorem finsetSumVecMulVec_insert {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∉ s) (v : ι → d → 𝕜) :
    finsetSumVecMulVec (insert i s) v =
      Matrix.vecMulVec (v i) (star (v i)) + finsetSumVecMulVec s v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, Finset.sum_insert hi]

/-- Splitting `finsetSumVecMulVec t v` along a subset `s ⊆ t` and its complement `t \ s`. -/
theorem finsetSumVecMulVec_add_sdiff {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v + finsetSumVecMulVec (t \ s) v = finsetSumVecMulVec t v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, finsetSumVecMulVec_def, add_comm,
    Finset.sum_sdiff hst]

/-- Disjoint additivity of `Matrix.finsetSumVecMulVec` on `s ∪ t`. -/
theorem finsetSumVecMulVec_add_of_disjoint {𝕜 ι d : Type*} [RCLike 𝕜] [DecidableEq ι]
    {s t : Finset ι} (hd : Disjoint s t) (v : ι → d → 𝕜) :
    finsetSumVecMulVec (s ∪ t) v = finsetSumVecMulVec s v + finsetSumVecMulVec t v := by
  rw [finsetSumVecMulVec_def, finsetSumVecMulVec_def, finsetSumVecMulVec_def, Finset.sum_union hd]

/-- Every `Matrix.finsetSumVecMulVec s v` is positive semidefinite. -/
theorem posSemidef_finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] (s : Finset ι) (v : ι → d → 𝕜) :
    (finsetSumVecMulVec s v).PosSemidef := by
  rw [finsetSumVecMulVec_def]
  exact Finset.sum_induction _ PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun i _ ↦ posSemidef_vecMulVec_self_star (v i)

/-- Every `Matrix.sumVecMulVec v` is positive semidefinite. -/
theorem posSemidef_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (v : ι → d → 𝕜) :
    (sumVecMulVec v).PosSemidef :=
  finsetSumVecMulVec_univ v ▸ posSemidef_finsetSumVecMulVec Finset.univ v

/-- Loewner monotonicity of `Matrix.finsetSumVecMulVec` with respect to index-set inclusion. -/
theorem finsetSumVecMulVec_mono {𝕜 ι d : Type*} [RCLike 𝕜] {s t : Finset ι} (hst : s ⊆ t)
    (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v ≤ finsetSumVecMulVec t v := by
  classical
  rw [Matrix.le_iff, ← finsetSumVecMulVec_add_sdiff hst v, add_sub_cancel_left]
  exact posSemidef_finsetSumVecMulVec (t \ s) v

/-- Every partial outer-product sum `finsetSumVecMulVec s v` is bounded above in the Loewner order
by the full sum `sumVecMulVec v`. -/
theorem finsetSumVecMulVec_le_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι]
    (s : Finset ι) (v : ι → d → 𝕜) :
    finsetSumVecMulVec s v ≤ sumVecMulVec v := by
  rw [← finsetSumVecMulVec_univ]
  exact finsetSumVecMulVec_mono (Finset.subset_univ s) v

/-- Each summand `vecMulVec (v i) (star (v i))` for `i ∈ s` is Loewner-dominated by
`finsetSumVecMulVec s v`. -/
theorem vecMulVec_le_finsetSumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (v : ι → d → 𝕜) :
    Matrix.vecMulVec (v i) (star (v i)) ≤ finsetSumVecMulVec s v := by
  rw [← finsetSumVecMulVec_singleton]
  exact finsetSumVecMulVec_mono (Finset.singleton_subset_iff.mpr hi) v

/-- Each summand `vecMulVec (v i) (star (v i))` is Loewner-dominated by `sumVecMulVec v`. -/
theorem vecMulVec_le_sumVecMulVec {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] (i : ι) (v : ι → d → 𝕜) :
    Matrix.vecMulVec (v i) (star (v i)) ≤ sumVecMulVec v :=
  (vecMulVec_le_finsetSumVecMulVec (Finset.mem_univ i) v).trans
    (finsetSumVecMulVec_le_sumVecMulVec Finset.univ v)

/-- Real quadratic form of a symmetric rank-one outer product:
`x ⬝ᵥ (vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_vecMulVec_mulVec {d : Type*} [Fintype d] (u x : d → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) ^ 2 := by
  have hmul : (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) • u := by
    ext a
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

/-- Real quadratic form of `Matrix.finsetSumVecMulVec`:
`x ⬝ᵥ (finsetSumVecMulVec s v) *ᵥ x = ∑ i ∈ s, (v i ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_finsetSumVecMulVec_mulVec {ι d : Type*} [Fintype d] (s : Finset ι)
    (v : ι → d → ℝ) (x : d → ℝ) :
    x ⬝ᵥ (finsetSumVecMulVec s v) *ᵥ x = ∑ i ∈ s, (v i ⬝ᵥ x) ^ 2 := by
  rw [finsetSumVecMulVec_def, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_vecMulVec_mulVec (v i) x

/-- Real quadratic form of `Matrix.sumVecMulVec`:
`x ⬝ᵥ (sumVecMulVec v) *ᵥ x = ∑ i, (v i ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_sumVecMulVec_mulVec {ι d : Type*} [Fintype ι] [Fintype d]
    (v : ι → d → ℝ) (x : d → ℝ) :
    x ⬝ᵥ (sumVecMulVec v) *ᵥ x = ∑ i : ι, (v i ⬝ᵥ x) ^ 2 := by
  rw [← finsetSumVecMulVec_univ, dotProduct_finsetSumVecMulVec_mulVec]

/-- Euclidean inner-product quadratic form of `Matrix.finsetSumVecMulVec` over `ℝ`. -/
theorem inner_toEuclideanLin_finsetSumVecMulVec {ι d : Type*} [Fintype d] [DecidableEq d]
    (s : Finset ι) (v : ι → d → ℝ) (x : EuclideanSpace ℝ d) :
    ⟪x, (finsetSumVecMulVec s v).toEuclideanLin x⟫_ℝ =
      ∑ i ∈ s, ⟪WithLp.toLp 2 (v i), x⟫_ℝ ^ 2 := by
  have hinner : ⟪x, (finsetSumVecMulVec s v).toEuclideanLin x⟫_ℝ =
      x.ofLp ⬝ᵥ (finsetSumVecMulVec s v) *ᵥ x.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner, dotProduct_finsetSumVecMulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Euclidean inner-product quadratic form of `Matrix.sumVecMulVec` over `ℝ`. -/
theorem inner_toEuclideanLin_sumVecMulVec {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) (x : EuclideanSpace ℝ d) :
    ⟪x, (sumVecMulVec v).toEuclideanLin x⟫_ℝ = ∑ i : ι, ⟪WithLp.toLp 2 (v i), x⟫_ℝ ^ 2 := by
  rw [← finsetSumVecMulVec_univ, inner_toEuclideanLin_finsetSumVecMulVec]

end OuterProductSums

/-! ### 4. Rank-One Loewner Dominance, Leverage Bounds, and Rank-Trace Sum -/

section LeverageBounds

/-- If a rank-one Hermitian outer product `vecMulVec u (star u)` is Loewner-dominated by `A`, then
`A` is positive semidefinite. -/
theorem posSemidef_of_vecMulVec_le {𝕜 d : Type*} [RCLike 𝕜]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    A.PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((posSemidef_vecMulVec_self_star u).nonneg.trans hu)

private lemma posSemidef_fromBlocks_replicateCol_of_vecMulVec_le
    {𝕜 d : Type*} [RCLike 𝕜] [Finite d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    (fromBlocks A (replicateCol Unit u) (replicateCol Unit u)ᴴ
      (1 : Matrix Unit Unit 𝕜)).PosSemidef := by
  rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  have h1 : (1 : Matrix Unit Unit 𝕜).hermitianPseudoInverse = 1 := by
    rw [hermitianPseudoInverse_of_posDef PosDef.one, inv_one]
  refine ⟨PosDef.one.posSemidef, ?_, ?_⟩
  · rw [h1, Matrix.mul_one, sub_self, Matrix.mul_zero]
  · rw [h1, Matrix.mul_one, conjTranspose_replicateCol, ← vecMulVec_eq Unit]
    exact Matrix.le_iff.mp hu

/-- If a rank-one Hermitian outer product `vecMulVec u (star u)` is Loewner-dominated by `A`, then
`u` lies in the Euclidean range of `A`. -/
theorem mem_range_toEuclideanLin_of_vecMulVec_le
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    WithLp.toLp 2 u ∈ LinearMap.range A.toEuclideanLin := by
  have hA := posSemidef_of_vecMulVec_le hu
  have habs : A.hermitianRangeProj * replicateCol Unit u = replicateCol Unit u :=
    (posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp
      (posSemidef_fromBlocks_replicateCol_of_vecMulVec_le hu)).2.1
  apply (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian _).mp
  ext i
  simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun₂ habs i ()

/-- If a rank-one Hermitian outer product `vecMulVec u (star u)` is Loewner-dominated by `A`, then
the orthogonal range projector of `A` fixes `u`. -/
theorem hermitianRangeProj_mulVec_of_vecMulVec_le
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    A.hermitianRangeProj *ᵥ u = u := by
  have hA := posSemidef_of_vecMulVec_le hu
  have hproj := (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian
    (WithLp.toLp 2 u)).mpr (mem_range_toEuclideanLin_of_vecMulVec_le hu)
  ext i
  exact congrArg (fun z : EuclideanSpace 𝕜 d ↦ z.ofLp i) hproj

/-- Exact range characterization of `Matrix.finsetSumVecMulVec`: the Euclidean range of
`finsetSumVecMulVec s v` equals the `𝕜`-linear span of `{v i : i ∈ s}`. -/
theorem range_toEuclideanLin_finsetSumVecMulVec_eq_span
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (s : Finset ι) (v : ι → d → 𝕜) :
    LinearMap.range (finsetSumVecMulVec s v).toEuclideanLin =
      Submodule.span 𝕜 ((fun i ↦ WithLp.toLp 2 (v i)) '' (s : Set ι)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : (finsetSumVecMulVec s v).toEuclideanLin x =
        ∑ i ∈ s, (star (v i) ⬝ᵥ x.ofLp) • WithLp.toLp 2 (v i) := by
      ext a
      simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
        finsetSumVecMulVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hx]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact mem_range_toEuclideanLin_of_vecMulVec_le (vecMulVec_le_finsetSumVecMulVec hi v)

/-- Exact range characterization of `Matrix.sumVecMulVec`: the Euclidean range of
`sumVecMulVec v` equals the `𝕜`-linear span of `Set.range (fun i ↦ v i)`. -/
theorem range_toEuclideanLin_sumVecMulVec_eq_span
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → 𝕜) :
    LinearMap.range (sumVecMulVec v).toEuclideanLin =
      Submodule.span 𝕜 (Set.range fun i ↦ WithLp.toLp 2 (v i)) := by
  simpa [finsetSumVecMulVec_univ] using
    range_toEuclideanLin_finsetSumVecMulVec_eq_span Finset.univ v

private lemma im_star_dotProduct_mulVec_of_isHermitian
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] {M : Matrix d d 𝕜} (hM : M.IsHermitian) (u : d → 𝕜) :
    RCLike.im (star u ⬝ᵥ M *ᵥ u) = 0 := by
  rw [← RCLike.conj_eq_iff_im]
  change star (star u ⬝ᵥ M *ᵥ u) = star u ⬝ᵥ M *ᵥ u
  have hsd : star (star u ⬝ᵥ M *ᵥ u) = star (M *ᵥ u) ⬝ᵥ u := by simp [dotProduct, mul_comm]
  rw [hsd, Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]

/-- The quadratic form `star u ⬝ᵥ A⁺ *ᵥ u` has zero imaginary part over any `RCLike` field. -/
theorem im_star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (A : Matrix d d 𝕜) (u : d → 𝕜) :
    RCLike.im (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) = 0 :=
  im_star_dotProduct_mulVec_of_isHermitian (isHermitian_hermitianPseudoInverse A) u

/-- The quadratic form `star u ⬝ᵥ A⁺ *ᵥ u` equals the coercion of its real part back to `𝕜`. -/
theorem ofReal_re_star_dotProduct_hermitianPseudoInverse_mulVec
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (A : Matrix d d 𝕜) (u : d → 𝕜) :
    ((RCLike.re (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) : ℝ) : 𝕜) =
      star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u := by
  have him := im_star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero A u
  calc ((RCLike.re (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) : ℝ) : 𝕜)
      = (RCLike.re (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) : 𝕜) +
          (RCLike.im (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) : 𝕜) * RCLike.I := by
        simp [him]
    _ = star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u := RCLike.re_add_im _

/-- Nonnegativity of the generalized leverage quadratic form `re (star u ⬝ᵥ A⁺ *ᵥ u)` whenever
`vecMulVec u (star u) ≤ A`. -/
theorem re_star_dotProduct_hermitianPseudoInverse_mulVec_nonneg
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    0 ≤ RCLike.re (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) :=
  (posSemidef_hermitianPseudoInverse (posSemidef_of_vecMulVec_le hu)).re_dotProduct_nonneg u

/-- Upper bound `re (star u ⬝ᵥ A⁺ *ᵥ u) ≤ 1` whenever `vecMulVec u (star u) ≤ A`, proved via
duality of `(2,2)` and `(1,1)` pivots in Albert's generalized Schur complement theorem. -/
theorem re_star_dotProduct_hermitianPseudoInverse_mulVec_le_one
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    RCLike.re (star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u) ≤ 1 := by
  have hschur :
      ((1 : Matrix Unit Unit 𝕜) -
        (replicateCol Unit u)ᴴ * A.hermitianPseudoInverse * replicateCol Unit u).PosSemidef :=
    (posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp
      (posSemidef_fromBlocks_replicateCol_of_vecMulVec_le hu)).2.2
  let e : Unit → 𝕜 := fun _ ↦ 1
  have hq := hschur.re_dotProduct_nonneg e
  have hBe : replicateCol Unit u *ᵥ e = u := by
    ext i
    simp [e, mulVec, dotProduct]
  have hBte (w : d → 𝕜) : star e ⬝ᵥ ((replicateCol Unit u)ᴴ *ᵥ w) = star u ⬝ᵥ w := by
    simp [e, dotProduct, mulVec]
  have h1e : star e ⬝ᵥ (1 : Matrix Unit Unit 𝕜) *ᵥ e = 1 := by
    simp [e, dotProduct]
  rw [sub_mulVec, dotProduct_sub, h1e, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hBe, hBte, map_sub, RCLike.one_re, sub_nonneg] at hq
  exact hq

/-- Zero-leverage characterization: when `vecMulVec u (star u) ≤ A`, `star u ⬝ᵥ A⁺ *ᵥ u = 0`
if and only if `u = 0`. -/
theorem star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero_iff
    {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} {u : d → 𝕜} (hu : Matrix.vecMulVec u (star u) ≤ A) :
    star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u = 0 ↔ u = 0 := by
  have hpsd := posSemidef_hermitianPseudoInverse (posSemidef_of_vecMulVec_le hu)
  refine ⟨fun hz ↦ ?_, fun hu0 ↦ by simp [hu0]⟩
  have hmul : A.hermitianPseudoInverse *ᵥ u = 0 := hpsd.dotProduct_mulVec_zero_iff.mp hz
  calc u = A.hermitianRangeProj *ᵥ u := (hermitianRangeProj_mulVec_of_vecMulVec_le hu).symm
    _ = A *ᵥ (A.hermitianPseudoInverse *ᵥ u) := by rw [hermitianRangeProj_def, mulVec_mulVec]
    _ = 0 := by rw [hmul, mulVec_zero]

/-- Zero-leverage characterization for partial outer-product sums: for `i ∈ s`,
`star (v i) ⬝ᵥ (finsetSumVecMulVec s v)⁺ *ᵥ v i = 0` if and only if `v i = 0`. -/
theorem star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_zero_iff
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (v : ι → d → 𝕜) :
    star (v i) ⬝ᵥ (finsetSumVecMulVec s v).hermitianPseudoInverse *ᵥ v i = 0 ↔ v i = 0 :=
  star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero_iff (vecMulVec_le_finsetSumVecMulVec hi v)

/-- Zero-leverage characterization for `Matrix.sumVecMulVec`: for every `i : ι`,
`star (v i) ⬝ᵥ (sumVecMulVec v)⁺ *ᵥ v i = 0` if and only if `v i = 0`. -/
theorem star_dotProduct_hermitianPseudoInverse_sumVecMulVec_eq_zero_iff
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → 𝕜) (i : ι) :
    star (v i) ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i = 0 ↔ v i = 0 :=
  star_dotProduct_hermitianPseudoInverse_mulVec_eq_zero_iff (vecMulVec_le_sumVecMulVec i v)

/-- Real `dotProduct` specialization: `vecMulVec u u ≤ A` implies `0 ≤ u ⬝ᵥ A⁺ *ᵥ u`. -/
theorem dotProduct_hermitianPseudoInverse_mulVec_nonneg_of_vecMulVec_le
    {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} {u : d → ℝ} (hu : Matrix.vecMulVec u u ≤ A) :
    0 ≤ u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u := by
  simpa using re_star_dotProduct_hermitianPseudoInverse_mulVec_nonneg (𝕜 := ℝ) hu

/-- Real `dotProduct` specialization: `vecMulVec u u ≤ A` implies `u ⬝ᵥ A⁺ *ᵥ u ≤ 1`. -/
theorem dotProduct_hermitianPseudoInverse_mulVec_le_one_of_vecMulVec_le
    {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} {u : d → ℝ} (hu : Matrix.vecMulVec u u ≤ A) :
    u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u ≤ 1 := by
  simpa using re_star_dotProduct_hermitianPseudoInverse_mulVec_le_one (𝕜 := ℝ) hu

/-- Real `dotProduct` zero-leverage characterization for `Matrix.sumVecMulVec`:
`v i ⬝ᵥ (sumVecMulVec v)⁺ *ᵥ v i = 0` if and only if `v i = 0`. -/
theorem dotProduct_hermitianPseudoInverse_sumVecMulVec_eq_zero_iff
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (v : ι → d → ℝ) (i : ι) :
    v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i = 0 ↔ v i = 0 := by
  simpa using star_dotProduct_hermitianPseudoInverse_sumVecMulVec_eq_zero_iff v i

/-- Real `EuclideanSpace` inner-product specialization: `vecMulVec u u ≤ A` implies
`0 ≤ ⟪u, A⁺ u⟫_ℝ`. -/
theorem inner_toEuclideanLin_hermitianPseudoInverse_nonneg_of_vecMulVec_le
    {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} {u : d → ℝ} (hu : Matrix.vecMulVec u u ≤ A) :
    0 ≤ ⟪WithLp.toLp 2 u, A.hermitianPseudoInverse.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ := by
  have heq : ⟪WithLp.toLp 2 u, A.hermitianPseudoInverse.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ =
      u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq]
  exact dotProduct_hermitianPseudoInverse_mulVec_nonneg_of_vecMulVec_le hu

/-- Real `EuclideanSpace` inner-product specialization: `vecMulVec u u ≤ A` implies
`⟪u, A⁺ u⟫_ℝ ≤ 1`. -/
theorem inner_toEuclideanLin_hermitianPseudoInverse_le_one_of_vecMulVec_le
    {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} {u : d → ℝ} (hu : Matrix.vecMulVec u u ≤ A) :
    ⟪WithLp.toLp 2 u, A.hermitianPseudoInverse.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ ≤ 1 := by
  have heq : ⟪WithLp.toLp 2 u, A.hermitianPseudoInverse.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ =
      u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq]
  exact dotProduct_hermitianPseudoInverse_mulVec_le_one_of_vecMulVec_le hu

/-- For any Hermitian matrix `A` over an `RCLike` field `𝕜`, the trace of its orthogonal range
projector `A.hermitianRangeProj` equals `(A.rank : 𝕜)`. -/
theorem trace_hermitianRangeProj_eq_rank {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianRangeProj.trace = (A.rank : 𝕜) := by
  set P : Matrix ι ι 𝕜 := A.hermitianRangeProj with hP
  have hrange : LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨A.hermitianPseudoInverse *ᵥ x, by
        simp [P, hermitianRangeProj_def, mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨A *ᵥ x, ?_⟩
      change P *ᵥ (A *ᵥ x) = A *ᵥ x
      rw [mulVec_mulVec, hP, hermitianRangeProj_mul_eq hA]
  rw [IsIdempotentElem.trace_eq_rank (hermitianRangeProj_mul_self A)]
  congr 1
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hrange]

/-- Exact leverage-score sum identity over a finite index set `s` and any `RCLike` field `𝕜`:
`∑ i ∈ s, star (v i) ⬝ᵥ (finsetSumVecMulVec s v)⁺ *ᵥ v i = rank(finsetSumVecMulVec s v)`. -/
theorem sum_star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] (s : Finset ι) (v : ι → d → 𝕜) :
    ∑ i ∈ s, star (v i) ⬝ᵥ (finsetSumVecMulVec s v).hermitianPseudoInverse *ᵥ v i =
      ((finsetSumVecMulVec s v).rank : 𝕜) := by
  set A : Matrix d d 𝕜 := finsetSumVecMulVec s v with hA
  have hterm (u : d → 𝕜) :
      star u ⬝ᵥ A.hermitianPseudoInverse *ᵥ u =
        (A.hermitianPseudoInverse * Matrix.vecMulVec u (star u)).trace := by
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  calc ∑ i ∈ s, star (v i) ⬝ᵥ A.hermitianPseudoInverse *ᵥ v i
      = ∑ i ∈ s, (A.hermitianPseudoInverse * Matrix.vecMulVec (v i) (star (v i))).trace :=
        Finset.sum_congr rfl fun i _ ↦ hterm (v i)
    _ = (A.hermitianPseudoInverse * ∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i))).trace := by
        rw [Matrix.mul_sum, trace_sum]
    _ = (A.hermitianPseudoInverse * A).trace := by rw [← finsetSumVecMulVec_def, ← hA]
    _ = A.hermitianRangeProj.trace := by
        rw [trace_mul_comm, ← hermitianRangeProj_def]
    _ = (A.rank : 𝕜) :=
        trace_hermitianRangeProj_eq_rank (posSemidef_finsetSumVecMulVec s v).isHermitian

/-- Exact leverage-score sum identity over a finite type `ι` and any `RCLike` field `𝕜`:
`∑ i : ι, star (v i) ⬝ᵥ (sumVecMulVec v)⁺ *ᵥ v i = rank(sumVecMulVec v)`. -/
theorem sum_star_dotProduct_hermitianPseudoInverse_eq_rank
    {𝕜 ι d : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d] [DecidableEq d] (v : ι → d → 𝕜) :
    ∑ i : ι, star (v i) ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i =
      ((sumVecMulVec v).rank : 𝕜) := by
  simpa only [finsetSumVecMulVec_univ] using
    sum_star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank Finset.univ v

/-- Exact leverage-score sum identity over a finite index set `s` and `ℝ`:
`∑ i ∈ s, v i ⬝ᵥ (finsetSumVecMulVec s v)⁺ *ᵥ v i = rank(finsetSumVecMulVec s v)`. -/
theorem sum_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank
    {ι d : Type*} [Fintype d] [DecidableEq d] (s : Finset ι) (v : ι → d → ℝ) :
    ∑ i ∈ s, v i ⬝ᵥ (finsetSumVecMulVec s v).hermitianPseudoInverse *ᵥ v i =
      ((finsetSumVecMulVec s v).rank : ℝ) := by
  simpa only [star_trivial] using
    sum_star_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank (𝕜 := ℝ) s v

/-- Exact leverage-score sum identity over a finite type `ι` and `ℝ`:
`∑ i : ι, v i ⬝ᵥ (sumVecMulVec v)⁺ *ᵥ v i = rank(sumVecMulVec v)`. -/
theorem sum_dotProduct_hermitianPseudoInverse_eq_rank
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (v : ι → d → ℝ) :
    ∑ i : ι, v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i =
      ((sumVecMulVec v).rank : ℝ) := by
  simpa only [finsetSumVecMulVec_univ] using
    sum_dotProduct_hermitianPseudoInverse_finsetSumVecMulVec_eq_rank Finset.univ v

end LeverageBounds

end Matrix

/-! ### 5. Resistor Network Edge Restrictions -/

namespace ElectricalNetwork.ResistorNetwork

variable {V : Type*}

/-- Restriction of a resistor network `N` on `V` to an undirected edge subset
`E : Finset (Sym2 V)`, retaining conductances on `s(i, j) ∈ E` and setting all other conductances
to `0`. -/
def restrictEdges [DecidableEq V] (N : ResistorNetwork V) (E : Finset (Sym2 V)) :
    ResistorNetwork V where
  conductance i j := if s(i, j) ∈ E then N.conductance i j else 0
  conductance_nonneg i j := by
    split_ifs
    · exact N.conductance_nonneg i j
    · exact le_rfl
  conductance_symm i j := by rw [Sym2.eq_swap, N.conductance_symm]
  conductance_self i := by simp [N.conductance_self]

/-- Definitional characterization of `ElectricalNetwork.ResistorNetwork.restrictEdges`. -/
theorem restrictEdges_def [DecidableEq V] (N : ResistorNetwork V) (E : Finset (Sym2 V)) :
    N.restrictEdges E =
      { conductance := fun i j ↦ if s(i, j) ∈ E then N.conductance i j else 0
        conductance_nonneg := fun i j ↦ by
          split_ifs
          · exact N.conductance_nonneg i j
          · exact le_rfl
        conductance_symm := fun i j ↦ by rw [Sym2.eq_swap, N.conductance_symm]
        conductance_self := fun i ↦ by simp [N.conductance_self] } := by
  rw [restrictEdges]

@[simp, grind =]
theorem restrictEdges_conductance [DecidableEq V] (N : ResistorNetwork V)
    (E : Finset (Sym2 V)) (i j : V) :
    (N.restrictEdges E).conductance i j =
      if s(i, j) ∈ E then N.conductance i j else 0 := by
  rw [restrictEdges]

@[simp]
theorem restrictEdges_empty [DecidableEq V] (N : ResistorNetwork V) :
    N.restrictEdges ∅ = N.scale 0 le_rfl := by
  ext i j; simp

@[simp]
theorem restrictEdges_univ [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    N.restrictEdges Finset.univ = N := by
  ext i j; simp

/-- Repeated edge restrictions intersect edge sets: `(N.restrictEdges E₁).restrictEdges E₂ =
N.restrictEdges (E₁ ∩ E₂)`. -/
@[simp]
theorem restrictEdges_restrictEdges [DecidableEq V] (N : ResistorNetwork V)
    (E₁ E₂ : Finset (Sym2 V)) :
    (N.restrictEdges E₁).restrictEdges E₂ = N.restrictEdges (E₁ ∩ E₂) := by
  ext i j
  simp only [restrictEdges_conductance, Finset.mem_inter]
  by_cases h₂ : s(i, j) ∈ E₂ <;> simp [h₂]

@[simp, grind =]
theorem restrictEdges_conductanceSym2 [DecidableEq V] (N : ResistorNetwork V)
    (E : Finset (Sym2 V)) (e : Sym2 V) :
    (N.restrictEdges E).conductanceSym2 e = if e ∈ E then N.conductanceSym2 e else 0 := by
  induction e using Sym2.ind with | _ i j => simp

/-- Edge restriction never increases pairwise conductances. -/
theorem restrictEdges_le_conductance [DecidableEq V] (N : ResistorNetwork V)
    (E : Finset (Sym2 V)) (i j : V) :
    (N.restrictEdges E).conductance i j ≤ N.conductance i j := by
  rw [restrictEdges_conductance]
  split_ifs
  · exact le_rfl
  · exact N.conductance_nonneg i j

/-- Monotonicity of conductances of `N.restrictEdges E` with respect to edge-subset inclusion. -/
theorem restrictEdges_mono [DecidableEq V] (N : ResistorNetwork V)
    {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) (i j : V) :
    (N.restrictEdges E₁).conductance i j ≤ (N.restrictEdges E₂).conductance i j := by
  simp only [restrictEdges_conductance]
  by_cases h₁ : s(i, j) ∈ E₁
  · simp [h₁, h h₁]
  · simp only [h₁, ↓reduceIte]
    split_ifs
    · exact N.conductance_nonneg i j
    · exact le_rfl

/-- Restricting `N` to the active edge set `N.supportGraph.edgeFinset` recovers `N`. -/
@[simp]
theorem restrictEdges_supportGraph_edgeFinset [DecidableEq V] (N : ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet] :
    N.restrictEdges N.supportGraph.edgeFinset = N := by
  ext i j
  rw [restrictEdges_conductance]
  split_ifs with h
  · rfl
  · symm
    refine le_antisymm ?_ (N.conductance_nonneg i j)
    by_contra hpos
    push Not at hpos
    exact h (SimpleGraph.mem_edgeFinset.mpr hpos)

/-- On disjoint edge subsets `E₁` and `E₂`, restricting `N` to `E₁ ∪ E₂` equals the parallel sum
of `N.restrictEdges E₁` and `N.restrictEdges E₂`. -/
theorem restrictEdges_add_of_disjoint [DecidableEq V] (N : ResistorNetwork V)
    {E₁ E₂ : Finset (Sym2 V)} (hd : Disjoint E₁ E₂) :
    N.restrictEdges (E₁ ∪ E₂) = (N.restrictEdges E₁).add (N.restrictEdges E₂) := by
  ext i j
  simp only [restrictEdges_conductance, add_conductance, Finset.mem_union]
  by_cases h₁ : s(i, j) ∈ E₁
  · have h₂ : s(i, j) ∉ E₂ := Finset.disjoint_left.mp hd h₁
    simp [h₁, h₂]
  · simp [h₁]

/-- Laplacian matrix of an edge-restricted resistor network as a sum over `E : Finset (Sym2 V)` of
conductance-weighted rank-one edge matrices. -/
theorem laplacianMatrix_restrictEdges [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    (E : Finset (Sym2 V)) :
    (N.restrictEdges E).laplacianMatrix =
      ∑ e ∈ E, N.conductanceSym2 e • rankOnePairSym2 e := by
  rw [(N.restrictEdges E).laplacianMatrix_eq_sum_sym2]
  simp_rw [restrictEdges_conductanceSym2, ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Loewner monotonicity of `laplacianMatrix` with respect to edge-subset inclusion. -/
theorem laplacianMatrix_restrictEdges_mono [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    (N.restrictEdges E₁).laplacianMatrix ≤ (N.restrictEdges E₂).laplacianMatrix :=
  laplacianMatrix_mono (N.restrictEdges_mono h)

/-- The Laplacian matrix of any edge restriction `N.restrictEdges E` is Loewner-dominated by
`N.laplacianMatrix`. -/
theorem laplacianMatrix_restrictEdges_le [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    (E : Finset (Sym2 V)) :
    (N.restrictEdges E).laplacianMatrix ≤ N.laplacianMatrix :=
  laplacianMatrix_mono (N.restrictEdges_le_conductance E)

/-- Rank-one outer-product expansion of `N.laplacianMatrix` over the active edges
`N.supportGraph.edgeFinset`. -/
theorem laplacianMatrix_eq_sum_supportGraph_edgeFinset [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) [Fintype N.supportGraph.edgeSet] :
    N.laplacianMatrix =
      ∑ e ∈ N.supportGraph.edgeFinset, N.conductanceSym2 e • rankOnePairSym2 e := by
  nth_rw 1 [← N.restrictEdges_supportGraph_edgeFinset]
  exact N.laplacianMatrix_restrictEdges N.supportGraph.edgeFinset

end ElectricalNetwork.ResistorNetwork

end
