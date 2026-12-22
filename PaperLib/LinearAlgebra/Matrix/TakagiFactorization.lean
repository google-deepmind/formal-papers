/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Takagi Factorization of Complex Symmetric Matrices

This module develops the Autonne–Takagi factorization of complex symmetric matrices in
`namespace PaperLib.Matrix`. Every complex symmetric matrix `A : Matrix (Fin d) (Fin d) ℂ`
(`Aᵀ = A`) admits a factorization `A = U * diagonal (Complex.ofReal ∘ σ) * Uᵀ` with
`U ∈ Matrix.unitaryGroup (Fin d) ℂ` and `σ : Fin d → ℝ` nonnegative and nonincreasing
(`Antitone σ`). The diagonal entries `σ` coincide with the Euclidean singular values of `A`, and
the Euclidean `ℓ²` operator norm of `A` equals the supremum of
`‖∑ i, ∑ j, A i j * z i * z j‖` over the closed Euclidean unit ball.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.IsTakagiFactorization`: predicate asserting that `(U, σ)` is a Takagi
  factorization of `A`, i.e., `∀ i, 0 ≤ σ i`, `Antitone σ`, and
  `A = U.1 * diagonal (fun i ↦ (σ i : ℂ)) * U.1ᵀ`.
* `PaperLib.Matrix.complexQuadFormBallSup`: supremum of `‖∑ i, ∑ j, A i j * z i * z j‖` over
  `z` in `Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1`.

## Main results

* `PaperLib.Matrix.isTakagiFactorization_iff`, `PaperLib.Matrix.IsTakagiFactorization.nonneg`,
  `PaperLib.Matrix.IsTakagiFactorization.antitone`, `PaperLib.Matrix.IsTakagiFactorization.eq`:
  equivalence and projection API for `PaperLib.Matrix.IsTakagiFactorization`.
* `PaperLib.Matrix.IsTakagiFactorization.isSymm`,
  `PaperLib.Matrix.IsTakagiFactorization.singularValues_eq`,
  `PaperLib.Matrix.IsTakagiFactorization.unique_singularValues`: symmetry of Takagi-factorizable
  matrices, identification of `σ` with `(toEuclideanLin A).singularValues`, and uniqueness of `σ`.
* `PaperLib.Matrix.exists_takagiFactorization`,
  `PaperLib.Matrix.isSymm_iff_exists_takagiFactorization`,
  `PaperLib.Matrix.exists_unitary_mul_diagonal_mul_transpose_antitone_of_isSymm`,
  `PaperLib.Matrix.exists_unitary_mul_diagonal_mul_transpose_of_isSymm`,
  `PaperLib.Matrix.isSymm_iff_exists_unitary_mul_diagonal_mul_transpose`: existence of a Takagi
  factorization for every complex symmetric matrix (on `Fin d` and on arbitrary finite index types)
  and full equivalence with `A.IsSymm`.
* `PaperLib.Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_transpose`,
  `PaperLib.Matrix.IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose`,
  `PaperLib.Matrix.IsSymm.exists_unitary_mul_mul_transpose_iff_singularValues_eq`,
  `PaperLib.Matrix.IsSymm.eq_sum_takagi_vecMulVec`: singular-value identification, unitary
  transpose-congruence orbit classification by singular values, and symmetric outer-product
  expansion `A = ∑ i, s i • vecMulVec (v i) (v i)`.
* `PaperLib.Matrix.IsTakagiFactorization.opNorm_toEuclideanLin_eq`,
  `PaperLib.Matrix.IsTakagiFactorization.opNorm_toEuclideanCLM_eq`,
  `PaperLib.Matrix.complexQuadFormBallSup_le_opNorm_toEuclideanLin`,
  `PaperLib.Matrix.complexQuadFormBallSup_nonneg`,
  `PaperLib.Matrix.opNorm_toEuclideanLin_eq_complexQuadFormBallSup`,
  `PaperLib.Matrix.opNorm_toEuclideanCLM_eq_complexQuadFormBallSup`: equality of the Euclidean
  `ℓ²` operator norm of a complex symmetric matrix and `PaperLib.Matrix.complexQuadFormBallSup A`.
* `PaperLib.Matrix.exists_takagiFactorization_swap_fin_two`,
  `PaperLib.Matrix.exists_takagiFactorization_rankOne_fin_two`,
  `PaperLib.Matrix.not_exists_takagiFactorization_jordan_fin_two`: concrete `2 × 2` factorizations
  and symmetry-sharpness Jordan counterexample.

## References

* T. Takagi, *On an algebraic problem related to an analytic theorem of Carathéodory and Fejér
  and on an allied theorem of Landau*, Japan. J. Math. **1** (1924), 83–93; reprinted in
  *The Collected Papers of Teiji Takagi*, Springer, 1990, doi:10.1007/978-4-431-54995-6_19.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd edition, Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer, 1997,
  ISBN 978-0-387-94846-1, doi:10.1007/978-1-4612-0653-8.
* A. Bunse-Gerstner and W. B. Gragg, *Singular value decompositions of complex symmetric
  matrices*, J. Comput. Appl. Math. **21** (1988), 41–54, doi:10.1016/0377-0427(88)90386-x.
* D. C. Youla, *A normal form for a matrix under the unitary congruence group*, Canad. J. Math.
  **13** (1961), 694–704, doi:10.4153/cjm-1961-059-8.
* B. D. Craven, *Complex symmetric matrices*, J. Austral. Math. Soc. **10** (1969), 341–354,
  doi:10.1017/s1446788700007588.
* R. A. Horn and V. V. Sergeichuk, *Canonical forms for unitary congruence and \*congruence*,
  Linear Multilinear Algebra **57** (2008), 777–815, doi:10.1080/03081080802079309.
* Soumyadip Dey, Rajeev Gupta, Surjit Kumar, *von Neumann Inequality for a class of Doubly
  Contractive Weighted Shifts*, arXiv:2604.06978 (2026) (source licensed under CC BY 4.0).

## Tags

matrix, complex symmetric, Takagi factorization, Autonne-Takagi, singular values, operator norm
-/

public section

open Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Definition and Basic Properties of Takagi Factorization -/

/-- A unitary matrix `U : Matrix.unitaryGroup (Fin d) ℂ` and a tuple `σ : Fin d → ℝ` form a
*Takagi factorization* of `A : Matrix (Fin d) (Fin d) ℂ` if `0 ≤ σ i` for all `i`, `σ` is
antitone, and `A = U.1 * diagonal (fun i ↦ (σ i : ℂ)) * U.1ᵀ`. -/
@[expose]
def IsTakagiFactorization {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (U : unitaryGroup (Fin d) ℂ) (σ : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
    A = U.val * diagonal (fun i ↦ (σ i : ℂ)) * U.valᵀ

/-- Characterization of `PaperLib.Matrix.IsTakagiFactorization`. -/
@[grind =]
theorem isTakagiFactorization_iff {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ} :
    IsTakagiFactorization A U σ ↔
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        A = U.val * diagonal (fun i ↦ (σ i : ℂ)) * U.valᵀ :=
  Iff.rfl

/-- Every singular value entry `σ i` in a Takagi factorization is nonnegative. -/
theorem IsTakagiFactorization.nonneg {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) (i : Fin d) : 0 ≤ σ i :=
  h.1 i

/-- The singular value tuple `σ` in a Takagi factorization is antitone (nonincreasing). -/
theorem IsTakagiFactorization.antitone {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) : Antitone σ :=
  h.2.1

/-- Matrix identity `A = U * diagonal (ofReal ∘ σ) * Uᵀ` of a Takagi factorization. -/
theorem IsTakagiFactorization.eq {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) :
    A = U.val * diagonal (fun i ↦ (σ i : ℂ)) * U.valᵀ :=
  h.2.2

/-- Every matrix admitting a Takagi factorization is complex symmetric (`Aᵀ = A`). -/
theorem IsTakagiFactorization.isSymm {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) : A.IsSymm := by
  rw [IsSymm, h.eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    _root_.Matrix.mul_assoc]

/-- The diagonal entries of any Takagi factorization coincide with the singular values of `A`. -/
theorem IsTakagiFactorization.singularValues_eq {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) (i : Fin d) :
    (toEuclideanLin A).singularValues i = σ i :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    A σ h.nonneg h.antitone U ⟨U.valᵀ, transpose_mem_unitaryGroup_iff.mpr U.property⟩ h.eq i

/-- The nonnegative antitone diagonal tuple `σ` in a Takagi factorization is unique. -/
theorem IsTakagiFactorization.unique_singularValues {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U₁ U₂ : unitaryGroup (Fin d) ℂ} {σ₁ σ₂ : Fin d → ℝ}
    (h₁ : IsTakagiFactorization A U₁ σ₁) (h₂ : IsTakagiFactorization A U₂ σ₂) :
    σ₁ = σ₂ := by
  funext i
  rw [← h₁.singularValues_eq i, h₂.singularValues_eq i]

/-- The Euclidean `ℓ²` operator norm of a Takagi-factorized matrix equals its leading Takagi
singular value `σ 0` when `0 < d`, and `0` when `d = 0`. -/
theorem IsTakagiFactorization.opNorm_toEuclideanLin_eq {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ =
      if hd : 0 < d then σ ⟨0, hd⟩ else 0 := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  split_ifs with hd
  · exact h.singularValues_eq ⟨0, hd⟩
  · have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) ≤ 0 := by simp [Nat.not_lt.mp hd]
    exact (toEuclideanLin A).singularValues_of_finrank_le hle

/-- Equivalent form of `PaperLib.Matrix.IsTakagiFactorization.opNorm_toEuclideanLin_eq` stated on
`Matrix.toEuclideanCLM A`. -/
theorem IsTakagiFactorization.opNorm_toEuclideanCLM_eq {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {U : unitaryGroup (Fin d) ℂ} {σ : Fin d → ℝ}
    (h : IsTakagiFactorization A U σ) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A‖ =
      if hd : 0 < d then σ ⟨0, hd⟩ else 0 :=
  h.opNorm_toEuclideanLin_eq

/-! ### 2. Antilinear Involution on Positive Eigenspaces and Existence of Takagi Factorization -/

section Existence

private def conjMulVec {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : Fin d → ℂ :=
  star (A *ᵥ v)

private lemma conjMulVec_add {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) (v w : Fin d → ℂ) :
    conjMulVec A (v + w) = conjMulVec A v + conjMulVec A w := by
  simp [conjMulVec, mulVec_add]

private lemma conjMulVec_smul {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (v : Fin d → ℂ) :
    conjMulVec A (c • v) = star c • conjMulVec A v := by
  simp [conjMulVec, mulVec_smul]

private lemma conjTranspose_mulVec_of_isSymm {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (v : Fin d → ℂ) :
    Aᴴ *ᵥ v = star (A *ᵥ star v) := by
  ext i
  simp only [mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  rw [hij]

private lemma conjMulVec_conjMulVec_of_isSymm {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (v : Fin d → ℂ) :
    conjMulVec A (conjMulVec A v) = (Aᴴ * A) *ᵥ v := by
  rw [conjMulVec, conjMulVec, ← conjTranspose_mulVec_of_isSymm hA, mulVec_mulVec]

private lemma conjTranspose_mul_self_mulVec_conjMulVec {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (v : Fin d → ℂ) :
    (Aᴴ * A) *ᵥ conjMulVec A v = conjMulVec A ((Aᴴ * A) *ᵥ v) := by
  calc (Aᴴ * A) *ᵥ conjMulVec A v
      = conjMulVec A (conjMulVec A (conjMulVec A v)) :=
        (conjMulVec_conjMulVec_of_isSymm hA (conjMulVec A v)).symm
    _ = conjMulVec A ((Aᴴ * A) *ᵥ v) := by
        rw [conjMulVec_conjMulVec_of_isSymm hA v]

private def conjEuclidOp {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (conjMulVec A (WithLp.ofLp v))

private lemma conjEuclidOp_add {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (v w : EuclideanSpace ℂ (Fin d)) :
    conjEuclidOp A (v + w) = conjEuclidOp A v + conjEuclidOp A w := by
  ext i
  exact congrFun (conjMulVec_add A (WithLp.ofLp v) (WithLp.ofLp w)) i

private lemma conjEuclidOp_smul {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    conjEuclidOp A (c • v) = star c • conjEuclidOp A v := by
  ext i
  exact congrFun (conjMulVec_smul A c (WithLp.ofLp v)) i

private lemma conjEuclidOp_conjEuclidOp {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (v : EuclideanSpace ℂ (Fin d)) :
    conjEuclidOp A (conjEuclidOp A v) = toEuclideanLin (Aᴴ * A) v := by
  ext i
  exact congrFun (conjMulVec_conjMulVec_of_isSymm hA (WithLp.ofLp v)) i

private lemma toEuclideanLin_conjEuclidOp {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (v : EuclideanSpace ℂ (Fin d)) :
    toEuclideanLin (Aᴴ * A) (conjEuclidOp A v) = conjEuclidOp A (toEuclideanLin (Aᴴ * A) v) := by
  ext i
  exact congrFun (conjTranspose_mul_self_mulVec_conjMulVec hA (WithLp.ofLp v)) i

private lemma inner_conjEuclidOp {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪conjEuclidOp A v, conjEuclidOp A w⟫_ℂ = ⟪w, toEuclideanLin (Aᴴ * A) v⟫_ℂ := by
  simp only [PiLp.inner_apply, conjEuclidOp, conjMulVec, Pi.star_apply, RCLike.inner_apply,
    ← Complex.star_def, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, star_sum, star_mul',
    star_star, conjTranspose_apply, _root_.Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma eigenvalue_conjTranspose_mul_self_nonneg {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (toEuclideanLin (Aᴴ * A)) μ) :
    0 ≤ μ.re ∧ (μ.re : ℂ) = μ := by
  have hT : (toEuclideanLin (Aᴴ * A)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A)
  have hreal : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self hμ)
  refine ⟨?_, hreal⟩
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hpsd : 0 ≤ Complex.re (star (WithLp.ofLp v) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp v)) := by
    have hnorm : Complex.re (star (WithLp.ofLp v) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp v)) =
        ‖toEuclideanLin A v‖ ^ 2 := by
      have h1 : ⟪toEuclideanLin A v, toEuclideanLin A v⟫_ℂ =
          star (WithLp.ofLp v) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp v) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply,
          star_mulVec]
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
      rw [← h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hnorm]
    exact sq_nonneg _
  have hinner : ⟪v, toEuclideanLin (Aᴴ * A) v⟫_ℂ =
      star (WithLp.ofLp v) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have heig : ⟪v, toEuclideanLin (Aᴴ * A) v⟫_ℂ = μ * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hv_mem, inner_smul_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hre : (⟪v, toEuclideanLin (Aᴴ * A) v⟫_ℂ).re = μ.re * ‖v‖ ^ 2 := by
    rw [heig, ← hreal]
    norm_cast
  rw [← hinner, hre] at hpsd
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  exact nonneg_of_mul_nonneg_left hpsd hnorm_pos

/-- On a positive eigenspace `E_μ` (`0 < μ.re`) of `Aᴴ * A`, construct a `ℂ`-orthonormal basis
`(b_k)` whose elements satisfy `A *ᵥ b_k = √(μ.re) • star (b_k)`. -/
private noncomputable def posEigenspaceTakagiBasis {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (μ : ℂ) (hμ_pos : 0 < μ.re) (hμ_real : (μ.re : ℂ) = μ) :
    { b : OrthonormalBasis
        (Fin (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ)))
        ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ) //
      ∀ k, A *ᵥ WithLp.ofLp ((b k : Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ) :
          EuclideanSpace ℂ (Fin d)) =
        (Real.sqrt μ.re : ℂ) •
          star (WithLp.ofLp ((b k : Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ) :
            EuclideanSpace ℂ (Fin d))) } := by
  let V := Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ
  let σ : ℝ := Real.sqrt μ.re
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hμ_pos
  have hσ_sq : σ ^ 2 = μ.re := Real.sq_sqrt hμ_pos.le
  have hσ_sq_c : (σ : ℂ) ^ 2 = μ := by
    calc (σ : ℂ) ^ 2 = ((σ ^ 2 : ℝ) : ℂ) := by norm_cast
      _ = (μ.re : ℂ) := by rw [hσ_sq]
      _ = μ := hμ_real
  have hinv_mul : ((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * μ = 1 := by
    rw [← hσ_sq_c, sq]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    field_simp [hσc]
  have hstar_inv : starRingEnd ℂ ((σ : ℂ)⁻¹) = (σ : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  -- Step 1: Antilinear isometric involution `J : V →ₗ[ℝ] V` from `v ↦ σ⁻¹ • conjEuclidOp A v`.
  have hJ₀_mem : ∀ v : V, conjEuclidOp A (v : EuclideanSpace ℂ (Fin d)) ∈ V := by
    intro v
    rw [Module.End.mem_eigenspace_iff]
    have hv : toEuclideanLin (Aᴴ * A) (v : EuclideanSpace ℂ (Fin d)) =
        μ • (v : EuclideanSpace ℂ (Fin d)) :=
      Module.End.mem_eigenspace_iff.mp v.property
    rw [toEuclideanLin_conjEuclidOp hA, hv, conjEuclidOp_smul, ← hμ_real, Complex.star_def,
      Complex.conj_ofReal]
  let J : V →ₗ[ℝ] V :=
    { toFun := fun v ↦ ⟨(σ : ℂ)⁻¹ • conjEuclidOp A (v : EuclideanSpace ℂ (Fin d)),
        V.smul_mem _ (hJ₀_mem v)⟩
      map_add' := fun v w ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, conjEuclidOp_add, smul_add]
      map_smul' := fun r v ↦ by
        apply Subtype.ext
        have h1 : ((r • v : V) : EuclideanSpace ℂ (Fin d)) =
            (r : ℂ) • (v : EuclideanSpace ℂ (Fin d)) := rfl
        simp only [RingHom.id_apply, h1, conjEuclidOp_smul, Complex.star_def, Complex.conj_ofReal]
        exact smul_comm (σ : ℂ)⁻¹ (r : ℂ) _ }
  have hJ_invol : ∀ v : V, J (J v) = v := by
    intro v
    apply Subtype.ext
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, conjEuclidOp_smul,
      conjEuclidOp_conjEuclidOp hA]
    have hv : toEuclideanLin (Aᴴ * A) (v : EuclideanSpace ℂ (Fin d)) =
        μ • (v : EuclideanSpace ℂ (Fin d)) :=
      Module.End.mem_eigenspace_iff.mp v.property
    rw [hv, Complex.star_def, hstar_inv, smul_smul, smul_smul, hinv_mul, one_smul]
  have hJ_c : ∀ (c : ℂ) (v : V), J (c • v) = star c • J v := by
    intro c v
    apply Subtype.ext
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, conjEuclidOp_smul]
    exact smul_comm (σ : ℂ)⁻¹ (star c) _
  have hJ_inner : ∀ v w : V,
      ⟪(J v : EuclideanSpace ℂ (Fin d)), (J w : EuclideanSpace ℂ (Fin d))⟫_ℂ =
        ⟪(w : EuclideanSpace ℂ (Fin d)), (v : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
    intro v w
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right,
      inner_conjEuclidOp]
    have hv : toEuclideanLin (Aᴴ * A) (v : EuclideanSpace ℂ (Fin d)) =
        μ • (v : EuclideanSpace ℂ (Fin d)) :=
      Module.End.mem_eigenspace_iff.mp v.property
    rw [hv, inner_smul_right, hstar_inv]
    calc (σ : ℂ)⁻¹ * ((σ : ℂ)⁻¹ * (μ * ⟪(w : EuclideanSpace ℂ (Fin d)), v⟫_ℂ))
        = (((σ : ℂ)⁻¹ * (σ : ℂ)⁻¹) * μ) * ⟪(w : EuclideanSpace ℂ (Fin d)), v⟫_ℂ := by ring
      _ = ⟪(w : EuclideanSpace ℂ (Fin d)), v⟫_ℂ := by rw [hinv_mul, one_mul]
  -- Step 2: Real fixed-point subspace `Vplus ≤ EuclideanSpace ℂ (Fin d)` and `ℝ`-linear
  -- splitting `Vplus × Vplus ≃ₗ[ℝ] V`, giving `finrank ℝ Vplus = finrank ℂ V`.
  let Vplus : Submodule ℝ (EuclideanSpace ℂ (Fin d)) :=
    { carrier := {x | x ∈ V ∧ (σ : ℂ)⁻¹ • conjEuclidOp A x = x}
      zero_mem' := ⟨V.zero_mem, by simp [conjEuclidOp, conjMulVec]⟩
      add_mem' := fun {x y} ⟨hxV, hxJ⟩ ⟨hyV, hyJ⟩ ↦
        ⟨V.add_mem hxV hyV, by rw [conjEuclidOp_add, smul_add, hxJ, hyJ]⟩
      smul_mem' := fun r {x} ⟨hxV, hxJ⟩ ↦ by
        refine ⟨V.smul_mem (r : ℂ) hxV, ?_⟩
        change (σ : ℂ)⁻¹ • conjEuclidOp A ((r : ℂ) • x) = (r : ℂ) • x
        rw [conjEuclidOp_smul, Complex.star_def, Complex.conj_ofReal, smul_comm, hxJ] }
  have hmem_Vplus : ∀ x : V, (x : EuclideanSpace ℂ (Fin d)) ∈ Vplus ↔ J x = x := by
    intro x
    constructor
    · intro ⟨_, hxJ⟩
      exact Subtype.ext hxJ
    · intro hxJ
      exact ⟨x.property, congrArg Subtype.val hxJ⟩
  let φ : (Vplus × Vplus) →ₗ[ℝ] V :=
    { toFun := fun p ↦ ⟨p.1.val, p.1.property.1⟩ + Complex.I • ⟨p.2.val, p.2.property.1⟩
      map_add' := fun p q ↦ by
        apply Subtype.ext
        change (p.1.val + q.1.val) + Complex.I • (p.2.val + q.2.val) =
          (p.1.val + Complex.I • p.2.val) + (q.1.val + Complex.I • q.2.val)
        module
      map_smul' := fun r p ↦ by
        apply Subtype.ext
        change ((r : ℂ) • p.1.val + Complex.I • ((r : ℂ) • p.2.val)) =
          (r : ℂ) • (p.1.val + Complex.I • p.2.val)
        module }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨x, hxV, hxJ⟩, ⟨y, hyV, hyJ⟩⟩ hp
    rw [LinearMap.mem_ker] at hp
    change (⟨x, hxV⟩ : V) + Complex.I • (⟨y, hyV⟩ : V) = 0 at hp
    have hxJ' : J ⟨x, hxV⟩ = ⟨x, hxV⟩ := Subtype.ext hxJ
    have hyJ' : J ⟨y, hyV⟩ = ⟨y, hyV⟩ := Subtype.ext hyJ
    have hJp : J ((⟨x, hxV⟩ : V) + Complex.I • (⟨y, hyV⟩ : V)) = 0 := by rw [hp, map_zero]
    rw [map_add, hJ_c, Complex.star_def, Complex.conj_I, hxJ', hyJ'] at hJp
    have hx2 : (2 : ℂ) • (⟨x, hxV⟩ : V) = 0 := by
      calc (2 : ℂ) • (⟨x, hxV⟩ : V)
          = ((⟨x, hxV⟩ : V) + Complex.I • (⟨y, hyV⟩ : V)) +
              ((⟨x, hxV⟩ : V) + -Complex.I • (⟨y, hyV⟩ : V)) := by module
        _ = 0 := by rw [hp, hJp, add_zero]
    have hy2 : (2 * Complex.I : ℂ) • (⟨y, hyV⟩ : V) = 0 := by
      calc (2 * Complex.I : ℂ) • (⟨y, hyV⟩ : V)
          = ((⟨x, hxV⟩ : V) + Complex.I • (⟨y, hyV⟩ : V)) -
              ((⟨x, hxV⟩ : V) + -Complex.I • (⟨y, hyV⟩ : V)) := by module
        _ = 0 := by rw [hp, hJp, sub_zero]
    have hx0 : (⟨x, hxV⟩ : V) = 0 := (smul_eq_zero.mp hx2).resolve_left (by norm_num)
    have hy0 : (⟨y, hyV⟩ : V) = 0 :=
      (smul_eq_zero.mp hy2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hx0' : x = 0 := congrArg Subtype.val hx0
    have hy0' : y = 0 := congrArg Subtype.val hy0
    subst hx0'
    subst hy0'
    rfl
  have hφ_surj : Function.Surjective φ := by
    intro v
    let c₂ : ℂ := ((2 : ℝ)⁻¹ : ℂ) * (-Complex.I)
    let u₁ : V := (2 : ℝ)⁻¹ • (v + J v)
    let u₂ : V := c₂ • (v - J v)
    have hu₁ : (u₁ : EuclideanSpace ℂ (Fin d)) ∈ Vplus := by
      rw [hmem_Vplus]
      simp only [u₁, map_smul, map_add, hJ_invol, add_comm]
    have hu₂ : (u₂ : EuclideanSpace ℂ (Fin d)) ∈ Vplus := by
      rw [hmem_Vplus]
      have hstar_c₂ : star c₂ = -c₂ := by simp [c₂]
      dsimp only [u₂]
      rw [hJ_c, hstar_c₂, map_sub, hJ_invol]
      module
    refine ⟨⟨⟨u₁.val, hu₁⟩, ⟨u₂.val, hu₂⟩⟩, ?_⟩
    apply Subtype.ext
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u₁, u₂]
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul_of_tower]
    change (2 : ℝ)⁻¹ • (v.val + (J v).val) + Complex.I • (c₂ • (v.val - (J v).val)) = v.val
    calc (2 : ℝ)⁻¹ • (v.val + (J v).val) + Complex.I • (c₂ • (v.val - (J v).val))
        = ((2 : ℝ)⁻¹ : ℂ) • (v.val + (J v).val) +
            (((2 : ℝ)⁻¹ : ℂ) * (-(Complex.I * Complex.I))) • (v.val - (J v).val) := by
          rw [← algebraMap_smul ℂ]
          dsimp only [c₂]
          module
      _ = v.val := by
          rw [Complex.I_mul_I]
          norm_num
          module
  have hfin_prod : Module.finrank ℝ (Vplus × Vplus) = Module.finrank ℝ V :=
    (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq
  have hfin_complex : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex] at hmul
    exact hmul.symm
  have hfin_eq : Module.finrank ℝ Vplus = Module.finrank ℂ V := by
    rw [Module.finrank_prod] at hfin_prod
    omega
  -- Step 3: Lift an `ℝ`-orthonormal basis `bR` of `Vplus` to a `ℂ`-orthonormal family `w` in `V`.
  let bR := (stdOrthonormalBasis ℝ Vplus).reindex (finCongr hfin_eq)
  let w : Fin (Module.finrank ℂ V) → V := fun k ↦ ⟨(bR k).val, (bR k).property.1⟩
  have hw_J : ∀ k, J (w k) = w k := fun k ↦ (hmem_Vplus (w k)).mp (bR k).property
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro a b
    have hconj : star ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ =
        ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
      calc star ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ
          = ⟪(w b : EuclideanSpace ℂ (Fin d)), (w a : EuclideanSpace ℂ (Fin d))⟫_ℂ :=
            inner_conj_symm _ _
        _ = ⟪(J (w a) : EuclideanSpace ℂ (Fin d)), (J (w b) : EuclideanSpace ℂ (Fin d))⟫_ℂ :=
            (hJ_inner (w a) (w b)).symm
        _ = ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
            rw [hw_J a, hw_J b]
    have hre_c : (RCLike.re ⟪(w a : EuclideanSpace ℂ (Fin d)),
        (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ : ℂ) =
        ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ :=
      Complex.conj_eq_iff_re.mp hconj
    have hinner_real : RCLike.re ⟪(w a : EuclideanSpace ℂ (Fin d)),
        (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ = ⟪bR a, bR b⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [PiLp.inner_apply, map_sum]
      rfl
    change ⟪(w a : EuclideanSpace ℂ (Fin d)), (w b : EuclideanSpace ℂ (Fin d))⟫_ℂ = _
    rw [← hre_c, hinner_real, orthonormal_iff_ite.mp bR.orthonormal a b]
    split_ifs <;> simp
  -- Step 4: Promote `w` to a `ℂ`-orthonormal basis of `V` satisfying `A *ᵥ bC k = σ • star (bC k)`.
  by_cases hdim : Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ) = 0
  · refine ⟨stdOrthonormalBasis ℂ V, fun k ↦ ?_⟩
    exact Fin.elim0 (hdim ▸ k)
  · have : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
    let b0 := basisOfLinearIndependentOfCardEqFinrank hw_orth.linearIndependent (Fintype.card_fin _)
    have hb0_orth : Orthonormal ℂ b0 := by
      simpa [b0, coe_basisOfLinearIndependentOfCardEqFinrank] using hw_orth
    let bC : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := b0.toOrthonormalBasis hb0_orth
    refine ⟨bC, fun k ↦ ?_⟩
    have hbC : bC k = w k := by
      simp [bC, b0, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hJk : J (bC k) = bC k := by rw [hbC]; exact hw_J k
    have hJk_val : (σ : ℂ)⁻¹ • conjEuclidOp A (bC k : EuclideanSpace ℂ (Fin d)) =
        (bC k : EuclideanSpace ℂ (Fin d)) :=
      congrArg Subtype.val hJk
    have hstar_mul : star (A *ᵥ WithLp.ofLp (bC k : EuclideanSpace ℂ (Fin d))) =
        (σ : ℂ) • WithLp.ofLp (bC k : EuclideanSpace ℂ (Fin d)) := by
      have h1 := congrArg (fun z ↦ WithLp.ofLp ((σ : ℂ) • z)) hJk_val
      simp only [WithLp.ofLp_smul, conjEuclidOp, conjMulVec] at h1
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
      rw [smul_smul, mul_inv_cancel₀ hσc, one_smul] at h1
      exact h1
    have h2 := congrArg star hstar_mul
    simpa only [star_star, star_smul, Complex.star_def, Complex.conj_ofReal] using h2

private noncomputable def eigenspaceTakagiData {d : ℕ} {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᵀ = A) (μ : Module.End.Eigenvalues (toEuclideanLin (Aᴴ * A))) :
    { p : ℝ × OrthonormalBasis
        (Fin (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val)))
        ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val) //
      0 ≤ p.1 ∧
      ∀ k, A *ᵥ WithLp.ofLp ((p.2 k : Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val) :
          EuclideanSpace ℂ (Fin d)) =
        (p.1 : ℂ) •
          star (WithLp.ofLp ((p.2 k : Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val) :
            EuclideanSpace ℂ (Fin d))) } := by
  let E := Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val
  have ⟨hnonneg, hreal⟩ :=
    eigenvalue_conjTranspose_mul_self_nonneg A
      (show Module.End.HasEigenvalue (toEuclideanLin (Aᴴ * A)) μ.val from μ.property)
  by_cases hzero : μ.val.re = 0
  · refine ⟨⟨0, stdOrthonormalBasis ℂ E⟩, le_rfl, fun k ↦ ?_⟩
    simp only [Complex.ofReal_zero, zero_smul]
    let u : EuclideanSpace ℂ (Fin d) := (stdOrthonormalBasis ℂ E k : EuclideanSpace ℂ (Fin d))
    have hu_eig : toEuclideanLin (Aᴴ * A) u = μ.val • u :=
      Module.End.mem_eigenspace_iff.mp (stdOrthonormalBasis ℂ E k).property
    have hμ0 : μ.val = 0 := by rw [← hreal, hzero, Complex.ofReal_zero]
    have hnorm_sq : ‖conjEuclidOp A u‖ ^ 2 = 0 := by
      have h1 : (‖conjEuclidOp A u‖ ^ 2 : ℂ) = ⟪conjEuclidOp A u, conjEuclidOp A u⟫_ℂ :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (conjEuclidOp A u)).symm
      rw [inner_conjEuclidOp, hu_eig, hμ0, zero_smul, inner_zero_right] at h1
      exact_mod_cast h1
    have hconj0 : conjEuclidOp A u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hstar0 : star (A *ᵥ WithLp.ofLp u) = 0 := congrArg WithLp.ofLp hconj0
    simpa using congrArg star hstar0
  · have hpos : 0 < μ.val.re := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    let res := posEigenspaceTakagiBasis hA μ.val hpos hreal
    exact ⟨⟨Real.sqrt μ.val.re, res.val⟩, Real.sqrt_nonneg _, res.property⟩

private lemma unitaryGroup_and_takagi_eq_of_takagiCols {d : ℕ}
    {A : _root_.Matrix (Fin d) (Fin d) ℂ}
    {u : Fin d → EuclideanSpace ℂ (Fin d)} {σ : Fin d → ℝ}
    (hu_orth : Orthonormal ℂ u)
    (hu_mulVec : ∀ j, A *ᵥ WithLp.ofLp (u j) = (σ j : ℂ) • star (WithLp.ofLp (u j))) :
    let U_mat : _root_.Matrix (Fin d) (Fin d) ℂ :=
      _root_.Matrix.of fun i j ↦ star (WithLp.ofLp (u j) i)
    U_mat ∈ unitaryGroup (Fin d) ℂ ∧
      A = U_mat * diagonal (fun i ↦ (σ i : ℂ)) * U_matᵀ := by
  intro U_mat
  have hU_mem : U_mat ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext j k
    simp only [_root_.Matrix.mul_apply, conjTranspose_apply, U_mat, of_apply, star_star]
    have hinner :
        ⟪u k, u j⟫_ℂ = ∑ i : Fin d, star (WithLp.ofLp (u k) i) * WithLp.ofLp (u j) i := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hjk :
        (∑ i : Fin d, WithLp.ofLp (u j) i * star (WithLp.ofLp (u k) i)) = ⟪u k, u j⟫_ℂ := by
      rw [hinner]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hjk, orthonormal_iff_ite.mp hu_orth k j, _root_.Matrix.one_apply]
    simp only [eq_comm]
  refine ⟨hU_mem, ?_⟩
  ext i k
  simp only [_root_.Matrix.mul_apply, diagonal_apply, transpose_apply, U_mat, of_apply]
  have hstep1 :
      (∑ x : Fin d, (∑ x_1 : Fin d, star (WithLp.ofLp (u x_1) i) *
        (if x_1 = x then (σ x_1 : ℂ) else 0)) * star (WithLp.ofLp (u x) k)) =
      ∑ j : Fin d, ((σ j : ℂ) * star (WithLp.ofLp (u j) i)) * star (WithLp.ofLp (u j) k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro x _ hx; simp only [hx, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hstep1]
  have hstep2 : ∀ j : Fin d, (σ j : ℂ) * star (WithLp.ofLp (u j) i) =
      ∑ l : Fin d, A i l * WithLp.ofLp (u j) l := fun j ↦ by
    simpa [mulVec, dotProduct] using (congrFun (hu_mulVec j) i).symm
  simp_rw [hstep2, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrow : ∀ l : Fin d, (∑ j : Fin d, WithLp.ofLp (u j) l * star (WithLp.ofLp (u j) k)) =
      (U_mat * U_matᴴ) k l := fun l ↦ by
    simp only [_root_.Matrix.mul_apply, conjTranspose_apply, U_mat, of_apply, star_star]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hstep3 : ∀ l : Fin d,
      (∑ j : Fin d, A i l * WithLp.ofLp (u j) l * star (WithLp.ofLp (u j) k)) =
      A i l * (U_mat * U_matᴴ) k l := fun l ↦ by
    rw [← hrow l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hstep3]
  rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU_mem]
  simp only [_root_.Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, mul_one]
  · intro l _ hl; simp only [Ne.symm hl, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Autonne–Takagi factorization**: every complex symmetric matrix `A : Matrix (Fin d) (Fin d) ℂ`
(`Aᵀ = A`) factors as `A = U * diagonal σ * Uᵀ` with `U` unitary and `σ` nonnegative and
nonincreasing (`Antitone σ`). -/
theorem exists_takagiFactorization {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) (hA : Aᵀ = A) :
    ∃ (U : unitaryGroup (Fin d) ℂ) (σ : Fin d → ℝ), IsTakagiFactorization A U σ := by
  -- Step 1: Decompose `ℂ^d` into pairwise orthogonal eigenspaces of `Aᴴ * A`.
  have hT : (toEuclideanLin (Aᴴ * A)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A)
  let I := Σ μ : Module.End.Eigenvalues (toEuclideanLin (Aᴴ * A)),
    Fin (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (Aᴴ * A)) μ.val))
  have hcard : Fintype.card I = d := by
    have hfin := hT.diagonalization.toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace, Fintype.card_fin, (WithLp.linearEquiv 2 ℂ _).finrank_eq,
      Module.finrank_pi_fintype] at hfin
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hfin.symm
  let e : Fin d ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  -- Step 2: Concatenate Takagi orthonormal bases across eigenspaces and sort `σ` nonincreasingly.
  let u_raw : I → EuclideanSpace ℂ (Fin d) := fun p ↦
    ((eigenspaceTakagiData hA p.1).val.2 p.2 : EuclideanSpace ℂ (Fin d))
  let d_raw : I → ℝ := fun p ↦ (eigenspaceTakagiData hA p.1).val.1
  have hu_raw_orth : Orthonormal ℂ u_raw := by
    rw [orthonormal_iff_ite]
    rintro ⟨μ₁, k₁⟩ ⟨μ₂, k₂⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ
      change ⟪(eigenspaceTakagiData hA μ₁).val.2 k₁, (eigenspaceTakagiData hA μ₁).val.2 k₂⟫_ℂ =
        if (⟨μ₁, k₁⟩ : I) = ⟨μ₁, k₂⟩ then 1 else 0
      rw [orthonormal_iff_ite.mp (eigenspaceTakagiData hA μ₁).val.2.orthonormal]
      by_cases hk : k₁ = k₂
      · subst hk; simp only [↓reduceIte]
      · have hne : (⟨μ₁, k₁⟩ : I) ≠ ⟨μ₁, k₂⟩ :=
          fun h ↦ hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · have horth := hT.orthogonalFamily_eigenspaces' hμ
        ((eigenspaceTakagiData hA μ₁).val.2 k₁) ((eigenspaceTakagiData hA μ₂).val.2 k₂)
      change ⟪((eigenspaceTakagiData hA μ₁).val.2 k₁ : EuclideanSpace ℂ (Fin d)),
        ((eigenspaceTakagiData hA μ₂).val.2 k₂ : EuclideanSpace ℂ (Fin d))⟫_ℂ =
        if (⟨μ₁, k₁⟩ : I) = ⟨μ₂, k₂⟩ then 1 else 0
      have hne : (⟨μ₁, k₁⟩ : I) ≠ ⟨μ₂, k₂⟩ := fun h ↦ hμ (congrArg Sigma.fst h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact horth
  let u₀ : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ u_raw (e j)
  let d₀ : Fin d → ℝ := fun j ↦ d_raw (e j)
  let perm : Equiv.Perm (Fin d) := Tuple.sortDesc d₀
  let σ : Fin d → ℝ := d₀ ∘ perm
  let u : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ u₀ (perm j)
  have hu_orth : Orthonormal ℂ u := (hu_raw_orth.comp e e.injective).comp perm perm.injective
  have hσ_nonneg : ∀ j, 0 ≤ σ j := fun j ↦ (eigenspaceTakagiData hA (e (perm j)).1).property.1
  have hσ_anti : Antitone σ := Tuple.antitone_sortDesc d₀
  have hu_mulVec : ∀ j, A *ᵥ WithLp.ofLp (u j) = (σ j : ℂ) • star (WithLp.ofLp (u j)) :=
    fun j ↦ (eigenspaceTakagiData hA (e (perm j)).1).property.2 (e (perm j)).2
  -- Step 3: Form the unitary matrix `U_mat` with columns `star (u j)` and verify the congruence.
  obtain ⟨hU_mem, hA_eq⟩ := unitaryGroup_and_takagi_eq_of_takagiCols hu_orth hu_mulVec
  exact ⟨⟨_, hU_mem⟩, σ, hσ_nonneg, hσ_anti, hA_eq⟩

/-- A complex square matrix admits a Takagi factorization if and only if it is symmetric. -/
theorem isSymm_iff_exists_takagiFactorization {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    A.IsSymm ↔
      ∃ (U : unitaryGroup (Fin d) ℂ) (σ : Fin d → ℝ), IsTakagiFactorization A U σ :=
  ⟨exists_takagiFactorization A, fun ⟨_, _, h⟩ ↦ h.isSymm⟩

end Existence

/-! ### 2b. Finite-Index Extensions, Orbit Classification, and Outer-Product Expansion -/

section FiniteIndexAndOrbit

/-- Entrywise expansion of a transpose-congruence `M * diagonal d * Mᵀ`. -/
private lemma mul_diagonal_mul_transpose_apply {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (M : _root_.Matrix ι ι R) (d : ι → R) (i j : ι) :
    (M * diagonal d * Mᵀ) i j = ∑ k : ι, M i k * d k * M j k := by
  rw [_root_.Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, transpose_apply]

/-- **Autonne–Takagi factorization (sorted `Fin n` unpacked form)**: every complex symmetric
matrix `A : Matrix (Fin n) (Fin n) ℂ` factors as `A = U * diagonal s * Uᵀ` for some unitary
matrix `U : unitaryGroup (Fin n) ℂ` and nonnegative antitone real tuple `s : Fin n → ℝ`. -/
theorem exists_unitary_mul_diagonal_mul_transpose_antitone_of_isSymm {n : ℕ}
    {A : _root_.Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Antitone s ∧
      A = (U : _root_.Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
        (U : _root_.Matrix (Fin n) (Fin n) ℂ)ᵀ :=
  exists_takagiFactorization A hA.eq

/-- **Autonne–Takagi factorization (arbitrary finite index type)**: every complex symmetric matrix
`A : Matrix ι ι ℂ` over a finite index type `ι` factors as `A = U * diagonal s * Uᵀ` for some
unitary matrix `U : unitaryGroup ι ℂ` and nonnegative real tuple `s : ι → ℝ`. -/
theorem exists_unitary_mul_diagonal_mul_transpose_of_isSymm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : _root_.Matrix ι ι ℂ} (hA : A.IsSymm) :
    ∃ (U : unitaryGroup ι ℂ) (s : ι → ℝ),
      (∀ i, 0 ≤ s i) ∧
      A = (U : _root_.Matrix ι ι ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
        (U : _root_.Matrix ι ι ℂ)ᵀ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hA' : (A.submatrix e.symm e.symm).IsSymm := hA.submatrix e.symm
  obtain ⟨U₀, s₀, hs₀, -, hA₀⟩ :=
    exists_unitary_mul_diagonal_mul_transpose_antitone_of_isSymm hA'
  let U : unitaryGroup ι ℂ :=
    ⟨(U₀ : _root_.Matrix _ _ ℂ).submatrix e e, submatrix_equiv_mem_unitary.mpr U₀.property⟩
  refine ⟨U, fun i ↦ s₀ (e i), fun i ↦ hs₀ (e i), ?_⟩
  ext i j
  have hij := congrArg (fun M ↦ M (e i) (e j)) hA₀
  have hsub : (A.submatrix e.symm e.symm) (e i) (e j) = A i j := by simp
  rw [hsub, mul_diagonal_mul_transpose_apply] at hij
  rw [hij, mul_diagonal_mul_transpose_apply]
  simp only [U, submatrix_apply]
  exact (Equiv.sum_comp e (fun k ↦ (U₀ : _root_.Matrix _ _ ℂ) (e i) k * (s₀ k : ℂ) *
    (U₀ : _root_.Matrix _ _ ℂ) (e j) k)).symm

/-- A complex square matrix `A : Matrix ι ι ℂ` is symmetric if and only if it admits an
Autonne–Takagi factorization `A = U * diagonal s * Uᵀ` with `U` unitary and `s ≥ 0`. -/
theorem isSymm_iff_exists_unitary_mul_diagonal_mul_transpose {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : _root_.Matrix ι ι ℂ) :
    A.IsSymm ↔ ∃ (U : unitaryGroup ι ℂ) (s : ι → ℝ),
      (∀ i, 0 ≤ s i) ∧
      A = (U : _root_.Matrix ι ι ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
        (U : _root_.Matrix ι ι ℂ)ᵀ := by
  refine ⟨exists_unitary_mul_diagonal_mul_transpose_of_isSymm, ?_⟩
  rintro ⟨U, s, -, rfl⟩
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    _root_.Matrix.mul_assoc]

/-- In any Autonne–Takagi factorization `A = U * diagonal s * Uᵀ` with `U` unitary, `s ≥ 0`, and
`Antitone s`, the diagonal entries `s` coincide with the singular values of `A`. -/
theorem singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_transpose {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hanti : Antitone s) (U : unitaryGroup (Fin n) ℂ)
    (h : A = (U : _root_.Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i : Fin n ↦ (s i : ℂ)) *
      (U : _root_.Matrix (Fin n) (Fin n) ℂ)ᵀ)
    (i : Fin n) :
    (toEuclideanLin A).singularValues i = s i :=
  IsTakagiFactorization.singularValues_eq ⟨hs, hanti, h⟩ i

/-- **Canonical singular-value Autonne–Takagi factorization**: every complex symmetric matrix
`A : Matrix (Fin n) (Fin n) ℂ` factors as
`A = U * diagonal ((toEuclideanLin A).singularValues) * Uᵀ` for some unitary `U`. -/
theorem IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose {n : ℕ}
    {A : _root_.Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ U : unitaryGroup (Fin n) ℂ,
      A = (U : _root_.Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) *
        (U : _root_.Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  obtain ⟨U, s, hs, hanti, hA_eq⟩ :=
    exists_unitary_mul_diagonal_mul_transpose_antitone_of_isSymm hA
  have hsing : ∀ i : Fin n, (toEuclideanLin A).singularValues i = s i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_transpose A s hs hanti U hA_eq
  refine ⟨U, ?_⟩
  simpa only [hsing] using hA_eq

/-- **Unitary transpose-congruence classification of complex symmetric matrices**: two complex
symmetric matrices `A, B : Matrix ι ι ℂ` satisfy `B = U * A * Uᵀ` for some unitary matrix `U` if
and only if they have identical singular values. -/
theorem IsSymm.exists_unitary_mul_mul_transpose_iff_singularValues_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : _root_.Matrix ι ι ℂ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∃ U : unitaryGroup ι ℂ,
        B = (U : _root_.Matrix ι ι ℂ) * A * (U : _root_.Matrix ι ι ℂ)ᵀ) ↔
      (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues := by
  constructor
  · rintro ⟨U, rfl⟩
    exact (exists_unitary_mul_mul_unitary_iff_singularValues_eq A _).mp
      ⟨U, ⟨(U : _root_.Matrix ι ι ℂ)ᵀ, transpose_mem_unitaryGroup_iff.mpr U.property⟩, rfl⟩
  · intro hσ
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let A' : _root_.Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
      A.submatrix e.symm e.symm
    let B' : _root_.Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
      B.submatrix e.symm e.symm
    have hA' : A'.IsSymm := hA.submatrix e.symm
    have hB' : B'.IsSymm := hB.submatrix e.symm
    obtain ⟨X, Y, hXY⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq A B).mpr hσ
    let X' : unitaryGroup (Fin (Fintype.card ι)) ℂ :=
      ⟨(X : _root_.Matrix ι ι ℂ).submatrix e.symm e.symm,
        submatrix_equiv_mem_unitary.mpr X.property⟩
    let Y' : unitaryGroup (Fin (Fintype.card ι)) ℂ :=
      ⟨(Y : _root_.Matrix ι ι ℂ).submatrix e.symm e.symm,
        submatrix_equiv_mem_unitary.mpr Y.property⟩
    have hB'_XY : B' = (X' : _root_.Matrix _ _ ℂ) * A' * (Y' : _root_.Matrix _ _ ℂ) := by
      simp only [A', B', X', Y', submatrix_mul_equiv, ← hXY]
    have hσ' : (toEuclideanLin A').singularValues = (toEuclideanLin B').singularValues :=
      (exists_unitary_mul_mul_unitary_iff_singularValues_eq A' B').mp ⟨X', Y', hB'_XY⟩
    obtain ⟨UA, hUA⟩ := IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose hA'
    obtain ⟨UB, hUB⟩ := IsSymm.exists_unitary_mul_diagonal_singularValues_mul_transpose hB'
    rw [← hσ'] at hUB
    let m := Fintype.card ι
    let D : _root_.Matrix (Fin m) (Fin m) ℂ :=
      diagonal fun i : Fin m ↦ ((toEuclideanLin A').singularValues i : ℂ)
    have hUA_left :
        (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ * (UA : _root_.Matrix (Fin m) (Fin m) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp UA.property
    have hUAT_right :
        (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ *
          ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ = 1 := by
      rw [← transpose_mul, hUA_left, transpose_one]
    have hD_eq :
        D = (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ * A' *
          ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ := by
      calc D
          = ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ *
              (UA : _root_.Matrix (Fin m) (Fin m) ℂ)) * D *
              ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ *
                ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ) := by
            rw [hUA_left, hUAT_right, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
        _ = (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ *
              ((UA : _root_.Matrix (Fin m) (Fin m) ℂ) * D *
                (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ) *
              ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ := by
            simp only [_root_.Matrix.mul_assoc]
        _ = (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ * A' *
              ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ := by
            rw [← hUA]
    let W : unitaryGroup (Fin m) ℂ := UB * star UA
    have hW_coe :
        (W : _root_.Matrix (Fin m) (Fin m) ℂ) =
          (UB : _root_.Matrix (Fin m) (Fin m) ℂ) *
            (UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ := rfl
    have hB'_W :
        B' = (W : _root_.Matrix (Fin m) (Fin m) ℂ) * A' *
          (W : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ := by
      calc B'
          = (UB : _root_.Matrix (Fin m) (Fin m) ℂ) * D *
              (UB : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ := hUB
        _ = (UB : _root_.Matrix (Fin m) (Fin m) ℂ) *
              ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ * A' *
                ((UA : _root_.Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ) *
              (UB : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ := by rw [hD_eq]
        _ = (W : _root_.Matrix (Fin m) (Fin m) ℂ) * A' *
              (W : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ := by
            rw [hW_coe, transpose_mul]
            simp only [_root_.Matrix.mul_assoc]
    let U : unitaryGroup ι ℂ :=
      ⟨(W : _root_.Matrix (Fin m) (Fin m) ℂ).submatrix e e,
        submatrix_equiv_mem_unitary.mpr W.property⟩
    refine ⟨U, ?_⟩
    have hA_sub : A'.submatrix e e = A := by simp [A']
    have hB_sub : B'.submatrix e e = B := by simp [B']
    have hUT :
        (U : _root_.Matrix ι ι ℂ)ᵀ =
          ((W : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ).submatrix e e := rfl
    calc B
        = B'.submatrix e e := hB_sub.symm
      _ = ((W : _root_.Matrix (Fin m) (Fin m) ℂ) * A' *
            (W : _root_.Matrix (Fin m) (Fin m) ℂ)ᵀ).submatrix e e := by
          rw [hB'_W]
      _ = (U : _root_.Matrix ι ι ℂ) * A * (U : _root_.Matrix ι ι ℂ)ᵀ := by
          conv_rhs => rw [← hA_sub, hUT]
          simp only [U, submatrix_mul_equiv]

/-- **Autonne–Takagi symmetric outer-product expansion**: every complex symmetric matrix
`A : Matrix (Fin n) (Fin n) ℂ` expands as `A = ∑ i, (s i : ℂ) • vecMulVec (v i) (v i)` for
an orthonormal family of Takagi vectors `v : Fin n → Fin n → ℂ` and nonnegative antitone Takagi
values `s : Fin n → ℝ`. -/
theorem IsSymm.eq_sum_takagi_vecMulVec {n : ℕ} {A : _root_.Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) :
    ∃ (v : Fin n → Fin n → ℂ) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Antitone s ∧
      (∀ i j, ∑ r, star (v i r) * v j r = if i = j then 1 else 0) ∧
      A = ∑ i : Fin n, (s i : ℂ) • _root_.Matrix.vecMulVec (v i) (v i) := by
  obtain ⟨U, s, hs_nonneg, hs_anti, hA_eq⟩ :=
    exists_unitary_mul_diagonal_mul_transpose_antitone_of_isSymm hA
  let v : Fin n → Fin n → ℂ := fun i r ↦ (U : _root_.Matrix (Fin n) (Fin n) ℂ) r i
  refine ⟨v, s, hs_nonneg, hs_anti, ?_, ?_⟩
  · intro i j
    have hU_left :
        (U : _root_.Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : _root_.Matrix (Fin n) (Fin n) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.property
    have hij := congrArg (fun M : _root_.Matrix (Fin n) (Fin n) ℂ ↦ M i j) hU_left
    simpa only [v, _root_.Matrix.mul_apply, conjTranspose_apply, _root_.Matrix.one_apply] using hij
  · ext r c
    rw [hA_eq, mul_diagonal_mul_transpose_apply, _root_.Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, _root_.Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring

end FiniteIndexAndOrbit

/-! ### 3. Complex Quadratic Form Supremum on the Unit Ball and Operator Norm -/

section BallSupNorm

/-- Supremum of `‖∑ i, ∑ j, A i j * z i * z j‖` over `z` in the closed Euclidean unit ball
`Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1`. -/
@[expose]
noncomputable def complexQuadFormBallSup {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup ((fun z : EuclideanSpace ℂ (Fin d) ↦
    ‖∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j‖) '' Metric.closedBall 0 1)

/-- Definitional unfolding of `PaperLib.Matrix.complexQuadFormBallSup`. -/
theorem complexQuadFormBallSup_def {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    complexQuadFormBallSup A =
      sSup ((fun z : EuclideanSpace ℂ (Fin d) ↦
        ‖∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j‖) '' Metric.closedBall 0 1) :=
  rfl

private lemma quadForm_eq_inner_star {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j) =
      ⟪WithLp.toLp 2 (star (WithLp.ofLp z)),
        LinearMap.toContinuousLinearMap (toEuclideanLin A) z⟫_ℂ := by
  simp only [PiLp.inner_apply, Pi.star_apply, RCLike.inner_apply, ← Complex.star_def, star_star,
    LinearMap.coe_toContinuousLinearMap', toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma norm_toLp_star {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    ‖WithLp.toLp 2 (star (WithLp.ofLp z))‖ = ‖z‖ := by
  have hsq : ‖WithLp.toLp 2 (star (WithLp.ofLp z))‖ ^ 2 = ‖z‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (star (WithLp.ofLp z))), norm_nonneg z]

private lemma complexQuadFormBallSup_mem_upperBounds {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ ∈
      upperBounds ((fun z : EuclideanSpace ℂ (Fin d) ↦
        ‖∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j‖) '' Metric.closedBall 0 1) := by
  let T := LinearMap.toContinuousLinearMap (toEuclideanLin A)
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [quadForm_eq_inner_star]
  calc ‖⟪WithLp.toLp 2 (star (WithLp.ofLp z)), T z⟫_ℂ‖
      ≤ ‖WithLp.toLp 2 (star (WithLp.ofLp z))‖ * ‖T z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖T‖ * ‖z‖) := by
        rw [norm_toLp_star]
        exact mul_le_mul_of_nonneg_left (T.le_opNorm z) (norm_nonneg z)
    _ = ‖T‖ * ‖z‖ ^ 2 := by ring
    _ ≤ ‖T‖ * 1 ^ 2 := by gcongr
    _ = ‖T‖ := by ring

private lemma complexQuadFormBallSup_bddAbove {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    BddAbove ((fun z : EuclideanSpace ℂ (Fin d) ↦
      ‖∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j‖) '' Metric.closedBall 0 1) :=
  ⟨_, complexQuadFormBallSup_mem_upperBounds A⟩

private lemma quadForm_mul_diagonal_mul_transpose_col {d : ℕ}
    (U : unitaryGroup (Fin d) ℂ) (σ : Fin d → ℝ) (i₀ : Fin d) :
    (∑ i : Fin d, ∑ j : Fin d,
      (U.val * diagonal (fun k ↦ (σ k : ℂ)) * U.valᵀ) i j *
        star (U.val i i₀) * star (U.val j i₀)) = (σ i₀ : ℂ) := by
  simp only [_root_.Matrix.mul_apply, diagonal_apply, transpose_apply]
  have h1 : ∀ i j : Fin d,
      (∑ x : Fin d, (∑ x_1 : Fin d, U.val i x_1 * (if x_1 = x then (σ x_1 : ℂ) else 0)) *
        U.val j x) * star (U.val i i₀) * star (U.val j i₀) =
      ∑ k : Fin d, (σ k : ℂ) * (star (U.val i i₀) * U.val i k) * (star (U.val j i₀) * U.val j k)
        := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; ring
    · intro x _ hx; simp only [hx, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin d,
      (∑ i : Fin d, ∑ j : Fin d,
        (σ k : ℂ) * (star (U.val i i₀) * U.val i k) * (star (U.val j i₀) * U.val j k)) =
      (σ k : ℂ) * ((U.valᴴ * U.val) i₀ k) * ((U.valᴴ * U.val) i₀ k) := by
    intro k
    simp only [_root_.Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h3 :
      (∑ y : Fin d, ∑ x : Fin d, ∑ k : Fin d,
        (σ k : ℂ) * (star (U.val x i₀) * U.val x k) * (star (U.val y i₀) * U.val y k)) =
      ∑ k : Fin d, (σ k : ℂ) * ((U.valᴴ * U.val) i₀ k) * ((U.valᴴ * U.val) i₀ k) := by
    calc (∑ y : Fin d, ∑ x : Fin d, ∑ k : Fin d,
          (σ k : ℂ) * (star (U.val x i₀) * U.val x k) * (star (U.val y i₀) * U.val y k))
        = ∑ x : Fin d, ∑ y : Fin d, ∑ k : Fin d,
            (σ k : ℂ) * (star (U.val x i₀) * U.val x k) * (star (U.val y i₀) * U.val y k) :=
          Finset.sum_comm
      _ = ∑ x : Fin d, ∑ k : Fin d, ∑ y : Fin d,
            (σ k : ℂ) * (star (U.val x i₀) * U.val x k) * (star (U.val y i₀) * U.val y k) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ k : Fin d, ∑ x : Fin d, ∑ y : Fin d,
            (σ k : ℂ) * (star (U.val x i₀) * U.val x k) * (star (U.val y i₀) * U.val y k) :=
          Finset.sum_comm
      _ = ∑ k : Fin d, (σ k : ℂ) * ((U.valᴴ * U.val) i₀ k) * ((U.valᴴ * U.val) i₀ k) :=
          Finset.sum_congr rfl fun k _ ↦ h2 k
  rw [h3, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property]
  rw [Finset.sum_eq_single i₀]
  · rw [_root_.Matrix.one_apply_eq]
    simp only [mul_one]
  · intro k _ hk
    rw [_root_.Matrix.one_apply_ne (Ne.symm hk)]
    simp only [mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- For any complex matrix `A`, the supremum modulus of its complex quadratic form on the closed
Euclidean unit ball is bounded above by the Euclidean `ℓ²` operator norm of `A`. -/
theorem complexQuadFormBallSup_le_opNorm_toEuclideanLin {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    complexQuadFormBallSup A ≤ ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ := by
  rw [complexQuadFormBallSup_def]
  exact csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
    (complexQuadFormBallSup_mem_upperBounds A)

/-- The supremum modulus of the complex quadratic form on the closed unit ball is nonnegative. -/
theorem complexQuadFormBallSup_nonneg {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ complexQuadFormBallSup A := by
  have hmem : (0 : ℝ) ∈ (fun z : EuclideanSpace ℂ (Fin d) ↦
      ‖∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j‖) '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  exact le_csSup (complexQuadFormBallSup_bddAbove A) hmem

/-- **Autonne–Takagi variational norm formula**: for every complex symmetric matrix
`A : Matrix (Fin d) (Fin d) ℂ` (`Aᵀ = A`), the Euclidean `ℓ²` operator norm of `A` equals
`PaperLib.Matrix.complexQuadFormBallSup A`. -/
theorem opNorm_toEuclideanLin_eq_complexQuadFormBallSup {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℂ) (hA : Aᵀ = A) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ = complexQuadFormBallSup A := by
  refine le_antisymm ?_ (complexQuadFormBallSup_le_opNorm_toEuclideanLin A)
  -- Step 1: Reduce `‖toEuclideanLin A‖` to the leading Takagi singular value.
  obtain ⟨U, σ, hTak⟩ := exists_takagiFactorization A hA
  rw [hTak.opNorm_toEuclideanLin_eq]
  split_ifs with hd
  · -- Step 2: Test the quadratic form at the conjugated zeroth column `z₀` of `U`.
    let i₀ : Fin d := ⟨0, hd⟩
    let z₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ star (U.val i i₀))
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ((∑ i : Fin d, ‖z₀ i‖ ^ 2 : ℝ) : ℂ) = (U.valᴴ * U.val) i₀ i₀ := by
          simp only [z₀, norm_star, _root_.Matrix.mul_apply, conjTranspose_apply,
            Complex.ofReal_sum, Complex.ofReal_pow]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, ← Complex.mul_conj']
          rfl
        have hunit : (U.valᴴ * U.val) i₀ i₀ = 1 := by
          rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property,
            _root_.Matrix.one_apply_eq]
        rw [hunit] at hsum
        exact_mod_cast hsum
      nlinarith [norm_nonneg z₀]
    have hz₀_ball : z₀ ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hz₀_norm]
    -- Step 3: Evaluate `∑ i j, A i j * z₀ i * z₀ j = σ i₀` and apply `le_csSup`.
    have hquad : (∑ i : Fin d, ∑ j : Fin d, A i j * z₀ i * z₀ j) = (σ i₀ : ℂ) := by
      rw [hTak.eq]
      exact quadForm_mul_diagonal_mul_transpose_col U σ i₀
    have hnorm_quad : ‖∑ i : Fin d, ∑ j : Fin d, A i j * z₀ i * z₀ j‖ = σ i₀ := by
      rw [hquad, Complex.norm_real, Real.norm_of_nonneg (hTak.nonneg i₀)]
    rw [← hnorm_quad]
    exact le_csSup (complexQuadFormBallSup_bddAbove A) ⟨z₀, hz₀_ball, rfl⟩
  · exact complexQuadFormBallSup_nonneg A

/-- Equivalent form of `PaperLib.Matrix.opNorm_toEuclideanLin_eq_complexQuadFormBallSup` stated on
`Matrix.toEuclideanCLM A`. -/
theorem opNorm_toEuclideanCLM_eq_complexQuadFormBallSup {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℂ) (hA : Aᵀ = A) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A‖ = complexQuadFormBallSup A :=
  opNorm_toEuclideanLin_eq_complexQuadFormBallSup A hA

end BallSupNorm

/-! ### 4. Concrete `2 × 2` Witnesses and Symmetry Sharpness Counterexample -/

section Witnesses

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← sq, inv_pow, hsq]

private lemma inv_sqrt_two_smul_mem_unitaryGroup {M : _root_.Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ * M = (2 : ℂ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)) :
    ((Real.sqrt 2 : ℂ)⁻¹) • M ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  calc (((Real.sqrt 2 : ℂ)⁻¹) • M)ᴴ * (((Real.sqrt 2 : ℂ)⁻¹) • M)
      = (star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) • (Mᴴ * M) := by
        rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = ((2 : ℂ)⁻¹ * 2) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hstar, inv_sqrt_two_mul_self, hM, smul_smul]
    _ = 1 := by norm_num

private def swapTakagiCore : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
  _root_.Matrix.of fun i j : Fin 2 ↦
    if j = 0 then 1 else if i = 0 then Complex.I else -Complex.I

private noncomputable def swapTakagiUnitary : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • swapTakagiCore

private lemma swapTakagiUnitary_mem : swapTakagiUnitary ∈ unitaryGroup (Fin 2) ℂ := by
  apply inv_sqrt_two_smul_mem_unitaryGroup
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapTakagiCore, _root_.Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Concrete `2 × 2` Takagi factorization witness for the complex symmetric swap matrix
`[[0, 1], [1, 0]]`, with singular values `σ = (1, 1)` and unit-ball quadratic form supremum `1`. -/
theorem exists_takagiFactorization_swap_fin_two :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else 1
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    ∃ U : unitaryGroup (Fin 2) ℂ,
      IsTakagiFactorization A U σ ∧ complexQuadFormBallSup A = 1 := by
  intro A σ
  have hcore :
      swapTakagiCore * (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) * swapTakagiCoreᵀ = (2 : ℂ) • A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, swapTakagiCore, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have heq : A = swapTakagiUnitary * diagonal (fun i ↦ (σ i : ℂ)) * swapTakagiUnitaryᵀ := by
    have hdiag : diagonal (fun i : Fin 2 ↦ (σ i : ℂ)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [σ]
    rw [hdiag]
    calc A = ((2 : ℂ)⁻¹ * 2) • A := by norm_num
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) •
            (swapTakagiCore * (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) * swapTakagiCoreᵀ) := by
          rw [inv_sqrt_two_mul_self, hcore, smul_smul]
      _ = swapTakagiUnitary * (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) * swapTakagiUnitaryᵀ := by
          simp [swapTakagiUnitary, transpose_smul, smul_smul]
  have hTak : IsTakagiFactorization A ⟨swapTakagiUnitary, swapTakagiUnitary_mem⟩ σ :=
    ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl, heq⟩
  refine ⟨⟨swapTakagiUnitary, swapTakagiUnitary_mem⟩, hTak, ?_⟩
  rw [← opNorm_toEuclideanLin_eq_complexQuadFormBallSup A hTak.isSymm,
    hTak.opNorm_toEuclideanLin_eq]
  simp [σ]

private def rankOneTakagiCore : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
  _root_.Matrix.of fun i j : Fin 2 ↦
    if i = 0 then 1 else if j = 0 then Complex.I else -Complex.I

private noncomputable def rankOneTakagiUnitary : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • rankOneTakagiCore

private lemma rankOneTakagiUnitary_mem : rankOneTakagiUnitary ∈ unitaryGroup (Fin 2) ℂ := by
  apply inv_sqrt_two_smul_mem_unitaryGroup
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneTakagiCore, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

/-- Concrete `2 × 2` Takagi factorization witness for the rank-one complex symmetric matrix
`[[1, i], [i, -1]]`, with singular values `σ = (2, 0)` and unit-ball quadratic form supremum `2`. -/
theorem exists_takagiFactorization_rankOne_fin_two :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else Complex.I
    let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    ∃ U : unitaryGroup (Fin 2) ℂ,
      IsTakagiFactorization A U σ ∧ complexQuadFormBallSup A = 2 := by
  intro A σ
  have hanti : Antitone σ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hnonneg : ∀ i, 0 ≤ σ i := by
    intro i
    fin_cases i <;> simp [σ]
  have hcore : rankOneTakagiCore * diagonal (fun i ↦ (σ i : ℂ)) * rankOneTakagiCoreᵀ =
      (2 : ℂ) • A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, σ, rankOneTakagiCore, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf; norm_num [Complex.I_sq]
  have heq :
      A = rankOneTakagiUnitary * diagonal (fun i ↦ (σ i : ℂ)) * rankOneTakagiUnitaryᵀ := by
    calc A = ((2 : ℂ)⁻¹ * 2) • A := by norm_num
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) •
            (rankOneTakagiCore * diagonal (fun i ↦ (σ i : ℂ)) * rankOneTakagiCoreᵀ) := by
          rw [inv_sqrt_two_mul_self, hcore, smul_smul]
      _ = rankOneTakagiUnitary * diagonal (fun i ↦ (σ i : ℂ)) * rankOneTakagiUnitaryᵀ := by
          simp [rankOneTakagiUnitary, transpose_smul, smul_smul]
  have hTak : IsTakagiFactorization A ⟨rankOneTakagiUnitary, rankOneTakagiUnitary_mem⟩ σ :=
    ⟨hnonneg, hanti, heq⟩
  refine ⟨⟨rankOneTakagiUnitary, rankOneTakagiUnitary_mem⟩, hTak, ?_⟩
  rw [← opNorm_toEuclideanLin_eq_complexQuadFormBallSup A hTak.isSymm,
    hTak.opNorm_toEuclideanLin_eq]
  simp [σ]

/-- Symmetry sharpness counterexample: the upper-triangular Jordan matrix `[[0, 1], [0, 0]]` is
not symmetric (`Aᵀ ≠ A`) and therefore admits no Takagi factorization. -/
theorem not_exists_takagiFactorization_jordan_fin_two :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then 1 else 0
    ¬ ∃ (U : unitaryGroup (Fin 2) ℂ) (σ : Fin 2 → ℝ), IsTakagiFactorization A U σ := by
  intro A ⟨U, σ, hTak⟩
  have hsymm := congrFun (congrFun hTak.isSymm 0) 1
  simp [A] at hsymm

example :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, Complex.I], ![Complex.I, -1]]
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let U_mat : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      _root_.Matrix.of ![![c, c * Complex.I], ![c * Complex.I, c]]
    let σ : Fin 2 → ℝ := ![2, 0]
    ∃ hU : U_mat ∈ unitaryGroup (Fin 2) ℂ,
      A.IsSymm ∧ ¬ A.IsHermitian ∧ ¬ IsStarNormal A ∧ A * A = 0 ∧
        IsTakagiFactorization A ⟨U_mat, hU⟩ σ := by
  dsimp only
  let coreU : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of ![![1, Complex.I], ![Complex.I, 1]]
  have hcoreU_herm : coreUᴴ * coreU = (2 : ℂ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coreU, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hU_mem :
      _root_.Matrix.of
          ![![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I],
            ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]] ∈
        unitaryGroup (Fin 2) ℂ := by
    have hsmul :
        _root_.Matrix.of
            ![![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I],
              ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]] =
          ((Real.sqrt 2 : ℂ)⁻¹) • coreU := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreU]
    rw [hsmul]
    exact inv_sqrt_two_smul_mem_unitaryGroup hcoreU_herm
  refine ⟨hU_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hHerm
    have h01 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) hHerm.eq
    simp only [Fin.isValue, conjTranspose_apply, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, RCLike.star_def, Complex.conj_I, Complex.neg_im,
      Complex.I_im] at h01
    norm_num at h01
  · intro hNorm
    have hcomm :
        (_root_.Matrix.of ![![(1 : ℂ), Complex.I], ![Complex.I, -1]])ᴴ *
          _root_.Matrix.of ![![(1 : ℂ), Complex.I], ![Complex.I, -1]] =
        _root_.Matrix.of ![![(1 : ℂ), Complex.I], ![Complex.I, -1]] *
          (_root_.Matrix.of ![![(1 : ℂ), Complex.I], ![Complex.I, -1]])ᴴ := by
      simpa only [star_eq_conjTranspose] using hNorm.star_comm_self.eq
    have h01 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) hcomm
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, _root_.Matrix.mul_apply,
      conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, RCLike.star_def,
      cons_val_one, Fin.sum_univ_two, map_one, one_mul, Complex.conj_I, mul_neg, mul_one, neg_neg,
      Complex.add_im, Complex.I_im, map_neg, Complex.neg_im] at h01
    norm_num at h01
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have hc_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ :=
      inv_sqrt_two_mul_self
    have hI_term :
        (((Real.sqrt 2 : ℂ)⁻¹) * Complex.I) * (((Real.sqrt 2 : ℂ)⁻¹) * -Complex.I) =
          (2 : ℂ)⁻¹ := by
      calc (((Real.sqrt 2 : ℂ)⁻¹) * Complex.I) * (((Real.sqrt 2 : ℂ)⁻¹) * -Complex.I)
          = -(Complex.I * Complex.I) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by
            ring
        _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I, hc_sq]; norm_num
    ext i j
    rw [mul_diagonal_mul_transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Complex.ofReal_inv, Complex.ofReal_ofNat, cons_val_one, Complex.ofReal_zero, mul_zero,
        zero_mul, add_zero]
      linear_combination -2 * hc_sq
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one,
        cons_val_fin_one, cons_val_zero, Complex.ofReal_inv, Complex.ofReal_ofNat,
        Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      linear_combination -2 * Complex.I * hc_sq
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one, Complex.ofReal_inv, Complex.ofReal_ofNat,
        Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      linear_combination -2 * Complex.I * hc_sq
    · simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
        Complex.ofReal_inv, cons_val_zero, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
        zero_mul, add_zero]
      linear_combination 2 * hI_term

end Witnesses

end PaperLib.Matrix

end
