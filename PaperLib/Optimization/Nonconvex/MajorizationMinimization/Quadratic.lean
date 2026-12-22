/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Quadratic Majorization and Spectral Majorants

This module develops real-valued Hermitian quadratic forms `PaperLib.Matrix.hermQuadForm` over an
`RCLike` scalar field `𝕜`, the Song–Babu–Palomar Hermitian quadratic majorization lemma (exact
difference and centered Taylor identities, Loewner converse characterization, and affine shift
invariance), rank-one complement projection and spectral diagonal majorants (Rayleigh quotient
characterization and PSD trace bounds), sphere-constrained majorants, minorants, and closed-form
MM sphere updates, and concrete `Fin 2` complex positive and non-PSD sharpness witnesses.

## Main declarations

* **Hermitian quadratic form API**:
  `PaperLib.Matrix.hermQuadForm`, `PaperLib.Matrix.hermQuadForm_def`,
  `PaperLib.Matrix.hermQuadForm_zero`, `PaperLib.Matrix.hermQuadForm_zero_right`,
  `PaperLib.Matrix.hermQuadForm_neg`, `PaperLib.Matrix.hermQuadForm_neg_right`,
  `PaperLib.Matrix.hermQuadForm_add`, `PaperLib.Matrix.hermQuadForm_sub`,
  `PaperLib.Matrix.hermQuadForm_smul`, `PaperLib.Matrix.hermQuadForm_coe_smul`,
  `PaperLib.Matrix.hermQuadForm_smul_right`, `PaperLib.Matrix.hermQuadForm_one`,
  `PaperLib.Matrix.hermQuadForm_diagonal`, `PaperLib.Matrix.hermQuadForm_diagonal_ofReal`,
  `PaperLib.Matrix.IsHermitian.ofReal_hermQuadForm_eq`,
  `PaperLib.Matrix.PosSemidef.hermQuadForm_nonneg`, `PaperLib.Matrix.PosDef.hermQuadForm_pos`,
  `PaperLib.Matrix.isHermitian_and_hermQuadForm_nonneg_iff`,
  `PaperLib.Matrix.hermQuadForm_le_of_le`.
* **Hermitian quadratic majorization (Song–Babu–Palomar)**:
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sub_vec`,
  `PaperLib.Matrix.PosSemidef.hermQuadForm_sub_nonneg`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sub_matrix_sub_vec`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_le_majorant`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_majorant_self`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_majorant_eq_centered`,
  `PaperLib.Matrix.IsHermitian.isMajorizerOn_quadMajorant_iff`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_affineMajorant_sub`,
  `PaperLib.Matrix.IsHermitian.isMajorizerOn_affineQuadMajorant`.
* **Rank-one complement, orthogonal projector, and spectral diagonal majorants**:
  `PaperLib.Matrix.isHermitian_vecMulVec_self_star`,
  `PaperLib.Matrix.hermQuadForm_vecMulVec_self_star`,
  `PaperLib.Matrix.isHermitian_normSq_smul_one_sub_vecMulVec`,
  `PaperLib.Matrix.posSemidef_normSq_smul_one_sub_vecMulVec`,
  `PaperLib.Matrix.vecMulVec_self_star_le_normSq_smul_one`, `PaperLib.Matrix.rankOneProj`,
  `PaperLib.Matrix.rankOneProj_def`, `PaperLib.Matrix.rankOneProj_zero`,
  `PaperLib.Matrix.isHermitian_rankOneProj`, `PaperLib.Matrix.rankOneProj_mulVec`,
  `PaperLib.Matrix.rankOneProj_mul_self`,
  `PaperLib.Matrix.hermQuadForm_normSq_smul_one_sub_vecMulVec_eq`,
  `PaperLib.Matrix.hermQuadForm_normSq_smul_one_sub_vecMulVec_eq_zero_iff`,
  `PaperLib.Matrix.IsHermitian.posSemidef_smul_one_sub_iff`,
  `PaperLib.Matrix.IsHermitian.posSemidef_smul_one_sub_of_eigenvalues_le`,
  `PaperLib.Matrix.IsHermitian.posDef_smul_one_sub_iff`,
  `PaperLib.Matrix.IsHermitian.posDef_smul_one_sub_of_eigenvalues_lt`,
  `PaperLib.Matrix.IsHermitian.le_smul_one_iff`,
  `PaperLib.Matrix.IsHermitian.le_smul_one_iff_eigenvalues₀`,
  `PaperLib.Matrix.IsHermitian.eigenvalues_le_eigenvalues₀_zero`,
  `PaperLib.Matrix.IsHermitian.posSemidef_eigenvalues₀_zero_smul_one_sub`,
  `PaperLib.Matrix.IsHermitian.le_eigenvalues₀_zero_smul_one`,
  `PaperLib.Matrix.IsHermitian.isGreatest_hermQuadForm_unitSphere`,
  `PaperLib.Matrix.PosSemidef.eigenvalues₀_zero_le_re_trace`,
  `PaperLib.Matrix.PosSemidef.le_trace_smul_one`,
  `PaperLib.Matrix.re_trace_vecMulVec_self_star`,
  `PaperLib.Matrix.eigenvalues₀_zero_vecMulVec_self_star`,
  `PaperLib.Matrix.eigenvalues₀_zero_vecMulVec_self_star_eq_re_trace`.
* **Sphere-constrained majorant, minorant, and closed-form MM update**:
  `PaperLib.Matrix.IsHermitian.hermQuadForm_le_sphereMajorant`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sphereMajorant_self`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_le_sphereMajorant_of_le`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_le_sphereMajorant_of_eigenvalues₀_le`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sphereMajorant_sub`,
  `PaperLib.Matrix.IsHermitian.isMajorizerOn_sphereMajorant`,
  `PaperLib.Matrix.IsHermitian.isMajorizerOn_sphereMajorant_of_eigenvalues₀_le`,
  `PaperLib.Matrix.IsHermitian.posSemidef_smul_one_add_iff`,
  `PaperLib.Matrix.IsHermitian.sphereMinorant_le_hermQuadForm`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sphereMinorant_self`,
  `PaperLib.Matrix.PosSemidef.sphereMinorant_zero_le_hermQuadForm`,
  `PaperLib.Matrix.sphereMMUpdate`, `PaperLib.Matrix.sphereMMUpdate_def`,
  `PaperLib.Matrix.IsHermitian.smul_one_sub_mulVec_ne_zero`,
  `PaperLib.Matrix.IsHermitian.sphereMMUpdate_mem_sphere`,
  `PaperLib.Matrix.IsHermitian.sphereMajorant_sub_sphereMMUpdate`,
  `PaperLib.Matrix.IsHermitian.isMinOn_sphereMajorant_sphereMMUpdate`,
  `PaperLib.Matrix.IsHermitian.eq_sphereMMUpdate_of_isMinOn`,
  `PaperLib.Matrix.IsHermitian.hermQuadForm_sphereMMUpdate_le`.

## References

* Chengcheng Xu, Bruno Clerckx, Jianyun Zhang, *Multi-Antenna Joint Radar and Communications:
  Precoder Optimization and Weighted Sum-Rate vs Probing Power Tradeoff*, arXiv:2101.11957
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace PaperLib.Matrix

open scoped ComplexOrder MatrixOrder

section Basic

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The real part of the quadratic form `x ↦ xᴴ A x` of a square matrix `A` over `𝕜`. When `A`
is Hermitian, `xᴴ A x` is real and coercing `hermQuadForm A x` back to `𝕜` recovers
`star x ⬝ᵥ A *ᵥ x`. -/
@[expose]
def hermQuadForm (A : Matrix ι ι 𝕜) (x : ι → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ A *ᵥ x)

/-- Definitional unfolding of `PaperLib.Matrix.hermQuadForm`. -/
theorem hermQuadForm_def (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm A x = RCLike.re (star x ⬝ᵥ A *ᵥ x) :=
  rfl

/-- The Hermitian quadratic form of the zero matrix vanishes identically. -/
@[simp]
theorem hermQuadForm_zero (x : ι → 𝕜) :
    hermQuadForm (0 : Matrix ι ι 𝕜) x = 0 := by
  simp [hermQuadForm_def]

/-- Evaluating any Hermitian quadratic form at the zero vector gives `0`. -/
@[simp]
theorem hermQuadForm_zero_right (A : Matrix ι ι 𝕜) :
    hermQuadForm A 0 = 0 := by
  simp [hermQuadForm_def]

/-- Negating the matrix negates `PaperLib.Matrix.hermQuadForm`. -/
@[simp]
theorem hermQuadForm_neg (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm (-A) x = -hermQuadForm A x := by
  simp [hermQuadForm_def, neg_mulVec, dotProduct_neg]

/-- Negating the vector preserves `PaperLib.Matrix.hermQuadForm`. -/
@[simp]
theorem hermQuadForm_neg_right (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm A (-x) = hermQuadForm A x := by
  simp [hermQuadForm_def, mulVec_neg, dotProduct_neg]

/-- `PaperLib.Matrix.hermQuadForm` is additive in the matrix argument. -/
@[simp]
theorem hermQuadForm_add (A B : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm (A + B) x = hermQuadForm A x + hermQuadForm B x := by
  simp [hermQuadForm_def, add_mulVec, dotProduct_add]

/-- `PaperLib.Matrix.hermQuadForm` respects matrix subtraction. -/
@[simp]
theorem hermQuadForm_sub (A B : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm (A - B) x = hermQuadForm A x - hermQuadForm B x := by
  simp [hermQuadForm_def, sub_mulVec, dotProduct_sub]

/-- Scaling a matrix by a real scalar embedded in `𝕜` scales `PaperLib.Matrix.hermQuadForm`. -/
theorem hermQuadForm_coe_smul (c : ℝ) (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm ((c : 𝕜) • A) x = c * hermQuadForm A x := by
  simp [hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]

/-- Scaling a matrix by a real scalar scales `PaperLib.Matrix.hermQuadForm`. -/
@[simp]
theorem hermQuadForm_smul (c : ℝ) (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm (c • A) x = c * hermQuadForm A x := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), hermQuadForm_coe_smul]

/-- Scaling the input vector by `c : 𝕜` scales `PaperLib.Matrix.hermQuadForm` by `‖c‖ ^ 2`. -/
@[simp]
theorem hermQuadForm_smul_right (c : 𝕜) (A : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    hermQuadForm A (c • x) = ‖c‖ ^ 2 * hermQuadForm A x := by
  rw [hermQuadForm_def, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, hermQuadForm_def]

/-- Evaluating `PaperLib.Matrix.hermQuadForm` at the identity matrix yields the squared
Euclidean norm. -/
@[simp]
theorem hermQuadForm_one [DecidableEq ι] (x : ι → 𝕜) :
    hermQuadForm (1 : Matrix ι ι 𝕜) x = ∑ i, ‖x i‖ ^ 2 := by
  rw [hermQuadForm_def, one_mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Evaluating `PaperLib.Matrix.hermQuadForm` at a diagonal matrix yields the weighted sum of
squared moduli. -/
@[simp]
theorem hermQuadForm_diagonal [DecidableEq ι] (d : ι → 𝕜) (x : ι → 𝕜) :
    hermQuadForm (diagonal d) x = ∑ i, RCLike.re (d i) * ‖x i‖ ^ 2 := by
  rw [hermQuadForm_def, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, mul_comm (d i), RCLike.re_ofReal_mul, mul_comm]

/-- Evaluating `PaperLib.Matrix.hermQuadForm` at a real-diagonal matrix yields
`∑ i, d i * ‖x i‖ ^ 2`. -/
theorem hermQuadForm_diagonal_ofReal [DecidableEq ι] (d : ι → ℝ) (x : ι → 𝕜) :
    hermQuadForm (diagonal fun i => (d i : 𝕜)) x = ∑ i, d i * ‖x i‖ ^ 2 := by
  simp

/-- For a Hermitian matrix `A`, `xᴴ A x` is real and equals `(hermQuadForm A x : 𝕜)`. -/
theorem IsHermitian.ofReal_hermQuadForm_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (x : ι → 𝕜) :
    (hermQuadForm A x : 𝕜) = star x ⬝ᵥ A *ᵥ x := by
  rw [hermQuadForm_def, ← RCLike.conj_eq_iff_re, RCLike.conj_eq_iff_im]
  exact hA.im_star_dotProduct_mulVec_self x

/-- A positive-semidefinite matrix has nonnegative `PaperLib.Matrix.hermQuadForm` everywhere. -/
theorem PosSemidef.hermQuadForm_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (x : ι → 𝕜) :
    0 ≤ hermQuadForm A x :=
  hA.re_dotProduct_nonneg x

/-- A positive-definite matrix has strictly positive `PaperLib.Matrix.hermQuadForm` on nonzero
vectors. -/
theorem PosDef.hermQuadForm_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) {x : ι → 𝕜}
    (hx : x ≠ 0) :
    0 < hermQuadForm A x :=
  hA.re_dotProduct_pos hx

/-- A matrix is positive semidefinite if and only if it is Hermitian and `hermQuadForm A x ≥ 0`
for all `x`. -/
theorem isHermitian_and_hermQuadForm_nonneg_iff {A : Matrix ι ι 𝕜} :
    A.PosSemidef ↔ A.IsHermitian ∧ ∀ x, 0 ≤ hermQuadForm A x := by
  refine ⟨fun h => ⟨h.isHermitian, PosSemidef.hermQuadForm_nonneg h⟩, fun ⟨hH, hnn⟩ => ?_⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [← IsHermitian.ofReal_hermQuadForm_eq hH x, RCLike.ofReal_nonneg]
  exact hnn x

/-- Monotonicity of `PaperLib.Matrix.hermQuadForm` under the Loewner order. -/
theorem hermQuadForm_le_of_le {L M : Matrix ι ι 𝕜} (hLM : L ≤ M) (x : ι → 𝕜) :
    hermQuadForm L x ≤ hermQuadForm M x := by
  have h := PosSemidef.hermQuadForm_nonneg (le_iff.mp hLM) x
  rw [hermQuadForm_sub] at h
  linarith

end Basic

section QuadraticMajorization

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Polarization expansion of `hermQuadForm A (x - x₀)` for a Hermitian matrix `A`. -/
theorem IsHermitian.hermQuadForm_sub_vec {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (x x₀ : ι → 𝕜) :
    hermQuadForm A (x - x₀) =
      hermQuadForm A x - 2 * RCLike.re (star x ⬝ᵥ A *ᵥ x₀) + hermQuadForm A x₀ := by
  rw [hermQuadForm_def, star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  simp only [map_sub]
  have hcross : RCLike.re (star x₀ ⬝ᵥ A *ᵥ x) = RCLike.re (star x ⬝ᵥ A *ᵥ x₀) := by
    rw [← hA.star_dotProduct_mulVec_comm x x₀, RCLike.star_def, RCLike.conj_re]
  rw [hcross, ← hermQuadForm_def, ← hermQuadForm_def]
  ring

/-- Nonnegativity of the difference quadratic form `hermQuadForm (M - L) (x - x₀)` whenever
`M - L` is positive semidefinite. -/
theorem PosSemidef.hermQuadForm_sub_nonneg {L M : Matrix ι ι 𝕜}
    (hML : (M - L).PosSemidef) (x x₀ : ι → 𝕜) :
    0 ≤ hermQuadForm (M - L) (x - x₀) :=
  PosSemidef.hermQuadForm_nonneg hML (x - x₀)

/-- Exact algebraic expansion of `hermQuadForm (M - L) (x - x₀)` for Hermitian `L` and `M`. -/
theorem IsHermitian.hermQuadForm_sub_matrix_sub_vec {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (x x₀ : ι → 𝕜) :
    hermQuadForm (M - L) (x - x₀) =
      hermQuadForm (M - L) x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) +
        hermQuadForm (M - L) x₀ := by
  rw [IsHermitian.hermQuadForm_sub_vec (hM.sub hL) x x₀]
  have hlm : -RCLike.re (star x ⬝ᵥ (M - L) *ᵥ x₀) = RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) := by
    rw [← map_neg, ← dotProduct_neg, ← neg_mulVec, neg_sub]
  linarith

/-- **Hermitian Quadratic Majorization Lemma** (Song–Babu–Palomar): if `L` and `M` are Hermitian
with `M - L` positive semidefinite, then `hermQuadForm L x` is majorized at `x₀` by
`hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) + hermQuadForm (M - L) x₀`. -/
theorem IsHermitian.hermQuadForm_le_majorant {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef) (x x₀ : ι → 𝕜) :
    hermQuadForm L x ≤
      hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) +
        hermQuadForm (M - L) x₀ := by
  have hnn : 0 ≤ hermQuadForm (M - L) (x - x₀) := PosSemidef.hermQuadForm_sub_nonneg hML x x₀
  rw [IsHermitian.hermQuadForm_sub_matrix_sub_vec hL hM x x₀, hermQuadForm_sub] at hnn
  linarith

/-- Tightness of the Song–Babu–Palomar quadratic majorant at the anchor point `x₀`. -/
theorem IsHermitian.hermQuadForm_majorant_self {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (x₀ : ι → 𝕜) :
    hermQuadForm M x₀ + 2 * RCLike.re (star x₀ ⬝ᵥ (L - M) *ᵥ x₀) +
        hermQuadForm (M - L) x₀ =
      hermQuadForm L x₀ := by
  have h0 := IsHermitian.hermQuadForm_sub_matrix_sub_vec hL hM x₀ x₀
  rw [sub_self, hermQuadForm_zero_right] at h0
  rw [hermQuadForm_sub] at h0 ⊢
  linarith

/-- Centered Taylor form of the Song–Babu–Palomar quadratic majorant around `x₀`. -/
theorem IsHermitian.hermQuadForm_majorant_eq_centered {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (x x₀ : ι → 𝕜) :
    hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) + hermQuadForm (M - L) x₀ =
      hermQuadForm L x₀ + 2 * RCLike.re (star (x - x₀) ⬝ᵥ L *ᵥ x₀) +
        hermQuadForm M (x - x₀) := by
  have hLx₀ : RCLike.re (star x₀ ⬝ᵥ L *ᵥ x₀) = hermQuadForm L x₀ := by
    rw [← IsHermitian.ofReal_hermQuadForm_eq hL x₀, RCLike.ofReal_re]
  have hcross :
      RCLike.re (star (x - x₀) ⬝ᵥ L *ᵥ x₀) =
        RCLike.re (star x ⬝ᵥ L *ᵥ x₀) - hermQuadForm L x₀ := by
    rw [star_sub, sub_dotProduct, map_sub, hLx₀]
  have hLM :
      RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) =
        RCLike.re (star x ⬝ᵥ L *ᵥ x₀) - RCLike.re (star x ⬝ᵥ M *ᵥ x₀) := by
    rw [sub_mulVec, dotProduct_sub, map_sub]
  rw [IsHermitian.hermQuadForm_sub_vec hM x x₀, hcross, hLM, hermQuadForm_sub]
  ring

/-- Loewner characterization: the Song–Babu–Palomar quadratic surrogate majorizes
`hermQuadForm L` on all of `ι → 𝕜` if and only if `(M - L).PosSemidef`. -/
theorem IsHermitian.isMajorizerOn_quadMajorant_iff {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) :
    Optimization.IsMajorizerOn (hermQuadForm L)
        (fun x x₀ ↦ hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) +
          hermQuadForm (M - L) x₀) Set.univ ↔
      (M - L).PosSemidef := by
  refine ⟨fun hmaj ↦ ?_, fun hML ↦ ?_⟩
  · rw [Optimization.isMajorizerOn_iff] at hmaj
    rw [isHermitian_and_hermQuadForm_nonneg_iff]
    refine ⟨hM.sub hL, fun z ↦ ?_⟩
    have hz := (hmaj 0 (Set.mem_univ _)).2 z (Set.mem_univ _)
    simp only [mulVec_zero, dotProduct_zero, map_zero, mul_zero, add_zero,
      hermQuadForm_zero_right] at hz
    rw [hermQuadForm_sub]
    linarith
  · rw [Optimization.isMajorizerOn_iff]
    exact fun x₀ _ ↦ ⟨IsHermitian.hermQuadForm_majorant_self hL hM x₀,
      fun x _ ↦ IsHermitian.hermQuadForm_le_majorant hL hM hML x x₀⟩

/-- Exact residual of the affinely shifted Song–Babu–Palomar quadratic majorant. -/
theorem IsHermitian.hermQuadForm_affineMajorant_sub {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (c : ι → 𝕜) (d : ℝ) (x x₀ : ι → 𝕜) :
    (hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (c + (L - M) *ᵥ x₀)) +
          hermQuadForm (M - L) x₀ + d) -
        (hermQuadForm L x + 2 * RCLike.re (star x ⬝ᵥ c) + d) =
      hermQuadForm (M - L) (x - x₀) := by
  have hc :
      RCLike.re (star x ⬝ᵥ (c + (L - M) *ᵥ x₀)) =
        RCLike.re (star x ⬝ᵥ c) + RCLike.re (star x ⬝ᵥ (L - M) *ᵥ x₀) := by
    rw [dotProduct_add, map_add]
  rw [IsHermitian.hermQuadForm_sub_matrix_sub_vec hL hM x x₀, hc]
  simp only [hermQuadForm_sub]
  ring

/-- Affine shift invariance: adding `2 * \mathrm{Re}(xᴴ c) + d` to both the quadratic form and
its Song–Babu–Palomar majorant preserves `PaperLib.Optimization.IsMajorizerOn` on `Set.univ`. -/
theorem IsHermitian.isMajorizerOn_affineQuadMajorant {L M : Matrix ι ι 𝕜}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef)
    (c : ι → 𝕜) (d : ℝ) :
    Optimization.IsMajorizerOn
      (fun x ↦ hermQuadForm L x + 2 * RCLike.re (star x ⬝ᵥ c) + d)
      (fun x x₀ ↦ hermQuadForm M x + 2 * RCLike.re (star x ⬝ᵥ (c + (L - M) *ᵥ x₀)) +
        hermQuadForm (M - L) x₀ + d)
      Set.univ := by
  rw [Optimization.isMajorizerOn_iff]
  intro x₀ _
  refine ⟨?_, fun x _ ↦ ?_⟩
  · have hres := IsHermitian.hermQuadForm_affineMajorant_sub hL hM c d x₀ x₀
    rw [sub_self, hermQuadForm_zero_right] at hres
    linarith
  · have hres := IsHermitian.hermQuadForm_affineMajorant_sub hL hM c d x x₀
    have hnn := PosSemidef.hermQuadForm_sub_nonneg hML x x₀
    linarith

end QuadraticMajorization

section SpectralMajorants

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

omit [Fintype ι] in
/-- The Hermitian rank-one outer product `a aᴴ` is Hermitian. -/
theorem isHermitian_vecMulVec_self_star (a : ι → 𝕜) :
    (Matrix.vecMulVec a (star a)).IsHermitian := by
  rw [IsHermitian, conjTranspose_vecMulVec, star_star]

/-- The quadratic form of the rank-one matrix `a aᴴ` is `‖aᴴ x‖ ^ 2`. -/
@[simp]
theorem hermQuadForm_vecMulVec_self_star (a x : ι → 𝕜) :
    hermQuadForm (Matrix.vecMulVec a (star a)) x = ‖star a ⬝ᵥ x‖ ^ 2 := by
  rw [hermQuadForm_def, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  have hconj : star x ⬝ᵥ a = star (star a ⬝ᵥ x) := by
    simp [dotProduct, mul_comm]
  rw [hconj, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The rank-one complement `‖a‖₂² I - a aᴴ` is Hermitian. -/
theorem isHermitian_normSq_smul_one_sub_vecMulVec [DecidableEq ι] (a : ι → 𝕜) :
    (((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) -
      Matrix.vecMulVec a (star a)).IsHermitian :=
  (isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))).sub
    (isHermitian_vecMulVec_self_star a)

/-- **Rank-one complement positivity**: `‖a‖₂² I - a aᴴ` is positive semidefinite for every
vector `a : ι → 𝕜`. -/
theorem posSemidef_normSq_smul_one_sub_vecMulVec [DecidableEq ι] (a : ι → 𝕜) :
    (((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) -
      Matrix.vecMulVec a (star a)).PosSemidef := by
  rw [isHermitian_and_hermQuadForm_nonneg_iff]
  refine ⟨isHermitian_normSq_smul_one_sub_vecMulVec a, fun x => ?_⟩
  simp only [hermQuadForm_sub, hermQuadForm_coe_smul, hermQuadForm_one,
    hermQuadForm_vecMulVec_self_star, sub_nonneg]
  have htri : ‖star a ⬝ᵥ x‖ ≤ ∑ i, ‖a i‖ * ‖x i‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp [norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖x i‖))

/-- In the Loewner order, `a aᴴ ≤ ‖a‖₂² I` for every vector `a : ι → 𝕜`. -/
theorem vecMulVec_self_star_le_normSq_smul_one [DecidableEq ι] (a : ι → 𝕜) :
    Matrix.vecMulVec a (star a) ≤
      ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) :=
  le_iff.mpr (posSemidef_normSq_smul_one_sub_vecMulVec a)

private theorem sum_norm_sq_pos_of_ne_zero {a : ι → 𝕜} (ha : a ≠ 0) :
    0 < ∑ i, ‖a i‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ha (funext fun i ↦ ?_))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))

private theorem star_dotProduct_self_eq_ofReal_sum_normSq (a : ι → 𝕜) :
    star a ⬝ᵥ a = ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_sum]

/-- The orthogonal rank-one projector `‖a‖₂⁻² a aᴴ` onto `span {a}` (defaulting to `0` at
`a = 0`). -/
@[expose]
noncomputable def rankOneProj (a : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (((∑ i, ‖a i‖ ^ 2)⁻¹ : ℝ) : 𝕜) • Matrix.vecMulVec a (star a)

/-- Definitional unfolding of `PaperLib.Matrix.rankOneProj`. -/
theorem rankOneProj_def (a : ι → 𝕜) :
    rankOneProj a = (((∑ i, ‖a i‖ ^ 2)⁻¹ : ℝ) : 𝕜) • Matrix.vecMulVec a (star a) :=
  rfl

/-- At `a = 0`, `PaperLib.Matrix.rankOneProj 0 = 0`. -/
@[simp]
theorem rankOneProj_zero : rankOneProj (0 : ι → 𝕜) = 0 := by
  simp [rankOneProj_def]

/-- `PaperLib.Matrix.rankOneProj a` is Hermitian for every `a : ι → 𝕜`. -/
theorem isHermitian_rankOneProj (a : ι → 𝕜) : (rankOneProj a).IsHermitian :=
  (isHermitian_vecMulVec_self_star a).smul
    (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))

/-- Action of `PaperLib.Matrix.rankOneProj a` on a vector `x`. -/
theorem rankOneProj_mulVec (a x : ι → 𝕜) :
    rankOneProj a *ᵥ x =
      ((((∑ i, ‖a i‖ ^ 2)⁻¹ : ℝ) : 𝕜) * (star a ⬝ᵥ x)) • a := by
  rw [rankOneProj_def, Matrix.smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- Idempotence of the orthogonal projector `PaperLib.Matrix.rankOneProj a` for `a ≠ 0`. -/
theorem rankOneProj_mul_self {a : ι → 𝕜} (ha : a ≠ 0) :
    rankOneProj a * rankOneProj a = rankOneProj a := by
  have hs : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0 := (sum_norm_sq_pos_of_ne_zero ha).ne'
  rw [rankOneProj_def, smul_mul_assoc, mul_smul_comm]
  have hvv :
      Matrix.vecMulVec a (star a) * Matrix.vecMulVec a (star a) =
        ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • Matrix.vecMulVec a (star a) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc
      ∑ k, a i * star a k * (a k * star a j)
          = ∑ k, a i * (star a k * a k * star a j) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = a i * ((∑ k, star a k * a k) * star a j) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) * (a i * star a j) := by
            rw [← dotProduct, star_dotProduct_self_eq_ofReal_sum_normSq]
            ring
  rw [hvv, smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
    inv_mul_cancel_right₀ hs]

/-- Exact projection-residual formula for the rank-one complement quadratic form when `a ≠ 0`:
`xᴴ (‖a‖₂² I - a aᴴ) x = ‖a‖₂² ‖(I - P_a) x‖₂²`. -/
theorem hermQuadForm_normSq_smul_one_sub_vecMulVec_eq [DecidableEq ι] {a : ι → 𝕜}
    (ha : a ≠ 0) (x : ι → 𝕜) :
    hermQuadForm
        (((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) - Matrix.vecMulVec a (star a)) x =
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖((1 - rankOneProj a) *ᵥ x) i‖ ^ 2 := by
  have hs : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0 := (sum_norm_sq_pos_of_ne_zero ha).ne'
  have hH : (1 - rankOneProj a).IsHermitian :=
    isHermitian_one.sub (isHermitian_rankOneProj a)
  have hidem : (1 - rankOneProj a)ᴴ * (1 - rankOneProj a) = 1 - rankOneProj a := by
    rw [hH.eq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, rankOneProj_mul_self ha]
    abel
  have hmat :
      ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 - rankOneProj a) =
        ((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) - Matrix.vecMulVec a (star a) := by
    rw [smul_sub, rankOneProj_def, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hs,
      RCLike.ofReal_one, one_smul]
  calc
    hermQuadForm
        (((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) - Matrix.vecMulVec a (star a)) x
        = (∑ i, ‖a i‖ ^ 2) * hermQuadForm (1 - rankOneProj a) x := by
          rw [← hmat, hermQuadForm_coe_smul]
    _ = (∑ i, ‖a i‖ ^ 2) *
          RCLike.re (star ((1 - rankOneProj a) *ᵥ x) ⬝ᵥ (1 - rankOneProj a) *ᵥ x) := by
          have h1 :
              RCLike.re (star ((1 - rankOneProj a) *ᵥ x) ⬝ᵥ (1 - rankOneProj a) *ᵥ x) =
                hermQuadForm (1 - rankOneProj a) x := by
            rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hidem, hermQuadForm_def]
          rw [h1]
    _ = (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖((1 - rankOneProj a) *ᵥ x) i‖ ^ 2 := by
          have hy :
              RCLike.re (star ((1 - rankOneProj a) *ᵥ x) ⬝ᵥ (1 - rankOneProj a) *ᵥ x) =
                ∑ i, ‖((1 - rankOneProj a) *ᵥ x) i‖ ^ 2 := by
            rw [← hermQuadForm_one, hermQuadForm_def, one_mulVec]
          rw [hy]

/-- Equality characterization in the rank-one complement inequality for `a ≠ 0`:
`xᴴ (‖a‖₂² I - a aᴴ) x = 0` if and only if `x ∈ span {a}`. -/
theorem hermQuadForm_normSq_smul_one_sub_vecMulVec_eq_zero_iff [DecidableEq ι] {a : ι → 𝕜}
    (ha : a ≠ 0) (x : ι → 𝕜) :
    hermQuadForm
        (((∑ i, ‖a i‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) - Matrix.vecMulVec a (star a)) x = 0 ↔
      x ∈ Submodule.span 𝕜 {a} := by
  have hs : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0 := (sum_norm_sq_pos_of_ne_zero ha).ne'
  rw [hermQuadForm_normSq_smul_one_sub_vecMulVec_eq ha x, mul_eq_zero, or_iff_right hs]
  have hnorm0 :
      (∑ i, ‖((1 - rankOneProj a) *ᵥ x) i‖ ^ 2 = 0) ↔ x = rankOneProj a *ᵥ x := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_mulVec,
      one_mulVec, Pi.sub_apply, sub_eq_zero]
    exact funext_iff.symm
  rw [hnorm0, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨(((∑ i, ‖a i‖ ^ 2)⁻¹ : ℝ) : 𝕜) * (star a ⬝ᵥ x), ?_⟩
    rw [← rankOneProj_mulVec, ← hx]
  · rintro ⟨c, rfl⟩
    rw [rankOneProj_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_ofReal_sum_normSq, ← mul_assoc, mul_comm _ c, mul_assoc,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hs, RCLike.ofReal_one, mul_one]

/-- A scalar shift `(μ : 𝕜) • 1 - Q` of a Hermitian matrix `Q` is positive semidefinite if and
only if every eigenvalue of `Q` is at most `μ`. -/
theorem IsHermitian.posSemidef_smul_one_sub_iff [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) (μ : ℝ) :
    ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosSemidef ↔ ∀ i, hQ.eigenvalues i ≤ μ := by
  have hdiag : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) =
      Unitary.conjStarAlgAut 𝕜 _ hQ.eigenvectorUnitary
        (diagonal fun i => ((μ - hQ.eigenvalues i : ℝ) : 𝕜)) := by
    have h : (diagonal fun i => ((μ - hQ.eigenvalues i : ℝ) : 𝕜)) =
        (μ : 𝕜) • (1 : Matrix ι ι 𝕜) - diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, RCLike.real_smul_eq_coe_mul]
      · simp [hij]
    rw [h, map_sub, map_smul, map_one, ← hQ.spectral_theorem]
  rw [hdiag, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    posSemidef_diagonal_iff]
  simp only [RCLike.ofReal_nonneg, sub_nonneg]

/-- If every eigenvalue of a Hermitian matrix `Q` is bounded above by `μ`, then `(μ : 𝕜) • 1 - Q`
is positive semidefinite. -/
theorem IsHermitian.posSemidef_smul_one_sub_of_eigenvalues_le [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ : ℝ} (hμ : ∀ i, hQ.eigenvalues i ≤ μ) :
    ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosSemidef :=
  (IsHermitian.posSemidef_smul_one_sub_iff hQ μ).mpr hμ

/-- A scalar shift `(μ : 𝕜) • 1 - Q` of a Hermitian matrix `Q` is positive definite if and only if
every eigenvalue of `Q` is strictly less than `μ`. -/
theorem IsHermitian.posDef_smul_one_sub_iff [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) (μ : ℝ) :
    ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosDef ↔ ∀ i, hQ.eigenvalues i < μ := by
  have hdiag : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) =
      Unitary.conjStarAlgAut 𝕜 _ hQ.eigenvectorUnitary
        (diagonal fun i => ((μ - hQ.eigenvalues i : ℝ) : 𝕜)) := by
    have h : (diagonal fun i => ((μ - hQ.eigenvalues i : ℝ) : 𝕜)) =
        (μ : 𝕜) • (1 : Matrix ι ι 𝕜) - diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, RCLike.real_smul_eq_coe_mul]
      · simp [hij]
    rw [h, map_sub, map_smul, map_one, ← hQ.spectral_theorem]
  rw [hdiag, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    posDef_diagonal_iff]
  simp only [RCLike.ofReal_pos, sub_pos]

/-- If every eigenvalue of a Hermitian matrix `Q` is strictly less than `μ`, then
`(μ : 𝕜) • 1 - Q` is positive definite. -/
theorem IsHermitian.posDef_smul_one_sub_of_eigenvalues_lt [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ : ℝ} (hμ : ∀ i, hQ.eigenvalues i < μ) :
    ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosDef :=
  (IsHermitian.posDef_smul_one_sub_iff hQ μ).mpr hμ

/-- In the Loewner order, `Q ≤ (μ : 𝕜) • 1` if and only if every eigenvalue of `Q` is at most
`μ`. -/
theorem IsHermitian.le_smul_one_iff [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) (μ : ℝ) :
    Q ≤ (μ : 𝕜) • (1 : Matrix ι ι 𝕜) ↔ ∀ i, hQ.eigenvalues i ≤ μ :=
  le_iff.trans (IsHermitian.posSemidef_smul_one_sub_iff hQ μ)

/-- Every eigenvalue of a Hermitian matrix on a nonempty index type is at most the top sorted
eigenvalue `hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.eigenvalues_le_eigenvalues₀_zero [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) (i : ι) :
    hQ.eigenvalues i ≤ hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← e.apply_symm_apply i, hQ.eigenvalues_apply_equivOfCardEq]
  exact hQ.eigenvalues₀_antitone (Fin.zero_le _)

/-- On a nonempty index type, `Q ≤ (μ : 𝕜) • 1` in the Loewner order if and only if
`hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ`. -/
theorem IsHermitian.le_smul_one_iff_eigenvalues₀ [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) (μ : ℝ) :
    Q ≤ (μ : 𝕜) • (1 : Matrix ι ι 𝕜) ↔ hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ := by
  rw [IsHermitian.le_smul_one_iff hQ]
  refine ⟨fun h ↦ ?_, fun h i ↦ (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ i).trans h⟩
  simpa only [hQ.eigenvalues_apply_equivOfCardEq] using
    h ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) ⟨0, Fintype.card_pos⟩)

/-- The spectral diagonal majorant `(λmax : 𝕜) • 1 - Q` is positive semidefinite, where
`λmax = hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.posSemidef_eigenvalues₀_zero_smul_one_sub [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) :
    ((hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosSemidef :=
  IsHermitian.posSemidef_smul_one_sub_of_eigenvalues_le hQ
    (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ)

/-- In the Loewner order, a Hermitian matrix `Q` satisfies `Q ≤ (λmax : 𝕜) • 1`. -/
theorem IsHermitian.le_eigenvalues₀_zero_smul_one [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) :
    Q ≤ (hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • (1 : Matrix ι ι 𝕜) :=
  le_iff.mpr (IsHermitian.posSemidef_eigenvalues₀_zero_smul_one_sub hQ)

/-- **Rayleigh quotient characterization**: the top eigenvalue
`hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩` is the greatest value of `hermQuadForm Q x` on the
Euclidean unit sphere. -/
theorem IsHermitian.isGreatest_hermQuadForm_unitSphere [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) :
    IsGreatest {r : ℝ | ∃ x : ι → 𝕜, (∑ i, ‖x i‖ ^ 2 = 1) ∧ r = hermQuadForm Q x}
      (hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨0, Fintype.card_pos⟩
  let v : ι → 𝕜 := ⇑(hQ.eigenvectorBasis i₀)
  refine ⟨⟨v, ?_, ?_⟩, ?_⟩
  · rw [← hermQuadForm_one, hermQuadForm_def, one_mulVec]
    change RCLike.re (star (hQ.eigenvectorBasis i₀).ofLp ⬝ᵥ (hQ.eigenvectorBasis i₀).ofLp) = 1
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp
  · rw [← hQ.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    exact hQ.eigenvalues_eq i₀
  · rintro r ⟨x, hx, rfl⟩
    have hle := hermQuadForm_le_of_le (IsHermitian.le_eigenvalues₀_zero_smul_one hQ) x
    simpa only [hermQuadForm_coe_smul, hermQuadForm_one, hx, mul_one] using hle

/-- **Trace bound for PSD matrices**: the largest eigenvalue of a positive-semidefinite matrix is
at most the real part of its trace. -/
theorem PosSemidef.eigenvalues₀_zero_le_re_trace [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) :
    hQ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ RCLike.re Q.trace := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨0, Fintype.card_pos⟩
  have htr : RCLike.re Q.trace = ∑ i, hQ.isHermitian.eigenvalues i := by
    have h := congrArg RCLike.re hQ.isHermitian.trace_eq_sum_eigenvalues
    simpa only [map_sum, RCLike.ofReal_re] using h
  rw [htr, ← hQ.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
  exact Finset.single_le_sum (fun i _ ↦ hQ.eigenvalues_nonneg i) (Finset.mem_univ i₀)

/-- Every positive-semidefinite matrix satisfies `Q ≤ (RCLike.re Q.trace : 𝕜) • 1` in the Loewner
order. -/
theorem PosSemidef.le_trace_smul_one [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) :
    Q ≤ (RCLike.re Q.trace : 𝕜) • (1 : Matrix ι ι 𝕜) := by
  rw [IsHermitian.le_smul_one_iff hQ.isHermitian]
  intro i
  have htr : RCLike.re Q.trace = ∑ j, hQ.isHermitian.eigenvalues j := by
    have h := congrArg RCLike.re hQ.isHermitian.trace_eq_sum_eigenvalues
    simpa only [map_sum, RCLike.ofReal_re] using h
  rw [htr]
  exact Finset.single_le_sum (fun j _ ↦ hQ.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The real part of the trace of `a aᴴ` equals `‖a‖₂²`. -/
theorem re_trace_vecMulVec_self_star (a : ι → 𝕜) :
    RCLike.re (Matrix.vecMulVec a (star a)).trace = ∑ i, ‖a i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- On a nonempty index type, the largest eigenvalue of `a aᴴ` equals `‖a‖₂²`. -/
theorem eigenvalues₀_zero_vecMulVec_self_star [DecidableEq ι] [Nonempty ι] (a : ι → 𝕜) :
    (isHermitian_vecMulVec_self_star a).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ∑ i, ‖a i‖ ^ 2 := by
  have hle : (isHermitian_vecMulVec_self_star a).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      ∑ i, ‖a i‖ ^ 2 :=
    (IsHermitian.le_smul_one_iff_eigenvalues₀ (isHermitian_vecMulVec_self_star a) _).mp
      (vecMulVec_self_star_le_normSq_smul_one a)
  by_cases ha : a = 0
  · subst ha
    have hge : 0 ≤ (isHermitian_vecMulVec_self_star (0 : ι → 𝕜)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
      (posSemidef_vecMulVec_self_star (0 : ι → 𝕜)).eigenvalues₀_nonneg _
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hle ⊢
    exact le_antisymm hle hge
  · have hspos : 0 < ∑ i, ‖a i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero ha
    let r : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hspos
    have hrsq : r ^ 2 = ∑ i, ‖a i‖ ^ 2 := Real.sq_sqrt hspos.le
    let u : ι → 𝕜 := ((r⁻¹ : ℝ) : 𝕜) • a
    have hu : ∑ i, ‖u i‖ ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hrpos.le), mul_pow, ← Finset.mul_sum, hrsq,
        inv_pow, inv_mul_cancel₀ hspos.ne']
    have hval : hermQuadForm (Matrix.vecMulVec a (star a)) u = ∑ i, ‖a i‖ ^ 2 := by
      rw [hermQuadForm_vecMulVec_self_star]
      simp only [u, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_ofReal_sum_normSq,
        ← RCLike.ofReal_mul, RCLike.norm_ofReal, ← hrsq]
      rw [abs_of_nonneg (by positivity)]
      field_simp [hrpos.ne']
    have hge := (IsHermitian.isGreatest_hermQuadForm_unitSphere
      (isHermitian_vecMulVec_self_star a)).2 ⟨u, hu, hval.symm⟩
    exact le_antisymm hle hge

/-- On a nonempty index type, the largest eigenvalue of `a aᴴ` equals the real part of its
trace. -/
theorem eigenvalues₀_zero_vecMulVec_self_star_eq_re_trace [DecidableEq ι] [Nonempty ι]
    (a : ι → 𝕜) :
    (isHermitian_vecMulVec_self_star a).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      RCLike.re (Matrix.vecMulVec a (star a)).trace :=
  (eigenvalues₀_zero_vecMulVec_self_star a).trans (re_trace_vecMulVec_self_star a).symm

/-- **Sphere-constrained quadratic majorization**: on any sphere `∑ i, ‖x i‖ ^ 2 = R`, a
Hermitian quadratic form `hermQuadForm Q x` is majorized linearly at `x₀` using the largest
eigenvalue `λmax = hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.hermQuadForm_le_sphereMajorant [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {R : ℝ} {x x₀ : ι → 𝕜}
    (hx : ∑ i, ‖x i‖ ^ 2 = R) (hx₀ : ∑ i, ‖x₀ i‖ ^ 2 = R) :
    hermQuadForm Q x ≤
      2 * RCLike.re
          (star x ⬝ᵥ (Q - (hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • 1) *ᵥ x₀) +
        2 * hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * R - hermQuadForm Q x₀ := by
  have hM : ((hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  have h := IsHermitian.hermQuadForm_le_majorant hQ hM
    (IsHermitian.posSemidef_eigenvalues₀_zero_smul_one_sub hQ) x x₀
  simp only [hermQuadForm_sub, hermQuadForm_coe_smul, hermQuadForm_one, hx, hx₀] at h
  linarith

/-- Tightness of the sphere-constrained linear majorant at the anchor point `x₀`. -/
theorem IsHermitian.hermQuadForm_sphereMajorant_self [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {R : ℝ} {x₀ : ι → 𝕜}
    (hx₀ : ∑ i, ‖x₀ i‖ ^ 2 = R) :
    2 * RCLike.re
          (star x₀ ⬝ᵥ (Q - (hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • 1) *ᵥ x₀) +
        2 * hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * R - hermQuadForm Q x₀ =
      hermQuadForm Q x₀ := by
  have hM : ((hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  have h := IsHermitian.hermQuadForm_majorant_self hQ hM x₀
  simp only [hermQuadForm_sub, hermQuadForm_coe_smul, hermQuadForm_one, hx₀] at h
  linarith

/-- Exact residual of the sphere-constrained affine majorant for arbitrary `μ : ℝ`. -/
theorem IsHermitian.hermQuadForm_sphereMajorant_sub [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) (μ R : ℝ) {x y : ι → 𝕜}
    (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    (2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y) -
        hermQuadForm Q x =
      hermQuadForm ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) (x - y) := by
  have hM : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  rw [IsHermitian.hermQuadForm_sub_matrix_sub_vec hQ hM x y]
  simp only [hermQuadForm_sub, hermQuadForm_coe_smul, hermQuadForm_one, hx, hy]
  ring

/-- Sphere-constrained quadratic majorization for any `μ : ℝ` bounding all eigenvalues of `Q`
above. -/
theorem IsHermitian.hermQuadForm_le_sphereMajorant_of_le [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ} (hμ : ∀ i, hQ.eigenvalues i ≤ μ)
    {x y : ι → 𝕜} (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    hermQuadForm Q x ≤
      2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y := by
  have hres := IsHermitian.hermQuadForm_sphereMajorant_sub hQ μ R hx hy
  have hnn := PosSemidef.hermQuadForm_nonneg
    (IsHermitian.posSemidef_smul_one_sub_of_eigenvalues_le hQ hμ) (x - y)
  linarith

/-- Sphere-constrained quadratic majorization for any `μ : ℝ` with
`hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ`. -/
theorem IsHermitian.hermQuadForm_le_sphereMajorant_of_eigenvalues₀_le [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ)
    {x y : ι → 𝕜} (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    hermQuadForm Q x ≤
      2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y :=
  IsHermitian.hermQuadForm_le_sphereMajorant_of_le hQ
    (fun i ↦ (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ i).trans hμ) hx hy

/-- On the Euclidean sphere `{x | ∑ i, ‖x i‖ ^ 2 = R}`, the affine sphere surrogate is an
`PaperLib.Optimization.IsMajorizerOn` for `hermQuadForm Q` whenever
`∀ i, hQ.eigenvalues i ≤ μ`. -/
theorem IsHermitian.isMajorizerOn_sphereMajorant [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ : ℝ} (hμ : ∀ i, hQ.eigenvalues i ≤ μ) (R : ℝ) :
    Optimization.IsMajorizerOn (hermQuadForm Q)
      (fun x y ↦ 2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y)
      {x : ι → 𝕜 | ∑ i, ‖x i‖ ^ 2 = R} := by
  rw [Optimization.isMajorizerOn_iff]
  intro y hy
  refine ⟨?_, fun x hx ↦ IsHermitian.hermQuadForm_le_sphereMajorant_of_le hQ hμ hx hy⟩
  have hres := IsHermitian.hermQuadForm_sphereMajorant_sub hQ μ R hy hy
  rw [sub_self, hermQuadForm_zero_right] at hres
  linarith

/-- On the Euclidean sphere `{x | ∑ i, ‖x i‖ ^ 2 = R}`, the affine sphere surrogate is an
`PaperLib.Optimization.IsMajorizerOn` for `hermQuadForm Q` whenever
`hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ`. -/
theorem IsHermitian.isMajorizerOn_sphereMajorant_of_eigenvalues₀_le [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ μ) (R : ℝ) :
    Optimization.IsMajorizerOn (hermQuadForm Q)
      (fun x y ↦ 2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y)
      {x : ι → 𝕜 | ∑ i, ‖x i‖ ^ 2 = R} :=
  IsHermitian.isMajorizerOn_sphereMajorant hQ
    (fun i ↦ (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ i).trans hμ) R

/-- A shifted Hermitian matrix `(ν : 𝕜) • 1 + Q` is positive semidefinite if and only if
`-hQ.eigenvalues i ≤ ν` for every `i`. -/
theorem IsHermitian.posSemidef_smul_one_add_iff [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q.IsHermitian) (ν : ℝ) :
    ((ν : 𝕜) • (1 : Matrix ι ι 𝕜) + Q).PosSemidef ↔ ∀ i, -hQ.eigenvalues i ≤ ν := by
  have hdiag : ((ν : 𝕜) • (1 : Matrix ι ι 𝕜) + Q) =
      Unitary.conjStarAlgAut 𝕜 _ hQ.eigenvectorUnitary
        (diagonal fun i => ((ν + hQ.eigenvalues i : ℝ) : 𝕜)) := by
    have h : (diagonal fun i => ((ν + hQ.eigenvalues i : ℝ) : 𝕜)) =
        (ν : 𝕜) • (1 : Matrix ι ι 𝕜) + diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · simp [hij, RCLike.real_smul_eq_coe_mul]
      · simp [hij]
    rw [h, map_add, map_smul, map_one, ← hQ.spectral_theorem]
  rw [hdiag, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    posSemidef_diagonal_iff]
  simp only [RCLike.ofReal_nonneg]
  refine forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Affine minorizer on the Euclidean sphere: whenever `∀ i, -hQ.eigenvalues i ≤ ν`,
`-2 * ν * R - hermQuadForm Q y + 2 * \mathrm{Re}(xᴴ (Q + ν • 1) y) ≤ hermQuadForm Q x`. -/
theorem IsHermitian.sphereMinorant_le_hermQuadForm [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {ν R : ℝ} (hν : ∀ i, -hQ.eigenvalues i ≤ ν)
    {x y : ι → 𝕜} (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    -2 * ν * R - hermQuadForm Q y + 2 * RCLike.re (star x ⬝ᵥ (Q + (ν : 𝕜) • 1) *ᵥ y) ≤
      hermQuadForm Q x := by
  have hM : ((ν : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  have hpsd : ((ν : 𝕜) • (1 : Matrix ι ι 𝕜) - (-Q)).PosSemidef := by
    rw [sub_neg_eq_add]
    exact (IsHermitian.posSemidef_smul_one_add_iff hQ ν).mpr hν
  have hmaj := IsHermitian.hermQuadForm_le_majorant hQ.neg hM hpsd x y
  have hcross :
      RCLike.re (star x ⬝ᵥ (-Q - (ν : 𝕜) • 1) *ᵥ y) =
        -RCLike.re (star x ⬝ᵥ (Q + (ν : 𝕜) • 1) *ᵥ y) := by
    have hmat : -Q - (ν : 𝕜) • (1 : Matrix ι ι 𝕜) = -(Q + (ν : 𝕜) • 1) := by abel
    rw [hmat, neg_mulVec, dotProduct_neg, map_neg]
  rw [sub_neg_eq_add] at hmaj
  simp only [hermQuadForm_neg, hermQuadForm_add, hermQuadForm_coe_smul, hermQuadForm_one,
    hx, hy, hcross] at hmaj
  linarith

/-- Tightness of the sphere-constrained affine minorizer at `x = y`. -/
theorem IsHermitian.hermQuadForm_sphereMinorant_self [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) (ν : ℝ) {R : ℝ} {y : ι → 𝕜}
    (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    -2 * ν * R - hermQuadForm Q y + 2 * RCLike.re (star y ⬝ᵥ (Q + (ν : 𝕜) • 1) *ᵥ y) =
      hermQuadForm Q y := by
  have hM : ((ν : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
    isHermitian_one.smul (RCLike.im_eq_zero_iff_isSelfAdjoint.mp (RCLike.ofReal_im _))
  have hself := IsHermitian.hermQuadForm_majorant_self hQ.neg hM y
  have hcross :
      RCLike.re (star y ⬝ᵥ (-Q - (ν : 𝕜) • 1) *ᵥ y) =
        -RCLike.re (star y ⬝ᵥ (Q + (ν : 𝕜) • 1) *ᵥ y) := by
    have hmat : -Q - (ν : 𝕜) • (1 : Matrix ι ι 𝕜) = -(Q + (ν : 𝕜) • 1) := by abel
    rw [hmat, neg_mulVec, dotProduct_neg, map_neg]
  rw [sub_neg_eq_add] at hself
  simp only [hermQuadForm_neg, hermQuadForm_add, hermQuadForm_coe_smul, hermQuadForm_one,
    hy, hcross] at hself
  linarith

/-- Tangent linear minorizer on the Euclidean sphere for a positive-semidefinite matrix (`ν = 0`):
`2 * \mathrm{Re}(xᴴ Q y) - hermQuadForm Q y ≤ hermQuadForm Q x`. -/
theorem PosSemidef.sphereMinorant_zero_le_hermQuadForm
    {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) {R : ℝ} {x y : ι → 𝕜}
    (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    2 * RCLike.re (star x ⬝ᵥ Q *ᵥ y) - hermQuadForm Q y ≤ hermQuadForm Q x := by
  classical
  have h := IsHermitian.sphereMinorant_le_hermQuadForm hQ.isHermitian
    (fun i ↦ neg_nonpos.mpr (hQ.eigenvalues_nonneg i)) hx hy
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, mul_zero, zero_mul, zero_sub] at h
  linarith

/-- Closed-form MM sphere update minimizing the sphere majorizer `g_sph(·, y)` on the sphere
`{x | ∑ i, ‖x i‖ ^ 2 = R}` for curvature parameter `μ`. -/
@[expose]
noncomputable def sphereMMUpdate [DecidableEq ι] (Q : Matrix ι ι 𝕜) (μ R : ℝ)
    (y : ι → 𝕜) : ι → 𝕜 :=
  let z := ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y
  ((Real.sqrt R / Real.sqrt (∑ i, ‖z i‖ ^ 2) : ℝ) : 𝕜) • z

/-- Definitional unfolding of `PaperLib.Matrix.sphereMMUpdate`. -/
theorem sphereMMUpdate_def [DecidableEq ι] (Q : Matrix ι ι 𝕜) (μ R : ℝ) (y : ι → 𝕜) :
    sphereMMUpdate Q μ R y =
      ((Real.sqrt R / Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) : ℝ) :
          𝕜) •
        (((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) :=
  rfl

/-- When `hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ` and `0 < R`, any `y` on the sphere
`∑ i, ‖y i‖ ^ 2 = R` satisfies `((μ : 𝕜) • 1 - Q) *ᵥ y ≠ 0`. -/
theorem IsHermitian.smul_one_sub_mulVec_ne_zero [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {y : ι → 𝕜}
    (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y ≠ 0 := by
  have hpd : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q).PosDef :=
    IsHermitian.posDef_smul_one_sub_of_eigenvalues_lt hQ
      fun i ↦ (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ i).trans_lt hμ
  have hy0 : y ≠ 0 := by
    intro h0
    subst h0
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hy
    linarith
  intro hz
  exact hy0 (hpd.mulVec_injective (hz.trans (mulVec_zero _).symm))

/-- The MM sphere update `sphereMMUpdate Q μ R y` lies on the sphere `∑ i, ‖x i‖ ^ 2 = R`. -/
theorem IsHermitian.sphereMMUpdate_mem_sphere [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {y : ι → 𝕜}
    (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    ∑ i, ‖sphereMMUpdate Q μ R y i‖ ^ 2 = R := by
  have hz : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y ≠ 0 :=
    IsHermitian.smul_one_sub_mulVec_ne_zero hQ hμ hR hy
  have hznorm : 0 < ∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2 :=
    sum_norm_sq_pos_of_ne_zero hz
  have hc : 0 ≤ Real.sqrt R /
      Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sphereMMUpdate_def]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hc,
    mul_pow, ← Finset.mul_sum, div_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hznorm.le]
  exact div_mul_cancel₀ R hznorm.ne'

/-- Exact scaled-distance identity for the sphere majorizer gap relative to
`sphereMMUpdate Q μ R y`. -/
theorem IsHermitian.sphereMajorant_sub_sphereMMUpdate [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {x y : ι → 𝕜}
    (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    (2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y) -
        (2 * RCLike.re (star (sphereMMUpdate Q μ R y) ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) +
          2 * μ * R - hermQuadForm Q y) =
      (Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) / Real.sqrt R) *
        ∑ i, ‖x i - sphereMMUpdate Q μ R y i‖ ^ 2 := by
  let z := ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y
  let T := sphereMMUpdate Q μ R y
  have hz : z ≠ 0 := IsHermitian.smul_one_sub_mulVec_ne_zero hQ hμ hR hy
  have hznorm : 0 < ∑ i, ‖z i‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz
  let c : ℝ := Real.sqrt R / Real.sqrt (∑ i, ‖z i‖ ^ 2)
  have hcpos : 0 < c := div_pos (Real.sqrt_pos.mpr hR) (Real.sqrt_pos.mpr hznorm)
  have hTmem : ∑ i, ‖T i‖ ^ 2 = R := IsHermitian.sphereMMUpdate_mem_sphere hQ hμ hR hy
  have hTdef : T = (c : 𝕜) • z := rfl
  have hnegz : (Q - (μ : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ y = -z := by
    rw [← neg_sub ((μ : 𝕜) • 1) Q, neg_mulVec]
  have hdiff_sq (w : ι → 𝕜) (hw : ∑ i, ‖w i‖ ^ 2 = R) :
      ∑ i, ‖w i - T i‖ ^ 2 = 2 * R - 2 * c * RCLike.re (star w ⬝ᵥ z) := by
    have hpt (i : ι) :
        ‖w i - T i‖ ^ 2 = ‖w i‖ ^ 2 + ‖T i‖ ^ 2 - 2 * RCLike.re (star (w i) * T i) := by
      rw [← RCLike.normSq_eq_def', RCLike.normSq_sub, RCLike.normSq_eq_def',
        RCLike.normSq_eq_def']
      have hre : RCLike.re (w i * (starRingEnd 𝕜) (T i)) = RCLike.re (star (w i) * T i) := by
        rw [← RCLike.conj_re (w i * (starRingEnd 𝕜) (T i)), map_mul, RCLike.conj_conj,
          RCLike.star_def, mul_comm]
      rw [hre]
    have hreT : RCLike.re (star w ⬝ᵥ T) = c * RCLike.re (star w ⬝ᵥ z) := by
      rw [hTdef, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul]
    calc
      ∑ i, ‖w i - T i‖ ^ 2
          = ∑ i, ‖w i‖ ^ 2 + ∑ i, ‖T i‖ ^ 2 - 2 * ∑ i, RCLike.re (star (w i) * T i) := by
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * R - 2 * c * RCLike.re (star w ⬝ᵥ z) := by
            rw [hw, hTmem, ← map_sum, ← dotProduct]
            change R + R - 2 * RCLike.re (star w ⬝ᵥ T) = 2 * R - 2 * c * RCLike.re (star w ⬝ᵥ z)
            rw [hreT]
            ring
  have hT0 := hdiff_sq T hTmem
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hT0
  have hx0 := hdiff_sq x hx
  have hsub :
      (2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y) -
          (2 * RCLike.re (star T ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y) =
        2 * RCLike.re (star T ⬝ᵥ z) - 2 * RCLike.re (star x ⬝ᵥ z) := by
    rw [hnegz, dotProduct_neg, map_neg, dotProduct_neg, map_neg]
    ring
  rw [hsub]
  have hmul :
      c * (2 * RCLike.re (star T ⬝ᵥ z) - 2 * RCLike.re (star x ⬝ᵥ z)) =
        ∑ i, ‖x i - T i‖ ^ 2 := by
    linarith
  have hinv : c⁻¹ = Real.sqrt (∑ i, ‖z i‖ ^ 2) / Real.sqrt R := inv_div _ _
  calc
    2 * RCLike.re (star T ⬝ᵥ z) - 2 * RCLike.re (star x ⬝ᵥ z)
        = c⁻¹ * (c * (2 * RCLike.re (star T ⬝ᵥ z) - 2 * RCLike.re (star x ⬝ᵥ z))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    _ = (Real.sqrt (∑ i, ‖z i‖ ^ 2) / Real.sqrt R) * ∑ i, ‖x i - T i‖ ^ 2 := by
          rw [hmul, hinv]

/-- `sphereMMUpdate Q μ R y` minimizes the anchored sphere majorizer over the sphere `S_R`. -/
theorem IsHermitian.isMinOn_sphereMajorant_sphereMMUpdate [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {y : ι → 𝕜}
    (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    IsMinOn
      (fun x ↦ 2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y)
      {x : ι → 𝕜 | ∑ i, ‖x i‖ ^ 2 = R} (sphereMMUpdate Q μ R y) := by
  intro x hx
  change
    2 * RCLike.re (star (sphereMMUpdate Q μ R y) ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R -
        hermQuadForm Q y ≤
      2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y
  have hgap := IsHermitian.sphereMajorant_sub_sphereMMUpdate hQ hμ hR hx hy
  have hnonneg :
      0 ≤ (Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) /
          Real.sqrt R) * ∑ i, ‖x i - sphereMMUpdate Q μ R y i‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness of the sphere majorizer minimizer on `S_R` when `hQ.eigenvalues₀ ⟨0, ...⟩ < μ` and
`0 < R`. -/
theorem IsHermitian.eq_sphereMMUpdate_of_isMinOn [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {x y : ι → 𝕜}
    (hx : ∑ i, ‖x i‖ ^ 2 = R) (hy : ∑ i, ‖y i‖ ^ 2 = R)
    (hmin : IsMinOn
      (fun w ↦ 2 * RCLike.re (star w ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y)
      {w : ι → 𝕜 | ∑ i, ‖w i‖ ^ 2 = R} x) :
    x = sphereMMUpdate Q μ R y := by
  have hTmem : ∑ i, ‖sphereMMUpdate Q μ R y i‖ ^ 2 = R :=
    IsHermitian.sphereMMUpdate_mem_sphere hQ hμ hR hy
  have hle := hmin hTmem
  change
    2 * RCLike.re (star x ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R - hermQuadForm Q y ≤
      2 * RCLike.re (star (sphereMMUpdate Q μ R y) ⬝ᵥ (Q - (μ : 𝕜) • 1) *ᵥ y) + 2 * μ * R -
        hermQuadForm Q y at hle
  have hgap := IsHermitian.sphereMajorant_sub_sphereMMUpdate hQ hμ hR hx hy
  have hznorm : 0 < ∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2 :=
    sum_norm_sq_pos_of_ne_zero (IsHermitian.smul_one_sub_mulVec_ne_zero hQ hμ hR hy)
  have hfac :
      0 < Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) / Real.sqrt R :=
    div_pos (Real.sqrt_pos.mpr hznorm) (Real.sqrt_pos.mpr hR)
  have hsqle : ∑ i, ‖x i - sphereMMUpdate Q μ R y i‖ ^ 2 ≤ 0 := by
    have hmul :
        (Real.sqrt (∑ i, ‖(((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - Q) *ᵥ y) i‖ ^ 2) / Real.sqrt R) *
          ∑ i, ‖x i - sphereMMUpdate Q μ R y i‖ ^ 2 ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hmul hfac
  have hsq0 : ∑ i, ‖x i - sphereMMUpdate Q μ R y i‖ ^ 2 = 0 :=
    le_antisymm hsqle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq0
  ext i
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))))

/-- Sphere MM descent inequality: `hermQuadForm Q (sphereMMUpdate Q μ R y) ≤ hermQuadForm Q y`. -/
theorem IsHermitian.hermQuadForm_sphereMMUpdate_le [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) {μ R : ℝ}
    (hμ : hQ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < μ) (hR : 0 < R) {y : ι → 𝕜}
    (hy : ∑ i, ‖y i‖ ^ 2 = R) :
    hermQuadForm Q (sphereMMUpdate Q μ R y) ≤ hermQuadForm Q y := by
  have hmaj := IsHermitian.isMajorizerOn_sphereMajorant hQ
    (fun i ↦ (IsHermitian.eigenvalues_le_eigenvalues₀_zero hQ i).trans hμ.le) R
  exact hmaj.le_of_isMinOn hy (IsHermitian.sphereMMUpdate_mem_sphere hQ hμ hR hy)
    (IsHermitian.isMinOn_sphereMajorant_sphereMMUpdate hQ hμ hR hy)

end SpectralMajorants

section Witnesses

/-- **Positive complex `Fin 2` witness**: for
`L = Matrix.vecMulVec ![1, -Complex.I] (star ![1, -Complex.I])` and `M = diagonal ![(2 : ℂ), 2]`
over `ℂ`, `L` and `M` are Hermitian with `(M - L).PosSemidef`, and at the distinct unit vectors
`x = ![1, 0]` and `x₀ = ![0, 1]` the majorization inequality is strict. -/
private theorem hermQuadForm_complex_fin_two_witness :
    (Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I])).IsHermitian ∧
      (diagonal ![(2 : ℂ), 2]).IsHermitian ∧
      (diagonal ![(2 : ℂ), 2] -
        Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I])).PosSemidef ∧
      (![(1 : ℂ), 0] ≠ ![(0 : ℂ), 1]) ∧
      hermQuadForm (Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I]))
          ![(1 : ℂ), 0] <
        hermQuadForm (diagonal ![(2 : ℂ), 2]) ![(1 : ℂ), 0] +
          2 * RCLike.re (star ![(1 : ℂ), 0] ⬝ᵥ
            (Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I]) -
              diagonal ![(2 : ℂ), 2]) *ᵥ ![(0 : ℂ), 1]) +
          hermQuadForm (diagonal ![(2 : ℂ), 2] -
              Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I]))
            ![(0 : ℂ), 1] := by
  let a : Fin 2 → ℂ := ![1, -Complex.I]
  have hL : (Matrix.vecMulVec a (star a)).IsHermitian := isHermitian_vecMulVec_self_star a
  have hM : (diagonal ![(2 : ℂ), 2]).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hdiag : diagonal ![(2 : ℂ), 2] =
      ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Fin.sum_univ_two] <;> norm_num
  have hML : (diagonal ![(2 : ℂ), 2] - Matrix.vecMulVec a (star a)).PosSemidef := by
    rw [hdiag]
    exact posSemidef_normSq_smul_one_sub_vecMulVec a
  have hne : ![(1 : ℂ), 0] ≠ ![(0 : ℂ), 1] := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hL0 : hermQuadForm (Matrix.vecMulVec a (star a)) ![(1 : ℂ), 0] = 1 := by
    rw [hermQuadForm_vecMulVec_self_star]
    simp [a, dotProduct, Fin.sum_univ_two]
  have hM0 : hermQuadForm (diagonal ![(2 : ℂ), 2]) ![(1 : ℂ), 0] = 2 := by
    simp [Fin.sum_univ_two]
  have hML0 : hermQuadForm (diagonal ![(2 : ℂ), 2] - Matrix.vecMulVec a (star a))
      ![(0 : ℂ), 1] = 1 := by
    rw [hermQuadForm_sub, hermQuadForm_vecMulVec_self_star]
    simp [a, dotProduct, Fin.sum_univ_two]
    norm_num
  have hcross : RCLike.re (star ![(1 : ℂ), 0] ⬝ᵥ
      (Matrix.vecMulVec a (star a) - diagonal ![(2 : ℂ), 2]) *ᵥ ![(0 : ℂ), 1]) = 0 := by
    rw [sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    simp [a, dotProduct, mulVec, Fin.sum_univ_two]
  have hlt :
      hermQuadForm (Matrix.vecMulVec a (star a)) ![(1 : ℂ), 0] <
        hermQuadForm (diagonal ![(2 : ℂ), 2]) ![(1 : ℂ), 0] +
          2 * RCLike.re (star ![(1 : ℂ), 0] ⬝ᵥ
            (Matrix.vecMulVec a (star a) - diagonal ![(2 : ℂ), 2]) *ᵥ ![(0 : ℂ), 1]) +
          hermQuadForm (diagonal ![(2 : ℂ), 2] - Matrix.vecMulVec a (star a)) ![(0 : ℂ), 1] := by
    rw [hL0, hM0, hML0, hcross]
    norm_num
  exact ⟨hL, hM, hML, hne, hlt⟩

/-- **Sharpness counterexample**: for `M = diagonal ![1, 0]` and `L = diagonal ![1, 2]` over any
`RCLike` scalar field `𝕜`, both matrices are Hermitian, `(M - L).PosSemidef` fails, and the
quadratic majorization inequality fails strictly at `x = ![0, 1]` and `x₀ = ![0, 0]`. -/
private theorem hermQuadForm_majorant_sharpness_witness {𝕜 : Type*} [RCLike 𝕜] :
    (diagonal ![(1 : 𝕜), 2]).IsHermitian ∧
      (diagonal ![(1 : 𝕜), 0]).IsHermitian ∧
      ¬ (diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]).PosSemidef ∧
      hermQuadForm (diagonal ![(1 : 𝕜), 0]) ![(0 : 𝕜), 1] +
          2 * RCLike.re (star ![(0 : 𝕜), 1] ⬝ᵥ
            (diagonal ![(1 : 𝕜), 2] - diagonal ![(1 : 𝕜), 0]) *ᵥ ![(0 : 𝕜), 0]) +
          hermQuadForm (diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]) ![(0 : 𝕜), 0] <
        hermQuadForm (diagonal ![(1 : 𝕜), 2]) ![(0 : 𝕜), 1] := by
  have hL : (diagonal ![(1 : 𝕜), 2]).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp
  have hM : (diagonal ![(1 : 𝕜), 0]).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp
  have hnot : ¬ (diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]).PosSemidef := by
    intro hpsd
    have h1 : 0 ≤ (diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]) 1 1 :=
      hpsd.diag_nonneg (i := 1)
    have hre : 0 ≤ RCLike.re ((diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]) 1 1) := by
      simpa using (RCLike.le_iff_re_im.mp h1).1
    simp at hre
    linarith
  have hlt :
      hermQuadForm (diagonal ![(1 : 𝕜), 0]) ![(0 : 𝕜), 1] +
          2 * RCLike.re (star ![(0 : 𝕜), 1] ⬝ᵥ
            (diagonal ![(1 : 𝕜), 2] - diagonal ![(1 : 𝕜), 0]) *ᵥ ![(0 : 𝕜), 0]) +
          hermQuadForm (diagonal ![(1 : 𝕜), 0] - diagonal ![(1 : 𝕜), 2]) ![(0 : 𝕜), 0] <
        hermQuadForm (diagonal ![(1 : 𝕜), 2]) ![(0 : 𝕜), 1] := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hL, hM, hnot, hlt⟩

/-- **Complex `2 × 2` spectral and sphere MM witness**: for `a = ![1, -Complex.I]` and
`Q = Matrix.vecMulVec a (star a)` over `ℂ`, verifies the tight spectral majorant `2 • 1 - Q ⪰ 0`,
`λmax(Q) = ‖a‖₂² = \mathrm{Re}(\mathrm{tr} Q) = 2`, the unit-sphere majorant at `y = ![1, 0]`
evaluated at `![0, 1]` and at the null eigenvector `v₂ = (1/√2) • ![1, Complex.I]`, and the
failure of `1 - Q ⪰ 0` both on `ℂ²` and on `S₁` at `x = ![0, Complex.I]` with negative
residual. -/
private theorem hermQuadForm_sphere_fin_two_witness :
    let a : Fin 2 → ℂ := ![1, -Complex.I]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec a (star a)
    let y : Fin 2 → ℂ := ![1, 0]
    let x : Fin 2 → ℂ := ![0, Complex.I]
    let v₁ : Fin 2 → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • a
    let v₂ : Fin 2 → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ![(1 : ℂ), Complex.I]
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q).PosSemidef ∧
      (isHermitian_vecMulVec_self_star a).eigenvalues₀ ⟨0, by decide⟩ = 2 ∧
      ∑ i, ‖a i‖ ^ 2 = 2 ∧
      RCLike.re Q.trace = 2 ∧
      (∑ i, ‖y i‖ ^ 2 = 1) ∧
      (∑ i, ‖v₂ i‖ ^ 2 = 1) ∧
      (∀ w : Fin 2 → ℂ,
        2 * RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y =
          3 - 2 * RCLike.re (w 0 - Complex.I * w 1)) ∧
      (∀ w : Fin 2 → ℂ, ∑ i, ‖w i‖ ^ 2 = 1 →
        (2 * RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y) -
          hermQuadForm Q w = ‖(w 0 - 1) - Complex.I * w 1‖ ^ 2) ∧
      (2 * RCLike.re (star ![(0 : ℂ), 1] ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 -
          hermQuadForm Q y = 3 ∧
        hermQuadForm Q ![(0 : ℂ), 1] = 1) ∧
      (2 * RCLike.re (star v₂ ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y =
          3 - 2 * Real.sqrt 2 ∧
        hermQuadForm Q v₂ = 0 ∧
        hermQuadForm Q v₂ <
          2 * RCLike.re (star v₂ ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y) ∧
      ¬ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q).PosSemidef ∧
      hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) a = -2 ∧
      hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) v₁ = -1 ∧
      (hermQuadForm (1 : Matrix (Fin 2) (Fin 2) ℂ) v₁ +
          2 * RCLike.re (star v₁ ⬝ᵥ (Q - 1) *ᵥ 0) +
          hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) 0 <
        hermQuadForm Q v₁) ∧
      (∑ i, ‖x i‖ ^ 2 = 1) ∧
      (2 * RCLike.re (star x ⬝ᵥ (Q - (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ y) + 2 * 1 * 1 -
          hermQuadForm Q y = -1 ∧
        hermQuadForm Q x = 1 ∧
        hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) (x - y) = -2) := by
  intro a Q y x v₁ v₂
  have ha_norm : ∑ i, ‖a i‖ ^ 2 = 2 := by
    simp [a, Fin.sum_univ_two]
    norm_num
  have hQ_psd2 : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q).PosSemidef := by
    simpa only [Q, ha_norm, RCLike.ofReal_ofNat] using posSemidef_normSq_smul_one_sub_vecMulVec a
  have heig : (isHermitian_vecMulVec_self_star a).eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    simpa only [ha_norm] using eigenvalues₀_zero_vecMulVec_self_star a
  have htr : RCLike.re Q.trace = 2 := by
    rw [re_trace_vecMulVec_self_star, ha_norm]
  have hy_sph : ∑ i, ‖y i‖ ^ 2 = 1 := by
    simp [y, Fin.sum_univ_two]
  have hx_sph : ∑ i, ‖x i‖ ^ 2 = 1 := by
    simp [x, Fin.sum_univ_two]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos.le
  have hinv_norm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, h2sq]
    norm_num
  have hv₂_sph : ∑ i, ‖v₂ i‖ ^ 2 = 1 := by
    have hs2 : ∑ i : Fin 2, ‖(![(1 : ℂ), Complex.I]) i‖ ^ 2 = 2 := by
      simp [Fin.sum_univ_two]
      norm_num
    simp only [v₂, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [hs2, hinv_norm]
    norm_num
  have hQy : hermQuadForm Q y = 1 := by
    rw [hermQuadForm_vecMulVec_self_star]
    simp [a, y, dotProduct, Fin.sum_univ_two]
  have hg₂_eq : ∀ w : Fin 2 → ℂ,
      2 * RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y =
        3 - 2 * RCLike.re (w 0 - Complex.I * w 1) := by
    intro w
    have hdot :
        RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) =
          -RCLike.re (w 0 - Complex.I * w 1) := by
      rw [sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_mulVec, one_mulVec]
      simp [a, y, dotProduct, Fin.sum_univ_two]
      ring
    rw [hdot, hQy]
    ring
  have hg₂_res : ∀ w : Fin 2 → ℂ, ∑ i, ‖w i‖ ^ 2 = 1 →
      (2 * RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y) -
        hermQuadForm Q w = ‖(w 0 - 1) - Complex.I * w 1‖ ^ 2 := by
    intro w hw
    have hmat :
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q =
          Matrix.vecMulVec ![(1 : ℂ), Complex.I] (star ![(1 : ℂ), Complex.I]) := by
      dsimp only [Q]
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> simp [a] <;> norm_num
    have hsub := IsHermitian.hermQuadForm_sphereMajorant_sub
      (isHermitian_vecMulVec_self_star a) 2 1 hw hy_sph
    change (2 * RCLike.re (star w ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y) -
        hermQuadForm Q w =
      hermQuadForm ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) (w - y) at hsub
    rw [hsub, hmat, hermQuadForm_vecMulVec_self_star]
    have hlin : star ![(1 : ℂ), Complex.I] ⬝ᵥ (w - y) = (w 0 - 1) - Complex.I * w 1 := by
      simp [y, dotProduct, Fin.sum_univ_two]
      ring
    rw [hlin]
  have hg₂_e1 :
      2 * RCLike.re (star ![(0 : ℂ), 1] ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 -
          hermQuadForm Q y = 3 := by
    rw [hg₂_eq]
    simp
  have hQ_e1 : hermQuadForm Q ![(0 : ℂ), 1] = 1 := by
    rw [hermQuadForm_vecMulVec_self_star]
    simp [a, dotProduct, Fin.sum_univ_two]
  have hg₂_v2 :
      2 * RCLike.re (star v₂ ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y =
        3 - 2 * Real.sqrt 2 := by
    rw [hg₂_eq]
    have hv2_lin : v₂ 0 - Complex.I * v₂ 1 = ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [v₂, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : (Real.sqrt 2)⁻¹ * (2 : ℝ) = Real.sqrt 2 := by
        field_simp [(Real.sqrt_pos.mpr h2pos).ne']
        exact h2sq.symm
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 - Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
            = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * Complex.I) := by ring
        _ = ((((Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I]
            push_cast
            ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hmul]
    simp [hv2_lin]
  have hQ_v2 : hermQuadForm Q v₂ = 0 := by
    rw [hermQuadForm_vecMulVec_self_star]
    have hdot0 : star a ⬝ᵥ v₂ = 0 := by
      simp [a, v₂, dotProduct, Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
    simp [hdot0]
  have hlt_v2 :
      hermQuadForm Q v₂ <
        2 * RCLike.re (star v₂ ⬝ᵥ (Q - (2 : ℂ) • 1) *ᵥ y) + 2 * 2 * 1 - hermQuadForm Q y := by
    rw [hQ_v2, hg₂_v2]
    nlinarith [h2sq, Real.sqrt_nonneg 2]
  have h1Q_a : hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) a = -2 := by
    rw [hermQuadForm_sub, hermQuadForm_one, hermQuadForm_vecMulVec_self_star,
      star_dotProduct_self_eq_ofReal_sum_normSq, ha_norm]
    norm_num
  have h1Q_v1 : hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) v₁ = -1 := by
    simp only [v₁, hermQuadForm_smul_right, h1Q_a]
    rw [hinv_norm]
    norm_num
  have hnot_psd1 : ¬ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q).PosSemidef := by
    intro hpsd
    have hnn := PosSemidef.hermQuadForm_nonneg hpsd a
    linarith [h1Q_a]
  have hfail_C2 :
      hermQuadForm (1 : Matrix (Fin 2) (Fin 2) ℂ) v₁ +
          2 * RCLike.re (star v₁ ⬝ᵥ (Q - 1) *ᵥ 0) +
          hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) 0 <
        hermQuadForm Q v₁ := by
    have h1_v1 : hermQuadForm (1 : Matrix (Fin 2) (Fin 2) ℂ) v₁ = 1 := by
      simp only [v₁, hermQuadForm_smul_right, hermQuadForm_one, ha_norm]
      rw [hinv_norm]
      norm_num
    have hQ_v1 : hermQuadForm Q v₁ = 2 := by
      have hsub := hermQuadForm_sub (1 : Matrix (Fin 2) (Fin 2) ℂ) Q v₁
      linarith [h1_v1, h1Q_v1]
    simp only [mulVec_zero, dotProduct_zero, map_zero, mul_zero, add_zero,
      hermQuadForm_zero_right]
    linarith [h1_v1, hQ_v1]
  have hg1_x :
      2 * RCLike.re (star x ⬝ᵥ (Q - (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ y) + 2 * 1 * 1 -
          hermQuadForm Q y = -1 := by
    have hdot : RCLike.re (star x ⬝ᵥ (Q - (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ y) = -1 := by
      rw [sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, one_mulVec]
      simp [a, x, y, dotProduct, Fin.sum_univ_two]
    rw [hdot, hQy]
    norm_num
  have hQ_x : hermQuadForm Q x = 1 := by
    rw [hermQuadForm_vecMulVec_self_star]
    simp [a, x, dotProduct, Fin.sum_univ_two]
  have hres_xy : hermQuadForm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Q) (x - y) = -2 := by
    rw [hermQuadForm_sub, hermQuadForm_one, hermQuadForm_vecMulVec_self_star]
    have hnorm_xy : ∑ i, ‖(x - y) i‖ ^ 2 = 2 := by
      simp [x, y, Fin.sum_univ_two]
      norm_num
    have hdot_xy : ‖star a ⬝ᵥ (x - y)‖ ^ 2 = 4 := by
      simp [a, x, y, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hnorm_xy, hdot_xy]
    norm_num
  exact ⟨hQ_psd2, heig, ha_norm, htr, hy_sph, hv₂_sph, hg₂_eq, hg₂_res, ⟨hg₂_e1, hQ_e1⟩,
    ⟨hg₂_v2, hQ_v2, hlt_v2⟩, hnot_psd1, h1Q_a, h1Q_v1, hfail_C2, hx_sph,
    ⟨hg1_x, hQ_x, hres_xy⟩⟩

end Witnesses

end PaperLib.Matrix
