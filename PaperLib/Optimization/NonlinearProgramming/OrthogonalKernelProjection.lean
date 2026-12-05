/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Orthogonal Kernel Projections, Augmented Saddle-Point Systems, and Nullspace Basis Formulas

Hilbert-space and matrix theory for orthogonal projections onto linearized equality-constraint
kernels, augmented saddle-point systems, least-squares Lagrange multipliers, and nullspace bases:

1. **Hilbert-space orthogonal kernel projection (`Optimization.kerProj`)**: projection onto `J.ker`
   with kernel membership, idempotence, self-adjointness, adjoint annihilation, norm bounds
   (`‖kerProj J‖ ≤ 1`, and `= 1` when `J.ker ≠ ⊥`), and the bridge to `Optimization.kerProjector`.
2. **Saddle-point system, Gram isomorphism, and least-squares multipliers**: range-free sufficiency,
   `Function.Surjective J ↔ ∃ σ > 0, ∀ p, σ * ‖p‖ ≤ ‖J.adjoint p‖`, Lax–Milgram isomorphism
   `Optimization.gramAdjointEquiv` (`‖e.symm‖ ≤ σ⁻¹ ^ 2`) with converse `√κ` transfer, unique
   saddle-point solution, and `Optimization.leastSquaresMultiplier` with Pythagorean identity,
   unique global optimality, and sharp `σ⁻¹` / `√κ` norm bounds.
3. **Full-column-rank and LU-eliminated nullspace projector formulas**: `(Γᵀ * Γ).PosDef` and
   `kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ`, plus block and column-permuted LU elimination bases.

## Main definitions

* `Optimization.kerProj`: orthogonal projection onto the closed kernel `J.ker` on a real Hilbert
  space.
* `Optimization.gramAdjointEquiv`: Lax–Milgram topological linear isomorphism `P ≃L[ℝ] P` induced by
  `J.comp J.adjoint` under a lower bound on `J.adjoint`.
* `Optimization.leastSquaresMultiplier`: least-squares Lagrange multiplier `-(e.symm (J g_f))`.

## Main results

* **Kernel projection**: `Optimization.kerProj_def`, `Optimization.kerProj_apply_mem_ker`,
  `Optimization.kerProj_mem_ker`, `Optimization.comp_kerProj`, `Optimization.kerProj_eq_self_iff`,
  `Optimization.kerProj_eq_zero_iff`, `Optimization.sub_kerProj_mem_orthogonal`,
  `Optimization.kerProj_kerProj`, `Optimization.kerProj_comp_self`,
  `Optimization.isSymmetric_kerProj`, `Optimization.inner_kerProj_left`,
  `Optimization.adjoint_kerProj`, `Optimization.norm_kerProj_apply_le`,
  `Optimization.norm_sub_kerProj_le`, `Optimization.norm_kerProj_le_one`,
  `Optimization.norm_kerProj_eq_one`, `Optimization.kerProj_adjoint_apply`,
  `Optimization.kerProj_comp_adjoint`, `Optimization.kerProj_toEuclideanLin`.
* **Saddle-point & Gram isomorphism**: `Optimization.saddle_sub_mem_orthogonal_ker`,
  `Optimization.eq_kerProj_of_saddle`, `Optimization.adjoint_eq_sub_kerProj_of_saddle`,
  `Optimization.saddle_kerProj_characterization`, `Optimization.gramAdjointEquiv_apply`,
  `Optimization.toContinuousLinearMap_gramAdjointEquiv`, `Optimization.apply_gramAdjointEquiv_symm`,
  `Optimization.gramAdjointEquiv_symm_apply_apply`, `Optimization.norm_gramAdjointEquiv_symm_le`,
  `Optimization.norm_toContinuousLinearMap_gramAdjointEquiv_symm_le`,
  `Optimization.surjective_iff_exists_pos_le_norm_adjoint`,
  `Optimization.surjective_of_gramAdjoint_equiv`,
  `Optimization.norm_sq_le_mul_norm_adjoint_sq_of_gramAdjoint_equiv`,
  `Optimization.inv_sqrt_mul_norm_le_norm_adjoint_of_gramAdjoint_equiv`,
  `Optimization.kerProj_eq_sub_adjoint_symm`, `Optimization.saddle_iff_of_gramAdjoint_equiv`,
  `Optimization.existsUnique_saddle_of_gramAdjoint_equiv`,
  `Optimization.existsUnique_saddle_of_surjective`.
* **Least-squares multipliers & nullspace bases**: `Optimization.leastSquaresMultiplier_def`,
  `Optimization.leastSquaresMultiplier_zero`, `Optimization.leastSquaresMultiplier_add`,
  `Optimization.leastSquaresMultiplier_smul`, `Optimization.leastSquaresMultiplier_neg`,
  `Optimization.add_adjoint_leastSquaresMultiplier`, `Optimization.adjoint_leastSquaresMultiplier`,
  `Optimization.norm_add_adjoint_sq_eq_kerProj_add_leastSquaresMultiplier`,
  `Optimization.norm_add_adjoint_leastSquaresMultiplier_sq_le`,
  `Optimization.norm_add_adjoint_leastSquaresMultiplier_le`,
  `Optimization.norm_add_adjoint_sq_eq_iff_eq_leastSquaresMultiplier`,
  `Optimization.norm_leastSquaresMultiplier_le_inv_mul`,
  `Optimization.norm_leastSquaresMultiplier_le_div_sq_mul`,
  `Optimization.norm_leastSquaresMultiplier_le_sqrt_mul`,
  `Optimization.norm_leastSquaresMultiplier_le_mul_opNorm_mul`,
  `Optimization.posDef_transpose_mul_self_of_injective`,
  `Optimization.isUnit_transpose_mul_self_of_injective`,
  `Optimization.kerProjector_eq_mul_inv_transpose`, `Optimization.kerProjector_block_elimination`,
  `Optimization.kerProjector_permuted_block_elimination`.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization* (2004), Cambridge University Press, Ch. 10,
  `doi:10.1017/cbo9780511804441`, ISBN 978-0-521-83378-3.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
  Springer, Ch. 5.
* G. H. Golub and C. F. Van Loan, *Matrix Computations* (4th ed., 2013), Johns Hopkins University
  Press, Ch. 5, `doi:10.56021/9781421407944`.
* J. Nocedal and S. J. Wright, *Numerical Optimization* (2nd ed., 2006), Springer, Ch. 15 and
  Ch. 18.

## Tags

nonlinear programming, nullspace projection, saddle-point system, Lax-Milgram,
least-squares multiplier, block elimination
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Hilbert-Space Orthogonal Kernel Projection Operator (`kerProj`) -/

section KerProjBasic

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Orthogonal projection onto the closed kernel `J.ker` of a continuous linear operator
`J : X →L[ℝ] P` on a real Hilbert space `X`. -/
@[expose] noncomputable def kerProj (J : X →L[ℝ] P) : X →L[ℝ] X := J.ker.starProjection

/-- Definitional unfolding of `Optimization.kerProj`. -/
theorem kerProj_def (J : X →L[ℝ] P) : kerProj J = J.ker.starProjection := rfl

/-- For every `x : X`, `kerProj J x` belongs to `J.ker`. -/
theorem kerProj_apply_mem_ker (J : X →L[ℝ] P) (x : X) : kerProj J x ∈ J.ker :=
  Submodule.starProjection_apply_mem J.ker x

/-- `J` annihilates `kerProj J x` for every `x : X`. -/
@[simp, grind =]
theorem kerProj_mem_ker (J : X →L[ℝ] P) (x : X) : J (kerProj J x) = 0 := kerProj_apply_mem_ker J x

/-- The composition `J.comp (kerProj J)` vanishes identically. -/
@[simp, grind =]
theorem comp_kerProj (J : X →L[ℝ] P) : J.comp (kerProj J) = 0 := by ext x; simp

/-- An element `x : X` is fixed by `kerProj J` if and only if `J x = 0`. -/
theorem kerProj_eq_self_iff {J : X →L[ℝ] P} {x : X} : kerProj J x = x ↔ J x = 0 :=
  Submodule.starProjection_eq_self_iff

/-- An element `x : X` is annihilated by `kerProj J` if and only if `x ∈ (J.ker)ᗮ`. -/
theorem kerProj_eq_zero_iff {J : X →L[ℝ] P} {x : X} : kerProj J x = 0 ↔ x ∈ (J.ker)ᗮ :=
  J.ker.starProjection_apply_eq_zero_iff

/-- The residual `x - kerProj J x` belongs to the orthogonal complement `(J.ker)ᗮ`. -/
theorem sub_kerProj_mem_orthogonal (J : X →L[ℝ] P) (x : X) : x - kerProj J x ∈ (J.ker)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal x

/-- Pointwise idempotence of `kerProj J`. -/
@[simp, grind =]
theorem kerProj_kerProj (J : X →L[ℝ] P) (x : X) : kerProj J (kerProj J x) = kerProj J x :=
  kerProj_eq_self_iff.mpr (kerProj_mem_ker J x)

/-- Operator idempotence `(kerProj J).comp (kerProj J) = kerProj J`. -/
@[simp, grind =]
theorem kerProj_comp_self (J : X →L[ℝ] P) : (kerProj J).comp (kerProj J) = kerProj J := by
  ext x; simp

/-- `kerProj J` is symmetric as a linear endomorphism of `X`. -/
theorem isSymmetric_kerProj (J : X →L[ℝ] P) : (kerProj J : X →ₗ[ℝ] X).IsSymmetric :=
  J.ker.starProjection_isSymmetric

/-- Symmetry of `kerProj J` in inner products: `⟪kerProj J x, y⟫_ℝ = ⟪x, kerProj J y⟫_ℝ`. -/
theorem inner_kerProj_left (J : X →L[ℝ] P) (x y : X) :
    ⟪kerProj J x, y⟫_ℝ = ⟪x, kerProj J y⟫_ℝ :=
  J.ker.inner_starProjection_left_eq_right x y

/-- Self-adjointness of `kerProj J`: `(kerProj J).adjoint = kerProj J`. -/
@[simp, grind =]
theorem adjoint_kerProj (J : X →L[ℝ] P) : (kerProj J).adjoint = kerProj J :=
  (isSymmetric_kerProj J).clm_adjoint_eq

/-- Pointwise nonexpansiveness of `kerProj J`: `‖kerProj J x‖ ≤ ‖x‖`. -/
theorem norm_kerProj_apply_le (J : X →L[ℝ] P) (x : X) : ‖kerProj J x‖ ≤ ‖x‖ :=
  J.ker.norm_starProjection_apply_le x

/-- Pointwise nonexpansiveness of the complementary projection: `‖x - kerProj J x‖ ≤ ‖x‖`. -/
theorem norm_sub_kerProj_le (J : X →L[ℝ] P) (x : X) : ‖x - kerProj J x‖ ≤ ‖x‖ := by
  rw [kerProj_def, ← Submodule.starProjection_orthogonal_val]
  exact (J.ker)ᗮ.norm_starProjection_apply_le x

/-- The operator norm of `kerProj J` is at most `1`. -/
theorem norm_kerProj_le_one (J : X →L[ℝ] P) : ‖kerProj J‖ ≤ 1 := J.ker.starProjection_norm_le

/-- Whenever `J` has a nonzero kernel vector, `‖kerProj J‖ = 1`. -/
theorem norm_kerProj_eq_one {J : X →L[ℝ] P} (h : ∃ x : X, x ≠ 0 ∧ J x = 0) : ‖kerProj J‖ = 1 := by
  rcases h with ⟨x, hx0, hJx⟩
  refine J.ker.norm_starProjection fun hbot ↦ hx0 ?_
  exact Submodule.mem_bot ℝ |>.mp (hbot ▸ hJx)

end KerProjBasic

section KerProjAdjoint

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- `kerProj J` annihilates `J.adjoint p` for every `p : P`. -/
@[simp, grind =]
theorem kerProj_adjoint_apply (J : X →L[ℝ] P) (p : P) : kerProj J (J.adjoint p) = 0 := by
  rw [kerProj_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  have hJu : J u = 0 := hu
  rw [J.adjoint_inner_right, hJu, inner_zero_left]

/-- The composition `(kerProj J).comp J.adjoint` vanishes identically. -/
@[simp, grind =]
theorem kerProj_comp_adjoint (J : X →L[ℝ] P) : (kerProj J).comp J.adjoint = 0 := by ext p; simp

end KerProjAdjoint

section KerProjEuclidean

variable {p d : Type*} [Fintype p] [Fintype d] [DecidableEq d]

/-- Bridge between `Optimization.kerProj` and `Optimization.kerProjector` on `EuclideanSpace ℝ d`:
`kerProj` of `A`'s continuous linear map coincides with `(kerProjector A)`'s continuous linear
map. -/
theorem kerProj_toEuclideanLin (A : Matrix p d ℝ) :
    kerProj A.toEuclideanLin.toContinuousLinearMap =
      (kerProjector A).toEuclideanLin.toContinuousLinearMap := by
  ext x
  simp only [kerProj_def, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_kerProjector_apply]
  rfl

end KerProjEuclidean

/-! ### 2. Augmented Saddle-Point System, Gram Isomorphism, and Least-Squares Multipliers -/

section SaddleSufficiency

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- If `t + J.adjoint z = w`, then `w - t` lies in `(J.ker)ᗮ` without any range assumption on
`J`. -/
theorem saddle_sub_mem_orthogonal_ker {J : X →L[ℝ] P} {w t : X} {z : P}
    (hsum : t + J.adjoint z = w) : w - t ∈ (J.ker)ᗮ := by
  rw [(eq_sub_of_add_eq' hsum).symm, Submodule.mem_orthogonal]
  intro u hu
  have hJu : J u = 0 := hu
  rw [J.adjoint_inner_right, hJu, inner_zero_left]

/-- **Saddle-point kernel projection sufficiency**: if `t + J.adjoint z = w` and `J t = 0`, then
`t = kerProj J w` with no surjectivity or closed-range assumption on `J`. -/
theorem eq_kerProj_of_saddle {J : X →L[ℝ] P} {w t : X} {z : P}
    (hsum : t + J.adjoint z = w) (hker : J t = 0) : t = kerProj J w := by
  rw [kerProj_def]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hker
    (saddle_sub_mem_orthogonal_ker hsum)).symm

/-- If `t + J.adjoint z = w` and `J t = 0`, then `J.adjoint z = w - kerProj J w`. -/
theorem adjoint_eq_sub_kerProj_of_saddle {J : X →L[ℝ] P} {w t : X} {z : P}
    (hsum : t + J.adjoint z = w) (hker : J t = 0) : J.adjoint z = w - kerProj J w := by
  rw [← eq_kerProj_of_saddle hsum hker]
  exact eq_sub_of_add_eq' hsum

/-- Combined range-free saddle-point characterization: any solution of `t + J.adjoint z = w` and
`J t = 0` satisfies `t = kerProj J w`, `J.adjoint z = w - kerProj J w`, and `w - t ∈ (J.ker)ᗮ`. -/
theorem saddle_kerProj_characterization {J : X →L[ℝ] P} {w t : X} {z : P}
    (hsum : t + J.adjoint z = w) (hker : J t = 0) :
    t = kerProj J w ∧ J.adjoint z = w - kerProj J w ∧ w - t ∈ (J.ker)ᗮ :=
  ⟨eq_kerProj_of_saddle hsum hker, adjoint_eq_sub_kerProj_of_saddle hsum hker,
    saddle_sub_mem_orthogonal_ker hsum⟩

end SaddleSufficiency

section GramIsomorphismAndSurjectivity

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Lax–Milgram topological linear isomorphism `P ≃L[ℝ] P` induced by `J.comp J.adjoint` when
`J.adjoint` satisfies the lower bound `σ * ‖p‖ ≤ ‖J.adjoint p‖` (`σ > 0`). -/
@[expose] noncomputable def gramAdjointEquiv (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) : P ≃L[ℝ] P :=
  let hker_range : LinearMap.ker (J.comp J.adjoint : P →ₗ[ℝ] P) = ⊥ ∧
      LinearMap.range (J.comp J.adjoint : P →ₗ[ℝ] P) = ⊤ := by
    let B : P →L[ℝ] P →L[ℝ] ℝ := (innerSL ℝ (E := P)).comp (J.comp J.adjoint)
    have hcoercive : IsCoercive B := ⟨σ ^ 2, sq_pos_of_pos hσpos, fun p ↦ by
      change σ ^ 2 * ‖p‖ * ‖p‖ ≤ ⟪J (J.adjoint p), p⟫_ℝ
      rw [← J.adjoint_inner_right, real_inner_self_eq_norm_sq]
      linarith [pow_le_pow_left₀ (by positivity) (hσ p) 2,
        show (σ * ‖p‖) ^ 2 = σ ^ 2 * ‖p‖ * ‖p‖ by ring]⟩
    have hBeq : InnerProductSpace.continuousLinearMapOfBilin B = J.comp J.adjoint := by
      ext p; exact (InnerProductSpace.unique_continuousLinearMapOfBilin B fun _ ↦ rfl).symm
    exact ⟨hBeq ▸ hcoercive.ker_eq_bot, hBeq ▸ hcoercive.range_eq_top⟩
  ContinuousLinearEquiv.ofBijective (J.comp J.adjoint) hker_range.1 hker_range.2

/-- Forward evaluation of `Optimization.gramAdjointEquiv`. -/
@[simp, grind =]
theorem gramAdjointEquiv_apply (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (p : P) :
    gramAdjointEquiv J hσpos hσ p = J (J.adjoint p) := rfl

/-- The forward continuous linear map of `Optimization.gramAdjointEquiv` is `J.comp J.adjoint`. -/
theorem toContinuousLinearMap_gramAdjointEquiv (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) :
    (gramAdjointEquiv J hσpos hσ).toContinuousLinearMap = J.comp J.adjoint := by ext p; rfl

/-- Right inverse identity for `Optimization.gramAdjointEquiv`. -/
@[simp, grind =]
theorem apply_gramAdjointEquiv_symm (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (p : P) :
    J (J.adjoint ((gramAdjointEquiv J hσpos hσ).symm p)) = p :=
  (gramAdjointEquiv J hσpos hσ).apply_symm_apply p

/-- Left inverse identity for `Optimization.gramAdjointEquiv`. -/
@[simp, grind =]
theorem gramAdjointEquiv_symm_apply_apply (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (p : P) :
    (gramAdjointEquiv J hσpos hσ).symm (J (J.adjoint p)) = p :=
  (gramAdjointEquiv J hσpos hσ).symm_apply_apply p

/-- Pointwise inverse norm bound `‖(gramAdjointEquiv J hσpos hσ).symm p‖ ≤ σ⁻¹ ^ 2 * ‖p‖`. -/
theorem norm_gramAdjointEquiv_symm_le (J : X →L[ℝ] P) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (p : P) :
    ‖(gramAdjointEquiv J hσpos hσ).symm p‖ ≤ σ⁻¹ ^ 2 * ‖p‖ := by
  let u : P := (gramAdjointEquiv J hσpos hσ).symm p
  change ‖u‖ ≤ σ⁻¹ ^ 2 * ‖p‖
  by_cases hu : u = 0
  · rw [hu, norm_zero]; positivity
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsq : (σ ^ 2 * ‖u‖) * ‖u‖ ≤ ‖p‖ * ‖u‖ := by
      calc (σ ^ 2 * ‖u‖) * ‖u‖ = (σ * ‖u‖) ^ 2 := by ring
        _ ≤ ‖J.adjoint u‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hσ u) 2
        _ = ⟪J.adjoint u, J.adjoint u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪J (J.adjoint u), u⟫_ℝ := J.adjoint_inner_right (J.adjoint u) u
        _ = ⟪p, u⟫_ℝ := by rw [apply_gramAdjointEquiv_symm J hσpos hσ p]
        _ ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
    rw [inv_pow]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hσpos)).mpr (le_of_mul_le_mul_right hsq hupos)

/-- Operator-norm bound `‖(gramAdjointEquiv J hσpos hσ).symm‖ ≤ σ⁻¹ ^ 2`. -/
theorem norm_toContinuousLinearMap_gramAdjointEquiv_symm_le (J : X →L[ℝ] P) {σ : ℝ}
    (hσpos : 0 < σ) (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) :
    ‖(gramAdjointEquiv J hσpos hσ).symm.toContinuousLinearMap‖ ≤ σ⁻¹ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_gramAdjointEquiv_symm_le J hσpos hσ)

/-- **Surjectivity–adjoint lower bound equivalence**: a continuous linear map `J : X →L[ℝ] P`
between real Hilbert spaces is surjective if and only if there exists `σ > 0` such that
`σ * ‖p‖ ≤ ‖J.adjoint p‖` for all `p : P`. -/
theorem surjective_iff_exists_pos_le_norm_adjoint (J : X →L[ℝ] P) :
    Function.Surjective J ↔ ∃ σ > 0, ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖ := by
  refine ⟨fun hsurj ↦ ?_, fun ⟨σ, hσpos, hσ⟩ p ↦ ?_⟩
  · obtain ⟨C, hCpos, hC⟩ := J.exists_preimage_norm_le hsurj
    refine ⟨C⁻¹, inv_pos.mpr hCpos, fun p ↦ ?_⟩
    by_cases hp : p = 0
    · simp [hp]
    · have hppos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      obtain ⟨x, hJx, hxnorm⟩ := hC p
      have hsq : ‖p‖ * ‖p‖ ≤ (C * ‖J.adjoint p‖) * ‖p‖ := by
        calc ‖p‖ * ‖p‖ = ‖p‖ ^ 2 := (sq ‖p‖).symm
          _ = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
          _ = ⟪p, J x⟫_ℝ := by rw [hJx]
          _ = ⟪J.adjoint p, x⟫_ℝ := (J.adjoint_inner_left x p).symm
          _ ≤ ‖J.adjoint p‖ * ‖x‖ := real_inner_le_norm _ _
          _ ≤ ‖J.adjoint p‖ * (C * ‖p‖) := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg _)
          _ = (C * ‖J.adjoint p‖) * ‖p‖ := by ring
      exact (inv_mul_le_iff₀ hCpos).mpr (le_of_mul_le_mul_right hsq hppos)
  · exact ⟨J.adjoint ((gramAdjointEquiv J hσpos hσ).symm p),
      apply_gramAdjointEquiv_symm J hσpos hσ p⟩

private lemma apply_adjoint_symm_of_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (p : P) :
    J (J.adjoint (e.symm p)) = p := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using DFunLike.congr_fun he.symm (e.symm p)

private lemma symm_apply_adjoint_of_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (p : P) :
    e.symm (J (J.adjoint p)) = p := by
  have h : J (J.adjoint p) = e p := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      DFunLike.congr_fun he.symm p
  rw [h, e.symm_apply_apply]

/-- Any topological linear isomorphism `e : P ≃L[ℝ] P` representing `J.comp J.adjoint` implies that
`J` is surjective. -/
theorem surjective_of_gramAdjoint_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) : Function.Surjective J :=
  fun p ↦ ⟨J.adjoint (e.symm p), apply_adjoint_symm_of_equiv he p⟩

/-- **Inverse-norm squared adjoint bound**: if `e : P ≃L[ℝ] P` represents `J.comp J.adjoint` and
`‖e.symm.toContinuousLinearMap‖ ≤ κ`, then `‖p‖ ^ 2 ≤ κ * ‖J.adjoint p‖ ^ 2` for every `p : P`. -/
theorem norm_sq_le_mul_norm_adjoint_sq_of_gramAdjoint_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {κ : ℝ}
    (hκ : ‖e.symm.toContinuousLinearMap‖ ≤ κ) (p : P) :
    ‖p‖ ^ 2 ≤ κ * ‖J.adjoint p‖ ^ 2 := by
  by_cases hp : p = 0
  · simp [hp]
  · have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
    let w : P := e.symm p
    have hw_norm : ‖w‖ ≤ κ * ‖p‖ :=
      (e.symm.toContinuousLinearMap.le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hκ (norm_nonneg p))
    have hJw_sq : ‖J.adjoint w‖ ^ 2 ≤ κ * ‖p‖ ^ 2 := by
      calc ‖J.adjoint w‖ ^ 2 = ⟪J.adjoint w, J.adjoint w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪w, J (J.adjoint w)⟫_ℝ := J.adjoint_inner_left (J.adjoint w) w
        _ = ⟪w, p⟫_ℝ := by rw [apply_adjoint_symm_of_equiv he p]
        _ ≤ ‖w‖ * ‖p‖ := real_inner_le_norm w p
        _ ≤ (κ * ‖p‖) * ‖p‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg p)
        _ = κ * ‖p‖ ^ 2 := by ring
    have hinner : ‖p‖ ^ 2 ≤ ‖J.adjoint p‖ * ‖J.adjoint w‖ := by
      calc ‖p‖ ^ 2 = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
        _ = ⟪p, J (J.adjoint w)⟫_ℝ := by rw [apply_adjoint_symm_of_equiv he p]
        _ = ⟪J.adjoint p, J.adjoint w⟫_ℝ := (J.adjoint_inner_left (J.adjoint w) p).symm
        _ ≤ ‖J.adjoint p‖ * ‖J.adjoint w‖ := real_inner_le_norm _ _
    have hsq4 : (‖p‖ ^ 2) * (‖p‖ ^ 2) ≤ (κ * ‖J.adjoint p‖ ^ 2) * (‖p‖ ^ 2) := by
      calc (‖p‖ ^ 2) * (‖p‖ ^ 2) = (‖p‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖J.adjoint p‖ * ‖J.adjoint w‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hinner 2
        _ = ‖J.adjoint p‖ ^ 2 * ‖J.adjoint w‖ ^ 2 := by ring
        _ ≤ ‖J.adjoint p‖ ^ 2 * (κ * ‖p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hJw_sq (sq_nonneg _)
        _ = (κ * ‖J.adjoint p‖ ^ 2) * (‖p‖ ^ 2) := by ring
    exact le_of_mul_le_mul_right hsq4 hp2

/-- **Inverse-norm adjoint lower bound**: if `e : P ≃L[ℝ] P` represents `J.comp J.adjoint` and
`‖e.symm.toContinuousLinearMap‖ ≤ κ` (`κ > 0`), then `(Real.sqrt κ)⁻¹ * ‖p‖ ≤ ‖J.adjoint p‖` for
every `p : P`. -/
theorem inv_sqrt_mul_norm_le_norm_adjoint_of_gramAdjoint_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {κ : ℝ} (hκpos : 0 < κ)
    (hκ : ‖e.symm.toContinuousLinearMap‖ ≤ κ) (p : P) :
    (Real.sqrt κ)⁻¹ * ‖p‖ ≤ ‖J.adjoint p‖ := by
  have hsq := norm_sq_le_mul_norm_adjoint_sq_of_gramAdjoint_equiv he hκ p
  rw [show κ * ‖J.adjoint p‖ ^ 2 = (Real.sqrt κ * ‖J.adjoint p‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hκpos.le]] at hsq
  have hle : ‖p‖ ≤ Real.sqrt κ * ‖J.adjoint p‖ := by
    nlinarith [norm_nonneg p, mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg (J.adjoint p))]
  exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hκpos)).mpr hle

/-- Explicit projection formula `kerProj J w = w - J.adjoint (e.symm (J w))` when `e` represents
`J.comp J.adjoint`. -/
theorem kerProj_eq_sub_adjoint_symm {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (w : X) :
    kerProj J w = w - J.adjoint (e.symm (J w)) := by
  symm
  refine eq_kerProj_of_saddle (sub_add_cancel w _) ?_
  rw [map_sub, apply_adjoint_symm_of_equiv he (J w), sub_self]

/-- Explicit characterization of solutions to the augmented saddle-point system
`t + J.adjoint z = w` and `J t = 0` when `e` represents `J.comp J.adjoint`. -/
theorem saddle_iff_of_gramAdjoint_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {w t : X} {z : P} :
    (t + J.adjoint z = w ∧ J t = 0) ↔ (t = kerProj J w ∧ z = e.symm (J w)) := by
  refine ⟨fun ⟨hsum, hker⟩ ↦ ?_, fun ⟨ht, hz⟩ ↦ ?_⟩
  · have hJz : J.adjoint z = J.adjoint (e.symm (J w)) := by
      rw [adjoint_eq_sub_kerProj_of_saddle hsum hker, kerProj_eq_sub_adjoint_symm he w,
        sub_sub_cancel]
    refine ⟨eq_kerProj_of_saddle hsum hker, ?_⟩
    calc z = e.symm (J (J.adjoint z)) := (symm_apply_adjoint_of_equiv he z).symm
      _ = e.symm (J (J.adjoint (e.symm (J w)))) := by rw [hJz]
      _ = e.symm (J w) := by rw [apply_adjoint_symm_of_equiv he (J w)]
  · rw [ht, hz, kerProj_eq_sub_adjoint_symm he w]
    exact ⟨sub_add_cancel _ _, by rw [← kerProj_eq_sub_adjoint_symm he w, kerProj_mem_ker]⟩

/-- **Unique saddle-point existence and explicit formula**: if `e : P ≃L[ℝ] P` represents
`J.comp J.adjoint`, then for every `w : X` there exists a unique pair `(t, z) : X × P` solving
`t + J.adjoint z = w` and `J t = 0`, namely `(kerProj J w, e.symm (J w))`. -/
theorem existsUnique_saddle_of_gramAdjoint_equiv {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (w : X) :
    ∃! tz : X × P, tz.1 + J.adjoint tz.2 = w ∧ J tz.1 = 0 := by
  refine ⟨(kerProj J w, e.symm (J w)), (saddle_iff_of_gramAdjoint_equiv he).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨t, z⟩ htz
  rcases (saddle_iff_of_gramAdjoint_equiv he).mp htz with ⟨rfl, rfl⟩
  rfl

/-- Under surjectivity of `J`, for every `w : X` there exists a unique pair `(t, z) : X × P`
solving `t + J.adjoint z = w` and `J t = 0`. -/
theorem existsUnique_saddle_of_surjective {J : X →L[ℝ] P} (hJ : Function.Surjective J) (w : X) :
    ∃! tz : X × P, tz.1 + J.adjoint tz.2 = w ∧ J tz.1 = 0 := by
  obtain ⟨σ, hσpos, hσ⟩ := (surjective_iff_exists_pos_le_norm_adjoint J).mp hJ
  exact existsUnique_saddle_of_gramAdjoint_equiv
    (toContinuousLinearMap_gramAdjointEquiv J hσpos hσ) w

end GramIsomorphismAndSurjectivity

section LeastSquaresMultiplierDef

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The least-squares Lagrange multiplier `-(e.symm (J g_f))` associated with `J : X →L[ℝ] P`, a
Gram isomorphism `e : P ≃L[ℝ] P`, and gradient vector `g_f : X`. -/
@[expose] noncomputable def leastSquaresMultiplier (J : X →L[ℝ] P) (e : P ≃L[ℝ] P)
    (g_f : X) : P :=
  -e.symm (J g_f)

/-- Definitional unfolding of `Optimization.leastSquaresMultiplier`. -/
theorem leastSquaresMultiplier_def (J : X →L[ℝ] P) (e : P ≃L[ℝ] P) (g_f : X) :
    leastSquaresMultiplier J e g_f = -e.symm (J g_f) := rfl

/-- The least-squares multiplier at zero gradient is zero. -/
@[simp, grind =]
theorem leastSquaresMultiplier_zero (J : X →L[ℝ] P) (e : P ≃L[ℝ] P) :
    leastSquaresMultiplier J e 0 = 0 := by simp [leastSquaresMultiplier_def]

/-- Additivity of `Optimization.leastSquaresMultiplier` in the gradient argument. -/
@[simp, grind =]
theorem leastSquaresMultiplier_add (J : X →L[ℝ] P) (e : P ≃L[ℝ] P) (g₁ g₂ : X) :
    leastSquaresMultiplier J e (g₁ + g₂) =
      leastSquaresMultiplier J e g₁ + leastSquaresMultiplier J e g₂ := by
  simp only [leastSquaresMultiplier_def, map_add, neg_add_rev]; abel

/-- Homogeneity of `Optimization.leastSquaresMultiplier` in the gradient argument. -/
@[simp, grind =]
theorem leastSquaresMultiplier_smul (J : X →L[ℝ] P) (e : P ≃L[ℝ] P) (c : ℝ) (g_f : X) :
    leastSquaresMultiplier J e (c • g_f) = c • leastSquaresMultiplier J e g_f := by
  simp [leastSquaresMultiplier_def]

/-- Negation compatibility of `Optimization.leastSquaresMultiplier`. -/
@[simp, grind =]
theorem leastSquaresMultiplier_neg (J : X →L[ℝ] P) (e : P ≃L[ℝ] P) (g_f : X) :
    leastSquaresMultiplier J e (-g_f) = -leastSquaresMultiplier J e g_f := by
  simp [leastSquaresMultiplier_def]

/-- Operator-norm bound `‖leastSquaresMultiplier J e g_f‖ ≤ κ * ‖J‖ * ‖g_f‖` under
`‖e.symm.toContinuousLinearMap‖ ≤ κ`. -/
theorem norm_leastSquaresMultiplier_le_mul_opNorm_mul (J : X →L[ℝ] P) (e : P ≃L[ℝ] P)
    {κ : ℝ} (hκ : ‖e.symm.toContinuousLinearMap‖ ≤ κ) (g_f : X) :
    ‖leastSquaresMultiplier J e g_f‖ ≤ κ * ‖J‖ * ‖g_f‖ := by
  rw [leastSquaresMultiplier_def, norm_neg]
  calc ‖e.symm (J g_f)‖
      ≤ ‖e.symm.toContinuousLinearMap‖ * ‖J g_f‖ := e.symm.toContinuousLinearMap.le_opNorm (J g_f)
    _ ≤ κ * ‖J g_f‖ := mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
    _ ≤ κ * (‖J‖ * ‖g_f‖) := mul_le_mul_of_nonneg_left (J.le_opNorm g_f)
        ((norm_nonneg e.symm.toContinuousLinearMap).trans hκ)
    _ = κ * ‖J‖ * ‖g_f‖ := by ring

end LeastSquaresMultiplierDef

section LeastSquaresMultiplierHilbert

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- The least-squares multiplier recovers the projected gradient:
`g_f + J.adjoint (leastSquaresMultiplier J e g_f) = kerProj J g_f`. -/
theorem add_adjoint_leastSquaresMultiplier {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) :
    g_f + J.adjoint (leastSquaresMultiplier J e g_f) = kerProj J g_f := by
  rw [leastSquaresMultiplier_def, map_neg, ← sub_eq_add_neg, ← kerProj_eq_sub_adjoint_symm he g_f]

/-- Formula for `J.adjoint (leastSquaresMultiplier J e g_f)` in terms of `kerProj J g_f`. -/
theorem adjoint_leastSquaresMultiplier {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) :
    J.adjoint (leastSquaresMultiplier J e g_f) = kerProj J g_f - g_f :=
  eq_sub_of_add_eq' (add_adjoint_leastSquaresMultiplier he g_f)

/-- **Exact Pythagorean decomposition** of the dual residual norm around
`Optimization.leastSquaresMultiplier`:
`‖g_f + J.adjoint y‖ ^ 2 = ‖kerProj J g_f‖ ^ 2 + ‖J.adjoint (y - y_*)‖ ^ 2`. -/
theorem norm_add_adjoint_sq_eq_kerProj_add_leastSquaresMultiplier {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) (y : P) :
    ‖g_f + J.adjoint y‖ ^ 2 =
      ‖kerProj J g_f‖ ^ 2 + ‖J.adjoint (y - leastSquaresMultiplier J e g_f)‖ ^ 2 := by
  let y_star := leastSquaresMultiplier J e g_f
  have hsplit : g_f + J.adjoint y = kerProj J g_f + J.adjoint (y - y_star) := by
    rw [← add_adjoint_leastSquaresMultiplier he g_f, map_sub]; abel
  have horth : ⟪kerProj J g_f, J.adjoint (y - y_star)⟫_ℝ = 0 := by
    rw [J.adjoint_inner_right, kerProj_mem_ker, inner_zero_left]
  rw [hsplit, norm_add_sq_real, horth]; ring

/-- `leastSquaresMultiplier J e g_f` globally minimizes `y ↦ ‖g_f + J.adjoint y‖ ^ 2` on `P`. -/
theorem norm_add_adjoint_leastSquaresMultiplier_sq_le {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) (y : P) :
    ‖g_f + J.adjoint (leastSquaresMultiplier J e g_f)‖ ^ 2 ≤ ‖g_f + J.adjoint y‖ ^ 2 := by
  rw [add_adjoint_leastSquaresMultiplier he g_f,
    norm_add_adjoint_sq_eq_kerProj_add_leastSquaresMultiplier he g_f y]
  linarith [sq_nonneg ‖J.adjoint (y - leastSquaresMultiplier J e g_f)‖]

/-- Norm-level global optimality of `leastSquaresMultiplier J e g_f`:
`‖g_f + J.adjoint (leastSquaresMultiplier J e g_f)‖ ≤ ‖g_f + J.adjoint y‖`. -/
theorem norm_add_adjoint_leastSquaresMultiplier_le {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) (y : P) :
    ‖g_f + J.adjoint (leastSquaresMultiplier J e g_f)‖ ≤ ‖g_f + J.adjoint y‖ := by
  have hsq := norm_add_adjoint_leastSquaresMultiplier_sq_le he g_f y
  nlinarith [norm_nonneg (g_f + J.adjoint (leastSquaresMultiplier J e g_f)),
    norm_nonneg (g_f + J.adjoint y)]

/-- **Uniqueness of the least-squares Lagrange multiplier**: `‖g_f + J.adjoint y‖ ^ 2` attains its
minimum `‖g_f + J.adjoint (leastSquaresMultiplier J e g_f)‖ ^ 2` if and only if
`y = leastSquaresMultiplier J e g_f`. -/
theorem norm_add_adjoint_sq_eq_iff_eq_leastSquaresMultiplier {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) (g_f : X) (y : P) :
    ‖g_f + J.adjoint y‖ ^ 2 = ‖g_f + J.adjoint (leastSquaresMultiplier J e g_f)‖ ^ 2 ↔
      y = leastSquaresMultiplier J e g_f := by
  refine ⟨fun heq ↦ ?_, fun hy ↦ by rw [hy]⟩
  rw [add_adjoint_leastSquaresMultiplier he g_f,
    norm_add_adjoint_sq_eq_kerProj_add_leastSquaresMultiplier he g_f y] at heq
  have hsq0 : ‖J.adjoint (y - leastSquaresMultiplier J e g_f)‖ ^ 2 = 0 := by linarith
  have hadj0 : J.adjoint (y - leastSquaresMultiplier J e g_f) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsub0 : y - leastSquaresMultiplier J e g_f = 0 := by
    rw [← symm_apply_adjoint_of_equiv he (y - leastSquaresMultiplier J e g_f), hadj0, map_zero,
      map_zero]
  exact sub_eq_zero.mp hsub0

/-- **Sharp `σ⁻¹` multiplier norm bound**: if `σ * ‖p‖ ≤ ‖J.adjoint p‖` (`σ > 0`), then
`‖leastSquaresMultiplier J e g_f‖ ≤ σ⁻¹ * ‖g_f‖`. -/
theorem norm_leastSquaresMultiplier_le_inv_mul {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (g_f : X) :
    ‖leastSquaresMultiplier J e g_f‖ ≤ σ⁻¹ * ‖g_f‖ := by
  have hle : σ * ‖leastSquaresMultiplier J e g_f‖ ≤ ‖g_f‖ := by
    calc σ * ‖leastSquaresMultiplier J e g_f‖
        ≤ ‖J.adjoint (leastSquaresMultiplier J e g_f)‖ := hσ _
      _ = ‖kerProj J g_f - g_f‖ := by rw [adjoint_leastSquaresMultiplier he g_f]
      _ = ‖g_f - kerProj J g_f‖ := norm_sub_rev _ _
      _ ≤ ‖g_f‖ := norm_sub_kerProj_le J g_f
  exact (le_inv_mul_iff₀ hσpos).mpr hle

/-- Coarse `(‖J‖ / σ ^ 2)` multiplier norm bound under `σ * ‖p‖ ≤ ‖J.adjoint p‖` (`σ > 0`). -/
theorem norm_leastSquaresMultiplier_le_div_sq_mul {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {σ : ℝ} (hσpos : 0 < σ)
    (hσ : ∀ p : P, σ * ‖p‖ ≤ ‖J.adjoint p‖) (g_f : X) :
    ‖leastSquaresMultiplier J e g_f‖ ≤ (‖J‖ / σ ^ 2) * ‖g_f‖ := by
  have he_symm : e.symm (J g_f) = (gramAdjointEquiv J hσpos hσ).symm (J g_f) := by
    calc e.symm (J g_f)
        = (gramAdjointEquiv J hσpos hσ).symm (J (J.adjoint (e.symm (J g_f)))) :=
          (gramAdjointEquiv_symm_apply_apply J hσpos hσ _).symm
      _ = (gramAdjointEquiv J hσpos hσ).symm (J g_f) := by
          rw [apply_adjoint_symm_of_equiv he (J g_f)]
  rw [leastSquaresMultiplier_def, norm_neg, he_symm]
  calc ‖(gramAdjointEquiv J hσpos hσ).symm (J g_f)‖
      ≤ σ⁻¹ ^ 2 * ‖J g_f‖ := norm_gramAdjointEquiv_symm_le J hσpos hσ (J g_f)
    _ ≤ σ⁻¹ ^ 2 * (‖J‖ * ‖g_f‖) := mul_le_mul_of_nonneg_left (J.le_opNorm g_f) (by positivity)
    _ = (‖J‖ / σ ^ 2) * ‖g_f‖ := by rw [inv_pow, div_eq_mul_inv]; ring

/-- **Sharp `√κ` multiplier norm bound**: if `e` represents `J.comp J.adjoint` and
`‖e.symm.toContinuousLinearMap‖ ≤ κ` (`κ > 0`), then
`‖leastSquaresMultiplier J e g_f‖ ≤ Real.sqrt κ * ‖g_f‖`. -/
theorem norm_leastSquaresMultiplier_le_sqrt_mul {J : X →L[ℝ] P} {e : P ≃L[ℝ] P}
    (he : e.toContinuousLinearMap = J.comp J.adjoint) {κ : ℝ} (hκpos : 0 < κ)
    (hκ : ‖e.symm.toContinuousLinearMap‖ ≤ κ) (g_f : X) :
    ‖leastSquaresMultiplier J e g_f‖ ≤ Real.sqrt κ * ‖g_f‖ := by
  have hσpos : 0 < (Real.sqrt κ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hκpos)
  have hbound := norm_leastSquaresMultiplier_le_inv_mul he hσpos
    (inv_sqrt_mul_norm_le_norm_adjoint_of_gramAdjoint_equiv he hκpos hκ) g_f
  rwa [inv_inv] at hbound

end LeastSquaresMultiplierHilbert

/-! ### 3. Explicit Full-Column-Rank and Block-Eliminated Nullspace Projector Matrix Formulas -/

section NullspaceBasisMatrix

/-- **Full-column-rank Gram matrix positivity**: if `Γ.mulVec` is injective, then `Γᵀ * Γ` is
symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_injective {d r : Type*} [Fintype d] [Fintype r]
    {Γ : Matrix d r ℝ} (hΓ : Function.Injective Γ.mulVec) : (Γᵀ * Γ).PosDef := by
  have h : Function.Injective (Γᵀ)ᵀ.mulVec := by simpa only [transpose_transpose] using hΓ
  simpa only [transpose_transpose] using posDef_mul_transpose_of_injective h

/-- If `Γ.mulVec` is injective, then `Γᵀ * Γ` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_injective {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Γ : Matrix d r ℝ} (hΓ : Function.Injective Γ.mulVec) : IsUnit (Γᵀ * Γ) :=
  (posDef_transpose_mul_self_of_injective hΓ).isUnit

/-- **Explicit full-column-rank nullspace projector formula**: if `Γ : Matrix d r ℝ` has injective
`Γ.mulVec` and `LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin`, then
`kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ`. -/
theorem kerProjector_eq_mul_inv_transpose {p d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] {A : Matrix p d ℝ} {Γ : Matrix d r ℝ}
    (hΓ_inj : Function.Injective Γ.mulVec)
    (hΓ_range : LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin) :
    kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ := by
  have hdet : IsUnit (Γᵀ * Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hΓ_inj)
  let P_mat : Matrix d d ℝ := Γ * (Γᵀ * Γ)⁻¹ * Γᵀ
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  rw [toEuclideanLin_kerProjector_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun z hz ↦ ?_
  · rw [← hΓ_range]
    refine ⟨WithLp.toLp 2 (((Γᵀ * Γ)⁻¹ * Γᵀ) *ᵥ x.ofLp), ?_⟩
    apply WithLp.ofLp_injective 2
    change Γ *ᵥ (((Γᵀ * Γ)⁻¹ * Γᵀ) *ᵥ x.ofLp) = P_mat *ᵥ x.ofLp
    rw [mulVec_mulVec, ← Matrix.mul_assoc]
  · rw [← hΓ_range] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (x.ofLp - P_mat *ᵥ x.ofLp) ⬝ᵥ (Γ *ᵥ w.ofLp) = 0
    have hΓP : Γᵀ * P_mat = Γᵀ := by
      dsimp only [P_mat]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Γᵀ * Γ) hdet,
        Matrix.one_mul]
    have horth : Γᵀ *ᵥ (x.ofLp - P_mat *ᵥ x.ofLp) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hΓP, sub_self]
    rw [dotProduct_mulVec, ← mulVec_transpose, horth, zero_dotProduct]

end NullspaceBasisMatrix

section BlockElimination

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma range_toEuclideanLin_le_ker_of_mul_eq_zero {p d r : Type*}
    [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {A : Matrix p d ℝ} {Γ : Matrix d r ℝ} (hAΓ : A * Γ = 0) :
    LinearMap.range Γ.toEuclideanLin ≤ LinearMap.ker A.toEuclideanLin := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker]
  apply WithLp.ofLp_injective 2
  change A *ᵥ (Γ *ᵥ u.ofLp) = 0
  rw [mulVec_mulVec, hAΓ, zero_mulVec]

/-- **Block-elimination nullspace basis and projector formula**: if `A : Matrix p (p ⊕ q) ℝ`
factors as `A = Rᵀ * Matrix.fromCols Lᵀ Nᵀ` with invertible `L` and `R`, then the eliminated basis
matrix `Γ := Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) 1` has full column rank, satisfies `A * Γ = 0` and
`LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin`, and yields
`kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ`. -/
theorem kerProjector_block_elimination {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {A : Matrix p (p ⊕ q) ℝ} {L R : Matrix p p ℝ} {N : Matrix q p ℝ}
    (hL : IsUnit L) (hR : IsUnit R) (hA : A = Rᵀ * Matrix.fromCols Lᵀ Nᵀ) :
    let Γ : Matrix (p ⊕ q) q ℝ := Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) (1 : Matrix q q ℝ)
    Function.Injective Γ.mulVec ∧ A * Γ = 0 ∧
      LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin ∧
      kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ := by
  intro Γ
  have hLt_det : IsUnit (Lᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_of_isUnit hL)
  have hRt_det : IsUnit (Rᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_of_isUnit hR)
  have hΓ_inj : Function.Injective Γ.mulVec := fun u₁ u₂ hu ↦ funext fun j ↦ by
    simpa only [Γ, Matrix.fromRows_mulVec, Sum.elim_inr, one_mulVec] using congrFun hu (Sum.inr j)
  have hAΓ : A * Γ = 0 := by
    rw [hA, Matrix.mul_assoc, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Lᵀ hLt_det, Matrix.one_mul,
      neg_add_cancel, Matrix.mul_zero]
  have hΓ_range : LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
    apply le_antisymm (range_toEuclideanLin_le_ker_of_mul_eq_zero hAΓ)
    intro x hx
    have hAx : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)
    rw [hA, ← mulVec_mulVec] at hAx
    have hcols : Matrix.fromCols Lᵀ Nᵀ *ᵥ x.ofLp = 0 := by
      have h1 := congrArg ((Rᵀ)⁻¹ *ᵥ ·) hAx
      rwa [mulVec_zero, mulVec_mulVec, Matrix.nonsing_inv_mul Rᵀ hRt_det, one_mulVec] at h1
    rw [Matrix.fromCols_mulVec] at hcols
    have hx1 : x.ofLp ∘ Sum.inl = (-(Lᵀ)⁻¹ * Nᵀ) *ᵥ (x.ofLp ∘ Sum.inr) := by
      have h1 := congrArg ((Lᵀ)⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left hcols)
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul Lᵀ hLt_det, one_mulVec, mulVec_neg,
        mulVec_mulVec] at h1
      rwa [Matrix.neg_mul, Matrix.neg_mulVec]
    refine ⟨WithLp.toLp 2 (x.ofLp ∘ Sum.inr), WithLp.ofLp_injective 2 ?_⟩
    change Γ *ᵥ (x.ofLp ∘ Sum.inr) = x.ofLp
    rw [show Γ = Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) 1 from rfl, Matrix.fromRows_mulVec,
      one_mulVec, ← hx1]
    ext (i | j) <;> rfl
  exact ⟨hΓ_inj, hAΓ, hΓ_range, kerProjector_eq_mul_inv_transpose hΓ_inj hΓ_range⟩

/-- **Column-permuted LU elimination nullspace basis and projector formula**: if `σ : d ≃ p ⊕ q`
indexes a column partition / pivot permutation under which
`A = (Rᵀ * Matrix.fromCols Lᵀ Nᵀ).submatrix id σ` with invertible `L` and `R`, then the reindexed
basis `Γ := (Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) 1).submatrix σ id` has full column rank, satisfies
`A * Γ = 0` and `LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin`, and yields
`kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ`. -/
theorem kerProjector_permuted_block_elimination {p q d : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype d] [DecidableEq d] {A : Matrix p d ℝ}
    (σ : d ≃ p ⊕ q) {L R : Matrix p p ℝ} {N : Matrix q p ℝ}
    (hL : IsUnit L) (hR : IsUnit R) (hA : A = (Rᵀ * Matrix.fromCols Lᵀ Nᵀ).submatrix id σ) :
    let Γ : Matrix d q ℝ :=
      (Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) (1 : Matrix q q ℝ)).submatrix σ id
    Function.Injective Γ.mulVec ∧ A * Γ = 0 ∧
      LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin ∧
      kerProjector A = Γ * (Γᵀ * Γ)⁻¹ * Γᵀ := by
  intro Γ
  let A₀ : Matrix p (p ⊕ q) ℝ := Rᵀ * Matrix.fromCols Lᵀ Nᵀ
  let Γ₀ : Matrix (p ⊕ q) q ℝ := Matrix.fromRows (-(Lᵀ)⁻¹ * Nᵀ) (1 : Matrix q q ℝ)
  obtain ⟨hΓ₀_inj, hA₀Γ₀, hΓ₀_range, -⟩ := kerProjector_block_elimination hL hR (rfl : A₀ = _)
  have hΓ_mulVec : ∀ u : q → ℝ, Γ *ᵥ u = (Γ₀ *ᵥ u) ∘ σ := fun _ ↦ rfl
  have hΓ_inj : Function.Injective Γ.mulVec := fun u₁ u₂ hu ↦ hΓ₀_inj <| funext fun s ↦ by
    simpa only [hΓ_mulVec, Function.comp_apply, Equiv.apply_symm_apply] using congrFun hu (σ.symm s)
  have hAΓ : A * Γ = 0 := by
    rw [hA]; change A₀.submatrix id σ * Γ₀.submatrix σ id = 0
    rw [Matrix.submatrix_mul_equiv, hA₀Γ₀]; rfl
  have hΓ_range : LinearMap.range Γ.toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
    apply le_antisymm (range_toEuclideanLin_le_ker_of_mul_eq_zero hAΓ)
    intro x hx
    have hAx : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)
    rw [hA, Matrix.submatrix_mulVec_equiv] at hAx
    have hx₀ : WithLp.toLp 2 (x.ofLp ∘ σ.symm) ∈ LinearMap.ker A₀.toEuclideanLin :=
      LinearMap.mem_ker.mpr (WithLp.ofLp_injective 2 hAx)
    rw [← hΓ₀_range] at hx₀
    obtain ⟨u, hu⟩ := hx₀
    refine ⟨u, WithLp.ofLp_injective 2 <| funext fun i ↦ ?_⟩
    change (Γ *ᵥ u.ofLp) i = x.ofLp i
    have hi : (Γ₀ *ᵥ u.ofLp) (σ i) = x.ofLp (σ.symm (σ i)) :=
      congrFun (congrArg WithLp.ofLp hu) (σ i)
    simpa only [hΓ_mulVec, Function.comp_apply, Equiv.symm_apply_apply] using hi
  exact ⟨hΓ_inj, hAΓ, hΓ_range, kerProjector_eq_mul_inv_transpose hΓ_inj hΓ_range⟩

end BlockElimination

end Optimization
