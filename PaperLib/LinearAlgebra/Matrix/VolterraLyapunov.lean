/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.Optimization.Complementarity.PositivelyBounded

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Volterra–Lyapunov Stability, D-Stability, Moylan's Theorem, and Metzler Equivalence

This module develops the real finite-dimensional theory of D-stable matrices (`Matrix.IsDStable`),
Volterra–Lyapunov (diagonally Lyapunov) stable matrices (`Matrix.IsVolterraLyapunovStable`), and
row negative diagonally quasidominant matrices (`Matrix.IsRowNegDiagQuasidominant`):

1. **D-stability**: `Matrix.IsDStable`, Hurwitz stability specialization, invariance under left and
   right positive diagonal scaling, transposition, and simultaneous index permutations.
2. **Volterra–Lyapunov stability**: `Matrix.IsVolterraLyapunovStable`, Hurwitz stability via
   complex-eigenvector splitting of the weighted Lyapunov quadratic form (yielding nonsingularity,
   unit invertibility, and `Matrix.mulVec` bijectivity), Takeuchi's Lemma (`IsDStable` via
   `m i = h i / d i`), invariance under positive left/right diagonal scaling, transposition,
   injective principal submatrices, and permutations, symmetric characterization, P-matrix and
   unique LCP solvability for `-A`, and topological openness in `Matrix ι ι ℝ`.
3. **Row negative diagonal quasidominance and Moylan's theorem**:
   `Matrix.IsRowNegDiagQuasidominant`, diagonal negativity, hereditary principal submatrices,
   equivalence with negative diagonal plus `(-A).IsHMatrix`, and Moylan's theorem proving
   `IsVolterraLyapunovStable` (including the strictly row diagonally dominant specialization).
4. **Cooperative / Metzler equivalence (Cross's theorem)**: on `A.IsMetzler`, equivalence of
   `A.IsVolterraLyapunovStable`, `A.IsDStable`, `A.IsHurwitzStable`, and
   `(-A).IsNonsingularMMatrix`.
5. **Non-vacuity and strict separation witnesses**: low-dimensional real matrices separating
   Hurwitz stability from D-stability (`2 × 2`), D-stability from Volterra–Lyapunov stability
   (Johnson's `3 × 3` matrix), Volterra–Lyapunov stability from row negative diagonal
   quasidominance (`2 × 2`), and exhibiting a coupled non-symmetric Metzler stable witness.

## Main declarations

* `Matrix.IsDStable`, `Matrix.isDStable_def`, `Matrix.isDStable_iff`,
  `Matrix.IsDStable.isHurwitzStable`, `Matrix.IsDStable.diagonal_mul`,
  `Matrix.isDStable_diagonal_mul_iff`, `Matrix.IsDStable.mul_diagonal`,
  `Matrix.isDStable_mul_diagonal_iff`, `Matrix.IsDStable.transpose`,
  `Matrix.isDStable_transpose_iff`, `Matrix.IsDStable.submatrix_equiv`,
  `Matrix.isDStable_submatrix_equiv_iff`.
* `Matrix.IsVolterraLyapunovStable`, `Matrix.isVolterraLyapunovStable_def`,
  `Matrix.isVolterraLyapunovStable_iff`, `Matrix.IsVolterraLyapunovStable.isHurwitzStable`,
  `Matrix.IsVolterraLyapunovStable.det_ne_zero`, `Matrix.IsVolterraLyapunovStable.isUnit`,
  `Matrix.IsVolterraLyapunovStable.mulVec_bijective`, `Matrix.IsVolterraLyapunovStable.isDStable`,
  `Matrix.IsVolterraLyapunovStable.diagonal_mul`,
  `Matrix.isVolterraLyapunovStable_diagonal_mul_iff`,
  `Matrix.IsVolterraLyapunovStable.mul_diagonal`,
  `Matrix.isVolterraLyapunovStable_mul_diagonal_iff`,
  `Matrix.IsVolterraLyapunovStable.transpose`,
  `Matrix.isVolterraLyapunovStable_transpose_iff`,
  `Matrix.IsVolterraLyapunovStable.submatrix_injective`,
  `Matrix.IsVolterraLyapunovStable.submatrix_equiv`,
  `Matrix.isVolterraLyapunovStable_submatrix_equiv_iff`,
  `Matrix.IsVolterraLyapunovStable.neg_isPMatrix`,
  `Matrix.IsVolterraLyapunovStable.existsUnique_isLCPSolution_neg`,
  `Matrix.isVolterraLyapunovStable_of_isSymm_of_neg_posDef`,
  `Matrix.IsSymm.isVolterraLyapunovStable_iff_neg_posDef`,
  `Matrix.isOpen_setOf_isVolterraLyapunovStable`.
* `Matrix.IsRowNegDiagQuasidominant`, `Matrix.isRowNegDiagQuasidominant_def`,
  `Matrix.isRowNegDiagQuasidominant_iff`, `Matrix.IsRowNegDiagQuasidominant.diag_neg`,
  `Matrix.IsRowNegDiagQuasidominant.submatrix_injective`,
  `Matrix.isRowNegDiagQuasidominant_iff_diag_neg_and_neg_isHMatrix`,
  `Matrix.IsRowNegDiagQuasidominant.isVolterraLyapunovStable`,
  `Matrix.isVolterraLyapunovStable_of_isStrictlyRowDiagDominant_of_diag_neg`.
* `Matrix.isNonsingularMMatrix_neg_iff_isHurwitzStable_of_isMetzler`,
  `Matrix.isVolterraLyapunovStable_tfae_of_isMetzler`,
  `Matrix.isVolterraLyapunovStable_iff_isHurwitzStable_of_isMetzler`,
  `Matrix.isVolterraLyapunovStable_iff_isDStable_of_isMetzler`.
* `Matrix.exists_isHurwitzStable_not_isDStable_twoByTwo`,
  `Matrix.exists_isDStable_not_isVolterraLyapunovStable_threeByThree`,
  `Matrix.exists_isVolterraLyapunovStable_not_isRowNegDiagQuasidominant_twoByTwo`,
  `Matrix.exists_isMetzler_isVolterraLyapunovStable_twoByTwo`.

## References

* Pablo Almaraz, Piotr Kalita, José A. Langa, Fernando Soler-Toscano, *Structural stability of
  invasion graphs for Lotka--Volterra systems*, arXiv:2209.09802 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### 1. D-Stability and Volterra–Lyapunov Stability Predicates -/

section Predicates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **D-stable** if `diagonal d * A` is Hurwitz
stable for every strictly positive diagonal scaling `d : ι → ℝ`. -/
@[expose] def IsDStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ d : ι → ℝ, (∀ i, 0 < d i) → (diagonal d * A).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsDStable`. -/
theorem isDStable_def (A : Matrix ι ι ℝ) :
    A.IsDStable ↔ ∀ d : ι → ℝ, (∀ i, 0 < d i) → (diagonal d * A).IsHurwitzStable :=
  Iff.rfl

/-- Characterization of `Matrix.IsDStable`. -/
@[grind =]
theorem isDStable_iff {A : Matrix ι ι ℝ} :
    A.IsDStable ↔ ∀ d : ι → ℝ, (∀ i, 0 < d i) → (diagonal d * A).IsHurwitzStable :=
  Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is **Volterra–Lyapunov stable** (diagonally Lyapunov
stable) if there exists a strictly positive weight vector `h : ι → ℝ` such that
`-(diagonal h * A + Aᵀ * diagonal h)` is positive definite. -/
@[expose] def IsVolterraLyapunovStable (A : Matrix ι ι ℝ) : Prop :=
  ∃ h : ι → ℝ, (∀ i, 0 < h i) ∧ (-(diagonal h * A + Aᵀ * diagonal h)).PosDef

/-- Definitional unfolding of `Matrix.IsVolterraLyapunovStable`. -/
theorem isVolterraLyapunovStable_def (A : Matrix ι ι ℝ) :
    A.IsVolterraLyapunovStable ↔
      ∃ h : ι → ℝ, (∀ i, 0 < h i) ∧ (-(diagonal h * A + Aᵀ * diagonal h)).PosDef :=
  Iff.rfl

/-- Characterization of `Matrix.IsVolterraLyapunovStable`. -/
@[grind =]
theorem isVolterraLyapunovStable_iff {A : Matrix ι ι ℝ} :
    A.IsVolterraLyapunovStable ↔
      ∃ h : ι → ℝ, (∀ i, 0 < h i) ∧ (-(diagonal h * A + Aᵀ * diagonal h)).PosDef :=
  Iff.rfl

end Predicates

/-! ### 2. Structural and Closure Properties of `IsDStable` -/

section DStableBasic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma diagonal_inv_mul_diagonal {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hd i)]
  · simp [hij]

private lemma diagonal_mul_diagonal_inv {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma isUnit_diagonal_of_ne_zero {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) :=
  ⟨⟨diagonal d, diagonal (fun i ↦ (d i)⁻¹),
    diagonal_mul_diagonal_inv hd, diagonal_inv_mul_diagonal hd⟩, rfl⟩

/-- Every D-stable matrix is Hurwitz stable (taking `d = 1`). -/
theorem IsDStable.isHurwitzStable {A : Matrix ι ι ℝ} (hA : A.IsDStable) : A.IsHurwitzStable := by
  have h1 := hA (fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one
  simpa [Matrix.diagonal_one] using h1

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsDStable`. -/
theorem IsDStable.diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsDStable) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * A).IsDStable := by
  intro c hc
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
  exact hA (fun i ↦ c i * d i) fun i ↦ mul_pos (hc i) (hd i)

/-- Left multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsDStable`. -/
theorem isDStable_diagonal_mul_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i) {A : Matrix ι ι ℝ} :
    (diagonal d * A).IsDStable ↔ A.IsDStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagonal_mul hd⟩
  have heq : A = diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * A) := by
    rw [← Matrix.mul_assoc, diagonal_inv_mul_diagonal fun i ↦ (hd i).ne', Matrix.one_mul]
  rw [heq]
  exact h.diagonal_mul fun i ↦ inv_pos.mpr (hd i)

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsDStable`. -/
theorem IsDStable.mul_diagonal {A : Matrix ι ι ℝ} (hA : A.IsDStable) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (A * diagonal d).IsDStable := by
  intro c hc
  rw [isHurwitzStable_iff]
  have hchar : (diagonal c * (A * diagonal d)).charpoly =
      (diagonal (fun i ↦ d i * c i) * A).charpoly := by
    rw [← Matrix.mul_assoc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  rw [hchar]
  exact (isHurwitzStable_iff).mp (hA (fun i ↦ d i * c i) fun i ↦ mul_pos (hd i) (hc i))

/-- Right multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsDStable`.
-/
theorem isDStable_mul_diagonal_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i) {A : Matrix ι ι ℝ} :
    (A * diagonal d).IsDStable ↔ A.IsDStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_diagonal hd⟩
  have heq : A = (A * diagonal d) * diagonal (fun i ↦ (d i)⁻¹) := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal_inv fun i ↦ (hd i).ne', Matrix.mul_one]
  rw [heq]
  exact h.mul_diagonal fun i ↦ inv_pos.mpr (hd i)

/-- Transposition preserves `Matrix.IsDStable`. -/
theorem IsDStable.transpose {A : Matrix ι ι ℝ} (hA : A.IsDStable) : Aᵀ.IsDStable := by
  intro d hd
  rw [← isHurwitzStable_transpose_iff, transpose_mul, diagonal_transpose, transpose_transpose]
  rw [isHurwitzStable_iff, Matrix.charpoly_mul_comm]
  exact (isHurwitzStable_iff).mp (hA d hd)

/-- A real square matrix is D-stable if and only if its transpose is D-stable. -/
@[simp, grind =]
theorem isDStable_transpose_iff {A : Matrix ι ι ℝ} : Aᵀ.IsDStable ↔ A.IsDStable :=
  ⟨fun h ↦ by simpa using h.transpose, IsDStable.transpose⟩

/-- Simultaneous row and column permutation preserves `Matrix.IsDStable`. -/
theorem IsDStable.submatrix_equiv [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsDStable)
    (e : κ ≃ ι) : (A.submatrix e e).IsDStable := by
  intro d hd
  have hsub : diagonal d * A.submatrix e e =
      Matrix.reindex e.symm e.symm (diagonal (d ∘ e.symm) * A) := by
    ext r c
    simp [Matrix.reindex_apply]
  rw [hsub, isHurwitzStable_reindex_iff]
  exact hA (d ∘ e.symm) fun i ↦ hd (e.symm i)

/-- Simultaneous row and column permutation preserves and reflects `Matrix.IsDStable`. -/
@[grind =]
theorem isDStable_submatrix_equiv_iff [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    (e : κ ≃ ι) : (A.submatrix e e).IsDStable ↔ A.IsDStable :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

end DStableBasic

/-! ### 3. Volterra–Lyapunov Theory, Takeuchi's Lemma, and Openness -/

section VolterraLyapunovBasic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma real_imag_eigen_split_vl {A : Matrix ι ι ℝ} {z : ℂ} {v : ι → ℂ}
    (hv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    A *ᵥ (fun i ↦ (v i).re) = z.re • (fun i ↦ (v i).re) - z.im • (fun i ↦ (v i).im) ∧
      A *ᵥ (fun i ↦ (v i).im) = z.im • (fun i ↦ (v i).re) + z.re • (fun i ↦ (v i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  · have him := congrArg Complex.im (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

private lemma dotProduct_lyapunov_eq {h : ι → ℝ} (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ x) =
      -2 * (x ⬝ᵥ ((diagonal h * A) *ᵥ x)) := by
  have htr : (diagonal h * A)ᵀ = Aᵀ * diagonal h := by
    rw [transpose_mul, diagonal_transpose]
  have hsym : x ⬝ᵥ ((Aᵀ * diagonal h) *ᵥ x) = x ⬝ᵥ ((diagonal h * A) *ᵥ x) := by
    rw [← htr, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, hsym]
  ring

/-- **Lyapunov stability implies Hurwitz stability**: every Volterra–Lyapunov stable matrix
`A : Matrix ι ι ℝ` is Hurwitz stable. -/
theorem IsVolterraLyapunovStable.isHurwitzStable {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : A.IsHurwitzStable := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  set u : ι → ℝ := fun i ↦ (v i).re
  set w : ι → ℝ := fun i ↦ (v i).im
  have huv_ne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    ext i
    exact Complex.ext (by simpa [u] using congrFun h0.1 i) (by simpa [w] using congrFun h0.2 i)
  have hsplit := real_imag_eigen_split_vl hAv
  have hE_pos :
      0 < u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u) +
        w ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ w) := by
    have hu_nn : 0 ≤ u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u) := by
      simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
    have hw_nn : 0 ≤ w ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ w) := by
      simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w
    rcases huv_ne with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hu)
        hw_nn
    · exact add_pos_of_nonneg_of_pos hu_nn
        (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hw)
  have hsum_eq :
      u ⬝ᵥ ((diagonal h * A) *ᵥ u) + w ⬝ᵥ ((diagonal h * A) *ᵥ w) =
        z.re * ∑ i : ι, h i * (u i ^ 2 + w i ^ 2) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsplit.1, hsplit.2]
    simp only [dotProduct, mulVec_diagonal, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrate :
      u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u) +
        w ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ w) =
        -2 * z.re * ∑ i : ι, h i * (u i ^ 2 + w i ^ 2) := by
    rw [dotProduct_lyapunov_eq A u, dotProduct_lyapunov_eq A w,
      show -2 * (u ⬝ᵥ ((diagonal h * A) *ᵥ u)) + -2 * (w ⬝ᵥ ((diagonal h * A) *ᵥ w)) =
        -2 * (u ⬝ᵥ ((diagonal h * A) *ᵥ u) + w ⬝ᵥ ((diagonal h * A) *ᵥ w)) by ring,
      hsum_eq]
    ring
  have hnorm_pos : 0 < ∑ i : ι, h i * (u i ^ 2 + w i ^ 2) := by
    have hterm_nn : ∀ i : ι, 0 ≤ h i * (u i ^ 2 + w i ^ 2) := fun i ↦
      mul_nonneg (hh i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rcases huv_ne with hu | hw
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
      have hi₀_pos : 0 < h i₀ * (u i₀ ^ 2 + w i₀ ^ 2) :=
        mul_pos (hh i₀) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi₀) (sq_nonneg _))
      exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
      have hi₀_pos : 0 < h i₀ * (u i₀ ^ 2 + w i₀ ^ 2) :=
        mul_pos (hh i₀) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi₀))
      exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  rw [hrate] at hE_pos
  nlinarith

/-- Every Volterra–Lyapunov stable matrix has nonzero determinant. -/
theorem IsVolterraLyapunovStable.det_ne_zero {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : A.det ≠ 0 :=
  hA.isHurwitzStable.det_ne_zero

/-- Every Volterra–Lyapunov stable matrix is invertible (`IsUnit A`). -/
theorem IsVolterraLyapunovStable.isUnit {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : IsUnit A :=
  hA.isHurwitzStable.isUnit

/-- Multiplication `A.mulVec` by a Volterra–Lyapunov stable matrix is bijective. -/
theorem IsVolterraLyapunovStable.mulVec_bijective {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : Function.Bijective A.mulVec :=
  hA.isHurwitzStable.mulVec_bijective

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsVolterraLyapunovStable`.
-/
theorem IsVolterraLyapunovStable.diagonal_mul {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsVolterraLyapunovStable := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  refine isVolterraLyapunovStable_iff.mpr ⟨fun i ↦ h i / d i, fun i ↦ div_pos (hh i) (hd i), ?_⟩
  have hleft : diagonal (fun i ↦ h i / d i) * (diagonal d * A) = diagonal h * A := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have hfn : (fun i ↦ h i / d i * d i) = h := funext fun i ↦ div_mul_cancel₀ (h i) (hd i).ne'
    rw [hfn]
  have hright : (diagonal d * A)ᵀ * diagonal (fun i ↦ h i / d i) = Aᵀ * diagonal h := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, diagonal_mul_diagonal]
    have hfn : (fun i ↦ d i * (h i / d i)) = h := funext fun i ↦ mul_div_cancel₀ (h i) (hd i).ne'
    rw [hfn]
  rwa [hleft, hright]

/-- Left multiplication by a positive diagonal matrix preserves and reflects
`Matrix.IsVolterraLyapunovStable`. -/
theorem isVolterraLyapunovStable_diagonal_mul_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {A : Matrix ι ι ℝ} :
    (diagonal d * A).IsVolterraLyapunovStable ↔ A.IsVolterraLyapunovStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagonal_mul hd⟩
  have heq : A = diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * A) := by
    rw [← Matrix.mul_assoc, diagonal_inv_mul_diagonal fun i ↦ (hd i).ne', Matrix.one_mul]
  rw [heq]; exact h.diagonal_mul fun i ↦ inv_pos.mpr (hd i)

/-- **Takeuchi's lemma**: every Volterra–Lyapunov stable matrix is D-stable (using weights
`m i = h i / d i`). -/
theorem IsVolterraLyapunovStable.isDStable {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : A.IsDStable := fun _ hd ↦
  (hA.diagonal_mul hd).isHurwitzStable

/-- Right multiplication by a positive diagonal matrix preserves
`Matrix.IsVolterraLyapunovStable`. -/
theorem IsVolterraLyapunovStable.mul_diagonal {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsVolterraLyapunovStable := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  refine isVolterraLyapunovStable_iff.mpr
    ⟨fun i ↦ d i * h i, fun i ↦ mul_pos (hd i) (hh i), ?_⟩
  have hcong :
      -(diagonal (fun i ↦ d i * h i) * (A * diagonal d) +
          (A * diagonal d)ᵀ * diagonal (fun i ↦ d i * h i)) =
        star (diagonal d) * (-(diagonal h * A + Aᵀ * diagonal h)) * diagonal d := by
    have hstar : star (diagonal d) = diagonal d := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    rw [hstar, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
      transpose_mul, diagonal_transpose]
    have h1 : diagonal (fun i ↦ d i * h i) * (A * diagonal d) =
        diagonal d * (diagonal h * A) * diagonal d := by
      rw [← diagonal_mul_diagonal]
      simp only [Matrix.mul_assoc]
    have h2 : diagonal d * Aᵀ * diagonal (fun i ↦ d i * h i) =
        diagonal d * (Aᵀ * diagonal h) * diagonal d := by
      have hcomm : diagonal (fun i ↦ d i * h i) = diagonal h * diagonal d := by
        rw [diagonal_mul_diagonal]
        congr 1; funext i; ring
      rw [hcomm]
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
  rw [hcong]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
    (isUnit_diagonal_of_ne_zero fun i ↦ (hd i).ne')).mpr hP

/-- Right multiplication by a positive diagonal matrix preserves and reflects
`Matrix.IsVolterraLyapunovStable`. -/
theorem isVolterraLyapunovStable_mul_diagonal_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {A : Matrix ι ι ℝ} :
    (A * diagonal d).IsVolterraLyapunovStable ↔ A.IsVolterraLyapunovStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_diagonal hd⟩
  have heq : A = (A * diagonal d) * diagonal (fun i ↦ (d i)⁻¹) := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal_inv fun i ↦ (hd i).ne', Matrix.mul_one]
  rw [heq]; exact h.mul_diagonal fun i ↦ inv_pos.mpr (hd i)

/-- Transposition preserves `Matrix.IsVolterraLyapunovStable`. -/
theorem IsVolterraLyapunovStable.transpose {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : Aᵀ.IsVolterraLyapunovStable := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  refine isVolterraLyapunovStable_iff.mpr
    ⟨fun i ↦ (h i)⁻¹, fun i ↦ inv_pos.mpr (hh i), ?_⟩
  have hne : ∀ i, (h i)⁻¹ ≠ 0 := fun i ↦ (inv_pos.mpr (hh i)).ne'
  have hcong :
      -(diagonal (fun i ↦ (h i)⁻¹) * Aᵀ + Aᵀᵀ * diagonal (fun i ↦ (h i)⁻¹)) =
        star (diagonal (fun i ↦ (h i)⁻¹)) * (-(diagonal h * A + Aᵀ * diagonal h)) *
          diagonal (fun i ↦ (h i)⁻¹) := by
    have hstar : star (diagonal (fun i ↦ (h i)⁻¹)) = diagonal (fun i ↦ (h i)⁻¹) := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    rw [hstar, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, transpose_transpose]
    have h1 : diagonal (fun i ↦ (h i)⁻¹) * (diagonal h * A) * diagonal (fun i ↦ (h i)⁻¹) =
        A * diagonal (fun i ↦ (h i)⁻¹) := by
      simp only [← Matrix.mul_assoc]
      rw [diagonal_inv_mul_diagonal fun i ↦ (hh i).ne', Matrix.one_mul]
    have h2 : diagonal (fun i ↦ (h i)⁻¹) * (Aᵀ * diagonal h) * diagonal (fun i ↦ (h i)⁻¹) =
        diagonal (fun i ↦ (h i)⁻¹) * Aᵀ := by
      simp only [Matrix.mul_assoc]
      rw [diagonal_mul_diagonal_inv fun i ↦ (hh i).ne', Matrix.mul_one]
    rw [h1, h2, add_comm]
  rw [hcong]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_diagonal_of_ne_zero hne)).mpr hP

/-- A real square matrix is Volterra–Lyapunov stable if and only if its transpose is
Volterra–Lyapunov stable. -/
@[simp, grind =]
theorem isVolterraLyapunovStable_transpose_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsVolterraLyapunovStable ↔ A.IsVolterraLyapunovStable :=
  ⟨fun h ↦ by simpa using h.transpose, IsVolterraLyapunovStable.transpose⟩

/-- Any principal submatrix of a Volterra–Lyapunov stable matrix along an injective map is
Volterra–Lyapunov stable. -/
theorem IsVolterraLyapunovStable.submatrix_injective [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {f : κ → ι}
    (hf : Function.Injective f) : (A.submatrix f f).IsVolterraLyapunovStable := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  refine isVolterraLyapunovStable_iff.mpr ⟨h ∘ f, fun k ↦ hh (f k), ?_⟩
  have heq :
      -(diagonal (h ∘ f) * A.submatrix f f + (A.submatrix f f)ᵀ * diagonal (h ∘ f)) =
        (-(diagonal h * A + Aᵀ * diagonal h)).submatrix f f := by
    ext r c
    simp
  rw [heq]
  exact hP.submatrix hf

/-- Simultaneous row and column permutation preserves `Matrix.IsVolterraLyapunovStable`. -/
theorem IsVolterraLyapunovStable.submatrix_equiv [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (e : κ ≃ ι) :
    (A.submatrix e e).IsVolterraLyapunovStable :=
  hA.submatrix_injective e.injective

/-- Simultaneous row and column permutation preserves and reflects
`Matrix.IsVolterraLyapunovStable`. -/
@[grind =]
theorem isVolterraLyapunovStable_submatrix_equiv_iff [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (A.submatrix e e).IsVolterraLyapunovStable ↔ A.IsVolterraLyapunovStable :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- If `A` is Volterra–Lyapunov stable, then `-A` is a P-matrix. -/
theorem IsVolterraLyapunovStable.neg_isPMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) : (-A).IsPMatrix := by
  obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hA
  refine isPMatrix_of_forall_ne_zero_exists_pos_diag_quadForm_pos fun x hx ↦ ⟨h, hh, ?_⟩
  have hpos : 0 < x ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ x) := by
    simpa [star_trivial] using hP.dotProduct_mulVec_pos hx
  have h2 : x ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ x) =
      2 * (x ⬝ᵥ ((diagonal h * (-A)) *ᵥ x)) := by
    rw [dotProduct_lyapunov_eq A x, Matrix.mul_neg, neg_mulVec, dotProduct_neg]
    ring
  linarith

/-- If `A` is Volterra–Lyapunov stable, then `LCP(-A, q)` admits a unique solution for every
`q : ι → ℝ`. -/
theorem IsVolterraLyapunovStable.existsUnique_isLCPSolution_neg {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (q : ι → ℝ) :
    ∃! x : ι → ℝ, Complementarity.IsLCPSolution (-A) q x :=
  hA.neg_isPMatrix.existsUnique_isLCPSolution q

/-- A real symmetric matrix `A` with `(-A).PosDef` is Volterra–Lyapunov stable. -/
theorem isVolterraLyapunovStable_of_isSymm_of_neg_posDef {A : Matrix ι ι ℝ} (hS : A.IsSymm)
    (hP : (-A).PosDef) : A.IsVolterraLyapunovStable := by
  refine isVolterraLyapunovStable_iff.mpr ⟨fun _ ↦ (1 : ℝ), fun _ ↦ zero_lt_one, ?_⟩
  have heq : -(diagonal (fun _ : ι ↦ (1 : ℝ)) * A + Aᵀ * diagonal (fun _ : ι ↦ (1 : ℝ))) =
      (2 : ℝ) • (-A) := by
    rw [Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one, hS.eq, ← two_smul ℝ A, smul_neg]
  rw [heq]
  exact hP.smul two_pos

/-- For a symmetric real matrix `A`, `A` is Volterra–Lyapunov stable if and only if `-A` is
positive definite. -/
theorem IsSymm.isVolterraLyapunovStable_iff_neg_posDef {A : Matrix ι ι ℝ} (hS : A.IsSymm) :
    A.IsVolterraLyapunovStable ↔ (-A).PosDef := by
  refine ⟨fun hA ↦ ?_, isVolterraLyapunovStable_of_isSymm_of_neg_posDef hS⟩
  have hSneg : (-A).IsSymm := by rw [IsSymm, transpose_neg, hS.eq]
  exact hSneg.posDef_of_isPMatrix hA.neg_isPMatrix

/-- **Topological openness**: the set of Volterra–Lyapunov stable matrices is open in
`Matrix ι ι ℝ`. -/
theorem isOpen_setOf_isVolterraLyapunovStable :
    IsOpen {A : Matrix ι ι ℝ | A.IsVolterraLyapunovStable} := by
  rw [isOpen_iff_forall_mem_open]
  intro A₀ hA₀
  obtain ⟨h, hh, hP₀⟩ := isVolterraLyapunovStable_iff.mp hA₀
  let F : Matrix ι ι ℝ → Matrix ι ι ℝ := fun A ↦ -(diagonal h * A + Aᵀ * diagonal h)
  have hF_symm : ∀ A : Matrix ι ι ℝ, (F A).IsSymm := fun A ↦ by
    rw [IsSymm]
    dsimp only [F]
    rw [transpose_neg, transpose_add, transpose_mul, transpose_mul, diagonal_transpose,
      transpose_transpose, add_comm]
  have hF_cont : Continuous F :=
    ((continuous_const.matrix_mul continuous_id).add
      ((continuous_matrix fun i j ↦ continuous_apply_apply j i).matrix_mul
        continuous_const)).neg
  let S : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
  let U : Set (Matrix ι ι ℝ) := ⋂ s ∈ S, (fun A ↦ (F A).principalMinor s) ⁻¹' Set.Ioi 0
  refine ⟨U, fun A hA ↦ isVolterraLyapunovStable_iff.mpr ⟨h, hh, ?_⟩, ?_, ?_⟩
  · refine (hF_symm A).posDef_of_isPMatrix ?_
    rw [isPMatrix_iff]
    intro s hs
    have hmem := Set.mem_iInter₂.mp hA s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
    simpa [F] using hmem
  · refine isOpen_biInter_finset fun s _ ↦ isOpen_Ioi.preimage ?_
    let val : s → ι := Subtype.val
    have hsub_cont : Continuous fun A : Matrix ι ι ℝ ↦ (F A).submatrix val val :=
      continuous_matrix fun r c ↦ (continuous_apply_apply r.val c.val).comp hF_cont
    simpa [principalMinor_def] using hsub_cont.matrix_det
  · refine Set.mem_iInter₂.mpr fun s hs ↦ ?_
    exact (isPMatrix_of_posDef hP₀).principalMinor_pos (Finset.mem_filter.mp hs).2

end VolterraLyapunovBasic

/-! ### 4. Row Negative Diagonal Quasidominance and Moylan's Theorem -/

section QuasidominantAndMoylan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **row negative diagonally quasidominant** if there
exists a strictly positive vector `π : ι → ℝ` such that
`∑ j ∈ Finset.univ.erase i, π j * |A i j| < -π i * A i i` for every `i : ι`. -/
@[expose] def IsRowNegDiagQuasidominant (A : Matrix ι ι ℝ) : Prop :=
  ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧ ∀ i, ∑ j ∈ Finset.univ.erase i, π j * |A i j| < -π i * A i i

/-- Definitional unfolding of `Matrix.IsRowNegDiagQuasidominant`. -/
theorem isRowNegDiagQuasidominant_def (A : Matrix ι ι ℝ) :
    A.IsRowNegDiagQuasidominant ↔
      ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧
        ∀ i, ∑ j ∈ Finset.univ.erase i, π j * |A i j| < -π i * A i i :=
  Iff.rfl

/-- Characterization of `Matrix.IsRowNegDiagQuasidominant`. -/
@[grind =]
theorem isRowNegDiagQuasidominant_iff {A : Matrix ι ι ℝ} :
    A.IsRowNegDiagQuasidominant ↔
      ∃ π : ι → ℝ, (∀ i, 0 < π i) ∧
        ∀ i, ∑ j ∈ Finset.univ.erase i, π j * |A i j| < -π i * A i i :=
  Iff.rfl

/-- Every diagonal entry of a row negative diagonally quasidominant matrix is strictly negative. -/
theorem IsRowNegDiagQuasidominant.diag_neg {A : Matrix ι ι ℝ}
    (hA : A.IsRowNegDiagQuasidominant) (i : ι) : A i i < 0 := by
  obtain ⟨π, hπ, hdom⟩ := isRowNegDiagQuasidominant_iff.mp hA
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, π j * |A i j| :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ j).le (abs_nonneg _)
  have hpos : 0 < -π i * A i i := hnn.trans_lt (hdom i)
  nlinarith [hπ i]

/-- Any principal submatrix of a row negative diagonally quasidominant matrix along an injective
map is row negative diagonally quasidominant. -/
theorem IsRowNegDiagQuasidominant.submatrix_injective [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsRowNegDiagQuasidominant) {f : κ → ι}
    (hf : Function.Injective f) : (A.submatrix f f).IsRowNegDiagQuasidominant := by
  obtain ⟨π, hπ, hdom⟩ := isRowNegDiagQuasidominant_iff.mp hA
  refine isRowNegDiagQuasidominant_iff.mpr ⟨π ∘ f, fun k ↦ hπ (f k), fun k ↦ ?_⟩
  let emb : κ ↪ ι := ⟨f, hf⟩
  have hsub : (Finset.univ.erase k).map emb ⊆ Finset.univ.erase (f k) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨l, hl, rfl⟩
    exact Finset.mem_erase.mpr ⟨hf.ne (Finset.mem_erase.mp hl).1, Finset.mem_univ _⟩
  calc
    ∑ l ∈ Finset.univ.erase k, (π ∘ f) l * |(A.submatrix f f) k l|
        = ∑ j ∈ (Finset.univ.erase k).map emb, π j * |A (f k) j| := by
          rw [Finset.sum_map]; rfl
    _ ≤ ∑ j ∈ Finset.univ.erase (f k), π j * |A (f k) j| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
          mul_nonneg (hπ j).le (abs_nonneg _)
    _ < -π (f k) * A (f k) (f k) := hdom (f k)

/-- **H-matrix characterization**: `A` is row negative diagonally quasidominant if and only if
every diagonal entry of `A` is strictly negative and `-A` is an H-matrix. -/
theorem isRowNegDiagQuasidominant_iff_diag_neg_and_neg_isHMatrix {A : Matrix ι ι ℝ} :
    A.IsRowNegDiagQuasidominant ↔ (∀ i, A i i < 0) ∧ (-A).IsHMatrix := by
  rw [isHMatrix_iff_exists_pos_generalizedRowDiagDom]
  constructor
  · intro hA
    have hdiag : ∀ i, A i i < 0 := hA.diag_neg
    obtain ⟨π, hπ, hdom⟩ := isRowNegDiagQuasidominant_iff.mp hA
    refine ⟨hdiag, π, hπ, fun i ↦ ?_⟩
    have hii : ‖(-A) i i‖ * π i = -π i * A i i := by
      rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, abs_of_neg (hdiag i)]; ring
    rw [hii]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_lt (hdom i)
    rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, mul_comm]
  · rintro ⟨hdiag, π, hπ, hdom⟩
    refine isRowNegDiagQuasidominant_iff.mpr ⟨π, hπ, fun i ↦ ?_⟩
    have hii : ‖(-A) i i‖ * π i = -π i * A i i := by
      rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, abs_of_neg (hdiag i)]; ring
    have hi := hdom i
    rw [hii] at hi
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_lt hi
    rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, mul_comm]

/-- **Moylan's theorem (1977)**: every row negative diagonally quasidominant real matrix is
Volterra–Lyapunov stable. -/
theorem IsRowNegDiagQuasidominant.isVolterraLyapunovStable {A : Matrix ι ι ℝ}
    (hA : A.IsRowNegDiagQuasidominant) : A.IsVolterraLyapunovStable := by
  obtain ⟨π, hπ, hdomπ⟩ := isRowNegDiagQuasidominant_iff.mp hA
  obtain ⟨hdiag, hH⟩ := isRowNegDiagQuasidominant_iff_diag_neg_and_neg_isHMatrix.mp hA
  obtain ⟨u, hu, huH⟩ := (isHMatrix_iff_exists_pos_vecMul_comparisonMatrix_pos (-A)).mp hH
  have hcol : ∀ j : ι, ∑ i ∈ Finset.univ.erase j, u i * |A i j| < -u j * A j j := fun j ↦ by
    have hpos := huH j
    rw [vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ u i * (-A).comparisonMatrix i j) (Finset.mem_univ j),
      comparisonMatrix_apply_self] at hpos
    have hdiag_j : u j * ‖(-A) j j‖ = -u j * A j j := by
      rw [Matrix.neg_apply, Real.norm_eq_abs, abs_neg, abs_of_neg (hdiag j)]; ring
    have hoff : ∑ i ∈ Finset.univ.erase j, u i * (-A).comparisonMatrix i j =
        -∑ i ∈ Finset.univ.erase j, u i * |A i j| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [comparisonMatrix_apply_ne (-A) (Finset.mem_erase.mp hi).1, Matrix.neg_apply,
        Real.norm_eq_abs, abs_neg, mul_neg]
    rw [hdiag_j, hoff] at hpos
    linarith
  let B : Matrix ι ι ℝ := diagonal u * (-A) * diagonal π
  let S : Matrix ι ι ℝ := B + Bᵀ
  have hS_herm : S.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm]
    dsimp only [S]
    rw [transpose_add, transpose_transpose, add_comm]
  have hS_apply : ∀ i j : ι, S i j = -(u i * A i j * π j + u j * A j i * π i) := fun i j ↦ by
    simp only [S, B, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.neg_apply, mul_diagonal, diagonal_mul]
    ring
  have hS_diag : ∀ i : ι, 0 < S i i := fun i ↦ by
    rw [hS_apply]
    have hprod : 0 < u i * π i * (-A i i) := mul_pos (mul_pos (hu i) (hπ i)) (neg_pos.mpr (hdiag i))
    linarith
  have hS_dom : S.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    rw [offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos (hS_diag i)]
    have htri : ∑ j ∈ Finset.univ.erase i, ‖S i j‖ ≤
        u i * ∑ j ∈ Finset.univ.erase i, π j * |A i j| +
          π i * ∑ j ∈ Finset.univ.erase i, u j * |A j i| := by
      calc
        ∑ j ∈ Finset.univ.erase i, ‖S i j‖
            = ∑ j ∈ Finset.univ.erase i, |u i * A i j * π j + u j * A j i * π i| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hS_apply, Real.norm_eq_abs, abs_neg]
        _ ≤ ∑ j ∈ Finset.univ.erase i, (u i * (π j * |A i j|) + π i * (u j * |A j i|)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_pos (hu i), abs_of_pos (hπ j),
                abs_mul, abs_mul, abs_of_pos (hu j), abs_of_pos (hπ i)]
              ring
        _ = u i * ∑ j ∈ Finset.univ.erase i, π j * |A i j| +
              π i * ∑ j ∈ Finset.univ.erase i, u j * |A j i| := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hlt1 : u i * ∑ j ∈ Finset.univ.erase i, π j * |A i j| < u i * (-π i * A i i) :=
      mul_lt_mul_of_pos_left (hdomπ i) (hu i)
    have hlt2 : π i * ∑ j ∈ Finset.univ.erase i, u j * |A j i| < π i * (-u i * A i i) :=
      mul_lt_mul_of_pos_left (hcol i) (hπ i)
    have hSii_eq : S i i = u i * (-π i * A i i) + π i * (-u i * A i i) := by
      rw [hS_apply]; ring
    linarith
  have hS_posDef : S.PosDef :=
    hS_herm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ (hS_diag i).le) hS_dom
  let h : ι → ℝ := fun i ↦ u i / π i
  have hh : ∀ i, 0 < h i := fun i ↦ div_pos (hu i) (hπ i)
  have hpi_ne : ∀ i, (π i)⁻¹ ≠ 0 := fun i ↦ (inv_pos.mpr (hπ i)).ne'
  refine isVolterraLyapunovStable_iff.mpr ⟨h, hh, ?_⟩
  have hcong :
      -(diagonal h * A + Aᵀ * diagonal h) =
        star (diagonal fun i ↦ (π i)⁻¹) * S * diagonal fun i ↦ (π i)⁻¹ := by
    have hstar : star (diagonal fun i ↦ (π i)⁻¹) = diagonal fun i ↦ (π i)⁻¹ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    rw [hstar]
    ext i j
    simp only [S, B, Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_neg,
      Matrix.neg_mul, diagonal_mul, mul_diagonal, h]
    field_simp [(hπ i).ne', (hπ j).ne']
    ring
  rw [hcong]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
    (isUnit_diagonal_of_ne_zero hpi_ne)).mpr hS_posDef

/-- Every strictly row diagonally dominant real matrix with strictly negative diagonal entries is
Volterra–Lyapunov stable. -/
theorem isVolterraLyapunovStable_of_isStrictlyRowDiagDominant_of_diag_neg {A : Matrix ι ι ℝ}
    (hdom : A.IsStrictlyRowDiagDominant) (hdiag : ∀ i, A i i < 0) :
    A.IsVolterraLyapunovStable := by
  refine IsRowNegDiagQuasidominant.isVolterraLyapunovStable ?_
  refine isRowNegDiagQuasidominant_iff.mpr ⟨fun _ ↦ (1 : ℝ), fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  have hi := (isStrictlyRowDiagDominant_iff.mp hdom) i
  rw [offDiagRowSum_def, Real.norm_eq_abs, abs_of_neg (hdiag i)] at hi
  simp_rw [Real.norm_eq_abs] at hi
  simpa only [one_mul, neg_mul] using hi

end QuasidominantAndMoylan

/-! ### 5. Cooperative / Metzler Equivalence (Cross's Theorem) -/

section MetzlerEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Metzler matrix `A : Matrix ι ι ℝ`, `-A` is a nonsingular M-matrix if and only if `A` is
Hurwitz stable. -/
theorem isNonsingularMMatrix_neg_iff_isHurwitzStable_of_isMetzler {A : Matrix ι ι ℝ}
    (hM : A.IsMetzler) : (-A).IsNonsingularMMatrix ↔ A.IsHurwitzStable := by
  constructor
  · intro hMM
    obtain ⟨h, hh, hP⟩ := hMM.exists_pos_diag_posDef_add_transpose
    have hVL : A.IsVolterraLyapunovStable := by
      refine isVolterraLyapunovStable_iff.mpr ⟨h, hh, ?_⟩
      rwa [show -(diagonal h * A + Aᵀ * diagonal h) = diagonal h * (-A) + (-A)ᵀ * diagonal h by
        rw [Matrix.mul_neg, transpose_neg, neg_mul, neg_add]]
    exact hVL.isHurwitzStable
  · intro hH
    obtain ⟨α₀, hα₀, hN₀⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hM
    let α : ℝ := α₀ + 1
    have hα_pos : 0 < α := by linarith
    let N : Matrix ι ι ℝ := A + α • (1 : Matrix ι ι ℝ)
    have hN : N.IsEntrywiseNonneg := by
      have hsplit : N = (A + α₀ • (1 : Matrix ι ι ℝ)) + (1 : Matrix ι ι ℝ) := by
        dsimp only [N, α]
        rw [add_smul, one_smul, add_assoc]
      rw [hsplit]
      exact hN₀.add isEntrywiseNonneg_one
    have hNegEq : -A = α • (1 : Matrix ι ι ℝ) - N := by
      dsimp only [N]
      abel
    have hρ_lt : perronRoot N < α := by
      rcases isEmpty_or_nonempty ι with _ | _
      · rwa [perronRoot_eq_zero_of_isEmpty]
      · obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
          exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
        have hρ_eq : perronRoot N = r := by
          rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
        have hAv : A *ᵥ v = (r - α) • v := by
          have hAN : A = N - α • (1 : Matrix ι ι ℝ) := by dsimp only [N]; abel
          rw [hAN, sub_mulVec, smul_mulVec, one_mulVec, hNv, sub_smul]
        let w : ι → ℂ := fun i ↦ (v i : ℂ)
        have hw_ne : w ≠ 0 := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
          exact Function.ne_iff.mpr ⟨i₀, by simpa [w] using hi₀⟩
        have hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = ((r - α : ℝ) : ℂ) • w := by
          ext i
          simpa [w, mulVec, dotProduct, Complex.coe_algebraMap] using
            congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hAv i)
        have hre := (isHurwitzStable_iff_forall_eigenvector A).mp hH ((r - α : ℝ) : ℂ) w hw_ne hAw
        rw [Complex.ofReal_re] at hre
        linarith
    exact isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN, hρ_lt, hNegEq⟩

/-- **Cross's theorem (1978)**: for any Metzler matrix `A : Matrix ι ι ℝ`, Volterra–Lyapunov
stability, D-stability, and Hurwitz stability are equivalent. -/
theorem isVolterraLyapunovStable_tfae_of_isMetzler {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    List.TFAE [A.IsVolterraLyapunovStable, A.IsDStable, A.IsHurwitzStable] := by
  tfae_have 1 → 2 := IsVolterraLyapunovStable.isDStable
  tfae_have 2 → 3 := IsDStable.isHurwitzStable
  tfae_have 3 → 1 := fun hH ↦ by
    have hMM : (-A).IsNonsingularMMatrix :=
      (isNonsingularMMatrix_neg_iff_isHurwitzStable_of_isMetzler hA).mpr hH
    obtain ⟨h, hh, hP⟩ := hMM.exists_pos_diag_posDef_add_transpose
    refine isVolterraLyapunovStable_iff.mpr ⟨h, hh, ?_⟩
    rwa [show -(diagonal h * A + Aᵀ * diagonal h) = diagonal h * (-A) + (-A)ᵀ * diagonal h by
      rw [Matrix.mul_neg, transpose_neg, neg_mul, neg_add]]
  tfae_finish

/-- For a Metzler matrix `A : Matrix ι ι ℝ`, `A` is Volterra–Lyapunov stable if and only if `A` is
Hurwitz stable. -/
theorem isVolterraLyapunovStable_iff_isHurwitzStable_of_isMetzler {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) : A.IsVolterraLyapunovStable ↔ A.IsHurwitzStable :=
  (isVolterraLyapunovStable_tfae_of_isMetzler hA).out 1 3

/-- For a Metzler matrix `A : Matrix ι ι ℝ`, `A` is Volterra–Lyapunov stable if and only if `A` is
D-stable. -/
theorem isVolterraLyapunovStable_iff_isDStable_of_isMetzler {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) : A.IsVolterraLyapunovStable ↔ A.IsDStable :=
  (isVolterraLyapunovStable_tfae_of_isMetzler hA).out 1 2

end MetzlerEquivalence

/-! ### 6. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

private lemma principalMinor_pair {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℝ) {a b : ι}
    (hab : a ≠ b) : M.principalMinor {a, b} = M a a * M b b - M a b * M b a := by
  let s : Finset ι := {a, b}
  let e : Fin 2 ≃ s :=
    { toFun := fun i ↦ if i = 0 then ⟨a, by simp [s]⟩ else ⟨b, by simp [s]⟩
      invFun := fun x ↦ if x.val = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · rcases Finset.mem_singleton.mp hx' with rfl; simp [hab.symm] }
  rw [principalMinor_def, ← det_submatrix_equiv_self e, det_fin_two]
  simp [e]

/-- **Hurwitz stable but not D-stable**: `[[-2, -3], [1, 1]]` is Hurwitz stable, yet scaling by
`diagonal ![1, 3]` produces positive trace `1` and fails Hurwitz stability. -/
theorem exists_isHurwitzStable_not_isDStable_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsHurwitzStable ∧ ¬ A.IsDStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -2 | 0, 1 => -3 | 1, 0 => 1 | 1, 1 => 1
  have hH : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [A]
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hnotD : ¬ A.IsDStable := fun hD ↦ by
    have hM := (isHurwitzStable_fin_two_iff (diagonal d * A)).mp (hD d hd)
    rw [Matrix.trace_fin_two] at hM
    norm_num [diagonal_mul, A, d] at hM
  exact ⟨A, hH, hnotD⟩

/-- **Johnson's D-stable non-Volterra–Lyapunov matrix**: `[[-1, 0, 50], [-1, -1, 0], [-1, -1, -1]]`
is D-stable by the cubic Routh–Hurwitz criterion, yet fails Volterra–Lyapunov stability by the
three `2 × 2` principal minors `{0, 1}`, `{1, 2}`, and `{0, 2}`. -/
theorem exists_isDStable_not_isVolterraLyapunovStable_threeByThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsDStable ∧ ¬ A.IsVolterraLyapunovStable := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => 50
      | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => 0
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => -1
  have hD : A.IsDStable := by
    intro d hd
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal d * A
    let a₁ : ℝ := d 0 + d 1 + d 2
    let a₂ : ℝ := d 0 * d 1 + 51 * d 0 * d 2 + d 1 * d 2
    let a₃ : ℝ := d 0 * d 1 * d 2
    have htr : -M.trace = a₁ := by
      rw [Matrix.trace_fin_three]; simp only [M, diagonal_mul, A, of_apply, a₁]; ring
    have hm2 : M.principalMinorSum 2 = a₂ := by
      rw [principalMinorSum_two_fin_three]; simp only [M, diagonal_mul, A, of_apply, a₂]; ring
    have hdet : -M.det = a₃ := by
      rw [Matrix.det_fin_three]; simp only [M, diagonal_mul, A, of_apply, a₃]; ring
    have hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ := by
      rw [charpoly_fin_three, ← htr, ← hm2, ← hdet, map_neg, map_neg]; ring
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
    have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
    have ha₃ : 0 < a₃ := by dsimp [a₃]; positivity
    have hrouth : a₃ < a₁ * a₂ := by
      have hdiff : a₁ * a₂ - a₃ =
          d 0 ^ 2 * d 1 + 51 * d 0 ^ 2 * d 2 + d 0 * d 1 ^ 2 + 52 * d 0 * d 1 * d 2 +
            51 * d 0 * d 2 ^ 2 + d 1 ^ 2 * d 2 + d 1 * d 2 ^ 2 := by
        dsimp [a₁, a₂, a₃]; ring
      linarith [show 0 < a₁ * a₂ - a₃ by rw [hdiff]; positivity]
    exact isHurwitzStable_fin_three_of_routhHurwitz hchar ha₁ ha₂ ha₃ hrouth
  have hnotVL : ¬ A.IsVolterraLyapunovStable := by
    intro hVL
    obtain ⟨h, hh, hP⟩ := isVolterraLyapunovStable_iff.mp hVL
    let P : Matrix (Fin 3) (Fin 3) ℝ := -(diagonal h * A + Aᵀ * diagonal h)
    have hPP : P.IsPMatrix := isPMatrix_of_posDef hP
    have hm01 := hPP.principalMinor_pos (Finset.insert_nonempty (0 : Fin 3) {1})
    have hm12 := hPP.principalMinor_pos (Finset.insert_nonempty (1 : Fin 3) {2})
    have hm02 := hPP.principalMinor_pos (Finset.insert_nonempty (0 : Fin 3) {2})
    rw [principalMinor_pair P (by decide : (0 : Fin 3) ≠ 1)] at hm01
    rw [principalMinor_pair P (by decide : (1 : Fin 3) ≠ 2)] at hm12
    rw [principalMinor_pair P (by decide : (0 : Fin 3) ≠ 2)] at hm02
    have hP00 : P 0 0 = 2 * h 0 := by simp [P, diagonal_mul, mul_diagonal, A]; ring
    have hP11 : P 1 1 = 2 * h 1 := by simp [P, diagonal_mul, mul_diagonal, A]; ring
    have hP22 : P 2 2 = 2 * h 2 := by simp [P, diagonal_mul, mul_diagonal, A]; ring
    have hP01 : P 0 1 = h 1 := by simp [P, diagonal_mul, mul_diagonal, A]
    have hP10 : P 1 0 = h 1 := by simp [P, diagonal_mul, mul_diagonal, A]
    have hP12 : P 1 2 = h 2 := by simp [P, diagonal_mul, mul_diagonal, A]
    have hP21 : P 2 1 = h 2 := by simp [P, diagonal_mul, mul_diagonal, A]
    have hP02 : P 0 2 = h 2 - 50 * h 0 := by simp [P, diagonal_mul, mul_diagonal, A]; ring
    have hP20 : P 2 0 = h 2 - 50 * h 0 := by
      simp [P, diagonal_mul, mul_diagonal, A, Function.swap]; ring
    rw [hP00, hP11, hP01, hP10] at hm01
    rw [hP11, hP22, hP12, hP21] at hm12
    rw [hP00, hP22, hP02, hP20] at hm02
    have h1_lt : h 1 < 4 * h 0 := by nlinarith [hh 1]
    have h2_lt : h 2 < 4 * h 1 := by nlinarith [hh 2]
    nlinarith [hh 0, hh 2, sq_nonneg (h 2)]
  exact ⟨A, hD, hnotVL⟩

/-- **Volterra–Lyapunov stable but not row negative diagonally quasidominant**:
`[[-1, 2], [-1, -1]]` satisfies `-(diagonal h * A + Aᵀ * diagonal h) = diagonal ![2, 4]` for
`h = (1, 2)`, yet fails `IsRowNegDiagQuasidominant`. -/
theorem exists_isVolterraLyapunovStable_not_isRowNegDiagQuasidominant_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsVolterraLyapunovStable ∧ ¬ A.IsRowNegDiagQuasidominant := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => -1
  let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hh : ∀ i : Fin 2, 0 < h i := fun i ↦ by fin_cases i <;> norm_num [h]
  have hP : (-(diagonal h * A + Aᵀ * diagonal h)).PosDef := by
    have heq : -(diagonal h * A + Aᵀ * diagonal h) =
        diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 4 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal_mul, mul_diagonal, A, h]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hVL : A.IsVolterraLyapunovStable := isVolterraLyapunovStable_iff.mpr ⟨h, hh, hP⟩
  have hnotQ : ¬ A.IsRowNegDiagQuasidominant := by
    intro hQ
    obtain ⟨π, hπ, hdom⟩ := isRowNegDiagQuasidominant_iff.mp hQ
    have h0 := hdom 0
    have h1 := hdom 1
    rw [show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton] at h0
    rw [show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton] at h1
    norm_num [A] at h0 h1
    linarith [hπ 0, hπ 1]
  exact ⟨A, hVL, hnotQ⟩

/-- **Non-symmetric cooperative witness**: `[[-2, 3], [1, -2]]` is Metzler, non-symmetric, Hurwitz
stable, D-stable, and Volterra–Lyapunov stable. -/
theorem exists_isMetzler_isVolterraLyapunovStable_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ ¬ A.IsSymm ∧ A.IsVolterraLyapunovStable ∧ A.IsDStable ∧
        A.IsHurwitzStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -2 | 0, 1 => 3 | 1, 0 => 1 | 1, 1 => -2
  have hM : A.IsMetzler := by
    rw [isMetzler_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hns : ¬ A.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [A] at h01
  have hH : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [A]
  have hVL : A.IsVolterraLyapunovStable :=
    (isVolterraLyapunovStable_iff_isHurwitzStable_of_isMetzler hM).mpr hH
  have hD : A.IsDStable :=
    (isVolterraLyapunovStable_iff_isDStable_of_isMetzler hM).mp hVL
  exact ⟨A, hM, hns, hVL, hD, hH⟩

end Witnesses

end Matrix
