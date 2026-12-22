/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D

import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete Maximum Principle, Green Identities, and Resolvent Bounds on the 2D Periodic Torus

This module develops mesh-scaled discrete calculus, discrete Green and weighted Dirichlet energy
identities, and sharp $\ell^\infty$ discrete maximum principles and resolvent contraction estimates
for the five-point periodic discrete Laplacian on `ZMod M × ZMod M` (`[NeZero M]`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Mesh-scaled 2D periodic Laplacian and discrete inner products / seminorms**:
   `Matrix.periodicLaplacian2DMatrix M h = (-1 / h ^ 2) • periodicLaplacian2D M` (the standard
   second-order finite-difference approximation to $\Delta = \partial_x^2 + \partial_y^2$),
   together with the quadrature-weighted inner product
   `Matrix.periodicInner M h u v = h ^ 2 * (u ⬝ᵥ v)`,
   squared norm `Matrix.periodicNormSq M h u = periodicInner M h u u`, and discrete $H^1$ seminorm
   squared `Matrix.periodicGradNormSq M h u`.
2. **Discrete Green's identity and weighted Dirichlet energy identity**:
   for `h ≠ 0`,
   `-periodicInner M h (Δ_h *ᵥ u) v = (D_x *ᵥ u) ⬝ᵥ (D_x *ᵥ v) + (D_y *ᵥ u) ⬝ᵥ (D_y *ᵥ v)`,
   its self-pairing `-periodicInner M h (Δ_h *ᵥ u) u = periodicGradNormSq M h u`, and the exact
   $\sigma$-weighted midpoint identity for
   `-periodicInner M h (Δ_h *ᵥ ((1 - σ) • u + σ • v)) (u - v)`.
3. **Implicit resolvent invertibility and $\ell^\infty$ discrete maximum principle**:
   for `0 < λ`, `0 ≤ c`, and `h ≠ 0`, the shifted operator `λ • 1 - c • Δ_h` is symmetric
   positive definite and invertible, satisfies `λ * |u p| ≤ sup_q |((λ • 1 - c • Δ_h) *ᵥ u) q|`
   for all `0 ≤ λ`, and satisfies the sharp resolvent contraction bound
   `|(A⁻¹ *ᵥ g) p| ≤ (1 / λ) * sup_q |g q|`.
4. **Explicit CFL positivity preservation and $\ell^\infty$ bound**:
   for `0 ≤ η`, `h ≠ 0`, and `4 * η / h ^ 2 ≤ μ`, the explicit operator `μ • 1 + η • Δ_h`
   preserves nonnegativity and satisfies `|((μ • 1 + η • Δ_h) *ᵥ v) p| ≤ μ * sup_q |v q|`.
5. **Non-vacuity and sharpness witnesses** on `ZMod 2 × ZMod 2`:
   concrete resolvent contraction on oscillatory modes, and sharp breakdown of both positivity
   preservation and the $\ell^\infty$ bound whenever `4 * η / h ^ 2 > μ`.

## Main definitions

* `Matrix.periodicLaplacian2DMatrix`: mesh-scaled five-point periodic Laplacian on
  `ZMod M × ZMod M` (`(-1 / h ^ 2) • periodicLaplacian2D M`).
* `Matrix.periodicInner`: quadrature-weighted discrete `L²` inner product `h ^ 2 * (u ⬝ᵥ v)`.
* `Matrix.periodicNormSq`: quadrature-weighted discrete `L²` squared norm.
* `Matrix.periodicGradNormSq`: discrete `H¹` seminorm squared (Dirichlet energy).

## Main results

* `Matrix.periodicLaplacian2DMatrix_def`, `Matrix.periodicLaplacian2DMatrix_apply`,
  `Matrix.periodicLaplacian2DMatrix_mulVec`, `Matrix.periodicInner_def`,
  `Matrix.periodicInner_comm`, `Matrix.periodicNormSq_def`, `Matrix.periodicNormSq_nonneg`,
  `Matrix.periodicGradNormSq_def`, `Matrix.periodicGradNormSq_nonneg`: basic stencil, symmetry,
  and nonnegativity properties.
* `Matrix.neg_periodicInner_periodicLaplacian2DMatrix`,
  `Matrix.neg_periodicInner_periodicLaplacian2DMatrix_self`,
  `Matrix.neg_periodicInner_periodicLaplacian2DMatrix_weighted`: discrete Green's first identity,
  Dirichlet energy identity, and $\sigma$-weighted midpoint identity.
* `Matrix.posDef_scalar_sub_smul_periodicLaplacian2DMatrix`,
  `Matrix.isUnit_scalar_sub_smul_periodicLaplacian2DMatrix`,
  `Matrix.mul_abs_le_sup_norm_scalar_sub_smul_periodicLaplacian2DMatrix`,
  `Matrix.abs_inv_mulVec_scalar_sub_smul_periodicLaplacian2DMatrix_le`: implicit positive
  definiteness, invertibility, discrete maximum principle, and $\ell^\infty$ resolvent contraction.
* `Matrix.scalar_add_smul_periodicLaplacian2DMatrix_mulVec_nonneg`,
  `Matrix.abs_scalar_add_smul_periodicLaplacian2DMatrix_mulVec_le`: explicit CFL positivity
  preservation and $\ell^\infty$ contractivity.
* `Matrix.resolvent_contraction_witness_two`,
  `Matrix.cfl_positivity_and_sup_norm_failure_witness_two`: non-vacuity and sharpness witnesses on
  `ZMod 2 × ZMod 2`.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
* K. W. Morton and D. F. Mayers, *Numerical Solution of Partial Differential Equations*,
  Cambridge University Press, 2005, `doi:10.1017/cbo9780511812248`.
* P. G. Ciarlet, *Discrete maximum principle for finite-difference operators*, Aequationes
  Mathematicae **4** (1970), 338–352, `doi:10.1007/bf01844166`.
* I. Faragó and R. Horváth, *Discrete Maximum Principle and Adequate Discretizations of Linear
  Parabolic Problems*, SIAM J. Sci. Comput. **28** (2006), 2313–2336, `doi:10.1137/050627241`.
* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).

## Tags

finite difference, discrete Laplacian, discrete maximum principle, resolvent, CFL condition,
periodic torus
-/

public section

open scoped BigOperators

namespace Matrix

/-! ### 1. Mesh-Scaled 2D Periodic Laplacian and Discrete Inner Products -/

section ScaledLaplacianAndNorms

/-- The mesh-scaled 2D periodic discrete Laplacian matrix on `ZMod M × ZMod M` with grid spacing
`h`, defined as `(-1 / h ^ 2) • periodicLaplacian2D M`. -/
@[expose] noncomputable def periodicLaplacian2DMatrix (M : ℕ) [NeZero M] (h : ℝ) :
    Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (-1 / h ^ 2) • periodicLaplacian2D M

/-- Definitional expansion of `Matrix.periodicLaplacian2DMatrix`. -/
theorem periodicLaplacian2DMatrix_def (M : ℕ) [NeZero M] (h : ℝ) :
    periodicLaplacian2DMatrix M h = (-1 / h ^ 2) • periodicLaplacian2D M := by rfl

/-- Entrywise formula for `Matrix.periodicLaplacian2DMatrix`. -/
@[simp, grind =]
theorem periodicLaplacian2DMatrix_apply (M : ℕ) [NeZero M] (h : ℝ)
    (p q : ZMod M × ZMod M) :
    periodicLaplacian2DMatrix M h p q = (-1 / h ^ 2) * periodicLaplacian2D M p q := by
  rw [periodicLaplacian2DMatrix_def, Matrix.smul_apply, smul_eq_mul]

/-- Five-point stencil action of `Matrix.periodicLaplacian2DMatrix M h`:
`(periodicLaplacian2DMatrix M h *ᵥ u) (i, j) =
  (u (i + 1, j) + u (i - 1, j) + u (i, j + 1) + u (i, j - 1) - 4 * u (i, j)) / h ^ 2`. -/
@[simp]
theorem periodicLaplacian2DMatrix_mulVec (M : ℕ) [NeZero M] (h : ℝ)
    (u : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    (periodicLaplacian2DMatrix M h *ᵥ u) (i, j) =
      (u (i + 1, j) + u (i - 1, j) + u (i, j + 1) + u (i, j - 1) - 4 * u (i, j)) / h ^ 2 := by
  rw [periodicLaplacian2DMatrix_def, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    periodicLaplacian2D_mulVec]
  ring

/-- Quadrature-weighted discrete `L²` inner product on `ZMod M × ZMod M` with spacing `h`:
`periodicInner M h u v = h ^ 2 * (u ⬝ᵥ v)`. -/
@[expose] def periodicInner (M : ℕ) [NeZero M] (h : ℝ) (u v : ZMod M × ZMod M → ℝ) : ℝ :=
  h ^ 2 * (u ⬝ᵥ v)

/-- Definitional expansion of `Matrix.periodicInner`. -/
@[simp]
theorem periodicInner_def (M : ℕ) [NeZero M] (h : ℝ) (u v : ZMod M × ZMod M → ℝ) :
    periodicInner M h u v = h ^ 2 * (u ⬝ᵥ v) := by rfl

/-- Symmetry of `Matrix.periodicInner`. -/
theorem periodicInner_comm (M : ℕ) [NeZero M] (h : ℝ) (u v : ZMod M × ZMod M → ℝ) :
    periodicInner M h u v = periodicInner M h v u := by
  rw [periodicInner_def, periodicInner_def, dotProduct_comm]

/-- Quadrature-weighted discrete `L²` squared norm on `ZMod M × ZMod M` with spacing `h`:
`periodicNormSq M h u = periodicInner M h u u`. -/
@[expose] def periodicNormSq (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) : ℝ :=
  periodicInner M h u u

/-- Definitional expansion of `Matrix.periodicNormSq`. -/
@[simp]
theorem periodicNormSq_def (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) :
    periodicNormSq M h u = periodicInner M h u u := by rfl

/-- Nonnegativity of `Matrix.periodicNormSq`. -/
theorem periodicNormSq_nonneg (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) :
    0 ≤ periodicNormSq M h u := by
  rw [periodicNormSq_def, periodicInner_def]
  exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Discrete `H¹` seminorm squared (Dirichlet energy) on `ZMod M × ZMod M`:
`periodicGradNormSq M h u = ∑ p, ((periodicDiffX M *ᵥ u) p ^ 2 + (periodicDiffY M *ᵥ u) p ^ 2)`,
where the `h ^ 2` quadrature weight cancels the `1 / h ^ 2` gradient scaling. -/
@[expose] def periodicGradNormSq (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) : ℝ :=
  let _ := h
  ∑ p : ZMod M × ZMod M, ((periodicDiffX M *ᵥ u) p ^ 2 + (periodicDiffY M *ᵥ u) p ^ 2)

/-- Definitional expansion of `Matrix.periodicGradNormSq`. -/
@[simp]
theorem periodicGradNormSq_def (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) :
    periodicGradNormSq M h u =
      ∑ p : ZMod M × ZMod M, ((periodicDiffX M *ᵥ u) p ^ 2 + (periodicDiffY M *ᵥ u) p ^ 2) := by
  rfl

/-- Nonnegativity of `Matrix.periodicGradNormSq`. -/
theorem periodicGradNormSq_nonneg (M : ℕ) [NeZero M] (h : ℝ) (u : ZMod M × ZMod M → ℝ) :
    0 ≤ periodicGradNormSq M h u := by
  rw [periodicGradNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

end ScaledLaplacianAndNorms

/-! ### 2. Discrete Green's Identity and Weighted Dirichlet Energy Identity -/

section GreenAndEnergyIdentities

private lemma dotProduct_periodicLaplacian2D_mulVec_eq (M : ℕ) [NeZero M]
    (u v : ZMod M × ZMod M → ℝ) :
    u ⬝ᵥ (periodicLaplacian2D M *ᵥ v) =
      (periodicDiffX M *ᵥ u) ⬝ᵥ (periodicDiffX M *ᵥ v) +
        (periodicDiffY M *ᵥ u) ⬝ᵥ (periodicDiffY M *ᵥ v) := by
  have hsym : u ⬝ᵥ (periodicLaplacian2D M *ᵥ v) = v ⬝ᵥ (periodicLaplacian2D M *ᵥ u) :=
    (isSymm_periodicLaplacian2D M).dotProduct_mulVec_comm
  have hdiag : ∀ w : ZMod M × ZMod M → ℝ,
      w ⬝ᵥ (periodicLaplacian2D M *ᵥ w) =
        (periodicDiffX M *ᵥ w) ⬝ᵥ (periodicDiffX M *ᵥ w) +
          (periodicDiffY M *ᵥ w) ⬝ᵥ (periodicDiffY M *ᵥ w) := fun w ↦ by
    rw [dotProduct_periodicLaplacian2D_mulVec, Finset.sum_add_distrib]
    simp only [dotProduct, sq]
  have hL_pol :
      (u + v) ⬝ᵥ (periodicLaplacian2D M *ᵥ (u + v)) -
        (u - v) ⬝ᵥ (periodicLaplacian2D M *ᵥ (u - v)) =
        4 * (u ⬝ᵥ (periodicLaplacian2D M *ᵥ v)) := by
    simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
      sub_dotProduct, hsym]
    ring
  have hG_pol :
      ((periodicDiffX M *ᵥ (u + v)) ⬝ᵥ (periodicDiffX M *ᵥ (u + v)) +
          (periodicDiffY M *ᵥ (u + v)) ⬝ᵥ (periodicDiffY M *ᵥ (u + v))) -
        ((periodicDiffX M *ᵥ (u - v)) ⬝ᵥ (periodicDiffX M *ᵥ (u - v)) +
          (periodicDiffY M *ᵥ (u - v)) ⬝ᵥ (periodicDiffY M *ᵥ (u - v))) =
        4 * ((periodicDiffX M *ᵥ u) ⬝ᵥ (periodicDiffX M *ᵥ v) +
          (periodicDiffY M *ᵥ u) ⬝ᵥ (periodicDiffY M *ᵥ v)) := by
    simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
      sub_dotProduct, dotProduct_comm (periodicDiffX M *ᵥ v) (periodicDiffX M *ᵥ u),
      dotProduct_comm (periodicDiffY M *ᵥ v) (periodicDiffY M *ᵥ u)]
    ring
  have h1 := hdiag (u + v)
  have h2 := hdiag (u - v)
  linarith

/-- Discrete Green's first identity on `ZMod M × ZMod M`: for `h ≠ 0`,
`-periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ u) v =
  (periodicDiffX M *ᵥ u) ⬝ᵥ (periodicDiffX M *ᵥ v) +
    (periodicDiffY M *ᵥ u) ⬝ᵥ (periodicDiffY M *ᵥ v)`. -/
theorem neg_periodicInner_periodicLaplacian2DMatrix (M : ℕ) [NeZero M] {h : ℝ} (hh : h ≠ 0)
    (u v : ZMod M × ZMod M → ℝ) :
    -periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ u) v =
      (periodicDiffX M *ᵥ u) ⬝ᵥ (periodicDiffX M *ᵥ v) +
        (periodicDiffY M *ᵥ u) ⬝ᵥ (periodicDiffY M *ᵥ v) := by
  rw [periodicInner_def, periodicLaplacian2DMatrix_def, smul_mulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (periodicLaplacian2D M *ᵥ u) v, dotProduct_periodicLaplacian2D_mulVec_eq,
    dotProduct_comm (periodicDiffX M *ᵥ v) (periodicDiffX M *ᵥ u),
    dotProduct_comm (periodicDiffY M *ᵥ v) (periodicDiffY M *ᵥ u)]
  field_simp [hh]

/-- Discrete Dirichlet energy identity in the scaled inner product: for `h ≠ 0`,
`-periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ u) u = periodicGradNormSq M h u`. -/
theorem neg_periodicInner_periodicLaplacian2DMatrix_self (M : ℕ) [NeZero M] {h : ℝ} (hh : h ≠ 0)
    (u : ZMod M × ZMod M → ℝ) :
    -periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ u) u = periodicGradNormSq M h u := by
  rw [neg_periodicInner_periodicLaplacian2DMatrix M hh, periodicGradNormSq_def,
    Finset.sum_add_distrib]
  simp only [dotProduct, sq]

private lemma weighted_diff_dotProduct {α : Type*} [Fintype α]
    (D : Matrix α α ℝ) (σ : ℝ) (u v : α → ℝ) :
    (D *ᵥ ((1 - σ) • u + σ • v)) ⬝ᵥ (D *ᵥ (u - v)) =
      (1 / 2) * ((D *ᵥ u) ⬝ᵥ (D *ᵥ u)) - (1 / 2) * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) +
        ((1 - 2 * σ) / 2) * ((D *ᵥ (u - v)) ⬝ᵥ (D *ᵥ (u - v))) := by
  simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, smul_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_eq_mul, dotProduct_comm (D *ᵥ v) (D *ᵥ u)]
  ring

/-- Weighted discrete Dirichlet energy identity for `θ`/`σ`-time-stepping schemes:
for all `σ : ℝ` and `h ≠ 0`,
`-periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ ((1 - σ) • u + σ • v)) (u - v) =
  (1 / 2) * periodicGradNormSq M h u - (1 / 2) * periodicGradNormSq M h v +
    ((1 - 2 * σ) / 2) * periodicGradNormSq M h (u - v)`. -/
theorem neg_periodicInner_periodicLaplacian2DMatrix_weighted (M : ℕ) [NeZero M] (σ : ℝ)
    {h : ℝ} (hh : h ≠ 0) (u v : ZMod M × ZMod M → ℝ) :
    -periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ ((1 - σ) • u + σ • v)) (u - v) =
      (1 / 2) * periodicGradNormSq M h u - (1 / 2) * periodicGradNormSq M h v +
        ((1 - 2 * σ) / 2) * periodicGradNormSq M h (u - v) := by
  rw [neg_periodicInner_periodicLaplacian2DMatrix M hh,
    weighted_diff_dotProduct (periodicDiffX M) σ u v,
    weighted_diff_dotProduct (periodicDiffY M) σ u v,
    periodicGradNormSq_def, periodicGradNormSq_def, periodicGradNormSq_def,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [dotProduct, sq]
  ring

end GreenAndEnergyIdentities

/-! ### 3. Implicit Resolvent Invertibility and Discrete Maximum Principle -/

section ResolventAndMaxPrinciple

/-- For `0 < lam`, `0 ≤ c`, and `h ≠ 0`, the shifted implicit operator
`lam • 1 - c • periodicLaplacian2DMatrix M h` is symmetric positive definite. -/
theorem posDef_scalar_sub_smul_periodicLaplacian2DMatrix (M : ℕ) [NeZero M] {lam c h : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hh : h ≠ 0) :
    (lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h).PosDef := by
  have heq :
      lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • periodicLaplacian2DMatrix M h =
        lam • ((1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
          (c / (lam * h ^ 2)) • periodicLaplacian2D M) := by
    rw [periodicLaplacian2DMatrix_def, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp [hlam.ne', hh]
  rw [heq]
  have hα : 0 ≤ c / (lam * h ^ 2) := by positivity
  exact (posDef_one_add_smul_periodicLaplacian2D M hα).smul hlam

/-- For `0 < lam`, `0 ≤ c`, and `h ≠ 0`, the shifted implicit operator
`lam • 1 - c • periodicLaplacian2DMatrix M h` is a unit in the matrix ring. -/
theorem isUnit_scalar_sub_smul_periodicLaplacian2DMatrix (M : ℕ) [NeZero M] {lam c h : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hh : h ≠ 0) :
    IsUnit (lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h) :=
  (posDef_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh).isUnit

private lemma mul_max_le_sup_norm_scalar_sub_smul (M : ℕ) [NeZero M] {lam c h : ℝ}
    (hc : 0 ≤ c) (hh : h ≠ 0) (u : ZMod M × ZMod M → ℝ) (p₀ : ZMod M × ZMod M)
    (hmax : ∀ q : ZMod M × ZMod M, u q ≤ u p₀) :
    lam * u p₀ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun q ↦ |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          c • periodicLaplacian2DMatrix M h) *ᵥ u) q|) := by
  rcases p₀ with ⟨i, j⟩
  have hL : (periodicLaplacian2DMatrix M h *ᵥ u) (i, j) ≤ 0 := by
    rw [periodicLaplacian2DMatrix_mulVec]
    have h1 : u (i + 1, j) ≤ u (i, j) := hmax (i + 1, j)
    have h2 : u (i - 1, j) ≤ u (i, j) := hmax (i - 1, j)
    have h3 : u (i, j + 1) ≤ u (i, j) := hmax (i, j + 1)
    have h4 : u (i, j - 1) ≤ u (i, j) := hmax (i, j - 1)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_pos_of_ne_zero hh).le
  have hcL : c * (periodicLaplacian2DMatrix M h *ᵥ u) (i, j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc hL
  have hpt :
      lam * u (i, j) ≤
        |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          c • periodicLaplacian2DMatrix M h) *ᵥ u) (i, j)| := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (by linarith : lam * u (i, j) ≤
      lam * u (i, j) - c * (periodicLaplacian2DMatrix M h *ᵥ u) (i, j)).trans (le_abs_self _)
  exact hpt.trans (Finset.le_sup'
    (fun q ↦ |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h) *ᵥ u) q|) (Finset.mem_univ (i, j)))

/-- **Discrete Maximum Principle ($\ell^\infty$ coercivity)** for `lam • 1 - c • Δ_h`:
for `0 ≤ lam`, `0 ≤ c`, and `h ≠ 0`, every `u` and every grid point `p` satisfy
`lam * |u p| ≤ sup_q |((lam • 1 - c • periodicLaplacian2DMatrix M h) *ᵥ u) q|`. -/
theorem mul_abs_le_sup_norm_scalar_sub_smul_periodicLaplacian2DMatrix (M : ℕ) [NeZero M]
    {lam c h : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hh : h ≠ 0)
    (u : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    lam * |u p| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun q ↦ |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          c • periodicLaplacian2DMatrix M h) *ᵥ u) q|) := by
  obtain ⟨p₀, _, hp₀⟩ :=
    Finset.exists_max_image Finset.univ (fun q ↦ |u q|) Finset.univ_nonempty
  have hle_p₀ : lam * |u p| ≤ lam * |u p₀| :=
    mul_le_mul_of_nonneg_left (hp₀ p (Finset.mem_univ p)) hlam
  refine hle_p₀.trans ?_
  rcases le_total 0 (u p₀) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
    exact mul_max_le_sup_norm_scalar_sub_smul M hc hh u p₀ fun q ↦
      (le_abs_self (u q)).trans ((hp₀ q (Finset.mem_univ q)).trans_eq (abs_of_nonneg hnonneg))
  · have hneg_nonneg : 0 ≤ (-u) p₀ := neg_nonneg.mpr hnonpos
    rw [← abs_neg (u p₀), ← Pi.neg_apply, abs_of_nonneg hneg_nonneg]
    have hbound := mul_max_le_sup_norm_scalar_sub_smul (lam := lam) M hc hh (-u) p₀ fun q ↦ by
      rw [Pi.neg_apply]
      exact (neg_le_abs (u q)).trans
        ((hp₀ q (Finset.mem_univ q)).trans_eq (abs_of_nonpos hnonpos))
    have hcongr :
        (fun q ↦ |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          c • periodicLaplacian2DMatrix M h) *ᵥ (-u)) q|) =
        (fun q ↦ |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          c • periodicLaplacian2DMatrix M h) *ᵥ u) q|) := by
      ext q
      rw [mulVec_neg, Pi.neg_apply, abs_neg]
    rwa [hcongr] at hbound

/-- **$\ell^\infty$ Resolvent Contraction** for `A := lam • 1 - c • periodicLaplacian2DMatrix M h`:
for `0 < lam`, `0 ≤ c`, and `h ≠ 0`, every right-hand side `g` and grid point `p` satisfy
`|(A⁻¹ *ᵥ g) p| ≤ (1 / lam) * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |g q|)`. -/
theorem abs_inv_mulVec_scalar_sub_smul_periodicLaplacian2DMatrix_le (M : ℕ) [NeZero M]
    {lam c h : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (hh : h ≠ 0)
    (g : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    |((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • periodicLaplacian2DMatrix M h)⁻¹ *ᵥ g) p| ≤
      (1 / lam) * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |g q|) := by
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) - c • periodicLaplacian2DMatrix M h
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh)
  have hAAinv : A *ᵥ (A⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]
  have hbound :=
    mul_abs_le_sup_norm_scalar_sub_smul_periodicLaplacian2DMatrix M hlam.le hc hh (A⁻¹ *ᵥ g) p
  change lam * |(A⁻¹ *ᵥ g) p| ≤
    Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |(A *ᵥ (A⁻¹ *ᵥ g)) q|) at hbound
  rw [hAAinv] at hbound
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam]
  exact hbound

end ResolventAndMaxPrinciple

/-! ### 4. Explicit CFL Positivity Preservation and $\ell^\infty$ Bound -/

section ExplicitCFLBound

private lemma scalar_add_smul_periodicLaplacian2DMatrix_mulVec_apply (M : ℕ) [NeZero M]
    {η h μ : ℝ} (hh : h ≠ 0) (v : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    ((μ • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
      η • periodicLaplacian2DMatrix M h) *ᵥ v) (i, j) =
      (μ - 4 * η / h ^ 2) * v (i, j) + (η / h ^ 2) * v (i + 1, j) +
        (η / h ^ 2) * v (i - 1, j) + (η / h ^ 2) * v (i, j + 1) +
        (η / h ^ 2) * v (i, j - 1) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, periodicLaplacian2DMatrix_mulVec]
  field_simp [hh]
  ring

/-- Positivity preservation for `μ • 1 + η • periodicLaplacian2DMatrix M h`:
if `0 ≤ η`, `h ≠ 0`, `4 * η / h ^ 2 ≤ μ`, and `0 ≤ v q` for all `q`, then
`0 ≤ ((μ • 1 + η • periodicLaplacian2DMatrix M h) *ᵥ v) p` for all `p`. -/
theorem scalar_add_smul_periodicLaplacian2DMatrix_mulVec_nonneg (M : ℕ) [NeZero M]
    {η h μ : ℝ} (hη : 0 ≤ η) (hh : h ≠ 0) (hμ : 4 * η / h ^ 2 ≤ μ)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ q, 0 ≤ v q) (p : ZMod M × ZMod M) :
    0 ≤ ((μ • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
      η • periodicLaplacian2DMatrix M h) *ᵥ v) p := by
  rcases p with ⟨i, j⟩
  rw [scalar_add_smul_periodicLaplacian2DMatrix_mulVec_apply M hh]
  have ha0 : 0 ≤ μ - 4 * η / h ^ 2 := sub_nonneg.mpr hμ
  have ha1 : 0 ≤ η / h ^ 2 := div_nonneg hη (sq_nonneg h)
  have ht0 : 0 ≤ (μ - 4 * η / h ^ 2) * v (i, j) := mul_nonneg ha0 (hv (i, j))
  have ht1 : 0 ≤ (η / h ^ 2) * v (i + 1, j) := mul_nonneg ha1 (hv (i + 1, j))
  have ht2 : 0 ≤ (η / h ^ 2) * v (i - 1, j) := mul_nonneg ha1 (hv (i - 1, j))
  have ht3 : 0 ≤ (η / h ^ 2) * v (i, j + 1) := mul_nonneg ha1 (hv (i, j + 1))
  have ht4 : 0 ≤ (η / h ^ 2) * v (i, j - 1) := mul_nonneg ha1 (hv (i, j - 1))
  linarith

/-- **Explicit CFL $\ell^\infty$ Operator Bound**: if `0 ≤ η`, `h ≠ 0`, and `4 * η / h ^ 2 ≤ μ`,
then for every `v : ZMod M × ZMod M → ℝ` and every grid point `p`,
`|((μ • 1 + η • periodicLaplacian2DMatrix M h) *ᵥ v) p| ≤
  μ * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v q|)`. -/
theorem abs_scalar_add_smul_periodicLaplacian2DMatrix_mulVec_le (M : ℕ) [NeZero M]
    {η h μ : ℝ} (hη : 0 ≤ η) (hh : h ≠ 0) (hμ : 4 * η / h ^ 2 ≤ μ)
    (v : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    |((μ • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
      η • periodicLaplacian2DMatrix M h) *ᵥ v) p| ≤
      μ * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v q|) := by
  rcases p with ⟨i, j⟩
  rw [scalar_add_smul_periodicLaplacian2DMatrix_mulVec_apply M hh]
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v q|)
  have ha0 : 0 ≤ μ - 4 * η / h ^ 2 := sub_nonneg.mpr hμ
  have ha1 : 0 ≤ η / h ^ 2 := div_nonneg hη (sq_nonneg h)
  have hterm : ∀ {c : ℝ}, 0 ≤ c → ∀ q : ZMod M × ZMod M, |c * v q| ≤ c * S := fun hc q ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ |v r|) (Finset.mem_univ q)) hc
  have htri :
      |(μ - 4 * η / h ^ 2) * v (i, j) + (η / h ^ 2) * v (i + 1, j) +
        (η / h ^ 2) * v (i - 1, j) + (η / h ^ 2) * v (i, j + 1) +
        (η / h ^ 2) * v (i, j - 1)| ≤
        |(μ - 4 * η / h ^ 2) * v (i, j)| + |(η / h ^ 2) * v (i + 1, j)| +
          |(η / h ^ 2) * v (i - 1, j)| + |(η / h ^ 2) * v (i, j + 1)| +
          |(η / h ^ 2) * v (i, j - 1)| := by
    have t1 := abs_add_le
      ((μ - 4 * η / h ^ 2) * v (i, j) + (η / h ^ 2) * v (i + 1, j) +
        (η / h ^ 2) * v (i - 1, j) + (η / h ^ 2) * v (i, j + 1))
      ((η / h ^ 2) * v (i, j - 1))
    have t2 := abs_add_le
      ((μ - 4 * η / h ^ 2) * v (i, j) + (η / h ^ 2) * v (i + 1, j) +
        (η / h ^ 2) * v (i - 1, j))
      ((η / h ^ 2) * v (i, j + 1))
    have t3 := abs_add_le
      ((μ - 4 * η / h ^ 2) * v (i, j) + (η / h ^ 2) * v (i + 1, j))
      ((η / h ^ 2) * v (i - 1, j))
    have t4 := abs_add_le ((μ - 4 * η / h ^ 2) * v (i, j)) ((η / h ^ 2) * v (i + 1, j))
    linarith
  have hsum :
      |(μ - 4 * η / h ^ 2) * v (i, j)| + |(η / h ^ 2) * v (i + 1, j)| +
        |(η / h ^ 2) * v (i - 1, j)| + |(η / h ^ 2) * v (i, j + 1)| +
        |(η / h ^ 2) * v (i, j - 1)| ≤ μ * S := by
    have b0 := hterm ha0 (i, j)
    have b1 := hterm ha1 (i + 1, j)
    have b2 := hterm ha1 (i - 1, j)
    have b3 := hterm ha1 (i, j + 1)
    have b4 := hterm ha1 (i, j - 1)
    have hcoeff :
        (μ - 4 * η / h ^ 2) * S + (η / h ^ 2) * S + (η / h ^ 2) * S +
          (η / h ^ 2) * S + (η / h ^ 2) * S = μ * S := by
      ring
    linarith
  exact htri.trans hsum

end ExplicitCFLBound

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ZMod 2 × ZMod 2` -/

section Witnesses

/-- Non-vacuity witness on `ZMod 2 × ZMod 2`: for `lam = 2`, `c = 1`, and `h = 1`, the implicit
operator `A = 2 • 1 - 1 • periodicLaplacian2DMatrix 2 1` is symmetric positive definite and
invertible, satisfies the `ℓ^∞` resolvent contraction bound
`|(A⁻¹ *ᵥ g) p| ≤ (1 / 2) * sup_q |g q|`, and maps `(6 : ℝ) • u` to `u` on the oscillatory
mode `u p = if p.2 = 0 then 1 else -1`. -/
theorem resolvent_contraction_witness_two :
    let A : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
      (2 : ℝ) • (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ) -
        (1 : ℝ) • periodicLaplacian2DMatrix 2 1
    let u : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
    A.PosDef ∧ IsUnit A ∧
      (∀ g : ZMod 2 × ZMod 2 → ℝ, ∀ p : ZMod 2 × ZMod 2,
        |(A⁻¹ *ᵥ g) p| ≤ (1 / 2) * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |g q|)) ∧
      A⁻¹ *ᵥ ((6 : ℝ) • u) = u := by
  intro A u
  have hpd : A.PosDef :=
    posDef_scalar_sub_smul_periodicLaplacian2DMatrix 2 (by norm_num) (by norm_num) (by norm_num)
  have hunit : IsUnit A :=
    isUnit_scalar_sub_smul_periodicLaplacian2DMatrix 2 (by norm_num) (by norm_num) (by norm_num)
  have hbound : ∀ g : ZMod 2 × ZMod 2 → ℝ, ∀ p : ZMod 2 × ZMod 2,
      |(A⁻¹ *ᵥ g) p| ≤ (1 / 2) * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |g q|) :=
    abs_inv_mulVec_scalar_sub_smul_periodicLaplacian2DMatrix_le 2
      (by norm_num) (by norm_num) (by norm_num)
  have hAu : A *ᵥ u = (6 : ℝ) • u := by
    ext ⟨i, j⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      periodicLaplacian2DMatrix_mulVec]
    have hj01 : (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 ∧
        (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) - 1 = 0 := by decide
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    fin_cases j
    · change 2 * u (i, 0) - 1 * ((u (i + 1, 0) + u (i - 1, 0) + u (i, (0 : ZMod 2) + 1) +
        u (i, (0 : ZMod 2) - 1) - 4 * u (i, 0)) / (1 : ℝ) ^ 2) = 6 * u (i, 0)
      simp only [u, ite_true, hj01.1, hj01.2.1, h01, ite_false]
      norm_num
    · change 2 * u (i, 1) - 1 * ((u (i + 1, 1) + u (i - 1, 1) + u (i, (1 : ZMod 2) + 1) +
        u (i, (1 : ZMod 2) - 1) - 4 * u (i, 1)) / (1 : ℝ) ^ 2) = 6 * u (i, 1)
      simp only [u, h01, ite_false, hj01.2.2.1, hj01.2.2.2, ite_true]
      norm_num
  have hinv : A⁻¹ *ᵥ ((6 : ℝ) • u) = u := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    rw [← hAu, mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec]
  exact ⟨hpd, hunit, hbound, hinv⟩

/-- Sharpness witness on `ZMod 2 × ZMod 2`: whenever `4 * η / h ^ 2 > μ` (`h ≠ 0`), the explicit
operator `B = μ • 1 + η • periodicLaplacian2DMatrix 2 h` fails positivity preservation on the
nonnegative impulse `e₀ p = if p = (0, 0) then 1 else 0`, and when `0 < η` it also violates
the `ℓ^∞` bound `|(B *ᵥ v₁) p| ≤ μ * sup_q |v₁ q|` on `v₁ p = if p = (0, 0) then -1 else 1`. -/
theorem cfl_positivity_and_sup_norm_failure_witness_two {η h μ : ℝ}
    (hη : 0 < η) (hh : h ≠ 0) (hviol : μ < 4 * η / h ^ 2) :
    let B : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
      μ • (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ) +
        η • periodicLaplacian2DMatrix 2 h
    let e₀ : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let v₁ : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (0, 0) then -1 else 1
    (∀ q, 0 ≤ e₀ q) ∧ (B *ᵥ e₀) (0, 0) < 0 ∧
      μ * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v₁ q|) < |(B *ᵥ v₁) (0, 0)| := by
  intro B e₀ v₁
  have he₀_nonneg : ∀ q, 0 ≤ e₀ q := fun q ↦ by
    dsimp [e₀]
    split_ifs <;> norm_num
  have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ ((0 : ZMod 2), (0 : ZMod 2)) := by decide
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ ((0 : ZMod 2), (0 : ZMod 2)) := by decide
  have hz : (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 := by decide
  have hBe₀ : (B *ᵥ e₀) (0, 0) < 0 := by
    have heval : (B *ᵥ e₀) (0, 0) = μ - 4 * η / h ^ 2 := by
      rw [scalar_add_smul_periodicLaplacian2DMatrix_mulVec_apply 2 hh]
      change (μ - 4 * η / h ^ 2) * e₀ (0, 0) + (η / h ^ 2) * e₀ ((0 : ZMod 2) + 1, 0) +
        (η / h ^ 2) * e₀ ((0 : ZMod 2) - 1, 0) + (η / h ^ 2) * e₀ (0, (0 : ZMod 2) + 1) +
        (η / h ^ 2) * e₀ (0, (0 : ZMod 2) - 1) = μ - 4 * η / h ^ 2
      simp only [e₀, ite_true, hz.1, hz.2, h10, h01, ite_false]
      ring
    linarith
  have hsup_v₁ : Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v₁ q|) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun q _ ↦ ?_
      dsimp [v₁]
      split_ifs <;> norm_num
    · have h0 : |v₁ (0, 0)| = 1 := by simp [v₁]
      exact h0 ▸ Finset.le_sup' (fun q ↦ |v₁ q|) (Finset.mem_univ (0, 0))
  have hBv₁ : μ * Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v₁ q|) < |(B *ᵥ v₁) (0, 0)| := by
    rw [hsup_v₁, mul_one]
    have heval : (B *ᵥ v₁) (0, 0) = 8 * η / h ^ 2 - μ := by
      rw [scalar_add_smul_periodicLaplacian2DMatrix_mulVec_apply 2 hh]
      change (μ - 4 * η / h ^ 2) * v₁ (0, 0) + (η / h ^ 2) * v₁ ((0 : ZMod 2) + 1, 0) +
        (η / h ^ 2) * v₁ ((0 : ZMod 2) - 1, 0) + (η / h ^ 2) * v₁ (0, (0 : ZMod 2) + 1) +
        (η / h ^ 2) * v₁ (0, (0 : ZMod 2) - 1) = 8 * η / h ^ 2 - μ
      simp only [v₁, ite_true, hz.1, hz.2, h10, h01, ite_false]
      ring
    have h8eq : 8 * η / h ^ 2 = 2 * (4 * η / h ^ 2) := by ring
    have h4pos : 0 < 4 * η / h ^ 2 := div_pos (mul_pos (by norm_num) hη) (sq_pos_of_ne_zero hh)
    have hpos_rhs : 0 < 8 * η / h ^ 2 - μ := by linarith
    rw [heval, abs_of_pos hpos_rhs]
    linarith
  exact ⟨he₀_nonneg, hBe₀, hBv₁⟩

end Witnesses

end Matrix
