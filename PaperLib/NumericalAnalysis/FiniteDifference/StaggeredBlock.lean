module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Staggered 1D Finite-Difference Operators, Augmented Saddle Elimination, and Velocity SBP

This module develops four reusable discrete numerical-analysis building blocks:

1. **Staggered 1D periodic finite-difference operators on `ZMod N`**:
   forward staggered gradient `NumericalAnalysis.staggeredGrad`, backward staggered divergence
   `NumericalAnalysis.staggeredDiv1D`, staggered Laplacian `NumericalAnalysis.staggeredLaplacian`,
   face average `NumericalAnalysis.faceAvg`, and variable-coefficient elliptic operator
   `NumericalAnalysis.varCoeffEllipticOp`, together with linearity, discrete conservation,
   summation by parts, matrix realizations (`staggeredGradMatrix`, `staggeredDivMatrix`,
   `staggeredLaplacianMatrix`, `varCoeffEllipticMatrix`), bridging to `Matrix.periodicLaplacian`,
   symmetry, positive semidefiniteness, and exact constant-kernel characterization.
2. **Exact `3 × 3 ↔ 2 × 2` augmented block elimination and uniform non-degeneracy**:
   `NumericalAnalysis.augmentedBlock3x3` and `NumericalAnalysis.reducedBlock2x2` over any finite
   index type `ι`, exact Schur-style elimination valid uniformly for all `(M, dt, T0, eta, lam)`,
   uniform invertibility (`IsUnit`) for positive-definite `-Δ` and `-A` across `M ∈ [-1, 1]` and
   `lam ∈ ℝ` (including the singular limit `(M, lam) = (0, 0)`), the unconditional
   incompressible-quasineutral `(M, lam) = (0, 0)` specialization requiring no condition on `T0`
   or `dt`, and periodic zero-mean uniqueness on `ZMod N`.
3. **Discrete trapezoidal quadrature and 1D Lax–Friedrichs velocity summation by parts**:
   `NumericalAnalysis.velNode`, `NumericalAnalysis.trapWeight`, `NumericalAnalysis.trapQuad`,
   `NumericalAnalysis.lfVelFlux`, and `NumericalAnalysis.lfVelDiv` on `Fin (N + 2)`, with exact
   linearity, stability bound, zeroth-moment boundary-flux conservation, and exact first-moment
   summation-by-parts identity recovering `-E * trapQuad dv g` plus telescoping dissipation and
   boundary fluxes.
4. **Concrete non-vacuity and sharpness witnesses** on `ZMod 3`, `Fin 2`, and `Fin 4`.

## Main declarations

* `NumericalAnalysis.staggeredGrad`, `NumericalAnalysis.staggeredDiv1D`,
  `NumericalAnalysis.staggeredLaplacian`, `NumericalAnalysis.faceAvg`,
  `NumericalAnalysis.varCoeffEllipticOp`: 1D periodic staggered difference operators and
  variable-coefficient elliptic operator on `ZMod N`.
* `NumericalAnalysis.sum_staggeredDiv_eq_zero`, `NumericalAnalysis.sum_staggeredLaplacian_eq_zero`,
  `NumericalAnalysis.sum_varCoeffEllipticOp_eq_zero`,
  `NumericalAnalysis.dotProduct_staggeredDiv_eq_neg_dotProduct_staggeredGrad`: discrete
  conservation and integration by parts.
* `NumericalAnalysis.staggeredGradMatrix`, `NumericalAnalysis.staggeredDivMatrix`,
  `NumericalAnalysis.staggeredLaplacianMatrix`, `NumericalAnalysis.varCoeffEllipticMatrix`,
  `NumericalAnalysis.staggeredDivMatrix_eq_neg_transpose_staggeredGradMatrix`,
  `NumericalAnalysis.staggeredLaplacianMatrix_eq_mul`,
  `NumericalAnalysis.staggeredLaplacianMatrix_eq_neg_inv_sq_smul_periodicLaplacian`,
  `NumericalAnalysis.varCoeffEllipticMatrix_eq_mul`,
  `NumericalAnalysis.isSymm_varCoeffEllipticMatrix`,
  `NumericalAnalysis.dotProduct_neg_varCoeffEllipticMatrix_mulVec`,
  `NumericalAnalysis.posSemidef_neg_varCoeffEllipticMatrix`,
  `NumericalAnalysis.neg_varCoeffEllipticMatrix_mulVec_eq_zero_iff`: matrix factorizations,
  Dirichlet-energy identity, positive semidefiniteness, and constant-kernel theorem.
* `NumericalAnalysis.augmentedBlock3x3`, `NumericalAnalysis.reducedBlock2x2`,
  `NumericalAnalysis.augmentedBlock3x3_mulVec_iff`, `NumericalAnalysis.reducedBlock2x2_mulVec_iff`,
  `NumericalAnalysis.augmentedBlock3x3_iff_reducedBlock2x2`,
  `NumericalAnalysis.isUnit_reducedBlock2x2_of_posDef`,
  `NumericalAnalysis.isUnit_augmentedBlock3x3_of_posDef`,
  `NumericalAnalysis.isUnit_reducedBlock2x2_zero`,
  `NumericalAnalysis.isUnit_augmentedBlock3x3_zero`,
  `NumericalAnalysis.augmentedBlock3x3_periodic_zeroMean_unique`: exact block elimination and
  uniform non-degeneracy across low-Mach and quasineutral parameters.
* `NumericalAnalysis.velNode`, `NumericalAnalysis.trapWeight`, `NumericalAnalysis.trapQuad`,
  `NumericalAnalysis.lfVelFlux`, `NumericalAnalysis.lfVelDiv`, `NumericalAnalysis.abs_trapQuad_le`,
  `NumericalAnalysis.trapQuad_lfVelDiv`, `NumericalAnalysis.trapQuad_vel_mul_lfVelDiv`: discrete
  trapezoidal quadrature and exact Lax–Friedrichs velocity-space summation by parts.

## References

* Zeyu Liu, Fabrice Deluzet, Chang Yang, *An Asymptotic-Preserving Scheme for Plasma Simulation
  in Quasi-Neutral and Low-Mach-Number Regimes with Kinetic Upgrades*, arXiv:2608.07197 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumericalAnalysis

/-! ### 1. Staggered 1D Periodic Operators on `ZMod N` -/

section StaggeredOperators

variable {N : ℕ}

/-- Forward staggered finite-difference gradient on the periodic grid `ZMod N`:
`(G_h ψ)_i = (ψ_{i+1} - ψ_i) / dx`. -/
noncomputable def staggeredGrad (dx : ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (ψ (i + 1) - ψ i) / dx

theorem staggeredGrad_def (dx : ℝ) (ψ : ZMod N → ℝ) :
    staggeredGrad dx ψ = fun i ↦ (ψ (i + 1) - ψ i) / dx :=
  rfl

@[simp, grind =]
theorem staggeredGrad_apply (dx : ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) :
    staggeredGrad dx ψ i = (ψ (i + 1) - ψ i) / dx :=
  rfl

@[simp]
theorem staggeredGrad_zero (dx : ℝ) : staggeredGrad (N := N) dx 0 = 0 := by
  ext i; simp [staggeredGrad_apply]

theorem staggeredGrad_add (dx : ℝ) (ψ₁ ψ₂ : ZMod N → ℝ) :
    staggeredGrad dx (ψ₁ + ψ₂) = staggeredGrad dx ψ₁ + staggeredGrad dx ψ₂ := by
  ext i; simp only [staggeredGrad_apply, Pi.add_apply]; ring

theorem staggeredGrad_sub (dx : ℝ) (ψ₁ ψ₂ : ZMod N → ℝ) :
    staggeredGrad dx (ψ₁ - ψ₂) = staggeredGrad dx ψ₁ - staggeredGrad dx ψ₂ := by
  ext i; simp only [staggeredGrad_apply, Pi.sub_apply]; ring

theorem staggeredGrad_smul (dx c : ℝ) (ψ : ZMod N → ℝ) :
    staggeredGrad dx (c • ψ) = c • staggeredGrad dx ψ := by
  ext i; simp only [staggeredGrad_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem staggeredGrad_const (dx c : ℝ) :
    staggeredGrad (N := N) dx (fun _ ↦ c) = 0 := by
  ext i; simp [staggeredGrad_apply]

/-- Backward staggered finite-difference divergence on the periodic grid `ZMod N`:
`(D_h q)_i = (q_i - q_{i-1}) / dx`. -/
noncomputable def staggeredDiv1D (dx : ℝ) (q : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (q i - q (i - 1)) / dx

theorem staggeredDiv1D_def (dx : ℝ) (q : ZMod N → ℝ) :
    staggeredDiv1D dx q = fun i ↦ (q i - q (i - 1)) / dx :=
  rfl

@[simp, grind =]
theorem staggeredDiv1D_apply (dx : ℝ) (q : ZMod N → ℝ) (i : ZMod N) :
    staggeredDiv1D dx q i = (q i - q (i - 1)) / dx :=
  rfl

@[simp]
theorem staggeredDiv1D_zero (dx : ℝ) : staggeredDiv1D (N := N) dx 0 = 0 := by
  ext i; simp [staggeredDiv1D_apply]

theorem staggeredDiv1D_add (dx : ℝ) (q₁ q₂ : ZMod N → ℝ) :
    staggeredDiv1D dx (q₁ + q₂) = staggeredDiv1D dx q₁ + staggeredDiv1D dx q₂ := by
  ext i; simp only [staggeredDiv1D_apply, Pi.add_apply]; ring

theorem staggeredDiv1D_sub (dx : ℝ) (q₁ q₂ : ZMod N → ℝ) :
    staggeredDiv1D dx (q₁ - q₂) = staggeredDiv1D dx q₁ - staggeredDiv1D dx q₂ := by
  ext i; simp only [staggeredDiv1D_apply, Pi.sub_apply]; ring

theorem staggeredDiv1D_smul (dx c : ℝ) (q : ZMod N → ℝ) :
    staggeredDiv1D dx (c • q) = c • staggeredDiv1D dx q := by
  ext i; simp only [staggeredDiv1D_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem staggeredDiv1D_const (dx c : ℝ) :
    staggeredDiv1D (N := N) dx (fun _ ↦ c) = 0 := by
  ext i; simp [staggeredDiv1D_apply]

/-- Staggered periodic 1D Laplacian on `ZMod N`: `Δ_h ψ = D_h (G_h ψ)`. -/
noncomputable def staggeredLaplacian (dx : ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  staggeredDiv1D dx (staggeredGrad dx ψ) i

theorem staggeredLaplacian_def (dx : ℝ) (ψ : ZMod N → ℝ) :
    staggeredLaplacian dx ψ = staggeredDiv1D dx (staggeredGrad dx ψ) :=
  rfl

@[simp, grind =]
theorem staggeredLaplacian_apply (dx : ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) :
    staggeredLaplacian dx ψ i = staggeredDiv1D dx (staggeredGrad dx ψ) i :=
  rfl

theorem staggeredLaplacian_eq_stencil (dx : ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) :
    staggeredLaplacian dx ψ i = (ψ (i + 1) - 2 * ψ i + ψ (i - 1)) / dx ^ 2 := by
  simp only [staggeredLaplacian_apply, staggeredDiv1D_apply, staggeredGrad_apply, sub_add_cancel]
  ring

@[simp]
theorem staggeredLaplacian_zero (dx : ℝ) : staggeredLaplacian (N := N) dx 0 = 0 := by
  ext i; simp [staggeredLaplacian_apply]

theorem staggeredLaplacian_add (dx : ℝ) (ψ₁ ψ₂ : ZMod N → ℝ) :
    staggeredLaplacian dx (ψ₁ + ψ₂) = staggeredLaplacian dx ψ₁ + staggeredLaplacian dx ψ₂ := by
  rw [staggeredLaplacian_def, staggeredGrad_add, staggeredDiv1D_add]; rfl

theorem staggeredLaplacian_sub (dx : ℝ) (ψ₁ ψ₂ : ZMod N → ℝ) :
    staggeredLaplacian dx (ψ₁ - ψ₂) = staggeredLaplacian dx ψ₁ - staggeredLaplacian dx ψ₂ := by
  rw [staggeredLaplacian_def, staggeredGrad_sub, staggeredDiv1D_sub]; rfl

theorem staggeredLaplacian_smul (dx c : ℝ) (ψ : ZMod N → ℝ) :
    staggeredLaplacian dx (c • ψ) = c • staggeredLaplacian dx ψ := by
  rw [staggeredLaplacian_def, staggeredGrad_smul, staggeredDiv1D_smul]; rfl

@[simp]
theorem staggeredLaplacian_const (dx c : ℝ) :
    staggeredLaplacian (N := N) dx (fun _ ↦ c) = 0 := by
  rw [staggeredLaplacian_def, staggeredGrad_const, staggeredDiv1D_zero]

/-- Face-centered arithmetic average on the staggered grid `ZMod N`:
`a_{i+1/2} = (n_i + n_{i+1}) / 2`. -/
noncomputable def faceAvg (n : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (n i + n (i + 1)) / 2

theorem faceAvg_def (n : ZMod N → ℝ) :
    faceAvg n = fun i ↦ (n i + n (i + 1)) / 2 :=
  rfl

@[simp, grind =]
theorem faceAvg_apply (n : ZMod N → ℝ) (i : ZMod N) :
    faceAvg n i = (n i + n (i + 1)) / 2 :=
  rfl

@[simp]
theorem faceAvg_zero : faceAvg (N := N) 0 = 0 := by
  ext i; simp [faceAvg_apply]

theorem faceAvg_add (n₁ n₂ : ZMod N → ℝ) :
    faceAvg (n₁ + n₂) = faceAvg n₁ + faceAvg n₂ := by
  ext i; simp only [faceAvg_apply, Pi.add_apply]; ring

theorem faceAvg_sub (n₁ n₂ : ZMod N → ℝ) :
    faceAvg (n₁ - n₂) = faceAvg n₁ - faceAvg n₂ := by
  ext i; simp only [faceAvg_apply, Pi.sub_apply]; ring

theorem faceAvg_smul (c : ℝ) (n : ZMod N → ℝ) :
    faceAvg (c • n) = c • faceAvg n := by
  ext i; simp only [faceAvg_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem faceAvg_const (c : ℝ) : faceAvg (N := N) (fun _ ↦ c) = fun _ ↦ c := by
  ext i; simp only [faceAvg_apply]; ring

theorem faceAvg_nonneg {n : ZMod N → ℝ} (hn : ∀ i, 0 ≤ n i) (i : ZMod N) :
    0 ≤ faceAvg n i := by
  rw [faceAvg_apply]
  linarith [hn i, hn (i + 1)]

theorem faceAvg_pos {n : ZMod N → ℝ} (hn : ∀ i, 0 < n i) (i : ZMod N) :
    0 < faceAvg n i := by
  rw [faceAvg_apply]
  linarith [hn i, hn (i + 1)]

/-- Variable-coefficient 1D periodic staggered elliptic operator:
`(A_h(n) ψ)_i = (D_h (faceAvg n * G_h ψ))_i`. -/
noncomputable def varCoeffEllipticOp (dx : ℝ) (n : ZMod N → ℝ) (ψ : ZMod N → ℝ) (i : ZMod N) :
    ℝ :=
  staggeredDiv1D dx (fun j ↦ faceAvg n j * staggeredGrad dx ψ j) i

theorem varCoeffEllipticOp_def (dx : ℝ) (n ψ : ZMod N → ℝ) :
    varCoeffEllipticOp dx n ψ = staggeredDiv1D dx (fun j ↦ faceAvg n j * staggeredGrad dx ψ j) :=
  rfl

@[simp, grind =]
theorem varCoeffEllipticOp_apply (dx : ℝ) (n ψ : ZMod N → ℝ) (i : ZMod N) :
    varCoeffEllipticOp dx n ψ i =
      staggeredDiv1D dx (fun j ↦ faceAvg n j * staggeredGrad dx ψ j) i :=
  rfl

@[simp]
theorem varCoeffEllipticOp_zero (dx : ℝ) (n : ZMod N → ℝ) :
    varCoeffEllipticOp dx n 0 = 0 := by
  ext i; simp [varCoeffEllipticOp_apply]

theorem varCoeffEllipticOp_add (dx : ℝ) (n ψ₁ ψ₂ : ZMod N → ℝ) :
    varCoeffEllipticOp dx n (ψ₁ + ψ₂) =
      varCoeffEllipticOp dx n ψ₁ + varCoeffEllipticOp dx n ψ₂ := by
  ext i
  simp only [varCoeffEllipticOp_apply, staggeredDiv1D_apply, staggeredGrad_apply, Pi.add_apply]
  ring

theorem varCoeffEllipticOp_sub (dx : ℝ) (n ψ₁ ψ₂ : ZMod N → ℝ) :
    varCoeffEllipticOp dx n (ψ₁ - ψ₂) =
      varCoeffEllipticOp dx n ψ₁ - varCoeffEllipticOp dx n ψ₂ := by
  ext i
  simp only [varCoeffEllipticOp_apply, staggeredDiv1D_apply, staggeredGrad_apply, Pi.sub_apply]
  ring

theorem varCoeffEllipticOp_smul (dx c : ℝ) (n ψ : ZMod N → ℝ) :
    varCoeffEllipticOp dx n (c • ψ) = c • varCoeffEllipticOp dx n ψ := by
  ext i
  simp only [varCoeffEllipticOp_apply, staggeredDiv1D_apply, staggeredGrad_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

@[simp]
theorem varCoeffEllipticOp_const (dx c : ℝ) (n : ZMod N → ℝ) :
    varCoeffEllipticOp dx n (fun _ ↦ c) = 0 := by
  ext i; simp [varCoeffEllipticOp_apply]

/-- Discrete periodic conservation law for the staggered divergence:
`∑ i, staggeredDiv1D dx q i = 0`. -/
theorem sum_staggeredDiv_eq_zero [NeZero N] (dx : ℝ) (q : ZMod N → ℝ) :
    ∑ i : ZMod N, staggeredDiv1D dx q i = 0 := by
  simp_rw [staggeredDiv1D_apply, sub_div, Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, q (i - 1) / dx = ∑ i : ZMod N, q i / dx :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ q i / dx)
  rw [hshift, sub_self]

/-- Discrete periodic conservation law for the staggered Laplacian:
`∑ i, staggeredLaplacian dx ψ i = 0`. -/
theorem sum_staggeredLaplacian_eq_zero [NeZero N] (dx : ℝ) (ψ : ZMod N → ℝ) :
    ∑ i : ZMod N, staggeredLaplacian dx ψ i = 0 :=
  sum_staggeredDiv_eq_zero dx (staggeredGrad dx ψ)

/-- Discrete periodic conservation law for the variable-coefficient elliptic operator:
`∑ i, varCoeffEllipticOp dx n ψ i = 0`. -/
theorem sum_varCoeffEllipticOp_eq_zero [NeZero N] (dx : ℝ) (n ψ : ZMod N → ℝ) :
    ∑ i : ZMod N, varCoeffEllipticOp dx n ψ i = 0 :=
  sum_staggeredDiv_eq_zero dx (fun j ↦ faceAvg n j * staggeredGrad dx ψ j)

/-- Discrete summation by parts on `ZMod N`:
`ψ ⬝ᵥ D_h q = -(G_h ψ ⬝ᵥ q)`. -/
theorem dotProduct_staggeredDiv_eq_neg_dotProduct_staggeredGrad [NeZero N] (dx : ℝ)
    (ψ q : ZMod N → ℝ) :
    dotProduct ψ (staggeredDiv1D dx q) = -dotProduct (staggeredGrad dx ψ) q := by
  simp only [dotProduct, staggeredDiv1D_apply, staggeredGrad_apply]
  have hL :
      ∑ i : ZMod N, ψ i * ((q i - q (i - 1)) / dx) =
        (∑ i : ZMod N, ψ i * (q i / dx)) - ∑ i : ZMod N, ψ i * (q (i - 1) / dx) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hshift :
      ∑ i : ZMod N, ψ i * (q (i - 1) / dx) = ∑ i : ZMod N, ψ (i + 1) * (q i / dx) := by
    refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun i ↦ ψ i * (q (i - 1) / dx))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ψ (i + 1) * (q (i + 1 - 1) / dx) = ψ (i + 1) * (q i / dx)
    rw [add_sub_cancel_right]
  rw [hL, hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix representation of `staggeredGrad dx` on `ZMod N`. -/
noncomputable def staggeredGradMatrix (N : ℕ) (dx : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0)) / dx

theorem staggeredGradMatrix_def (N : ℕ) (dx : ℝ) :
    staggeredGradMatrix N dx =
      Matrix.of fun i j ↦ ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0)) / dx :=
  rfl

@[simp, grind =]
theorem staggeredGradMatrix_apply (N : ℕ) (dx : ℝ) (i j : ZMod N) :
    staggeredGradMatrix N dx i j =
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0)) / dx :=
  rfl

/-- Matrix-vector action of `staggeredGradMatrix N dx` coincides with `staggeredGrad dx`. -/
theorem staggeredGradMatrix_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (ψ : ZMod N → ℝ) :
    staggeredGradMatrix N dx *ᵥ ψ = staggeredGrad dx ψ := by
  ext i
  have hsmul : staggeredGradMatrix N dx = dx⁻¹ • Matrix.periodicDiffMatrix N := by
    ext a b
    simp only [staggeredGradMatrix_apply, Matrix.smul_apply, Matrix.periodicDiffMatrix_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [hsmul, Matrix.smul_mulVec, Pi.smul_apply, Matrix.periodicDiffMatrix_mulVec,
    smul_eq_mul, staggeredGrad_apply, div_eq_inv_mul]

/-- Matrix representation of `staggeredDiv1D dx` on `ZMod N`. -/
noncomputable def staggeredDivMatrix (N : ℕ) (dx : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ ((if j = i then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / dx

theorem staggeredDivMatrix_def (N : ℕ) (dx : ℝ) :
    staggeredDivMatrix N dx =
      Matrix.of fun i j ↦ ((if j = i then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / dx :=
  rfl

@[simp, grind =]
theorem staggeredDivMatrix_apply (N : ℕ) (dx : ℝ) (i j : ZMod N) :
    staggeredDivMatrix N dx i j =
      ((if j = i then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) / dx :=
  rfl

/-- Discrete adjoint relation `D_h = -G_hᵀ` at the matrix level. -/
theorem staggeredDivMatrix_eq_neg_transpose_staggeredGradMatrix (N : ℕ) (dx : ℝ) :
    staggeredDivMatrix N dx = -(staggeredGradMatrix N dx)ᵀ := by
  ext i j
  simp only [staggeredDivMatrix_apply, Matrix.neg_apply, Matrix.transpose_apply,
    staggeredGradMatrix_apply]
  have h1 : (j = i - 1) ↔ (i = j + 1) :=
    ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
  have h2 : (j = i) ↔ (i = j) := eq_comm
  simp only [h1, h2]
  ring

/-- Matrix-vector action of `staggeredDivMatrix N dx` coincides with `staggeredDiv1D dx`. -/
theorem staggeredDivMatrix_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (q : ZMod N → ℝ) :
    staggeredDivMatrix N dx *ᵥ q = staggeredDiv1D dx q := by
  ext i
  simp only [Matrix.mulVec, dotProduct, staggeredDivMatrix_apply, staggeredDiv1D_apply,
    sub_mul, Finset.sum_sub_distrib, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Matrix representation of the staggered periodic Laplacian `Δ_h = D_h * G_h`. -/
noncomputable def staggeredLaplacianMatrix (N : ℕ) [NeZero N] (dx : ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  staggeredDivMatrix N dx * staggeredGradMatrix N dx

theorem staggeredLaplacianMatrix_def (N : ℕ) [NeZero N] (dx : ℝ) :
    staggeredLaplacianMatrix N dx = staggeredDivMatrix N dx * staggeredGradMatrix N dx :=
  rfl

/-- Product factorization `D_h * G_h = Δ_h`. -/
theorem staggeredLaplacianMatrix_eq_mul (N : ℕ) [NeZero N] (dx : ℝ) :
    staggeredDivMatrix N dx * staggeredGradMatrix N dx = staggeredLaplacianMatrix N dx :=
  rfl

/-- Matrix-vector action of `staggeredLaplacianMatrix N dx` coincides with
`staggeredLaplacian dx`. -/
theorem staggeredLaplacianMatrix_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (ψ : ZMod N → ℝ) :
    staggeredLaplacianMatrix N dx *ᵥ ψ = staggeredLaplacian dx ψ := by
  rw [staggeredLaplacianMatrix_def, ← Matrix.mulVec_mulVec, staggeredGradMatrix_mulVec,
    staggeredDivMatrix_mulVec, staggeredLaplacian_def]

/-- Exact scaling bridge between `staggeredLaplacianMatrix N dx` and
`Matrix.periodicLaplacian N`: `Δ_h = -(dx ^ 2)⁻¹ • L_N`. -/
theorem staggeredLaplacianMatrix_eq_neg_inv_sq_smul_periodicLaplacian (N : ℕ) [NeZero N] (dx : ℝ) :
    staggeredLaplacianMatrix N dx = -(dx ^ 2)⁻¹ • Matrix.periodicLaplacian N := by
  have hG : staggeredGradMatrix N dx = dx⁻¹ • Matrix.periodicDiffMatrix N := by
    ext i j
    simp only [staggeredGradMatrix_apply, Matrix.smul_apply, Matrix.periodicDiffMatrix_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [staggeredLaplacianMatrix_def, staggeredDivMatrix_eq_neg_transpose_staggeredGradMatrix,
    hG, Matrix.transpose_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.periodicLaplacian_def, smul_smul, ← neg_smul, sq, mul_inv]

/-- Matrix representation of the variable-coefficient elliptic operator
`A_h(n) = D_h * diag(faceAvg n) * G_h`. -/
noncomputable def varCoeffEllipticMatrix (N : ℕ) [NeZero N] (dx : ℝ) (n : ZMod N → ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  staggeredDivMatrix N dx * Matrix.diagonal (faceAvg n) * staggeredGradMatrix N dx

theorem varCoeffEllipticMatrix_def (N : ℕ) [NeZero N] (dx : ℝ) (n : ZMod N → ℝ) :
    varCoeffEllipticMatrix N dx n =
      staggeredDivMatrix N dx * Matrix.diagonal (faceAvg n) * staggeredGradMatrix N dx :=
  rfl

/-- Factored form `D_h * diag(faceAvg n) * G_h = A_h(n)`. -/
theorem varCoeffEllipticMatrix_eq_mul (N : ℕ) [NeZero N] (dx : ℝ) (n : ZMod N → ℝ) :
    staggeredDivMatrix N dx * Matrix.diagonal (faceAvg n) * staggeredGradMatrix N dx =
      varCoeffEllipticMatrix N dx n :=
  rfl

/-- Matrix-vector action of `varCoeffEllipticMatrix N dx n` coincides with
`varCoeffEllipticOp dx n`. -/
theorem varCoeffEllipticMatrix_mulVec (N : ℕ) [NeZero N] (dx : ℝ) (n ψ : ZMod N → ℝ) :
    varCoeffEllipticMatrix N dx n *ᵥ ψ = varCoeffEllipticOp dx n ψ := by
  rw [varCoeffEllipticMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    staggeredGradMatrix_mulVec]
  have hdiag :
      Matrix.diagonal (faceAvg n) *ᵥ staggeredGrad dx ψ =
        fun j ↦ faceAvg n j * staggeredGrad dx ψ j := by
    ext j
    exact Matrix.mulVec_diagonal (faceAvg n) (staggeredGrad dx ψ) j
  rw [hdiag, staggeredDivMatrix_mulVec, varCoeffEllipticOp_def]

/-- `varCoeffEllipticMatrix N dx n` is symmetric for any coefficient vector `n`. -/
theorem isSymm_varCoeffEllipticMatrix (N : ℕ) [NeZero N] (dx : ℝ) (n : ZMod N → ℝ) :
    (varCoeffEllipticMatrix N dx n).IsSymm := by
  rw [Matrix.IsSymm, varCoeffEllipticMatrix_def,
    staggeredDivMatrix_eq_neg_transpose_staggeredGradMatrix,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Discrete weighted Dirichlet-energy identity for `-A_h(n)`:
`ψ ⬝ᵥ (-A_h(n) *ᵥ ψ) = ∑ i, faceAvg n i * (staggeredGrad dx ψ i) ^ 2`. -/
theorem dotProduct_neg_varCoeffEllipticMatrix_mulVec (N : ℕ) [NeZero N] (dx : ℝ)
    (n ψ : ZMod N → ℝ) :
    dotProduct ψ (-(varCoeffEllipticMatrix N dx n).mulVec ψ) =
      ∑ i : ZMod N, faceAvg n i * (staggeredGrad dx ψ i) ^ 2 := by
  rw [dotProduct_neg, varCoeffEllipticMatrix_mulVec, varCoeffEllipticOp_def,
    dotProduct_staggeredDiv_eq_neg_dotProduct_staggeredGrad, neg_neg]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive semidefiniteness of `-A_h(n)` whenever the cell coefficient `n` is nonnegative. -/
theorem posSemidef_neg_varCoeffEllipticMatrix (N : ℕ) [NeZero N] (dx : ℝ) {n : ZMod N → ℝ}
    (hn : ∀ i, 0 ≤ n i) :
    (-varCoeffEllipticMatrix N dx n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ψ ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      (isSymm_varCoeffEllipticMatrix N dx n).eq]
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg_varCoeffEllipticMatrix_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (faceAvg_nonneg hn i) (sq_nonneg _)

private lemma eq_const_of_forall_add_one_eq {N : ℕ} [NeZero N] {ψ : ZMod N → ℝ}
    (hstep : ∀ i : ZMod N, ψ (i + 1) = ψ i) : ∃ c, ∀ i : ZMod N, ψ i = c := by
  refine ⟨ψ 0, fun i ↦ ?_⟩
  have hnat : ∀ k : ℕ, ψ (k : ZMod N) = ψ 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [hstep, ih]
  have hi : (i.val : ZMod N) = i := ZMod.natCast_zmod_val i
  rw [← hi, hnat]

/-- Exact kernel characterization of `-A_h(n)`: when `n > 0` everywhere and `dx ≠ 0`,
`-A_h(n) *ᵥ ψ = 0` if and only if `ψ` is constant on `ZMod N`. -/
theorem neg_varCoeffEllipticMatrix_mulVec_eq_zero_iff (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    {n : ZMod N → ℝ} (hn : ∀ i, 0 < n i) (ψ : ZMod N → ℝ) :
    -(varCoeffEllipticMatrix N dx n).mulVec ψ = 0 ↔ ∃ c, ∀ i, ψ i = c := by
  constructor
  · intro h0
    have henergy : ∑ i : ZMod N, faceAvg n i * (staggeredGrad dx ψ i) ^ 2 = 0 := by
      rw [← dotProduct_neg_varCoeffEllipticMatrix_mulVec, h0, dotProduct_zero]
    have hstep : ∀ i : ZMod N, ψ (i + 1) = ψ i := fun i ↦ by
      have hterm : faceAvg n i * (staggeredGrad dx ψ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (le_of_lt (faceAvg_pos hn k)) (sq_nonneg _)).mp henergy i (Finset.mem_univ i)
      have hgrad : staggeredGrad dx ψ i = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (faceAvg_pos hn i)))
      rw [staggeredGrad_apply, div_eq_zero_iff] at hgrad
      exact sub_eq_zero.mp (hgrad.resolve_right hdx)
    exact eq_const_of_forall_add_one_eq hstep
  · rintro ⟨c, hc⟩
    have hψ : ψ = fun _ ↦ c := funext hc
    rw [hψ, varCoeffEllipticMatrix_mulVec, varCoeffEllipticOp_const, neg_zero]

end StaggeredOperators

/-! ### 2. Exact `3 × 3 ↔ 2 × 2` Augmented Block Elimination and Uniform Non-Degeneracy -/

section AugmentedBlockDefs

variable {ι : Type*} [DecidableEq ι]

/-- The `3 × 3` block-partitioned augmented saddle-point matrix acting on
`(L, n, φ) : (ι ⊕ ι ⊕ ι) → ℝ` with rows:
1. `-Δ *ᵥ L - (dt ^ 2)⁻¹ • n`,
2. `M ^ 2 • (Δ *ᵥ L) + ((1 - M ^ 2) * T0) • (Δ *ᵥ n) - eta • (A *ᵥ φ)`,
3. `n - (lam ^ 2 * eta) • (Δ *ᵥ φ)`. -/
noncomputable def augmentedBlock3x3 (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ) :
    Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (-Δ)
    (Matrix.fromCols (-(dt ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) 0)
    (Matrix.fromRows (M ^ 2 • Δ) 0)
    (Matrix.fromBlocks (((1 - M ^ 2) * T0) • Δ) (-eta • A) 1 (-(lam ^ 2 * eta) • Δ))

theorem augmentedBlock3x3_def (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ) :
    augmentedBlock3x3 Δ A M dt T0 eta lam =
      Matrix.fromBlocks
        (-Δ)
        (Matrix.fromCols (-(dt ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) 0)
        (Matrix.fromRows (M ^ 2 • Δ) 0)
        (Matrix.fromBlocks (((1 - M ^ 2) * T0) • Δ) (-eta • A) 1 (-(lam ^ 2 * eta) • Δ)) :=
  rfl

/-- The reduced `2 × 2` block matrix obtained by eliminating the first block variable `L` from
`augmentedBlock3x3`, acting on `(n, φ) : (ι ⊕ ι) → ℝ` with rows:
1. `(M ^ 2 / dt ^ 2) • n - ((1 - M ^ 2) * T0) • (Δ *ᵥ n) + eta • (A *ᵥ φ)`,
2. `n - (lam ^ 2 * eta) • (Δ *ᵥ φ)`. -/
noncomputable def reducedBlock2x2 (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    ((M ^ 2 / dt ^ 2) • (1 : Matrix ι ι ℝ) - ((1 - M ^ 2) * T0) • Δ)
    (eta • A)
    1
    (-(lam ^ 2 * eta) • Δ)

theorem reducedBlock2x2_def (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ) :
    reducedBlock2x2 Δ A M dt T0 eta lam =
      Matrix.fromBlocks
        ((M ^ 2 / dt ^ 2) • (1 : Matrix ι ι ℝ) - ((1 - M ^ 2) * T0) • Δ)
        (eta • A)
        1
        (-(lam ^ 2 * eta) • Δ) :=
  rfl

end AugmentedBlockDefs

section AugmentedBlockHelpers

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_mulVec_nonneg_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x : ι → ℝ) : 0 ≤ dotProduct x (P *ᵥ x) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 x
  simpa only [star_trivial] using h

private lemma dotProduct_mulVec_pos_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) {x : ι → ℝ}
    (hx : x ≠ 0) : 0 < dotProduct x (P *ᵥ x) := by
  have h := hP.dotProduct_mulVec_pos hx
  simpa only [star_trivial] using h

private lemma dotProduct_self_nonneg (x : ι → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma fromCols_mulVec_sumElim {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (B₁ : Matrix m n₁ ℝ) (B₂ : Matrix m n₂ ℝ) (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) :
    Matrix.fromCols B₁ B₂ *ᵥ Sum.elim x₁ x₂ = B₁ *ᵥ x₁ + B₂ *ᵥ x₂ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.fromCols]

private lemma fromRows_mulVec {m₁ m₂ n : Type*} [Fintype n]
    (A₁ : Matrix m₁ n ℝ) (A₂ : Matrix m₂ n ℝ) (x : n → ℝ) :
    Matrix.fromRows A₁ A₂ *ᵥ x = Sum.elim (A₁ *ᵥ x) (A₂ *ᵥ x) := by
  ext i
  cases i <;> rfl

end AugmentedBlockHelpers

section AugmentedBlockElimination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact three-row characterization of `augmentedBlock3x3 *ᵥ Sum.elim L (Sum.elim n φ)`. -/
theorem augmentedBlock3x3_mulVec_iff (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ)
    (L n φ b1 b2 ni : ι → ℝ) :
    augmentedBlock3x3 Δ A M dt T0 eta lam *ᵥ Sum.elim L (Sum.elim n φ) =
        Sum.elim b1 (Sum.elim b2 ni) ↔
      (-(Δ *ᵥ L) - (dt ^ 2)⁻¹ • n = b1) ∧
      (M ^ 2 • (Δ *ᵥ L) + ((1 - M ^ 2) * T0) • (Δ *ᵥ n) - eta • (A *ᵥ φ) = b2) ∧
      (n - (lam ^ 2 * eta) • (Δ *ᵥ φ) = ni) := by
  rw [augmentedBlock3x3_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec, add_zero, neg_smul]
  constructor
  · intro h
    have h1 : -(Δ *ᵥ L) + -((dt ^ 2)⁻¹ • n) = b1 := by
      ext i
      simpa using congr_fun h (Sum.inl i)
    have h2 : M ^ 2 • (Δ *ᵥ L) + (((1 - M ^ 2) * T0) • (Δ *ᵥ n) + -(eta • (A *ᵥ φ))) = b2 := by
      ext i
      simpa using congr_fun h (Sum.inr (Sum.inl i))
    have h3 : n + -((lam ^ 2 * eta) • (Δ *ᵥ φ)) = ni := by
      ext i
      simpa using congr_fun h (Sum.inr (Sum.inr i))
    refine ⟨?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg, add_assoc] using h2
    · simpa [sub_eq_add_neg] using h3
  · rintro ⟨h1, h2, h3⟩
    ext x
    rcases x with i | (i | i)
    · simpa [sub_eq_add_neg] using congr_fun h1 i
    · simpa [sub_eq_add_neg, add_assoc] using congr_fun h2 i
    · simpa [sub_eq_add_neg] using congr_fun h3 i

/-- Exact two-row characterization of `reducedBlock2x2 *ᵥ Sum.elim n φ`. -/
theorem reducedBlock2x2_mulVec_iff (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ)
    (n φ r1 r2 : ι → ℝ) :
    reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = Sum.elim r1 r2 ↔
      ((M ^ 2 / dt ^ 2) • n - ((1 - M ^ 2) * T0) • (Δ *ᵥ n) + eta • (A *ᵥ φ) = r1) ∧
      (n - (lam ^ 2 * eta) • (Δ *ᵥ φ) = r2) := by
  rw [reducedBlock2x2_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul]
  constructor
  · intro h
    have h1 : (M ^ 2 / dt ^ 2) • n - ((1 - M ^ 2) * T0) • (Δ *ᵥ n) + eta • (A *ᵥ φ) = r1 := by
      ext i
      simpa using congr_fun h (Sum.inl i)
    have h2 : n + -((lam ^ 2 * eta) • (Δ *ᵥ φ)) = r2 := by
      ext i
      simpa using congr_fun h (Sum.inr i)
    exact ⟨h1, by simpa [sub_eq_add_neg] using h2⟩
  · rintro ⟨h1, h2⟩
    ext x
    rcases x with i | i
    · simpa using congr_fun h1 i
    · simpa [sub_eq_add_neg] using congr_fun h2 i

/-- Exact `3 × 3 ↔ 2 × 2` algebraic block elimination, holding unconditionally for all
`M, dt, T0, eta, lam : ℝ`. -/
theorem augmentedBlock3x3_iff_reducedBlock2x2 (Δ A : Matrix ι ι ℝ) (M dt T0 eta lam : ℝ)
    (L n φ b1 b2 ni : ι → ℝ) :
    augmentedBlock3x3 Δ A M dt T0 eta lam *ᵥ Sum.elim L (Sum.elim n φ) =
        Sum.elim b1 (Sum.elim b2 ni) ↔
      (-(Δ *ᵥ L) - (dt ^ 2)⁻¹ • n = b1) ∧
      (reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ =
        Sum.elim (-M ^ 2 • b1 - b2) ni) := by
  rw [augmentedBlock3x3_mulVec_iff, reducedBlock2x2_mulVec_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
    rw [← hi1, ← hi2, div_eq_mul_inv]
    ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
    rw [div_eq_mul_inv] at hi2
    linear_combination -hi2 - M ^ 2 * hi1

private lemma reducedBlock2x2_energy_identity {Δ A : Matrix ι ι ℝ} (hΔ_symm : Δᵀ = Δ)
    {M dt T0 eta lam : ℝ} {n φ : ι → ℝ}
    (hker : reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0) :
    n = (lam ^ 2 * eta) • (Δ *ᵥ φ) ∧
      (M ^ 2 / dt ^ 2 * (lam ^ 2 * eta)) * dotProduct φ ((-Δ) *ᵥ φ) +
      ((1 - M ^ 2) * T0 * (lam ^ 2 * eta)) * dotProduct (Δ *ᵥ φ) (Δ *ᵥ φ) +
      eta * dotProduct φ ((-A) *ᵥ φ) = 0 := by
  have h0 : (0 : ι ⊕ ι → ℝ) = Sum.elim (0 : ι → ℝ) (0 : ι → ℝ) := by
    ext x; cases x <;> rfl
  rw [h0, reducedBlock2x2_mulVec_iff] at hker
  rcases hker with ⟨h1, h2⟩
  have hn : n = (lam ^ 2 * eta) • (Δ *ᵥ φ) := sub_eq_zero.mp h2
  refine ⟨hn, ?_⟩
  have hdot : dotProduct φ ((M ^ 2 / dt ^ 2) • n - ((1 - M ^ 2) * T0) • (Δ *ᵥ n) +
      eta • (A *ᵥ φ)) = 0 := by
    rw [h1, dotProduct_zero]
  have hterm1 : dotProduct φ ((M ^ 2 / dt ^ 2) • n) =
      -(M ^ 2 / dt ^ 2 * (lam ^ 2 * eta)) * dotProduct φ ((-Δ) *ᵥ φ) := by
    rw [hn, smul_smul, dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg]
    ring
  have hterm2 : dotProduct φ (-(((1 - M ^ 2) * T0) • (Δ *ᵥ n))) =
      -((1 - M ^ 2) * T0 * (lam ^ 2 * eta)) * dotProduct (Δ *ᵥ φ) (Δ *ᵥ φ) := by
    have hvec : φ ᵥ* Δ = Δ *ᵥ φ := by
      conv_lhs => rw [← hΔ_symm]
      exact Matrix.vecMul_transpose Δ φ
    rw [hn, Matrix.mulVec_smul, smul_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, hvec]
    ring
  have hterm3 : dotProduct φ (eta • (A *ᵥ φ)) = -eta * dotProduct φ ((-A) *ᵥ φ) := by
    rw [dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg]
    ring
  have hexpand :
      dotProduct φ ((M ^ 2 / dt ^ 2) • n - ((1 - M ^ 2) * T0) • (Δ *ᵥ n) + eta • (A *ᵥ φ)) =
        dotProduct φ ((M ^ 2 / dt ^ 2) • n) + dotProduct φ (-(((1 - M ^ 2) * T0) • (Δ *ᵥ n))) +
          dotProduct φ (eta • (A *ᵥ φ)) := by
    simp only [sub_eq_add_neg, dotProduct_add]
  rw [hexpand, hterm1, hterm2, hterm3] at hdot
  linarith

private lemma isUnit_reducedBlock2x2_of_kernel_zero {Δ A : Matrix ι ι ℝ} {M dt T0 eta lam : ℝ}
    (hker_zero : ∀ n φ : ι → ℝ,
      reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0 → n = 0 ∧ φ = 0) :
    IsUnit (reducedBlock2x2 Δ A M dt T0 eta lam) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hker : reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdecom : x - y = Sum.elim ((x - y) ∘ Sum.inl) ((x - y) ∘ Sum.inr) := by
    ext i; cases i <;> rfl
  rw [hdecom] at hker
  rcases hker_zero _ _ hker with ⟨hn, hφ⟩
  have hdiff : x - y = 0 := by
    rw [hdecom, hn, hφ]
    ext i; cases i <;> rfl
  exact sub_eq_zero.mp hdiff

private lemma isUnit_augmentedBlock3x3_of_reduced_kernel_zero {Δ A : Matrix ι ι ℝ}
    (hΔ_inj : Function.Injective (-Δ).mulVec) {M dt T0 eta lam : ℝ}
    (hker_zero : ∀ n φ : ι → ℝ,
      reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0 → n = 0 ∧ φ = 0) :
    IsUnit (augmentedBlock3x3 Δ A M dt T0 eta lam) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hker : augmentedBlock3x3 Δ A M dt T0 eta lam *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let L : ι → ℝ := (x - y) ∘ Sum.inl
  let n : ι → ℝ := (x - y) ∘ Sum.inr ∘ Sum.inl
  let φ : ι → ℝ := (x - y) ∘ Sum.inr ∘ Sum.inr
  have hdecom : x - y = Sum.elim L (Sum.elim n φ) := by
    ext i; rcases i with i | (i | i) <;> rfl
  have hzero : (0 : ι ⊕ ι ⊕ ι → ℝ) = Sum.elim (0 : ι → ℝ) (Sum.elim (0 : ι → ℝ) (0 : ι → ℝ)) := by
    ext i; rcases i with i | (i | i) <;> rfl
  rw [hdecom, hzero, augmentedBlock3x3_iff_reducedBlock2x2] at hker
  rcases hker with ⟨hL_eq, h2x2⟩
  have h2x2' : reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0 := by
    convert h2x2 using 1
    ext i; cases i <;> simp
  rcases hker_zero n φ h2x2' with ⟨hn, hφ⟩
  rw [hn, smul_zero, sub_zero] at hL_eq
  have hL : L = 0 := by
    apply hΔ_inj
    rw [Matrix.neg_mulVec, hL_eq, Matrix.mulVec_zero]
  have hdiff : x - y = 0 := by
    rw [hdecom, hL, hn, hφ]
    ext i; rcases i with i | (i | i) <;> rfl
  exact sub_eq_zero.mp hdiff

private lemma reducedBlock2x2_kernel_eq_zero_of_posDef {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {M dt T0 eta lam : ℝ}
    (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ^ 2 ≤ 1)
    {n φ : ι → ℝ} (hker : reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0) :
    n = 0 ∧ φ = 0 := by
  have hΔ_symm : Δᵀ = Δ := by
    have hs : (-Δ)ᴴ = -Δ := hΔ.isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg] at hs
    exact neg_inj.mp hs
  rcases reducedBlock2x2_energy_identity hΔ_symm hker with ⟨hn, hsum⟩
  have hc1 : 0 ≤ M ^ 2 / dt ^ 2 * (lam ^ 2 * eta) := by positivity
  have hc2 : 0 ≤ (1 - M ^ 2) * T0 * (lam ^ 2 * eta) := by
    have h1M : 0 ≤ 1 - M ^ 2 := sub_nonneg.mpr hM
    positivity
  have hq1 : 0 ≤ dotProduct φ ((-Δ) *ᵥ φ) := dotProduct_mulVec_nonneg_of_posSemidef hΔ.posSemidef φ
  have hq2 : 0 ≤ dotProduct (Δ *ᵥ φ) (Δ *ᵥ φ) := dotProduct_self_nonneg (Δ *ᵥ φ)
  have hφ : φ = 0 := by
    by_contra hφ_ne
    have hq3 : 0 < dotProduct φ ((-A) *ᵥ φ) := dotProduct_mulVec_pos_of_posDef hA hφ_ne
    nlinarith [mul_nonneg hc1 hq1, mul_nonneg hc2 hq2, mul_pos heta hq3]
  refine ⟨?_, hφ⟩
  rw [hn, hφ, Matrix.mulVec_zero, smul_zero]

/-- Uniform invertibility of the reduced `2 × 2` block system for all `M ∈ [-1, 1]` and
`lam, dt ∈ ℝ` (including `(M, lam) = (0, 0)`) when `-Δ` and `-A` are positive definite. -/
theorem isUnit_reducedBlock2x2_of_posDef {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {M dt T0 eta lam : ℝ}
    (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ^ 2 ≤ 1) :
    IsUnit (reducedBlock2x2 Δ A M dt T0 eta lam) :=
  isUnit_reducedBlock2x2_of_kernel_zero fun _ _ hker ↦
    reducedBlock2x2_kernel_eq_zero_of_posDef hΔ hA heta hT0 hM hker

/-- Uniform invertibility of the augmented `3 × 3` block system for all `M ∈ [-1, 1]` and
`lam, dt ∈ ℝ` (including `(M, lam) = (0, 0)`) when `-Δ` and `-A` are positive definite. -/
theorem isUnit_augmentedBlock3x3_of_posDef {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {M dt T0 eta lam : ℝ}
    (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ^ 2 ≤ 1) :
    IsUnit (augmentedBlock3x3 Δ A M dt T0 eta lam) :=
  isUnit_augmentedBlock3x3_of_reduced_kernel_zero hΔ.mulVec_injective fun _ _ hker ↦
    reducedBlock2x2_kernel_eq_zero_of_posDef hΔ hA heta hT0 hM hker

/-- Quasineutral-incompressible `(M, lam) = (0, 0)` specialization:
`reducedBlock2x2 Δ A 0 dt T0 eta 0` is invertible unconditionally in `T0` and `dt`, requiring
only `(-A).PosDef` and `0 < eta`. -/
theorem isUnit_reducedBlock2x2_zero {Δ A : Matrix ι ι ℝ}
    (hA : (-A).PosDef) {dt T0 eta : ℝ} (heta : 0 < eta) :
    IsUnit (reducedBlock2x2 Δ A 0 dt T0 eta 0) := by
  refine isUnit_reducedBlock2x2_of_kernel_zero fun n φ hker ↦ ?_
  have h0 : (0 : ι ⊕ ι → ℝ) = Sum.elim (0 : ι → ℝ) (0 : ι → ℝ) := by
    ext x; cases x <;> rfl
  rw [h0, reducedBlock2x2_mulVec_iff] at hker
  rcases hker with ⟨h1, h2⟩
  have hn : n = 0 := by simpa using h2
  rw [hn] at h1
  have hAφ : eta • (A *ᵥ φ) = 0 := by simpa using h1
  have hAφ' : (-A) *ᵥ φ = 0 := by
    have hmul : A *ᵥ φ = 0 := (smul_eq_zero.mp hAφ).resolve_left (ne_of_gt heta)
    rw [Matrix.neg_mulVec, hmul, neg_zero]
  have hφ : φ = 0 := by
    apply hA.mulVec_injective
    rw [hAφ', Matrix.mulVec_zero]
  exact ⟨hn, hφ⟩

/-- Quasineutral-incompressible `(M, lam) = (0, 0)` specialization:
`augmentedBlock3x3 Δ A 0 dt T0 eta 0` is invertible unconditionally in `T0` and `dt`, requiring
only `(-Δ).PosDef`, `(-A).PosDef`, and `0 < eta`. -/
theorem isUnit_augmentedBlock3x3_zero {Δ A : Matrix ι ι ℝ}
    (hΔ : (-Δ).PosDef) (hA : (-A).PosDef) {dt T0 eta : ℝ} (heta : 0 < eta) :
    IsUnit (augmentedBlock3x3 Δ A 0 dt T0 eta 0) := by
  refine isUnit_augmentedBlock3x3_of_reduced_kernel_zero hΔ.mulVec_injective fun n φ hker ↦ ?_
  have hunit := isUnit_reducedBlock2x2_zero (Δ := Δ) hA (dt := dt) (T0 := T0) heta
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hzero : Sum.elim n φ = (0 : ι ⊕ ι → ℝ) := by
    apply hinj
    rw [hker, Matrix.mulVec_zero]
  exact ⟨funext fun i ↦ congr_fun hzero (Sum.inl i), funext fun i ↦ congr_fun hzero (Sum.inr i)⟩

/-- Periodic kernel uniqueness on `ZMod N`: for `Δ = staggeredLaplacianMatrix N dx` and
`A = varCoeffEllipticMatrix N dx n₀` with strictly positive `n₀`, `dx ≠ 0`, `0 < eta`, `0 ≤ T0`,
and `M ^ 2 ≤ 1`, any kernel vector `(L, n, φ)` of `augmentedBlock3x3` satisfies `n = 0`, `L` is
constant, and `φ` is constant (so fixing zero mean or pinning one node yields uniqueness uniformly
across all `M ∈ [-1, 1]` and `lam ∈ ℝ`). -/
theorem augmentedBlock3x3_periodic_zeroMean_unique (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    {n₀ : ZMod N → ℝ} (hn₀ : ∀ i, 0 < n₀ i) {M dt T0 eta lam : ℝ}
    (heta : 0 < eta) (hT0 : 0 ≤ T0) (hM : M ^ 2 ≤ 1)
    {L n φ : ZMod N → ℝ}
    (hker : augmentedBlock3x3 (staggeredLaplacianMatrix N dx)
        (varCoeffEllipticMatrix N dx n₀) M dt T0 eta lam *ᵥ Sum.elim L (Sum.elim n φ) = 0) :
    n = 0 ∧ (∃ cL, ∀ i, L i = cL) ∧ (∃ cφ, ∀ i, φ i = cφ) := by
  let Δ := staggeredLaplacianMatrix N dx
  let A := varCoeffEllipticMatrix N dx n₀
  have hzero :
      (0 : ZMod N ⊕ ZMod N ⊕ ZMod N → ℝ) =
        Sum.elim (0 : ZMod N → ℝ) (Sum.elim (0 : ZMod N → ℝ) (0 : ZMod N → ℝ)) := by
    ext x; rcases x with i | (i | i) <;> rfl
  rw [hzero, augmentedBlock3x3_iff_reducedBlock2x2] at hker
  rcases hker with ⟨hL_eq, h2x2⟩
  have h2x2' : reducedBlock2x2 Δ A M dt T0 eta lam *ᵥ Sum.elim n φ = 0 := by
    convert h2x2 using 1
    ext x; cases x <;> simp
  have hΔ_symm : Δᵀ = Δ := by
    dsimp only [Δ]
    rw [staggeredLaplacianMatrix_eq_neg_inv_sq_smul_periodicLaplacian, Matrix.transpose_smul,
      (Matrix.isSymm_periodicLaplacian N).eq]
  have hΔ_psd : (-Δ).PosSemidef := by
    dsimp only [Δ]
    rw [staggeredLaplacianMatrix_eq_neg_inv_sq_smul_periodicLaplacian, ← neg_smul, neg_neg]
    exact (Matrix.posSemidef_periodicLaplacian N).smul (by positivity)
  have hA_psd : (-A).PosSemidef :=
    posSemidef_neg_varCoeffEllipticMatrix N dx (fun i ↦ le_of_lt (hn₀ i))
  rcases reducedBlock2x2_energy_identity hΔ_symm h2x2' with ⟨hn_eq, hsum⟩
  have hc1 : 0 ≤ M ^ 2 / dt ^ 2 * (lam ^ 2 * eta) := by positivity
  have hc2 : 0 ≤ (1 - M ^ 2) * T0 * (lam ^ 2 * eta) := by
    have h1M : 0 ≤ 1 - M ^ 2 := sub_nonneg.mpr hM
    positivity
  have hq1 : 0 ≤ dotProduct φ ((-Δ) *ᵥ φ) := dotProduct_mulVec_nonneg_of_posSemidef hΔ_psd φ
  have hq2 : 0 ≤ dotProduct (Δ *ᵥ φ) (Δ *ᵥ φ) := dotProduct_self_nonneg (Δ *ᵥ φ)
  have hq3 : 0 ≤ dotProduct φ ((-A) *ᵥ φ) := dotProduct_mulVec_nonneg_of_posSemidef hA_psd φ
  have hq3_zero : dotProduct φ ((-A) *ᵥ φ) = 0 := by
    nlinarith [mul_nonneg hc1 hq1, mul_nonneg hc2 hq2]
  have hAφ_zero : -(varCoeffEllipticMatrix N dx n₀).mulVec φ = 0 := by
    have henergy : ∑ i : ZMod N, faceAvg n₀ i * (staggeredGrad dx φ i) ^ 2 = 0 := by
      rw [← dotProduct_neg_varCoeffEllipticMatrix_mulVec]
      simpa only [A, Matrix.neg_mulVec] using hq3_zero
    have hstep : ∀ i : ZMod N, φ (i + 1) = φ i := fun i ↦ by
      have hterm : faceAvg n₀ i * (staggeredGrad dx φ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (le_of_lt (faceAvg_pos hn₀ k)) (sq_nonneg _)).mp henergy i (Finset.mem_univ i)
      have hgrad : staggeredGrad dx φ i = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (faceAvg_pos hn₀ i)))
      rw [staggeredGrad_apply, div_eq_zero_iff] at hgrad
      exact sub_eq_zero.mp (hgrad.resolve_right hdx)
    exact (neg_varCoeffEllipticMatrix_mulVec_eq_zero_iff N hdx hn₀ φ).mpr
      (eq_const_of_forall_add_one_eq hstep)
  have hφ_const : ∃ cφ, ∀ i, φ i = cφ :=
    (neg_varCoeffEllipticMatrix_mulVec_eq_zero_iff N hdx hn₀ φ).mp hAφ_zero
  rcases hφ_const with ⟨cφ, hcφ⟩
  have hΔφ : Δ *ᵥ φ = 0 := by
    have hφ_fun : φ = fun _ ↦ cφ := funext hcφ
    rw [hφ_fun, staggeredLaplacianMatrix_mulVec, staggeredLaplacian_const]
  have hn : n = 0 := by
    rw [hn_eq, hΔφ, smul_zero]
  rw [hn, smul_zero, sub_zero] at hL_eq
  have hL_const : ∃ cL, ∀ i, L i = cL := by
    have hL_lap : Matrix.periodicLaplacian N *ᵥ L = 0 := by
      have hscale : (dx ^ 2)⁻¹ • (Matrix.periodicLaplacian N *ᵥ L) = 0 := by
        have h1 : -(Δ *ᵥ L) = (dx ^ 2)⁻¹ • (Matrix.periodicLaplacian N *ᵥ L) := by
          dsimp only [Δ]
          rw [staggeredLaplacianMatrix_eq_neg_inv_sq_smul_periodicLaplacian,
            Matrix.smul_mulVec, neg_smul, neg_neg]
        rw [← h1, hL_eq]
      exact (smul_eq_zero.mp hscale).resolve_left (inv_ne_zero (pow_ne_zero 2 hdx))
    have hall := (Matrix.periodicLaplacian_mulVec_eq_zero_iff N L).mp hL_lap
    exact ⟨L 0, fun i ↦ hall i 0⟩
  exact ⟨hn, hL_const, ⟨cφ, hcφ⟩⟩

end AugmentedBlockElimination

/-! ### 3. Discrete Trapezoidal Quadrature and 1D Lax–Friedrichs Velocity SBP -/

section VelocityQuadratureSBP

/-- Uniform velocity-space grid node `v_j = vMin + j * dv` on `Fin (N + 2)`. -/
def velNode {N : ℕ} (vMin dv : ℝ) (j : Fin (N + 2)) : ℝ :=
  vMin + (j : ℝ) * dv

theorem velNode_def {N : ℕ} (vMin dv : ℝ) (j : Fin (N + 2)) :
    velNode vMin dv j = vMin + (j : ℝ) * dv :=
  rfl

@[simp, grind =]
theorem velNode_apply {N : ℕ} (vMin dv : ℝ) (j : Fin (N + 2)) :
    velNode vMin dv j = vMin + (j : ℝ) * dv :=
  rfl

/-- Evaluation of the uniform velocity grid node `velNode` at index `0`. -/
theorem velNode_zero {N : ℕ} (vMin dv : ℝ) : velNode (N := N) vMin dv 0 = vMin := by
  simp [velNode_apply]

theorem velNode_succ_sub_castSucc {N : ℕ} (vMin dv : ℝ) (k : Fin (N + 1)) :
    velNode vMin dv k.succ - velNode vMin dv k.castSucc = dv := by
  simp only [velNode_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Composite trapezoidal quadrature weights on `Fin (N + 2)`: `dv / 2` at the two endpoints `0`
and `Fin.last (N + 1)`, and `dv` at all interior nodes. -/
noncomputable def trapWeight (N : ℕ) (dv : ℝ) (j : Fin (N + 2)) : ℝ :=
  if j = 0 ∨ j = Fin.last (N + 1) then dv / 2 else dv

theorem trapWeight_def (N : ℕ) (dv : ℝ) (j : Fin (N + 2)) :
    trapWeight N dv j = if j = 0 ∨ j = Fin.last (N + 1) then dv / 2 else dv :=
  rfl

@[simp]
theorem trapWeight_zero (N : ℕ) (dv : ℝ) : trapWeight N dv 0 = dv / 2 := by
  simp [trapWeight_def]

@[simp]
theorem trapWeight_last (N : ℕ) (dv : ℝ) : trapWeight N dv (Fin.last (N + 1)) = dv / 2 := by
  simp [trapWeight_def]

theorem trapWeight_interior {N : ℕ} (dv : ℝ) {j : Fin (N + 2)}
    (hj0 : j ≠ 0) (hjl : j ≠ Fin.last (N + 1)) :
    trapWeight N dv j = dv := by
  simp [trapWeight_def, hj0, hjl]

theorem trapWeight_nonneg {N : ℕ} {dv : ℝ} (hdv : 0 ≤ dv) (j : Fin (N + 2)) :
    0 ≤ trapWeight N dv j := by
  rw [trapWeight_def]
  split_ifs <;> linarith

/-- Composite trapezoidal quadrature functional on `Fin (N + 2)`. -/
noncomputable def trapQuad {N : ℕ} (dv : ℝ) (f : Fin (N + 2) → ℝ) : ℝ :=
  ∑ j : Fin (N + 2), trapWeight N dv j * f j

theorem trapQuad_def {N : ℕ} (dv : ℝ) (f : Fin (N + 2) → ℝ) :
    trapQuad dv f = ∑ j : Fin (N + 2), trapWeight N dv j * f j :=
  rfl

@[simp]
theorem trapQuad_zero {N : ℕ} (dv : ℝ) : trapQuad (N := N) dv 0 = 0 := by
  simp [trapQuad_def]

theorem trapQuad_add {N : ℕ} (dv : ℝ) (f g : Fin (N + 2) → ℝ) :
    trapQuad dv (f + g) = trapQuad dv f + trapQuad dv g := by
  simp only [trapQuad_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem trapQuad_sub {N : ℕ} (dv : ℝ) (f g : Fin (N + 2) → ℝ) :
    trapQuad dv (f - g) = trapQuad dv f - trapQuad dv g := by
  simp only [trapQuad_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem trapQuad_smul {N : ℕ} (dv c : ℝ) (f : Fin (N + 2) → ℝ) :
    trapQuad dv (c • f) = c * trapQuad dv f := by
  simp only [trapQuad_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Splitting `trapQuad` into left endpoint, interior sum over `Fin N`, and right endpoint. -/
private lemma trapQuad_split {N : ℕ} (dv : ℝ) (f : Fin (N + 2) → ℝ) :
    trapQuad dv f =
      (dv / 2) * f 0 +
      dv * (∑ k : Fin N, f k.succ.castSucc) +
      (dv / 2) * f (Fin.last (N + 1)) := by
  rw [trapQuad_def, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
  rw [h0, trapWeight_zero, trapWeight_last]
  have hint :
      ∑ k : Fin N, trapWeight N dv k.succ.castSucc * f k.succ.castSucc =
        dv * ∑ k : Fin N, f k.succ.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne0 : k.succ.castSucc ≠ (0 : Fin (N + 2)) := by
      intro h
      have hv := congr_arg Fin.val h
      simp at hv
    have hnel : k.succ.castSucc ≠ Fin.last (N + 1) := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv
      omega
    rw [trapWeight_interior dv hne0 hnel]
  rw [hint]

/-- Sum of trapezoidal weights equals the domain length `(N + 1) * dv`. -/
theorem sum_trapWeight (N : ℕ) (dv : ℝ) :
    ∑ j : Fin (N + 2), trapWeight N dv j = ((N + 1 : ℝ) * dv) := by
  have h := trapQuad_split (N := N) dv (fun _ ↦ (1 : ℝ))
  simp only [trapQuad_def, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h]
  ring

/-- `L^∞`-to-`L^1` stability bound for trapezoidal quadrature:
`|trapQuad dv f| ≤ ((N + 1) * dv) * B` when `0 ≤ dv` and `∀ j, |f j| ≤ B`. -/
theorem abs_trapQuad_le {N : ℕ} {dv B : ℝ} (hdv : 0 ≤ dv) {f : Fin (N + 2) → ℝ}
    (hf : ∀ j, |f j| ≤ B) :
    |trapQuad dv f| ≤ ((N + 1 : ℝ) * dv) * B := by
  rw [trapQuad_def]
  calc
    |∑ j : Fin (N + 2), trapWeight N dv j * f j|
        ≤ ∑ j : Fin (N + 2), |trapWeight N dv j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (N + 2), trapWeight N dv j * |f j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (trapWeight_nonneg hdv j)]
    _ ≤ ∑ j : Fin (N + 2), trapWeight N dv j * B :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j) (trapWeight_nonneg hdv j)
    _ = (∑ j : Fin (N + 2), trapWeight N dv j) * B := (Finset.sum_mul _ _ _).symm
    _ = ((N + 1 : ℝ) * dv) * B := by rw [sum_trapWeight]

/-- Equivalence between `trapQuad` and the sum of face averages:
`dv * ∑ k : Fin (N + 1), (g k.castSucc + g k.succ) / 2 = trapQuad dv g`. -/
theorem dv_mul_sum_faceAvg_eq_trapQuad {N : ℕ} (dv : ℝ) (g : Fin (N + 2) → ℝ) :
    dv * ∑ k : Fin (N + 1), (g k.castSucc + g k.succ) / 2 = trapQuad dv g := by
  rw [trapQuad_split]
  have hsplit1 :
      ∑ k : Fin (N + 1), g k.castSucc = g 0 + ∑ k : Fin N, g k.succ.castSucc := by
    rw [Fin.sum_univ_succ]
    rfl
  have hsplit2 :
      ∑ k : Fin (N + 1), g k.succ = (∑ k : Fin N, g k.succ.castSucc) + g (Fin.last (N + 1)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  have hsum :
      ∑ k : Fin (N + 1), (g k.castSucc + g k.succ) / 2 =
        (∑ k : Fin (N + 1), g k.castSucc + ∑ k : Fin (N + 1), g k.succ) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum, hsplit1, hsplit2]
  ring

/-- 1D Lax–Friedrichs numerical velocity flux on face `j + 1/2` (`j : Fin (N + 1)`):
`F_{j+1/2} = E * (g_j + g_{j+1}) / 2 - (alpha / 2) * (g_{j+1} - g_j)`. -/
noncomputable def lfVelFlux {N : ℕ} (E alpha : ℝ) (g : Fin (N + 2) → ℝ) (j : Fin (N + 1)) : ℝ :=
  E * ((g j.castSucc + g j.succ) / 2) - (alpha / 2) * (g j.succ - g j.castSucc)

theorem lfVelFlux_def {N : ℕ} (E alpha : ℝ) (g : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    lfVelFlux E alpha g j =
      E * ((g j.castSucc + g j.succ) / 2) - (alpha / 2) * (g j.succ - g j.castSucc) :=
  rfl

@[simp, grind =]
theorem lfVelFlux_apply {N : ℕ} (E alpha : ℝ) (g : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    lfVelFlux E alpha g j =
      E * ((g j.castSucc + g j.succ) / 2) - (alpha / 2) * (g j.succ - g j.castSucc) :=
  rfl

/-- Discrete Lax–Friedrichs velocity-space flux divergence on `Fin (N + 2)` parameterized by
outer boundary fluxes `fLeft` (at `j = 0`) and `fRight` (at `j = Fin.last (N + 1)`). -/
noncomputable def lfVelDiv {N : ℕ} (dv E alpha : ℝ) (fLeft fRight : ℝ) (g : Fin (N + 2) → ℝ)
    (j : Fin (N + 2)) : ℝ :=
  if h0 : j.val = 0 then
    (lfVelFlux E alpha g 0 - fLeft) / dv
  else if hlast : j.val = N + 1 then
    (fRight - lfVelFlux E alpha g (Fin.last N)) / dv
  else
    (lfVelFlux E alpha g ⟨j.val, by omega⟩ - lfVelFlux E alpha g ⟨j.val - 1, by omega⟩) / dv

@[simp]
theorem lfVelDiv_zero {N : ℕ} (dv E alpha fLeft fRight : ℝ) (g : Fin (N + 2) → ℝ) :
    lfVelDiv dv E alpha fLeft fRight g 0 = (lfVelFlux E alpha g 0 - fLeft) / dv := by
  simp [lfVelDiv]

@[simp]
theorem lfVelDiv_last {N : ℕ} (dv E alpha fLeft fRight : ℝ) (g : Fin (N + 2) → ℝ) :
    lfVelDiv dv E alpha fLeft fRight g (Fin.last (N + 1)) =
      (fRight - lfVelFlux E alpha g (Fin.last N)) / dv := by
  simp [lfVelDiv]

theorem lfVelDiv_interior {N : ℕ} (dv E alpha fLeft fRight : ℝ) (g : Fin (N + 2) → ℝ)
    (k : Fin N) :
    lfVelDiv dv E alpha fLeft fRight g k.succ.castSucc =
      (lfVelFlux E alpha g k.succ - lfVelFlux E alpha g k.castSucc) / dv := by
  have h0 : k.succ.castSucc.val ≠ 0 := by simp
  have hl : k.succ.castSucc.val ≠ N + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [lfVelDiv, h0, hl, ↓reduceDIte]
  congr 2

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (F : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (F k.succ - F k.castSucc) = F (Fin.last N) - F 0 := by
  induction N with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have htail :
        ∑ k : Fin m, (F k.castSucc.succ - F k.castSucc.castSucc) =
          F (Fin.last m).castSucc - F 0 :=
      ih (fun j ↦ F j.castSucc)
    rw [htail]
    have h2 : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := by
      ext; simp
    rw [h2]
    ring

/-- Exact zeroth-moment conservation identity for trapezoidal quadrature applied to
`lfVelDiv`: all interior fluxes telescope exactly, leaving only the endpoint fluxes. -/
theorem trapQuad_lfVelDiv {N : ℕ} {dv : ℝ} (hdv : dv ≠ 0) (E alpha fLeft fRight : ℝ)
    (g : Fin (N + 2) → ℝ) :
    trapQuad dv (lfVelDiv dv E alpha fLeft fRight g) =
      (fRight + lfVelFlux E alpha g (Fin.last N)) / 2 -
        (lfVelFlux E alpha g 0 + fLeft) / 2 := by
  rw [trapQuad_split, lfVelDiv_zero, lfVelDiv_last]
  have hint :
      dv * ∑ k : Fin N, lfVelDiv dv E alpha fLeft fRight g k.succ.castSucc =
        lfVelFlux E alpha g (Fin.last N) - lfVelFlux E alpha g 0 := by
    rw [Finset.mul_sum]
    have hcongr :
        ∑ k : Fin N, dv * lfVelDiv dv E alpha fLeft fRight g k.succ.castSucc =
          ∑ k : Fin N, (lfVelFlux E alpha g k.succ - lfVelFlux E alpha g k.castSucc) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lfVelDiv_interior, mul_div_cancel₀ _ hdv]
    rw [hcongr, sum_fin_succ_sub_castSucc]
  rw [hint]
  field_simp [hdv]
  ring

private lemma sum_vel_mul_flux_diff {N : ℕ} (vMin dv : ℝ) (F : Fin (N + 1) → ℝ) :
    (1 / 2) * velNode (N := N) vMin dv 0 * F 0 +
      (∑ k : Fin N, velNode (N := N) vMin dv k.succ.castSucc * (F k.succ - F k.castSucc)) -
      (1 / 2) * velNode (N := N) vMin dv (Fin.last (N + 1)) * F (Fin.last N) =
      (1 / 2) * velNode (N := N) vMin dv (Fin.last (N + 1)) * F (Fin.last N) -
        (1 / 2) * vMin * F 0 - dv * ∑ k : Fin (N + 1), F k := by
  induction N with
  | zero =>
    have hsum1 : ∑ k : Fin 1, F k = F 0 := Fin.sum_univ_one F
    rw [hsum1]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero,
      velNode_apply, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_mul, add_zero,
      Nat.zero_add, Nat.cast_one, one_mul]
    ring
  | succ m ih =>
    have hsum_step :
        ∑ k : Fin (m + 1),
            velNode (N := m + 1) vMin dv k.succ.castSucc * (F k.succ - F k.castSucc) =
          (∑ k : Fin m,
            velNode (N := m + 1) vMin dv k.succ.castSucc.castSucc *
              (F k.castSucc.succ - F k.castSucc.castSucc)) +
          velNode (N := m + 1) vMin dv (Fin.last m).succ.castSucc *
            (F (Fin.last (m + 1)) - F (Fin.last m).castSucc) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
    have hih := ih (fun j ↦ F j.castSucc)
    have hvel_cast : ∀ j : Fin (m + 2),
        velNode (N := m) vMin dv j = velNode (N := m + 1) vMin dv j.castSucc := fun j ↦ by
      simp [velNode_apply]
    simp_rw [hvel_cast] at hih
    have hFsum : ∑ k : Fin (m + 2), F k =
        (∑ k : Fin (m + 1), F k.castSucc) + F (Fin.last (m + 1)) :=
      Fin.sum_univ_castSucc F
    have hstep_v :
        velNode (N := m + 1) vMin dv (Fin.last (m + 2)) -
          velNode (N := m + 1) vMin dv (Fin.last (m + 1)).castSucc = dv := by
      simp only [velNode_apply, Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hidx1 : (Fin.last m : Fin (m + 1)).succ.castSucc =
        (Fin.last (m + 1) : Fin (m + 2)).castSucc := by
      ext; simp
    have h0_fin : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have h0_vel : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    have hsucc_cast : ∀ k : Fin m, k.castSucc.succ = k.succ.castSucc := fun k ↦ by
      ext; simp
    simp_rw [hsucc_cast] at hsum_step
    rw [h0_fin, h0_vel] at hih
    rw [hsum_step, hFsum, hidx1]
    linear_combination hih - F (Fin.last (m + 1)) * hstep_v

/-- Exact first-moment summation-by-parts identity for 1D Lax–Friedrichs velocity divergence under
trapezoidal quadrature:
`trapQuad dv (v * lfVelDiv ...)` equals `-E * trapQuad dv g` plus the exact telescoping
Lax–Friedrichs boundary dissipation `(alpha / 2) * dv * (g_last - g_0)` and the two outer
boundary flux moments. -/
theorem trapQuad_vel_mul_lfVelDiv {N : ℕ} {dv : ℝ} (hdv : dv ≠ 0) (vMin E alpha fLeft fRight : ℝ)
    (g : Fin (N + 2) → ℝ) :
    trapQuad dv (fun j ↦ velNode vMin dv j * lfVelDiv dv E alpha fLeft fRight g j) =
      -E * trapQuad dv g +
        (alpha / 2) * dv * (g (Fin.last (N + 1)) - g 0) +
        (1 / 2) * velNode vMin dv (Fin.last (N + 1)) *
          (fRight + lfVelFlux E alpha g (Fin.last N)) -
        (1 / 2) * vMin * (fLeft + lfVelFlux E alpha g 0) := by
  let F : Fin (N + 1) → ℝ := lfVelFlux E alpha g
  rw [trapQuad_split]
  simp only [lfVelDiv_zero, lfVelDiv_last]
  have hint :
      dv * ∑ k : Fin N,
          velNode vMin dv k.succ.castSucc * lfVelDiv dv E alpha fLeft fRight g k.succ.castSucc =
        ∑ k : Fin N, velNode vMin dv k.succ.castSucc * (F k.succ - F k.castSucc) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lfVelDiv_interior]
    have : dv * (velNode vMin dv k.succ.castSucc * ((F k.succ - F k.castSucc) / dv)) =
        velNode vMin dv k.succ.castSucc * (dv * ((F k.succ - F k.castSucc) / dv)) := by ring
    rw [this, mul_div_cancel₀ _ hdv]
  rw [hint]
  have hleft :
      dv / 2 * (velNode (N := N) vMin dv 0 * ((F 0 - fLeft) / dv)) =
        (1 / 2) * velNode (N := N) vMin dv 0 * F 0 - (1 / 2) * vMin * fLeft := by
    rw [velNode_zero]
    field_simp [hdv]
  have hright :
      dv / 2 * (velNode (N := N) vMin dv (Fin.last (N + 1)) * ((fRight - F (Fin.last N)) / dv)) =
        (1 / 2) * velNode (N := N) vMin dv (Fin.last (N + 1)) * fRight -
          (1 / 2) * velNode (N := N) vMin dv (Fin.last (N + 1)) * F (Fin.last N) := by
    field_simp [hdv]
  rw [hleft, hright]
  have hsbp := sum_vel_mul_flux_diff (N := N) vMin dv F
  have hFsum :
      dv * ∑ k : Fin (N + 1), F k =
        E * trapQuad dv g - (alpha / 2) * dv * (g (Fin.last (N + 1)) - g 0) := by
    have hlin :
        ∑ k : Fin (N + 1), F k =
          E * (∑ k : Fin (N + 1), (g k.castSucc + g k.succ) / 2) -
            (alpha / 2) * (∑ k : Fin (N + 1), (g k.succ - g k.castSucc)) := by
      simp only [F, lfVelFlux_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htele : ∑ k : Fin (N + 1), (g k.succ - g k.castSucc) = g (Fin.last (N + 1)) - g 0 :=
      sum_fin_succ_sub_castSucc g
    rw [hlin, htele, mul_sub, ← mul_assoc, mul_comm dv E, mul_assoc,
      dv_mul_sum_faceAvg_eq_trapQuad]
    ring
  linear_combination hsbp - hFsum

end VelocityQuadratureSBP

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete periodic staggered witness on `ZMod 3` with `dx = 1` and `n = ![1, 2, 1]`:
conservation, positive semidefiniteness, strict positivity of the weighted Dirichlet energy on a
nonconstant vector, and exact kernel membership for constants. -/
theorem staggered_zmod3_witness :
    let n : ZMod 3 → ℝ := fun i ↦ if i = 1 then 2 else 1
    let ψ : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (-varCoeffEllipticMatrix 3 1 n).PosSemidef ∧
      dotProduct ψ (-(varCoeffEllipticMatrix 3 1 n).mulVec ψ) = 5 / 2 ∧
      ∑ i : ZMod 3, varCoeffEllipticOp 1 n ψ i = 0 ∧
      -(varCoeffEllipticMatrix 3 1 n).mulVec (fun _ ↦ (3 : ℝ)) = 0 := by
  intro n ψ
  have hn_pos : ∀ i : ZMod 3, 0 < n i := by
    intro i; fin_cases i <;> dsimp [n] <;> split_ifs <;> norm_num
  refine ⟨posSemidef_neg_varCoeffEllipticMatrix 3 1 (fun i ↦ le_of_lt (hn_pos i)), ?_,
    sum_varCoeffEllipticOp_eq_zero 1 n ψ, ?_⟩
  · rw [dotProduct_neg_varCoeffEllipticMatrix_mulVec]
    have hsum :
        ∑ i : ZMod 3, faceAvg n i * staggeredGrad 1 ψ i ^ 2 =
          faceAvg n 0 * staggeredGrad 1 ψ 0 ^ 2 +
            faceAvg n 1 * staggeredGrad 1 ψ 1 ^ 2 +
            faceAvg n 2 * staggeredGrad 1 ψ 2 ^ 2 := by
      exact Fin.sum_univ_three (fun i : ZMod 3 ↦ faceAvg n i * staggeredGrad 1 ψ i ^ 2)
    have hn0 : n 0 = 1 := by simp [n]
    have hn1 : n 1 = 2 := by simp [n]
    have hn2 : n 2 = 1 := by
      have : (2 : ZMod 3) ≠ 1 := by decide
      simp [n, this]
    have hψ0 : ψ 0 = 1 := by simp [ψ]
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    have hψ2 : ψ 2 = 0 := by
      have : (2 : ZMod 3) ≠ 0 := by decide
      simp [ψ, this]
    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    rw [hsum]
    simp only [faceAvg_apply, staggeredGrad_apply, zero_add, h11, h21, hn0, hn1, hn2, hψ0, hψ1,
      hψ2]
    norm_num
  · exact (neg_varCoeffEllipticMatrix_mulVec_eq_zero_iff 3 one_ne_zero hn_pos
      (fun _ ↦ (3 : ℝ))).mpr ⟨3, fun _ ↦ rfl⟩

/-- Concrete SPD Dirichlet witness on `Fin 2` using `-Matrix.dirichletLaplacian1D 2 1`:
both `reducedBlock2x2` and `augmentedBlock3x3` are invertible at `(M, lam) = (0, 0)` (even with
negative `T0 = -5` and `dt = 0`) and at `(M, lam) = (1 / 2, 1)` with `T0 = 2`. -/
theorem augmentedBlock_fin2_witness :
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.dirichletLaplacian1D 2 1
    IsUnit (reducedBlock2x2 Δ Δ 0 0 (-5) 1 0) ∧
      IsUnit (augmentedBlock3x3 Δ Δ 0 0 (-5) 1 0) ∧
      IsUnit (reducedBlock2x2 Δ Δ (1 / 2) (1 / 4) 2 3 1) ∧
      IsUnit (augmentedBlock3x3 Δ Δ (1 / 2) (1 / 4) 2 3 1) := by
  intro Δ
  have hpos : (-Δ).PosDef := by
    dsimp only [Δ]
    rw [neg_neg]
    exact Matrix.posDef_dirichletLaplacian1D 2 one_ne_zero
  refine ⟨isUnit_reducedBlock2x2_zero hpos one_pos,
    isUnit_augmentedBlock3x3_zero hpos hpos one_pos,
    isUnit_reducedBlock2x2_of_posDef hpos hpos (by norm_num) (by norm_num) (by norm_num),
    isUnit_augmentedBlock3x3_of_posDef hpos hpos (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete trapezoidal quadrature and 1D Lax–Friedrichs velocity summation-by-parts witness on
`Fin 4` (`N = 2`, `vMin = -1`, `dv = 1`, `E = 2`, `alpha = 1`, zero outer fluxes,
`g = ![0, 1, 2, 0]`). -/
theorem lfVelDiv_fin4_witness :
    let g : Fin 4 → ℝ := ![0, 1, 2, 0]
    trapQuad (N := 2) 1 g = 3 ∧
      trapQuad (N := 2) 1 (lfVelDiv 1 2 1 0 0 g) = 5 / 4 ∧
      trapQuad (N := 2) 1 (fun j ↦ velNode (-1) 1 j * lfVelDiv 1 2 1 0 0 g j) = -11 / 4 := by
  intro g
  have hquad : trapQuad (N := 2) 1 g = 3 := by
    rw [trapQuad_def, Fin.sum_univ_four]
    simp [g, trapWeight_def]
    norm_num
  have hF0 : lfVelFlux (N := 2) 2 1 g 0 = 1 / 2 := by
    simp [lfVelFlux_apply, g]
    norm_num
  have hF2 : lfVelFlux (N := 2) 2 1 g (Fin.last 2) = 3 := by
    simp [lfVelFlux_apply, g]
    norm_num
  have hzeroth : trapQuad (N := 2) 1 (lfVelDiv 1 2 1 0 0 g) = 5 / 4 := by
    rw [trapQuad_lfVelDiv one_ne_zero, hF0, hF2]
    norm_num
  have hfirst :
      trapQuad (N := 2) 1 (fun j ↦ velNode (-1) 1 j * lfVelDiv 1 2 1 0 0 g j) = -11 / 4 := by
    rw [trapQuad_vel_mul_lfVelDiv one_ne_zero, hquad, hF0, hF2]
    simp [g, velNode_apply]
    norm_num
  exact ⟨hquad, hzeroth, hfirst⟩

end Witnesses

end NumericalAnalysis

