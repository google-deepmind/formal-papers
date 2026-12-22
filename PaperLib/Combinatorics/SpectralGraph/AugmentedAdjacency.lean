/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Augmented Normalized Adjacency Matrix and Connected-Component Eigenspace

Spectral theory of the self-loop augmented normalized adjacency matrix of a finite simple graph `G`
on `V` (Kipf–Welling / Oono–Suzuki):
`\tilde{A} = A + I`, `\tilde{D} = D + I`, `\tilde{G} = \tilde{D}^{-1/2} \tilde{A} \tilde{D}^{-1/2}`,
and `\tilde{\Delta} = I - \tilde{G}`:

1. **Augmented degree, adjacency, and normalized matrices**: `SimpleGraph.augDeg`,
   `SimpleGraph.augAdjMatrix`, `SimpleGraph.augDegMatrix`, `SimpleGraph.sqrtAugDegMatrix`,
   `SimpleGraph.invSqrtAugDegMatrix`, `SimpleGraph.augNormAdjMatrix`, and
   `SimpleGraph.augNormLapMatrix`, with explicit entries, symmetry, Hermitian property, and
   unconditional invertibility of `\tilde{D}^{1/2}`.
2. **Factorizations, quadratic forms, and `(-1, 1]` spectrum**: unconditional congruence
   `\tilde{\Delta} = \tilde{D}^{-1/2} L(G) \tilde{D}^{-1/2}` (from `\tilde{D} - \tilde{A} = L(G)`),
   positive semidefiniteness of `\tilde{\Delta}`, strict positive definiteness of `1 + \tilde{G}`,
   and strict spectral enclosure `-1 < \mu_i \le 1` for `SimpleGraph.augNormAdjEigenvalue`.
3. **Eigenspace `\ker(I - \tilde{G})` and nonnegative component basis**: characterization of
   `SimpleGraph.augNormAdjEigenspace`, construction of the nonnegative orthonormal basis
   `SimpleGraph.augComponentVec` indexed by `G.ConnectedComponent`, bundled
   `SimpleGraph.augComponentOrthonormalBasis`, multiplicity identity, and the connected-graph
   unique Perron-like eigenvector `SimpleGraph.augConstEigenvector`.
4. **Concrete examples**: explicit spectra and basis vectors on `Fin 1`, `K_2`, and
   `K_2 \sqcup K_1`.

## Main declarations

- `SimpleGraph.augDeg`, `SimpleGraph.augAdjMatrix`, `SimpleGraph.augDegMatrix`,
  `SimpleGraph.sqrtAugDegMatrix`, `SimpleGraph.invSqrtAugDegMatrix`,
  `SimpleGraph.augNormAdjMatrix`, `SimpleGraph.augNormLapMatrix`.
- `SimpleGraph.augNormLapMatrix_eq_invSqrtAugDegMatrix_mul_lapMatrix_mul`,
  `SimpleGraph.posSemidef_augNormLapMatrix`, `SimpleGraph.posDef_one_add_augNormAdjMatrix`,
  `SimpleGraph.augNormAdjEigenvalue`, `SimpleGraph.neg_one_lt_augNormAdjEigenvalue`,
  `SimpleGraph.augNormAdjEigenvalue_le_one`, `SimpleGraph.augNormAdjEigenvalue_zero_eq_one`.
- `SimpleGraph.augNormAdjEigenspace`, `SimpleGraph.mem_augNormAdjEigenspace_iff`,
  `SimpleGraph.componentIndicatorVec`, `SimpleGraph.augComponentVec`,
  `SimpleGraph.augComponentVec_nonneg`, `SimpleGraph.orthonormal_augComponentVec`,
  `SimpleGraph.span_range_augComponentVec_eq_augNormAdjEigenspace`,
  `SimpleGraph.augComponentOrthonormalBasis`,
  `SimpleGraph.finrank_augNormAdjEigenspace_eq_card_connectedComponent`,
  `SimpleGraph.card_filter_augNormAdjEigenvalue_eq_one`, `SimpleGraph.augConstEigenvector`.

## References

* Shih-Hsin Wang, Justin Baker, Cory Hauck, Bao Wang, *Learning to Control the Smoothness of
  Graph Convolutional Network Features*, arXiv:2410.14604 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Augmented Degree, Adjacency, and Normalized Operators -/

section AugDeg

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The self-loop augmented degree `deg_G(v) + 1` of a vertex `v`. -/
def augDeg (v : V) : ℕ :=
  G.degree v + 1

/-- Definitional expansion of `SimpleGraph.augDeg`. -/
theorem augDeg_def (v : V) : G.augDeg v = G.degree v + 1 := by rfl

/-- The augmented degree of every vertex is strictly positive. -/
theorem augDeg_pos (v : V) : 0 < G.augDeg v :=
  Nat.succ_pos _

end AugDeg

section AugAdjMatrix

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The self-loop augmented adjacency matrix `\tilde{A} = A + I` of `G` over `ℝ`. -/
def augAdjMatrix : Matrix V V ℝ :=
  G.adjMatrix ℝ + 1

/-- Definitional expansion of `SimpleGraph.augAdjMatrix`. -/
theorem augAdjMatrix_def : G.augAdjMatrix = G.adjMatrix ℝ + 1 := by rfl

@[simp, grind =]
theorem augAdjMatrix_apply (u v : V) :
    G.augAdjMatrix u v = if u = v ∨ G.Adj u v then 1 else 0 := by
  rw [augAdjMatrix_def, Matrix.add_apply, adjMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- Symmetry of `G.augAdjMatrix`. -/
theorem isSymm_augAdjMatrix : G.augAdjMatrix.IsSymm := by
  ext u v; simp [augAdjMatrix_apply, eq_comm, G.adj_comm]

/-- Hermitian property of `G.augAdjMatrix`. -/
theorem isHermitian_augAdjMatrix : G.augAdjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_augAdjMatrix]

end AugAdjMatrix

section AugOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The diagonal augmented degree matrix `\tilde{D} = D + I`. -/
def augDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.augDeg v : ℝ)

/-- Definitional expansion of `SimpleGraph.augDegMatrix`. -/
theorem augDegMatrix_def :
    G.augDegMatrix = Matrix.diagonal fun v ↦ (G.augDeg v : ℝ) := by rfl

@[simp, grind =]
theorem augDegMatrix_apply_self (v : V) :
    G.augDegMatrix v v = (G.degree v : ℝ) + 1 := by
  simp [augDegMatrix_def, augDeg_def]

@[simp, grind =]
theorem augDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    G.augDegMatrix u v = 0 := by
  simp [augDegMatrix_def, h]

/-- `G.augDegMatrix` equals `G.degMatrix ℝ + 1`. -/
theorem augDegMatrix_eq_degMatrix_add_one :
    G.augDegMatrix = G.degMatrix ℝ + 1 := by
  ext u v
  by_cases h : u = v <;> simp [degMatrix, h]

/-- The diagonal square-root augmented degree matrix `\tilde{D}^{1/2}`. -/
noncomputable def sqrtAugDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (G.augDeg v)

/-- Definitional expansion of `SimpleGraph.sqrtAugDegMatrix`. -/
theorem sqrtAugDegMatrix_def :
    G.sqrtAugDegMatrix = Matrix.diagonal fun v ↦ Real.sqrt (G.augDeg v) := by rfl

@[simp, grind =]
theorem sqrtAugDegMatrix_apply_self (v : V) :
    G.sqrtAugDegMatrix v v = Real.sqrt (G.augDeg v) := by
  simp [sqrtAugDegMatrix_def]

@[simp, grind =]
theorem sqrtAugDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    G.sqrtAugDegMatrix u v = 0 := by
  simp [sqrtAugDegMatrix_def, h]

@[simp, grind =]
theorem sqrtAugDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (G.sqrtAugDegMatrix *ᵥ x) v = Real.sqrt (G.augDeg v) * x v := by
  rw [sqrtAugDegMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `G.sqrtAugDegMatrix`. -/
theorem isSymm_sqrtAugDegMatrix : G.sqrtAugDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

/-- Hermitian property of `G.sqrtAugDegMatrix`. -/
theorem isHermitian_sqrtAugDegMatrix : G.sqrtAugDegMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

/-- The inverse square-root augmented degree matrix `\tilde{D}^{-1/2}`. -/
noncomputable def invSqrtAugDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (G.augDeg v))⁻¹

/-- Definitional expansion of `SimpleGraph.invSqrtAugDegMatrix`. -/
theorem invSqrtAugDegMatrix_def :
    G.invSqrtAugDegMatrix = Matrix.diagonal fun v ↦ (Real.sqrt (G.augDeg v))⁻¹ := by rfl

@[simp, grind =]
theorem invSqrtAugDegMatrix_apply_self (v : V) :
    G.invSqrtAugDegMatrix v v = (Real.sqrt (G.augDeg v))⁻¹ := by
  simp [invSqrtAugDegMatrix_def]

@[simp, grind =]
theorem invSqrtAugDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    G.invSqrtAugDegMatrix u v = 0 := by
  simp [invSqrtAugDegMatrix_def, h]

@[simp, grind =]
theorem invSqrtAugDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (G.invSqrtAugDegMatrix *ᵥ x) v = (Real.sqrt (G.augDeg v))⁻¹ * x v := by
  rw [invSqrtAugDegMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `G.invSqrtAugDegMatrix`. -/
theorem isSymm_invSqrtAugDegMatrix : G.invSqrtAugDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

/-- Hermitian property of `G.invSqrtAugDegMatrix`. -/
theorem isHermitian_invSqrtAugDegMatrix : G.invSqrtAugDegMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

/-- Unconditional identity `\tilde{D}^{1/2} \tilde{D}^{-1/2} = I`. -/
@[simp]
theorem sqrtAugDegMatrix_mul_invSqrtAugDegMatrix :
    G.sqrtAugDegMatrix * G.invSqrtAugDegMatrix = 1 := by
  rw [sqrtAugDegMatrix_def, invSqrtAugDegMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext v
  have hpos : (0 : ℝ) < Real.sqrt (G.augDeg v) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v))
  exact mul_inv_cancel₀ hpos.ne'

/-- Unconditional identity `\tilde{D}^{-1/2} \tilde{D}^{1/2} = I`. -/
@[simp]
theorem invSqrtAugDegMatrix_mul_sqrtAugDegMatrix :
    G.invSqrtAugDegMatrix * G.sqrtAugDegMatrix = 1 := by
  rw [invSqrtAugDegMatrix_def, sqrtAugDegMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext v
  have hpos : (0 : ℝ) < Real.sqrt (G.augDeg v) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v))
  exact inv_mul_cancel₀ hpos.ne'

/-- Squaring `G.sqrtAugDegMatrix` recovers `G.augDegMatrix`. -/
theorem sqrtAugDegMatrix_mul_self :
    G.sqrtAugDegMatrix * G.sqrtAugDegMatrix = G.augDegMatrix := by
  rw [sqrtAugDegMatrix_def, augDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  exact Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- The Kipf–Welling augmented normalized adjacency matrix
`\tilde{G} = \tilde{D}^{-1/2} \tilde{A} \tilde{D}^{-1/2}`. -/
noncomputable def augNormAdjMatrix : Matrix V V ℝ :=
  G.invSqrtAugDegMatrix * G.augAdjMatrix * G.invSqrtAugDegMatrix

/-- Definitional expansion of `SimpleGraph.augNormAdjMatrix`. -/
theorem augNormAdjMatrix_def :
    G.augNormAdjMatrix =
      G.invSqrtAugDegMatrix * G.augAdjMatrix * G.invSqrtAugDegMatrix := by rfl

@[simp, grind =]
theorem augNormAdjMatrix_apply_self (u : V) :
    G.augNormAdjMatrix u u = (G.augDeg u : ℝ)⁻¹ := by
  simp only [augNormAdjMatrix_def, invSqrtAugDegMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, augAdjMatrix_apply, true_or, ↓reduceIte, mul_one]
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem augNormAdjMatrix_apply_of_adj {u v : V} (h : G.Adj u v) :
    G.augNormAdjMatrix u v = (Real.sqrt ((G.augDeg u : ℝ) * G.augDeg v))⁻¹ := by
  simp only [augNormAdjMatrix_def, invSqrtAugDegMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, augAdjMatrix_apply, h, or_true, ↓reduceIte, mul_one]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_comm]

theorem augNormAdjMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.augNormAdjMatrix u v = 0 := by
  simp [augNormAdjMatrix_def, invSqrtAugDegMatrix_def, augAdjMatrix_apply, hne, hnadj]

/-- Symmetry of `G.augNormAdjMatrix`. -/
theorem isSymm_augNormAdjMatrix : G.augNormAdjMatrix.IsSymm := by
  rw [augNormAdjMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    G.isSymm_invSqrtAugDegMatrix.eq, G.isSymm_augAdjMatrix.eq, Matrix.mul_assoc]

/-- Hermitian property of `G.augNormAdjMatrix`. -/
theorem isHermitian_augNormAdjMatrix : G.augNormAdjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_augNormAdjMatrix]

/-- The augmented normalized Laplacian `\tilde{\Delta} = I - \tilde{G}`. -/
noncomputable def augNormLapMatrix : Matrix V V ℝ :=
  1 - G.augNormAdjMatrix

/-- Definitional expansion of `SimpleGraph.augNormLapMatrix`. -/
theorem augNormLapMatrix_def : G.augNormLapMatrix = 1 - G.augNormAdjMatrix := by rfl

/-- `G.augNormAdjMatrix + G.augNormLapMatrix = 1`. -/
theorem augNormAdjMatrix_add_augNormLapMatrix :
    G.augNormAdjMatrix + G.augNormLapMatrix = 1 := by
  rw [augNormLapMatrix_def, add_sub_cancel]

/-- Symmetry of `G.augNormLapMatrix`. -/
theorem isSymm_augNormLapMatrix : G.augNormLapMatrix.IsSymm := by
  rw [augNormLapMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    G.isSymm_augNormAdjMatrix.eq]

/-- Hermitian property of `G.augNormLapMatrix`. -/
theorem isHermitian_augNormLapMatrix : G.augNormLapMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_augNormLapMatrix]

end AugOperators

/-! ### 2. Factorizations, Quadratic Forms, and `(-1, 1]` Spectrum -/

section QuadraticAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cancellation of the `+ I` self-loops gives `\tilde{D} - \tilde{A} = L(G)`. -/
theorem augDegMatrix_sub_augAdjMatrix :
    G.augDegMatrix - G.augAdjMatrix = G.lapMatrix ℝ := by
  rw [augDegMatrix_eq_degMatrix_add_one, augAdjMatrix_def, lapMatrix]
  abel

/-- Unconditional congruence factorization
`\tilde{\Delta} = \tilde{D}^{-1/2} L(G) \tilde{D}^{-1/2}`. -/
theorem augNormLapMatrix_eq_invSqrtAugDegMatrix_mul_lapMatrix_mul :
    G.augNormLapMatrix = G.invSqrtAugDegMatrix * G.lapMatrix ℝ * G.invSqrtAugDegMatrix := by
  have h1 :
      G.invSqrtAugDegMatrix * G.augDegMatrix * G.invSqrtAugDegMatrix = (1 : Matrix V V ℝ) := by
    calc G.invSqrtAugDegMatrix * G.augDegMatrix * G.invSqrtAugDegMatrix
        = G.invSqrtAugDegMatrix * (G.sqrtAugDegMatrix * G.sqrtAugDegMatrix) *
            G.invSqrtAugDegMatrix := by rw [G.sqrtAugDegMatrix_mul_self]
      _ = (G.invSqrtAugDegMatrix * G.sqrtAugDegMatrix) *
            (G.sqrtAugDegMatrix * G.invSqrtAugDegMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [G.invSqrtAugDegMatrix_mul_sqrtAugDegMatrix,
            G.sqrtAugDegMatrix_mul_invSqrtAugDegMatrix, Matrix.one_mul]
  calc G.augNormLapMatrix
      = 1 - G.invSqrtAugDegMatrix * G.augAdjMatrix * G.invSqrtAugDegMatrix := by
        rw [augNormLapMatrix_def, augNormAdjMatrix_def]
    _ = G.invSqrtAugDegMatrix * G.augDegMatrix * G.invSqrtAugDegMatrix -
          G.invSqrtAugDegMatrix * G.augAdjMatrix * G.invSqrtAugDegMatrix := by rw [h1]
    _ = G.invSqrtAugDegMatrix * (G.augDegMatrix - G.augAdjMatrix) * G.invSqrtAugDegMatrix := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = G.invSqrtAugDegMatrix * G.lapMatrix ℝ * G.invSqrtAugDegMatrix := by
        rw [G.augDegMatrix_sub_augAdjMatrix]

/-- Inverse congruence `\tilde{D}^{1/2} \tilde{\Delta} \tilde{D}^{1/2} = L(G)`. -/
theorem sqrtAugDegMatrix_mul_augNormLapMatrix_mul_sqrtAugDegMatrix :
    G.sqrtAugDegMatrix * G.augNormLapMatrix * G.sqrtAugDegMatrix = G.lapMatrix ℝ := by
  rw [G.augNormLapMatrix_eq_invSqrtAugDegMatrix_mul_lapMatrix_mul]
  calc G.sqrtAugDegMatrix *
        (G.invSqrtAugDegMatrix * G.lapMatrix ℝ * G.invSqrtAugDegMatrix) *
        G.sqrtAugDegMatrix
      = (G.sqrtAugDegMatrix * G.invSqrtAugDegMatrix) *
          (G.lapMatrix ℝ * (G.invSqrtAugDegMatrix * G.sqrtAugDegMatrix)) := by
        simp only [Matrix.mul_assoc]
    _ = G.lapMatrix ℝ := by
        rw [G.sqrtAugDegMatrix_mul_invSqrtAugDegMatrix,
          G.invSqrtAugDegMatrix_mul_sqrtAugDegMatrix, Matrix.one_mul, Matrix.mul_one]

/-- Half-sum quadratic-form identity for `G.augNormLapMatrix`. -/
theorem dotProduct_augNormLapMatrix_mulVec_eq_half_sum (y : V → ℝ) :
    dotProduct y (G.augNormLapMatrix *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then
          (y u / Real.sqrt (G.augDeg u) - y v / Real.sqrt (G.augDeg v)) ^ 2
        else 0 := by
  have hquad :
      dotProduct y (G.augNormLapMatrix *ᵥ y) =
        dotProduct (G.invSqrtAugDegMatrix *ᵥ y)
          (G.lapMatrix ℝ *ᵥ (G.invSqrtAugDegMatrix *ᵥ y)) := by
    rw [G.augNormLapMatrix_eq_invSqrtAugDegMatrix_mul_lapMatrix_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show y ᵥ* G.invSqrtAugDegMatrix = G.invSqrtAugDegMatrix *ᵥ y by
        rw [← Matrix.vecMul_transpose, G.isSymm_invSqrtAugDegMatrix.eq]]
  rw [hquad, G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [invSqrtAugDegMatrix_mulVec_apply, div_eq_inv_mul]

/-- The augmented normalized Laplacian `G.augNormLapMatrix` is positive semidefinite. -/
theorem posSemidef_augNormLapMatrix : G.augNormLapMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.isHermitian_augNormLapMatrix fun y ↦ ?_
  rw [star_trivial, G.dotProduct_augNormLapMatrix_mulVec_eq_half_sum]
  positivity

/-- Vanishing of the quadratic form of `G.augNormLapMatrix`. -/
theorem dotProduct_augNormLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    dotProduct y (G.augNormLapMatrix *ᵥ y) = 0 ↔
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.augDeg u) = y v / Real.sqrt (G.augDeg v) := by
  rw [G.dotProduct_augNormLapMatrix_mulVec_eq_half_sum]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg, sub_eq_zero]

/-- Kernel characterization of `G.augNormLapMatrix`. -/
theorem augNormLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    G.augNormLapMatrix *ᵥ y = 0 ↔
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.augDeg u) = y v / Real.sqrt (G.augDeg v) := by
  rw [← G.posSemidef_augNormLapMatrix.toLinearMap₂'_zero_iff, star_trivial,
    Matrix.toLinearMap₂'_apply', G.dotProduct_augNormLapMatrix_mulVec_eq_zero_iff]

/-- Quadratic-form identity for `1 + \tilde{G}`:
`yᵀ (1 + \tilde{G}) y = 2 ∑_u (y_u / √\tilde{d}_u)^2 +`
`2⁻¹ ∑_{u~v} (y_u / √\tilde{d}_u + y_v / √\tilde{d}_v)^2`. -/
theorem dotProduct_one_add_augNormAdjMatrix_mulVec_eq (y : V → ℝ) :
    let x : V → ℝ := G.invSqrtAugDegMatrix *ᵥ y
    dotProduct y ((1 + G.augNormAdjMatrix) *ᵥ y) =
      2 * (x ⬝ᵥ x) +
        2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u + x v) ^ 2 else 0 := by
  intro x
  have hsplit : dotProduct y ((1 + G.augNormAdjMatrix) *ᵥ y) =
      2 * (y ⬝ᵥ y) - dotProduct y (G.augNormLapMatrix *ᵥ y) := by
    rw [augNormLapMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub]
    ring
  have hy_norm : y ⬝ᵥ y = (x ⬝ᵥ x) + ∑ u : V, (G.degree u : ℝ) * x u ^ 2 := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpos : (0 : ℝ) < G.augDeg u := Nat.cast_pos.mpr (G.augDeg_pos u)
    have hsq : Real.sqrt (G.augDeg u) ^ 2 = G.augDeg u := Real.sq_sqrt hpos.le
    have hxu : x u = (Real.sqrt (G.augDeg u))⁻¹ * y u := G.invSqrtAugDegMatrix_mulVec_apply y u
    have hsq_x : (G.augDeg u : ℝ) * x u ^ 2 = y u ^ 2 := by
      rw [hxu, mul_pow, inv_pow, hsq, mul_inv_cancel_left₀ hpos.ne']
    rw [augDeg_def, Nat.cast_add, Nat.cast_one] at hsq_x
    linarith [sq (y u), sq (x u)]
  have hdeg_edge :
      2 * ∑ u : V, (G.degree u : ℝ) * x u ^ 2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0 := by
    have h1 : ∀ u : V, (G.degree u : ℝ) * x u ^ 2 =
        ∑ v : V, if G.Adj u v then x u ^ 2 else 0 := fun u ↦ by
      rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then x v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then x u ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm]
    have h3 : ∑ u : V, ∑ v : V, (if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 else 0) +
          ∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    simp only [h1]
    rw [h3, h2]
    ring
  have hlap : dotProduct y (G.augNormLapMatrix *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
    rw [G.dotProduct_augNormLapMatrix_mulVec_eq_half_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [x, invSqrtAugDegMatrix_mulVec_apply, div_eq_inv_mul, mul_comm]
  rw [hsplit, hy_norm, mul_add, hdeg_edge, hlap]
  have hdiff :
      (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) -
        2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u + x v) ^ 2 else 0 := by
    rw [show ∑ u : V, ∑ v : V, (if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
        2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * (x u ^ 2 + x v ^ 2) else 0) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Strict positive definiteness of `1 + \tilde{G}` for every finite simple graph. -/
theorem posDef_one_add_augNormAdjMatrix : (1 + G.augNormAdjMatrix).PosDef := by
  have hHerm : (1 + G.augNormAdjMatrix).IsHermitian :=
    Matrix.isHermitian_one.add G.isHermitian_augNormAdjMatrix
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun y hy ↦ ?_
  rw [star_trivial, G.dotProduct_one_add_augNormAdjMatrix_mulVec_eq]
  set x : V → ℝ := G.invSqrtAugDegMatrix *ᵥ y
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy
    calc y = (G.sqrtAugDegMatrix * G.invSqrtAugDegMatrix) *ᵥ y := by
          rw [G.sqrtAugDegMatrix_mul_invSqrtAugDegMatrix, Matrix.one_mulVec]
      _ = G.sqrtAugDegMatrix *ᵥ x := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hx0, Matrix.mulVec_zero]
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  have hxx : 0 < x ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hv₀⟩
  have hsum_nn : 0 ≤ 2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u + x v) ^ 2 else 0 := by
    positivity
  linarith

/-- Decreasingly sorted eigenvalues `\lambda_0 \ge \dots \ge \lambda_{|V|-1}` of
`G.augNormAdjMatrix`. -/
noncomputable def augNormAdjEigenvalue (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_augNormAdjMatrix.eigenvalues₀ i

/-- Definitional expansion of `SimpleGraph.augNormAdjEigenvalue`. -/
theorem augNormAdjEigenvalue_def (i : Fin (Fintype.card V)) :
    G.augNormAdjEigenvalue i = G.isHermitian_augNormAdjMatrix.eigenvalues₀ i := by rfl

/-- `G.augNormAdjEigenvalue` is antitone (nonincreasing). -/
theorem augNormAdjEigenvalue_antitone : Antitone G.augNormAdjEigenvalue :=
  G.isHermitian_augNormAdjMatrix.eigenvalues₀_antitone

/-- Every eigenvalue of `G.augNormAdjMatrix` is strictly greater than `-1`. -/
theorem neg_one_lt_augNormAdjEigenvalue (i : Fin (Fintype.card V)) :
    -1 < G.augNormAdjEigenvalue i := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := G.isHermitian_augNormAdjMatrix.eigenvectorBasis
  have heig : G.augNormAdjMatrix *ᵥ ⇑(b j) = G.augNormAdjEigenvalue i • ⇑(b j) := by
    rw [augNormAdjEigenvalue_def,
      ← G.isHermitian_augNormAdjMatrix.eigenvalues_apply_equivOfCardEq i]
    exact G.isHermitian_augNormAdjMatrix.mulVec_eigenvectorBasis j
  have hne : (⇑(b j) : V → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    have hb0 : b j = 0 := PiLp.ext fun v ↦ congrFun h0 v
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hpos : 0 < dotProduct (⇑(b j)) ((1 + G.augNormAdjMatrix) *ᵥ ⇑(b j)) := by
    have h := G.posDef_one_add_augNormAdjMatrix.dotProduct_mulVec_pos hne
    simpa [star_trivial] using h
  have hnorm_b : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : ⟪b j, b j⟫_ℝ = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have heq : dotProduct (⇑(b j)) ((1 + G.augNormAdjMatrix) *ᵥ ⇑(b j)) =
      1 + G.augNormAdjEigenvalue i := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, heig, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hnorm_b, mul_one]
  linarith

/-- Every eigenvalue of `G.augNormAdjMatrix` is at most `1`. -/
theorem augNormAdjEigenvalue_le_one (i : Fin (Fintype.card V)) :
    G.augNormAdjEigenvalue i ≤ 1 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := G.isHermitian_augNormAdjMatrix.eigenvectorBasis
  have heig : G.augNormAdjMatrix *ᵥ ⇑(b j) = G.augNormAdjEigenvalue i • ⇑(b j) := by
    rw [augNormAdjEigenvalue_def,
      ← G.isHermitian_augNormAdjMatrix.eigenvalues_apply_equivOfCardEq i]
    exact G.isHermitian_augNormAdjMatrix.mulVec_eigenvectorBasis j
  have hnonneg : 0 ≤ dotProduct (⇑(b j)) (G.augNormLapMatrix *ᵥ ⇑(b j)) := by
    have h := G.posSemidef_augNormLapMatrix.dotProduct_mulVec_nonneg (⇑(b j))
    simpa [star_trivial] using h
  have hnorm_b : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : ⟪b j, b j⟫_ℝ = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have heq : dotProduct (⇑(b j)) (G.augNormLapMatrix *ᵥ ⇑(b j)) =
      1 - G.augNormAdjEigenvalue i := by
    rw [augNormLapMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hnorm_b, mul_one]
  linarith

end QuadraticAndSpectrum

/-! ### 3. The Eigenvalue-1 Eigenspace and Nonnegative Component Basis -/

section Indicator

variable {V : Type*} (G : SimpleGraph V)

/-- The indicator vector `u_C : V → ℝ` of a connected component `C : G.ConnectedComponent`. -/
noncomputable def componentIndicatorVec (C : G.ConnectedComponent) : V → ℝ :=
  let _ := Classical.decEq G.ConnectedComponent
  fun v ↦ if G.connectedComponentMk v = C then 1 else 0

/-- Definitional expansion of `SimpleGraph.componentIndicatorVec`. -/
theorem componentIndicatorVec_def (C : G.ConnectedComponent) :
    G.componentIndicatorVec C =
      let _ := Classical.decEq G.ConnectedComponent
      fun v ↦ if G.connectedComponentMk v = C then 1 else 0 := by rfl

/-- Evaluation of `G.componentIndicatorVec C` at a vertex `v`. -/
theorem componentIndicatorVec_apply (C : G.ConnectedComponent) (v : V) :
    G.componentIndicatorVec C v =
      let _ := Classical.decEq G.ConnectedComponent
      if G.connectedComponentMk v = C then 1 else 0 := by rfl

/-- Evaluation of `G.componentIndicatorVec C` on a vertex inside component `C`. -/
theorem componentIndicatorVec_apply_of_eq {C : G.ConnectedComponent} {v : V}
    (hv : G.connectedComponentMk v = C) :
    G.componentIndicatorVec C v = 1 := by
  classical simp [componentIndicatorVec_apply, hv]

/-- Evaluation of `G.componentIndicatorVec C` on a vertex outside component `C`. -/
theorem componentIndicatorVec_apply_of_ne {C : G.ConnectedComponent} {v : V}
    (hv : G.connectedComponentMk v ≠ C) :
    G.componentIndicatorVec C v = 0 := by
  classical simp [componentIndicatorVec_apply, hv]

end Indicator

section ComponentVectors

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total augmented degree `\sum_{v \in C} \tilde{d}_v` of a connected component `C`. -/
noncomputable def componentAugDegSum (C : G.ConnectedComponent) : ℝ :=
  let _ := Classical.decEq G.ConnectedComponent
  ∑ v : V, if G.connectedComponentMk v = C then (G.augDeg v : ℝ) else 0

/-- Definitional expansion of `SimpleGraph.componentAugDegSum`. -/
theorem componentAugDegSum_def (C : G.ConnectedComponent) :
    G.componentAugDegSum C =
      let _ := Classical.decEq G.ConnectedComponent
      ∑ v : V, if G.connectedComponentMk v = C then (G.augDeg v : ℝ) else 0 := by rfl

/-- Every connected component has strictly positive total augmented degree. -/
theorem componentAugDegSum_pos (C : G.ConnectedComponent) : 0 < G.componentAugDegSum C := by
  classical
  obtain ⟨v₀, hv₀⟩ := C.exists_rep
  have hv0 : G.connectedComponentMk v₀ = C := hv₀
  rw [componentAugDegSum_def]
  refine Finset.sum_pos' (fun v _ ↦ by split_ifs <;> positivity) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  simp only [hv0, ↓reduceIte]
  exact Nat.cast_pos.mpr (G.augDeg_pos v₀)

/-- The normalized nonnegative eigenvector `\tilde{D}^{1/2} u_C / \|\tilde{D}^{1/2} u_C\|`
associated with connected component `C`. -/
noncomputable def augComponentVec (C : G.ConnectedComponent) : EuclideanSpace ℝ V :=
  let _ := Classical.decEq G.ConnectedComponent
  WithLp.toLp 2 fun v ↦
    if G.connectedComponentMk v = C then
      Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C)
    else 0

/-- Definitional expansion of `SimpleGraph.augComponentVec`. -/
theorem augComponentVec_def (C : G.ConnectedComponent) :
    G.augComponentVec C =
      let _ := Classical.decEq G.ConnectedComponent
      WithLp.toLp 2 fun v ↦
        if G.connectedComponentMk v = C then
          Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C)
        else 0 := by rfl

/-- Evaluation of `G.augComponentVec C` at a vertex `v`. -/
theorem augComponentVec_apply (C : G.ConnectedComponent) (v : V) :
    G.augComponentVec C v =
      let _ := Classical.decEq G.ConnectedComponent
      if G.connectedComponentMk v = C then
        Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C)
      else 0 := by rfl

/-- Evaluation of `G.augComponentVec C` on a vertex inside component `C`. -/
theorem augComponentVec_apply_of_eq {C : G.ConnectedComponent} {v : V}
    (hv : G.connectedComponentMk v = C) :
    G.augComponentVec C v = Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C) := by
  classical simp [augComponentVec_apply, hv]

/-- Evaluation of `G.augComponentVec C` on a vertex outside component `C`. -/
theorem augComponentVec_apply_of_ne {C : G.ConnectedComponent} {v : V}
    (hv : G.connectedComponentMk v ≠ C) :
    G.augComponentVec C v = 0 := by
  classical simp [augComponentVec_apply, hv]

/-- Every coordinate of `G.augComponentVec C` is nonnegative. -/
theorem augComponentVec_nonneg (C : G.ConnectedComponent) (v : V) :
    0 ≤ G.augComponentVec C v := by
  classical
  rw [augComponentVec_apply]
  split_ifs <;> positivity

/-- On vertices belonging to component `C`, `G.augComponentVec C` is strictly positive. -/
theorem augComponentVec_pos_of_mem {C : G.ConnectedComponent} {v : V}
    (hv : G.connectedComponentMk v = C) :
    0 < G.augComponentVec C v := by
  rw [G.augComponentVec_apply_of_eq hv]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v)))
    (Real.sqrt_pos.mpr (G.componentAugDegSum_pos C))

/-- The family `G.augComponentVec` is orthonormal in `EuclideanSpace ℝ V`. -/
theorem orthonormal_augComponentVec : Orthonormal ℝ G.augComponentVec := by
  classical
  refine ⟨fun C₁ ↦ ?_, fun C₁ C₂ hC ↦ ?_⟩
  · have hsq : ‖G.augComponentVec C₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, augComponentVec_apply]
      have hsum : (∑ v : V,
          (if G.connectedComponentMk v = C₁ then
            Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C₁) else 0) *
          (if G.connectedComponentMk v = C₁ then
            Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C₁) else 0)) =
          (∑ v : V, if G.connectedComponentMk v = C₁ then (G.augDeg v : ℝ) else 0) /
            G.componentAugDegSum C₁ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs
        · rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Real.mul_self_sqrt (G.componentAugDegSum_pos C₁).le]
        · simp
      rw [hsum, ← componentAugDegSum_def, div_self (G.componentAugDegSum_pos C₁).ne']
    nlinarith [norm_nonneg (G.augComponentVec C₁)]
  · dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, augComponentVec_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv₁ : G.connectedComponentMk v = C₁
    · simp [hv₁, hC]
    · simp only [hv₁, ↓reduceIte, mul_zero]

/-- On any graph with `[Nonempty V]`, the canonical unit eigenvector
`v ↦ √(augDeg v) / √(∑ w, augDeg w)`. -/
noncomputable def augConstEigenvector : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v ↦
    Real.sqrt (G.augDeg v) / Real.sqrt (∑ w : V, (G.augDeg w : ℝ))

/-- Definitional expansion of `SimpleGraph.augConstEigenvector`. -/
theorem augConstEigenvector_def :
    G.augConstEigenvector =
      WithLp.toLp 2 fun v ↦
        Real.sqrt (G.augDeg v) / Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) := by rfl

@[simp, grind =]
theorem augConstEigenvector_apply (v : V) :
    G.augConstEigenvector v =
      Real.sqrt (G.augDeg v) / Real.sqrt (∑ w : V, (G.augDeg w : ℝ)) := by rfl

/-- Total augmented degree sum `∑ w, (G.augDeg w : ℝ)` is positive for nonempty graphs. -/
theorem sum_augDeg_pos [Nonempty V] : 0 < ∑ w : V, (G.augDeg w : ℝ) :=
  Finset.sum_pos (fun w _ ↦ Nat.cast_pos.mpr (G.augDeg_pos w)) Finset.univ_nonempty

/-- Every entry of `G.augConstEigenvector` is strictly positive on nonempty graphs. -/
theorem augConstEigenvector_pos [Nonempty V] (v : V) : 0 < G.augConstEigenvector v := by
  rw [augConstEigenvector_apply]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v)))
    (Real.sqrt_pos.mpr G.sum_augDeg_pos)

/-- `G.augConstEigenvector` has unit Euclidean norm on nonempty graphs. -/
theorem norm_augConstEigenvector [Nonempty V] : ‖G.augConstEigenvector‖ = 1 := by
  have hsq : ‖G.augConstEigenvector‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, augConstEigenvector_apply, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt G.sum_augDeg_pos.le, ← Finset.sum_div]
    exact div_self G.sum_augDeg_pos.ne'
  nlinarith [norm_nonneg G.augConstEigenvector]

end ComponentVectors

/-- On a connected graph, `G.augComponentVec C` equals `G.augConstEigenvector` for every `C`. -/
theorem Connected.augComponentVec_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (C : G.ConnectedComponent) :
    G.augComponentVec C = G.augConstEigenvector := by
  classical
  have hmk : ∀ v : V, G.connectedComponentMk v = C := by
    obtain ⟨v₀, rfl⟩ := C.exists_rep
    exact fun v ↦ ConnectedComponent.sound (hconn v v₀)
  ext v
  simp only [augComponentVec_apply, augConstEigenvector_apply, componentAugDegSum_def]
  simp [hmk]

section EigenspaceAndBasis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The eigenspace `\mathcal{M} = \ker(I - \tilde{G}) \subseteq \mathbb{R}^V` associated with
eigenvalue `1` of `G.augNormAdjMatrix`. -/
noncomputable def augNormAdjEigenspace : Submodule ℝ (EuclideanSpace ℝ V) :=
  LinearMap.ker (Matrix.toEuclideanLin G.augNormLapMatrix)

/-- Definitional expansion of `SimpleGraph.augNormAdjEigenspace`. -/
theorem augNormAdjEigenspace_def :
    G.augNormAdjEigenspace = LinearMap.ker (Matrix.toEuclideanLin G.augNormLapMatrix) := by rfl

/-- Membership in `G.augNormAdjEigenspace` is equivalent to being a `1`-eigenvector of
`G.augNormAdjMatrix`. -/
@[simp, grind =]
theorem mem_augNormAdjEigenspace_iff (y : EuclideanSpace ℝ V) :
    y ∈ G.augNormAdjEigenspace ↔ G.augNormAdjMatrix *ᵥ ⇑y = ⇑y := by
  rw [augNormAdjEigenspace_def, LinearMap.mem_ker, Matrix.toLpLin_apply,
    G.augNormLapMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hsub : WithLp.toLp 2 (⇑y - G.augNormAdjMatrix *ᵥ ⇑y) = 0 ↔
      G.augNormAdjMatrix *ᵥ ⇑y = ⇑y := by
    constructor
    · intro h
      have h' : ⇑y - G.augNormAdjMatrix *ᵥ ⇑y = 0 := congrArg WithLp.ofLp h
      exact (sub_eq_zero.mp h').symm
    · intro h
      exact WithLp.ofLp_injective 2 (by simp [h])
  exact hsub

/-- Edgewise characterization of `G.augNormAdjEigenspace`. -/
theorem mem_augNormAdjEigenspace_iff_forall_adj (y : EuclideanSpace ℝ V) :
    y ∈ G.augNormAdjEigenspace ↔
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.augDeg u) = y v / Real.sqrt (G.augDeg v) := by
  rw [augNormAdjEigenspace_def, LinearMap.mem_ker, Matrix.toLpLin_apply,
    ← G.augNormLapMatrix_mulVec_eq_zero_iff ⇑y]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 (by simpa using h)⟩

/-- `G.augNormAdjEigenspace` coincides with `Module.End.eigenspace` at `1`. -/
theorem augNormAdjEigenspace_eq_eigenspace :
    G.augNormAdjEigenspace =
      Module.End.eigenspace (Matrix.toEuclideanLin G.augNormAdjMatrix) 1 := by
  ext y
  rw [G.mem_augNormAdjEigenspace_iff, Module.End.mem_eigenspace_iff, one_smul,
    Matrix.toLpLin_apply]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (by simpa using h), fun h ↦ congrArg WithLp.ofLp h⟩

/-- The scaled formula `(‖\tilde{D}^{1/2} u_C‖)⁻¹ • (\tilde{D}^{1/2} *ᵥ u_C)` matches
`G.augComponentVec C`. -/
theorem augComponentVec_eq_inv_norm_smul (C : G.ConnectedComponent) :
    let w : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (G.sqrtAugDegMatrix *ᵥ G.componentIndicatorVec C)
    G.augComponentVec C = (‖w‖⁻¹) • w := by
  classical
  intro w
  have hw_sq : ‖w‖ ^ 2 = G.componentAugDegSum C := by
    rw [EuclideanSpace.norm_sq_eq, componentAugDegSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [w, Real.norm_eq_abs, sq_abs, sqrtAugDegMatrix_mulVec_apply,
      componentIndicatorVec_apply]
    split_ifs
    · rw [mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  have hnorm : ‖w‖ = Real.sqrt (G.componentAugDegSum C) := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  ext v
  simp only [augComponentVec_apply, PiLp.smul_apply, smul_eq_mul, w,
    sqrtAugDegMatrix_mulVec_apply, componentIndicatorVec_apply, hnorm]
  split_ifs <;> ring

/-- Every `G.augComponentVec C` lies in `G.augNormAdjEigenspace`. -/
theorem augComponentVec_mem_augNormAdjEigenspace (C : G.ConnectedComponent) :
    G.augComponentVec C ∈ G.augNormAdjEigenspace := by
  classical
  rw [G.mem_augNormAdjEigenspace_iff_forall_adj]
  intro u v hadj
  have hmk : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound hadj.reachable
  have hu_pos : Real.sqrt (G.augDeg u) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos u))).ne'
  have hv_pos : Real.sqrt (G.augDeg v) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v))).ne'
  simp only [augComponentVec_apply]
  rw [hmk]
  split_ifs with hC
  · field_simp [hu_pos, hv_pos]
  · simp

/-- Every vector in `G.augNormAdjEigenspace` expands in the `G.augComponentVec` basis. -/
theorem eq_sum_inner_augComponentVec_of_mem {y : EuclideanSpace ℝ V}
    (hy : y ∈ G.augNormAdjEigenspace) :
    y = ∑ C : G.ConnectedComponent, ⟪G.augComponentVec C, y⟫_ℝ • G.augComponentVec C := by
  classical
  have hadj := (G.mem_augNormAdjEigenspace_iff_forall_adj y).mp hy
  have hreach : ∀ {u v : V}, G.Reachable u v →
      y u / Real.sqrt (G.augDeg u) = y v / Real.sqrt (G.augDeg v) := by
    intro u v huv
    obtain ⟨w⟩ := huv
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj a b hab).trans ih
  let val : G.ConnectedComponent → ℝ :=
    Quot.lift (fun v ↦ y v / Real.sqrt (G.augDeg v)) fun u v huv ↦ hreach huv
  have hval : ∀ v : V, y v = val (G.connectedComponentMk v) * Real.sqrt (G.augDeg v) := fun v ↦ by
    change y v = (y v / Real.sqrt (G.augDeg v)) * Real.sqrt (G.augDeg v)
    have hpos : Real.sqrt (G.augDeg v) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.augDeg_pos v))).ne'
    exact (div_mul_cancel₀ _ hpos).symm
  have hcoeff : ∀ C : G.ConnectedComponent,
      ⟪G.augComponentVec C, y⟫_ℝ = val C * Real.sqrt (G.componentAugDegSum C) := fun C ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, augComponentVec_apply]
    have hterm : ∀ v : V,
        (y v) * (if G.connectedComponentMk v = C then
          Real.sqrt (G.augDeg v) / Real.sqrt (G.componentAugDegSum C) else 0) =
        if G.connectedComponentMk v = C then
          val C * (G.augDeg v : ℝ) / Real.sqrt (G.componentAugDegSum C) else 0 := fun v ↦ by
      split_ifs with hv
      · rw [hval v, hv, mul_div_assoc', mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_filter, ← componentAugDegSum_def]
    have hpos := G.componentAugDegSum_pos C
    calc val C * G.componentAugDegSum C * (Real.sqrt (G.componentAugDegSum C))⁻¹
        = val C * (Real.sqrt (G.componentAugDegSum C) * Real.sqrt (G.componentAugDegSum C)) *
            (Real.sqrt (G.componentAugDegSum C))⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = val C * Real.sqrt (G.componentAugDegSum C) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]
  have hsum_apply : ∀ (s : Finset G.ConnectedComponent)
      (f : G.ConnectedComponent → EuclideanSpace ℝ V) (v : V),
      (∑ C ∈ s, f C) v = ∑ C ∈ s, f C v := by
    intro s f v
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  ext v
  rw [hsum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, hcoeff, augComponentVec_apply]
  rw [Finset.sum_eq_single (G.connectedComponentMk v)]
  · simp only [↓reduceIte, hval v]
    have hpos : Real.sqrt (G.componentAugDegSum (G.connectedComponentMk v)) ≠ 0 :=
      (Real.sqrt_pos.mpr (G.componentAugDegSum_pos _)).ne'
    field_simp [hpos]
  · intro C _ hCne
    simp [Ne.symm hCne]
  · intro hv
    exact absurd (Finset.mem_univ _) hv

/-- The span of `G.augComponentVec` equals `G.augNormAdjEigenspace`. -/
theorem span_range_augComponentVec_eq_augNormAdjEigenspace :
    Submodule.span ℝ (Set.range G.augComponentVec) = G.augNormAdjEigenspace := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact G.augComponentVec_mem_augNormAdjEigenspace C
  · intro y hy
    rw [G.eq_sum_inner_augComponentVec_of_mem hy]
    exact Submodule.sum_mem _ fun C _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)

/-- Canonical nonnegative orthonormal basis of `G.augNormAdjEigenspace` indexed by
`G.ConnectedComponent`. -/
noncomputable def augComponentOrthonormalBasis :
    OrthonormalBasis G.ConnectedComponent ℝ G.augNormAdjEigenspace :=
  let v : G.ConnectedComponent → G.augNormAdjEigenspace :=
    fun C ↦ ⟨G.augComponentVec C, G.augComponentVec_mem_augNormAdjEigenspace C⟩
  have hv_ortho : Orthonormal ℝ v :=
    ⟨fun C ↦ G.orthonormal_augComponentVec.1 C,
      fun _ _ h ↦ G.orthonormal_augComponentVec.2 h⟩
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro y _
    have hy := G.eq_sum_inner_augComponentVec_of_mem y.property
    have hy' : y = ∑ C : G.ConnectedComponent, ⟪v C, y⟫_ℝ • v C := by
      ext u
      have hcongr := congrArg (fun x : EuclideanSpace ℝ V ↦ x u) hy
      simpa [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hcongr
    rw [hy']
    exact Submodule.sum_mem _ fun C _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  OrthonormalBasis.mk hv_ortho hv_span

@[simp]
theorem augComponentOrthonormalBasis_apply (C : G.ConnectedComponent) :
    ((G.augComponentOrthonormalBasis C : G.augNormAdjEigenspace) : EuclideanSpace ℝ V) =
      G.augComponentVec C := by
  have h : ⇑G.augComponentOrthonormalBasis =
      fun C' : G.ConnectedComponent ↦
        (⟨G.augComponentVec C', G.augComponentVec_mem_augNormAdjEigenspace C'⟩ :
          G.augNormAdjEigenspace) := by
    delta augComponentOrthonormalBasis
    exact OrthonormalBasis.coe_mk _ _
  exact congrArg Subtype.val (congrFun h C)

/-- Dimension of `G.augNormAdjEigenspace` equals `Fintype.card G.ConnectedComponent`. -/
theorem finrank_augNormAdjEigenspace_eq_card_connectedComponent :
    Module.finrank ℝ G.augNormAdjEigenspace = Fintype.card G.ConnectedComponent := by
  classical
  exact Module.finrank_eq_card_basis G.augComponentOrthonormalBasis.toBasis

/-- Number of `1`-eigenvalues of `G.augNormAdjMatrix` equals `Fintype.card G.ConnectedComponent`. -/
theorem card_filter_augNormAdjEigenvalue_eq_one :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i = 1).card =
      Fintype.card G.ConnectedComponent := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin G.augNormAdjMatrix
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_augNormAdjMatrix
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) 1
  rw [← G.augNormAdjEigenspace_eq_eigenspace,
    G.finrank_augNormAdjEigenspace_eq_card_connectedComponent] at hcard
  exact hcard

/-- On any nonempty finite graph, the largest eigenvalue `\lambda_0` of `G.augNormAdjMatrix`
is `1`. -/
theorem augNormAdjEigenvalue_zero_eq_one [Nonempty V] :
    G.augNormAdjEigenvalue ⟨0, Fintype.card_pos⟩ = 1 := by
  have hne : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.augNormAdjEigenvalue i = 1).Nonempty := by
    rw [← Finset.card_pos, G.card_filter_augNormAdjEigenvalue_eq_one]
    exact Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_filter] at hi
  refine le_antisymm (G.augNormAdjEigenvalue_le_one _) ?_
  rw [← hi.2]
  exact G.augNormAdjEigenvalue_antitone (Nat.zero_le i.val)

end EigenspaceAndBasis

/-! ### 4. Connected-Graph Specialization and Concrete Examples -/

section ConnectedAndWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph, `G.augNormAdjEigenspace = Submodule.span ℝ {G.augConstEigenvector}`. -/
theorem Connected.augNormAdjEigenspace_eq_span (hconn : G.Connected) :
    G.augNormAdjEigenspace = Submodule.span ℝ {G.augConstEigenvector} := by
  have hne : Nonempty V := hconn.nonempty
  let C₀ : G.ConnectedComponent := G.connectedComponentMk (Classical.arbitrary V)
  rw [← G.span_range_augComponentVec_eq_augNormAdjEigenspace]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ hC ▸ hconn.augComponentVec_eq C,
    fun hx ↦ ⟨C₀, hx ▸ hconn.augComponentVec_eq C₀⟩⟩

/-- Connected graphs have `1` as a simple eigenvalue: `dim \mathcal{M} = 1`. -/
theorem Connected.finrank_augNormAdjEigenspace (hconn : G.Connected) :
    Module.finrank ℝ G.augNormAdjEigenspace = 1 := by
  rw [G.finrank_augNormAdjEigenspace_eq_card_connectedComponent,
    ← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hconn]

/-- On a connected graph with `|V| \ge 2`, the second largest eigenvalue is strictly less
than `1`. -/
theorem Connected.augNormAdjEigenvalue_one_lt_one (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.augNormAdjEigenvalue ⟨1, hcard⟩ < 1 := by
  refine (G.augNormAdjEigenvalue_le_one _).lt_of_ne fun h1 ↦ ?_
  have hsub : ({⟨0, by omega⟩, ⟨1, hcard⟩} : Finset (Fin (Fintype.card V))) ⊆
      Finset.univ.filter fun i ↦ G.augNormAdjEigenvalue i = 1 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · have hne : Nonempty V := hconn.nonempty
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.augNormAdjEigenvalue_zero_eq_one⟩
    · rw [Finset.mem_singleton.mp hi1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hge : 2 ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.augNormAdjEigenvalue i = 1).card := by
    have hpair : ({⟨0, by omega⟩, ⟨1, hcard⟩} : Finset (Fin (Fintype.card V))).card = 2 :=
      Finset.card_pair (by simp)
    exact hpair ▸ Finset.card_le_card hsub
  rw [G.card_filter_augNormAdjEigenvalue_eq_one, ← Nat.card_eq_fintype_card,
    G.card_connectedComponent_eq_one_iff.mpr hconn] at hge
  omega

/-- Concrete example on `K_1 = (⊥ : SimpleGraph (Fin 1))`: `\tilde{G} = 1` with eigenvalue `1`. -/
theorem augNormAdjMatrix_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).augNormAdjMatrix = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [augNormAdjMatrix_apply_self, augDeg_def]

/-- Concrete example on `K_2 = (⊤ : SimpleGraph (Fin 2))`: `\tilde{G}` has all entries `1/2`
and spectrum `{1, 0}` strictly inside `(-1, 1]`. -/
theorem augNormAdjMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).augNormAdjMatrix =
      Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [augNormAdjMatrix_apply_self, augNormAdjMatrix_apply_of_adj, augDeg_def]

/-- Concrete example of multiplicity `2` on the disconnected graph `K_2 \sqcup K_1` on `Fin 3`. -/
theorem finrank_augNormAdjEigenspace_k2_disjoint_k1 :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    Module.finrank ℝ G.augNormAdjEigenspace = 2 := by
  classical
  intro G
  rw [G.finrank_augNormAdjEigenspace_eq_card_connectedComponent]
  have h01 : G.Adj 0 1 := by decide
  have hn02 : ¬ G.Reachable 0 2 := by
    intro hr
    obtain ⟨w⟩ := hr
    have h0 : ∀ {a b : Fin 3}, G.Walk a b → a ∈ ({0, 1} : Finset (Fin 3)) →
        b ∈ ({0, 1} : Finset (Fin 3)) := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        fin_cases x <;> fin_cases y <;> simp_all [G]
    have h2 := h0 w (by simp)
    simp at h2
  have hn12 : ¬ G.Reachable 1 2 := fun h ↦ hn02 (h01.reachable.trans h)
  let f : G.ConnectedComponent → Fin 2 :=
    Quot.lift (fun v : Fin 3 ↦ if v = 2 then (1 : Fin 2) else 0) (by
      intro u v huv
      fin_cases u <;> fin_cases v
      · rfl
      · rfl
      · exact absurd huv hn02
      · rfl
      · rfl
      · exact absurd huv hn12
      · exact absurd huv.symm hn02
      · exact absurd huv.symm hn12
      · rfl)
  let e : G.ConnectedComponent ≃ Fin 2 :=
    { toFun := f
      invFun := fun i ↦ if i = 0 then G.connectedComponentMk 0 else G.connectedComponentMk 2
      left_inv := fun C ↦ by
        obtain ⟨v, rfl⟩ := C.exists_rep
        change (if f (G.connectedComponentMk v) = 0 then
            G.connectedComponentMk 0 else G.connectedComponentMk 2) = G.connectedComponentMk v
        fin_cases v
        · rfl
        · exact ConnectedComponent.sound h01.reachable
        · rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

end ConnectedAndWitnesses

end SimpleGraph
