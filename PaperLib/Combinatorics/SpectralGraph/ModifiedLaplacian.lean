/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Modified Graph Laplacians and Associated Doubly Stochastic Matrices

Foundational definitions and structural properties for modified graph Laplacians
$\tilde{L}_G = L_G + I$, shifted implicit-Euler graph Laplacians $\tilde{L}_G^h = I + h L_G$, their
doubly stochastic inverse matrices $B_G = \tilde{L}_G^{-1}$ and $(\tilde{L}_G^h)^{-1}$, and the
cone-graph Laplacian submatrix realization, proved under standard Lean axioms.

## Main declarations

- **Cone-graph degree and submatrix realization**: `SimpleGraph.coneGraph_degree_some` and
  `SimpleGraph.coneGraph_lapMatrix_submatrix_some` (on `SimpleGraph.coneGraph` from
  `PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal`).
- **Modified and shifted graph Laplacians**: `SimpleGraph.modLapMatrix` ($\tilde{L}_G = L_G + I$)
  and `SimpleGraph.shiftedLapMatrix` ($\tilde{L}_G^h = I + h L_G$), with entrywise formulas,
  symmetry, positive definiteness, invertibility for $h > 0$, and action on vectors and `1`.
- **Doubly stochastic inverse matrices**: `SimpleGraph.doublyStochMatrix` ($B_G = \tilde{L}_G^{-1}$)
  and `SimpleGraph.shiftedDoublyStochMatrix` ($(\tilde{L}_G^h)^{-1}$), with symmetry, positive
  definiteness, linear system characterizations, discrete minimum-principle nonnegativity, exact
  walk-reachability characterization of positivity, and membership in `doublyStochastic ℝ V`.
- **Isomorphism invariance and benchmark graphs**: `SimpleGraph.Iso.modLapMatrix_reindex`,
  `SimpleGraph.Iso.doublyStochMatrix_reindex`, `SimpleGraph.Iso.doublyStochMatrix_apply`,
  `SimpleGraph.modLapMatrix_bot`, `SimpleGraph.doublyStochMatrix_bot`, and
  `SimpleGraph.doublyStochMatrix_top_apply`.

## References

* Enide Andrade, Geir Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of
  Graphs*, arXiv:2509.18773 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace SimpleGraph

/-! ### Cone-graph degree and submatrix realization -/

section ConeGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Every original vertex `some v` in `G.coneGraph` has degree `G.degree v + 1`. -/
theorem coneGraph_degree_some [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.coneGraph.degree (some v) = G.degree v + 1 := by
  classical
  have hnbhd : G.coneGraph.neighborFinset (some v) =
      insert none ((G.neighborFinset v).map ⟨Option.some, Option.some_injective V⟩) := by
    ext x
    cases x with
    | none => simp [mem_neighborFinset, coneGraph_adj_some_none]
    | some w => simp [mem_neighborFinset, coneGraph_adj_some_some]
  rw [← card_neighborFinset_eq_degree, hnbhd, card_insert_of_notMem (by simp), card_map,
    card_neighborFinset_eq_degree, add_comm]

end ConeGraph

/-! ### Modified and shifted graph Laplacians -/

section Laplacians

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The modified Laplacian matrix $\tilde{L}_G = L_G + I$ of a finite simple graph `G`. -/
noncomputable def modLapMatrix : Matrix V V ℝ := G.lapMatrix ℝ + 1

/-- Definitional formula for `SimpleGraph.modLapMatrix`. -/
theorem modLapMatrix_def : G.modLapMatrix = G.lapMatrix ℝ + 1 := by rfl

/-- Entrywise formula for `SimpleGraph.modLapMatrix`. -/
@[simp, grind =]
theorem modLapMatrix_apply (i j : V) :
    G.modLapMatrix i j = G.lapMatrix ℝ i j + (1 : Matrix V V ℝ) i j := by rfl

/-- Diagonal entries of `G.modLapMatrix` equal `(G.degree i : ℝ) + 1`. -/
theorem modLapMatrix_diag (i : V) : G.modLapMatrix i i = (G.degree i : ℝ) + 1 := by
  simp [lapMatrix, degMatrix]

/-- Off-diagonal entries of `G.modLapMatrix` equal `-1` on edges and `0` on non-edges. -/
theorem modLapMatrix_of_ne {i j : V} (hij : i ≠ j) :
    G.modLapMatrix i j = if G.Adj i j then -1 else 0 := by
  simp only [modLapMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ hij,
    adjMatrix_apply, Matrix.one_apply_ne hij, zero_sub, add_zero]
  split_ifs <;> ring

/-- The shifted Laplacian matrix $\tilde{L}_G^h = I + h L_G$ of `G` with step `h : ℝ`. -/
noncomputable def shiftedLapMatrix (h : ℝ) : Matrix V V ℝ := 1 + h • G.lapMatrix ℝ

/-- Definitional formula for `SimpleGraph.shiftedLapMatrix`. -/
theorem shiftedLapMatrix_def (h : ℝ) : G.shiftedLapMatrix h = 1 + h • G.lapMatrix ℝ := by rfl

/-- Entrywise formula for `SimpleGraph.shiftedLapMatrix`. -/
@[simp, grind =]
theorem shiftedLapMatrix_apply (h : ℝ) (i j : V) :
    G.shiftedLapMatrix h i j = (1 : Matrix V V ℝ) i j + h * G.lapMatrix ℝ i j := by rfl

/-- Diagonal entries of `G.shiftedLapMatrix h` equal `1 + h * (G.degree i : ℝ)`. -/
theorem shiftedLapMatrix_diag (h : ℝ) (i : V) :
    G.shiftedLapMatrix h i i = 1 + h * (G.degree i : ℝ) := by
  simp [lapMatrix, degMatrix]

/-- Off-diagonal entries of `G.shiftedLapMatrix h` equal `-h` on edges and `0` on non-edges. -/
theorem shiftedLapMatrix_of_ne (h : ℝ) {i j : V} (hij : i ≠ j) :
    G.shiftedLapMatrix h i j = if G.Adj i j then -h else 0 := by
  simp only [shiftedLapMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
    diagonal_apply_ne _ hij, adjMatrix_apply, Matrix.one_apply_ne hij, zero_sub, zero_add]
  split_ifs <;> ring

/-- At `h = 0`, `G.shiftedLapMatrix 0` is the identity matrix. -/
@[simp]
theorem shiftedLapMatrix_zero : G.shiftedLapMatrix 0 = 1 := by simp [shiftedLapMatrix_def]

/-- At `h = 1`, `G.shiftedLapMatrix 1` equals `G.modLapMatrix`. -/
@[simp]
theorem shiftedLapMatrix_one : G.shiftedLapMatrix 1 = G.modLapMatrix := by
  rw [shiftedLapMatrix_def, one_smul, add_comm, modLapMatrix_def]

/-- The shifted Laplacian matrix `G.shiftedLapMatrix h` is symmetric for every `h : ℝ`. -/
theorem isSymm_shiftedLapMatrix (h : ℝ) : (G.shiftedLapMatrix h).IsSymm :=
  isSymm_one.add ((G.isSymm_lapMatrix ℝ).smul h)

/-- The shifted Laplacian matrix `G.shiftedLapMatrix h` is Hermitian for every `h : ℝ`. -/
theorem isHermitian_shiftedLapMatrix (h : ℝ) : (G.shiftedLapMatrix h).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact G.isSymm_shiftedLapMatrix h

/-- For `0 < h`, the shifted Laplacian matrix `G.shiftedLapMatrix h` is positive definite. -/
theorem posDef_shiftedLapMatrix {h : ℝ} (hh : 0 < h) : (G.shiftedLapMatrix h).PosDef :=
  PosDef.one.add_posSemidef ((G.posSemidef_lapMatrix ℝ).smul hh.le)

/-- For `0 < h`, `G.shiftedLapMatrix h` has strictly positive determinant. -/
theorem det_shiftedLapMatrix_pos {h : ℝ} (hh : 0 < h) : 0 < (G.shiftedLapMatrix h).det :=
  (G.posDef_shiftedLapMatrix hh).det_pos

/-- For `0 < h`, `G.shiftedLapMatrix h` is invertible. -/
theorem isUnit_shiftedLapMatrix {h : ℝ} (hh : 0 < h) : IsUnit (G.shiftedLapMatrix h) :=
  (G.posDef_shiftedLapMatrix hh).isUnit

/-- The modified Laplacian matrix `G.modLapMatrix` is symmetric. -/
theorem isSymm_modLapMatrix : G.modLapMatrix.IsSymm := by
  rw [← shiftedLapMatrix_one]; exact G.isSymm_shiftedLapMatrix 1

/-- The modified Laplacian matrix `G.modLapMatrix` is Hermitian. -/
theorem isHermitian_modLapMatrix : G.modLapMatrix.IsHermitian := by
  rw [← shiftedLapMatrix_one]; exact G.isHermitian_shiftedLapMatrix 1

/-- The modified Laplacian matrix `G.modLapMatrix` is positive definite. -/
theorem posDef_modLapMatrix : G.modLapMatrix.PosDef := by
  rw [← shiftedLapMatrix_one]; exact G.posDef_shiftedLapMatrix zero_lt_one

/-- The modified Laplacian matrix `G.modLapMatrix` has strictly positive determinant. -/
theorem det_modLapMatrix_pos : 0 < G.modLapMatrix.det := G.posDef_modLapMatrix.det_pos

/-- The modified Laplacian matrix `G.modLapMatrix` is invertible. -/
theorem isUnit_modLapMatrix : IsUnit G.modLapMatrix := G.posDef_modLapMatrix.isUnit

/-- Coordinate formula for `G.shiftedLapMatrix h *ᵥ x` at vertex `j`. -/
theorem shiftedLapMatrix_mulVec_apply (h : ℝ) (x : V → ℝ) (j : V) :
    (G.shiftedLapMatrix h *ᵥ x) j =
      (1 + h * (G.degree j : ℝ)) * x j - h * ∑ u ∈ G.neighborFinset j, x u := by
  rw [shiftedLapMatrix_def, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    G.lapMatrix_mulVec_apply j x, smul_eq_mul]
  ring

/-- Coordinate formula for `G.modLapMatrix *ᵥ x` at vertex `j`. -/
theorem modLapMatrix_mulVec_apply (x : V → ℝ) (j : V) :
    (G.modLapMatrix *ᵥ x) j = ((G.degree j : ℝ) + 1) * x j - ∑ u ∈ G.neighborFinset j, x u := by
  rw [← shiftedLapMatrix_one, shiftedLapMatrix_mulVec_apply]; ring

/-- Right multiplication of `G.shiftedLapMatrix h` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem shiftedLapMatrix_mulVec_one (h : ℝ) : G.shiftedLapMatrix h *ᵥ 1 = 1 := by
  rw [shiftedLapMatrix_def, add_mulVec, one_mulVec, smul_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ,
    smul_zero, add_zero]

/-- Left multiplication of `G.shiftedLapMatrix h` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem one_vecMul_shiftedLapMatrix (h : ℝ) : 1 ᵥ* G.shiftedLapMatrix h = 1 := by
  rw [← mulVec_transpose, (G.isSymm_shiftedLapMatrix h).eq, shiftedLapMatrix_mulVec_one]

/-- Right multiplication of `G.modLapMatrix` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem modLapMatrix_mulVec_one : G.modLapMatrix *ᵥ 1 = 1 := by
  rw [← shiftedLapMatrix_one, shiftedLapMatrix_mulVec_one]

/-- Left multiplication of `G.modLapMatrix` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem one_vecMul_modLapMatrix : 1 ᵥ* G.modLapMatrix = 1 := by
  rw [← shiftedLapMatrix_one, one_vecMul_shiftedLapMatrix]

/-- Deleting the apex row and column in `(G.coneGraph.lapMatrix ℝ)` yields `G.modLapMatrix`. -/
theorem coneGraph_lapMatrix_submatrix_some :
    (G.coneGraph.lapMatrix ℝ).submatrix Option.some Option.some = G.modLapMatrix := by
  ext u v
  rcases eq_or_ne u v with rfl | huv
  · rw [submatrix_apply, modLapMatrix_diag]
    simp [lapMatrix, degMatrix, G.coneGraph_degree_some u]
  · have hsome : (some u : Option V) ≠ some v := (Option.some_injective V).ne huv
    rw [submatrix_apply, modLapMatrix_of_ne G huv]
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ hsome, adjMatrix_apply,
      coneGraph_adj_some_some, zero_sub]
    split_ifs <;> ring

end Laplacians

/-! ### Doubly stochastic inverse matrices $B_G$ and $(\tilde{L}_G^h)^{-1}$ -/

section DoublyStochasticInverse

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The doubly stochastic inverse matrix $B_G = \tilde{L}_G^{-1} = (L_G + I)^{-1}$ of `G`. -/
noncomputable def doublyStochMatrix : Matrix V V ℝ := G.modLapMatrix⁻¹

/-- Definitional formula for `SimpleGraph.doublyStochMatrix`. -/
theorem doublyStochMatrix_def : G.doublyStochMatrix = G.modLapMatrix⁻¹ := by rfl

/-- The shifted inverse matrix $(\tilde{L}_G^h)^{-1} = (I + h L_G)^{-1}$ of `G` for `h : ℝ`. -/
noncomputable def shiftedDoublyStochMatrix (h : ℝ) : Matrix V V ℝ := (G.shiftedLapMatrix h)⁻¹

/-- Definitional formula for `SimpleGraph.shiftedDoublyStochMatrix`. -/
theorem shiftedDoublyStochMatrix_def (h : ℝ) :
    G.shiftedDoublyStochMatrix h = (G.shiftedLapMatrix h)⁻¹ := by rfl

/-- At `h = 1`, `G.shiftedDoublyStochMatrix 1` equals `G.doublyStochMatrix`. -/
@[simp]
theorem shiftedDoublyStochMatrix_one : G.shiftedDoublyStochMatrix 1 = G.doublyStochMatrix := by
  rw [shiftedDoublyStochMatrix_def, shiftedLapMatrix_one, doublyStochMatrix_def]

/-- Right inverse identity `G.shiftedLapMatrix h * G.shiftedDoublyStochMatrix h = 1` for `0 < h`. -/
theorem shiftedLapMatrix_mul_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) :
    G.shiftedLapMatrix h * G.shiftedDoublyStochMatrix h = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (G.isUnit_shiftedLapMatrix hh))

/-- Left inverse identity `G.shiftedDoublyStochMatrix h * G.shiftedLapMatrix h = 1` for `0 < h`. -/
theorem shiftedDoublyStochMatrix_mul_shiftedLapMatrix {h : ℝ} (hh : 0 < h) :
    G.shiftedDoublyStochMatrix h * G.shiftedLapMatrix h = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (G.isUnit_shiftedLapMatrix hh))

/-- Right inverse identity `G.modLapMatrix * G.doublyStochMatrix = 1`. -/
@[simp]
theorem modLapMatrix_mul_doublyStochMatrix : G.modLapMatrix * G.doublyStochMatrix = 1 := by
  rw [← shiftedLapMatrix_one, ← shiftedDoublyStochMatrix_one]
  exact G.shiftedLapMatrix_mul_shiftedDoublyStochMatrix zero_lt_one

/-- Left inverse identity `G.doublyStochMatrix * G.modLapMatrix = 1`. -/
@[simp]
theorem doublyStochMatrix_mul_modLapMatrix : G.doublyStochMatrix * G.modLapMatrix = 1 := by
  rw [← shiftedLapMatrix_one, ← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_mul_shiftedLapMatrix zero_lt_one

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` is positive definite. -/
theorem posDef_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) :
    (G.shiftedDoublyStochMatrix h).PosDef := (G.posDef_shiftedLapMatrix hh).inv

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` is symmetric. -/
theorem isSymm_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) :
    (G.shiftedDoublyStochMatrix h).IsSymm := by
  have hH := (G.posDef_shiftedDoublyStochMatrix hh).isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH

/-- Symmetry of entries of `G.shiftedDoublyStochMatrix h` for `0 < h`. -/
theorem shiftedDoublyStochMatrix_comm {h : ℝ} (hh : 0 < h) (i j : V) :
    G.shiftedDoublyStochMatrix h i j = G.shiftedDoublyStochMatrix h j i :=
  (G.isSymm_shiftedDoublyStochMatrix hh).apply j i

/-- For `0 < h`, every diagonal entry of `G.shiftedDoublyStochMatrix h` is strictly positive. -/
theorem shiftedDoublyStochMatrix_diag_pos {h : ℝ} (hh : 0 < h) (i : V) :
    0 < G.shiftedDoublyStochMatrix h i i := (G.posDef_shiftedDoublyStochMatrix hh).diag_pos

/-- The matrix `G.doublyStochMatrix` is positive definite. -/
theorem posDef_doublyStochMatrix : G.doublyStochMatrix.PosDef := by
  rw [← shiftedDoublyStochMatrix_one]; exact G.posDef_shiftedDoublyStochMatrix zero_lt_one

/-- The matrix `G.doublyStochMatrix` is symmetric. -/
theorem isSymm_doublyStochMatrix : G.doublyStochMatrix.IsSymm := by
  rw [← shiftedDoublyStochMatrix_one]; exact G.isSymm_shiftedDoublyStochMatrix zero_lt_one

/-- Symmetry of entries of `G.doublyStochMatrix`. -/
theorem doublyStochMatrix_comm (i j : V) : G.doublyStochMatrix i j = G.doublyStochMatrix j i :=
  G.isSymm_doublyStochMatrix.apply j i

/-- Every diagonal entry of `G.doublyStochMatrix` is strictly positive. -/
theorem doublyStochMatrix_diag_pos (i : V) : 0 < G.doublyStochMatrix i i :=
  G.posDef_doublyStochMatrix.diag_pos

/-- For `0 < h`, `G.shiftedLapMatrix h *ᵥ u_next = u_curr` iff `u_next` is the inverse image. -/
theorem shiftedLapMatrix_mulVec_eq_iff {h : ℝ} (hh : 0 < h) (u_next u_curr : V → ℝ) :
    G.shiftedLapMatrix h *ᵥ u_next = u_curr ↔ u_next = G.shiftedDoublyStochMatrix h *ᵥ u_curr := by
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · rw [mulVec_mulVec, G.shiftedDoublyStochMatrix_mul_shiftedLapMatrix hh, one_mulVec]
  · rw [mulVec_mulVec, G.shiftedLapMatrix_mul_shiftedDoublyStochMatrix hh, one_mulVec]

/-- `G.modLapMatrix *ᵥ x = Pi.single k 1` iff `x` is the `k`-th column of `G.doublyStochMatrix`. -/
theorem modLapMatrix_mulVec_eq_single_iff (x : V → ℝ) (k : V) :
    G.modLapMatrix *ᵥ x = Pi.single k 1 ↔ x = fun i ↦ G.doublyStochMatrix i k := by
  rw [← shiftedLapMatrix_one, G.shiftedLapMatrix_mulVec_eq_iff zero_lt_one,
    shiftedDoublyStochMatrix_one, mulVec_single_one]
  rfl

/-- Entrywise Laplacian recurrence for `G.shiftedDoublyStochMatrix h` when `0 < h`. -/
theorem shiftedDoublyStochMatrix_laplace_eq {h : ℝ} (hh : 0 < h) (i j : V) :
    (1 + h * (G.degree j : ℝ)) * G.shiftedDoublyStochMatrix h i j -
        h * ∑ u ∈ G.neighborFinset j, G.shiftedDoublyStochMatrix h i u =
      if i = j then 1 else 0 := by
  have hmul : (G.shiftedLapMatrix h *ᵥ fun u ↦ G.shiftedDoublyStochMatrix h u i) j =
      (G.shiftedLapMatrix h * G.shiftedDoublyStochMatrix h) j i := rfl
  rw [G.shiftedLapMatrix_mul_shiftedDoublyStochMatrix hh, Matrix.one_apply,
    G.shiftedLapMatrix_mulVec_apply] at hmul
  have hsum : ∑ u ∈ G.neighborFinset j, G.shiftedDoublyStochMatrix h u i =
      ∑ u ∈ G.neighborFinset j, G.shiftedDoublyStochMatrix h i u :=
    sum_congr rfl fun u _ ↦ G.shiftedDoublyStochMatrix_comm hh u i
  rw [G.shiftedDoublyStochMatrix_comm hh j i, hsum] at hmul
  exact hmul.trans (if_congr eq_comm rfl rfl)

/-- Entrywise Laplacian recurrence for `G.doublyStochMatrix`. -/
theorem doublyStochMatrix_laplace_eq (i j : V) :
    ((G.degree j : ℝ) + 1) * G.doublyStochMatrix i j -
        ∑ u ∈ G.neighborFinset j, G.doublyStochMatrix i u =
      if i = j then 1 else 0 := by
  have h1 := G.shiftedDoublyStochMatrix_laplace_eq zero_lt_one i j
  rw [shiftedDoublyStochMatrix_one] at h1
  linarith

/-- Discrete minimum principle for `G.shiftedLapMatrix h` (`0 < h`). -/
private lemma nonneg_of_shiftedLapMatrix_mulVec_nonneg_of_neg {h : ℝ} (hh : 0 < h) {y : V → ℝ}
    (hy : ∀ u : V, y u < 0 → 0 ≤ (G.shiftedLapMatrix h *ᵥ y) u) : ∀ v : V, 0 ≤ y v := by
  intro v
  obtain ⟨m, -, hm⟩ := exists_min_image univ y ⟨v, mem_univ v⟩
  by_contra hlt
  push Not at hlt
  have hmlt : y m < 0 := (hm v (mem_univ v)).trans_lt hlt
  have hmul : (G.shiftedLapMatrix h *ᵥ y) m = y m + h * ∑ u ∈ G.neighborFinset m, (y m - y u) := by
    rw [shiftedLapMatrix_def, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
      G.lapMatrix_mulVec_apply' m y, smul_eq_mul]
  have hprod : h * ∑ u ∈ G.neighborFinset m, (y m - y u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh.le (sum_nonpos fun u _ ↦ sub_nonpos.mpr (hm u (mem_univ u)))
  linarith [hy m hmlt]

/-- Every entry of `G.shiftedDoublyStochMatrix h` is nonnegative when `0 < h`. -/
theorem shiftedDoublyStochMatrix_nonneg {h : ℝ} (hh : 0 < h) (i j : V) :
    0 ≤ G.shiftedDoublyStochMatrix h i j := by
  refine G.nonneg_of_shiftedLapMatrix_mulVec_nonneg_of_neg hh
    (y := fun u ↦ G.shiftedDoublyStochMatrix h u j) (fun u _ ↦ ?_) i
  have hmul : (G.shiftedLapMatrix h *ᵥ fun v ↦ G.shiftedDoublyStochMatrix h v j) u =
      (G.shiftedLapMatrix h * G.shiftedDoublyStochMatrix h) u j := rfl
  rw [hmul, G.shiftedLapMatrix_mul_shiftedDoublyStochMatrix hh, Matrix.one_apply]
  positivity

/-- Every entry of `G.doublyStochMatrix` is nonnegative. -/
theorem doublyStochMatrix_nonneg (i j : V) : 0 ≤ G.doublyStochMatrix i j := by
  rw [← shiftedDoublyStochMatrix_one]; exact G.shiftedDoublyStochMatrix_nonneg zero_lt_one i j

/-- For `0 < h`, `0 < G.shiftedDoublyStochMatrix h i j` iff `G.Reachable i j`. -/
theorem shiftedDoublyStochMatrix_pos_iff_reachable {h : ℝ} (hh : 0 < h) (i j : V) :
    0 < G.shiftedDoublyStochMatrix h i j ↔ G.Reachable i j := by
  constructor
  · intro hpos
    by_contra hnr
    classical
    let c : V → ℝ := fun u ↦ if G.Reachable u j then 1 else 0
    have hL : G.lapMatrix ℝ *ᵥ c = 0 := by
      rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      exact fun u v huv ↦ if_congr ⟨huv.symm.trans, huv.trans⟩ rfl rfl
    have hS : G.shiftedLapMatrix h *ᵥ c = c := by
      rw [shiftedLapMatrix_def, add_mulVec, one_mulVec, smul_mulVec, hL, smul_zero, add_zero]
    have hB : c = G.shiftedDoublyStochMatrix h *ᵥ c :=
      (G.shiftedLapMatrix_mulVec_eq_iff hh c c).mp hS
    have hci : ∑ u : V, G.shiftedDoublyStochMatrix h i u * c u = 0 := by
      simpa [mulVec, dotProduct, c, hnr] using congrFun hB.symm i
    have hterm : G.shiftedDoublyStochMatrix h i j * c j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_nonneg (G.shiftedDoublyStochMatrix_nonneg hh i u)
        (by simp only [c]; split_ifs <;> positivity)).mp hci j (mem_univ j)
    have hcj : c j = 1 := by simp [c, Reachable.rfl]
    rw [hcj, mul_one] at hterm; linarith
  · rintro ⟨w⟩
    induction w with
    | nil => exact G.shiftedDoublyStochMatrix_diag_pos hh _
    | @cons a b c hadj _ ih =>
      have hlap := G.shiftedDoublyStochMatrix_laplace_eq hh c a
      have hrhs : (0 : ℝ) ≤ if c = a then 1 else 0 := by split_ifs <;> positivity
      have hle_sum : G.shiftedDoublyStochMatrix h c b ≤
          ∑ u ∈ G.neighborFinset a, G.shiftedDoublyStochMatrix h c u :=
        single_le_sum (fun u _ ↦ G.shiftedDoublyStochMatrix_nonneg hh c u)
          ((G.mem_neighborFinset a b).mpr hadj)
      rw [G.shiftedDoublyStochMatrix_comm hh b c] at ih
      have hsum_pos : 0 < h * ∑ u ∈ G.neighborFinset a, G.shiftedDoublyStochMatrix h c u :=
        mul_pos hh (ih.trans_le hle_sum)
      have hprod_pos : 0 < (1 + h * (G.degree a : ℝ)) * G.shiftedDoublyStochMatrix h c a := by
        linarith
      have hca_pos : 0 < G.shiftedDoublyStochMatrix h c a :=
        pos_of_mul_pos_right hprod_pos (by positivity)
      rwa [G.shiftedDoublyStochMatrix_comm hh a c]

/-- `0 < G.doublyStochMatrix i j` iff `G.Reachable i j`. -/
theorem doublyStochMatrix_pos_iff_reachable (i j : V) :
    0 < G.doublyStochMatrix i j ↔ G.Reachable i j := by
  rw [← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_pos_iff_reachable zero_lt_one i j

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` fixes the all-ones column vector `1`. -/
theorem shiftedDoublyStochMatrix_mulVec_one {h : ℝ} (hh : 0 < h) :
    G.shiftedDoublyStochMatrix h *ᵥ 1 = 1 :=
  ((G.shiftedLapMatrix_mulVec_eq_iff hh 1 1).mp (G.shiftedLapMatrix_mulVec_one h)).symm

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` fixes the all-ones row vector `1`. -/
theorem one_vecMul_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) :
    1 ᵥ* G.shiftedDoublyStochMatrix h = 1 := by
  rw [← mulVec_transpose, (G.isSymm_shiftedDoublyStochMatrix hh).eq,
    G.shiftedDoublyStochMatrix_mulVec_one hh]

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` is a doubly stochastic matrix. -/
theorem shiftedDoublyStochMatrix_mem_doublyStochastic {h : ℝ} (hh : 0 < h) :
    G.shiftedDoublyStochMatrix h ∈ doublyStochastic ℝ V :=
  ⟨G.shiftedDoublyStochMatrix_nonneg hh, G.shiftedDoublyStochMatrix_mulVec_one hh,
    G.one_vecMul_shiftedDoublyStochMatrix hh⟩

/-- Every row of `G.shiftedDoublyStochMatrix h` sums to `1` when `0 < h`. -/
theorem sum_row_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) (i : V) :
    ∑ j : V, G.shiftedDoublyStochMatrix h i j = 1 :=
  sum_row_of_mem_doublyStochastic (G.shiftedDoublyStochMatrix_mem_doublyStochastic hh) i

/-- Every column of `G.shiftedDoublyStochMatrix h` sums to `1` when `0 < h`. -/
theorem sum_col_shiftedDoublyStochMatrix {h : ℝ} (hh : 0 < h) (j : V) :
    ∑ i : V, G.shiftedDoublyStochMatrix h i j = 1 :=
  sum_col_of_mem_doublyStochastic (G.shiftedDoublyStochMatrix_mem_doublyStochastic hh) j

/-- Right multiplication of `G.doublyStochMatrix` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem doublyStochMatrix_mulVec_one : G.doublyStochMatrix *ᵥ 1 = 1 := by
  rw [← shiftedDoublyStochMatrix_one]; exact G.shiftedDoublyStochMatrix_mulVec_one zero_lt_one

/-- Left multiplication of `G.doublyStochMatrix` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem one_vecMul_doublyStochMatrix : 1 ᵥ* G.doublyStochMatrix = 1 := by
  rw [← shiftedDoublyStochMatrix_one]; exact G.one_vecMul_shiftedDoublyStochMatrix zero_lt_one

/-- The matrix `G.doublyStochMatrix` belongs to the Birkhoff polytope `doublyStochastic ℝ V`. -/
theorem doublyStochMatrix_mem_doublyStochastic :
    G.doublyStochMatrix ∈ doublyStochastic ℝ V := by
  rw [← shiftedDoublyStochMatrix_one]
  exact G.shiftedDoublyStochMatrix_mem_doublyStochastic zero_lt_one

/-- Every row of `G.doublyStochMatrix` sums to `1`. -/
theorem sum_row_doublyStochMatrix (i : V) : ∑ j : V, G.doublyStochMatrix i j = 1 :=
  sum_row_of_mem_doublyStochastic G.doublyStochMatrix_mem_doublyStochastic i

/-- Every column of `G.doublyStochMatrix` sums to `1`. -/
theorem sum_col_doublyStochMatrix (j : V) : ∑ i : V, G.doublyStochMatrix i j = 1 :=
  sum_col_of_mem_doublyStochastic G.doublyStochMatrix_mem_doublyStochastic j

end DoublyStochasticInverse

/-! ### Connectedness positivity -/

section ConnectedDoublyStochastic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For connected `G` and `0 < h`, `G.shiftedDoublyStochMatrix h` is entrywise positive. -/
theorem Connected.shiftedDoublyStochMatrix_pos (hG : G.Connected) {h : ℝ} (hh : 0 < h) (i j : V) :
    0 < G.shiftedDoublyStochMatrix h i j :=
  (G.shiftedDoublyStochMatrix_pos_iff_reachable hh i j).mpr (hG i j)

/-- For a connected graph `G`, `G.doublyStochMatrix` is entrywise strictly positive. -/
theorem Connected.doublyStochMatrix_pos (hG : G.Connected) (i j : V) :
    0 < G.doublyStochMatrix i j :=
  (G.doublyStochMatrix_pos_iff_reachable i j).mpr (hG i j)

end ConnectedDoublyStochastic

/-! ### Graph isomorphism invariance -/

section Isomorphism

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Reindexing `G.lapMatrix ℝ` along a graph isomorphism `e : G ≃g H` yields `H.lapMatrix ℝ`. -/
theorem Iso.lapMatrix_reindex (e : G ≃g H) :
    (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv = H.lapMatrix ℝ := by
  have hdeg : (G.degMatrix ℝ).reindex e.toEquiv e.toEquiv = H.degMatrix ℝ := by
    rw [degMatrix, degMatrix, reindex_apply, submatrix_diagonal_equiv]
    congr 1; ext u
    have hu : G.degree (e.symm u) = H.degree u := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      exact Fintype.card_congr (e.symm.mapNeighborSet u).symm
    exact congr_arg Nat.cast hu
  have hadj : (G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℝ :=
    e.reindex_adjMatrix ℝ
  ext u v
  have hd := congr_arg (fun M ↦ M u v) hdeg
  have ha := congr_arg (fun M ↦ M u v) hadj
  simp only [reindex_apply, submatrix_apply] at hd ha ⊢
  simp only [lapMatrix, Matrix.sub_apply, hd, ha]

/-- Reindexing `G.shiftedLapMatrix h` along `e : G ≃g H` yields `H.shiftedLapMatrix h`. -/
theorem Iso.shiftedLapMatrix_reindex (e : G ≃g H) (h : ℝ) :
    (G.shiftedLapMatrix h).reindex e.toEquiv e.toEquiv = H.shiftedLapMatrix h := by
  have h1 : (1 : Matrix V V ℝ).reindex e.toEquiv e.toEquiv = 1 := by
    rw [reindex_apply, submatrix_one_equiv]
  ext u v
  have hlap := congr_arg (fun M ↦ M u v) e.lapMatrix_reindex
  have hone := congr_arg (fun M ↦ M u v) h1
  simp only [reindex_apply, submatrix_apply] at hlap hone ⊢
  simp only [shiftedLapMatrix_apply, hone, hlap]

/-- Reindexing `G.modLapMatrix` along `e : G ≃g H` yields `H.modLapMatrix`. -/
theorem Iso.modLapMatrix_reindex (e : G ≃g H) :
    G.modLapMatrix.reindex e.toEquiv e.toEquiv = H.modLapMatrix := by
  rw [← shiftedLapMatrix_one, ← shiftedLapMatrix_one, e.shiftedLapMatrix_reindex 1]

/-- Reindexing `G.shiftedDoublyStochMatrix h` along `e : G ≃g H` yields `H`'s matrix. -/
theorem Iso.shiftedDoublyStochMatrix_reindex (e : G ≃g H) (h : ℝ) :
    (G.shiftedDoublyStochMatrix h).reindex e.toEquiv e.toEquiv = H.shiftedDoublyStochMatrix h := by
  rw [shiftedDoublyStochMatrix_def, shiftedDoublyStochMatrix_def, ← e.shiftedLapMatrix_reindex h,
    inv_reindex]

/-- Reindexing `G.doublyStochMatrix` along `e : G ≃g H` yields `H.doublyStochMatrix`. -/
theorem Iso.doublyStochMatrix_reindex (e : G ≃g H) :
    G.doublyStochMatrix.reindex e.toEquiv e.toEquiv = H.doublyStochMatrix := by
  rw [← shiftedDoublyStochMatrix_one, ← shiftedDoublyStochMatrix_one,
    e.shiftedDoublyStochMatrix_reindex 1]

/-- Graph isomorphisms preserve the entries of `shiftedDoublyStochMatrix`. -/
theorem Iso.shiftedDoublyStochMatrix_apply (e : G ≃g H) (h : ℝ) (i j : V) :
    H.shiftedDoublyStochMatrix h (e i) (e j) = G.shiftedDoublyStochMatrix h i j := by
  rw [← e.shiftedDoublyStochMatrix_reindex h, reindex_apply, submatrix_apply]
  change G.shiftedDoublyStochMatrix h (e.symm (e i)) (e.symm (e j)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Graph isomorphisms preserve the entries of `doublyStochMatrix`. -/
theorem Iso.doublyStochMatrix_apply (e : G ≃g H) (i j : V) :
    H.doublyStochMatrix (e i) (e j) = G.doublyStochMatrix i j := by
  rw [← shiftedDoublyStochMatrix_one, ← shiftedDoublyStochMatrix_one]
  exact e.shiftedDoublyStochMatrix_apply 1 i j

end Isomorphism

/-! ### Closed-form evaluations on empty and complete graphs -/

section BenchmarkGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On the empty graph `⊥`, `modLapMatrix` equals the identity matrix. -/
@[simp]
theorem modLapMatrix_bot : (⊥ : SimpleGraph V).modLapMatrix = 1 := by simp [modLapMatrix_def]

/-- On the empty graph `⊥`, `doublyStochMatrix` equals the identity matrix. -/
@[simp]
theorem doublyStochMatrix_bot : (⊥ : SimpleGraph V).doublyStochMatrix = 1 := by
  simp [doublyStochMatrix_def]

/-- Closed-form entries of `doublyStochMatrix` for the complete graph `⊤ : SimpleGraph V`. -/
theorem doublyStochMatrix_top_apply (i j : V) :
    (⊤ : SimpleGraph V).doublyStochMatrix i j =
      (if i = j then 2 else 1) / ((Fintype.card V : ℝ) + 1) := by
  let denom : ℝ := (Fintype.card V : ℝ) + 1
  have hdenom : 0 < denom := by positivity
  let x : V → ℝ := fun u ↦ (if u = j then 2 else 1) / denom
  have hx_sum : ∑ u : V, x u = 1 := by
    have hsplit : ∑ u : V, (if u = j then (2 : ℝ) else 1) = (Fintype.card V : ℝ) + 1 := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      simp only [↓reduceIte]
      have herase : ∑ u ∈ univ.erase j, (if u = j then (2 : ℝ) else 1) = Fintype.card V - 1 := by
        have hcongr :
            ∑ u ∈ univ.erase j, (if u = j then (2 : ℝ) else 1) = ∑ _u ∈ univ.erase j, (1 : ℝ) :=
          sum_congr rfl fun u hu ↦ by simp [ne_of_mem_erase hu]
        rw [hcongr, sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul, mul_one,
          Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨j⟩)]
      linarith
    simp only [x, ← sum_div, hsplit]; exact div_self hdenom.ne'
  have hsol : (⊤ : SimpleGraph V).modLapMatrix *ᵥ x = Pi.single j 1 := by
    ext k
    rw [(⊤ : SimpleGraph V).modLapMatrix_mulVec_apply x k, neighborFinset_top]
    have hdeg : ((⊤ : SimpleGraph V).degree k : ℝ) + 1 = Fintype.card V := by
      rw [IsRegularOfDegree.top.degree_eq k, Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨k⟩)]; ring
    have hnb : ∑ u ∈ {k}ᶜ, x u = 1 - x k := by
      have huniv : x k + ∑ u ∈ {k}ᶜ, x u = ∑ u : V, x u := by simp [compl_eq_univ_sdiff]
      linarith
    rw [hdeg, hnb]
    have hxk : ((Fintype.card V : ℝ) + 1) * x k = if k = j then 2 else 1 :=
      mul_div_cancel₀ _ hdenom.ne'
    rcases eq_or_ne k j with rfl | hkj
    · simp only [↓reduceIte] at hxk; rw [Pi.single_eq_same]; linarith
    · simp only [hkj, ↓reduceIte] at hxk; rw [Pi.single_eq_of_ne hkj]; linarith
  exact (congrFun (((⊤ : SimpleGraph V).modLapMatrix_mulVec_eq_single_iff x j).mp hsol) i).symm

end BenchmarkGraphs

end SimpleGraph
