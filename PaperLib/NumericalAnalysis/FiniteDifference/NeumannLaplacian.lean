module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition

import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete Neumann Laplacian and Orthonormal DCT-II Diagonalization

This module develops the one-dimensional finite-difference Neumann Laplacian (the tridiagonal
stiffness matrix of the `N`-node path graph), its forward-difference incidence factorization
`L_N = D_Nᵀ * D_N`, its exact discrete cosine (DCT-II) eigenpairs, the orthonormal DCT-II
eigenvector matrix `C_N ∈ O(N)` with exact boundary-entry formulas, and concrete non-vacuity and
sharpness witnesses on `Fin 1`, `Fin 2`, and `Fin 3`.

## Main declarations

* `Matrix.neumannDiffMatrix`, `Matrix.neumannDiffMatrix_mulVec`, `Matrix.neumannLaplacian1D`,
  `Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff`, `Matrix.isSymm_neumannLaplacian1D`,
  `Matrix.dotProduct_neumannLaplacian1D_mulVec`, `Matrix.posSemidef_neumannLaplacian1D`,
  `Matrix.neumannLaplacian1D_mulVec_const_eq_zero`,
  `Matrix.neumannLaplacian1D_mulVec_eq_zero_iff_const`,
  `Matrix.neumannLaplacian1D_mulVec_apply`, `Matrix.isZMatrix_neumannLaplacian1D`:
  forward-difference incidence matrix, 1D discrete Neumann Laplacian, Gram factorization
  `L_N = D_Nᵀ * D_N`, Dirichlet energy identity, positive semidefiniteness, exact constant kernel
  characterization, explicit Neumann-reflection stencil action, and Z-matrix property.
* `Matrix.neumannLaplacian1DEig`, `Matrix.neumannLaplacian1DEig_eq_two_sub_two_cos`,
  `Matrix.neumannLaplacian1DEig_zero`, `Matrix.neumannLaplacian1DEig_nonneg`,
  `Matrix.neumannLaplacian1DEig_pos_of_ne_zero`, `Matrix.strictMono_neumannLaplacian1DEig`,
  `Matrix.neumannLaplacian1DEig_lt_four`: exact eigenvalues `4 sin²(k π / (2 N))`, strict
  monotonicity, positivity for nonzero modes, and sharp upper bound `< 4`.
* `Matrix.discreteCosineMode`, `Matrix.discreteCosineMode_zero`,
  `Matrix.mulVec_neumannLaplacian1D_discreteCosineMode`,
  `Matrix.dotProduct_discreteCosineMode_self`, `Matrix.dotProduct_discreteCosineMode_eq_zero`:
  unnormalized DCT-II cosine modes, exact eigenpair law, exact squared Euclidean norms, and
  mutual orthogonality.
* `Matrix.dctTwoMatrix`, `Matrix.dctTwoMatrix_transpose_mul_self`,
  `Matrix.dctTwoMatrix_mul_transpose`, `Matrix.dctTwoMatrix_mem_orthogonalGroup`,
  `Matrix.isUnit_dctTwoMatrix`, `Matrix.dctTwoMatrix_inv`,
  `Matrix.neumannLaplacian1D_mul_dctTwoMatrix`,
  `Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal`, `Matrix.dctTwoMatrix_zero_sq`,
  `Matrix.dctTwoMatrix_last_eq`: orthonormal DCT-II matrix `C_N ∈ O(N)`, spectral
  diagonalization `L_N = C_N * diagonal λ * C_Nᵀ`, and exact boundary-entry formulas.
* `Matrix.neumannLaplacian1D_one`, `Matrix.neumannLaplacian1D_two_mulVec_const`,
  `Matrix.not_posDef_neumannLaplacian1D_two`, `Matrix.neumannLaplacian1D_two_mulVec_alt`,
  `Matrix.neumannLaplacian1DEig_two_one`, `Matrix.neumannLaplacian1D_three_diag`,
  `Matrix.neumannLaplacian1D_three_eigenpairs`: concrete non-vacuity and sharpness witnesses on
  `Fin 1`, `Fin 2`, and `Fin 3`.

## References

* A Buccini, P Díaz de Alba, *A variational non-linear constrained model for the inversion of
  FDEM data*, arXiv:2107.00384 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Forward-Difference Incidence Matrix and 1D Discrete Neumann Laplacian -/

section NeumannLaplacian

/-- The `(N - 1) × N` first-order forward finite-difference incidence matrix `D_N` of the
`N`-node path graph, with `(D_N v)_i = v_{i+1} - v_i`. -/
def neumannDiffMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j.val = i.val + 1 then 1
    else if j.val = i.val then -1
    else 0

/-- Definitional unfolding of `Matrix.neumannDiffMatrix`. -/
theorem neumannDiffMatrix_def (N : ℕ) :
    neumannDiffMatrix N =
      Matrix.of fun i j ↦
        if j.val = i.val + 1 then 1 else if j.val = i.val then -1 else 0 :=
  rfl

/-- Entry formula for `Matrix.neumannDiffMatrix`. -/
@[simp, grind =]
theorem neumannDiffMatrix_apply (N : ℕ) (i : Fin (N - 1)) (j : Fin N) :
    neumannDiffMatrix N i j =
      if j.val = i.val + 1 then 1 else if j.val = i.val then -1 else 0 :=
  rfl

/-- Action of `Matrix.neumannDiffMatrix N` on a vector `v : Fin N → ℝ`:
`(D_N *ᵥ v) i = v_{i+1} - v_i`. -/
theorem neumannDiffMatrix_mulVec (N : ℕ) (v : Fin N → ℝ) (i : Fin (N - 1)) :
    (neumannDiffMatrix N *ᵥ v) i = v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩ := by
  simp only [mulVec, dotProduct, neumannDiffMatrix_apply]
  have hpt : ∀ j : Fin N,
      (if j.val = i.val + 1 then (1 : ℝ) else if j.val = i.val then -1 else 0) * v j =
        (if j = ⟨i.val + 1, by omega⟩ then v j else 0) -
        (if j = ⟨i.val, by omega⟩ then v j else 0) := fun j ↦ by
    split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
    all_goals ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma neumannDiffMatrix_transpose_mulVec (N : ℕ) (w : Fin (N - 1) → ℝ) (i : Fin N) :
    ((neumannDiffMatrix N)ᵀ *ᵥ w) i =
      (if h1 : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) -
      (if h2 : i.val + 1 < N then w ⟨i.val, by omega⟩ else 0) := by
  have hpt : ∀ r : Fin (N - 1),
      neumannDiffMatrix N r i * w r =
        (if i.val = r.val + 1 then w r else 0) - (if i.val = r.val then w r else 0) := fun r ↦ by
    simp only [neumannDiffMatrix_apply]
    split_ifs <;> try omega
    all_goals ring
  simp only [mulVec, dotProduct, transpose_apply]
  simp_rw [hpt, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with h1
    · have heq : ∀ r : Fin (N - 1),
          (if i.val = r.val + 1 then w r else 0) = if r = ⟨i.val - 1, by omega⟩ then w r else 0 :=
        fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]
  · split_ifs with h2
    · have heq : ∀ r : Fin (N - 1),
          (if i.val = r.val then w r else 0) = if r = ⟨i.val, by omega⟩ then w r else 0 :=
        fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]

/-- The `N × N` one-dimensional discrete Neumann Laplacian (stiffness matrix of the `N`-node path
graph): diagonal `0` for `N ≤ 1`, diagonal `1` at endpoints `i = 0` or `i + 1 = N` and `2` at
interior nodes for `N ≥ 2`, `-1` on the first sub- and super-diagonals, and `0` elsewhere. -/
def neumannLaplacian1D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then
      if N ≤ 1 then 0 else if i.val = 0 ∨ i.val + 1 = N then 1 else 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- Definitional unfolding of `Matrix.neumannLaplacian1D`. -/
theorem neumannLaplacian1D_def (N : ℕ) :
    neumannLaplacian1D N =
      Matrix.of fun i j ↦
        if i.val = j.val then
          if N ≤ 1 then 0 else if i.val = 0 ∨ i.val + 1 = N then 1 else 2
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
        else 0 :=
  rfl

/-- Entry formula for `Matrix.neumannLaplacian1D`. -/
@[simp, grind =]
theorem neumannLaplacian1D_apply (N : ℕ) (i j : Fin N) :
    neumannLaplacian1D N i j =
      if i.val = j.val then
        if N ≤ 1 then 0 else if i.val = 0 ∨ i.val + 1 = N then 1 else 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0 :=
  rfl

/-- **Forward-difference Gram factorization of the 1D discrete Neumann Laplacian**:
`L_N = D_Nᵀ * D_N`. -/
theorem neumannLaplacian1D_eq_diff_transpose_mul_diff (N : ℕ) :
    neumannLaplacian1D N = (neumannDiffMatrix N)ᵀ * neumannDiffMatrix N := by
  ext i j
  have hcol : ((neumannDiffMatrix N)ᵀ * neumannDiffMatrix N) i j =
      ((neumannDiffMatrix N)ᵀ *ᵥ fun r ↦ neumannDiffMatrix N r j) i := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  rw [hcol, neumannDiffMatrix_transpose_mulVec]
  simp only [neumannLaplacian1D_apply, neumannDiffMatrix_apply]
  split_ifs <;> norm_num <;> omega

/-- `Matrix.neumannLaplacian1D N` is symmetric. -/
theorem isSymm_neumannLaplacian1D (N : ℕ) : (neumannLaplacian1D N).IsSymm := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff, IsSymm, transpose_mul, transpose_transpose]

/-- **Dirichlet energy identity for `Matrix.neumannLaplacian1D`**:
`v ⬝ᵥ (L_N *ᵥ v) = ∑_{i=0}^{N-2} (v_{i+1} - v_i)²`. -/
theorem dotProduct_neumannLaplacian1D_mulVec (N : ℕ) (v : Fin N → ℝ) :
    dotProduct v (neumannLaplacian1D N *ᵥ v) =
      ∑ i : Fin (N - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [dotProduct, sq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [neumannDiffMatrix_mulVec]

/-- `Matrix.neumannLaplacian1D N` is symmetric positive semidefinite for every `N : ℕ`. -/
theorem posSemidef_neumannLaplacian1D (N : ℕ) : (neumannLaplacian1D N).PosSemidef := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (neumannDiffMatrix N)

/-- Every constant vector lies in the kernel of `Matrix.neumannLaplacian1D N`. -/
theorem neumannLaplacian1D_mulVec_const_eq_zero (N : ℕ) (c : ℝ) :
    neumannLaplacian1D N *ᵥ Function.const (Fin N) c = 0 := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec]
  have hdiff : neumannDiffMatrix N *ᵥ Function.const (Fin N) c = 0 := by
    ext i; rw [neumannDiffMatrix_mulVec]; simp
  rw [hdiff, mulVec_zero]

/-- **Exact kernel characterization of `Matrix.neumannLaplacian1D N`**:
`L_N *ᵥ v = 0` if and only if `v` is constant. -/
theorem neumannLaplacian1D_mulVec_eq_zero_iff_const (N : ℕ) (v : Fin N → ℝ) :
    neumannLaplacian1D N *ᵥ v = 0 ↔ ∃ c : ℝ, v = Function.const (Fin N) c := by
  constructor
  · intro hv
    cases N with
    | zero => exact ⟨0, funext fun i ↦ i.elim0⟩
    | succ n =>
      refine ⟨v 0, ?_⟩
      have hquad : dotProduct v (neumannLaplacian1D (n + 1) *ᵥ v) = 0 := by
        rw [hv, dotProduct_zero]
      rw [dotProduct_neumannLaplacian1D_mulVec] at hquad
      have hstep : ∀ i : Fin n, v ⟨i.val + 1, by omega⟩ = v ⟨i.val, by omega⟩ := fun i ↦
        sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hquad i
            (Finset.mem_univ i)))
      have hall : ∀ r : ℕ, (hr : r < n + 1) → v ⟨r, hr⟩ = v 0 := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ih => intro hr; exact (hstep ⟨r, by omega⟩).trans (ih (by omega))
      exact funext fun ⟨r, hr⟩ ↦ hall r hr
  · rintro ⟨c, rfl⟩
    exact neumannLaplacian1D_mulVec_const_eq_zero N c

/-- Explicit stencil action of `Matrix.neumannLaplacian1D N` on a vector `y : Fin N → ℝ`
with homogeneous Neumann reflection at the endpoints `j = 0` and `j + 1 = N`. -/
theorem neumannLaplacian1D_mulVec_apply (N : ℕ) (y : Fin N → ℝ) (j : Fin N) :
    (neumannLaplacian1D N *ᵥ y) j =
      2 * y j - (if hj : 0 < j.val then y ⟨j.val - 1, by omega⟩ else y j) -
        (if hj : j.val + 1 < N then y ⟨j.val + 1, hj⟩ else y j) := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec,
    neumannDiffMatrix_transpose_mulVec]
  have h1 : (if h1 : 0 < j.val then (neumannDiffMatrix N *ᵥ y) ⟨j.val - 1, by omega⟩ else 0) =
      y j - (if hj : 0 < j.val then y ⟨j.val - 1, by omega⟩ else y j) := by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      rw [neumannDiffMatrix_mulVec]
      exact congrArg₂ (· - ·) (congrArg y (Fin.ext (by dsimp; omega))) rfl
    · simp only [hj, ↓reduceDIte]; ring
  have h2 : (if h2 : j.val + 1 < N then (neumannDiffMatrix N *ᵥ y) ⟨j.val, by omega⟩ else 0) =
      (if hj : j.val + 1 < N then y ⟨j.val + 1, hj⟩ else y j) - y j := by
    by_cases hj : j.val + 1 < N
    · simp only [hj, ↓reduceDIte]
      rw [neumannDiffMatrix_mulVec]
    · simp only [hj, ↓reduceDIte]; ring
  rw [h1, h2]; ring

/-- `Matrix.neumannLaplacian1D N` is a Z-matrix for every `N : ℕ`. -/
theorem isZMatrix_neumannLaplacian1D (N : ℕ) : (neumannLaplacian1D N).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  simp only [neumannLaplacian1D_apply, hne, ↓reduceIte]
  split_ifs <;> norm_num

private lemma neumannLaplacian1D_mulVec_of_reflect {N : ℕ} (f : ℤ → ℝ)
    (hleft : f (-1) = f 0) (hright : 0 < N → f (N : ℤ) = f ((N : ℤ) - 1)) (i : Fin N) :
    (neumannLaplacian1D N *ᵥ fun j ↦ f (j.val : ℤ)) i =
      2 * f (i.val : ℤ) - f ((i.val : ℤ) - 1) - f ((i.val : ℤ) + 1) := by
  rw [neumannLaplacian1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec,
    neumannDiffMatrix_transpose_mulVec]
  have h1 : (if h1 : 0 < i.val then (neumannDiffMatrix N *ᵥ fun j ↦ f (j.val : ℤ)) ⟨i.val -
      1, by omega⟩
      else 0) = f (i.val : ℤ) - f ((i.val : ℤ) - 1) := by
    split_ifs with h1
    · rw [neumannDiffMatrix_mulVec]
      rw [show ((i.val - 1 + 1 : ℕ) : ℤ) = (i.val : ℤ) by omega,
        show ((i.val - 1 : ℕ) : ℤ) = (i.val : ℤ) - 1 by omega]
    · rw [show i.val = 0 by omega, Nat.cast_zero, zero_sub, hleft, sub_self]
  have h2 : (if h2 : i.val +
      1 < N then (neumannDiffMatrix N *ᵥ fun j ↦ f (j.val : ℤ)) ⟨i.val, by omega⟩
      else 0) = f ((i.val : ℤ) + 1) - f (i.val : ℤ) := by
    split_ifs with h2
    · rw [neumannDiffMatrix_mulVec]; push_cast; rfl
    · rw [show (i.val : ℤ) + 1 = (N : ℤ) by omega, show (i.val : ℤ) = (N : ℤ) - 1 by omega,
        hright (Nat.zero_lt_of_lt i.isLt), sub_self]
  rw [h1, h2]; ring

end NeumannLaplacian

/-! ### 2. Exact Eigenvalues and Discrete Cosine (DCT-II) Modes -/

section EigenvaluesAndModes

/-- The `k`-th eigenvalue of `Matrix.neumannLaplacian1D N`:
`λ_k(L_N) = 4 sin²(k π / (2 N))`. -/
noncomputable def neumannLaplacian1DEig (N : ℕ) (k : Fin N) : ℝ :=
  4 * Real.sin ((k.val : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2

/-- Definitional unfolding of `Matrix.neumannLaplacian1DEig`. -/
theorem neumannLaplacian1DEig_def (N : ℕ) (k : Fin N) :
    neumannLaplacian1DEig N k = 4 * Real.sin ((k.val : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 :=
  rfl

/-- Cosine form of `Matrix.neumannLaplacian1DEig`: `λ_k(L_N) = 2 - 2 cos(k π / N)`. -/
theorem neumannLaplacian1DEig_eq_two_sub_two_cos (N : ℕ) (k : Fin N) :
    neumannLaplacian1DEig N k = 2 - 2 * Real.cos ((k.val : ℝ) * Real.pi / (N : ℝ)) := by
  rw [neumannLaplacian1DEig_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  have h2 : (k.val : ℝ) * Real.pi / (N : ℝ) = 2 * ((k.val : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    field_simp
  rw [h2, Real.cos_two_mul, Real.cos_sq']; ring

/-- The zero-frequency eigenvalue vanishes: `λ_0(L_N) = 0`. -/
@[simp]
theorem neumannLaplacian1DEig_zero (N : ℕ) [NeZero N] : neumannLaplacian1DEig N 0 = 0 := by
  rw [neumannLaplacian1DEig_def, Fin.val_zero]; simp

/-- Every eigenvalue `neumannLaplacian1DEig N k` is nonnegative. -/
theorem neumannLaplacian1DEig_nonneg (N : ℕ) (k : Fin N) : 0 ≤ neumannLaplacian1DEig N k := by
  rw [neumannLaplacian1DEig_def]; positivity

/-- The eigenvalues `k ↦ neumannLaplacian1DEig N k` are strictly increasing on `Fin N`. -/
theorem strictMono_neumannLaplacian1DEig (N : ℕ) : StrictMono (neumannLaplacian1DEig N) := by
  intro k l hkl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  let α : ℝ := (k.val : ℝ) * Real.pi / (2 * (N : ℝ))
  let β : ℝ := (l.val : ℝ) * Real.pi / (2 * (N : ℝ))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_lt_β : α < β := by
    dsimp [α, β]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) Real.pi_pos) (by positivity)
  have hβ_lt : β < Real.pi / 2 := by
    dsimp [β]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hl : (l.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr l.isLt
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (hα_lt_β.trans hβ_lt).le⟩
      ⟨by linarith [Real.pi_pos], hβ_lt.le⟩ hα_lt_β
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith [hα_lt_β.trans hβ_lt, Real.pi_pos])
  change 4 * Real.sin α ^ 2 < 4 * Real.sin β ^ 2
  nlinarith

/-- Every nonzero frequency mode has a strictly positive eigenvalue: `k ≠ 0 → 0 < λ_k(L_N)`. -/
theorem neumannLaplacian1DEig_pos_of_ne_zero {N : ℕ} [NeZero N] {k : Fin N} (hk : k ≠ 0) :
    0 < neumannLaplacian1DEig N k := by
  rw [← neumannLaplacian1DEig_zero N]
  exact strictMono_neumannLaplacian1DEig N (Fin.pos_iff_ne_zero.mpr hk)

/-- Strict spectral upper bound: every eigenvalue of `Matrix.neumannLaplacian1D N` satisfies
`λ_k(L_N) < 4`. -/
theorem neumannLaplacian1DEig_lt_four (N : ℕ) (k : Fin N) : neumannLaplacian1DEig N k < 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  let α : ℝ := (k.val : ℝ) * Real.pi / (2 * (N : ℝ))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hα_lt.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hα_lt
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith [Real.pi_pos])
  change 4 * Real.sin α ^ 2 < 4
  nlinarith

/-- The `k`-th unnormalized **discrete cosine (DCT-II) mode** `c^{(k)} : Fin N → ℝ`, with `j`-th
component `cos(((2 j + 1) k π) / (2 N))`. -/
noncomputable def discreteCosineMode (N : ℕ) (k : Fin N) : Fin N → ℝ :=
  fun j ↦ Real.cos (((2 * (j.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)))

/-- Definitional unfolding of `Matrix.discreteCosineMode`. -/
theorem discreteCosineMode_def (N : ℕ) (k : Fin N) :
    discreteCosineMode N k =
      fun j ↦ Real.cos (((2 * (j.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ))) :=
  rfl

/-- Component formula for `Matrix.discreteCosineMode`. -/
@[simp, grind =]
theorem discreteCosineMode_apply (N : ℕ) (k j : Fin N) :
    discreteCosineMode N k j =
      Real.cos (((2 * (j.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ))) :=
  rfl

/-- The zero-frequency discrete cosine mode is the all-ones vector. -/
@[simp]
theorem discreteCosineMode_zero (N : ℕ) [NeZero N] : discreteCosineMode N 0 = 1 := by
  ext j; simp [discreteCosineMode_apply]

/-- **Exact DCT-II cosine eigenpair of `Matrix.neumannLaplacian1D`**:
`L_N *ᵥ c^{(k)} = λ_k(L_N) • c^{(k)}`. -/
theorem mulVec_neumannLaplacian1D_discreteCosineMode (N : ℕ) (k : Fin N) :
    neumannLaplacian1D N *ᵥ discreteCosineMode N k =
      neumannLaplacian1DEig N k • discreteCosineMode N k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  let f : ℤ → ℝ :=
    fun r ↦ Real.cos (((2 * (r : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)))
  have hleft : f (-1) = f 0 := by
    dsimp [f]
    rw [show ((2 * ((-1 : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        -(((2 * ((0 : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ))) by
      push_cast; ring, Real.cos_neg]
  have hright : 0 < N → f (N : ℤ) = f ((N : ℤ) - 1) := fun _ ↦ by
    dsimp [f]
    let α : ℝ := (k.val : ℝ) * Real.pi / (2 * (N : ℝ))
    have h1 : ((2 * ((N : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        (k.val : ℝ) * Real.pi + α := by
      dsimp [α]; push_cast; field_simp
    have h2 : ((2 * (((N : ℤ) - 1 : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        (k.val : ℝ) * Real.pi - α := by
      dsimp [α]; push_cast; field_simp; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]; ring
  ext i
  have hmode : discreteCosineMode N k = fun j ↦ f (j.val : ℤ) := by
    ext j; simp [f, discreteCosineMode_apply]
  rw [hmode, neumannLaplacian1D_mulVec_of_reflect f hleft hright i, Pi.smul_apply, smul_eq_mul,
    neumannLaplacian1DEig_eq_two_sub_two_cos]
  let θ : ℝ := (k.val : ℝ) * Real.pi / (N : ℝ)
  let ψ : ℝ := ((2 * (i.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ))
  have hm : ((2 * (((i.val : ℤ) - 1 : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ - θ := by
    dsimp [ψ, θ]; push_cast; field_simp; ring
  have hp : ((2 * (((i.val : ℤ) + 1 : ℤ) : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ + θ := by
    dsimp [ψ, θ]; push_cast; field_simp; ring
  change 2 * Real.cos ψ - f ((i.val : ℤ) - 1) - f ((i.val : ℤ) + 1) =
    (2 - 2 * Real.cos θ) * Real.cos ψ
  dsimp [f]; rw [hm, hp, Real.cos_sub, Real.cos_add]; ring

private lemma sum_cos_odd_mul_eq_zero {N : ℕ} {k : Fin N} (hk : k.val ≠ 0) :
    (∑ r ∈ Finset.range N,
      Real.cos ((2 * (r : ℝ) + 1) * ((k.val : ℝ) * Real.pi / (N : ℝ)))) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  let θ : ℝ := (k.val : ℝ) * Real.pi / (N : ℝ)
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) Real.pi_pos) hN_pos
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hN_pos]
    have hk_lt : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let g : ℕ → ℝ := fun r ↦ Real.sin (2 * (r : ℝ) * θ)
  have hstep : ∀ r : ℕ,
      2 * Real.sin θ * Real.cos ((2 * (r : ℝ) + 1) * θ) = g (r + 1) - g r := fun r ↦ by
    dsimp [g]
    have h1 : 2 * ((r + 1 : ℕ) : ℝ) * θ = (2 * (r : ℝ) + 1) * θ + θ := by push_cast; ring
    have h2 : 2 * (r : ℝ) * θ = (2 * (r : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htelesc : (2 * Real.sin θ) *
      (∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * θ)) = g N - g 0 := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Finset.range N, 2 * Real.sin θ * Real.cos ((2 * (r : ℝ) + 1) * θ)
        = ∑ r ∈ Finset.range N, (g (r + 1) - g r) := Finset.sum_congr rfl fun r _ ↦ hstep r
      _ = g N - g 0 := Finset.sum_range_sub g N
  have hgN : g N = 0 := by
    dsimp [g, θ]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hmul : 2 * (N : ℝ) * ((k.val : ℝ) * Real.pi / (N : ℝ)) =
        ((2 * k.val : ℕ) : ℝ) * Real.pi := by push_cast; field_simp
    rw [hmul, Real.sin_nat_mul_pi]
  have hmul0 : (2 * Real.sin θ) *
      (∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * θ)) = (2 * Real.sin θ) * 0 := by
    rw [htelesc, hgN]; simp [g]
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin θ ≠ 0) hmul0

/-- **Exact squared Euclidean norm of every discrete cosine mode**:
`c^{(k)} ⬝ᵥ c^{(k)} = N` if `k = 0`, and `N / 2` if `k ≠ 0`. -/
theorem dotProduct_discreteCosineMode_self (N : ℕ) (k : Fin N) :
    dotProduct (discreteCosineMode N k) (discreteCosineMode N k) =
      if k.val = 0 then (N : ℝ) else (N : ℝ) / 2 := by
  split_ifs with hk
  · simp [dotProduct, discreteCosineMode_apply, hk]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
    let θ : ℝ := (k.val : ℝ) * Real.pi / (N : ℝ)
    have hterm : ∀ j : Fin N,
        discreteCosineMode N k j * discreteCosineMode N k j =
          (1 + Real.cos ((2 * (j.val : ℝ) + 1) * θ)) * (2 : ℝ)⁻¹ := fun j ↦ by
      have harg : (2 * (j.val : ℝ) + 1) * θ =
          2 * (((2 * (j.val : ℝ) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ))) := by
        dsimp [θ]; field_simp
      simp only [discreteCosineMode_apply, ← sq]
      rw [harg, Real.cos_two_mul]; ring
    rw [dotProduct]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcos : (∑ j : Fin N, Real.cos ((2 * (j.val : ℝ) + 1) * θ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos ((2 * (r : ℝ) + 1) * θ))]
      exact sum_cos_odd_mul_eq_zero hk
    rw [hcos, add_zero, ← div_eq_mul_inv]

/-- **Mutual orthogonality of distinct discrete cosine modes**:
`c^{(k)} ⬝ᵥ c^{(l)} = 0` whenever `k ≠ l`. -/
theorem dotProduct_discreteCosineMode_eq_zero {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    dotProduct (discreteCosineMode N k) (discreteCosineMode N l) = 0 := by
  have hsym := (isSymm_neumannLaplacian1D N).dotProduct_mulVec_comm
    (x := discreteCosineMode N k) (y := discreteCosineMode N l)
  rw [mulVec_neumannLaplacian1D_discreteCosineMode,
    mulVec_neumannLaplacian1D_discreteCosineMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (discreteCosineMode N l)] at hsym
  have hsub :
      (neumannLaplacian1DEig N l - neumannLaplacian1DEig N k) *
        dotProduct (discreteCosineMode N k) (discreteCosineMode N l) = 0 := by linarith
  have hne : neumannLaplacian1DEig N l - neumannLaplacian1DEig N k ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hkl ((strictMono_neumannLaplacian1DEig N).injective h).symm
  exact (mul_eq_zero.mp hsub).resolve_left hne

end EigenvaluesAndModes

/-! ### 3. Orthonormal DCT-II Matrix and Spectral Diagonalization -/

section DCTTwo

/-- The `N × N` orthonormal Discrete Cosine Transform Type II (DCT-II) eigenvector matrix `C_N`,
with column `k` equal to `√(1 / N) • c^{(0)}` for `k = 0` and `√(2 / N) • c^{(k)}` for `k ≠ 0`. -/
noncomputable def dctTwoMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    (if k.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
      discreteCosineMode N k j

/-- Definitional unfolding of `Matrix.dctTwoMatrix`. -/
theorem dctTwoMatrix_def (N : ℕ) :
    dctTwoMatrix N =
      Matrix.of fun j k ↦
        (if k.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
          discreteCosineMode N k j :=
  rfl

/-- Entry formula for `Matrix.dctTwoMatrix`. -/
@[simp, grind =]
theorem dctTwoMatrix_apply (N : ℕ) (j k : Fin N) :
    dctTwoMatrix N j k =
      (if k.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
        discreteCosineMode N k j :=
  rfl

/-- Column orthonormality of the DCT-II matrix: `C_Nᵀ * C_N = 1`. -/
@[simp]
theorem dctTwoMatrix_transpose_mul_self (N : ℕ) : (dctTwoMatrix N)ᵀ * dctTwoMatrix N = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  let c : Fin N → ℝ :=
    fun m ↦ if m.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))
  have hsum : (∑ j : Fin N, (dctTwoMatrix N)ᵀ k j * dctTwoMatrix N j l) =
      (c k * c l) * dotProduct (discreteCosineMode N k) (discreteCosineMode N l) := by
    simp only [transpose_apply, dctTwoMatrix_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  rw [hsum]
  split_ifs with hkl
  · subst hkl
    rw [dotProduct_discreteCosineMode_self]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
    dsimp [c]
    split_ifs with hk
    · rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]; field_simp
    · rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]; field_simp
  · rw [dotProduct_discreteCosineMode_eq_zero hkl, mul_zero]

/-- Row orthonormality of the DCT-II matrix: `C_N * C_Nᵀ = 1`. -/
@[simp]
theorem dctTwoMatrix_mul_transpose (N : ℕ) : dctTwoMatrix N * (dctTwoMatrix N)ᵀ = 1 := by
  rw [mul_eq_one_comm]
  exact dctTwoMatrix_transpose_mul_self N

/-- `Matrix.dctTwoMatrix N` belongs to the real orthogonal group `O(N)`. -/
theorem dctTwoMatrix_mem_orthogonalGroup (N : ℕ) :
    dctTwoMatrix N ∈ orthogonalGroup (Fin N) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact dctTwoMatrix_mul_transpose N

/-- `Matrix.dctTwoMatrix N` is invertible (`IsUnit`). -/
theorem isUnit_dctTwoMatrix (N : ℕ) : IsUnit (dctTwoMatrix N) :=
  ⟨⟨dctTwoMatrix N, (dctTwoMatrix N)ᵀ,
    dctTwoMatrix_mul_transpose N, dctTwoMatrix_transpose_mul_self N⟩, rfl⟩

/-- The inverse of `Matrix.dctTwoMatrix N` equals its transpose. -/
@[simp]
theorem dctTwoMatrix_inv (N : ℕ) : (dctTwoMatrix N)⁻¹ = (dctTwoMatrix N)ᵀ :=
  inv_eq_right_inv (dctTwoMatrix_mul_transpose N)

/-- Eigenvector matrix equation for the 1D discrete Neumann Laplacian:
`L_N * C_N = C_N * diagonal (neumannLaplacian1DEig N)`. -/
theorem neumannLaplacian1D_mul_dctTwoMatrix (N : ℕ) :
    neumannLaplacian1D N * dctTwoMatrix N =
      dctTwoMatrix N * diagonal (neumannLaplacian1DEig N) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  let ck : ℝ := if k.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))
  have hlhs : (∑ j : Fin N, neumannLaplacian1D N i j * dctTwoMatrix N j k) =
      ck * (neumannLaplacian1D N *ᵥ discreteCosineMode N k) i := by
    simp only [dctTwoMatrix_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ck]; ring
  rw [hlhs, mulVec_neumannLaplacian1D_discreteCosineMode, Pi.smul_apply, smul_eq_mul,
    dctTwoMatrix_apply]
  dsimp [ck]; ring

/-- **Exact DCT-II spectral diagonalization of `Matrix.neumannLaplacian1D`**:
`L_N = C_N * diagonal (neumannLaplacian1DEig N) * C_Nᵀ`. -/
theorem neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal (N : ℕ) :
    neumannLaplacian1D N =
      dctTwoMatrix N * diagonal (neumannLaplacian1DEig N) * (dctTwoMatrix N)ᵀ := by
  calc neumannLaplacian1D N
      = neumannLaplacian1D N * (dctTwoMatrix N * (dctTwoMatrix N)ᵀ) := by
          rw [dctTwoMatrix_mul_transpose, Matrix.mul_one]
    _ = (neumannLaplacian1D N * dctTwoMatrix N) * (dctTwoMatrix N)ᵀ := by rw [Matrix.mul_assoc]
    _ = dctTwoMatrix N * diagonal (neumannLaplacian1DEig N) * (dctTwoMatrix N)ᵀ := by
          rw [neumannLaplacian1D_mul_dctTwoMatrix]

/-- Squared first-row (left-boundary) entry formula for `Matrix.dctTwoMatrix`:
`(C_N)_{0,k}² = 1 / N` for `k = 0`, and `(2 / N) cos²(k π / (2 N))` for `k ≠ 0`. -/
theorem dctTwoMatrix_zero_sq (N : ℕ) [NeZero N] (k : Fin N) :
    (dctTwoMatrix N 0 k) ^ 2 =
      if k.val = 0 then 1 / (N : ℝ)
      else (2 / (N : ℝ)) * Real.cos ((k.val : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
  simp only [dctTwoMatrix_apply, discreteCosineMode_apply, Fin.val_zero, Nat.cast_zero,
    mul_zero, zero_add, one_mul]
  split_ifs with hk
  · simp [hk]
  · rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]

/-- Right-boundary parity relation for `Matrix.dctTwoMatrix`:
`(C_N)_{N-1, k} = (-1)^k (C_N)_{0, k}`. -/
theorem dctTwoMatrix_last_eq (N : ℕ) (k : Fin N) :
    dctTwoMatrix N ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) zero_lt_one⟩ k =
      (-1 : ℝ) ^ k.val * dctTwoMatrix N ⟨0, Nat.zero_lt_of_lt k.isLt⟩ k := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN_pos, Nat.cast_one]
  simp only [dctTwoMatrix_apply, discreteCosineMode_apply, hcast, Nat.cast_zero, mul_zero,
    zero_add, one_mul]
  have harg : ((2 * ((N : ℝ) - 1) + 1) * (k.val : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      (k.val : ℝ) * Real.pi - (k.val : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    field_simp; ring
  rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

end DCTTwo

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 1`, `Fin 2`, and `Fin 3` -/

section Witnesses

/-- On a single node (`N = 1`), the discrete Neumann Laplacian vanishes identically. -/
theorem neumannLaplacian1D_one : neumannLaplacian1D 1 = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [neumannLaplacian1D_apply]

/-- On `Fin 2`, the constant vector `(1, 1)` lies in the kernel of `neumannLaplacian1D 2`. -/
theorem neumannLaplacian1D_two_mulVec_const :
    neumannLaplacian1D 2 *ᵥ (![1, 1] : Fin 2 → ℝ) = 0 := by
  have hconst : (![1, 1] : Fin 2 → ℝ) = Function.const (Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [hconst]
  exact neumannLaplacian1D_mulVec_const_eq_zero 2 1

/-- Sharpness witness on `Fin 2`: `neumannLaplacian1D 2` is positive semidefinite
(`posSemidef_neumannLaplacian1D 2`) but NOT positive definite. -/
theorem not_posDef_neumannLaplacian1D_two : ¬ (neumannLaplacian1D 2).PosDef := by
  intro hpd
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 0; norm_num at hval
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [neumannLaplacian1D_two_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On `Fin 2`, the alternating vector `(1, -1)` (orthogonal to `(1, 1)`) is an eigenvector of
`neumannLaplacian1D 2` with eigenvalue `2`. -/
theorem neumannLaplacian1D_two_mulVec_alt :
    neumannLaplacian1D 2 *ᵥ (![1, -1] : Fin 2 → ℝ) = (2 : ℝ) • (![1, -1] : Fin 2 → ℝ) ∧
      dotProduct (![1, 1] : Fin 2 → ℝ) (![1, -1] : Fin 2 → ℝ) = 0 := by
  constructor
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, neumannLaplacian1D_apply]
  · simp [dotProduct, Fin.sum_univ_two]

/-- Exact nonzero eigenvalue on `Fin 2`: `neumannLaplacian1DEig 2 1 = 2`. -/
theorem neumannLaplacian1DEig_two_one : neumannLaplacian1DEig 2 1 = 2 := by
  rw [neumannLaplacian1DEig_eq_two_sub_two_cos]
  have harg : (((1 : Fin 2).val : ℝ) * Real.pi) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
  rw [harg, Real.cos_pi_div_two]; ring

/-- Boundary vs. interior diagonal witness on `Fin 3`: boundary nodes carry diagonal `1` while the
interior node carries diagonal `2`. -/
theorem neumannLaplacian1D_three_diag :
    neumannLaplacian1D 3 0 0 = 1 ∧
      neumannLaplacian1D 3 1 1 = 2 ∧
      neumannLaplacian1D 3 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [neumannLaplacian1D_apply]

/-- Complete explicit spectral witness on `Fin 3`: eigenvalues `(0, 1, 3)` with orthogonal
eigenvectors `(1, 1, 1)`, `(1, 0, -1)`, and `(1, -2, 1)`. -/
theorem neumannLaplacian1D_three_eigenpairs :
    neumannLaplacian1DEig 3 0 = 0 ∧
      neumannLaplacian1DEig 3 1 = 1 ∧
      neumannLaplacian1DEig 3 2 = 3 ∧
      neumannLaplacian1D 3 *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ) ∧
      neumannLaplacian1D 3 *ᵥ (![1, -2, 1] : Fin 3 → ℝ) = (3 : ℝ) • (![1, -2, 1] : Fin 3 → ℝ) := by
  refine ⟨neumannLaplacian1DEig_zero 3, ?_, ?_, ?_, ?_⟩
  · rw [neumannLaplacian1DEig_eq_two_sub_two_cos]
    have harg : (((1 : Fin 3).val : ℝ) * Real.pi) / ((3 : ℕ) : ℝ) = Real.pi / 3 := by norm_num
    rw [harg, Real.cos_pi_div_three]; ring
  · rw [neumannLaplacian1DEig_eq_two_sub_two_cos]
    have harg : (((2 : Fin 3).val : ℝ) * Real.pi) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, neumannLaplacian1D_apply]
  · ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, neumannLaplacian1D_apply]

end Witnesses

end Matrix
