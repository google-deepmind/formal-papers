/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Finite-State Metropolis–Hastings, Bistochastic Quadratic Forms, and Graph Metropolis Walks

This module develops finite-state Metropolis–Hastings transition matrices and their
Billera–Diaconis `π`-weighted off-diagonal `ℓ¹` projection optimality, Gram contraction and
Dirichlet quadratic-form bounds for doubly stochastic matrices, and the simple random-walk and
uniformizing Metropolis transition matrices of a finite simple graph:

1. **Finite-state Metropolis–Hastings (`Matrix.metropolisHastings`)**: row-sum conservation,
   `π`-reversibility, `π`-stationarity, row-stochasticity, constant-weight reduction to `π = 1`,
   and the Billera–Diaconis geometric `ℓ¹` optimality theorem over `π`-reversible matrices.
2. **Doubly stochastic Gram matrices and symmetric quadratic forms**: closure of
   `doublyStochastic ℝ V` under `Q * Qᵀ`, quadratic form identity, left `ℓ²`
   contraction `(v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) ≤ v ⬝ᵥ v`, and paired quadratic identities enclosing the
   numerical range and spectrum of symmetric doubly stochastic matrices in `[-1, 1]`.
3. **Graph random-walk transition matrix (`SimpleGraph.walkMatrix`)**: degree-normalized adjacency
   transitions, row-stochasticity and `D^{1/2}` similarity to `1 - G.normLapMatrix` when degrees
   are positive, unconditional real-eigenvalue enclosure in `[-1, 1]`, characterization of
   eigenvalue `-1` by bipartite connected components, and regular-graph specialization.
4. **Uniformizing graph Metropolis matrix (`SimpleGraph.metropolisMatrix`) and witnesses**:
   unconditional symmetry, double stochasticity, quadratic and eigenvalue bounds in `[-1, 1]`,
   identification with `Matrix.metropolisHastings G.walkMatrix 1` and off-diagonal `ℓ¹` optimality,
   regular-graph coincidence with `G.walkMatrix`, and `[Nontrivial]` witnesses on `pathGraph 3`
   and `Fin 2`.

## Main declarations

- **Finite-state Metropolis–Hastings (`Matrix`)**: `Matrix.metropolisHastings`,
  `Matrix.mul_metropolisHastings_comm`, `Matrix.vecMul_metropolisHastings_self`,
  `Matrix.metropolisHastings_mem_rowStochastic`,
  `Matrix.metropolisHastings_one_mem_doublyStochastic`,
  `Matrix.sum_offDiag_abs_metropolisHastings_sub`, `Matrix.sum_offDiag_abs_metropolisHastings_le`,
  `Matrix.sum_offDiag_abs_metropolisHastings_one_le`.
- **Doubly stochastic Gram & quadratic forms (`Matrix`)**:
  `Matrix.mul_transpose_mem_doublyStochastic`, `Matrix.dotProduct_mul_transpose_mulVec`,
  `Matrix.vecMul_dotProduct_self_le_of_mem_doublyStochastic`,
  `Matrix.dotProduct_self_sub_mulVec_of_symm_doublyStochastic`,
  `Matrix.dotProduct_self_add_mulVec_of_symm_doublyStochastic`,
  `Matrix.IsHermitian.eigenvalues₀_mem_Icc_of_mem_doublyStochastic`.
- **Graph random-walk & Metropolis matrices (`SimpleGraph`)**: `SimpleGraph.walkMatrix`,
  `SimpleGraph.sqrtDegMatrix_mul_walkMatrix_mul_invSqrtDegMatrix`,
  `SimpleGraph.charpoly_walkMatrix_eq`, `SimpleGraph.walkMatrix_eigenvalue_mem_Icc`,
  `SimpleGraph.exists_walkMatrix_mulVec_eq_neg_smul_iff`,
  `SimpleGraph.Connected.exists_walkMatrix_mulVec_eq_neg_smul_iff_isBipartite`,
  `SimpleGraph.metropolisMatrix`, `SimpleGraph.metropolisMatrix_mem_doublyStochastic`,
  `SimpleGraph.eigenvalues₀_metropolisMatrix_mem_Icc`,
  `SimpleGraph.metropolisMatrix_eq_metropolisHastings_walkMatrix_one`,
  `SimpleGraph.sum_offDiag_abs_metropolisMatrix_sub_walkMatrix_le`,
  `SimpleGraph.IsRegularOfDegree.metropolisMatrix_eq_walkMatrix`.

## References

* Moon Duchin, James M. Murphy, Thomas Weighill, *Measuring Segregation via Analysis on Graphs*,
  arXiv:2112.10708 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

/-! ### 1. Finite-State Metropolis–Hastings and Billera–Diaconis `ℓ¹` Optimality -/

namespace Matrix

section MetropolisHastings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite-state Metropolis–Hastings matrix associated with a proposal matrix `K : Matrix V V ℝ`
and weight vector `π : V → ℝ`: off-diagonal entries `(i, j)` (`i ≠ j`) are
`min (K i j) (π j / π i * K j i)`, and diagonal entries `(i, i)` make every row sum to `1`. -/
noncomputable def metropolisHastings (K : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ Finset.univ.erase i, min (K i k) (π k / π i * K k i)
    else min (K i j) (π j / π i * K j i)

/-- Definitional expansion of `Matrix.metropolisHastings`. -/
theorem metropolisHastings_def (K : Matrix V V ℝ) (π : V → ℝ) :
    metropolisHastings K π = Matrix.of fun i j ↦
      if i = j then 1 - ∑ k ∈ Finset.univ.erase i, min (K i k) (π k / π i * K k i)
      else min (K i j) (π j / π i * K j i) := rfl

@[simp, grind =]
theorem metropolisHastings_apply_of_ne (K : Matrix V V ℝ) (π : V → ℝ) {i j : V} (hij : i ≠ j) :
    metropolisHastings K π i j = min (K i j) (π j / π i * K j i) := by
  simp [metropolisHastings_def, hij]

@[simp, grind =]
theorem metropolisHastings_apply_self (K : Matrix V V ℝ) (π : V → ℝ) (i : V) :
    metropolisHastings K π i i =
      1 - ∑ k ∈ Finset.univ.erase i, min (K i k) (π k / π i * K k i) := by
  simp [metropolisHastings_def]

/-- Every row of `Matrix.metropolisHastings K π` sums to `1`. -/
theorem sum_row_metropolisHastings (K : Matrix V V ℝ) (π : V → ℝ) (i : V) :
    ∑ j : V, metropolisHastings K π i j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisHastings_apply_self,
    Finset.sum_congr rfl fun j hj ↦
      metropolisHastings_apply_of_ne K π (Finset.ne_of_mem_erase hj).symm, sub_add_cancel]

/-- Right-multiplying `Matrix.metropolisHastings K π` by the all-ones vector returns `1`. -/
theorem metropolisHastings_mulVec_one (K : Matrix V V ℝ) (π : V → ℝ) :
    metropolisHastings K π *ᵥ 1 = 1 := by
  ext i; simp [Matrix.mulVec, dotProduct, sum_row_metropolisHastings]

/-- Pointwise detailed balance (`π`-reversibility) for `Matrix.metropolisHastings K π` when
`∀ i, 0 < π i`. -/
theorem mul_metropolisHastings_comm (K : Matrix V V ℝ) {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (i j : V) : π i * metropolisHastings K π i j = π j * metropolisHastings K π j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [metropolisHastings_apply_of_ne K π hij, metropolisHastings_apply_of_ne K π (Ne.symm hij),
      mul_min_of_nonneg _ _ (hπ i).le, mul_min_of_nonneg _ _ (hπ j).le,
      show π i * (π j / π i * K j i) = π j * K j i by field_simp [(hπ i).ne'],
      show π j * (π i / π j * K i j) = π i * K i j by field_simp [(hπ j).ne'], min_comm]

/-- Any positive weight vector `π` is left-stationary for `Matrix.metropolisHastings K π`. -/
theorem vecMul_metropolisHastings_self (K : Matrix V V ℝ) {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    π ᵥ* metropolisHastings K π = π := by
  ext j; simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_congr rfl fun i _ ↦ mul_metropolisHastings_comm K hπ i j,
    ← Finset.mul_sum, sum_row_metropolisHastings, mul_one]

/-- When `K` is row-stochastic and `π` is positive, `Matrix.metropolisHastings K π` is
row-stochastic. -/
theorem metropolisHastings_mem_rowStochastic {K : Matrix V V ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ V) {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    metropolisHastings K π ∈ Matrix.rowStochastic ℝ V := by
  refine ⟨fun i j ↦ ?_, metropolisHastings_mulVec_one K π⟩
  by_cases hij : i = j
  · subst hij; rw [metropolisHastings_apply_self, sub_nonneg]
    calc ∑ k ∈ Finset.univ.erase i, min (K i k) (π k / π i * K k i)
        ≤ ∑ k ∈ Finset.univ.erase i, K i k := Finset.sum_le_sum fun k _ ↦ min_le_left _ _
      _ ≤ K i i + ∑ k ∈ Finset.univ.erase i, K i k :=
          le_add_of_nonneg_left (Matrix.nonneg_of_mem_rowStochastic hK)
      _ = ∑ k : V, K i k := Finset.add_sum_erase _ _ (Finset.mem_univ i)
      _ = 1 := Matrix.sum_row_of_mem_rowStochastic hK i
  · rw [metropolisHastings_apply_of_ne K π hij]
    exact le_min (Matrix.nonneg_of_mem_rowStochastic hK)
      (mul_nonneg (div_nonneg (hπ j).le (hπ i).le) (Matrix.nonneg_of_mem_rowStochastic hK))

/-- Constant positive weights `c > 0` yield the same Metropolis–Hastings matrix as `1`. -/
theorem metropolisHastings_const (K : Matrix V V ℝ) {c : ℝ} (hc : 0 < c) :
    metropolisHastings K (fun _ ↦ c) = metropolisHastings K 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, div_self hc.ne']

/-- Off-diagonal entries of `Matrix.metropolisHastings K 1` equal `min (K i j) (K j i)`. -/
theorem metropolisHastings_one_apply_of_ne (K : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    metropolisHastings K 1 i j = min (K i j) (K j i) := by simp [hij]

/-- For uniform weights `1`, `Matrix.metropolisHastings K 1` is symmetric. -/
theorem isSymm_metropolisHastings_one (K : Matrix V V ℝ) : (metropolisHastings K 1).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · rw [metropolisHastings_one_apply_of_ne K (Ne.symm hij),
      metropolisHastings_one_apply_of_ne K hij, min_comm]

/-- For uniform weights `1`, `Matrix.metropolisHastings K 1` is Hermitian. -/
theorem isHermitian_metropolisHastings_one (K : Matrix V V ℝ) :
    (metropolisHastings K 1).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_metropolisHastings_one K)

/-- When `K` is row-stochastic, `Matrix.metropolisHastings K 1` is doubly stochastic. -/
theorem metropolisHastings_one_mem_doublyStochastic {K : Matrix V V ℝ}
    (hK : K ∈ Matrix.rowStochastic ℝ V) :
    metropolisHastings K 1 ∈ doublyStochastic ℝ V := by
  have hrow := metropolisHastings_mem_rowStochastic hK fun _ ↦ one_pos
  refine ⟨fun i j ↦ hrow.1 i j, hrow.2, ?_⟩
  rw [← Matrix.mulVec_transpose, (isSymm_metropolisHastings_one K).eq]; exact hrow.2

private lemma sum_univ_erase_swap (f : V → V → ℝ) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, f j i := by
  have herase (h : V → ℝ) (i : V) :
      ∑ j ∈ Finset.univ.erase i, h j = ∑ j : V, if j = i then 0 else h j := by
    rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then 0 else h j) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  simp_rw [herase]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma double_sum_erase_eq_add_swap (f : V → V → ℝ) :
    2 * (∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, (f i j + f j i) := by
  calc 2 * (∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j)
      = (∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j) +
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, f j i := by rw [two_mul, sum_univ_erase_swap f]
    _ = ∑ i : V, ∑ j ∈ Finset.univ.erase i, (f i j + f j i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm

private lemma abs_min_sub_add_abs_min_sub (a b : ℝ) :
    |min a b - a| + |min b a - b| = |a - b| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_right hab, sub_self, abs_zero, zero_add,
      abs_of_nonpos (sub_nonpos.mpr hab)]
  · rw [min_eq_right hba, min_eq_left hba, sub_self, abs_zero, add_zero,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]

private lemma mul_abs_metropolisHastings_sub_of_ne (K : Matrix V V ℝ) {π : V → ℝ}
    (hπ : ∀ i, 0 < π i) {i j : V} (hij : i ≠ j) :
    π i * |metropolisHastings K π i j - K i j| =
      |min (π i * K i j) (π j * K j i) - π i * K i j| := by
  rw [metropolisHastings_apply_of_ne K π hij, ← abs_of_pos (hπ i), ← abs_mul, mul_sub,
    abs_of_pos (hπ i), mul_min_of_nonneg _ _ (hπ i).le]
  have hmul : π i * (π j / π i * K j i) = π j * K j i := by field_simp [(hπ i).ne']
  rw [hmul]

/-- Exact `π`-weighted off-diagonal `ℓ¹` distance between `Matrix.metropolisHastings K π` and `K`:
it equals half the total detailed-balance asymmetry of `(K, π)`. -/
theorem sum_offDiag_abs_metropolisHastings_sub (K : Matrix V V ℝ) {π : V → ℝ}
    (hπ : ∀ i, 0 < π i) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, π i * |metropolisHastings K π i j - K i j|) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, |π i * K i j - π j * K j i| := by
  let f : V → V → ℝ := fun i j ↦ π i * |metropolisHastings K π i j - K i j|
  have hdouble : 2 * (∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, |π i * K i j - π j * K j i| := by
    rw [double_sum_erase_eq_add_swap f]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    dsimp [f]
    rw [mul_abs_metropolisHastings_sub_of_ne K hπ hij,
      mul_abs_metropolisHastings_sub_of_ne K hπ hij.symm, abs_min_sub_add_abs_min_sub]
  linarith

/-- **Billera–Diaconis `π`-weighted off-diagonal `ℓ¹` optimality**: for positive weights `π`,
`Matrix.metropolisHastings K π` minimizes `∑ i, ∑ j ≠ i, π i * |Q i j - K i j|` over all
`π`-reversible matrices `Q`. -/
theorem sum_offDiag_abs_metropolisHastings_le (K : Matrix V V ℝ) {π : V → ℝ}
    (hπ : ∀ i, 0 < π i) {Q : Matrix V V ℝ} (hQ : ∀ i j, π i * Q i j = π j * Q j i) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, π i * |metropolisHastings K π i j - K i j|) ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, π i * |Q i j - K i j| := by
  rw [sum_offDiag_abs_metropolisHastings_sub K hπ]
  let g : V → V → ℝ := fun i j ↦ π i * |Q i j - K i j|
  have hbound : (∑ i : V, ∑ j ∈ Finset.univ.erase i, |π i * K i j - π j * K j i|) ≤
      2 * ∑ i : V, ∑ j ∈ Finset.univ.erase i, g i j := by
    rw [double_sum_erase_eq_add_swap g]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [g]
    have h1 : π i * |Q i j - K i j| = |π i * K i j - π i * Q i j| := by
      rw [← abs_of_pos (hπ i), ← abs_mul, mul_sub, abs_of_pos (hπ i), abs_sub_comm]
    have h2 : π j * |Q j i - K j i| = |π i * Q i j - π j * K j i| := by
      rw [← abs_of_pos (hπ j), ← abs_mul, mul_sub, abs_of_pos (hπ j), hQ i j]
    rw [h1, h2]; exact abs_sub_le (π i * K i j) (π i * Q i j) (π j * K j i)
  linarith

/-- Uniform-weight Billera–Diaconis `ℓ¹` optimality over all symmetric matrices `Q`. -/
theorem sum_offDiag_abs_metropolisHastings_one_le (K : Matrix V V ℝ) {Q : Matrix V V ℝ}
    (hQ : Q.IsSymm) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, |metropolisHastings K 1 i j - K i j|) ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Q i j - K i j| := by
  simpa only [Pi.one_apply, one_mul] using
    sum_offDiag_abs_metropolisHastings_le (π := 1) K (fun _ ↦ one_pos)
      (fun i j ↦ by simp [hQ.apply j i])

end MetropolisHastings

/-! ### 2. Doubly Stochastic Gram Contraction and Symmetric Quadratic Forms -/

section GramBasic

variable {V : Type*} [Fintype V]

/-- The quadratic form of `Q * Qᵀ` at `v` equals `(v ᵥ* Q) ⬝ᵥ (v ᵥ* Q)`. -/
theorem dotProduct_mul_transpose_mulVec (Q : Matrix V V ℝ) (v : V → ℝ) :
    v ⬝ᵥ ((Q * Qᵀ) *ᵥ v) = (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

end GramBasic

section DoublyStochasticQuadratic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `Q` is doubly stochastic, then `Q * Qᵀ` is also doubly stochastic. -/
theorem mul_transpose_mem_doublyStochastic {Q : Matrix V V ℝ} (hQ : Q ∈ doublyStochastic ℝ V) :
    Q * Qᵀ ∈ doublyStochastic ℝ V :=
  Submonoid.mul_mem _ hQ (transpose_mem_doublyStochastic_iff.mpr hQ)

/-- Left multiplication by any doubly stochastic matrix `Q` contracts the Euclidean norm squared:
`(v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) ≤ v ⬝ᵥ v`. -/
theorem vecMul_dotProduct_self_le_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) : (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) ≤ v ⬝ᵥ v := by
  have hcol_le (j : V) : (v ᵥ* Q) j * (v ᵥ* Q) j ≤ ∑ i : V, Q i j * (v i * v i) := by
    let c : ℝ := (v ᵥ* Q) j
    have hnn : 0 ≤ ∑ i : V, Q i j * (v i - c) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (sq_nonneg _)
    have hterm : ∑ i : V, Q i j * (v i - c) ^ 2 = (∑ i : V, Q i j * (v i * v i)) -
        2 * c * (∑ i : V, v i * Q i j) + c * c * ∑ i : V, Q i j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hvc : ∑ i : V, v i * Q i j = c := rfl
    rw [hterm, hvc, sum_col_of_mem_doublyStochastic hQ j] at hnn; linarith
  calc (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q)
      = ∑ j : V, (v ᵥ* Q) j * (v ᵥ* Q) j := rfl
    _ ≤ ∑ j : V, ∑ i : V, Q i j * (v i * v i) := Finset.sum_le_sum fun j _ ↦ hcol_le j
    _ = ∑ i : V, (∑ j : V, Q i j) * (v i * v i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ = v ⬝ᵥ v := by simp only [sum_row_of_mem_doublyStochastic hQ, one_mul, dotProduct]

private lemma symm_doublyStochastic_sum_parts {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hSymm : Q.IsSymm) (x : V → ℝ) :
    (∑ i : V, ∑ j : V, Q i j * (x i * x i)) = x ⬝ᵥ x ∧
      (∑ i : V, ∑ j : V, Q i j * (x j * x j)) = x ⬝ᵥ x ∧
      (∑ i : V, ∑ j : V, Q i j * (x i * x j)) = x ⬝ᵥ (Q *ᵥ x) := by
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ i : V, ∑ j : V, Q i j * (x i * x i)
        = ∑ i : V, (∑ j : V, Q i j) * (x i * x i) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = x ⬝ᵥ x := by simp only [sum_row_of_mem_doublyStochastic hQ, one_mul, dotProduct]
  · rw [Finset.sum_comm]
    calc ∑ j : V, ∑ i : V, Q i j * (x j * x j)
        = ∑ j : V, (∑ i : V, Q j i) * (x j * x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          exact congrArg (· * (x j * x j)) (Finset.sum_congr rfl fun i _ ↦ hSymm.apply j i)
      _ = x ⬝ᵥ x := by simp only [sum_row_of_mem_doublyStochastic hQ, one_mul, dotProduct]
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dirichlet difference identity for a symmetric doubly stochastic matrix `Q`. -/
theorem dotProduct_self_sub_mulVec_of_symm_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hSymm : Q.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ x - x ⬝ᵥ (Q *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, Q i j * (x i - x j) ^ 2 := by
  obtain ⟨h1, h2, hcross⟩ := symm_doublyStochastic_sum_parts hQ hSymm x
  have hexp : ∑ i : V, ∑ j : V, Q i j * (x i - x j) ^ 2 =
      (∑ i : V, ∑ j : V, Q i j * (x i * x i)) - 2 * (∑ i : V, ∑ j : V, Q i j * (x i * x j)) +
        ∑ i : V, ∑ j : V, Q i j * (x j * x j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, h1, h2, hcross]; ring

/-- Paired-sum identity for a symmetric doubly stochastic matrix `Q`. -/
theorem dotProduct_self_add_mulVec_of_symm_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hSymm : Q.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ x + x ⬝ᵥ (Q *ᵥ x) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, Q i j * (x i + x j) ^ 2 := by
  obtain ⟨h1, h2, hcross⟩ := symm_doublyStochastic_sum_parts hQ hSymm x
  have hexp : ∑ i : V, ∑ j : V, Q i j * (x i + x j) ^ 2 =
      (∑ i : V, ∑ j : V, Q i j * (x i * x i)) + 2 * (∑ i : V, ∑ j : V, Q i j * (x i * x j)) +
        ∑ i : V, ∑ j : V, Q i j * (x j * x j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, h1, h2, hcross]; ring

/-- Quadratic lower bound `-(x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)` for symmetric doubly stochastic `Q`. -/
theorem neg_dotProduct_le_mulVec_of_symm_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hSymm : Q.IsSymm) (x : V → ℝ) :
    -(x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ x + x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_self_add_mulVec_of_symm_doublyStochastic hQ hSymm x]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (sq_nonneg _))
  linarith

/-- Quadratic upper bound `x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x` for symmetric doubly stochastic `Q`. -/
theorem dotProduct_mulVec_le_of_symm_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hSymm : Q.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x := by
  have hnn : 0 ≤ x ⬝ᵥ x - x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_self_sub_mulVec_of_symm_doublyStochastic hQ hSymm x]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (sq_nonneg _))
  linarith

/-- Every sorted eigenvalue of a Hermitian doubly stochastic matrix `Q : Matrix V V ℝ` lies in
`[-1, 1]`. -/
theorem IsHermitian.eigenvalues₀_mem_Icc_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hH : Q.IsHermitian) (hQ : Q ∈ doublyStochastic ℝ V) (i : Fin (Fintype.card V)) :
    hH.eigenvalues₀ i ∈ Set.Icc (-1 : ℝ) 1 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := hH.eigenvectorBasis
  have hre : hH.eigenvalues₀ i = dotProduct (⇑(b j)) (Q *ᵥ ⇑(b j)) := by
    have heq := hH.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [← hH.eigenvalues_apply_equivOfCardEq i]; exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  exact ⟨by linarith [neg_dotProduct_le_mulVec_of_symm_doublyStochastic hQ hH.isSymm (⇑(b j))],
    by linarith [dotProduct_mulVec_le_of_symm_doublyStochastic hQ hH.isSymm (⇑(b j))]⟩

end DoublyStochasticQuadratic

end Matrix

/-! ### 3. Graph Random-Walk Transition Matrix and Eigenvalue `-1` Bipartiteness -/

namespace SimpleGraph

section WalkMatrixBasic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The simple random-walk transition matrix `D⁻¹ A` of a finite simple graph `G`: entry `(i, j)`
is `(G.adjMatrix ℝ i j) / (G.degree i : ℝ)`, evaluating to `0` at isolated vertices. -/
noncomputable def walkMatrix : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (G.adjMatrix ℝ i j) / (G.degree i : ℝ)

/-- Definitional expansion of `SimpleGraph.walkMatrix`. -/
theorem walkMatrix_def :
    G.walkMatrix = Matrix.of fun i j ↦ (G.adjMatrix ℝ i j) / (G.degree i : ℝ) := rfl

@[simp, grind =]
theorem walkMatrix_apply (i j : V) :
    G.walkMatrix i j = (G.adjMatrix ℝ i j) / (G.degree i : ℝ) := rfl

@[grind =]
theorem walkMatrix_apply_self (i : V) : G.walkMatrix i i = 0 := by simp

/-- Along an edge `G.Adj i j`, `G.walkMatrix i j = (G.degree i : ℝ)⁻¹`. -/
theorem walkMatrix_apply_of_adj {i j : V} (h : G.Adj i j) :
    G.walkMatrix i j = (G.degree i : ℝ)⁻¹ := by simp [h]

/-- On a non-edge `¬ G.Adj i j`, `G.walkMatrix i j = 0`. -/
theorem walkMatrix_apply_of_not_adj {i j : V} (h : ¬ G.Adj i j) : G.walkMatrix i j = 0 := by
  simp [h]

/-- Unconditional matrix factorization `G.walkMatrix = D⁻¹ * A` (using `0⁻¹ = 0` at isolated
vertices). -/
theorem walkMatrix_eq_diagonal_inv_mul_adjMatrix [DecidableEq V] :
    G.walkMatrix = Matrix.diagonal (fun i ↦ (G.degree i : ℝ)⁻¹) * G.adjMatrix ℝ := by
  ext i j; rw [Matrix.diagonal_mul, walkMatrix_apply, div_eq_inv_mul]

omit [Fintype V] in
private lemma adjMatrix_real_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

private lemma sum_adjMatrix_row_eq_degree (i : V) :
    ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
  rw [G.degree_eq_sum_if_adj]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [adjMatrix_apply]

/-- When every vertex of `G` has positive degree, `G.walkMatrix *ᵥ 1 = 1`. -/
theorem walkMatrix_mulVec_one (hdeg : ∀ i, 0 < G.degree i) : G.walkMatrix *ᵥ 1 = 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, Pi.one_apply, mul_one, ← Finset.sum_div,
    G.sum_adjMatrix_row_eq_degree i]
  exact div_self (Nat.cast_ne_zero.mpr (hdeg i).ne')

/-- On a nonempty finite simple graph with no isolated vertices, `1` is a real eigenvalue of
`G.walkMatrix`. -/
theorem exists_ne_zero_walkMatrix_mulVec_eq_one [Nonempty V] (hdeg : ∀ i, 0 < G.degree i) :
    ∃ v ≠ 0, G.walkMatrix *ᵥ v = (1 : ℝ) • v :=
  ⟨1, fun h10 ↦ one_ne_zero (congrFun h10 (Classical.arbitrary V)),
    by rw [G.walkMatrix_mulVec_one hdeg, one_smul]⟩

/-- Every real eigenvalue `μ` of `G.walkMatrix` lies in `[-1, 1]`, unconditionally in `G`. -/
theorem walkMatrix_eigenvalue_mem_Icc {μ : ℝ} (hμ : ∃ v ≠ 0, G.walkMatrix *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨v, hv, heig⟩ := hμ
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  obtain ⟨u, -, hu_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x ↦ |v x|) ⟨x₀, Finset.mem_univ x₀⟩
  have hvu_pos : 0 < |v u| := (abs_pos.mpr hx₀).trans_le (hu_max x₀ (Finset.mem_univ x₀))
  have heq_u : (G.walkMatrix *ᵥ v) u = μ * v u := congrFun heig u
  have habs_le : |μ| * |v u| ≤ |v u| := by
    rw [← abs_mul, ← heq_u]; simp only [Matrix.mulVec, dotProduct, walkMatrix_apply]
    by_cases hdu : G.degree u = 0
    · simp [hdu, hvu_pos.le]
    · have hdpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdu)
      calc |∑ j : V, G.adjMatrix ℝ u j / (G.degree u : ℝ) * v j|
          ≤ ∑ j : V, |G.adjMatrix ℝ u j / (G.degree u : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ j : V, G.adjMatrix ℝ u j * |v j|) / (G.degree u : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (div_nonneg (G.adjMatrix_real_nonneg u j) hdpos.le),
              div_mul_eq_mul_div]
        _ ≤ (∑ j : V, G.adjMatrix ℝ u j * |v u|) / (G.degree u : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hu_max j (Finset.mem_univ j))
                (G.adjMatrix_real_nonneg u j)) hdpos.le
        _ = |v u| := by
            rw [← Finset.sum_mul, G.sum_adjMatrix_row_eq_degree u,
              mul_div_cancel_left₀ _ hdpos.ne']
  exact abs_le.mp (le_of_mul_le_mul_right (by simpa using habs_le) hvu_pos)

/-- For a finite simple graph `G` with positive degrees, `-1` is a real eigenvalue of
`G.walkMatrix` if and only if `G` possesses a bipartite connected component. -/
theorem exists_walkMatrix_mulVec_eq_neg_smul_iff (hdeg : ∀ i, 0 < G.degree i) :
    (∃ v ≠ 0, G.walkMatrix *ᵥ v = (-1 : ℝ) • v) ↔
      ∃ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite := by
  constructor
  · rintro ⟨v, hv, heig⟩
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
    obtain ⟨u, -, hu_max⟩ :=
      Finset.exists_max_image Finset.univ (fun x ↦ |v x|) ⟨x₀, Finset.mem_univ x₀⟩
    let M : ℝ := |v u|
    have hM_pos : 0 < M := (abs_pos.mpr hx₀).trans_le (hu_max x₀ (Finset.mem_univ x₀))
    have hstep {x w : V} (hadj : G.Adj x w) (hxM : |v x| = M) : v w = -v x := by
      have hrow := congrFun heig x
      simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, Pi.smul_apply, neg_smul, one_smul,
        div_mul_eq_mul_div, ← Finset.sum_div] at hrow
      have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (hdeg x)
      have hsum_eq : ∑ y : V, G.adjMatrix ℝ x y * v y = -(G.degree x : ℝ) * v x := by
        rw [div_eq_iff hdx_pos.ne'] at hrow; linarith
      have hsum_zero : ∑ y : V, G.adjMatrix ℝ x y * (v y + v x) = 0 := by
        calc ∑ y : V, G.adjMatrix ℝ x y * (v y + v x)
            = (∑ y : V, G.adjMatrix ℝ x y * v y) + (∑ y : V, G.adjMatrix ℝ x y) * v x := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
          _ = 0 := by rw [hsum_eq, G.sum_adjMatrix_row_eq_degree x]; ring
      have hvx_ne : v x ≠ 0 := abs_ne_zero.mp (hxM.symm ▸ hM_pos.ne')
      have hsum_vx : ∑ y : V, G.adjMatrix ℝ x y * (v x * (v y + v x)) = 0 := by
        have heq : ∀ y : V, G.adjMatrix ℝ x y * (v x * (v y + v x)) =
            v x * (G.adjMatrix ℝ x y * (v y + v x)) := fun y ↦ by ring
        simp_rw [heq, ← Finset.mul_sum, hsum_zero, mul_zero]
      have hnn : ∀ y ∈ (Finset.univ : Finset V),
          0 ≤ G.adjMatrix ℝ x y * (v x * (v y + v x)) := fun y _ ↦ by
        have h1 : |v x * v y| ≤ M * M := by
          rw [abs_mul, hxM]
          exact mul_le_mul_of_nonneg_left (hu_max y (Finset.mem_univ y)) hM_pos.le
        have hsq : v x * v x = M * M := by rw [← sq, ← sq_abs, hxM, sq]
        exact mul_nonneg (G.adjMatrix_real_nonneg x y) (by linarith [(abs_le.mp h1).1])
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_vx w (Finset.mem_univ w)
      simp only [adjMatrix_apply, hadj, ↓reduceIte, one_mul, mul_eq_zero, hvx_ne, false_or] at hw0
      linarith
    have hreach {x z : V} (hr : G.Reachable x z) (hxM : |v x| = M) : |v z| = M := by
      obtain ⟨p⟩ := hr; induction p with
      | nil => exact hxM
      | @cons a b z hadj _ ih => exact ih (by rw [hstep hadj hxM, abs_neg, hxM])
    refine ⟨G.connectedComponentMk u,
      ⟨Coloring.mk (fun x ↦ if 0 < v x.val then (0 : Fin 2) else 1) fun {x y} hadj ↦ ?_⟩⟩
    have hxM : |v x.val| = M := hreach (ConnectedComponent.eq.mp x.property.symm) rfl
    have hvy : v y.val = -v x.val := hstep hadj hxM
    rcases lt_or_gt_of_ne (abs_ne_zero.mp (hxM.symm ▸ hM_pos.ne')) with hvx_neg | hvx_pos
    · simp [not_lt.mpr hvx_neg.le, show 0 < v y.val by linarith]
    · simp [hvx_pos, not_lt.mpr (show v y.val < 0 by linarith).le]
  · rintro ⟨c, ⟨col⟩⟩
    classical
    let v : V → ℝ := fun x ↦ if hx : x ∈ c.supp then (if col ⟨x, hx⟩ = 0 then 1 else -1) else 0
    have hv_ne : v ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
      refine Function.ne_iff.mpr ⟨x₀, ?_⟩; simp only [v, hx₀, ↓reduceDIte]; split_ifs <;> norm_num
    refine ⟨v, hv_ne, ?_⟩
    ext x
    simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, Pi.smul_apply, neg_smul, one_smul]
    by_cases hx : x ∈ c.supp
    · have hv_adj (y : V) (hadj : G.Adj x y) : v y = -v x := by
        have hy : y ∈ c.supp := (c.mem_supp_congr_adj hadj).mp hx
        have hne_col : col ⟨x, hx⟩ ≠ col ⟨y, hy⟩ := col.valid hadj
        simp only [v, hx, hy, ↓reduceDIte]
        rcases eq_or_ne (col ⟨x, hx⟩) 0 with h1 | h1 <;>
          rcases eq_or_ne (col ⟨y, hy⟩) 0 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_col
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (by omega : col ⟨x, hx⟩ = col ⟨y, hy⟩) hne_col
      have hsum : ∑ y : V, G.adjMatrix ℝ x y / (G.degree x : ℝ) * v y =
          (∑ y : V, G.adjMatrix ℝ x y) * (-v x) / (G.degree x : ℝ) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hadj : G.Adj x y
        · rw [hv_adj y hadj, div_mul_eq_mul_div]
        · simp [adjMatrix_apply, hadj]
      rw [hsum, G.sum_adjMatrix_row_eq_degree x,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hdeg x).ne')]
    · have hvx : v x = 0 := by simp only [v, hx, ↓reduceDIte]
      rw [hvx, neg_zero]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hadj : G.Adj x y
      · have hy : y ∉ c.supp := fun hy ↦ hx ((c.mem_supp_congr_adj hadj).mpr hy)
        have hvy : v y = 0 := by simp only [v, hy, ↓reduceDIte]
        rw [hvy, mul_zero]
      · simp [adjMatrix_apply, hadj]

variable {G} in
/-- For a connected finite simple graph `G` with positive degrees, `-1` is a real eigenvalue of
`G.walkMatrix` if and only if `G` is bipartite. -/
theorem Connected.exists_walkMatrix_mulVec_eq_neg_smul_iff_isBipartite
    (hG : G.Connected) (hdeg : ∀ i, 0 < G.degree i) :
    (∃ v ≠ 0, G.walkMatrix *ᵥ v = (-1 : ℝ) • v) ↔ G.IsBipartite := by
  rw [G.exists_walkMatrix_mulVec_eq_neg_smul_iff hdeg]
  have hsub : Subsingleton G.ConnectedComponent :=
    ⟨ConnectedComponent.ind₂ fun a b ↦ ConnectedComponent.eq.mpr (hG.preconnected a b)⟩
  exact ⟨fun ⟨c, ⟨col⟩⟩ ↦
      ⟨Coloring.mk (fun x ↦ col ⟨x, Subsingleton.elim (G.connectedComponentMk x) c⟩)
        fun {_ _} hadj ↦ col.valid hadj⟩,
    fun ⟨col⟩ ↦ ⟨G.connectedComponentMk hG.nonempty.some,
      ⟨col.comp (Embedding.induce _).toHom⟩⟩⟩

variable {G} in
/-- On a `d`-regular graph, `G.walkMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ`. -/
theorem IsRegularOfDegree.walkMatrix_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.walkMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  ext i j; simp [hreg.degree_eq i, div_eq_inv_mul]

variable {G} in
/-- On a regular graph, `G.walkMatrix` is symmetric. -/
theorem IsRegularOfDegree.isSymm_walkMatrix {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.walkMatrix.IsSymm := by
  rw [hreg.walkMatrix_eq]; exact (G.isSymm_adjMatrix (α := ℝ)).smul _

end WalkMatrixBasic

section WalkMatrixNormLap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- When every vertex of `G` has positive degree, `G.walkMatrix` is row-stochastic. -/
theorem walkMatrix_mem_rowStochastic (hdeg : ∀ i, 0 < G.degree i) :
    G.walkMatrix ∈ Matrix.rowStochastic ℝ V :=
  ⟨fun i j ↦ div_nonneg (G.adjMatrix_real_nonneg i j) (Nat.cast_nonneg _),
    G.walkMatrix_mulVec_one hdeg⟩

/-- When every vertex of `G` has positive degree, conjugating `G.walkMatrix` by `D^{1/2}` yields
`1 - G.normLapMatrix`. -/
theorem sqrtDegMatrix_mul_walkMatrix_mul_invSqrtDegMatrix (hdeg : ∀ i, 0 < G.degree i) :
    G.sqrtDegMatrix * G.walkMatrix * G.invSqrtDegMatrix = 1 - G.normLapMatrix := by
  ext u v
  rw [G.sqrtDegMatrix_def, G.invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne huv, zero_sub,
        G.normLapMatrix_apply_of_adj_eq_inv_mul hadj, neg_neg, walkMatrix_apply_of_adj G hadj]
      have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
      have hsu_ne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
      have hdiv : Real.sqrt (G.degree u) * (G.degree u : ℝ)⁻¹ = (Real.sqrt (G.degree u))⁻¹ := by
        field_simp [hsu_ne, hdu_pos.ne']; exact Real.sq_sqrt hdu_pos.le
      rw [hdiv, mul_inv]
    · simp [huv, hadj]

/-- When every vertex of `G` has positive degree, `G.walkMatrix` and `1 - G.normLapMatrix` have
identical characteristic polynomials. -/
theorem charpoly_walkMatrix_eq (hdeg : ∀ i, 0 < G.degree i) :
    G.walkMatrix.charpoly = (1 - G.normLapMatrix).charpoly := by
  rw [← G.sqrtDegMatrix_mul_walkMatrix_mul_invSqrtDegMatrix hdeg, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, G.invSqrtDegMatrix_mul_sqrtDegMatrix]
  have hdiag : (Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; funext v; simp [(hdeg v).ne']
  rw [hdiag, Matrix.one_mul]

variable {G} in
/-- On a `d`-regular graph with `0 < d`, `G.walkMatrix` is doubly stochastic. -/
theorem IsRegularOfDegree.walkMatrix_mem_doublyStochastic {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.walkMatrix ∈ doublyStochastic ℝ V := by
  have hrow := G.walkMatrix_mem_rowStochastic fun i ↦ (hreg.degree_eq i).symm ▸ hd
  refine ⟨fun i j ↦ hrow.1 i j, hrow.2, ?_⟩
  rw [← Matrix.mulVec_transpose, hreg.isSymm_walkMatrix.eq]; exact hrow.2

end WalkMatrixNormLap

/-! ### 4. Uniformizing Graph Metropolis Matrix -/

section MetropolisMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The uniformizing Metropolis transition matrix of a finite simple graph `G`: off-diagonal
entries `(i, j)` (`i ≠ j`) are `(G.adjMatrix ℝ i j) / (max (G.degree i) (G.degree j) : ℝ)`, and
diagonal entries `(i, i)` equal one minus the off-diagonal row sum. -/
noncomputable def metropolisMatrix : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i, (G.adjMatrix ℝ i k) / (max (G.degree i) (G.degree k) : ℝ)
    else (G.adjMatrix ℝ i j) / (max (G.degree i) (G.degree j) : ℝ)

/-- Definitional expansion of `SimpleGraph.metropolisMatrix`. -/
theorem metropolisMatrix_def :
    G.metropolisMatrix = Matrix.of fun i j ↦
      if i = j then
        1 - ∑ k ∈ Finset.univ.erase i, (G.adjMatrix ℝ i k) / (max (G.degree i) (G.degree k) : ℝ)
      else (G.adjMatrix ℝ i j) / (max (G.degree i) (G.degree j) : ℝ) := rfl

@[simp, grind =]
theorem metropolisMatrix_apply_of_ne {i j : V} (hij : i ≠ j) :
    G.metropolisMatrix i j = (G.adjMatrix ℝ i j) / (max (G.degree i) (G.degree j) : ℝ) := by
  simp [metropolisMatrix_def, hij]

@[simp, grind =]
theorem metropolisMatrix_apply_self (i : V) :
    G.metropolisMatrix i i =
      1 - ∑ k ∈ Finset.univ.erase i, (G.adjMatrix ℝ i k) / (max (G.degree i) (G.degree k) : ℝ) := by
  simp [metropolisMatrix_def]

/-- The Metropolis matrix `G.metropolisMatrix` is symmetric for every finite simple graph `G`. -/
theorem isSymm_metropolisMatrix : G.metropolisMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · rw [G.metropolisMatrix_apply_of_ne (Ne.symm hij), G.metropolisMatrix_apply_of_ne hij,
      max_comm, (G.isSymm_adjMatrix (α := ℝ)).apply i j]

/-- The Metropolis matrix `G.metropolisMatrix` is Hermitian for every finite simple graph `G`. -/
theorem isHermitian_metropolisMatrix : G.metropolisMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_metropolisMatrix

omit [DecidableEq V] in
private lemma degree_pos_of_adj' {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Unconditionally for every finite simple graph `G` (even with isolated vertices),
`G.metropolisMatrix` equals `Matrix.metropolisHastings G.walkMatrix 1`. -/
theorem metropolisMatrix_eq_metropolisHastings_walkMatrix_one :
    G.metropolisMatrix = Matrix.metropolisHastings G.walkMatrix 1 := by
  have hoff {i k : V} (_ : i ≠ k) :
      (G.adjMatrix ℝ i k) / (max (G.degree i) (G.degree k) : ℝ) =
        min (G.walkMatrix i k) ((1 : V → ℝ) k / (1 : V → ℝ) i * G.walkMatrix k i) := by
    simp only [Pi.one_apply, div_one, one_mul, walkMatrix_apply]
    by_cases hadj : G.Adj i k
    · have hadj' : G.Adj k i := hadj.symm
      have hdi : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr (G.degree_pos_of_adj' hadj)
      have hdk : (0 : ℝ) < G.degree k := Nat.cast_pos.mpr (G.degree_pos_of_adj' hadj')
      simp only [adjMatrix_apply, hadj, hadj', ↓reduceIte]
      rcases le_total (G.degree i) (G.degree k) with hik | hki
      · rw [max_eq_right (Nat.cast_le.mpr hik),
          min_eq_right (one_div_le_one_div_of_le hdi (Nat.cast_le.mpr hik))]
      · rw [max_eq_left (Nat.cast_le.mpr hki),
          min_eq_left (one_div_le_one_div_of_le hdk (Nat.cast_le.mpr hki))]
    · simp [adjMatrix_apply, hadj, show ¬ G.Adj k i from fun h ↦ hadj h.symm]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [G.metropolisMatrix_apply_self, Matrix.metropolisHastings_apply_self]
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun k hk ↦ hoff (Finset.ne_of_mem_erase hk).symm)
  · rw [G.metropolisMatrix_apply_of_ne hij, Matrix.metropolisHastings_apply_of_ne _ _ hij,
      ← hoff hij]

/-- For any positive constant `c`, `G.metropolisMatrix` equals
`Matrix.metropolisHastings G.walkMatrix (fun _ ↦ c)`. -/
theorem metropolisMatrix_eq_metropolisHastings_walkMatrix_const {c : ℝ} (hc : 0 < c) :
    G.metropolisMatrix = Matrix.metropolisHastings G.walkMatrix (fun _ ↦ c) := by
  rw [Matrix.metropolisHastings_const G.walkMatrix hc]
  exact G.metropolisMatrix_eq_metropolisHastings_walkMatrix_one

/-- Unconditionally for every finite simple graph `G`, `G.metropolisMatrix` is doubly stochastic. -/
theorem metropolisMatrix_mem_doublyStochastic :
    G.metropolisMatrix ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  have hrow (i : V) : ∑ j : V, G.metropolisMatrix i j = 1 := by
    rw [G.metropolisMatrix_eq_metropolisHastings_walkMatrix_one]
    exact Matrix.sum_row_metropolisHastings G.walkMatrix 1 i
  refine ⟨fun i j ↦ ?_, hrow, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [G.metropolisMatrix_apply_self, sub_nonneg]
      by_cases hdi : G.degree i = 0
      · have h0 : ∑ k ∈ Finset.univ.erase i,
            G.adjMatrix ℝ i k / (max (G.degree i) (G.degree k) : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            simp [adjMatrix_apply, show ¬ G.Adj i k from fun h ↦ (G.degree_pos_of_adj' h).ne' hdi]
        rw [h0]; exact zero_le_one
      · have hpos : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdi)
        calc ∑ k ∈ Finset.univ.erase i,
              G.adjMatrix ℝ i k / (max (G.degree i) (G.degree k) : ℝ)
            ≤ ∑ k ∈ Finset.univ.erase i, G.adjMatrix ℝ i k / (G.degree i : ℝ) :=
              Finset.sum_le_sum fun k _ ↦
                div_le_div_of_nonneg_left (G.adjMatrix_real_nonneg i k) hpos (le_max_left _ _)
          _ = ∑ k : V, G.adjMatrix ℝ i k / (G.degree i : ℝ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
          _ = 1 := by rw [← Finset.sum_div, G.sum_adjMatrix_row_eq_degree i, div_self hpos.ne']
    · rw [G.metropolisMatrix_apply_of_ne hij]
      exact div_nonneg (G.adjMatrix_real_nonneg i j) (le_max_of_le_left (Nat.cast_nonneg _))
  · calc ∑ i : V, G.metropolisMatrix i j
        = ∑ i : V, G.metropolisMatrix j i :=
          Finset.sum_congr rfl fun i _ ↦ G.isSymm_metropolisMatrix.apply j i
      _ = 1 := hrow j

/-- Unconditional quadratic lower bound `-(x ⬝ᵥ x) ≤ x ⬝ᵥ (G.metropolisMatrix *ᵥ x)`. -/
theorem neg_dotProduct_le_metropolisMatrix_mulVec (x : V → ℝ) :
    -(x ⬝ᵥ x) ≤ x ⬝ᵥ (G.metropolisMatrix *ᵥ x) :=
  Matrix.neg_dotProduct_le_mulVec_of_symm_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isSymm_metropolisMatrix x

/-- Unconditional quadratic upper bound `x ⬝ᵥ (G.metropolisMatrix *ᵥ x) ≤ x ⬝ᵥ x`. -/
theorem dotProduct_metropolisMatrix_mulVec_le (x : V → ℝ) :
    x ⬝ᵥ (G.metropolisMatrix *ᵥ x) ≤ x ⬝ᵥ x :=
  Matrix.dotProduct_mulVec_le_of_symm_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isSymm_metropolisMatrix x

/-- Every sorted eigenvalue of `G.metropolisMatrix` lies in `[-1, 1]`. -/
theorem eigenvalues₀_metropolisMatrix_mem_Icc (i : Fin (Fintype.card V)) :
    G.isHermitian_metropolisMatrix.eigenvalues₀ i ∈ Set.Icc (-1 : ℝ) 1 :=
  G.isHermitian_metropolisMatrix.eigenvalues₀_mem_Icc_of_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic i

/-- Billera–Diaconis off-diagonal `ℓ¹` optimality of `G.metropolisMatrix` among symmetric matrices.
-/
theorem sum_offDiag_abs_metropolisMatrix_sub_walkMatrix_le {Q : Matrix V V ℝ} (hQ : Q.IsSymm) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, |G.metropolisMatrix i j - G.walkMatrix i j|) ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Q i j - G.walkMatrix i j| := by
  rw [G.metropolisMatrix_eq_metropolisHastings_walkMatrix_one]
  exact Matrix.sum_offDiag_abs_metropolisHastings_one_le G.walkMatrix hQ

variable {G} in
/-- On a `d`-regular graph with `0 < d`, `G.metropolisMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ`. -/
theorem IsRegularOfDegree.metropolisMatrix_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.metropolisMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext i j
  by_cases hij : i = j
  · subst hij; rw [G.metropolisMatrix_apply_self]
    have hsum : ∑ k ∈ Finset.univ.erase i,
        G.adjMatrix ℝ i k / (max (G.degree i) (G.degree k) : ℝ) = 1 := by
      calc ∑ k ∈ Finset.univ.erase i, G.adjMatrix ℝ i k / (max (G.degree i) (G.degree k) : ℝ)
          = ∑ k ∈ Finset.univ.erase i, G.adjMatrix ℝ i k / (d : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hreg.degree_eq i, hreg.degree_eq k, max_self]
        _ = ∑ k : V, G.adjMatrix ℝ i k / (d : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
        _ = 1 := by
            rw [← Finset.sum_div, G.sum_adjMatrix_row_eq_degree i, hreg.degree_eq i, div_self hd0]
    rw [hsum, sub_self]; simp
  · rw [G.metropolisMatrix_apply_of_ne hij, hreg.degree_eq i, hreg.degree_eq j, max_self,
      Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

variable {G} in
/-- On a `d`-regular graph with `0 < d`, `G.metropolisMatrix` coincides with `G.walkMatrix`. -/
theorem IsRegularOfDegree.metropolisMatrix_eq_walkMatrix {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) : G.metropolisMatrix = G.walkMatrix := by
  rw [hreg.metropolisMatrix_eq hd, hreg.walkMatrix_eq]

end MetropolisMatrix

/-! ### 5. Concrete `[Nontrivial]` Separation and Sharpness Witnesses -/

section Witnesses

private lemma degree_pathGraph_three_zero : (pathGraph 3).degree 0 = 1 := by decide

private lemma degree_pathGraph_three_one : (pathGraph 3).degree 1 = 2 := by decide

/-- On `pathGraph 3`, `walkMatrix` is not symmetric (`P₁₀ = 1/2 ≠ 1 = P₀₁`). -/
theorem not_isSymm_walkMatrix_pathGraph_three : ¬ (pathGraph 3).walkMatrix.IsSymm := by
  intro hsymm
  have h01 : (pathGraph 3).walkMatrix 0 1 = 1 := by
    simp [walkMatrix_apply, show (pathGraph 3).Adj 0 1 by decide, degree_pathGraph_three_zero]
  have h10 : (pathGraph 3).walkMatrix 1 0 = 1 / 2 := by
    simp [walkMatrix_apply, show (pathGraph 3).Adj 1 0 by decide, degree_pathGraph_three_one]
  have heq := hsymm.apply 0 1; rw [h10, h01] at heq; norm_num at heq

/-- On `pathGraph 3`, `walkMatrix` is not doubly stochastic (column `1` sums to `2 ≠ 1`). -/
theorem walkMatrix_pathGraph_three_notMem_doublyStochastic :
    (pathGraph 3).walkMatrix ∉ doublyStochastic ℝ (Fin 3) := by
  intro hds; have hcol := sum_col_of_mem_doublyStochastic hds 1; rw [Fin.sum_univ_three] at hcol
  simp only [walkMatrix_apply, adjMatrix_apply, show (pathGraph 3).Adj 0 1 by decide,
    (pathGraph 3).loopless.irrefl 1, show (pathGraph 3).Adj 2 1 by decide, ↓reduceIte,
    degree_pathGraph_three_zero, degree_pathGraph_three_one,
    show (pathGraph 3).degree 2 = 1 by decide, Nat.cast_one] at hcol
  norm_num at hcol

/-- On `pathGraph 3`, `metropolisMatrix` is doubly stochastic. -/
theorem metropolisMatrix_pathGraph_three_mem_doublyStochastic :
    (pathGraph 3).metropolisMatrix ∈ doublyStochastic ℝ (Fin 3) :=
  (pathGraph 3).metropolisMatrix_mem_doublyStochastic

/-- On `pathGraph 3`, `metropolisMatrix` is distinct from `walkMatrix`. -/
theorem metropolisMatrix_pathGraph_three_ne_walkMatrix :
    (pathGraph 3).metropolisMatrix ≠ (pathGraph 3).walkMatrix := fun heq ↦
  not_isSymm_walkMatrix_pathGraph_three (heq ▸ (pathGraph 3).isSymm_metropolisMatrix)

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, `metropolisMatrix` coincides with `walkMatrix`. -/
theorem metropolisMatrix_top_fin_two_eq_walkMatrix :
    (⊤ : SimpleGraph (Fin 2)).metropolisMatrix = (⊤ : SimpleGraph (Fin 2)).walkMatrix :=
  IsRegularOfDegree.top.metropolisMatrix_eq_walkMatrix (by simp)

/-- Sharpness of `0 < d` in `IsRegularOfDegree.metropolisMatrix_eq_walkMatrix`: on `(⊥ : SimpleGraph
(Fin 2))`, `metropolisMatrix` (`1`) differs from `walkMatrix` (`0`). -/
theorem metropolisMatrix_bot_fin_two_ne_walkMatrix :
    (⊥ : SimpleGraph (Fin 2)).metropolisMatrix ≠ (⊥ : SimpleGraph (Fin 2)).walkMatrix := by
  intro heq; have h00 := congrFun (congrFun heq 0) 0; simp at h00

end Witnesses
end SimpleGraph
