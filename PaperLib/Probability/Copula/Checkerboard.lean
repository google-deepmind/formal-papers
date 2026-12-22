module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Bistochastic Matrices and Checkerboard Copula Uniform Approximation

This module develops the canonical correspondence between bistochastic (doubly stochastic) matrices
and piecewise bilinear checkerboard copulas on finite uniform grids over
`unitInterval × unitInterval` (`[0, 1]²`), following Li, Mikusiński, and Taylor.

Given any `m × m` checkerboard weight matrix `A` (`m ≥ 1`) with nonnegative entries and row and
column sums equal to `m⁻¹` (equivalently, `(m : ℝ) • A ∈ doublyStochastic ℝ (Fin m)`), spreading
probability mass `A i j` uniformly over each grid square
`[i / m, (i + 1) / m] × [j / m, (j + 1) / m]` yields the piecewise bilinear checkerboard copula
`Copula.checkerboardOfMatrix A hA`. Conversely, discretizing any bivariate copula `C` over the
uniform `m × m` partition of `[0, 1]²` produces the weight matrix `C.gridWeightMatrix m` whose
checkerboard copula `C.checkerboardApprox m` interpolates `C` at all `(m + 1)²` grid vertices
`(p / m, q / m)` and approximates `C` uniformly on `[0, 1]²` with explicit supremum error at most
`2 / m`.

## Main declarations

* `ProbabilityTheory.IsCheckerboardWeightMatrix`,
  `ProbabilityTheory.isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic`: checkerboard weight
  matrices and their exact characterization via `doublyStochastic ℝ (Fin m)`.
* `ProbabilityTheory.copulaGridPoint`, `ProbabilityTheory.cellCoverage`,
  `ProbabilityTheory.inv_mul_sum_cellCoverage`: uniform grid vertices, cell coverage fractions, and
  their partition of unity.
* `ProbabilityTheory.checkerboardFun`, `ProbabilityTheory.Copula.checkerboardOfMatrix`,
  `ProbabilityTheory.Copula.checkerboardOfDoublyStochastic`,
  `ProbabilityTheory.Copula.checkerboardPerm`: checkerboard copulas of weight, bistochastic, and
  permutation matrices.
* `ProbabilityTheory.Copula.gridWeightMatrix`, `ProbabilityTheory.Copula.checkerboardApprox`,
  `ProbabilityTheory.Copula.checkerboardApprox_copulaGridPoint`: `m`-grid discretization,
  checkerboard approximation, and exact vertex interpolation.
* `ProbabilityTheory.Copula.abs_checkerboardApprox_sub_le`,
  `ProbabilityTheory.Copula.tendstoUniformly_checkerboardApprox`: quantitative `2 / m` error bound
  and uniform convergence on `unitInterval × unitInterval`.

## References

* Damjana Kokol Bukovšek, Blaž Mojškerc, Nik Stopar, *Random discrete copulas*, arXiv:2603.13953
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Matrix ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Checkerboard Weight Matrices and Bridge to Doubly Stochastic Matrices -/

section CheckerboardWeightMatrix

/-- Predicate asserting that a real `m × m` matrix `A` (`m ≥ 1`) is a **checkerboard weight
matrix**: all entries are nonnegative and every row sum and column sum equals `(m : ℝ)⁻¹`. -/
@[nolint unusedArguments]
def IsCheckerboardWeightMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = (m : ℝ)⁻¹) ∧ (∀ j, ∑ i, A i j = (m : ℝ)⁻¹)

/-- Defining characterization of `IsCheckerboardWeightMatrix`. -/
@[simp, grind =, nolint unusedArguments]
theorem isCheckerboardWeightMatrix_iff {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ} :
    IsCheckerboardWeightMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = (m : ℝ)⁻¹) ∧ (∀ j, ∑ i, A i j = (m : ℝ)⁻¹) :=
  Iff.rfl

/-- Every entry of a checkerboard weight matrix is nonnegative. -/
theorem IsCheckerboardWeightMatrix.nonneg {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (i j : Fin m) : 0 ≤ A i j := hA.1 i j

/-- Every row sum of a checkerboard weight matrix equals `(m : ℝ)⁻¹`. -/
theorem IsCheckerboardWeightMatrix.sum_row {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (i : Fin m) : ∑ j, A i j = (m : ℝ)⁻¹ := hA.2.1 i

/-- Every column sum of a checkerboard weight matrix equals `(m : ℝ)⁻¹`. -/
theorem IsCheckerboardWeightMatrix.sum_col {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (j : Fin m) : ∑ i, A i j = (m : ℝ)⁻¹ := hA.2.2 j

/-- Every entry of an `m × m` checkerboard weight matrix is bounded above by `(m : ℝ)⁻¹`. -/
theorem IsCheckerboardWeightMatrix.le_inv {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) (i j : Fin m) : A i j ≤ (m : ℝ)⁻¹ := by
  rw [← hA.sum_row i]; exact Finset.single_le_sum (fun k _ ↦ hA.nonneg i k) (Finset.mem_univ j)

/-- The entries of an `m × m` checkerboard weight matrix sum to `1`. -/
theorem IsCheckerboardWeightMatrix.sum_all {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) : ∑ i, ∑ j, A i j = 1 := by
  simp [hA.sum_row, Nat.cast_ne_zero.mpr (NeZero.ne m)]

/-- Exact characterization bridging `IsCheckerboardWeightMatrix` to `doublyStochastic`: an `m × m`
matrix `A` (`m ≥ 1`) is a checkerboard weight matrix if and only if `(m : ℝ) • A` belongs to
`doublyStochastic ℝ (Fin m)`. -/
theorem isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsCheckerboardWeightMatrix A ↔ (m : ℝ) • A ∈ doublyStochastic ℝ (Fin m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [isCheckerboardWeightMatrix_iff, mem_doublyStochastic_iff_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact ⟨fun ⟨h0, hrow, hcol⟩ ↦ ⟨fun i j ↦ mul_nonneg hm_pos.le (h0 i j),
      fun i ↦ by rw [hrow i, mul_inv_cancel₀ hm_pos.ne'],
      fun j ↦ by rw [hcol j, mul_inv_cancel₀ hm_pos.ne']⟩,
    fun ⟨h0, hrow, hcol⟩ ↦ ⟨fun i j ↦ nonneg_of_mul_nonneg_right (h0 i j) hm_pos,
      fun i ↦ eq_inv_of_mul_eq_one_right (hrow i),
      fun j ↦ eq_inv_of_mul_eq_one_right (hcol j)⟩⟩

/-- Scaling any doubly stochastic `m × m` matrix by `(m : ℝ)⁻¹` produces a checkerboard weight
matrix. -/
theorem isCheckerboardWeightMatrix_smul_of_mem_doublyStochastic {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin m)) :
    IsCheckerboardWeightMatrix ((m : ℝ)⁻¹ • P) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rwa [isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic, smul_smul,
    mul_inv_cancel₀ hm_ne, one_smul]

/-- A matrix is a checkerboard weight matrix if and only if its transpose is. -/
theorem isCheckerboardWeightMatrix_transpose_iff {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ} :
    IsCheckerboardWeightMatrix Aᵀ ↔ IsCheckerboardWeightMatrix A := by
  simp only [isCheckerboardWeightMatrix_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨h0, hr, hc⟩ ↦ ⟨fun i j ↦ h0 j i, hc, hr⟩,
    fun ⟨h0, hr, hc⟩ ↦ ⟨fun i j ↦ h0 j i, hc, hr⟩⟩

/-- Transposing preserves `IsCheckerboardWeightMatrix`. -/
theorem IsCheckerboardWeightMatrix.transpose {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) : IsCheckerboardWeightMatrix Aᵀ :=
  isCheckerboardWeightMatrix_transpose_iff.mpr hA

/-- Reindexing both rows and columns of a checkerboard weight matrix by `Fin.rev` preserves
`IsCheckerboardWeightMatrix`. -/
theorem IsCheckerboardWeightMatrix.submatrix_rev {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) :
    IsCheckerboardWeightMatrix (A.submatrix Fin.rev Fin.rev) := by
  rw [isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic] at hA ⊢
  have hsub : (m : ℝ) • A.submatrix Fin.rev Fin.rev =
      ((m : ℝ) • A).reindex Fin.revPerm.symm Fin.revPerm.symm := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.reindex_apply]
  rw [hsub]; exact reindex_mem_doublyStochastic hA

/-- Reversing rows and columns preserves `IsCheckerboardWeightMatrix` as an equivalence. -/
theorem isCheckerboardWeightMatrix_submatrix_rev_iff {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsCheckerboardWeightMatrix (A.submatrix Fin.rev Fin.rev) ↔ IsCheckerboardWeightMatrix A := by
  refine ⟨fun h ↦ ?_, IsCheckerboardWeightMatrix.submatrix_rev⟩
  have h' := h.submatrix_rev
  have hid : (A.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = A := by ext i j; simp
  rwa [hid] at h'

/-- Convex combinations of checkerboard weight matrices are checkerboard weight matrices. -/
theorem IsCheckerboardWeightMatrix.convex_mix {m : ℕ} [NeZero m]
    {A B : Matrix (Fin m) (Fin m) ℝ} (t : unitInterval)
    (hA : IsCheckerboardWeightMatrix A) (hB : IsCheckerboardWeightMatrix B) :
    IsCheckerboardWeightMatrix ((1 - (t : ℝ)) • A + (t : ℝ) • B) := by
  rw [isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic] at hA hB ⊢
  have hlin : (m : ℝ) • ((1 - (t : ℝ)) • A + (t : ℝ) • B) =
      (1 - (t : ℝ)) • ((m : ℝ) • A) + (t : ℝ) • ((m : ℝ) • B) := by
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  rw [hlin]
  exact convex_doublyStochastic hA hB (unitInterval.one_sub_nonneg t) (unitInterval.nonneg t)
    (sub_add_cancel 1 (t : ℝ))

/-- The `m × m` **uniform checkerboard weight matrix** with entries `((m : ℝ) ^ 2)⁻¹`. -/
def uniformWeightMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ ((m : ℝ) ^ 2)⁻¹

/-- Definitional unfolding of `uniformWeightMatrix`. -/
theorem uniformWeightMatrix_def (m : ℕ) :
    uniformWeightMatrix m = Matrix.of fun _ _ ↦ ((m : ℝ) ^ 2)⁻¹ := (rfl)

/-- Entrywise evaluation of `uniformWeightMatrix`. -/
@[simp, grind =] theorem uniformWeightMatrix_apply (m : ℕ) (i j : Fin m) :
    uniformWeightMatrix m i j = ((m : ℝ) ^ 2)⁻¹ := (rfl)

/-- `uniformWeightMatrix m` is a checkerboard weight matrix for `m ≥ 1`. -/
theorem isCheckerboardWeightMatrix_uniformWeightMatrix (m : ℕ) [NeZero m] :
    IsCheckerboardWeightMatrix (uniformWeightMatrix m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _), fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
  · simp only [uniformWeightMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm]

/-- The `m × m` **permutation checkerboard weight matrix** `(m : ℝ)⁻¹ • σ.permMatrix ℝ` associated
with a permutation `σ : Equiv.Perm (Fin m)`. -/
def permWeightMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (m : ℝ)⁻¹ • σ.permMatrix ℝ

/-- Definitional unfolding of `permWeightMatrix`. -/
theorem permWeightMatrix_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permWeightMatrix σ = (m : ℝ)⁻¹ • σ.permMatrix ℝ := (rfl)

/-- Entrywise evaluation of `permWeightMatrix`. -/
@[simp, grind =] theorem permWeightMatrix_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    permWeightMatrix σ i j = if σ i = j then (m : ℝ)⁻¹ else 0 := by
  simp [permWeightMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Every permutation checkerboard weight matrix is a checkerboard weight matrix. -/
theorem isCheckerboardWeightMatrix_permWeightMatrix {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) :
    IsCheckerboardWeightMatrix (permWeightMatrix σ) :=
  isCheckerboardWeightMatrix_smul_of_mem_doublyStochastic permMatrix_mem_doublyStochastic

/-- Birkhoff–von Neumann decomposition for checkerboard weight matrices: every `m × m` checkerboard
weight matrix is a convex combination of permutation checkerboard weight matrices. -/
theorem IsCheckerboardWeightMatrix.exists_eq_sum_permWeightMatrix {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsCheckerboardWeightMatrix A) :
    ∃ w : Equiv.Perm (Fin m) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ ∑ σ, w σ • permWeightMatrix σ = A := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨w, hw0, hw1, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic.mp hA)
  refine ⟨w, hw0, hw1, ?_⟩
  have hsmul := congrArg ((m : ℝ)⁻¹ • ·) hsum
  rwa [Finset.smul_sum, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
    Finset.sum_congr rfl (fun σ _ ↦ by rw [smul_comm, ← permWeightMatrix_def])] at hsmul

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: there exists a nontrivial `2 × 2`
checkerboard weight matrix (with distinct off-diagonal entries). -/
theorem exists_isCheckerboardWeightMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsCheckerboardWeightMatrix A ∧ A 0 0 ≠ A 0 1 :=
  ⟨permWeightMatrix (1 : Equiv.Perm (Fin 2)), isCheckerboardWeightMatrix_permWeightMatrix 1,
    by simp⟩

/-- Non-tautology witness on `Matrix (Fin 2) (Fin 2) ℝ`: there exists a nonnegative `2 × 2` matrix
whose entries sum to `1` that is not a checkerboard weight matrix. -/
theorem exists_not_isCheckerboardWeightMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∑ i, ∑ j, A i j = 1) ∧ ¬ IsCheckerboardWeightMatrix A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, fun i j ↦ ?_, ?_, fun hA ↦ ?_⟩
  · simp only [A, Matrix.of_apply]; split_ifs <;> norm_num
  · simp only [A, Fin.sum_univ_two, Matrix.of_apply]; norm_num
  · have hrow := hA.sum_row 0
    simp only [A, Fin.sum_univ_two, Matrix.of_apply] at hrow; norm_num at hrow

end CheckerboardWeightMatrix

/-! ### 2. Uniform Grid Vertices, Cell Coverage Fractions, and Partition of Unity -/

section CellCoverage

/-- The `p`-th **uniform grid vertex** `(p : ℝ) / m ∈ unitInterval` for `m ≥ 1` and
`p : Fin (m + 1)`. -/
def copulaGridPoint (m : ℕ) [NeZero m] (p : Fin (m + 1)) : unitInterval :=
  ⟨(p : ℝ) / m, by positivity,
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ p.isLt))⟩

/-- Definitional unfolding of `copulaGridPoint`. -/
theorem copulaGridPoint_def (m : ℕ) [NeZero m] (p : Fin (m + 1)) :
    copulaGridPoint m p = ⟨(p : ℝ) / m, by positivity,
      (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))).mpr
        (Nat.cast_le.mpr (Nat.le_of_lt_succ p.isLt))⟩ := (rfl)

/-- Coercion of `copulaGridPoint` to `ℝ`. -/
@[simp, grind =] theorem coe_copulaGridPoint (m : ℕ) [NeZero m] (p : Fin (m + 1)) :
    (copulaGridPoint m p : ℝ) = (p : ℝ) / m := (rfl)

/-- The initial uniform grid vertex `copulaGridPoint m 0` is `0`. -/
@[simp] theorem copulaGridPoint_zero (m : ℕ) [NeZero m] : copulaGridPoint m 0 = 0 := by ext; simp

/-- The terminal uniform grid vertex `copulaGridPoint m (Fin.last m)` is `1`. -/
@[simp] theorem copulaGridPoint_last (m : ℕ) [NeZero m] : copulaGridPoint m (Fin.last m) = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  ext; simp [hm]

/-- Uniform grid vertices are strictly increasing in `p : Fin (m + 1)`. -/
theorem strictMono_copulaGridPoint (m : ℕ) [NeZero m] : StrictMono (copulaGridPoint m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  intro p q hpq
  rw [← Subtype.coe_lt_coe, coe_copulaGridPoint, coe_copulaGridPoint]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hpq) hm_pos

/-- Uniform grid vertices are nondecreasing in `p : Fin (m + 1)`. -/
theorem monotone_copulaGridPoint (m : ℕ) [NeZero m] : Monotone (copulaGridPoint m) :=
  (strictMono_copulaGridPoint m).monotone

/-- Adjacent grid vertices have spacing `(m : ℝ)⁻¹`. -/
theorem coe_copulaGridPoint_succ_sub_castSucc (m : ℕ) [NeZero m] (i : Fin m) :
    (copulaGridPoint m i.succ : ℝ) - copulaGridPoint m i.castSucc = (m : ℝ)⁻¹ := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [coe_copulaGridPoint, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hm]; ring

/-- Reversing the grid index `p ↦ p.rev` corresponds to `unitInterval.symm` (`u ↦ 1 - u`). -/
theorem copulaGridPoint_rev (m : ℕ) [NeZero m] (p : Fin (m + 1)) :
    copulaGridPoint m p.rev = unitInterval.symm (copulaGridPoint m p) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hle : (p : ℕ) ≤ m := Nat.le_of_lt_succ p.isLt
  ext
  simp only [coe_copulaGridPoint, unitInterval.coe_symm_eq, Fin.val_rev]
  have hrev : m + 1 - ((p : ℕ) + 1) = m - (p : ℕ) := by omega
  rw [hrev, Nat.cast_sub hle]; field_simp [hm]

/-- The **cell coverage fraction** `ℓ_{m, i}(u) = projIcc 0 1 (m u - i) ∈ unitInterval` measuring
the fraction of the `i`-th cell `[i / m, (i + 1) / m]` covered by `[0, u]`. -/
def cellCoverage (m : ℕ) (i : Fin m) (u : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((m : ℝ) * u - i)

/-- Definitional unfolding of `cellCoverage`. -/
theorem cellCoverage_def (m : ℕ) (i : Fin m) (u : unitInterval) :
    cellCoverage m i u = Set.projIcc 0 1 zero_le_one ((m : ℝ) * u - i) := (rfl)

/-- Coercion of `cellCoverage` to `ℝ`. -/
@[simp] theorem coe_cellCoverage (m : ℕ) (i : Fin m) (u : unitInterval) :
    (cellCoverage m i u : ℝ) = (Set.projIcc 0 1 zero_le_one ((m : ℝ) * u - i) : ℝ) := (rfl)

/-- At `u = 0`, every cell coverage fraction vanishes: `cellCoverage m i 0 = 0`. -/
@[simp] theorem cellCoverage_zero (m : ℕ) (i : Fin m) : cellCoverage m i 0 = 0 := by
  rw [cellCoverage_def]
  exact Set.projIcc_of_le_left zero_le_one (by simp [Nat.cast_nonneg (i : ℕ)])

/-- At `u = 1`, every cell coverage fraction equals `1`: `cellCoverage m i 1 = 1`. -/
@[simp] theorem cellCoverage_one (m : ℕ) (i : Fin m) : cellCoverage m i 1 = 1 := by
  rw [cellCoverage_def]
  have hi_lt : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact Set.projIcc_of_right_le zero_le_one (by simp only [Icc.coe_one, mul_one]; linarith)

/-- Each cell coverage fraction `u ↦ cellCoverage m i u` is monotone on `unitInterval`. -/
theorem monotone_cellCoverage (m : ℕ) (i : Fin m) : Monotone (cellCoverage m i) := fun _ _ hu ↦ by
  rw [cellCoverage_def, cellCoverage_def]
  exact Set.monotone_projIcc zero_le_one
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hu) (Nat.cast_nonneg m)) _)

/-- Lipschitz bound: `|cellCoverage m i u₂ - cellCoverage m i u₁| ≤ m |u₂ - u₁|`. -/
theorem abs_cellCoverage_sub_le (m : ℕ) (i : Fin m) (u₁ u₂ : unitInterval) :
    |(cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁| ≤ (m : ℝ) * |(u₂ : ℝ) - u₁| := by
  rw [coe_cellCoverage, coe_cellCoverage]
  calc |(Set.projIcc 0 1 zero_le_one ((m : ℝ) * u₂ - i) : ℝ) -
        Set.projIcc 0 1 zero_le_one ((m : ℝ) * u₁ - i)|
      ≤ |((m : ℝ) * u₂ - i) - ((m : ℝ) * u₁ - i)| := Set.abs_projIcc_sub_projIcc zero_le_one
    _ = |(m : ℝ) * ((u₂ : ℝ) - u₁)| := by ring_nf
    _ = (m : ℝ) * |(u₂ : ℝ) - u₁| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]

/-- At any grid vertex `copulaGridPoint m p`, `cellCoverage m i` is the exact step indicator
`1` if `i < p` and `0` otherwise. -/
@[simp] theorem cellCoverage_copulaGridPoint (m : ℕ) [NeZero m] (i : Fin m) (p : Fin (m + 1)) :
    cellCoverage m i (copulaGridPoint m p) = if (i : ℕ) < (p : ℕ) then 1 else 0 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [cellCoverage_def, coe_copulaGridPoint, mul_div_cancel₀ _ hm]
  split_ifs with hip
  · have hip' : (i : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hip
    exact Set.projIcc_of_right_le zero_le_one (by linarith)
  · have hip' : (p : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_not_lt hip
    exact Set.projIcc_of_le_left zero_le_one (by linarith)

/-- Reflection identity for cell coverage fractions:
`cellCoverage m i (1 - u) = 1 - cellCoverage m i.rev u`. -/
theorem cellCoverage_symm (m : ℕ) (i : Fin m) (u : unitInterval) :
    cellCoverage m i (unitInterval.symm u) = unitInterval.symm (cellCoverage m i.rev u) := by
  have hi_le : (i : ℕ) + 1 ≤ m := Nat.succ_le_of_lt i.isLt
  have hcast : ((i.rev : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) - 1 := by
    rw [Fin.val_rev, Nat.cast_sub hi_le, Nat.cast_add, Nat.cast_one]; ring
  rw [cellCoverage_def, cellCoverage_def, unitInterval.coe_symm_eq]
  have harg : (m : ℝ) * (1 - (u : ℝ)) - (i : ℝ) = 1 - ((m : ℝ) * (u : ℝ) - (i.rev : ℝ)) := by
    rw [hcast]; ring
  rw [harg, ← unitInterval.symm_projIcc]

/-- Unnormalized partition of unity for cell coverage fractions:
`∑ i : Fin m, (cellCoverage m i u : ℝ) = m * u`. -/
theorem sum_cellCoverage (m : ℕ) (u : unitInterval) :
    (∑ i : Fin m, (cellCoverage m i u : ℝ)) = (m : ℝ) * u := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu_eq : u = 1 := Subtype.ext hu1; subst hu_eq; simp
  · have hmu_nonneg : 0 ≤ (m : ℝ) * u := mul_nonneg (Nat.cast_nonneg m) (unitInterval.nonneg u)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hmu_lt : (m : ℝ) * u < m := by simpa using mul_lt_mul_of_pos_left hu1 hm_pos
    let k : ℕ := ⌊(m : ℝ) * u⌋₊
    have hk_le : (k : ℝ) ≤ (m : ℝ) * u := Nat.floor_le hmu_nonneg
    have hlt_k1 : (m : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * u)
    have hk_lt_m : k < m := by exact_mod_cast hk_le.trans_lt hmu_lt
    let g : ℕ → ℝ := fun n ↦ if n < k then 1 else if n = k then (m : ℝ) * u - k else 0
    have hval (i : Fin m) : (cellCoverage m i u : ℝ) = g i := by
      rw [coe_cellCoverage]
      rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
      · simp only [g, hik, ↓reduceIte]
        have hik' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hik
        rw [Set.projIcc_of_right_le zero_le_one (by linarith)]
      · simp only [g, hik, Nat.lt_irrefl, ↓reduceIte]
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      · simp only [g, Nat.not_lt.mpr hik.le, hik.ne', ↓reduceIte]
        have hik' : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hik
        rw [Set.projIcc_of_le_left zero_le_one (by linarith)]
    simp_rw [hval, Fin.sum_univ_eq_sum_range g m]
    have hsplit : ∀ n ∈ Finset.range m,
        g n = (if n < k then (1 : ℝ) else 0) + (if n = k then (m : ℝ) * u - k else 0) := by
      intro n _
      rcases lt_trichotomy n k with h | rfl | h
      · simp [g, h, h.ne]
      · simp [g]
      · simp [g, Nat.not_lt.mpr h.le, h.ne']
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hfilt : (Finset.range m).filter (· < k) = Finset.range k := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilt]; simp [Finset.mem_range.mpr hk_lt_m]

/-- Normalized **partition of unity** for cell coverage fractions (`m ≥ 1`):
`(m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i u : ℝ) = u`. -/
theorem inv_mul_sum_cellCoverage (m : ℕ) [NeZero m] (u : unitInterval) :
    (m : ℝ)⁻¹ * (∑ i : Fin m, (cellCoverage m i u : ℝ)) = u := by
  rw [sum_cellCoverage, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

end CellCoverage

/-! ### 3. Checkerboard Copulas Associated with Bistochastic and Weight Matrices -/

section CheckerboardConstruction

/-- The **checkerboard function** `𝒞_A(u, v) = ∑ i, ∑ j, A i j * ℓ_{m, i}(u) * ℓ_{m, j}(v)`
associated with an `m × m` real matrix `A`. -/
def checkerboardFun {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : unitInterval) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ)

/-- Definitional unfolding of `checkerboardFun`. -/
theorem checkerboardFun_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : unitInterval) :
    checkerboardFun A u v =
      ∑ i : Fin m, ∑ j : Fin m, A i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ) :=
  (rfl)

/-- Groundedness `checkerboardFun A u 0 = 0` for any `m × m` matrix `A`. -/
@[simp]
theorem checkerboardFun_zero_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u : unitInterval) :
    checkerboardFun A u 0 = 0 := by simp [checkerboardFun_def]

/-- Groundedness `checkerboardFun A 0 v = 0` for any `m × m` matrix `A`. -/
@[simp]
theorem checkerboardFun_zero_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : unitInterval) :
    checkerboardFun A 0 v = 0 := by simp [checkerboardFun_def]

/-- Factored rectangular increment of `checkerboardFun A` on `[u₁, u₂] × [v₁, v₂]`. -/
theorem checkerboardFun_rectVol_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u₁ u₂ v₁ v₂ : unitInterval) :
    checkerboardFun A u₂ v₂ - checkerboardFun A u₂ v₁ -
        checkerboardFun A u₁ v₂ + checkerboardFun A u₁ v₁ =
      ∑ i : Fin m, ∑ j : Fin m, A i j *
        ((cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁) *
        ((cellCoverage m j v₂ : ℝ) - cellCoverage m j v₁) := by
  simp only [checkerboardFun_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Checkerboard copula validity**: for every `m × m` checkerboard weight matrix `A` (`m ≥ 1`),
`checkerboardFun A` is a bivariate copula (`IsCopula (checkerboardFun A)`). -/
theorem isCopula_checkerboardFun {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsCheckerboardWeightMatrix A) : IsCopula (checkerboardFun A) := by
  rw [isCopula_iff]
  refine ⟨checkerboardFun_zero_right A, checkerboardFun_zero_left A, fun u ↦ ?_, fun v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp only [checkerboardFun_def, cellCoverage_one, Icc.coe_one, mul_one]
    have hrow (i : Fin m) : (∑ j : Fin m, A i j * (cellCoverage m i u : ℝ)) =
        (m : ℝ)⁻¹ * (cellCoverage m i u : ℝ) := by rw [← Finset.sum_mul, hA.sum_row i]
    simp_rw [hrow, ← Finset.mul_sum]; exact inv_mul_sum_cellCoverage m u
  · simp only [checkerboardFun_def, cellCoverage_one, Icc.coe_one, mul_one]
    rw [Finset.sum_comm]
    have hcol (j : Fin m) : (∑ i : Fin m, A i j * (cellCoverage m j v : ℝ)) =
        (m : ℝ)⁻¹ * (cellCoverage m j v : ℝ) := by rw [← Finset.sum_mul, hA.sum_col j]
    simp_rw [hcol, ← Finset.mul_sum]; exact inv_mul_sum_cellCoverage m v
  · rw [checkerboardFun_rectVol_eq]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hA.nonneg i j) (sub_nonneg.mpr (monotone_cellCoverage m i hu)))
        (sub_nonneg.mpr (monotone_cellCoverage m j hv))

namespace Copula

/-- The bundled **checkerboard copula** `𝒞_A` associated with an `m × m` checkerboard weight matrix
`A`. -/
def checkerboardOfMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) : Copula :=
  ofIsCopula (checkerboardFun A) (isCopula_checkerboardFun hA)

/-- Definitional unfolding of `Copula.checkerboardOfMatrix`. -/
theorem checkerboardOfMatrix_def {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) :
    checkerboardOfMatrix A hA = ofIsCopula (checkerboardFun A) (isCopula_checkerboardFun hA) :=
  (rfl)

/-- Pointwise evaluation of `Copula.checkerboardOfMatrix`. -/
@[simp, grind =]
theorem checkerboardOfMatrix_apply {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) (u v : unitInterval) :
    checkerboardOfMatrix A hA u v = checkerboardFun A u v := by
  rw [checkerboardOfMatrix_def, ofIsCopula_apply]

/-- The bundled **checkerboard copula** associated directly with a doubly stochastic matrix
`P ∈ doublyStochastic ℝ (Fin m)` via the scaling `(m : ℝ)⁻¹ • P`. -/
def checkerboardOfDoublyStochastic {m : ℕ} [NeZero m] (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin m)) : Copula :=
  checkerboardOfMatrix ((m : ℝ)⁻¹ • P) (isCheckerboardWeightMatrix_smul_of_mem_doublyStochastic hP)

/-- Definitional unfolding of `Copula.checkerboardOfDoublyStochastic`. -/
theorem checkerboardOfDoublyStochastic_def {m : ℕ} [NeZero m] (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin m)) :
    checkerboardOfDoublyStochastic P hP =
      checkerboardOfMatrix ((m : ℝ)⁻¹ • P)
        (isCheckerboardWeightMatrix_smul_of_mem_doublyStochastic hP) := (rfl)

/-- Pointwise evaluation of `Copula.checkerboardOfDoublyStochastic`. -/
@[simp, grind =]
theorem checkerboardOfDoublyStochastic_apply {m : ℕ} [NeZero m] (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin m)) (u v : unitInterval) :
    checkerboardOfDoublyStochastic P hP u v = checkerboardFun ((m : ℝ)⁻¹ • P) u v := by
  rw [checkerboardOfDoublyStochastic_def, checkerboardOfMatrix_apply]

/-- Compatibility between `checkerboardOfMatrix` and `checkerboardOfDoublyStochastic`. -/
theorem checkerboardOfDoublyStochastic_smul {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) :
    checkerboardOfDoublyStochastic ((m : ℝ) • A)
        (isCheckerboardWeightMatrix_iff_smul_mem_doublyStochastic.mp hA) =
      checkerboardOfMatrix A hA := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  ext u v; simp [smul_smul, inv_mul_cancel₀ hm]

/-- **Transpose equivariance** of checkerboard copulas: `(𝒞_A)^⊤ = 𝒞_{A^⊤}`. -/
@[simp] theorem swap_checkerboardOfMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) :
    (checkerboardOfMatrix A hA).swap = checkerboardOfMatrix Aᵀ hA.transpose := by
  ext u v
  simp only [swap_apply, checkerboardOfMatrix_apply, checkerboardFun_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Survival equivariance** of checkerboard copulas:
`survival (𝒞_A) = 𝒞_{A.submatrix Fin.rev Fin.rev}`. -/
@[simp] theorem survival_checkerboardOfMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsCheckerboardWeightMatrix A) :
    (checkerboardOfMatrix A hA).survival =
      checkerboardOfMatrix (A.submatrix Fin.rev Fin.rev) hA.submatrix_rev := by
  ext u v
  simp only [survival_apply, checkerboardOfMatrix_apply, checkerboardFun_def, cellCoverage_symm,
    unitInterval.coe_symm_eq, Matrix.submatrix_apply]
  have hrev_sum : (∑ i : Fin m, ∑ j : Fin m,
        A i j * (1 - (cellCoverage m i.rev u : ℝ)) * (1 - (cellCoverage m j.rev v : ℝ))) =
      ∑ i : Fin m, ∑ j : Fin m,
        A i.rev j.rev * (1 - (cellCoverage m i u : ℝ)) * (1 - (cellCoverage m j v : ℝ)) := by
    symm
    rw [← Equiv.sum_comp Fin.revPerm (fun i ↦ ∑ j : Fin m,
      A i.rev j.rev * (1 - (cellCoverage m i u : ℝ)) * (1 - (cellCoverage m j v : ℝ)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ A (Fin.revPerm i).rev j.rev *
      (1 - (cellCoverage m (Fin.revPerm i) u : ℝ)) * (1 - (cellCoverage m j v : ℝ)))]
    simp [Fin.revPerm_apply]
  rw [hrev_sum]
  have hB := hA.submatrix_rev
  have hr : ∀ i : Fin m, (∑ j : Fin m, A i.rev j.rev) = (m : ℝ)⁻¹ := hB.sum_row
  have hc : ∀ j : Fin m, (∑ i : Fin m, A i.rev j.rev) = (m : ℝ)⁻¹ := hB.sum_col
  have hall : (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev) = 1 := hB.sum_all
  have h1 (i : Fin m) : (∑ j : Fin m, A i.rev j.rev * (cellCoverage m i u : ℝ)) =
      (m : ℝ)⁻¹ * (cellCoverage m i u : ℝ) := by rw [← Finset.sum_mul, hr i]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev * (cellCoverage m j v : ℝ)) = v := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hc, ← Finset.mul_sum]
    exact inv_mul_sum_cellCoverage m v
  have hexp : (∑ i : Fin m, ∑ j : Fin m,
        A i.rev j.rev * (1 - (cellCoverage m i u : ℝ)) * (1 - (cellCoverage m j v : ℝ))) =
      (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev) -
        (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev * (cellCoverage m i u : ℝ)) -
        (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev * (cellCoverage m j v : ℝ)) +
        ∑ i : Fin m, ∑ j : Fin m,
          A i.rev j.rev * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1' : (∑ i : Fin m, ∑ j : Fin m, A i.rev j.rev * (cellCoverage m i u : ℝ)) = u := by
    simp_rw [h1, ← Finset.mul_sum]; exact inv_mul_sum_cellCoverage m u
  rw [hexp, hall, h1', h2]; ring

/-- **Convex mixture equivariance** of checkerboard copulas. -/
theorem mix_checkerboardOfMatrix {m : ℕ} [NeZero m] (t : unitInterval)
    (A B : Matrix (Fin m) (Fin m) ℝ) (hA : IsCheckerboardWeightMatrix A)
    (hB : IsCheckerboardWeightMatrix B) :
    Copula.mix t (checkerboardOfMatrix A hA) (checkerboardOfMatrix B hB) =
      checkerboardOfMatrix ((1 - (t : ℝ)) • A + (t : ℝ) • B) (hA.convex_mix t hB) := by
  ext u v
  simp only [mix_apply, checkerboardOfMatrix_apply, checkerboardFun_def, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The checkerboard copula of the `m × m` uniform weight matrix is the independence copula `Π`. -/
@[simp] theorem checkerboardOfMatrix_uniformWeightMatrix (m : ℕ) [NeZero m] :
    checkerboardOfMatrix (uniformWeightMatrix m)
        (isCheckerboardWeightMatrix_uniformWeightMatrix m) = Copula.indep := by
  ext u v
  simp only [checkerboardOfMatrix_apply, checkerboardFun_def, uniformWeightMatrix_apply,
    indep_apply]
  have hfac : (∑ i : Fin m, ∑ j : Fin m,
        ((m : ℝ) ^ 2)⁻¹ * (cellCoverage m i u : ℝ) * (cellCoverage m j v : ℝ)) =
      ((m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i u : ℝ)) *
        ((m : ℝ)⁻¹ * ∑ j : Fin m, (cellCoverage m j v : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← inv_pow, sq]; ring
  rw [hfac, inv_mul_sum_cellCoverage, inv_mul_sum_cellCoverage]

/-- The **permutation checkerboard copula** associated with `σ : Equiv.Perm (Fin m)`. -/
def checkerboardPerm {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) : Copula :=
  checkerboardOfMatrix (permWeightMatrix σ) (isCheckerboardWeightMatrix_permWeightMatrix σ)

/-- Definitional unfolding of `Copula.checkerboardPerm`. -/
theorem checkerboardPerm_def {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) :
    checkerboardPerm σ = checkerboardOfMatrix (permWeightMatrix σ)
      (isCheckerboardWeightMatrix_permWeightMatrix σ) := (rfl)

/-- Pointwise evaluation of `Copula.checkerboardPerm`. -/
@[simp, grind =] theorem checkerboardPerm_apply {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (u v : unitInterval) :
    checkerboardPerm σ u v =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i u : ℝ) * (cellCoverage m (σ i) v : ℝ) := by
  simp [checkerboardPerm_def, checkerboardFun_def, Finset.mul_sum, mul_assoc]

/-- Transpose of a permutation checkerboard copula corresponds to the inverse permutation. -/
@[simp] theorem swap_checkerboardPerm {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) :
    (checkerboardPerm σ).swap = checkerboardPerm σ.symm := by
  ext u v
  simp only [swap_apply, checkerboardPerm_apply]
  congr 1
  rw [← Equiv.sum_comp σ
    (fun i ↦ (cellCoverage m i u : ℝ) * (cellCoverage m (σ.symm i) v : ℝ))]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Survival dual of a permutation checkerboard copula conjugates `σ` by `Fin.revPerm`. -/
@[simp] theorem survival_checkerboardPerm {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) :
    (checkerboardPerm σ).survival = checkerboardPerm (Fin.revPerm * σ * Fin.revPerm) := by
  have hmat : (permWeightMatrix σ).submatrix Fin.rev Fin.rev =
      permWeightMatrix (Fin.revPerm * σ * Fin.revPerm) := by
    ext i j
    simp only [Matrix.submatrix_apply, permWeightMatrix_apply, Equiv.Perm.mul_apply,
      Fin.revPerm_apply]
    have hiff : σ i.rev = j.rev ↔ (σ i.rev).rev = j :=
      ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
    simp [hiff]
  ext u v; simp [checkerboardPerm_def, survival_checkerboardOfMatrix, hmat]

end Copula

end CheckerboardConstruction

/-! ### 4. Grid Discretization, Vertex Interpolation, and Uniform Convergence -/

section CheckerboardApproximation

private lemma fin_sum_sub {G : Type*} [AddCommGroup G] {m : ℕ}
    (f : Fin (m + 1) → G) (p : Fin (m + 1)) :
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then f i.succ - f i.castSucc else 0) = f p - f 0 := by
  refine Fin.cases (by simp) (fun a ↦ ?_) p
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (a.succ : ℕ)) = Finset.Iic a := by
    ext i; simp
  rw [← Finset.sum_filter, hfilt, Fin.sum_Iic_sub]

private lemma fin_sum_sub_all {G : Type*} [AddCommGroup G] {m : ℕ} (f : Fin (m + 1) → G) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  simpa [Fin.val_last, Fin.is_lt] using fin_sum_sub f (Fin.last m)

namespace Copula

/-- The **`m`-grid discretization matrix** `A^{(m)}(C)` of a bivariate copula `C`, whose `(i, j)`
entry is the planar `C`-volume of `[i / m, (i + 1) / m] × [j / m, (j + 1) / m]`. -/
def gridWeightMatrix (m : ℕ) [NeZero m] (C : Copula) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    C.rectVol (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)
      (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ)

/-- Definitional unfolding of `Copula.gridWeightMatrix`. -/
theorem gridWeightMatrix_def (m : ℕ) [NeZero m] (C : Copula) :
    C.gridWeightMatrix m = Matrix.of fun i j ↦ C.rectVol (copulaGridPoint m i.castSucc)
      (copulaGridPoint m i.succ) (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ) := (rfl)

/-- Entrywise evaluation of `Copula.gridWeightMatrix`. -/
@[simp, grind =] theorem gridWeightMatrix_apply (m : ℕ) [NeZero m] (C : Copula) (i j : Fin m) :
    C.gridWeightMatrix m i j = C.rectVol (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)
      (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ) := (rfl)

/-- Every `m`-grid discretization matrix `C.gridWeightMatrix m` is a checkerboard weight matrix. -/
theorem isCheckerboardWeightMatrix_gridWeightMatrix (m : ℕ) [NeZero m] (C : Copula) :
    IsCheckerboardWeightMatrix (C.gridWeightMatrix m) := by
  let g := copulaGridPoint m
  have hg0 : g 0 = 0 := copulaGridPoint_zero m
  have hgl : g (Fin.last m) = 1 := copulaGridPoint_last m
  refine ⟨fun i j ↦ C.rectVol_nonneg (monotone_copulaGridPoint m (Fin.castSucc_le_succ i))
      (monotone_copulaGridPoint m (Fin.castSucc_le_succ j)), fun i ↦ ?_, fun j ↦ ?_⟩
  · have htel : (∑ j : Fin m, C.gridWeightMatrix m i j) = ∑ j : Fin m,
        ((C (g i.succ) (g j.succ) - C (g i.castSucc) (g j.succ)) -
          (C (g i.succ) (g j.castSucc) - C (g i.castSucc) (g j.castSucc))) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [gridWeightMatrix_apply, rectVol_def]; ring
    rw [htel, fin_sum_sub_all (fun q ↦ C (g i.succ) (g q) - C (g i.castSucc) (g q)), hgl, hg0,
      one_right, one_right, zero_right, zero_right, sub_zero, sub_zero,
      coe_copulaGridPoint_succ_sub_castSucc]
  · have htel : (∑ i : Fin m, C.gridWeightMatrix m i j) = ∑ i : Fin m,
        ((C (g i.succ) (g j.succ) - C (g i.succ) (g j.castSucc)) -
          (C (g i.castSucc) (g j.succ) - C (g i.castSucc) (g j.castSucc))) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [gridWeightMatrix_apply, rectVol_def]; ring
    rw [htel, fin_sum_sub_all (fun p ↦ C (g p) (g j.succ) - C (g p) (g j.castSucc)), hgl, hg0,
      one_left, one_left, zero_left, zero_left, sub_zero, sub_zero,
      coe_copulaGridPoint_succ_sub_castSucc]

/-- The entries of `C.gridWeightMatrix m` sum to `1`. -/
theorem sum_gridWeightMatrix (m : ℕ) [NeZero m] (C : Copula) :
    (∑ i : Fin m, ∑ j : Fin m, C.gridWeightMatrix m i j) = 1 :=
  (C.isCheckerboardWeightMatrix_gridWeightMatrix m).sum_all

/-- Grid discretization commutes with coordinate transposition:
`C.swap.gridWeightMatrix m = (C.gridWeightMatrix m)ᵀ`. -/
@[simp] theorem gridWeightMatrix_swap (m : ℕ) [NeZero m] (C : Copula) :
    C.swap.gridWeightMatrix m = (C.gridWeightMatrix m)ᵀ := by
  ext i j; simp only [gridWeightMatrix_apply, Matrix.transpose_apply, rectVol_def, swap_apply]; ring

/-- Grid discretization commutes with survival duality via `Fin.rev` reindexing:
`C.survival.gridWeightMatrix m = (C.gridWeightMatrix m).submatrix Fin.rev Fin.rev`. -/
@[simp] theorem gridWeightMatrix_survival (m : ℕ) [NeZero m] (C : Copula) :
    C.survival.gridWeightMatrix m = (C.gridWeightMatrix m).submatrix Fin.rev Fin.rev := by
  ext i j
  have hcast_rev (k : Fin m) : (k.castSucc).rev = (k.rev).succ := by ext; simp [Fin.val_rev]; omega
  have hsucc_rev (k : Fin m) : (k.succ).rev = (k.rev).castSucc := by ext; simp [Fin.val_rev]
  have hsymm_cast (k : Fin m) :
      unitInterval.symm (copulaGridPoint m k.castSucc) = copulaGridPoint m (k.rev).succ := by
    rw [← copulaGridPoint_rev, hcast_rev]
  have hsymm_succ (k : Fin m) :
      unitInterval.symm (copulaGridPoint m k.succ) = copulaGridPoint m (k.rev).castSucc := by
    rw [← copulaGridPoint_rev, hsucc_rev]
  simp only [gridWeightMatrix_apply, Matrix.submatrix_apply, rectVol_def, survival_apply,
    hsymm_cast, hsymm_succ]; ring

/-- The `m`-grid discretization matrix of the independence copula is `uniformWeightMatrix m`. -/
@[simp] theorem gridWeightMatrix_indep (m : ℕ) [NeZero m] :
    Copula.indep.gridWeightMatrix m = uniformWeightMatrix m := by
  ext i j
  simp only [gridWeightMatrix_apply, uniformWeightMatrix_apply, rectVol_def, indep_apply]
  have hfac :
      (copulaGridPoint m i.succ : ℝ) * copulaGridPoint m j.succ -
        (copulaGridPoint m i.succ : ℝ) * copulaGridPoint m j.castSucc -
        (copulaGridPoint m i.castSucc : ℝ) * copulaGridPoint m j.succ +
        (copulaGridPoint m i.castSucc : ℝ) * copulaGridPoint m j.castSucc =
      ((copulaGridPoint m i.succ : ℝ) - copulaGridPoint m i.castSucc) *
        ((copulaGridPoint m j.succ : ℝ) - copulaGridPoint m j.castSucc) := by ring
  rw [hfac, coe_copulaGridPoint_succ_sub_castSucc, coe_copulaGridPoint_succ_sub_castSucc,
    ← sq, inv_pow]

/-- The `m`-grid discretization matrix of `Copula.frechetUpper` is `permWeightMatrix 1`. -/
@[simp] theorem gridWeightMatrix_frechetUpper (m : ℕ) [NeZero m] :
    Copula.frechetUpper.gridWeightMatrix m = permWeightMatrix (1 : Equiv.Perm (Fin m)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hd {a b : ℝ} (h : a ≤ b) : a / m ≤ b / m := div_le_div_of_nonneg_right h hm.le
  ext i j; rw [gridWeightMatrix_apply, permWeightMatrix_apply, rectVol_def]
  have hp : ((1 : Equiv.Perm (Fin m)) i = j) ↔ i = j := Iff.rfl
  simp only [hp, frechetUpper_apply, coe_copulaGridPoint, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    simp only [hij.ne, ↓reduceIte]
    rw [min_eq_left (hd (by linarith)), min_eq_left (hd hij'), min_eq_left (hd (by linarith)),
      min_eq_left (hd (by linarith))]; ring
  · simp only [↓reduceIte, min_self]
    rw [min_eq_right (hd (by linarith)), min_eq_left (hd (by linarith))]; field_simp [hm.ne']; ring
  · have hij' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    simp only [hij.ne', ↓reduceIte]
    rw [min_eq_right (hd (by linarith)), min_eq_right (hd (by linarith)),
      min_eq_right (hd hij'), min_eq_right (hd (by linarith))]; ring

/-- Discretization matrix of `Copula.frechetLower` is `permWeightMatrix Fin.revPerm`. -/
@[simp] theorem gridWeightMatrix_frechetLower (m : ℕ) [NeZero m] :
    Copula.frechetLower.gridWeightMatrix m =
      permWeightMatrix (Fin.revPerm : Equiv.Perm (Fin m)) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hle {a b : ℝ} (h : a + b ≤ m) : a / m + b / m - 1 ≤ 0 := by
    rw [sub_nonpos, ← add_div, div_le_one hm]; exact h
  have hge {a b : ℝ} (h : (m : ℝ) ≤ a + b) : 0 ≤ a / m + b / m - 1 := by
    rw [sub_nonneg, ← add_div, one_le_div hm]; exact h
  ext i j; rw [gridWeightMatrix_apply, permWeightMatrix_apply, rectVol_def]
  have hp : (Fin.revPerm i = j) ↔ i.rev = j := Iff.rfl
  simp only [hp, frechetLower_apply, coe_copulaGridPoint, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  rcases lt_trichotomy ((i : ℕ) + (j : ℕ) + 1) m with hs | hs | hs
  · have hne : i.rev ≠ j := by intro h; subst h; simp [Fin.val_rev] at hs; omega
    have hs' : (i : ℝ) + (j : ℝ) + 2 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hs
    simp only [hne, ↓reduceIte]
    rw [max_eq_right (hle (by linarith)), max_eq_right (hle (by linarith)),
      max_eq_right (hle (by linarith)), max_eq_right (hle (by linarith))]; ring
  · have heq : i.rev = j := by ext; simp [Fin.val_rev]; omega
    have hs' : (i : ℝ) + (j : ℝ) + 1 = m := by exact_mod_cast hs
    have h11 : ((i : ℝ) + 1) / m + ((j : ℝ) + 1) / m - 1 = (m : ℝ)⁻¹ := by
      field_simp [hm.ne']; linarith
    simp only [heq, ↓reduceIte]
    rw [h11, max_eq_left (inv_nonneg.mpr hm.le), max_eq_right (hle (by linarith)),
      max_eq_right (hle (by linarith)), max_eq_right (hle (by linarith))]; ring
  · have hne : i.rev ≠ j := by intro h; subst h; simp [Fin.val_rev] at hs; omega
    have hs' : (m : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hs
    simp only [hne, ↓reduceIte]
    rw [max_eq_left (hge (by linarith)), max_eq_left (hge (by linarith)),
      max_eq_left (hge (by linarith)), max_eq_left (hge (by linarith))]; ring

/-- Grid discretization preserves convex mixtures of bivariate copulas. -/
theorem gridWeightMatrix_mix (m : ℕ) [NeZero m] (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).gridWeightMatrix m =
      (1 - (t : ℝ)) • C₁.gridWeightMatrix m + (t : ℝ) • C₂.gridWeightMatrix m := by
  ext i j
  simp only [gridWeightMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rectVol_def, mix_apply]; ring

/-- The **`m`-th checkerboard approximation** `B_m(C)` of a bivariate copula `C`, defined as the
checkerboard copula of its `m`-grid discretization matrix `C.gridWeightMatrix m`. -/
def checkerboardApprox (m : ℕ) [NeZero m] (C : Copula) : Copula :=
  checkerboardOfMatrix (C.gridWeightMatrix m) (C.isCheckerboardWeightMatrix_gridWeightMatrix m)

/-- Definitional unfolding of `Copula.checkerboardApprox`. -/
theorem checkerboardApprox_def (m : ℕ) [NeZero m] (C : Copula) :
    C.checkerboardApprox m =
      checkerboardOfMatrix (C.gridWeightMatrix m)
        (C.isCheckerboardWeightMatrix_gridWeightMatrix m) := (rfl)

/-- Pointwise evaluation of `Copula.checkerboardApprox`. -/
@[simp, grind =]
theorem checkerboardApprox_apply (m : ℕ) [NeZero m] (C : Copula) (u v : unitInterval) :
    C.checkerboardApprox m u v = checkerboardFun (C.gridWeightMatrix m) u v := by
  rw [checkerboardApprox_def, checkerboardOfMatrix_apply]

/-- **Exact vertex interpolation**: for every bivariate copula `C`, `m ≥ 1`, and all `(m + 1)²`
uniform grid vertices `(p / m, q / m)`, `C.checkerboardApprox m` agrees with `C`. -/
theorem checkerboardApprox_copulaGridPoint (m : ℕ) [NeZero m] (C : Copula)
    (p q : Fin (m + 1)) :
    C.checkerboardApprox m (copulaGridPoint m p) (copulaGridPoint m q) =
      C (copulaGridPoint m p) (copulaGridPoint m q) := by
  rw [checkerboardApprox_apply, checkerboardFun_def]
  have hcov (r : Fin (m + 1)) (k : Fin m) :
      (cellCoverage m k (copulaGridPoint m r) : ℝ) = if (k : ℕ) < (r : ℕ) then 1 else 0 := by
    rw [cellCoverage_copulaGridPoint]; split_ifs <;> simp
  simp_rw [hcov p, hcov q]
  let g := copulaGridPoint m
  have hg0 : g 0 = 0 := copulaGridPoint_zero m
  have hinner (i : Fin m) :
      (∑ j : Fin m, C.gridWeightMatrix m i j * (if (i : ℕ) < (p : ℕ) then (1 : ℝ) else 0) *
          (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0)) =
        if (i : ℕ) < (p : ℕ) then C (g i.succ) (g q) - C (g i.castSucc) (g q) else 0 := by
    split_ifs with hip
    · simp only [mul_one]
      have hterm (j : Fin m) :
          C.gridWeightMatrix m i j * (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0) =
          if (j : ℕ) < (q : ℕ) then (C (g i.succ) (g j.succ) - C (g i.castSucc) (g j.succ)) -
            (C (g i.succ) (g j.castSucc) - C (g i.castSucc) (g j.castSucc)) else 0 := by
        split_ifs with hjq
        · rw [mul_one, gridWeightMatrix_apply, rectVol_def]; ring
        · exact mul_zero _
      simp_rw [hterm]
      rw [fin_sum_sub (fun r ↦ C (g i.succ) (g r) - C (g i.castSucc) (g r)) q, hg0,
        zero_right, zero_right, sub_zero, sub_zero]
    · exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, zero_mul]
  simp_rw [hinner]; rw [fin_sum_sub (fun r ↦ C (g r) (g q)) p, hg0, zero_left, sub_zero]

/-- Exact vertex interpolation written directly in terms of `checkerboardFun`. -/
@[simp] theorem checkerboardFun_gridWeightMatrix_copulaGridPoint (m : ℕ) [NeZero m] (C : Copula)
    (p q : Fin (m + 1)) :
    checkerboardFun (C.gridWeightMatrix m) (copulaGridPoint m p) (copulaGridPoint m q) =
      C (copulaGridPoint m p) (copulaGridPoint m q) := by
  rw [← checkerboardApprox_apply, checkerboardApprox_copulaGridPoint]

/-- **Transpose equivariance** of checkerboard approximation:
`C.swap.checkerboardApprox m = (C.checkerboardApprox m).swap`. -/
@[simp] theorem checkerboardApprox_swap (m : ℕ) [NeZero m] (C : Copula) :
    C.swap.checkerboardApprox m = (C.checkerboardApprox m).swap := by
  ext u v; simp [checkerboardApprox_def, swap_checkerboardOfMatrix, gridWeightMatrix_swap]

/-- **Survival equivariance** of checkerboard approximation:
`C.survival.checkerboardApprox m = (C.checkerboardApprox m).survival`. -/
@[simp] theorem checkerboardApprox_survival (m : ℕ) [NeZero m] (C : Copula) :
    C.survival.checkerboardApprox m = (C.checkerboardApprox m).survival := by
  ext u v; simp [checkerboardApprox_def, survival_checkerboardOfMatrix, gridWeightMatrix_survival]

/-- The independence copula is an exact fixed point of `checkerboardApprox m` for every `m ≥ 1`. -/
@[simp] theorem checkerboardApprox_indep (m : ℕ) [NeZero m] :
    Copula.indep.checkerboardApprox m = Copula.indep := by
  ext u v; simp [checkerboardApprox_def, gridWeightMatrix_indep]

/-- Checkerboard approximation of `Copula.frechetUpper` is `Copula.checkerboardPerm 1`. -/
@[simp] theorem checkerboardApprox_frechetUpper (m : ℕ) [NeZero m] :
    Copula.frechetUpper.checkerboardApprox m =
      Copula.checkerboardPerm (1 : Equiv.Perm (Fin m)) := by
  ext u v; simp [checkerboardApprox_def, checkerboardPerm_def, gridWeightMatrix_frechetUpper]

/-- Checkerboard approximation of `frechetLower` is `Copula.checkerboardPerm Fin.revPerm`. -/
@[simp] theorem checkerboardApprox_frechetLower (m : ℕ) [NeZero m] :
    Copula.frechetLower.checkerboardApprox m =
      Copula.checkerboardPerm (Fin.revPerm : Equiv.Perm (Fin m)) := by
  ext u v; simp [checkerboardApprox_def, checkerboardPerm_def, gridWeightMatrix_frechetLower]

/-- Checkerboard approximation commutes with convex mixtures of copulas. -/
theorem checkerboardApprox_mix (m : ℕ) [NeZero m] (t : unitInterval) (C₁ C₂ : Copula) :
    (Copula.mix t C₁ C₂).checkerboardApprox m =
      Copula.mix t (C₁.checkerboardApprox m) (C₂.checkerboardApprox m) := by
  ext u v; simp [checkerboardApprox_def, gridWeightMatrix_mix, mix_checkerboardOfMatrix]

private lemma exists_copulaGridPoint_abs_sub_le (m : ℕ) [NeZero m] (u : unitInterval) :
    ∃ p : Fin (m + 1), |(u : ℝ) - copulaGridPoint m p| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hx_nonneg : 0 ≤ (m : ℝ) * u + 1 / 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg m) (unitInterval.nonneg u)) (by norm_num)
  let p_nat : ℕ := ⌊(m : ℝ) * u + 1 / 2⌋₊
  have hp_le : (p_nat : ℝ) ≤ (m : ℝ) * u + 1 / 2 := Nat.floor_le hx_nonneg
  have hlt_p1 : (m : ℝ) * u + 1 / 2 < (p_nat : ℝ) + 1 :=
    Nat.lt_floor_add_one ((m : ℝ) * u + 1 / 2)
  have hp_lt_succ : p_nat < m + 1 := by
    have hmu_le : (m : ℝ) * u ≤ m := by
      simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one u) hm_pos.le
    exact_mod_cast (by linarith : (p_nat : ℝ) < (m : ℝ) + 1)
  refine ⟨⟨p_nat, hp_lt_succ⟩, ?_⟩
  rw [coe_copulaGridPoint]
  have habs_mul : |(m : ℝ) * u - p_nat| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : (u : ℝ) - (p_nat : ℝ) / m = ((m : ℝ) * u - p_nat) / m := by field_simp [hm_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hm_pos]
  calc |(m : ℝ) * u - p_nat| / m ≤ (1 / 2) / m := div_le_div_of_nonneg_right habs_mul hm_pos.le
    _ = 1 / (2 * (m : ℝ)) := by ring

/-- **Quantitative uniform error bound for checkerboard copula approximation**: for every integer
`m ≥ 1`, every bivariate copula `C`, and all `u, v : unitInterval`,
`|C.checkerboardApprox m u v - C u v| ≤ 2 / m`. -/
theorem abs_checkerboardApprox_sub_le (m : ℕ) [NeZero m] (C : Copula) (u v : unitInterval) :
    |C.checkerboardApprox m u v - C u v| ≤ 2 / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨p, hp⟩ := exists_copulaGridPoint_abs_sub_le m u
  obtain ⟨q, hq⟩ := exists_copulaGridPoint_abs_sub_le m v
  let u' := copulaGridPoint m p
  let v' := copulaGridPoint m q
  have hinterp : C.checkerboardApprox m u' v' = C u' v' :=
    C.checkerboardApprox_copulaGridPoint m p q
  calc |C.checkerboardApprox m u v - C u v|
      = |(C.checkerboardApprox m u v - C.checkerboardApprox m u' v') + (C u' v' - C u v)| := by
        rw [hinterp]; ring_nf
    _ ≤ |C.checkerboardApprox m u v - C.checkerboardApprox m u' v'| + |C u' v' - C u v| :=
        abs_add_le _ _
    _ ≤ (|(u : ℝ) - u'| + |(v : ℝ) - v'|) + (|(u' : ℝ) - u| + |(v' : ℝ) - v|) :=
        add_le_add ((C.checkerboardApprox m).abs_sub_le u' u v' v) (C.abs_sub_le u u' v v')
    _ = 2 * |(u : ℝ) - u'| + 2 * |(v : ℝ) - v'| := by
        rw [abs_sub_comm (u' : ℝ), abs_sub_comm (v' : ℝ)]; ring
    _ ≤ 2 * (1 / (2 * (m : ℝ))) + 2 * (1 / (2 * (m : ℝ))) := by gcongr
    _ = 2 / (m : ℝ) := by field_simp [hm_ne]; ring

/-- **Uniform convergence of checkerboard copulas** on `unitInterval × unitInterval`:
`Function.uncurry (C.checkerboardApprox (n + 1))` converges uniformly to `Function.uncurry C` as
`n → ∞`. -/
theorem tendstoUniformly_checkerboardApprox (C : Copula) :
    TendstoUniformly (fun n : ℕ ↦ Function.uncurry (C.checkerboardApprox (n + 1)))
      (Function.uncurry C) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn z ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h2 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hNn : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  exact (C.abs_checkerboardApprox_sub_le (n + 1) z.1 z.2).trans_lt
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

/-- Pointwise convergence of `C.checkerboardApprox (n + 1)` to `C` as `n → ∞`. -/
theorem tendsto_checkerboardApprox (C : Copula) (u v : unitInterval) :
    Tendsto (fun n : ℕ ↦ C.checkerboardApprox (n + 1) u v) atTop (𝓝 (C u v)) :=
  C.tendstoUniformly_checkerboardApprox.tendsto_at (u, v)

end Copula

end CheckerboardApproximation

end ProbabilityTheory
