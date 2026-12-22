module

public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import PaperLib.Optimization.Complementarity.QMatrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Solvable Cones, Q₀-Matrices, and Polyhedral Monotone Solution Sets

Feasible and solvable cones for linear complementarity problems `LCP(M, q)`, the class of
Q₀-matrices (`Matrix.IsQ0Matrix`) and its convex-cone characterization (Cottle, Pang, and Stone),
and the symmetric-part kernel and polyhedral solution-set structure of non-symmetric monotone
linear complementarity problems:

1. **Feasible and solvable cones (`IsLCPFeasible`, `lcpFeasibleCone`, `lcpSolvableCone`)**:
   feasibility `z ≥ 0 ∧ M *ᵥ z + q ≥ 0`, conical scaling and convexity of `lcpFeasibleCone M`,
   inclusion `lcpSolvableCone M ⊆ lcpFeasibleCone M`, and solvable generators `q ≥ 0` and
   `-(M *ᵥ z)` (`z ≥ 0`).
2. **Q₀-matrices (`Matrix.IsQ0Matrix`) and convex solvable cones**: equivalence with
   `lcpSolvableCone M = lcpFeasibleCone M`, inclusions from `IsQMatrix` and `IsPMatrix`, positive
   diagonal scaling and permutation invariances, `M.IsQ0Matrix ↔ Convex ℝ (lcpSolvableCone M)`,
   and `isQ0Matrix_zero`.
3. **Symmetric-part kernel and polyhedral monotone solution sets**: inclusion
   `Matrix.PosSemidef.isMonotoneMatrix`, kernel equivalence
   `x ⬝ᵥ (M *ᵥ x) = 0 ↔ (M + Mᵀ) *ᵥ x = 0` for monotone `M`, cross-complementarity and invariant
   differences across solutions, and the polyhedral characterization of `{z | IsLCPSolution M q z}`.
4. **Concrete `Fin 2` witnesses**: `0` separating `IsQ0Matrix` from `IsQMatrix`,
   `Matrix.of ![![0, 0], ![1, 0]]` refuting `IsQ0Matrix` via non-convexity of `lcpSolvableCone`,
   and `Matrix.of ![![1, 1], ![-1, 0]]` exhibiting a non-symmetric monotone polyhedral solution ray.

## Main declarations

- `Complementarity.IsLCPFeasible`, `Complementarity.isLCPFeasible_def`,
  `Complementarity.isLCPFeasible_iff`, `Complementarity.IsLCPFeasible.nonneg`,
  `Complementarity.IsLCPFeasible.map_nonneg`, `Complementarity.IsLCPSolution.isLCPFeasible`.
- `Complementarity.lcpFeasibleCone`, `Complementarity.lcpFeasibleCone_def`,
  `Complementarity.mem_lcpFeasibleCone_iff`, `Complementarity.zero_mem_lcpFeasibleCone`,
  `Complementarity.smul_mem_lcpFeasibleCone`, `Complementarity.convex_lcpFeasibleCone`,
  `Complementarity.lcpSolvableCone`, `Complementarity.lcpSolvableCone_def`,
  `Complementarity.mem_lcpSolvableCone_iff`,
  `Complementarity.lcpSolvableCone_subset_lcpFeasibleCone`,
  `Complementarity.zero_mem_lcpSolvableCone`, `Complementarity.smul_mem_lcpSolvableCone`,
  `Complementarity.mem_lcpSolvableCone_of_nonneg`,
  `Complementarity.neg_mulVec_mem_lcpSolvableCone`.
- `Matrix.IsQ0Matrix`, `Matrix.isQ0Matrix_def`, `Matrix.isQ0Matrix_iff`,
  `Matrix.IsQ0Matrix.exists_isLCPSolution`,
  `Matrix.isQ0Matrix_iff_lcpSolvableCone_eq_lcpFeasibleCone`, `Matrix.IsQMatrix.isQ0Matrix`,
  `Matrix.IsPMatrix.isQ0Matrix`, `Matrix.isQ0Matrix_diagonal_mul_iff`,
  `Matrix.IsQ0Matrix.diagonal_mul`, `Matrix.isQ0Matrix_mul_diagonal_iff`,
  `Matrix.IsQ0Matrix.mul_diagonal`, `Matrix.isQ0Matrix_submatrix_equiv_iff`,
  `Matrix.IsQ0Matrix.submatrix_equiv`, `Matrix.isQ0Matrix_iff_convex_lcpSolvableCone`,
  `Matrix.isQ0Matrix_zero`, `Matrix.PosSemidef.isMonotoneMatrix`.
- `Complementarity.IsMonotoneMatrix.dotProduct_mulVec_eq_zero_iff`,
  `Complementarity.IsMonotoneMatrix.dotProduct_add_eq_zero_of_isLCPSolution`,
  `Complementarity.IsMonotoneMatrix.coord_add_eq_zero_of_isLCPSolution`,
  `Complementarity.IsMonotoneMatrix.add_transpose_mulVec_sub_eq_zero_of_isLCPSolution`,
  `Complementarity.IsMonotoneMatrix.dotProduct_sub_eq_zero_of_isLCPSolution`,
  `Complementarity.IsMonotoneMatrix.isLCPSolution_iff_polyhedral`,
  `Complementarity.IsMonotoneMatrix.lcpSolutionSet_eq_polyhedron`,
  `Complementarity.IsMonotoneMatrix.convex_lcpSolutionSet`.
- `Complementarity.exists_isQ0Matrix_not_isQMatrix_fin_two`,
  `Complementarity.exists_not_isQ0Matrix_not_convex_lcpSolvableCone_fin_two`,
  `Complementarity.exists_monotone_multi_solution_polyhedral_fin_two`.

## References

* Christian Biefel, Martin Schmidt, *On the Relation Between Affinely Adjustable Robust Linear
  Complementarity and Mixed-Integer Linear Feasibility Problems*, arXiv:2208.13445 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Complementarity

/-! ### Feasible vectors, the feasible cone, and the solvable cone -/

section Cones
variable {ι : Type*} [Fintype ι]

/-- A vector `z : ι → ℝ` is **feasible** for `LCP(M, q)` if `0 ≤ z i` and `0 ≤ (M *ᵥ z + q) i` for
every `i : ι`. -/
def IsLCPFeasible (M : Matrix ι ι ℝ) (q z : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i

/-- Definitional expansion of `Complementarity.IsLCPFeasible`. -/
theorem isLCPFeasible_def (M : Matrix ι ι ℝ) (q z : ι → ℝ) :
    IsLCPFeasible M q z ↔ (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i := Iff.rfl

@[simp, grind =] theorem isLCPFeasible_iff {M : Matrix ι ι ℝ} {q z : ι → ℝ} :
    IsLCPFeasible M q z ↔ (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i := Iff.rfl

/-- Every coordinate of a feasible vector for `LCP(M, q)` is nonnegative. -/
theorem IsLCPFeasible.nonneg {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hz : IsLCPFeasible M q z) (i : ι) : 0 ≤ z i := hz.1 i

/-- Every slack coordinate `(M *ᵥ z + q) i` of a feasible vector for `LCP(M, q)` is nonnegative. -/
theorem IsLCPFeasible.map_nonneg {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hz : IsLCPFeasible M q z) (i : ι) : 0 ≤ (M *ᵥ z + q) i := hz.2 i

/-- Every complementarity solution of `LCP(M, q)` is feasible for `LCP(M, q)`. -/
theorem IsLCPSolution.isLCPFeasible {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hz : IsLCPSolution M q z) : IsLCPFeasible M q z :=
  let ⟨h1, h2, _⟩ := isLCPSolution_iff.mp hz; ⟨h1, h2⟩

/-- The **feasible cone** `FEA(M) = {q | ∃ z, IsLCPFeasible M q z}` of right-hand side vectors
`q : ι → ℝ` for which `LCP(M, q)` admits a feasible vector. -/
def lcpFeasibleCone (M : Matrix ι ι ℝ) : Set (ι → ℝ) := {q | ∃ z, IsLCPFeasible M q z}

/-- Definitional expansion of `Complementarity.lcpFeasibleCone`. -/
theorem lcpFeasibleCone_def (M : Matrix ι ι ℝ) :
    lcpFeasibleCone M = {q | ∃ z, IsLCPFeasible M q z} := rfl

@[simp, grind =] theorem mem_lcpFeasibleCone_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} :
    q ∈ lcpFeasibleCone M ↔ ∃ z, IsLCPFeasible M q z := Iff.rfl

/-- The zero vector belongs to `lcpFeasibleCone M` for every square real matrix `M`. -/
theorem zero_mem_lcpFeasibleCone (M : Matrix ι ι ℝ) : (0 : ι → ℝ) ∈ lcpFeasibleCone M :=
  ⟨0, fun _ ↦ le_rfl, fun i ↦ by simp⟩

/-- Nonnegative scalar multiplication preserves `lcpFeasibleCone M`. -/
theorem smul_mem_lcpFeasibleCone {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) {q : ι → ℝ}
    (hq : q ∈ lcpFeasibleCone M) : c • q ∈ lcpFeasibleCone M := by
  obtain ⟨z, hz1, hz2⟩ := hq
  refine ⟨c • z, fun i ↦ mul_nonneg hc (hz1 i), fun i ↦ ?_⟩
  have hlin : (M *ᵥ (c • z) + c • q) i = c * (M *ᵥ z + q) i := by
    simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  exact hlin ▸ mul_nonneg hc (hz2 i)

/-- The feasible cone `lcpFeasibleCone M` is convex for every square real matrix `M`. -/
theorem convex_lcpFeasibleCone (M : Matrix ι ι ℝ) : Convex ℝ (lcpFeasibleCone M) := by
  rintro q₁ ⟨z₁, hz₁, hw₁⟩ q₂ ⟨z₂, hz₂, hw₂⟩ a b ha hb _
  refine ⟨a • z₁ + b • z₂,
    fun i ↦ add_nonneg (mul_nonneg ha (hz₁ i)) (mul_nonneg hb (hz₂ i)), fun i ↦ ?_⟩
  have hlin : (M *ᵥ (a • z₁ + b • z₂) + (a • q₁ + b • q₂)) i =
      a * (M *ᵥ z₁ + q₁) i + b * (M *ᵥ z₂ + q₂) i := by
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact hlin ▸ add_nonneg (mul_nonneg ha (hw₁ i)) (mul_nonneg hb (hw₂ i))

/-- The **solvable cone** `K(M) = {q | ∃ z, IsLCPSolution M q z}` of right-hand side vectors
`q : ι → ℝ` for which `LCP(M, q)` admits a complementarity solution. -/
def lcpSolvableCone (M : Matrix ι ι ℝ) : Set (ι → ℝ) := {q | ∃ z, IsLCPSolution M q z}

/-- Definitional expansion of `Complementarity.lcpSolvableCone`. -/
theorem lcpSolvableCone_def (M : Matrix ι ι ℝ) :
    lcpSolvableCone M = {q | ∃ z, IsLCPSolution M q z} := rfl

@[simp, grind =] theorem mem_lcpSolvableCone_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} :
    q ∈ lcpSolvableCone M ↔ ∃ z, IsLCPSolution M q z := Iff.rfl

/-- Every solvable right-hand side vector for `M` is feasible:
`lcpSolvableCone M ⊆ lcpFeasibleCone M`. -/
theorem lcpSolvableCone_subset_lcpFeasibleCone (M : Matrix ι ι ℝ) :
    lcpSolvableCone M ⊆ lcpFeasibleCone M :=
  fun _ ⟨z, hz⟩ ↦ ⟨z, hz.isLCPFeasible⟩

/-- The zero vector belongs to `lcpSolvableCone M` for every square real matrix `M`. -/
theorem zero_mem_lcpSolvableCone (M : Matrix ι ι ℝ) : (0 : ι → ℝ) ∈ lcpSolvableCone M :=
  ⟨0, M.isLCPSolution_zero_zero⟩

/-- Nonnegative scalar multiplication preserves `lcpSolvableCone M`. -/
theorem smul_mem_lcpSolvableCone {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) {q : ι → ℝ}
    (hq : q ∈ lcpSolvableCone M) : c • q ∈ lcpSolvableCone M := by
  obtain ⟨z, hz⟩ := hq
  obtain ⟨hz_nn, hw_nn, hcomp⟩ := isLCPSolution_iff.mp hz
  refine ⟨c • z, isLCPSolution_iff.mpr ⟨fun i ↦ mul_nonneg hc (hz_nn i), fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hlin : (M *ᵥ (c • z) + c • q) i = c * (M *ᵥ z + q) i := by
      simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    exact hlin ▸ mul_nonneg hc (hw_nn i)
  · have hlin : (c • z) i * (M *ᵥ (c • z) + c • q) i = c ^ 2 * (z i * (M *ᵥ z + q) i) := by
      simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin, hcomp i, mul_zero]

/-- Every entrywise nonnegative vector `q` belongs to `lcpSolvableCone M` (solved by `0`). -/
theorem mem_lcpSolvableCone_of_nonneg {M : Matrix ι ι ℝ} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    q ∈ lcpSolvableCone M :=
  ⟨0, isLCPSolution_iff.mpr ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using hq i, fun _ ↦ by simp⟩⟩

/-- For every entrywise nonnegative vector `z`, `-(M *ᵥ z)` belongs to `lcpSolvableCone M`
(solved by `z`). -/
theorem neg_mulVec_mem_lcpSolvableCone {M : Matrix ι ι ℝ} {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    -(M *ᵥ z) ∈ lcpSolvableCone M :=
  ⟨z, isLCPSolution_iff.mpr ⟨hz, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

end Cones

end Complementarity

/-! ### Q₀-matrices, scaling symmetries, and solvable-cone convexity -/

namespace Matrix

section Q0Matrices
variable {ι κ : Type*} [Fintype ι]

/-- A square real matrix `M : Matrix ι ι ℝ` is a **Q₀-matrix** if every feasible linear
complementarity problem `LCP(M, q)` admits at least one solution. -/
def IsQ0Matrix (M : Matrix ι ι ℝ) : Prop :=
  ∀ q : ι → ℝ, (∃ z : ι → ℝ, Complementarity.IsLCPFeasible M q z) →
    ∃ z : ι → ℝ, Complementarity.IsLCPSolution M q z

/-- Definitional expansion of `Matrix.IsQ0Matrix`. -/
theorem isQ0Matrix_def (M : Matrix ι ι ℝ) :
    M.IsQ0Matrix ↔
      ∀ q : ι → ℝ, (∃ z : ι → ℝ, Complementarity.IsLCPFeasible M q z) →
        ∃ z : ι → ℝ, Complementarity.IsLCPSolution M q z := Iff.rfl

@[simp, grind =] theorem isQ0Matrix_iff {M : Matrix ι ι ℝ} :
    M.IsQ0Matrix ↔
      ∀ q : ι → ℝ, (∃ z : ι → ℝ, Complementarity.IsLCPFeasible M q z) →
        ∃ z : ι → ℝ, Complementarity.IsLCPSolution M q z := Iff.rfl

/-- Applying `Matrix.IsQ0Matrix` to a feasible vector `hz : IsLCPFeasible M q z₀` yields a
solution to `LCP(M, q)`. -/
theorem IsQ0Matrix.exists_isLCPSolution {M : Matrix ι ι ℝ} (hM : M.IsQ0Matrix) {q z₀ : ι → ℝ}
    (hz : Complementarity.IsLCPFeasible M q z₀) :
    ∃ z : ι → ℝ, Complementarity.IsLCPSolution M q z :=
  hM q ⟨z₀, hz⟩

/-- `M` is a Q₀-matrix if and only if `lcpSolvableCone M = lcpFeasibleCone M`. -/
theorem isQ0Matrix_iff_lcpSolvableCone_eq_lcpFeasibleCone {M : Matrix ι ι ℝ} :
    M.IsQ0Matrix ↔ Complementarity.lcpSolvableCone M = Complementarity.lcpFeasibleCone M := by
  refine ⟨fun h ↦ Set.Subset.antisymm (Complementarity.lcpSolvableCone_subset_lcpFeasibleCone M)
    fun q hq ↦ h q hq, fun h q hq ↦ ?_⟩
  have hmem : q ∈ Complementarity.lcpFeasibleCone M := hq
  rwa [← h] at hmem

/-- Every Q-matrix is a Q₀-matrix. -/
theorem IsQMatrix.isQ0Matrix {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) : M.IsQ0Matrix :=
  fun q _ ↦ hM.exists_isLCPSolution q

/-- Every finite real P-matrix is a Q₀-matrix. -/
theorem IsPMatrix.isQ0Matrix [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    M.IsQ0Matrix :=
  hM.isQMatrix.isQ0Matrix

private lemma isLCPFeasible_left_diag_scale_iff [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q z d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Complementarity.IsLCPFeasible (diagonal d * M) (diagonal d *ᵥ q) z ↔
      Complementarity.IsLCPFeasible M q z := by
  simp only [Complementarity.isLCPFeasible_iff, ← mulVec_mulVec, mulVec_diagonal, Pi.add_apply]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← mul_add (d i) ((M *ᵥ z) i) (q i)]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h (hd i), fun h ↦ mul_nonneg (hd i).le h⟩

private lemma isLCPFeasible_right_diag_scale_iff [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q y d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Complementarity.IsLCPFeasible (M * diagonal d) q y ↔
      Complementarity.IsLCPFeasible M q (fun i ↦ d i * y i) := by
  have hmv : (M * diagonal d) *ᵥ y = M *ᵥ fun i ↦ d i * y i := by
    rw [← mulVec_mulVec]; exact congrArg (M *ᵥ ·) (funext fun i ↦ mulVec_diagonal d y i)
  simp only [Complementarity.isLCPFeasible_iff, hmv]
  exact and_congr_left fun _ ↦ forall_congr' fun i ↦
    ⟨fun h ↦ mul_nonneg (hd i).le h, fun h ↦ nonneg_of_mul_nonneg_right h (hd i)⟩

/-- Left multiplication by a positive diagonal matrix preserves and reflects
`Matrix.IsQ0Matrix`. -/
theorem isQ0Matrix_diagonal_mul_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * M).IsQ0Matrix ↔ M.IsQ0Matrix := by
  refine ⟨fun h q ⟨z₀, hz₀⟩ ↦ ?_, fun h q ⟨z₀, hz₀⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h (diagonal d *ᵥ q) ⟨z₀, (isLCPFeasible_left_diag_scale_iff hd).mpr hz₀⟩
    exact ⟨z, (Complementarity.isLCPSolution_left_diag_scale_iff hd).mp hz⟩
  · let q' : ι → ℝ := fun i ↦ (d i)⁻¹ * q i
    have hq : diagonal d *ᵥ q' = q :=
      funext fun i ↦ by rw [mulVec_diagonal, mul_inv_cancel_left₀ (hd i).ne']
    obtain ⟨z, hz⟩ := h q' ⟨z₀, (isLCPFeasible_left_diag_scale_iff hd).mp (hq.symm ▸ hz₀)⟩
    exact ⟨z, hq ▸ (Complementarity.isLCPSolution_left_diag_scale_iff hd).mpr hz⟩

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsQ0Matrix`. -/
theorem IsQ0Matrix.diagonal_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsQ0Matrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d * M).IsQ0Matrix :=
  (isQ0Matrix_diagonal_mul_iff hd).mpr hM

/-- Right multiplication by a positive diagonal matrix preserves and reflects
`Matrix.IsQ0Matrix`. -/
theorem isQ0Matrix_mul_diagonal_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (M * diagonal d).IsQ0Matrix ↔ M.IsQ0Matrix := by
  refine ⟨fun h q ⟨z₀, hz₀⟩ ↦ ?_, fun h q ⟨y₀, hy₀⟩ ↦ ?_⟩
  · have hz₀_eq : (fun i ↦ d i * ((d i)⁻¹ * z₀ i)) = z₀ :=
      funext fun i ↦ mul_inv_cancel_left₀ (hd i).ne' (z₀ i)
    obtain ⟨y, hy⟩ := h q ⟨fun i ↦ (d i)⁻¹ * z₀ i,
      (isLCPFeasible_right_diag_scale_iff hd).mpr (hz₀_eq.symm ▸ hz₀)⟩
    exact ⟨fun i ↦ d i * y i, (Complementarity.isLCPSolution_right_diag_scale_iff hd).mp hy⟩
  · obtain ⟨z, hz⟩ := h q ⟨fun i ↦ d i * y₀ i, (isLCPFeasible_right_diag_scale_iff hd).mp hy₀⟩
    have hz_eq : (fun i ↦ d i * ((d i)⁻¹ * z i)) = z :=
      funext fun i ↦ mul_inv_cancel_left₀ (hd i).ne' (z i)
    exact ⟨fun i ↦ (d i)⁻¹ * z i,
      (Complementarity.isLCPSolution_right_diag_scale_iff hd).mpr (hz_eq.symm ▸ hz)⟩

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsQ0Matrix`. -/
theorem IsQ0Matrix.mul_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsQ0Matrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (M * diagonal d).IsQ0Matrix :=
  (isQ0Matrix_mul_diagonal_iff hd).mpr hM

private lemma isLCPFeasible_submatrix_equiv_iff [Fintype κ] (e : κ ≃ ι) {M : Matrix ι ι ℝ}
    {q z : ι → ℝ} :
    Complementarity.IsLCPSolution M q z ↔
      Complementarity.IsLCPSolution (M.submatrix e e) (q ∘ e) (z ∘ e) := by
  have hmv : ∀ j : κ, ((M.submatrix e e) *ᵥ (z ∘ e)) j = (M *ᵥ z) (e j) := fun j ↦ by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Complementarity.isLCPSolution_iff, Pi.add_apply, Function.comp_apply, hmv]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ h1 (e j), fun j ↦ h2 (e j), fun j ↦ h3 (e j)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by simpa using h1 (e.symm i),
      fun i ↦ by simpa using h2 (e.symm i), fun i ↦ by simpa using h3 (e.symm i)⟩⟩

private lemma isLCPFeasible_submatrix_equiv_iff' [Fintype κ] (e : κ ≃ ι) {M : Matrix ι ι ℝ}
    {q z : ι → ℝ} :
    Complementarity.IsLCPFeasible M q z ↔
      Complementarity.IsLCPFeasible (M.submatrix e e) (q ∘ e) (z ∘ e) := by
  have hmv : ∀ j : κ, ((M.submatrix e e) *ᵥ (z ∘ e)) j = (M *ᵥ z) (e j) := fun j ↦ by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Complementarity.isLCPFeasible_iff, Pi.add_apply, Function.comp_apply, hmv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 (e j), fun j ↦ h2 (e j)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 (e.symm i), fun i ↦ by simpa using h2 (e.symm i)⟩⟩

/-- Simultaneous row and column permutation preserves and reflects `Matrix.IsQ0Matrix`. -/
@[grind =]
theorem isQ0Matrix_submatrix_equiv_iff [Fintype κ] {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsQ0Matrix ↔ M.IsQ0Matrix := by
  refine ⟨fun h q ⟨z₀, hz₀⟩ ↦ ?_, fun h q' ⟨y₀, hy₀⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (q ∘ e) ⟨z₀ ∘ e, (isLCPFeasible_submatrix_equiv_iff' e).mp hz₀⟩
    have hy_eq : (y ∘ e.symm) ∘ e = y := funext fun _ ↦ by simp
    exact ⟨y ∘ e.symm, (isLCPFeasible_submatrix_equiv_iff e).mpr (hy_eq.symm ▸ hy)⟩
  · have hq_eq : (q' ∘ e.symm) ∘ e = q' := funext fun _ ↦ by simp
    have hy₀_eq : (y₀ ∘ e.symm) ∘ e = y₀ := funext fun _ ↦ by simp
    obtain ⟨z, hz⟩ := h (q' ∘ e.symm) ⟨y₀ ∘ e.symm,
      (isLCPFeasible_submatrix_equiv_iff' e).mpr (hq_eq.symm ▸ hy₀_eq.symm ▸ hy₀)⟩
    exact ⟨z ∘ e, hq_eq ▸ (isLCPFeasible_submatrix_equiv_iff e).mp hz⟩

/-- Simultaneous row and column permutation preserves `Matrix.IsQ0Matrix`. -/
theorem IsQ0Matrix.submatrix_equiv [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsQ0Matrix)
    (e : κ ≃ ι) : (M.submatrix e e).IsQ0Matrix :=
  (isQ0Matrix_submatrix_equiv_iff e).mpr hM

/-- **Cottle–Pang–Stone solvable-cone convexity characterization**: a square real matrix `M` is a
Q₀-matrix if and only if its solvable cone `Complementarity.lcpSolvableCone M` is convex. -/
theorem isQ0Matrix_iff_convex_lcpSolvableCone {M : Matrix ι ι ℝ} :
    M.IsQ0Matrix ↔ Convex ℝ (Complementarity.lcpSolvableCone M) := by
  constructor
  · intro hM
    rw [isQ0Matrix_iff_lcpSolvableCone_eq_lcpFeasibleCone.mp hM]
    exact Complementarity.convex_lcpFeasibleCone M
  · intro hconv q ⟨z, hz⟩
    let w : ι → ℝ := M *ᵥ z + q
    have h2w : (2 : ℝ) • w ∈ Complementarity.lcpSolvableCone M :=
      Complementarity.mem_lcpSolvableCone_of_nonneg fun i ↦ mul_nonneg zero_le_two (hz.map_nonneg i)
    have h2z : -(M *ᵥ ((2 : ℝ) • z)) ∈ Complementarity.lcpSolvableCone M :=
      Complementarity.neg_mulVec_mem_lcpSolvableCone fun i ↦ mul_nonneg zero_le_two (hz.nonneg i)
    have hmid := hconv h2w h2z (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hq_eq : (1 / 2 : ℝ) • ((2 : ℝ) • w) + (1 / 2 : ℝ) • -(M *ᵥ ((2 : ℝ) • z)) = q := by
      ext i
      simp only [w, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    exact hq_eq ▸ hmid

/-- The zero matrix `(0 : Matrix ι ι ℝ)` is a Q₀-matrix on every finite index type `ι`. -/
theorem isQ0Matrix_zero : (0 : Matrix ι ι ℝ).IsQ0Matrix := by
  rintro q ⟨_, -, hq⟩
  exact Complementarity.mem_lcpSolvableCone_of_nonneg fun i ↦ by simpa using hq i

/-- Every real symmetric positive semidefinite matrix is monotone. -/
theorem PosSemidef.isMonotoneMatrix {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Complementarity.IsMonotoneMatrix M :=
  Complementarity.isMonotoneMatrix_iff.mpr fun x ↦ by simpa using hM.dotProduct_mulVec_nonneg x

end Q0Matrices

end Matrix

/-! ### Symmetric-part kernel and polyhedral solution sets of monotone LCPs -/

namespace Complementarity

section MonotonePolyhedral
variable {ι : Type*} [Fintype ι]

private lemma dotProduct_add_transpose_mulVec_self (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  have htr : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
  rw [add_mulVec, dotProduct_add, htr, two_mul]

private lemma dotProduct_mulVec_eq_of_add_transpose_mulVec_sub_eq_zero {M : Matrix ι ι ℝ}
    {u v : ι → ℝ} (h : (M + Mᵀ) *ᵥ (u - v) = 0) :
    u ⬝ᵥ (M *ᵥ u) = v ⬝ᵥ (M *ᵥ v) := by
  let S : Matrix ι ι ℝ := M + Mᵀ
  have hsym : Sᵀ = S := by ext i j; simp [S, add_comm]
  have hcross : v ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ v) := by
    calc
      v ⬝ᵥ (S *ᵥ u) = (Sᵀ *ᵥ v) ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = u ⬝ᵥ (S *ᵥ v) := by rw [hsym, dotProduct_comm]
  have hzero : (u + v) ⬝ᵥ (S *ᵥ (u - v)) = 0 := by rw [h, dotProduct_zero]
  rw [mulVec_sub, dotProduct_sub, add_dotProduct, add_dotProduct, hcross,
    dotProduct_add_transpose_mulVec_self, dotProduct_add_transpose_mulVec_self] at hzero
  linarith

/-- For a monotone matrix `M : Matrix ι ι ℝ`, the quadratic form `x ⬝ᵥ (M *ᵥ x)` vanishes if and
only if `x` lies in the kernel of the symmetric part `M + Mᵀ`. -/
theorem IsMonotoneMatrix.dotProduct_mulVec_eq_zero_iff {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {x : ι → ℝ} :
    x ⬝ᵥ (M *ᵥ x) = 0 ↔ (M + Mᵀ) *ᵥ x = 0 := by
  have hsym : (M + Mᵀ).IsHermitian := by ext i j; simp [add_comm]
  have hpsd : (M + Mᵀ).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ by
      simpa using isMonotoneMatrix_iff.mp (hM.add hM.transpose) v
  have hzero_iff : x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 0 ↔ (M + Mᵀ) *ᵥ x = 0 := by
    simpa using hpsd.dotProduct_mulVec_zero_iff (x := x)
  rw [dotProduct_add_transpose_mulVec_self, mul_eq_zero] at hzero_iff
  exact (or_iff_right two_ne_zero).symm.trans hzero_iff

/-- **Cottle–Pang–Stone cross-complementarity**: for any monotone matrix `M` and any two solutions
`y, z` of `LCP(M, q)`, both cross inner products vanish: `y ⬝ᵥ (M *ᵥ z + q) = 0` and
`z ⬝ᵥ (M *ᵥ y + q) = 0`. -/
theorem IsMonotoneMatrix.dotProduct_add_eq_zero_of_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q y z : ι → ℝ}
    (hy : IsLCPSolution M q y) (hz : IsLCPSolution M q z) :
    y ⬝ᵥ (M *ᵥ z + q) = 0 ∧ z ⬝ᵥ (M *ᵥ y + q) = 0 := by
  obtain ⟨hy_nn, hMy_nn, hy_dot⟩ := isLCPSolution_iff_dotProduct_eq_zero.mp hy
  obtain ⟨hz_nn, hMz_nn, hz_dot⟩ := isLCPSolution_iff_dotProduct_eq_zero.mp hz
  have hyz_nn : 0 ≤ y ⬝ᵥ (M *ᵥ z + q) := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy_nn i) (hMz_nn i)
  have hzy_nn : 0 ≤ z ⬝ᵥ (M *ᵥ y + q) := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz_nn i) (hMy_nn i)
  have hmon := hM.dotProduct_sub_mulVec_sub_nonneg q y z
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hy_dot, hz_dot] at hmon
  exact ⟨by linarith, by linarith⟩

/-- Coordinate cross-complementarity for monotone LCP solutions: if `y` and `z` solve `LCP(M, q)`
for monotone `M` and `0 < y i`, then `(M *ᵥ z + q) i = 0`. -/
theorem IsMonotoneMatrix.coord_add_eq_zero_of_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q y z : ι → ℝ}
    (hy : IsLCPSolution M q y) (hz : IsLCPSolution M q z) {i : ι} (hyi : 0 < y i) :
    (M *ᵥ z + q) i = 0 := by
  have hy_nn := (isLCPSolution_iff.mp hy).1
  have hMz_nn := (isLCPSolution_iff.mp hz).2.1
  have hsum := (hM.dotProduct_add_eq_zero_of_isLCPSolution hy hz).1
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hy_nn j) (hMz_nn j)).mp hsum i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hterm).resolve_left hyi.ne'

/-- For any monotone matrix `M`, the difference `y - z` of any two solutions of `LCP(M, q)` lies
in the kernel of the symmetric part `M + Mᵀ`. -/
theorem IsMonotoneMatrix.add_transpose_mulVec_sub_eq_zero_of_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q y z : ι → ℝ}
    (hy : IsLCPSolution M q y) (hz : IsLCPSolution M q z) :
    (M + Mᵀ) *ᵥ (y - z) = 0 := by
  rw [← hM.dotProduct_mulVec_eq_zero_iff]
  have hsub : M *ᵥ (y - z) = (M *ᵥ y + q) - (M *ᵥ z + q) := by
    rw [add_sub_add_right_eq_sub, mulVec_sub]
  obtain ⟨hcross1, hcross2⟩ := hM.dotProduct_add_eq_zero_of_isLCPSolution hy hz
  have hy_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hy).2.2
  have hz_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hz).2.2
  rw [hsub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hy_dot, hz_dot, hcross1, hcross2]; ring

/-- For any monotone matrix `M` and any two solutions `y, z` of `LCP(M, q)`, the linear inner
product with `q` is invariant: `q ⬝ᵥ (y - z) = 0`. -/
theorem IsMonotoneMatrix.dotProduct_sub_eq_zero_of_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q y z : ι → ℝ}
    (hy : IsLCPSolution M q y) (hz : IsLCPSolution M q z) :
    q ⬝ᵥ (y - z) = 0 := by
  have hquad := dotProduct_mulVec_eq_of_add_transpose_mulVec_sub_eq_zero
    (hM.add_transpose_mulVec_sub_eq_zero_of_isLCPSolution hy hz)
  have hy_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hy).2.2
  have hz_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hz).2.2
  rw [dotProduct_add, dotProduct_comm y q] at hy_dot
  rw [dotProduct_add, dotProduct_comm z q] at hz_dot
  rw [dotProduct_sub]; linarith

/-- **Cottle–Pang–Stone polyhedral solution characterization**: given a monotone matrix `M` and
any particular solution `zBar` of `LCP(M, q)`, a vector `z` solves `LCP(M, q)` if and only if
`z ≥ 0`, `M *ᵥ z + q ≥ 0`, `q ⬝ᵥ (z - zBar) = 0`, and `(M + Mᵀ) *ᵥ (z - zBar) = 0`. -/
theorem IsMonotoneMatrix.isLCPSolution_iff_polyhedral {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q zBar z : ι → ℝ} (hzBar : IsLCPSolution M q zBar) :
    IsLCPSolution M q z ↔
      (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
        q ⬝ᵥ (z - zBar) = 0 ∧ (M + Mᵀ) *ᵥ (z - zBar) = 0 := by
  constructor
  · intro hz
    obtain ⟨hz_nn, hMz_nn, -⟩ := isLCPSolution_iff.mp hz
    exact ⟨hz_nn, hMz_nn, hM.dotProduct_sub_eq_zero_of_isLCPSolution hz hzBar,
      hM.add_transpose_mulVec_sub_eq_zero_of_isLCPSolution hz hzBar⟩
  · rintro ⟨hz_nn, hMz_nn, hq_sub, hsym_sub⟩
    refine isLCPSolution_iff_dotProduct_eq_zero.mpr ⟨hz_nn, hMz_nn, ?_⟩
    have hquad := dotProduct_mulVec_eq_of_add_transpose_mulVec_sub_eq_zero hsym_sub
    have hzBar_dot := (isLCPSolution_iff_dotProduct_eq_zero.mp hzBar).2.2
    rw [dotProduct_add, dotProduct_comm zBar q] at hzBar_dot
    rw [dotProduct_sub] at hq_sub
    rw [dotProduct_add, dotProduct_comm z q]; linarith

/-- Set-level polyhedral representation of `{z | IsLCPSolution M q z}` for a monotone matrix `M`
given a reference solution `zBar`. -/
theorem IsMonotoneMatrix.lcpSolutionSet_eq_polyhedron {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) {q zBar : ι → ℝ} (hzBar : IsLCPSolution M q zBar) :
    {z : ι → ℝ | IsLCPSolution M q z} =
      {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
        q ⬝ᵥ (z - zBar) = 0 ∧ (M + Mᵀ) *ᵥ (z - zBar) = 0} :=
  Set.ext fun _ ↦ hM.isLCPSolution_iff_polyhedral hzBar

/-- For any monotone matrix `M` and right-hand side `q`, the solution set
`{z | IsLCPSolution M q z}` is convex. -/
theorem IsMonotoneMatrix.convex_lcpSolutionSet {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) (q : ι → ℝ) :
    Convex ℝ {z : ι → ℝ | IsLCPSolution M q z} := by
  intro y hy z hz a b ha hb hab
  change IsLCPSolution M q (a • y + b • z)
  rw [hM.isLCPSolution_iff_polyhedral hy]
  obtain ⟨hy_nn, hMy_nn, -⟩ := isLCPSolution_iff.mp hy
  obtain ⟨hz_nn, hMz_nn, -⟩ := isLCPSolution_iff.mp hz
  have hdiff : a • y + b • z - y = b • (z - y) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y i * hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy_nn i)) (mul_nonneg hb (hz_nn i)),
    fun i ↦ ?_, ?_, ?_⟩
  · have hlin : (M *ᵥ (a • y + b • z) + q) i = a * (M *ᵥ y + q) i + b * (M *ᵥ z + q) i := by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -q i * hab
    exact hlin ▸ add_nonneg (mul_nonneg ha (hMy_nn i)) (mul_nonneg hb (hMz_nn i))
  · rw [hdiff, dotProduct_smul, smul_eq_mul,
      hM.dotProduct_sub_eq_zero_of_isLCPSolution hz hy, mul_zero]
  · rw [hdiff, mulVec_smul,
      hM.add_transpose_mulVec_sub_eq_zero_of_isLCPSolution hz hy, smul_zero]

end MonotonePolyhedral

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Separation witness on `Fin 2`: `(0 : Matrix (Fin 2) (Fin 2) ℝ)` is a Q₀-matrix yet is not a
Q-matrix. -/
theorem exists_isQ0Matrix_not_isQMatrix_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsQ0Matrix ∧ ¬ M.IsQMatrix :=
  ⟨0, Matrix.isQ0Matrix_zero, Matrix.not_isQMatrix_zero⟩

/-- Sharpness and non-convexity witness on `Fin 2`: for `M = Matrix.of ![![0, 0], ![1, 0]]`, both
`q₁ = ![2, 1]` and `q₂ = ![0, -1]` belong to `lcpSolvableCone M`, while their convex combination
`(1 / 4 : ℝ) • q₁ + (3 / 4 : ℝ) • q₂ = ![1 / 2, -1 / 2]` belongs to `lcpFeasibleCone M` yet not
to `lcpSolvableCone M`; hence `lcpSolvableCone M` is not convex and `M` is not a Q₀-matrix. -/
theorem exists_not_isQ0Matrix_not_convex_lcpSolvableCone_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q₁ q₂ q : Fin 2 → ℝ),
      ¬ M.IsQ0Matrix ∧ ¬ Convex ℝ (lcpSolvableCone M) ∧
        q₁ ∈ lcpSolvableCone M ∧ q₂ ∈ lcpSolvableCone M ∧
        q = (1 / 4 : ℝ) • q₁ + (3 / 4 : ℝ) • q₂ ∧
        q ∈ lcpFeasibleCone M ∧ q ∉ lcpSolvableCone M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
  let q₁ : Fin 2 → ℝ := ![(2 : ℝ), 1]
  let q₂ : Fin 2 → ℝ := ![(0 : ℝ), -1]
  let q : Fin 2 → ℝ := ![(1 / 2 : ℝ), -1 / 2]
  have hq₁ : q₁ ∈ lcpSolvableCone M :=
    mem_lcpSolvableCone_of_nonneg fun i ↦ by fin_cases i <;> norm_num [q₁]
  have hq₂ : q₂ ∈ lcpSolvableCone M :=
    ⟨![(1 : ℝ), 0], isLCPSolution_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num,
       fun i ↦ by fin_cases i <;> norm_num [M, q₂, mulVec, dotProduct, Fin.sum_univ_two],
       fun i ↦ by fin_cases i <;> norm_num [M, q₂, mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
  have hcomb : q = (1 / 4 : ℝ) • q₁ + (3 / 4 : ℝ) • q₂ := by
    ext i; fin_cases i <;> norm_num [q, q₁, q₂]
  have hfeas : q ∈ lcpFeasibleCone M :=
    ⟨![(1 : ℝ), 0], fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [M, q, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hnot_solv : q ∉ lcpSolvableCone M := by
    rintro ⟨z, hz⟩
    obtain ⟨-, hw_nn, hcomp⟩ := isLCPSolution_iff.mp hz
    have hc0 := hcomp 0; have hw1 := hw_nn 1
    simp only [M, q, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, Pi.add_apply] at hc0 hw1
    linarith
  have hnot_conv : ¬ Convex ℝ (lcpSolvableCone M) := fun hconv ↦
    hnot_solv (hcomb ▸ hconv hq₁ hq₂ (by norm_num) (by norm_num) (by norm_num))
  exact ⟨M, q₁, q₂, q, fun hQ0 ↦ hnot_solv (hQ0 q hfeas), hnot_conv, hq₁, hq₂, hcomb, hfeas,
    hnot_solv⟩

/-- Concrete `Fin 2` non-symmetric monotone LCP witness with an infinite polyhedral solution ray:
for `M = Matrix.of ![![1, 1], ![-1, 0]]` and `q = ![-1, 0]`, `M` is monotone and non-symmetric,
`zBar = ![0, 1]` and `z₁ = ![0, 2]` are distinct solutions, and
`{z | IsLCPSolution M q z} = {z | z 0 = 0 ∧ 1 ≤ z 1}`. -/
theorem exists_monotone_multi_solution_polyhedral_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q zBar z₁ : Fin 2 → ℝ),
      IsMonotoneMatrix M ∧ ¬ M.IsSymm ∧
        IsLCPSolution M q zBar ∧ IsLCPSolution M q z₁ ∧ zBar ≠ z₁ ∧
        {z : Fin 2 → ℝ | IsLCPSolution M q z} = {z : Fin 2 → ℝ | z 0 = 0 ∧ 1 ≤ z 1} := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-1, 0]]
  let q : Fin 2 → ℝ := ![(-1 : ℝ), 0]
  let zBar : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let z₁ : Fin 2 → ℝ := ![(0 : ℝ), 2]
  have hM : IsMonotoneMatrix M := isMonotoneMatrix_iff.mpr fun x ↦ by
    have hquad : x ⬝ᵥ (M *ᵥ x) = x 0 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, M, of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one]; ring
    exact hquad ▸ sq_nonneg (x 0)
  have hnot_symm : ¬ M.IsSymm := fun hsym ↦ by
    have h01 := congrFun (congrFun hsym 0) 1
    simp only [transpose_apply, M, of_apply, cons_val_one, cons_val_fin_one, cons_val_zero] at h01
    norm_num at h01
  have hzBar : IsLCPSolution M q zBar := isLCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [zBar],
     fun i ↦ by fin_cases i <;> norm_num [M, q, zBar, mulVec, dotProduct, Fin.sum_univ_two],
     fun i ↦ by fin_cases i <;> norm_num [M, q, zBar, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hz₁ : IsLCPSolution M q z₁ := isLCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [z₁],
     fun i ↦ by fin_cases i <;> norm_num [M, q, z₁, mulVec, dotProduct, Fin.sum_univ_two],
     fun i ↦ by fin_cases i <;> norm_num [M, q, z₁, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hne : zBar ≠ z₁ := fun h ↦ by have h1 := congrFun h 1; norm_num [zBar, z₁] at h1
  have hpoly : {z : Fin 2 → ℝ | IsLCPSolution M q z} = {z : Fin 2 → ℝ | z 0 = 0 ∧ 1 ≤ z 1} := by
    rw [hM.lcpSolutionSet_eq_polyhedron hzBar]
    ext z; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨hz_nn, hMz_nn, -, -⟩
      have hz0 := hz_nn 0; have hw0 := hMz_nn 0; have hw1 := hMz_nn 1
      simp only [M, q, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, cons_val_fin_one, Pi.add_apply] at hw0 hw1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨fun i ↦ by fin_cases i <;> [exact hz0.ge; exact zero_le_one.trans hz1],
        fun i ↦ ?_, ?_, ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, M, q, mulVec, dotProduct, Fin.sum_univ_two,
            of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply, hz0]
          linarith
        · simp [M, q, dotProduct, Fin.sum_univ_two, hz0]
      · simp [q, zBar, dotProduct, Fin.sum_univ_two, hz0]
      · ext i; fin_cases i <;> simp [M, zBar, mulVec, dotProduct, Fin.sum_univ_two, hz0]
  exact ⟨M, q, zBar, z₁, hM, hnot_symm, hzBar, hz₁, hne, hpoly⟩

end Witnesses

end Complementarity
