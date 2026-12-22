module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse Incomplete Cholesky Factorizations and Manteuffel's Shift Theorem

This module develops the mathematical theory of sparse incomplete Cholesky (`IC`) factorizations
for real matrices indexed by an arbitrary finite linearly ordered type `I` inside
`namespace Matrix`, verified under standard Lean axioms:

1. **Lower-triangular sparsity patterns**: `Matrix.IsLowerSparsityPattern` characterizing patterns
   `Set.diagonal I ⊆ S ⊆ lowerTriangularSparsity I`, and the zero-fill sparsity pattern
   `Matrix.icZeroSparsity` (`IC(0)`) together with diagonal-perturbation invariance.
2. **Declarative incomplete Cholesky factorizations**: `Matrix.IsIncompleteCholesky`, establishing
   strict positivity of determinants, invertibility, positive-definiteness of the reconstructed
   preconditioner `L * Lᵀ`, exact recovery `L * Lᵀ = A` and `A.PosDef` on the full
   lower-triangular pattern when `A` is symmetric, and columnwise uniqueness
   (`Matrix.IsIncompleteCholesky.unique`).
3. **Constructive columnwise incomplete Cholesky recursion and breakdown-freedom**:
   `Matrix.icUnscaled`, `Matrix.icFactor`, `Matrix.IsICBreakdownFree`, and partial diagonal updates
   `Matrix.icDiagPartial`, proving the exact equivalence between existence of an incomplete
   Cholesky factor on `S` and strict positivity of all unscaled diagonal pivots.
4. **Manteuffel's shifted incomplete Cholesky theorem** (Manteuffel 1980):
   `Matrix.exists_shift_isIncompleteCholesky`, proving that for every real matrix `A`, lower
   sparsity pattern `S`, and pivot floor `τ > 0`, there exists `α₀ ≥ 0` such that every diagonal
   shift `A + α • 1` with `α ≥ α₀` satisfies `(A + α • 1).icUnscaled S j j ≥ τ` for all `j` and
   admits an incomplete Cholesky factorization on `S`.
5. **Dimension-3 and dimension-4 positive-definite witnesses**: a `3 × 3` symmetric positive
   definite integer matrix whose `IC(0)` factorization succeeds with nonzero dropped fill-in defect
   `L * Lᵀ ≠ A`, and a `4 × 4` symmetric positive-definite integer matrix whose unshifted `IC(0)`
   recursion breaks down with negative pivot `-8` at the final column while shifted `IC(0)`
   succeeds.

## Main declarations

- **Lower sparsity patterns & `IC(0)`**: `Matrix.IsLowerSparsityPattern`,
  `Matrix.isLowerSparsityPattern_diagonal`,
  `Matrix.isLowerSparsityPattern_lowerTriangularSparsity`, `Matrix.icZeroSparsity`,
  `Matrix.isLowerSparsityPattern_icZeroSparsity`, `Matrix.icZeroSparsity_add_diagonal`,
  `Matrix.icZeroSparsity_add_smul_one`.
- **Declarative `IC` predicate & uniqueness**: `Matrix.IsIncompleteCholesky`,
  `Matrix.IsIncompleteCholesky.det_pos`, `Matrix.IsIncompleteCholesky.isUnit`,
  `Matrix.IsIncompleteCholesky.posDef_mul_transpose`,
  `Matrix.IsIncompleteCholesky.mul_transpose_eq_of_lowerTriangularSparsity`,
  `Matrix.IsIncompleteCholesky.posDef_of_lowerTriangularSparsity`,
  `Matrix.IsIncompleteCholesky.unique`.
- **Constructive `IC` factor, breakdown-freedom & partial pivots**: `Matrix.icUnscaled`,
  `Matrix.icFactor`, `Matrix.IsICBreakdownFree`,
  `Matrix.IsICBreakdownFree.isIncompleteCholesky_icFactor`,
  `Matrix.IsIncompleteCholesky.eq_icFactor_and_isICBreakdownFree`,
  `Matrix.exists_isIncompleteCholesky_iff`, `Matrix.icDiagPartial`,
  `Matrix.icDiagPartial_antitone`, `Matrix.icUnscaled_diag_le_icDiagPartial`,
  `Matrix.icDiagPartial_univ_eq_icUnscaled`.
- **Manteuffel shift theorem**: `Matrix.exists_shift_isIncompleteCholesky`.
- **Sharpness & breakdown witnesses**: `Matrix.icFillDefectMatrixFinThree`,
  `Matrix.exists_posDef_icZero_fill_defect_fin_three`, `Matrix.icBreakdownPosDefMatrixFinFour`,
  `Matrix.exists_posDef_not_isICBreakdownFree_icZero_fin_four`.

## References

* Jennifer Scott, Miroslav Tůma, *Developing robust incomplete Cholesky factorizations in half
  precision arithmetic*, arXiv:2403.13123 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Lower-triangular sparsity patterns and zero-fill `IC(0)` sparsity -/

section SparsityPatterns
variable {I R : Type*}

/-- A sparsity pattern `S ⊆ I × I` is a *lower-triangular sparsity pattern* if it contains the
main diagonal `Set.diagonal I` and is contained in `lowerTriangularSparsity I`. -/
def IsLowerSparsityPattern [Preorder I] (S : Set (I × I)) : Prop :=
  Set.diagonal I ⊆ S ∧ S ⊆ lowerTriangularSparsity I

/-- Definitional characterization of `Matrix.IsLowerSparsityPattern`. -/
theorem isLowerSparsityPattern_def [Preorder I] (S : Set (I × I)) :
    IsLowerSparsityPattern S ↔ Set.diagonal I ⊆ S ∧ S ⊆ lowerTriangularSparsity I := by
  rfl

/-- Simplification characterization of `Matrix.IsLowerSparsityPattern`. -/
@[grind =] theorem isLowerSparsityPattern_iff [Preorder I] {S : Set (I × I)} :
    IsLowerSparsityPattern S ↔ Set.diagonal I ⊆ S ∧ S ⊆ lowerTriangularSparsity I := by
  rfl

/-- Every lower-triangular sparsity pattern contains all diagonal pairs `(i, i)`. -/
theorem IsLowerSparsityPattern.diag_mem [Preorder I] {S : Set (I × I)}
    (hS : IsLowerSparsityPattern S) (i : I) : (i, i) ∈ S :=
  hS.1 rfl

/-- Every pair `(i, j)` in a lower-triangular sparsity pattern satisfies `j ≤ i`. -/
theorem IsLowerSparsityPattern.le_of_mem [Preorder I] {S : Set (I × I)}
    (hS : IsLowerSparsityPattern S) {i j : I} (hij : (i, j) ∈ S) : j ≤ i :=
  hS.2 hij

/-- The diagonal pattern `Set.diagonal I` is a lower-triangular sparsity pattern. -/
@[simp] theorem isLowerSparsityPattern_diagonal (I : Type*) [Preorder I] :
    IsLowerSparsityPattern (Set.diagonal I) :=
  ⟨Set.Subset.rfl, fun _ h ↦ le_of_eq h.symm⟩

/-- The full lower-triangular pattern `lowerTriangularSparsity I` is a lower-triangular sparsity
pattern. -/
@[simp] theorem isLowerSparsityPattern_lowerTriangularSparsity (I : Type*) [Preorder I] :
    IsLowerSparsityPattern (lowerTriangularSparsity I) :=
  ⟨fun _ h ↦ le_of_eq h.symm, Set.Subset.rfl⟩

/-- The zero-fill lower-triangular sparsity pattern `IC(0)` of a matrix `A`: the union of the main
diagonal with all lower-triangular nonzero positions of `A`. -/
def icZeroSparsity [Zero R] [Preorder I] (A : Matrix I I R) : Set (I × I) :=
  Set.diagonal I ∪ (A.sparsityPattern ∩ lowerTriangularSparsity I)

/-- Definitional unfolding of `Matrix.icZeroSparsity`. -/
theorem icZeroSparsity_def [Zero R] [Preorder I] (A : Matrix I I R) :
    A.icZeroSparsity = Set.diagonal I ∪ (A.sparsityPattern ∩ lowerTriangularSparsity I) := by
  rfl

/-- Membership characterization for `Matrix.icZeroSparsity`. -/
@[simp, grind =] theorem mem_icZeroSparsity_iff [Zero R] [Preorder I] {A : Matrix I I R}
    {p : I × I} :
    p ∈ A.icZeroSparsity ↔ p.1 = p.2 ∨ (A p.1 p.2 ≠ 0 ∧ p.2 ≤ p.1) := by
  rfl

/-- For every matrix `A`, `A.icZeroSparsity` is a lower-triangular sparsity pattern. -/
@[simp] theorem isLowerSparsityPattern_icZeroSparsity [Zero R] [Preorder I] (A : Matrix I I R) :
    IsLowerSparsityPattern A.icZeroSparsity :=
  ⟨Set.subset_union_left,
   Set.union_subset (fun _ h ↦ le_of_eq h.symm) Set.inter_subset_right⟩

/-- Adding any diagonal matrix leaves `icZeroSparsity` unchanged because diagonal positions already
belong to `Set.diagonal I` and off-diagonal entries are preserved. -/
@[simp] theorem icZeroSparsity_add_diagonal [AddZeroClass R] [Preorder I] [DecidableEq I]
    (A : Matrix I I R) (d : I → R) :
    (A + diagonal d).icZeroSparsity = A.icZeroSparsity := by
  ext ⟨i, j⟩
  by_cases hij : i = j <;> simp [hij]

/-- Adding a scalar multiple of the identity matrix leaves `icZeroSparsity` unchanged. -/
@[simp] theorem icZeroSparsity_add_smul_one {S₀ : Type*} [One R] [AddZeroClass R]
    [SMulZeroClass S₀ R] [Preorder I] [DecidableEq I] (A : Matrix I I R) (α : S₀) :
    (A + α • (1 : Matrix I I R)).icZeroSparsity = A.icZeroSparsity := by
  ext ⟨i, j⟩
  by_cases hij : i = j <;> simp [hij, add_zero]

end SparsityPatterns

/-! ### 2. Declarative incomplete Cholesky predicate, positivity, and uniqueness -/

section DeclarativeIC
variable {I : Type*} [Fintype I] [LinearOrder I]

private lemma mul_transpose_apply_of_isLowerTriangular {L : Matrix I I ℝ}
    (hL : L.IsLowerTriangular) {i j : I} (_hji : j ≤ i) :
    (L * Lᵀ) i j = L i j * L j j + ∑ k ∈ Finset.univ.filter (· < j), L i k * L j k := by
  rw [Matrix.mul_apply]
  have hsum : (∑ k : I, L i k * Lᵀ k j) = ∑ k ∈ Finset.univ.filter (· ≤ j), L i k * L j k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hjk : j < k := not_le.mp (by simpa [Finset.mem_filter] using hk)
    simp [hL hjk]
  have hinsert : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext k
    simp [Finset.mem_filter, le_iff_eq_or_lt, eq_comm]
  rw [hsum, hinsert, Finset.sum_insert (by simp [Finset.mem_filter])]

/-- A real matrix `L` is an *incomplete Cholesky factor* of `A` on a sparsity pattern `S ⊆ I × I`
if `L` is lower triangular with strictly positive diagonal entries, `L` is supported inside `S`,
and `L * Lᵀ` matches `A` at every entry in `S`. -/
def IsIncompleteCholesky (A L : Matrix I I ℝ) (S : Set (I × I)) : Prop :=
  L.IsLowerTriangular ∧ (∀ i : I, 0 < L i i) ∧ L.sparsityPattern ⊆ S ∧
    ∀ p ∈ S, (L * Lᵀ) p.1 p.2 = A p.1 p.2

/-- Definitional unfolding of `Matrix.IsIncompleteCholesky`. -/
theorem isIncompleteCholesky_def (A L : Matrix I I ℝ) (S : Set (I × I)) :
    A.IsIncompleteCholesky L S ↔
      L.IsLowerTriangular ∧ (∀ i : I, 0 < L i i) ∧ L.sparsityPattern ⊆ S ∧
        ∀ p ∈ S, (L * Lᵀ) p.1 p.2 = A p.1 p.2 := by
  rfl

/-- Simplification characterization of `Matrix.IsIncompleteCholesky`. -/
@[simp, grind =] theorem isIncompleteCholesky_iff {A L : Matrix I I ℝ} {S : Set (I × I)} :
    A.IsIncompleteCholesky L S ↔
      L.IsLowerTriangular ∧ (∀ i : I, 0 < L i i) ∧ L.sparsityPattern ⊆ S ∧
        ∀ p ∈ S, (L * Lᵀ) p.1 p.2 = A p.1 p.2 := by
  rfl

/-- Lower triangularity of an incomplete Cholesky factor. -/
theorem IsIncompleteCholesky.isLowerTriangular {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) : L.IsLowerTriangular :=
  h.1

/-- Strict diagonal positivity of an incomplete Cholesky factor. -/
theorem IsIncompleteCholesky.diag_pos {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) (i : I) : 0 < L i i :=
  h.2.1 i

/-- Support inclusion `L.sparsityPattern ⊆ S` of an incomplete Cholesky factor. -/
theorem IsIncompleteCholesky.sparsityPattern_subset {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) : L.sparsityPattern ⊆ S :=
  h.2.2.1

/-- Entrywise exactness `(L * Lᵀ) i j = A i j` on the sparsity pattern `S`. -/
theorem IsIncompleteCholesky.mul_transpose_eq_of_mem {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) {i j : I} (hij : (i, j) ∈ S) :
    (L * Lᵀ) i j = A i j :=
  h.2.2.2 (i, j) hij

/-- Vanishing of an incomplete Cholesky factor outside the sparsity pattern `S`. -/
theorem IsIncompleteCholesky.apply_eq_zero_of_not_mem {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) {i j : I} (hij : (i, j) ∉ S) :
    L i j = 0 :=
  by_contra fun hne ↦ hij (h.sparsityPattern_subset hne)

/-- Every incomplete Cholesky factor has strictly positive determinant. -/
theorem IsIncompleteCholesky.det_pos {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) : 0 < L.det := by
  rw [det_of_isLowerTriangular L h.isLowerTriangular]
  exact Finset.prod_pos fun i _ ↦ h.diag_pos i

/-- Every incomplete Cholesky factor is invertible (`IsUnit L`). -/
theorem IsIncompleteCholesky.isUnit {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) : IsUnit L :=
  L.isUnit_iff_isUnit_det.mpr h.det_pos.ne'.isUnit

/-- The reconstructed preconditioner `L * Lᵀ` of any incomplete Cholesky factor is symmetric
positive definite. -/
theorem IsIncompleteCholesky.posDef_mul_transpose {A L : Matrix I I ℝ} {S : Set (I × I)}
    (h : A.IsIncompleteCholesky L S) : (L * Lᵀ).PosDef := by
  have hdet : IsUnit L.det := h.det_pos.ne'.isUnit
  have hinj : Function.Injective L.vecMul := fun x y hxy ↦ by
    have hmul := congrArg (fun v ↦ v ᵥ* L⁻¹) hxy
    simpa only [vecMul_vecMul, mul_nonsing_inv L hdet, vecMul_one] using hmul
  have hct : Lᴴ = Lᵀ := by ext i j; simp
  rw [← hct]
  exact PosDef.mul_conjTranspose_self L hinj

/-- On the full lower-triangular sparsity pattern, an incomplete Cholesky factor of a symmetric
matrix `A` is an exact Cholesky factorization `L * Lᵀ = A`. -/
theorem IsIncompleteCholesky.mul_transpose_eq_of_lowerTriangularSparsity {A L : Matrix I I ℝ}
    (hA : A.IsSymm) (h : A.IsIncompleteCholesky L (lowerTriangularSparsity I)) :
    L * Lᵀ = A := by
  ext i j
  rcases le_total j i with hji | hij
  · exact h.mul_transpose_eq_of_mem hji
  · have hsymm : (L * Lᵀ) i j = (L * Lᵀ) j i := by simp [Matrix.mul_apply, mul_comm]
    rw [hsymm, h.mul_transpose_eq_of_mem hij, ← hA.apply i j]

/-- If a symmetric matrix `A` admits an incomplete Cholesky factor on the full lower-triangular
pattern `lowerTriangularSparsity I`, then `A` is positive definite. -/
theorem IsIncompleteCholesky.posDef_of_lowerTriangularSparsity {A L : Matrix I I ℝ}
    (hA : A.IsSymm) (h : A.IsIncompleteCholesky L (lowerTriangularSparsity I)) :
    A.PosDef :=
  h.mul_transpose_eq_of_lowerTriangularSparsity hA ▸ h.posDef_mul_transpose

/-- **Uniqueness of incomplete Cholesky factorization**: on any lower-triangular sparsity pattern
`S`, a matrix `A` admits at most one incomplete Cholesky factor. -/
theorem IsIncompleteCholesky.unique {A L₁ L₂ : Matrix I I ℝ} {S : Set (I × I)}
    (hS : IsLowerSparsityPattern S) (h₁ : A.IsIncompleteCholesky L₁ S)
    (h₂ : A.IsIncompleteCholesky L₂ S) : L₁ = L₂ := by
  have hcol : ∀ j : I, ∀ i : I, L₁ i j = L₂ i j := fun j ↦ by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hprod_eq : ∀ {i : I}, (i, j) ∈ S → L₁ i j * L₁ j j = L₂ i j * L₂ j j := by
        intro i hij
        have hji : j ≤ i := hS.le_of_mem hij
        have heq₁ := mul_transpose_apply_of_isLowerTriangular h₁.isLowerTriangular hji
        have heq₂ := mul_transpose_apply_of_isLowerTriangular h₂.isLowerTriangular hji
        rw [h₁.mul_transpose_eq_of_mem hij] at heq₁
        rw [h₂.mul_transpose_eq_of_mem hij] at heq₂
        have hsum_eq :
            (∑ k ∈ Finset.univ.filter (· < j), L₁ i k * L₁ j k) =
              ∑ k ∈ Finset.univ.filter (· < j), L₂ i k * L₂ j k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkj : k < j := (Finset.mem_filter.mp hk).2
            rw [ih k hkj i, ih k hkj j]
        linarith
      have hdiag : L₁ j j = L₂ j j := by
        have hsq := hprod_eq (hS.diag_mem j)
        nlinarith [h₁.diag_pos j, h₂.diag_pos j]
      intro i
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [h₁.isLowerTriangular hij, h₂.isLowerTriangular hij]
      · exact hdiag
      · by_cases hiS : (i, j) ∈ S
        · have hmul := hprod_eq hiS
          rw [← hdiag] at hmul
          exact mul_right_cancel₀ (h₁.diag_pos j).ne' hmul
        · rw [h₁.apply_eq_zero_of_not_mem hiS, h₂.apply_eq_zero_of_not_mem hiS]
  ext i j
  exact hcol j i

end DeclarativeIC

/-! ### 3. Constructive columnwise incomplete Cholesky recursion and breakdown-freedom -/

section ConstructiveIC
variable {I : Type*} [Fintype I] [LinearOrder I]

private noncomputable def icColStep (A : Matrix I I ℝ) (S : Set (I × I)) (j : I)
    (rec : ∀ k, k < j → I → ℝ) (i : I) : ℝ :=
  let u : I → ℝ := fun r ↦ by
    classical
    exact if j ≤ r ∧ (r, j) ∈ S then
      A r j - ∑ k ∈ (Finset.univ.filter (· < j)).attach,
        rec k.val (Finset.mem_filter.mp k.property).2 r * rec k.val
            (Finset.mem_filter.mp k.property).2 j
    else 0
  if i = j then √(u j)
  else if j < i then by
    classical
    exact if (i, j) ∈ S then u i / √(u j) else 0
  else 0

private noncomputable def icCol (A : Matrix I I ℝ) (S : Set (I × I)) : I → I → ℝ :=
  (inferInstance : WellFoundedLT I).fix (icColStep A S)

/-- The unscaled columnwise incomplete Cholesky update at `(i, j)` on sparsity pattern `S`,
equal to `A i j - ∑ k < j, L i k * L j k` when `j ≤ i` and `(i, j) ∈ S`, and `0` otherwise. -/
noncomputable def icUnscaled (A : Matrix I I ℝ) (S : Set (I × I)) (i j : I) : ℝ := by
  classical
  exact if j ≤ i ∧ (i, j) ∈ S then
    A i j - ∑ k ∈ Finset.univ.filter (· < j), icCol A S k i * icCol A S k j
  else 0

/-- The constructive columnwise incomplete Cholesky factor `L = A.icFactor S` associated with a
matrix `A` and sparsity pattern `S`. -/
noncomputable def icFactor (A : Matrix I I ℝ) (S : Set (I × I)) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ icCol A S j i

private lemma icCol_eq (A : Matrix I I ℝ) (S : Set (I × I)) (j i : I) :
    A.icFactor S i j =
      if i = j then √(A.icUnscaled S j j)
      else if j < i then by
        classical
        exact if (i, j) ∈ S then A.icUnscaled S i j / √(A.icUnscaled S j j) else 0
      else 0 := by
  have hfix : A.icFactor S i j = icColStep A S j (fun k _ ↦ icCol A S k) i :=
    congrFun (WellFoundedLT.fix_eq (icColStep A S) j) i
  have hsum : ∀ r : I,
      ∑ k ∈ (Finset.univ.filter (· < j)).attach, icCol A S k.val r * icCol A S k.val j =
        ∑ k ∈ Finset.univ.filter (· < j), icCol A S k r * icCol A S k j :=
    fun r ↦ Finset.sum_attach _ fun k ↦ icCol A S k r * icCol A S k j
  rw [hfix]
  unfold icColStep icUnscaled
  split_ifs <;> simp_all

/-- Explicit unfolding of `Matrix.icUnscaled` in terms of `Matrix.icFactor`. -/
theorem icUnscaled_def (A : Matrix I I ℝ) (S : Set (I × I)) [DecidablePred (· ∈ S)] (i j : I) :
    A.icUnscaled S i j =
      if j ≤ i ∧ (i, j) ∈ S then
        A i j - ∑ k ∈ Finset.univ.filter (· < j), A.icFactor S i k * A.icFactor S j k
      else 0 := by
  by_cases h : j ≤ i ∧ (i, j) ∈ S <;> simp [icUnscaled, icFactor, h]

/-- Explicit unfolding of `Matrix.icFactor` in terms of `Matrix.icUnscaled`. -/
theorem icFactor_def (A : Matrix I I ℝ) (S : Set (I × I)) [DecidablePred (· ∈ S)] (i j : I) :
    A.icFactor S i j =
      if i = j then √(A.icUnscaled S j j)
      else if j < i ∧ (i, j) ∈ S then A.icUnscaled S i j / √(A.icUnscaled S j j)
      else 0 := by
  rw [icCol_eq]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hji : j < i
    · by_cases hmem : (i, j) ∈ S <;> simp [hij, hji, hmem]
    · simp [hij, hji]

/-- On `(i, j) ∈ S` with `j ≤ i`, `A.icUnscaled S i j` equals the Schur-type residual
`A i j - ∑ k ∈ Finset.univ.filter (· < j), A.icFactor S i k * A.icFactor S j k`. -/
theorem icUnscaled_of_mem (A : Matrix I I ℝ) (S : Set (I × I)) {i j : I} (hji : j ≤ i)
    (hij : (i, j) ∈ S) :
    A.icUnscaled S i j =
      A i j - ∑ k ∈ Finset.univ.filter (· < j), A.icFactor S i k * A.icFactor S j k := by
  classical
  simp [icUnscaled_def, hji, hij]

/-- Outside `{p | p.2 ≤ p.1 ∧ p ∈ S}`, `A.icUnscaled S i j` vanishes. -/
theorem icUnscaled_eq_zero_of_not (A : Matrix I I ℝ) (S : Set (I × I)) {i j : I}
    (h : ¬ (j ≤ i ∧ (i, j) ∈ S)) :
    A.icUnscaled S i j = 0 := by
  classical
  simp [icUnscaled_def, h]

/-- Diagonal formula for `A.icUnscaled S j j` when `(j, j) ∈ S`. -/
theorem icUnscaled_diag (A : Matrix I I ℝ) (S : Set (I × I)) {j : I} (hjj : (j, j) ∈ S) :
    A.icUnscaled S j j = A j j - ∑ k ∈ Finset.univ.filter (· < j), (A.icFactor S j k) ^ 2 := by
  rw [icUnscaled_of_mem A S le_rfl hjj]
  simp [sq]

/-- Diagonal entries of `A.icFactor S` are square roots of `A.icUnscaled S j j`. -/
@[simp, grind =] theorem icFactor_diag (A : Matrix I I ℝ) (S : Set (I × I)) (j : I) :
    A.icFactor S j j = √(A.icUnscaled S j j) := by
  rw [icCol_eq]
  simp

/-- Strictly lower-triangular entries of `A.icFactor S` inside `S`. -/
theorem icFactor_offDiag_of_mem (A : Matrix I I ℝ) (S : Set (I × I)) {i j : I}
    (hji : j < i) (hij : (i, j) ∈ S) :
    A.icFactor S i j = A.icUnscaled S i j / √(A.icUnscaled S j j) := by
  classical
  rw [icFactor_def]
  simp [hji.ne', hji, hij]

/-- Strictly upper-triangular entries (`i < j`) of `A.icFactor S` vanish. -/
theorem icFactor_eq_zero_of_lt (A : Matrix I I ℝ) (S : Set (I × I)) {i j : I} (hij : i < j) :
    A.icFactor S i j = 0 := by
  classical
  rw [icFactor_def]
  simp [hij.ne, not_lt_of_gt hij]

/-- `A.icFactor S` is always lower triangular. -/
@[simp] theorem isLowerTriangular_icFactor (A : Matrix I I ℝ) (S : Set (I × I)) :
    (A.icFactor S).IsLowerTriangular :=
  fun _ _ hij ↦ icFactor_eq_zero_of_lt A S hij

/-- Strictly lower-triangular entries of `A.icFactor S` outside `S` vanish. -/
theorem icFactor_eq_zero_of_not_mem (A : Matrix I I ℝ) (S : Set (I × I)) {i j : I}
    (hji : j < i) (hij : (i, j) ∉ S) :
    A.icFactor S i j = 0 := by
  classical
  rw [icFactor_def]
  simp [hji.ne', hij]

/-- For every sparsity pattern `S`, the support of `A.icFactor S` is contained in `S`. -/
theorem sparsityPattern_icFactor_subset (A : Matrix I I ℝ) (S : Set (I × I)) :
    (A.icFactor S).sparsityPattern ⊆ S := by
  rintro ⟨i, j⟩ hne
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (hne (icFactor_eq_zero_of_lt A S hij))
  · by_contra hjj
    apply hne
    rw [icFactor_diag, icUnscaled_eq_zero_of_not A S (fun h ↦ hjj h.2), Real.sqrt_zero]
  · by_contra hij
    exact hne (icFactor_eq_zero_of_not_mem A S hji hij)

/-- The columnwise incomplete Cholesky recursion on `S` is *breakdown-free* if every unscaled
diagonal pivot `A.icUnscaled S j j` is strictly positive. -/
def IsICBreakdownFree (A : Matrix I I ℝ) (S : Set (I × I)) : Prop :=
  ∀ j : I, 0 < A.icUnscaled S j j

/-- Definitional unfolding of `Matrix.IsICBreakdownFree`. -/
theorem isICBreakdownFree_def (A : Matrix I I ℝ) (S : Set (I × I)) :
    A.IsICBreakdownFree S ↔ ∀ j : I, 0 < A.icUnscaled S j j := by
  rfl

/-- Simplification characterization of `Matrix.IsICBreakdownFree`. -/
@[simp, grind =] theorem isICBreakdownFree_iff {A : Matrix I I ℝ} {S : Set (I × I)} :
    A.IsICBreakdownFree S ↔ ∀ j : I, 0 < A.icUnscaled S j j := by
  rfl

/-- If `A` is breakdown-free on a lower-triangular sparsity pattern `S`, then `A.icFactor S` is an
incomplete Cholesky factor of `A` on `S`. -/
theorem IsICBreakdownFree.isIncompleteCholesky_icFactor {A : Matrix I I ℝ} {S : Set (I × I)}
    (hbf : A.IsICBreakdownFree S) (hS : IsLowerSparsityPattern S) :
    A.IsIncompleteCholesky (A.icFactor S) S := by
  refine ⟨isLowerTriangular_icFactor A S, fun j ↦ ?_, sparsityPattern_icFactor_subset A S, ?_⟩
  · rw [icFactor_diag]
    exact Real.sqrt_pos.mpr (hbf j)
  · rintro ⟨i, j⟩ hij
    have hji : j ≤ i := hS.le_of_mem hij
    rw [mul_transpose_apply_of_isLowerTriangular (isLowerTriangular_icFactor A S) hji]
    rcases eq_or_lt_of_le hji with rfl | hjlt
    · rw [icFactor_diag, Real.mul_self_sqrt (hbf j).le, icUnscaled_of_mem A S le_rfl hij]
      ring
    · have hpos : 0 < √(A.icUnscaled S j j) := Real.sqrt_pos.mpr (hbf j)
      rw [icFactor_offDiag_of_mem A S hjlt hij, icFactor_diag, div_mul_cancel₀ _ hpos.ne',
        icUnscaled_of_mem A S hji hij]
      ring

/-- Any incomplete Cholesky factor `L` of `A` on a lower-triangular sparsity pattern `S` coincides
with `A.icFactor S`, and `A` is breakdown-free on `S`. -/
theorem IsIncompleteCholesky.eq_icFactor_and_isICBreakdownFree {A L : Matrix I I ℝ}
    {S : Set (I × I)} (hL : A.IsIncompleteCholesky L S) (hS : IsLowerSparsityPattern S) :
    L = A.icFactor S ∧ A.IsICBreakdownFree S := by
  have hcol : ∀ j : I, (∀ i : I, L i j = A.icFactor S i j) ∧ 0 < A.icUnscaled S j j := fun j ↦ by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hu_eq : ∀ {i : I}, (i, j) ∈ S → A.icUnscaled S i j = L i j * L j j := by
        intro i hij
        have hji : j ≤ i := hS.le_of_mem hij
        have hsum :
            (∑ k ∈ Finset.univ.filter (· < j), A.icFactor S i k * A.icFactor S j k) =
              ∑ k ∈ Finset.univ.filter (· < j), L i k * L j k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkj : k < j := (Finset.mem_filter.mp hk).2
            rw [(ih k hkj).1 i, (ih k hkj).1 j]
        have hmul := mul_transpose_apply_of_isLowerTriangular hL.isLowerTriangular hji
        rw [hL.mul_transpose_eq_of_mem hij] at hmul
        rw [icUnscaled_of_mem A S hji hij, hsum]
        linarith
      have hu_diag : A.icUnscaled S j j = L j j * L j j := hu_eq (hS.diag_mem j)
      have hpos : 0 < A.icUnscaled S j j := by
        rw [hu_diag]
        exact mul_pos (hL.diag_pos j) (hL.diag_pos j)
      have hsqrt_diag : √(A.icUnscaled S j j) = L j j := by
        rw [hu_diag, Real.sqrt_mul_self (hL.diag_pos j).le]
      refine ⟨fun i ↦ ?_, hpos⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hL.isLowerTriangular hij, icFactor_eq_zero_of_lt A S hij]
      · rw [icFactor_diag, hsqrt_diag]
      · by_cases hiS : (i, j) ∈ S
        · rw [icFactor_offDiag_of_mem A S hji hiS, hu_eq hiS, hsqrt_diag,
             mul_div_cancel_right₀ _ (hL.diag_pos j).ne']
        · rw [hL.apply_eq_zero_of_not_mem hiS, icFactor_eq_zero_of_not_mem A S hji hiS]
  exact ⟨Matrix.ext fun i j ↦ (hcol j).1 i, fun j ↦ (hcol j).2⟩

/-- **Existence-breakdown equivalence**: on any lower-triangular sparsity pattern `S`, a real
matrix `A` admits an incomplete Cholesky factor if and only if `A.IsICBreakdownFree S`. -/
theorem exists_isIncompleteCholesky_iff {A : Matrix I I ℝ} {S : Set (I × I)}
    (hS : IsLowerSparsityPattern S) :
    (∃ L, A.IsIncompleteCholesky L S) ↔ A.IsICBreakdownFree S :=
  ⟨fun ⟨_, hL⟩ ↦ (hL.eq_icFactor_and_isICBreakdownFree hS).2,
   fun hbf ↦ ⟨A.icFactor S, hbf.isIncompleteCholesky_icFactor hS⟩⟩

/-- Partial unscaled diagonal value at column `j` after accumulating squared off-diagonal
contributions from a subset `done : Finset I` of preceding columns `k < j`. -/
noncomputable def icDiagPartial (A : Matrix I I ℝ) (S : Set (I × I)) (done : Finset I)
    (j : I) : ℝ :=
  A j j - ∑ k ∈ done.filter (· < j), (A.icFactor S j k) ^ 2

/-- Definitional unfolding of `Matrix.icDiagPartial`. -/
theorem icDiagPartial_def (A : Matrix I I ℝ) (S : Set (I × I)) (done : Finset I) (j : I) :
    A.icDiagPartial S done j = A j j - ∑ k ∈ done.filter (· < j), (A.icFactor S j k) ^ 2 := by
  rfl

/-- Before any preceding columns are processed, `icDiagPartial` equals the raw diagonal `A j j`. -/
@[simp, grind =] theorem icDiagPartial_empty (A : Matrix I I ℝ) (S : Set (I × I)) (j : I) :
    A.icDiagPartial S ∅ j = A j j := by
  simp [icDiagPartial_def]

/-- `icDiagPartial` is antitone in the set `done` of processed columns because each subtracted term
is a square. -/
theorem icDiagPartial_antitone (A : Matrix I I ℝ) (S : Set (I × I)) {done₁ done₂ : Finset I}
    (hsub : done₁ ⊆ done₂) (j : I) :
    A.icDiagPartial S done₂ j ≤ A.icDiagPartial S done₁ j :=
  sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
      fun _ _ _ ↦ sq_nonneg _) _

/-- Over `Finset.univ`, `icDiagPartial` coincides with the full unscaled pivot `icUnscaled S j j`
whenever `(j, j) ∈ S`. -/
theorem icDiagPartial_univ_eq_icUnscaled (A : Matrix I I ℝ) (S : Set (I × I)) {j : I}
    (hjj : (j, j) ∈ S) :
    A.icDiagPartial S Finset.univ j = A.icUnscaled S j j := by
  rw [icDiagPartial_def, icUnscaled_diag A S hjj]

/-- Every partial diagonal update upper-bounds the final unscaled pivot `A.icUnscaled S j j` when
`(j, j) ∈ S`. -/
theorem icUnscaled_diag_le_icDiagPartial (A : Matrix I I ℝ) (S : Set (I × I)) {j : I}
    (hjj : (j, j) ∈ S) (done : Finset I) :
    A.icUnscaled S j j ≤ A.icDiagPartial S done j := by
  rw [← icDiagPartial_univ_eq_icUnscaled A S hjj]
  exact icDiagPartial_antitone A S (Finset.subset_univ done) j

end ConstructiveIC

/-! ### 4. Manteuffel's shifted incomplete Cholesky existence theorem -/

section ManteuffelShift
variable {I : Type*} [Fintype I] [LinearOrder I]

private def manteuffelSqSum (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => manteuffelSqSum M m + (M + manteuffelSqSum M m) ^ 2

private lemma manteuffelSqSum_nonneg {M : ℝ} : ∀ m : ℕ, 0 ≤ manteuffelSqSum M m
  | 0 => le_rfl
  | m + 1 => add_nonneg (manteuffelSqSum_nonneg m) (sq_nonneg _)

private lemma manteuffelSqSum_mono (M : ℝ) : Monotone (manteuffelSqSum M) :=
  monotone_nat_of_le_succ fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)

private lemma sum_range_manteuffelSqSum (M : ℝ) :
    ∀ m : ℕ, ∑ r ∈ Finset.range m, (M + manteuffelSqSum M r) ^ 2 = manteuffelSqSum M m
  | 0 => by simp [manteuffelSqSum]
  | m + 1 => by rw [Finset.sum_range_succ, sum_range_manteuffelSqSum M m, manteuffelSqSum]

private lemma strictMono_card_lt : StrictMono (fun k : I ↦ (Finset.univ.filter (· < k)).card) := by
  intro a b hab
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ((Finset.mem_filter.mp hx).2).trans hab⟩
  · intro hsub
    have ha : a ∈ Finset.univ.filter (· < b) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    exact lt_irrefl a (Finset.mem_filter.mp (hsub ha)).2

private lemma card_lt_lt_card (j : I) : (Finset.univ.filter (· < j)).card < Fintype.card I := by
  rw [← Finset.card_univ]
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ ?_⟩
  exact lt_irrefl j (Finset.mem_filter.mp (h (Finset.mem_univ j))).2

/-- **Manteuffel's shifted incomplete Cholesky existence theorem** (Manteuffel 1980): for any real
matrix `A`, any lower-triangular sparsity pattern `S`, and any positive pivot floor `τ > 0`, there
exists a threshold `α₀ ≥ 0` such that for every shift `α ≥ α₀`, all unscaled diagonal pivots of
`A + α • 1` on `S` are at least `τ` and `(A + α • 1).icFactor S` is an incomplete Cholesky factor
of `A + α • 1` on `S`. -/
theorem exists_shift_isIncompleteCholesky (A : Matrix I I ℝ) {S : Set (I × I)}
    (hS : IsLowerSparsityPattern S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      (∀ j : I, τ ≤ (A + α • 1).icUnscaled S j j) ∧
        (A + α • 1).IsIncompleteCholesky ((A + α • 1).icFactor S) S := by
  let M : ℝ := ∑ p : I × I, |A p.1 p.2|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA_le : ∀ i j : I, |A i j| ≤ M := fun i j ↦
    Finset.single_le_sum (f := fun p : I × I ↦ |A p.1 p.2|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (i, j))
  let rk : I → ℕ := fun k ↦ (Finset.univ.filter (· < k)).card
  let α₀ : ℝ := max 1 τ + M + manteuffelSqSum M (Fintype.card I)
  have hα₀_nonneg : 0 ≤ α₀ :=
    add_nonneg (add_nonneg (zero_le_one.trans (le_max_left 1 τ)) hM_nonneg)
      (manteuffelSqSum_nonneg _)
  refine ⟨α₀, hα₀_nonneg, fun α hα ↦ ?_⟩
  let A' : Matrix I I ℝ := A + α • 1
  have hstep : ∀ j : I,
      max 1 τ ≤ A'.icUnscaled S j j ∧
        ∀ i : I, j < i → |A'.icFactor S i j| ≤ M + manteuffelSqSum M (rk j) := fun j ↦ by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hsum_bound : ∀ {i : I}, j ≤ i →
          ∑ k ∈ Finset.univ.filter (· < j), |A'.icFactor S i k * A'.icFactor S j k| ≤
            manteuffelSqSum M (rk j) := by
        intro i hji
        have hterm : ∀ k ∈ Finset.univ.filter (· < j),
            |A'.icFactor S i k * A'.icFactor S j k| ≤ (M + manteuffelSqSum M (rk k)) ^ 2 := by
          intro k hk
          have hkj : k < j := (Finset.mem_filter.mp hk).2
          have hki : k < i := hkj.trans_le hji
          rw [abs_mul, sq]
          exact mul_le_mul ((ih k hkj).2 i hki) ((ih k hkj).2 j hkj) (abs_nonneg _)
            (add_nonneg hM_nonneg (manteuffelSqSum_nonneg _))
        have himg_sub : (Finset.univ.filter (· < j)).image rk ⊆ Finset.range (rk j) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
          exact Finset.mem_range.mpr (strictMono_card_lt (Finset.mem_filter.mp hk).2)
        calc
          ∑ k ∈ Finset.univ.filter (· < j), |A'.icFactor S i k * A'.icFactor S j k|
              ≤ ∑ k ∈ Finset.univ.filter (· < j), (M + manteuffelSqSum M (rk k)) ^ 2 :=
                Finset.sum_le_sum hterm
          _ = ∑ r ∈ (Finset.univ.filter (· < j)).image rk, (M + manteuffelSqSum M r) ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ strictMono_card_lt.injective hab)]
          _ ≤ ∑ r ∈ Finset.range (rk j), (M + manteuffelSqSum M r) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ sq_nonneg _
          _ = manteuffelSqSum M (rk j) := sum_range_manteuffelSqSum M (rk j)
      have hdiag : max 1 τ ≤ A'.icUnscaled S j j := by
        rw [icUnscaled_of_mem A' S le_rfl (hS.diag_mem j)]
        have hA'_jj : A' j j = A j j + α := by simp [A']
        have hsum_le :
            ∑ k ∈ Finset.univ.filter (· < j), A'.icFactor S j k * A'.icFactor S j k ≤
              manteuffelSqSum M (Fintype.card I) :=
          (Finset.sum_le_sum fun k _ ↦ le_abs_self _).trans
            ((hsum_bound le_rfl).trans
              (manteuffelSqSum_mono M (card_lt_lt_card j).le))
        have hAjj : -M ≤ A j j := neg_le_of_abs_le (hA_le j j)
        linarith
      refine ⟨hdiag, fun i hji ↦ ?_⟩
      by_cases hiS : (i, j) ∈ S
      · rw [icFactor_offDiag_of_mem A' S hji hiS]
        have hsqrt_ge_one : 1 ≤ √(A'.icUnscaled S j j) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((le_max_left 1 τ).trans hdiag)
        have hA'_ij : A' i j = A i j := by simp [A', hji.ne']
        have hu_abs : |A'.icUnscaled S i j| ≤ M + manteuffelSqSum M (rk j) := by
          rw [icUnscaled_of_mem A' S hji.le hiS, hA'_ij]
          calc
            |A i j - ∑ k ∈ Finset.univ.filter (· < j), A'.icFactor S i k * A'.icFactor S j k|
                ≤ |A i j| +
                    |∑ k ∈ Finset.univ.filter (· < j), A'.icFactor S i k * A'.icFactor S j k| :=
              abs_sub _ _
            _ ≤ M + ∑ k ∈ Finset.univ.filter (· < j),
                  |A'.icFactor S i k * A'.icFactor S j k| :=
              add_le_add (hA_le i j) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ M + manteuffelSqSum M (rk j) := by linarith [hsum_bound hji.le]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (div_le_self (abs_nonneg _) hsqrt_ge_one).trans hu_abs
      · rw [icFactor_eq_zero_of_not_mem A' S hji hiS, abs_zero]
        exact add_nonneg hM_nonneg (manteuffelSqSum_nonneg _)
  have hτ_le : ∀ j : I, τ ≤ A'.icUnscaled S j j := fun j ↦ (le_max_right 1 τ).trans (hstep j).1
  have hbf : A'.IsICBreakdownFree S := fun j ↦ hτ.trans_le (hτ_le j)
  exact ⟨hτ_le, hbf.isIncompleteCholesky_icFactor hS⟩

end ManteuffelShift

/-! ### 5. Non-vacuity, fill-in defect, and positive-definite `IC(0)` breakdown witnesses -/

section Witnesses

/-- Concrete `3 × 3` symmetric positive-definite integer matrix whose `IC(0)` factorization
succeeds with positive integer pivots `(1, 1, 5)` while dropping nonzero fill-in at `(2, 1)`. -/
def icFillDefectMatrixFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, -3], ![-1, 2, 0], ![-3, 0, 34]]

/-- Definitional unfolding of `Matrix.icFillDefectMatrixFinThree`. -/
theorem icFillDefectMatrixFinThree_def :
    icFillDefectMatrixFinThree = Matrix.of ![![1, -1, -3], ![-1, 2, 0], ![-3, 0, 34]] := by
  rfl

/-- **Fill-in defect witness on `Fin 3`**: `icFillDefectMatrixFinThree` is symmetric positive
definite, its `IC(0)` sparsity pattern is strictly smaller than `lowerTriangularSparsity (Fin 3)`,
its `IC(0)` factorization succeeds, and the reconstructed preconditioner `L * Lᵀ` differs from
`icFillDefectMatrixFinThree` due to dropped fill-in at `(2, 1)`. -/
theorem exists_posDef_icZero_fill_defect_fin_three :
    let A := icFillDefectMatrixFinThree
    let S₀ := A.icZeroSparsity
    let L := A.icFactor S₀
    A.PosDef ∧ S₀ ≠ lowerTriangularSparsity (Fin 3) ∧
      A.IsIncompleteCholesky L S₀ ∧ L * Lᵀ ≠ A := by
  let A := icFillDefectMatrixFinThree
  let L_true : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![-3, -3, 4]]
  have hA_eq : L_true * L_trueᵀ = A := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [L_true, A, icFillDefectMatrixFinThree_def] <;> norm_num
  have htrue_ic : A.IsIncompleteCholesky L_true (lowerTriangularSparsity (Fin 3)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L_true]
    · intro i
      fin_cases i <;> simp [L_true]
    · rintro ⟨i, j⟩ hne
      fin_cases i <;> fin_cases j <;> simp_all [L_true]
    · rintro ⟨i, j⟩ _
      rw [hA_eq]
  have hPosDef : A.PosDef := hA_eq ▸ htrue_ic.posDef_mul_transpose
  have hS_ne : A.icZeroSparsity ≠ lowerTriangularSparsity (Fin 3) := by
    intro hEq
    have hmem : ((2 : Fin 3), (1 : Fin 3)) ∈ lowerTriangularSparsity (Fin 3) :=
      show (1 : Fin 3) ≤ 2 by decide
    rw [← hEq, mem_icZeroSparsity_iff] at hmem
    rcases hmem with heq | ⟨hne, _⟩
    · exact absurd heq (by decide)
    · exact hne (by simp [A, icFillDefectMatrixFinThree_def])
  let L_ic : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![-3, 0, 5]]
  have hLic : A.IsIncompleteCholesky L_ic A.icZeroSparsity := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L_ic]
    · intro i
      fin_cases i <;> simp [L_ic]
    · rintro ⟨i, j⟩ hne
      fin_cases i <;> fin_cases j <;>
        simp_all [L_ic, A, icFillDefectMatrixFinThree_def, mem_icZeroSparsity_iff]
    · rintro ⟨i, j⟩ hij
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp_all [L_ic, A, icFillDefectMatrixFinThree_def, mem_icZeroSparsity_iff] <;> norm_num
  have hL_eq : L_ic = A.icFactor A.icZeroSparsity :=
    (hLic.eq_icFactor_and_isICBreakdownFree (isLowerSparsityPattern_icZeroSparsity A)).1
  have hne_mul : L_ic * L_icᵀ ≠ A := by
    intro hEq
    have h21 := congrFun (congrFun hEq 2) 1
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h21
    simp [L_ic, A, icFillDefectMatrixFinThree_def] at h21
  exact ⟨hPosDef, hS_ne, hL_eq ▸ hLic, hL_eq ▸ hne_mul⟩

/-- Concrete `4 × 4` symmetric positive-definite integer matrix whose unshifted `IC(0)` recursion
breaks down at the fourth pivot (`icUnscaled ... 3 3 = -8 < 0`). -/
def icBreakdownPosDefMatrixFinFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, -3, 0], ![1, 2, 0, 5], ![-3, 0, 34, 15], ![0, 5, 15, 26]]

/-- Definitional unfolding of `Matrix.icBreakdownPosDefMatrixFinFour`. -/
theorem icBreakdownPosDefMatrixFinFour_def :
    icBreakdownPosDefMatrixFinFour =
      Matrix.of ![![1, 1, -3, 0], ![1, 2, 0, 5], ![-3, 0, 34, 15], ![0, 5, 15, 26]] := by
  rfl

private lemma sum_lt_fin_four_zero (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.filter (· < (0 : Fin 4)), f k = 0 := by
  have h : Finset.univ.filter (· < (0 : Fin 4)) = ∅ := by decide
  rw [h]
  simp

private lemma sum_lt_fin_four_one (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.filter (· < (1 : Fin 4)), f k = f 0 := by
  have h : Finset.univ.filter (· < (1 : Fin 4)) = {0} := by decide
  rw [h]
  simp

private lemma sum_lt_fin_four_two (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.filter (· < (2 : Fin 4)), f k = f 0 + f 1 := by
  have h : Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma sum_lt_fin_four_three (f : Fin 4 → ℝ) :
    ∑ k ∈ Finset.univ.filter (· < (3 : Fin 4)), f k = f 0 + f 1 + f 2 := by
  have h : Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- **Positive-definite `IC(0)` breakdown witness on `Fin 4`**: `icBreakdownPosDefMatrixFinFour`
is symmetric positive definite, yet its unshifted `IC(0)` factorization breaks down with negative
fourth pivot `-8` (so no `IC(0)` factor exists), whereas a Manteuffel diagonal shift `A + α • 1`
restores breakdown-free `IC(0)` existence on the same `IC(0)` sparsity pattern. -/
theorem exists_posDef_not_isICBreakdownFree_icZero_fin_four :
    let A := icBreakdownPosDefMatrixFinFour
    let S₀ := A.icZeroSparsity
    A.PosDef ∧ A.icUnscaled S₀ 3 3 = -8 ∧ ¬ A.IsICBreakdownFree S₀ ∧
      ¬ (∃ L, A.IsIncompleteCholesky L S₀) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (A + α • 1).IsIncompleteCholesky ((A + α • 1).icFactor S₀) S₀ := by
  let A := icBreakdownPosDefMatrixFinFour
  let S₀ := A.icZeroSparsity
  let L_true : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![-3, 3, 4, 0], ![0, 5, 0, 1]]
  have hA_eq : L_true * L_trueᵀ = A := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [L_true, A, icBreakdownPosDefMatrixFinFour_def] <;>
      norm_num
  have htrue_ic : A.IsIncompleteCholesky L_true (lowerTriangularSparsity (Fin 4)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all [L_true]
    · intro i
      fin_cases i <;> simp [L_true]
    · rintro ⟨i, j⟩ hne
      fin_cases i <;> fin_cases j <;> simp_all [L_true]
    · rintro ⟨i, j⟩ _
      rw [hA_eq]
  have hPosDef : A.PosDef := hA_eq ▸ htrue_ic.posDef_mul_transpose
  have hS₀ : IsLowerSparsityPattern S₀ := isLowerSparsityPattern_icZeroSparsity A
  have hu00 : A.icUnscaled S₀ 0 0 = 1 := by
    rw [icUnscaled_diag A S₀ (hS₀.diag_mem 0), sum_lt_fin_four_zero]
    simp [A, icBreakdownPosDefMatrixFinFour_def]
  have hL10 : A.icFactor S₀ 1 0 = 1 := by
    have hmem : ((1 : Fin 4), (0 : Fin 4)) ∈ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    rw [icFactor_offDiag_of_mem A S₀ (by decide) hmem,
      icUnscaled_of_mem A S₀ (by decide) hmem, sum_lt_fin_four_zero, hu00]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hL20 : A.icFactor S₀ 2 0 = -3 := by
    have hmem : ((2 : Fin 4), (0 : Fin 4)) ∈ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    rw [icFactor_offDiag_of_mem A S₀ (by decide) hmem,
      icUnscaled_of_mem A S₀ (by decide) hmem, sum_lt_fin_four_zero, hu00]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hL30 : A.icFactor S₀ 3 0 = 0 := by
    have hnot : ((3 : Fin 4), (0 : Fin 4)) ∉ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    exact icFactor_eq_zero_of_not_mem A S₀ (by decide) hnot
  have hu11 : A.icUnscaled S₀ 1 1 = 1 := by
    rw [icUnscaled_diag A S₀ (hS₀.diag_mem 1), sum_lt_fin_four_one, hL10]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hL21 : A.icFactor S₀ 2 1 = 0 := by
    have hnot : ((2 : Fin 4), (1 : Fin 4)) ∉ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    exact icFactor_eq_zero_of_not_mem A S₀ (by decide) hnot
  have hL31 : A.icFactor S₀ 3 1 = 5 := by
    have hmem : ((3 : Fin 4), (1 : Fin 4)) ∈ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    rw [icFactor_offDiag_of_mem A S₀ (by decide) hmem,
      icUnscaled_of_mem A S₀ (by decide) hmem, sum_lt_fin_four_one, hL30, hu11]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hu22 : A.icUnscaled S₀ 2 2 = 25 := by
    rw [icUnscaled_diag A S₀ (hS₀.diag_mem 2), sum_lt_fin_four_two, hL20, hL21]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hL32 : A.icFactor S₀ 3 2 = 3 := by
    have hmem : ((3 : Fin 4), (2 : Fin 4)) ∈ S₀ := by
      simp [S₀, A, icBreakdownPosDefMatrixFinFour_def]
    have hsqrt25 : √(25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [icFactor_offDiag_of_mem A S₀ (by decide) hmem,
      icUnscaled_of_mem A S₀ (by decide) hmem, sum_lt_fin_four_two, hL30, hL21, hu22, hsqrt25]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hu33 : A.icUnscaled S₀ 3 3 = -8 := by
    rw [icUnscaled_diag A S₀ (hS₀.diag_mem 3), sum_lt_fin_four_three, hL30, hL31, hL32]
    norm_num [A, icBreakdownPosDefMatrixFinFour_def]
  have hnot_bf : ¬ A.IsICBreakdownFree S₀ := by
    intro hbf
    have hpos := hbf 3
    linarith
  have hnot_ex : ¬ ∃ L, A.IsIncompleteCholesky L S₀ := by
    rwa [exists_isIncompleteCholesky_iff hS₀]
  obtain ⟨α₀, hα₀, hshift⟩ := exists_shift_isIncompleteCholesky A hS₀ zero_lt_one
  exact ⟨hPosDef, hu33, hnot_bf, hnot_ex, α₀, hα₀, (hshift α₀ le_rfl).2⟩

end Witnesses

end Matrix
