/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Birkhoff

import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Matrix Majorization: Canonical Sets, Hardy–Littlewood–Pólya, Matrix Orders, and Rigidity

Building on `PaperLib.Analysis.Convex.Majorization`, `TauCeti.Analysis.Convex.PermutationOrbit`,
`Mathlib.Analysis.Convex.Birkhoff`, and `Mathlib.LinearAlgebra.Matrix.Stochastic`, this module
establishes the foundational theory of vector and matrix majorization:

1. **Canonical vector and matrix sets**: `TauCeti.zeroOneVecSet`, `TauCeti.zeroSumVecSet`,
   `TauCeti.probVecSet`, `Matrix.zeroOneSet`, and `Matrix.colStochasticSet`, with definitional
   and membership APIs, bridge to `Matrix.colStochastic`, uniform and single-coordinate witnesses,
   and `Matrix.replicateCol` / `Matrix.replicateRow` compatibility.
2. **Vector majorization extensions**: Rado's convex-hull characterization
   (`TauCeti.majorizedBy_iff_mem_convexHull_perm`), Hardy–Littlewood–Pólya's doubly stochastic
   characterization (`TauCeti.majorizedBy_iff_exists_doublyStochastic`), permutation-matrix
   antisymmetry, translation and nonzero scaling invariance, `Fin 1` collapse, `(0, 1)`-vector
   rigidity, and probability-simplex reduction (`TauCeti.majorizedBy_prob_reduction`).
3. **Matrix majorization orders and core properties**: strong (`Matrix.StrongMajorizedBy`), weak
   (`Matrix.WeaklyMajorizedBy`), and directional (`Matrix.DirectionalMajorizedBy`) majorization;
   the vector-to-column bridge; the implication hierarchy
   `StrongMajorizedBy → DirectionalMajorizedBy → WeaklyMajorizedBy` (via Hahn–Banach separation);
   column-sum preservation; invariance under right multiplication by invertible matrices, nonzero
   scalar multiplication, and rank-one constant-column shifts; permutation-matrix antisymmetry; and
   `(0, 1)`-matrix rigidity.
4. **Low-dimensional non-vacuity and separation witnesses**: concrete `Fin 2` witnesses separating
   `StrongMajorizedBy` from row permutation and `WeaklyMajorizedBy` from `DirectionalMajorizedBy`,
   and a concrete `Fin 4 × Fin 2` witness separating `DirectionalMajorizedBy` from
   `StrongMajorizedBy`.

## Main declarations

* `TauCeti.zeroOneVecSet`, `TauCeti.zeroSumVecSet`, `TauCeti.probVecSet`,
  `TauCeti.pi_single_one_mem_probVecSet`, `TauCeti.convex_probVecSet`, `Matrix.zeroOneSet`,
  `Matrix.colStochasticSet`, `Matrix.mem_colStochasticSet_same_iff`,
  `Matrix.uniform_mem_colStochasticSet`, `Matrix.convex_colStochasticSet`,
  `Matrix.mul_mem_colStochasticSet`, `Matrix.doublyStochastic_mul_mem_colStochasticSet`.
* `TauCeti.majorizedBy_iff_mem_convexHull_perm`,
  `TauCeti.majorizedBy_iff_exists_doublyStochastic`,
  `TauCeti.majorizedBy_antisymm_iff_exists_permMatrix`,
  `TauCeti.majorizedBy_add_const_iff`, `TauCeti.majorizedBy_smul_iff`,
  `TauCeti.majorizedBy_fin1_iff`, `TauCeti.majorizedBy_zeroOneVecSet_iff`,
  `TauCeti.exists_perm_of_majorizedBy_zeroOneVecSet`, `TauCeti.majorizedBy_prob_reduction`.
* `Matrix.StrongMajorizedBy`, `Matrix.WeaklyMajorizedBy`, `Matrix.DirectionalMajorizedBy`,
  `Matrix.strongMajorizedBy_replicateCol_iff`, `Matrix.directionalMajorizedBy_replicateCol_iff`,
  `Matrix.WeaklyMajorizedBy.of_strongMajorizedBy`,
  `Matrix.DirectionalMajorizedBy.of_strongMajorizedBy`,
  `Matrix.WeaklyMajorizedBy.of_directionalMajorizedBy`.
* `Matrix.colSum_eq_of_directionalMajorizedBy`, `Matrix.colSum_eq_of_strongMajorizedBy`,
  `Matrix.strongMajorizedBy_mul_iff_of_isUnit`, `Matrix.weaklyMajorizedBy_mul_iff_of_isUnit`,
  `Matrix.directionalMajorizedBy_mul_iff_of_isUnit`,
  `Matrix.strongMajorizedBy_smul_iff`, `Matrix.weaklyMajorizedBy_smul_iff`,
  `Matrix.directionalMajorizedBy_smul_iff`,
  `Matrix.strongMajorizedBy_add_replicateRow_iff`,
  `Matrix.weaklyMajorizedBy_add_replicateRow_iff`,
  `Matrix.directionalMajorizedBy_add_replicateRow_iff`.
* `Matrix.strongMajorizedBy_antisymm_iff_exists_permMatrix`,
  `Matrix.strongMajorizedBy_iff_exists_permMatrix_of_zeroOne`.
* `Matrix.exists_strongMajorizedBy_not_perm_fin2`,
  `Matrix.exists_weaklyMajorizedBy_not_directionalMajorizedBy_fin2`,
  `Matrix.exists_directionalMajorizedBy_not_strongMajorizedBy_fin42`.

## References

* Pavel Shteyner, *Majorizations for probability distributions, column stochastic matrices and
  their linear preservers*, arXiv:2504.07908 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

/-! ### 1. Canonical vector and matrix sets -/

namespace TauCeti

section CanonicalVecSets

variable {n : ℕ} {v : Fin n → ℝ}

/-- The set of `(0, 1)`-vectors in `Fin n → ℝ`. -/
def zeroOneVecSet (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∀ i, v i = 0 ∨ v i = 1}

/-- Definitional expansion of `TauCeti.zeroOneVecSet`. -/
theorem zeroOneVecSet_def : zeroOneVecSet n = {v | ∀ i, v i = 0 ∨ v i = 1} := by
  rw [zeroOneVecSet]

@[simp, grind =]
theorem mem_zeroOneVecSet_iff : v ∈ zeroOneVecSet n ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  rw [zeroOneVecSet_def]; rfl

/-- The hyperplane of zero-sum vectors in `Fin n → ℝ`. -/
def zeroSumVecSet (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∑ i, v i = 0}

/-- Definitional expansion of `TauCeti.zeroSumVecSet`. -/
theorem zeroSumVecSet_def : zeroSumVecSet n = {v | ∑ i, v i = 0} := by
  rw [zeroSumVecSet]

@[simp, grind =]
theorem mem_zeroSumVecSet_iff : v ∈ zeroSumVecSet n ↔ ∑ i, v i = 0 := by
  rw [zeroSumVecSet_def]; rfl

/-- The standard probability simplex of nonnegative vectors in `Fin n → ℝ` summing to `1`. -/
def probVecSet (n : ℕ) : Set (Fin n → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

/-- Definitional expansion of `TauCeti.probVecSet`. -/
theorem probVecSet_def : probVecSet n = {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  rw [probVecSet]

@[simp, grind =]
theorem mem_probVecSet_iff : v ∈ probVecSet n ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := by
  rw [probVecSet_def]; rfl

/-- Each standard basis vector `Pi.single i 1` belongs to `TauCeti.probVecSet n`. -/
theorem pi_single_one_mem_probVecSet (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ probVecSet n := by
  rw [mem_probVecSet_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The uniform vector `(n : ℝ)⁻¹ • 1` belongs to `TauCeti.probVecSet n` whenever `n ≠ 0`. -/
theorem uniform_mem_probVecSet [NeZero n] :
    ((n : ℝ)⁻¹ • fun _ : Fin n ↦ (1 : ℝ)) ∈ probVecSet n := by
  rw [mem_probVecSet_iff]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun _ ↦ ?_, by simp [hn]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  exact inv_nonneg.mpr (Nat.cast_nonneg n)

/-- `TauCeti.probVecSet n` is convex. -/
theorem convex_probVecSet : Convex ℝ (probVecSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_probVecSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
    mul_one, hab]

end CanonicalVecSets

end TauCeti

namespace Matrix

section CanonicalMatrixSets

variable {ι m : Type*}

/-- The set of `(0, 1)`-matrices over `ℝ` indexed by `ι × m`. -/
def zeroOneSet (ι m : Type*) : Set (Matrix ι m ℝ) :=
  {A | ∀ i j, A i j = 0 ∨ A i j = 1}

/-- Definitional expansion of `Matrix.zeroOneSet`. -/
theorem zeroOneSet_def : zeroOneSet ι m = {A | ∀ i j, A i j = 0 ∨ A i j = 1} := by
  rw [zeroOneSet]

@[simp, grind =]
theorem mem_zeroOneSet_iff {A : Matrix ι m ℝ} :
    A ∈ zeroOneSet ι m ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := by
  rw [zeroOneSet_def]; rfl

/-- Every permutation matrix belongs to `Matrix.zeroOneSet`. -/
theorem permMatrix_mem_zeroOneSet [DecidableEq ι] (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ ∈ zeroOneSet ι ι := by
  rw [mem_zeroOneSet_iff]
  intro i j
  simp only [PEquiv.toMatrix_toPEquiv_apply]
  by_cases h : σ i = j
  · simp [h]
  · simp [h]

/-- A replicated column lies in `Matrix.zeroOneSet` iff the vector lies in
`TauCeti.zeroOneVecSet`. -/
theorem replicateCol_mem_zeroOneSet_iff [Nonempty m] {n : ℕ} {v : Fin n → ℝ} :
    replicateCol m v ∈ zeroOneSet (Fin n) m ↔ v ∈ TauCeti.zeroOneVecSet n := by
  inhabit m
  simp only [mem_zeroOneSet_iff, replicateCol_apply, TauCeti.mem_zeroOneVecSet_iff]
  exact ⟨fun h i ↦ h i default, fun h i _ ↦ h i⟩

/-- A replicated row lies in `Matrix.zeroOneSet` iff the vector lies in
`TauCeti.zeroOneVecSet`. -/
theorem replicateRow_mem_zeroOneSet_iff [Nonempty ι] {n : ℕ} {v : Fin n → ℝ} :
    replicateRow ι v ∈ zeroOneSet ι (Fin n) ↔ v ∈ TauCeti.zeroOneVecSet n := by
  inhabit ι
  simp only [mem_zeroOneSet_iff, replicateRow_apply, TauCeti.mem_zeroOneVecSet_iff]
  exact ⟨fun h j ↦ h default j, fun h _ j ↦ h j⟩

/-- The set of rectangular column-stochastic matrices in `Matrix ι m ℝ`: entrywise nonnegative
matrices whose column sums equal `1`. -/
def colStochasticSet (ι m : Type*) [Fintype ι] : Set (Matrix ι m ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1}

/-- Definitional expansion of `Matrix.colStochasticSet`. -/
theorem colStochasticSet_def [Fintype ι] :
    colStochasticSet ι m = {A | (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1} := by
  rw [colStochasticSet]

@[simp, grind =]
theorem mem_colStochasticSet_iff [Fintype ι] {A : Matrix ι m ℝ} :
    A ∈ colStochasticSet ι m ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 := by
  rw [colStochasticSet_def]; rfl

/-- On square matrices, `Matrix.colStochasticSet ι ι` coincides with Mathlib's
`Matrix.colStochastic ℝ ι`. -/
theorem mem_colStochasticSet_same_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    A ∈ colStochasticSet ι ι ↔ A ∈ colStochastic ℝ ι := by
  rw [mem_colStochasticSet_iff, mem_colStochastic_iff_sum]

/-- The uniform `Fin n × m` matrix `(n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)` belongs to
`Matrix.colStochasticSet (Fin n) m` whenever `n ≠ 0`. -/
theorem uniform_mem_colStochasticSet (n : ℕ) (m : Type*) [NeZero n] :
    (n : ℝ)⁻¹ • Matrix.of (fun (_ : Fin n) (_ : m) ↦ (1 : ℝ)) ∈
      colStochasticSet (Fin n) m := by
  rw [mem_colStochasticSet_iff]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · simp [hn]

/-- A matrix `A : Matrix (Fin n) m ℝ` belongs to `Matrix.colStochasticSet` iff each of its
columns belongs to `TauCeti.probVecSet n`. -/
theorem mem_colStochasticSet_iff_col_mem_probVecSet {n : ℕ} {A : Matrix (Fin n) m ℝ} :
    A ∈ colStochasticSet (Fin n) m ↔ ∀ j, A.col j ∈ TauCeti.probVecSet n := by
  simp only [mem_colStochasticSet_iff, TauCeti.mem_probVecSet_iff, col_apply]
  exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨fun i ↦ h1 i j, h2 j⟩,
    fun h ↦ ⟨fun i j ↦ (h j).1 i, fun j ↦ (h j).2⟩⟩

/-- Any probability vector replicated across columns gives a rectangular column-stochastic
matrix. -/
theorem replicateCol_mem_colStochasticSet_of_mem {n : ℕ} (m : Type*) {v : Fin n → ℝ}
    (hv : v ∈ TauCeti.probVecSet n) :
    replicateCol m v ∈ colStochasticSet (Fin n) m := by
  rw [mem_colStochasticSet_iff_col_mem_probVecSet]
  intro j
  simpa [col_apply] using hv

/-- For nonempty `m`, a replicated column lies in `Matrix.colStochasticSet` iff the vector lies
in `TauCeti.probVecSet`. -/
theorem replicateCol_mem_colStochasticSet_iff [Nonempty m] {n : ℕ} {v : Fin n → ℝ} :
    replicateCol m v ∈ colStochasticSet (Fin n) m ↔ v ∈ TauCeti.probVecSet n := by
  inhabit m
  rw [mem_colStochasticSet_iff_col_mem_probVecSet]
  refine ⟨fun h ↦ ?_, fun h j ↦ by simpa [col_apply] using h⟩
  simpa [col_apply] using h default

/-- `Matrix.colStochasticSet ι m` is convex. -/
theorem convex_colStochasticSet [Fintype ι] : Convex ℝ (colStochasticSet ι m) := by
  intro A hA B hB a b ha hb hab
  rw [mem_colStochasticSet_iff] at hA hB ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hA.1 i j)) (mul_nonneg hb (hB.1 i j)), fun j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hA.2 j, hB.2 j, mul_one, hab]

/-- Product of two rectangular column-stochastic matrices is column-stochastic. -/
theorem mul_mem_colStochasticSet {κ ι m : Type*} [Fintype κ] [Fintype ι]
    {C : Matrix κ ι ℝ} {A : Matrix ι m ℝ}
    (hC : C ∈ colStochasticSet κ ι) (hA : A ∈ colStochasticSet ι m) :
    C * A ∈ colStochasticSet κ m := by
  rw [mem_colStochasticSet_iff] at hC hA ⊢
  refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC.1 i k) (hA.1 k j), fun j ↦ ?_⟩
  calc ∑ i, (C * A) i j
      = ∑ i, ∑ k, C i k * A k j := by simp only [Matrix.mul_apply]
    _ = ∑ k, (∑ i, C i k) * A k j := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, A k j := by simp [hC.2]
    _ = 1 := hA.2 j

/-- Left multiplication by a doubly stochastic matrix preserves `Matrix.colStochasticSet`. -/
theorem doublyStochastic_mul_mem_colStochasticSet [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {A : Matrix ι m ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) (hA : A ∈ colStochasticSet ι m) :
    D * A ∈ colStochasticSet ι m :=
  mul_mem_colStochasticSet
    (mem_colStochasticSet_same_iff.mpr
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hD).2) hA

end CanonicalMatrixSets

end Matrix

/-! ### 2. Vector majorization extensions -/

namespace TauCeti

section VectorMajorization

variable {n : ℕ}

/-- **Rado's theorem (unsorted form):** `a ≺ b` iff `a` lies in the convex hull of the
permutation orbit of `b`. -/
theorem majorizedBy_iff_mem_convexHull_perm {a b : Fin n → ℝ} :
    MajorizedBy a b ↔ a ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ b ∘ σ) := by
  have hrange : (Set.range fun σ : Equiv.Perm (Fin n) ↦ decSort b ∘ σ) =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ b ∘ σ := by
    ext x
    simp only [Set.mem_range, decSort_eq_comp_sortDesc]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨Tuple.sortDesc b * σ, hσ⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨(Tuple.sortDesc b)⁻¹ * σ, by
        ext i; simpa [Equiv.Perm.coe_mul] using congr_fun hσ i⟩⟩
  rw [← hrange, mem_convexHull_range_comp_perm_iff (decSort_antitone b),
    majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_iff, sum_decSort]
  simp only [decSort_eq_comp_sortDesc]

/-- **Hardy–Littlewood–Pólya theorem:** `a ≺ b` iff `a = D *ᵥ b` for some doubly stochastic
matrix `D`. -/
theorem majorizedBy_iff_exists_doublyStochastic {a b : Fin n → ℝ} :
    MajorizedBy a b ↔ ∃ D ∈ doublyStochastic ℝ (Fin n), a = D *ᵥ b := by
  rw [majorizedBy_iff_mem_convexHull_perm]
  have hlin : IsLinearMap ℝ fun D : Matrix (Fin n) (Fin n) ℝ ↦ D *ᵥ b :=
    ⟨fun D₁ D₂ ↦ Matrix.add_mulVec D₁ D₂ b, fun c D ↦ Matrix.smul_mulVec c D b⟩
  have himage : (fun D : Matrix (Fin n) (Fin n) ℝ ↦ D *ᵥ b) ''
        {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ b ∘ σ := by
    ext x
    simp [Matrix.permMatrix_mulVec, eq_comm]
  rw [← himage, ← hlin.image_convexHull, ← doublyStochastic_eq_convexHull_permMatrix,
    Set.mem_image]
  refine ⟨fun ⟨D, hD, hDa⟩ ↦ ⟨D, hD, hDa.symm⟩, fun ⟨D, hD, hDa⟩ ↦ ⟨D, hD, hDa.symm⟩⟩

/-- Antisymmetry of vector majorization expressed via permutation matrices:
`a ≺ b ∧ b ≺ a` iff `a = σ.permMatrix ℝ *ᵥ b` for some permutation `σ`. -/
theorem majorizedBy_antisymm_iff_exists_permMatrix {a b : Fin n → ℝ} :
    MajorizedBy a b ∧ MajorizedBy b a ↔ ∃ σ : Equiv.Perm (Fin n), a = σ.permMatrix ℝ *ᵥ b := by
  rw [majorizedBy_antisymm_iff]
  simp only [Matrix.permMatrix_mulVec]

/-- Adding a constant vector simultaneously to both arguments preserves vector majorization. -/
theorem majorizedBy_add_const_iff {a b : Fin n → ℝ} (c : ℝ) :
    MajorizedBy (a + fun _ ↦ c) (b + fun _ ↦ c) ↔ MajorizedBy a b := by
  simp only [majorizedBy_iff_exists_doublyStochastic]
  refine exists_congr fun D ↦ and_congr_right fun hD ↦ ?_
  have hconst : D *ᵥ (fun _ : Fin n ↦ c) = fun _ ↦ c := by
    rw [show (fun _ : Fin n ↦ c) = c • (1 : Fin n → ℝ) from by ext; simp, Matrix.mulVec_smul,
      mulVec_one_of_mem_doublyStochastic hD]
  rw [Matrix.mulVec_add, hconst]
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [Pi.add_apply] at hi
    linarith
  · intro h
    rw [h]

/-- Scaling both arguments by a nonzero scalar preserves vector majorization. -/
theorem majorizedBy_smul_iff {a b : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0) :
    MajorizedBy (c • a) (c • b) ↔ MajorizedBy a b :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Vector majorization on `Fin 1 → ℝ` reduces to equality. -/
theorem majorizedBy_fin1_iff {a b : Fin 1 → ℝ} :
    MajorizedBy a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ MajorizedBy.refl a⟩
  have hsum := h.sum_eq
  simp only [Fin.sum_univ_one] at hsum
  ext i
  fin_cases i
  exact hsum

/-- On `(0, 1)`-vectors, `a ≺ b` iff `a` and `b` have equal total sum. -/
theorem majorizedBy_zeroOneVecSet_iff {a b : Fin n → ℝ}
    (ha : a ∈ zeroOneVecSet n) (hb : b ∈ zeroOneVecSet n) :
    MajorizedBy a b ↔ ∑ i, a i = ∑ i, b i := by
  refine ⟨fun h ↦ h.sum_eq, fun hsum ↦ ?_⟩
  rw [mem_zeroOneVecSet_iff] at ha hb
  have hcard_eq : (univ.filter fun i : Fin n ↦ a i = 1).card =
      (univ.filter fun i : Fin n ↦ b i = 1).card := by
    have hsum_card (v : Fin n → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
        ∑ i, v i = ((univ.filter fun i : Fin n ↦ v i = 1).card : ℝ) := by
      rw [← sum_filter_add_sum_filter_not univ (fun i ↦ v i = 1)]
      have h0 : ∑ i ∈ univ.filter (fun i ↦ ¬ v i = 1), v i = 0 :=
        sum_eq_zero fun i hi ↦ (hv i).resolve_right (mem_filter.mp hi).2
      have h1 : ∑ i ∈ univ.filter (fun i ↦ v i = 1), v i =
          ((univ.filter fun i : Fin n ↦ v i = 1).card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      rw [h1, h0, add_zero]
    rw [hsum_card a ha, hsum_card b hb] at hsum
    exact Nat.cast_injective hsum
  have hc1 : Fintype.card {i : Fin n // a i = 1} = Fintype.card {i : Fin n // b i = 1} := by
    simpa [Fintype.card_subtype] using hcard_eq
  have hc2 : Fintype.card {i : Fin n // a i ≠ 1} = Fintype.card {i : Fin n // b i ≠ 1} := by
    rw [show Fintype.card {i : Fin n // a i ≠ 1} = Fintype.card {i : Fin n // ¬ a i = 1} from rfl,
      show Fintype.card {i : Fin n // b i ≠ 1} = Fintype.card {i : Fin n // ¬ b i = 1} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i : Fin n ↦ a i = 1)).symm.trans
      ((Equiv.sumCongr (Fintype.equivOfCardEq hc1) (Fintype.equivOfCardEq hc2)).trans
        (Equiv.sumCompl (fun i : Fin n ↦ b i = 1)))
  have hcomp : a = b ∘ σ := by
    ext i
    simp only [Function.comp_apply, σ, Equiv.trans_apply]
    by_cases hai : a i = 1
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n ↦ a i = 1) hai]
      have hbi : b ((Fintype.equivOfCardEq hc1) ⟨i, hai⟩).val = 1 :=
        ((Fintype.equivOfCardEq hc1) ⟨i, hai⟩).property
      simpa [hai] using hbi.symm
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n ↦ a i = 1) hai]
      have ha0 : a i = 0 := (ha i).resolve_right hai
      have hbne : b ((Fintype.equivOfCardEq hc2) ⟨i, hai⟩).val ≠ 1 :=
        ((Fintype.equivOfCardEq hc2) ⟨i, hai⟩).property
      have hb0 : b ((Fintype.equivOfCardEq hc2) ⟨i, hai⟩).val = 0 :=
        (hb _).resolve_right hbne
      simpa [ha0] using hb0.symm
  rw [hcomp]
  exact (MajorizedBy.refl b).comp_perm_left σ

/-- Any majorized pair of `(0, 1)`-vectors differs by a coordinate permutation. -/
theorem exists_perm_of_majorizedBy_zeroOneVecSet {a b : Fin n → ℝ}
    (ha : a ∈ zeroOneVecSet n) (hb : b ∈ zeroOneVecSet n) (h : MajorizedBy a b) :
    ∃ σ : Equiv.Perm (Fin n), a = b ∘ σ := by
  have hba : MajorizedBy b a := (majorizedBy_zeroOneVecSet_iff hb ha).mpr h.sum_eq.symm
  exact majorizedBy_antisymm_iff.mp ⟨h, hba⟩

/-- Reduction of vector majorization to the probability simplex `TauCeti.probVecSet n` by
translating by a constant `c` and normalizing by the positive total sum. -/
theorem majorizedBy_prob_reduction {a b : Fin n → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i + c) (hb : ∀ i, 0 ≤ b i + c) (hsum : ∑ i, a i = ∑ i, b i)
    (hpos : 0 < ∑ i, a i + (n : ℝ) * c) :
    (∑ i, a i + (n : ℝ) * c)⁻¹ • (a + fun _ ↦ c) ∈ probVecSet n ∧
      (∑ i, a i + (n : ℝ) * c)⁻¹ • (b + fun _ ↦ c) ∈ probVecSet n ∧
      (MajorizedBy a b ↔
        MajorizedBy ((∑ i, a i + (n : ℝ) * c)⁻¹ • (a + fun _ ↦ c))
          ((∑ i, a i + (n : ℝ) * c)⁻¹ • (b + fun _ ↦ c))) := by
  set s : ℝ := ∑ i, a i + (n : ℝ) * c
  have hs0 : s ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_probVecSet_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (ha i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← mul_sum, sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel₀ hs0
  · rw [mem_probVecSet_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hb i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← mul_sum, sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hsum]
    exact inv_mul_cancel₀ hs0
  · rw [majorizedBy_smul_iff (inv_ne_zero hs0), majorizedBy_add_const_iff]

end VectorMajorization

end TauCeti

/-! ### 3. Matrix majorization orders and core properties -/

namespace Matrix

section MatrixOrders

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strong matrix majorization (`A ≺^s B`):** `A = D * B` for some doubly stochastic matrix `D`.
-/
def StrongMajorizedBy (A B : Matrix ι m ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, A = D * B

/-- Definitional expansion of `Matrix.StrongMajorizedBy`. -/
theorem strongMajorizedBy_def {A B : Matrix ι m ℝ} :
    StrongMajorizedBy A B ↔ ∃ D ∈ doublyStochastic ℝ ι, A = D * B := by
  rw [StrongMajorizedBy]

@[simp, grind =]
theorem strongMajorizedBy_iff {A B : Matrix ι m ℝ} :
    StrongMajorizedBy A B ↔ ∃ D ∈ doublyStochastic ℝ ι, A = D * B :=
  strongMajorizedBy_def

namespace StrongMajorizedBy

theorem refl (A : Matrix ι m ℝ) : StrongMajorizedBy A A :=
  strongMajorizedBy_def.mpr ⟨1, Submonoid.one_mem _, (Matrix.one_mul A).symm⟩

@[trans]
theorem trans {A B C : Matrix ι m ℝ} (hAB : StrongMajorizedBy A B)
    (hBC : StrongMajorizedBy B C) : StrongMajorizedBy A C := by
  obtain ⟨D₁, hD₁, rfl⟩ := strongMajorizedBy_def.mp hAB
  obtain ⟨D₂, hD₂, rfl⟩ := strongMajorizedBy_def.mp hBC
  exact strongMajorizedBy_def.mpr
    ⟨D₁ * D₂, Submonoid.mul_mem _ hD₁ hD₂, (Matrix.mul_assoc D₁ D₂ C).symm⟩

theorem of_eq_permMatrix_mul {A B : Matrix ι m ℝ} (σ : Equiv.Perm ι)
    (h : A = σ.permMatrix ℝ * B) : StrongMajorizedBy A B :=
  strongMajorizedBy_def.mpr ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, h⟩

end StrongMajorizedBy

/-- **Weak (row-stochastic) matrix majorization (`A ≺_w B`):** `A = R * B` for some
row-stochastic matrix `R`. -/
def WeaklyMajorizedBy (A B : Matrix ι m ℝ) : Prop :=
  ∃ R ∈ rowStochastic ℝ ι, A = R * B

/-- Definitional expansion of `Matrix.WeaklyMajorizedBy`. -/
theorem weaklyMajorizedBy_def {A B : Matrix ι m ℝ} :
    WeaklyMajorizedBy A B ↔ ∃ R ∈ rowStochastic ℝ ι, A = R * B := by
  rw [WeaklyMajorizedBy]

@[simp, grind =]
theorem weaklyMajorizedBy_iff {A B : Matrix ι m ℝ} :
    WeaklyMajorizedBy A B ↔ ∃ R ∈ rowStochastic ℝ ι, A = R * B :=
  weaklyMajorizedBy_def

namespace WeaklyMajorizedBy

theorem refl (A : Matrix ι m ℝ) : WeaklyMajorizedBy A A :=
  weaklyMajorizedBy_def.mpr ⟨1, Submonoid.one_mem _, (Matrix.one_mul A).symm⟩

@[trans]
theorem trans {A B C : Matrix ι m ℝ} (hAB : WeaklyMajorizedBy A B)
    (hBC : WeaklyMajorizedBy B C) : WeaklyMajorizedBy A C := by
  obtain ⟨R₁, hR₁, rfl⟩ := weaklyMajorizedBy_def.mp hAB
  obtain ⟨R₂, hR₂, rfl⟩ := weaklyMajorizedBy_def.mp hBC
  exact weaklyMajorizedBy_def.mpr
    ⟨R₁ * R₂, Submonoid.mul_mem _ hR₁ hR₂, (Matrix.mul_assoc R₁ R₂ C).symm⟩

/-- Strong majorization implies weak (row-stochastic) majorization. -/
theorem of_strongMajorizedBy {A B : Matrix ι m ℝ} (h : StrongMajorizedBy A B) :
    WeaklyMajorizedBy A B := by
  obtain ⟨D, hD, rfl⟩ := strongMajorizedBy_def.mp h
  exact weaklyMajorizedBy_def.mpr
    ⟨D, (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hD).1, rfl⟩

end WeaklyMajorizedBy

end MatrixOrders

section DirectionalOrder

variable {n : ℕ} {m : Type*} [Fintype m]

/-- **Directional matrix majorization (`A ≺^d B`):** every linear combination of the columns
satisfies vector majorization `A *ᵥ v ≺ B *ᵥ v`. -/
def DirectionalMajorizedBy (A B : Matrix (Fin n) m ℝ) : Prop :=
  ∀ v : m → ℝ, TauCeti.MajorizedBy (A *ᵥ v) (B *ᵥ v)

/-- Definitional expansion of `Matrix.DirectionalMajorizedBy`. -/
theorem directionalMajorizedBy_def {A B : Matrix (Fin n) m ℝ} :
    DirectionalMajorizedBy A B ↔ ∀ v : m → ℝ, TauCeti.MajorizedBy (A *ᵥ v) (B *ᵥ v) := by
  rw [DirectionalMajorizedBy]

@[grind =]
theorem directionalMajorizedBy_iff {A B : Matrix (Fin n) m ℝ} :
    DirectionalMajorizedBy A B ↔ ∀ v : m → ℝ, TauCeti.MajorizedBy (A *ᵥ v) (B *ᵥ v) :=
  directionalMajorizedBy_def

namespace DirectionalMajorizedBy

theorem refl (A : Matrix (Fin n) m ℝ) : DirectionalMajorizedBy A A :=
  directionalMajorizedBy_def.mpr fun v ↦ TauCeti.MajorizedBy.refl (A *ᵥ v)

@[trans]
theorem trans {A B C : Matrix (Fin n) m ℝ} (hAB : DirectionalMajorizedBy A B)
    (hBC : DirectionalMajorizedBy B C) : DirectionalMajorizedBy A C :=
  directionalMajorizedBy_def.mpr fun v ↦
    (directionalMajorizedBy_def.mp hAB v).trans (directionalMajorizedBy_def.mp hBC v)

/-- Strong majorization implies directional majorization. -/
theorem of_strongMajorizedBy {A B : Matrix (Fin n) m ℝ} (h : StrongMajorizedBy A B) :
    DirectionalMajorizedBy A B := by
  obtain ⟨D, hD, rfl⟩ := strongMajorizedBy_def.mp h
  refine directionalMajorizedBy_def.mpr fun v ↦ ?_
  rw [TauCeti.majorizedBy_iff_exists_doublyStochastic]
  exact ⟨D, hD, by rw [Matrix.mulVec_mulVec]⟩

end DirectionalMajorizedBy

end DirectionalOrder

section VectorColumnBridge

/-- Strong majorization of single-column matrices `Matrix.replicateCol m a` and
`Matrix.replicateCol m b` is equivalent to vector majorization `a ≺ b`. -/
theorem strongMajorizedBy_replicateCol_iff {n : ℕ} {m : Type*} [Nonempty m] (a b : Fin n → ℝ) :
    StrongMajorizedBy (replicateCol m a) (replicateCol m b) ↔ TauCeti.MajorizedBy a b := by
  rw [strongMajorizedBy_def, TauCeti.majorizedBy_iff_exists_doublyStochastic]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.replicateCol_mulVec, Matrix.replicateCol_inj]

/-- Directional majorization of single-column matrices `Matrix.replicateCol m a` and
`Matrix.replicateCol m b` is equivalent to vector majorization `a ≺ b`. -/
theorem directionalMajorizedBy_replicateCol_iff {n : ℕ} {m : Type*} [Fintype m] [Nonempty m]
    (a b : Fin n → ℝ) :
    DirectionalMajorizedBy (replicateCol m a) (replicateCol m b) ↔ TauCeti.MajorizedBy a b := by
  refine ⟨fun h ↦ ?_, fun h ↦
    DirectionalMajorizedBy.of_strongMajorizedBy ((strongMajorizedBy_replicateCol_iff a b).mpr h)⟩
  classical
  inhabit m
  have hv := directionalMajorizedBy_def.mp h (Pi.single default 1)
  have hcol (v : Fin n → ℝ) : replicateCol m v *ᵥ Pi.single default 1 = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hcol a, hcol b] at hv

end VectorColumnBridge

section HierarchyAndColSum

private lemma mem_convexHull_range_rows_iff {n : ℕ} {m : Type*} {B : Matrix (Fin n) m ℝ}
    {x : m → ℝ} :
    x ∈ convexHull ℝ (Set.range fun k : Fin n ↦ B k) ↔
      ∃ r : Fin n → ℝ, (∀ k, 0 ≤ r k) ∧ ∑ k, r k = 1 ∧ ∑ k, r k • B k = x := by
  classical
  constructor
  · intro hx
    let T : Set (m → ℝ) :=
      {y | ∃ r : Fin n → ℝ, (∀ k, 0 ≤ r k) ∧ ∑ k, r k = 1 ∧ ∑ k, r k • B k = y}
    have hsub : Set.range (fun k : Fin n ↦ B k) ⊆ T := by
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k (1 : ℝ), fun j ↦ ?_, by simp, ?_⟩
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
      · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same, one_smul]
    have hconv : Convex ℝ T := by
      rintro y₁ ⟨r₁, hr₁0, hr₁1, rfl⟩ y₂ ⟨r₂, hr₂0, hr₂1, rfl⟩ a b ha hb hab
      refine ⟨a • r₁ + b • r₂, fun k ↦ add_nonneg (mul_nonneg ha (hr₁0 k)) (mul_nonneg hb (hr₂0 k)),
        ?_, ?_⟩
      · simp [sum_add_distrib, ← mul_sum, hr₁1, hr₂1, hab]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨r, hr0, hr1, rfl⟩
    exact mem_convexHull_of_exists_fintype r B hr0 hr1 Set.mem_range_self rfl

/-- Directional majorization implies weak (row-stochastic) majorization via Hahn–Banach
separation of each row of `A` from the convex hull of the rows of `B`. -/
theorem WeaklyMajorizedBy.of_directionalMajorizedBy {n : ℕ} {m : Type*} [Fintype m]
    {A B : Matrix (Fin n) m ℝ} (h : DirectionalMajorizedBy A B) :
    WeaklyMajorizedBy A B := by
  classical
  let S : Set (m → ℝ) := convexHull ℝ (Set.range fun k : Fin n ↦ B k)
  have hrow : ∀ i : Fin n, A i ∈ S := by
    intro i
    by_contra hAi
    obtain ⟨f, u, hfS, hfu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range _).isClosed_convexHull ℝ) hAi
    let v : m → ℝ := fun j ↦ f (Pi.single j 1)
    have hf_dot (x : m → ℝ) : f x = x ⬝ᵥ v := by
      have hx_eq : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hx_eq]
      simp only [map_sum, map_smul, dotProduct, v, smul_eq_mul]
    have hAi_gt : u < (A *ᵥ v) i := by
      simpa [mulVec, hf_dot (A i)] using hfu
    have hBk_le : ∀ k : Fin n, (B *ᵥ v) k ≤ u := fun k ↦ by
      have hk := hfS (B k) (subset_convexHull ℝ _ ⟨k, rfl⟩)
      simpa [mulVec, hf_dot (B k)] using hk.le
    have hAi_le : (A *ᵥ v) i ≤ u :=
      (directionalMajorizedBy_def.mp h v).weaklySubmajorizedBy.le_of_forall_le hBk_le i
    exact hAi_gt.not_ge hAi_le
  have hweights : ∀ i : Fin n,
      ∃ r : Fin n → ℝ, (∀ k, 0 ≤ r k) ∧ ∑ k, r k = 1 ∧ ∑ k, r k • B k = A i :=
    fun i ↦ mem_convexHull_range_rows_iff.mp (hrow i)
  choose R hR0 hR1 hRB using hweights
  refine weaklyMajorizedBy_def.mpr ⟨Matrix.of R, ?_, ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    exact ⟨fun i k ↦ hR0 i k, fun i ↦ hR1 i⟩
  · ext i j
    have hrow_i := congr_fun (hRB i) j
    simpa [Matrix.mul_apply] using hrow_i.symm

/-- Directional majorization preserves every column sum. -/
theorem colSum_eq_of_directionalMajorizedBy {n : ℕ} {m : Type*} [Fintype m]
    {A B : Matrix (Fin n) m ℝ} (h : DirectionalMajorizedBy A B) (j : m) :
    ∑ i, A i j = ∑ i, B i j := by
  classical
  have hsum := (directionalMajorizedBy_def.mp h (Pi.single j 1)).sum_eq
  simpa [Matrix.mulVec_single] using hsum

/-- Strong majorization preserves every column sum. -/
theorem colSum_eq_of_strongMajorizedBy {ι m : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} (h : StrongMajorizedBy A B) (j : m) :
    ∑ i, A i j = ∑ i, B i j := by
  obtain ⟨D, hD, rfl⟩ := strongMajorizedBy_def.mp h
  calc ∑ i, (D * B) i j
      = ∑ i, ∑ k, D i k * B k j := by simp only [Matrix.mul_apply]
    _ = ∑ k, (∑ i, D i k) * B k j := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, B k j := by simp [sum_col_of_mem_doublyStochastic hD]

end HierarchyAndColSum

section Invariance

variable {ι m p : Type*}

/-- Strong majorization is preserved under right multiplication by any matrix. -/
theorem StrongMajorizedBy.mul_right [Fintype ι] [DecidableEq ι] [Fintype m]
    {A B : Matrix ι m ℝ} (h : StrongMajorizedBy A B) (Y : Matrix m p ℝ) :
    StrongMajorizedBy (A * Y) (B * Y) := by
  obtain ⟨D, hD, rfl⟩ := strongMajorizedBy_def.mp h
  exact strongMajorizedBy_def.mpr ⟨D, hD, Matrix.mul_assoc D B Y⟩

/-- Right multiplication by an invertible square matrix preserves strong majorization in both
directions. -/
theorem strongMajorizedBy_mul_iff_of_isUnit [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {A B : Matrix ι m ℝ} {Y : Matrix m m ℝ} (hY : IsUnit Y) :
    StrongMajorizedBy (A * Y) (B * Y) ↔ StrongMajorizedBy A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right Y⟩
  obtain ⟨u, rfl⟩ := hY
  simpa [Matrix.mul_assoc] using h.mul_right (↑u⁻¹ : Matrix m m ℝ)

/-- Weak majorization is preserved under right multiplication by any matrix. -/
theorem WeaklyMajorizedBy.mul_right [Fintype ι] [DecidableEq ι] [Fintype m]
    {A B : Matrix ι m ℝ} (h : WeaklyMajorizedBy A B) (Y : Matrix m p ℝ) :
    WeaklyMajorizedBy (A * Y) (B * Y) := by
  obtain ⟨R, hR, rfl⟩ := weaklyMajorizedBy_def.mp h
  exact weaklyMajorizedBy_def.mpr ⟨R, hR, Matrix.mul_assoc R B Y⟩

/-- Right multiplication by an invertible square matrix preserves weak majorization in both
directions. -/
theorem weaklyMajorizedBy_mul_iff_of_isUnit [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {A B : Matrix ι m ℝ} {Y : Matrix m m ℝ} (hY : IsUnit Y) :
    WeaklyMajorizedBy (A * Y) (B * Y) ↔ WeaklyMajorizedBy A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right Y⟩
  obtain ⟨u, rfl⟩ := hY
  simpa [Matrix.mul_assoc] using h.mul_right (↑u⁻¹ : Matrix m m ℝ)

/-- Directional majorization is preserved under right multiplication by any matrix. -/
theorem DirectionalMajorizedBy.mul_right {n : ℕ} [Fintype m] [Fintype p]
    {A B : Matrix (Fin n) m ℝ} (h : DirectionalMajorizedBy A B) (Y : Matrix m p ℝ) :
    DirectionalMajorizedBy (A * Y) (B * Y) :=
  directionalMajorizedBy_def.mpr fun v ↦ by
    simpa [Matrix.mulVec_mulVec] using directionalMajorizedBy_def.mp h (Y *ᵥ v)

/-- Right multiplication by an invertible square matrix preserves directional majorization in
both directions. -/
theorem directionalMajorizedBy_mul_iff_of_isUnit {n : ℕ} [Fintype m] [DecidableEq m]
    {A B : Matrix (Fin n) m ℝ} {Y : Matrix m m ℝ} (hY : IsUnit Y) :
    DirectionalMajorizedBy (A * Y) (B * Y) ↔ DirectionalMajorizedBy A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right Y⟩
  obtain ⟨u, rfl⟩ := hY
  simpa [Matrix.mul_assoc] using h.mul_right (↑u⁻¹ : Matrix m m ℝ)

/-- Strong majorization is preserved under arbitrary scalar multiplication. -/
theorem StrongMajorizedBy.smul [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} (h : StrongMajorizedBy A B) (c : ℝ) :
    StrongMajorizedBy (c • A) (c • B) := by
  obtain ⟨D, hD, rfl⟩ := strongMajorizedBy_def.mp h
  exact strongMajorizedBy_def.mpr ⟨D, hD, (Matrix.mul_smul D c B).symm⟩

/-- Nonzero scalar multiplication preserves strong majorization in both directions. -/
theorem strongMajorizedBy_smul_iff [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} {c : ℝ} (hc : c ≠ 0) :
    StrongMajorizedBy (c • A) (c • B) ↔ StrongMajorizedBy A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Weak majorization is preserved under arbitrary scalar multiplication. -/
theorem WeaklyMajorizedBy.smul [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} (h : WeaklyMajorizedBy A B) (c : ℝ) :
    WeaklyMajorizedBy (c • A) (c • B) := by
  obtain ⟨R, hR, rfl⟩ := weaklyMajorizedBy_def.mp h
  exact weaklyMajorizedBy_def.mpr ⟨R, hR, (Matrix.mul_smul R c B).symm⟩

/-- Nonzero scalar multiplication preserves weak majorization in both directions. -/
theorem weaklyMajorizedBy_smul_iff [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} {c : ℝ} (hc : c ≠ 0) :
    WeaklyMajorizedBy (c • A) (c • B) ↔ WeaklyMajorizedBy A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Directional majorization is preserved under arbitrary scalar multiplication. -/
theorem DirectionalMajorizedBy.smul {n : ℕ} [Fintype m]
    {A B : Matrix (Fin n) m ℝ} (h : DirectionalMajorizedBy A B) (c : ℝ) :
    DirectionalMajorizedBy (c • A) (c • B) :=
  directionalMajorizedBy_def.mpr fun v ↦ by
    simpa [Matrix.smul_mulVec] using (directionalMajorizedBy_def.mp h v).smul c

/-- Nonzero scalar multiplication preserves directional majorization in both directions. -/
theorem directionalMajorizedBy_smul_iff {n : ℕ} [Fintype m]
    {A B : Matrix (Fin n) m ℝ} {c : ℝ} (hc : c ≠ 0) :
    DirectionalMajorizedBy (c • A) (c • B) ↔ DirectionalMajorizedBy A B :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

private lemma rowStochastic_mul_replicateRow [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R ∈ rowStochastic ℝ ι) (v : m → ℝ) :
    R * replicateRow ι v = replicateRow ι v := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hR i]

/-- Rank-one constant-column shifts preserve strong majorization in both directions. -/
theorem strongMajorizedBy_add_replicateRow_iff [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} (v : m → ℝ) :
    StrongMajorizedBy (A + replicateRow ι v) (B + replicateRow ι v) ↔
      StrongMajorizedBy A B := by
  simp only [strongMajorizedBy_def]
  refine exists_congr fun D ↦ and_congr_right fun hD ↦ ?_
  have hDR : D * replicateRow ι v = replicateRow ι v :=
    rowStochastic_mul_replicateRow
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hD).1 v
  rw [Matrix.mul_add, hDR, add_left_inj]

/-- Rank-one constant-column shifts preserve weak majorization in both directions. -/
theorem weaklyMajorizedBy_add_replicateRow_iff [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι m ℝ} (v : m → ℝ) :
    WeaklyMajorizedBy (A + replicateRow ι v) (B + replicateRow ι v) ↔
      WeaklyMajorizedBy A B := by
  simp only [weaklyMajorizedBy_def]
  refine exists_congr fun R ↦ and_congr_right fun hR ↦ ?_
  rw [Matrix.mul_add, rowStochastic_mul_replicateRow hR v, add_left_inj]

/-- Rank-one constant-column shifts preserve directional majorization in both directions. -/
theorem directionalMajorizedBy_add_replicateRow_iff {n : ℕ} [Fintype m]
    {A B : Matrix (Fin n) m ℝ} (v : m → ℝ) :
    DirectionalMajorizedBy (A + replicateRow (Fin n) v) (B + replicateRow (Fin n) v) ↔
      DirectionalMajorizedBy A B := by
  simp only [directionalMajorizedBy_def, Matrix.add_mulVec,
    Matrix.replicateRow_mulVec_eq_const]
  exact forall_congr' fun w ↦ TauCeti.majorizedBy_add_const_iff (v ⬝ᵥ w)

end Invariance

section AntisymmetryAndRigidity

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_sum_mul_sub_sq_eq_of_mem_doublyStochastic {A B : Matrix ι m ℝ}
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) (hA : A = D * B) (k : m) :
    ∑ i : ι, ∑ j : ι, D i j * (B j k - A i k) ^ 2 =
      ∑ j : ι, B j k ^ 2 - ∑ i : ι, A i k ^ 2 := by
  have hexp : ∀ i j : ι,
      D i j * (B j k - A i k) ^ 2 =
        D i j * B j k ^ 2 - 2 * (A i k * (D i j * B j k)) + D i j * A i k ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ i : ι, ∑ j : ι, D i j * B j k ^ 2 = ∑ j : ι, B j k ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hD, one_mul]
  have h2 : ∑ i : ι, ∑ j : ι, 2 * (A i k * (D i j * B j k)) = 2 * ∑ i : ι, A i k ^ 2 := by
    simp_rw [← Finset.mul_sum]
    have hmul : ∀ i : ι, ∑ j : ι, D i j * B j k = A i k := fun i ↦ by
      simpa [Matrix.mul_apply] using (congrFun (congrFun hA i) k).symm
    simp [hmul, sq]
  have h3 : ∑ i : ι, ∑ j : ι, D i j * A i k ^ 2 = ∑ i : ι, A i k ^ 2 := by
    simp only [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hD, one_mul]
  rw [h1, h2, h3]
  ring

private lemma exists_permMatrix_of_doublyStochastic_sum_sq_eq {A B : Matrix ι m ℝ}
    {D : Matrix ι ι ℝ} (hD : D ∈ doublyStochastic ℝ ι) (hA : A = D * B)
    (hsq : ∀ k : m, ∑ i : ι, A i k ^ 2 = ∑ j : ι, B j k ^ 2) :
    ∃ σ : Equiv.Perm ι, A = σ.permMatrix ℝ * B := by
  have hzero : ∀ k i j, D i j * (B j k - A i k) ^ 2 = 0 := by
    intro k
    have hsum0 : ∑ i : ι, ∑ j : ι, D i j * (B j k - A i k) ^ 2 = 0 := by
      rw [sum_sum_mul_sub_sq_eq_of_mem_doublyStochastic hD hA k, hsq k, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ∑ j : ι, D i j * (B j k - A i k) ^ 2 := fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hD) (sq_nonneg _)
    intro i j
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hD) (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
  obtain ⟨w, hw0, hw1, hwD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  have hσ_ex : ∃ σ : Equiv.Perm ι, 0 < w σ := by
    by_contra hnone
    push Not at hnone
    have hsumw : ∑ σ : Equiv.Perm ι, w σ = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ le_antisymm (hnone σ) (hw0 σ)
    linarith
  obtain ⟨σ, hσpos⟩ := hσ_ex
  refine ⟨σ, ?_⟩
  ext i k
  have hD_pos : 0 < D i (σ i) := by
    have hle := Matrix.weight_le_sum_permMatrix Finset.univ w (fun τ _ ↦ hw0 τ)
      (Finset.mem_univ σ) i
    rw [hwD] at hle
    exact hσpos.trans_le hle
  have hmul0 := hzero k i (σ i)
  have hsq0 : (B (σ i) k - A i k) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hD_pos.ne'
  have heq : A i k = B (σ i) k := by linarith [sq_eq_zero_iff.mp hsq0]
  have hpm : (σ.permMatrix ℝ * B) i k = B (σ i) k := by
    simp [Matrix.mul_apply]
  rw [heq, hpm]

/-- **Antisymmetry of strong matrix majorization:** `A ≺^s B ∧ B ≺^s A` iff `A` and `B`
differ by a row permutation `σ.permMatrix ℝ`. -/
theorem strongMajorizedBy_antisymm_iff_exists_permMatrix {A B : Matrix ι m ℝ} :
    StrongMajorizedBy A B ∧ StrongMajorizedBy B A ↔
      ∃ σ : Equiv.Perm ι, A = σ.permMatrix ℝ * B := by
  constructor
  · rintro ⟨hAB, hBA⟩
    obtain ⟨D₁, hD₁, hA⟩ := strongMajorizedBy_def.mp hAB
    obtain ⟨D₂, hD₂, hB⟩ := strongMajorizedBy_def.mp hBA
    refine exists_permMatrix_of_doublyStochastic_sum_sq_eq hD₁ hA fun k ↦ le_antisymm ?_ ?_
    · have h0 : 0 ≤ ∑ j : ι, B j k ^ 2 - ∑ i : ι, A i k ^ 2 := by
        rw [← sum_sum_mul_sub_sq_eq_of_mem_doublyStochastic hD₁ hA k]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (nonneg_of_mem_doublyStochastic hD₁) (sq_nonneg _)
      linarith
    · have h0 : 0 ≤ ∑ i : ι, A i k ^ 2 - ∑ j : ι, B j k ^ 2 := by
        rw [← sum_sum_mul_sub_sq_eq_of_mem_doublyStochastic hD₂ hB k]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (nonneg_of_mem_doublyStochastic hD₂) (sq_nonneg _)
      linarith
  · rintro ⟨σ, rfl⟩
    refine ⟨StrongMajorizedBy.of_eq_permMatrix_mul σ rfl,
      StrongMajorizedBy.of_eq_permMatrix_mul σ⁻¹ ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
      Matrix.one_mul]

/-- **`(0, 1)`-matrix rigidity:** if `A` and `B` are `(0, 1)`-matrices, then `A ≺^s B` iff
`A` is obtained from `B` by a row permutation. -/
theorem strongMajorizedBy_iff_exists_permMatrix_of_zeroOne {A B : Matrix ι m ℝ}
    (hA : A ∈ zeroOneSet ι m) (hB : B ∈ zeroOneSet ι m) :
    StrongMajorizedBy A B ↔ ∃ σ : Equiv.Perm ι, A = σ.permMatrix ℝ * B := by
  refine ⟨fun hAB ↦ ?_, fun ⟨σ, hσ⟩ ↦ StrongMajorizedBy.of_eq_permMatrix_mul σ hσ⟩
  obtain ⟨D, hD, hAD⟩ := strongMajorizedBy_def.mp hAB
  rw [mem_zeroOneSet_iff] at hA hB
  refine exists_permMatrix_of_doublyStochastic_sum_sq_eq hD hAD fun k ↦ ?_
  have hsq_eq (M : Matrix ι m ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (i : ι) :
      M i k ^ 2 = M i k := by
    rcases hM i k with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsq_eq A hA, hsq_eq B hB]
  exact colSum_eq_of_strongMajorizedBy hAB k

end AntisymmetryAndRigidity

/-! ### 4. Concrete low-dimensional non-vacuity and separation witnesses -/

section Witnesses

/-- Active `Fin 2 × Fin 2` witness for `Matrix.StrongMajorizedBy` that is not a permutation of
rows: the uniform `1/2` matrix is strongly majorized by the identity matrix. -/
theorem exists_strongMajorizedBy_not_perm_fin2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      StrongMajorizedBy A B ∧ ¬ ∃ σ : Equiv.Perm (Fin 2), A = σ.permMatrix ℝ * B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨A, B, strongMajorizedBy_def.mpr ⟨A, ?_, by simp [A, B]⟩, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [A], fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      simp [A]
  · rintro ⟨σ, hσ⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hσ
    have hpm : (σ.permMatrix ℝ * B) 0 0 = B (σ 0) 0 := by
      simp [Matrix.mul_apply]
    rw [hpm] at h00
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases h0 with h | h <;> norm_num [A, B, h] at h00

/-- Separation witness between weak and directional majorization on `Fin 2 × Fin 2`:
the all-ones matrix is weakly majorized by `[[1, 1], [0, 0]]`, yet not directionally majorized
by it. -/
theorem exists_weaklyMajorizedBy_not_directionalMajorizedBy_fin2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      WeaklyMajorizedBy A B ∧ ¬ DirectionalMajorizedBy A B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  refine ⟨A, B, weaklyMajorizedBy_def.mpr ⟨R, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    refine ⟨fun _ j ↦ by fin_cases j <;> norm_num [R], fun i ↦ ?_⟩
    simp [R]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, R, Matrix.mul_apply]
  · have hcol := colSum_eq_of_directionalMajorizedBy h 0
    simp [A, B] at hcol

private lemma fin4_two_convex_pair_le {b : Fin 4 → ℝ} {a : ℝ}
    (w : Fin 6 → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {p : Fin 6 → Fin 4 × Fin 4} (hp : ∀ k, (p k).1 ≠ (p k).2)
    (ha : a = ∑ k, w k * (b (p k).1 + b (p k).2)) :
    a ≤ TauCeti.prefixSum 2 (TauCeti.decSort b) := by
  have hle : ∀ k, b (p k).1 + b (p k).2 ≤ TauCeti.prefixSum 2 (TauCeti.decSort b) := fun k ↦ by
    have hcard : ({(p k).1, (p k).2} : Finset (Fin 4)).card = 2 := card_pair (hp k)
    simpa [hcard, sum_pair (hp k)] using TauCeti.sum_le_prefixSum_decSort b {(p k).1, (p k).2}
  calc a = ∑ k, w k * (b (p k).1 + b (p k).2) := ha
    _ ≤ ∑ k, w k * TauCeti.prefixSum 2 (TauCeti.decSort b) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hw0 k)
    _ = TauCeti.prefixSum 2 (TauCeti.decSort b) := by rw [← sum_mul, hw1, one_mul]

/-- Separation witness between directional and strong majorization on `Fin 4 × Fin 2`:
`A ≺^d B` holds for every direction `v : Fin 2 → ℝ`, while `A ≺^s B` fails. -/
theorem exists_directionalMajorizedBy_not_strongMajorizedBy_fin42 :
    ∃ A B : Matrix (Fin 4) (Fin 2) ℝ,
      DirectionalMajorizedBy A B ∧ ¬ StrongMajorizedBy A B := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2 / 3 | 0, 1 => 1 / 3
    | 1, 0 => 1 / 3 | 1, 1 => 2 / 3
    | 2, 0 => -(1 / 2) | 2, 1 => -(1 / 2)
    | 3, 0 => -(1 / 2) | 3, 1 => -(1 / 2)
    | _, _ => 0
  let B : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 0 | 1, 1 => 0
    | 2, 0 => -1 | 2, 1 => 0
    | 3, 0 => 0 | 3, 1 => -1
    | _, _ => 0
  refine ⟨A, B, ?_, ?_⟩
  · rw [directionalMajorizedBy_def]
    intro v
    set x := v 0
    set y := v 1
    let a := A *ᵥ v
    let b := B *ᵥ v
    have ha0 : a 0 = 2 / 3 * x + 1 / 3 * y := by
      simp [a, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]
    have ha1 : a 1 = 1 / 3 * x + 2 / 3 * y := by
      simp [a, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]
    have ha2 : a 2 = -(1 / 2 * x + 1 / 2 * y) := by
      simp [a, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]; ring
    have ha3 : a 3 = -(1 / 2 * x + 1 / 2 * y) := by
      simp [a, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]; ring
    have hb0 : b 0 = x + y := by
      simp [b, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]
    have hb1 : b 1 = 0 := by
      simp [b, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hb2 : b 2 = -x := by
      simp [b, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
    have hb3 : b 3 = -y := by
      simp [b, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y]
    have hsum_a : ∑ i, a i = 0 := by
      rw [Fin.sum_univ_four, ha0, ha1, ha2, ha3]; ring
    have hsum_b : ∑ j, b j = 0 := by
      rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]; ring
    have hb_k1 : ∀ j : Fin 4, b j ≤ TauCeti.prefixSum 1 (TauCeti.decSort b) := fun j ↦ by
      simpa using TauCeti.sum_le_prefixSum_decSort b {j}
    have hnb_k1 : ∀ j : Fin 4, (-b) j ≤ TauCeti.prefixSum 1 (TauCeti.decSort (-b)) := fun j ↦ by
      simpa using TauCeti.sum_le_prefixSum_decSort (-b) {j}
    have ha_k1 : ∀ i : Fin 4, a i ≤ TauCeti.prefixSum 1 (TauCeti.decSort b) := fun i ↦ by
      fin_cases i
      · change a 0 ≤ _; linarith [ha0, hb0, hb3, hb_k1 0, hb_k1 3]
      · change a 1 ≤ _; linarith [ha1, hb0, hb2, hb_k1 0, hb_k1 2]
      · change a 2 ≤ _; linarith [ha2, hb2, hb3, hb_k1 2, hb_k1 3]
      · change a 3 ≤ _; linarith [ha3, hb2, hb3, hb_k1 2, hb_k1 3]
    have hna_k1 : ∀ i : Fin 4, (-a) i ≤ TauCeti.prefixSum 1 (TauCeti.decSort (-b)) := fun i ↦ by
      have h0 : (-b) 0 = -(x + y) := by simp [hb0]
      have h2 : (-b) 2 = x := by simp [hb2]
      have h3 : (-b) 3 = y := by simp [hb3]
      fin_cases i
      · change -a 0 ≤ _; linarith [ha0, h0, h3, hnb_k1 0, hnb_k1 3]
      · change -a 1 ≤ _; linarith [ha1, h0, h2, hnb_k1 0, hnb_k1 2]
      · change -a 2 ≤ _; linarith [ha2, h2, h3, hnb_k1 2, hnb_k1 3]
      · change -a 3 ≤ _; linarith [ha3, h2, h3, hnb_k1 2, hnb_k1 3]
    have hpair_a : ∀ i₁ i₂ : Fin 4, i₁ < i₂ →
        a i₁ + a i₂ ≤ TauCeti.prefixSum 2 (TauCeti.decSort b) := by
      intro i₁ i₂ hij
      let p : Fin 6 → Fin 4 × Fin 4 :=
        ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      have hp : ∀ k, (p k).1 ≠ (p k).2 := by intro k; fin_cases k <;> decide
      fin_cases i₁ <;> fin_cases i₂
      all_goals try exact absurd hij (by decide)
      · refine fin4_two_convex_pair_le ![1, 0, 0, 0, 0, 0]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]) hp ?_
        simp [p, Fin.sum_univ_six, ha0, ha1, hb0, hb1]; ring
      · refine fin4_two_convex_pair_le ![1 / 3, 0, 1 / 6, 0, 1 / 6, 1 / 3]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]; norm_num) hp ?_
        simp [p, Fin.sum_univ_six, ha0, ha2, hb0, hb1, hb2, hb3]; ring
      · refine fin4_two_convex_pair_le ![1 / 3, 0, 1 / 6, 0, 1 / 6, 1 / 3]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]; norm_num) hp ?_
        simp [p, Fin.sum_univ_six, ha0, ha3, hb0, hb1, hb2, hb3]; ring
      · refine fin4_two_convex_pair_le ![1 / 3, 1 / 6, 0, 1 / 6, 0, 1 / 3]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]; norm_num) hp ?_
        simp [p, Fin.sum_univ_six, ha1, ha2, hb0, hb1, hb2, hb3]; ring
      · refine fin4_two_convex_pair_le ![1 / 3, 1 / 6, 0, 1 / 6, 0, 1 / 3]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]; norm_num) hp ?_
        simp [p, Fin.sum_univ_six, ha1, ha3, hb0, hb1, hb2, hb3]; ring
      · refine fin4_two_convex_pair_le ![0, 0, 0, 0, 0, 1]
          (fun k ↦ by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_six]) hp ?_
        simp [p, Fin.sum_univ_six, ha2, ha3, hb2, hb3]; ring
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_a.trans hsum_b.symm⟩
    rw [← TauCeti.prefixSum_min k (TauCeti.decSort a),
      ← TauCeti.prefixSum_min k (TauCeti.decSort b)]
    have hmin_cases : min k 4 = 0 ∨ min k 4 = 1 ∨ min k 4 = 2 ∨ min k 4 = 3 ∨ min k 4 = 4 := by
      omega
    rcases hmin_cases with hk | hk | hk | hk | hk <;> rw [hk]
    · simp
    · have h1 : TauCeti.prefixSum 1 (TauCeti.decSort a) =
          a (Tuple.sortDesc a ⟨0, by decide⟩) := by
        simp [TauCeti.prefixSum_succ (by decide : 0 < 4), TauCeti.decSort_eq_comp_sortDesc]
      rw [h1]
      exact ha_k1 _
    · have hps2 : TauCeti.prefixSum 2 (TauCeti.decSort a) =
          a (Tuple.sortDesc a 0) + a (Tuple.sortDesc a 1) := by
        rw [TauCeti.prefixSum_succ (by decide : 1 < 4),
          TauCeti.prefixSum_succ (by decide : 0 < 4), TauCeti.prefixSum_zero, zero_add,
          TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, Function.comp_apply]
        rfl
      have hne : Tuple.sortDesc a 0 ≠ Tuple.sortDesc a 1 :=
        (Tuple.sortDesc a).injective.ne (by decide)
      rw [hps2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair_a (Tuple.sortDesc a 0) (Tuple.sortDesc a 1) hlt
      · rw [add_comm]; exact hpair_a (Tuple.sortDesc a 1) (Tuple.sortDesc a 0) hgt
    · have ha3_id := TauCeti.prefixSum_decSort_add_prefixSum_incSort (n := 4) (k := 3)
        (by decide) a
      have hb3_id := TauCeti.prefixSum_decSort_add_prefixSum_incSort (n := 4) (k := 3)
        (by decide) b
      have hinc_a : TauCeti.prefixSum (4 - 3) (TauCeti.incSort a) =
          -(-a) (Tuple.sortDesc (-a) ⟨0, by decide⟩) := by
        have : (4 : ℕ) - 3 = 1 := rfl
        rw [this, TauCeti.prefixSum_succ (by decide : 0 < 4), TauCeti.prefixSum_zero, zero_add]
        have hneg : TauCeti.incSort a = -TauCeti.decSort (-a) := by
          simp
        rw [hneg, Pi.neg_apply, TauCeti.decSort_eq_comp_sortDesc]
        rfl
      have hinc_b : TauCeti.prefixSum (4 - 3) (TauCeti.incSort b) =
          -TauCeti.prefixSum 1 (TauCeti.decSort (-b)) := by
        have : (4 : ℕ) - 3 = 1 := rfl
        rw [this]
        have hneg : TauCeti.incSort b = -TauCeti.decSort (-b) := by
          simp
        rw [hneg]
        simp only [TauCeti.prefixSum_def, Pi.neg_apply, sum_neg_distrib]
      have hna := hna_k1 (Tuple.sortDesc (-a) ⟨0, by decide⟩)
      rw [hinc_a] at ha3_id
      rw [hinc_b] at hb3_id
      linarith
    · simp [TauCeti.prefixSum_of_le (le_refl 4), hsum_a, hsum_b]
  · intro hAB
    obtain ⟨D, hD, hDB⟩ := strongMajorizedBy_def.mp hAB
    have h00 : A 0 0 = D 0 0 - D 0 2 := by
      have := congrFun (congrFun hDB 0) 0
      simp [B, Matrix.mul_apply, Fin.sum_univ_four] at this
      linarith
    have h11 : A 1 1 = D 1 0 - D 1 3 := by
      have := congrFun (congrFun hDB 1) 1
      simp [B, Matrix.mul_apply, Fin.sum_univ_four] at this
      linarith
    have hcol0 : D 0 0 + D 1 0 + D 2 0 + D 3 0 = 1 := by
      simpa [Fin.sum_univ_four] using sum_col_of_mem_doublyStochastic hD 0
    have hn02 : 0 ≤ D 0 2 := nonneg_of_mem_doublyStochastic hD
    have hn13 : 0 ≤ D 1 3 := nonneg_of_mem_doublyStochastic hD
    have hn20 : 0 ≤ D 2 0 := nonneg_of_mem_doublyStochastic hD
    have hn30 : 0 ≤ D 3 0 := nonneg_of_mem_doublyStochastic hD
    have hval00 : A 0 0 = 2 / 3 := by norm_num [A]
    have hval11 : A 1 1 = 2 / 3 := by norm_num [A]
    linarith

end Witnesses

end Matrix
