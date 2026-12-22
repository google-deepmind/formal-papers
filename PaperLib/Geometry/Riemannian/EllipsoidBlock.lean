module

public import PaperLib.Analysis.Matrix.AscendingEigenvalues
public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Block Diagonalization and Biaxial Quadratic Mode Sorting

Finite-dimensional algebraic and combinatorial spectral assembly for first-order Laplace–Beltrami
perturbations of triaxial and biaxial ellipsoids:

1. **Single-block symmetric tridiagonal orthogonal diagonalization**:
   `ofList_ofFn_eigenvaluesInc_symTridiag` and `exists_orthonormal_eigenbasis_symTridiag` construct,
   from any `M₀`-orthonormal family `e : Fin n → X` on which `R₁` is represented by
   `Matrix.symTridiag n d o`, an `(M₀, R₁)`-simultaneously diagonal basis `v : Fin n → X` spanning
   the same subspace whose diagonal entries realize the eigenvalue multiset of
   `Matrix.symTridiag n d o`.
2. **Four-block sorted assembly (`fourBlockShifts`, `exists_sorted_eigenbasis_four_symTridiag`)**:
   concatenating four mutually `(M₀, R₁)`-orthogonal symmetric tridiagonal blocks (such as the four
   parity blocks `M_{cos,e}`, `M_{sin,e}`, `M_{cos,o}`, `M_{sin,o}` on spherical harmonics of
   degree `l`) and sorting via `Tuple.sort` yields a combined `M₀`-orthonormal, `R₁`-diagonal basis
   with monotone nondecreasing diagonal entries `fourBlockShifts` matching the sum of the four
   block eigenvalue multisets.
3. **Biaxial quadratic mode sorting, `±m` pair adjacency, and spectral gap separation**:
   `quadModeShift` and `sortedModePerm` sort `m ↦ c₀ + c₂ m²` on `-l ≤ m ≤ l`, establishing
   monotonicity (`monotone_quadModeShift_sortedModePerm`), exact `|m|`-level sets and `|c₂|` gap
   bounds (`quadModeShift_eq_iff_abs_eq`, `abs_le_abs_quadModeShift_sub`), unique adjacency of
   nonzero `(m, -m)` pairs (`exists_adjacent_pair_sortedModePerm`), diagonal basis permutation
   (`sortedModePerm_orthonormal_diag_basis`), and concrete ground witnesses (`unitBlockShifts`,
   `unitModeShift`, `unitModePerm`).

## Main declarations

* `ofList_ofFn_eigenvaluesInc_symTridiag`, `exists_orthonormal_eigenbasis_symTridiag`.
* `fourBlockShifts`, `fourBlockShifts_def`, `monotone_fourBlockShifts`,
  `ofList_ofFn_fourBlockShifts`, `exists_sorted_eigenbasis_four_symTridiag`,
  `unitBlockShifts`, `monotone_unitBlockShifts`.
* `quadModeShift`, `quadModeShift_def`, `quadModeShift_neg`, `sortedModePerm`,
  `sortedModePerm_def`, `monotone_quadModeShift_sortedModePerm`,
  `quadModeShift_eq_iff_abs_eq`, `abs_le_abs_quadModeShift_sub`,
  `exists_adjacent_pair_sortedModePerm`, `sortedModePerm_orthonormal_diag_basis`,
  `unitModeShift`, `unitModeShift_eq`, `unitModePerm`, `unitModePerm_apply_zero`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open LinearMap (BilinForm)
open scoped BigOperators Matrix

namespace TauCeti.Manifold

/-! ### 1. Single-Block Symmetric Tridiagonal Orthogonal Diagonalization -/

section SingleBlock

private theorem ofList_finRange_eq_univ_val (n : ℕ) :
    Multiset.ofList (List.finRange n) = (Finset.univ : Finset (Fin n)).val := by
  have hnodup : (Multiset.ofList (List.finRange n)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_finRange n)
  have hfin : (⟨Multiset.ofList (List.finRange n), hnodup⟩ : Finset (Fin n)) =
      Finset.univ := by
    ext i
    change i ∈ Multiset.ofList (List.finRange n) ↔ i ∈ Finset.univ
    simp
  exact congrArg Finset.val hfin

private theorem ofList_ofFn_eq_map_univ {α : Type*} {n : ℕ} (f : Fin n → α) :
    Multiset.ofList (List.ofFn f) = (Finset.univ : Finset (Fin n)).val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, ofList_finRange_eq_univ_val]

private theorem ofList_ofFn_comp_perm {α : Type*} {n : ℕ} (f : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    Multiset.ofList (List.ofFn (f ∘ σ)) = Multiset.ofList (List.ofFn f) := by
  rw [ofList_ofFn_eq_map_univ, ofList_ofFn_eq_map_univ, ← Multiset.map_map]
  have huniv : (Finset.univ : Finset (Fin n)).val.map σ = (Finset.univ : Finset (Fin n)).val := by
    conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.map_val]
    rfl
  rw [huniv]

private theorem ofList_ofFn_append {α : Type*} {n₁ n₂ : ℕ} (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) :
    Multiset.ofList (List.ofFn (Fin.append f₁ f₂)) =
      Multiset.ofList (List.ofFn f₁) + Multiset.ofList (List.ofFn f₂) := by
  have hlist : List.ofFn (Fin.append f₁ f₂) = List.ofFn f₁ ++ List.ofFn f₂ := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk_tot : k < n₁ + n₂ := by simpa using hk₁
    rw [List.getElem_ofFn]
    by_cases hk : k < n₁
    · rw [List.getElem_append_left (by simpa using hk), List.getElem_ofFn]
      have hidx : (⟨k, hk_tot⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k, hk⟩ := rfl
      rw [hidx, Fin.append_left]
    · have hge : n₁ ≤ k := Nat.le_of_not_lt hk
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hlt : k - n₁ < n₂ := by omega
      have hidx : (⟨k, hk_tot⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨k - n₁, hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_right]
  rw [hlist, ← Multiset.coe_add]

/-- The multiset of ascending eigenvalues of `Matrix.symTridiag n d o` indexed over `Fin n`
coincides with the multiset of `(Matrix.isHermitian_symTridiag n d o).eigenvalues`. -/
theorem ofList_ofFn_eigenvaluesInc_symTridiag (n : ℕ) (d : Fin n → ℝ) (o : Fin (n - 1) → ℝ) :
    Multiset.ofList (List.ofFn (fun k : Fin n ↦
      (Matrix.isHermitian_symTridiag n d o).eigenvaluesInc
        (k.cast (Fintype.card_fin n).symm))) =
      (Finset.univ : Finset (Fin n)).val.map
        (Matrix.isHermitian_symTridiag n d o).eigenvalues := by
  let hH := Matrix.isHermitian_symTridiag n d o
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  rw [ofList_ofFn_eq_map_univ]
  have hcomp : (fun k : Fin n ↦ hH.eigenvaluesInc (k.cast (Fintype.card_fin n).symm)) =
      hH.eigenvaluesInc ∘ e := rfl
  rw [hcomp, ← Multiset.map_map]
  have hmap : (Finset.univ : Finset (Fin n)).val.map e =
      (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by
    conv_rhs => rw [← Finset.map_univ_equiv e, Finset.map_val]
    rfl
  rw [hmap]
  exact hH.map_eigenvaluesInc_eq_map_eigenvalues

private theorem bilin_orthBasis_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : BilinForm ℝ X) {n : ℕ} (e : Fin n → X) (M Q : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j : Fin n, B (e i) (e j) = M i j) (k l : Fin n) :
    B (∑ i : Fin n, Q i k • e i) (∑ j : Fin n, Q j l • e j) = (Qᵀ * M * Q) k l := by
  have hlhs : B (∑ i : Fin n, Q i k • e i) (∑ j : Fin n, Q j l • e j) =
      ∑ j : Fin n, Q j l * ∑ i : Fin n, Q i k * M i j := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hB]
  rw [hlhs, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply]
  ring

private theorem span_orthBasis_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {n : ℕ} (e : Fin n → X) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (fun k : Fin n ↦
      ∑ i : Fin n, (Q : Matrix (Fin n) (Fin n) ℝ) i k • e i)) =
      Submodule.span ℝ (Set.range e) := by
  let QM : Matrix (Fin n) (Fin n) ℝ := Q
  let v : Fin n → X := fun k ↦ ∑ i : Fin n, QM i k • e i
  change Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range e)
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (QM i k) (Submodule.subset_span ⟨i, rfl⟩)
  · have hQQ : QM * QMᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hej : e j = ∑ k : Fin n, QM j k • v k := by
      dsimp only [v]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hrow : ∀ i : Fin n, (∑ k : Fin n, QM j k * QM i k) = if j = i then 1 else 0 :=
        fun i ↦ by
          have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A j i) hQQ
          simpa [Matrix.mul_apply, Matrix.one_apply] using hentry
      have hsum : (∑ i : Fin n, ∑ k : Fin n, (QM j k * QM i k) • e i) =
          ∑ i : Fin n, (if j = i then (1 : ℝ) else 0) • e i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul, hrow i]
      rw [hsum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : j ≠ i := hij.symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    rw [hej]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (QM j k) (Submodule.subset_span ⟨k, rfl⟩)

private theorem exists_orthonormal_eigenbasis_symTridiag_inc
    {X : Type*} [AddCommGroup X] [Module ℝ X] (M₀ R₁ : BilinForm ℝ X)
    (n : ℕ) (d : Fin n → ℝ) (o : Fin (n - 1) → ℝ) (e : Fin n → X)
    (heM : ∀ i j : Fin n, M₀ (e i) (e j) = if i = j then 1 else 0)
    (heR : ∀ i j : Fin n, R₁ (e i) (e j) = Matrix.symTridiag n d o i j) :
    ∃ v : Fin n → X,
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range e) ∧
      (∀ i j : Fin n, M₀ (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin n, R₁ (v i) (v j) =
        if i = j then
          (Matrix.isHermitian_symTridiag n d o).eigenvaluesInc
            (i.cast (Fintype.card_fin n).symm)
        else 0) := by
  have hSymm : (Matrix.symTridiag n d o).IsSymm := Matrix.isSymm_symTridiag n d o
  obtain ⟨Q, hQ⟩ := hSymm.exists_orthogonalGroup_eq_conj_diagonal_eigenvaluesInc
  let QM : Matrix (Fin n) (Fin n) ℝ := Q
  let μ : Fin n → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n d o).eigenvaluesInc (i.cast (Fintype.card_fin n).symm)
  have hQ_eq : Matrix.symTridiag n d o = QM * Matrix.diagonal μ * QMᵀ := hQ
  have hQtQ : QMᵀ * QM = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
  let v : Fin n → X := fun k ↦ ∑ i : Fin n, QM i k • e i
  refine ⟨v, span_orthBasis_eq e Q, ?_, ?_⟩
  · intro k l
    have heM' : ∀ i j : Fin n, M₀ (e i) (e j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
      fun i j ↦ by rw [heM i j, Matrix.one_apply]
    rw [bilin_orthBasis_apply M₀ e 1 QM heM' k l, Matrix.mul_one, hQtQ, Matrix.one_apply]
  · intro k l
    change R₁ (v k) (v l) = if k = l then μ k else 0
    rw [bilin_orthBasis_apply R₁ e (Matrix.symTridiag n d o) QM heR k l]
    have hdiag : QMᵀ * Matrix.symTridiag n d o * QM = Matrix.diagonal μ := by
      rw [hQ_eq]
      calc QMᵀ * (QM * Matrix.diagonal μ * QMᵀ) * QM
          = (QMᵀ * QM) * Matrix.diagonal μ * (QMᵀ * QM) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal μ := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply]

/-- **Single-block symmetric tridiagonal orthogonal diagonalization**:
from an `M₀`-orthonormal family `e : Fin n → X` on which `R₁` has matrix
`Matrix.symTridiag n d o`, orthogonal diagonalization yields `v : Fin n → X` and `μ : Fin n → ℝ`
preserving the span and `M₀`-orthonormality while diagonalizing `R₁` with eigenvalue multiset equal
to `(Finset.univ : Finset (Fin n)).val.map (Matrix.isHermitian_symTridiag n d o).eigenvalues`. -/
theorem exists_orthonormal_eigenbasis_symTridiag
    {X : Type*} [AddCommGroup X] [Module ℝ X] (M₀ R₁ : BilinForm ℝ X)
    (n : ℕ) (d : Fin n → ℝ) (o : Fin (n - 1) → ℝ) (e : Fin n → X)
    (heM : ∀ i j : Fin n, M₀ (e i) (e j) = if i = j then 1 else 0)
    (heR : ∀ i j : Fin n, R₁ (e i) (e j) = Matrix.symTridiag n d o i j) :
    ∃ (v : Fin n → X) (μ : Fin n → ℝ),
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range e) ∧
      (∀ i j : Fin n, M₀ (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin n, R₁ (v i) (v j) = if i = j then μ i else 0) ∧
      Multiset.ofList (List.ofFn μ) =
        (Finset.univ : Finset (Fin n)).val.map
          (Matrix.isHermitian_symTridiag n d o).eigenvalues := by
  obtain ⟨v, hspan, hvM, hvR⟩ :=
    exists_orthonormal_eigenbasis_symTridiag_inc M₀ R₁ n d o e heM heR
  refine ⟨v, fun i ↦ (Matrix.isHermitian_symTridiag n d o).eigenvaluesInc
      (i.cast (Fintype.card_fin n).symm),
    hspan, hvM, hvR, ofList_ofFn_eigenvaluesInc_symTridiag n d o⟩

end SingleBlock

/-! ### 2. Four-Block Symmetric Tridiagonal Sorted Assembly -/

section FourBlocks

/-- Monotone sorted tuple of combined eigenvalues of four real symmetric tridiagonal blocks of
dimensions `n₁, n₂, n₃, n₄` with `n₁ + n₂ + n₃ + n₄ = N`, obtained by sorting the concatenated
ascending block eigenvalue tuples via `Tuple.sort`. -/
def fourBlockShifts {n₁ n₂ n₃ n₄ N : ℕ} (hN : n₁ + n₂ + n₃ + n₄ = N)
    (d₁ : Fin n₁ → ℝ) (o₁ : Fin (n₁ - 1) → ℝ)
    (d₂ : Fin n₂ → ℝ) (o₂ : Fin (n₂ - 1) → ℝ)
    (d₃ : Fin n₃ → ℝ) (o₃ : Fin (n₃ - 1) → ℝ)
    (d₄ : Fin n₄ → ℝ) (o₄ : Fin (n₄ - 1) → ℝ) : Fin N → ℝ :=
  let μ₁ : Fin n₁ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₁ d₁ o₁).eigenvaluesInc (i.cast (Fintype.card_fin n₁).symm)
  let μ₂ : Fin n₂ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₂ d₂ o₂).eigenvaluesInc (i.cast (Fintype.card_fin n₂).symm)
  let μ₃ : Fin n₃ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₃ d₃ o₃).eigenvaluesInc (i.cast (Fintype.card_fin n₃).symm)
  let μ₄ : Fin n₄ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₄ d₄ o₄).eigenvaluesInc (i.cast (Fintype.card_fin n₄).symm)
  let raw : Fin N → ℝ :=
    Fin.append (Fin.append (Fin.append μ₁ μ₂) μ₃) μ₄ ∘ (finCongr hN).symm
  raw ∘ Tuple.sort raw

/-- Definitional unfolding of `fourBlockShifts`. -/
theorem fourBlockShifts_def {n₁ n₂ n₃ n₄ N : ℕ} (hN : n₁ + n₂ + n₃ + n₄ = N)
    (d₁ : Fin n₁ → ℝ) (o₁ : Fin (n₁ - 1) → ℝ)
    (d₂ : Fin n₂ → ℝ) (o₂ : Fin (n₂ - 1) → ℝ)
    (d₃ : Fin n₃ → ℝ) (o₃ : Fin (n₃ - 1) → ℝ)
    (d₄ : Fin n₄ → ℝ) (o₄ : Fin (n₄ - 1) → ℝ) :
    fourBlockShifts hN d₁ o₁ d₂ o₂ d₃ o₃ d₄ o₄ =
      (Fin.append
        (Fin.append
          (Fin.append
            (fun i : Fin n₁ ↦ (Matrix.isHermitian_symTridiag n₁ d₁ o₁).eigenvaluesInc
              (i.cast (Fintype.card_fin n₁).symm))
            (fun i : Fin n₂ ↦ (Matrix.isHermitian_symTridiag n₂ d₂ o₂).eigenvaluesInc
              (i.cast (Fintype.card_fin n₂).symm)))
          (fun i : Fin n₃ ↦ (Matrix.isHermitian_symTridiag n₃ d₃ o₃).eigenvaluesInc
            (i.cast (Fintype.card_fin n₃).symm)))
        (fun i : Fin n₄ ↦ (Matrix.isHermitian_symTridiag n₄ d₄ o₄).eigenvaluesInc
          (i.cast (Fintype.card_fin n₄).symm)) ∘ (finCongr hN).symm) ∘
      Tuple.sort
        (Fin.append
          (Fin.append
            (Fin.append
              (fun i : Fin n₁ ↦ (Matrix.isHermitian_symTridiag n₁ d₁ o₁).eigenvaluesInc
                (i.cast (Fintype.card_fin n₁).symm))
              (fun i : Fin n₂ ↦ (Matrix.isHermitian_symTridiag n₂ d₂ o₂).eigenvaluesInc
                (i.cast (Fintype.card_fin n₂).symm)))
            (fun i : Fin n₃ ↦ (Matrix.isHermitian_symTridiag n₃ d₃ o₃).eigenvaluesInc
              (i.cast (Fintype.card_fin n₃).symm)))
          (fun i : Fin n₄ ↦ (Matrix.isHermitian_symTridiag n₄ d₄ o₄).eigenvaluesInc
            (i.cast (Fintype.card_fin n₄).symm)) ∘ (finCongr hN).symm) :=
  rfl

/-- `fourBlockShifts` is monotone nondecreasing on `Fin N`. -/
theorem monotone_fourBlockShifts {n₁ n₂ n₃ n₄ N : ℕ} (hN : n₁ + n₂ + n₃ + n₄ = N)
    (d₁ : Fin n₁ → ℝ) (o₁ : Fin (n₁ - 1) → ℝ)
    (d₂ : Fin n₂ → ℝ) (o₂ : Fin (n₂ - 1) → ℝ)
    (d₃ : Fin n₃ → ℝ) (o₃ : Fin (n₃ - 1) → ℝ)
    (d₄ : Fin n₄ → ℝ) (o₄ : Fin (n₄ - 1) → ℝ) :
    Monotone (fourBlockShifts hN d₁ o₁ d₂ o₂ d₃ o₃ d₄ o₄) :=
  Tuple.monotone_sort _

/-- The multiset of entries of `fourBlockShifts` equals the sum of the eigenvalue multisets of the
four symmetric tridiagonal blocks. -/
theorem ofList_ofFn_fourBlockShifts {n₁ n₂ n₃ n₄ N : ℕ} (hN : n₁ + n₂ + n₃ + n₄ = N)
    (d₁ : Fin n₁ → ℝ) (o₁ : Fin (n₁ - 1) → ℝ)
    (d₂ : Fin n₂ → ℝ) (o₂ : Fin (n₂ - 1) → ℝ)
    (d₃ : Fin n₃ → ℝ) (o₃ : Fin (n₃ - 1) → ℝ)
    (d₄ : Fin n₄ → ℝ) (o₄ : Fin (n₄ - 1) → ℝ) :
    Multiset.ofList (List.ofFn (fourBlockShifts hN d₁ o₁ d₂ o₂ d₃ o₃ d₄ o₄)) =
      (Finset.univ : Finset (Fin n₁)).val.map
          (Matrix.isHermitian_symTridiag n₁ d₁ o₁).eigenvalues +
        (Finset.univ : Finset (Fin n₂)).val.map
          (Matrix.isHermitian_symTridiag n₂ d₂ o₂).eigenvalues +
        (Finset.univ : Finset (Fin n₃)).val.map
          (Matrix.isHermitian_symTridiag n₃ d₃ o₃).eigenvalues +
        (Finset.univ : Finset (Fin n₄)).val.map
          (Matrix.isHermitian_symTridiag n₄ d₄ o₄).eigenvalues := by
  subst hN
  rw [fourBlockShifts_def, ofList_ofFn_comp_perm]
  have hcomp_refl : ∀ (g : Fin (n₁ + n₂ + n₃ + n₄) → ℝ),
      g ∘ (finCongr (rfl : n₁ + n₂ + n₃ + n₄ = n₁ + n₂ + n₃ + n₄)).symm = g :=
    fun _ ↦ rfl
  rw [hcomp_refl, ofList_ofFn_append, ofList_ofFn_append, ofList_ofFn_append,
    ofList_ofFn_eigenvaluesInc_symTridiag, ofList_ofFn_eigenvaluesInc_symTridiag,
    ofList_ofFn_eigenvaluesInc_symTridiag, ofList_ofFn_eigenvaluesInc_symTridiag]

private theorem bilin_eq_zero_of_mem_span {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : BilinForm ℝ X) {m₁ m₂ : ℕ} {f₁ : Fin m₁ → X} {f₂ : Fin m₂ → X}
    (horth : ∀ i j, B (f₁ i) (f₂ j) = 0)
    {u w : X} (hu : u ∈ Submodule.span ℝ (Set.range f₁))
    (hw : w ∈ Submodule.span ℝ (Set.range f₂)) :
    B u w = 0 := by
  obtain ⟨c₁, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  obtain ⟨c₂, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, horth,
    mul_zero, Finset.sum_const_zero]

private theorem range_finAppend {X : Type*} {m₁ m₂ : ℕ} (v₁ : Fin m₁ → X) (v₂ : Fin m₂ → X) :
    Set.range (Fin.append v₁ v₂) = Set.range v₁ ∪ Set.range v₂ := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val < m₁
    · left
      have hidx : k = Fin.castAdd m₂ ⟨k.val, hk⟩ := rfl
      rw [hidx, Fin.append_left]
      exact ⟨⟨k.val, hk⟩, rfl⟩
    · right
      have hlt : k.val - m₁ < m₂ := by omega
      have hidx : k = Fin.natAdd m₁ ⟨k.val - m₁, hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_right]
      exact ⟨⟨k.val - m₁, hlt⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd m₂ i, Fin.append_left v₁ v₂ i⟩
    · exact ⟨Fin.natAdd m₁ j, Fin.append_right v₁ v₂ j⟩

private theorem finAppend_bilin_diag {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : BilinForm ℝ X) (hB : B.IsSymm) {m₁ m₂ : ℕ}
    (v₁ : Fin m₁ → X) (v₂ : Fin m₂ → X) (μ₁ : Fin m₁ → ℝ) (μ₂ : Fin m₂ → ℝ)
    (hv₁ : ∀ i j : Fin m₁, B (v₁ i) (v₁ j) = if i = j then μ₁ i else 0)
    (hv₂ : ∀ i j : Fin m₂, B (v₂ i) (v₂ j) = if i = j then μ₂ i else 0)
    (hcross : ∀ (i : Fin m₁) (j : Fin m₂), B (v₁ i) (v₂ j) = 0)
    (p q : Fin (m₁ + m₂)) :
    B (Fin.append v₁ v₂ p) (Fin.append v₁ v₂ q) =
      if p = q then Fin.append μ₁ μ₂ p else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    by_cases hp : p.val < m₁
    · have hp_eq : p = Fin.castAdd m₂ ⟨p.val, hp⟩ := rfl
      rw [hp_eq, Fin.append_left, Fin.append_left, hv₁]
      simp only [↓reduceIte]
    · have hlt_p : p.val - m₁ < m₂ := by omega
      have hp_eq : p = Fin.natAdd m₁ ⟨p.val - m₁, hlt_p⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hp_eq, Fin.append_right, Fin.append_right, hv₂]
      simp only [↓reduceIte]
  · simp only [hpq, ↓reduceIte]
    by_cases hp : p.val < m₁
    · have hp_eq : p = Fin.castAdd m₂ ⟨p.val, hp⟩ := rfl
      rw [hp_eq, Fin.append_left]
      by_cases hq : q.val < m₁
      · have hq_eq : q = Fin.castAdd m₂ ⟨q.val, hq⟩ := rfl
        rw [hq_eq, Fin.append_left, hv₁]
        have hne : (⟨p.val, hp⟩ : Fin m₁) ≠ ⟨q.val, hq⟩ := by
          intro h
          have hv : p.val = q.val := congrArg (Fin.val : Fin m₁ → ℕ) h
          exact hpq (Fin.ext hv)
        simp only [hne, ↓reduceIte]
      · have hlt_q : q.val - m₁ < m₂ := by omega
        have hq_eq : q = Fin.natAdd m₁ ⟨q.val - m₁, hlt_q⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hq_eq, Fin.append_right]
        exact hcross _ _
    · have hlt_p : p.val - m₁ < m₂ := by omega
      have hp_eq : p = Fin.natAdd m₁ ⟨p.val - m₁, hlt_p⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hp_eq, Fin.append_right]
      by_cases hq : q.val < m₁
      · have hq_eq : q = Fin.castAdd m₂ ⟨q.val, hq⟩ := rfl
        rw [hq_eq, Fin.append_left, hB.eq]
        exact hcross _ _
      · have hlt_q : q.val - m₁ < m₂ := by omega
        have hq_eq : q = Fin.natAdd m₁ ⟨q.val - m₁, hlt_q⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hq_eq, Fin.append_right, hv₂]
        have hne : (⟨p.val - m₁, hlt_p⟩ : Fin m₂) ≠ ⟨q.val - m₁, hlt_q⟩ := by
          intro h
          have hv : p.val - m₁ = q.val - m₁ := congrArg (Fin.val : Fin m₂ → ℕ) h
          exact hpq (Fin.ext (by omega))
        simp only [hne, ↓reduceIte]

private theorem perm_bilin_diag {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : BilinForm ℝ X) {N : ℕ} (v : Fin N → X) (μ : Fin N → ℝ)
    (hv : ∀ i j : Fin N, B (v i) (v j) = if i = j then μ i else 0)
    (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    B (v (σ i)) (v (σ j)) = if i = j then μ (σ i) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [hv]
    simp only [↓reduceIte]
  · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    rw [hv]
    simp only [hne, hij, ↓reduceIte]

private theorem span_range_comp_perm {X : Type*} [AddCommGroup X] [Module ℝ X]
    {N : ℕ} (v : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    Submodule.span ℝ (Set.range (v ∘ σ)) = Submodule.span ℝ (Set.range v) := by
  have hrange : Set.range (v ∘ σ) = Set.range v := by
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  rw [hrange]

/-- **Four-block symmetric tridiagonal sorted eigenbasis assembly**:
given symmetric bilinear forms `M₀, R₁` on `X` and four mutually `(M₀, R₁)`-orthogonal blocks
`(e₁, d₁, o₁)`, `(e₂, d₂, o₂)`, `(e₃, d₃, o₃)`, `(e₄, d₄, o₄)` of sizes summing to `N`,
concatenating the four orthogonally diagonalized block bases and permuting by `Tuple.sort` produces
a combined basis `b : Fin N → X` that spans the combined subspace, is `M₀`-orthonormal, and
diagonalizes `R₁` with monotone entries `fourBlockShifts` (whose multiset is proved in
`ofList_ofFn_fourBlockShifts`). -/
theorem exists_sorted_eigenbasis_four_symTridiag
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {M₀ R₁ : BilinForm ℝ X} (hM₀ : M₀.IsSymm) (hR₁ : R₁.IsSymm)
    {n₁ n₂ n₃ n₄ N : ℕ} (hN : n₁ + n₂ + n₃ + n₄ = N)
    (d₁ : Fin n₁ → ℝ) (o₁ : Fin (n₁ - 1) → ℝ) (e₁ : Fin n₁ → X)
    (d₂ : Fin n₂ → ℝ) (o₂ : Fin (n₂ - 1) → ℝ) (e₂ : Fin n₂ → X)
    (d₃ : Fin n₃ → ℝ) (o₃ : Fin (n₃ - 1) → ℝ) (e₃ : Fin n₃ → X)
    (d₄ : Fin n₄ → ℝ) (o₄ : Fin (n₄ - 1) → ℝ) (e₄ : Fin n₄ → X)
    (heM₁ : ∀ i j, M₀ (e₁ i) (e₁ j) = if i = j then 1 else 0)
    (heR₁ : ∀ i j, R₁ (e₁ i) (e₁ j) = Matrix.symTridiag n₁ d₁ o₁ i j)
    (heM₂ : ∀ i j, M₀ (e₂ i) (e₂ j) = if i = j then 1 else 0)
    (heR₂ : ∀ i j, R₁ (e₂ i) (e₂ j) = Matrix.symTridiag n₂ d₂ o₂ i j)
    (heM₃ : ∀ i j, M₀ (e₃ i) (e₃ j) = if i = j then 1 else 0)
    (heR₃ : ∀ i j, R₁ (e₃ i) (e₃ j) = Matrix.symTridiag n₃ d₃ o₃ i j)
    (heM₄ : ∀ i j, M₀ (e₄ i) (e₄ j) = if i = j then 1 else 0)
    (heR₄ : ∀ i j, R₁ (e₄ i) (e₄ j) = Matrix.symTridiag n₄ d₄ o₄ i j)
    (horth₁₂ : ∀ i j, M₀ (e₁ i) (e₂ j) = 0 ∧ R₁ (e₁ i) (e₂ j) = 0)
    (horth₁₃ : ∀ i j, M₀ (e₁ i) (e₃ j) = 0 ∧ R₁ (e₁ i) (e₃ j) = 0)
    (horth₁₄ : ∀ i j, M₀ (e₁ i) (e₄ j) = 0 ∧ R₁ (e₁ i) (e₄ j) = 0)
    (horth₂₃ : ∀ i j, M₀ (e₂ i) (e₃ j) = 0 ∧ R₁ (e₂ i) (e₃ j) = 0)
    (horth₂₄ : ∀ i j, M₀ (e₂ i) (e₄ j) = 0 ∧ R₁ (e₂ i) (e₄ j) = 0)
    (horth₃₄ : ∀ i j, M₀ (e₃ i) (e₄ j) = 0 ∧ R₁ (e₃ i) (e₄ j) = 0) :
    ∃ b : Fin N → X,
      Submodule.span ℝ (Set.range b) =
        Submodule.span ℝ (Set.range e₁ ∪ Set.range e₂ ∪ Set.range e₃ ∪ Set.range e₄) ∧
      (∀ i j : Fin N, M₀ (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, R₁ (b i) (b j) =
        if i = j then fourBlockShifts hN d₁ o₁ d₂ o₂ d₃ o₃ d₄ o₄ i else 0) := by
  subst hN
  obtain ⟨v₁, hsp₁, hvM₁, hvR₁⟩ :=
    exists_orthonormal_eigenbasis_symTridiag_inc M₀ R₁ n₁ d₁ o₁ e₁ heM₁ heR₁
  obtain ⟨v₂, hsp₂, hvM₂, hvR₂⟩ :=
    exists_orthonormal_eigenbasis_symTridiag_inc M₀ R₁ n₂ d₂ o₂ e₂ heM₂ heR₂
  obtain ⟨v₃, hsp₃, hvM₃, hvR₃⟩ :=
    exists_orthonormal_eigenbasis_symTridiag_inc M₀ R₁ n₃ d₃ o₃ e₃ heM₃ heR₃
  obtain ⟨v₄, hsp₄, hvM₄, hvR₄⟩ :=
    exists_orthonormal_eigenbasis_symTridiag_inc M₀ R₁ n₄ d₄ o₄ e₄ heM₄ heR₄
  let μ₁ : Fin n₁ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₁ d₁ o₁).eigenvaluesInc (i.cast (Fintype.card_fin n₁).symm)
  let μ₂ : Fin n₂ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₂ d₂ o₂).eigenvaluesInc (i.cast (Fintype.card_fin n₂).symm)
  let μ₃ : Fin n₃ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₃ d₃ o₃).eigenvaluesInc (i.cast (Fintype.card_fin n₃).symm)
  let μ₄ : Fin n₄ → ℝ := fun i ↦
    (Matrix.isHermitian_symTridiag n₄ d₄ o₄).eigenvaluesInc (i.cast (Fintype.card_fin n₄).symm)
  have hmem₁ : ∀ i, v₁ i ∈ Submodule.span ℝ (Set.range e₁) :=
    fun i ↦ hsp₁ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmem₂ : ∀ i, v₂ i ∈ Submodule.span ℝ (Set.range e₂) :=
    fun i ↦ hsp₂ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmem₃ : ∀ i, v₃ i ∈ Submodule.span ℝ (Set.range e₃) :=
    fun i ↦ hsp₃ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmem₄ : ∀ i, v₄ i ∈ Submodule.span ℝ (Set.range e₄) :=
    fun i ↦ hsp₄ ▸ Submodule.subset_span ⟨i, rfl⟩
  let v₁₂ : Fin (n₁ + n₂) → X := Fin.append v₁ v₂
  let μ₁₂ : Fin (n₁ + n₂) → ℝ := Fin.append μ₁ μ₂
  have hsp₁₂ : Submodule.span ℝ (Set.range v₁₂) =
      Submodule.span ℝ (Set.range e₁ ∪ Set.range e₂) := by
    rw [range_finAppend, Submodule.span_union, hsp₁, hsp₂, ← Submodule.span_union]
  have hvM₁₂ : ∀ i j, M₀ (v₁₂ i) (v₁₂ j) = if i = j then 1 else 0 := by
    intro i j
    have h := finAppend_bilin_diag M₀ hM₀ v₁ v₂ (fun _ ↦ 1) (fun _ ↦ 1) hvM₁ hvM₂
      (fun a b ↦ bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₁₂ p q).1) (hmem₁ a) (hmem₂ b)) i j
    have hone : Fin.append (fun _ : Fin n₁ ↦ (1 : ℝ)) (fun _ : Fin n₂ ↦ (1 : ℝ)) i = 1 := by
      by_cases hi : i.val < n₁
      · exact Fin.append_left _ _ ⟨i.val, hi⟩
      · have hlt : i.val - n₁ < n₂ := by omega
        have hi_eq : i = Fin.natAdd n₁ ⟨i.val - n₁, hlt⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hi_eq, Fin.append_right]
    simpa [hone] using h
  have hvR₁₂ : ∀ i j, R₁ (v₁₂ i) (v₁₂ j) = if i = j then μ₁₂ i else 0 :=
    finAppend_bilin_diag R₁ hR₁ v₁ v₂ μ₁ μ₂ hvR₁ hvR₂
      (fun a b ↦ bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₁₂ p q).2) (hmem₁ a) (hmem₂ b))
  let v₁₂₃ : Fin (n₁ + n₂ + n₃) → X := Fin.append v₁₂ v₃
  let μ₁₂₃ : Fin (n₁ + n₂ + n₃) → ℝ := Fin.append μ₁₂ μ₃
  have hsp₁₂₃ : Submodule.span ℝ (Set.range v₁₂₃) =
      Submodule.span ℝ (Set.range e₁ ∪ Set.range e₂ ∪ Set.range e₃) := by
    rw [range_finAppend, Submodule.span_union, hsp₁₂, hsp₃, ← Submodule.span_union]
  have hcrossM₁₂_₃ : ∀ (a : Fin (n₁ + n₂)) (c : Fin n₃), M₀ (v₁₂ a) (v₃ c) = 0 := by
    intro a c
    by_cases ha : a.val < n₁
    · have ha_eq : a = Fin.castAdd n₂ ⟨a.val, ha⟩ := rfl
      rw [ha_eq]
      change M₀ (Fin.append v₁ v₂ (Fin.castAdd n₂ ⟨a.val, ha⟩)) (v₃ c) = 0
      rw [Fin.append_left]
      exact bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₁₃ p q).1) (hmem₁ _) (hmem₃ c)
    · have hlt : a.val - n₁ < n₂ := by omega
      have ha_eq : a = Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [ha_eq]
      change M₀ (Fin.append v₁ v₂ (Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩)) (v₃ c) = 0
      rw [Fin.append_right]
      exact bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₂₃ p q).1) (hmem₂ _) (hmem₃ c)
  have hcrossR₁₂_₃ : ∀ (a : Fin (n₁ + n₂)) (c : Fin n₃), R₁ (v₁₂ a) (v₃ c) = 0 := by
    intro a c
    by_cases ha : a.val < n₁
    · have ha_eq : a = Fin.castAdd n₂ ⟨a.val, ha⟩ := rfl
      rw [ha_eq]
      change R₁ (Fin.append v₁ v₂ (Fin.castAdd n₂ ⟨a.val, ha⟩)) (v₃ c) = 0
      rw [Fin.append_left]
      exact bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₁₃ p q).2) (hmem₁ _) (hmem₃ c)
    · have hlt : a.val - n₁ < n₂ := by omega
      have ha_eq : a = Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [ha_eq]
      change R₁ (Fin.append v₁ v₂ (Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩)) (v₃ c) = 0
      rw [Fin.append_right]
      exact bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₂₃ p q).2) (hmem₂ _) (hmem₃ c)
  have hvM₁₂₃ : ∀ i j, M₀ (v₁₂₃ i) (v₁₂₃ j) = if i = j then 1 else 0 := by
    intro i j
    have h := finAppend_bilin_diag M₀ hM₀ v₁₂ v₃ (fun _ ↦ 1) (fun _ ↦ 1)
      hvM₁₂ hvM₃ hcrossM₁₂_₃ i j
    have hone : Fin.append (fun _ : Fin (n₁ + n₂) ↦ (1 : ℝ)) (fun _ : Fin n₃ ↦ (1 : ℝ)) i = 1 := by
      by_cases hi : i.val < n₁ + n₂
      · exact Fin.append_left _ _ ⟨i.val, hi⟩
      · have hlt : i.val - (n₁ + n₂) < n₃ := by omega
        have hi_eq : i = Fin.natAdd (n₁ + n₂) ⟨i.val - (n₁ + n₂), hlt⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hi_eq, Fin.append_right]
    simpa [hone] using h
  have hvR₁₂₃ : ∀ i j, R₁ (v₁₂₃ i) (v₁₂₃ j) = if i = j then μ₁₂₃ i else 0 :=
    finAppend_bilin_diag R₁ hR₁ v₁₂ v₃ μ₁₂ μ₃ hvR₁₂ hvR₃ hcrossR₁₂_₃
  let v₁₂₃₄ : Fin (n₁ + n₂ + n₃ + n₄) → X := Fin.append v₁₂₃ v₄
  let μ₁₂₃₄ : Fin (n₁ + n₂ + n₃ + n₄) → ℝ := Fin.append μ₁₂₃ μ₄
  have hsp₁₂₃₄ : Submodule.span ℝ (Set.range v₁₂₃₄) =
      Submodule.span ℝ (Set.range e₁ ∪ Set.range e₂ ∪ Set.range e₃ ∪ Set.range e₄) := by
    rw [range_finAppend, Submodule.span_union, hsp₁₂₃, hsp₄, ← Submodule.span_union]
  have hcrossM₁₂₃_₄ : ∀ (a : Fin (n₁ + n₂ + n₃)) (c : Fin n₄), M₀ (v₁₂₃ a) (v₄ c) = 0 := by
    intro a c
    by_cases ha : a.val < n₁ + n₂
    · have ha_eq : a = Fin.castAdd n₃ ⟨a.val, ha⟩ := rfl
      rw [ha_eq]
      change M₀ (Fin.append v₁₂ v₃ (Fin.castAdd n₃ ⟨a.val, ha⟩)) (v₄ c) = 0
      rw [Fin.append_left]
      by_cases ha₁ : a.val < n₁
      · change M₀ (Fin.append v₁ v₂ (Fin.castAdd n₂ ⟨a.val, ha₁⟩)) (v₄ c) = 0
        rw [Fin.append_left]
        exact bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₁₄ p q).1) (hmem₁ _) (hmem₄ c)
      · have hlt : a.val - n₁ < n₂ := by omega
        have hb_eq : (⟨a.val, ha⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hb_eq]
        change M₀ (Fin.append v₁ v₂ (Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩)) (v₄ c) = 0
        rw [Fin.append_right]
        exact bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₂₄ p q).1) (hmem₂ _) (hmem₄ c)
    · have hlt : a.val - (n₁ + n₂) < n₃ := by omega
      have ha_eq : a = Fin.natAdd (n₁ + n₂) ⟨a.val - (n₁ + n₂), hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [ha_eq]
      change M₀ (Fin.append v₁₂ v₃ (Fin.natAdd (n₁ + n₂) ⟨a.val - (n₁ + n₂), hlt⟩)) (v₄ c) = 0
      rw [Fin.append_right]
      exact bilin_eq_zero_of_mem_span M₀ (fun p q ↦ (horth₃₄ p q).1) (hmem₃ _) (hmem₄ c)
  have hcrossR₁₂₃_₄ : ∀ (a : Fin (n₁ + n₂ + n₃)) (c : Fin n₄), R₁ (v₁₂₃ a) (v₄ c) = 0 := by
    intro a c
    by_cases ha : a.val < n₁ + n₂
    · have ha_eq : a = Fin.castAdd n₃ ⟨a.val, ha⟩ := rfl
      rw [ha_eq]
      change R₁ (Fin.append v₁₂ v₃ (Fin.castAdd n₃ ⟨a.val, ha⟩)) (v₄ c) = 0
      rw [Fin.append_left]
      by_cases ha₁ : a.val < n₁
      · change R₁ (Fin.append v₁ v₂ (Fin.castAdd n₂ ⟨a.val, ha₁⟩)) (v₄ c) = 0
        rw [Fin.append_left]
        exact bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₁₄ p q).2) (hmem₁ _) (hmem₄ c)
      · have hlt : a.val - n₁ < n₂ := by omega
        have hb_eq : (⟨a.val, ha⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hb_eq]
        change R₁ (Fin.append v₁ v₂ (Fin.natAdd n₁ ⟨a.val - n₁, hlt⟩)) (v₄ c) = 0
        rw [Fin.append_right]
        exact bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₂₄ p q).2) (hmem₂ _) (hmem₄ c)
    · have hlt : a.val - (n₁ + n₂) < n₃ := by omega
      have ha_eq : a = Fin.natAdd (n₁ + n₂) ⟨a.val - (n₁ + n₂), hlt⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [ha_eq]
      change R₁ (Fin.append v₁₂ v₃ (Fin.natAdd (n₁ + n₂) ⟨a.val - (n₁ + n₂), hlt⟩)) (v₄ c) = 0
      rw [Fin.append_right]
      exact bilin_eq_zero_of_mem_span R₁ (fun p q ↦ (horth₃₄ p q).2) (hmem₃ _) (hmem₄ c)
  have hvM₁₂₃₄ : ∀ i j, M₀ (v₁₂₃₄ i) (v₁₂₃₄ j) = if i = j then 1 else 0 := by
    intro i j
    have h := finAppend_bilin_diag M₀ hM₀ v₁₂₃ v₄ (fun _ ↦ 1) (fun _ ↦ 1)
      hvM₁₂₃ hvM₄ hcrossM₁₂₃_₄ i j
    have hone : Fin.append (fun _ : Fin (n₁ + n₂ + n₃) ↦ (1 : ℝ))
        (fun _ : Fin n₄ ↦ (1 : ℝ)) i = 1 := by
      by_cases hi : i.val < n₁ + n₂ + n₃
      · exact Fin.append_left _ _ ⟨i.val, hi⟩
      · have hlt : i.val - (n₁ + n₂ + n₃) < n₄ := by omega
        have hi_eq : i = Fin.natAdd (n₁ + n₂ + n₃) ⟨i.val - (n₁ + n₂ + n₃), hlt⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hi_eq, Fin.append_right]
    simpa [hone] using h
  have hvR₁₂₃₄ : ∀ i j, R₁ (v₁₂₃₄ i) (v₁₂₃₄ j) = if i = j then μ₁₂₃₄ i else 0 :=
    finAppend_bilin_diag R₁ hR₁ v₁₂₃ v₄ μ₁₂₃ μ₄ hvR₁₂₃ hvR₄ hcrossR₁₂₃_₄
  let σ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) := Tuple.sort μ₁₂₃₄
  refine ⟨v₁₂₃₄ ∘ σ, ?_, ?_, ?_⟩
  · rw [span_range_comp_perm, hsp₁₂₃₄]
  · intro i j
    exact perm_bilin_diag M₀ v₁₂₃₄ (fun _ ↦ 1) hvM₁₂₃₄ σ i j
  · intro i j
    exact perm_bilin_diag R₁ v₁₂₃₄ μ₁₂₃₄ hvR₁₂₃₄ σ i j

/-- Closed `0`-parameter witness for `fourBlockShifts` with four `1 × 1` blocks `(1, 2, 3, 4)`. -/
def unitBlockShifts : Fin 4 → ℝ :=
  fourBlockShifts (rfl : 1 + 1 + 1 + 1 = 4)
    (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 2) (fun _ ↦ 0)
    (fun _ ↦ 3) (fun _ ↦ 0)
    (fun _ ↦ 4) (fun _ ↦ 0)

/-- `unitBlockShifts` is monotone nondecreasing on `Fin 4`. -/
theorem monotone_unitBlockShifts : Monotone unitBlockShifts :=
  monotone_fourBlockShifts _ _ _ _ _ _ _ _ _

end FourBlocks

/-! ### 3. Biaxial Quadratic Mode Sorting, Pair Adjacency, and Spectral Gap Separation -/

section BiaxialQuadraticModes

/-- Quadratic mode-shift profile `c₀ + c₂ * (m : ℝ) ^ 2` for biaxial first-order perturbations at
integer azimuthal mode `m : ℤ`. -/
def quadModeShift (c₀ c₂ : ℝ) (m : ℤ) : ℝ :=
  c₀ + c₂ * (m : ℝ) ^ 2

/-- Definitional expansion of `quadModeShift`. -/
theorem quadModeShift_def (c₀ c₂ : ℝ) (m : ℤ) :
    quadModeShift c₀ c₂ m = c₀ + c₂ * (m : ℝ) ^ 2 :=
  rfl

/-- Evenness `quadModeShift c₀ c₂ (-m) = quadModeShift c₀ c₂ m` in the azimuthal mode `m`. -/
@[scoped simp]
theorem quadModeShift_neg (c₀ c₂ : ℝ) (m : ℤ) :
    quadModeShift c₀ c₂ (-m) = quadModeShift c₀ c₂ m := by
  simp [quadModeShift_def]

/-- Sorting permutation on `Fin (2 * l + 1)` ordering the azimuthal shifts
`k ↦ quadModeShift c₀ c₂ ((k : ℤ) - l)` in nondecreasing order via `Tuple.sort`. -/
def sortedModePerm (c₀ c₂ : ℝ) (l : ℕ) : Equiv.Perm (Fin (2 * l + 1)) :=
  Tuple.sort (fun k : Fin (2 * l + 1) ↦ quadModeShift c₀ c₂ (((k : ℕ) : ℤ) - (l : ℤ)))

/-- Definitional expansion of `sortedModePerm`. -/
theorem sortedModePerm_def (c₀ c₂ : ℝ) (l : ℕ) :
    sortedModePerm c₀ c₂ l =
      Tuple.sort (fun k : Fin (2 * l + 1) ↦ quadModeShift c₀ c₂ (((k : ℕ) : ℤ) - (l : ℤ))) :=
  rfl

/-- Reindexing `quadModeShift c₀ c₂` along `sortedModePerm c₀ c₂ l` produces a monotone
nondecreasing tuple on `Fin (2 * l + 1)`. -/
theorem monotone_quadModeShift_sortedModePerm (c₀ c₂ : ℝ) (l : ℕ) :
    Monotone (fun j : Fin (2 * l + 1) ↦
      quadModeShift c₀ c₂ (((sortedModePerm c₀ c₂ l j : ℕ) : ℤ) - (l : ℤ))) :=
  Tuple.monotone_sort (fun k : Fin (2 * l + 1) ↦ quadModeShift c₀ c₂ (((k : ℕ) : ℤ) - (l : ℤ)))

/-- When `c₂ ≠ 0`, two quadratic mode shifts `quadModeShift c₀ c₂ m₁` and `quadModeShift c₀ c₂ m₂`
coincide if and only if `|m₁| = |m₂|`. -/
theorem quadModeShift_eq_iff_abs_eq (c₀ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (m₁ m₂ : ℤ) :
    quadModeShift c₀ c₂ m₁ = quadModeShift c₀ c₂ m₂ ↔ |m₁| = |m₂| := by
  rw [quadModeShift_def, quadModeShift_def, add_left_cancel_iff, mul_right_inj' hc₂,
    sq_eq_sq_iff_abs_eq_abs]
  norm_cast

/-- For integers `m₁, m₂` with `|m₁| ≠ |m₂|`, the quadratic mode shifts are separated by at least
`|c₂|` because `|m₁ ^ 2 - m₂ ^ 2| ≥ 1`. -/
theorem abs_le_abs_quadModeShift_sub (c₀ c₂ : ℝ) {m₁ m₂ : ℤ} (hm : |m₁| ≠ |m₂|) :
    |c₂| ≤ |quadModeShift c₀ c₂ m₁ - quadModeShift c₀ c₂ m₂| := by
  have hsq_ne : m₁ ^ 2 ≠ m₂ ^ 2 := by
    intro hsq
    apply hm
    have habs_sq : (|m₁| : ℝ) ^ 2 = (|m₂| : ℝ) ^ 2 := by
      rw [sq_abs, sq_abs]
      exact_mod_cast hsq
    have habs_real : (|m₁| : ℝ) = (|m₂| : ℝ) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp habs_sq
    exact_mod_cast habs_real
  have hone_int : (1 : ℤ) ≤ |m₁ ^ 2 - m₂ ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hsq_ne)
  have hone_real : (1 : ℝ) ≤ |(m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2| := by
    exact_mod_cast hone_int
  have hsub : quadModeShift c₀ c₂ m₁ - quadModeShift c₀ c₂ m₂ =
      c₂ * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) := by
    rw [quadModeShift_def, quadModeShift_def]
    ring
  rw [hsub, abs_mul]
  calc |c₂| = |c₂| * 1 := (mul_one _).symm
    _ ≤ |c₂| * |(m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2| :=
      mul_le_mul_of_nonneg_left hone_real (abs_nonneg c₂)

/-- **Exact adjacency and gap separation of nonzero `±m` pairs under `sortedModePerm`**:
for `c₂ ≠ 0` and `1 ≤ m ≤ l`, there exists a unique index `j₀` with `j₀ + 1 < 2 * l + 1` such that
the two modes in `Fin (2 * l + 1)` with `|mode| = m` occupy the adjacent positions `j₀` and
`j₀ + 1`, and every other index `j'` is separated in `quadModeShift` from `quadModeShift c₀ c₂ m`
by at least `|c₂|`. -/
theorem exists_adjacent_pair_sortedModePerm (c₀ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    {l m : ℕ} (hm₁ : 1 ≤ m) (hml : m ≤ l) :
    ∃! j₀ : ℕ, j₀ + 1 < 2 * l + 1 ∧
      (∀ j : Fin (2 * l + 1),
        |((sortedModePerm c₀ c₂ l j : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) ↔
          j.val = j₀ ∨ j.val = j₀ + 1) ∧
      (∀ j' : Fin (2 * l + 1), j'.val ≠ j₀ → j'.val ≠ j₀ + 1 →
        |c₂| ≤ |quadModeShift c₀ c₂ (((sortedModePerm c₀ c₂ l j' : ℕ) : ℤ) - (l : ℤ)) -
          quadModeShift c₀ c₂ (m : ℤ)|) := by
  let σ : Equiv.Perm (Fin (2 * l + 1)) := sortedModePerm c₀ c₂ l
  let kNeg : Fin (2 * l + 1) := ⟨l - m, by omega⟩
  let kPos : Fin (2 * l + 1) := ⟨l + m, by omega⟩
  have hk_ne : kNeg ≠ kPos := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [kNeg, kPos] at hval
    omega
  have hk_iff : ∀ k : Fin (2 * l + 1),
      |((k : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) ↔ k = kNeg ∨ k = kPos := by
    intro k
    rw [abs_eq (by positivity : (0 : ℤ) ≤ (m : ℤ))]
    constructor
    · rintro (hpos | hneg)
      · right
        apply Fin.ext
        dsimp only [kPos]
        omega
      · left
        apply Fin.ext
        dsimp only [kNeg]
        omega
    · rintro (rfl | rfl)
      · right
        dsimp only [kNeg]
        omega
      · left
        dsimp only [kPos]
        omega
  let jNeg : Fin (2 * l + 1) := σ.symm kNeg
  let jPos : Fin (2 * l + 1) := σ.symm kPos
  have hj_ne : jNeg ≠ jPos := fun heq ↦ hk_ne (σ.symm.injective heq)
  have hj_iff : ∀ j : Fin (2 * l + 1),
      |((σ j : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) ↔ j = jNeg ∨ j = jPos := by
    intro j
    rw [hk_iff (σ j)]
    constructor
    · rintro (h | h)
      · left
        dsimp only [jNeg]
        rw [← h, σ.symm_apply_apply]
      · right
        dsimp only [jPos]
        rw [← h, σ.symm_apply_apply]
    · rintro (rfl | rfl)
      · left
        exact σ.apply_symm_apply kNeg
      · right
        exact σ.apply_symm_apply kPos
  let jMin : Fin (2 * l + 1) := min jNeg jPos
  let jMax : Fin (2 * l + 1) := max jNeg jPos
  have hjMin_lt : jMin < jMax := min_lt_max.mpr hj_ne
  have hjMin_succ_lt : jMin.val + 1 < 2 * l + 1 := Nat.lt_of_le_of_lt hjMin_lt jMax.isLt
  have hval_jMin : quadModeShift c₀ c₂ (((σ jMin : ℕ) : ℤ) - (l : ℤ)) =
      quadModeShift c₀ c₂ (m : ℤ) := by
    rw [quadModeShift_eq_iff_abs_eq c₀ hc₂, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ)),
      hj_iff]
    rcases min_choice jNeg jPos with hmin | hmin
    · left
      exact hmin
    · right
      exact hmin
  have hval_jMax : quadModeShift c₀ c₂ (((σ jMax : ℕ) : ℤ) - (l : ℤ)) =
      quadModeShift c₀ c₂ (m : ℤ) := by
    rw [quadModeShift_eq_iff_abs_eq c₀ hc₂, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ)),
      hj_iff]
    rcases max_choice jNeg jPos with hmax | hmax
    · left
      exact hmax
    · right
      exact hmax
  let jNext : Fin (2 * l + 1) := ⟨jMin.val + 1, hjMin_succ_lt⟩
  have hle₁ : jMin ≤ jNext := by
    rw [Fin.le_def]
    dsimp only [jNext]
    omega
  have hle₂ : jNext ≤ jMax := by
    rw [Fin.le_def]
    dsimp only [jNext]
    exact hjMin_lt
  have hmono := monotone_quadModeShift_sortedModePerm c₀ c₂ l
  have hval_jNext : quadModeShift c₀ c₂ (((σ jNext : ℕ) : ℤ) - (l : ℤ)) =
      quadModeShift c₀ c₂ (m : ℤ) := by
    have h1 := hmono hle₁
    have h2 := hmono hle₂
    change quadModeShift c₀ c₂ (((σ jMin : ℕ) : ℤ) - (l : ℤ)) ≤
      quadModeShift c₀ c₂ (((σ jNext : ℕ) : ℤ) - (l : ℤ)) at h1
    change quadModeShift c₀ c₂ (((σ jNext : ℕ) : ℤ) - (l : ℤ)) ≤
      quadModeShift c₀ c₂ (((σ jMax : ℕ) : ℤ) - (l : ℤ)) at h2
    linarith
  have hjNext_mem : jNext = jNeg ∨ jNext = jPos := by
    rw [← hj_iff]
    have habs := (quadModeShift_eq_iff_abs_eq c₀ hc₂ _ (m : ℤ)).mp hval_jNext
    rwa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ))] at habs
  have hjMax_eq : jMax.val = jMin.val + 1 := by
    rcases le_total jNeg jPos with hle | hle
    · have hmin_eq : jMin = jNeg := min_eq_left hle
      have hmax_eq : jMax = jPos := max_eq_right hle
      rcases hjNext_mem with h1 | h2
      · have hv := congrArg Fin.val (h1.trans hmin_eq.symm)
        dsimp only [jNext] at hv
        omega
      · rw [hmax_eq]
        exact (congrArg Fin.val h2).symm
    · have hmin_eq : jMin = jPos := min_eq_right hle
      have hmax_eq : jMax = jNeg := max_eq_left hle
      rcases hjNext_mem with h1 | h2
      · rw [hmax_eq]
        exact (congrArg Fin.val h1).symm
      · have hv := congrArg Fin.val (h2.trans hmin_eq.symm)
        dsimp only [jNext] at hv
        omega
  have hj_pair_iff : ∀ j : Fin (2 * l + 1),
      |((σ j : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) ↔ j.val = jMin.val ∨ j.val = jMin.val + 1 := by
    intro j
    rw [hj_iff, ← hjMax_eq]
    rcases le_total jNeg jPos with hle | hle
    · have hmin_eq : jMin = jNeg := min_eq_left hle
      have hmax_eq : jMax = jPos := max_eq_right hle
      rw [hmin_eq, hmax_eq, Fin.ext_iff, Fin.ext_iff]
    · have hmin_eq : jMin = jPos := min_eq_right hle
      have hmax_eq : jMax = jNeg := max_eq_left hle
      rw [hmin_eq, hmax_eq, Fin.ext_iff, Fin.ext_iff, or_comm]
  refine ⟨jMin.val, ⟨hjMin_succ_lt, hj_pair_iff, ?_⟩, ?_⟩
  · intro j' hj'₀ hj'₁
    refine abs_le_abs_quadModeShift_sub c₀ c₂ ?_
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ))]
    intro habs
    rcases (hj_pair_iff j').mp habs with h0 | h1
    · exact hj'₀ h0
    · exact hj'₁ h1
  · rintro j₁ ⟨hj₁_lt, hj₁_iff, -⟩
    have hA : jMin.val = j₁ ∨ jMin.val = j₁ + 1 := by
      have hm_min : |((σ jMin : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) :=
        (hj_pair_iff jMin).mpr (Or.inl rfl)
      exact (hj₁_iff jMin).mp hm_min
    have hB : jMin.val + 1 = j₁ ∨ jMin.val + 1 = j₁ + 1 := by
      have hm_next : |((σ jNext : ℕ) : ℤ) - (l : ℤ)| = (m : ℤ) :=
        (hj_pair_iff jNext).mpr (Or.inr rfl)
      exact (hj₁_iff jNext).mp hm_next
    omega

/-- Permuting an `M₀`-orthonormal, `R₁`-diagonal basis `e : Fin (2 * l + 1) → X` with diagonal
entries `quadModeShift c₀ c₂ ((k : ℤ) - l)` along `sortedModePerm c₀ c₂ l` preserves the spanned
subspace, preserves `M₀`-orthonormality, and diagonalizes `R₁` with the monotone entries of
`monotone_quadModeShift_sortedModePerm`. -/
theorem sortedModePerm_orthonormal_diag_basis
    {X : Type*} [AddCommGroup X] [Module ℝ X] (M₀ R₁ : BilinForm ℝ X)
    (c₀ c₂ : ℝ) (l : ℕ) (e : Fin (2 * l + 1) → X)
    (heM : ∀ k₁ k₂ : Fin (2 * l + 1), M₀ (e k₁) (e k₂) = if k₁ = k₂ then 1 else 0)
    (heR : ∀ k₁ k₂ : Fin (2 * l + 1), R₁ (e k₁) (e k₂) =
      if k₁ = k₂ then quadModeShift c₀ c₂ (((k₁ : ℕ) : ℤ) - (l : ℤ)) else 0) :
    Submodule.span ℝ (Set.range (e ∘ sortedModePerm c₀ c₂ l)) =
        Submodule.span ℝ (Set.range e) ∧
      (∀ j₁ j₂ : Fin (2 * l + 1),
        M₀ (e (sortedModePerm c₀ c₂ l j₁)) (e (sortedModePerm c₀ c₂ l j₂)) =
          if j₁ = j₂ then 1 else 0) ∧
      (∀ j₁ j₂ : Fin (2 * l + 1),
        R₁ (e (sortedModePerm c₀ c₂ l j₁)) (e (sortedModePerm c₀ c₂ l j₂)) =
          if j₁ = j₂ then
            quadModeShift c₀ c₂ (((sortedModePerm c₀ c₂ l j₁ : ℕ) : ℤ) - (l : ℤ))
          else 0) :=
  ⟨span_range_comp_perm e (sortedModePerm c₀ c₂ l),
    perm_bilin_diag M₀ e (fun _ ↦ 1) heM (sortedModePerm c₀ c₂ l),
    perm_bilin_diag R₁ e (fun k ↦ quadModeShift c₀ c₂ (((k : ℕ) : ℤ) - (l : ℤ)))
      heR (sortedModePerm c₀ c₂ l)⟩

/-- Closed `0`-parameter ground producer for `quadModeShift` at `(c₀, c₂, m) = (0, 1, 1)`. -/
def unitModeShift : ℝ :=
  quadModeShift 0 1 1

/-- Evaluation of the ground witness `unitModeShift = 1`. -/
theorem unitModeShift_eq : unitModeShift = 1 := by
  norm_num [unitModeShift, quadModeShift]

/-- Closed `0`-parameter ground producer for `sortedModePerm` at `(c₀, c₂, l) = (0, 1, 1)`. -/
def unitModePerm : Equiv.Perm (Fin 3) :=
  sortedModePerm 0 1 1

/-- At `(c₀, c₂, l) = (0, 1, 1)`, the minimum quadratic shift `0` occurs uniquely at `m = 0`
(`k = 1`), so `unitModePerm 0 = 1`. -/
theorem unitModePerm_apply_zero : unitModePerm 0 = 1 := by
  have hmono := monotone_quadModeShift_sortedModePerm 0 1 1
  have hle : quadModeShift 0 1 (((unitModePerm 0 : ℕ) : ℤ) - 1) ≤
      quadModeShift 0 1 (((unitModePerm (unitModePerm.symm 1) : ℕ) : ℤ) - 1) :=
    hmono (Fin.zero_le _)
  rw [Equiv.apply_symm_apply] at hle
  have hval₁ : quadModeShift 0 1 (((1 : Fin 3) : ℕ) - 1) = 0 := by
    norm_num [quadModeShift]
  rw [hval₁] at hle
  have hnonneg : 0 ≤ quadModeShift 0 1 (((unitModePerm 0 : ℕ) : ℤ) - 1) := by
    rw [quadModeShift_def]
    positivity
  have heq : quadModeShift 0 1 (((unitModePerm 0 : ℕ) : ℤ) - 1) = quadModeShift 0 1 0 := by
    have hz : quadModeShift 0 1 0 = 0 := by norm_num [quadModeShift]
    linarith
  have habs := (quadModeShift_eq_iff_abs_eq 0 one_ne_zero _ 0).mp heq
  simp only [abs_zero, abs_eq_zero] at habs
  apply Fin.ext
  omega

end BiaxialQuadraticModes

end TauCeti.Manifold
