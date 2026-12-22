/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Equitable Quotient Spectral Radius for General Nonnegative Matrices

This module proves the equitable quotient spectral radius theorem for arbitrary (not necessarily
symmetric, not necessarily irreducible) entrywise nonnegative real square matrices, together with
companion `Matrix.perronRoot` bridge, reindexing, principal submatrix, and characteristic
polynomial lemmas:

1. **Bridge and invariance lemmas for `Matrix.perronRoot`**:
   - `Matrix.perronRoot_eq_realSpectralRadius`: equality with `Matrix.realSpectralRadius`.
   - `Matrix.perronRoot_isEmpty`: vanishing on empty index types.
   - `Matrix.perronRoot_submatrix_equiv`: invariance under simultaneous permutation reindexing.
   - `Matrix.perronRoot_submatrix_inj_le`: monotonicity under arbitrary injective principal
     submatrix embeddings of entrywise nonnegative matrices.
   - `Matrix.isGreatest_isRoot_charpoly_perronRoot` and `Matrix.perronRoot_eq_of_charpoly_eq`:
     for any entrywise nonnegative real matrix on a nonempty finite index type, `perronRoot A` is
     the greatest real root of `A.charpoly`, and hence depends only on `A.charpoly`.
2. **Equitable quotient spectral radius theorem**:
   - `Matrix.IsEquitablePartition.nonneg_quotient`: surjectivity preserves entrywise nonnegativity
     on the quotient matrix `Q`.
   - `Matrix.IsEquitablePartition.perronRoot_quotient_le`: lifting a nonnegative Perron eigenvector
     of `Q` gives `perronRoot Q ≤ perronRoot A`.
   - `Matrix.IsEquitablePartition.perronRoot_le_quotient`: summing a left nonnegative Perron
     eigenvector of `A` over fibers of `π` gives `perronRoot A ≤ perronRoot Q`.
   - `Matrix.IsEquitablePartition.perronRoot_eq`: combining both inequalities yields
     `perronRoot A = perronRoot Q` without symmetry or irreducibility assumptions.
3. **Concrete non-vacuity and sharpness witnesses**:
   - `Matrix.exists_not_isSymm_isEquitablePartition_perronRoot_eq`: a `3 × 3` non-symmetric
     reducible nonnegative matrix with a surjective equitable partition onto `Fin 2` and explicit
     Perron root `3`.
   - `Matrix.exists_not_surjective_isEquitablePartition_perronRoot_ne`: a `Fin 1 → Fin 2`
     counterexample showing that surjectivity of `π` cannot be dropped.

## Main declarations

- `Matrix.perronRoot_eq_realSpectralRadius`
- `Matrix.perronRoot_isEmpty`
- `Matrix.perronRoot_submatrix_equiv`
- `Matrix.perronRoot_submatrix_inj_le`
- `Matrix.isGreatest_isRoot_charpoly_perronRoot`
- `Matrix.perronRoot_eq_of_charpoly_eq`
- `Matrix.IsEquitablePartition.nonneg_quotient`
- `Matrix.IsEquitablePartition.perronRoot_quotient_le`
- `Matrix.IsEquitablePartition.perronRoot_le_quotient`
- `Matrix.IsEquitablePartition.perronRoot_eq`
- `Matrix.exists_not_isSymm_isEquitablePartition_perronRoot_eq`
- `Matrix.exists_not_surjective_isEquitablePartition_perronRoot_ne`

## References

* Yen-Jen Cheng, Louis Kao, Chih-Wen Weng, *Sharp bounds of the $A_\alpha$-spectral radii of
  mixed trees*, arXiv:2112.01721 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace Matrix

/-! ### 1. Perron root bridge, reindexing, principal submatrices, and characteristic roots -/

section PerronRootProperties

/-- `Matrix.perronRoot` agrees definitionally with `Matrix.realSpectralRadius`. -/
theorem perronRoot_eq_realSpectralRadius {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot A = A.realSpectralRadius := by
  rw [perronRoot_def, realSpectralRadius_def]
  rfl

/-- On an empty index type, the Perron root of any real square matrix is `0`. -/
theorem perronRoot_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (A : Matrix ι ι ℝ) :
    perronRoot A = 0 := by
  rw [perronRoot_def]
  have hspec : spectrum ℂ (A.map Complex.ofReal) = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hunit : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z - A.map Complex.ofReal) := by
      have h1 : algebraMap ℂ (Matrix ι ι ℂ) z - A.map Complex.ofReal = 1 :=
        Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty ι› i
      rw [h1]
      exact isUnit_one
    exact hz hunit
  rw [spectralRadius_eq_of_unital, hspec]
  simp

/-- Simultaneous permutation reindexing preserves `Matrix.perronRoot`. -/
theorem perronRoot_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    perronRoot (A.submatrix e e) = perronRoot A := by
  classical
  rw [perronRoot_def, perronRoot_def]
  have hspec : spectrum ℂ ((A.submatrix e e).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    ext z
    have hre : (A.submatrix e e).map Complex.ofReal =
        (A.map Complex.ofReal).reindex e.symm e.symm := by
      ext i j
      simp [Matrix.reindex_apply]
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hre, Matrix.charpoly_reindex]
  simp [spectralRadius_eq_of_unital, hspec]

/-- Any principal submatrix of an entrywise nonnegative matrix induced by an injective map `f`
has Perron root at most `perronRoot A`. -/
theorem perronRoot_submatrix_inj_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {f : κ → ι} (hf : Function.Injective f) :
    perronRoot (A.submatrix f f) ≤ perronRoot A := by
  classical
  let e : κ ≃ Set.range f := Equiv.ofInjective f hf
  have hsub : A.submatrix f f = (submatrixClass A (Set.range f)).submatrix e e := by
    ext i j
    simp [submatrixClass_apply, e]
  rw [hsub, perronRoot_submatrix_equiv]
  exact perronRoot_submatrixClass_le hA (Set.range f)

/-- For an entrywise nonnegative real matrix on a nonempty finite index type, `perronRoot A` is
the greatest real root of `A.charpoly`. -/
theorem isGreatest_isRoot_charpoly_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsGreatest {r : ℝ | A.charpoly.IsRoot r} (perronRoot A) := by
  have hA' : A.IsEntrywiseNonneg := hA
  have hdom := isDominantEigenvalue_perronRoot_of_nonneg hA'
  have hsb : spectralBound A = perronRoot A := (spectralBound_eq_perronRoot_of_nonneg hA').1
  refine ⟨?_, ?_⟩
  · have hmem : (perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := hdom.1
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal,
      Polynomial.IsRoot.def, Polynomial.eval_map] at hmem
    have hval : Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom (perronRoot A)) A.charpoly =
        0 := hmem
    rw [Polynomial.eval₂_at_apply] at hval
    exact Complex.ofReal_injective (by simpa [Polynomial.IsRoot.def] using hval)
  · intro r hr
    have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal,
        Polynomial.IsRoot.def, Polynomial.eval_map]
      change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom r) A.charpoly = 0
      rw [Polynomial.eval₂_at_apply]
      simpa [Polynomial.IsRoot.def] using congrArg Complex.ofReal hr
    have hre := re_le_spectralBound hmem
    simpa [hsb] using hre

/-- Two entrywise nonnegative real square matrices on nonempty finite index types with the same
characteristic polynomial have equal Perron roots. -/
private theorem perronRoot_eq_of_charpoly_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hchar : A.charpoly = B.charpoly) :
    perronRoot A = perronRoot B := by
  have hGA := isGreatest_isRoot_charpoly_perronRoot hA
  have hGB := isGreatest_isRoot_charpoly_perronRoot hB
  rw [hchar] at hGA
  exact hGA.unique hGB

end PerronRootProperties

/-! ### 2. Equitable quotient spectral radius theorem -/

section EquitablePerronRoot

/-- If `π : n → k` is a surjective equitable partition of an entrywise nonnegative real matrix
`A` with quotient matrix `Q`, then `Q` is also entrywise nonnegative. -/
private theorem IsEquitablePartition.nonneg_quotient {n k : Type*} [Fintype n] [DecidableEq k]
    {π : n → k} (hπ : Function.Surjective π) {Q : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π Q A) (hA : ∀ i j, 0 ≤ A i j) (a b : k) :
    0 ≤ Q a b := by
  obtain ⟨i, rfl⟩ := hπ a
  rw [← h i b]
  exact Finset.sum_nonneg fun j _ ↦ hA i j

/-- Under a surjective equitable partition `π : n → k` of an entrywise nonnegative matrix `A` with
quotient `Q`, the Perron root of `Q` is bounded above by the Perron root of `A`. -/
theorem IsEquitablePartition.perronRoot_quotient_le {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {π : n → k} (hπ : Function.Surjective π)
    {Q : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π Q A) (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot Q ≤ perronRoot A := by
  by_cases hk : Nonempty k
  · have hQ : ∀ a b, 0 ≤ Q a b := h.nonneg_quotient hπ hA
    obtain ⟨r, hr, hρQ, v, hv0, hvne, hQv⟩ := exists_mulVec_eq_smul_of_nonneg hQ
    have hrQ : perronRoot Q = r := by
      rw [perronRoot_def, hρQ, ENNReal.toReal_ofReal hr]
    let w : n → ℝ := v ∘ π
    have hw0 : 0 ≤ w := fun i ↦ hv0 (π i)
    have hwne : w ≠ 0 := by
      intro hw
      apply hvne
      ext a
      obtain ⟨i, rfl⟩ := hπ a
      exact congrFun hw i
    have hAw : r • w ≤ A *ᵥ w := by
      have heq : A *ᵥ w = r • w := by
        rw [h.mulVec_comp v, hQv]
        rfl
      exact heq.ge
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hA hw0 hwne hAw
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle
    rwa [hrQ]
  · have : IsEmpty k := not_nonempty_iff.mp hk
    rw [perronRoot_isEmpty]
    exact perronRoot_nonneg A

/-- Under a surjective equitable partition `π : n → k` of an entrywise nonnegative matrix `A` with
quotient `Q`, the Perron root of `A` is bounded above by the Perron root of `Q`. -/
theorem IsEquitablePartition.perronRoot_le_quotient {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {π : n → k} (hπ : Function.Surjective π)
    {Q : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π Q A) (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot A ≤ perronRoot Q := by
  by_cases hn : Nonempty n
  · have htrA : perronRoot Aᵀ = perronRoot A := by
      rw [perronRoot_eq_realSpectralRadius, perronRoot_eq_realSpectralRadius,
        realSpectralRadius_transpose]
    have htrQ : perronRoot Qᵀ = perronRoot Q := by
      rw [perronRoot_eq_realSpectralRadius, perronRoot_eq_realSpectralRadius,
        realSpectralRadius_transpose]
    have hAT : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA j i
    obtain ⟨r, hr, hρAT, y, hy0, hyne, hATy⟩ := exists_mulVec_eq_smul_of_nonneg hAT
    have hrA : perronRoot A = r := by
      rw [← htrA, perronRoot_def, hρAT, ENNReal.toReal_ofReal hr]
    let z : k → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), y i
    have hz0 : 0 ≤ z := fun a ↦ Finset.sum_nonneg fun i _ ↦ hy0 i
    have hzne : z ≠ 0 := by
      intro hz
      apply hyne
      ext i
      have hzi : z (π i) = 0 := congrFun hz (π i)
      have hle : y i ≤ z (π i) :=
        Finset.single_le_sum (f := y) (fun j _ ↦ hy0 j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      exact le_antisymm (hle.trans hzi.le) (hy0 i)
    have hQTz : r • z ≤ Qᵀ *ᵥ z := by
      have heq : Qᵀ *ᵥ z = r • z := by
        ext b
        simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ a : k, Q a b * z a
              = ∑ a : k, ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), Q a b * y i :=
                Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
          _ = ∑ a : k, ∑ i ∈ Finset.univ.filter (fun i : n ↦ π i = a), Q (π i) b * y i :=
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ by
                  rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ i : n, Q (π i) b * y i :=
                Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
                  (fun i _ ↦ Finset.mem_univ (π i)) _
          _ = ∑ i : n, (∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), A i j) * y i :=
                Finset.sum_congr rfl fun i _ ↦ by rw [h i b]
          _ = ∑ i : n, ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), A i j * y i :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
          _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), ∑ i : n, A i j * y i :=
                Finset.sum_comm
          _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), (Aᵀ *ᵥ y) j :=
                Finset.sum_congr rfl fun j _ ↦ rfl
          _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), r * y j :=
                Finset.sum_congr rfl fun j _ ↦ by
                  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hATy j
          _ = r * z b := (Finset.mul_sum _ _ _).symm
      exact heq.ge
    have hQT : ∀ a b, 0 ≤ Qᵀ a b := fun a b ↦ h.nonneg_quotient hπ hA b a
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hQT hz0 hzne hQTz
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Qᵀ, htrQ,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg Q)] at hle
    rwa [hrA]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [perronRoot_isEmpty]
    exact perronRoot_nonneg Q

/-- **Equitable quotient spectral radius theorem**: for any entrywise nonnegative real square
matrix `A` and any surjective equitable partition `π : n → k` with quotient matrix `Q`, the
Perron root of `A` equals the Perron root of `Q` (without requiring symmetry or irreducibility). -/
theorem IsEquitablePartition.perronRoot_eq {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {π : n → k} (hπ : Function.Surjective π)
    {Q : Matrix k k ℝ} {A : Matrix n n ℝ}
    (h : IsEquitablePartition π Q A) (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot A = perronRoot Q :=
  le_antisymm (h.perronRoot_le_quotient hπ hA) (h.perronRoot_quotient_le hπ hA)

end EquitablePerronRoot

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active witness: there exist a `3 × 3` non-symmetric reducible entrywise nonnegative matrix `A`,
a surjective equitable partition `π : Fin 3 → Fin 2`, and a `2 × 2` quotient matrix `Q` with
`perronRoot A = perronRoot Q = 3`. -/
theorem exists_not_isSymm_isEquitablePartition_perronRoot_eq :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 3 → Fin 2),
      ¬ A.IsSymm ∧ Function.Surjective π ∧ IsEquitablePartition π Q A ∧
        (∀ i j, 0 ≤ A i j) ∧ perronRoot A = perronRoot Q ∧ perronRoot A = 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 2, 1], ![3, 0, 1], ![0, 0, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![3, 1], ![0, 1]]
  let π : Fin 3 → Fin 2 := ![0, 0, 1]
  have hnsym : ¬ A.IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp [A] at h01
  have hsurj : Function.Surjective π := by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have heq : IsEquitablePartition π Q A := by
    intro i b
    fin_cases i <;> fin_cases b <;>
      simp [A, Q, π, Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  have hnonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hperron_eq : perronRoot A = perronRoot Q := heq.perronRoot_eq hsurj hnonneg
  have hQnn : ∀ i j, 0 ≤ Q i j := heq.nonneg_quotient hsurj hnonneg
  have hQ_char : Q.charpoly = (Polynomial.X - Polynomial.C (3 : ℝ)) * (Polynomial.X - 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Q]
  have hQ3 : perronRoot Q = 3 := by
    have hGQ := isGreatest_isRoot_charpoly_perronRoot hQnn
    rw [hQ_char] at hGQ
    have h3 : (3 : ℝ) ∈
        {r : ℝ | ((Polynomial.X - Polynomial.C (3 : ℝ)) * (Polynomial.X - 1)).IsRoot r} := by
      simp [Polynomial.IsRoot.def]
    have hge : 3 ≤ perronRoot Q := hGQ.2 h3
    have hroot : ((Polynomial.X - Polynomial.C (3 : ℝ)) * (Polynomial.X - 1)).IsRoot
        (perronRoot Q) := hGQ.1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, mul_eq_zero,
      sub_eq_zero] at hroot
    rcases hroot with h3' | h1'
    · exact h3'
    · linarith
  exact ⟨A, Q, π, hnsym, hsurj, heq, hnonneg, hperron_eq, hperron_eq.trans hQ3⟩

/-- Sharpness witness: surjectivity of `π` cannot be dropped from
`Matrix.IsEquitablePartition.perronRoot_eq`. -/
theorem exists_not_surjective_isEquitablePartition_perronRoot_ne :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 1 → Fin 2),
      ¬ Function.Surjective π ∧ IsEquitablePartition π Q A ∧
        (∀ i j, 0 ≤ A i j) ∧ perronRoot A ≠ perronRoot Q := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let π : Fin 1 → Fin 2 := fun _ ↦ 0
  have hnsurj : ¬ Function.Surjective π := by
    intro hsurj
    obtain ⟨i, hi⟩ := hsurj 1
    exact absurd hi (by decide)
  have heq : IsEquitablePartition π Q A := by
    intro i b
    fin_cases i
    fin_cases b <;> simp [A, Q, π]
  have hnonneg : ∀ i j, 0 ≤ A i j := fun _ _ ↦ le_rfl
  have hA0 : perronRoot A = 0 := by
    have hGA := isGreatest_isRoot_charpoly_perronRoot hnonneg
    have hchar : A.charpoly = Polynomial.X := by
      rw [Matrix.charpoly, Matrix.det_unique]
      simp [A]
    rw [hchar] at hGA
    have hroot : (Polynomial.X : Polynomial ℝ).IsRoot (perronRoot A) := hGA.1
    simpa [Polynomial.IsRoot.def] using hroot
  have hQ1 : perronRoot Q = 1 := by
    have hQnn : ∀ i j, 0 ≤ Q i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Q]
    have hGQ := isGreatest_isRoot_charpoly_perronRoot hQnn
    have hchar : Q.charpoly = (Polynomial.X : Polynomial ℝ) * (Polynomial.X - 1) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [Q]
    rw [hchar] at hGQ
    have h1 : (1 : ℝ) ∈
        {r : ℝ | ((Polynomial.X : Polynomial ℝ) * (Polynomial.X - 1)).IsRoot r} := by
      simp [Polynomial.IsRoot.def]
    have hge : 1 ≤ perronRoot Q := hGQ.2 h1
    have hroot : ((Polynomial.X : Polynomial ℝ) * (Polynomial.X - 1)).IsRoot (perronRoot Q) :=
      hGQ.1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero, sub_eq_zero] at hroot
    rcases hroot with h0 | h1'
    · linarith
    · exact h1'
  exact ⟨A, Q, π, hnsurj, heq, hnonneg, by linarith⟩

end Witnesses

end Matrix
