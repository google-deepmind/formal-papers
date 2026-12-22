/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.BasisSpan

/-!
# Signed-Weight Graph Laplacian Inertia Bounds

Bronski--DeVille inertia bounds for signed-weight graph Laplacians, generalized to possibly
disconnected finite graphs (Amorim--Manoel):

1. `Matrix.IsLaplacian`, `Matrix.signedGraphLaplacian` (`L_J = A - D`),
   `Matrix.combinatorialSignedLaplacian` (`L_C = D - A`), and quadratic-form identities.
2. Hermitian eigenvalue sign counts (`Matrix.IsHermitian.posEigenvalueCount`, `negEigenvalueCount`,
   `zeroEigenvalueCount`), negation duality, and `zeroEigenvalueCount_eq_finrank_ker`.
3. `SimpleGraph.supportGraph`, `posWeightGraph`, `negWeightGraph`, `connectedComponentCount`,
   and `locallyConstantSubmodule` (`finrank = connectedComponentCount`).
4. Grassmann-dimension inertia bounds for `signedGraphLaplacian` and `combinatorialSignedLaplacian`,
   plus `Fin 2` and `Fin 4` sharpness witnesses.

## Main declarations

- `Matrix.IsLaplacian`, `Matrix.isLaplacian_def`, `Matrix.isLaplacian_iff`,
  `Matrix.isLaplacian_iff_sum_eq_zero`, `Matrix.IsLaplacian.isHermitian`,
  `Matrix.IsLaplacian.mulVec_one_eq_zero`, `Matrix.IsLaplacian.neg`, `Matrix.IsLaplacian.add`,
  `Matrix.IsLaplacian.smul`, `Matrix.signedGraphLaplacian`, `Matrix.combinatorialSignedLaplacian`,
  `Matrix.isLaplacian_signedGraphLaplacian`, `Matrix.signedGraphLaplacian_of_isLaplacian`,
  `Matrix.dotProduct_signedGraphLaplacian_mulVec`,
  `Matrix.dotProduct_combinatorialSignedLaplacian_mulVec`.
- `Matrix.IsHermitian.posEigenvalueCount`, `Matrix.IsHermitian.negEigenvalueCount`,
  `Matrix.IsHermitian.zeroEigenvalueCount`,
  `Matrix.IsHermitian.posEigenvalueCount_add_negEigenvalueCount_add_zeroEigenvalueCount`,
  `Matrix.IsHermitian.posEigenvalueCount_neg`, `Matrix.IsHermitian.negEigenvalueCount_neg`,
  `Matrix.IsHermitian.zeroEigenvalueCount_neg`,
  `Matrix.IsHermitian.zeroEigenvalueCount_eq_finrank_ker`.
- `SimpleGraph.supportGraph`, `SimpleGraph.posWeightGraph`, `SimpleGraph.negWeightGraph`,
  `SimpleGraph.posWeightGraph_le_supportGraph`, `SimpleGraph.negWeightGraph_le_supportGraph`,
  `SimpleGraph.posWeightGraph_neg`, `SimpleGraph.negWeightGraph_neg`,
  `SimpleGraph.supportGraph_neg`, `SimpleGraph.connectedComponentCount`,
  `SimpleGraph.connectedComponentCount_antitone`, `SimpleGraph.locallyConstantSubmodule`,
  `SimpleGraph.finrank_locallyConstantSubmodule`.
- `Matrix.signedGraphLaplacian_posEigenvalueCount_ge`,
  `Matrix.signedGraphLaplacian_posEigenvalueCount_le`,
  `Matrix.signedGraphLaplacian_negEigenvalueCount_ge`,
  `Matrix.signedGraphLaplacian_negEigenvalueCount_le`,
  `Matrix.signedGraphLaplacian_zeroEigenvalueCount_ge`,
  `Matrix.signedGraphLaplacian_zeroEigenvalueCount_le`,
  `Matrix.signedGraphLaplacian_inertia_bounds`,
  `Matrix.combinatorialSignedLaplacian_inertia_bounds`,
  `Matrix.signedGraphLaplacian_completeGraph_fin_two_witness`,
  `Matrix.signedGraphLaplacian_mixed_fin_four_witness`.

## References

* Tiago Amorim, Miriam Manoel, *Synchrony patterns in Laplacian networks*, arXiv:2308.09097
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace Polynomial

/-! ### 1. Symmetric Zero-Row-Sum Laplacians and Signed-Weight Graph Laplacians -/

namespace Matrix

section IsLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real square matrix `L` is a symmetric zero-row-sum Laplacian if it is symmetric and each
diagonal entry equals the negated sum of the off-diagonal entries in its row. -/
def IsLaplacian (L : Matrix V V ℝ) : Prop :=
  L.IsSymm ∧ ∀ i, L i i = -(∑ j ∈ Finset.univ.erase i, L i j)

lemma isLaplacian_def (L : Matrix V V ℝ) :
    L.IsLaplacian ↔ L.IsSymm ∧ ∀ i, L i i = -(∑ j ∈ Finset.univ.erase i, L i j) := Iff.rfl

@[simp, grind =] theorem isLaplacian_iff {L : Matrix V V ℝ} :
    L.IsLaplacian ↔ L.IsSymm ∧ ∀ i, L i i = -(∑ j ∈ Finset.univ.erase i, L i j) := Iff.rfl

/-- A real square matrix is `IsLaplacian` iff it is symmetric and every row sums to zero. -/
theorem isLaplacian_iff_sum_eq_zero {L : Matrix V V ℝ} :
    L.IsLaplacian ↔ L.IsSymm ∧ ∀ i, ∑ j, L i j = 0 := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ L i j) (Finset.mem_univ i),
    eq_neg_iff_add_eq_zero]

/-- Every real `Matrix.IsLaplacian` matrix is Hermitian. -/
theorem IsLaplacian.isHermitian {L : Matrix V V ℝ} (hL : L.IsLaplacian) : L.IsHermitian :=
  isHermitian_iff_isSymm.mpr hL.1

/-- The all-ones vector lies in the kernel of every `Matrix.IsLaplacian` matrix. -/
theorem IsLaplacian.mulVec_one_eq_zero {L : Matrix V V ℝ} (hL : L.IsLaplacian) : L *ᵥ 1 = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using (isLaplacian_iff_sum_eq_zero.mp hL).2 i

/-- Negation preserves `Matrix.IsLaplacian`. -/
theorem IsLaplacian.neg {L : Matrix V V ℝ} (hL : L.IsLaplacian) : (-L).IsLaplacian := by
  obtain ⟨hs, hrow⟩ := isLaplacian_iff_sum_eq_zero.mp hL
  exact isLaplacian_iff_sum_eq_zero.mpr ⟨hs.neg, fun i ↦ by simp [Finset.sum_neg_distrib, hrow i]⟩

/-- Addition preserves `Matrix.IsLaplacian`. -/
theorem IsLaplacian.add {L₁ L₂ : Matrix V V ℝ} (hL₁ : L₁.IsLaplacian) (hL₂ : L₂.IsLaplacian) :
    (L₁ + L₂).IsLaplacian := by
  obtain ⟨hs₁, hrow₁⟩ := isLaplacian_iff_sum_eq_zero.mp hL₁
  obtain ⟨hs₂, hrow₂⟩ := isLaplacian_iff_sum_eq_zero.mp hL₂
  exact isLaplacian_iff_sum_eq_zero.mpr
    ⟨hs₁.add hs₂, fun i ↦ by simp [Finset.sum_add_distrib, hrow₁ i, hrow₂ i]⟩

/-- Scalar multiplication preserves `Matrix.IsLaplacian`. -/
theorem IsLaplacian.smul (c : ℝ) {L : Matrix V V ℝ} (hL : L.IsLaplacian) : (c • L).IsLaplacian := by
  obtain ⟨hs, hrow⟩ := isLaplacian_iff_sum_eq_zero.mp hL
  refine isLaplacian_iff_sum_eq_zero.mpr ⟨by ext i j; simp [hs.apply i j], fun i ↦ ?_⟩
  simp [← Finset.mul_sum, hrow i]

end IsLaplacian

section SignedGraphLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Jacobian signed-weight graph Laplacian `L_J = A - D` of `w : V → V → ℝ`, with off-diagonal
entry `w i j` (`i ≠ j`) and diagonal entry `-(∑ j ∈ Finset.univ.erase i, w i j)`. -/
def signedGraphLaplacian (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then -(∑ k ∈ Finset.univ.erase i, w i k) else w i j

lemma signedGraphLaplacian_def (w : V → V → ℝ) : signedGraphLaplacian w =
    Matrix.of fun i j ↦ if i = j then -(∑ k ∈ Finset.univ.erase i, w i k) else w i j := rfl

@[simp, grind =] theorem signedGraphLaplacian_apply_diag (w : V → V → ℝ) (i : V) :
    signedGraphLaplacian w i i = -(∑ j ∈ Finset.univ.erase i, w i j) := by
  simp [signedGraphLaplacian_def]

@[simp, grind =] theorem signedGraphLaplacian_apply_ne (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    signedGraphLaplacian w i j = w i j := by simp [signedGraphLaplacian_def, hij]

/-- For symmetric `w`, `Matrix.signedGraphLaplacian w` satisfies `Matrix.IsLaplacian`. -/
theorem isLaplacian_signedGraphLaplacian {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (signedGraphLaplacian w).IsLaplacian := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, hw i j]
  · rw [signedGraphLaplacian_apply_diag]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      (signedGraphLaplacian_apply_ne w (Finset.ne_of_mem_erase hj).symm).symm

/-- For symmetric `w`, `Matrix.signedGraphLaplacian w` is Hermitian. -/
theorem isHermitian_signedGraphLaplacian {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (signedGraphLaplacian w).IsHermitian := (isLaplacian_signedGraphLaplacian hw).isHermitian

/-- Negating the weight function negates `Matrix.signedGraphLaplacian`. -/
theorem signedGraphLaplacian_neg (w : V → V → ℝ) :
    signedGraphLaplacian (-w) = -signedGraphLaplacian w := by
  ext i j; by_cases hij : i = j <;> simp [hij, Finset.sum_neg_distrib]

/-- Every `Matrix.IsLaplacian` matrix `L` equals `Matrix.signedGraphLaplacian (fun i j ↦ L i j)`. -/
theorem signedGraphLaplacian_of_isLaplacian {L : Matrix V V ℝ} (hL : L.IsLaplacian) :
    signedGraphLaplacian (fun i j ↦ L i j) = L := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [signedGraphLaplacian_apply_diag, ← hL.2 i]
  · rw [signedGraphLaplacian_apply_ne _ hij]

/-- Row-wise action of `Matrix.signedGraphLaplacian` in edge-difference form. -/
theorem signedGraphLaplacian_mulVec_apply (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    (signedGraphLaplacian w *ᵥ x) i = ∑ j, w i j * (x j - x i) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ w i j * (x j - x i)) (Finset.mem_univ i),
    sub_self, mul_zero, zero_add, signedGraphLaplacian_apply_diag]
  have hsum : ∑ j ∈ Finset.univ.erase i, signedGraphLaplacian w i j * x j =
      ∑ j ∈ Finset.univ.erase i, w i j * x j := Finset.sum_congr rfl fun j hj ↦ by
    rw [signedGraphLaplacian_apply_ne w (Finset.ne_of_mem_erase hj).symm]
  rw [hsum]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- The combinatorial signed-weight graph Laplacian `L_C = D - A`, defined as
`-Matrix.signedGraphLaplacian w`. -/
def combinatorialSignedLaplacian (w : V → V → ℝ) : Matrix V V ℝ := -signedGraphLaplacian w

lemma combinatorialSignedLaplacian_def (w : V → V → ℝ) :
    combinatorialSignedLaplacian w = -signedGraphLaplacian w := rfl

@[simp, grind =] theorem combinatorialSignedLaplacian_apply_diag (w : V → V → ℝ) (i : V) :
    combinatorialSignedLaplacian w i i = ∑ j ∈ Finset.univ.erase i, w i j := by
  simp [combinatorialSignedLaplacian_def]

@[simp, grind =] theorem combinatorialSignedLaplacian_apply_ne (w : V → V → ℝ) {i j : V}
    (hij : i ≠ j) : combinatorialSignedLaplacian w i j = -w i j := by
  simp [combinatorialSignedLaplacian_def, hij]

/-- For symmetric `w`, `Matrix.combinatorialSignedLaplacian w` is Hermitian. -/
theorem isHermitian_combinatorialSignedLaplacian {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (combinatorialSignedLaplacian w).IsHermitian :=
  (isLaplacian_signedGraphLaplacian hw).neg.isHermitian

/-- Quadratic form identity for `signedGraphLaplacian w`:
`x ⬝ᵥ (signedGraphLaplacian w *ᵥ x) = -(1 / 2) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2`. -/
theorem dotProduct_signedGraphLaplacian_mulVec {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (x : V → ℝ) :
    x ⬝ᵥ (signedGraphLaplacian w *ᵥ x) = -(1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (signedGraphLaplacian w *ᵥ x) = ∑ i, ∑ j, w i j * x i * (x j - x i) := by
    simp only [dotProduct, signedGraphLaplacian_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : x ⬝ᵥ (signedGraphLaplacian w *ᵥ x) = ∑ i, ∑ j, w i j * x j * (x i - x j) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hw j i]
  have hsum : 2 * (x ⬝ᵥ (signedGraphLaplacian w *ᵥ x)) = -∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
    calc 2 * (x ⬝ᵥ (signedGraphLaplacian w *ᵥ x))
        = (∑ i, ∑ j, w i j * x i * (x j - x i)) + ∑ i, ∑ j, w i j * x j * (x i - x j) := by
            linarith [h1, h2]
      _ = ∑ i, ∑ j, -(w i j * (x i - x j) ^ 2) := by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by simp_rw [Finset.sum_neg_distrib]
  linarith

/-- Quadratic form identity for `combinatorialSignedLaplacian w`:
`x ⬝ᵥ (combinatorialSignedLaplacian w *ᵥ x) = (1 / 2) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2`. -/
theorem dotProduct_combinatorialSignedLaplacian_mulVec {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (x : V → ℝ) :
    x ⬝ᵥ (combinatorialSignedLaplacian w *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  rw [combinatorialSignedLaplacian_def, Matrix.neg_mulVec, dotProduct_neg,
    dotProduct_signedGraphLaplacian_mulVec hw]; ring

end SignedGraphLaplacian

/-! ### 2. Eigenvalue Sign Counts for Real Hermitian Matrices -/

namespace IsHermitian

section EigenvalueCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}

/-- The number of strictly positive eigenvalues (counted with multiplicity) of `A`. -/
noncomputable def posEigenvalueCount (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i).card

lemma posEigenvalueCount_def (hA : A.IsHermitian) :
    hA.posEigenvalueCount = (Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i).card := rfl

/-- The number of strictly negative eigenvalues (counted with multiplicity) of `A`. -/
noncomputable def negEigenvalueCount (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card

lemma negEigenvalueCount_def (hA : A.IsHermitian) :
    hA.negEigenvalueCount = (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card := rfl

/-- The number of zero eigenvalues (counted with multiplicity) of `A`. -/
noncomputable def zeroEigenvalueCount (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ hA.eigenvalues i = 0).card

lemma zeroEigenvalueCount_def (hA : A.IsHermitian) :
    hA.zeroEigenvalueCount = (Finset.univ.filter fun i ↦ hA.eigenvalues i = 0).card := rfl

private lemma posEigenvalueCount_congr (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posEigenvalueCount = hB.posEigenvalueCount := by subst h; rfl

private lemma negEigenvalueCount_congr (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.negEigenvalueCount = hB.negEigenvalueCount := by subst h; rfl

private lemma zeroEigenvalueCount_congr (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.zeroEigenvalueCount = hB.zeroEigenvalueCount := by subst h; rfl

/-- The positive, negative, and zero eigenvalue counts sum to `Fintype.card V`. -/
theorem posEigenvalueCount_add_negEigenvalueCount_add_zeroEigenvalueCount (hA : A.IsHermitian) :
    hA.posEigenvalueCount + hA.negEigenvalueCount + hA.zeroEigenvalueCount = Fintype.card V := by
  rw [posEigenvalueCount_def, negEigenvalueCount_def, zeroEigenvalueCount_def]
  have h12 : Disjoint (Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i)
      (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ hp hn ↦ lt_asymm hp hn
  have h123 : Disjoint ((Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i) ∪
      (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0))
      (Finset.univ.filter fun i ↦ hA.eigenvalues i = 0) :=
    Finset.disjoint_left.mpr fun i hi h0 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
      rcases hi with h | h <;> linarith
  rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · exact Or.inl (Or.inl h)

private lemma card_filter_eigenvalues_eq_of_charpoly {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {m : Multiset ℝ} (hchar : A.charpoly = (m.map fun r ↦ Polynomial.X - Polynomial.C r).prod)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (hA.eigenvalues i)).card = (m.filter P).card := by
  have hroots : A.charpoly.roots = m := by rw [hchar, Polynomial.roots_multiset_prod_X_sub_C]
  have hmap : Multiset.map hA.eigenvalues Finset.univ.val = m := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues.symm.trans hroots
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def] using congrArg (fun s ↦ Multiset.card (Multiset.filter P s)) hmap

private lemma card_filter_eigenvalues_neg (hA : A.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (hA.neg.eigenvalues i)).card =
      (Finset.univ.filter fun i ↦ P (-hA.eigenvalues i)).card := by
  have hneg_diag : -A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ -hA.eigenvalues i) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_neg]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hchar : (-A).charpoly = ((Finset.univ.val.map fun i ↦ -hA.eigenvalues i).map
      fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [hneg_diag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal, Multiset.map_map]
  rw [card_filter_eigenvalues_eq_of_charpoly hA.neg hchar P]
  simp only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def]

theorem posEigenvalueCount_neg (hA : A.IsHermitian) :
    hA.neg.posEigenvalueCount = hA.negEigenvalueCount := by
  rw [posEigenvalueCount_def, negEigenvalueCount_def,
    card_filter_eigenvalues_neg hA (fun r ↦ 0 < r)]; congr 1; ext i; simp

theorem negEigenvalueCount_neg (hA : A.IsHermitian) :
    hA.neg.negEigenvalueCount = hA.posEigenvalueCount := by
  rw [negEigenvalueCount_def, posEigenvalueCount_def,
    card_filter_eigenvalues_neg hA (fun r ↦ r < 0)]; congr 1; ext i; simp

theorem zeroEigenvalueCount_neg (hA : A.IsHermitian) :
    hA.neg.zeroEigenvalueCount = hA.zeroEigenvalueCount := by
  rw [zeroEigenvalueCount_def, zeroEigenvalueCount_def,
    card_filter_eigenvalues_neg hA (fun r ↦ r = 0)]; congr 1; ext i; simp

/-- The zero eigenvalue count of `A` equals `Module.finrank ℝ (LinearMap.ker A.mulVecLin)`. -/
theorem zeroEigenvalueCount_eq_finrank_ker (hA : A.IsHermitian) :
    hA.zeroEigenvalueCount = Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrank_def : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) :=
    A.finrank_range_mulVecLin.symm
  rw [← hrank_def, hA.rank_eq_card_non_zero_eigs, Module.finrank_pi, Fintype.card_subtype] at hrn
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun i ↦ hA.eigenvalues i = 0)
  rw [← zeroEigenvalueCount_def, Finset.card_univ] at hpart; simp_rw [← ne_eq] at hpart; omega

end EigenvalueCounts

end IsHermitian

end Matrix

/-! ### 3. Signed-Weight Support Graphs, Component Counts, and Locally Constant Subspaces -/

namespace SimpleGraph

section SignedSupportGraphs

variable {V : Type*}

/-- Undirected support graph of symmetric `w : V → V → ℝ`: edges `i ≠ j ∧ w i j ≠ 0`. -/
def supportGraph (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) : SimpleGraph V where
  Adj i j := i ≠ j ∧ w i j ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hw _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem supportGraph_adj (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) (i j : V) :
    (supportGraph w hw).Adj i j ↔ i ≠ j ∧ w i j ≠ 0 := Iff.rfl

/-- Positive-weight subgraph of symmetric `w : V → V → ℝ`: edges `i ≠ j ∧ 0 < w i j`. -/
def posWeightGraph (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) : SimpleGraph V where
  Adj i j := i ≠ j ∧ 0 < w i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hw _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem posWeightGraph_adj (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (i j : V) : (posWeightGraph w hw).Adj i j ↔ i ≠ j ∧ 0 < w i j := Iff.rfl

/-- Negative-weight subgraph of symmetric `w : V → V → ℝ`: edges `i ≠ j ∧ w i j < 0`. -/
def negWeightGraph (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) : SimpleGraph V where
  Adj i j := i ≠ j ∧ w i j < 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hw _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem negWeightGraph_adj (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (i j : V) : (negWeightGraph w hw).Adj i j ↔ i ≠ j ∧ w i j < 0 := Iff.rfl

/-- Every positive-weight edge belongs to `SimpleGraph.supportGraph`. -/
theorem posWeightGraph_le_supportGraph (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    posWeightGraph w hw ≤ supportGraph w hw := fun _ _ h ↦ ⟨h.1, ne_of_gt h.2⟩

/-- Every negative-weight edge belongs to `SimpleGraph.supportGraph`. -/
theorem negWeightGraph_le_supportGraph (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) :
    negWeightGraph w hw ≤ supportGraph w hw := fun _ _ h ↦ ⟨h.1, ne_of_lt h.2⟩

/-- Negating the weights turns `SimpleGraph.posWeightGraph` into `SimpleGraph.negWeightGraph`. -/
theorem posWeightGraph_neg (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    {hw' : ∀ i j, (-w) i j = (-w) j i} : posWeightGraph (-w) hw' = negWeightGraph w hw := by
  ext i j; simp

/-- Negating the weights turns `SimpleGraph.negWeightGraph` into `SimpleGraph.posWeightGraph`. -/
theorem negWeightGraph_neg (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    {hw' : ∀ i j, (-w) i j = (-w) j i} : negWeightGraph (-w) hw' = posWeightGraph w hw := by
  ext i j; simp

/-- Negating the weights leaves `SimpleGraph.supportGraph` invariant. -/
theorem supportGraph_neg (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    {hw' : ∀ i j, (-w) i j = (-w) j i} : supportGraph (-w) hw' = supportGraph w hw := by
  ext i j; simp

end SignedSupportGraphs

section ComponentsAndLocallyConstant

variable {V : Type*}

/-- The number of connected components of a simple graph `G`. -/
noncomputable def connectedComponentCount (G : SimpleGraph V) : ℕ := Nat.card G.ConnectedComponent

lemma connectedComponentCount_def (G : SimpleGraph V) :
    G.connectedComponentCount = Nat.card G.ConnectedComponent := rfl

/-- Adding edges to a finite simple graph cannot increase its connected-component count. -/
theorem connectedComponentCount_antitone [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.connectedComponentCount ≤ G₁.connectedComponentCount :=
  ConnectedComponent.card_le_card_of_le h

/-- The Euclidean subspace of real vertex functions constant along every edge of `G`. -/
def locallyConstantSubmodule (G : SimpleGraph V) :
    Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x : EuclideanSpace ℝ V | ∀ i j, G.Adj i j → x i = x j}
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx i j hij := by simp [hx i j hij]

@[simp, grind =] theorem mem_locallyConstantSubmodule_iff (G : SimpleGraph V)
    (x : EuclideanSpace ℝ V) : x ∈ G.locallyConstantSubmodule ↔ ∀ i j, G.Adj i j → x i = x j :=
  Iff.rfl

private lemma eq_of_walk_of_adj_eq {α : Type*} {G : SimpleGraph V} {f : V → α}
    (h : ∀ i j, G.Adj i j → f i = f j) : ∀ {u v}, G.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj p => (h _ _ hadj).trans (eq_of_walk_of_adj_eq h p)

/-- Membership in `SimpleGraph.locallyConstantSubmodule` is constancy on reachable pairs. -/
theorem mem_locallyConstantSubmodule_iff_forall_reachable (G : SimpleGraph V)
    (x : EuclideanSpace ℝ V) :
    x ∈ G.locallyConstantSubmodule ↔ ∀ i j, G.Reachable i j → x i = x j :=
  ⟨fun hx _ _ ⟨w⟩ ↦ eq_of_walk_of_adj_eq hx w, fun h i j hij ↦ h i j hij.reachable⟩

/-- The dimension of `SimpleGraph.locallyConstantSubmodule G` equals `G.connectedComponentCount`. -/
theorem finrank_locallyConstantSubmodule [Finite V] (G : SimpleGraph V) :
    Module.finrank ℝ G.locallyConstantSubmodule = G.connectedComponentCount := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : G.locallyConstantSubmodule ≃ₗ[ℝ] (G.ConnectedComponent → ℝ) :=
    { toFun := fun x ↦ Quot.lift (fun v ↦ x.val v)
        (fun u v huv ↦
          (G.mem_locallyConstantSubmodule_iff_forall_reachable x.val).mp x.property u v huv)
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun v ↦ f (G.connectedComponentMk v)),
        fun i j hij ↦ by simp [ConnectedComponent.connectedComponentMk_eq_of_adj hij]⟩
      map_add' := fun _ _ ↦ by ext c; induction c using ConnectedComponent.ind with | h _ => rfl
      map_smul' := fun _ _ ↦ by ext c; induction c using ConnectedComponent.ind with | h _ => rfl
      left_inv := fun _ ↦ by ext v; rfl
      right_inv := fun _ ↦ by ext c; induction c using ConnectedComponent.ind with | h _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, connectedComponentCount_def, Nat.card_eq_fintype_card]

end ComponentsAndLocallyConstant

end SimpleGraph

/-! ### 4. Bronski--DeVille / Amorim--Manoel Signed-Laplacian Inertia Bounds -/

namespace Matrix

section ComponentComparison

variable {V : Type*} [Finite V]

/-- The support graph has at most as many connected components as `posWeightGraph`. -/
theorem supportGraph_connectedComponentCount_le_posWeightGraph {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) : (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (SimpleGraph.posWeightGraph w hw).connectedComponentCount :=
  SimpleGraph.connectedComponentCount_antitone (SimpleGraph.posWeightGraph_le_supportGraph w hw)

/-- The support graph has at most as many connected components as `negWeightGraph`. -/
theorem supportGraph_connectedComponentCount_le_negWeightGraph {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) : (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (SimpleGraph.negWeightGraph w hw).connectedComponentCount :=
  SimpleGraph.connectedComponentCount_antitone (SimpleGraph.negWeightGraph_le_supportGraph w hw)

end ComponentComparison

section InertiaBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma inner_toEuclideanLin_signedGraphLaplacian {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (x : EuclideanSpace ℝ V) :
    ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  have hinner : ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ =
      x.ofLp ⬝ᵥ (signedGraphLaplacian w *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, toLpLin_apply]
  rw [hinner, dotProduct_signedGraphLaplacian_mulVec hw]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ i : V, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  let b := hA.eigenvectorBasis; have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hrepr : ∀ i : V, b.repr (A.toEuclideanLin x) i = hA.eigenvalues i * b.repr x i := fun i ↦ by
    have hbi : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
      ext v; simpa [toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) v
    rw [b.repr_apply_apply, b.repr_apply_apply, (hT (b i) x).symm, hbi, inner_smul_left,
      conj_trivial]
  rw [← b.repr.inner_map_map x (A.toEuclideanLin x), EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]; ring

private lemma inner_toEuclideanLin_pos_of_mem_spanIndices_pos {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {x : EuclideanSpace ℝ V}
    (hx : x ∈ hA.eigenvectorBasis.spanIndices {i : V | 0 < hA.eigenvalues i}) (hx0 : x ≠ 0) :
    0 < ⟪x, A.toEuclideanLin x⟫_ℝ := by
  let b := hA.eigenvectorBasis
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, b.repr x i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hx0 (b.repr.injective (PiLp.ext fun i ↦ by simpa using hnone i))
  have hi₀_pos : 0 < hA.eigenvalues i₀ := by
    by_contra hle; exact hi₀ (b.repr_eq_zero_of_mem_spanIndices hx hle)
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hA x]
  refine Finset.sum_pos' (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀)⟩
  by_cases hi : 0 < hA.eigenvalues i
  · exact mul_nonneg hi.le (sq_nonneg _)
  · rw [b.repr_eq_zero_of_mem_spanIndices hx hi, sq, mul_zero, mul_zero]

private lemma inner_toEuclideanLin_nonpos_of_mem_spanIndices_le {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {x : EuclideanSpace ℝ V}
    (hx : x ∈ hA.eigenvectorBasis.spanIndices {i : V | hA.eigenvalues i ≤ 0}) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ 0 := by
  let b := hA.eigenvectorBasis; rw [inner_toEuclideanLin_eq_sum_eigenvalues hA x]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i ≤ 0
  · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
  · rw [b.repr_eq_zero_of_mem_spanIndices hx hi, sq, mul_zero, mul_zero]

omit [Fintype V] [DecidableEq V] in
private lemma neg_weight_mul_sq_nonneg_of_mem_posWeight {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) {x : EuclideanSpace ℝ V}
    (hx : x ∈ (SimpleGraph.posWeightGraph w hw).locallyConstantSubmodule) (i j : V) :
    0 ≤ -(w i j * (x i - x j) ^ 2) := by
  by_cases hpos : i ≠ j ∧ 0 < w i j
  · rw [(SimpleGraph.mem_locallyConstantSubmodule_iff _ _).mp hx i j hpos,
      sub_self, sq, mul_zero, mul_zero, neg_zero]
  · by_cases hij : i = j
    · subst hij; rw [sub_self, sq, mul_zero, mul_zero, neg_zero]
    · exact neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hlt ↦ hpos ⟨hij, hlt⟩) (sq_nonneg _))

private lemma inner_signedGraphLaplacian_nonneg_of_mem_posWeight {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) {x : EuclideanSpace ℝ V}
    (hx : x ∈ (SimpleGraph.posWeightGraph w hw).locallyConstantSubmodule) :
    0 ≤ ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_signedGraphLaplacian hw x]
  have hle : 0 ≤ ∑ i, ∑ j, -(w i j * (x i - x j) ^ 2) := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ neg_weight_mul_sq_nonneg_of_mem_posWeight hw hx i j
  simp only [Finset.sum_neg_distrib] at hle; linarith

private lemma mem_supportGraph_of_mem_posWeight_of_inner_nonpos {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) {x : EuclideanSpace ℝ V}
    (hx_pos : x ∈ (SimpleGraph.posWeightGraph w hw).locallyConstantSubmodule)
    (hx_nonpos : ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ ≤ 0) :
    x ∈ (SimpleGraph.supportGraph w hw).locallyConstantSubmodule := by
  have hzero : ∑ i, ∑ j, -(w i j * (x i - x j) ^ 2) = 0 := by
    have heq0 : ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ = 0 :=
      le_antisymm hx_nonpos (inner_signedGraphLaplacian_nonneg_of_mem_posWeight hw hx_pos)
    rw [inner_toEuclideanLin_signedGraphLaplacian hw x] at heq0
    simp only [Finset.sum_neg_distrib]; linarith
  have hall : ∀ i j : V, -(w i j * (x i - x j) ^ 2) = 0 := fun i j ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      neg_weight_mul_sq_nonneg_of_mem_posWeight hw hx_pos a b).mp hzero i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      neg_weight_mul_sq_nonneg_of_mem_posWeight hw hx_pos i b).mp hi j (Finset.mem_univ j)
  rw [SimpleGraph.mem_locallyConstantSubmodule_iff]; intro i j hij
  rcases mul_eq_zero.mp (neg_eq_zero.mp (hall i j)) with hwij | hxsq
  · exact absurd hwij hij.2
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hxsq)

private lemma inner_signedGraphLaplacian_nonpos_of_mem_negWeight {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) {x : EuclideanSpace ℝ V}
    (hx : x ∈ (SimpleGraph.negWeightGraph w hw).locallyConstantSubmodule) :
    ⟪x, (signedGraphLaplacian w).toEuclideanLin x⟫_ℝ ≤ 0 := by
  have hw' : ∀ i j, (-w) i j = (-w) j i := fun i j ↦ congrArg Neg.neg (hw i j)
  have hge := inner_signedGraphLaplacian_nonneg_of_mem_posWeight hw'
    (by rwa [SimpleGraph.posWeightGraph_neg w hw])
  rw [inner_toEuclideanLin_signedGraphLaplacian hw'] at hge
  rw [inner_toEuclideanLin_signedGraphLaplacian hw]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hge; linarith

private lemma posEigenvalueCount_signedGraphLaplacian_neg {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) (hw' : ∀ i j, (-w) i j = (-w) j i) :
    (isHermitian_signedGraphLaplacian hw').posEigenvalueCount =
      (isHermitian_signedGraphLaplacian hw).negEigenvalueCount := by
  rw [IsHermitian.posEigenvalueCount_congr (signedGraphLaplacian_neg w)
    (isHermitian_signedGraphLaplacian hw') (isHermitian_signedGraphLaplacian hw).neg,
    IsHermitian.posEigenvalueCount_neg]

/-- Additive lower bound `c(G₊) ≤ n₊(L_J) + c(G)`. -/
theorem posWeightGraph_connectedComponentCount_le_add {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (SimpleGraph.posWeightGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).posEigenvalueCount +
        (SimpleGraph.supportGraph w hw).connectedComponentCount := by
  classical
  let hL := isHermitian_signedGraphLaplacian hw; let b := hL.eigenvectorBasis
  let s_le : Finset V := Finset.univ.filter fun i ↦ hL.eigenvalues i ≤ 0
  let E_le := b.spanIndices (s_le : Set V)
  let W_pos := (SimpleGraph.posWeightGraph w hw).locallyConstantSubmodule
  have hinf_le : W_pos ⊓ E_le ≤ (SimpleGraph.supportGraph w hw).locallyConstantSubmodule :=
    fun _ ⟨hx_pos, hx_le⟩ ↦ mem_supportGraph_of_mem_posWeight_of_inner_nonpos hw hx_pos
      (inner_toEuclideanLin_nonpos_of_mem_spanIndices_le hL
        (by simpa [E_le, s_le] using hx_le))
  have hdim_sup : Module.finrank ℝ ↥(W_pos ⊔ E_le) ≤ Fintype.card V :=
    (Submodule.finrank_le (W_pos ⊔ E_le)).trans_eq finrank_euclideanSpace
  have hdim_inf := (Submodule.finrank_mono hinf_le).trans_eq
    (SimpleGraph.finrank_locallyConstantSubmodule (SimpleGraph.supportGraph w hw))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W_pos E_le
  have hW_pos : Module.finrank ℝ W_pos =
      (SimpleGraph.posWeightGraph w hw).connectedComponentCount :=
    SimpleGraph.finrank_locallyConstantSubmodule _
  have hE_le : Module.finrank ℝ E_le = s_le.card := b.finrank_spanIndices s_le
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun i ↦ 0 < hL.eigenvalues i)
  have hs_le_eq : Finset.univ.filter (fun i ↦ ¬ 0 < hL.eigenvalues i) = s_le := by
    ext i; simp [s_le, not_lt]
  rw [← hL.posEigenvalueCount_def, hs_le_eq, Finset.card_univ] at hpart; omega

/-- Lower bound `c(G₊) - c(G) ≤ n₊(L_J)`. -/
theorem signedGraphLaplacian_posEigenvalueCount_ge {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).posEigenvalueCount :=
  Nat.sub_le_iff_le_add.mpr (posWeightGraph_connectedComponentCount_le_add hw)

/-- Additive upper bound `n₊(L_J) + c(G₋) ≤ |V|`. -/
theorem signedGraphLaplacian_posEigenvalueCount_add_le {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) : (isHermitian_signedGraphLaplacian hw).posEigenvalueCount +
      (SimpleGraph.negWeightGraph w hw).connectedComponentCount ≤ Fintype.card V := by
  classical
  let hL := isHermitian_signedGraphLaplacian hw; let b := hL.eigenvectorBasis
  let s_pos : Finset V := Finset.univ.filter fun i ↦ 0 < hL.eigenvalues i
  let E_pos := b.spanIndices (s_pos : Set V)
  let W_neg := (SimpleGraph.negWeightGraph w hw).locallyConstantSubmodule
  have hdisj : E_pos ⊓ W_neg = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx_pos, hx_neg⟩; by_contra hx0
    have h1 := inner_toEuclideanLin_pos_of_mem_spanIndices_pos hL
      (by simpa [E_pos, s_pos] using hx_pos) hx0
    have h2 := inner_signedGraphLaplacian_nonpos_of_mem_negWeight hw hx_neg; linarith
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E_pos W_neg
  have hdim_sup : Module.finrank ℝ ↥(E_pos ⊔ W_neg) ≤ Fintype.card V :=
    (Submodule.finrank_le (E_pos ⊔ W_neg)).trans_eq finrank_euclideanSpace
  have hE_pos : Module.finrank ℝ E_pos = hL.posEigenvalueCount := by
    rw [b.finrank_spanIndices s_pos, hL.posEigenvalueCount_def]
  have hW_neg := SimpleGraph.finrank_locallyConstantSubmodule (SimpleGraph.negWeightGraph w hw)
  rw [hdisj, finrank_bot, add_zero, hE_pos, hW_neg] at hgrass; omega

/-- Upper bound `n₊(L_J) ≤ |V| - c(G₋)`. -/
theorem signedGraphLaplacian_posEigenvalueCount_le {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (isHermitian_signedGraphLaplacian hw).posEigenvalueCount ≤
      Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount :=
  Nat.le_sub_of_add_le (signedGraphLaplacian_posEigenvalueCount_add_le hw)

/-- Additive lower bound `c(G₋) ≤ n₋(L_J) + c(G)`. -/
theorem negWeightGraph_connectedComponentCount_le_add {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (SimpleGraph.negWeightGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).negEigenvalueCount +
        (SimpleGraph.supportGraph w hw).connectedComponentCount := by
  have hw' : ∀ i j, (-w) i j = (-w) j i := fun i j ↦ congrArg Neg.neg (hw i j)
  have h := posWeightGraph_connectedComponentCount_le_add hw'
  rwa [SimpleGraph.posWeightGraph_neg w hw, SimpleGraph.supportGraph_neg w hw,
    posEigenvalueCount_signedGraphLaplacian_neg hw hw'] at h

/-- Lower bound `c(G₋) - c(G) ≤ n₋(L_J)`. -/
theorem signedGraphLaplacian_negEigenvalueCount_ge {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (SimpleGraph.negWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).negEigenvalueCount :=
  Nat.sub_le_iff_le_add.mpr (negWeightGraph_connectedComponentCount_le_add hw)

/-- Additive upper bound `n₋(L_J) + c(G₊) ≤ |V|`. -/
theorem signedGraphLaplacian_negEigenvalueCount_add_le {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) : (isHermitian_signedGraphLaplacian hw).negEigenvalueCount +
      (SimpleGraph.posWeightGraph w hw).connectedComponentCount ≤ Fintype.card V := by
  have hw' : ∀ i j, (-w) i j = (-w) j i := fun i j ↦ congrArg Neg.neg (hw i j)
  have h := signedGraphLaplacian_posEigenvalueCount_add_le hw'
  rwa [SimpleGraph.negWeightGraph_neg w hw,
    posEigenvalueCount_signedGraphLaplacian_neg hw hw'] at h

/-- Upper bound `n₋(L_J) ≤ |V| - c(G₊)`. -/
theorem signedGraphLaplacian_negEigenvalueCount_le {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (isHermitian_signedGraphLaplacian hw).negEigenvalueCount ≤
      Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount :=
  Nat.le_sub_of_add_le (signedGraphLaplacian_negEigenvalueCount_add_le hw)

/-- Lower bound `c(G) ≤ n₀(L_J)`. -/
theorem signedGraphLaplacian_zeroEigenvalueCount_ge {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount := by
  classical
  let hL := isHermitian_signedGraphLaplacian hw
  let W := (SimpleGraph.supportGraph w hw).locallyConstantSubmodule
  let phi : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  have hsub : W.map phi.toLinearMap ≤ LinearMap.ker (signedGraphLaplacian w).mulVecLin := by
    rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    rw [signedGraphLaplacian_mulVec_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hwij : w i j = 0
      · simp [hwij]
      · have hxeq := (SimpleGraph.mem_locallyConstantSubmodule_iff _ _).mp hx i j ⟨hij, hwij⟩
        change w i j * (x j - x i) = 0; rw [hxeq, sub_self, mul_zero]
  have hdim_W := SimpleGraph.finrank_locallyConstantSubmodule (SimpleGraph.supportGraph w hw)
  have hdim_map := (Submodule.equivMapOfInjective phi.toLinearMap phi.injective W).finrank_eq.symm
  rw [hL.zeroEigenvalueCount_eq_finrank_ker, ← hdim_W, ← hdim_map]
  exact Submodule.finrank_mono hsub

/-- Additive upper bound `n₀(L_J) + c(G₊) + c(G₋) ≤ |V| + 2 * c(G)`. -/
theorem signedGraphLaplacian_zeroEigenvalueCount_add_le {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    (isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount +
        (SimpleGraph.posWeightGraph w hw).connectedComponentCount +
        (SimpleGraph.negWeightGraph w hw).connectedComponentCount ≤
      Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount := by
  have hsum := (isHermitian_signedGraphLaplacian hw
    ).posEigenvalueCount_add_negEigenvalueCount_add_zeroEigenvalueCount
  have hpos := posWeightGraph_connectedComponentCount_le_add hw
  have hneg := negWeightGraph_connectedComponentCount_le_add hw; omega

/-- Upper bound `n₀(L_J) ≤ |V| + 2 * c(G) - c(G₊) - c(G₋)`. -/
theorem signedGraphLaplacian_zeroEigenvalueCount_le {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ≤
      Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount -
        (SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.negWeightGraph w hw).connectedComponentCount := by
  have h := signedGraphLaplacian_zeroEigenvalueCount_add_le hw; omega

/-- **Bronski--DeVille / Amorim--Manoel Signed-Laplacian Inertia Bounds** (`L_J = A - D`):
bounds `n₊`, `n₋`, and `n₀` of `signedGraphLaplacian w` via component counts of `G`, `G₊`, `G₋`.
-/
theorem signedGraphLaplacian_inertia_bounds {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).posEigenvalueCount ∧
      (isHermitian_signedGraphLaplacian hw).posEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.negWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).negEigenvalueCount ∧
      (isHermitian_signedGraphLaplacian hw).negEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ∧
      (isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ≤
        Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph w hw).connectedComponentCount) :=
  ⟨⟨signedGraphLaplacian_posEigenvalueCount_ge hw, signedGraphLaplacian_posEigenvalueCount_le hw⟩,
    ⟨signedGraphLaplacian_negEigenvalueCount_ge hw, signedGraphLaplacian_negEigenvalueCount_le hw⟩,
    ⟨signedGraphLaplacian_zeroEigenvalueCount_ge hw,
      signedGraphLaplacian_zeroEigenvalueCount_le hw⟩⟩

/-- **Dual Signed-Laplacian Inertia Bounds** (combinatorial convention `L_C = D - A`), obtained
from `signedGraphLaplacian_inertia_bounds` via `combinatorialSignedLaplacian w = -L_J(w)`. -/
theorem combinatorialSignedLaplacian_inertia_bounds {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    ((SimpleGraph.negWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount ∧
      (isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_combinatorialSignedLaplacian hw).negEigenvalueCount ∧
      (isHermitian_combinatorialSignedLaplacian hw).negEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (isHermitian_combinatorialSignedLaplacian hw).zeroEigenvalueCount ∧
      (isHermitian_combinatorialSignedLaplacian hw).zeroEigenvalueCount ≤
        Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph w hw).connectedComponentCount) := by
  have hw' : ∀ i j, (-w) i j = (-w) j i := fun i j ↦ congrArg Neg.neg (hw i j)
  have hmat : combinatorialSignedLaplacian w = signedGraphLaplacian (-w) := by
    rw [combinatorialSignedLaplacian_def, signedGraphLaplacian_neg]
  have h := signedGraphLaplacian_inertia_bounds hw'
  rwa [SimpleGraph.posWeightGraph_neg w hw, SimpleGraph.negWeightGraph_neg w hw,
    SimpleGraph.supportGraph_neg w hw,
    ← IsHermitian.posEigenvalueCount_congr hmat
      (isHermitian_combinatorialSignedLaplacian hw) (isHermitian_signedGraphLaplacian hw'),
    ← IsHermitian.negEigenvalueCount_congr hmat
      (isHermitian_combinatorialSignedLaplacian hw) (isHermitian_signedGraphLaplacian hw'),
    ← IsHermitian.zeroEigenvalueCount_congr hmat
      (isHermitian_combinatorialSignedLaplacian hw) (isHermitian_signedGraphLaplacian hw')] at h

end InertiaBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma charpoly_fin_two_signed_laplacian (s : ℝ) :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -s else s
    L.charpoly =
      (({(0 : ℝ), -2 * s} : Multiset ℝ).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  intro L; rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne L 0 1 h01,
    Matrix.charmatrix_apply_ne L 1 0 h10, L, Matrix.of_apply, h01, h10, ↓reduceIte,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Polynomial.C_0, sub_zero, map_mul, map_neg, Polynomial.C_ofNat]; ring

private lemma counts_of_charpoly_multiset {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {m : Multiset ℝ}
    (hchar : A.charpoly = (m.map fun r ↦ Polynomial.X - Polynomial.C r).prod) :
    hA.posEigenvalueCount = (m.filter (fun r ↦ 0 < r)).card ∧
      hA.negEigenvalueCount = (m.filter (fun r ↦ r < 0)).card ∧
      hA.zeroEigenvalueCount = (m.filter (fun r ↦ r = 0)).card := by
  rw [IsHermitian.posEigenvalueCount_def, IsHermitian.negEigenvalueCount_def,
    IsHermitian.zeroEigenvalueCount_def]
  exact ⟨IsHermitian.card_filter_eigenvalues_eq_of_charpoly hA hchar (fun r ↦ 0 < r),
    IsHermitian.card_filter_eigenvalues_eq_of_charpoly hA hchar (fun r ↦ r < 0),
    IsHermitian.card_filter_eigenvalues_eq_of_charpoly hA hchar (fun r ↦ r = 0)⟩

/-- Positive-weight `K₂` witness (`Fin 2`, `w 0 1 = w 1 0 = 1`): `signedGraphLaplacian w` has
`n₊ = 0, n₋ = 1, n₀ = 1`, whereas `combinatorialSignedLaplacian w` has `n₊ = 1, n₋ = 0, n₀ = 1`.
-/
theorem signedGraphLaplacian_completeGraph_fin_two_witness :
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let hw : ∀ i j, w i j = w j i := fun i j ↦ by by_cases hij : i = j <;> simp [w, hij, eq_comm]
    let hJ := isHermitian_signedGraphLaplacian hw
    let hC := isHermitian_combinatorialSignedLaplacian hw
    (hJ.posEigenvalueCount = 0 ∧ hJ.negEigenvalueCount = 1 ∧ hJ.zeroEigenvalueCount = 1) ∧
    (hC.posEigenvalueCount = 1 ∧ hC.negEigenvalueCount = 0 ∧ hC.zeroEigenvalueCount = 1) := by
  intro w hw hJ hC
  have hL_eq : signedGraphLaplacian w = Matrix.of fun i j : Fin 2 ↦ if i = j then -(1 : ℝ) else 1 :=
    by ext i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hchar : (signedGraphLaplacian w).charpoly =
      (({(0 : ℝ), -2} : Multiset ℝ).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [hL_eq]; simpa using charpoly_fin_two_signed_laplacian 1
  obtain ⟨hposJ, hnegJ, hzJ⟩ := counts_of_charpoly_multiset hJ hchar
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    at hposJ hnegJ hzJ
  norm_num at hposJ hnegJ hzJ
  have hposC := (IsHermitian.posEigenvalueCount_congr (rfl : combinatorialSignedLaplacian w = _)
    hC hJ.neg).trans hJ.posEigenvalueCount_neg
  have hnegC := (IsHermitian.negEigenvalueCount_congr (rfl : combinatorialSignedLaplacian w = _)
    hC hJ.neg).trans hJ.negEigenvalueCount_neg
  have hzC := (IsHermitian.zeroEigenvalueCount_congr (rfl : combinatorialSignedLaplacian w = _)
    hC hJ.neg).trans hJ.zeroEigenvalueCount_neg
  exact ⟨⟨hposJ, hnegJ, hzJ⟩, ⟨hposC.trans hnegJ, hnegC.trans hposJ, hzC.trans hzJ⟩⟩

private lemma connectedComponentCount_eq_of_equiv_fin {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (f : V → Fin k) (hf : ∀ u v, G.Adj u v → f u = f v)
    (g : Fin k → V) (hfg : ∀ c, f (g c) = c) (hgf : ∀ v, G.Reachable v (g (f v))) :
    G.connectedComponentCount = k := by
  let e : G.ConnectedComponent ≃ Fin k :=
    { toFun := Quot.lift f fun _ _ ⟨w⟩ ↦ SimpleGraph.eq_of_walk_of_adj_eq hf w
      invFun := fun c ↦ G.connectedComponentMk (g c)
      left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦
        (SimpleGraph.ConnectedComponent.sound (hgf v)).symm
      right_inv := hfg }
  rw [SimpleGraph.connectedComponentCount_def, Nat.card_congr e, Nat.card_fin]

/-- Mixed-sign disconnected 4-vertex witness (`Fin 4` with `{0, 1}` of weight `1` and `{2, 3}` of
weight `-1`): `c(G) = 2`, `c(G₊) = 3`, `c(G₋) = 3`, and exact bounds `1 ≤ n₊ ≤ 1`, `1 ≤ n₋ ≤ 1`,
`2 ≤ n₀ ≤ 2`. -/
theorem signedGraphLaplacian_mixed_fin_four_witness :
    let w : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1 else 0
    let hw : ∀ i j, w i j = w j i := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    let G := SimpleGraph.supportGraph w hw
    let Gpos := SimpleGraph.posWeightGraph w hw
    let Gneg := SimpleGraph.negWeightGraph w hw
    let hL := isHermitian_signedGraphLaplacian hw
    G.connectedComponentCount = 2 ∧ Gpos.connectedComponentCount = 3 ∧
      Gneg.connectedComponentCount = 3 ∧
      (Gpos.connectedComponentCount - G.connectedComponentCount = 1 ∧
        Fintype.card (Fin 4) - Gneg.connectedComponentCount = 1 ∧ hL.posEigenvalueCount = 1) ∧
      (Gneg.connectedComponentCount - G.connectedComponentCount = 1 ∧
        Fintype.card (Fin 4) - Gpos.connectedComponentCount = 1 ∧ hL.negEigenvalueCount = 1) ∧
      (G.connectedComponentCount = 2 ∧
        Fintype.card (Fin 4) + 2 * G.connectedComponentCount -
          Gpos.connectedComponentCount - Gneg.connectedComponentCount = 2 ∧
        hL.zeroEigenvalueCount = 2) := by
  intro w hw G Gpos Gneg hL
  have hcG : G.connectedComponentCount = 2 := by
    refine connectedComponentCount_eq_of_equiv_fin G (fun v ↦ if v.val < 2 then (0 : Fin 2) else 1)
      (fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [G, w])
      (fun c ↦ if c = 0 then 0 else 2) (fun c ↦ by fin_cases c <;> rfl)
      (fun v ↦ by fin_cases v <;> first | exact SimpleGraph.Reachable.rfl |
        exact SimpleGraph.Adj.reachable (by simp [G, w]))
  have hcGpos : Gpos.connectedComponentCount = 3 := by
    refine connectedComponentCount_eq_of_equiv_fin Gpos
      (fun v ↦ if v.val < 2 then 0 else if v = 2 then 1 else 2)
      (fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp [Gpos, w] at huv ⊢ <;> norm_num at huv)
      (fun c ↦ if c = 0 then 0 else if c = 1 then 2 else 3) (fun c ↦ by fin_cases c <;> rfl)
      (fun v ↦ by fin_cases v <;> first | exact SimpleGraph.Reachable.rfl |
        exact SimpleGraph.Adj.reachable (by simp [Gpos, w]))
  have hcGneg : Gneg.connectedComponentCount = 3 := by
    refine connectedComponentCount_eq_of_equiv_fin Gneg
      (fun v ↦ if v = 0 then 0 else if v = 1 then 1 else 2)
      (fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp [Gneg, w] at huv ⊢ <;> norm_num at huv)
      (fun c ↦ if c = 0 then 0 else if c = 1 then 1 else 2) (fun c ↦ by fin_cases c <;> rfl)
      (fun v ↦ by fin_cases v <;> first | exact SimpleGraph.Reachable.rfl |
        exact SimpleGraph.Adj.reachable (by simp [Gneg, w]))
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  have hsub : (signedGraphLaplacian w).submatrix e e = Matrix.fromBlocks A 0 0 B := by
    have he0 : e (Sum.inl 0) = 0 := rfl; have he1 : e (Sum.inl 1) = 1 := rfl
    have he2 : e (Sum.inr 0) = 2 := rfl; have he3 : e (Sum.inr 1) = 3 := rfl
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B, w, he0, he1, he2, he3]
  have hcharL : (signedGraphLaplacian w).charpoly =
      (({(0 : ℝ), -2, 0, 2} : Multiset ℝ).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hre : (signedGraphLaplacian w).charpoly =
        ((signedGraphLaplacian w).submatrix e e).charpoly := by
      simpa [Matrix.reindex_apply] using
        (Matrix.charpoly_reindex e.symm (signedGraphLaplacian w)).symm
    rw [hre, hsub, Matrix.charpoly_fromBlocks_zero₁₂,
      show A.charpoly = (({(0 : ℝ), -2} : Multiset ℝ).map
        fun r ↦ Polynomial.X - Polynomial.C r).prod from by
          simpa [A] using charpoly_fin_two_signed_laplacian 1,
      show B.charpoly = (({(0 : ℝ), 2} : Multiset ℝ).map
        fun r ↦ Polynomial.X - Polynomial.C r).prod from by
          simpa [B] using charpoly_fin_two_signed_laplacian (-1),
      ← Multiset.prod_add, ← Multiset.map_add]; congr 2
  obtain ⟨hpos, hneg, hz⟩ := counts_of_charpoly_multiset hL hcharL
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    at hpos hneg hz
  norm_num at hpos hneg hz; simp only [Fintype.card_fin]
  refine ⟨hcG, hcGpos, hcGneg, ⟨?_, ?_, hpos⟩, ⟨?_, ?_, hneg⟩, ⟨hcG, ?_, hz⟩⟩ <;> omega

end Witnesses

end Matrix
