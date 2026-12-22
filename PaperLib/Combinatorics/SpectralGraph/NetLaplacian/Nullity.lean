/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.ForestCharpoly
public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Basic
public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Coalescence
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Signed Net Laplacian Matrix, Spectrum, Nullity, and Decompositions

Develops the signed adjacency matrix `SignedSimpleGraph.netAdjMatrix`, diagonal net-degree matrix
`SignedSimpleGraph.netDegMatrix`, and net Laplacian matrix `SignedSimpleGraph.netLapMatrix` of a
finite signed graph `Γ : SignedSimpleGraph V`, together with its real spectrum, rank, nullity,
spanning-forest characteristic polynomial, decomposition formulas, and concrete non-vacuity
witnesses:

1. **Matrices**: `L^±(Γ) = L(G⁺) - L(G⁻) = L(G, σ)`, symmetry, Hermitian property, zero row/column
   sums, singularity, sign reversal, `[DecidableEq V]` independence, and `Iso` conjugation.
2. **Spectrum, rank, nullity, and characteristic polynomial**:
   `SignedSimpleGraph.netLapEigenvalues`, `SignedSimpleGraph.netLapRank`,
   `SignedSimpleGraph.netLapNullity`, rank-nullity, eigenvalue-zero and charpoly-root-multiplicity
   characterizations, `1 ≤ Γ.netLapNullity`, all-minors forest expansion, and the nullity-`1`
   signed spanning-tree criterion.
3. **Decompositions**: partition additivity, connected-component additivity, edgeless criterion,
   and vertex-coalescence additivity (`IsCoalescenceDecomp.netLapNullity_eq`).
4. **Concrete `[Nontrivial]` witnesses**: `Fin 2` signed complete graphs `allPos ⊤` / `allNeg ⊤`,
   negative complete joins `completeHalfNegJoin m` (`1 ≤ m`), and `Fin 3` coalesced signed paths.

## Main declarations

- Matrices: `SignedSimpleGraph.netAdjMatrix`, `SignedSimpleGraph.netDegMatrix`,
  `SignedSimpleGraph.netLapMatrix` (`_def`, `_apply*`, `net*_eq_sub*`,
  `netLapMatrix_eq_weightedLapMatrix`, `isSymm_*`, `isHermitian_netLapMatrix`,
  `sum_col_netLapMatrix_eq_zero`, `sum_row_netLapMatrix_eq_zero`, `netLapMatrix_mulVec_one_eq_zero`,
  `det_netLapMatrix_eq_zero`, `*_neg`, `netLapMatrix_congr_decEq`, `Iso.reindex_net*Matrix`,
  `Iso.charpoly_netLapMatrix_eq`).
- Spectrum, rank, nullity & charpoly: `SignedSimpleGraph.netLapEigenvalues` (`_eq`, `_antitone`,
  `_neg`, `Iso.netLapEigenvalues_eq`), `SignedSimpleGraph.netLapRank` (`_def`, `_eq_rank`,
  `_add_netLapNullity`, `_eq_card_non_zero_eigenvalues₀`, `_le_card_sub_one`, `_neg`,
  `Iso.netLapRank_eq`), `SignedSimpleGraph.netLapNullity` (`_def`, `_eq_finrank_ker`,
  `_eq_card_eigenvalues₀_eq_zero`, `_eq_rootMultiplicity_charpoly`, `one_le_netLapNullity`, `_neg`,
  `Iso.netLapNullity_eq`), `SignedSimpleGraph.charpoly_netLapMatrix_eq`,
  `SignedSimpleGraph.coeff_*_charpoly_netLapMatrix`, `SignedSimpleGraph.netLapNullity_eq_one_iff_*`.
- Decompositions: `SignedSimpleGraph.netLapNullity_eq_sum_of_partition`,
  `SignedSimpleGraph.netLapNullity_eq_sum_connectedComponent`,
  `SignedSimpleGraph.netLapRank_eq_sum_connectedComponent`,
  `SignedSimpleGraph.netLapNullity_eq_card_iff_toSimpleGraph_eq_bot`,
  `SignedSimpleGraph.netLapRank_eq_zero_iff_toSimpleGraph_eq_bot`,
  `SignedSimpleGraph.netLapNullity_le_card_sub_one_of_connected`,
  `SignedSimpleGraph.netLapNullity_coalesce`, `SignedSimpleGraph.netLapRank_coalesce`,
  `SignedSimpleGraph.IsCoalescenceDecomp.netLapNullity_eq`.
- Witnesses: `SignedSimpleGraph.netLapMatrix_allPos_top_fin_two`,
  `SignedSimpleGraph.netLapMatrix_allNeg_top_fin_two`,
  `SignedSimpleGraph.netLapNullity_allPos_top_fin_two`,
  `SignedSimpleGraph.netLapNullity_allNeg_top_fin_two`,
  `SignedSimpleGraph.netLapEigenvalues_allPos_top_fin_two`,
  `SignedSimpleGraph.netLapEigenvalues_allNeg_top_fin_two`,
  `SignedSimpleGraph.netLapMatrix_completeHalfNegJoin_eq`,
  `SignedSimpleGraph.netLapRank_completeHalfNegJoin`,
  `SignedSimpleGraph.netLapNullity_completeHalfNegJoin*`,
  `SignedSimpleGraph.netLapNullity_coalesce_fin_two_eq_one`.

## References

* Zhuang Xiong, *The nullity of the net Laplacian matrix of a signed graph*, arXiv:2310.12784
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix Polynomial SignedSimpleGraph

namespace SignedSimpleGraph

/-! ### 1. Net Adjacency, Net Degree, and Net Laplacian Matrices -/

section Matrices

variable {V : Type*} (Γ : SignedSimpleGraph V) (R : Type*)

/-- The signed adjacency matrix `A(Γ)` of `Γ` over `R`, with `(u, v)` entry `(Γ.adjSign u v : R)`.
-/
noncomputable def netAdjMatrix [AddGroupWithOne R] : Matrix V V R :=
  Matrix.of fun u v ↦ (Γ.adjSign u v : R)

theorem netAdjMatrix_def [AddGroupWithOne R] :
    Γ.netAdjMatrix R = Matrix.of fun u v ↦ (Γ.adjSign u v : R) := rfl

@[simp, grind =] theorem netAdjMatrix_apply [AddGroupWithOne R] (u v : V) :
    Γ.netAdjMatrix R u v = (Γ.adjSign u v : R) := rfl

/-- Decomposition `A(Γ) = A(G⁺) - A(G⁻)` of the signed adjacency matrix. -/
theorem netAdjMatrix_eq_sub [AddGroupWithOne R] [DecidableRel Γ.pos.Adj]
    [DecidableRel Γ.neg.Adj] : Γ.netAdjMatrix R = Γ.pos.adjMatrix R - Γ.neg.adjMatrix R := by
  ext u v; simp only [netAdjMatrix_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply]
  by_cases hp : Γ.pos.Adj u v
  · have hn : ¬Γ.neg.Adj u v := SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp
    simp [hp, hn, Γ.adjSign_eq_one_iff.mpr hp]
  · by_cases hn : Γ.neg.Adj u v
    · simp [hp, hn, Γ.adjSign_eq_neg_one_iff.mpr hn]
    · have h0 : ¬Γ.toSimpleGraph.Adj u v := by simp [toSimpleGraph_adj, hp, hn]
      simp [hp, hn, Γ.adjSign_eq_zero_iff.mpr h0]

/-- The signed adjacency matrix `Γ.netAdjMatrix R` is symmetric. -/
theorem isSymm_netAdjMatrix [AddGroupWithOne R] : (Γ.netAdjMatrix R).IsSymm := by
  ext u v; simp [Γ.adjSign_symm u v]

/-- Sign reversal negates the signed adjacency matrix: `A(-Γ) = -A(Γ)`. -/
@[simp] theorem netAdjMatrix_neg [AddGroupWithOne R] :
    (-Γ).netAdjMatrix R = -Γ.netAdjMatrix R := by ext u v; simp

variable [Fintype V] [DecidableEq V]

/-- The diagonal net-degree matrix `D^±(Γ)` of `Γ` over `R`. -/
noncomputable def netDegMatrix [AddGroupWithOne R] : Matrix V V R :=
  Matrix.diagonal fun v ↦ (Γ.netDegree v : R)

theorem netDegMatrix_def [AddGroupWithOne R] :
    Γ.netDegMatrix R = Matrix.diagonal fun v ↦ (Γ.netDegree v : R) := rfl

@[simp] theorem netDegMatrix_apply_eq [AddGroupWithOne R] (v : V) :
    Γ.netDegMatrix R v v = (Γ.netDegree v : R) := by simp [netDegMatrix_def]

@[simp] theorem netDegMatrix_apply_ne [AddGroupWithOne R] {u v : V} (h : u ≠ v) :
    Γ.netDegMatrix R u v = 0 := by simp [netDegMatrix_def, h]

/-- Decomposition `D^±(Γ) = D(G⁺) - D(G⁻)` of the diagonal net-degree matrix. -/
theorem netDegMatrix_eq_sub [AddGroupWithOne R] [DecidableRel Γ.pos.Adj]
    [DecidableRel Γ.neg.Adj] : Γ.netDegMatrix R = Γ.pos.degMatrix R - Γ.neg.degMatrix R := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [SimpleGraph.degMatrix, netDegree_def, posDegree_eq_degree,
      negDegree_eq_degree, Int.cast_sub]
  · simp [SimpleGraph.degMatrix, huv]

/-- The diagonal net-degree matrix `Γ.netDegMatrix R` is symmetric. -/
theorem isSymm_netDegMatrix [AddGroupWithOne R] : (Γ.netDegMatrix R).IsSymm := by
  rw [netDegMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Sign reversal negates the diagonal net-degree matrix: `D^±(-Γ) = -D^±(Γ)`. -/
@[simp] theorem netDegMatrix_neg [AddGroupWithOne R] :
    (-Γ).netDegMatrix R = -Γ.netDegMatrix R := by
  ext u v; by_cases huv : u = v <;> simp [huv]

/-- The net Laplacian matrix `L^±(Γ) := D^±(Γ) - A(Γ)` of `Γ` over `R`. -/
noncomputable def netLapMatrix [AddGroupWithOne R] : Matrix V V R :=
  Γ.netDegMatrix R - Γ.netAdjMatrix R

theorem netLapMatrix_def [AddGroupWithOne R] :
    Γ.netLapMatrix R = Γ.netDegMatrix R - Γ.netAdjMatrix R := rfl

@[simp] theorem netLapMatrix_apply_self [AddGroupWithOne R] (v : V) :
    Γ.netLapMatrix R v v = (Γ.netDegree v : R) := by simp [netLapMatrix_def]

@[simp] theorem netLapMatrix_apply_of_ne [AddGroupWithOne R] {u v : V} (h : u ≠ v) :
    Γ.netLapMatrix R u v = -(Γ.adjSign u v : R) := by simp [netLapMatrix_def, h]

theorem netLapMatrix_apply_of_pos_adj [AddGroupWithOne R] {u v : V} (h : Γ.pos.Adj u v) :
    Γ.netLapMatrix R u v = -1 := by
  rw [netLapMatrix_apply_of_ne Γ R h.ne, Γ.adjSign_eq_one_iff.mpr h, Int.cast_one]

theorem netLapMatrix_apply_of_neg_adj [AddGroupWithOne R] {u v : V} (h : Γ.neg.Adj u v) :
    Γ.netLapMatrix R u v = 1 := by
  simp [netLapMatrix_apply_of_ne Γ R h.ne, Γ.adjSign_eq_neg_one_iff.mpr h]

theorem netLapMatrix_apply_of_not_adj [AddGroupWithOne R] {u v : V} (huv : u ≠ v)
    (h : ¬Γ.toSimpleGraph.Adj u v) : Γ.netLapMatrix R u v = 0 := by
  rw [netLapMatrix_apply_of_ne Γ R huv, Γ.adjSign_eq_zero_iff.mpr h, Int.cast_zero, neg_zero]

/-- Decomposition `L^±(Γ) = L(G⁺) - L(G⁻)` over any additive commutative group with `1`. -/
theorem netLapMatrix_eq_sub_lapMatrix [AddCommGroupWithOne R] [DecidableRel Γ.pos.Adj]
    [DecidableRel Γ.neg.Adj] : Γ.netLapMatrix R = Γ.pos.lapMatrix R - Γ.neg.lapMatrix R := by
  rw [netLapMatrix_def, netDegMatrix_eq_sub, netAdjMatrix_eq_sub, SimpleGraph.lapMatrix,
    SimpleGraph.lapMatrix]; abel

/-- Identification of the net Laplacian with `SimpleGraph.weightedLapMatrix` weighted by
`Γ.adjSign`. -/
theorem netLapMatrix_eq_weightedLapMatrix [AddCommGroupWithOne R] :
    Γ.netLapMatrix R =
      SimpleGraph.weightedLapMatrix Γ.toSimpleGraph (fun u v ↦ (Γ.adjSign u v : R)) := by
  classical
  ext u v; by_cases huv : u = v
  · subst huv
    rw [netLapMatrix_apply_self, SimpleGraph.weightedLapMatrix_apply_same, netDegree_eq_sum_adjSign,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : Γ.toSimpleGraph.Adj k u
    · simp only [hadj, ↓reduceIte]
    · simp only [hadj, ↓reduceIte, Γ.adjSign_eq_zero_iff.mpr hadj, Int.cast_zero]
  · rw [netLapMatrix_apply_of_ne Γ R huv, SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv]
    by_cases hadj : Γ.toSimpleGraph.Adj u v
    · simp only [hadj, ↓reduceIte]
    · simp only [hadj, ↓reduceIte, Γ.adjSign_eq_zero_iff.mpr hadj, Int.cast_zero, neg_zero]

/-- The net Laplacian matrix `Γ.netLapMatrix R` is symmetric. -/
theorem isSymm_netLapMatrix [AddGroupWithOne R] : (Γ.netLapMatrix R).IsSymm :=
  (Γ.isSymm_netDegMatrix R).sub (Γ.isSymm_netAdjMatrix R)

/-- The net Laplacian matrix `Γ.netLapMatrix R` is Hermitian over any non-associative star ring.
-/
theorem isHermitian_netLapMatrix [NonAssocRing R] [StarRing R] :
    (Γ.netLapMatrix R).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply]; by_cases huv : u = v
  · subst huv; simp [star_intCast]
  · rw [netLapMatrix_apply_of_ne Γ R huv, netLapMatrix_apply_of_ne Γ R (Ne.symm huv),
      Γ.adjSign_symm v u, star_neg, star_intCast]

/-- Every column of `Γ.netLapMatrix R` sums to `0`. -/
theorem sum_col_netLapMatrix_eq_zero [AddCommGroupWithOne R] (v : V) :
    ∑ u : V, Γ.netLapMatrix R u v = 0 := by
  rw [netLapMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.sum_col_weightedLapMatrix_eq_zero Γ.toSimpleGraph _ v

/-- Every row of `Γ.netLapMatrix R` sums to `0`. -/
theorem sum_row_netLapMatrix_eq_zero [AddCommGroupWithOne R] (u : V) :
    ∑ v : V, Γ.netLapMatrix R u v = 0 := by
  rw [netLapMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.sum_row_weightedLapMatrix_eq_zero Γ.toSimpleGraph
    (fun a b ↦ congrArg Int.cast (Γ.adjSign_symm a b)) u

/-- The all-ones vector lies in the kernel of `Γ.netLapMatrix R`. -/
theorem netLapMatrix_mulVec_one_eq_zero [NonAssocRing R] :
    Γ.netLapMatrix R *ᵥ (1 : V → R) = 0 := by
  ext u; simpa [Matrix.mulVec, dotProduct] using Γ.sum_row_netLapMatrix_eq_zero R u

/-- On a nonempty finite vertex type, `(Γ.netLapMatrix R).det = 0`. -/
@[simp] theorem det_netLapMatrix_eq_zero [Nonempty V] [CommRing R] :
    (Γ.netLapMatrix R).det = 0 := by
  rw [netLapMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.det_weightedLapMatrix_eq_zero Γ.toSimpleGraph _

/-- Sign reversal negates the net Laplacian matrix: `L^±(-Γ) = -L^±(Γ)`. -/
@[simp] theorem netLapMatrix_neg [AddCommGroupWithOne R] :
    (-Γ).netLapMatrix R = -Γ.netLapMatrix R := by
  ext u v; by_cases huv : u = v <;> simp [huv]

end Matrices

/-- The entries of `Γ.netLapMatrix R` are independent of the `[DecidableEq V]` instance. -/
theorem netLapMatrix_congr_decEq {V : Type*} (Γ : SignedSimpleGraph V) (R : Type*) [Fintype V]
    [AddGroupWithOne R] (d₁ d₂ : DecidableEq V) :
    @netLapMatrix V Γ R _ d₁ _ = @netLapMatrix V Γ R _ d₂ _ := by
  refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v
  · subst huv; rw [@netLapMatrix_apply_self V Γ R _ d₁ _, @netLapMatrix_apply_self V Γ R _ d₂ _]
  · rw [@netLapMatrix_apply_of_ne V Γ R _ d₁ _ u v huv,
      @netLapMatrix_apply_of_ne V Γ R _ d₂ _ u v huv]

namespace Iso

/-- Isomorphism conjugation for `netAdjMatrix`. -/
theorem reindex_netAdjMatrix {V₁ V₂ : Type*} {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (e : Γ₁ ≃ₛ Γ₂) (R : Type*) [AddGroupWithOne R] :
    (Γ₁.netAdjMatrix R).reindex e e = Γ₂.netAdjMatrix R := by
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, netAdjMatrix_apply]
  have hmap := e.adjSign_map (e.symm u) (e.symm v)
  rw [e.apply_symm_apply u, e.apply_symm_apply v] at hmap
  change (Γ₁.adjSign (e.symm u) (e.symm v) : R) = (Γ₂.adjSign u v : R); rw [hmap]

/-- Isomorphism conjugation for `netDegMatrix`. -/
theorem reindex_netDegMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂)
    (R : Type*) [AddGroupWithOne R] :
    (Γ₁.netDegMatrix R).reindex e e = Γ₂.netDegMatrix R := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change Γ₁.netDegMatrix R (e.symm u) (e.symm v) = Γ₂.netDegMatrix R u v
  by_cases huv : u = v
  · subst huv; rw [netDegMatrix_apply_eq, netDegMatrix_apply_eq]
    have hdeg := e.netDegree_map (e.symm u); rw [e.apply_symm_apply u] at hdeg
    exact congrArg Int.cast hdeg.symm
  · exact (netDegMatrix_apply_ne Γ₁ R (fun h ↦ huv (e.symm.injective h))).trans
      (netDegMatrix_apply_ne Γ₂ R huv).symm

/-- Isomorphism conjugation for `netLapMatrix`. -/
theorem reindex_netLapMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂)
    (R : Type*) [AddGroupWithOne R] :
    (Γ₁.netLapMatrix R).reindex e e = Γ₂.netLapMatrix R := by
  ext u v; simp only [netLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply]
  rw [← e.reindex_netDegMatrix R, ← e.reindex_netAdjMatrix R]; rfl

/-- Isomorphic finite signed graphs have equal net Laplacian characteristic polynomials. -/
theorem charpoly_netLapMatrix_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂)
    (R : Type*) [CommRing R] : (Γ₁.netLapMatrix R).charpoly = (Γ₂.netLapMatrix R).charpoly := by
  rw [← e.reindex_netLapMatrix R, Matrix.charpoly_reindex]

end Iso

/-! ### 2. Real Spectrum, Rank, Nullity, and Characteristic Polynomial -/

section SpectrumRankNullity

private lemma congr_decEq {V α : Type*} (f : DecidableEq V → α) (d₁ d₂ : DecidableEq V) :
    f d₁ = f d₂ := by cases Subsingleton.elim d₁ d₂; rfl

variable {V : Type*} [Fintype V]

/-- The real net Laplacian eigenvalues of `Γ`, sorted in non-increasing order. -/
noncomputable def netLapEigenvalues (Γ : SignedSimpleGraph V) : Fin (Fintype.card V) → ℝ := by
  classical exact (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀

theorem netLapEigenvalues_def (Γ : SignedSimpleGraph V) :
    Γ.netLapEigenvalues = by classical exact (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀ := rfl

theorem netLapEigenvalues_eq [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.netLapEigenvalues = (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀ := by
  dsimp only [netLapEigenvalues]
  exact congr_decEq (fun (d : DecidableEq V) ↦ let _ := d;
    (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀) _ _

/-- The net Laplacian eigenvalues `Γ.netLapEigenvalues` are antitone (non-increasing). -/
theorem netLapEigenvalues_antitone (Γ : SignedSimpleGraph V) : Antitone Γ.netLapEigenvalues := by
  classical rw [netLapEigenvalues_eq]; exact (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀_antitone

/-- Negating `Γ` negates and reverses its sorted net Laplacian eigenvalues. -/
@[simp] theorem netLapEigenvalues_neg (Γ : SignedSimpleGraph V) (i : Fin (Fintype.card V)) :
    (-Γ).netLapEigenvalues i = -Γ.netLapEigenvalues (Fin.rev i) := by
  classical
  rw [netLapEigenvalues_eq, netLapEigenvalues_eq]
  have hneg := (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀_neg i
  have hmat : (-Γ).netLapMatrix ℝ = -Γ.netLapMatrix ℝ := netLapMatrix_neg Γ ℝ
  have heig : ((-Γ).isHermitian_netLapMatrix ℝ).eigenvalues₀ i =
      (Γ.isHermitian_netLapMatrix ℝ).neg.eigenvalues₀ i := by congr 1
  exact heig.trans hneg

/-- Isomorphic finite signed graphs have equal sorted net Laplacian eigenvalues up to
`finCongr`. -/
theorem Iso.netLapEigenvalues_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂) :
    Γ₁.netLapEigenvalues = Γ₂.netLapEigenvalues ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  classical
  have hlist : List.ofFn Γ₁.netLapEigenvalues = List.ofFn Γ₂.netLapEigenvalues := by
    rw [SignedSimpleGraph.netLapEigenvalues_eq Γ₁, SignedSimpleGraph.netLapEigenvalues_eq Γ₂,
      ← (Γ₁.isHermitian_netLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (Γ₂.isHermitian_netLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_netLapMatrix_eq ℝ]
  funext i; have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hi₂ : i.val < Fintype.card V₂ := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hi₂, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg Γ₂.netLapEigenvalues (Fin.ext rfl))

/-- The net Laplacian rank `r(Γ) := rank_ℝ(L^±(Γ))` of a finite signed graph `Γ`. -/
noncomputable def netLapRank (Γ : SignedSimpleGraph V) : ℕ := by
  classical exact (Γ.netLapMatrix ℝ).rank

theorem netLapRank_def (Γ : SignedSimpleGraph V) :
    Γ.netLapRank = by classical exact (Γ.netLapMatrix ℝ).rank := rfl

theorem netLapRank_eq_rank [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.netLapRank = (Γ.netLapMatrix ℝ).rank := by
  dsimp only [netLapRank]
  exact congr_decEq (fun (d : DecidableEq V) ↦ let _ := d; (Γ.netLapMatrix ℝ).rank) _ _

/-- The net Laplacian nullity `η(Γ) := dim_ℝ ker(L^±(Γ))` of a finite signed graph `Γ`. -/
noncomputable def netLapNullity (Γ : SignedSimpleGraph V) : ℕ := by
  classical exact Module.finrank ℝ (LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin)

theorem netLapNullity_def (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = by
      classical exact Module.finrank ℝ (LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin) := rfl

theorem netLapNullity_eq_finrank_ker [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = Module.finrank ℝ (LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin) := by
  dsimp only [netLapNullity]
  exact congr_decEq (fun (d : DecidableEq V) ↦
    let _ := d; Module.finrank ℝ (LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin)) _ _

/-- Rank-nullity theorem for the net Laplacian: `r(Γ) + η(Γ) = |V|`. -/
theorem netLapRank_add_netLapNullity (Γ : SignedSimpleGraph V) :
    Γ.netLapRank + Γ.netLapNullity = Fintype.card V := by
  classical
  rw [netLapRank_eq_rank, netLapNullity_eq_finrank_ker, ← Matrix.finrank_range_mulVecLin]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Γ.netLapMatrix ℝ).mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card] at hrn

/-- `Γ.netLapRank` equals the number of nonzero sorted net Laplacian eigenvalues. -/
theorem netLapRank_eq_card_non_zero_eigenvalues₀ (Γ : SignedSimpleGraph V) :
    Γ.netLapRank = Fintype.card {i : Fin (Fintype.card V) // Γ.netLapEigenvalues i ≠ 0} := by
  classical
  rw [netLapRank_eq_rank, (Γ.isHermitian_netLapMatrix ℝ).rank_eq_card_non_zero_eigenvalues₀]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by rw [netLapEigenvalues_eq])

/-- `Γ.netLapNullity` equals the multiplicity of `0` among the sorted net Laplacian eigenvalues.
-/
theorem netLapNullity_eq_card_eigenvalues₀_eq_zero (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = Fintype.card {i : Fin (Fintype.card V) // Γ.netLapEigenvalues i = 0} := by
  classical
  have hsum_card : Fintype.card {i : Fin (Fintype.card V) // Γ.netLapEigenvalues i ≠ 0} +
      Fintype.card {i : Fin (Fintype.card V) // Γ.netLapEigenvalues i = 0} = Fintype.card V := by
    simp_rw [Fintype.card_subtype]
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i : Fin (Fintype.card V) ↦ Γ.netLapEigenvalues i ≠ 0)
  have hrn := Γ.netLapRank_add_netLapNullity
  rw [Γ.netLapRank_eq_card_non_zero_eigenvalues₀] at hrn; omega

/-- `Γ.netLapNullity` equals the algebraic multiplicity of `0` as a root of
`(Γ.netLapMatrix ℝ).charpoly`. -/
theorem netLapNullity_eq_rootMultiplicity_charpoly [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = (Γ.netLapMatrix ℝ).charpoly.rootMultiplicity 0 := by
  classical
  rw [netLapNullity_eq_card_eigenvalues₀_eq_zero, ← Polynomial.count_roots,
    (Γ.isHermitian_netLapMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Fintype.card_subtype]
  have hmap : Multiset.map (RCLike.ofReal ∘ (Γ.isHermitian_netLapMatrix ℝ).eigenvalues₀)
      Finset.univ.val = Multiset.map Γ.netLapEigenvalues Finset.univ.val :=
    Multiset.map_congr rfl fun i _ ↦ by simp [netLapEigenvalues_eq]
  rw [hmap, Multiset.count_map]
  change (Finset.univ.filter fun i ↦ Γ.netLapEigenvalues i = 0).card =
    Multiset.card (Finset.univ.filter fun a ↦ 0 = Γ.netLapEigenvalues a).val
  rw [Finset.card_mk]; exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm)

/-- On a nonempty finite vertex type, `1 ≤ Γ.netLapNullity`. -/
theorem one_le_netLapNullity [Nonempty V] (Γ : SignedSimpleGraph V) : 1 ≤ Γ.netLapNullity := by
  classical
  rw [netLapNullity_eq_finrank_ker]
  have hne : LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin ≠ ⊥ := fun hbot ↦ by
    have hmem : (1 : V → ℝ) ∈ LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin :=
      LinearMap.mem_ker.mpr (Γ.netLapMatrix_mulVec_one_eq_zero ℝ)
    rw [hbot, Submodule.mem_bot] at hmem
    obtain ⟨v₀⟩ := ‹Nonempty V›; simpa using congrFun hmem v₀
  exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)

/-- On a nonempty finite vertex type, `Γ.netLapRank ≤ Fintype.card V - 1`. -/
theorem netLapRank_le_card_sub_one [Nonempty V] (Γ : SignedSimpleGraph V) :
    Γ.netLapRank ≤ Fintype.card V - 1 := by
  have hrn := Γ.netLapRank_add_netLapNullity; have h1 := Γ.one_le_netLapNullity; omega

/-- Sign reversal preserves net Laplacian rank: `r(-Γ) = r(Γ)`. -/
@[simp] theorem netLapRank_neg (Γ : SignedSimpleGraph V) : (-Γ).netLapRank = Γ.netLapRank := by
  classical rw [netLapRank_eq_rank, netLapRank_eq_rank, netLapMatrix_neg, Matrix.rank_neg]

/-- Sign reversal preserves net Laplacian nullity: `η(-Γ) = η(Γ)`. -/
@[simp] theorem netLapNullity_neg (Γ : SignedSimpleGraph V) :
    (-Γ).netLapNullity = Γ.netLapNullity := by
  have h1 := (-Γ).netLapRank_add_netLapNullity; have h2 := Γ.netLapRank_add_netLapNullity
  rw [netLapRank_neg] at h1; omega

/-- Isomorphic finite signed graphs have equal net Laplacian rank. -/
theorem Iso.netLapRank_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂) :
    Γ₁.netLapRank = Γ₂.netLapRank := by
  classical
  rw [netLapRank_eq_rank, netLapRank_eq_rank, ← e.reindex_netLapMatrix ℝ, Matrix.rank_reindex]

/-- Isomorphic finite signed graphs have equal net Laplacian nullity. -/
theorem Iso.netLapNullity_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (e : Γ₁ ≃ₛ Γ₂) :
    Γ₁.netLapNullity = Γ₂.netLapNullity := by
  have h1 := Γ₁.netLapRank_add_netLapNullity; have h2 := Γ₂.netLapRank_add_netLapNullity
  rw [e.netLapRank_eq, Fintype.card_congr e.toEquiv] at h1; omega

end SpectrumRankNullity

section Charpoly

private lemma sym2Weight_adjSign {V R : Type*} [AddGroupWithOne R] (Γ : SignedSimpleGraph V)
    (e : Sym2 V) :
    SimpleGraph.sym2Weight (fun u v ↦ (Γ.adjSign u v : R)) e = (Γ.edgeSign e : R) := by
  induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.sym2Weight_mk_of_symm (fun a b ↦ congrArg Int.cast (Γ.adjSign_symm a b)),
      Γ.adjSign_def]

private lemma prod_sym2Weight_adjSign {V R : Type*} [CommRing R] (Γ : SignedSimpleGraph V)
    (E : Finset (Sym2 V)) :
    ∏ e ∈ E, SimpleGraph.sym2Weight (fun u v ↦ (Γ.adjSign u v : R)) e =
      (Γ.edgeSetSign E : R) := by
  simp_rw [sym2Weight_adjSign, ← Int.cast_prod, edgeSetSign_def]

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- **All-Minors / Spanning-Forest Expansion of `(Γ.netLapMatrix R).charpoly`**. -/
theorem charpoly_netLapMatrix_eq (Γ : SignedSimpleGraph V) :
    (Γ.netLapMatrix R).charpoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        ((-1 : R[X]) ^ (Fintype.card V - k) *
          Polynomial.C (∑ F : Γ.toSimpleGraph.SpanningForest k,
            (F.componentSizeProd : R) *
              (Γ.edgeSetSign F.toSimpleGraph.edgeFinsetClassical : R))) *
          Polynomial.X ^ k := by
  rw [netLapMatrix_eq_weightedLapMatrix,
    SimpleGraph.charpoly_weightedLapMatrix_eq Γ.toSimpleGraph
      (fun u v ↦ congrArg Int.cast (Γ.adjSign_symm u v))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
  refine congrArg Polynomial.C (Finset.sum_congr rfl fun F _ ↦ ?_); rw [prod_sym2Weight_adjSign]

/-- The `k`-th coefficient of `(Γ.netLapMatrix R).charpoly`. -/
theorem coeff_charpoly_netLapMatrix (Γ : SignedSimpleGraph V) (k : ℕ) :
    (Γ.netLapMatrix R).charpoly.coeff k =
      (-1 : R) ^ (Fintype.card V - k) *
        ∑ F : Γ.toSimpleGraph.SpanningForest k,
          (F.componentSizeProd : R) *
            (Γ.edgeSetSign F.toSimpleGraph.edgeFinsetClassical : R) := by
  rw [netLapMatrix_eq_weightedLapMatrix,
    SimpleGraph.coeff_charpoly_weightedLapMatrix Γ.toSimpleGraph
      (fun u v ↦ congrArg Int.cast (Γ.adjSign_symm u v)) k]
  congr 1; exact Finset.sum_congr rfl fun F _ ↦ by rw [prod_sym2Weight_adjSign]

/-- On a nonempty finite vertex type, the constant term of `(Γ.netLapMatrix R).charpoly` is `0`.
-/
theorem coeff_zero_charpoly_netLapMatrix [Nonempty V] (Γ : SignedSimpleGraph V) :
    (Γ.netLapMatrix R).charpoly.coeff 0 = 0 := by
  rw [netLapMatrix_eq_weightedLapMatrix]
  exact SimpleGraph.coeff_zero_charpoly_weightedLapMatrix Γ.toSimpleGraph
    (fun u v ↦ congrArg Int.cast (Γ.adjSign_symm u v))

/-- On a nonempty finite vertex type, the linear coefficient (`coeff 1`) of
`(Γ.netLapMatrix R).charpoly`. -/
theorem coeff_one_charpoly_netLapMatrix [Nonempty V] (Γ : SignedSimpleGraph V) :
    (Γ.netLapMatrix R).charpoly.coeff 1 =
      (-1 : R) ^ (Fintype.card V - 1) * (Fintype.card V : R) *
        ∑ T : Γ.toSimpleGraph.SpanningTree,
          (Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical : R) := by
  rw [netLapMatrix_eq_weightedLapMatrix, SimpleGraph.coeff_one_charpoly_weightedLapMatrix
    Γ.toSimpleGraph (fun u v ↦ congrArg Int.cast (Γ.adjSign_symm u v))]
  congr 1; exact Finset.sum_congr rfl fun T _ ↦ prod_sym2Weight_adjSign Γ _

end Charpoly

section NullityOneCriteria

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Linear-coefficient criterion for nullity `1`**. -/
theorem netLapNullity_eq_one_iff_coeff_one_ne_zero [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = 1 ↔ (Γ.netLapMatrix ℝ).charpoly.coeff 1 ≠ 0 := by
  let p : ℝ[X] := (Γ.netLapMatrix ℝ).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h0 : p.coeff 0 = 0 := coeff_zero_charpoly_netLapMatrix Γ
  have hroot0 : p.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]; exact h0
  have hpos : 0 < p.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hp).mpr hroot0
  have hmult1 : 1 < p.rootMultiplicity 0 ↔ p.coeff 1 = 0 := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hp, Polynomial.IsRoot.def,
      Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [h0]
  rw [netLapNullity_eq_rootMultiplicity_charpoly]
  change p.rootMultiplicity 0 = 1 ↔ p.coeff 1 ≠ 0
  rw [ne_eq, ← hmult1]; omega

/-- **Signed spanning-tree criterion (`ℝ` form) for nullity `1`**. -/
theorem netLapNullity_eq_one_iff_sum_spanningTree_real_ne_zero (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = 1 ↔
      (∑ T : Γ.toSimpleGraph.SpanningTree,
        (Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical : ℝ)) ≠ 0 := by
  classical rw [netLapNullity_eq_one_iff_coeff_one_ne_zero, coeff_one_charpoly_netLapMatrix]
  have hsign : (-1 : ℝ) ^ (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hsign, hcard]

/-- **Signed spanning-tree criterion (`ℤ` form) for nullity `1`**. -/
theorem netLapNullity_eq_one_iff_sum_spanningTree_ne_zero (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = 1 ↔
      ∑ T : Γ.toSimpleGraph.SpanningTree,
        Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical ≠ 0 := by
  rw [netLapNullity_eq_one_iff_sum_spanningTree_real_ne_zero,
    show (∑ T : Γ.toSimpleGraph.SpanningTree,
      (Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical : ℝ)) =
      ((∑ T : Γ.toSimpleGraph.SpanningTree,
        Γ.edgeSetSign T.toSimpleGraph.edgeFinsetClassical : ℤ) : ℝ) by rw [Int.cast_sum],
    Int.cast_ne_zero]

end NullityOneCriteria

/-! ### 3. Partition, Component, Edgeless, and Coalescence Decompositions -/

section Decompositions

private lemma netLapMatrix_induce_mulVec_of_closed {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    {S : Set V} [Fintype S] [DecidableEq V] [DecidableEq S]
    (hclosed : ∀ x ∈ S, ∀ y, Γ.toSimpleGraph.Adj x y → y ∈ S) (f : V → ℝ) (x : S) :
    ((Γ.induce S).netLapMatrix ℝ *ᵥ (fun y : S ↦ f y.val)) x = (Γ.netLapMatrix ℝ *ᵥ f) x.val := by
  classical
  have hfilt : (Finset.univ.filter fun u : V ↦ u ∈ S) =
      Finset.univ.image (Subtype.val : S → V) := by ext u; simp
  have hentry : ∀ y : S, (Γ.induce S).netLapMatrix ℝ x y = Γ.netLapMatrix ℝ x.val y.val :=
      fun y ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [netLapMatrix_apply_self, netLapMatrix_apply_self, netDegree_eq_sum_adjSign,
        netDegree_eq_sum_adjSign, Int.cast_sum, Int.cast_sum]
      simp_rw [adjSign_def, edgeSign_induce, Sym2.map_mk]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V ↦ u ∈ S)]
      have hzero : ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ∉ S),
          (Γ.edgeSign s(u, x.val) : ℝ) = 0 := Finset.sum_eq_zero fun u hu ↦ by
        have huS : u ∉ S := (Finset.mem_filter.mp hu).2
        have hnot : ¬Γ.toSimpleGraph.Adj u x.val := fun h ↦ huS (hclosed x.val x.property u h.symm)
        have hmem : s(u, x.val) ∉ Γ.toSimpleGraph.edgeSet := by simpa using hnot
        simp [Γ.edgeSign_eq_zero_iff.mpr hmem]
      rw [hzero, add_zero, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    · rw [netLapMatrix_apply_of_ne (Γ.induce S) ℝ hxy,
        netLapMatrix_apply_of_ne Γ ℝ (fun h ↦ hxy (Subtype.ext h)), adjSign_def, adjSign_def,
        edgeSign_induce, Sym2.map_mk]
  simp only [Matrix.mulVec, dotProduct]; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V ↦ u ∈ S)]
  have hzero : ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ∉ S), Γ.netLapMatrix ℝ x.val u * f u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have huS : u ∉ S := (Finset.mem_filter.mp hu).2
      have hne : x.val ≠ u := fun h ↦ huS (h ▸ x.property)
      rw [netLapMatrix_apply_of_not_adj Γ ℝ hne (fun hadj ↦ huS (hclosed x.val x.property u hadj)),
        zero_mul]
  rw [hzero, add_zero, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hentry y]

private noncomputable def partitionKerEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, ¬Γ.toSimpleGraph.Adj x y) :
    LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker ((Γ.induce V₁).netLapMatrix ℝ).mulVecLin ×
        LinearMap.ker ((Γ.induce V₂).netLapMatrix ℝ).mulVecLin :=
  have hc₁ : ∀ x ∈ V₁, ∀ y, Γ.toSimpleGraph.Adj x y → y ∈ V₁ := fun x hx y hadj ↦
    ((Set.mem_union y V₁ V₂).mp (huniv ▸ Set.mem_univ y)).resolve_right fun hy₂ ↦
      hno x hx y hy₂ hadj
  have hc₂ : ∀ x ∈ V₂, ∀ y, Γ.toSimpleGraph.Adj x y → y ∈ V₂ := fun x hx y hadj ↦
    ((Set.mem_union y V₁ V₂).mp (huniv ▸ Set.mem_univ y)).resolve_left fun hy₁ ↦
      hno y hy₁ x hx hadj.symm
  let merge : LinearMap.ker ((Γ.induce V₁).netLapMatrix ℝ).mulVecLin ×
      LinearMap.ker ((Γ.induce V₂).netLapMatrix ℝ).mulVecLin → V → ℝ := fun p v ↦ by
    classical exact if hv₁ : v ∈ V₁ then p.1.val ⟨v, hv₁⟩
      else p.2.val ⟨v, ((Set.mem_union v V₁ V₂).mp (huniv ▸ Set.mem_univ v)).resolve_left hv₁⟩
  { toFun := fun f ↦
      (⟨fun x ↦ f.val x.val, LinearMap.mem_ker.mpr (funext fun x ↦ by
        rw [Matrix.mulVecLin_apply, netLapMatrix_induce_mulVec_of_closed Γ hc₁ f.val x,
          show (Γ.netLapMatrix ℝ *ᵥ f.val) = 0 from LinearMap.mem_ker.mp f.property]; rfl)⟩,
       ⟨fun y ↦ f.val y.val, LinearMap.mem_ker.mpr (funext fun y ↦ by
        rw [Matrix.mulVecLin_apply, netLapMatrix_induce_mulVec_of_closed Γ hc₂ f.val y,
          show (Γ.netLapMatrix ℝ *ᵥ f.val) = 0 from LinearMap.mem_ker.mp f.property]; rfl)⟩)
    invFun := fun p ↦ ⟨merge p, LinearMap.mem_ker.mpr (funext fun v ↦ by
      classical rw [Matrix.mulVecLin_apply, Pi.zero_apply]
      rcases (Set.mem_union v V₁ V₂).mp (huniv ▸ Set.mem_univ v) with hv₁ | hv₂
      · rw [← netLapMatrix_induce_mulVec_of_closed Γ hc₁ (merge p) ⟨v, hv₁⟩,
          show (fun y : V₁ ↦ merge p y.val) =
              p.1.val from funext fun y ↦ by simp [merge, y.property]]
        exact congrFun (LinearMap.mem_ker.mp p.1.property) ⟨v, hv₁⟩
      · rw [← netLapMatrix_induce_mulVec_of_closed Γ hc₂ (merge p) ⟨v, hv₂⟩,
          show (fun y : V₂ ↦ merge p y.val) = p.2.val from
            funext fun y ↦ by simp [merge, Set.disjoint_right.mp hdisj y.property]]
        exact congrFun (LinearMap.mem_ker.mp p.2.property) ⟨v, hv₂⟩)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun f ↦ Subtype.ext (funext fun v ↦ by
      classical dsimp [merge]; by_cases hv₁ : v ∈ V₁ <;> simp [hv₁])
    right_inv := fun p ↦ Prod.ext
      (Subtype.ext (funext fun x ↦ by classical dsimp [merge]; simp [x.property]))
      (Subtype.ext (funext fun y ↦ by
        classical dsimp [merge]; simp [Set.disjoint_right.mp hdisj y.property])) }

/-- **Partition additivity of net Laplacian nullity**: if `V₁, V₂` partition `V` with no edges of
`Γ.toSimpleGraph` joining `V₁` and `V₂`, then `η(Γ) = η(Γ[V₁]) + η(Γ[V₂])`. -/
theorem netLapNullity_eq_sum_of_partition {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂] (hdisj : Disjoint V₁ V₂)
    (huniv : V₁ ∪ V₂ = Set.univ) (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, ¬Γ.toSimpleGraph.Adj x y) :
    Γ.netLapNullity = (Γ.induce V₁).netLapNullity + (Γ.induce V₂).netLapNullity := by
  classical
  rw [netLapNullity_eq_finrank_ker, netLapNullity_eq_finrank_ker, netLapNullity_eq_finrank_ker,
    ← Module.finrank_prod]
  exact (partitionKerEquiv Γ hdisj huniv hno).finrank_eq

private lemma comp_val_eq {V : Type*} {Γ : SignedSimpleGraph V}
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, Fintype c.supp]
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, DecidableEq c.supp]
    {c₁ c₂ : Γ.toSimpleGraph.ConnectedComponent} (hc : c₁ = c₂)
    (g : (c : Γ.toSimpleGraph.ConnectedComponent) →
      LinearMap.ker ((Γ.induce c.supp).netLapMatrix ℝ).mulVecLin)
    {z : V} (hz₁ : z ∈ c₁.supp) (hz₂ : z ∈ c₂.supp) :
    (g c₁).val ⟨z, hz₁⟩ = (g c₂).val ⟨z, hz₂⟩ := by subst hc; rfl

private noncomputable def componentKerEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) [∀ c : Γ.toSimpleGraph.ConnectedComponent, Fintype c.supp]
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, DecidableEq c.supp] :
    LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin ≃ₗ[ℝ]
      Π c : Γ.toSimpleGraph.ConnectedComponent,
        LinearMap.ker ((Γ.induce c.supp).netLapMatrix ℝ).mulVecLin :=
  have hclosed : ∀ c : Γ.toSimpleGraph.ConnectedComponent,
      ∀ x ∈ c.supp, ∀ y, Γ.toSimpleGraph.Adj x y → y ∈ c.supp := fun c x hx y hadj ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hx
  { toFun := fun f c ↦
      ⟨fun x ↦ f.val x.val, LinearMap.mem_ker.mpr (funext fun x ↦ by
        rw [Matrix.mulVecLin_apply, netLapMatrix_induce_mulVec_of_closed Γ (hclosed c) f.val x,
          show (Γ.netLapMatrix ℝ *ᵥ f.val) = 0 from LinearMap.mem_ker.mp f.property]; rfl)⟩
    invFun := fun g ↦
      ⟨fun v ↦ (g (Γ.toSimpleGraph.connectedComponentMk v)).val
        ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩,
       LinearMap.mem_ker.mpr (funext fun v ↦ by
        rw [Matrix.mulVecLin_apply, Pi.zero_apply]
        let c := Γ.toSimpleGraph.connectedComponentMk v
        have hvc : v ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr rfl
        have harg : (fun y : c.supp ↦
          (g (Γ.toSimpleGraph.connectedComponentMk y.val)).val
            ⟨y.val, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩) = (g c).val :=
          funext fun y ↦ comp_val_eq
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c y.val).mp y.property) g _ _
        rw [← netLapMatrix_induce_mulVec_of_closed Γ (hclosed c) _ ⟨v, hvc⟩, harg]
        exact congrFun (LinearMap.mem_ker.mp (g c).property) ⟨v, hvc⟩)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun g ↦ funext fun c ↦ Subtype.ext (funext fun x ↦
      comp_val_eq ((SimpleGraph.ConnectedComponent.mem_supp_iff c x.val).mp x.property) g _ _) }

/-- **Component additivity of net Laplacian nullity**. -/
theorem netLapNullity_eq_sum_connectedComponent {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [Fintype Γ.toSimpleGraph.ConnectedComponent]
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, Fintype c.supp] :
    Γ.netLapNullity =
      ∑ c : Γ.toSimpleGraph.ConnectedComponent, (Γ.induce c.supp).netLapNullity := by
  classical
  rw [netLapNullity_eq_finrank_ker, (componentKerEquiv Γ).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ (netLapNullity_eq_finrank_ker (Γ.induce c.supp)).symm

private def vertexEquivSigmaSupp {V : Type*} (G : SimpleGraph V) :
    V ≃ Σ c : G.ConnectedComponent, c.supp where
  toFun v :=
    ⟨G.connectedComponentMk v, ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨c, ⟨v, hv⟩⟩
    have hc : G.connectedComponentMk v = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
    subst hc; rfl

/-- **Component additivity of net Laplacian rank**. -/
theorem netLapRank_eq_sum_connectedComponent {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [Fintype Γ.toSimpleGraph.ConnectedComponent]
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, Fintype c.supp] :
    Γ.netLapRank =
      ∑ c : Γ.toSimpleGraph.ConnectedComponent, (Γ.induce c.supp).netLapRank := by
  have hcard : Fintype.card V = ∑ c : Γ.toSimpleGraph.ConnectedComponent, Fintype.card c.supp := by
    rw [Fintype.card_congr (vertexEquivSigmaSupp Γ.toSimpleGraph), Fintype.card_sigma]
  have hsum : (∑ c : Γ.toSimpleGraph.ConnectedComponent, (Γ.induce c.supp).netLapRank) +
      (∑ c : Γ.toSimpleGraph.ConnectedComponent, (Γ.induce c.supp).netLapNullity) =
      Fintype.card V := by
    rw [← Finset.sum_add_distrib, hcard]
    exact Finset.sum_congr rfl fun c _ ↦ (Γ.induce c.supp).netLapRank_add_netLapNullity
  have hrn := Γ.netLapRank_add_netLapNullity
  rw [netLapNullity_eq_sum_connectedComponent] at hrn; omega

/-- **Edgeless criterion for net Laplacian rank**: `Γ.netLapRank = 0 ↔ Γ.toSimpleGraph = ⊥`. -/
theorem netLapRank_eq_zero_iff_toSimpleGraph_eq_bot {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) :
    Γ.netLapRank = 0 ↔ Γ.toSimpleGraph = ⊥ := by
  classical
  rw [netLapRank_eq_rank, Matrix.rank_eq_zero_iff]
  constructor
  · intro hmat
    ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro huv
    have hzero := congrFun (congrFun hmat u) v
    rw [Matrix.zero_apply, netLapMatrix_apply_of_ne Γ ℝ huv.ne, neg_eq_zero,
      Int.cast_eq_zero] at hzero
    exact Γ.adjSign_ne_zero_iff.mpr huv hzero
  · intro hbot
    ext u v; by_cases huv : u = v
    · subst huv
      rw [Matrix.zero_apply, netLapMatrix_apply_self, netDegree_eq_sum_adjSign, Int.cast_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hnot : ¬Γ.toSimpleGraph.Adj k u := by simp [hbot]
        simp [Γ.adjSign_eq_zero_iff.mpr hnot]
    · exact (netLapMatrix_apply_of_not_adj Γ ℝ huv (by simp [hbot])).trans rfl

/-- **Edgeless criterion for net Laplacian nullity**: `Γ.netLapNullity = |V| ↔ Γ.toSimpleGraph = ⊥`.
-/
theorem netLapNullity_eq_card_iff_toSimpleGraph_eq_bot {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) : Γ.netLapNullity = Fintype.card V ↔ Γ.toSimpleGraph = ⊥ := by
  have hrn := Γ.netLapRank_add_netLapNullity
  rw [← netLapRank_eq_zero_iff_toSimpleGraph_eq_bot]; omega

/-- If `Γ.toSimpleGraph` is connected and `2 ≤ |V|`, then `Γ.netLapNullity ≤ |V| - 1`. -/
theorem netLapNullity_le_card_sub_one_of_connected {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    (hconn : Γ.toSimpleGraph.Connected) (hcard : 2 ≤ Fintype.card V) :
    Γ.netLapNullity ≤ Fintype.card V - 1 := by
  have hrn := Γ.netLapRank_add_netLapNullity; by_contra hlt
  have hbot := (netLapNullity_eq_card_iff_toSimpleGraph_eq_bot Γ).mp (by omega)
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn u v; let x := w.snd
  have hadj : Γ.toSimpleGraph.Adj u x := w.adj_snd (w.not_nil_of_ne huv)
  rw [hbot] at hadj; exact hadj

private def kerZero {V : Type*} [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V) (w : V) :
    Submodule ℝ (V → ℝ) where
  carrier := {f : V → ℝ | Γ.netLapMatrix ℝ *ᵥ f = 0 ∧ f w = 0}
  zero_mem' := ⟨Matrix.mulVec_zero _, rfl⟩
  add_mem' ha hb := ⟨by rw [Matrix.mulVec_add, ha.1, hb.1, add_zero], by simp [ha.2, hb.2]⟩
  smul_mem' c _ hx := ⟨by rw [Matrix.mulVec_smul, hx.1, smul_zero], by simp [hx.2]⟩

private noncomputable def kerEquivProdKerZero {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (w : V) :
    LinearMap.ker (Γ.netLapMatrix ℝ).mulVecLin ≃ₗ[ℝ] ℝ × kerZero Γ w where
  toFun f := (f.val w, ⟨f.val - f.val w • (1 : V → ℝ), by
    refine ⟨?_, by simp⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Γ.netLapMatrix_mulVec_one_eq_zero ℝ, smul_zero,
      sub_zero]
    exact LinearMap.mem_ker.mp f.property⟩)
  invFun p := ⟨p.1 • (1 : V → ℝ) + p.2.val, LinearMap.mem_ker.mpr (by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Γ.netLapMatrix_mulVec_one_eq_zero ℝ, smul_zero, zero_add, p.2.property.1])⟩
  map_add' _ _ := Prod.ext (by simp) (Subtype.ext (by ext v; simp; ring))
  map_smul' _ _ := Prod.ext (by simp) (Subtype.ext (by ext v; simp; ring))
  left_inv f := Subtype.ext (by ext v; simp)
  right_inv p := by
    rcases p with ⟨c, ⟨g, hg1, hg2⟩⟩
    exact Prod.ext (by simp [hg2]) (Subtype.ext (by ext v; simp [hg2]))

private lemma sum_option_subtype_real {α : Type*} [Fintype α] (w : α) (f : α → ℝ)
    [Fintype {a : α // a ≠ w}] : f w + ∑ a : {a : α // a ≠ w}, f a.val = ∑ a : α, f a := by
  classical
  let e : Option {a : α // a ≠ w} ≃ α :=
    { toFun := fun o ↦ match o with | none => w | some a => a.val
      invFun := fun a ↦ if ha : a = w then none else some ⟨a, ha⟩
      left_inv := fun o ↦ by rcases o with _ | a <;> [simp; simp [a.property]]
      right_inv := fun a ↦ by by_cases ha : a = w <;> simp [ha] }
  rw [← Fintype.sum_equiv e (fun o ↦ f (e o)) f (fun _ ↦ rfl), Fintype.sum_option]; rfl

private lemma sum_coalesceVertex_real {V₁ V₂ : Type*} {u : V₁} {v : V₂}
    [inst : Fintype (CoalesceVertex u v)] [Fintype {a : V₁ // a ≠ u}]
    [Fintype {b : V₂ // b ≠ v}] (f : CoalesceVertex u v → ℝ) :
    ∑ z : CoalesceVertex u v, f z = f none + (∑ a : {a : V₁ // a ≠ u}, f (some (.inl a))) +
      (∑ b : {b : V₂ // b ≠ v}, f (some (.inr b))) := by
  have huniv : @Finset.univ (CoalesceVertex u v) inst =
      Finset.insertNone (@Finset.univ ({a : V₁ // a ≠ u} ⊕ {b : V₂ // b ≠ v}) inferInstance) :=
    Finset.ext fun z ↦ by rcases z with _ | c <;> simp
  rw [huniv, Finset.sum_insertNone, Fintype.sum_sum_type, add_assoc]

private lemma coalesce_netLapMatrix_inl {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)]
    (x : {x : V₁ // x ≠ u}) (a : V₁) :
    (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ (some (.inl x)) (coalesceInl u v a) =
      Γ₁.netLapMatrix ℝ x.val a := by
  rw [← coalesceInl_of_ne v x.property]; by_cases hxa : x.val = a
  · rw [hxa, netLapMatrix_apply_self, netLapMatrix_apply_self,
      coalesceInl_of_ne v (hxa ▸ x.property), coalesce_netDegree_some_inl]
  · rw [netLapMatrix_apply_of_ne _ ℝ (fun h ↦ hxa (coalesceInl_injective u v h)),
      netLapMatrix_apply_of_ne Γ₁ ℝ hxa, coalesce_adjSign_inl]

private lemma coalesce_netLapMatrix_inr {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)]
    (y : {y : V₂ // y ≠ v}) (b : V₂) :
    (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ (some (.inr y)) (coalesceInr u v b) =
      Γ₂.netLapMatrix ℝ y.val b := by
  rw [← coalesceInr_of_ne u y.property]; by_cases hyb : y.val = b
  · rw [hyb, netLapMatrix_apply_self, netLapMatrix_apply_self,
      coalesceInr_of_ne u (hyb ▸ y.property), coalesce_netDegree_some_inr]
  · rw [netLapMatrix_apply_of_ne _ ℝ (fun h ↦ hyb (coalesceInr_injective u v h)),
      netLapMatrix_apply_of_ne Γ₂ ℝ hyb, coalesce_adjSign_inr]

private lemma coalesce_netLapMatrix_mulVec_inl {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)]
    {f : CoalesceVertex u v → ℝ} (hf0 : f none = 0) (x : {x : V₁ // x ≠ u}) :
    ((Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ *ᵥ f) (some (.inl x)) =
      (Γ₁.netLapMatrix ℝ *ᵥ (fun a ↦ f (coalesceInl u v a))) x.val := by
  classical
  have _ : Finite {b : V₂ // b ≠ v} := Finite.of_injective
    (fun b : {b : V₂ // b ≠ v} ↦ (some (.inr b) : CoalesceVertex u v))
    (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h))
  let _ := Fintype.ofFinite {a : V₁ // a ≠ u}; let _ := Fintype.ofFinite {b : V₂ // b ≠ v}
  rw [Matrix.mulVec, dotProduct, sum_coalesceVertex_real, hf0, mul_zero, zero_add]
  have hinr : ∑ b : {b : V₂ // b ≠ v}, (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ (some (.inl x))
      (some (.inr b)) * f (some (.inr b)) = 0 := Finset.sum_eq_zero fun b _ ↦ by
    have hadj0 : (Γ₁.coalesce Γ₂ u v).adjSign (some (.inl x)) (some (.inr b)) = 0 := by
      simpa [coalesceInl_of_ne v x.property, coalesceInr_of_ne u b.property] using
        coalesce_adjSign_inl_inr Γ₁ Γ₂ x.property b.property
    rw [netLapMatrix_apply_of_ne _ ℝ (by simp), hadj0, Int.cast_zero, neg_zero, zero_mul]
  rw [hinr, add_zero, Matrix.mulVec, dotProduct, ← sum_option_subtype_real u
    (fun a ↦ Γ₁.netLapMatrix ℝ x.val a * f (coalesceInl u v a)), coalesceInl_self, hf0, mul_zero,
    zero_add]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← coalesceInl_of_ne v a.property, coalesce_netLapMatrix_inl]

private lemma coalesce_netLapMatrix_mulVec_inr {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)]
    {f : CoalesceVertex u v → ℝ} (hf0 : f none = 0) (y : {y : V₂ // y ≠ v}) :
    ((Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ *ᵥ f) (some (.inr y)) =
      (Γ₂.netLapMatrix ℝ *ᵥ (fun b ↦ f (coalesceInr u v b))) y.val := by
  classical
  have _ : Finite {a : V₁ // a ≠ u} := Finite.of_injective
    (fun a : {a : V₁ // a ≠ u} ↦ (some (.inl a) : CoalesceVertex u v))
    (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h))
  let _ := Fintype.ofFinite {a : V₁ // a ≠ u}; let _ := Fintype.ofFinite {b : V₂ // b ≠ v}
  rw [Matrix.mulVec, dotProduct, sum_coalesceVertex_real, hf0, mul_zero, zero_add]
  have hinl : ∑ a : {a : V₁ // a ≠ u}, (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ (some (.inr y))
      (some (.inl a)) * f (some (.inl a)) = 0 := Finset.sum_eq_zero fun a _ ↦ by
    have hadj0 : (Γ₁.coalesce Γ₂ u v).adjSign (some (.inr y)) (some (.inl a)) = 0 := by
      rw [adjSign_symm]
      simpa [coalesceInl_of_ne v a.property, coalesceInr_of_ne u y.property] using
        coalesce_adjSign_inl_inr Γ₁ Γ₂ a.property y.property
    rw [netLapMatrix_apply_of_ne _ ℝ (by simp), hadj0, Int.cast_zero, neg_zero, zero_mul]
  rw [hinl, zero_add, Matrix.mulVec, dotProduct, ← sum_option_subtype_real v
    (fun b ↦ Γ₂.netLapMatrix ℝ y.val b * f (coalesceInr u v b)), coalesceInr_self, hf0, mul_zero,
    zero_add]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [← coalesceInr_of_ne u b.property, coalesce_netLapMatrix_inr]

private lemma coalesce_netLapMatrix_mulVec_none {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)]
    {f : CoalesceVertex u v → ℝ} (hf0 : f none = 0) :
    ((Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ *ᵥ f) none =
      (Γ₁.netLapMatrix ℝ *ᵥ (fun a ↦ f (coalesceInl u v a))) u +
        (Γ₂.netLapMatrix ℝ *ᵥ (fun b ↦ f (coalesceInr u v b))) v := by
  classical
  let _ := Fintype.ofFinite {a : V₁ // a ≠ u}; let _ := Fintype.ofFinite {b : V₂ // b ≠ v}
  rw [Matrix.mulVec, dotProduct, sum_coalesceVertex_real, hf0, mul_zero, zero_add]
  have hinl : ∑ a : {a : V₁ // a ≠ u}, (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ none
      (some (.inl a)) * f (some (.inl a)) =
      (Γ₁.netLapMatrix ℝ *ᵥ (fun a ↦ f (coalesceInl u v a))) u := by
    rw [Matrix.mulVec, dotProduct, ← sum_option_subtype_real u
      (fun a ↦ Γ₁.netLapMatrix ℝ u a * f (coalesceInl u v a)), coalesceInl_self, hf0, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coalesceInl_of_ne v a.property, netLapMatrix_apply_of_ne _ ℝ (by simp),
      netLapMatrix_apply_of_ne Γ₁ ℝ a.property.symm, ← coalesceInl_self u v,
      ← coalesceInl_of_ne v a.property, coalesce_adjSign_inl]
  have hinr : ∑ b : {b : V₂ // b ≠ v}, (Γ₁.coalesce Γ₂ u v).netLapMatrix ℝ none
      (some (.inr b)) * f (some (.inr b)) =
      (Γ₂.netLapMatrix ℝ *ᵥ (fun b ↦ f (coalesceInr u v b))) v := by
    rw [Matrix.mulVec, dotProduct, ← sum_option_subtype_real v
      (fun b ↦ Γ₂.netLapMatrix ℝ v b * f (coalesceInr u v b)), coalesceInr_self, hf0, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [coalesceInr_of_ne u b.property, netLapMatrix_apply_of_ne _ ℝ (by simp),
      netLapMatrix_apply_of_ne Γ₂ ℝ b.property.symm, ← coalesceInr_self u v,
      ← coalesceInr_of_ne u b.property, coalesce_adjSign_inr]
  rw [hinl, hinr]

private lemma netLapMatrix_mulVec_at_of_ne_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (Γ : SignedSimpleGraph W) (w : W) (g : W → ℝ)
    (hother : ∀ a : W, a ≠ w → (Γ.netLapMatrix ℝ *ᵥ g) a = 0) :
    Γ.netLapMatrix ℝ *ᵥ g = 0 := by
  ext a; by_cases haw : a = w
  · subst haw
    have hsum0 : ∑ b : W, (Γ.netLapMatrix ℝ *ᵥ g) b = 0 := by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [← Finset.sum_mul, Γ.sum_col_netLapMatrix_eq_zero ℝ c, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum0
    have herase : ∑ b ∈ Finset.univ.erase a, (Γ.netLapMatrix ℝ *ᵥ g) b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ hother b (Finset.ne_of_mem_erase hb)
    rwa [herase, add_zero] at hsum0
  · exact hother a haw

private noncomputable def coalesceKerZeroEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) [Fintype (CoalesceVertex u v)] [DecidableEq (CoalesceVertex u v)] :
    kerZero (Γ₁.coalesce Γ₂ u v) none ≃ₗ[ℝ] kerZero Γ₁ u × kerZero Γ₂ v where
  toFun f :=
    (⟨fun x ↦ f.val (coalesceInl u v x), netLapMatrix_mulVec_at_of_ne_eq_zero Γ₁ u _ fun x hxu ↦ by
        rw [← coalesce_netLapMatrix_mulVec_inl Γ₁ Γ₂ u v f.property.2 ⟨x, hxu⟩, f.property.1,
            Pi.zero_apply],
      by simp [f.property.2]⟩,
     ⟨fun y ↦ f.val (coalesceInr u v y), netLapMatrix_mulVec_at_of_ne_eq_zero Γ₂ v _ fun y hyv ↦ by
        rw [← coalesce_netLapMatrix_mulVec_inr Γ₁ Γ₂ u v f.property.2 ⟨y, hyv⟩, f.property.1,
            Pi.zero_apply],
      by simp [f.property.2]⟩)
  invFun p :=
    ⟨fun | none => 0 | some (.inl x) => p.1.val x.val | some (.inr y) => p.2.val y.val,
     funext fun a ↦ by
      have h0 : (match (none : CoalesceVertex u v) with
          | none => (0 : ℝ) | some (.inl x) => p.1.val x.val | some (.inr y) => p.2.val y.val) =
              0 := rfl
      have hinl : (fun x : V₁ ↦ match coalesceInl u v x with
          | none => (0 : ℝ) | some (.inl a) => p.1.val a.val | some (.inr b) => p.2.val b.val) =
          p.1.val := by
        ext x
        by_cases hx : x = u <;> [subst hx; skip] <;> simp [p.1.property.2, coalesceInl_of_ne, *]
      have hinr : (fun y : V₂ ↦ match coalesceInr u v y with
          | none => (0 : ℝ) | some (.inl a) => p.1.val a.val | some (.inr b) => p.2.val b.val) =
          p.2.val := by
        ext y
        by_cases hy : y = v <;> [subst hy; skip] <;> simp [p.2.property.2, coalesceInr_of_ne, *]
      rcases a with _ | (x | y)
      · rw [coalesce_netLapMatrix_mulVec_none Γ₁ Γ₂ u v h0, hinl, hinr, p.1.property.1,
          p.2.property.1]; simp
      · rw [coalesce_netLapMatrix_mulVec_inl Γ₁ Γ₂ u v h0 x, hinl, p.1.property.1]; rfl
      · rw [coalesce_netLapMatrix_mulVec_inr Γ₁ Γ₂ u v h0 y, hinr, p.2.property.1]; rfl, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun a ↦ by
    rcases a with _ | (x | y)
    · exact f.property.2.symm
    · simp [← coalesceInl_of_ne v x.property]
    · simp [← coalesceInr_of_ne u y.property])
  right_inv p := Prod.ext
    (Subtype.ext (funext fun x ↦ by
      by_cases hx : x = u <;> [subst hx; skip] <;> simp [p.1.property.2, coalesceInl_of_ne, *]))
    (Subtype.ext (funext fun y ↦ by
      by_cases hy : y = v <;> [subst hy; skip] <;> simp [p.2.property.2, coalesceInr_of_ne, *]))

/-- **Coalescence nullity formula**: `(Γ₁.coalesce Γ₂ u v).netLapNullity = Γ₁.netLapNullity +`
`Γ₂.netLapNullity - 1`. -/
theorem netLapNullity_coalesce {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] :
    (Γ₁.coalesce Γ₂ u v).netLapNullity = Γ₁.netLapNullity + Γ₂.netLapNullity - 1 := by
  classical
  have h1 : Γ₁.netLapNullity = 1 + Module.finrank ℝ (kerZero Γ₁ u) := by
    rw [netLapNullity_eq_finrank_ker, (kerEquivProdKerZero Γ₁ u).finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  have h2 : Γ₂.netLapNullity = 1 + Module.finrank ℝ (kerZero Γ₂ v) := by
    rw [netLapNullity_eq_finrank_ker, (kerEquivProdKerZero Γ₂ v).finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  have hc : (Γ₁.coalesce Γ₂ u v).netLapNullity =
      1 + (Module.finrank ℝ (kerZero Γ₁ u) + Module.finrank ℝ (kerZero Γ₂ v)) := by
    rw [netLapNullity_eq_finrank_ker,
      (kerEquivProdKerZero (Γ₁.coalesce Γ₂ u v) none).finrank_eq, Module.finrank_prod,
      Module.finrank_self, (coalesceKerZeroEquiv Γ₁ Γ₂ u v).finrank_eq, Module.finrank_prod]
  omega

/-- **Coalescence rank formula**. -/
theorem netLapRank_coalesce {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] :
    (Γ₁.coalesce Γ₂ u v).netLapRank = Γ₁.netLapRank + Γ₂.netLapRank := by
  have hn₁ : Nonempty V₁ := ⟨u⟩; have hn₂ : Nonempty V₂ := ⟨v⟩
  have hcard := card_coalesceVertex u v
  have hrn := (Γ₁.coalesce Γ₂ u v).netLapRank_add_netLapNullity
  have hrn₁ := Γ₁.netLapRank_add_netLapNullity; have hrn₂ := Γ₂.netLapRank_add_netLapNullity
  have hnul := netLapNullity_coalesce Γ₁ Γ₂ u v
  have h1 := Γ₁.one_le_netLapNullity; have h2 := Γ₂.one_le_netLapNullity; omega

/-- Separating coalescence decomposition formula for net Laplacian nullity. -/
theorem IsCoalescenceDecomp.netLapNullity_eq {V : Type*} [Fintype V] {Γ : SignedSimpleGraph V}
    {w : V} {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂] (h : Γ.IsCoalescenceDecomp w V₁ V₂) :
    Γ.netLapNullity = (Γ.induce V₁).netLapNullity + (Γ.induce V₂).netLapNullity - 1 := by
  classical
  have hfin : Finite (CoalesceVertex (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂)) :=
    Finite.of_equiv V (isoCoalesceOfDecomp h).toEquiv
  let _ := Fintype.ofFinite (CoalesceVertex (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂))
  rw [(isoCoalesceOfDecomp h).netLapNullity_eq, netLapNullity_coalesce]

end Decompositions

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Over any `AddGroupWithOne R`, the net Laplacian of `allPos (⊤ : SimpleGraph (Fin 2))`. -/
theorem netLapMatrix_allPos_top_fin_two (R : Type*) [AddGroupWithOne R] :
    (allPos (⊤ : SimpleGraph (Fin 2))).netLapMatrix R =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : R) else -1 := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [netLapMatrix_apply_self, netDegree_allPos_top_fin_two, Int.cast_one]; simp
  · rw [netLapMatrix_apply_of_pos_adj _ R (by simp [hij])]; simp [hij]

/-- Over any `AddCommGroupWithOne R`, the net Laplacian of `allNeg (⊤ : SimpleGraph (Fin 2))`. -/
theorem netLapMatrix_allNeg_top_fin_two (R : Type*) [AddCommGroupWithOne R] :
    (allNeg (⊤ : SimpleGraph (Fin 2))).netLapMatrix R =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : R) else 1 := by
  ext i j
  rw [← neg_allPos, netLapMatrix_neg, Matrix.neg_apply, netLapMatrix_allPos_top_fin_two]
  by_cases hij : i = j <;> simp [hij]

private lemma charpoly_allPos_top_fin_two :
    ((allPos (⊤ : SimpleGraph (Fin 2))).netLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C 0) := by
  rw [netLapMatrix_allPos_top_fin_two, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.of_apply, ↓reduceIte, Fin.isValue, map_one, map_neg]
  rw [show (Polynomial.C (2 : ℝ)) = 2 from map_ofNat _ 2,
    show (Polynomial.C (0 : ℝ)) = 0 from map_zero _]; ring

/-- The positive `K₂` graph has net Laplacian nullity `1`. -/
theorem netLapNullity_allPos_top_fin_two :
    (allPos (⊤ : SimpleGraph (Fin 2))).netLapNullity = 1 := by
  rw [netLapNullity_eq_one_iff_coeff_one_ne_zero, charpoly_allPos_top_fin_two]
  have hmul : (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C 0) =
      Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) * Polynomial.X := by
    rw [show (Polynomial.C (2 : ℝ)) = 2 from map_ofNat _ 2,
      show (Polynomial.C (0 : ℝ)) = 0 from map_zero _]; ring
  rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]; norm_num

/-- The negative `K₂` graph has net Laplacian nullity `1`. -/
theorem netLapNullity_allNeg_top_fin_two :
    (allNeg (⊤ : SimpleGraph (Fin 2))).netLapNullity = 1 := by
  rw [← neg_allPos, netLapNullity_neg, netLapNullity_allPos_top_fin_two]

/-- The sorted real net Laplacian eigenvalues of `allPos (⊤ : SimpleGraph (Fin 2))` are
`![2, 0]`. -/
theorem netLapEigenvalues_allPos_top_fin_two :
    (allPos (⊤ : SimpleGraph (Fin 2))).netLapEigenvalues = ![(2 : ℝ), 0] := by
  rw [netLapEigenvalues_eq]
  have hA := (allPos (⊤ : SimpleGraph (Fin 2))).isHermitian_netLapMatrix ℝ
  have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  have hroots : ((allPos (⊤ : SimpleGraph (Fin 2))).netLapMatrix ℝ).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ ![(2 : ℝ), 0]) Finset.univ.val := by
    rw [charpoly_allPos_top_fin_two, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, huniv]; simp
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn] at hsort
  have hcomp : ((RCLike.re (K := ℝ)) ∘ RCLike.ofReal ∘ ![(2 : ℝ), 0]) = ![(2 : ℝ), 0] := by
    ext i; simp
  rw [hcomp, Multiset.coe_sort, List.mergeSort_of_pairwise (by simp [decide_eq_true_eq])] at hsort
  exact List.ofFn_inj.mp hsort.symm

/-- The sorted real net Laplacian eigenvalues of `allNeg (⊤ : SimpleGraph (Fin 2))` are
`![0, -2]`. -/
theorem netLapEigenvalues_allNeg_top_fin_two :
    (allNeg (⊤ : SimpleGraph (Fin 2))).netLapEigenvalues = ![(0 : ℝ), -2] := by
  ext i
  rw [← neg_allPos, netLapEigenvalues_neg, netLapEigenvalues_allPos_top_fin_two]
  fin_cases i <;> (simp [Fin.rev]; rfl)

/-- For every `m : ℕ` and every ring `R`, the net Laplacian of `completeHalfNegJoin m` equals
`-Matrix.vecMulVec χ χ` where `χ = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)`. -/
theorem netLapMatrix_completeHalfNegJoin_eq (m : ℕ) (R : Type*) [Ring R] :
    (completeHalfNegJoin m).netLapMatrix R =
      -(Matrix.vecMulVec (Sum.elim (fun _ ↦ (1 : R)) (fun _ ↦ -1))
        (Sum.elim (fun _ ↦ (1 : R)) (fun _ ↦ -1))) := by
  ext a b; rw [Matrix.neg_apply, Matrix.vecMulVec_apply]; by_cases hab : a = b
  · subst hab; rw [netLapMatrix_apply_self]; rcases a with i | i
    · rw [netDegree_completeHalfNegJoin_inl]; simp
    · rw [netDegree_completeHalfNegJoin_inr]; simp
  · rcases a with i | i <;> rcases b with j | j
    · rw [netLapMatrix_apply_of_pos_adj _ R ((completeHalfNegJoin_pos_adj m _ _).mpr
        (Or.inl ⟨i, j, rfl, rfl, fun h ↦ hab (congrArg Sum.inl h)⟩))]; simp
    · rw [netLapMatrix_apply_of_neg_adj _ R ((completeHalfNegJoin_neg_adj m _ _).mpr
        (Or.inl ⟨rfl, rfl⟩))]; simp
    · rw [netLapMatrix_apply_of_neg_adj _ R ((completeHalfNegJoin_neg_adj m _ _).mpr
        (Or.inr ⟨rfl, rfl⟩))]; simp
    · rw [netLapMatrix_apply_of_pos_adj _ R ((completeHalfNegJoin_pos_adj m _ _).mpr
        (Or.inr ⟨i, j, rfl, rfl, fun h ↦ hab (congrArg Sum.inr h)⟩))]; simp

/-- For every `1 ≤ m`, `completeHalfNegJoin m` has net Laplacian rank `1`. -/
theorem netLapRank_completeHalfNegJoin {m : ℕ} (hm : 1 ≤ m) :
    (completeHalfNegJoin m).netLapRank = 1 := by
  classical
  have hle : (completeHalfNegJoin m).netLapRank ≤ 1 := by
    rw [netLapRank_eq_rank, netLapMatrix_completeHalfNegJoin_eq m ℝ, Matrix.rank_neg]
    exact Matrix.rank_vecMulVec_le _ _
  have hne : (completeHalfNegJoin m).netLapRank ≠ 0 := by
    intro h0
    rw [netLapRank_eq_zero_iff_toSimpleGraph_eq_bot, toSimpleGraph_completeHalfNegJoin] at h0
    have hadj : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).Adj (.inl ⟨0, hm⟩) (.inr ⟨0, hm⟩) := by simp
    rw [h0] at hadj; exact hadj
  omega

/-- For every `1 ≤ m`, `completeHalfNegJoin m` has net Laplacian nullity `2 * m - 1`. -/
theorem netLapNullity_completeHalfNegJoin {m : ℕ} (hm : 1 ≤ m) :
    (completeHalfNegJoin m).netLapNullity = 2 * m - 1 := by
  have hrn := (completeHalfNegJoin m).netLapRank_add_netLapNullity
  rw [netLapRank_completeHalfNegJoin hm, Fintype.card_sum, Fintype.card_fin] at hrn; omega

/-- For every `1 ≤ m`, `-completeHalfNegJoin m` has net Laplacian nullity `2 * m - 1`. -/
theorem netLapNullity_neg_completeHalfNegJoin {m : ℕ} (hm : 1 ≤ m) :
    (-completeHalfNegJoin m).netLapNullity = 2 * m - 1 := by
  rw [netLapNullity_neg, netLapNullity_completeHalfNegJoin hm]

/-- On `4` vertices (`m = 2`), `completeHalfNegJoin 2` has net Laplacian nullity `3 = |V| - 1`. -/
theorem netLapNullity_completeHalfNegJoin_two :
    (completeHalfNegJoin 2).netLapNullity = 3 := by
  rw [netLapNullity_completeHalfNegJoin (by omega)]

private lemma netLapNullity_eq_one_of_toSimpleGraph_eq_top_fin_two {Γ : SignedSimpleGraph (Fin 2)}
    (h : Γ.toSimpleGraph = ⊤) : Γ.netLapNullity = 1 := by
  have hadj : Γ.toSimpleGraph.Adj 0 1 := by rw [h]; simp
  rw [toSimpleGraph_adj] at hadj; rcases hadj with hp | hn
  · have heq : Γ = allPos (⊤ : SimpleGraph (Fin 2)) := SignedSimpleGraph.ext
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [hp, hp.symm])
      (by ext a b; fin_cases a <;> fin_cases b <;>
        simp [SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp,
          SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp.symm])
    rw [heq, netLapNullity_allPos_top_fin_two]
  · have heq : Γ = allNeg (⊤ : SimpleGraph (Fin 2)) := SignedSimpleGraph.ext
      (by
        ext a b; fin_cases a <;> fin_cases b <;> simp only [pos_allNeg, SimpleGraph.bot_adj,
          iff_false]
        · exact Γ.pos.loopless.irrefl 0
        · exact fun hp ↦ SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp hn
        · exact fun hp ↦ SimpleGraph.disjoint_left.mp Γ.disjoint _ _ hp hn.symm
        · exact Γ.pos.loopless.irrefl 1)
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [hn, hn.symm])
    rw [heq, netLapNullity_allNeg_top_fin_two]

/-- Coalescing any two signed `K₂` graphs (`Γ₁.toSimpleGraph = ⊤`, `Γ₂.toSimpleGraph = ⊤`) at
arbitrary vertices `u, v : Fin 2` yields net Laplacian nullity `1`. -/
theorem netLapNullity_coalesce_fin_two_eq_one {Γ₁ Γ₂ : SignedSimpleGraph (Fin 2)}
    (h₁ : Γ₁.toSimpleGraph = ⊤) (h₂ : Γ₂.toSimpleGraph = ⊤) (u v : Fin 2) :
    (Γ₁.coalesce Γ₂ u v).netLapNullity = 1 := by
  rw [netLapNullity_coalesce, netLapNullity_eq_one_of_toSimpleGraph_eq_top_fin_two h₁,
    netLapNullity_eq_one_of_toSimpleGraph_eq_top_fin_two h₂]

end Witnesses

end SignedSimpleGraph
