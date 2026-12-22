module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Adjacency and Laplacian Spectra of Generalized Join Graphs (`SimpleGraph.subst`)

This module proves Cardoso–Freitas–Martins–Robbiano's adjacency and Laplacian spectral
characterizations for the `Q`-generalized join `SimpleGraph.subst Q H` of finite nonempty simple
graphs `(H i : SimpleGraph (W i))` (`i : I`), building on `SimpleGraph.subst` from
`PaperLib.Combinatorics.StructuralDecomposition.Modular`, invariant-subspace characteristic
polynomial factorizations from `PaperLib.Combinatorics.WeightedSpectrum.Equitable`, and
`SimpleGraph.adjMatrix` / `SimpleGraph.lapMatrix`.

For arbitrary finite nonempty fibers `[∀ i, Nonempty (W i)]`:
- If each fiber graph `H i` is `r i`-regular, then the adjacency characteristic polynomial and
  eigenvalue multiset of `Q.subst H` decompose into those of the symmetric Cardoso quotient matrix
  `Q.cardosoAdjQuotient r m = P + √R A(Q) √R` (where `P = diag(r)` and `R = diag(m)`) and the
  non-main adjacency eigenvalues `(H i).adjMatrix.charpoly.roots.erase (r i)`.
- Without any regularity assumption on `H i`, the Laplacian characteristic polynomial and eigenvalue
  multiset of `Q.subst H` decompose into those of the symmetric Cardoso Laplacian quotient matrix
  `Q.cardosoLapQuotient N m = Q_deg - √R A(Q) √R` (matching `L = D - A`, where
  `N i = ∑ j ∈ Q.neighborFinset i, |W j|`) and the shifted non-trivial Laplacian eigenvalues
  `((H i).lapMatrix.charpoly.roots.erase 0).map (· + N i)`.

## Main declarations

- **Neighborhood cardinality sums and Cardoso quotient matrices (`SimpleGraph`)**:
  `SimpleGraph.neighborCardSum`, `SimpleGraph.cardosoAdjQuotient`,
  `SimpleGraph.isSymm_cardosoAdjQuotient`, `SimpleGraph.isHermitian_cardosoAdjQuotient`,
  `SimpleGraph.cardosoAdjQuotient_const`, `SimpleGraph.charpoly_cardosoAdjQuotient`,
  `SimpleGraph.cardosoLapQuotient`, `SimpleGraph.isSymm_cardosoLapQuotient`,
  `SimpleGraph.isHermitian_cardosoLapQuotient`, `SimpleGraph.charpoly_cardosoLapQuotient`,
  `SimpleGraph.zero_mem_roots_charpoly_cardosoLapQuotient`.
- **Fiber-constant and fiber-zero-sum subspaces (`SimpleGraph`)**:
  `SimpleGraph.constSubspace`, `SimpleGraph.totalZeroSumSubspace`,
  `SimpleGraph.fiberConstSubspace`, `SimpleGraph.fiberZeroSumSubspace`,
  `SimpleGraph.isCompl_fiberConstSubspace_fiberZeroSumSubspace`.
- **Cardoso generalized-join spectral theorems (`SimpleGraph`)**:
  `SimpleGraph.charpoly_adjMatrix_subst`, `SimpleGraph.roots_charpoly_adjMatrix_subst`,
  `SimpleGraph.charpoly_lapMatrix_subst`, `SimpleGraph.roots_charpoly_lapMatrix_subst`.
- **Sharpness and concrete witnesses (`SimpleGraph`)**:
  `SimpleGraph.det_cardosoLapQuotient_completeGraph_fin_three_fin_one`,
  `SimpleGraph.det_add_cardosoLapQuotient_completeGraph_fin_three_fin_one_ne_zero`,
  `SimpleGraph.charpoly_adjMatrix_subst_bool_complete_bot`.

## References

* Krishnat Masalkar, Anil Khairnar, Anita Lande, Lata Kadam, *On spectrum of the zero-divisor
  graph of matrix ring*, arXiv:2312.09934 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Neighbor Cardinality Sums and Cardoso Quotient Matrices -/

section QuotientDefs

variable {I : Type*}

/-- Sum of fiber cardinalities `|W j|` over neighbors `j` of `i` in `Q`. -/
def neighborCardSum (Q : SimpleGraph I) (W : I → Type*) [Fintype I] [DecidableRel Q.Adj]
    [∀ i, Fintype (W i)] (i : I) : ℕ :=
  ∑ j ∈ Q.neighborFinset i, Fintype.card (W j)

/-- Definitional unfolding of `SimpleGraph.neighborCardSum`. -/
theorem neighborCardSum_def (Q : SimpleGraph I) (W : I → Type*) [Fintype I] [DecidableRel Q.Adj]
    [∀ i, Fintype (W i)] :
    Q.neighborCardSum W = fun i ↦ ∑ j ∈ Q.neighborFinset i, Fintype.card (W j) := by
  rfl

/-- Evaluation of `SimpleGraph.neighborCardSum` at a vertex `i : I`. -/
@[simp, grind =]
theorem neighborCardSum_apply (Q : SimpleGraph I) (W : I → Type*) [Fintype I] [DecidableRel Q.Adj]
    [∀ i, Fintype (W i)] (i : I) :
    Q.neighborCardSum W i = ∑ j ∈ Q.neighborFinset i, Fintype.card (W j) := by
  rfl

/-- In the edgeless graph `⊥`, every neighbor cardinality sum vanishes. -/
theorem neighborCardSum_bot (W : I → Type*) [Fintype I] [DecidableRel (⊥ : SimpleGraph I).Adj]
    [∀ i, Fintype (W i)] (i : I) :
    (⊥ : SimpleGraph I).neighborCardSum W i = 0 := by
  simp [neighborCardSum_apply]

variable [Fintype I] [DecidableEq I]

/-- The symmetric Cardoso adjacency quotient matrix `diag(r) + √R * A(Q) * √R` on `I`, where
`R = diag(m)`. -/
noncomputable def cardosoAdjQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (r m : I → ℕ) : Matrix I I ℝ :=
  Matrix.diagonal (fun i ↦ (r i : ℝ)) +
    Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
      Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ))

/-- Definitional unfolding of `SimpleGraph.cardosoAdjQuotient`. -/
theorem cardosoAdjQuotient_def (Q : SimpleGraph I) [DecidableRel Q.Adj] (r m : I → ℕ) :
    Q.cardosoAdjQuotient r m =
      Matrix.diagonal (fun i ↦ (r i : ℝ)) +
        Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
          Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) := by
  rfl

/-- Entrywise evaluation of `SimpleGraph.cardosoAdjQuotient`. -/
@[simp, grind =]
theorem cardosoAdjQuotient_apply (Q : SimpleGraph I) [DecidableRel Q.Adj] (r m : I → ℕ)
    (i j : I) :
    Q.cardosoAdjQuotient r m i j =
      (if i = j then (r i : ℝ) else 0) +
        Real.sqrt (m i : ℝ) * Q.adjMatrix ℝ i j * Real.sqrt (m j : ℝ) := by
  simp [cardosoAdjQuotient, Matrix.mul_diagonal, Matrix.diagonal_apply, Q.adj_comm]

/-- `SimpleGraph.cardosoAdjQuotient` is symmetric. -/
theorem isSymm_cardosoAdjQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj] (r m : I → ℕ) :
    (Q.cardosoAdjQuotient r m).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, cardosoAdjQuotient_apply, adjMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), zero_add]
    by_cases hadj : Q.Adj i j
    · have hadj' : Q.Adj j i := Q.adj_symm hadj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
      ring
    · have hadj' : ¬ Q.Adj j i := fun h ↦ hadj (Q.adj_symm h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]
      ring

/-- `SimpleGraph.cardosoAdjQuotient` is Hermitian. -/
theorem isHermitian_cardosoAdjQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj] (r m : I → ℕ) :
    (Q.cardosoAdjQuotient r m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Q.isSymm_cardosoAdjQuotient r m)

/-- When all fibers have the same size `k`, `Q.cardosoAdjQuotient r (fun _ ↦ k)` simplifies to
`diag(r) + k • A(Q)`. -/
theorem cardosoAdjQuotient_const (Q : SimpleGraph I) [DecidableRel Q.Adj] (r : I → ℕ) (k : ℕ) :
    Q.cardosoAdjQuotient r (fun _ ↦ k) =
      Matrix.diagonal (fun i ↦ (r i : ℝ)) + (k : ℝ) • Q.adjMatrix ℝ := by
  ext i j
  simp only [cardosoAdjQuotient_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul]
  congr 1
  calc
    Real.sqrt (k : ℝ) * Q.adjMatrix ℝ i j * Real.sqrt (k : ℝ)
        = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * Q.adjMatrix ℝ i j := by ring
    _ = (k : ℝ) * Q.adjMatrix ℝ i j := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]

/-- The symmetric Cardoso Laplacian quotient matrix `diag(N) - √R * A(Q) * √R` on `I`, where
`R = diag(m)`. -/
noncomputable def cardosoLapQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (N m : I → ℕ) : Matrix I I ℝ :=
  Matrix.diagonal (fun i ↦ (N i : ℝ)) -
    Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
      Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ))

/-- Definitional unfolding of `SimpleGraph.cardosoLapQuotient`. -/
theorem cardosoLapQuotient_def (Q : SimpleGraph I) [DecidableRel Q.Adj] (N m : I → ℕ) :
    Q.cardosoLapQuotient N m =
      Matrix.diagonal (fun i ↦ (N i : ℝ)) -
        Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
          Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) := by
  rfl

/-- Entrywise evaluation of `SimpleGraph.cardosoLapQuotient`. -/
@[simp, grind =]
theorem cardosoLapQuotient_apply (Q : SimpleGraph I) [DecidableRel Q.Adj] (N m : I → ℕ)
    (i j : I) :
    Q.cardosoLapQuotient N m i j =
      (if i = j then (N i : ℝ) else 0) -
        Real.sqrt (m i : ℝ) * Q.adjMatrix ℝ i j * Real.sqrt (m j : ℝ) := by
  simp [cardosoLapQuotient, Matrix.mul_diagonal, Matrix.diagonal_apply, Q.adj_comm]

/-- `SimpleGraph.cardosoLapQuotient` is symmetric. -/
theorem isSymm_cardosoLapQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj] (N m : I → ℕ) :
    (Q.cardosoLapQuotient N m).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, cardosoLapQuotient_apply, adjMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), zero_sub]
    by_cases hadj : Q.Adj i j
    · have hadj' : Q.Adj j i := Q.adj_symm hadj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
      ring
    · have hadj' : ¬ Q.Adj j i := fun h ↦ hadj (Q.adj_symm h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]
      ring

/-- `SimpleGraph.cardosoLapQuotient` is Hermitian. -/
theorem isHermitian_cardosoLapQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj] (N m : I → ℕ) :
    (Q.cardosoLapQuotient N m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Q.isSymm_cardosoLapQuotient N m)

end QuotientDefs

/-! ### 2. Fiber-Constant and Fiber-Zero-Sum Subspaces -/

section FiberSubspaces

/-- Subspace of constant vectors on a vertex type `V`. -/
def constSubspace (V : Type*) : Submodule ℝ (V → ℝ) where
  carrier := {y | ∀ u v : V, y u = y v}
  add_mem' hx hy u v := by simp [hx u v, hy u v]
  zero_mem' _ _ := rfl
  smul_mem' c x hx u v := by simp [hx u v]

/-- Membership characterization for `SimpleGraph.constSubspace`. -/
@[simp, grind =]
theorem mem_constSubspace_iff (V : Type*) (y : V → ℝ) :
    y ∈ constSubspace V ↔ ∀ u v : V, y u = y v := by
  rfl

/-- Subspace of vectors on a finite vertex type `V` whose entries sum to `0`. -/
def totalZeroSumSubspace (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {y | ∑ v : V, y v = 0}
  add_mem' {x y} hx hy := by
    change ∑ v : V, (x v + y v) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ v : V, c * x v = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Membership characterization for `SimpleGraph.totalZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_totalZeroSumSubspace_iff (V : Type*) [Fintype V] (y : V → ℝ) :
    y ∈ totalZeroSumSubspace V ↔ ∑ v : V, y v = 0 := by
  rfl

private lemma isCompl_constSubspace_totalZeroSumSubspace (V : Type*) [Fintype V] [Nonempty V] :
    IsCompl (constSubspace V) (totalZeroSumSubspace V) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hyC hyZ
    ext u
    have hsum : ∑ v : V, y v = (Fintype.card V : ℝ) * y u := by
      have hcongr : ∑ v : V, y v = ∑ _v : V, y u := Finset.sum_congr rfl fun v _ ↦ hyC v u
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp (by rw [← hsum, hyZ])).resolve_left hcard
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let y : V → ℝ := fun _ ↦ (∑ v : V, x v) / (Fintype.card V : ℝ)
    let z : V → ℝ := x - y
    have hy : y ∈ constSubspace V := fun _ _ ↦ rfl
    have hz : z ∈ totalZeroSumSubspace V := by
      have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      change ∑ v : V, (x v - (∑ w : V, x w) / (Fintype.card V : ℝ)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard, sub_self]
    have hxy : x = y + z := by simp [z]
    rw [hxy]
    exact Submodule.add_mem_sup hy hz

private noncomputable def constSubspaceEquiv (V : Type*) [Nonempty V] :
    ℝ ≃ₗ[ℝ] constSubspace V where
  toFun c := ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
  invFun y := y.val (Classical.arbitrary V)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv y := Subtype.ext <| funext fun u ↦ y.property (Classical.arbitrary V) u

private lemma finrank_constSubspace (V : Type*) [Nonempty V] :
    Module.finrank ℝ (constSubspace V) = 1 := by
  rw [(constSubspaceEquiv V).symm.finrank_eq, Module.finrank_self]

/-- Subspace of vectors on `Σ i : I, W i` that are constant on each fiber `W i`. -/
def fiberConstSubspace {I : Type*} (W : I → Type*) :
    Submodule ℝ ((Σ i : I, W i) → ℝ) where
  carrier := {x | ∀ i (u v : W i), x ⟨i, u⟩ = x ⟨i, v⟩}
  add_mem' hx hy i u v := by simp [hx i u v, hy i u v]
  zero_mem' _ _ _ := rfl
  smul_mem' c x hx i u v := by simp [hx i u v]

/-- Membership characterization for `SimpleGraph.fiberConstSubspace`. -/
@[simp, grind =]
theorem mem_fiberConstSubspace_iff {I : Type*} (W : I → Type*) (x : (Σ i : I, W i) → ℝ) :
    x ∈ fiberConstSubspace W ↔ ∀ i (u v : W i), x ⟨i, u⟩ = x ⟨i, v⟩ := by
  rfl

/-- Subspace of vectors on `Σ i : I, W i` whose entries sum to `0` on each fiber `W i`. -/
def fiberZeroSumSubspace {I : Type*} (W : I → Type*) [∀ i, Fintype (W i)] :
    Submodule ℝ ((Σ i : I, W i) → ℝ) where
  carrier := {x | ∀ i, ∑ u : W i, x ⟨i, u⟩ = 0}
  add_mem' {x y} hx hy i := by
    change ∑ u : W i, (x ⟨i, u⟩ + y ⟨i, u⟩) = 0
    rw [Finset.sum_add_distrib, hx i, hy i, add_zero]
  zero_mem' _ := by simp
  smul_mem' c {x} hx i := by
    change ∑ u : W i, c * x ⟨i, u⟩ = 0
    rw [← Finset.mul_sum, hx i, mul_zero]

/-- Membership characterization for `SimpleGraph.fiberZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_fiberZeroSumSubspace_iff {I : Type*} (W : I → Type*) [∀ i, Fintype (W i)]
    (x : (Σ i : I, W i) → ℝ) :
    x ∈ fiberZeroSumSubspace W ↔ ∀ i, ∑ u : W i, x ⟨i, u⟩ = 0 := by
  rfl

/-- When every fiber `W i` is finite and nonempty, `fiberConstSubspace W` and
`fiberZeroSumSubspace W` are complementary subspaces of `(Σ i : I, W i) → ℝ`. -/
theorem isCompl_fiberConstSubspace_fiberZeroSumSubspace {I : Type*} (W : I → Type*)
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] :
    IsCompl (fiberConstSubspace W) (fiberZeroSumSubspace W) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxC hxZ
    ext ⟨i, u⟩
    have hsum : ∑ v : W i, x ⟨i, v⟩ = (Fintype.card (W i) : ℝ) * x ⟨i, u⟩ := by
      have hcongr : ∑ v : W i, x ⟨i, v⟩ = ∑ _v : W i, x ⟨i, u⟩ :=
        Finset.sum_congr rfl fun v _ ↦ hxC i v u
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (W i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := W i))
    exact (mul_eq_zero.mp (by rw [← hsum, hxZ i])).resolve_left hcard
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let y : (Σ i : I, W i) → ℝ :=
      fun p ↦ (∑ v : W p.1, x ⟨p.1, v⟩) / (Fintype.card (W p.1) : ℝ)
    let z : (Σ i : I, W i) → ℝ := x - y
    have hy : y ∈ fiberConstSubspace W := fun _ _ _ ↦ rfl
    have hz : z ∈ fiberZeroSumSubspace W := by
      intro i
      have hcard : (Fintype.card (W i) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := W i))
      change ∑ u : W i, (x ⟨i, u⟩ - (∑ v : W i, x ⟨i, v⟩) / (Fintype.card (W i) : ℝ)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard, sub_self]
    have hxy : x = y + z := by simp [z]
    rw [hxy]
    exact Submodule.add_mem_sup hy hz

private noncomputable def fiberConstEquiv {I : Type*} (W : I → Type*) [∀ i, Nonempty (W i)] :
    (I → ℝ) ≃ₗ[ℝ] fiberConstSubspace W where
  toFun y := ⟨fun p ↦ y p.1, fun _ _ _ ↦ rfl⟩
  invFun x i := x.val ⟨i, Classical.arbitrary (W i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv x := Subtype.ext <| funext fun ⟨i, u⟩ ↦ x.property i (Classical.arbitrary (W i)) u

private def fiberZeroSumEquiv {I : Type*} (W : I → Type*) [∀ i, Fintype (W i)] :
    (∀ i : I, totalZeroSumSubspace (W i)) ≃ₗ[ℝ] fiberZeroSumSubspace W where
  toFun f := ⟨fun p ↦ (f p.1).val p.2, fun i ↦ (f i).property⟩
  invFun x i := ⟨fun u ↦ x.val ⟨i, u⟩, x.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end FiberSubspaces

/-! ### 3. Invariant Direct-Product Charpoly and Similarity Helpers -/

section Helpers

private lemma charpoly_piMap_uliftFin {n : ℕ} {E : ULift (Fin n) → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, Module.Free ℝ (E k)] [∀ k, Module.Finite ℝ (E k)]
    (f : ∀ k : ULift (Fin n), Module.End ℝ (E k)) :
    (LinearMap.pi fun k : ULift (Fin n) ↦ (f k).comp (LinearMap.proj k)).charpoly =
      ∏ k : ULift (Fin n), (f k).charpoly := by
  induction n with
  | zero =>
    let g := LinearMap.pi fun k : ULift (Fin 0) ↦ (f k).comp (LinearMap.proj k)
    have hg : g = (0 : ℝ) • (1 : Module.End ℝ (∀ k : ULift (Fin 0), E k)) := Subsingleton.elim _ _
    rw [Fintype.prod_empty, show LinearMap.pi _ = g from rfl, hg,
      LinearMap.charpoly_smul_one, Module.finrank_zero_of_subsingleton, pow_zero]
  | succ m ih =>
    let E' : ULift (Fin m) → Type _ := fun j ↦ E ⟨j.down.succ⟩
    let e : (E ⟨0⟩ × ∀ j : ULift (Fin m), E' j) ≃ₗ[ℝ]
        (∀ k : ULift (Fin (m + 1)), E k) :=
      { toFun := fun p k ↦
          Fin.cases (motive := fun i ↦ E ⟨i⟩) p.1 (fun j ↦ p.2 ⟨j⟩) k.down
        invFun := fun v ↦ (v ⟨0⟩, fun j ↦ v ⟨j.down.succ⟩)
        map_add' := fun p q ↦ funext fun ⟨⟨i, hi⟩⟩ ↦ by
          cases i <;> rfl
        map_smul' := fun c p ↦ funext fun ⟨⟨i, hi⟩⟩ ↦ by
          cases i <;> rfl
        left_inv := fun p ↦ Prod.ext rfl (funext fun ⟨_⟩ ↦ rfl)
        right_inv := fun v ↦ funext fun ⟨⟨i, hi⟩⟩ ↦ by
          cases i <;> rfl }
    let g₁ : Module.End ℝ (E ⟨0⟩) := f ⟨0⟩
    let g₂ : Module.End ℝ (∀ j : ULift (Fin m), E' j) :=
      LinearMap.pi fun j : ULift (Fin m) ↦ (f ⟨j.down.succ⟩).comp (LinearMap.proj j)
    have hconj :
        e.conj (g₁.prodMap g₂) =
          LinearMap.pi fun k : ULift (Fin (m + 1)) ↦ (f k).comp (LinearMap.proj k) := by
      apply LinearMap.ext
      intro v
      funext ⟨⟨i, hi⟩⟩
      cases i <;> rfl
    rw [← hconj, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_prodMap,
      ih (fun j ↦ f ⟨j.down.succ⟩)]
    have hprod1 :
        (∏ k : ULift (Fin (m + 1)), (f k).charpoly) =
          ∏ i : Fin (m + 1), (f ⟨i⟩).charpoly :=
      Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl
    have hprod2 :
        (∏ k : ULift (Fin m), (f ⟨k.down.succ⟩).charpoly) =
          ∏ j : Fin m, (f ⟨j.succ⟩).charpoly :=
      Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl
    rw [hprod1, hprod2, Fin.prod_univ_succ]

private lemma charpoly_piMap {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, Module.Free ℝ (E i)] [∀ i, Module.Finite ℝ (E i)]
    (f : ∀ i : I, Module.End ℝ (E i)) :
    (LinearMap.pi fun i : I ↦ (f i).comp (LinearMap.proj i)).charpoly =
      ∏ i : I, (f i).charpoly := by
  classical
  let eqv : ULift.{0} (Fin (Fintype.card I)) ≃ I :=
    Equiv.ulift.trans (Fintype.equivFin I).symm
  let e : (∀ k : ULift.{0} (Fin (Fintype.card I)), E (eqv k)) ≃ₗ[ℝ] (∀ i : I, E i) :=
    LinearEquiv.piCongrLeft ℝ E eqv
  have hconj :
      e.conj
          (LinearMap.pi fun k : ULift.{0} (Fin (Fintype.card I)) ↦
            (f (eqv k)).comp (LinearMap.proj k)) =
        LinearMap.pi fun i : I ↦ (f i).comp (LinearMap.proj i) := by
    apply LinearMap.ext
    intro v
    apply e.symm.injective
    funext k
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.pi_apply, LinearMap.proj_apply]
    rfl
  rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_piMap_uliftFin (fun k ↦ f (eqv k))]
  exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl

private lemma charpoly_cardoso_conj {I : Type*} [Fintype I] [DecidableEq I]
    (Q : SimpleGraph I) [DecidableRel Q.Adj] (d m : I → ℕ) (hm : ∀ i, 1 ≤ m i) (s : ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℝ)) +
        s • (Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ)))).charpoly =
      (Matrix.diagonal (fun i ↦ (d i : ℝ)) +
        s • (Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
          Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)))).charpoly := by
  let D : Matrix I I ℝ := Matrix.diagonal fun i ↦ Real.sqrt (m i : ℝ)
  let Dinv : Matrix I I ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (m i : ℝ))⁻¹
  have hsqrt_ne : ∀ i, Real.sqrt (m i : ℝ) ≠ 0 := fun i ↦ by
    have hpos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hsqrt_ne i)]
    · simp [D, Dinv, hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (hsqrt_ne i)]
    · simp [D, Dinv, hij]
  let e : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    LinearEquiv.ofLinearMap D.mulVecLin Dinv.mulVecLin
      (by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hDDinv,
          Matrix.one_mulVec, LinearMap.id_apply])
      (by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hDinvD,
          Matrix.one_mulVec, LinearMap.id_apply])
  let M₁ := Matrix.diagonal (fun i ↦ (d i : ℝ)) +
    s • (Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ)))
  let M₂ := Matrix.diagonal (fun i ↦ (d i : ℝ)) + s • (D * Q.adjMatrix ℝ * D)
  have hmat : D * M₁ * Dinv = M₂ := by
    have hD_diag_comm :
        D * Matrix.diagonal (fun k ↦ (d k : ℝ)) * Dinv = Matrix.diagonal (fun k ↦ (d k : ℝ)) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
        rw [mul_right_comm, mul_inv_cancel₀ (hsqrt_ne a), one_mul]
      · simp [D, Dinv, hab]
    have hR_Dinv : Matrix.diagonal (fun k ↦ (m k : ℝ)) * Dinv = D := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_mul, Matrix.diagonal_apply_eq, D, Dinv]
        have hsq : Real.sqrt (m a : ℝ) * Real.sqrt (m a : ℝ) = (m a : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg (m a))
        calc
          (m a : ℝ) * (Real.sqrt (m a : ℝ))⁻¹
              = (Real.sqrt (m a : ℝ) * Real.sqrt (m a : ℝ)) * (Real.sqrt (m a : ℝ))⁻¹ := by
                  rw [hsq]
          _ = Real.sqrt (m a : ℝ) := mul_inv_cancel_right₀ (hsqrt_ne a) _
      · simp [D, Dinv, hab]
    have hconjM :
        D * M₁ * Dinv =
          D * Matrix.diagonal (fun k ↦ (d k : ℝ)) * Dinv +
            s • (D * Q.adjMatrix ℝ * (Matrix.diagonal (fun k ↦ (m k : ℝ)) * Dinv)) := by
      simp only [M₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [hconjM, hD_diag_comm, hR_Dinv]
  have hconj : e.conj M₁.mulVecLin = M₂.mulVecLin := by
    apply LinearMap.ext
    intro x
    simp only [e, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofLinearMap, LinearEquiv.symm_ofLinearMap, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [hmat]
  rw [← Matrix.charpoly_mulVecLin M₁, ← Matrix.charpoly_mulVecLin M₂, ← hconj,
    LinearMap.charpoly_eq_of_conj]

private lemma fiber_symm_charpoly_factor {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) (hSymm : M.IsSymm) (μ : ℝ) (hOne : M *ᵥ (1 : V → ℝ) = μ • 1) :
    M.charpoly =
      (Polynomial.X - Polynomial.C μ) *
        (M.mulVecLin.restrict (p := totalZeroSumSubspace V) (fun y hy ↦ by
          change ∑ u : V, (M *ᵥ y) u = 0
          have h1 : ∑ u : V, (M *ᵥ y) u = (1 : V → ℝ) ⬝ᵥ (M *ᵥ y) := by simp [dotProduct]
          rw [h1, hSymm.dotProduct_mulVec_comm, hOne, dotProduct_smul, smul_eq_mul]
          simpa [dotProduct] using mul_eq_zero_of_right μ hy)).charpoly := by
  have hConstInv : ∀ y ∈ constSubspace V, M.mulVecLin y ∈ constSubspace V := by
    intro y hy u v
    have hy_eq : y = y (Classical.arbitrary V) • (1 : V → ℝ) := by
      ext w
      simpa using hy w (Classical.arbitrary V)
    rw [Matrix.mulVecLin_apply, hy_eq, Matrix.mulVec_smul, hOne]
    simp
  have hZeroInv : ∀ y ∈ totalZeroSumSubspace V, M.mulVecLin y ∈ totalZeroSumSubspace V := by
    intro y hy
    change ∑ u : V, (M *ᵥ y) u = 0
    have h1 : ∑ u : V, (M *ᵥ y) u = (1 : V → ℝ) ⬝ᵥ (M *ᵥ y) := by simp [dotProduct]
    rw [h1, hSymm.dotProduct_mulVec_comm, hOne, dotProduct_smul, smul_eq_mul]
    simpa [dotProduct] using mul_eq_zero_of_right μ hy
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict (p := constSubspace V) hConstInv).charpoly *
          (M.mulVecLin.restrict (p := totalZeroSumSubspace V) hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_constSubspace_totalZeroSumSubspace V) hConstInv hZeroInv
  have hConstRes :
      M.mulVecLin.restrict (p := constSubspace V) hConstInv =
        μ • (1 : Module.End ℝ (constSubspace V)) := by
    ext ⟨y, hy⟩ u
    have hy_eq : y = y (Classical.arbitrary V) • (1 : V → ℝ) := by
      ext w
      simpa using hy w (Classical.arbitrary V)
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
      one_apply_eq_self, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hy_eq, Matrix.mulVec_smul, hOne]
    simp [hy u (Classical.arbitrary V), mul_comm]
  rw [hfactor, hConstRes, LinearMap.charpoly_smul_one, finrank_constSubspace V, pow_one]

private lemma charpoly_add_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (c : ℝ) :
    (M + c • (1 : Matrix V V ℝ)).charpoly = M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C c)
  have hφ : ∀ p : ℝ[X], φ p = p.comp (Polynomial.X - Polynomial.C c) := fun p ↦ by
    rw [Polynomial.comp]
    rfl
  have hcharm : φ.mapMatrix M.charmatrix = (M + c • (1 : Matrix V V ℝ)).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, φ,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [Polynomial.C_add, sub_add_eq_sub_sub]
      simp only [Polynomial.coeff_sub]
      ring
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, add_zero, φ,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_neg, Polynomial.eval₂_C]
  rw [Matrix.charpoly, ← hcharm, ← RingHom.map_det, ← Matrix.charpoly, hφ]

private lemma eval_zero_charpoly_eq_zero_of_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {v : V → ℝ} (hv0 : v ≠ 0) (hMv : M *ᵥ v = 0) :
    M.charpoly.eval 0 = 0 := by
  have hnotInj : ¬ Function.Injective M.mulVec := fun hinj ↦ by
    apply hv0
    exact hinj (by simpa using hMv)
  have hnotUnit : ¬ IsUnit M := Matrix.mulVec_injective_iff_isUnit.not.mp hnotInj
  have hdet0 : M.det = 0 := by
    by_contra hdet
    exact hnotUnit ⟨⟨M, M⁻¹, Matrix.mul_nonsing_inv M (Ne.isUnit hdet),
      Matrix.nonsing_inv_mul M (Ne.isUnit hdet)⟩, rfl⟩
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom 0
  have hcharm : φ.mapMatrix M.charmatrix = -M := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
    · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij]
  change φ M.charpoly = 0
  rw [Matrix.charpoly, RingHom.map_det, hcharm, Matrix.det_neg, hdet0, mul_zero]

private lemma roots_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hne : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero ha_ne hprod_ne), ih hs_ne]

private lemma roots_charpoly_comp_X_sub_C_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (M.charpoly.comp (Polynomial.X - Polynomial.C c)).roots = M.charpoly.roots.map (· + c) := by
  have hcp : M.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (hM.eigenvalues v)) :=
    hM.charpoly_eq
  have hcomp :
      M.charpoly.comp (Polynomial.X - Polynomial.C c) =
        ∏ v : V, (Polynomial.X - Polynomial.C (hM.eigenvalues v + c)) := by
    rw [hcp, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_add]
    ring
  rw [hcomp,
    roots_finset_prod Finset.univ _ (fun v _ ↦ Polynomial.X_sub_C_ne_zero _),
    hcp,
    roots_finset_prod Finset.univ _ (fun v _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.map_singleton, ih]

private lemma multiset_erase_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (m : Multiset α) (a : α) :
    (m.map f).erase (f a) = (m.erase a).map f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases hx : x = a
    · subst hx; simp
    · have hfx : f x ≠ f a := hf.ne hx
      simp [hx, hfx, ih]

private lemma roots_erase_sum_cancel {I : Type*} [Fintype I]
    {P_G P_Q : ℝ[X]} {P : I → ℝ[X]} {μ : I → ℝ}
    (hPG : P_G ≠ 0) (hPQ : P_Q ≠ 0) (hP : ∀ i, P i ≠ 0)
    (hmem : ∀ i, μ i ∈ (P i).roots)
    (hpoly : P_G * ∏ i : I, (Polynomial.X - Polynomial.C (μ i)) = P_Q * ∏ i : I, P i) :
    P_G.roots = P_Q.roots + ∑ i : I, ((P i).roots.erase (μ i)) := by
  have hprod_lin_ne : (∏ i : I, (Polynomial.X - Polynomial.C (μ i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (μ i)
  have hprod_P_ne : (∏ i : I, P i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP i
  have hroots := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero hPG hprod_lin_ne),
    Polynomial.roots_mul (mul_ne_zero hPQ hprod_P_ne),
    roots_finset_prod Finset.univ _ (fun i _ ↦ Polynomial.X_sub_C_ne_zero (μ i)),
    roots_finset_prod Finset.univ P (fun i _ ↦ hP i)] at hroots
  have hlin_sum :
      (∑ i : I, (Polynomial.X - Polynomial.C (μ i)).roots) =
        ∑ i : I, ({μ i} : Multiset ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.roots_X_sub_C]
  have hP_sum :
      (∑ i : I, (P i).roots) =
        (∑ i : I, ({μ i} : Multiset ℝ)) + ∑ i : I, ((P i).roots.erase (μ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Multiset.cons_erase (hmem i)).symm.trans (by simp)
  rw [hlin_sum, hP_sum, add_comm (∑ i : I, ({μ i} : Multiset ℝ)) _, ← add_assoc] at hroots
  exact add_right_cancel hroots

end Helpers

/-! ### 4. Cardoso Generalized-Join Adjacency Spectral Theorem -/

section AdjSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Type*} [∀ i, Fintype (W i)]

/-- Characteristic polynomial of `Q.cardosoAdjQuotient r m` equals that of the unsymmetric
quotient `diag(r) + A(Q) * diag(m)` whenever `∀ i, 1 ≤ m i`. -/
theorem charpoly_cardosoAdjQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (r m : I → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (Q.cardosoAdjQuotient r m).charpoly =
      (Matrix.diagonal (fun i ↦ (r i : ℝ)) +
        Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ))).charpoly := by
  have h := charpoly_cardoso_conj Q r m hm 1
  simp only [one_smul] at h
  rw [cardosoAdjQuotient_def]
  exact h.symm

private lemma adjMatrix_subst_mulVec_apply (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (x : (Σ i : I, W i) → ℝ) (i : I) (u : W i) :
    ((Q.subst H).adjMatrix ℝ *ᵥ x) ⟨i, u⟩ =
      ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u +
        ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      ∑ v : W i, (Q.subst H).adjMatrix ℝ ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, v⟩ =
        ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [adjMatrix_apply, subst_adj_mk_same]
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
          ∑ v : W j, (Q.subst H).adjMatrix ℝ ⟨i, u⟩ ⟨j, v⟩ * x ⟨j, v⟩ =
        ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ := by
    have hsplit :
        ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ =
          Q.adjMatrix ℝ i i * ∑ v : W i, x ⟨i, v⟩ +
            ∑ j ∈ Finset.univ.erase i, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hzero : Q.adjMatrix ℝ i i = 0 := by simp [adjMatrix_apply]
    rw [hsplit, hzero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [adjMatrix_apply, subst_adj_mk_of_ne hij]
  rw [hdiag, hoff]

private lemma adjMatrix_mulVec_one_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : G.IsRegularOfDegree r) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (r : ℝ) • 1 := by
  ext v
  have h := G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hr (a := (1 : ℝ)) (v := v)
  simpa [Function.const] using h

/-- Every regularity degree `r` of a nonempty finite `r`-regular graph `G` belongs to the
multiset of real roots of `(G.adjMatrix ℝ).charpoly`. -/
theorem isRegularOfDegree_mem_roots_charpoly_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : G.IsRegularOfDegree r) :
    (r : ℝ) ∈ (G.adjMatrix ℝ).charpoly.roots := by
  have hfactor := fiber_symm_charpoly_factor (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))
    (r : ℝ) (adjMatrix_mulVec_one_of_isRegularOfDegree G hr)
  rw [hfactor]
  rw [Polynomial.mem_roots (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (by
    intro h0
    have hnz : (G.adjMatrix ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    rw [hfactor, h0, mul_zero] at hnz
    exact hnz rfl))]
  simp

variable [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]

/-- **Cardoso generalized-join adjacency characteristic polynomial theorem**: for any finite index
graph `Q` and finite nonempty `r i`-regular fiber graphs `H i`,
`charpoly (A(Q.subst H)) * ∏ i, (X - r i) = charpoly (P + √R A(Q) √R) * ∏ i, charpoly (A(H i))`.
-/
theorem charpoly_adjMatrix_subst (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (r : I → ℕ) (hreg : ∀ i, (H i).IsRegularOfDegree (r i)) :
    ((Q.subst H).adjMatrix ℝ).charpoly * ∏ i : I, (Polynomial.X - Polynomial.C (r i : ℝ)) =
      (Q.cardosoAdjQuotient r (fun i ↦ Fintype.card (W i))).charpoly *
        ∏ i : I, ((H i).adjMatrix ℝ).charpoly := by
  let M := (Q.subst H).adjMatrix ℝ
  let QUnsym := Matrix.diagonal (fun i ↦ (r i : ℝ)) +
    Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (Fintype.card (W i) : ℝ))
  have hConstAction : ∀ x ∈ fiberConstSubspace W, ∀ i (u : W i),
      (M *ᵥ x) ⟨i, u⟩ = (QUnsym *ᵥ fun j ↦ x ⟨j, Classical.arbitrary (W j)⟩) i := by
    intro x hx i u
    rw [adjMatrix_subst_mulVec_apply]
    have hfib : (fun v : W i ↦ x ⟨i, v⟩) = x ⟨i, Classical.arbitrary (W i)⟩ • (1 : W i → ℝ) := by
      ext v
      simp [hx i v (Classical.arbitrary (W i))]
    have h1 : ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u =
        (r i : ℝ) * x ⟨i, Classical.arbitrary (W i)⟩ := by
      rw [hfib, Matrix.mulVec_smul, adjMatrix_mulVec_one_of_isRegularOfDegree (H i) (hreg i)]
      simp [mul_comm]
    have h2 : ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ =
        ∑ j : I, (Q.adjMatrix ℝ i j * (Fintype.card (W j) : ℝ)) *
          x ⟨j, Classical.arbitrary (W j)⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ v : W j, x ⟨j, v⟩ =
          (Fintype.card (W j) : ℝ) * x ⟨j, Classical.arbitrary (W j)⟩ := by
        have hc : ∑ v : W j, x ⟨j, v⟩ = ∑ _v : W j, x ⟨j, Classical.arbitrary (W j)⟩ :=
          Finset.sum_congr rfl fun v _ ↦ hx j v (Classical.arbitrary (W j))
        rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcongr]
      ring
    rw [h1, h2, Matrix.mulVec, dotProduct]
    have hdiag_sum :
        (r i : ℝ) * x ⟨i, Classical.arbitrary (W i)⟩ =
          ∑ j : I, (if i = j then (r i : ℝ) else 0) * x ⟨j, Classical.arbitrary (W j)⟩ := by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq]
      simp
    rw [hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [QUnsym, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_diagonal]
    ring
  have hConstInv : ∀ x ∈ fiberConstSubspace W, M.mulVecLin x ∈ fiberConstSubspace W := by
    intro x hx i u v
    simp only [Matrix.mulVecLin_apply, hConstAction x hx]
  have hZeroAction : ∀ x ∈ fiberZeroSumSubspace W, ∀ i (u : W i),
      (M *ᵥ x) ⟨i, u⟩ = ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u := by
    intro x hx i u
    rw [adjMatrix_subst_mulVec_apply]
    have hzero : ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx j, mul_zero]
    rw [hzero, add_zero]
  have hZeroInv : ∀ x ∈ fiberZeroSumSubspace W, M.mulVecLin x ∈ fiberZeroSumSubspace W := by
    intro x hx i
    have hcongr : ∑ u : W i, (M *ᵥ x) ⟨i, u⟩ =
        ∑ u : W i, ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u :=
      Finset.sum_congr rfl fun u _ ↦ hZeroAction x hx i u
    rw [Matrix.mulVecLin_apply, hcongr]
    have h1 : ∑ u : W i, ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u =
        (1 : W i → ℝ) ⬝ᵥ ((H i).adjMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) := by simp [dotProduct]
    rw [h1, ((H i).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      adjMatrix_mulVec_one_of_isRegularOfDegree (H i) (hreg i), dotProduct_smul, smul_eq_mul]
    simpa [dotProduct] using mul_eq_zero_of_right (r i : ℝ) (hx i)
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv).charpoly *
          (M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_fiberConstSubspace_fiberZeroSumSubspace W) hConstInv hZeroInv
  have hConstCharpoly :
      (M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv).charpoly = QUnsym.charpoly := by
    have hconj :
        (fiberConstEquiv W).conj QUnsym.mulVecLin =
          M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        fiberConstEquiv, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (hConstAction x.val x.property i u).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  have hHZeroInv : ∀ i (y : W i → ℝ), y ∈ totalZeroSumSubspace (W i) →
      ((H i).adjMatrix ℝ).mulVecLin y ∈ totalZeroSumSubspace (W i) := fun i y hy ↦ by
    change ∑ u : W i, ((H i).adjMatrix ℝ *ᵥ y) u = 0
    have h1 : ∑ u : W i, ((H i).adjMatrix ℝ *ᵥ y) u =
        (1 : W i → ℝ) ⬝ᵥ ((H i).adjMatrix ℝ *ᵥ y) := by simp [dotProduct]
    rw [h1, ((H i).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      adjMatrix_mulVec_one_of_isRegularOfDegree (H i) (hreg i), dotProduct_smul, smul_eq_mul]
    simpa [dotProduct] using mul_eq_zero_of_right (r i : ℝ) hy
  let fZero : ∀ i : I, Module.End ℝ (totalZeroSumSubspace (W i)) :=
    fun i ↦ ((H i).adjMatrix ℝ).mulVecLin.restrict (p := totalZeroSumSubspace (W i)) (hHZeroInv i)
  have hZeroCharpoly :
      (M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv).charpoly =
        ∏ i : I, (fZero i).charpoly := by
    have hconj :
        (fiberZeroSumEquiv W).conj (LinearMap.pi fun i : I ↦ (fZero i).comp (LinearMap.proj i)) =
          M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        fiberZeroSumEquiv, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply, LinearMap.pi_apply, LinearMap.proj_apply]
      exact (hZeroAction x.val x.property i u).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_piMap fZero]
  have hQUnsym : QUnsym.charpoly =
      (Q.cardosoAdjQuotient r (fun i ↦ Fintype.card (W i))).charpoly :=
    (Q.charpoly_cardosoAdjQuotient r (fun i ↦ Fintype.card (W i))
      (fun i ↦ Fintype.card_pos (α := W i))).symm
  rw [hfactor, hConstCharpoly, hQUnsym, hZeroCharpoly, mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (fiber_symm_charpoly_factor ((H i).adjMatrix ℝ) ((H i).isSymm_adjMatrix (α := ℝ))
    (r i : ℝ) (adjMatrix_mulVec_one_of_isRegularOfDegree (H i) (hreg i))).symm

/-- **Cardoso generalized-join adjacency spectrum theorem**: as multisets of real eigenvalues,
the adjacency spectrum of `Q.subst H` equals the spectrum of `Q.cardosoAdjQuotient r m` plus
`(H i).adjMatrix.charpoly.roots.erase (r i)` summed over `i : I`. -/
theorem roots_charpoly_adjMatrix_subst (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (r : I → ℕ) (hreg : ∀ i, (H i).IsRegularOfDegree (r i)) :
    ((Q.subst H).adjMatrix ℝ).charpoly.roots =
      (Q.cardosoAdjQuotient r (fun i ↦ Fintype.card (W i))).charpoly.roots +
        ∑ i : I, (((H i).adjMatrix ℝ).charpoly.roots.erase (r i : ℝ)) :=
  roots_erase_sum_cancel (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
    (fun _ ↦ (Matrix.charpoly_monic _).ne_zero)
    (fun i ↦ isRegularOfDegree_mem_roots_charpoly_adjMatrix (H i) (hreg i))
    (charpoly_adjMatrix_subst Q H r hreg)

end AdjSpectrum

/-! ### 5. Cardoso Generalized-Join Laplacian Spectral Theorem -/

section LapSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Type*} [∀ i, Fintype (W i)]

/-- Characteristic polynomial of `Q.cardosoLapQuotient N m` equals that of the unsymmetric
quotient `diag(N) - A(Q) * diag(m)` whenever `∀ i, 1 ≤ m i`. -/
theorem charpoly_cardosoLapQuotient (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (N m : I → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (Q.cardosoLapQuotient N m).charpoly =
      (Matrix.diagonal (fun i ↦ (N i : ℝ)) -
        Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ))).charpoly := by
  have h := charpoly_cardoso_conj Q N m hm (-1)
  have h1 :
      Matrix.diagonal (fun i ↦ (N i : ℝ)) +
          (-1 : ℝ) • (Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ))) =
        Matrix.diagonal (fun i ↦ (N i : ℝ)) -
          Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (m i : ℝ)) := by
    simp [sub_eq_add_neg]
  have h2 :
      Matrix.diagonal (fun i ↦ (N i : ℝ)) +
          (-1 : ℝ) • (Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ)) * Q.adjMatrix ℝ *
            Matrix.diagonal (fun i ↦ Real.sqrt (m i : ℝ))) =
        Q.cardosoLapQuotient N m := by
    rw [cardosoLapQuotient_def, sub_eq_add_neg, neg_one_smul]
  rw [h1, h2] at h
  exact h.symm

private lemma lapMatrix_mulVec_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ w : V, if G.Adj v w then x v - x w else 0 := by
  rw [lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [mem_neighborFinset]

private lemma lapMatrix_subst_mulVec_apply (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] [∀ i, DecidableEq (W i)]
    (x : (Σ i : I, W i) → ℝ) (i : I) (u : W i) :
    ((Q.subst H).lapMatrix ℝ *ᵥ x) ⟨i, u⟩ =
      ((H i).lapMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u +
        (Q.neighborCardSum W i : ℝ) * x ⟨i, u⟩ -
        ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ := by
  rw [lapMatrix_mulVec_eq_sum_ite, Fintype.sum_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      ∑ v : W i, (if (Q.subst H).Adj ⟨i, u⟩ ⟨i, v⟩ then x ⟨i, u⟩ - x ⟨i, v⟩ else 0) =
        ((H i).lapMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u := by
    rw [lapMatrix_mulVec_eq_sum_ite]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [subst_adj_mk_same]
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
          ∑ v : W j, (if (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ - x ⟨j, v⟩ else 0) =
        (Q.neighborCardSum W i : ℝ) * x ⟨i, u⟩ -
          ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ := by
    have hsplit :
        ∑ j ∈ Finset.univ.erase i,
            ∑ v : W j, (if (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ - x ⟨j, v⟩ else 0) =
          ∑ j ∈ Finset.univ.erase i,
            (if Q.Adj i j then (Fintype.card (W j) : ℝ) * x ⟨i, u⟩ - ∑ v : W j, x ⟨j, v⟩
              else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hq : Q.Adj i j
      · have hcongr :
            ∑ v : W j,
                (if (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ - x ⟨j, v⟩ else 0) =
              ∑ v : W j, (x ⟨i, u⟩ - x ⟨j, v⟩) :=
          Finset.sum_congr rfl fun v _ ↦ by simp [subst_adj_mk_of_ne hij, hq]
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
      · have hcongr :
            ∑ v : W j,
                (if (Q.subst H).Adj ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ - x ⟨j, v⟩ else 0) =
              ∑ _v : W j, (0 : ℝ) :=
          Finset.sum_congr rfl fun v _ ↦ by simp [subst_adj_mk_of_ne hij, hq]
        rw [hcongr, Finset.sum_const_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    have hN :
        (Q.neighborCardSum W i : ℝ) * x ⟨i, u⟩ =
          ∑ j ∈ Finset.univ.erase i, if Q.Adj i j then (Fintype.card (W j) : ℝ) * x ⟨i, u⟩
            else 0 := by
      rw [neighborCardSum_apply, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset]
      exact ⟨fun h ↦ ⟨Q.ne_of_adj h |>.symm, h⟩, fun h ↦ h.2⟩
    have hA :
        ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ =
          ∑ j ∈ Finset.univ.erase i, if Q.Adj i j then ∑ v : W j, x ⟨j, v⟩ else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hii : Q.adjMatrix ℝ i i = 0 := by simp [adjMatrix_apply]
      rw [hii, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [adjMatrix_apply]
    rw [hsplit, hN, hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hdiag, hoff]
  ring

/-- `0` belongs to the multiset of real roots of `(G.lapMatrix ℝ).charpoly` for every finite
nonempty simple graph `G`. -/
theorem zero_mem_roots_charpoly_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (0 : ℝ) ∈ (G.lapMatrix ℝ).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot]
  refine eval_zero_charpoly_eq_zero_of_mulVec (G.lapMatrix ℝ) (v := 1) (fun h1 ↦ ?_)
    (G.lapMatrix_mulVec_one_eq_zero (R := ℝ))
  have h0 := congrFun h1 (Classical.arbitrary V)
  simp at h0

variable [∀ i, Nonempty (W i)]

/-- `0` belongs to the multiset of real roots of `Q.cardosoLapQuotient` whenever `[Nonempty I]`
and `[∀ i, Nonempty (W i)]`. -/
theorem zero_mem_roots_charpoly_cardosoLapQuotient [Nonempty I]
    (Q : SimpleGraph I) [DecidableRel Q.Adj] :
    (0 : ℝ) ∈
      (Q.cardosoLapQuotient (Q.neighborCardSum W) (fun i ↦ Fintype.card (W i))).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot]
  let v : I → ℝ := fun i ↦ Real.sqrt (Fintype.card (W i) : ℝ)
  refine eval_zero_charpoly_eq_zero_of_mulVec _ (v := v) (fun hv ↦ ?_) ?_
  · have hpos : 0 < v (Classical.arbitrary I) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    exact hpos.ne' (congrFun hv (Classical.arbitrary I))
  · ext i
    simp only [Matrix.mulVec, dotProduct, cardosoLapQuotient_apply, Pi.zero_apply]
    have hmul :
        ∑ j : I,
            ((if i = j then (Q.neighborCardSum W i : ℝ) else 0) -
              Real.sqrt (Fintype.card (W i) : ℝ) * Q.adjMatrix ℝ i j *
                Real.sqrt (Fintype.card (W j) : ℝ)) * v j =
          (Q.neighborCardSum W i : ℝ) * v i -
            v i * ∑ j : I, Q.adjMatrix ℝ i j * (Fintype.card (W j) : ℝ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, v]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq :
          Real.sqrt (Fintype.card (W j) : ℝ) * Real.sqrt (Fintype.card (W j) : ℝ) =
            (Fintype.card (W j) : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card (W j)))
      calc
        Real.sqrt (Fintype.card (W i) : ℝ) * Q.adjMatrix ℝ i j *
            Real.sqrt (Fintype.card (W j) : ℝ) * Real.sqrt (Fintype.card (W j) : ℝ)
            = Real.sqrt (Fintype.card (W i) : ℝ) *
                (Q.adjMatrix ℝ i j *
                  (Real.sqrt (Fintype.card (W j) : ℝ) * Real.sqrt (Fintype.card (W j) : ℝ))) := by
                    ring
        _ = Real.sqrt (Fintype.card (W i) : ℝ) *
              (Q.adjMatrix ℝ i j * (Fintype.card (W j) : ℝ)) := by rw [hsq]
    have hsum_adj :
        ∑ j : I, Q.adjMatrix ℝ i j * (Fintype.card (W j) : ℝ) =
          (Q.neighborCardSum W i : ℝ) := by
      simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, neighborCardSum_apply, Nat.cast_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [mem_neighborFinset]
    rw [hmul, hsum_adj]
    ring

variable [∀ i, DecidableEq (W i)]

/-- **Cardoso generalized-join Laplacian characteristic polynomial theorem**: for any finite index
graph `Q` and finite nonempty fiber graphs `H i` (without requiring regularity of `H i`),
`charpoly (L(Q.subst H)) * ∏ i, (X - N i)` equals
`charpoly (Q_deg - √R A(Q) √R) * ∏ i, (charpoly L(H i)).comp (X - N i)`. -/
theorem charpoly_lapMatrix_subst (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] :
    ((Q.subst H).lapMatrix ℝ).charpoly *
        ∏ i : I, (Polynomial.X - Polynomial.C (Q.neighborCardSum W i : ℝ)) =
      (Q.cardosoLapQuotient (Q.neighborCardSum W) (fun i ↦ Fintype.card (W i))).charpoly *
        ∏ i : I, ((H i).lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Q.neighborCardSum W i : ℝ)) := by
  let M := (Q.subst H).lapMatrix ℝ
  let N := Q.neighborCardSum W
  let QUnsym := Matrix.diagonal (fun i ↦ (N i : ℝ)) -
    Q.adjMatrix ℝ * Matrix.diagonal (fun i ↦ (Fintype.card (W i) : ℝ))
  have hConstAction : ∀ x ∈ fiberConstSubspace W, ∀ i (u : W i),
      (M *ᵥ x) ⟨i, u⟩ = (QUnsym *ᵥ fun j ↦ x ⟨j, Classical.arbitrary (W j)⟩) i := by
    intro x hx i u
    rw [lapMatrix_subst_mulVec_apply Q H]
    have hfib : (fun v : W i ↦ x ⟨i, v⟩) = x ⟨i, Classical.arbitrary (W i)⟩ • (1 : W i → ℝ) := by
      ext v
      simp [hx i v (Classical.arbitrary (W i))]
    have hL0 : ((H i).lapMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u = 0 := by
      rw [hfib, Matrix.mulVec_smul, SimpleGraph.lapMatrix_mulVec_one_eq_zero (G := H i) (R := ℝ)]
      simp
    have h2 : ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ =
        ∑ j : I, (Q.adjMatrix ℝ i j * (Fintype.card (W j) : ℝ)) *
          x ⟨j, Classical.arbitrary (W j)⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ v : W j, x ⟨j, v⟩ =
          (Fintype.card (W j) : ℝ) * x ⟨j, Classical.arbitrary (W j)⟩ := by
        have hc : ∑ v : W j, x ⟨j, v⟩ = ∑ _v : W j, x ⟨j, Classical.arbitrary (W j)⟩ :=
          Finset.sum_congr rfl fun v _ ↦ hx j v (Classical.arbitrary (W j))
        rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcongr]
      ring
    rw [hL0, zero_add, h2, hx i u (Classical.arbitrary (W i))]
    rw [Matrix.mulVec, dotProduct]
    have hdiag_sum :
        (N i : ℝ) * x ⟨i, Classical.arbitrary (W i)⟩ =
          ∑ j : I, (if i = j then (N i : ℝ) else 0) * x ⟨j, Classical.arbitrary (W j)⟩ := by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq]
      simp
    change (N i : ℝ) * x ⟨i, Classical.arbitrary (W i)⟩ - _ = _
    rw [hdiag_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [QUnsym, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_diagonal]
    ring
  have hConstInv : ∀ x ∈ fiberConstSubspace W, M.mulVecLin x ∈ fiberConstSubspace W := by
    intro x hx i u v
    simp only [Matrix.mulVecLin_apply, hConstAction x hx]
  have hZeroAction : ∀ x ∈ fiberZeroSumSubspace W, ∀ i (u : W i),
      (M *ᵥ x) ⟨i, u⟩ =
        (((H i).lapMatrix ℝ + (N i : ℝ) • (1 : Matrix (W i) (W i) ℝ)) *ᵥ
          fun v ↦ x ⟨i, v⟩) u := by
    intro x hx i u
    rw [lapMatrix_subst_mulVec_apply Q H]
    have hzero : ∑ j : I, Q.adjMatrix ℝ i j * ∑ v : W j, x ⟨j, v⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx j, mul_zero]
    rw [hzero, sub_zero]
    simp only [N, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hZeroInv : ∀ x ∈ fiberZeroSumSubspace W, M.mulVecLin x ∈ fiberZeroSumSubspace W := by
    intro x hx i
    have hcongr : ∑ u : W i, (M *ᵥ x) ⟨i, u⟩ =
        ∑ u : W i,
          (((H i).lapMatrix ℝ + (N i : ℝ) • (1 : Matrix (W i) (W i) ℝ)) *ᵥ
            fun v ↦ x ⟨i, v⟩) u :=
      Finset.sum_congr rfl fun u _ ↦ hZeroAction x hx i u
    rw [Matrix.mulVecLin_apply, hcongr]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx i, mul_zero,
      add_zero]
    have h1 : ∑ u : W i, ((H i).lapMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) u =
        (1 : W i → ℝ) ⬝ᵥ ((H i).lapMatrix ℝ *ᵥ fun v ↦ x ⟨i, v⟩) := by simp [dotProduct]
    rw [h1, ((H i).isSymm_lapMatrix (R := ℝ)).dotProduct_mulVec_comm,
      SimpleGraph.lapMatrix_mulVec_one_eq_zero (G := H i) (R := ℝ), dotProduct_zero]
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv).charpoly *
          (M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_fiberConstSubspace_fiberZeroSumSubspace W) hConstInv hZeroInv
  have hConstCharpoly :
      (M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv).charpoly = QUnsym.charpoly := by
    have hconj :
        (fiberConstEquiv W).conj QUnsym.mulVecLin =
          M.mulVecLin.restrict (p := fiberConstSubspace W) hConstInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        fiberConstEquiv, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (hConstAction x.val x.property i u).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  let Li (i : I) : Matrix (W i) (W i) ℝ :=
    (H i).lapMatrix ℝ + (N i : ℝ) • (1 : Matrix (W i) (W i) ℝ)
  have hLi_symm (i : I) : (Li i).IsSymm :=
    ((H i).isSymm_lapMatrix (R := ℝ)).add (Matrix.isSymm_one.smul _)
  have hLi_one (i : I) : Li i *ᵥ (1 : W i → ℝ) = (N i : ℝ) • 1 := by
    simp only [Li, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      SimpleGraph.lapMatrix_mulVec_one_eq_zero (G := H i) (R := ℝ), zero_add]
  have hLiZeroInv : ∀ i (y : W i → ℝ), y ∈ totalZeroSumSubspace (W i) →
      (Li i).mulVecLin y ∈ totalZeroSumSubspace (W i) := fun i y hy ↦ by
    change ∑ u : W i, (Li i *ᵥ y) u = 0
    have h1 : ∑ u : W i, (Li i *ᵥ y) u = (1 : W i → ℝ) ⬝ᵥ (Li i *ᵥ y) := by simp [dotProduct]
    rw [h1, (hLi_symm i).dotProduct_mulVec_comm, hLi_one i, dotProduct_smul, smul_eq_mul]
    simpa [dotProduct] using mul_eq_zero_of_right (N i : ℝ) hy
  let fZero : ∀ i : I, Module.End ℝ (totalZeroSumSubspace (W i)) :=
    fun i ↦ (Li i).mulVecLin.restrict (p := totalZeroSumSubspace (W i)) (hLiZeroInv i)
  have hZeroCharpoly :
      (M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv).charpoly =
        ∏ i : I, (fZero i).charpoly := by
    have hconj :
        (fiberZeroSumEquiv W).conj (LinearMap.pi fun i : I ↦ (fZero i).comp (LinearMap.proj i)) =
          M.mulVecLin.restrict (p := fiberZeroSumSubspace W) hZeroInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        fiberZeroSumEquiv, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply, LinearMap.pi_apply, LinearMap.proj_apply]
      exact (hZeroAction x.val x.property i u).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_piMap fZero]
  have hQUnsym : QUnsym.charpoly =
      (Q.cardosoLapQuotient N (fun i ↦ Fintype.card (W i))).charpoly :=
    (Q.charpoly_cardosoLapQuotient N (fun i ↦ Fintype.card (W i))
      (fun i ↦ Fintype.card_pos (α := W i))).symm
  rw [hfactor, hConstCharpoly, hQUnsym, hZeroCharpoly, mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← charpoly_add_smul_one ((H i).lapMatrix ℝ) (N i : ℝ)]
  exact (fiber_symm_charpoly_factor (Li i) (hLi_symm i) (N i : ℝ) (hLi_one i)).symm

/-- **Cardoso generalized-join Laplacian spectrum theorem**: as multisets of real eigenvalues, the
Laplacian spectrum of `Q.subst H` equals the spectrum of `Q.cardosoLapQuotient N m` plus the
shifted multisets `((H i).lapMatrix.charpoly.roots.erase 0).map (· + N i)` summed over `i : I`.
-/
theorem roots_charpoly_lapMatrix_subst (Q : SimpleGraph I) [DecidableRel Q.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] :
    ((Q.subst H).lapMatrix ℝ).charpoly.roots =
      (Q.cardosoLapQuotient (Q.neighborCardSum W) (fun i ↦ Fintype.card (W i))).charpoly.roots +
        ∑ i : I,
          ((((H i).lapMatrix ℝ).charpoly.roots.erase 0).map
            (· + (Q.neighborCardSum W i : ℝ))) := by
  have hzero (i : I) :
      (Q.neighborCardSum W i : ℝ) ∈
        (((H i).lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Q.neighborCardSum W i : ℝ))).roots := by
    rw [roots_charpoly_comp_X_sub_C_of_isHermitian ((H i).isHermitian_lapMatrix (R := ℝ))]
    simpa using Multiset.mem_map_of_mem (· + (Q.neighborCardSum W i : ℝ))
      (zero_mem_roots_charpoly_lapMatrix (H i))
  have hP_ne (i : I) :
      ((H i).lapMatrix ℝ).charpoly.comp
          (Polynomial.X - Polynomial.C (Q.neighborCardSum W i : ℝ)) ≠ 0 := by
    rw [← charpoly_add_smul_one]
    exact (Matrix.charpoly_monic _).ne_zero
  have hres := roots_erase_sum_cancel (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_monic _).ne_zero hP_ne hzero (charpoly_lapMatrix_subst Q H)
  rw [hres]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [roots_charpoly_comp_X_sub_C_of_isHermitian ((H i).isHermitian_lapMatrix (R := ℝ))]
  let f : ℝ → ℝ := fun x ↦ x + (Q.neighborCardSum W i : ℝ)
  have hinj : Function.Injective f := fun _ _ hab ↦ add_right_cancel hab
  have hf0 : f 0 = (Q.neighborCardSum W i : ℝ) := zero_add _
  rw [← hf0]
  simpa [f] using multiset_erase_map_of_injective hinj ((H i).lapMatrix ℝ).charpoly.roots 0

end LapSpectrum

/-! ### 6. Sharpness and Concrete Witnesses -/

section Witnesses

/-- For `K_3` with `1`-vertex edgeless fibers, `cardosoLapQuotient` coincides with the singular
Laplacian `L(K_3)` and has determinant `0`. -/
theorem det_cardosoLapQuotient_completeGraph_fin_three_fin_one :
    ((completeGraph (Fin 3)).cardosoLapQuotient
      ((completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1)) (fun _ ↦ 1)).det = 0 := by
  have h0 := zero_mem_roots_charpoly_cardosoLapQuotient (W := fun _ : Fin 3 ↦ Fin 1)
    (completeGraph (Fin 3))
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] at h0
  let M := (completeGraph (Fin 3)).cardosoLapQuotient
    ((completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1)) (fun _ ↦ 1)
  have hev : M.charpoly.eval 0 = (-1 : ℝ) ^ 3 * M.det := by
    let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom 0
    have hcharm : φ.mapMatrix M.charmatrix = -M := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
      · simp [φ, Matrix.charmatrix_apply_ne _ _ _ hij]
    change φ M.charpoly = _
    rw [Matrix.charpoly, RingHom.map_det, hcharm, Matrix.det_neg, Fintype.card_fin]
  have h0' : M.charpoly.eval 0 = 0 := h0
  rw [hev] at h0'
  exact (mul_eq_zero.mp h0').resolve_left (by norm_num)

/-- With the wrong `+` sign in Cardoso's Laplacian quotient on `K_3` with `1`-vertex fibers,
`diag(N) + √R * A(K_3) * √R` has determinant `4 ≠ 0` and therefore cannot match `σ_L(K_3)`
(which always contains `0`). -/
theorem det_add_cardosoLapQuotient_completeGraph_fin_three_fin_one_ne_zero :
    (Matrix.diagonal (fun i : Fin 3 ↦
        (((completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1) i : ℕ) : ℝ)) +
      Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ)) *
        (completeGraph (Fin 3)).adjMatrix ℝ *
        Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ))).det = 4 := by
  have hN : ∀ i : Fin 3, (completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1) i = 2 := by
    intro i
    fin_cases i <;> decide
  have hdiag1 : Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hmat :
      Matrix.diagonal (fun i : Fin 3 ↦
          (((completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1) i : ℕ) : ℝ)) +
        Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ)) *
          (completeGraph (Fin 3)).adjMatrix ℝ *
          Matrix.diagonal (fun _ : Fin 3 ↦ Real.sqrt (1 : ℝ)) =
        Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else 1 := by
    rw [hdiag1, Matrix.one_mul, Matrix.mul_one]
    ext i j
    have hNi : (((completeGraph (Fin 3)).neighborCardSum (fun _ ↦ Fin 1) i : ℕ) : ℝ) = 2 := by
      rw [hN i]; norm_num
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, hNi, adjMatrix_apply,
        completeGraph_eq_top, top_adj, ne_eq, not_true_eq_false, ↓reduceIte, add_zero,
        Matrix.of_apply]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, adjMatrix_apply,
        completeGraph_eq_top, top_adj, ne_eq, hij, not_false_eq_true, ↓reduceIte, Matrix.of_apply]
  rw [hmat, Matrix.det_fin_three]
  norm_num

/-- Non-uniform regular fiber witness for `SimpleGraph.charpoly_adjMatrix_subst`: substituting `K_2`
and `K̄_2` into `K_2` gives `charpoly (A(K_2.subst (K_2, K̄_2))) = (X^2 - X - 4) * X * (X + 1)`.
-/
theorem charpoly_adjMatrix_subst_bool_complete_bot :
    let _decH : ∀ b : Bool, DecidableRel ((Bool.rec ⊤ ⊥ : Bool → SimpleGraph (Fin 2)) b).Adj :=
      Bool.rec inferInstance inferInstance
    (((completeGraph Bool).subst
      (Bool.rec ⊤ ⊥ : Bool → SimpleGraph (Fin 2))).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4) * Polynomial.X * (Polynomial.X + 1) := by
  let _decH : ∀ b : Bool, DecidableRel ((Bool.rec ⊤ ⊥ : Bool → SimpleGraph (Fin 2)) b).Adj :=
    Bool.rec inferInstance inferInstance
  let Q : SimpleGraph Bool := completeGraph Bool
  let H : Bool → SimpleGraph (Fin 2) := Bool.rec ⊤ ⊥
  let r : Bool → ℕ := Bool.rec 1 0
  have hcp := @charpoly_adjMatrix_subst _ _ _ _ _ _ _ Q _ H (Bool.rec inferInstance inferInstance) r
    (fun b ↦ by cases b <;> intro x <;> fin_cases x <;> decide)
  have hQ_cp :
      (Q.cardosoAdjQuotient r (fun _ ↦ Fintype.card (Fin 2))).charpoly =
        Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4 := by
    rw [charpoly_cardosoAdjQuotient Q r _ (fun _ ↦ by simp)]
    let e : Bool ≃ Fin 2 :=
      ⟨fun b ↦ if b then 1 else 0, fun i ↦ decide (i = 1),
        fun b ↦ by cases b <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    let M : Matrix Bool Bool ℝ :=
      Matrix.diagonal (fun b ↦ Nat.cast (r b)) +
        Q.adjMatrix ℝ * Matrix.diagonal (fun _ : Bool ↦ (Fintype.card (Fin 2) : ℝ))
    have hM_re :
        Matrix.reindex e e M =
          Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else
            if i = j then 0 else 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, r, Q, e, Matrix.mul_apply, completeGraph_eq_top]
    rw [← Matrix.charpoly_reindex e M, hM_re, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply]
    norm_num
    rw [← map_mul Polynomial.C 2 2]
    norm_num
    ring
  have hH_false :
      ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), adjMatrix_apply]
    norm_num
    ring
  have hH_true : ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), adjMatrix_apply]
    norm_num
    ring
  have hprod_lin :
      (∏ b : Bool, (Polynomial.X - Polynomial.C (Nat.cast (r b)))) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X := by
    rw [Fintype.prod_bool]
    simp [r]
    ring
  have hprod_H :
      (∏ b : Bool,
        (@SimpleGraph.adjMatrix ℝ (Fin 2) (H b)
          ((Bool.rec inferInstance inferInstance :
            ∀ b : Bool, DecidableRel (H b).Adj) b)).charpoly) =
        (Polynomial.X - 1) * Polynomial.X ^ 2 * (Polynomial.X + 1) := by
    rw [Fintype.prod_bool]
    dsimp only [H]
    rw [hH_false, hH_true]
    ring
  rw [hQ_cp, hprod_lin, hprod_H] at hcp
  have hne : ((Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ)) Polynomial.X_ne_zero
  change (((completeGraph Bool).subst
    (Bool.rec ⊤ ⊥ : Bool → SimpleGraph (Fin 2))).adjMatrix ℝ).charpoly = _
  apply mul_right_cancel₀ hne
  have hcp' :
      (((completeGraph Bool).subst
        (Bool.rec ⊤ ⊥ : Bool → SimpleGraph (Fin 2))).adjMatrix ℝ).charpoly *
        ((Polynomial.X - Polynomial.C (1 : ℝ)) * Polynomial.X) =
      (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4) *
        ((Polynomial.X - 1) * Polynomial.X ^ 2 * (Polynomial.X + 1)) := by
    convert hcp using 4
  rw [hcp']
  simp only [map_one]
  ring

end Witnesses

end SimpleGraph
