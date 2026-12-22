/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

import Mathlib.Data.Nat.Factorial.Cast

/-!
# Directed Hypergraphs, Block Adjacency Tensors, and B-Uniform Reduction Tensors

Foundational Layer 3 theory of Gallo–Longo–Pallottino–Nguyen directed hypergraphs,
block-transposition and block-symmetry for higher-order hypermatrices, block adjacency tensors with
exact reversal–transposition duality, B-uniform reduction tensors with exact combinatorial
multiplicity and contraction formulas, Perron–Frobenius uniqueness, and concrete witnesses.

## Main declarations

- `DirectedHyperedge`, `DirectedHyperedge.size`, `DirectedHyperedge.reverse`,
  `DirectedHyperedge.reverseEquiv`, `DirectedHyperedge.IsBHyperedge`,
  `DirectedHyperedge.IsFHyperedge`.
- `DirectedHypergraph`, `DirectedHypergraph.reverse`, `DirectedHypergraph.IsBHypergraph`,
  `DirectedHypergraph.IsFHypergraph`, `DirectedHypergraph.IsUniform`,
  `DirectedHypergraph.IsTailUniform`, `DirectedHypergraph.IsHeadUniform`.
- `Hypermatrix.blockSwapEquiv`, `Hypermatrix.blockSwapPerm`, `Hypermatrix.blockTranspose`,
  `Hypermatrix.IsBlockSymmetric`, `Hypermatrix.IsBlockSymmetric.blockTranspose`,
  `Hypermatrix.IsSymmetric.isBlockSymmetric`, `Hypermatrix.eval_blockTranspose`.
- `DirectedHypergraph.blockAdjTensor`, `DirectedHypergraph.blockAdjTensor_eq_one_iff`,
  `DirectedHypergraph.blockAdjTensor_eq_zero_iff`, `DirectedHypergraph.isNonneg_blockAdjTensor`,
  `DirectedHypergraph.isBlockSymmetric_blockAdjTensor`,
  `DirectedHypergraph.blockTranspose_blockAdjTensor`.
- `DirectedHypergraph.headTailIndex`, `DirectedHypergraph.bUniformReductionTensor`,
  `DirectedHypergraph.isNonneg_bUniformReductionTensor`,
  `DirectedHypergraph.bUniformReductionTensor_cons_of_not_injective`,
  `DirectedHypergraph.bUniformReductionTensor_cons_of_injective`,
  `DirectedHypergraph.contract_bUniformReductionTensor_apply`,
  `DirectedHypergraph.existsUnique_isEigenvector_bUniformReductionTensor`.
- `DirectedHypergraph.mixedFinThree`, `DirectedHypergraph.mixedFinThree_properties`,
  `DirectedHypergraph.tailUniformFinFour`, `DirectedHypergraph.tailUniformFinFour_properties`.

## References

* Gonzalo Contreras-Aso, Regino Criado, Miguel Romance, *Beyond directed hypergraphs:
  heterogeneous hypergraphs and spectral centralities*, arXiv:2403.11825 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### Section 1: Directed hyperedges and directed hypergraphs -/

/-- A Gallo–Longo–Pallottino–Nguyen directed hyperedge on vertex type `V`, consisting of disjoint
nonempty finite sets `tail` and `head`. -/
@[ext]
structure DirectedHyperedge (V : Type*) where
  /-- The nonempty finite tail (source) vertex set of the directed hyperedge. -/
  tail : Finset V
  /-- The nonempty finite head (target) vertex set of the directed hyperedge. -/
  head : Finset V
  /-- The tail vertex set is nonempty. -/
  tail_nonempty : tail.Nonempty
  /-- The head vertex set is nonempty. -/
  head_nonempty : head.Nonempty
  /-- The tail and head vertex sets are disjoint. -/
  disjoint : Disjoint tail head

namespace DirectedHyperedge
variable {V : Type*}

/-- The total cardinality `|tail| + |head|` of a directed hyperedge. -/
def size (e : DirectedHyperedge V) : ℕ := e.tail.card + e.head.card

theorem size_def (e : DirectedHyperedge V) : e.size = e.tail.card + e.head.card := rfl

/-- The reversal of a directed hyperedge, swapping its tail and head vertex sets. -/
def reverse (e : DirectedHyperedge V) : DirectedHyperedge V :=
  ⟨e.head, e.tail, e.head_nonempty, e.tail_nonempty, e.disjoint.symm⟩

theorem reverse_def (e : DirectedHyperedge V) :
    e.reverse = ⟨e.head, e.tail, e.head_nonempty, e.tail_nonempty, e.disjoint.symm⟩ := rfl

@[simp, grind =] theorem reverse_tail (e : DirectedHyperedge V) : e.reverse.tail = e.head := rfl

@[simp, grind =] theorem reverse_head (e : DirectedHyperedge V) : e.reverse.head = e.tail := rfl

/-- Reversal of a directed hyperedge is involutive. -/
@[simp, grind =] theorem reverse_reverse (e : DirectedHyperedge V) : e.reverse.reverse = e := by
  ext <;> rfl

/-- Reversal preserves the size of a directed hyperedge. -/
@[simp, grind =] theorem size_reverse (e : DirectedHyperedge V) : e.reverse.size = e.size :=
  Nat.add_comm e.head.card e.tail.card

/-- Reversal as a bundled involutive self-equivalence on `DirectedHyperedge V`. -/
def reverseEquiv : DirectedHyperedge V ≃ DirectedHyperedge V where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

theorem reverseEquiv_def :
    (reverseEquiv : DirectedHyperedge V → DirectedHyperedge V) = reverse := rfl

@[simp, grind =] theorem reverseEquiv_apply (e : DirectedHyperedge V) :
    reverseEquiv e = e.reverse := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply (e : DirectedHyperedge V) :
    reverseEquiv.symm e = e.reverse := rfl

@[simp] theorem reverseEquiv_symm : (reverseEquiv (V := V)).symm = reverseEquiv := rfl

/-- A directed hyperedge is a *B-hyperedge* (backward hyperarc) if its head is a singleton. -/
def IsBHyperedge (e : DirectedHyperedge V) : Prop := e.head.card = 1

theorem isBHyperedge_def (e : DirectedHyperedge V) : e.IsBHyperedge = (e.head.card = 1) := rfl

@[simp, grind =] theorem isBHyperedge_iff (e : DirectedHyperedge V) :
    e.IsBHyperedge ↔ e.head.card = 1 := .rfl

/-- A directed hyperedge is an *F-hyperedge* (forward hyperarc) if its tail is a singleton. -/
def IsFHyperedge (e : DirectedHyperedge V) : Prop := e.tail.card = 1

theorem isFHyperedge_def (e : DirectedHyperedge V) : e.IsFHyperedge = (e.tail.card = 1) := rfl

@[simp, grind =] theorem isFHyperedge_iff (e : DirectedHyperedge V) :
    e.IsFHyperedge ↔ e.tail.card = 1 := .rfl

/-- Reversal swaps B-hyperedges and F-hyperedges. -/
theorem isBHyperedge_reverse_iff (e : DirectedHyperedge V) :
    e.reverse.IsBHyperedge ↔ e.IsFHyperedge := .rfl

/-- Reversal swaps F-hyperedges and B-hyperedges. -/
theorem isFHyperedge_reverse_iff (e : DirectedHyperedge V) :
    e.reverse.IsFHyperedge ↔ e.IsBHyperedge := .rfl

end DirectedHyperedge

/-- A directed hypergraph on vertex type `V`, given by its set of directed hyperedges. -/
@[ext]
structure DirectedHypergraph (V : Type*) where
  /-- The set of directed hyperedges of the hypergraph. -/
  edges : Set (DirectedHyperedge V)

namespace DirectedHypergraph
variable {V : Type*}

/-- The reversal of a directed hypergraph, reversing every directed hyperedge. -/
def reverse (H : DirectedHypergraph V) : DirectedHypergraph V :=
  ⟨DirectedHyperedge.reverse ⁻¹' H.edges⟩

theorem reverse_def (H : DirectedHypergraph V) :
    H.reverse = ⟨DirectedHyperedge.reverse ⁻¹' H.edges⟩ := rfl

@[simp, grind =] theorem mem_reverse_iff (H : DirectedHypergraph V) (e : DirectedHyperedge V) :
    e ∈ H.reverse.edges ↔ e.reverse ∈ H.edges := .rfl

/-- Reversal of a directed hypergraph is involutive. -/
@[simp, grind =] theorem reverse_reverse (H : DirectedHypergraph V) : H.reverse.reverse = H := by
  ext e; simp

/-- A directed hypergraph is a *B-hypergraph* if every directed hyperedge is a B-hyperedge. -/
def IsBHypergraph (H : DirectedHypergraph V) : Prop := ∀ e ∈ H.edges, e.IsBHyperedge

theorem isBHypergraph_def (H : DirectedHypergraph V) :
    H.IsBHypergraph = ∀ e ∈ H.edges, e.IsBHyperedge := rfl

@[simp, grind =] theorem isBHypergraph_iff (H : DirectedHypergraph V) :
    H.IsBHypergraph ↔ ∀ e ∈ H.edges, e.IsBHyperedge := .rfl

/-- A directed hypergraph is an *F-hypergraph* if every directed hyperedge is an F-hyperedge. -/
def IsFHypergraph (H : DirectedHypergraph V) : Prop := ∀ e ∈ H.edges, e.IsFHyperedge

theorem isFHypergraph_def (H : DirectedHypergraph V) :
    H.IsFHypergraph = ∀ e ∈ H.edges, e.IsFHyperedge := rfl

@[simp, grind =] theorem isFHypergraph_iff (H : DirectedHypergraph V) :
    H.IsFHypergraph ↔ ∀ e ∈ H.edges, e.IsFHyperedge := .rfl

/-- A directed hypergraph is *`k`-uniform* if every directed hyperedge has total size `k`. -/
def IsUniform (H : DirectedHypergraph V) (k : ℕ) : Prop := ∀ e ∈ H.edges, e.size = k

theorem isUniform_def (H : DirectedHypergraph V) (k : ℕ) :
    H.IsUniform k = ∀ e ∈ H.edges, e.size = k := rfl

@[simp, grind =] theorem isUniform_iff (H : DirectedHypergraph V) (k : ℕ) :
    H.IsUniform k ↔ ∀ e ∈ H.edges, e.size = k := .rfl

/-- A directed hypergraph is *`m`-tail-uniform* if every directed hyperedge has tail size `m`. -/
def IsTailUniform (H : DirectedHypergraph V) (m : ℕ) : Prop := ∀ e ∈ H.edges, e.tail.card = m

theorem isTailUniform_def (H : DirectedHypergraph V) (m : ℕ) :
    H.IsTailUniform m = ∀ e ∈ H.edges, e.tail.card = m := rfl

@[simp, grind =] theorem isTailUniform_iff (H : DirectedHypergraph V) (m : ℕ) :
    H.IsTailUniform m ↔ ∀ e ∈ H.edges, e.tail.card = m := .rfl

/-- A directed hypergraph is *`m`-head-uniform* if every directed hyperedge has head size `m`. -/
def IsHeadUniform (H : DirectedHypergraph V) (m : ℕ) : Prop := ∀ e ∈ H.edges, e.head.card = m

theorem isHeadUniform_def (H : DirectedHypergraph V) (m : ℕ) :
    H.IsHeadUniform m = ∀ e ∈ H.edges, e.head.card = m := rfl

@[simp, grind =] theorem isHeadUniform_iff (H : DirectedHypergraph V) (m : ℕ) :
    H.IsHeadUniform m ↔ ∀ e ∈ H.edges, e.head.card = m := .rfl

/-- Reversal swaps B-hypergraphs and F-hypergraphs. -/
theorem isBHypergraph_reverse_iff (H : DirectedHypergraph V) :
    H.reverse.IsBHypergraph ↔ H.IsFHypergraph :=
  ⟨fun h e he ↦ by simpa using h e.reverse (by simpa using he),
    fun h e he ↦ by simpa using h e.reverse he⟩

/-- Reversal swaps F-hypergraphs and B-hypergraphs. -/
theorem isFHypergraph_reverse_iff (H : DirectedHypergraph V) :
    H.reverse.IsFHypergraph ↔ H.IsBHypergraph :=
  ⟨fun h e he ↦ by simpa using h e.reverse (by simpa using he),
    fun h e he ↦ by simpa using h e.reverse he⟩

/-- Reversal preserves `k`-uniformity. -/
theorem isUniform_reverse_iff (H : DirectedHypergraph V) (k : ℕ) :
    H.reverse.IsUniform k ↔ H.IsUniform k :=
  ⟨fun h e he ↦ by simpa using h e.reverse (by simpa using he),
    fun h e he ↦ by simpa using h e.reverse he⟩

/-- Reversal swaps tail-uniformity and head-uniformity. -/
theorem isTailUniform_reverse_iff (H : DirectedHypergraph V) (m : ℕ) :
    H.reverse.IsTailUniform m ↔ H.IsHeadUniform m :=
  ⟨fun h e he ↦ by simpa using h e.reverse (by simpa using he),
    fun h e he ↦ by simpa using h e.reverse he⟩

/-- Reversal swaps head-uniformity and tail-uniformity. -/
theorem isHeadUniform_reverse_iff (H : DirectedHypergraph V) (m : ℕ) :
    H.reverse.IsHeadUniform m ↔ H.IsTailUniform m :=
  ⟨fun h e he ↦ by simpa using h e.reverse (by simpa using he),
    fun h e he ↦ by simpa using h e.reverse he⟩

end DirectedHypergraph

/-! ### Section 2: Block-swap equivalence, block-transposition, and block symmetry -/

namespace Hypermatrix
section BlockSwapAndTranspose

/-- The canonical block-swap bijection `Fin (a + b) ≃ Fin (b + a)` mapping `Fin.castAdd b i` to
`Fin.natAdd b i` and `Fin.natAdd a j` to `Fin.castAdd a j`. -/
def blockSwapEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv

theorem blockSwapEquiv_def (a b : ℕ) :
    blockSwapEquiv a b =
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv := rfl

@[simp, grind =] theorem blockSwapEquiv_castAdd (a b : ℕ) (i : Fin a) :
    blockSwapEquiv a b (Fin.castAdd b i) = Fin.natAdd b i := by
  simp [blockSwapEquiv_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

@[simp, grind =] theorem blockSwapEquiv_natAdd (a b : ℕ) (j : Fin b) :
    blockSwapEquiv a b (Fin.natAdd a j) = Fin.castAdd a j := by
  simp [blockSwapEquiv_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

/-- The inverse of `blockSwapEquiv a b` is `blockSwapEquiv b a`. -/
@[simp, grind =] theorem blockSwapEquiv_symm (a b : ℕ) :
    (blockSwapEquiv a b).symm = blockSwapEquiv b a := by
  refine Equiv.ext fun k ↦ Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
  · rw [Equiv.symm_apply_eq, blockSwapEquiv_castAdd, blockSwapEquiv_natAdd]
  · rw [Equiv.symm_apply_eq, blockSwapEquiv_natAdd, blockSwapEquiv_castAdd]

private lemma blockSwapEquiv_blockSwapEquiv (a b : ℕ) (k : Fin (a + b)) :
    blockSwapEquiv b a (blockSwapEquiv a b k) = k := by
  rw [← blockSwapEquiv_symm a b, Equiv.symm_apply_apply]

/-- The block-swap permutation on `Fin (a + b)` obtained by composing `blockSwapEquiv a b` with
`finCongr (Nat.add_comm b a)`. -/
def blockSwapPerm (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  (blockSwapEquiv a b).trans (finCongr (Nat.add_comm b a))

theorem blockSwapPerm_def (a b : ℕ) :
    blockSwapPerm a b = (blockSwapEquiv a b).trans (finCongr (Nat.add_comm b a)) := rfl

@[simp, grind =] theorem blockSwapPerm_castAdd (a b : ℕ) (i : Fin a) :
    blockSwapPerm a b (Fin.castAdd b i) = finCongr (Nat.add_comm b a) (Fin.natAdd b i) := by
  simp [blockSwapPerm_def]

@[simp, grind =] theorem blockSwapPerm_natAdd (a b : ℕ) (j : Fin b) :
    blockSwapPerm a b (Fin.natAdd a j) = finCongr (Nat.add_comm b a) (Fin.castAdd a j) := by
  simp [blockSwapPerm_def]

@[simp, grind =] theorem blockSwapPerm_symm_apply (a b : ℕ) (k : Fin (a + b)) :
    (blockSwapPerm a b).symm k = blockSwapEquiv b a (finCongr (Nat.add_comm a b) k) := by
  simp [blockSwapPerm_def]

/-- The `(a, b)`-block transpose of an order-`(a + b)` hypermatrix `T`, yielding an order-`(b + a)`
hypermatrix `(blockTranspose a b T) m = T (m ∘ blockSwapEquiv a b)`. -/
def blockTranspose {V R : Type*} (a b : ℕ) (T : Hypermatrix (a + b) V R) :
    Hypermatrix (b + a) V R := fun m ↦ T (m ∘ blockSwapEquiv a b)

theorem blockTranspose_def {V R : Type*} (a b : ℕ) (T : Hypermatrix (a + b) V R) :
    blockTranspose a b T = fun m ↦ T (m ∘ blockSwapEquiv a b) := rfl

@[simp, grind =] theorem blockTranspose_apply {V R : Type*} (a b : ℕ)
    (T : Hypermatrix (a + b) V R) (m : Fin (b + a) → V) :
    blockTranspose a b T m = T (m ∘ blockSwapEquiv a b) := rfl

/-- Applying `(b, a)`-block transposition after `(a, b)`-block transposition recovers `T`. -/
@[simp, grind =] theorem blockTranspose_blockTranspose {V R : Type*} (a b : ℕ)
    (T : Hypermatrix (a + b) V R) :
    blockTranspose b a (blockTranspose a b T) = T := funext fun m ↦ by
  rw [blockTranspose_apply, blockTranspose_apply]
  exact congrArg T (funext fun k ↦ congrArg m (blockSwapEquiv_blockSwapEquiv a b k))

/-- Block transposition preserves and reflects entrywise nonnegativity. -/
theorem blockTranspose_isNonneg_iff {V R : Type*} [Zero R] [LE R] (a b : ℕ)
    (T : Hypermatrix (a + b) V R) :
    (blockTranspose a b T).IsNonneg ↔ T.IsNonneg := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ h (m ∘ blockSwapEquiv a b)⟩
  have hcomp : (m ∘ blockSwapEquiv b a) ∘ blockSwapEquiv a b = m :=
    funext fun k ↦ congrArg m (blockSwapEquiv_blockSwapEquiv a b k)
  simpa [blockTranspose_apply, hcomp] using h (m ∘ blockSwapEquiv b a)

/-- Block transposition preserves the homogeneous degree-`(a + b)` evaluation form. -/
theorem eval_blockTranspose {V R : Type*} [Fintype V] [CommSemiring R] (a b : ℕ)
    (T : Hypermatrix (a + b) V R) (x : V → R) :
    eval (blockTranspose a b T) x = eval T x := by
  rw [eval_def, eval_def]
  let e : (Fin (b + a) → V) ≃ (Fin (a + b) → V) :=
    { toFun := fun m ↦ m ∘ blockSwapEquiv a b
      invFun := fun m ↦ m ∘ blockSwapEquiv b a
      left_inv := fun m ↦ funext fun k ↦ congrArg m (blockSwapEquiv_blockSwapEquiv b a k)
      right_inv := fun m ↦ funext fun k ↦ congrArg m (blockSwapEquiv_blockSwapEquiv a b k) }
  calc ∑ m : Fin (b + a) → V, blockTranspose a b T m * ∏ j : Fin (b + a), x (m j)
      = ∑ m : Fin (b + a) → V, T (e m) * ∏ j : Fin (a + b), x (e m j) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [blockTranspose_apply]
          exact congrArg (T (m ∘ blockSwapEquiv a b) * ·)
            (Equiv.prod_comp (blockSwapEquiv a b) (x ∘ m)).symm
    _ = ∑ m : Fin (a + b) → V, T m * ∏ j : Fin (a + b), x (m j) :=
          Equiv.sum_comp e (fun m ↦ T m * ∏ j : Fin (a + b), x (m j))

private def blockPerm {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv

private lemma blockPerm_castAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (i : Fin a) : blockPerm σ τ (Fin.castAdd b i) = Fin.castAdd b (σ i) := by
  simp [blockPerm, ← finSumFinEquiv_apply_left]

private lemma blockPerm_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (j : Fin b) : blockPerm σ τ (Fin.natAdd a j) = Fin.natAdd a (τ j) := by
  simp [blockPerm, ← finSumFinEquiv_apply_right]

private lemma blockSwapEquiv_comp_blockPerm {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (k : Fin (a + b)) :
    blockSwapEquiv a b (blockPerm σ τ k) = blockPerm τ σ (blockSwapEquiv a b k) :=
  Fin.addCases (fun _ ↦ by simp [blockPerm_castAdd, blockPerm_natAdd])
    (fun _ ↦ by simp [blockPerm_castAdd, blockPerm_natAdd]) k

/-- An order-`(a + b)` hypermatrix `T` is `(a, b)`-*block-symmetric* if its entries are invariant
under independently permuting the first `a` modes by `σ : Equiv.Perm (Fin a)` and the last `b`
modes by `τ : Equiv.Perm (Fin b)`. -/
def IsBlockSymmetric {V R : Type*} (a b : ℕ) (T : Hypermatrix (a + b) V R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (m : Fin (a + b) → V),
    T (Fin.append (fun i ↦ m (Fin.castAdd b (σ i))) (fun j ↦ m (Fin.natAdd a (τ j)))) = T m

theorem isBlockSymmetric_def {V R : Type*} (a b : ℕ) (T : Hypermatrix (a + b) V R) :
    T.IsBlockSymmetric a b =
      ∀ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (m : Fin (a + b) → V),
        T (Fin.append (fun i ↦ m (Fin.castAdd b (σ i))) (fun j ↦ m (Fin.natAdd a (τ j)))) = T m :=
  rfl

@[simp, grind =] theorem isBlockSymmetric_iff {V R : Type*} (a b : ℕ)
    (T : Hypermatrix (a + b) V R) :
    T.IsBlockSymmetric a b ↔
      ∀ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (m : Fin (a + b) → V),
        T (Fin.append (fun i ↦ m (Fin.castAdd b (σ i))) (fun j ↦ m (Fin.natAdd a (τ j)))) = T m :=
  .rfl

private lemma append_block_eq_comp_blockPerm {a b : ℕ} {V : Type*} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) (m : Fin (a + b) → V) :
    Fin.append (fun i ↦ m (Fin.castAdd b (σ i))) (fun j ↦ m (Fin.natAdd a (τ j))) =
      m ∘ blockPerm σ τ := funext fun k ↦
  Fin.addCases (fun _ ↦ by simp [blockPerm_castAdd]) (fun _ ↦ by simp [blockPerm_natAdd]) k

/-- Block transposition maps `(a, b)`-block-symmetric hypermatrices to `(b, a)`-block-symmetric
hypermatrices. -/
theorem IsBlockSymmetric.blockTranspose {V R : Type*} {a b : ℕ} {T : Hypermatrix (a + b) V R}
    (hT : T.IsBlockSymmetric a b) : (Hypermatrix.blockTranspose a b T).IsBlockSymmetric b a := by
  intro τ σ m
  rw [blockTranspose_apply, blockTranspose_apply, append_block_eq_comp_blockPerm]
  have hcomp : (m ∘ blockPerm τ σ) ∘ blockSwapEquiv a b =
      (m ∘ blockSwapEquiv a b) ∘ blockPerm σ τ :=
    funext fun k ↦ congrArg m (blockSwapEquiv_comp_blockPerm σ τ k).symm
  rw [hcomp, ← append_block_eq_comp_blockPerm]
  exact hT σ τ (m ∘ blockSwapEquiv a b)

/-- Every fully symmetric order-`(a + b)` hypermatrix is `(a, b)`-block-symmetric. -/
theorem IsSymmetric.isBlockSymmetric {V R : Type*} {a b : ℕ} {T : Hypermatrix (a + b) V R}
    (hT : T.IsSymmetric) : T.IsBlockSymmetric a b := fun σ τ m ↦ by
  rw [append_block_eq_comp_blockPerm]; exact (isSymmetric_iff T).mp hT (blockPerm σ τ) m

end BlockSwapAndTranspose
end Hypermatrix

/-! ### Section 3: Block adjacency tensor and exact transposition duality -/

namespace DirectedHypergraph
section BlockAdjTensor
variable {V : Type*}

/-- The `(a, b)`-block adjacency tensor `𝒜_{a,b}(H) : Hypermatrix (a + b) V ℝ` of a directed
hypergraph `H`. It equals `1` on multi-indices whose first `a` coordinates injectively enumerate
the tail of some `e ∈ H.edges` and whose last `b` coordinates injectively enumerate the head of
the same `e`, and `0` otherwise. -/
noncomputable def blockAdjTensor (H : DirectedHypergraph V) (a b : ℕ) :
    Hypermatrix (a + b) V ℝ :=
  fun m ↦ by
    classical
    exact if ∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
        Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i)) = e.tail ∧
        Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
        Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j)) = e.head
      then 1 else 0

theorem blockAdjTensor_def (H : DirectedHypergraph V) (a b : ℕ) :
    H.blockAdjTensor a b = fun m ↦ by
      classical
      exact if ∃ e ∈ H.edges,
          Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
          Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i)) = e.tail ∧
          Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
          Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j)) = e.head
        then 1 else 0 := rfl

@[simp, grind =] theorem blockAdjTensor_apply (H : DirectedHypergraph V) (a b : ℕ)
    (m : Fin (a + b) → V) :
    H.blockAdjTensor a b m = by
      classical
      exact if ∃ e ∈ H.edges,
          Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
          Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i)) = e.tail ∧
          Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
          Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j)) = e.head
        then 1 else 0 := rfl

/-- Exact characterization of entries of `H.blockAdjTensor a b` equal to `1`. -/
theorem blockAdjTensor_eq_one_iff (H : DirectedHypergraph V) (a b : ℕ) (m : Fin (a + b) → V) :
    H.blockAdjTensor a b m = 1 ↔
      ∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
        (by classical exact Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i))) = e.tail ∧
        Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
        (by classical exact Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j))) = e.head := by
  classical
  rw [blockAdjTensor_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ (zero_ne_one h01).elim, fun h' ↦ (h h').elim⟩

/-- Exact characterization of entries of `H.blockAdjTensor a b` equal to `0`. -/
theorem blockAdjTensor_eq_zero_iff (H : DirectedHypergraph V) (a b : ℕ) (m : Fin (a + b) → V) :
    H.blockAdjTensor a b m = 0 ↔
      ¬ ∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
        (by classical exact Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i))) = e.tail ∧
        Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
        (by classical exact Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j))) = e.head := by
  classical
  rw [blockAdjTensor_apply]
  split_ifs with h
  · exact ⟨fun h10 ↦ (one_ne_zero h10).elim, fun hnot ↦ (hnot h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Every block adjacency tensor is entrywise nonnegative. -/
theorem isNonneg_blockAdjTensor (H : DirectedHypergraph V) (a b : ℕ) :
    (H.blockAdjTensor a b).IsNonneg := fun m ↦ by
  classical rw [blockAdjTensor_apply]; split_ifs <;> norm_num

private lemma image_comp_equiv {α β : Type*} [Fintype α] [DecidableEq β]
    (σ : Equiv.Perm α) (f : α → β) :
    Finset.univ.image (fun i : α ↦ f (σ i)) = Finset.univ.image f := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

/-- Every block adjacency tensor `H.blockAdjTensor a b` is `(a, b)`-block-symmetric. -/
theorem isBlockSymmetric_blockAdjTensor (H : DirectedHypergraph V) (a b : ℕ) :
    (H.blockAdjTensor a b).IsBlockSymmetric a b := by
  classical
  intro σ τ m
  rw [blockAdjTensor_apply, blockAdjTensor_apply]
  have hiff :
      (∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦
          Fin.append (fun i' ↦ m (Fin.castAdd b (σ i')))
            (fun j' ↦ m (Fin.natAdd a (τ j'))) (Fin.castAdd b i)) ∧
        Finset.univ.image (fun i : Fin a ↦
          Fin.append (fun i' ↦ m (Fin.castAdd b (σ i')))
            (fun j' ↦ m (Fin.natAdd a (τ j'))) (Fin.castAdd b i)) = e.tail ∧
        Function.Injective (fun j : Fin b ↦
          Fin.append (fun i' ↦ m (Fin.castAdd b (σ i')))
            (fun j' ↦ m (Fin.natAdd a (τ j'))) (Fin.natAdd a j)) ∧
        Finset.univ.image (fun j : Fin b ↦
          Fin.append (fun i' ↦ m (Fin.castAdd b (σ i')))
            (fun j' ↦ m (Fin.natAdd a (τ j'))) (Fin.natAdd a j)) = e.head) ↔
      (∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) ∧
        Finset.univ.image (fun i : Fin a ↦ m (Fin.castAdd b i)) = e.tail ∧
        Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) ∧
        Finset.univ.image (fun j : Fin b ↦ m (Fin.natAdd a j)) = e.head) := by
    simp only [Fin.append_left, Fin.append_right]
    refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
    have hinj1 : Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b (σ i))) ↔
        Function.Injective (fun i : Fin a ↦ m (Fin.castAdd b i)) :=
      σ.injective_comp (f := fun i : Fin a ↦ m (Fin.castAdd b i))
    have hinj2 : Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a (τ j))) ↔
        Function.Injective (fun j : Fin b ↦ m (Fin.natAdd a j)) :=
      τ.injective_comp (f := fun j : Fin b ↦ m (Fin.natAdd a j))
    rw [hinj1, hinj2, image_comp_equiv σ (fun i : Fin a ↦ m (Fin.castAdd b i)),
      image_comp_equiv τ (fun j : Fin b ↦ m (Fin.natAdd a j))]
  simp only [hiff]

/-- **Exact reversal–transposition duality**: the `(a, b)`-block transpose of `H.blockAdjTensor a b`
equals the `(b, a)`-block adjacency tensor of `H.reverse`. -/
theorem blockTranspose_blockAdjTensor (H : DirectedHypergraph V) (a b : ℕ) :
    Hypermatrix.blockTranspose a b (H.blockAdjTensor a b) = H.reverse.blockAdjTensor b a := by
  classical
  funext m
  rw [Hypermatrix.blockTranspose_apply, blockAdjTensor_apply, blockAdjTensor_apply]
  let m' : Fin (a + b) → V := m ∘ Hypermatrix.blockSwapEquiv a b
  have hiff :
      (∃ e ∈ H.edges,
        Function.Injective (fun i : Fin a ↦ m' (Fin.castAdd b i)) ∧
        Finset.univ.image (fun i : Fin a ↦ m' (Fin.castAdd b i)) = e.tail ∧
        Function.Injective (fun j : Fin b ↦ m' (Fin.natAdd a j)) ∧
        Finset.univ.image (fun j : Fin b ↦ m' (Fin.natAdd a j)) = e.head) ↔
      (∃ e ∈ H.reverse.edges,
        Function.Injective (fun j : Fin b ↦ m (Fin.castAdd a j)) ∧
        Finset.univ.image (fun j : Fin b ↦ m (Fin.castAdd a j)) = e.tail ∧
        Function.Injective (fun i : Fin a ↦ m (Fin.natAdd b i)) ∧
        Finset.univ.image (fun i : Fin a ↦ m (Fin.natAdd b i)) = e.head) := by
    simp only [m', Function.comp_apply, Hypermatrix.blockSwapEquiv_castAdd,
      Hypermatrix.blockSwapEquiv_natAdd]
    exact ⟨fun ⟨e, he, hi1, hi2, hj1, hj2⟩ ↦ ⟨e.reverse, by simpa using he, hj1, hj2, hi1, hi2⟩,
      fun ⟨e, he, hj1, hj2, hi1, hi2⟩ ↦ ⟨e.reverse, he, hi1, hi2, hj1, hj2⟩⟩
  simp only [m'] at hiff
  simp only [hiff]

end BlockAdjTensor

/-! ### Section 4: B-uniform reduction tensor, multiplicity, contraction, and Perron–Frobenius -/

section BUniformReduction
variable {V : Type*}

/-- Concatenate a head vertex `j`, `m'` auxiliary head vertices `y : Fin m' → V`, and `mB` tail
vertices `i : Fin mB → V` into a multi-index of order `(m' + 1) + mB`. -/
def headTailIndex (m' mB : ℕ) (j : V) (y : Fin m' → V) (i : Fin mB → V) :
    Fin ((m' + 1) + mB) → V := Fin.append (Fin.cons j y) i

theorem headTailIndex_def (m' mB : ℕ) (j : V) (y : Fin m' → V) (i : Fin mB → V) :
    headTailIndex m' mB j y i = Fin.append (Fin.cons j y) i := rfl

@[simp, grind =] theorem headTailIndex_castAdd_zero (m' mB : ℕ) (j : V) (y : Fin m' → V)
    (i : Fin mB → V) : headTailIndex m' mB j y i (Fin.castAdd mB 0) = j := by
  simp [headTailIndex_def]

@[simp, grind =] theorem headTailIndex_castAdd_succ (m' mB : ℕ) (j : V) (y : Fin m' → V)
    (i : Fin mB → V) (k : Fin m') :
    headTailIndex m' mB j y i (Fin.castAdd mB k.succ) = y k := by simp [headTailIndex_def]

@[simp, grind =] theorem headTailIndex_natAdd (m' mB : ℕ) (j : V) (y : Fin m' → V)
    (i : Fin mB → V) (k : Fin mB) :
    headTailIndex m' mB j y i (Fin.natAdd (m' + 1) k) = i k := by simp [headTailIndex_def]

/-- The B-uniform reduction tensor of order `mB + 1` of a directed hypergraph `H` on a finite
vertex type `V`, summing over head sizes `m = m' + 1 ≤ mF` and marginalizing the `m'` auxiliary
head coordinates weighted by `(m'!)⁻¹`. -/
noncomputable def bUniformReductionTensor [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ) :
    Hypermatrix (mB + 1) V ℝ :=
  fun x ↦ ∑ m' ∈ Finset.range mF, ((m'.factorial : ℝ)⁻¹) *
    ∑ y : Fin m' → V,
      Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
        (headTailIndex m' mB (x 0) y (Fin.tail x))

theorem bUniformReductionTensor_def [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ) :
    H.bUniformReductionTensor mB mF =
      fun x ↦ ∑ m' ∈ Finset.range mF, ((m'.factorial : ℝ)⁻¹) *
        ∑ y : Fin m' → V,
          Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
            (headTailIndex m' mB (x 0) y (Fin.tail x)) := rfl

@[simp, grind =] theorem bUniformReductionTensor_apply [Fintype V] (H : DirectedHypergraph V)
    (mB mF : ℕ) (x : Fin (mB + 1) → V) :
    H.bUniformReductionTensor mB mF x =
      ∑ m' ∈ Finset.range mF, ((m'.factorial : ℝ)⁻¹) *
        ∑ y : Fin m' → V,
          Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
            (headTailIndex m' mB (x 0) y (Fin.tail x)) := rfl

/-- The B-uniform reduction tensor is entrywise nonnegative. -/
theorem isNonneg_bUniformReductionTensor [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ) :
    (H.bUniformReductionTensor mB mF).IsNonneg := fun x ↦ by
  rw [bUniformReductionTensor_apply]
  refine Finset.sum_nonneg fun m' _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ ?_)
  exact (Hypermatrix.blockTranspose_isNonneg_iff mB (m' + 1) _).mpr
    (H.isNonneg_blockAdjTensor mB (m' + 1)) _

private lemma card_injective_image_eq [Fintype V] [DecidableEq V] {k : ℕ} (s : Finset V)
    (hs : s.card = k) :
    (Finset.univ.filter fun y : Fin k → V ↦
      Function.Injective y ∧ Finset.univ.image y = s).card = k.factorial := by
  have heq : (Finset.univ.filter fun y : Fin k → V ↦
      Function.Injective y ∧ Finset.univ.image y = s).card = Fintype.card (Fin k ≃ s) := by
    refine Finset.card_bij
      (fun (y : Fin k → V) hy ↦ Equiv.ofBijective
        (fun a : Fin k ↦ (⟨y a, (Finset.mem_filter.mp hy).2.2 ▸
          Finset.mem_image_of_mem y (Finset.mem_univ a)⟩ : s))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ (Finset.mem_filter.mp hy).2.1 (congrArg Subtype.val h), by simp [hs]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun a ↦ congrArg Subtype.val (Equiv.congr_fun h a))
      (fun e _ ↦ ⟨fun a ↦ (e a : V), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ _ h ↦ e.injective (Subtype.ext h), by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩,
        by ext a; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hs])), Fintype.card_fin]

private lemma injective_cons_and_image_eq_iff [DecidableEq V] {m' : ℕ} {j : V} {y : Fin m' → V}
    {s : Finset V} (hj : j ∈ s) :
    (Function.Injective (Fin.cons j y : Fin (m' + 1) → V) ∧
      Finset.univ.image (Fin.cons j y : Fin (m' + 1) → V) = s) ↔
      (Function.Injective y ∧ Finset.univ.image y = s.erase j) := by
  constructor
  · rintro ⟨hinj, himg⟩
    refine ⟨fun a b h ↦ Fin.succ_injective _ (hinj (by simpa using h)), ?_⟩
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun h ↦ Fin.succ_ne_zero a (hinj (by simpa using h)), ?_⟩
      rw [← himg]; exact Finset.mem_image.mpr ⟨a.succ, Finset.mem_univ _, by simp⟩
    · rintro ⟨hvne, hvs⟩
      rw [← himg] at hvs; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvs
      exact Fin.cases (fun h0 ↦ by simp at h0) (fun a _ ↦ ⟨a, by simp⟩) k hvne
  · rintro ⟨hy_inj, hy_img⟩
    have hj_not : ∀ a : Fin m', y a ≠ j := fun a h ↦
      (Finset.mem_erase.mp (hy_img ▸ Finset.mem_image_of_mem y (Finset.mem_univ a))).1 h
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · refine Fin.cases (fun h ↦ ?_) (fun a' h ↦ ?_) a hab
      · refine Fin.cases (fun _ ↦ rfl) (fun b' hb' ↦ (hj_not b' (by simpa using hb'.symm)).elim) b h
      · refine Fin.cases (fun hb0 ↦ (hj_not a' (by simpa using hb0)).elim)
          (fun b' hb' ↦ congrArg Fin.succ (hy_inj (by simpa using hb'))) b h
    · ext v
      have hmem : v ∈ Finset.univ.image y ↔ v ∈ s.erase j := by rw [hy_img]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at hmem ⊢
      simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, hmem]
      by_cases hv : v = j
      · subst hv; simp [hj]
      · simp [hv, Ne.symm hv]

private lemma finite_directedHyperedge [Finite V] : Finite (DirectedHyperedge V) :=
  Finite.of_injective (fun e : DirectedHyperedge V ↦ (e.tail, e.head))
    fun _ _ h ↦ let ⟨h₁, h₂⟩ := Prod.mk.inj h; DirectedHyperedge.ext h₁ h₂

private lemma sum_blockAdjTensor_headTail [Fintype V] [DecidableEq V] (H : DirectedHypergraph V)
    {mB m' mF : ℕ} (hm' : m' < mF) (j : V) {i : Fin mB → V} (hi : Function.Injective i)
    (Sfin : Finset (DirectedHyperedge V))
    (hS_mem : ∀ e : DirectedHyperedge V, e ∈ Sfin ↔
      e ∈ H.edges ∧ e.tail = Finset.univ.image i ∧ j ∈ e.head ∧ e.head.card ≤ mF) :
    ((m'.factorial : ℝ)⁻¹) * ∑ y : Fin m' → V,
      Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
        (headTailIndex m' mB j y i) =
    ((Sfin.filter fun e ↦ e.head.card = m' + 1).card : ℝ) := by
  have hfact_ne : ((m'.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
  have hL : ∀ y : Fin m' → V,
      (fun k : Fin (m' + 1) ↦ headTailIndex m' mB j y i (Fin.castAdd mB k)) = Fin.cons j y :=
    fun y ↦ funext fun k ↦ Fin.append_left (Fin.cons j y) i k
  have hR : ∀ y : Fin m' → V,
      (fun k : Fin mB ↦ headTailIndex m' mB j y i (Fin.natAdd (m' + 1) k)) = i :=
    fun y ↦ funext fun k ↦ Fin.append_right (Fin.cons j y) i k
  have hy_term : ∀ y : Fin m' → V,
      Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
        (headTailIndex m' mB j y i) =
      ∑ e ∈ Sfin.filter (fun e ↦ e.head.card = m' + 1),
        if Function.Injective y ∧ Finset.univ.image y = e.head.erase j then (1 : ℝ) else 0 := by
    intro y
    rw [blockTranspose_blockAdjTensor]
    by_cases hex : ∃ e ∈ H.edges,
        Function.Injective (Fin.cons j y : Fin (m' + 1) → V) ∧
        Finset.univ.image (Fin.cons j y : Fin (m' + 1) → V) = e.head ∧
        Finset.univ.image i = e.tail
    · obtain ⟨e₀, he₀_mem, hcons_inj, hcons_img, hi_img⟩ := hex
      have hj_e₀ : j ∈ e₀.head := hcons_img ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have hcard_e₀ : e₀.head.card = m' + 1 := by
        rw [← hcons_img, Finset.card_image_of_injective _ hcons_inj, Finset.card_univ,
          Fintype.card_fin]
      have he₀_filt : e₀ ∈ Sfin.filter (fun e ↦ e.head.card = m' + 1) := by
        rw [Finset.mem_filter, hS_mem]
        exact ⟨⟨he₀_mem, hi_img.symm, hj_e₀, by omega⟩, hcard_e₀⟩
      have hy_e₀ := (injective_cons_and_image_eq_iff hj_e₀).mp ⟨hcons_inj, hcons_img⟩
      have hval : H.reverse.blockAdjTensor (m' + 1) mB (headTailIndex m' mB j y i) = 1 := by
        rw [blockAdjTensor_eq_one_iff]
        refine ⟨e₀.reverse, by simpa using he₀_mem, ?_, ?_, ?_, ?_⟩
        · rw [hL y]; exact hcons_inj
        · rw [hL y, DirectedHyperedge.reverse_tail]; convert hcons_img
        · rw [hR y]; exact hi
        · rw [hR y, DirectedHyperedge.reverse_head]; convert hi_img
      rw [hval, Finset.sum_eq_single e₀]
      · simp [hy_e₀]
      · intro e he hne
        refine ite_eq_right_iff.mpr fun hy_e ↦ ?_
        have hmem_e := (hS_mem e).mp (Finset.mem_filter.mp he).1
        have hcons_e := (injective_cons_and_image_eq_iff hmem_e.2.2.1).mpr hy_e
        exact (hne (DirectedHyperedge.ext (hmem_e.2.1.trans hi_img)
          (hcons_e.2.symm.trans hcons_img))).elim
      · exact fun hnot ↦ (hnot he₀_filt).elim
    · have hval : H.reverse.blockAdjTensor (m' + 1) mB (headTailIndex m' mB j y i) = 0 := by
        rw [blockAdjTensor_eq_zero_iff]
        rintro ⟨e, he, h1, h2, _, h4⟩
        rw [hL y] at h1 h2; rw [hR y] at h4
        refine hex ⟨e.reverse, he, h1, ?_, ?_⟩
        · change Finset.univ.image (Fin.cons j y) = e.tail; convert h2
        · change Finset.univ.image i = e.head; convert h4
      rw [hval]; symm
      refine Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hy_e ↦ ?_
      have hmem_e := (hS_mem e).mp (Finset.mem_filter.mp he).1
      have hcons_e := (injective_cons_and_image_eq_iff hmem_e.2.2.1).mpr hy_e
      exact (hex ⟨e, hmem_e.1, hcons_e.1, hcons_e.2, hmem_e.2.1.symm⟩).elim
  simp_rw [hy_term]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ Sfin.filter (fun e ↦ e.head.card = m' + 1),
      (∑ y : Fin m' → V,
        if Function.Injective y ∧ Finset.univ.image y = e.head.erase j then (1 : ℝ) else 0) =
      (m'.factorial : ℝ) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heS, hcard⟩
    have hj_e : j ∈ e.head := (hS_mem e).mp heS |>.2.2.1
    have herase_card : (e.head.erase j).card = m' := by
      rw [Finset.card_erase_of_mem hj_e, hcard, Nat.add_sub_cancel]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_injective_image_eq (e.head.erase j) herase_card]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_comm ((m'.factorial : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hfact_ne, mul_one]

/-- On any multi-index `Fin.cons j i` whose tail `i : Fin mB → V` is not injective, the B-uniform
reduction tensor vanishes. -/
theorem bUniformReductionTensor_cons_of_not_injective [Fintype V] (H : DirectedHypergraph V)
    (mB mF : ℕ) (j : V) {i : Fin mB → V} (hi : ¬ Function.Injective i) :
    H.bUniformReductionTensor mB mF (Fin.cons j i) = 0 := by
  classical
  rw [bUniformReductionTensor_apply]
  refine Finset.sum_eq_zero fun m' _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
  rw [blockTranspose_blockAdjTensor, blockAdjTensor_eq_zero_iff]
  rintro ⟨_, _, _, _, hi', _⟩; exact hi (by simpa [headTailIndex_def] using hi')

/-- **Exact combinatorial multiplicity formula**: for an injective tail tuple `i : Fin mB → V`, the
`(j, i)` entry of `H.bUniformReductionTensor mB mF` equals the number of directed hyperedges
`e ∈ H.edges` with `e.tail = Finset.univ.image i`, `j ∈ e.head`, and `e.head.card ≤ mF`. -/
theorem bUniformReductionTensor_cons_of_injective [Fintype V] (H : DirectedHypergraph V)
    (mB mF : ℕ) (j : V) {i : Fin mB → V} (hi : Function.Injective i) :
    H.bUniformReductionTensor mB mF (Fin.cons j i) =
      (Set.ncard { e ∈ H.edges |
        e.tail = (by classical exact Finset.univ.image i) ∧
        j ∈ e.head ∧ e.head.card ≤ mF } : ℝ) := by
  classical
  let _ : Finite (DirectedHyperedge V) := finite_directedHyperedge
  let S : Set (DirectedHyperedge V) :=
    { e ∈ H.edges | e.tail = Finset.univ.image i ∧ j ∈ e.head ∧ e.head.card ≤ mF }
  let Sfin : Finset (DirectedHyperedge V) := S.toFinite.toFinset
  have hS_mem : ∀ e : DirectedHyperedge V, e ∈ Sfin ↔
      e ∈ H.edges ∧ e.tail = Finset.univ.image i ∧ j ∈ e.head ∧ e.head.card ≤ mF := fun e ↦ by
    rw [Set.Finite.mem_toFinset]; rfl
  rw [bUniformReductionTensor_apply]
  let x : Fin (mB + 1) → V := Fin.cons j i
  have hx0 : x 0 = j := rfl
  have hxt : Fin.tail x = i := funext fun _ ↦ rfl
  have hstep1 :
      ∑ m' ∈ Finset.range mF, ((m'.factorial : ℝ)⁻¹) *
        ∑ y : Fin m' → V,
          Hypermatrix.blockTranspose mB (m' + 1) (H.blockAdjTensor mB (m' + 1))
            (headTailIndex m' mB (x 0) y (Fin.tail x)) =
      ∑ m' ∈ Finset.range mF, ((Sfin.filter fun e ↦ e.head.card = m' + 1).card : ℝ) := by
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    rw [hx0, hxt]; exact sum_blockAdjTensor_headTail H (Finset.mem_range.mp hm') j hi Sfin hS_mem
  have hpart : ∑ m' ∈ Finset.range mF, (Sfin.filter fun e ↦ e.head.card = m' + 1).card =
      Sfin.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
      have hle : e.head.card ≤ mF := (hS_mem e).mp he |>.2.2.2
      have hpos : 0 < e.head.card := Finset.card_pos.mpr e.head_nonempty
      exact ⟨e.head.card - 1, by omega, he, by omega⟩
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun e hea heb ↦ hab ?_
      have ha := (Finset.mem_filter.mp hea).2
      have hb := (Finset.mem_filter.mp heb).2
      omega
  rw [hstep1, ← Nat.cast_sum, hpart, Set.ncard_eq_toFinset_card S S.toFinite]

/-- **Exact contraction formula**: for any `[Fintype V]`, `c : V → ℝ`, and `j : V`, contracting
`H.bUniformReductionTensor mB mF` with `c` at `j` equals `mB!` times the sum of `∏ v ∈ e.tail, c v`
over all `e ∈ H.edges` with `e.tail.card = mB`, `e.head.card ≤ mF`, and `j ∈ e.head`. -/
theorem contract_bUniformReductionTensor_apply [Fintype V] (H : DirectedHypergraph V)
    (mB mF : ℕ) (c : V → ℝ) (j : V) :
    Hypermatrix.contract (H.bUniformReductionTensor mB mF) c j =
      (mB.factorial : ℝ) *
        ∑ᶠ e ∈ { e ∈ H.edges | e.tail.card = mB ∧ e.head.card ≤ mF ∧ j ∈ e.head },
          ∏ v ∈ e.tail, c v := by
  classical
  let _ : Finite (DirectedHyperedge V) := finite_directedHyperedge
  let E : Set (DirectedHyperedge V) :=
    { e ∈ H.edges | e.tail.card = mB ∧ e.head.card ≤ mF ∧ j ∈ e.head }
  let Efin : Finset (DirectedHyperedge V) := E.toFinite.toFinset
  have hE_mem : ∀ e : DirectedHyperedge V, e ∈ Efin ↔
      e ∈ H.edges ∧ e.tail.card = mB ∧ e.head.card ≤ mF ∧ j ∈ e.head := fun e ↦ by
    rw [Set.Finite.mem_toFinset]; rfl
  rw [Hypermatrix.contract_apply_succ, finsum_mem_eq_finite_toFinset_sum _ E.toFinite]
  have hterm : ∀ i : Fin mB → V,
      H.bUniformReductionTensor mB mF (Fin.cons j i) * ∏ k : Fin mB, c (i k) =
      ∑ e ∈ Efin,
        if Function.Injective i ∧ Finset.univ.image i = e.tail then ∏ v ∈ e.tail, c v else 0 := by
    intro i
    by_cases hi : Function.Injective i
    · rw [bUniformReductionTensor_cons_of_injective H mB mF j hi]
      let Si : Set (DirectedHyperedge V) :=
        { e ∈ H.edges | e.tail = Finset.univ.image i ∧ j ∈ e.head ∧ e.head.card ≤ mF }
      let Sifin : Finset (DirectedHyperedge V) := Si.toFinite.toFinset
      have hcard_img : (Finset.univ.image i).card = mB := by
        rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
      have hfilter_eq : Efin.filter (fun e ↦ Function.Injective i ∧ Finset.univ.image i = e.tail) =
          Sifin := by
        ext e; rw [Finset.mem_filter, hE_mem, Set.Finite.mem_toFinset]
        exact ⟨fun ⟨⟨he, _, hle, hj⟩, _, himg⟩ ↦ ⟨he, himg.symm, hj, hle⟩,
          fun ⟨he, htail, hj, hle⟩ ↦ ⟨⟨he, htail ▸ hcard_img, hle, hj⟩, hi, htail.symm⟩⟩
      rw [← Finset.sum_filter, hfilter_eq, Set.ncard_eq_toFinset_card Si Si.toFinite]
      have hconst : ∀ e ∈ Sifin, (∏ v ∈ e.tail, c v) = ∏ k : Fin mB, c (i k) := fun e he ↦ by
        rw [((Set.Finite.mem_toFinset _).mp he).2.1, Finset.prod_image (fun _ _ _ _ h ↦ hi h)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · rw [bUniformReductionTensor_cons_of_not_injective H mB mF j hi, zero_mul]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hi h.1).symm
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_injective_image_eq e.tail ((hE_mem e).mp he).2.1]

/-- **Perron–Frobenius HEC existence and uniqueness**: if `1 ≤ mB` and the Benson connectivity
digraph of `H.bUniformReductionTensor mB mF` is strongly connected on a nonempty finite vertex
type `V`, then `H.bUniformReductionTensor mB mF` admits a unique strictly positive eigenvector on
the nonnegative unit sphere `unitSphereNonneg (mB + 1) V`. -/
theorem existsUnique_isEigenvector_bUniformReductionTensor [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) {mB mF : ℕ} (hmB : 1 ≤ mB)
    (hConn : (H.bUniformReductionTensor mB mF).bensonDigraph.IsStronglyConnected) :
    ∃! x : V → ℝ,
      x ∈ Hypermatrix.unitSphereNonneg (mB + 1) V ∧
      x ∈ Hypermatrix.posOrthant V ∧
      ∃ μ : ℝ, (H.bUniformReductionTensor mB mF).IsEigenvector μ x :=
  Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isNonneg
    (Nat.succ_le_succ hmB) (H.isNonneg_bUniformReductionTensor mB mF)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph
      (Nat.succ_le_succ hmB) hConn)

end BUniformReduction

/-! ### Section 5: Concrete non-degenerate witnesses -/

section Witnesses

/-- A mixed directed hypergraph on `Fin 3` containing a B-hyperedge `({0, 1}, {2})` and an
F-hyperedge `({2}, {0, 1})`, witnessing both hyperarc types and reversal duality. -/
def mixedFinThree : DirectedHypergraph (Fin 3) :=
  ⟨{⟨{0, 1}, {2}, by decide, by decide, by decide⟩,
    ⟨{2}, {0, 1}, by decide, by decide, by decide⟩}⟩

theorem mixedFinThree_def :
    mixedFinThree =
      ⟨{⟨{0, 1}, {2}, by decide, by decide, by decide⟩,
        ⟨{2}, {0, 1}, by decide, by decide, by decide⟩}⟩ := rfl

/-- Verification that `mixedFinThree` is `3`-uniform, self-dual under reversal, and contains both
a B-hyperedge (which is not an F-hyperedge) and an F-hyperedge (which is not a B-hyperedge),
hence is neither a B-hypergraph nor an F-hypergraph. -/
theorem mixedFinThree_properties :
    mixedFinThree.IsUniform 3 ∧ mixedFinThree.reverse = mixedFinThree ∧
      ¬ mixedFinThree.IsBHypergraph ∧ ¬ mixedFinThree.IsFHypergraph ∧
      (∃ e ∈ mixedFinThree.edges, e.IsBHyperedge ∧ ¬ e.IsFHyperedge) ∧
      (∃ e ∈ mixedFinThree.edges, e.IsFHyperedge ∧ ¬ e.IsBHyperedge) := by
  let eB : DirectedHyperedge (Fin 3) := ⟨{0, 1}, {2}, by decide, by decide, by decide⟩
  let eF : DirectedHyperedge (Fin 3) := ⟨{2}, {0, 1}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ mixedFinThree.edges ↔ e = eB ∨ e = eF := fun _ ↦ .rfl
  have hrevB : eB.reverse = eF := by ext <;> rfl
  have hrevF : eF.reverse = eB := by ext <;> rfl
  have hU : mixedFinThree.IsUniform 3 := fun e he ↦ by
    rcases (hmem e).mp he with rfl | rfl <;> decide
  have hSelfRev : mixedFinThree.reverse = mixedFinThree := by
    ext e; rw [mem_reverse_iff, hmem, hmem]
    refine ⟨fun h ↦ h.elim (fun h ↦ .inr (by rw [← e.reverse_reverse, h, hrevB]))
      (fun h ↦ .inl (by rw [← e.reverse_reverse, h, hrevF])),
      fun h ↦ h.elim (fun h ↦ .inr (h ▸ hrevB)) (fun h ↦ .inl (h ▸ hrevF))⟩
  have hB : eB.IsBHyperedge ∧ ¬ eB.IsFHyperedge := by
    rw [DirectedHyperedge.isBHyperedge_iff, DirectedHyperedge.isFHyperedge_iff]; decide
  have hF : eF.IsFHyperedge ∧ ¬ eF.IsBHyperedge := by
    rw [DirectedHyperedge.isFHyperedge_iff, DirectedHyperedge.isBHyperedge_iff]; decide
  exact ⟨hU, hSelfRev, fun h ↦ hF.2 (h eF ((hmem eF).mpr (.inr rfl))),
    fun h ↦ hB.2 (h eB ((hmem eB).mpr (.inl rfl))),
    ⟨eB, (hmem eB).mpr (.inl rfl), hB⟩, ⟨eF, (hmem eF).mpr (.inr rfl), hF⟩⟩

/-- A `2`-tail-uniform directed hypergraph on `Fin 4` containing edges of both head size `1` and
head size `2`: `({0, 1}, {2, 3})`, `({1, 2}, {0})`, `({2, 3}, {1})`, and `({3, 0}, {2})`. -/
def tailUniformFinFour : DirectedHypergraph (Fin 4) :=
  ⟨{⟨{0, 1}, {2, 3}, by decide, by decide, by decide⟩,
    ⟨{1, 2}, {0}, by decide, by decide, by decide⟩,
    ⟨{2, 3}, {1}, by decide, by decide, by decide⟩,
    ⟨{3, 0}, {2}, by decide, by decide, by decide⟩}⟩

theorem tailUniformFinFour_def :
    tailUniformFinFour =
      ⟨{⟨{0, 1}, {2, 3}, by decide, by decide, by decide⟩,
        ⟨{1, 2}, {0}, by decide, by decide, by decide⟩,
        ⟨{2, 3}, {1}, by decide, by decide, by decide⟩,
        ⟨{3, 0}, {2}, by decide, by decide, by decide⟩}⟩ := rfl

private lemma tailUniformFinFour_reduction_pos (j a b : Fin 4) (hab : a ≠ b)
    (e : DirectedHyperedge (Fin 4)) (he : e ∈ tailUniformFinFour.edges)
    (htail : e.tail = {a, b}) (hj : j ∈ e.head) (hcard : e.head.card ≤ 2) :
    0 < tailUniformFinFour.bUniformReductionTensor 2 2 (Fin.cons j ![a, b]) := by
  have hinj : Function.Injective (![a, b] : Fin 2 → Fin 4) := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y
    exacts [rfl, (hab (by simpa using hxy)).elim, (hab (by simpa using hxy.symm)).elim, rfl]
  rw [bUniformReductionTensor_cons_of_injective tailUniformFinFour 2 2 j hinj]
  let _ : Finite (DirectedHyperedge (Fin 4)) := finite_directedHyperedge
  rw [Nat.cast_pos, Set.ncard_pos (Set.toFinite _)]
  refine ⟨e, he, ?_, hj, hcard⟩
  rw [htail]; ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

/-- Joint non-vacuity verification for `tailUniformFinFour`: it is `2`-tail-uniform, contains
directed hyperedges of both head size `1` and head size `2` (so it is neither a B-hypergraph nor
uniform), its `(2, 2)` B-uniform reduction tensor has strongly connected `bensonDigraph`, and
hence it admits a unique strictly positive Perron–Frobenius eigenvector on `unitSphereNonneg 3`. -/
theorem tailUniformFinFour_properties :
    tailUniformFinFour.IsTailUniform 2 ∧
      (∃ e ∈ tailUniformFinFour.edges, e.head.card = 1) ∧
      (∃ e ∈ tailUniformFinFour.edges, e.head.card = 2) ∧
      (tailUniformFinFour.bUniformReductionTensor 2 2).bensonDigraph.IsStronglyConnected ∧
      (∃! x : Fin 4 → ℝ,
        x ∈ Hypermatrix.unitSphereNonneg 3 (Fin 4) ∧
        x ∈ Hypermatrix.posOrthant (Fin 4) ∧
        ∃ μ : ℝ, (tailUniformFinFour.bUniformReductionTensor 2 2).IsEigenvector μ x) := by
  let e0 : DirectedHyperedge (Fin 4) := ⟨{0, 1}, {2, 3}, by decide, by decide, by decide⟩
  let e1 : DirectedHyperedge (Fin 4) := ⟨{1, 2}, {0}, by decide, by decide, by decide⟩
  let e2 : DirectedHyperedge (Fin 4) := ⟨{2, 3}, {1}, by decide, by decide, by decide⟩
  let e3 : DirectedHyperedge (Fin 4) := ⟨{3, 0}, {2}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ tailUniformFinFour.edges ↔ e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3 := fun _ ↦ .rfl
  have hTU : tailUniformFinFour.IsTailUniform 2 := fun e he ↦ by
    rcases (hmem e).mp he with rfl | rfl | rfl | rfl <;> decide
  have hAdj : ∀ u v w : Fin 4, w ≠ v →
      ∀ e ∈ tailUniformFinFour.edges, e.tail = {v, w} → u ∈ e.head → e.head.card ≤ 2 →
      (tailUniformFinFour.bUniformReductionTensor 2 2).bensonDigraph.Adj u v :=
    fun u v w hwv e he htail hu hcard ↦ ⟨Fin.cons u ![v, w],
      tailUniformFinFour_reduction_pos u v w hwv.symm e he htail hu hcard, by omega, rfl, rfl⟩
  have h01 := hAdj 0 1 2 (by decide) e1 ((hmem e1).mpr (.inr (.inl rfl))) (by decide) (by decide)
    (by decide)
  have h12 := hAdj 1 2 3 (by decide) e2 ((hmem e2).mpr (.inr (.inr (.inl rfl)))) (by decide)
    (by decide) (by decide)
  have h23 := hAdj 2 3 0 (by decide) e3 ((hmem e3).mpr (.inr (.inr (.inr rfl)))) (by decide)
    (by decide) (by decide)
  have h30 := hAdj 3 0 1 (by decide) e0 ((hmem e0).mpr (.inl rfl)) (by decide) (by decide)
    (by decide)
  have hConn :
      (tailUniformFinFour.bUniformReductionTensor 2 2).bensonDigraph.IsStronglyConnected := by
    intro u v
    fin_cases u <;> fin_cases v
    exacts [Relation.ReflTransGen.refl, Relation.ReflTransGen.single h01,
      (Relation.ReflTransGen.single h01).tail h12,
      ((Relation.ReflTransGen.single h01).tail h12).tail h23,
      ((Relation.ReflTransGen.single h12).tail h23).tail h30, Relation.ReflTransGen.refl,
      Relation.ReflTransGen.single h12, (Relation.ReflTransGen.single h12).tail h23,
      (Relation.ReflTransGen.single h23).tail h30,
      ((Relation.ReflTransGen.single h23).tail h30).tail h01, Relation.ReflTransGen.refl,
      Relation.ReflTransGen.single h23, Relation.ReflTransGen.single h30,
      (Relation.ReflTransGen.single h30).tail h01,
      ((Relation.ReflTransGen.single h30).tail h01).tail h12, Relation.ReflTransGen.refl]
  exact ⟨hTU, ⟨e1, (hmem e1).mpr (.inr (.inl rfl)), by decide⟩,
    ⟨e0, (hmem e0).mpr (.inl rfl), by decide⟩, hConn,
    tailUniformFinFour.existsUnique_isEigenvector_bUniformReductionTensor (by omega) hConn⟩

end Witnesses
end DirectedHypergraph
