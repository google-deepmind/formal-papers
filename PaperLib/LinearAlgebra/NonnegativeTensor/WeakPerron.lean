/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Mode-Permutation Transposition, Digraph Connectivity, and Weak Perron–Frobenius Theory

Extensions of `PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius` to arbitrary
(non-symmetric) entrywise nonnegative order-`r` hypermatrices over `ℝ` (and arbitrary ordered
scalars where applicable):

1. **Mode-permutation transposition (`Hypermatrix.transposeTensor`)**: general permutation action
   `A.transposeTensor σ m = A (m ∘ σ)` with composition, inverse, involutivity, algebraic
   linearity, symmetry characterization, nonnegativity preservation, complexification compatibility,
   and invariance of homogeneous evaluation `eval`.
2. **Benson matrix and connectivity digraphs**: `Hypermatrix.bensonMatrix`,
   `Hypermatrix.bensonDigraph`, and `Hypermatrix.fghDigraph`, proving `bensonDigraph ≤ fghDigraph`,
   exact equivalence between `IsWeaklyIrreducible` and `fghDigraph.IsStronglyConnected` (`1 ≤ r` on
   arbitrary vertex types), sufficiency of strong connectivity of `bensonDigraph` or `bensonMatrix`
   (`2 ≤ r`), and equality `bensonDigraph = fghDigraph` under tail-mode permutation invariance or
   full symmetry.
3. **Weak Perron–Frobenius theorem for general nonnegative tensors (under standard Lean axioms)**:
   Brouwer fixed-point
   existence on the probability simplex `Hypermatrix.probSimplex` for entrywise strictly positive
   tensors, non-symmetric Collatz–Wielandt eigenvalue identification on `posOrthant`, sequential
   all-ones perturbation compactness for arbitrary nonnegative tensors (`2 ≤ r`), quantitative
   uniform lower bound on sorted coordinates via weak irreducibility, and full weak Perron–Frobenius
   existence, positivity, uniqueness on `unitSphereNonneg`, and strict spectral-radius positivity.
4. **Non-symmetric `Fin 2` witnesses**: strongly connected order-2 non-symmetric witness with
   explicit positive eigenpair, reducible order-2 witness, and order-3 non-symmetric weakly
   irreducible witness whose `bensonDigraph` is not strongly connected.

## Main declarations

- `Hypermatrix.transposeTensor`, `Hypermatrix.transposeTensor_trans`,
  `Hypermatrix.transposeTensor_involutive`, `Hypermatrix.eval_transposeTensor`,
  `Hypermatrix.isSymmetric_iff_forall_transposeTensor_eq`.
- `Hypermatrix.bensonMatrix`, `Hypermatrix.bensonMatrix_nonneg`,
  `Hypermatrix.bensonMatrix_pos_iff`, `Hypermatrix.bensonDigraph`,
  `Hypermatrix.bensonDigraph_adj_iff_bensonMatrix_pos`, `Hypermatrix.fghDigraph`,
  `Hypermatrix.bensonDigraph_le_fghDigraph`,
  `Hypermatrix.isWeaklyIrreducible_iff_isStronglyConnected_fghDigraph`,
  `Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph`,
  `Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonMatrix`,
  `Hypermatrix.bensonDigraph_eq_fghDigraph_of_tailPerm`,
  `Hypermatrix.IsSymmetric.bensonDigraph_eq_fghDigraph`.
- `Hypermatrix.probSimplex`, `Hypermatrix.exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos`,
  `Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg`,
  `Hypermatrix.exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg`,
  `Hypermatrix.isEigenvalue_spectralRadius_of_isNonneg`,
  `Hypermatrix.exists_pos_le_of_isWeaklyIrreducible_of_contract_le`,
  `Hypermatrix.exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible`,
  `Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isNonneg`,
  `Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible_of_isNonneg`.
- `Hypermatrix.finTwoAsymmIrred`, `Hypermatrix.finTwoUpperWitness`,
  `Hypermatrix.finTwoOrderThreeAsymm`.

## References

* Gonzalo Contreras-Aso, Regino Criado, Miguel Romance, *Beyond directed hypergraphs:
  heterogeneous hypergraphs and spectral centralities*, arXiv:2403.11825 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Hypermatrix

/-! ### Section 1: Mode-permutation transposition -/

section TransposeTensor

/-- Mode-permutation transposition of an order-`r` hypermatrix `A` along `σ : Equiv.Perm (Fin r)`:
`(A.transposeTensor σ) m = A (m ∘ σ)`. -/
def transposeTensor {r : ℕ} {V R : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) : Hypermatrix r V R := fun m ↦ A (m ∘ σ)

theorem transposeTensor_def {r : ℕ} {V R : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) : A.transposeTensor σ = fun m ↦ A (m ∘ σ) := rfl

@[simp, grind =] theorem transposeTensor_apply {r : ℕ} {V R : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) (m : Fin r → V) : A.transposeTensor σ m = A (m ∘ σ) := rfl

@[simp] theorem transposeTensor_one {r : ℕ} {V R : Type*} (A : Hypermatrix r V R) :
    A.transposeTensor 1 = A := rfl

/-- Composition law for mode-permutation transposition. -/
theorem transposeTensor_trans {r : ℕ} {V R : Type*} (σ₁ σ₂ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) :
    (A.transposeTensor σ₁).transposeTensor σ₂ = A.transposeTensor (σ₁.trans σ₂) := rfl

@[simp] theorem transposeTensor_symm {r : ℕ} {V R : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) : (A.transposeTensor σ).transposeTensor σ.symm = A := by
  rw [transposeTensor_trans, Equiv.self_trans_symm]; rfl

@[simp] theorem transposeTensor_symm_self {r : ℕ} {V R : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) : (A.transposeTensor σ.symm).transposeTensor σ = A := by
  rw [transposeTensor_trans, Equiv.symm_trans_self]; rfl

/-- Whenever `σ * σ = 1` (for example `Fin.revPerm`), `transposeTensor σ` is involutive. -/
theorem transposeTensor_involutive {r : ℕ} {V R : Type*} {σ : Equiv.Perm (Fin r)}
    (hσ : σ * σ = 1) (A : Hypermatrix r V R) :
    (A.transposeTensor σ).transposeTensor σ = A := by
  rw [transposeTensor_trans]
  have htrans : σ.trans σ = 1 := hσ
  rw [htrans, transposeTensor_one]

@[simp] theorem transposeTensor_zero {r : ℕ} {V R : Type*} [Zero R] (σ : Equiv.Perm (Fin r)) :
    (0 : Hypermatrix r V R).transposeTensor σ = 0 := rfl

@[simp] theorem transposeTensor_add {r : ℕ} {V R : Type*} [Add R] (σ : Equiv.Perm (Fin r))
    (A B : Hypermatrix r V R) :
    (A + B).transposeTensor σ = A.transposeTensor σ + B.transposeTensor σ := rfl

@[simp] theorem transposeTensor_neg {r : ℕ} {V R : Type*} [Neg R] (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V R) : (-A).transposeTensor σ = -A.transposeTensor σ := rfl

@[simp] theorem transposeTensor_sub {r : ℕ} {V R : Type*} [Sub R] (σ : Equiv.Perm (Fin r))
    (A B : Hypermatrix r V R) :
    (A - B).transposeTensor σ = A.transposeTensor σ - B.transposeTensor σ := rfl

@[simp] theorem transposeTensor_smul {r : ℕ} {V R S : Type*} [SMul S R]
    (σ : Equiv.Perm (Fin r)) (c : S) (A : Hypermatrix r V R) :
    (c • A).transposeTensor σ = c • A.transposeTensor σ := rfl

/-- A symmetric hypermatrix is invariant under every mode-permutation transposition. -/
theorem IsSymmetric.transposeTensor_eq {r : ℕ} {V R : Type*} {A : Hypermatrix r V R}
    (hA : A.IsSymmetric) (σ : Equiv.Perm (Fin r)) : A.transposeTensor σ = A :=
  funext fun m ↦ (isSymmetric_iff A).mp hA σ m

/-- Symmetry is equivalent to invariance under all mode-permutation transpositions. -/
theorem isSymmetric_iff_forall_transposeTensor_eq {r : ℕ} {V R : Type*} (A : Hypermatrix r V R) :
    A.IsSymmetric ↔ ∀ σ : Equiv.Perm (Fin r), A.transposeTensor σ = A :=
  ⟨fun h σ ↦ h.transposeTensor_eq σ, fun h σ m ↦ congrFun (h σ) m⟩

/-- Mode-permutation transposition preserves entrywise nonnegativity. -/
theorem IsNonneg.transposeTensor {r : ℕ} {V R : Type*} [Zero R] [LE R]
    {A : Hypermatrix r V R} (hA : A.IsNonneg) (σ : Equiv.Perm (Fin r)) :
    (A.transposeTensor σ).IsNonneg := fun m ↦ (isNonneg_iff A).mp hA (m ∘ σ)

theorem transposeTensor_isNonneg_iff {r : ℕ} {V R : Type*} [Zero R] [LE R]
    (σ : Equiv.Perm (Fin r)) (A : Hypermatrix r V R) :
    (A.transposeTensor σ).IsNonneg ↔ A.IsNonneg := by
  refine ⟨fun h m ↦ ?_, fun h ↦ h.transposeTensor σ⟩
  have hcomp : (m ∘ σ.symm) ∘ σ = m := funext fun j ↦ by simp
  exact hcomp ▸ (isNonneg_iff _).mp h (m ∘ σ.symm)

@[simp] theorem toComplex_transposeTensor {r : ℕ} {V : Type*} (σ : Equiv.Perm (Fin r))
    (A : Hypermatrix r V ℝ) :
    (A.transposeTensor σ).toComplex = A.toComplex.transposeTensor σ := rfl

/-- Mode-permutation transposition preserves the homogeneous degree-`r` evaluation form. -/
theorem eval_transposeTensor {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (σ : Equiv.Perm (Fin r)) (A : Hypermatrix r V R) (x : V → R) :
    eval (A.transposeTensor σ) x = eval A x := by
  rw [eval_def, eval_def]
  let e : (Fin r → V) ≃ (Fin r → V) :=
    { toFun := fun m ↦ m ∘ σ
      invFun := fun m ↦ m ∘ σ.symm
      left_inv := fun m ↦ funext fun j ↦ by simp
      right_inv := fun m ↦ funext fun j ↦ by simp }
  calc ∑ m : Fin r → V, A.transposeTensor σ m * ∏ j : Fin r, x (m j)
      = ∑ m : Fin r → V, A (e m) * ∏ j : Fin r, x (e m j) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [transposeTensor_apply]
          exact congrArg (A (m ∘ σ) * ·) (Equiv.prod_comp σ (x ∘ m)).symm
    _ = ∑ m : Fin r → V, A m * ∏ j : Fin r, x (m j) :=
          Equiv.sum_comp e (fun m ↦ A m * ∏ j : Fin r, x (m j))

end TransposeTensor

/-! ### Section 2: Benson matrix and associated digraphs -/

section BensonAndDigraphs

/-- Benson's projected matrix `M_{ij} = ∑_{t : Fin r' → V} A(i, j, t)` of an order-`r`
hypermatrix `A` (zero when `r ≤ 1`). -/
def bensonMatrix {V R : Type*} [Fintype V] [AddCommMonoid R] :
    {r : ℕ} → Hypermatrix r V R → Matrix V V R
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, A => Matrix.of fun i j ↦ ∑ t : Fin _ → V, A (Fin.cons i (Fin.cons j t))

@[simp] theorem bensonMatrix_zero_order {V R : Type*} [Fintype V] [AddCommMonoid R]
    (A : Hypermatrix 0 V R) : A.bensonMatrix = 0 := rfl

@[simp] theorem bensonMatrix_one_order {V R : Type*} [Fintype V] [AddCommMonoid R]
    (A : Hypermatrix 1 V R) : A.bensonMatrix = 0 := rfl

@[simp, grind =] theorem bensonMatrix_apply_succ_succ {r' : ℕ} {V R : Type*} [Fintype V]
    [AddCommMonoid R] (A : Hypermatrix (r' + 2) V R) (i j : V) :
    A.bensonMatrix i j = ∑ t : Fin r' → V, A (Fin.cons i (Fin.cons j t)) := rfl

theorem bensonMatrix_apply_two {V R : Type*} [Fintype V] [AddCommMonoid R]
    (A : Hypermatrix 2 V R) (i j : V) : A.bensonMatrix i j = A ![i, j] := by
  rw [bensonMatrix_apply_succ_succ, Fintype.sum_unique]; congr 1

/-- Entrywise nonnegativity of `A` implies entrywise nonnegativity of `A.bensonMatrix`. -/
theorem bensonMatrix_nonneg {r : ℕ} {V R : Type*} [Fintype V] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {A : Hypermatrix r V R} (hNonneg : A.IsNonneg) (i j : V) :
    0 ≤ A.bensonMatrix i j := by
  cases r with
  | zero => simp
  | succ r₁ =>
    cases r₁ with
    | zero => simp
    | succ r' =>
      rw [bensonMatrix_apply_succ_succ]
      exact Finset.sum_nonneg fun t _ ↦ (isNonneg_iff A).mp hNonneg _

/-- For a nonnegative order-`(r' + 2)` hypermatrix, `0 < A.bensonMatrix i j` iff some tail tuple
`t : Fin r' → V` satisfies `0 < A (Fin.cons i (Fin.cons j t))`. -/
theorem bensonMatrix_pos_iff {r' : ℕ} {V R : Type*} [Fintype V] [AddCommMonoid R]
    [PartialOrder R] [IsOrderedAddMonoid R] {A : Hypermatrix (r' + 2) V R}
    (hNonneg : A.IsNonneg) (i j : V) :
    0 < A.bensonMatrix i j ↔ ∃ t : Fin r' → V, 0 < A (Fin.cons i (Fin.cons j t)) := by
  rw [bensonMatrix_apply_succ_succ,
    Finset.sum_pos_iff_of_nonneg fun t _ ↦ (isNonneg_iff A).mp hNonneg _]
  simp

/-- Directed graph on `V` formed by the first two modes of strictly positive entries of `A`. -/
def bensonDigraph {r : ℕ} {V R : Type*} [Zero R] [LT R] (A : Hypermatrix r V R) : Digraph V where
  Adj u v := ∃ m : Fin r → V, 0 < A m ∧ ∃ h : 1 < r, m ⟨0, Nat.zero_lt_of_lt h⟩ = u ∧ m ⟨1, h⟩ = v

theorem bensonDigraph_def {r : ℕ} {V R : Type*} [Zero R] [LT R] (A : Hypermatrix r V R) :
    A.bensonDigraph = ⟨fun u v ↦ ∃ m : Fin r → V, 0 < A m ∧
      ∃ h : 1 < r, m ⟨0, Nat.zero_lt_of_lt h⟩ = u ∧ m ⟨1, h⟩ = v⟩ := rfl

@[simp, grind =] theorem bensonDigraph_adj {r : ℕ} {V R : Type*} [Zero R] [LT R]
    (A : Hypermatrix r V R) (u v : V) :
    A.bensonDigraph.Adj u v ↔
      ∃ m : Fin r → V, 0 < A m ∧ ∃ h : 1 < r, m ⟨0, Nat.zero_lt_of_lt h⟩ = u ∧ m ⟨1, h⟩ = v :=
  .rfl

/-- For nonnegative `A` of order `r ≥ 2` on finite `V`, adjacency in `A.bensonDigraph` coincides
with positivity of `A.bensonMatrix`. -/
theorem bensonDigraph_adj_iff_bensonMatrix_pos {r : ℕ} {V R : Type*} [Fintype V]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] (hr : 2 ≤ r)
    {A : Hypermatrix r V R} (hNonneg : A.IsNonneg) (u v : V) :
    A.bensonDigraph.Adj u v ↔ 0 < A.bensonMatrix u v := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [bensonDigraph_adj, bensonMatrix_pos_iff hNonneg]
  refine ⟨fun ⟨m, hm, _, hm0, hm1⟩ ↦ ⟨Fin.tail (Fin.tail m), ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨Fin.cons u (Fin.cons v t), ht, by omega, rfl, rfl⟩⟩
  have hm0' : m 0 = u := hm0
  have hm1' : m (Fin.succ 0) = v := hm1
  have hm_eq : Fin.cons u (Fin.cons v (Fin.tail (Fin.tail m))) = m := by
    funext k; exact Fin.cases hm0'.symm (fun j ↦ Fin.cases hm1'.symm (fun _ ↦ rfl) j) k
  simpa only [hm_eq] using hm

/-- Friedland–Gaubert–Han connectivity digraph on `V`: `(u, v)` is an arc iff some multi-index
`m` with `0 < A m` has `m 0 = u` and `m k = v` for some `0 < k`. -/
def fghDigraph {r : ℕ} {V R : Type*} [Zero R] [LT R] (A : Hypermatrix r V R) : Digraph V where
  Adj u v := ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ = u) ∧
    ∃ k : Fin r, 0 < k.val ∧ m k = v

theorem fghDigraph_def {r : ℕ} {V R : Type*} [Zero R] [LT R] (A : Hypermatrix r V R) :
    A.fghDigraph = ⟨fun u v ↦ ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ = u) ∧
      ∃ k : Fin r, 0 < k.val ∧ m k = v⟩ := rfl

@[simp, grind =] theorem fghDigraph_adj {r : ℕ} {V R : Type*} [Zero R] [LT R]
    (A : Hypermatrix r V R) (u v : V) :
    A.fghDigraph.Adj u v ↔
      ∃ m : Fin r → V, 0 < A m ∧ (∃ h : 0 < r, m ⟨0, h⟩ = u) ∧ ∃ k : Fin r, 0 < k.val ∧ m k = v :=
  .rfl

/-- `bensonDigraph` is always a spanning subdigraph of `fghDigraph`. -/
theorem bensonDigraph_le_fghDigraph {r : ℕ} {V R : Type*} [Zero R] [LT R]
    (A : Hypermatrix r V R) : A.bensonDigraph ≤ A.fghDigraph := by
  rintro u v ⟨m, hm, h1, hm0, hm1⟩
  exact ⟨m, hm, ⟨Nat.zero_lt_of_lt h1, hm0⟩, ⟨⟨1, h1⟩, Nat.zero_lt_one, hm1⟩⟩

/-- For `1 ≤ r` on an arbitrary vertex type `V`, weak irreducibility of `A` is equivalent to
strong connectivity of `A.fghDigraph`. -/
theorem isWeaklyIrreducible_iff_isStronglyConnected_fghDigraph {r : ℕ} {V R : Type*}
    [Zero R] [LT R] (hr : 1 ≤ r) (A : Hypermatrix r V R) :
    A.IsWeaklyIrreducible ↔ A.fghDigraph.IsStronglyConnected := by
  have hr0 : 0 < r := hr
  constructor
  · intro hIrr
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    intro u v
    let I : Set V := { w : V | Relation.ReflTransGen A.fghDigraph.Adj u w }
    by_contra huv
    obtain ⟨m, hm_pos, hm0, j, hj⟩ := (isWeaklyIrreducible_iff_of_pos hr0 A).mp hIrr I
      ⟨u, .refl⟩ fun h ↦ huv (show v ∈ I from h ▸ Set.mem_univ v)
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj ((Fin.ext h0 : j = ⟨0, hr0⟩) ▸ hm0)
    have hadj : A.fghDigraph.Adj (m ⟨0, hr0⟩) (m j) :=
      (fghDigraph_adj A _ _).mpr ⟨m, hm_pos, ⟨hr0, rfl⟩, ⟨j, hj_pos, rfl⟩⟩
    exact hj (Relation.ReflTransGen.tail hm0 hadj)
  · intro hConn
    refine (isWeaklyIrreducible_iff_of_pos hr0 A).mpr fun I hIne hIuniv ↦ ?_
    obtain ⟨u, hu, v, hv, hadj⟩ := hConn.exists_adj_mem_notMem hIne hIuniv
    obtain ⟨m, hm_pos, ⟨h0, hm0⟩, ⟨k, _, hmk⟩⟩ := (fghDigraph_adj A u v).mp hadj
    exact ⟨m, hm_pos, (congrArg m (Fin.ext rfl)).trans hm0 ▸ hu, ⟨k, hmk ▸ hv⟩⟩

/-- Strong connectivity of `A.bensonDigraph` implies weak irreducibility of `A` (`2 ≤ r`). -/
theorem isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph {r : ℕ} {V R : Type*}
    [Zero R] [LT R] (hr : 2 ≤ r) {A : Hypermatrix r V R}
    (hConn : A.bensonDigraph.IsStronglyConnected) : A.IsWeaklyIrreducible :=
  (isWeaklyIrreducible_iff_isStronglyConnected_fghDigraph (by omega) A).mpr
    (hConn.mono (bensonDigraph_le_fghDigraph A))

/-- For nonnegative `A` of order `r ≥ 2` on finite `V`, strong connectivity of the positive
support digraph of `A.bensonMatrix` implies weak irreducibility of `A`. -/
theorem isWeaklyIrreducible_of_isStronglyConnected_bensonMatrix {r : ℕ} {V R : Type*}
    [Fintype V] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] (hr : 2 ≤ r)
    {A : Hypermatrix r V R} (hNonneg : A.IsNonneg)
    (hConn : (⟨fun i j ↦ 0 < A.bensonMatrix i j⟩ : Digraph V).IsStronglyConnected) :
    A.IsWeaklyIrreducible := by
  have hle : (⟨fun i j ↦ 0 < A.bensonMatrix i j⟩ : Digraph V) ≤ A.bensonDigraph :=
    fun u v h ↦ (bensonDigraph_adj_iff_bensonMatrix_pos hr hNonneg u v).mpr h
  exact isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hr (hConn.mono hle)

/-- Under tail-mode permutation invariance of order `r' + 2`, `bensonDigraph` equals
`fghDigraph`. -/
theorem bensonDigraph_eq_fghDigraph_of_tailPerm {r' : ℕ} {V R : Type*} [Zero R] [LT R]
    {A : Hypermatrix (r' + 2) V R}
    (hTail : ∀ (m : Fin (r' + 2) → V) (σ : Equiv.Perm (Fin (r' + 1))),
      A (Fin.cons (m 0) ((Fin.tail m) ∘ σ)) = A m) :
    A.bensonDigraph = A.fghDigraph := by
  refine le_antisymm (bensonDigraph_le_fghDigraph A) ?_
  rintro u v ⟨m, hm_pos, ⟨_, hm0⟩, ⟨k, hk_pos, hmk⟩⟩
  let j : Fin (r' + 1) := k.pred fun h ↦ by simp [h] at hk_pos
  let σ : Equiv.Perm (Fin (r' + 1)) := Equiv.swap 0 j
  let m' : Fin (r' + 2) → V := Fin.cons (m 0) ((Fin.tail m) ∘ σ)
  refine ⟨m', (hTail m σ).symm ▸ hm_pos, by omega, by simpa [m'] using hm0, ?_⟩
  change m' (Fin.succ 0) = v
  simpa [m', σ, j, Fin.tail] using hmk

/-- Under full symmetry of order `r ≥ 2`, `bensonDigraph` equals `fghDigraph`. -/
theorem IsSymmetric.bensonDigraph_eq_fghDigraph {r : ℕ} {V R : Type*} [Zero R] [LT R]
    (hr : 2 ≤ r) {A : Hypermatrix r V R} (hSym : A.IsSymmetric) :
    A.bensonDigraph = A.fghDigraph := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine bensonDigraph_eq_fghDigraph_of_tailPerm fun m σ ↦ ?_
  let τ : Equiv.Perm (Fin (r' + 2)) :=
    { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
  have hm_eq : m ∘ τ = Fin.cons (m 0) ((Fin.tail m) ∘ σ) :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  simpa [hm_eq] using (isSymmetric_iff A).mp hSym τ m

/-- Under full symmetry of order `r ≥ 2`, weak irreducibility of `A` is equivalent to strong
connectivity of `A.bensonDigraph`. -/
theorem IsSymmetric.isWeaklyIrreducible_iff_isStronglyConnected_bensonDigraph {r : ℕ}
    {V R : Type*} [Zero R] [LT R] (hr : 2 ≤ r) {A : Hypermatrix r V R} (hSym : A.IsSymmetric) :
    A.IsWeaklyIrreducible ↔ A.bensonDigraph.IsStronglyConnected := by
  rw [hSym.bensonDigraph_eq_fghDigraph hr]
  exact isWeaklyIrreducible_iff_isStronglyConnected_fghDigraph (by omega) A

end BensonAndDigraphs

/-! ### Section 3: Non-symmetric weak Perron–Frobenius theory -/

section WeakPerronFrobenius

/-- Standard probability simplex `Δ(V) = { x : V → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }`. -/
def probSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  { x | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 }

theorem probSimplex_def (V : Type*) [Fintype V] :
    probSimplex V = { x | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 } := rfl

@[simp, grind =] theorem mem_probSimplex {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ probSimplex V ↔ (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 := .rfl

private lemma convex_probSimplex (V : Type*) [Fintype V] : Convex ℝ (probSimplex V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one]
  exact hab

private lemma isCompact_probSimplex (V : Type*) [Fintype V] : IsCompact (probSimplex V) := by
  have hClosed : IsClosed (probSimplex V) := by
    have heq : probSimplex V =
        (⋂ i : V, { x : V → ℝ | 0 ≤ x i }) ∩ { x : V → ℝ | ∑ i : V, x i = 1 } := by
      ext x; simp [probSimplex_def]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hSub : probSimplex V ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 := fun x hx i _ ↦
    ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hClosed hSub

private lemma nonempty_probSimplex (V : Type*) [Fintype V] [Nonempty V] :
    (probSimplex V).Nonempty :=
  ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, fun _ ↦ by positivity,
    by simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]⟩

private lemma normalize_mem_unitSphereNonneg_pos {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 1 ≤ r) {y : V → ℝ} (hy : y ∈ posOrthant V) :
    ∃ c : ℝ, 0 < c ∧ c • y ∈ unitSphereNonneg r V ∧ c • y ∈ posOrthant V := by
  have hsum_pos : 0 < ∑ i : V, y i ^ r :=
    Finset.sum_pos (fun i _ ↦ pow_pos (hy i) r) Finset.univ_nonempty
  let c : ℝ := (∑ i : V, y i ^ r) ^ (-(1 : ℝ) / (r : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hsum_pos _
  refine ⟨c, hc_pos, ⟨fun i ↦ mul_nonneg hc_pos.le (hy i).le, ?_⟩, fun i ↦ mul_pos hc_pos (hy i)⟩
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (-(1 : ℝ) / (r : ℝ)) * (r : ℝ) = -1 := by field_simp
  have hc_pow : c ^ r = (∑ i : V, y i ^ r)⁻¹ := by
    rw [← Real.rpow_natCast c r]; dsimp only [c]
    rw [← Real.rpow_mul hsum_pos.le, hexp, Real.rpow_neg_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hc_pow]
  exact inv_mul_cancel₀ hsum_pos.ne'

/-- **Brouwer fixed-point theorem for entrywise strictly positive tensors**: every entrywise
strictly positive hypermatrix `A` of order `r ≥ 2` on a nonempty finite index set admits a strictly
positive eigenvector on `unitSphereNonneg r V` with a strictly positive eigenvalue. -/
theorem exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos {r : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hpos : ∀ m : Fin r → V, 0 < A m) :
    ∃ x ∈ unitSphereNonneg r V, x ∈ posOrthant V ∧ ∃ μ : ℝ, 0 < μ ∧ A.IsEigenvector μ x := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  let p : ℝ := 1 / ((r' + 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := by positivity
  let g : (V → ℝ) → V → ℝ := fun x i ↦ (contract A x i) ^ p
  let F : (V → ℝ) → V → ℝ := fun x i ↦ g x i / ∑ j : V, g x j
  have hcontract_pos : ∀ x ∈ probSimplex V, ∀ i : V, 0 < contract A x i := by
    intro x hx i
    have hex : ∃ j₀ : V, 0 < x j₀ := by
      by_contra hall; push Not at hall
      have hx0 : ∀ j : V, x j = 0 := fun j ↦ le_antisymm (hall j) (hx.1 j)
      have hsum0 : ∑ j : V, x j = 0 := Finset.sum_eq_zero fun j _ ↦ hx0 j
      linarith [hx.2]
    obtain ⟨j₀, hj₀⟩ := hex
    rw [contract_apply_succ]
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hpos _).le
      (Finset.prod_nonneg fun s _ ↦ hx.1 (m s)))
      ⟨fun _ ↦ j₀, Finset.mem_univ _, mul_pos (hpos _) (Finset.prod_pos fun _ _ ↦ hj₀)⟩
  have hg_pos : ∀ x ∈ probSimplex V, ∀ i : V, 0 < g x i :=
    fun x hx i ↦ Real.rpow_pos_of_pos (hcontract_pos x hx i) p
  have hsum_pos : ∀ x ∈ probSimplex V, 0 < ∑ j : V, g x j :=
    fun x hx ↦ Finset.sum_pos (fun j _ ↦ hg_pos x hx j) Finset.univ_nonempty
  have hF_maps : Set.MapsTo F (probSimplex V) (probSimplex V) := fun x hx ↦
    ⟨fun i ↦ div_nonneg (hg_pos x hx i).le (hsum_pos x hx).le,
      by simp only [F, ← Finset.sum_div]; exact div_self (hsum_pos x hx).ne'⟩
  have hcontract_cont : ∀ i : V, Continuous fun x : V → ℝ ↦ contract A x i := fun i ↦ by
    simp only [contract_apply_succ]
    exact continuous_finsetSum _ fun m _ ↦
      continuous_const.mul (continuous_finsetProd _ fun s _ ↦ continuous_apply (m s))
  have hg_cont : ∀ i : V, Continuous fun x : V → ℝ ↦ g x i :=
    fun i ↦ (hcontract_cont i).rpow_const fun _ ↦ .inr hp_pos.le
  have hF_cont : ContinuousOn F (probSimplex V) := continuousOn_pi.mpr fun i ↦
    (hg_cont i).continuousOn.div (continuous_finsetSum _ fun j _ ↦ hg_cont j).continuousOn
      fun x hx ↦ (hsum_pos x hx).ne'
  obtain ⟨y, hy_mem, hy_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_probSimplex V) (convex_probSimplex V) (nonempty_probSimplex V) hF_cont hF_maps
  let S : ℝ := ∑ j : V, g y j
  have hS_pos : 0 < S := hsum_pos y hy_mem
  have hy_pos : y ∈ posOrthant V := fun i ↦ by
    have hi : F y i = y i := congrFun hy_fix i
    rw [← hi]; exact div_pos (hg_pos y hy_mem i) hS_pos
  have hr1_pos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
  let ν : ℝ := S ^ ((r' + 1 : ℕ) : ℝ)
  have hy_eig : A.IsEigenvector ν y := by
    refine ⟨fun h0 ↦ (hy_pos (Classical.arbitrary V)).ne' (congrFun h0 _), funext fun i ↦ ?_⟩
    have hi : g y i = S * y i :=
      ((div_eq_iff hS_pos.ne').mp (congrFun hy_fix i)).trans (mul_comm _ _)
    have hi_pow := congrArg (· ^ ((r' + 1 : ℕ) : ℝ)) hi
    have hL : (g y i) ^ ((r' + 1 : ℕ) : ℝ) = contract A y i := by
      dsimp only [g, p]
      rw [← Real.rpow_mul (hcontract_pos y hy_mem i).le, one_div_mul_cancel hr1_pos.ne',
        Real.rpow_one]
    have hR : (S * y i) ^ ((r' + 1 : ℕ) : ℝ) = ν * y i ^ (r' + 1) := by
      rw [Real.rpow_natCast, mul_pow]; dsimp only [ν]; rw [Real.rpow_natCast]
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using hL.symm.trans (hi_pow.trans hR)
  obtain ⟨c, hc_pos, hcx_sph, hcx_pos⟩ :=
    normalize_mem_unitSphereNonneg_pos (by omega : 1 ≤ r' + 2) hy_pos
  exact ⟨c • y, hcx_sph, hcx_pos, ν, by positivity, hy_eig.smul (by omega) hc_pos.ne'⟩

private lemma spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant {r : ℕ} {V : Type*}
    [Fintype V] (hr : 1 ≤ r) {A B : Hypermatrix r V ℝ} (hANonneg : A.IsNonneg)
    (hAB : ∀ m : Fin r → V, A m ≤ B m) {y : V → ℝ} (hy_pos : y ∈ posOrthant V) {μ : ℝ}
    (hy : B.IsEigenvector μ y) : A.spectralRadius ≤ μ := by
  have hBNonneg : B.IsNonneg := fun m ↦ (hANonneg m).trans (hAB m)
  have hμ_nonneg : 0 ≤ μ := by
    have hne : ∃ i : V, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy.1 (funext hall)
    obtain ⟨i₀, _⟩ := hne
    have hcon : 0 ≤ contract B y i₀ := contract_nonneg hBNonneg (fun i ↦ (hy_pos i).le) i₀
    have heq : contract B y i₀ = μ * y i₀ ^ (r - 1) := by
      simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun hy.2 i₀
    exact nonneg_of_mul_nonneg_left (heq ▸ hcon) (pow_pos (hy_pos i₀) _)
  rw [spectralRadius_def]
  by_cases hS : ({ t : ℝ | ∃ ν : ℂ, IsEigenvalue (R := ℂ) (toComplex A) ν ∧ t = ‖ν‖ }).Nonempty
  · refine csSup_le hS ?_
    rintro _ ⟨ν, ⟨z, hz⟩, rfl⟩
    let a : V → ℝ := fun i ↦ ‖z i‖
    have ha_ne : a ≠ 0 := fun h0 ↦ hz.1 (funext fun i ↦ norm_eq_zero.mp (congrFun h0 i))
    have hsup : ∀ i : V, ‖ν‖ * a i ^ (r - 1) ≤ contract B a i := by
      intro i
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have heq := congrFun hz.2 i
      simp only [Nat.add_sub_cancel, contract_apply_succ, toComplex_apply, Pi.smul_apply,
        smul_eq_mul, powVec_apply] at heq ⊢
      calc ‖ν‖ * a i ^ k = ‖ν * z i ^ k‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ m : Fin k → V, (A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := by rw [heq]
        _ ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
        _ = ∑ m : Fin k → V, A (Fin.cons i m) * ∏ j : Fin k, a (m j) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hANonneg _),
                norm_prod]
        _ ≤ ∑ m : Fin k → V, B (Fin.cons i m) * ∏ j : Fin k, a (m j) :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_right (hAB _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact ge_of_isEigenvector_of_le_contract_of_mem_posOrthant hr hBNonneg hy_pos hy
      (fun i ↦ norm_nonneg (z i)) ha_ne hsup
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact hμ_nonneg

/-- **Non-symmetric Collatz–Wielandt spectral-radius identification**: for any nonnegative
order-`r` hypermatrix (`1 ≤ r`), every eigenvalue admitting a strictly positive eigenvector equals
`A.spectralRadius`. -/
theorem eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg {r : ℕ} {V : Type*}
    [Fintype V] (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) {x : V → ℝ}
    (hx_pos : x ∈ posOrthant V) {μ : ℝ} (hx : A.IsEigenvector μ x) :
    μ = A.spectralRadius :=
  le_antisymm ((le_abs_self μ).trans (abs_le_spectralRadius hr hx.isEigenvalue))
    (spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant hr hNonneg
      (fun _ ↦ le_rfl) hx_pos hx)

private lemma exists_seq_limit_perturbAllOnes {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    ∃ (x : V → ℝ) (xseq : ℕ → V → ℝ) (μseq : ℕ → ℝ) (φ : ℕ → ℕ),
      x ∈ unitSphereNonneg r V ∧ A.IsEigenvector A.spectralRadius x ∧ StrictMono φ ∧
      Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 x) ∧
      ∀ n : ℕ, xseq n ∈ unitSphereNonneg r V ∧ xseq n ∈ posOrthant V ∧
        μseq n ≤ ∑ m : Fin r → V, (A m + 1) ∧
        ∀ i : V, contract A (xseq n) i ≤ μseq n * xseq n i ^ (r - 1) := by
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  have hstep : ∀ n : ℕ, ∃ x ∈ unitSphereNonneg r V,
      x ∈ posOrthant V ∧ ∃ μ : ℝ, 0 < μ ∧ (perturbAllOnes A (eps n)).IsEigenvector μ x :=
    fun n ↦ exists_isEigenvector_unitSphereNonneg_posOrthant_of_pos hr
      (perturbAllOnes_pos hNonneg (heps_pos n))
  choose xseq hx_sph hx_pos μseq hμ_pos hx_eig using hstep
  let M : ℝ := ∑ m : Fin r → V, (A m + 1)
  have hμ_le : ∀ n : ℕ, μseq n ≤ M := fun n ↦ by
    have hnorm := norm_le_sum_abs_of_isEigenvector_toComplex (by omega : 1 ≤ r) (hx_eig n).toComplex
    have hle : |μseq n| ≤ ∑ m : Fin r → V, |perturbAllOnes A (eps n) m| := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    refine (le_abs_self (μseq n)).trans (hle.trans (Finset.sum_le_sum fun m _ ↦ ?_))
    rw [perturbAllOnes_apply, abs_of_nonneg (add_nonneg (hNonneg m) (heps_pos n).le)]
    linarith [heps_le n]
  have hρ_le : ∀ n : ℕ, A.spectralRadius ≤ μseq n := fun n ↦
    spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant (by omega) hNonneg
      (fun m ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos n]) (hx_pos n) (hx_eig n)
  have hK : IsCompact ((Set.Icc 0 M) ×ˢ unitSphereNonneg r V) :=
    isCompact_Icc.prod (isCompact_unitSphereNonneg (by omega) V)
  obtain ⟨⟨μ, x⟩, ⟨_, hx_mem⟩, φ, hφ_mono, hlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ (μseq n, xseq n)) fun n ↦ ⟨⟨(hμ_pos n).le, hμ_le n⟩, hx_sph n⟩
  have hlim_μ : Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 μ) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim_x : Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have heps_lim : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
  have heig : A.IsEigenvector μ x := by
    refine ⟨ne_zero_of_mem_unitSphereNonneg (by omega) hx_mem, funext fun i ↦ ?_⟩
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    have hL : Tendsto (fun k ↦ contract (perturbAllOnes A (eps (φ k))) (xseq (φ k)) i)
        atTop (𝓝 (contract A x i)) := by
      simp only [contract_apply_succ, perturbAllOnes_apply]
      refine tendsto_finsetSum _ fun m _ ↦ ?_
      have hcoef : Tendsto (fun k ↦ A (Fin.cons i m) + eps (φ k))
          atTop (𝓝 (A (Fin.cons i m))) := by simpa using tendsto_const_nhds.add heps_lim
      exact hcoef.mul (tendsto_finsetProd _ fun j _ ↦
        (continuous_apply (m j)).continuousAt.tendsto.comp hlim_x)
    have hR : Tendsto (fun k ↦ μseq (φ k) * xseq (φ k) i ^ r') atTop (𝓝 (μ * x i ^ r')) :=
      hlim_μ.mul (((continuous_apply i).continuousAt.tendsto.comp hlim_x).pow r')
    have heq_seq : (fun k ↦ contract (perturbAllOnes A (eps (φ k))) (xseq (φ k)) i) =
        fun k ↦ μseq (φ k) * xseq (φ k) i ^ r' := funext fun k ↦ by
      simpa [contract_apply_succ, Pi.smul_apply, smul_eq_mul, powVec_apply] using
        congrFun (hx_eig (φ k)).2 i
    rw [heq_seq] at hL
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using tendsto_nhds_unique hL hR
  have hμ_eq : μ = A.spectralRadius := le_antisymm
    ((le_abs_self μ).trans (abs_le_spectralRadius (by omega) heig.isEigenvalue))
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_μ fun k ↦ hρ_le (φ k))
  refine ⟨x, xseq, μseq, φ, hx_mem, hμ_eq ▸ heig, hφ_mono, hlim_x, fun n ↦
    ⟨hx_sph n, hx_pos n, hμ_le n, fun i ↦ ?_⟩⟩
  have hcon_le := contract_mono (fun m ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos n])
    (fun j ↦ (hx_pos n j).le) (A := A) (B := perturbAllOnes A (eps n)) i
  simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using hcon_le.trans_eq (congrFun (hx_eig n).2 i)

/-- **Weak Perron–Frobenius existence (nonnegative case)**: every entrywise nonnegative order-`r`
hypermatrix (`r ≥ 2`) on a nonempty finite index set admits a nonnegative eigenvector on
`unitSphereNonneg r V` corresponding to `A.spectralRadius`. -/
theorem exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg {r : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    ∃ x ∈ unitSphereNonneg r V, A.IsEigenvector A.spectralRadius x := by
  obtain ⟨x, _, _, _, hx_sph, hx_eig, _⟩ := exists_seq_limit_perturbAllOnes hr hNonneg
  exact ⟨x, hx_sph, hx_eig⟩

/-- For any entrywise nonnegative order-`r` hypermatrix (`r ≥ 2`) on a nonempty finite index set,
`A.spectralRadius` is an eigenvalue of `A`. -/
theorem isEigenvalue_spectralRadius_of_isNonneg {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg) :
    A.IsEigenvalue A.spectralRadius :=
  let ⟨_, _, hx⟩ := exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hr hNonneg
  hx.isEigenvalue

private lemma sorted_ratio_le_of_isWeaklyIrreducible {r' N : ℕ} {V : Type*} [Fintype V]
    (hN2 : 2 ≤ N) {A : Hypermatrix (r' + 2) V ℝ} (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {a_min M B : ℝ} (ha_min_pos : 0 < a_min)
    (ha_min_le : ∀ m : Fin (r' + 2) → V, 0 < A m → a_min ≤ A m) (hM : 0 < M)
    (hB_one : 1 ≤ B) (hMB : M / a_min ≤ B) (π : Fin N ≃ V) {u : V → ℝ}
    (hx_mono : Monotone (u ∘ π)) (hu_pos : u ∈ posOrthant V) {μ : ℝ} (hμ_le : μ ≤ M)
    (hsub : ∀ i : V, contract A u i ≤ μ * u i ^ (r' + 1)) (k : ℕ) (hk : k < N) :
    (u ∘ π) ⟨k, hk⟩ / (u ∘ π) ⟨0, by omega⟩ ≤ B ^ ((r' + 2) ^ k) := by
  let x : Fin N → ℝ := u ∘ π
  have hx_pos : ∀ j : Fin N, 0 < x j := fun j ↦ hu_pos (π j)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_one
  induction k with
  | zero =>
    have hx0_pos : 0 < x ⟨0, by omega⟩ := hx_pos ⟨0, by omega⟩
    rw [pow_zero, pow_one, div_self hx0_pos.ne']; exact hB_one
  | succ k ih =>
    have hx0_pos : 0 < x ⟨0, by omega⟩ := hx_pos ⟨0, by omega⟩
    have hk' : k < N := Nat.lt_of_succ_lt hk
    let I : Set V := { v : V | ∃ j : Fin N, j.val ≤ k ∧ π j = v }
    have hIne : I.Nonempty := ⟨π ⟨0, by omega⟩, ⟨0, by omega⟩, Nat.zero_le k, rfl⟩
    have hIuniv : I ≠ Set.univ := fun h ↦ by
      obtain ⟨j, hj_le, hj_eq⟩ := show π ⟨k + 1, hk⟩ ∈ I from h ▸ Set.mem_univ _
      have hj_idx : j = ⟨k + 1, hk⟩ := π.injective hj_eq
      rw [hj_idx] at hj_le; dsimp at hj_le; omega
    obtain ⟨m, hm_pos, hm0, s₀, hs₀⟩ :=
      (isWeaklyIrreducible_iff_of_pos (by omega) A).mp hIrr I hIne hIuniv
    let i : V := m ⟨0, by omega⟩
    have hi_le : u i ≤ x ⟨k, hk'⟩ := by
      obtain ⟨j₁, hj₁_le, hj₁_eq⟩ := hm0
      have hi_eq : i = π j₁ := hj₁_eq.symm
      rw [hi_eq]; exact hx_mono (Fin.mk_le_mk.mpr hj₁_le)
    have hk1_le : x ⟨k + 1, hk⟩ ≤ u (m s₀) := by
      have hnot : ¬ (π.symm (m s₀)).val ≤ k :=
        fun hle ↦ hs₀ ⟨π.symm (m s₀), hle, π.apply_symm_apply _⟩
      simpa [x] using hx_mono (Fin.mk_le_mk.mpr (Nat.lt_of_not_ge hnot) :
        (⟨k + 1, hk⟩ : Fin N) ≤ π.symm (m s₀))
    let t : Fin (r' + 1) → V := Fin.tail m
    let j₀ : Fin (r' + 1) := s₀.pred (fun h ↦ hs₀ (h ▸ hm0))
    have ht_j₀ : t j₀ = m s₀ := by simp [t, j₀, Fin.tail]
    have hterm : a_min * x ⟨k + 1, hk⟩ * x ⟨0, by omega⟩ ^ r' ≤ contract A u i := by
      have hx0_le : ∀ j : Fin (r' + 1), x ⟨0, by omega⟩ ≤ u (t j) := fun j ↦ by
        simpa [x] using hx_mono (Fin.mk_le_mk.mpr (Nat.zero_le _) : ⟨0, by omega⟩ ≤ π.symm (t j))
      have hprod_ge : x ⟨k + 1, hk⟩ * x ⟨0, by omega⟩ ^ r' ≤ ∏ j : Fin (r' + 1), u (t j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ u (t j)) (Finset.mem_univ j₀)]
        refine mul_le_mul (ht_j₀ ▸ hk1_le) ?_ (pow_nonneg hx0_pos.le _) (hu_pos _).le
        calc x ⟨0, by omega⟩ ^ r'
            = ∏ _j ∈ Finset.univ.erase j₀, x ⟨0, by omega⟩ := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
          _ ≤ ∏ j ∈ Finset.univ.erase j₀, u (t j) := by gcongr with j; exact hx0_le j
      have hmul_ge : a_min * (x ⟨k + 1, hk⟩ * x ⟨0, by omega⟩ ^ r') ≤
          A m * ∏ j : Fin (r' + 1), u (t j) :=
        mul_le_mul (ha_min_le m hm_pos) hprod_ge
          (mul_nonneg (hx_pos _).le (pow_nonneg hx0_pos.le _)) hm_pos.le
      have hm_eq : Fin.cons i t = m := Fin.cons_self_tail m
      have hsingle : A (Fin.cons i t) * ∏ j : Fin (r' + 1), u (t j) ≤ contract A u i := by
        rw [contract_apply_succ]
        exact Finset.single_le_sum (f := fun t' : Fin (r' + 1) → V ↦
            A (Fin.cons i t') * ∏ j : Fin (r' + 1), u (t' j))
          (fun t' _ ↦ mul_nonneg ((isNonneg_iff A).mp hNonneg _)
            (Finset.prod_nonneg fun _ _ ↦ (hu_pos _).le))
          (Finset.mem_univ t)
      rw [mul_assoc]
      exact hmul_ge.trans (by simpa [hm_eq] using hsingle)
    have hrhs_le : contract A u i ≤ M * x ⟨k, hk'⟩ ^ (r' + 1) :=
      (hsub i).trans ((mul_le_mul_of_nonneg_right hμ_le (pow_nonneg (hu_pos i).le _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu_pos i).le hi_le _) hM.le))
    have hcomb := hterm.trans hrhs_le
    have hden : 0 < a_min * x ⟨0, by omega⟩ ^ (r' + 1) := mul_pos ha_min_pos (pow_pos hx0_pos _)
    have hdiv1 : x ⟨k + 1, hk⟩ / x ⟨0, by omega⟩ ≤
        (M / a_min) * (x ⟨k, hk'⟩ / x ⟨0, by omega⟩) ^ (r' + 1) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hx0_pos hden]
      calc x ⟨k + 1, hk⟩ * (a_min * x ⟨0, by omega⟩ ^ (r' + 1))
          = (a_min * x ⟨k + 1, hk⟩ * x ⟨0, by omega⟩ ^ r') * x ⟨0, by omega⟩ := by
              rw [pow_succ]; ring
        _ ≤ (M * x ⟨k, hk'⟩ ^ (r' + 1)) * x ⟨0, by omega⟩ :=
              mul_le_mul_of_nonneg_right hcomb hx0_pos.le
        _ = M * x ⟨k, hk'⟩ ^ (r' + 1) * x ⟨0, by omega⟩ := by ring
    have hdiv2 : x ⟨k + 1, hk⟩ / x ⟨0, by omega⟩ ≤
        B * (x ⟨k, hk'⟩ / x ⟨0, by omega⟩) ^ (r' + 1) :=
      hdiv1.trans (mul_le_mul_of_nonneg_right hMB
        (pow_nonneg (div_nonneg (hx_pos _).le hx0_pos.le) _))
    calc x ⟨k + 1, hk⟩ / x ⟨0, by omega⟩
        ≤ B * (x ⟨k, hk'⟩ / x ⟨0, by omega⟩) ^ (r' + 1) := hdiv2
      _ ≤ B * (B ^ ((r' + 2) ^ k)) ^ (r' + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (hx_pos _).le hx0_pos.le) (ih hk') _) hB_pos.le
      _ = B ^ (1 + (r' + 1) * (r' + 2) ^ k) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
      _ ≤ B ^ ((r' + 2) ^ (k + 1)) := by
            refine pow_le_pow_right₀ hB_one ?_
            have hpow1 : 1 ≤ (r' + 2) ^ k := Nat.one_le_pow k (r' + 2) (by omega)
            calc 1 + (r' + 1) * (r' + 2) ^ k
                ≤ (r' + 2) ^ k + (r' + 1) * (r' + 2) ^ k := by omega
              _ = (r' + 2) ^ (k + 1) := by rw [pow_succ']; ring

/-- **Quantitative uniform coordinate lower bound**: for a weakly irreducible nonnegative
order-`r` hypermatrix (`r ≥ 2`) on a nontrivial finite index set `V` and any upper bound `M > 0`,
there exists a uniform constant `c > 0` such that every `u ∈ unitSphereNonneg r V ∩ posOrthant V`
satisfying `contract A u i ≤ μ * u i ^ (r - 1)` for some `μ ≤ M` satisfies `c ≤ u i` for all
`i : V`. -/
theorem exists_pos_le_of_isWeaklyIrreducible_of_contract_le {r : ℕ} {V : Type*}
    [Fintype V] [Nontrivial V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : V → ℝ) (μ : ℝ),
      u ∈ unitSphereNonneg r V → u ∈ posOrthant V → μ ≤ M →
      (∀ i : V, contract A u i ≤ μ * u i ^ (r - 1)) → ∀ i : V, c ≤ u i := by
  classical
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  let S_pos : Finset (Fin (r' + 2) → V) := Finset.univ.filter fun m ↦ 0 < A m
  have hS_pos : S_pos.Nonempty := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨v₁, hv₁⟩ := exists_ne v₀
    have hnu : ({v₀} : Set V) ≠ Set.univ :=
      fun h ↦ hv₁ (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ v₁))
    obtain ⟨m, hm, _⟩ := (isWeaklyIrreducible_iff_of_pos (by omega) A).mp hIrr {v₀} ⟨v₀, rfl⟩ hnu
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let a_min : ℝ := (S_pos.image A).min' (hS_pos.image A)
  have ha_min_pos : 0 < a_min := by
    obtain ⟨m, hm_mem, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS_pos.image A))
    dsimp only [a_min]; rw [← hm_eq]; exact (Finset.mem_filter.mp hm_mem).2
  have ha_min_le : ∀ m : Fin (r' + 2) → V, 0 < A m → a_min ≤ A m := fun m hm ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem A (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩))
  let B : ℝ := M / a_min + 1
  have hB_one : 1 ≤ B := by linarith [div_nonneg hM.le ha_min_pos.le]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_one
  let N : ℕ := Fintype.card V
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (N : ℝ) ^ (-(1 : ℝ) / ((r' + 2 : ℕ) : ℝ)) / B ^ ((r' + 2) ^ (N - 1))
  refine ⟨c, by positivity, fun u μ hu_sph hu_pos hμ_le hsub ↦ ?_⟩
  let e : Fin N ≃ V := (Fintype.equivFin V).symm
  let π : Fin N ≃ V := (Tuple.sort (u ∘ e)).trans e
  let x : Fin N → ℝ := u ∘ π
  have hx_mono : Monotone x := Tuple.monotone_sort (u ∘ e)
  have hx_pos : ∀ k : Fin N, 0 < x k := fun k ↦ hu_pos (π k)
  have hx0_pos : 0 < x ⟨0, by omega⟩ := hx_pos ⟨0, by omega⟩
  have hratio := sorted_ratio_le_of_isWeaklyIrreducible hN2 hNonneg hIrr ha_min_pos ha_min_le hM
    hB_one (by linarith) π hx_mono hu_pos hμ_le (by simpa using hsub) (N - 1) (by omega)
  have hmax_ge : (N : ℝ) ^ (-(1 : ℝ) / ((r' + 2 : ℕ) : ℝ)) ≤ x ⟨N - 1, by omega⟩ := by
    have hsum1 : ∑ k : Fin N, x k ^ (r' + 2) = 1 := by
      have h := hu_sph.2; rw [← Equiv.sum_comp π] at h; exact h
    have hle_max : (1 : ℝ) ≤ (N : ℝ) * x ⟨N - 1, by omega⟩ ^ (r' + 2) := by
      calc (1 : ℝ) = ∑ k : Fin N, x k ^ (r' + 2) := hsum1.symm
        _ ≤ ∑ _k : Fin N, x ⟨N - 1, by omega⟩ ^ (r' + 2) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hx_pos k).le
              (hx_mono (Fin.mk_le_mk.mpr (by omega))) _
        _ = (N : ℝ) * x ⟨N - 1, by omega⟩ ^ (r' + 2) := by simp [N]
    have hinv_le : (N : ℝ)⁻¹ ≤ x ⟨N - 1, by omega⟩ ^ (r' + 2) :=
      (inv_le_iff_one_le_mul₀' hN_pos).mpr hle_max
    have hr_pos : (0 : ℝ) < ((r' + 2 : ℕ) : ℝ) := by positivity
    have hrpow := Real.rpow_le_rpow (by positivity) hinv_le
      (by positivity : 0 ≤ 1 / ((r' + 2 : ℕ) : ℝ))
    have hL : ((N : ℝ)⁻¹) ^ (1 / ((r' + 2 : ℕ) : ℝ)) =
        (N : ℝ) ^ (-(1 : ℝ) / ((r' + 2 : ℕ) : ℝ)) := by
      rw [Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, neg_div]
    have hR : (x ⟨N - 1, by omega⟩ ^ (r' + 2)) ^ (1 / ((r' + 2 : ℕ) : ℝ)) =
        x ⟨N - 1, by omega⟩ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx_pos _).le, mul_one_div_cancel hr_pos.ne',
        Real.rpow_one]
    exact hL.symm.trans_le (hrpow.trans_eq hR)
  have hc_le_x0 : c ≤ x ⟨0, by omega⟩ := by
    have hmul : x ⟨N - 1, by omega⟩ ≤ B ^ ((r' + 2) ^ (N - 1)) * x ⟨0, by omega⟩ :=
      (div_le_iff₀ hx0_pos).mp hratio
    exact (div_le_iff₀' (by positivity)).mpr (hmax_ge.trans hmul)
  intro i
  exact hc_le_x0.trans (by simpa [x] using hx_mono (Fin.zero_le (π.symm i)))

/-- **Weak Perron–Frobenius theorem (existence and strict positivity)**: every entrywise
nonnegative weakly irreducible order-`r` hypermatrix (`r ≥ 2`) on a nonempty finite index set
admits a strictly positive eigenvector on `unitSphereNonneg r V` corresponding to
`A.spectralRadius`. -/
theorem exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible {r : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) :
    ∃ x ∈ unitSphereNonneg r V, x ∈ posOrthant V ∧ A.IsEigenvector A.spectralRadius x := by
  rcases subsingleton_or_nontrivial V with hSub | hNontriv
  · obtain ⟨x, hx_sph, hx_eig⟩ :=
      exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hr hNonneg
    have hx_pos : x ∈ posOrthant V := fun i ↦ by
      have hsum_eq : ∑ j : V, x j ^ r = x i ^ r :=
        Finset.sum_eq_single i (fun j _ hj ↦ (hj (Subsingleton.elim j i)).elim)
          (fun h ↦ (h (Finset.mem_univ i)).elim)
      have hsum : x i ^ r = 1 := hsum_eq.symm.trans hx_sph.2
      have hxi1 : x i = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ (hx_sph.1 i) hlt (by omega)).ne hsum
        · exact (one_lt_pow₀ hgt (by omega)).ne' hsum
      linarith
    exact ⟨x, hx_sph, hx_pos, hx_eig⟩
  · obtain ⟨x, xseq, μseq, φ, hx_sph, hx_eig, _, hlim, hprop⟩ :=
      exists_seq_limit_perturbAllOnes hr hNonneg
    let M : ℝ := ∑ m : Fin r → V, (A m + 1) + 1
    have hM_pos : 0 < M := by
      have h0 : 0 ≤ ∑ m : Fin r → V, (A m + 1) :=
        Finset.sum_nonneg fun m _ ↦ by linarith [hNonneg m]
      linarith
    obtain ⟨c, hc_pos, hbound⟩ :=
      exists_pos_le_of_isWeaklyIrreducible_of_contract_le hr hNonneg hIrr hM_pos
    have hx_pos : x ∈ posOrthant V := fun i ↦ by
      have hci : ∀ k : ℕ, c ≤ xseq (φ k) i := fun k ↦ by
        obtain ⟨hsph, hpos, _, hsub⟩ := hprop (φ k)
        exact hbound (xseq (φ k)) (μseq (φ k)) hsph hpos (by linarith [(hprop (φ k)).2.2.1]) hsub i
      have hlim_i : Tendsto (fun k ↦ xseq (φ k) i) atTop (𝓝 (x i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hlim
      exact lt_of_lt_of_le hc_pos (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_i hci)
    exact ⟨x, hx_sph, hx_pos, hx_eig⟩

/-- **Weak Perron–Frobenius theorem (existence and uniqueness on the unit sphere)**: every
entrywise nonnegative weakly irreducible order-`r` hypermatrix (`r ≥ 2`) on a nonempty finite index
set admits a unique strictly positive eigenvector `x ∈ unitSphereNonneg r V`, and its eigenvalue is
`A.spectralRadius`. -/
theorem existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isNonneg {r : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) :
    ∃! x : V → ℝ, x ∈ unitSphereNonneg r V ∧ x ∈ posOrthant V ∧ ∃ μ : ℝ, A.IsEigenvector μ x := by
  obtain ⟨x, hx_sph, hx_pos, hx_eig⟩ :=
    exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible hr hNonneg hIrr
  refine ⟨x, ⟨hx_sph, hx_pos, A.spectralRadius, hx_eig⟩, ?_⟩
  rintro y ⟨hy_sph, hy_pos, _, hy_eig⟩
  exact eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hr hNonneg hIrr
    hy_sph hx_sph hy_pos hx_pos hy_eig hx_eig

/-- On a nontrivial finite index set, every nonnegative weakly irreducible hypermatrix of order
`r ≥ 2` has strictly positive spectral radius. -/
theorem spectralRadius_pos_of_isWeaklyIrreducible_of_isNonneg {r : ℕ} {V : Type*}
    [Fintype V] [Nontrivial V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hNonneg : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) : 0 < A.spectralRadius := by
  obtain ⟨x, _, hx_pos, hx_eig⟩ :=
    exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible hr hNonneg hIrr
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨v₁, hv₁⟩ := exists_ne v₀
  have hnu : ({v₀} : Set V) ≠ Set.univ :=
    fun h ↦ hv₁ (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ v₁))
  obtain ⟨m, hm_pos, hm0, _⟩ :=
    (isWeaklyIrreducible_iff_of_pos (by omega) A).mp hIrr {v₀} ⟨v₀, rfl⟩ hnu
  have hv₀ : m 0 = v₀ := hm0
  let t : Fin (r' + 1) → V := Fin.tail m
  have hm_eq : Fin.cons v₀ t = m := by simpa [hv₀] using Fin.cons_self_tail m
  have hsingle_pos : 0 < A (Fin.cons v₀ t) * ∏ j : Fin (r' + 1), x (t j) :=
    mul_pos (by simpa [hm_eq] using hm_pos) (Finset.prod_pos fun j _ ↦ hx_pos (t j))
  have hcon_pos : 0 < contract A x v₀ := by
    rw [contract_apply_succ]
    exact lt_of_lt_of_le hsingle_pos <| Finset.single_le_sum
      (f := fun t' : Fin (r' + 1) → V ↦ A (Fin.cons v₀ t') * ∏ j : Fin (r' + 1), x (t' j))
      (fun t' _ ↦ mul_nonneg (hNonneg _) (Finset.prod_nonneg fun _ _ ↦ (hx_pos _).le))
      (Finset.mem_univ t)
  have heq : contract A x v₀ = A.spectralRadius * x v₀ ^ (r' + 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun hx_eig.2 v₀
  rw [heq] at hcon_pos
  exact pos_of_mul_pos_left hcon_pos (pow_nonneg (hx_pos v₀).le _)

end WeakPerronFrobenius

/-! ### Section 4: Non-symmetric concrete witnesses on `Fin 2` -/

section Witnesses

/-- Strongly connected non-symmetric nonnegative order-2 hypermatrix on `Fin 2` taking value `1`
on `(0, 1)`, `4` on `(1, 0)`, and `0` on the diagonal. -/
def finTwoAsymmIrred : Hypermatrix 2 (Fin 2) ℝ :=
  fun m ↦ if m 0 = 0 ∧ m 1 = 1 then 1 else if m 0 = 1 ∧ m 1 = 0 then 4 else 0

theorem finTwoAsymmIrred_def : finTwoAsymmIrred =
    fun m ↦ if m 0 = 0 ∧ m 1 = 1 then 1 else if m 0 = 1 ∧ m 1 = 0 then 4 else 0 := rfl

@[simp, grind =] theorem finTwoAsymmIrred_apply (m : Fin 2 → Fin 2) :
    finTwoAsymmIrred m =
      if m 0 = 0 ∧ m 1 = 1 then 1 else if m 0 = 1 ∧ m 1 = 0 then 4 else 0 := rfl

/-- Verification of nonnegativity, non-symmetry, strong connectivity, weak irreducibility, positive
eigenpair `(2, ![1, 2])`, and `spectralRadius = 2 > 0` for `finTwoAsymmIrred`. -/
theorem finTwoAsymmIrred_properties :
    finTwoAsymmIrred.IsNonneg ∧ ¬ finTwoAsymmIrred.IsSymmetric ∧
      finTwoAsymmIrred.bensonDigraph.IsStronglyConnected ∧ finTwoAsymmIrred.IsWeaklyIrreducible ∧
      finTwoAsymmIrred.IsEigenvector 2 ![1, 2] ∧
      finTwoAsymmIrred.spectralRadius = 2 ∧ 0 < finTwoAsymmIrred.spectralRadius := by
  have hNonneg : finTwoAsymmIrred.IsNonneg := fun m ↦ by
    dsimp only [finTwoAsymmIrred_apply]; split_ifs <;> norm_num
  have hNotSym : ¬ finTwoAsymmIrred.IsSymmetric := fun h ↦ by
    have heq := (isSymmetric_iff _).mp h (Equiv.swap 0 1) ![0, 1]
    simp [finTwoAsymmIrred_apply] at heq
  have hConn : finTwoAsymmIrred.bensonDigraph.IsStronglyConnected := fun u v ↦ by
    have h01 : finTwoAsymmIrred.bensonDigraph.Adj 0 1 :=
      ⟨![0, 1], by simp [finTwoAsymmIrred_apply], by omega, rfl, rfl⟩
    have h10 : finTwoAsymmIrred.bensonDigraph.Adj 1 0 :=
      ⟨![1, 0], by simp [finTwoAsymmIrred_apply], by omega, rfl, rfl⟩
    fin_cases u <;> fin_cases v <;> first | exact .refl | exact .single h01 | exact .single h10
  have heig : finTwoAsymmIrred.IsEigenvector 2 ![1, 2] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
    rw [contract_apply_succ, Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun j ↦ finTwoAsymmIrred (Fin.cons i (fun _ ↦ j)) * ![1, 2] j) (fun _ ↦ by simp)]
    fin_cases i <;> simp [finTwoAsymmIrred_apply]; norm_num
  have hpos : ![1, 2] ∈ posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num
  have hρ : finTwoAsymmIrred.spectralRadius = 2 :=
    (eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega) hNonneg hpos
      heig).symm
  exact ⟨hNonneg, hNotSym, hConn,
    isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (by omega) hConn, heig, hρ,
    by linarith [hρ]⟩

/-- Reducible nonnegative order-2 hypermatrix on `Fin 2` taking value `1` on `(0, 1)` and `0`
elsewhere. -/
def finTwoUpperWitness : Hypermatrix 2 (Fin 2) ℝ :=
  fun m ↦ if m 0 = 0 ∧ m 1 = 1 then 1 else 0

theorem finTwoUpperWitness_def :
    finTwoUpperWitness = fun m ↦ if m 0 = 0 ∧ m 1 = 1 then 1 else 0 := rfl

@[simp, grind =] theorem finTwoUpperWitness_apply (m : Fin 2 → Fin 2) :
    finTwoUpperWitness m = if m 0 = 0 ∧ m 1 = 1 then 1 else 0 := rfl

/-- Verification that `finTwoUpperWitness` is nonnegative, not weakly irreducible, and has
non-strongly-connected `bensonDigraph`. -/
theorem finTwoUpperWitness_properties :
    finTwoUpperWitness.IsNonneg ∧ ¬ finTwoUpperWitness.IsWeaklyIrreducible ∧
      ¬ finTwoUpperWitness.bensonDigraph.IsStronglyConnected := by
  have hNonneg : finTwoUpperWitness.IsNonneg := fun m ↦ by
    dsimp only [finTwoUpperWitness_apply]; split_ifs <;> norm_num
  have hNotIrr : ¬ finTwoUpperWitness.IsWeaklyIrreducible := fun hIrr ↦ by
    have hnu : ({(1 : Fin 2)} : Set (Fin 2)) ≠ Set.univ := fun h ↦ by
      have h0 : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) := h ▸ Set.mem_univ 0
      simp at h0
    obtain ⟨m, hm_pos, hm0, _⟩ :=
      (isWeaklyIrreducible_iff_of_pos (by omega) finTwoUpperWitness).mp hIrr {1} ⟨1, rfl⟩ hnu
    have hm0' : m 0 = 0 := by
      by_contra h0
      simp [finTwoUpperWitness_apply, h0] at hm_pos
    simp [hm0'] at hm0
  exact ⟨hNonneg, hNotIrr,
    fun hConn ↦ hNotIrr (isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (by omega) hConn)⟩

/-- Order-3 non-symmetric weakly irreducible nonnegative hypermatrix on `Fin 2` taking value `1` on
`![0, 0, 1]` and `![1, 1, 0]` and `0` elsewhere; its `fghDigraph` is strongly connected whereas
its `bensonDigraph` has only self-loops. -/
def finTwoOrderThreeAsymm : Hypermatrix 3 (Fin 2) ℝ :=
  fun m ↦ if (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) then 1 else 0

theorem finTwoOrderThreeAsymm_def : finTwoOrderThreeAsymm =
    fun m ↦ if (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) then 1 else 0 := rfl

@[simp, grind =] theorem finTwoOrderThreeAsymm_apply (m : Fin 3 → Fin 2) :
    finTwoOrderThreeAsymm m =
      if (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) then 1 else 0 := rfl

/-- Verification that `finTwoOrderThreeAsymm` is nonnegative, non-symmetric, and weakly
irreducible, while its `bensonDigraph` is not strongly connected, with eigenpair `(1, ![1, 1])`
and `spectralRadius = 1`. -/
theorem finTwoOrderThreeAsymm_properties :
    finTwoOrderThreeAsymm.IsNonneg ∧ ¬ finTwoOrderThreeAsymm.IsSymmetric ∧
      finTwoOrderThreeAsymm.IsWeaklyIrreducible ∧
      ¬ finTwoOrderThreeAsymm.bensonDigraph.IsStronglyConnected ∧
      finTwoOrderThreeAsymm.IsEigenvector 1 ![1, 1] ∧
      finTwoOrderThreeAsymm.spectralRadius = 1 := by
  have hNonneg : finTwoOrderThreeAsymm.IsNonneg := fun m ↦ by
    dsimp only [finTwoOrderThreeAsymm_apply]; split_ifs <;> norm_num
  have hNotSym : ¬ finTwoOrderThreeAsymm.IsSymmetric := fun h ↦ by
    have heq := (isSymmetric_iff _).mp h (Equiv.swap 1 2) ![0, 0, 1]
    simp [finTwoOrderThreeAsymm_apply, Equiv.swap_apply_of_ne_of_ne] at heq
  have hFgh : finTwoOrderThreeAsymm.fghDigraph.IsStronglyConnected := fun u v ↦ by
    have h01 : finTwoOrderThreeAsymm.fghDigraph.Adj 0 1 :=
      ⟨![0, 0, 1], by simp [finTwoOrderThreeAsymm_apply], ⟨by omega, rfl⟩, ⟨2, by omega, rfl⟩⟩
    have h10 : finTwoOrderThreeAsymm.fghDigraph.Adj 1 0 :=
      ⟨![1, 1, 0], by simp [finTwoOrderThreeAsymm_apply], ⟨by omega, rfl⟩, ⟨2, by omega, rfl⟩⟩
    fin_cases u <;> fin_cases v <;> first | exact .refl | exact .single h01 | exact .single h10
  have hIrr : finTwoOrderThreeAsymm.IsWeaklyIrreducible :=
    (isWeaklyIrreducible_iff_isStronglyConnected_fghDigraph (by omega) _).mpr hFgh
  have hNotBenson : ¬ finTwoOrderThreeAsymm.bensonDigraph.IsStronglyConnected := fun hConn ↦ by
    have hdiag : ∀ u v : Fin 2, finTwoOrderThreeAsymm.bensonDigraph.Adj u v → u = v := by
      rintro u v ⟨m, hm_pos, _, hm0, hm1⟩
      have hm_eq : m 0 = m 1 := by
        by_contra hne
        have hfalse : ¬ ((m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0)) := by
          rintro (⟨h0, h1, _⟩ | ⟨h0, h1, _⟩) <;> exact hne (h0.trans h1.symm)
        simp [finTwoOrderThreeAsymm_apply, hfalse] at hm_pos
      exact hm0.symm.trans (hm_eq.trans hm1)
    have hreach : ∀ {a b : Fin 2},
        Relation.ReflTransGen finTwoOrderThreeAsymm.bensonDigraph.Adj a b → a = b := fun hab ↦ by
      induction hab with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hdiag _ _ hadj)
    have h01' := hreach (hConn 0 1)
    simp at h01'
  have heig : finTwoOrderThreeAsymm.IsEigenvector 1 ![1, 1] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun m ↦ (m 0, m 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun m ↦ funext fun k ↦ by fin_cases k <;> rfl }
    rw [contract_apply_succ, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    fin_cases i <;> simp [e, finTwoOrderThreeAsymm_apply, Fin.sum_univ_two]
  have hpos : ![1, 1] ∈ posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num
  exact ⟨hNonneg, hNotSym, hIrr, hNotBenson, heig,
    (eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega) hNonneg hpos
      heig).symm⟩

end Witnesses

end Hypermatrix
