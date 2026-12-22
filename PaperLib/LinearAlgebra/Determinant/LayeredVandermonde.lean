/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.LayeredTreeCombinatorics
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Layered Tree Degeneracy Matrices and Generalized Vandermonde Factorizations

This module proves the determinantal factorization of layered tree monomial matrices over arbitrary
commutative rings, building on `PaperLib.LinearAlgebra.Determinant.LayeredTreeCombinatorics`:

1. **Division-free Newton-basis polynomial expansion (`Polynomial.newtonPoly`,
   `Polynomial.newtonExpandCoeff`, `Polynomial.newtonExpandQuot`)**: monic Newton basis polynomials
   `∏ s < k, (X - C (y s))` and recursive division-free expansion of `X ^ m` modulo
   `newtonPoly y r` over any commutative ring `R`, together with polynomial remainder identification
   `Polynomial.sum_C_mul_newtonPoly_eq_modByMonic` and node evaluation
   `Polynomial.pow_eval_eq_sum_newtonPoly`.
2. **Layered tree monomial matrices and last-layer pruning (`Matrix.LayeredTree.monomialMatrix`,
   `Matrix.LayeredTree.pruneVerts`, `Matrix.LayeredTree.pruneLast`)**: the `T.width (Fin.last n) ×
   T.monomialExponents` monomial matrix with `(leaf, m)`-entry `∏ i, x i (T.ancestor leaf i) ^ m i`
   and inductive pruning of vertices having a layer-`n` descendant with at least `d` children.
3. **Exact determinant factorization, nonsingularity, and witnesses
   (`Matrix.det_monomialMatrix`)**: inductive block-triangular Newton factorization showing that
   `(Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det` equals (up to a unit sign
   `ε : ℤˣ`) the product of sibling differences `(x i p - x i q) ^ T.siblingExponent i p q` over
   all layers `i` and sibling pairs `p < q`, together with integral-domain nonvanishing
   (`Matrix.det_monomialMatrix_ne_zero_iff`), commutative-ring unit characterizations
   (`Matrix.isUnit_det_monomialMatrix_iff`), and concrete `Fin 2` and `Fin 3` witnesses.

## Main declarations

* `Polynomial.newtonPoly`, `Polynomial.newtonExpandCoeff`, `Polynomial.newtonExpandQuot`,
  `Polynomial.X_pow_eq_newtonPoly_mul_add_sum`, `Polynomial.sum_C_mul_newtonPoly_eq_modByMonic`,
  `Polynomial.pow_eval_eq_sum_newtonPoly`
* `Matrix.LayeredTree.monomialMatrix`, `Matrix.LayeredTree.pruneVerts`,
  `Matrix.LayeredTree.pruneLast`
* `Matrix.det_monomialMatrix`, `Matrix.det_monomialMatrix_ne_zero`,
  `Matrix.det_monomialMatrix_ne_zero_iff`, `Matrix.isUnit_det_monomialMatrix`,
  `Matrix.isUnit_det_monomialMatrix_iff`, `Matrix.isUnit_det_monomialMatrix_field`
* `Matrix.twoLeafTree`, `Matrix.threeLeafBranchTree`,
  `Matrix.det_monomialMatrix_witness_fin_two`, `Matrix.det_monomialMatrix_witness_fin_three`,
  `Matrix.det_monomialMatrix_sibling_eq_counterexample`

## References

* Garreth Kemp, Sanjaye Ramgoolam, *Gauge-string duality, monomial bases and graph
  determinants*, arXiv:2603.05259 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### Part 1: Division-Free Newton-Basis Polynomial Expansion -/

namespace Polynomial

section NewtonBasis

variable {R : Type*} [CommRing R]

/-- The `k`-th monic Newton basis polynomial `∏ s < k, (X - C (y s))` for `y : Fin r → R`. -/
noncomputable def newtonPoly {r : ℕ} (y : Fin r → R) (k : ℕ) (hk : k ≤ r) : R[X] :=
  ∏ s : Fin k, (X - C (y (Fin.castLE hk s)))

/-- Definitional equation for `Polynomial.newtonPoly`. -/
theorem newtonPoly_def {r : ℕ} (y : Fin r → R) (k : ℕ) (hk : k ≤ r) :
    newtonPoly y k hk = ∏ s : Fin k, (X - C (y (Fin.castLE hk s))) := rfl

/-- The `0`-th Newton basis polynomial is `1`. -/
@[simp]
theorem newtonPoly_zero {r : ℕ} (y : Fin r → R) : newtonPoly y 0 (Nat.zero_le r) = 1 := by
  simp [newtonPoly]

/-- Inductive step for `Polynomial.newtonPoly`. -/
theorem newtonPoly_succ {r : ℕ} (y : Fin r → R) {k : ℕ} (hk : k + 1 ≤ r) :
    newtonPoly y (k + 1) hk =
      newtonPoly y k (Nat.le_of_succ_le hk) * (X - C (y ⟨k, hk⟩)) := by
  rw [newtonPoly, Fin.prod_univ_castSucc]; rfl

/-- Every Newton basis polynomial is monic. -/
theorem monic_newtonPoly {r : ℕ} (y : Fin r → R) (k : ℕ) (hk : k ≤ r) :
    (newtonPoly y k hk).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The degree of `newtonPoly y k hk` is `k` over any nontrivial commutative ring `R`. -/
theorem natDegree_newtonPoly [Nontrivial R] {r : ℕ} (y : Fin r → R) (k : ℕ) (hk : k ≤ r) :
    (newtonPoly y k hk).natDegree = k := by
  rw [newtonPoly, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp

/-- Evaluation of `newtonPoly y k hk` at `z : R`. -/
@[simp]
theorem eval_newtonPoly {r : ℕ} (y : Fin r → R) (k : ℕ) (hk : k ≤ r) (z : R) :
    (newtonPoly y k hk).eval z = ∏ s : Fin k, (z - y (Fin.castLE hk s)) := by
  rw [newtonPoly, eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- `newtonPoly y k hk` vanishes at `y i` whenever `i.val < k`. -/
theorem eval_newtonPoly_eq_zero_of_lt {r : ℕ} (y : Fin r → R) {k : ℕ} (hk : k ≤ r)
    {i : Fin r} (hi : i.val < k) : (newtonPoly y k hk).eval (y i) = 0 := by
  rw [eval_newtonPoly]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i.val, hi⟩ : Fin k)) ?_
  have hcast : Fin.castLE hk ⟨i.val, hi⟩ = i := by ext; rfl
  rw [hcast, sub_self]

/-- The full Newton polynomial `newtonPoly y r le_rfl` vanishes at every node `y i`. -/
theorem eval_newtonPoly_full {r : ℕ} (y : Fin r → R) (i : Fin r) :
    (newtonPoly y r le_rfl).eval (y i) = 0 :=
  eval_newtonPoly_eq_zero_of_lt y le_rfl i.isLt

/-- Division-free Newton expansion coefficients `newtonExpandCoeff y m k` expressing `X ^ m` in
the Newton basis `{newtonPoly y k | k < r}` modulo `newtonPoly y r`. -/
def newtonExpandCoeff {r : ℕ} (y : Fin r → R) : ℕ → Fin r → R
  | 0, k => if k.val = 0 then 1 else 0
  | m + 1, k =>
    y k * newtonExpandCoeff y m k +
      if hk : 0 < k.val then newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0

/-- Definitional equation for `newtonExpandCoeff` at `0`. -/
@[simp]
theorem newtonExpandCoeff_zero {r : ℕ} (y : Fin r → R) (k : Fin r) :
    newtonExpandCoeff y 0 k = if k.val = 0 then 1 else 0 := rfl

/-- Definitional equation for `newtonExpandCoeff` at `m + 1`. -/
theorem newtonExpandCoeff_succ {r : ℕ} (y : Fin r → R) (m : ℕ) (k : Fin r) :
    newtonExpandCoeff y (m + 1) k =
      y k * newtonExpandCoeff y m k +
        if hk : 0 < k.val then newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0 := rfl

/-- `newtonExpandCoeff y m k` vanishes whenever `m < k.val`. -/
theorem newtonExpandCoeff_eq_zero_of_lt {r : ℕ} (y : Fin r → R) {m : ℕ} {k : Fin r}
    (hmk : m < k.val) : newtonExpandCoeff y m k = 0 := by
  induction m generalizing k with
  | zero => simp [Nat.ne_of_gt hmk]
  | succ m ih =>
    rw [newtonExpandCoeff_succ]
    have hk0 : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hmk
    rw [ih (lt_trans (Nat.lt_succ_self m) hmk), dite_eq_left hk0,
      ih (show m < (⟨k.val - 1, by omega⟩ : Fin r).val by simp; omega)]
    ring

/-- The diagonal Newton expansion coefficient `newtonExpandCoeff y k.val k` is `1`. -/
@[simp]
theorem newtonExpandCoeff_self {r : ℕ} (y : Fin r → R) (k : Fin r) :
    newtonExpandCoeff y k.val k = 1 := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => simp
  | succ t ih =>
    rw [newtonExpandCoeff_succ]
    have hpred : (⟨(⟨t + 1, hkv⟩ : Fin r).val - 1, by omega⟩ : Fin r) = ⟨t, by omega⟩ := by
      ext; simp
    rw [newtonExpandCoeff_eq_zero_of_lt y (Nat.lt_succ_self t : t < (⟨t + 1, hkv⟩ : Fin r).val),
      dite_eq_left (Nat.succ_pos t), hpred, ih (by omega)]
    ring

/-- Division-free quotient polynomial `newtonExpandQuot hr y m` for dividing `X ^ m` by
`newtonPoly y r`. -/
noncomputable def newtonExpandQuot {r : ℕ} (hr : 0 < r) (y : Fin r → R) : ℕ → R[X]
  | 0 => 0
  | m + 1 =>
    X * newtonExpandQuot hr y m +
      C (newtonExpandCoeff y m ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩)

/-- Exact polynomial division identity for `X ^ m` modulo `newtonPoly y r` over any commutative
ring `R`. -/
theorem X_pow_eq_newtonPoly_mul_add_sum {r : ℕ} (hr : 0 < r) (y : Fin r → R) (m : ℕ) :
    X ^ m = newtonPoly y r le_rfl * newtonExpandQuot hr y m +
      ∑ k : Fin r, C (newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le := by
  rcases r with _ | r'
  · exact absurd hr (lt_irrefl 0)
  induction m with
  | zero => rw [pow_zero, newtonExpandQuot, mul_zero, zero_add, Fin.sum_univ_succ]; simp
  | succ m ih =>
    rw [pow_succ', ih, mul_add, Finset.mul_sum]
    have hX : ∀ k : Fin (r' + 1),
        X * newtonPoly y k.val k.isLt.le =
          newtonPoly y (k.val + 1) k.isLt + C (y k) * newtonPoly y k.val k.isLt.le := by
      intro k; rw [newtonPoly_succ y k.isLt]
      have hk_eq : (⟨k.val, k.isLt⟩ : Fin (r' + 1)) = k := by ext; rfl
      rw [hk_eq]; ring
    have hsplit :
        (∑ k : Fin (r' + 1), X * (C (newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le)) =
          (∑ k : Fin (r' + 1), C (newtonExpandCoeff y m k) * newtonPoly y (k.val + 1) k.isLt) +
          ∑ k : Fin (r' + 1), C (y k * newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm X, hX k, map_mul]; ring
    have hshift1 :
        (∑ k : Fin (r' + 1), C (newtonExpandCoeff y m k) * newtonPoly y (k.val + 1) k.isLt) =
          (∑ k : Fin r', C (newtonExpandCoeff y m k.castSucc) *
            newtonPoly y k.succ.val k.succ.isLt.le) +
          newtonPoly y (r' + 1) le_rfl * C (newtonExpandCoeff y m (Fin.last r')) := by
      rw [Fin.sum_univ_castSucc, mul_comm (C (newtonExpandCoeff y m (Fin.last r')))]; rfl
    have hshift2 :
        (∑ k : Fin (r' + 1),
            C (if hk : 0 < k.val then newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0) *
              newtonPoly y k.val k.isLt.le) =
          ∑ k : Fin r',
            C (newtonExpandCoeff y m k.castSucc) * newtonPoly y k.succ.val k.succ.isLt.le := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [dite_eq_left (by simp : 0 < k.succ.val)]; rfl
    have hsum :
        (∑ k : Fin (r' + 1),
            C (if hk : 0 < k.val then newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0) *
              newtonPoly y k.val k.isLt.le) +
          (∑ k : Fin (r' + 1),
            C (y k * newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le) =
          ∑ k : Fin (r' + 1), C (newtonExpandCoeff y (m + 1) k) * newtonPoly y k.val k.isLt.le := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [newtonExpandCoeff_succ, map_add]; ring
    rw [hsplit, hshift1, ← hshift2, newtonExpandQuot, mul_add, ← add_assoc]
    have hkLast : (⟨r' + 1 - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : Fin (r' + 1)) = Fin.last r' := by
      ext; simp
    rw [hkLast]
    have hre :
        X * (newtonPoly y (r' + 1) le_rfl * newtonExpandQuot hr y m) +
            (∑ k : Fin (r' + 1), C (if hk : 0 < k.val then
                newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0) *
                newtonPoly y k.val k.isLt.le +
              newtonPoly y (r' + 1) le_rfl * C (newtonExpandCoeff y m (Fin.last r'))) +
            ∑ k : Fin (r' + 1), C (y k * newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le =
          newtonPoly y (r' + 1) le_rfl *
              (X * newtonExpandQuot hr y m + C (newtonExpandCoeff y m (Fin.last r'))) +
            ((∑ k : Fin (r' + 1), C (if hk : 0 < k.val then
                newtonExpandCoeff y m ⟨k.val - 1, by omega⟩ else 0) *
                newtonPoly y k.val k.isLt.le) +
              ∑ k : Fin (r' + 1), C (y k * newtonExpandCoeff y m k) *
                newtonPoly y k.val k.isLt.le) := by ring
    rw [hre, hsum, mul_add]

/-- The remainder sum `∑ k : Fin r, C (newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le`
equals `X ^ m %ₘ newtonPoly y r le_rfl`. -/
theorem sum_C_mul_newtonPoly_eq_modByMonic {r : ℕ} (hr : 0 < r) (y : Fin r → R) (m : ℕ) :
    (∑ k : Fin r, C (newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le) =
      X ^ m %ₘ newtonPoly y r le_rfl := by
  nontriviality R
  let P := newtonPoly y r le_rfl
  let rem := ∑ k : Fin r, C (newtonExpandCoeff y m k) * newtonPoly y k.val k.isLt.le
  have hP_monic : P.Monic := monic_newtonPoly y r le_rfl
  have hrem_deg : rem.degree < P.degree := by
    rw [degree_eq_natDegree hP_monic.ne_zero, natDegree_newtonPoly]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun k _ ↦ ?_)
    refine lt_of_le_of_lt (degree_mul_le _ _)
      (lt_of_le_of_lt (add_le_add degree_C_le degree_le_natDegree) ?_)
    rw [natDegree_newtonPoly, zero_add]; exact Nat.cast_lt.mpr k.isLt
  have heq : rem + P * newtonExpandQuot hr y m = X ^ m := by
    rw [add_comm]; exact (X_pow_eq_newtonPoly_mul_add_sum hr y m).symm
  exact (div_modByMonic_unique (newtonExpandQuot hr y m) rem hP_monic ⟨heq, hrem_deg⟩).2.symm

/-- Node evaluation identity: `y i ^ m` expands in the Newton basis evaluations
`(newtonPoly y k).eval (y i)` with coefficients `newtonExpandCoeff y m k`. -/
theorem pow_eval_eq_sum_newtonPoly {r : ℕ} (hr : 0 < r) (y : Fin r → R) (m : ℕ) (i : Fin r) :
    y i ^ m =
      ∑ k : Fin r, (newtonPoly y k.val k.isLt.le).eval (y i) * newtonExpandCoeff y m k := by
  have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → R[X]),
      (∑ k ∈ s, f k).eval (y i) = ∑ k ∈ s, (f k).eval (y i) := fun s f ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  have heq := congr_arg (eval (y i)) (X_pow_eq_newtonPoly_mul_add_sum hr y m)
  simp only [eval_pow, eval_X, eval_add, eval_mul, eval_newtonPoly_full, zero_mul, zero_add] at heq
  rw [heq, hsum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, mul_comm]

end NewtonBasis

end Polynomial

/-! ### Part 2: Layered Tree Monomial Matrix and Last-Layer Pruning -/

namespace Matrix.LayeredTree

section MonomialMatrixAndPruning

variable {n : ℕ}

/-- The `T.width (Fin.last n) × T.monomialExponents` monomial matrix of a labeled layered tree
`T` with node labels `x i v : R`, whose `(leaf, m)`-entry is
`∏ i, x i (T.ancestor leaf i) ^ m i`. -/
def monomialMatrix {R : Type*} [CommRing R] (T : LayeredTree n)
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R) :
    Matrix (Fin (T.width (Fin.last n))) (T.monomialExponents) R :=
  Matrix.of fun (leaf : Fin (T.width (Fin.last n))) (m : T.monomialExponents) ↦
    ∏ i : Fin (n + 1), x i (T.ancestor leaf i) ^ (m : Fin (n + 1) → ℕ) i

/-- Definitional equation for `LayeredTree.monomialMatrix`. -/
theorem monomialMatrix_def {R : Type*} [CommRing R] (T : LayeredTree n)
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R) :
    T.monomialMatrix x =
      Matrix.of fun (leaf : Fin (T.width (Fin.last n))) (m : T.monomialExponents) ↦
        ∏ i : Fin (n + 1), x i (T.ancestor leaf i) ^ (m : Fin (n + 1) → ℕ) i := rfl

/-- Entrywise evaluation of `LayeredTree.monomialMatrix`. -/
@[simp, grind =]
theorem monomialMatrix_apply {R : Type*} [CommRing R] (T : LayeredTree n)
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (leaf : Fin (T.width (Fin.last n))) (m : T.monomialExponents) :
    T.monomialMatrix x leaf m =
      ∏ i : Fin (n + 1), x i (T.ancestor leaf i) ^ (m : Fin (n + 1) → ℕ) i := rfl

/-- Vertices at layer `i.castSucc` of `T : LayeredTree (n + 1)` that have at least one
descendant `a` at layer `n` with at least `d` children in layer `n + 1`. -/
def pruneVerts (T : LayeredTree (n + 1)) (d : ℕ) (i : Fin (n + 1)) :
    Finset (Fin (T.width i.castSucc)) :=
  Finset.univ.filter fun u ↦
    ∃ a : Fin (T.width (Fin.last n).castSucc),
      T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) a = u ∧
        d ≤ (T.children (Fin.last n) a).card

/-- Membership characterization for `LayeredTree.pruneVerts`. -/
@[simp, grind =]
theorem mem_pruneVerts (T : LayeredTree (n + 1)) (d : ℕ) (i : Fin (n + 1))
    (u : Fin (T.width i.castSucc)) :
    u ∈ T.pruneVerts d i ↔
      ∃ a : Fin (T.width (Fin.last n).castSucc),
        T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) a = u ∧
          d ≤ (T.children (Fin.last n) a).card := by simp [pruneVerts]

/-- At layer `Fin.last n`, `u ∈ T.pruneVerts d (Fin.last n)` iff
`d ≤ (T.children (Fin.last n) u).card`. -/
theorem mem_pruneVerts_last (T : LayeredTree (n + 1)) (d : ℕ)
    (u : Fin (T.width (Fin.last n).castSucc)) :
    u ∈ T.pruneVerts d (Fin.last n) ↔ d ≤ (T.children (Fin.last n) u).card := by
  rw [mem_pruneVerts]
  exact ⟨fun ⟨a, ha, hd⟩ ↦ by rw [T.ancestorTo_self] at ha; exact ha ▸ hd,
    fun hd ↦ ⟨u, T.ancestorTo_self _ u, hd⟩⟩

lemma mem_pruneVerts_castSucc (T : LayeredTree (n + 1)) (d : ℕ) (r : Fin n)
    (u : Fin (T.width r.castSucc.castSucc)) :
    u ∈ T.pruneVerts d r.castSucc ↔
      ∃ v ∈ T.children r.castSucc u, v ∈ T.pruneVerts d r.succ := by
  rw [mem_pruneVerts]
  constructor
  · rintro ⟨a, ha, hd⟩
    refine ⟨T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r.succ)) a, ?_, ?_⟩
    · rw [T.mem_children, ← T.ancestorTo_succ_left]; exact ha
    · rw [mem_pruneVerts]; exact ⟨a, rfl, hd⟩
  · rintro ⟨v, hv_c, hv_p⟩
    rw [mem_pruneVerts] at hv_p
    obtain ⟨a, ha, hd⟩ := hv_p
    rw [T.mem_children] at hv_c
    exact ⟨a, by
      rw [T.ancestorTo_succ_left (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r.succ)), ha,
        hv_c], hd⟩

lemma card_pruneVerts_pos (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n)) (i : Fin (n + 1)) :
    0 < (T.pruneVerts d i).card := by
  obtain ⟨a₀, ha₀⟩ := T.exists_card_children_eq_maxBranching (Fin.last n)
  exact Finset.card_pos.mpr ⟨T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) a₀,
    (T.mem_pruneVerts d i _).mpr ⟨a₀, rfl, ha₀ ▸ hd⟩⟩

private lemma orderIso_val_symm {α : Type*} [LinearOrder α] (s : Finset α)
    (x : {a // a ∈ s}) : ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm x)).val = x.val := by
  rw [OrderIso.apply_symm_apply]

/-- The pruned `n`-layer tree obtained by retaining only vertices of `T : LayeredTree (n + 1)`
that have a descendant at layer `n` with at least `d` children. -/
def pruneLast (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n)) : LayeredTree n where
  width i := (T.pruneVerts d i).card
  width_pos i := card_pruneVerts_pos T d hd i
  parent r b :=
    let v := ((T.pruneVerts d r.succ).orderIsoOfFin rfl b).val
    have hu : T.parent r.castSucc v ∈ T.pruneVerts d r.castSucc :=
      (mem_pruneVerts_castSucc T d r _).mpr
        ⟨v, (T.mem_children).mpr rfl, ((T.pruneVerts d r.succ).orderIsoOfFin rfl b).property⟩
    ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl).symm ⟨T.parent r.castSucc v, hu⟩
  parent_surjective r a := by
    obtain ⟨v, hv_c, hv_p⟩ := (mem_pruneVerts_castSucc T d r
      ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl a).val).mp
      ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl a).property
    refine ⟨((T.pruneVerts d r.succ).orderIsoOfFin rfl).symm ⟨v, hv_p⟩, ?_⟩
    apply ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl).injective; ext
    simp_rw [orderIso_val_symm]; exact congrArg Fin.val ((T.mem_children).mp hv_c)

private def pruneEmb (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n)) (i : Fin (n + 1)) :
    Fin ((T.pruneLast d hd).width i) ↪o Fin (T.width i.castSucc) :=
  (T.pruneVerts d i).orderEmbOfFin rfl

private lemma pruneEmb_mem (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n)) (i : Fin (n + 1))
    (u' : Fin ((T.pruneLast d hd).width i)) : pruneEmb T d hd i u' ∈ T.pruneVerts d i :=
  (T.pruneVerts d i).orderEmbOfFin_mem rfl u'

private lemma pruneEmb_parent (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n)) (r : Fin n)
    (b' : Fin ((T.pruneLast d hd).width r.succ)) :
    pruneEmb T d hd r.castSucc ((T.pruneLast d hd).parent r b') =
      T.parent r.castSucc (pruneEmb T d hd r.succ b') :=
  orderIso_val_symm (T.pruneVerts d r.castSucc) ⟨T.parent r.castSucc _, _⟩

private lemma pruneEmb_ancestor (T : LayeredTree (n + 1)) (d : ℕ)
    (hd : d ≤ T.maxBranching (Fin.last n))
    (leaf' : Fin ((T.pruneLast d hd).width (Fin.last n))) (i : Fin (n + 1)) :
    pruneEmb T d hd i ((T.pruneLast d hd).ancestor leaf' i) =
      T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
        (pruneEmb T d hd (Fin.last n) leaf') := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast r ih =>
    rw [← (T.pruneLast d hd).parent_ancestor leaf' r, pruneEmb_parent, ih, ← T.ancestorTo_succ_left]

private lemma mem_pruneVerts_of_mem_thresholdSet (T : LayeredTree (n + 1)) {d : ℕ} (_hd1 : 1 ≤ d)
    (e' : Fin n → ℕ) (he' : ∀ r, 1 ≤ e' r) (i : Fin (n + 1))
    (u : Fin (T.width i.castSucc)) (hu : u ∈ T.thresholdSet i.castSucc (Fin.snoc e' d)) :
    u ∈ T.pruneVerts d i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [mem_thresholdSet_castSucc, Fin.snoc_last] at hu
    have hu' : d ≤ (T.children (Fin.last n) u ∩
        T.thresholdSet (Fin.last (n + 1)) (Fin.snoc e' d)).card := hu
    rw [T.thresholdSet_last, Finset.inter_univ] at hu'
    exact (T.mem_pruneVerts_last d u).mpr hu'
  | cast r ih =>
    rw [mem_thresholdSet_castSucc] at hu
    have hpos : 0 < (T.children r.castSucc u ∩
        T.thresholdSet r.succ.castSucc (Fin.snoc e' d)).card :=
      lt_of_lt_of_le (by simp only [Fin.snoc_castSucc]; exact he' r) hu
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hv
    exact (mem_pruneVerts_castSucc T d r u).mpr ⟨v, hv.1, ih v hv.2⟩

private lemma mem_thresholdSet_pruneLast_iff (T : LayeredTree (n + 1)) {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ T.maxBranching (Fin.last n)) (e' : Fin n → ℕ) (he' : ∀ r, 1 ≤ e' r)
    (i : Fin (n + 1)) (u' : Fin ((T.pruneLast d hd2).width i)) :
    u' ∈ (T.pruneLast d hd2).thresholdSet i e' ↔
      pruneEmb T d hd2 i u' ∈ T.thresholdSet i.castSucc (Fin.snoc e' d) := by
  let T_d := T.pruneLast d hd2
  induction i using Fin.reverseInduction with
  | last =>
    have hu := pruneEmb_mem T d hd2 (Fin.last n) u'
    rw [T.mem_pruneVerts_last] at hu; simp [hu]
  | cast r ih =>
    rw [T_d.mem_thresholdSet_castSucc, T.mem_thresholdSet_castSucc, Fin.snoc_castSucc]
    suffices hcard : (T_d.children r u' ∩ T_d.thresholdSet r.succ e').card =
        (T.children r.castSucc (pruneEmb T d hd2 r.castSucc u') ∩
          T.thresholdSet r.castSucc.succ (Fin.snoc e' d)).card by rw [hcard]
    refine Finset.card_bij (fun v' _ ↦ pruneEmb T d hd2 r.succ v') ?_
      (fun _ _ _ _ heq ↦ (pruneEmb T d hd2 r.succ).injective heq) ?_
    · intro v' hv'
      simp only [Finset.mem_inter, T_d.mem_children] at hv'
      rw [Finset.mem_inter, T.mem_children, ← pruneEmb_parent, hv'.1]
      exact ⟨rfl, (ih v').mp hv'.2⟩
    · intro v hv
      rw [Finset.mem_inter, T.mem_children] at hv
      have hv_prune := mem_pruneVerts_of_mem_thresholdSet T hd1 e' he' r.succ v hv.2
      let v' : Fin (T_d.width r.succ) :=
        ((T.pruneVerts d r.succ).orderIsoOfFin rfl).symm ⟨v, hv_prune⟩
      have hv'_eq : pruneEmb T d hd2 r.succ v' = v :=
        orderIso_val_symm (T.pruneVerts d r.succ) ⟨v, hv_prune⟩
      refine ⟨v', ?_, hv'_eq⟩
      simp only [Finset.mem_inter, T_d.mem_children]
      refine ⟨?_, (ih v').mpr (hv'_eq ▸ hv.2)⟩
      apply (pruneEmb T d hd2 r.castSucc).injective
      rw [pruneEmb_parent, hv'_eq, hv.1]

private lemma card_thresholdSet_zero_snoc (T : LayeredTree (n + 1)) {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ T.maxBranching (Fin.last n)) (e' : Fin n → ℕ) (he' : ∀ r, 1 ≤ e' r) :
    (T.thresholdSet 0 (Fin.snoc e' d)).card = ((T.pruneLast d hd2).thresholdSet 0 e').card := by
  symm
  refine Finset.card_bij (fun u' _ ↦ pruneEmb T d hd2 0 u')
    (fun u' hu' ↦ (mem_thresholdSet_pruneLast_iff T hd1 hd2 e' he' 0 u').mp hu')
    (fun _ _ _ _ heq ↦ (pruneEmb T d hd2 0).injective heq) ?_
  intro u hu
  have hu_prune := mem_pruneVerts_of_mem_thresholdSet T hd1 e' he' 0 u hu
  let u' := ((T.pruneVerts d 0).orderIsoOfFin rfl).symm ⟨u, hu_prune⟩
  have hu'_eq : pruneEmb T d hd2 0 u' = u := orderIso_val_symm (T.pruneVerts d 0) ⟨u, hu_prune⟩
  exact ⟨u', (mem_thresholdSet_pruneLast_iff T hd1 hd2 e' he' 0 u').mpr (hu'_eq ▸ hu), hu'_eq⟩

private lemma snoc_mem_monomialExponents_iff (T : LayeredTree (n + 1))
    (m' : Fin (n + 1) → ℕ) (k : ℕ) :
    Fin.snoc m' k ∈ T.monomialExponents ↔
      ∃ (hk : k + 1 ≤ T.maxBranching (Fin.last n)),
        m' ∈ (T.pruneLast (k + 1) hk).monomialExponents := by
  rw [mem_monomialExponents]
  have hsnoc : (fun j : Fin (n + 1) ↦ (Fin.snoc m' k : Fin (n + 2) → ℕ) j.succ + 1) =
      Fin.snoc (fun r : Fin n ↦ m' r.succ + 1) (k + 1) := by
    ext j
    exact Fin.lastCases (by simp)
      (fun r ↦ by rw [show r.castSucc.succ = r.succ.castSucc from rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc]) j
  have h0 : (Fin.snoc m' k : Fin (n + 2) → ℕ) 0 = m' 0 := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
  rw [hsnoc, h0]
  by_cases hk : k + 1 ≤ T.maxBranching (Fin.last n)
  · rw [card_thresholdSet_zero_snoc T (Nat.succ_pos k) hk _ (fun _ ↦ Nat.succ_pos _)]
    exact ⟨fun hm ↦ ⟨hk, (mem_monomialExponents _).mpr hm⟩,
      fun ⟨_, hm⟩ ↦ (mem_monomialExponents _).mp hm⟩
  · have hemp : T.thresholdSet 0 (Fin.snoc (fun r : Fin n ↦ m' r.succ + 1) (k + 1)) = ∅ := by
      refine T.thresholdSet_zero_eq_empty_of_maxBranching_lt
        (Fin.lastCases (by simp) (fun r ↦ by simp)) ⟨Fin.last n, ?_⟩
      simp only [Fin.snoc_last]; omega
    rw [hemp, Finset.card_empty]
    exact ⟨fun h ↦ False.elim (Nat.not_lt_zero _ h), fun ⟨hk', _⟩ ↦ False.elim (hk hk')⟩

private lemma snoc_threshold_ext (n : ℕ) (r : Fin n) (d : ℕ)
    (f : Fin ((n + 1) - r.castSucc.val) → ℕ)
    (hf : f ⟨n - r.val, by simp only [Fin.val_castSucc]; omega⟩ = d) :
    (fun s : Fin (n + 1) ↦
      if hs : r.castSucc.val ≤ s.val then
        f ⟨s.val - r.castSucc.val, by have := s.isLt; omega⟩
      else 1) =
      Fin.snoc (fun s : Fin n ↦
        if hs : r.val ≤ s.val then
          f ⟨s.val - r.val, by simp only [Fin.val_castSucc]; have := s.isLt; omega⟩
        else 1) d := by
  ext s
  refine Fin.lastCases ?_ (fun t ↦ ?_) s
  · have hs : r.castSucc.val ≤ (Fin.last n).val := by simp [r.isLt.le]
    have heq_idx : (⟨(Fin.last n).val - r.castSucc.val,
        by have := (Fin.last n).isLt; omega⟩ : Fin ((n + 1) - r.castSucc.val)) =
        ⟨n - r.val, by simp only [Fin.val_castSucc]; omega⟩ := by ext; simp
    rw [dite_eq_left hs, heq_idx, hf, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    by_cases ht : r.val ≤ t.val
    · rw [dite_eq_left ht, dite_eq_left (by simpa using ht)]; rfl
    · rw [dite_eq_right ht, dite_eq_right (by simpa using ht)]

private def pruneSibExp (T : LayeredTree (n + 1)) (i : Fin (n + 1))
    (p q : Fin (T.width i.castSucc)) (d : ℕ) : ℕ :=
  if h : 1 ≤ d ∧ d ≤ T.maxBranching (Fin.last n) ∧
      p ∈ T.pruneVerts d i ∧ q ∈ T.pruneVerts d i then
    (T.pruneLast d h.2.1).siblingExponent i
      (((T.pruneVerts d i).orderIsoOfFin rfl).symm ⟨p, h.2.2.1⟩)
      (((T.pruneVerts d i).orderIsoOfFin rfl).symm ⟨q, h.2.2.2⟩)
  else 0

private lemma sum_pruneSibExp (T : LayeredTree (n + 1)) (i : Fin (n + 1))
    {p q : Fin (T.width i.castSucc)} (hpq : p ≠ q) :
    ∑ d ∈ Finset.Icc 1 (T.maxBranching (Fin.last n)), pruneSibExp T i p q d =
      T.siblingExponent i.castSucc p q := by
  induction i using Fin.lastCases with
  | last =>
    have hterm : ∀ d ∈ Finset.Icc 1 (T.maxBranching (Fin.last n)),
        pruneSibExp T (Fin.last n) p q d =
          if p ∈ T.pruneVerts d (Fin.last n) ∧ q ∈ T.pruneVerts d (Fin.last n) then 1 else 0 := by
      intro d hd; rw [Finset.mem_Icc] at hd
      by_cases hpq_mem : p ∈ T.pruneVerts d (Fin.last n) ∧ q ∈ T.pruneVerts d (Fin.last n)
      · simp only [pruneSibExp, hd.1, hd.2, hpq_mem.1, hpq_mem.2, and_self, ↓reduceDIte, ↓reduceIte]
        exact (T.pruneLast d hd.2).siblingExponent_last
          (((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl).symm ⟨p, hpq_mem.1⟩)
          (((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl).symm ⟨q, hpq_mem.2⟩)
      · dsimp only [pruneSibExp]
        rw [dite_eq_right (fun (h : 1 ≤ d ∧ d ≤ T.maxBranching (Fin.last n) ∧
            p ∈ T.pruneVerts d (Fin.last n) ∧ q ∈ T.pruneVerts d (Fin.last n)) ↦ hpq_mem h.2.2),
          ite_eq_right (fun (h : p ∈ T.pruneVerts d (Fin.last n) ∧
            q ∈ T.pruneVerts d (Fin.last n)) ↦ hpq_mem h)]
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter,
      T.siblingExponent_eq_card_thresholdSet_eq_two_of_le (Fin.last n) hpq
        (B := fun _ ↦ T.maxBranching (Fin.last n)) (fun k ↦ by
          have hk0 : k = ⟨0, by simp⟩ :=
            Fin.ext (by have := k.isLt; simp only [Fin.val_last] at *; omega)
          subst hk0
          simpa [Fin.last] using T.maxBranching_truncatedTree_le (Fin.last n) hpq ⟨0, by simp⟩)]
    let r₀ : Fin ((n + 1) - (Fin.last n).val) := ⟨0, by simp⟩
    refine Finset.card_bij (fun d _ _ ↦ d) ?_ (fun _ _ _ _ h ↦ congrFun h r₀) ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc, T.mem_pruneVerts_last, T.mem_pruneVerts_last] at hd
      rw [Finset.mem_filter, Fintype.mem_piFinset,
        T.card_truncatedTree_thresholdSet_zero_eq_two_iff (Fin.last n) hpq]
      have hinter : ∀ u : Fin (T.width (Fin.last n).castSucc),
          (T.children (Fin.last n) u ∩ T.thresholdSet (Fin.last n).succ
            (fun r : Fin (n + 1) ↦ if h : (Fin.last n).val ≤ r.val then d else 1)).card =
            (T.children (Fin.last n) u).card := fun u ↦ by
        have hth : T.thresholdSet (Fin.last n).succ
            (fun r : Fin (n + 1) ↦ if h : (Fin.last n).val ≤ r.val then d else 1) =
            Finset.univ := T.thresholdSet_last _
        rw [hth, Finset.inter_univ]
      refine ⟨fun _ ↦ Finset.mem_Icc.mpr hd.1, ?_, ?_⟩
      · rw [T.mem_thresholdSet_castSucc, hinter p]
        simpa [dite_eq_left (Nat.le_succ n)] using hd.2.1
      · rw [T.mem_thresholdSet_castSucc, hinter q]
        simpa [dite_eq_left (Nat.le_succ n)] using hd.2.2
    · intro d' hd'
      rw [Finset.mem_filter, Fintype.mem_piFinset,
        T.card_truncatedTree_thresholdSet_zero_eq_two_iff (Fin.last n) hpq] at hd'
      refine ⟨d' r₀, ?_, funext fun r ↦ ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc, T.mem_pruneVerts_last, T.mem_pruneVerts_last]
        have hp_mem := hd'.2.1; have hq_mem := hd'.2.2
        rw [T.mem_thresholdSet_castSucc] at hp_mem hq_mem
        have hinter : ∀ u : Fin (T.width (Fin.last n).castSucc),
            (T.children (Fin.last n) u ∩ T.thresholdSet (Fin.last n).succ
              (fun r : Fin (n + 1) ↦
                if h : (Fin.last n).val ≤ r.val then
                  d' ⟨r.val - (Fin.last n).val, by have := r.isLt; omega⟩
                else 1)).card = (T.children (Fin.last n) u).card := fun u ↦ by
          have hth : T.thresholdSet (Fin.last n).succ
              (fun r : Fin (n + 1) ↦
                if h : (Fin.last n).val ≤ r.val then
                  d' ⟨r.val - (Fin.last n).val, by have := r.isLt; omega⟩
                else 1) = Finset.univ := T.thresholdSet_last _
          rw [hth, Finset.inter_univ]
        rw [hinter p] at hp_mem; rw [hinter q] at hq_mem
        have hr_eq : (⟨(Fin.last n).val - (Fin.last n).val,
            by have := (Fin.last n).isLt; omega⟩ :
            Fin ((n + 1) - (Fin.last n).val)) = r₀ := Fin.ext (by simp [r₀])
        simp only [le_rfl, ↓reduceDIte, hr_eq] at hp_mem hq_mem
        exact ⟨Finset.mem_Icc.mp (hd'.1 r₀), hp_mem, hq_mem⟩
      · have hr0 : r = r₀ := Fin.ext (by have := r.isLt; simp only [Fin.val_last, r₀] at *; omega)
        rw [hr0]
  | cast r =>
    let B : Fin ((n + 1) - r.castSucc.val) → ℕ :=
      fun k ↦ T.maxBranching ⟨r.castSucc.val + k.val, by have := k.isLt; omega⟩
    rw [T.siblingExponent_eq_card_thresholdSet_eq_two_of_le r.castSucc hpq (B := B)
      (fun k ↦ T.maxBranching_truncatedTree_le r.castSucc hpq k)]
    let box := Fintype.piFinset fun k : Fin ((n + 1) - r.castSucc.val) ↦ Finset.Icc 1 (B k)
    let S_full := box.filter fun d_full ↦
      ((T.truncatedTree r.castSucc p q hpq).thresholdSet 0 d_full).card = 2
    let idxLast : Fin ((n + 1) - r.castSucc.val) :=
      ⟨n - r.val, by simp only [Fin.val_castSucc]; omega⟩
    have hB_last : B idxLast = T.maxBranching (Fin.last n) := by
      dsimp only [B, idxLast]; congr 1
      exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
    have hpart : S_full.card = ∑ d ∈ Finset.Icc 1 (T.maxBranching (Fin.last n)),
        (S_full.filter fun d_full ↦ d_full idxLast = d).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d_full
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S_full, box,
          Fintype.mem_piFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, hB_last ▸ h1 idxLast, ⟨h1, h2⟩, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.mpr fun d_full h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    let extFn : (Fin ((n + 1) - r.castSucc.val) → ℕ) → Fin n → ℕ := fun f s ↦
      if hs : r.val ≤ s.val then
        f ⟨s.val - r.val, by simp only [Fin.val_castSucc]; have := s.isLt; omega⟩
      else 1
    have hextFn_pos : ∀ f ∈ box, ∀ s, 1 ≤ extFn f s := fun f hf s ↦ by
      by_cases hs : r.val ≤ s.val
      · simp only [extFn, hs, ↓reduceDIte]
        exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf _)).1
      · dsimp only [extFn]; rw [dite_eq_right hs]
    by_cases hpq_mem : p ∈ T.pruneVerts d r.castSucc ∧ q ∈ T.pruneVerts d r.castSucc
    · rw [pruneSibExp, dite_eq_left ⟨hd.1, hd.2, hpq_mem.1, hpq_mem.2⟩]
      let T_d := T.pruneLast d hd.2
      let p_d : Fin (T_d.width r.castSucc) :=
        ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl).symm ⟨p, hpq_mem.1⟩
      let q_d : Fin (T_d.width r.castSucc) :=
        ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl).symm ⟨q, hpq_mem.2⟩
      have hpq_d : p_d ≠ q_d := fun heq ↦ hpq (by
        simpa [p_d, q_d] using congrArg
          (fun x ↦ ((T.pruneVerts d r.castSucc).orderIsoOfFin rfl x).val) heq)
      have hp_emb : pruneEmb T d hd.2 r.castSucc p_d = p :=
        orderIso_val_symm (T.pruneVerts d r.castSucc) ⟨p, hpq_mem.1⟩
      have hq_emb : pruneEmb T d hd.2 r.castSucc q_d = q :=
        orderIso_val_symm (T.pruneVerts d r.castSucc) ⟨q, hpq_mem.2⟩
      let B_d : Fin (n - r.val) → ℕ :=
        fun k ↦ T.maxBranching ⟨r.val + k.val, by have := k.isLt; omega⟩
      rw [T_d.siblingExponent_eq_card_thresholdSet_eq_two_of_le r hpq_d (B := B_d) (fun k ↦ by
        have hmax := T_d.maxBranching_truncatedTree_le r hpq_d k
        have hle_T : T_d.maxBranching ⟨r.val + k.val, Nat.add_lt_of_lt_sub' k.isLt⟩ ≤ B_d k := by
          rw [maxBranching_def, Finset.sup_le_iff]; intro a' _
          let jr : Fin n := ⟨r.val + k.val, Nat.add_lt_of_lt_sub' k.isLt⟩
          let u := ((T.pruneVerts d jr.castSucc).orderIsoOfFin rfl a').val
          have hcard : (T_d.children jr a').card ≤ (T.children jr.castSucc u).card := by
            refine Finset.card_le_card_of_injOn
              (fun v' ↦ ((T.pruneVerts d jr.succ).orderIsoOfFin rfl v').val)
              (fun v' hv' ↦ ?_) (fun _ _ _ _ heq ↦
                ((T.pruneVerts d jr.succ).orderIsoOfFin rfl).injective (Subtype.ext heq))
            rw [Finset.mem_coe, T_d.mem_children] at hv'; rw [Finset.mem_coe, T.mem_children]
            have hpar := congrArg
              (fun x ↦ ((T.pruneVerts d jr.castSucc).orderIsoOfFin rfl x).val) hv'
            dsimp only [T_d, pruneLast] at hpar; simpa [u] using hpar
          exact le_trans hcard (T.card_children_le_maxBranching jr.castSucc u)
        exact le_trans hmax hle_T)]
      refine Finset.card_bij
        (fun (d_pref : Fin (n - r.val) → ℕ) _ (k : Fin ((n + 1) - r.castSucc.val)) ↦
          if hk : k.val < n - r.val then d_pref ⟨k.val, hk⟩ else d)
        ?_ (fun _ _ _ _ heq ↦ funext fun k ↦ by
          have hk' : k.val < (n + 1) - r.castSucc.val := by simp only [Fin.val_castSucc]; omega
          simpa [k.isLt] using congrFun heq ⟨k.val, hk'⟩) ?_
      · intro d_pref hd_pref
        rw [Finset.mem_filter, Fintype.mem_piFinset,
          T_d.card_truncatedTree_thresholdSet_zero_eq_two_iff r hpq_d] at hd_pref
        let d_full : Fin ((n + 1) - r.castSucc.val) → ℕ :=
          fun k ↦ if hk : k.val < n - r.val then d_pref ⟨k.val, hk⟩ else d
        have hd_full_box : d_full ∈ box := by
          rw [Fintype.mem_piFinset]; intro k
          by_cases hk : k.val < n - r.val
          · have hB_eq : B k = B_d ⟨k.val, hk⟩ := by simp [B, B_d]
            simpa [d_full, hk, hB_eq] using hd_pref.1 ⟨k.val, hk⟩
          · have hk_eq : k = idxLast := by ext; have := k.isLt; simp [idxLast] at *; omega
            dsimp only [d_full]; rw [dite_eq_right hk, hk_eq, hB_last]; exact Finset.mem_Icc.mpr hd
        have hd_full_last : d_full idxLast = d := by simp [d_full, idxLast]
        have he'_pref : (fun s : Fin n ↦
            if hs : r ≤ s then d_pref ⟨s.val - r.val, by have := s.isLt; omega⟩ else 1) =
            extFn d_full := by
          ext s; dsimp only [extFn, d_full]
          by_cases h1 : r ≤ s
          · have h2 : r.val ≤ s.val := h1
            have hlt : s.val - r.val < n - r.val := by have := s.isLt; omega
            rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left hlt]
          · have h2 : ¬(r.val ≤ s.val) := h1
            rw [dite_eq_right h1, dite_eq_right h2]
        have hext_eq : (fun s : Fin n ↦
            if hs : r.val ≤ s.val then
              d_full ⟨s.val - r.val, by simp only [Fin.val_castSucc]; have := s.isLt; omega⟩
            else 1) =
            extFn d_full := by ext s; dsimp only [extFn]
        rw [Finset.mem_filter, Finset.mem_filter,
          T.card_truncatedTree_thresholdSet_zero_eq_two_iff r.castSucc hpq,
          snoc_threshold_ext n r d d_full hd_full_last, hext_eq, ← he'_pref]
        have he_pos : ∀ s : Fin n, 1 ≤ if hs : r ≤ s then
            d_pref ⟨s.val - r.val, by have := s.isLt; omega⟩ else 1 := fun s ↦ by
          by_cases hs : r ≤ s
          · rw [dite_eq_left hs]; exact (Finset.mem_Icc.mp (hd_pref.1 _)).1
          · rw [dite_eq_right hs]
        have hp_th := (mem_thresholdSet_pruneLast_iff T hd.1 hd.2 _ he_pos r.castSucc p_d).mp
          hd_pref.2.1
        have hq_th := (mem_thresholdSet_pruneLast_iff T hd.1 hd.2 _ he_pos r.castSucc q_d).mp
          hd_pref.2.2
        rw [hp_emb] at hp_th; rw [hq_emb] at hq_th
        exact ⟨⟨hd_full_box, hp_th, hq_th⟩, hd_full_last⟩
      · intro d_full hd_full
        rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset,
          T.card_truncatedTree_thresholdSet_zero_eq_two_iff r.castSucc hpq] at hd_full
        let d_pref : Fin (n - r.val) → ℕ :=
          fun k ↦ d_full ⟨k.val, by simp only [Fin.val_castSucc]; have := k.isLt; omega⟩
        have hd_box : d_full ∈ box := Fintype.mem_piFinset.mpr hd_full.1.1
        have hp_mem := hd_full.1.2.1; have hq_mem := hd_full.1.2.2
        rw [snoc_threshold_ext n r d d_full hd_full.2] at hp_mem hq_mem
        rw [← hp_emb] at hp_mem; rw [← hq_emb] at hq_mem
        refine ⟨d_pref, ?_, ?_⟩
        · rw [Finset.mem_filter, Fintype.mem_piFinset,
            T_d.card_truncatedTree_thresholdSet_zero_eq_two_iff r hpq_d]
          refine ⟨fun k ↦ ?_,
            (mem_thresholdSet_pruneLast_iff T hd.1 hd.2 (extFn d_full)
              (hextFn_pos d_full hd_box) r.castSucc p_d).mpr hp_mem,
            (mem_thresholdSet_pruneLast_iff T hd.1 hd.2 (extFn d_full)
              (hextFn_pos d_full hd_box) r.castSucc q_d).mpr hq_mem⟩
          simpa [d_pref, show B ⟨k.val, by simp only [Fin.val_castSucc]; have := k.isLt; omega⟩ =
              B_d k from by simp [B, B_d]] using
            hd_full.1.1 ⟨k.val, by simp only [Fin.val_castSucc]; have := k.isLt; omega⟩
        · ext k; by_cases hk : k.val < n - r.val
          · simp [d_pref, hk]
          · have hk_eq : k = idxLast := by ext; have := k.isLt; simp [idxLast] at *; omega
            rw [dite_eq_right hk, hk_eq, hd_full.2]
    · rw [pruneSibExp, dite_eq_right (fun h ↦ hpq_mem h.2.2), eq_comm, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro d_full hd_full hlast
      rw [Finset.mem_filter, Fintype.mem_piFinset,
        T.card_truncatedTree_thresholdSet_zero_eq_two_iff r.castSucc hpq] at hd_full
      have hp_mem := hd_full.2.1; have hq_mem := hd_full.2.2
      rw [snoc_threshold_ext n r d d_full hlast] at hp_mem hq_mem
      exact hpq_mem ⟨mem_pruneVerts_of_mem_thresholdSet T hd.1 (extFn d_full)
        (hextFn_pos d_full (Fintype.mem_piFinset.mpr hd_full.1)) r.castSucc p hp_mem,
        mem_pruneVerts_of_mem_thresholdSet T hd.1 (extFn d_full)
        (hextFn_pos d_full (Fintype.mem_piFinset.mpr hd_full.1)) r.castSucc q hq_mem⟩

end MonomialMatrixAndPruning
end Matrix.LayeredTree
/-! ### Part 3: Determinant Factorization, Nonsingularity, and Witnesses -/
namespace Matrix
section DeterminantFactorization
private lemma exists_unit_mul_prod {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (h : ∀ a ∈ s, ∃ ε : ℤˣ, f a = (ε : R) * g a) :
    ∃ ε : ℤˣ, ∏ a ∈ s, f a = (ε : R) * ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, h₂⟩ := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    refine ⟨ε₁ * ε₂, ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h₁, h₂]; push_cast; ring

private lemma sameParent_succ_castSucc {n : ℕ} (T : LayeredTree (n + 1)) (r : Fin n)
    (p q : Fin (T.width r.succ.castSucc)) :
    T.SameParent r.succ.castSucc p q ↔ T.parent r.castSucc p = T.parent r.castSucc q :=
  T.sameParent_succ r.castSucc
    (Fin.cast (congrArg T.width (rfl : r.succ.castSucc = r.castSucc.succ)) p)
    (Fin.cast (congrArg T.width (rfl : r.succ.castSucc = r.castSucc.succ)) q)

private lemma sameParent_last_succ {n : ℕ} (T : LayeredTree (n + 1))
    (p q : Fin (T.width (Fin.last (n + 1)))) :
    T.SameParent (Fin.last (n + 1)) p q ↔
      T.parent (Fin.last n) p = T.parent (Fin.last n) q :=
  T.sameParent_succ (Fin.last n)
    (Fin.cast (congrArg T.width (rfl : Fin.last (n + 1) = (Fin.last n).succ)) p)
    (Fin.cast (congrArg T.width (rfl : Fin.last (n + 1) = (Fin.last n).succ)) q)

private lemma det_reindex_exists_unit {Idx₁ Idx₂ : Type} {Row Col R : Type*}
    [Fintype Idx₁] [DecidableEq Idx₁] [Fintype Idx₂] [DecidableEq Idx₂] [CommRing R]
    (A : Matrix Row Col R) (e₁ : Idx₁ ≃ Row) (e₁' : Idx₂ ≃ Row)
    (e₂ : Idx₁ ≃ Col) (e₂' : Idx₂ ≃ Col) (P : R)
    (h : ∃ ε : ℤˣ, (Matrix.reindex e₁.symm e₂.symm A).det = (ε : R) * P) :
    ∃ ε' : ℤˣ, (Matrix.reindex e₁'.symm e₂'.symm A).det = (ε' : R) * P := by
  obtain ⟨ε, hε⟩ := h
  have hre : Matrix.reindex e₁'.symm e₂'.symm A =
      Matrix.reindex (e₁.trans e₁'.symm) (e₂.trans e₂'.symm)
        (Matrix.reindex e₁.symm e₂.symm A) := by ext i j; simp
  rw [hre, Matrix.det_reindex, hε]
  refine ⟨Equiv.Perm.sign ((e₂.trans e₂'.symm).trans (e₁.trans e₁'.symm).symm) * ε, ?_⟩
  rw [Units.val_mul, Int.cast_mul, mul_assoc]

private lemma sigma_ext_cast {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂)
    (hb : b₁ = cast (congrArg β ha.symm) b₂) :
    (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  subst ha; cases hb; rfl

private lemma prod_filter_orderEmb {α β R : Type*} [CommRing R]
    [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β] [DecidableEq β]
    (f : α ↪o β) (P : α → α → Prop) [DecidableRel P] (Q : β → β → Prop) [DecidableRel Q]
    (hPQ : ∀ a₁ a₂, P a₁ a₂ ↔ Q (f a₁) (f a₂)) (g : β → β → R) :
    (∏ a₁ : α, ∏ a₂ ∈ Finset.univ.filter (fun a₂ ↦ a₁ < a₂ ∧ P a₁ a₂), g (f a₁) (f a₂)) =
      ∏ b₁ : β, ∏ b₂ ∈ Finset.univ.filter (fun b₂ ↦ b₁ < b₂ ∧ Q b₁ b₂),
        if b₁ ∈ Set.range f ∧ b₂ ∈ Set.range f then g b₁ b₂ else 1 := by
  classical
  simp_rw [Finset.prod_filter]
  have hrhs : (∏ b₁ : β, ∏ b₂ : β,
      if b₁ < b₂ ∧ Q b₁ b₂ then (if b₁ ∈ Set.range f ∧ b₂ ∈ Set.range f then g b₁ b₂ else 1)
      else 1) =
      ∏ b₁ ∈ Finset.univ.image f, ∏ b₂ ∈ Finset.univ.image f,
        if b₁ < b₂ ∧ Q b₁ b₂ then g b₁ b₂ else 1 := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
    · refine Finset.prod_congr rfl fun b₁ hb₁ ↦ ?_
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hb₁
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
      · refine Finset.prod_congr rfl fun b₂ hb₂ ↦ ?_
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hb₂; simp
      · intro b₂ _ hb₂; simp [show b₂ ∉ Set.range f by simpa using hb₂]
    · intro b₁ _ hb₁
      exact Finset.prod_eq_one fun b₂ _ ↦ by simp [show b₁ ∉ Set.range f by simpa using hb₁]
  rw [hrhs, Finset.prod_image (fun _ _ _ _ h ↦ f.injective h)]
  refine Finset.prod_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ f.injective h)]
  exact Finset.prod_congr rfl fun a₂ _ ↦ by simp [f.lt_iff_lt, hPQ a₁ a₂]

private noncomputable def canonicalMonomialEquiv {n : ℕ} (T : LayeredTree n) :
    Fin (T.width (Fin.last n)) ≃ T.monomialExponents :=
  Fintype.equivOfCardEq (by simp [T.card_monomialExponents])

private lemma det_monomialMatrix_zero (T : LayeredTree 0) {R : Type*} [CommRing R]
    (x : (i : Fin 1) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last 0)) ≃ T.monomialExponents) :
    ∃ ε : ℤˣ,
      (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det =
        (ε : R) * ∏ i : Fin 1, ∏ p : Fin (T.width i),
          ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent i p q),
            (x i p - x i q) ^ T.siblingExponent i p q := by
  let w := T.width 0
  let e₀ : Fin w ≃ T.monomialExponents :=
    { toFun := fun k ↦ ⟨fun _ ↦ k.val, by
        rw [T.mem_monomialExponents]; change k.val < (T.thresholdSet (Fin.last 0) _).card
        rw [T.thresholdSet_last, Finset.card_univ, Fintype.card_fin]; exact k.isLt⟩
      invFun := fun m ↦ ⟨(m : Fin 1 → ℕ) 0, by
        have hm := (T.mem_monomialExponents).mp m.property
        change (m : Fin 1 → ℕ) 0 < (T.thresholdSet (Fin.last 0) _).card at hm
        rwa [T.thresholdSet_last, Finset.card_univ, Fintype.card_fin] at hm⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext i; rw [Fin.eq_zero i] }
  refine det_reindex_exists_unit (T.monomialMatrix x) (Equiv.refl _) (Equiv.refl _) e₀ e _ ?_
  have hvand : Matrix.reindex (Equiv.refl _).symm e₀.symm (T.monomialMatrix x) =
      Matrix.vandermonde (x 0) := by
    ext leaf k
    simp only [Matrix.reindex_apply, Equiv.refl_symm, Matrix.submatrix_apply,
      LayeredTree.monomialMatrix_apply, Matrix.vandermonde_apply]
    change (∏ i : Fin 1, x i (T.ancestor leaf i) ^ k.val) = x (Fin.last 0) leaf ^ k.val
    rw [Fin.prod_univ_one]; congr 1
  rw [hvand, Matrix.det_vandermonde]
  have hprod : (∏ p : Fin w, ∏ q ∈ Finset.Ioi p, (x 0 q - x 0 p)) =
      ∏ p : Fin w, ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent 0 p q),
        (x 0 q - x 0 p) :=
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr (by ext; simp [Finset.mem_Ioi]) fun _ _ ↦ rfl
  rw [hprod]
  obtain ⟨ε, hε⟩ := exists_unit_mul_prod (Finset.univ : Finset (Fin w)) _ _ fun p _ ↦
    exists_unit_mul_prod _ _ _ fun q _ ↦ ⟨-1, by
      change x 0 q - x 0 p = (-1 : ℤ) * (x 0 p - x 0 q) ^ T.siblingExponent (Fin.last 0) p q
      rw [T.siblingExponent_last, pow_one]; push_cast; ring⟩
  exact ⟨ε, hε.trans (by rw [Fin.prod_univ_one]; rfl)⟩

private lemma det_monomialMatrix_aux (n : ℕ) :
    ∀ (T : LayeredTree n) {R : Type*} [CommRing R]
      (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
      (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents),
      ∃ ε : ℤˣ,
        (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det =
          (ε : R) * ∏ i : Fin (n + 1), ∏ p : Fin (T.width i),
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent i p q),
              (x i p - x i q) ^ T.siblingExponent i p q := by
  induction n with
  | zero => exact det_monomialMatrix_zero
  | succ n ih =>
    intro T R _ x e
    let W_n := T.width (Fin.last n).castSucc
    let W_last := T.width (Fin.last (n + 1))
    let r : Fin W_n → ℕ := fun a ↦ (T.children (Fin.last n) a).card
    let childEmb : (a : Fin W_n) → Fin (r a) ↪o Fin W_last :=
      fun a ↦ (T.children (Fin.last n) a).orderEmbOfFin rfl
    let Mid := Σ a : Fin W_n, Fin (r a)
    let eRow : Mid ≃ Fin W_last :=
      { toFun := fun p ↦ childEmb p.1 p.2
        invFun := fun leaf ↦
          ⟨T.parent (Fin.last n) leaf,
            ((T.children (Fin.last n) (T.parent (Fin.last n) leaf)).orderIsoOfFin rfl).symm
              ⟨leaf, (T.mem_children).mpr rfl⟩⟩
        left_inv := fun ⟨a, s⟩ ↦ by
          have ha : T.parent (Fin.last n) (childEmb a s) = a :=
            (T.mem_children).mp ((T.children (Fin.last n) a).orderEmbOfFin_mem rfl s)
          have hs : ∀ (a' : Fin W_n) (ha' : a' = a)
              (hmem : childEmb a s ∈ T.children (Fin.last n) a'),
              ((T.children (Fin.last n) a').orderIsoOfFin rfl).symm ⟨childEmb a s, hmem⟩ =
                cast (congrArg (fun z : Fin W_n ↦ Fin (r z)) ha'.symm) s := by
            rintro a' rfl hmem
            apply ((T.children (Fin.last n) a').orderIsoOfFin rfl).injective; ext; simp [childEmb]
          exact sigma_ext_cast ha (hs _ ha ((T.mem_children).mpr rfl))
        right_inv := fun leaf ↦
          LayeredTree.orderIso_val_symm (T.children (Fin.last n) (T.parent (Fin.last n) leaf))
            ⟨leaf, (T.mem_children).mpr rfl⟩ }
    let y : (a : Fin W_n) → Fin (r a) → R := fun a s ↦ x (Fin.last (n + 1)) (childEmb a s)
    let c : (a : Fin W_n) → ℕ → Fin (r a) → R := fun a ↦ Polynomial.newtonExpandCoeff (y a)
    let L : Matrix Mid Mid R := Matrix.of fun p₁ p₂ ↦
      if h : p₁.1 = p₂.1 then
        (Polynomial.newtonPoly (y p₁.1) p₂.2.val
          (le_of_lt (lt_of_lt_of_eq p₂.2.isLt (congrArg r h.symm)))).eval (y p₁.1 p₁.2)
      else 0
    let U : Matrix Mid T.monomialExponents R := Matrix.of fun p m ↦
      (∏ i : Fin (n + 1),
        x i.castSucc (T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) p.1) ^
          (m : Fin (n + 2) → ℕ) i.castSucc) *
        c p.1 ((m : Fin (n + 2) → ℕ) (Fin.last (n + 1))) p.2
    have hLU : Matrix.reindex eRow.symm (Equiv.refl _) (T.monomialMatrix x) = L * U := by
      ext ⟨a, s⟩ m
      rw [Matrix.reindex_apply, Matrix.mul_apply, Fintype.sum_sigma]
      simp only [Equiv.symm_symm, Matrix.submatrix_apply, LayeredTree.monomialMatrix_apply]
      rw [Fin.prod_univ_castSucc]
      have hanc_last : T.ancestor (eRow ⟨a, s⟩) (Fin.last (n + 1)) = eRow ⟨a, s⟩ :=
        T.ancestor_last _
      have hanc_cast : ∀ i : Fin (n + 1),
          T.ancestor (eRow ⟨a, s⟩) i.castSucc =
            T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) a := fun i ↦ by
        rw [← T.ancestorTo_last]
        have htr := (T.ancestorTo_trans (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
          (Fin.castSucc_le_succ (Fin.last n)) (eRow ⟨a, s⟩)).symm
        have hpar : T.ancestorTo (Fin.castSucc_le_succ (Fin.last n)) (eRow ⟨a, s⟩) = a := by
          rw [T.ancestorTo_succ (Fin.last n) (eRow ⟨a, s⟩)]
          exact (T.mem_children).mp ((T.children (Fin.last n) a).orderEmbOfFin_mem rfl s)
        rw [hpar] at htr; exact htr
      simp_rw [hanc_cast]; rw [hanc_last]
      change (∏ i : Fin (n + 1),
          x i.castSucc (T.ancestorTo (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) a) ^
            (m : Fin (n + 2) → ℕ) i.castSucc) *
          (y a s) ^ (m : Fin (n + 2) → ℕ) (Fin.last (n + 1)) = _
      rw [Polynomial.pow_eval_eq_sum_newtonPoly (T.card_children_pos (Fin.last n) a) (y a)
        ((m : Fin (n + 2) → ℕ) (Fin.last (n + 1))) s, Finset.mul_sum]
      symm; rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [L, U, Matrix.of_apply, ↓reduceDIte]; ring
      · intro a' _ ha'; exact Finset.sum_eq_zero fun k _ ↦ by simp [L, ha'.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    let D := Finset.Icc 1 (T.maxBranching (Fin.last n))
    have hd2 : ∀ d : D, d.val ≤ T.maxBranching (Fin.last n) :=
      fun d ↦ (Finset.mem_Icc.mp d.property).2
    have hr_le : ∀ a : Fin W_n, r a ≤ T.maxBranching (Fin.last n) :=
      fun a ↦ T.card_children_le_maxBranching (Fin.last n) a
    let eMidToBlocks : Mid ≃ Σ d : D, Fin ((T.pruneLast d.val (hd2 d)).width (Fin.last n)) :=
      { toFun := fun ⟨a, k⟩ ↦
          let d : D := ⟨k.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_trans k.isLt (hr_le a)⟩⟩
          ⟨d, ((T.pruneVerts d.val (Fin.last n)).orderIsoOfFin rfl).symm
            ⟨a, (T.mem_pruneVerts_last d.val a).mpr k.isLt⟩⟩
        invFun := fun ⟨d, leaf_d⟩ ↦
          let a := ((T.pruneVerts d.val (Fin.last n)).orderIsoOfFin rfl leaf_d).val
          have ha := (T.mem_pruneVerts_last d.val a).mp
            ((T.pruneVerts d.val (Fin.last n)).orderIsoOfFin rfl leaf_d).property
          ⟨a, ⟨d.val - 1, by have :=
              (Finset.mem_Icc.mp d.property).1; change d.val ≤ r a at ha; omega⟩⟩
        left_inv := fun ⟨a, k⟩ ↦ by
          have ha_eq : ((T.pruneVerts (k.val + 1) (Fin.last n)).orderIsoOfFin rfl
              (((T.pruneVerts (k.val + 1) (Fin.last n)).orderIsoOfFin rfl).symm
                ⟨a, (T.mem_pruneVerts_last (k.val + 1) a).mpr k.isLt⟩)).val = a := by
            rw [OrderIso.apply_symm_apply]
          have hk_eq : ∀ (a' : Fin W_n) (ha' : a' = a) (hlt : k.val < r a'),
              (⟨k.val, hlt⟩ : Fin (r a')) =
                cast (congrArg (fun z : Fin W_n ↦ Fin (r z)) ha'.symm) k := by
            rintro a' rfl hlt; rfl
          exact sigma_ext_cast ha_eq (hk_eq _ ha_eq _)
        right_inv := fun ⟨⟨d, hd⟩, leaf_d⟩ ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_eq : (⟨d - 1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by
              have := (Finset.mem_Icc.mp hd).2; omega⟩⟩ : D) = ⟨d, hd⟩ :=
            Subtype.ext (Nat.sub_add_cancel hd1)
          have hmem₀ : ((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl leaf_d).val ∈
              T.pruneVerts (d - 1 + 1) (Fin.last n) := by
            rw [Nat.sub_add_cancel hd1]
            exact ((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl leaf_d).property
          have hleaf : ∀ (d' : D) (hd' : d' = ⟨d, hd⟩)
              (hmem : ((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl leaf_d).val ∈
                T.pruneVerts d'.val (Fin.last n)),
              ((T.pruneVerts d'.val (Fin.last n)).orderIsoOfFin rfl).symm
                ⟨((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl leaf_d).val, hmem⟩ =
                cast (congrArg (fun x : D ↦ Fin ((T.pruneLast x.val (hd2 x)).width (Fin.last n)))
                  hd'.symm) leaf_d := by
            rintro d' rfl hmem
            apply ((T.pruneVerts d (Fin.last n)).orderIsoOfFin rfl).injective; ext; simp
          exact sigma_ext_cast hd_eq (hleaf _ hd_eq hmem₀) }
    let eBlocksToExp : (Σ d : D, (T.pruneLast d.val (hd2 d)).monomialExponents) ≃
        T.monomialExponents :=
      { toFun := fun ⟨d, m'⟩ ↦
          ⟨@Fin.snoc (n + 1) (fun _ ↦ ℕ) (m' : Fin (n + 1) → ℕ) (d.val - 1),
            (T.snoc_mem_monomialExponents_iff (m' : Fin (n + 1) → ℕ) (d.val - 1)).mpr
              ⟨by have := (Finset.mem_Icc.mp d.property).1; have :=
                  (Finset.mem_Icc.mp d.property).2; omega,
                by have heq : d.val - 1 + 1 = d.val :=
                    Nat.sub_add_cancel (Finset.mem_Icc.mp d.property).1
                   simp [heq]⟩⟩
        invFun := fun m ↦
          let m_vec : Fin (n + 2) → ℕ := m
          let k := m_vec (Fin.last (n + 1))
          have hk_ex := (T.snoc_mem_monomialExponents_iff (Fin.init m_vec) k).mp
            (by simp [m_vec, k, Fin.snoc_init_self])
          ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk_ex.1⟩⟩, ⟨Fin.init m_vec, hk_ex.2⟩⟩
        left_inv := fun ⟨⟨d, hd⟩, m'⟩ ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          let snocVec : Fin (n + 2) → ℕ :=
            @Fin.snoc (n + 1) (fun _ ↦ ℕ) (m' : Fin (n + 1) → ℕ) (d - 1)
          have hsnoc_last : snocVec (Fin.last (n + 1)) + 1 = d := by
            simp [snocVec, Fin.snoc_last, Nat.sub_add_cancel hd1]
          have hd_le : snocVec (Fin.last (n + 1)) + 1 ≤ T.maxBranching (Fin.last n) := by
            rw [hsnoc_last]; exact (Finset.mem_Icc.mp hd).2
          have hd_eq : (⟨snocVec (Fin.last (n + 1)) + 1,
              Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hd_le⟩⟩ : D) = ⟨d, hd⟩ :=
            Subtype.ext hsnoc_last
          have hmem₀ : Fin.init snocVec ∈
              (T.pruneLast (snocVec (Fin.last (n + 1)) + 1) hd_le).monomialExponents := by
            rw [show Fin.init snocVec = (m' : Fin (n + 1) → ℕ) from Fin.init_snoc _ _]
            have htree : T.pruneLast (snocVec (Fin.last (n + 1)) + 1) hd_le =
                T.pruneLast d (Finset.mem_Icc.mp hd).2 := by congr 1
            rw [htree]; exact m'.property
          have hm_eq : ∀ (d' : D) (hd' : d' = ⟨d, hd⟩)
              (hmem : Fin.init snocVec ∈ (T.pruneLast d'.val (hd2 d')).monomialExponents),
              (⟨Fin.init snocVec, hmem⟩ : (T.pruneLast d'.val (hd2 d')).monomialExponents) =
                cast (congrArg (fun x : D ↦ ↥(T.pruneLast x.val (hd2 x)).monomialExponents)
                  hd'.symm) m' := by
            rintro d' rfl hmem; ext i; simp only [snocVec, Fin.init_snoc]; rfl
          exact sigma_ext_cast hd_eq (hm_eq _ hd_eq hmem₀)
        right_inv := fun m ↦ by
          ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
          simp only [Fin.snoc_castSucc, Fin.init_def] }
    let eCol : Mid ≃ T.monomialExponents :=
      eMidToBlocks.trans
        ((@Equiv.sigmaCongrRight D
          (fun d : D ↦ Fin ((T.pruneLast d.val (hd2 d)).width (Fin.last n)))
          (fun d : D ↦ ↥(T.pruneLast d.val (hd2 d)).monomialExponents)
          fun d ↦ canonicalMonomialEquiv (T.pruneLast d.val (hd2 d))).trans eBlocksToExp)
    let U_sq : Matrix Mid Mid R := Matrix.reindex (Equiv.refl _) eCol.symm U
    have hLU_sq : Matrix.reindex eRow.symm eCol.symm (T.monomialMatrix x) = L * U_sq := by
      ext p₁ p₂
      have h1 := congr_arg (fun M : Matrix Mid T.monomialExponents R ↦ M p₁ (eCol p₂)) hLU
      simpa [U_sq, Matrix.mul_apply] using h1
    have hdet_mul : (Matrix.reindex eRow.symm eCol.symm (T.monomialMatrix x)).det =
        L.det * U_sq.det := by rw [hLU_sq, Matrix.det_mul]
    have hL_tri : L.BlockTriangular Sigma.fst := fun p₁ p₂ hp ↦ by simp [L, ne_of_gt hp]
    have hL_det : ∃ ε_L : ℤˣ, L.det =
        (ε_L : R) * ∏ p : Fin W_last,
          ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent (Fin.last (n + 1)) p q),
            (x (Fin.last (n + 1)) p - x (Fin.last (n + 1)) q) ^
              T.siblingExponent (Fin.last (n + 1)) p q := by
      rw [Matrix.BlockTriangular.det_fintype hL_tri]
      have hblock_L : ∀ a : Fin W_n, ∃ ε_a : ℤˣ,
          (L.toSquareBlock Sigma.fst a).det =
            (ε_a : R) * ∏ s : Fin (r a), ∏ k ∈ Finset.univ.filter (fun k ↦ s < k),
              (y a s - y a k) := by
        intro a
        let eB : {p : Mid // p.1 = a} ≃ Fin (r a) :=
          { toFun := fun p ↦ Fin.cast (by rw [p.property]) p.val.2
            invFun := fun s ↦ ⟨⟨a, s⟩, rfl⟩
            left_inv := fun ⟨⟨a', s'⟩, h⟩ ↦ by subst h; rfl
            right_inv := fun _ ↦ rfl }
        let L_a : Matrix (Fin (r a)) (Fin (r a)) R :=
          Matrix.reindex eB eB (L.toSquareBlock Sigma.fst a)
        have hLa : ∀ s k : Fin (r a),
            L_a s k = (Polynomial.newtonPoly (y a) k.val k.isLt.le).eval (y a s) :=
          fun s k ↦ by change (if h : a = a then _ else 0) = _; rw [dite_eq_left rfl]; rfl
        have hL_a_tri : L_a.IsLowerTriangular := fun s k hsk ↦ by
          rw [hLa s k]; exact Polynomial.eval_newtonPoly_eq_zero_of_lt (y a) k.isLt.le hsk
        rw [← Matrix.det_reindex_self eB, Matrix.det_of_isLowerTriangular L_a hL_a_tri]
        have hdiag : (∏ k : Fin (r a), L_a k k) =
            ∏ k : Fin (r a), ∏ s ∈ Finset.univ.filter (fun s : Fin (r a) ↦ s < k),
              (y a k - y a s) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [hLa k k, Polynomial.eval_newtonPoly]
          exact Finset.prod_bij (fun s _ ↦ Fin.castLE k.isLt.le s)
            (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.castLE_injective k.isLt.le h)
            (fun s hs ↦ ⟨⟨s.val, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hdiag]; simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
        simp_rw [← Finset.prod_filter]
        exact exists_unit_mul_prod Finset.univ _ _ fun s _ ↦
          exists_unit_mul_prod _ _ _ fun k _ ↦ ⟨-1, by push_cast; ring⟩
      obtain ⟨ε_prod, hε_prod⟩ := exists_unit_mul_prod Finset.univ _ _ fun a _ ↦ hblock_L a
      refine ⟨ε_prod, ?_⟩
      rw [hε_prod]; congr 1
      have hchild_prod : ∀ a : Fin W_n,
          (∏ s : Fin (r a), ∏ k ∈ Finset.univ.filter (fun k ↦ s < k), (y a s - y a k)) =
          ∏ p : Fin W_last,
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent (Fin.last (n + 1)) p q),
              if p ∈ T.children (Fin.last n) a ∧ q ∈ T.children (Fin.last n) a then
                x (Fin.last (n + 1)) p - x (Fin.last (n + 1)) q
              else 1 := by
        intro a
        have h1 : (∏ s : Fin (r a), ∏ k ∈ Finset.univ.filter (fun k ↦ s < k), (y a s - y a k)) =
            ∏ s : Fin (r a), ∏ k ∈ Finset.univ.filter (fun k ↦ s < k ∧ True),
              (x (Fin.last (n + 1)) (childEmb a s) - x (Fin.last (n + 1)) (childEmb a k)) := by
          simp [y]
        rw [h1, prod_filter_orderEmb (childEmb a) (fun _ _ ↦ True)
          (fun p q ↦ T.SameParent (Fin.last (n + 1)) p q) (fun s k ↦ by
            rw [sameParent_last_succ]
            have hs := (T.mem_children).mp ((T.children (Fin.last n) a).orderEmbOfFin_mem rfl s)
            have hk := (T.mem_children).mp ((T.children (Fin.last n) a).orderEmbOfFin_mem rfl k)
            rw [hs, hk]; simp)
          (fun p q ↦ x (Fin.last (n + 1)) p - x (Fin.last (n + 1)) q)]
        refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
        have hmem_r : ∀ v : Fin W_last,
            v ∈ Set.range (childEmb a) ↔ v ∈ T.children (Fin.last n) a := fun v ↦ by
          rw [(T.children (Fin.last n) a).range_orderEmbOfFin rfl]; rfl
        simp only [hmem_r]
      simp_rw [hchild_prod]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hsp := (Finset.mem_filter.mp hq).2.2; rw [sameParent_last_succ] at hsp
      let a₀ := T.parent (Fin.last n) p
      rw [Finset.prod_eq_single a₀]
      · have hp_mem : p ∈ T.children (Fin.last n) a₀ := (T.mem_children).mpr rfl
        have hq_mem : q ∈ T.children (Fin.last n) a₀ := (T.mem_children).mpr hsp.symm
        simp [hp_mem, hq_mem, T.siblingExponent_last]
      · intro a _ ha; exact ite_eq_right (fun h ↦ ha ((T.mem_children).mp h.1).symm)
      · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
    let bU : Mid → D := fun p ↦
      ⟨p.2.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_trans p.2.isLt (hr_le p.1)⟩⟩
    have hU_tri : U_sq.BlockTriangular bU := by
      rintro p₁ ⟨a₂, k₂⟩ hp
      have hU_entry : U_sq p₁ ⟨a₂, k₂⟩ = U p₁ (eCol ⟨a₂, k₂⟩) := rfl
      rw [hU_entry]; dsimp only [U, Matrix.of_apply, c]
      have hlast_val :
          ((eCol ⟨a₂, k₂⟩ : T.monomialExponents) : Fin (n + 2) → ℕ) (Fin.last (n + 1)) =
          k₂.val := by
        dsimp only [eCol, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, eBlocksToExp,
          eMidToBlocks, Equiv.coe_fn_mk]
        rw [Fin.snoc_last]; simp
      have hlt : k₂.val < p₁.2.val := by have hlt1 : k₂.val + 1 < p₁.2.val + 1 := hp; omega
      rw [hlast_val, Polynomial.newtonExpandCoeff_eq_zero_of_lt _ hlt, mul_zero]
    have hU_det : ∃ ε_U : ℤˣ, U_sq.det =
        (ε_U : R) * ∏ d : D,
          ∏ i : Fin (n + 1), ∏ p : Fin ((T.pruneLast d.val (hd2 d)).width i),
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ (T.pruneLast d.val (hd2 d)).SameParent i p q),
              (x i.castSucc (T.pruneEmb d.val (hd2 d) i p) -
                x i.castSucc (T.pruneEmb d.val (hd2 d) i q)) ^
                (T.pruneLast d.val (hd2 d)).siblingExponent i p q := by
      rw [Matrix.BlockTriangular.det_fintype hU_tri]
      refine exists_unit_mul_prod Finset.univ _ _ fun d _ ↦ ?_
      obtain ⟨d_val, hd_mem⟩ := d
      have hd1 : 1 ≤ d_val := (Finset.mem_Icc.mp hd_mem).1
      have hd2' : d_val ≤ T.maxBranching (Fin.last n) := (Finset.mem_Icc.mp hd_mem).2
      let T_d := T.pruneLast d_val hd2'
      let eB : {p : Mid // bU p = ⟨d_val, hd_mem⟩} ≃ Fin (T_d.width (Fin.last n)) :=
        { toFun := fun p ↦
            have ha : p.val.1 ∈ T.pruneVerts d_val (Fin.last n) := by
              rw [T.mem_pruneVerts_last]
              have hval : p.val.2.val + 1 = d_val := Subtype.ext_iff.mp p.property
              have hlt : p.val.2.val < (T.children (Fin.last n) p.val.1).card := p.val.2.isLt; omega
            ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl).symm ⟨p.val.1, ha⟩
          invFun := fun leaf_d ↦
            let a := ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf_d).val
            have ha := (T.mem_pruneVerts_last d_val a).mp
              ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf_d).property
            ⟨⟨a, ⟨d_val - 1, by change d_val ≤ r a at ha; omega⟩⟩, by
              ext; dsimp only [bU]; exact Nat.sub_add_cancel hd1⟩
          left_inv := fun ⟨⟨a, k⟩, hk⟩ ↦ by
            have hval : k.val + 1 = d_val := Subtype.ext_iff.mp hk
            have ha : a ∈ T.pruneVerts d_val (Fin.last n) :=
              (T.mem_pruneVerts_last d_val a).mpr (by
                have hlt : k.val < (T.children (Fin.last n) a).card := k.isLt; omega)
            have ha_eq : ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl
                (((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl).symm ⟨a, ha⟩)).val = a := by
              rw [OrderIso.apply_symm_apply]
            have hk_eq : ∀ (a' : Fin W_n) (ha' : a' = a) (hlt : d_val - 1 < r a'),
                (⟨d_val - 1, hlt⟩ : Fin (r a')) =
                  cast (congrArg (fun z : Fin W_n ↦ Fin (r z)) ha'.symm) k := by
              rintro a' rfl hlt; ext; simp; omega
            exact Subtype.ext (sigma_ext_cast ha_eq (hk_eq _ ha_eq _))
          right_inv := fun leaf_d ↦ by
            apply ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl).injective; ext; simp }
      let x_d : (i : Fin (n + 1)) → Fin (T_d.width i) → R :=
        fun i v ↦ x i.castSucc (T.pruneEmb d_val hd2' i v)
      have hblock_eq : Matrix.reindex eB eB (U_sq.toSquareBlock bU ⟨d_val, hd_mem⟩) =
          Matrix.reindex (Equiv.refl _) (canonicalMonomialEquiv T_d).symm
            (T_d.monomialMatrix x_d) := by
        ext leaf₁ leaf₂
        have hcol_eq : eCol (eB.symm leaf₂).val =
            eBlocksToExp ⟨⟨d_val, hd_mem⟩, canonicalMonomialEquiv T_d leaf₂⟩ := by
          simp only [eCol, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]; congr 1
          have hsub : d_val - 1 + 1 = d_val := Nat.sub_add_cancel hd1
          have hd_eq : (⟨d_val - 1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩⟩ : D) =
              ⟨d_val, hd_mem⟩ := Subtype.ext hsub
          have hmem₀ : ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf₂).val ∈
              T.pruneVerts (d_val - 1 + 1) (Fin.last n) := by
            rw [hsub]; exact ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf₂).property
          have hm_eq : ∀ (d' : D) (hd' : d' = ⟨d_val, hd_mem⟩)
              (hmem : ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf₂).val ∈
                T.pruneVerts d'.val (Fin.last n)),
              (canonicalMonomialEquiv (T.pruneLast d'.val (hd2 d')))
                (((T.pruneVerts d'.val (Fin.last n)).orderIsoOfFin rfl).symm
                  ⟨((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf₂).val, hmem⟩) =
                cast (congrArg (fun z : D ↦ ↥(T.pruneLast z.val (hd2 z)).monomialExponents)
                  hd'.symm) (canonicalMonomialEquiv T_d leaf₂) := by
            rintro d' rfl hmem
            have hleaf_eq : ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl).symm
                ⟨((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl leaf₂).val, hmem⟩ =
                    leaf₂ := by
              apply ((T.pruneVerts d_val (Fin.last n)).orderIsoOfFin rfl).injective; ext; simp
            rw [hleaf_eq]; rfl
          exact sigma_ext_cast hd_eq (hm_eq _ hd_eq hmem₀)
        change U (eB.symm leaf₁).val (eCol (eB.symm leaf₂).val) =
          ∏ i : Fin (n + 1), x_d i (T_d.ancestor leaf₁ i) ^
            (canonicalMonomialEquiv T_d leaf₂ : Fin (n + 1) → ℕ) i
        rw [hcol_eq]
        have hlast_coeff : c (eB.symm leaf₁).val.1
            (@Fin.snoc (n + 1) (fun _ ↦ ℕ) (canonicalMonomialEquiv T_d leaf₂ : Fin (n + 1) → ℕ)
              (d_val - 1) (Fin.last (n + 1))) (eB.symm leaf₁).val.2 = 1 := by
          simp only [Fin.snoc_last]; exact Polynomial.newtonExpandCoeff_self _ (eB.symm leaf₁).val.2
        dsimp only [U, Matrix.of_apply, eBlocksToExp, Equiv.coe_fn_mk]
        have ha₁ : (eB.symm leaf₁).val.1 = T.pruneEmb d_val hd2' (Fin.last n) leaf₁ := rfl
        rw [hlast_coeff, mul_one, ha₁]
        exact Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [x_d]; rw [Fin.snoc_castSucc, T.pruneEmb_ancestor d_val hd2' leaf₁ i]
      rw [← Matrix.det_reindex_self eB, hblock_eq]
      exact ih T_d x_d (canonicalMonomialEquiv T_d)
    obtain ⟨ε_L, hε_L⟩ := hL_det
    obtain ⟨ε_U, hε_U⟩ := hU_det
    have hcomb : (∏ d : D, ∏ i : Fin (n + 1),
          ∏ p : Fin ((T.pruneLast d.val (hd2 d)).width i),
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ (T.pruneLast d.val (hd2 d)).SameParent i p q),
              (x i.castSucc (T.pruneEmb d.val (hd2 d) i p) -
                x i.castSucc (T.pruneEmb d.val (hd2 d) i q)) ^
                (T.pruneLast d.val (hd2 d)).siblingExponent i p q) =
        ∏ i : Fin (n + 1), ∏ p : Fin (T.width i.castSucc),
          ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent i.castSucc p q),
            (x i.castSucc p - x i.castSucc q) ^ T.siblingExponent i.castSucc p q := by
      have hper_d : ∀ d : D,
          (∏ i : Fin (n + 1), ∏ p : Fin ((T.pruneLast d.val (hd2 d)).width i),
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ (T.pruneLast d.val (hd2 d)).SameParent i p q),
              (x i.castSucc (T.pruneEmb d.val (hd2 d) i p) -
                x i.castSucc (T.pruneEmb d.val (hd2 d) i q)) ^
                (T.pruneLast d.val (hd2 d)).siblingExponent i p q) =
          ∏ i : Fin (n + 1), ∏ p : Fin (T.width i.castSucc),
            ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent i.castSucc p q),
              (x i.castSucc p - x i.castSucc q) ^ T.pruneSibExp i p q d.val := by
        intro d
        have hd1 : 1 ≤ d.val := (Finset.mem_Icc.mp d.property).1
        have hd2' : d.val ≤ T.maxBranching (Fin.last n) := (Finset.mem_Icc.mp d.property).2
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hPQ : ∀ p' q' : Fin ((T.pruneLast d.val (hd2 d)).width i),
            (T.pruneLast d.val (hd2 d)).SameParent i p' q' ↔
              T.SameParent i.castSucc (T.pruneEmb d.val (hd2 d) i p')
                (T.pruneEmb d.val (hd2 d) i q') := by
          intro p' q'; revert p' q'
          refine Fin.cases (by simp) (fun r p' q' ↦ ?_) i
          rw [(T.pruneLast d.val (hd2 d)).sameParent_succ r, sameParent_succ_castSucc]
          exact ⟨fun hpar ↦ by rw [← T.pruneEmb_parent, ← T.pruneEmb_parent, hpar],
            fun hpar ↦ (T.pruneEmb d.val (hd2 d) r.castSucc).injective
              (by rw [T.pruneEmb_parent, T.pruneEmb_parent, hpar])⟩
        have hexp : ∀ p' q' : Fin ((T.pruneLast d.val (hd2 d)).width i),
            (T.pruneLast d.val (hd2 d)).siblingExponent i p' q' =
              T.pruneSibExp i (T.pruneEmb d.val (hd2 d) i p')
                (T.pruneEmb d.val (hd2 d) i q') d.val := fun p' q' ↦ by
          have h : 1 ≤ d.val ∧ d.val ≤ T.maxBranching (Fin.last n) ∧
              T.pruneEmb d.val (hd2 d) i p' ∈ T.pruneVerts d.val i ∧
              T.pruneEmb d.val (hd2 d) i q' ∈ T.pruneVerts d.val i :=
            ⟨hd1, hd2', (T.pruneVerts d.val i).orderEmbOfFin_mem rfl p',
              (T.pruneVerts d.val i).orderEmbOfFin_mem rfl q'⟩
          rw [LayeredTree.pruneSibExp, dite_eq_left h]
          congr 1 <;> exact (((T.pruneVerts d.val i).orderIsoOfFin rfl).symm_apply_apply _).symm
        simp_rw [hexp]
        rw [prod_filter_orderEmb (T.pruneEmb d.val (hd2 d) i)
          (fun p' q' ↦ (T.pruneLast d.val (hd2 d)).SameParent i p' q')
          (T.SameParent i.castSucc) hPQ
          (fun p q ↦ (x i.castSucc p - x i.castSucc q) ^ T.pruneSibExp i p q d.val)]
        refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
        have hrange : Set.range (T.pruneEmb d.val (hd2 d) i) =
            (T.pruneVerts d.val i : Set (Fin (T.width i.castSucc))) :=
          (T.pruneVerts d.val i).range_orderEmbOfFin rfl
        by_cases hpq_mem : p ∈ T.pruneVerts d.val i ∧ q ∈ T.pruneVerts d.val i
        · have hp_r : p ∈ Set.range (T.pruneEmb d.val (hd2 d) i) := by rw [hrange]; exact hpq_mem.1
          have hq_r : q ∈ Set.range (T.pruneEmb d.val (hd2 d) i) := by rw [hrange]; exact hpq_mem.2
          rw [ite_eq_left ⟨hp_r, hq_r⟩, LayeredTree.pruneSibExp,
            dite_eq_left ⟨hd1, hd2', hpq_mem.1, hpq_mem.2⟩]
        · have hpq_r : ¬(p ∈ Set.range (T.pruneEmb d.val (hd2 d) i) ∧
              q ∈ Set.range (T.pruneEmb d.val (hd2 d) i)) := by rw [hrange]; exact hpq_mem
          have h0 : T.pruneSibExp i p q d.val = 0 := dite_eq_right (fun h ↦ hpq_mem h.2.2)
          rw [ite_eq_right hpq_r, h0, pow_zero]
      simp_rw [hper_d]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum,
        Finset.sum_coe_sort (Finset.Icc 1 (T.maxBranching (Fin.last n)))
          (fun d ↦ T.pruneSibExp i p q d),
        T.sum_pruneSibExp i (ne_of_lt (Finset.mem_filter.mp hq).2.1)]
    refine det_reindex_exists_unit (T.monomialMatrix x) eRow (Equiv.refl _) eCol e _
      ⟨ε_L * ε_U, ?_⟩
    rw [hdet_mul, hε_L, hε_U, hcomb]; nth_rw 2 [Fin.prod_univ_castSucc]; push_cast; ring

private lemma isUnit_intCast_units {R : Type*} [CommRing R] (ε : ℤˣ) : IsUnit (ε : R) :=
  ⟨⟨(ε : R), ((ε⁻¹ : ℤˣ) : R), by rw [← Int.cast_mul, Units.mul_inv, Int.cast_one],
    by rw [← Int.cast_mul, Units.inv_mul, Int.cast_one]⟩, rfl⟩

/-- **Determinant factorization of layered tree monomial matrices**: over any commutative ring `R`,
for any rooted layered tree `T : LayeredTree n`, node labels
`x : (i : Fin (n + 1)) → Fin (T.width i) → R`, and column bijection
`e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents`, the reindexed square monomial matrix has
determinant equal (up to a unit sign `ε : ℤˣ`) to the product of sibling differences
`(x i p - x i q) ^ T.siblingExponent i p q` over all layers `i` and sibling pairs `p < q`. -/
theorem det_monomialMatrix {n : ℕ} (T : LayeredTree n) {R : Type*} [CommRing R]
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents) :
    ∃ ε : ℤˣ,
      (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det =
        (ε : R) * ∏ i : Fin (n + 1), ∏ p : Fin (T.width i),
          ∏ q ∈ Finset.univ.filter (fun q ↦ p < q ∧ T.SameParent i p q),
            (x i p - x i q) ^ T.siblingExponent i p q :=
  det_monomialMatrix_aux n T x e

/-- Over an integral domain `R`, `(Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det`
is nonzero if and only if sibling vertices at every layer carry distinct labels. -/
theorem det_monomialMatrix_ne_zero_iff {n : ℕ} (T : LayeredTree n) {R : Type*}
    [CommRing R] [IsDomain R] (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents) :
    (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det ≠ 0 ↔
      ∀ (i : Fin (n + 1)) (p q : Fin (T.width i)),
        T.SameParent i p q → p ≠ q → x i p ≠ x i q := by
  obtain ⟨ε, hdet⟩ := det_monomialMatrix T x e
  have hε : (ε : R) ≠ 0 := (isUnit_intCast_units ε).ne_zero
  rw [hdet, mul_ne_zero_iff, and_iff_right hε]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_filter, and_imp]
  refine ⟨fun h i p q hsp hpq ↦ ?_, fun h i p q hpq hsp ↦
    pow_ne_zero _ (sub_ne_zero.mpr (h i p q hsp (ne_of_lt hpq)))⟩
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact sub_ne_zero.mp
      ((pow_ne_zero_iff (Nat.ne_of_gt (T.one_le_siblingExponent i p q))).mp (h i p q hlt hsp))
  · exact (sub_ne_zero.mp ((pow_ne_zero_iff (Nat.ne_of_gt (T.one_le_siblingExponent i q p))).mp
      (h i q p hgt (T.sameParent_symm hsp)))).symm

/-- Over an integral domain `R`, if sibling vertices at every layer have pairwise distinct labels,
then the layered tree monomial matrix has nonzero determinant. -/
theorem det_monomialMatrix_ne_zero {n : ℕ} (T : LayeredTree n) {R : Type*} [CommRing R]
    [IsDomain R] (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents)
    (hx : ∀ (i : Fin (n + 1)) (p q : Fin (T.width i)),
      T.SameParent i p q → p ≠ q → x i p ≠ x i q) :
    (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det ≠ 0 :=
  (det_monomialMatrix_ne_zero_iff T x e).mpr hx

/-- Over any commutative ring `R`, the layered tree monomial matrix has a unit determinant if and
only if every sibling difference `x i p - x i q` (`p < q`) is a unit in `R`. -/
theorem isUnit_det_monomialMatrix_iff {n : ℕ} (T : LayeredTree n) {R : Type*} [CommRing R]
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det ↔
      ∀ (i : Fin (n + 1)) (p q : Fin (T.width i)),
        T.SameParent i p q → p < q → IsUnit (x i p - x i q) := by
  obtain ⟨ε, hdet⟩ := det_monomialMatrix T x e
  have hε : IsUnit (ε : R) := isUnit_intCast_units ε
  rw [hdet, IsUnit.mul_iff, and_iff_right hε]
  simp only [IsUnit.prod_iff, Finset.mem_univ, forall_true_left, Finset.mem_filter, and_imp]
  refine ⟨fun h i p q hsp hpq ↦ ?_, fun h i p q hpq hsp ↦ (h i p q hsp hpq).pow _⟩
  exact (isUnit_pow_iff (Nat.ne_of_gt (T.one_le_siblingExponent i p q))).mp (h i p q hpq hsp)

/-- Over any commutative ring `R`, if every sibling label difference `x i p - x i q` (`p ≠ q`) is
a unit in `R`, then the layered tree monomial matrix has a unit determinant. -/
theorem isUnit_det_monomialMatrix {n : ℕ} (T : LayeredTree n) {R : Type*} [CommRing R]
    (x : (i : Fin (n + 1)) → Fin (T.width i) → R)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents)
    (hx : ∀ (i : Fin (n + 1)) (p q : Fin (T.width i)),
      T.SameParent i p q → p ≠ q → IsUnit (x i p - x i q)) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det :=
  (isUnit_det_monomialMatrix_iff T x e).mpr fun i p q hsp hpq ↦ hx i p q hsp (ne_of_lt hpq)

/-- Over any field `F`, if sibling vertices at every layer have pairwise distinct labels, then the
layered tree monomial matrix has a unit determinant. -/
theorem isUnit_det_monomialMatrix_field {n : ℕ} (T : LayeredTree n) {F : Type*} [Field F]
    (x : (i : Fin (n + 1)) → Fin (T.width i) → F)
    (e : Fin (T.width (Fin.last n)) ≃ T.monomialExponents)
    (hx : ∀ (i : Fin (n + 1)) (p q : Fin (T.width i)),
      T.SameParent i p q → p ≠ q → x i p ≠ x i q) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm (T.monomialMatrix x)).det :=
  isUnit_det_monomialMatrix T x e fun i p q hsp hpq ↦ (sub_ne_zero.mpr (hx i p q hsp hpq)).isUnit

end DeterminantFactorization

/-! ### Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Canonical 1-layer witness tree with two leaves. -/
def twoLeafTree : LayeredTree 0 where
  width _ := 2; width_pos _ := Nat.zero_lt_succ 1
  parent i := Fin.elim0 i; parent_surjective i := Fin.elim0 i

/-- Positive `Fin 2` witness over `ℤ`: a 1-layer tree of width `2` with distinct labels `(3, 7)`
has nonzero monomial matrix determinant. -/
theorem det_monomialMatrix_witness_fin_two
    (e : Fin (twoLeafTree.width (Fin.last 0)) ≃ twoLeafTree.monomialExponents) :
    (Matrix.reindex (Equiv.refl _) e.symm (twoLeafTree.monomialMatrix (R := ℤ)
      (fun _ (p : Fin 2) ↦ if p = 0 then 3 else 7))).det ≠ 0 := by
  refine det_monomialMatrix_ne_zero twoLeafTree _ e fun i p q _ hpq ↦ ?_
  fin_cases i; fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | decide

/-- Layer widths `(1, 3)` for the 2-layer witness tree `threeLeafBranchTree`. -/
abbrev threeLeafWidth (i : Fin 2) : ℕ := if i.val = 0 then 1 else 3

/-- Canonical 2-layer witness tree with `1` root and `3` leaves. -/
def threeLeafBranchTree : LayeredTree 1 where
  width := threeLeafWidth
  width_pos i := by
    dsimp [threeLeafWidth]; split_ifs <;> [exact Nat.zero_lt_succ 0; exact Nat.zero_lt_succ 2]
  parent i _ := ⟨0, by
    obtain rfl : i = 0 := Subsingleton.elim i 0; dsimp [threeLeafWidth]; exact Nat.zero_lt_succ 0⟩
  parent_surjective i a := by
    obtain rfl : i = 0 := Subsingleton.elim i 0; rcases a with ⟨a, ha⟩
    dsimp [threeLeafWidth] at ha; obtain rfl : a = 0 := by omega
    exact ⟨⟨0, by dsimp [threeLeafWidth]; exact Nat.zero_lt_succ 2⟩, rfl⟩

/-- Positive `Fin 3` witness over `ℚ`: a 2-layer tree with `1` root and `3` leaves labeled
`(2, 5, 9)` has unit (and nonzero) monomial matrix determinant. -/
theorem det_monomialMatrix_witness_fin_three
    (e : Fin (threeLeafBranchTree.width (Fin.last 1)) ≃
      threeLeafBranchTree.monomialExponents) :
    IsUnit (Matrix.reindex (Equiv.refl _) e.symm
      (threeLeafBranchTree.monomialMatrix (R := ℚ) (fun i p ↦
        if i.val = 0 then 1 else if p.val = 0 then 2 else if p.val = 1 then 5 else 9))).det := by
  refine isUnit_det_monomialMatrix_field threeLeafBranchTree _ e fun i p q _ hpq ↦ ?_
  rcases (Fin.cases (motive := fun i : Fin 2 ↦ i = 0 ∨ i = 1)
    (Or.inl rfl) (fun j ↦ Or.inr (congrArg Fin.succ (Subsingleton.elim j 0))) i) with rfl | rfl
  · obtain ⟨p, hp⟩ := p; obtain ⟨q, hq⟩ := q; change p < threeLeafWidth 0 at hp
    change q < threeLeafWidth 0 at hq; dsimp [threeLeafWidth] at hp hq
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    exact absurd rfl hpq
  · obtain ⟨p, hp⟩ := p; obtain ⟨q, hq⟩ := q; change p < threeLeafWidth 1 at hp
    change q < threeLeafWidth 1 at hq; dsimp [threeLeafWidth] at hp hq
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    all_goals obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    all_goals first | exact absurd rfl hpq | norm_num

/-- Sharpness counterexample over `ℤ`: when two sibling leaves share the label `4`, the monomial
matrix determinant vanishes identically. -/
theorem det_monomialMatrix_sibling_eq_counterexample
    (e : Fin (twoLeafTree.width (Fin.last 0)) ≃ twoLeafTree.monomialExponents) :
    (Matrix.reindex (Equiv.refl _) e.symm
      (twoLeafTree.monomialMatrix (R := ℤ) (fun _ _ ↦ 4))).det = 0 := by
  by_contra hne
  exact (det_monomialMatrix_ne_zero_iff twoLeafTree (R := ℤ) (fun _ _ ↦ 4) e).mp hne
    0 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (by simp) (by decide) rfl

end Witnesses
end Matrix
