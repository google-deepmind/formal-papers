/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log

import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Verified MergeSort, Exact Gaussian Elimination, and Pointed Orthant-Face Vertex-or-Ray Lemma

Algorithmic and linear-algebraic foundations for arrangement sampling over any linearly ordered
field `K`:

1. **Comparison-counted MergeSort (`mergeSortCost`)**: stably splits and merges lists while
   counting element comparisons, proving permutation preservation, pairwise monotonicity under a
   total order, and the exact $O(n \log n)$ comparison bound
   `(mergeSortCost le xs).2 ≤ 4 * (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1)`.
2. **Exact Gaussian elimination (`solveLinearSystem`, `solveLinearSystemOps`)**: computable
   Gauss–Jordan elimination on augmented `D × (D + 1)` systems over any `[Field K] [DecidableEq K]`,
   tracking an abstract arithmetic budget (`≤ solveLinearSystemOps D ≤ 10 * (D + 1) ^ 3`) and
   proving soundness and completeness for uniquely solvable systems.
   The budget charges each pivot test, `D + 2` per normalization (one shared inverse and `D + 1`
   multiplications), and `2 * (D + 1)` per eliminated augmented row. These are charges for a dense
   row-operation schedule, not measurements of evaluation: the Lean rows are functions and
   coordinate access can recompute earlier expressions. No evaluator-time or bit-complexity
   bound is proved by this counter.
3. **Pointed orthant-face vertex-or-ray lemma** (`exists_unbounded_ge_or_vertex_ge`,
   `exists_unbounded_le_or_vertex_le`): over any linearly ordered field `K`, for any finite
   hyperplane list `L` containing all `D = d + 1` coordinate hyperplanes and any point `x₀`,
   either the open face of `x₀` is unbounded in the positive (resp. negative) last-coordinate
   direction, or the face closure contains a `0`-dimensional vertex `v` determined by `D`
   independent hyperplanes from `L` with `x₀ (Fin.last d) ≤ v (Fin.last d)`
   (resp. `v (Fin.last d) ≤ x₀ (Fin.last d)`).
4. Concrete `ℚ` witnesses for MergeSort, linear-system solving, and the vertex-or-ray dichotomy.

## Main declarations

- `HyperplaneArrangement.mergeCost`, `HyperplaneArrangement.mergeSortCost`,
  `HyperplaneArrangement.mergeSortCost_perm`,
  `HyperplaneArrangement.mergeSortCost_sorted_of_total`,
  `HyperplaneArrangement.mergeSortCost_sorted`,
  `HyperplaneArrangement.mergeSortCost_ops_le_tight`,
  `HyperplaneArrangement.mergeSortCost_ops_le`.
- `HyperplaneArrangement.solveLinearSystemCost`, `HyperplaneArrangement.solveLinearSystem`,
  `HyperplaneArrangement.solveLinearSystemOps`, `HyperplaneArrangement.solveLinearSystem_eq_some`,
  `HyperplaneArrangement.solveLinearSystemCost_ops_le`,
  `HyperplaneArrangement.solveLinearSystem_eq_some_of_inj`,
  `HyperplaneArrangement.solveLinearSystem_of_exists_unique`,
  `HyperplaneArrangement.solveLinearSystemOps_le`.
- `HyperplaneArrangement.signOf`, `HyperplaneArrangement.InClosure`,
  `HyperplaneArrangement.exists_unbounded_ge_or_vertex_ge`,
  `HyperplaneArrangement.exists_unbounded_le_or_vertex_le`.
- Concrete `ℚ` witnesses: `mergeSortCost_rat_witness`, `solveLinearSystem_rat_witness`,
  `solveLinearSystem_singular_rat_witness`, `vertex_or_ray_ge_ray_rat_witness`,
  `vertex_or_ray_ge_vertex_rat_witness`.

## References

* Aida Abiad, Stan van Hoesel, Valentin Michaux, *Optimization and complexity of inertia-type
  bounds on the independence and chromatic numbers of graph powers*, arXiv:2605.00524 (2026)
  (source licensed under CC BY 4.0).
-/

open scoped Matrix

@[expose] public section

namespace HyperplaneArrangement

/-! ### 1. Comparison-counted MergeSort -/

section MergeSort

/-- Merge two lists while counting the number of `le` comparisons performed. -/
def mergeCost {α : Type*} (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let res := mergeCost le xs (y :: ys)
      (x :: res.1, res.2 + 1)
    else
      let res := mergeCost le (x :: xs) ys
      (y :: res.1, res.2 + 1)

@[simp]
lemma mergeCost_nil_left {α : Type*} (le : α → α → Bool) (ys : List α) :
    mergeCost le [] ys = (ys, 0) := by
  cases ys <;> simp [mergeCost]

@[simp]
lemma mergeCost_nil_right {α : Type*} (le : α → α → Bool) (xs : List α) :
    mergeCost le xs [] = (xs, 0) := by
  cases xs <;> simp [mergeCost]

private lemma mergeCost_perm {α : Type*} (le : α → α → Bool) :
    ∀ xs ys : List α, (mergeCost le xs ys).1.Perm (xs ++ ys)
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    simp only [mergeCost]
    split
    · exact (mergeCost_perm le xs (y :: ys)).cons x
    · exact ((mergeCost_perm le (x :: xs) ys).cons y).trans
        ((List.Perm.swap x y _).trans (List.perm_middle.symm.cons x))

private lemma mergeCost_mem {α : Type*} {le : α → α → Bool} {xs ys : List α} {a : α} :
    a ∈ (mergeCost le xs ys).1 ↔ a ∈ xs ∨ a ∈ ys := by
  rw [(mergeCost_perm le xs ys).mem_iff, List.mem_append]

private lemma mergeCost_ops_le {α : Type*} (le : α → α → Bool) :
    ∀ xs ys : List α, (mergeCost le xs ys).2 ≤ xs.length + ys.length
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    simp only [mergeCost]
    split
    · have h := mergeCost_ops_le le xs (y :: ys)
      simp only [List.length_cons] at h ⊢; omega
    · have h := mergeCost_ops_le le (x :: xs) ys
      simp only [List.length_cons] at h ⊢; omega

private lemma mergeCost_pairwise {α : Type*} [Preorder α] {le : α → α → Bool}
    (hle : ∀ a b : α, le a b = true ↔ a ≤ b) (htot : ∀ a b : α, a ≤ b ∨ b ≤ a) :
    ∀ xs ys : List α, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      (mergeCost le xs ys).1.Pairwise (· ≤ ·)
  | [], ys, _, hys => by simpa using hys
  | x :: xs, [], hxs, _ => by simpa using hxs
  | x :: xs, y :: ys, hxs, hys => by
    by_cases hxy : le x y
    · simp only [mergeCost, hxy, ↓reduceIte]
      refine List.Pairwise.cons (fun z hz ↦ ?_)
        (mergeCost_pairwise hle htot xs (y :: ys) hxs.tail hys)
      rw [mergeCost_mem, List.mem_cons] at hz
      rcases hz with hzx | hzy_eq | hzy
      · exact List.rel_of_pairwise_cons hxs hzx
      · exact hzy_eq ▸ (hle x y).mp hxy
      · exact le_trans ((hle x y).mp hxy) (List.rel_of_pairwise_cons hys hzy)
    · have hyx : y ≤ x := (htot x y).resolve_left (fun h ↦ hxy ((hle x y).mpr h))
      simp only [mergeCost, hxy]
      refine List.Pairwise.cons (fun z hz ↦ ?_)
        (mergeCost_pairwise hle htot (x :: xs) ys hxs hys.tail)
      rw [mergeCost_mem, List.mem_cons] at hz
      rcases hz with (hzx_eq | hzx) | hzy
      · exact hzx_eq ▸ hyx
      · exact le_trans hyx (List.rel_of_pairwise_cons hxs hzx)
      · exact List.rel_of_pairwise_cons hys hzy

/-- Comparison-counted MergeSort on lists: returns the sorted list together with the number of
`le` comparisons executed. -/
def mergeSortCost {α : Type*} (le : α → α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | [a] => ([a], 0)
  | a :: b :: xs =>
    let n := xs.length + 2
    let lr := List.splitAt ((n + 1) / 2) (a :: b :: xs)
    let left := mergeSortCost le lr.1
    let right := mergeSortCost le lr.2
    let merged := mergeCost le left.1 right.1
    (merged.1, left.2 + right.2 + merged.2)
termination_by xs => xs.length
decreasing_by
  · simp [List.splitAt_eq]; omega
  · simp [List.splitAt_eq]; omega

@[simp]
lemma mergeSortCost_nil {α : Type*} (le : α → α → Bool) :
    mergeSortCost le [] = ([], 0) := by
  rw [mergeSortCost]

@[simp]
lemma mergeSortCost_singleton {α : Type*} (le : α → α → Bool) (a : α) :
    mergeSortCost le [a] = ([a], 0) := by
  rw [mergeSortCost]

/-- The list returned by `mergeSortCost` is a permutation of the input list. -/
theorem mergeSortCost_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCost le xs).1.Perm xs := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [mergeSortCost]
    dsimp only
    set lr := List.splitAt ((xs.length + 2 + 1) / 2) (a :: b :: xs)
    have hsplit : lr.1 ++ lr.2 = a :: b :: xs := by simp [lr, List.splitAt_eq]
    exact (mergeCost_perm le _ _).trans
      (((mergeSortCost_perm le lr.1).append (mergeSortCost_perm le lr.2)).trans
        (List.Perm.of_eq hsplit))
termination_by xs.length
decreasing_by
  · simp [List.splitAt_eq]; omega
  · simp [List.splitAt_eq]; omega

/-- Under a total preorder matching `le`, `mergeSortCost` outputs a pairwise `(· ≤ ·)`-sorted
list. -/
theorem mergeSortCost_sorted_of_total {α : Type*} [Preorder α] {le : α → α → Bool}
    (hle : ∀ a b : α, le a b = true ↔ a ≤ b) (htot : ∀ a b : α, a ≤ b ∨ b ≤ a) (xs : List α) :
    (mergeSortCost le xs).1.Pairwise (· ≤ ·) := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [mergeSortCost]
    dsimp only
    exact mergeCost_pairwise hle htot _ _
      (mergeSortCost_sorted_of_total hle htot _) (mergeSortCost_sorted_of_total hle htot _)
termination_by xs.length
decreasing_by
  · simp [List.splitAt_eq]; omega
  · simp [List.splitAt_eq]; omega

/-- Under a linear order matching `le`, `mergeSortCost` outputs a pairwise `(· ≤ ·)`-sorted list. -/
theorem mergeSortCost_sorted {α : Type*} [LinearOrder α] {le : α → α → Bool}
    (hle : ∀ a b : α, le a b = true ↔ a ≤ b) (xs : List α) :
    (mergeSortCost le xs).1.Pairwise (· ≤ ·) :=
  mergeSortCost_sorted_of_total hle le_total xs

private lemma clog_two_half_ceil_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n := by
  have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow' : n ≤ 2 * 2 ^ (Nat.clog 2 n - 1) := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      _ = 2 ^ ((Nat.clog 2 n - 1) + 1) := by rw [Nat.sub_add_cancel hc]
      _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [pow_succ, mul_comm]
  have hclog : Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  omega

/-- Tight comparison bound for `mergeSortCost`: at most `xs.length * Nat.clog 2 xs.length`
comparisons. -/
theorem mergeSortCost_ops_le_tight {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCost le xs).2 ≤ xs.length * Nat.clog 2 xs.length := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [mergeSortCost]
    dsimp only
    set n := xs.length + 2
    set lr := List.splitAt ((n + 1) / 2) (a :: b :: xs)
    have hlen1 : lr.1.length = (n + 1) / 2 := by
      simp only [lr, List.splitAt_eq, List.length_take, List.length_cons, n]; omega
    have hlen2 : lr.2.length = n / 2 := by
      simp only [lr, List.splitAt_eq, List.length_drop, List.length_cons, n]; omega
    have hlen_sum : lr.1.length + lr.2.length = n := by omega
    have ih1 := mergeSortCost_ops_le_tight le lr.1
    have ih2 := mergeSortCost_ops_le_tight le lr.2
    have hm := mergeCost_ops_le le (mergeSortCost le lr.1).1 (mergeSortCost le lr.2).1
    rw [(mergeSortCost_perm le lr.1).length_eq, (mergeSortCost_perm le lr.2).length_eq,
      hlen_sum] at hm
    have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    have hlog1 : Nat.clog 2 lr.1.length ≤ Nat.clog 2 n - 1 := by
      rw [hlen1]; have hhalf := clog_two_half_ceil_add_one_le (by omega : 2 ≤ n); omega
    have hlog2 : Nat.clog 2 lr.2.length ≤ Nat.clog 2 n - 1 :=
      le_trans (Nat.clog_mono_right 2 (by omega : lr.2.length ≤ lr.1.length)) hlog1
    calc
      (mergeSortCost le lr.1).2 + (mergeSortCost le lr.2).2 +
          (mergeCost le (mergeSortCost le lr.1).1 (mergeSortCost le lr.2).1).2
        ≤ lr.1.length * Nat.clog 2 lr.1.length + lr.2.length * Nat.clog 2 lr.2.length + n := by
          omega
      _ ≤ lr.1.length * (Nat.clog 2 n - 1) + lr.2.length * (Nat.clog 2 n - 1) + n := by gcongr
      _ = (lr.1.length + lr.2.length) * (Nat.clog 2 n - 1) + n := by ring
      _ = n * (Nat.clog 2 n - 1) + n := by rw [hlen_sum]
      _ = n * Nat.clog 2 n := by
          conv_rhs => rw [← Nat.sub_add_cancel hc]
          rw [mul_add, mul_one]
      _ = (a :: b :: xs).length * Nat.clog 2 (a :: b :: xs).length := rfl
termination_by xs.length
decreasing_by
  · simp [List.splitAt_eq]; omega
  · simp [List.splitAt_eq]; omega

/-- Comparison complexity bound for `mergeSortCost`: at most
`4 * (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1)` comparisons. -/
theorem mergeSortCost_ops_le {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortCost le xs).2 ≤ 4 * (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1) := by
  have hlog : Nat.clog 2 xs.length ≤ Nat.clog 2 (xs.length + 1) :=
    Nat.clog_mono_right 2 (Nat.le_succ _)
  calc
    (mergeSortCost le xs).2 ≤ xs.length * Nat.clog 2 xs.length :=
        mergeSortCost_ops_le_tight le xs
    _ ≤ (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1) := by
        gcongr
        · omega
        · exact Nat.le_succ_of_le hlog
    _ ≤ 4 * ((xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1)) :=
        Nat.le_mul_of_pos_left _ (by decide)
    _ = 4 * (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1) := by ring

end MergeSort

end HyperplaneArrangement

end

public section

namespace HyperplaneArrangement

/-! ### 2. Exact Gaussian elimination with operation counting -/

section GaussianElimination

private def extractPivot {K : Type*} [Field K] [DecidableEq K] {D : ℕ} (j : Fin D) :
    List ((Fin D → K) × K) → Option (((Fin D → K) × K) × List ((Fin D → K) × K)) × ℕ
  | [] => (none, 0)
  | r :: rs =>
    if r.1 j ≠ 0 then (some (r, rs), 1)
    else let res := extractPivot j rs; (res.1.map (fun p ↦ (p.1, r :: p.2)), res.2 + 1)

private lemma extractPivot_ops_le {K : Type*} [Field K] [DecidableEq K] {D : ℕ} (j : Fin D) :
    ∀ rs : List ((Fin D → K) × K), (extractPivot j rs).2 ≤ rs.length
  | [] => by simp [extractPivot]
  | r :: rs => by
    simp only [extractPivot]; split
    · simp
    · have ih := extractPivot_ops_le j rs; simp only [List.length_cons]; omega

private lemma extractPivot_eq_none {K : Type*} [Field K] [DecidableEq K] {D : ℕ} {j : Fin D} :
    ∀ {rs : List ((Fin D → K) × K)}, (extractPivot j rs).1 = none → ∀ r ∈ rs, r.1 j = 0
  | [], _ => by simp
  | r :: rs, h => by
    simp only [extractPivot] at h; split at h
    · simp at h
    · rename_i hr; simp only [ne_eq, not_not] at hr
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hrs
      · exact hr
      · exact extractPivot_eq_none (by simpa using h) r' hrs

private lemma extractPivot_eq_some {K : Type*} [Field K] [DecidableEq K] {D : ℕ} {j : Fin D} :
    ∀ {rs : List ((Fin D → K) × K)} {v : (Fin D → K) × K} {rest : List ((Fin D → K) × K)},
      (extractPivot j rs).1 = some (v, rest) → v.1 j ≠ 0 ∧ rs.Perm (v :: rest)
  | [], _, _, h => by simp [extractPivot] at h
  | r :: rs, v, rest, h => by
    simp only [extractPivot] at h; split at h
    · rename_i hr; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨hr, List.Perm.refl _⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', rest'⟩, hrec, hmk⟩
      simp only [Prod.mk.injEq] at hmk
      rcases hmk with ⟨rfl, rfl⟩
      have ih := extractPivot_eq_some hrec
      exact ⟨ih.1, (ih.2.cons r).trans (List.Perm.swap v' r rest')⟩

private def elimRow {K : Type*} [Field K] {D : ℕ} (j : Fin D)
    (p r : (Fin D → K) × K) : (Fin D → K) × K :=
  (r.1 - r.1 j • p.1, r.2 - r.1 j * p.2)

private def gaussStep {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    (j : Fin D) (pivots : List (Fin D × ((Fin D → K) × K)))
    (todo : List ((Fin D → K) × K)) (ops : ℕ) :
    Option (List (Fin D × ((Fin D → K) × K)) × List ((Fin D → K) × K)) × ℕ :=
  let (ep, c) := extractPivot j todo
  match ep with
  | none => (none, ops + c)
  | some (v, rest) =>
    let p : (Fin D → K) × K := ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2)
    let pivots' := pivots.map (fun q ↦ (q.1, elimRow j p q.2)) ++ [(j, p)]
    let rest' := rest.map (elimRow j p)
    (some (pivots', rest'), ops + c + (D + 2) + (pivots.length + rest.length) * (2 * (D + 1)))

private def gaussSweep {K : Type*} [Field K] [DecidableEq K] {D : ℕ} :
    List (Fin D) → List (Fin D × ((Fin D → K) × K)) → List ((Fin D → K) × K) → ℕ →
      Option (List (Fin D × ((Fin D → K) × K)) × List ((Fin D → K) × K)) × ℕ
  | [], pivots, todo, ops => (some (pivots, todo), ops)
  | j :: cs, pivots, todo, ops =>
    match gaussStep j pivots todo ops with
    | (none, ops') => (none, ops')
    | (some (pivots', rest'), ops') => gaussSweep cs pivots' rest' ops'

/-- Computable Gauss–Jordan solver returning both the optional solution of `M *ᵥ x = b` and the
prescribed pivot-test and dense-row arithmetic charges, not a count of evaluator operations. -/
def solveLinearSystemCost {K : Type*} [Field K] [DecidableEq K] (D : ℕ)
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K) : Option (Fin D → K) × ℕ :=
  let init : List ((Fin D → K) × K) := (List.finRange D).map (fun i ↦ (M i, b i))
  match gaussSweep (List.finRange D) [] init 0 with
  | (none, ops) => (none, ops)
  | (some (pivots, _), ops) =>
    let x : Fin D → K := fun j ↦
      match pivots.find? (fun q ↦ decide (q.1 = j)) with
      | some q => q.2.2
      | none => 0
    (some x, ops)

/-- Exact Gauss–Jordan linear system solver: given `M : Matrix (Fin D) (Fin D) K` and
`b : Fin D → K`, returns `some x` with `M *ᵥ x = b` when `M` is nonsingular, and `none`
otherwise. -/
def solveLinearSystem {K : Type*} [Field K] [DecidableEq K] (D : ℕ)
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K) : Option (Fin D → K) :=
  (solveLinearSystemCost D M b).1

lemma solveLinearSystem_def {K : Type*} [Field K] [DecidableEq K] (D : ℕ)
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K) :
    solveLinearSystem D M b = (solveLinearSystemCost D M b).1 := by rfl

/-- Uniform bound for the modeled pivot tests, row normalizations, and eliminations of
`solveLinearSystemCost D` across `D` columns. -/
@[expose] def solveLinearSystemOps (D : ℕ) : ℕ :=
  D * (D + (D + 2) + D * (2 * (D + 1)))

lemma solveLinearSystemOps_def (D : ℕ) :
    solveLinearSystemOps D = D * (D + (D + 2) + D * (2 * (D + 1))) := by rfl

@[simp]
lemma solveLinearSystemOps_zero : solveLinearSystemOps 0 = 0 := by rfl

private structure IsGaussState {K : Type*} [Field K] {D : ℕ}
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K)
    (cs : List (Fin D)) (pivots : List (Fin D × ((Fin D → K) × K)))
    (todo : List ((Fin D → K) × K)) : Prop where
  len_eq : pivots.length + todo.length = D
  pivots_nodup : (pivots.map Prod.fst).Nodup
  pivots_not_mem : ∀ q ∈ pivots, q.1 ∉ cs
  mem_pivots_of_not_mem : ∀ j : Fin D, j ∉ cs → ∃ q ∈ pivots, q.1 = j
  pivot_self : ∀ q ∈ pivots, q.2.1 q.1 = 1
  pivot_other : ∀ q ∈ pivots, ∀ q' ∈ pivots, q'.1 ≠ q.1 → q.2.1 q'.1 = 0
  todo_zero : ∀ w ∈ todo, ∀ j : Fin D, j ∉ cs → w.1 j = 0
  sol_iff : ∀ (c : K) (x : Fin D → K),
    (∀ i : Fin D, M i ⬝ᵥ x = c * b i) ↔
      (∀ q ∈ pivots, q.2.1 ⬝ᵥ x = c * q.2.2) ∧ (∀ w ∈ todo, w.1 ⬝ᵥ x = c * w.2)

private lemma isGaussState_init {K : Type*} [Field K] {D : ℕ}
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K) :
    IsGaussState M b (List.finRange D) [] ((List.finRange D).map (fun i ↦ (M i, b i))) where
  len_eq := by simp
  pivots_nodup := by simp
  pivots_not_mem := by simp
  mem_pivots_of_not_mem j hj := (hj (List.mem_finRange j)).elim
  pivot_self := by simp
  pivot_other := by simp
  todo_zero _ _ j hj := (hj (List.mem_finRange j)).elim
  sol_iff c x := by
    simp only [List.not_mem_nil, false_imp_iff, implies_true, true_and, List.mem_map,
      List.mem_finRange, forall_exists_index, forall_apply_eq_imp_iff]

private lemma dotProduct_elimRow_scaled_iff {K : Type*} [Field K] {D : ℕ} (j : Fin D)
    {p r : (Fin D → K) × K} {c : K} {x : Fin D → K} (hp : p.1 ⬝ᵥ x = c * p.2) :
    (elimRow j p r).1 ⬝ᵥ x = c * (elimRow j p r).2 ↔ r.1 ⬝ᵥ x = c * r.2 := by
  have hdot : (elimRow j p r).1 ⬝ᵥ x = r.1 ⬝ᵥ x - r.1 j * (p.1 ⬝ᵥ x) := by
    simp [elimRow, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hdot, hp]
  have hrhs : c * (elimRow j p r).2 = c * r.2 - r.1 j * (c * p.2) := by
    simp only [elimRow]; ring
  rw [hrhs]
  exact ⟨fun h ↦ sub_left_inj.mp h, fun h ↦ by rw [h]⟩

private lemma isGaussState_step {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b : Fin D → K} {j : Fin D} {cs : List (Fin D)}
    {pivots : List (Fin D × ((Fin D → K) × K))} {todo : List ((Fin D → K) × K)}
    (hs : IsGaussState M b (j :: cs) pivots todo) (hjcs : j ∉ cs)
    {v : (Fin D → K) × K} {rest : List ((Fin D → K) × K)}
    (hep : (extractPivot j todo).1 = some (v, rest)) :
    let p : (Fin D → K) × K := ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2)
    IsGaussState M b cs (pivots.map (fun q ↦ (q.1, elimRow j p q.2)) ++ [(j, p)])
      (rest.map (elimRow j p)) := by
  obtain ⟨hvj, hperm⟩ := extractPivot_eq_some hep
  have hv_mem : v ∈ todo := hperm.symm.subset List.mem_cons_self
  have hrest_mem : ∀ w ∈ rest, w ∈ todo := fun w hw ↦
    hperm.symm.subset (List.mem_cons_of_mem _ hw)
  set p : (Fin D → K) × K := ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2)
  have hpj : p.1 j = 1 := by simp [p, inv_mul_cancel₀ hvj]
  have hp_zero : ∀ k : Fin D, k ∉ j :: cs → p.1 k = 0 := fun k hk ↦ by
    simp [p, hs.todo_zero v hv_mem k hk]
  have hp_piv : ∀ q ∈ pivots, p.1 q.1 = 0 := fun q hq ↦ hp_zero q.1 (hs.pivots_not_mem q hq)
  refine
    { len_eq := ?_
      pivots_nodup := ?_
      pivots_not_mem := ?_
      mem_pivots_of_not_mem := ?_
      pivot_self := ?_
      pivot_other := ?_
      todo_zero := ?_
      sol_iff := ?_ }
  · have hlen := hperm.length_eq
    simp only [List.length_append, List.length_map, List.length_singleton]
    simp only [List.length_cons] at hlen
    have hst := hs.len_eq; omega
  · rw [List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hs.pivots_nodup, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map, List.mem_singleton, Function.comp_apply] at ha hb
    obtain ⟨q, hq, rfl⟩ := ha
    obtain ⟨_, rfl, rfl⟩ := hb
    exact hs.pivots_not_mem q hq (hab ▸ List.mem_cons_self)
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl) hmem
    · exact hs.pivots_not_mem q hq (List.mem_cons_of_mem j hmem)
    · exact hjcs hmem
  · intro k hk
    rcases eq_or_ne k j with rfl | hne
    · exact ⟨(k, p), List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hs.mem_pivots_of_not_mem k (by simp [hne, hk])
      exact ⟨(q.1, elimRow j p q.2), List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩), rfl⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl)
    · simp [elimRow, hs.pivot_self q hq, hp_piv q hq]
    · exact hpj
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨q, hq, rfl⟩ | rfl) _ (⟨q', hq', rfl⟩ | rfl) hne
    · simp [elimRow, hs.pivot_other q hq q' hq' hne, hp_piv q' hq']
    · simp [elimRow, hpj]
    · exact hp_piv q' hq'
    · exact absurd rfl hne
  · simp only [List.mem_map]
    rintro _ ⟨w, hw, rfl⟩ k hk
    rcases eq_or_ne k j with rfl | hne
    · simp [elimRow, hpj]
    · have hk' : k ∉ j :: cs := by simp [hne, hk]
      simp [elimRow, hs.todo_zero w (hrest_mem w hw) k hk', hp_zero k hk']
  · intro c x
    rw [hs.sol_iff c x]
    have hpx : p.1 ⬝ᵥ x = c * p.2 ↔ v.1 ⬝ᵥ x = c * v.2 := by
      simp only [p, smul_dotProduct, smul_eq_mul]
      constructor <;> intro h
      · calc
          v.1 ⬝ᵥ x = v.1 j * ((v.1 j)⁻¹ * (v.1 ⬝ᵥ x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hvj, one_mul]
          _ = v.1 j * (c * ((v.1 j)⁻¹ * v.2)) := by rw [h]
          _ = c * (v.1 j * (v.1 j)⁻¹ * v.2) := by ring
          _ = c * v.2 := by rw [mul_inv_cancel₀ hvj, one_mul]
      · rw [h]; ring
    have htodo_iff : (∀ w ∈ todo, w.1 ⬝ᵥ x = c * w.2) ↔
        v.1 ⬝ᵥ x = c * v.2 ∧ ∀ w ∈ rest, w.1 ⬝ᵥ x = c * w.2 := by
      simp only [hperm.mem_iff, List.mem_cons, forall_eq_or_imp]
    rw [htodo_iff]
    constructor
    · rintro ⟨hpiv, hvx, hrest⟩
      refine ⟨?_, ?_⟩
      · simp only [List.mem_append, List.mem_map, List.mem_singleton]
        rintro _ (⟨q, hq, rfl⟩ | rfl)
        · exact (dotProduct_elimRow_scaled_iff j (hpx.mpr hvx)).mpr (hpiv q hq)
        · exact hpx.mpr hvx
      · simp only [List.mem_map]
        rintro _ ⟨w, hw, rfl⟩
        exact (dotProduct_elimRow_scaled_iff j (hpx.mpr hvx)).mpr (hrest w hw)
    · rintro ⟨hpiv', hrest'⟩
      have hpx' : p.1 ⬝ᵥ x = c * p.2 :=
        hpiv' (j, p) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      refine ⟨fun q hq ↦ ?_, hpx.mp hpx', fun w hw ↦ ?_⟩
      · exact (dotProduct_elimRow_scaled_iff j hpx').mp
          (hpiv' (q.1, elimRow j p q.2) (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      · exact (dotProduct_elimRow_scaled_iff j hpx').mp
          (hrest' (elimRow j p w) (List.mem_map.mpr ⟨w, hw, rfl⟩))

private lemma list_find?_eq_some_of_nodup {α β : Type*} [DecidableEq α] :
    ∀ {l : List (α × β)} (_ : (l.map Prod.fst).Nodup) {q : α × β} (_ : q ∈ l),
      l.find? (fun q' ↦ decide (q'.1 = q.1)) = some q
  | [], _, _, hq => by simp at hq
  | a :: l, hnd, q, hq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hq with rfl | hql
    · simp [List.find?]
    · have hne : a.1 ≠ q.1 := fun h ↦ hnd.1 ⟨q, hql, h.symm⟩
      simp [List.find?, hne, list_find?_eq_some_of_nodup hnd.2 hql]

private lemma isGaussState_ker_nontrivial_of_none {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b : Fin D → K} {j : Fin D} {cs : List (Fin D)}
    {pivots : List (Fin D × ((Fin D → K) × K))} {todo : List ((Fin D → K) × K)}
    (hs : IsGaussState M b (j :: cs) pivots todo)
    (hep : (extractPivot j todo).1 = none) :
    ∃ w : Fin D → K, w ≠ 0 ∧ M *ᵥ w = 0 := by
  let w : Fin D → K := fun k ↦
    if k = j then 1
    else match pivots.find? (fun q ↦ decide (q.1 = k)) with
      | some q => -q.2.1 j
      | none => 0
  refine ⟨w, fun h0 ↦ (one_ne_zero (α := K)) (by simpa [w] using congrFun h0 j), ?_⟩
  have hrow : ∀ i : Fin D, M i ⬝ᵥ w = 0 := by
    have hsol0 := (hs.sol_iff 0 w).mpr
    simp only [zero_mul] at hsol0
    refine hsol0 ⟨fun q hq ↦ ?_, fun u hu ↦ ?_⟩
    · have hqj : q.1 ≠ j := fun h ↦ hs.pivots_not_mem q hq (h ▸ List.mem_cons_self)
      have hfind : pivots.find? (fun q' ↦ decide (q'.1 = q.1)) = some q :=
        list_find?_eq_some_of_nodup hs.pivots_nodup hq
      have hzero : ∀ k : Fin D, k ≠ j → k ≠ q.1 → q.2.1 k * w k = 0 := fun k hkj hkq ↦ by
        by_cases hex : ∃ q' ∈ pivots, q'.1 = k
        · obtain ⟨q', hq', rfl⟩ := hex
          rw [hs.pivot_other q hq q' hq' hkq, zero_mul]
        · have hfn : pivots.find? (fun q' ↦ decide (q'.1 = k)) = none := by
            rw [List.find?_eq_none]
            intro q' hq'; simp only [decide_eq_true_eq]; exact fun h ↦ hex ⟨q', hq', h⟩
          simp [w, hkj, hfn]
      have hsum : ∑ k : Fin D, q.2.1 k * w k = q.2.1 j * w j + q.2.1 q.1 * w q.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = j ∨ k = q.1)]
        have hother : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬(k = j ∨ k = q.1)),
            q.2.1 k * w k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
          exact hzero k hk.1 hk.2
        rw [hother, add_zero, Finset.filter_or, Finset.sum_union]
        · simp [Finset.filter_eq']
        · exact Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hqj (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            exact hk₂.symm.trans hk₁)
      change ∑ k : Fin D, q.2.1 k * w k = 0
      rw [hsum]
      have hwj : w j = 1 := by simp [w]
      have hwq : w q.1 = -q.2.1 j := by simp [w, hqj, hfind]
      rw [hwj, hwq, hs.pivot_self q hq]; ring
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases eq_or_ne k j with rfl | hkj
      · rw [extractPivot_eq_none hep u hu, zero_mul]
      · by_cases hex : ∃ q ∈ pivots, q.1 = k
        · obtain ⟨q, hq, rfl⟩ := hex
          rw [hs.todo_zero u hu q.1 (hs.pivots_not_mem q hq), zero_mul]
        · have hfn : pivots.find? (fun q ↦ decide (q.1 = k)) = none := by
            rw [List.find?_eq_none]
            intro q hq; simp only [decide_eq_true_eq]; exact fun h ↦ hex ⟨q, hq, h⟩
          simp [w, hkj, hfn]
  funext i; simpa [Matrix.mulVec] using hrow i

private lemma gaussStep_eq_some {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    (j : Fin D) (pivots : List (Fin D × ((Fin D → K) × K)))
    (todo : List ((Fin D → K) × K)) (ops : ℕ)
    {v : (Fin D → K) × K} {rest : List ((Fin D → K) × K)}
    (hep : (extractPivot j todo).1 = some (v, rest)) :
    let p : (Fin D → K) × K := ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2)
    gaussStep j pivots todo ops =
      (some (pivots.map (fun q ↦ (q.1, elimRow j p q.2)) ++ [(j, p)], rest.map (elimRow j p)),
        ops + (extractPivot j todo).2 + (D + 2) +
          (pivots.length + rest.length) * (2 * (D + 1))) := by
  simp [gaussStep, hep]

private lemma gaussSweep_sound_and_complete {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b : Fin D → K} :
    ∀ {cs : List (Fin D)} (_ : cs.Nodup) {pivots : List (Fin D × ((Fin D → K) × K))}
      {todo : List ((Fin D → K) × K)} {ops : ℕ} (_ : IsGaussState M b cs pivots todo),
      (∀ pivots' todo' ops', gaussSweep cs pivots todo ops = (some (pivots', todo'), ops') →
        IsGaussState M b [] pivots' todo') ∧
      ((∀ v : Fin D → K, M *ᵥ v = 0 → v = 0) →
        (gaussSweep cs pivots todo ops).1 ≠ none)
  | [], _, pivots, todo, ops, hs =>
    ⟨fun _ _ _ h ↦ by
      simp only [gaussSweep, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact hs,
     fun _ ↦ by simp [gaussSweep]⟩
  | j :: cs, hnd, pivots, todo, ops, hs => by
    have hjcs : j ∉ cs := (List.nodup_cons.mp hnd).1
    have hnd' : cs.Nodup := (List.nodup_cons.mp hnd).2
    rcases hep : (extractPivot j todo).1 with _ | ⟨v, rest⟩
    · have hstep : gaussStep j pivots todo ops = (none, ops + (extractPivot j todo).2) := by
        simp [gaussStep, hep]
      refine ⟨fun _ _ _ h ↦ ?_, fun hinj ↦ ?_⟩
      · simp [gaussSweep, hstep] at h
      · obtain ⟨w, hw0, hMw⟩ := isGaussState_ker_nontrivial_of_none hs hep
        exact (hw0 (hinj w hMw)).elim
    · have hs' := isGaussState_step hs hjcs hep
      rw [gaussSweep, gaussStep_eq_some j pivots todo ops hep]
      exact gaussSweep_sound_and_complete hnd' hs'

/-- Soundness of `solveLinearSystem`: whenever it returns `some x`, `M *ᵥ x = b`. -/
theorem solveLinearSystem_eq_some {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b x : Fin D → K}
    (h : solveLinearSystem D M b = some x) : M *ᵥ x = b := by
  rw [solveLinearSystem_def, solveLinearSystemCost] at h
  set init := (List.finRange D).map (fun i ↦ (M i, b i))
  dsimp only at h
  rcases hsw : gaussSweep (List.finRange D) [] init 0 with ⟨res, ops⟩
  rw [hsw] at h
  cases res with
  | none => simp at h
  | some st =>
    rcases st with ⟨pivots, todo⟩
    have hst := (gaussSweep_sound_and_complete (List.nodup_finRange D)
      (isGaussState_init M b)).1 pivots todo ops hsw
    simp only [Option.some.injEq] at h
    have hx : x = fun j ↦ match pivots.find? (fun q ↦ decide (q.1 = j)) with
        | some q => q.2.2
        | none => 0 := h.symm
    have htodo_nil : todo = [] := by
      have hsub : List.finRange D ⊆ pivots.map Prod.fst := fun j _ ↦ by
        obtain ⟨q, hq, rfl⟩ := hst.mem_pivots_of_not_mem j (by simp)
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have hcard : D ≤ (pivots.map Prod.fst).length := by
        have h1 : (List.finRange D).toFinset ⊆ (pivots.map Prod.fst).toFinset :=
          fun j hj ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hj))
        have h2 := Finset.card_le_card h1
        rw [List.toFinset_card_of_nodup (List.nodup_finRange D), List.length_finRange,
          List.toFinset_card_of_nodup hst.pivots_nodup] at h2
        exact h2
      have hlen := hst.len_eq; rw [List.length_map] at hcard
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hrows : ∀ i : Fin D, M i ⬝ᵥ x = 1 * b i := by
      rw [hst.sol_iff 1]
      refine ⟨fun q hq ↦ ?_, fun w hw ↦ by simp [htodo_nil] at hw⟩
      have hsum : ∑ k : Fin D, q.2.1 k * x k = q.2.1 q.1 * q.2.2 := by
        rw [Finset.sum_eq_single q.1]
        · rw [hx]; dsimp only; rw [list_find?_eq_some_of_nodup hst.pivots_nodup hq]
        · intro k _ hkq
          obtain ⟨q', hq', rfl⟩ := hst.mem_pivots_of_not_mem k (by simp)
          rw [hst.pivot_other q hq q' hq' hkq, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      change ∑ k : Fin D, q.2.1 k * x k = 1 * q.2.2
      rw [hsum, hst.pivot_self q hq, one_mul]
    funext i; simpa [Matrix.mulVec] using hrows i

/-- Completeness of `solveLinearSystem` for injective matrices: if `M *ᵥ x = b` and `M` has
trivial kernel, then `solveLinearSystem D M b = some x`. -/
theorem solveLinearSystem_eq_some_of_inj {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b x : Fin D → K}
    (hx : M *ᵥ x = b) (hinj : ∀ v : Fin D → K, M *ᵥ v = 0 → v = 0) :
    solveLinearSystem D M b = some x := by
  have hne : (solveLinearSystem D M b).isSome := by
    rw [solveLinearSystem_def, solveLinearSystemCost]
    dsimp only
    have hsw := (gaussSweep_sound_and_complete (ops := 0) (List.nodup_finRange D)
      (isGaussState_init M b)).2 hinj
    rcases hg : gaussSweep (List.finRange D) []
        ((List.finRange D).map (fun i ↦ (M i, b i))) 0 with ⟨res, ops⟩
    rw [hg] at hsw
    cases res with
    | none => exact (hsw rfl).elim
    | some _ => rfl
  rcases Option.isSome_iff_exists.mp hne with ⟨y, hy⟩
  have hy_sol : M *ᵥ y = b := solveLinearSystem_eq_some hy
  have hdiff : M *ᵥ (y - x) = 0 := by rw [Matrix.mulVec_sub, hy_sol, hx, sub_self]
  have hyx : y = x := sub_eq_zero.mp (hinj (y - x) hdiff)
  exact hyx ▸ hy

/-- Completeness of `solveLinearSystem` under unique solvability `(∃! x, M *ᵥ x = b)`. -/
theorem solveLinearSystem_of_exists_unique {K : Type*} [Field K] [DecidableEq K] {D : ℕ}
    {M : Matrix (Fin D) (Fin D) K} {b : Fin D → K} (huniq : ∃! x, M *ᵥ x = b) :
    ∃ x, solveLinearSystem D M b = some x ∧ M *ᵥ x = b := by
  obtain ⟨x, hx, hxx⟩ := huniq
  refine ⟨x, solveLinearSystem_eq_some_of_inj hx fun v hv ↦ ?_, hx⟩
  have hxv : M *ᵥ (x + v) = b := by rw [Matrix.mulVec_add, hx, hv, add_zero]
  simpa using congrArg (· - x) (hxx (x + v) hxv)

private lemma gaussSweep_ops_le {K : Type*} [Field K] [DecidableEq K] {D : ℕ} :
    ∀ (cs : List (Fin D)) (pivots : List (Fin D × ((Fin D → K) × K)))
      (todo : List ((Fin D → K) × K)) (ops : ℕ),
      pivots.length + todo.length = D →
      (gaussSweep cs pivots todo ops).2 ≤
        ops + cs.length * (D + (D + 2) + D * (2 * (D + 1)))
  | [], _, _, ops, _ => by simp [gaussSweep]
  | j :: cs, pivots, todo, ops, hlen => by
    simp only [gaussSweep, List.length_cons]
    rcases hep : (extractPivot j todo).1 with _ | ⟨v, rest⟩
    · have hstep : gaussStep j pivots todo ops = (none, ops + (extractPivot j todo).2) := by
        simp [gaussStep, hep]
      rw [hstep]
      dsimp only [gaussSweep]
      have hc := extractPivot_ops_le j todo
      have h2 : D + (D + 2) + D * (2 * (D + 1)) ≤
          (cs.length + 1) * (D + (D + 2) + D * (2 * (D + 1))) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · have hperm := (extractPivot_eq_some hep).2
      have hlen_rest : pivots.length + rest.length ≤ D := by
        have hpeq := hperm.length_eq; simp only [List.length_cons] at hpeq; omega
      have hlen' :
          (pivots.map (fun q ↦ (q.1, elimRow j ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2) q.2)) ++
            [(j, ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2))]).length +
          (rest.map (elimRow j ((v.1 j)⁻¹ • v.1, (v.1 j)⁻¹ * v.2))).length = D := by
        have hpeq := hperm.length_eq
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hpeq ⊢
        omega
      have hc := extractPivot_ops_le j todo
      rw [gaussStep_eq_some j pivots todo ops hep]
      have ih := gaussSweep_ops_le cs _ _
        (ops + (extractPivot j todo).2 + (D + 2) + (pivots.length + rest.length) * (2 * (D + 1)))
        hlen'
      have hmul : (pivots.length + rest.length) * (2 * (D + 1)) ≤ D * (2 * (D + 1)) :=
        Nat.mul_le_mul_right _ hlen_rest
      calc
        (gaussSweep cs _ _ _).2
          ≤ ops + (extractPivot j todo).2 + (D + 2) +
              (pivots.length + rest.length) * (2 * (D + 1)) +
              cs.length * (D + (D + 2) + D * (2 * (D + 1))) := ih
        _ ≤ ops + (D + (D + 2) + D * (2 * (D + 1))) +
              cs.length * (D + (D + 2) + D * (2 * (D + 1))) := by omega
        _ = ops + (cs.length + 1) * (D + (D + 2) + D * (2 * (D + 1))) := by ring

/-- The modeled arithmetic counter of `solveLinearSystemCost D M b` never exceeds
`solveLinearSystemOps D`. -/
theorem solveLinearSystemCost_ops_le {K : Type*} [Field K] [DecidableEq K] (D : ℕ)
    (M : Matrix (Fin D) (Fin D) K) (b : Fin D → K) :
    (solveLinearSystemCost D M b).2 ≤ solveLinearSystemOps D := by
  rw [solveLinearSystemCost, solveLinearSystemOps_def]
  dsimp only
  have h := gaussSweep_ops_le (List.finRange D) []
    ((List.finRange D).map (fun i ↦ (M i, b i))) 0 (by simp)
  rw [List.length_finRange, zero_add] at h
  rcases hsw : gaussSweep (List.finRange D) []
      ((List.finRange D).map (fun i ↦ (M i, b i))) 0 with ⟨res, ops⟩
  rw [hsw] at h
  cases res <;> exact h

/-- Cubic bound on the modeled budget: `solveLinearSystemOps D ≤ 10 * (D + 1) ^ 3`. -/
theorem solveLinearSystemOps_le (D : ℕ) : solveLinearSystemOps D ≤ 10 * (D + 1) ^ 3 := by
  rw [solveLinearSystemOps_def]
  have h1 : D * (D + (D + 2) + D * (2 * (D + 1))) = 2 * D * (D + 1) ^ 2 := by ring
  have h2 : 2 * D * (D + 1) ^ 2 ≤ 2 * (D + 1) * (D + 1) ^ 2 := by gcongr; omega
  have h3 : 2 * (D + 1) * (D + 1) ^ 2 = 2 * (D + 1) ^ 3 := by ring
  have h4 : 2 * (D + 1) ^ 3 ≤ 10 * (D + 1) ^ 3 := by gcongr; decide
  omega

end GaussianElimination

end HyperplaneArrangement

end

@[expose] public section

namespace HyperplaneArrangement

/-! ### 3. Pointed orthant-face vertex-or-ray lemma -/

section VertexOrRay

/-- Signed evaluation of an affine hyperplane `h = (a, c)` at `x : Fin D → K`. -/
def signOf {K : Type*} {D : ℕ} [Ring K] [LinearOrder K] (h : (Fin D → K) × K)
    (x : Fin D → K) : SignType :=
  SignType.sign (h.1 ⬝ᵥ x - h.2)

lemma signOf_def {K : Type*} {D : ℕ} [Ring K] [LinearOrder K] (h : (Fin D → K) × K)
    (x : Fin D → K) : signOf h x = SignType.sign (h.1 ⬝ᵥ x - h.2) := rfl

@[simp, grind =]
lemma signOf_mk {K : Type*} {D : ℕ} [Ring K] [LinearOrder K] (a : Fin D → K) (c : K)
    (x : Fin D → K) : signOf (a, c) x = SignType.sign (a ⬝ᵥ x - c) := rfl

/-- Closure of the face containing `x₀` in the arrangement `L`: points satisfying the weak
inequality or equality induced by each hyperplane `h ∈ L` at `x₀`. -/
def InClosure {K : Type*} {D : ℕ} [Ring K] [LinearOrder K]
    (L : List ((Fin D → K) × K)) (x₀ x : Fin D → K) : Prop :=
  ∀ h ∈ L, (signOf h x₀ = 0 → h.1 ⬝ᵥ x = h.2) ∧
    (signOf h x₀ = 1 → h.2 ≤ h.1 ⬝ᵥ x) ∧ (signOf h x₀ = -1 → h.1 ⬝ᵥ x ≤ h.2)

lemma inClosure_def {K : Type*} {D : ℕ} [Ring K] [LinearOrder K]
    (L : List ((Fin D → K) × K)) (x₀ x : Fin D → K) :
    InClosure L x₀ x = ∀ h ∈ L, (signOf h x₀ = 0 → h.1 ⬝ᵥ x = h.2) ∧
      (signOf h x₀ = 1 → h.2 ≤ h.1 ⬝ᵥ x) ∧ (signOf h x₀ = -1 → h.1 ⬝ᵥ x ≤ h.2) := rfl

@[simp, grind =]
lemma inClosure_iff {K : Type*} {D : ℕ} [Ring K] [LinearOrder K]
    (L : List ((Fin D → K) × K)) (x₀ x : Fin D → K) :
    InClosure L x₀ x ↔ ∀ h ∈ L, (signOf h x₀ = 0 → h.1 ⬝ᵥ x = h.2) ∧
      (signOf h x₀ = 1 → h.2 ≤ h.1 ⬝ᵥ x) ∧ (signOf h x₀ = -1 → h.1 ⬝ᵥ x ≤ h.2) := Iff.rfl

private lemma self_mem_inClosure {K : Type*} {D : ℕ} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] (L : List ((Fin D → K) × K)) (x₀ : Fin D → K) :
    InClosure L x₀ x₀ := by
  intro h _
  refine ⟨fun hz ↦ ?_, fun hp ↦ ?_, fun hn ↦ ?_⟩
  · rw [signOf_def, sign_eq_zero_iff, sub_eq_zero] at hz; exact hz
  · rw [signOf_def, sign_eq_one_iff, sub_pos] at hp; exact hp.le
  · rw [signOf_def, sign_eq_neg_one_iff, sub_neg] at hn; exact hn.le

private lemma exists_basis_of_forall_dotProduct_eq_zero {K : Type*} [Field K] {D : ℕ}
    (act : Finset ((Fin D → K) × K))
    (hker : ∀ w : Fin D → K, (∀ h ∈ act, h.1 ⬝ᵥ w = 0) → w = 0) :
    ∃ S : Fin D → (Fin D → K) × K,
      (∀ i, S i ∈ act) ∧ (∀ w : Fin D → K, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) := by
  classical
  let s : Set (Fin D → K) := Prod.fst '' (act : Set ((Fin D → K) × K))
  have htop : ⊤ ≤ Submodule.span K s := by
    by_contra hlt
    let T := Submodule.span K s
    have hne_top : T ≠ ⊤ := fun h ↦ hlt (le_of_eq h.symm)
    obtain ⟨T', hcomp⟩ := Submodule.exists_isCompl T
    have hT'_ne : T' ≠ ⊥ := fun hbot ↦ hne_top (by simpa [hbot] using hcomp.sup_eq_top)
    have hex : ∃ u₀ ∈ T', u₀ ≠ 0 := by
      by_contra h; push Not at h; exact hT'_ne ((Submodule.eq_bot_iff T').mpr h)
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hex
    let b' := Module.Basis.ofVectorSpace K T'
    have hrep_ne : b'.repr ⟨u₀, hu₀_mem⟩ ≠ 0 := fun hr ↦
      hu₀_ne (congrArg Subtype.val (b'.repr.injective (hr.trans (map_zero b'.repr).symm)))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrep_ne
    let φ : (Fin D → K) →ₗ[K] K := (b'.coord idx).comp (T'.projectionOnto T hcomp.symm)
    let w : Fin D → K := fun j ↦ φ (Pi.single j (1 : K))
    have hdot_phi : ∀ u : Fin D → K, u ⬝ᵥ w = φ u := fun u ↦ by
      have hu : u = ∑ j : Fin D, u j • Pi.single j (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, w]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hidx (by
      have h0 : φ u₀ = 0 := by rw [← hdot_phi u₀, hw0, dotProduct_zero]
      simpa [φ, Submodule.projectionOnto_apply_of_mem_left hcomp.symm hu₀_mem] using h0)
    have hw_ker : ∀ h ∈ act, h.1 ⬝ᵥ w = 0 := fun h hh ↦ by
      rw [hdot_phi]
      have hproj : T'.projectionOnto T hcomp.symm h.1 = 0 :=
        Submodule.projectionOnto_apply_of_mem_right hcomp.symm
          (Submodule.subset_span ⟨h, hh, rfl⟩)
      simp [φ, hproj]
    exact hw_ne (hker w hw_ker)
  let b := Module.Basis.ofSpan htop
  have hfin : Fintype ((linearIndepOn_empty K id).extend (Set.empty_subset s)) := by
    have := Module.Finite.finite_basis b
    exact Fintype.ofFinite _
  have hcard : Fintype.card ((linearIndepOn_empty K id).extend (Set.empty_subset s)) = D := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin D ≃ ((linearIndepOn_empty K id).extend (Set.empty_subset s)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hsub : ∀ i, b (e i) ∈ s := fun i ↦ Module.Basis.ofSpan_subset htop ⟨e i, rfl⟩
  let S : Fin D → (Fin D → K) × K := fun i ↦ (hsub i).choose
  refine ⟨S, fun i ↦ (hsub i).choose_spec.1, fun w hw ↦ funext fun j ↦ ?_⟩
  have hj_mem : Pi.single j (1 : K) ∈ Submodule.span K (Set.range (fun i ↦ (S i).1)) := by
    have hrange : Set.range (fun i ↦ (S i).1) = Set.range b := by
      ext u; constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, (hsub i).choose_spec.2.symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e.symm x, by
          dsimp only [S]; rw [(hsub (e.symm x)).choose_spec.2, e.apply_symm_apply]⟩
    rw [hrange, b.span_eq]; trivial
  have hzero : ∀ u ∈ Submodule.span K (Set.range (fun i ↦ (S i).1)), u ⬝ᵥ w = 0 := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hw i
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul a _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  simpa using hzero (Pi.single j (1 : K)) hj_mem

private def Blocks {K : Type*} {D : ℕ} [Ring K] [LinearOrder K]
    (x₀ u : Fin D → K) (h : (Fin D → K) × K) : Prop :=
  (signOf h x₀ = 1 ∧ h.1 ⬝ᵥ u < 0) ∨ (signOf h x₀ = -1 ∧ 0 < h.1 ⬝ᵥ u)

private lemma step_direction_of_nontrivial_ker {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x₀ v : Fin (d + 1) → K) (hv_in : InClosure L x₀ v) {ε : K} (hε : ε ≠ 0)
    {w₀ : Fin (d + 1) → K} (hw₀_ne : w₀ ≠ 0)
    (hw₀_ker : ∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ w₀ = 0) :
    ∃ u : Fin (d + 1) → K,
      (∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ u = 0) ∧
      0 ≤ ε * u (Fin.last d) ∧
      (0 < ε * u (Fin.last d) ∨ ∃ h ∈ L, Blocks x₀ u h) := by
  by_cases hlast : ∃ w : Fin (d + 1) → K,
      (∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ w = 0) ∧ w (Fin.last d) ≠ 0
  · obtain ⟨w, hw_ker, hw_last⟩ := hlast
    have hmul_ne : ε * w (Fin.last d) ≠ 0 := mul_ne_zero hε hw_last
    by_cases hpos : 0 < ε * w (Fin.last d)
    · exact ⟨w, hw_ker, hpos.le, Or.inl hpos⟩
    · have hneg : 0 < ε * (-w) (Fin.last d) := by
        simpa [Pi.neg_apply, mul_neg, neg_pos] using lt_of_le_of_ne (not_lt.mp hpos) hmul_ne
      exact ⟨-w, fun h hh hv ↦ by rw [dotProduct_neg, hw_ker h hh hv, neg_zero],
        hneg.le, Or.inl hneg⟩
  · push Not at hlast
    have hj : ∃ j : Fin (d + 1), w₀ j ≠ 0 := by
      by_contra h0; push Not at h0; exact hw₀_ne (funext h0)
    obtain ⟨j, hj⟩ := hj
    let hj_hp : (Fin (d + 1) → K) × K := (Pi.single j (1 : K), (0 : K))
    have hj_in_L : hj_hp ∈ L := hcoord j
    have hvj_ne : v j ≠ 0 := fun hvj0 ↦ hj (by
      simpa [hj_hp] using hw₀_ker hj_hp hj_in_L (by simp [hj_hp, hvj0]))
    have hj_cl := hv_in hj_hp hj_in_L
    have hw₀_last : w₀ (Fin.last d) = 0 := hlast w₀ hw₀_ker
    let u := if (0 < v j ∧ w₀ j < 0) ∨ (v j < 0 ∧ 0 < w₀ j) then w₀ else -w₀
    have hu_ker : ∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ u = 0 := fun h hh hv ↦ by
      dsimp only [u]; split
      · exact hw₀_ker h hh hv
      · rw [dotProduct_neg, hw₀_ker h hh hv, neg_zero]
    have hu_last : u (Fin.last d) = 0 := by dsimp only [u]; split <;> simp [hw₀_last]
    refine ⟨u, hu_ker, by simp [hu_last], Or.inr ⟨hj_hp, hj_in_L, ?_⟩⟩
    rcases lt_or_gt_of_ne hvj_ne with hvj_lt | hvj_gt
    · have hsign : signOf hj_hp x₀ = -1 := by
        cases hsg : signOf hj_hp x₀ with
        | zero => exact (hvj_ne (by simpa [hj_hp] using hj_cl.1 hsg)).elim
        | pos => exfalso; have := hj_cl.2.1 hsg; simp [hj_hp] at this; linarith
        | neg => rfl
      have huj : 0 < u j := by
        by_cases hc : (0 < v j ∧ w₀ j < 0) ∨ (v j < 0 ∧ 0 < w₀ j)
        · simp only [u, hc, ↓reduceIte]
          rcases hc with ⟨hvpos, _⟩ | ⟨_, hwpos⟩
          · linarith
          · exact hwpos
        · simp only [u, hc, ↓reduceIte, Pi.neg_apply, neg_pos]
          simp only [not_or, not_and, not_lt] at hc
          exact lt_of_le_of_ne (hc.2 hvj_lt) hj
      exact Or.inr ⟨hsign, by simpa [hj_hp] using huj⟩
    · have hsign : signOf hj_hp x₀ = 1 := by
        cases hsg : signOf hj_hp x₀ with
        | zero => exact (hvj_ne (by simpa [hj_hp] using hj_cl.1 hsg)).elim
        | pos => rfl
        | neg => exfalso; have := hj_cl.2.2 hsg; simp [hj_hp] at this; linarith
      have huj : u j < 0 := by
        by_cases hc : (0 < v j ∧ w₀ j < 0) ∨ (v j < 0 ∧ 0 < w₀ j)
        · simp only [u, hc, ↓reduceIte]
          rcases hc with ⟨_, hwneg⟩ | ⟨hvneg, _⟩
          · exact hwneg
          · linarith
        · simp only [u, hc, ↓reduceIte, Pi.neg_apply, neg_lt_zero]
          simp only [not_or, not_and, not_lt] at hc
          exact lt_of_le_of_ne (hc.1 hvj_gt) hj.symm
      exact Or.inl ⟨hsign, by simpa [hj_hp] using huj⟩

private lemma step_inClosure_of_min {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {D : ℕ} (L : List ((Fin D → K) × K)) (x₀ v u : Fin D → K)
    (hv_in : InClosure L x₀ v)
    (hu_ker : ∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ u = 0)
    {h_star : (Fin D → K) × K} (hh_star_L : h_star ∈ L) (hh_star_blk : Blocks x₀ u h_star)
    (hh_star_min : ∀ h ∈ L, Blocks x₀ u h →
      (h_star.2 - h_star.1 ⬝ᵥ v) / (h_star.1 ⬝ᵥ u) ≤ (h.2 - h.1 ⬝ᵥ v) / (h.1 ⬝ᵥ u)) :
    let t_star := (h_star.2 - h_star.1 ⬝ᵥ v) / (h_star.1 ⬝ᵥ u)
    0 < t_star ∧ InClosure L x₀ (v + t_star • u) ∧
      (∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ (v + t_star • u) = h.2) ∧
      h_star.1 ⬝ᵥ v ≠ h_star.2 ∧ h_star.1 ⬝ᵥ (v + t_star • u) = h_star.2 := by
  let stepTime (h : (Fin D → K) × K) : K := (h.2 - h.1 ⬝ᵥ v) / (h.1 ⬝ᵥ u)
  have hu_ne : h_star.1 ⬝ᵥ u ≠ 0 := by
    rcases hh_star_blk with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · exact hlt.ne
    · exact hgt.ne'
  have hstar_ne : h_star.1 ⬝ᵥ v ≠ h_star.2 := fun heq ↦
    hu_ne (hu_ker h_star hh_star_L heq)
  have hstep_pos : ∀ h ∈ L, Blocks x₀ u h → 0 < stepTime h := fun h hhL hhBlk ↦ by
    have hv_ne : h.1 ⬝ᵥ v ≠ h.2 := fun heq ↦ by
      have h0 := hu_ker h hhL heq
      rcases hhBlk with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> linarith
    have hcl := hv_in h hhL
    rcases hhBlk with ⟨hs1, hu_lt⟩ | ⟨hs_neg1, hu_gt⟩
    · have hnum : h.2 - h.1 ⬝ᵥ v < 0 := sub_neg.mpr (lt_of_le_of_ne (hcl.2.1 hs1) (Ne.symm hv_ne))
      dsimp only [stepTime]
      rw [← neg_div_neg_eq]
      exact div_pos (neg_pos.mpr hnum) (neg_pos.mpr hu_lt)
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hcl.2.2 hs_neg1) hv_ne)) hu_gt
  let t_star := stepTime h_star
  have ht_pos : 0 < t_star := hstep_pos h_star hh_star_L hh_star_blk
  refine ⟨ht_pos, fun h hhL ↦ ?_, fun h hhL hv_eq ↦ ?_, hstar_ne, ?_⟩
  · have hcl := hv_in h hhL
    have hdot : h.1 ⬝ᵥ (v + t_star • u) = h.1 ⬝ᵥ v + t_star * (h.1 ⬝ᵥ u) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine ⟨fun hs0 ↦ ?_, fun hs1 ↦ ?_, fun hsn ↦ ?_⟩
    · have hv_eq := hcl.1 hs0
      rw [hdot, hv_eq, hu_ker h hhL hv_eq, mul_zero, add_zero]
    · by_cases hu_nonneg : 0 ≤ h.1 ⬝ᵥ u
      · rw [hdot]; exact le_trans (hcl.2.1 hs1) (le_add_of_nonneg_right
          (mul_nonneg ht_pos.le hu_nonneg))
      · have hu_neg : h.1 ⬝ᵥ u < 0 := lt_of_not_ge hu_nonneg
        have ht_le : t_star ≤ stepTime h := hh_star_min h hhL (Or.inl ⟨hs1, hu_neg⟩)
        have h1 : stepTime h * (h.1 ⬝ᵥ u) ≤ t_star * (h.1 ⬝ᵥ u) :=
          mul_le_mul_of_nonpos_right ht_le hu_neg.le
        have hmul_ge : h.2 - h.1 ⬝ᵥ v ≤ t_star * (h.1 ⬝ᵥ u) := by
          simpa [stepTime, div_mul_cancel₀ _ hu_neg.ne] using h1
        rw [hdot]; linarith
    · by_cases hu_nonpos : h.1 ⬝ᵥ u ≤ 0
      · rw [hdot]; exact le_trans (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hu_nonpos)) (hcl.2.2 hsn)
      · have hu_pos : 0 < h.1 ⬝ᵥ u := lt_of_not_ge hu_nonpos
        have ht_le : t_star ≤ stepTime h := hh_star_min h hhL (Or.inr ⟨hsn, hu_pos⟩)
        have h1 : t_star * (h.1 ⬝ᵥ u) ≤ stepTime h * (h.1 ⬝ᵥ u) :=
          mul_le_mul_of_nonneg_right ht_le hu_pos.le
        have hmul_le : t_star * (h.1 ⬝ᵥ u) ≤ h.2 - h.1 ⬝ᵥ v := by
          simpa [stepTime, div_mul_cancel₀ _ hu_pos.ne'] using h1
        rw [hdot]; linarith
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_eq, hu_ker h hhL hv_eq, mul_zero,
      add_zero]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [div_mul_cancel₀ _ hu_ne]
    ring

private lemma ray_of_no_blockers {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (x₀ v u : Fin (d + 1) → K) (hv_in : InClosure L x₀ v)
    (hu_ker : ∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ u = 0)
    (hno_blk : ∀ h ∈ L, ¬ Blocks x₀ u h)
    {ε : K} (hpos_last : 0 < ε * u (Fin.last d)) (B : K) :
    ∃ y : Fin (d + 1) → K, (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ ε * y (Fin.last d) := by
  let t : K := max 0 ((B - ε * x₀ (Fin.last d)) / (ε * u (Fin.last d)))
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  refine ⟨x₀ + t • u, fun h hhL ↦ ?_, ?_⟩
  · have hnot_blk : ¬ Blocks x₀ u h := hno_blk h hhL
    have hdot : h.1 ⬝ᵥ (x₀ + t • u) - h.2 = (h.1 ⬝ᵥ x₀ - h.2) + t * (h.1 ⬝ᵥ u) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [signOf_def, signOf_def, hdot]
    cases hsg : SignType.sign (h.1 ⬝ᵥ x₀ - h.2) with
    | zero =>
      have hu0 : h.1 ⬝ᵥ u = 0 := hu_ker h hhL ((hv_in h hhL).1 hsg)
      simp [sign_eq_zero_iff.mp hsg, hu0]
    | pos =>
      exact sign_pos (add_pos_of_pos_of_nonneg (sign_eq_one_iff.mp hsg)
        (mul_nonneg ht_nonneg (not_lt.mp fun hlt ↦ hnot_blk (Or.inl ⟨hsg, hlt⟩))))
    | neg =>
      exact sign_neg (add_neg_of_neg_of_nonpos (sign_eq_neg_one_iff.mp hsg)
        (mul_nonpos_of_nonneg_of_nonpos ht_nonneg
          (not_lt.mp fun hgt ↦ hnot_blk (Or.inr ⟨hsg, hgt⟩))))
  · have h1 : ε * (x₀ + t • u) (Fin.last d) =
        ε * x₀ (Fin.last d) + t * (ε * u (Fin.last d)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : B - ε * x₀ (Fin.last d) ≤ t * (ε * u (Fin.last d)) :=
      (div_le_iff₀ hpos_last).mp (le_max_right _ _)
    rw [h1]; linarith

private lemma exists_unbounded_dir_or_vertex {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x₀ : Fin (d + 1) → K) (ε : K) (hε : ε ≠ 0) :
    (∀ B : K, ∃ y : Fin (d + 1) → K,
      (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ ε * y (Fin.last d)) ∨
    ∃ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v : Fin (d + 1) → K),
      (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
        (∀ i, (S i).1 ⬝ᵥ v = (S i).2) ∧ InClosure L x₀ v ∧
        ε * x₀ (Fin.last d) ≤ ε * v (Fin.last d) := by
  classical
  let act (v : Fin (d + 1) → K) := L.toFinset.filter (fun h ↦ h.1 ⬝ᵥ v = h.2)
  have hrec : ∀ (m : ℕ) (v : Fin (d + 1) → K),
      InClosure L x₀ v → ε * x₀ (Fin.last d) ≤ ε * v (Fin.last d) →
      L.toFinset.card - (act v).card ≤ m →
      (∀ B : K, ∃ y : Fin (d + 1) → K,
        (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ ε * y (Fin.last d)) ∨
      ∃ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v' : Fin (d + 1) → K),
        (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
          (∀ i, (S i).1 ⬝ᵥ v' = (S i).2) ∧ InClosure L x₀ v' ∧
          ε * x₀ (Fin.last d) ≤ ε * v' (Fin.last d) := by
    intro m
    induction m with
    | zero =>
      intro v hv_in hv_last hm
      have hker : ∀ w : Fin (d + 1) → K, (∀ h ∈ act v, h.1 ⬝ᵥ w = 0) → w = 0 := by
        have hact_eq : act v = L.toFinset := Finset.eq_of_subset_of_card_le
          (Finset.filter_subset _ _) (by
            have hle : (act v).card ≤ L.toFinset.card := Finset.card_filter_le _ _
            omega)
        intro w hw
        ext j
        have hj_mem : (Pi.single j (1 : K), (0 : K)) ∈ act v := by
          rw [hact_eq, List.mem_toFinset]; exact hcoord j
        simpa using hw _ hj_mem
      obtain ⟨S, hS_mem, hS_ker⟩ := exists_basis_of_forall_dotProduct_eq_zero (act v) hker
      exact Or.inr ⟨S, v, fun i ↦ List.mem_toFinset.mp (Finset.mem_filter.mp (hS_mem i)).1,
        hS_ker, fun i ↦ (Finset.mem_filter.mp (hS_mem i)).2, hv_in, hv_last⟩
    | succ m ih =>
      intro v hv_in hv_last hm
      by_cases hker : ∀ w : Fin (d + 1) → K, (∀ h ∈ act v, h.1 ⬝ᵥ w = 0) → w = 0
      · obtain ⟨S, hS_mem, hS_ker⟩ := exists_basis_of_forall_dotProduct_eq_zero (act v) hker
        exact Or.inr ⟨S, v, fun i ↦ List.mem_toFinset.mp (Finset.mem_filter.mp (hS_mem i)).1,
          hS_ker, fun i ↦ (Finset.mem_filter.mp (hS_mem i)).2, hv_in, hv_last⟩
      · push Not at hker
        obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := hker
        have hw₀_ker' : ∀ h ∈ L, h.1 ⬝ᵥ v = h.2 → h.1 ⬝ᵥ w₀ = 0 := fun h hh hv ↦
          hw₀_ker h (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh, hv⟩)
        obtain ⟨u, hu_ker, hu_last, hdir_or_block⟩ :=
          step_direction_of_nontrivial_ker L hcoord x₀ v hv_in hε hw₀_ne hw₀_ker'
        let blockers := L.toFinset.filter (fun h ↦ Blocks x₀ u h)
        by_cases hblk : blockers.Nonempty
        · obtain ⟨h_star, hh_star_mem, hh_star_min⟩ := Finset.exists_min_image blockers
            (fun h ↦ (h.2 - h.1 ⬝ᵥ v) / (h.1 ⬝ᵥ u)) hblk
          have hh_star_L : h_star ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hh_star_mem).1
          have hh_star_blk : Blocks x₀ u h_star := (Finset.mem_filter.mp hh_star_mem).2
          have hh_star_min' : ∀ h ∈ L, Blocks x₀ u h →
              (h_star.2 - h_star.1 ⬝ᵥ v) / (h_star.1 ⬝ᵥ u) ≤ (h.2 - h.1 ⬝ᵥ v) / (h.1 ⬝ᵥ u) :=
            fun h hhL hhB ↦ hh_star_min h (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hhL, hhB⟩)
          obtain ⟨ht_pos, hv'_in, hkeep, hstar_ne, hstar_eq⟩ :=
            step_inClosure_of_min L x₀ v u hv_in hu_ker hh_star_L hh_star_blk hh_star_min'
          let t_star := (h_star.2 - h_star.1 ⬝ᵥ v) / (h_star.1 ⬝ᵥ u)
          let v' := v + t_star • u
          have hv'_last : ε * x₀ (Fin.last d) ≤ ε * v' (Fin.last d) := by
            have h1 : ε * v' (Fin.last d) = ε * v (Fin.last d) + t_star * (ε * u (Fin.last d)) := by
              simp only [v', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [h1]
            exact le_trans hv_last (le_add_of_nonneg_right (mul_nonneg ht_pos.le hu_last))
          have hcard_lt : (act v).card < (act v').card := Finset.card_lt_card
            (Finset.ssubset_iff_of_subset
              (fun h hh ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,
                hkeep h (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1)
                  (Finset.mem_filter.mp hh).2⟩) |>.mpr
              ⟨h_star, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh_star_L, hstar_eq⟩,
                fun hmem ↦ hstar_ne (Finset.mem_filter.mp hmem).2⟩)
          have hcard_le : (act v').card ≤ L.toFinset.card := Finset.card_filter_le _ _
          exact ih v' hv'_in hv'_last (by omega)
        · have hno_blk : ∀ h ∈ L, ¬ Blocks x₀ u h := fun h hhL hhB ↦
            hblk ⟨h, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hhL, hhB⟩⟩
          have hpos_last : 0 < ε * u (Fin.last d) := by
            rcases hdir_or_block with h | ⟨h, hhL, hhB⟩
            · exact h
            · exact (hno_blk h hhL hhB).elim
          exact Or.inl (ray_of_no_blockers L x₀ v u hv_in hu_ker hno_blk hpos_last)
  exact hrec L.toFinset.card x₀ (self_mem_inClosure L x₀) le_rfl (Nat.sub_le _ _)

/-- **Pointed orthant-face vertex-or-ray lemma (upward).** Over any linearly ordered field `K`,
if `L` contains all `D = d + 1` coordinate hyperplanes and `x₀ : Fin (d + 1) → K`, then either the
open face of `x₀` is unbounded above in coordinate `Fin.last d`, or its closure contains a
`0`-dimensional vertex `v` cut out by `D` independent hyperplanes from `L` with
`x₀ (Fin.last d) ≤ v (Fin.last d)`. -/
theorem exists_unbounded_ge_or_vertex_ge {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x₀ : Fin (d + 1) → K) :
    (∀ B : K, ∃ y : Fin (d + 1) → K,
      (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ y (Fin.last d)) ∨
    ∃ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v : Fin (d + 1) → K),
      (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
        (∀ i, (S i).1 ⬝ᵥ v = (S i).2) ∧ InClosure L x₀ v ∧
        x₀ (Fin.last d) ≤ v (Fin.last d) := by
  simpa only [one_mul] using exists_unbounded_dir_or_vertex L hcoord x₀ (1 : K) one_ne_zero

/-- **Pointed orthant-face vertex-or-ray lemma (downward).** Symmetric form of
`exists_unbounded_ge_or_vertex_ge` in the negative `Fin.last d` direction. -/
theorem exists_unbounded_le_or_vertex_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x₀ : Fin (d + 1) → K) :
    (∀ B : K, ∃ y : Fin (d + 1) → K,
      (∀ h ∈ L, signOf h y = signOf h x₀) ∧ y (Fin.last d) ≤ B) ∨
    ∃ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v : Fin (d + 1) → K),
      (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
        (∀ i, (S i).1 ⬝ᵥ v = (S i).2) ∧ InClosure L x₀ v ∧
        v (Fin.last d) ≤ x₀ (Fin.last d) := by
  rcases exists_unbounded_dir_or_vertex L hcoord x₀ (-1 : K) (by norm_num) with
    hray | ⟨S, v, hSL, hSker, hSv, hv_cl, hv_last⟩
  · refine Or.inl fun B ↦ ?_
    obtain ⟨y, hy_sgn, hyB⟩ := hray (-B)
    exact ⟨y, hy_sgn, by linarith⟩
  · exact Or.inr ⟨S, v, hSL, hSker, hSv, hv_cl, by linarith⟩

end VertexOrRay

/-! ### 4. Concrete `[Nontrivial]` `ℚ` witnesses -/

section Witnesses

/-- Concrete `ℚ` witness for `mergeSortCost`: sorting `[3, 1, 4, 1, 5, 9, 2]` yields
`[1, 1, 2, 3, 4, 5, 9]` within the `O(n log n)` comparison bound. -/
theorem mergeSortCost_rat_witness :
    let xs : List ℚ := [3, 1, 4, 1, 5, 9, 2]
    let res := mergeSortCost (fun a b : ℚ ↦ decide (a ≤ b)) xs
    res.1 = [1, 1, 2, 3, 4, 5, 9] ∧
      res.2 ≤ 4 * (xs.length + 1) * (Nat.clog 2 (xs.length + 1) + 1) := by
  intro xs res
  have hperm : res.1.Perm xs := mergeSortCost_perm _ xs
  have hsort : res.1.Pairwise (· ≤ ·) :=
    mergeSortCost_sorted (fun a b : ℚ ↦ by simp) xs
  have htarget : ([1, 1, 2, 3, 4, 5, 9] : List ℚ).Pairwise (· ≤ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hperm_t : xs.Perm [1, 1, 2, 3, 4, 5, 9] := by
    have p1 : ([3, 1, 4, 1, 5, 9, 2] : List ℚ).Perm (1 :: [3, 4, 1, 5, 9, 2]) :=
      List.perm_middle (l₁ := [3])
    have p2 : ([3, 4, 1, 5, 9, 2] : List ℚ).Perm (1 :: [3, 4, 5, 9, 2]) :=
      List.perm_middle (l₁ := [3, 4])
    have p3 : ([3, 4, 5, 9, 2] : List ℚ).Perm (2 :: [3, 4, 5, 9]) :=
      List.perm_middle (l₁ := [3, 4, 5, 9])
    exact p1.trans ((p2.cons 1).trans ((p3.cons 1).cons 1))
  exact ⟨(hperm.trans hperm_t).eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) hsort htarget,
    mergeSortCost_ops_le _ xs⟩

/-- Concrete `ℚ` positive witness for `solveLinearSystem`: solving the non-diagonal `2 × 2` system
`[[2, 1], [1, 3]] *ᵥ x = ![5, 5]` yields `some ![2, 1]` with `M *ᵥ ![2, 1] = ![5, 5]`. -/
theorem solveLinearSystem_rat_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 3
    let b : Fin 2 → ℚ := ![5, 5]
    let x : Fin 2 → ℚ := ![2, 1]
    solveLinearSystem 2 M b = some x ∧ M *ᵥ x = b := by
  intro M b x
  have hsol : M *ᵥ x = b := by
    ext i; fin_cases i <;> simp [M, b, x, Matrix.mulVec, dotProduct] <;> norm_num
  have hinj : ∀ v : Fin 2 → ℚ, M *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have h0 : 2 * v 0 + v 1 = 0 := by
      simpa [M, Matrix.mulVec, dotProduct] using congrFun hv 0
    have h1 : v 0 + 3 * v 1 = 0 := by
      simpa [M, Matrix.mulVec, dotProduct] using congrFun hv 1
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    ext i; fin_cases i <;> simp [hv0, hv1]
  exact ⟨solveLinearSystem_eq_some_of_inj hsol hinj, hsol⟩

/-- Concrete `ℚ` negative witness for `solveLinearSystem`: a singular `2 × 2` matrix returns
`none`. -/
theorem solveLinearSystem_singular_rat_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 2
    let b : Fin 2 → ℚ := ![1, 2]
    solveLinearSystem 2 M b = none := by
  intro M b
  by_contra h
  rcases Option.ne_none_iff_exists'.mp h with ⟨x, hx⟩
  have hsol := solveLinearSystem_eq_some hx
  have h0 : x 0 + 2 * x 1 = 1 := by
    simpa [M, b, Matrix.mulVec, dotProduct] using congrFun hsol 0
  have h1 : x 0 + 2 * x 1 = 2 := by
    simpa [M, b, Matrix.mulVec, dotProduct] using congrFun hsol 1
  linarith

/-- Concrete `ℚ` witness for the unbounded-ray branch of `exists_unbounded_ge_or_vertex_ge` in
`Fin 2 → ℚ`. -/
theorem vertex_or_ray_ge_ray_rat_witness :
    let L : List ((Fin 2 → ℚ) × ℚ) := [(Pi.single 0 1, 0), (Pi.single 1 1, 0)]
    let x₀ : Fin 2 → ℚ := ![1, 1]
    (∀ B : ℚ, ∃ y : Fin 2 → ℚ,
      (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ y (Fin.last 1)) ∧
    ¬ (∃ (S : Fin 2 → (Fin 2 → ℚ) × ℚ) (v : Fin 2 → ℚ),
      (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
        (∀ i, (S i).1 ⬝ᵥ v = (S i).2) ∧ InClosure L x₀ v ∧
        x₀ (Fin.last 1) ≤ v (Fin.last 1)) := by
  intro L x₀
  refine ⟨fun B ↦ ⟨![1, max 1 B], fun h hh ↦ ?_, le_max_right 1 B⟩, ?_⟩
  · rcases List.mem_cons.mp hh with rfl | hh
    · simp [x₀]
    · obtain rfl := List.mem_singleton.mp hh
      have hpos : (0 : ℚ) < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
      simp [sign_pos hpos, x₀]
  · rintro ⟨S, v, hSL, hSker, hSv, -, hv_last⟩
    have hv1 : 1 ≤ v 1 := by simpa [x₀] using hv_last
    have hnot1 : ∀ i, S i ≠ (Pi.single 1 1, 0) := fun i hi ↦ by
      have heq := hSv i; rw [hi] at heq; simp at heq; linarith
    have hS0 : ∀ i, S i = (Pi.single 0 1, 0) := fun i ↦ by
      rcases List.mem_cons.mp (hSL i) with h | h
      · exact h
      · exact (hnot1 i (List.mem_singleton.mp h)).elim
    have hw : (∀ i : Fin 2, (S i).1 ⬝ᵥ ![0, 1] = 0) := fun i ↦ by
      rw [hS0 i]; simp
    have h0 := congrFun (hSker ![0, 1] hw) 1
    norm_num at h0

/-- Concrete `ℚ` witness for the vertex branch of `exists_unbounded_ge_or_vertex_ge` in
`Fin 2 → ℚ`. -/
theorem vertex_or_ray_ge_vertex_rat_witness :
    let L : List ((Fin 2 → ℚ) × ℚ) :=
      [(Pi.single 0 1, 0), (Pi.single 1 1, 0), (![1, 1], 3)]
    let x₀ : Fin 2 → ℚ := ![1, 1]
    ¬ (∀ B : ℚ, ∃ y : Fin 2 → ℚ,
      (∀ h ∈ L, signOf h y = signOf h x₀) ∧ B ≤ y (Fin.last 1)) ∧
    ∃ (S : Fin 2 → (Fin 2 → ℚ) × ℚ) (v : Fin 2 → ℚ),
      (∀ i, S i ∈ L) ∧ (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) ∧
        (∀ i, (S i).1 ⬝ᵥ v = (S i).2) ∧ InClosure L x₀ v ∧
        x₀ (Fin.last 1) ≤ v (Fin.last 1) := by
  intro L x₀
  refine ⟨fun hray ↦ ?_, ?_⟩
  · obtain ⟨y, hy_sgn, hyB⟩ := hray 4
    have h0 := hy_sgn (Pi.single 0 1, 0) (by simp [L])
    have h2 := hy_sgn (![1, 1], 3) (by simp [L])
    simp only [signOf_mk, x₀] at h0 h2
    have hy0 : 0 < y 0 := sign_eq_one_iff.mp (by simpa using h0)
    have hy2 : y 0 + y 1 - 3 < 0 := by
      have hs : SignType.sign ((![1, 1] : Fin 2 → ℚ) ⬝ᵥ ![1, 1] - 3) = -1 := by
        simp [dotProduct, Fin.sum_univ_two]; norm_num
      rw [hs] at h2
      exact sign_eq_neg_one_iff.mp (by simpa [dotProduct, Fin.sum_univ_two] using h2)
    have hy1 : (4 : ℚ) ≤ y 1 := by simpa using hyB
    linarith
  · refine ⟨fun i ↦ if i = 0 then (Pi.single 0 1, 0) else (![1, 1], 3), ![0, 3], ?_, ?_, ?_,
      ?_, by norm_num [x₀]⟩
    · intro i; fin_cases i <;> simp [L]
    · intro w hw
      have h0 : w 0 = 0 := by simpa using hw 0
      have h1 : w 0 + w 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hw 1
      have hw1 : w 1 = 0 := by linarith
      ext i; fin_cases i <;> simp [h0, hw1]
    · intro i; fin_cases i
      · simp
      · simp [dotProduct, Fin.sum_univ_two]
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
      · rcases List.mem_cons.mp hh with rfl | hh
        · have hs1 : signOf (Pi.single 1 (1 : ℚ), (0 : ℚ)) x₀ = 1 := by simp [x₀]
          rw [hs1]
          refine ⟨by simp, fun _ ↦ by norm_num, by simp⟩
        · obtain rfl := List.mem_singleton.mp hh
          refine ⟨fun _ ↦ by norm_num [dotProduct, Fin.sum_univ_two],
            fun hs ↦ by norm_num [x₀, dotProduct, Fin.sum_univ_two] at hs,
            fun _ ↦ by norm_num [dotProduct, Fin.sum_univ_two]⟩

end Witnesses

end HyperplaneArrangement
