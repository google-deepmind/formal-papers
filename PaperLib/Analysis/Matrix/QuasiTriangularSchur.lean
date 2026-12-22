/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.RealSchur

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real Quasi-Upper-Triangular Schur Decomposition and Block-Boundary Flags

This module develops the real quasi-upper-triangular Schur decomposition (every real square matrix
is orthogonally similar to a block upper-triangular matrix with `1 × 1` and negative-discriminant
`2 × 2` diagonal blocks), characteristic-polynomial factorization into irreducible real factors,
block-boundary invariant subspace flags, partial real Schur intertwining, and concrete `Fin 2` and
`Fin 3` sharpness witnesses.

## Main declarations

- `Matrix.SchurBlockPartition`, `Matrix.SchurBlockPartition.nil`,
  `Matrix.SchurBlockPartition.consOne`,
  `Matrix.SchurBlockPartition.consTwo`, `Matrix.SchurBlockPartition.cast`,
  `Matrix.SchurBlockPartition.replicateOne`, `Matrix.SchurBlockPartition.singleTwo`,
  `Matrix.SchurBlockPartition.append`, `Matrix.SchurBlockPartition.prefixSum`,
  `Matrix.SchurBlockPartition.take`, `Matrix.SchurBlockPartition.blockIndex`,
  `Matrix.SchurBlockPartition.blockSubmatrix`: size-`1`/size-`2` block partitions and indexing API.
- `Matrix.IsQuasiUpperTriangular`, `Matrix.isQuasiUpperTriangular_def`,
  `Matrix.isQuasiUpperTriangular_iff`, `Matrix.isQuasiUpperTriangular_replicateOne_iff`,
  `Matrix.isQuasiUpperTriangular_zero`, `Matrix.isQuasiUpperTriangular_one`,
  `Matrix.isQuasiUpperTriangular_singleTwo_iff`, `Matrix.isQuasiUpperTriangular_rotGen2`,
  `Matrix.IsQuasiUpperTriangular.eq_zero_of_lt_prefixSum`, `Matrix.IsQuasiUpperTriangular.take`,
  `Matrix.IsQuasiUpperTriangular.append`: quasi-upper-triangular predicate and closure API.
- `Matrix.transpose_submatrix_castLE_mul_self_of_mem_orthogonalGroup`,
  `Matrix.mul_submatrix_castLE_eq_of_isQuasiUpperTriangular`,
  `Matrix.transpose_mul_mul_submatrix_castLE_eq`,
  `Matrix.charpoly_submatrix_castLE_dvd_of_eq_mul_transpose`,
  `Matrix.irreducible_charpoly_fin_two_of_discr_neg`,
  `Matrix.IsQuasiUpperTriangular.irreducible_charpoly_blockSubmatrix`,
  `Matrix.IsQuasiUpperTriangular.charpoly_eq_prod_blockSubmatrix`: invariant flags, orthogonal
  compressions, divisibility, and irreducible characteristic-polynomial factorization.
- `Matrix.exists_mem_orthogonalGroup_isQuasiUpperTriangular`: real quasi-upper-triangular Schur
  decomposition for arbitrary `M : Matrix (Fin n) (Fin n) ℝ`.
- `Matrix.partial_real_schur_intertwining`, `Matrix.exists_partial_real_schur`: partial real
  Schur orthonormal intertwining and power covariance.
- `Matrix.exists_quasiUpperTriangular_rotGen2_one`,
  `Matrix.not_exists_mem_orthogonalGroup_isUpperTriangular_rotGen2_one`,
  `Matrix.not_isQuasiUpperTriangular_zero_singleTwo`,
  `Matrix.not_isQuasiUpperTriangular_single_replicateOne`,
  `Matrix.exists_quasiUpperTriangular_fin_three_witness`: `Fin 2` and `Fin 3` witnesses.

## References

* Zlatko Drmač, Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational
  Analysis of Nonlinear Dynamics*, arXiv:2312.15837 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Block Partition Specifications and Index-to-Block Map -/

section SchurBlockPartition

/-- A partition of `n` into contiguous diagonal blocks of size `1` or `2`. -/
@[ext]
structure SchurBlockPartition (n : ℕ) where
  /-- List of contiguous diagonal block sizes (`1` or `2`). -/ sizes : List ℕ
  /-- Every diagonal block has size `1` or `2`. -/ sizes_valid : ∀ s ∈ sizes, s = 1 ∨ s = 2
  /-- The diagonal block sizes sum to `n`. -/ sizes_sum : sizes.sum = n

namespace SchurBlockPartition

/-- Every block size in a `SchurBlockPartition` is strictly positive. -/
theorem sizes_pos {n : ℕ} (spec : SchurBlockPartition n) {s : ℕ} (hs : s ∈ spec.sizes) : 0 < s := by
  rcases spec.sizes_valid s hs with rfl | rfl <;> omega

/-- The empty block specification on `0` indices. -/
def nil : SchurBlockPartition 0 := ⟨[], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩

@[simp, grind =] theorem nil_sizes : (nil : SchurBlockPartition 0).sizes = [] := by rfl

/-- Prepends a `1 × 1` diagonal block to a block specification. -/
def consOne {d : ℕ} (spec : SchurBlockPartition d) : SchurBlockPartition (1 + d) :=
  ⟨1 :: spec.sizes, fun s hs ↦ (List.mem_cons.mp hs).elim Or.inl (spec.sizes_valid s),
    by simp [spec.sizes_sum]⟩

@[simp, grind =] theorem consOne_sizes {d : ℕ} (spec : SchurBlockPartition d) :
    spec.consOne.sizes = 1 :: spec.sizes := by rfl

/-- Prepends a `2 × 2` diagonal block to a block specification. -/
def consTwo {d : ℕ} (spec : SchurBlockPartition d) : SchurBlockPartition (2 + d) :=
  ⟨2 :: spec.sizes, fun s hs ↦ (List.mem_cons.mp hs).elim Or.inr (spec.sizes_valid s),
    by simp [spec.sizes_sum]⟩

@[simp, grind =] theorem consTwo_sizes {d : ℕ} (spec : SchurBlockPartition d) :
    spec.consTwo.sizes = 2 :: spec.sizes := by rfl

/-- Reindexes a block specification along a dimension equality `m = n`. -/
def cast {m n : ℕ} (h : m = n) (spec : SchurBlockPartition m) : SchurBlockPartition n :=
  ⟨spec.sizes, spec.sizes_valid, spec.sizes_sum.trans h⟩

@[simp, grind =] theorem cast_sizes {m n : ℕ} (h : m = n) (spec : SchurBlockPartition m) :
    (spec.cast h).sizes = spec.sizes := by rfl

/-- The all-`1` block specification `List.replicate n 1` for upper-triangular matrices. -/
def replicateOne (n : ℕ) : SchurBlockPartition n :=
  ⟨List.replicate n 1, fun _ hs ↦ Or.inl (List.eq_of_mem_replicate hs), by simp⟩

@[simp, grind =] theorem replicateOne_sizes (n : ℕ) :
    (replicateOne n).sizes = List.replicate n 1 := by rfl

/-- The single `2 × 2` block specification `[2]` on `Fin 2`. -/
def singleTwo : SchurBlockPartition 2 := ⟨[2], fun _ hs ↦ Or.inr (List.mem_singleton.mp hs), rfl⟩

@[simp, grind =] theorem singleTwo_sizes : singleTwo.sizes = [2] := by rfl

/-- Concatenates two block specifications into a specification of size `n = k + r`. -/
def append {k r n : ℕ} (spec₁ : SchurBlockPartition k) (spec₂ : SchurBlockPartition r)
    (h : k + r = n) : SchurBlockPartition n :=
  ⟨spec₁.sizes ++ spec₂.sizes,
    fun s hs ↦ (List.mem_append.mp hs).elim (spec₁.sizes_valid s) (spec₂.sizes_valid s),
    by simp [spec₁.sizes_sum, spec₂.sizes_sum, h]⟩

@[simp, grind =] theorem append_sizes {k r n : ℕ} (spec₁ : SchurBlockPartition k)
    (spec₂ : SchurBlockPartition r) (h : k + r = n) :
    (spec₁.append spec₂ h).sizes = spec₁.sizes ++ spec₂.sizes := by rfl

/-- Cumulative index boundary `(spec.sizes.take k).sum` after the first `k` blocks. -/
def prefixSum {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ) : ℕ := (spec.sizes.take k).sum

/-- Definitional expansion of `SchurBlockPartition.prefixSum`. -/
theorem prefixSum_def {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ) :
    spec.prefixSum k = (spec.sizes.take k).sum := by rfl

@[simp, grind =] theorem prefixSum_zero {n : ℕ} (spec : SchurBlockPartition n) :
    spec.prefixSum 0 = 0 := by simp [prefixSum_def]

private lemma list_sum_take_succ : ∀ (L : List ℕ) (k : ℕ) (_ : k < L.length),
    (L.take (k + 1)).sum = (L.take k).sum + L[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    have ih := list_sum_take_succ xs k (Nat.succ_lt_succ_iff.mp hk)
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; omega

private lemma list_sum_take_mono : ∀ (L : List ℕ) {a b : ℕ}, a ≤ b → (L.take a).sum ≤ (L.take b).sum
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, hab => absurd hab (Nat.not_succ_le_zero _)
  | x :: xs, a + 1, b + 1, hab => by
    simpa using Nat.add_le_add_left (list_sum_take_mono xs (Nat.succ_le_succ_iff.mp hab)) x

/-- Advancing by one block adds `spec.sizes[k]` to `prefixSum`. -/
theorem prefixSum_succ {n : ℕ} (spec : SchurBlockPartition n) {k : ℕ} (hk : k < spec.sizes.length) :
    spec.prefixSum (k + 1) = spec.prefixSum k + spec.sizes[k] := list_sum_take_succ spec.sizes k hk

/-- Beyond `spec.sizes.length`, `prefixSum` stabilizes at `n`. -/
theorem prefixSum_of_length_le {n : ℕ} (spec : SchurBlockPartition n) {k : ℕ}
    (hk : spec.sizes.length ≤ k) : spec.prefixSum k = n := by
  rw [prefixSum_def, List.take_of_length_le hk, spec.sizes_sum]

@[simp, grind =] theorem prefixSum_length {n : ℕ} (spec : SchurBlockPartition n) :
    spec.prefixSum spec.sizes.length = n := spec.prefixSum_of_length_le le_rfl

/-- Every cumulative boundary `spec.prefixSum k` is at most `n`. -/
theorem prefixSum_le {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ) : spec.prefixSum k ≤ n := by
  rcases le_total k spec.sizes.length with hk | hk
  · exact (list_sum_take_mono spec.sizes hk).trans_eq (by rw [List.take_length, spec.sizes_sum])
  · exact (spec.prefixSum_of_length_le hk).le

/-- The end index `spec.prefixSum b + spec.sizes[b]` of block `b` is at most `n`. -/
theorem prefixSum_add_getElem_le {n : ℕ} (spec : SchurBlockPartition n) {b : ℕ}
    (hb : b < spec.sizes.length) : spec.prefixSum b + spec.sizes[b] ≤ n := by
  rw [← spec.prefixSum_succ hb]; exact spec.prefixSum_le (b + 1)

/-- Cumulative block boundaries are monotone in `k`. -/
theorem prefixSum_mono {n : ℕ} (spec : SchurBlockPartition n) : Monotone spec.prefixSum :=
  fun _ _ hab ↦ list_sum_take_mono spec.sizes hab

/-- Cumulative block boundaries are strictly monotone on `0 ≤ k ≤ spec.sizes.length`. -/
theorem prefixSum_strictMono {n : ℕ} (spec : SchurBlockPartition n) {a b : ℕ}
    (hab : a < b) (hb : b ≤ spec.sizes.length) : spec.prefixSum a < spec.prefixSum b := by
  have ha : a < spec.sizes.length := lt_of_lt_of_le hab hb
  calc spec.prefixSum a < spec.prefixSum a + spec.sizes[a] :=
        Nat.lt_add_of_pos_right (spec.sizes_pos (List.getElem_mem ha))
    _ = spec.prefixSum (a + 1) := (spec.prefixSum_succ ha).symm
    _ ≤ spec.prefixSum b := spec.prefixSum_mono hab

@[simp, grind =] theorem prefixSum_cast {m n : ℕ} (h : m = n)
    (spec : SchurBlockPartition m) (k : ℕ) :
    (spec.cast h).prefixSum k = spec.prefixSum k := by rfl

/-- Prefix sums of `spec₁.append spec₂ h` in the left prefix (`b ≤ spec₁.sizes.length`). -/
theorem prefixSum_append_left {k r n : ℕ} (spec₁ : SchurBlockPartition k)
    (spec₂ : SchurBlockPartition r)
    (h : k + r = n) {b : ℕ} (hb : b ≤ spec₁.sizes.length) :
    (spec₁.append spec₂ h).prefixSum b = spec₁.prefixSum b := by
  simp [prefixSum_def, List.take_append_of_le_length hb]

/-- Prefix sums of `spec₁.append spec₂ h` in the right suffix (`spec₁.sizes.length + b`). -/
theorem prefixSum_append_right {k r n : ℕ} (spec₁ : SchurBlockPartition k)
    (spec₂ : SchurBlockPartition r)
    (h : k + r = n) (b : ℕ) :
    (spec₁.append spec₂ h).prefixSum (spec₁.sizes.length + b) = k + spec₂.prefixSum b := by
  rw [prefixSum_def, append_sizes, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
  simp [spec₁.sizes_sum, prefixSum_def]

/-- Prefix truncation of a block specification to its first `k` blocks. -/
def take {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ) : SchurBlockPartition (spec.prefixSum k) :=
  ⟨spec.sizes.take k, fun _ hs ↦ spec.sizes_valid _ (List.mem_of_mem_take hs), rfl⟩

@[simp, grind =] theorem take_sizes {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ) :
    (spec.take k).sizes = spec.sizes.take k := by rfl

/-- Prefix sums of `spec.take k` agree with those of `spec` for `b ≤ k`. -/
theorem take_prefixSum {n : ℕ} (spec : SchurBlockPartition n) {k b : ℕ} (hb : b ≤ k) :
    (spec.take k).prefixSum b = spec.prefixSum b := by
  rw [prefixSum_def, take_sizes, List.take_take, Nat.min_eq_left hb, prefixSum_def]

private def listBlockIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: rest, x => if x < s then 0 else listBlockIndex rest (x - s) + 1

private lemma listBlockIndex_spec : ∀ (L : List ℕ) (x : ℕ),
    (x < L.sum → listBlockIndex L x < L.length) ∧ (L.take (listBlockIndex L x)).sum ≤ x ∧
      (x < L.sum → x < (L.take (listBlockIndex L x + 1)).sum)
  | [], _ => ⟨fun hx ↦ by simp at hx, Nat.zero_le _, fun hx ↦ by simp at hx⟩
  | s :: rest, x => by
    dsimp [listBlockIndex]; split_ifs with hxs
    · exact ⟨fun _ ↦ Nat.zero_lt_succ _, by simp, fun _ ↦ by simpa using hxs⟩
    · have ih := listBlockIndex_spec rest (x - s)
      have hr : x < (s :: rest).sum → x - s < rest.sum := fun hx ↦ by
        simp only [List.sum_cons] at hx; omega
      refine ⟨fun hx ↦ Nat.succ_lt_succ (ih.1 (hr hx)), ?_, fun hx ↦ ?_⟩
      · have := ih.2.1; simp only [List.take_succ_cons, List.sum_cons]; omega
      · have := ih.2.2 (hr hx); change x < s + (rest.take (listBlockIndex rest (x - s) + 1)).sum
        omega

private lemma listBlockIndex_mono : ∀ (L : List ℕ) {x y : ℕ}, x ≤ y →
    listBlockIndex L x ≤ listBlockIndex L y
  | [], _, _, _ => le_rfl
  | s :: rest, x, y, hxy => by
    dsimp [listBlockIndex]; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.succ_le_succ (listBlockIndex_mono rest (Nat.sub_le_sub_right hxy s))

private lemma listBlockIndex_replicate_one (n x : ℕ) (hx : x < n) :
    listBlockIndex (List.replicate n 1) x = x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ]; cases x with
    | zero => simp [listBlockIndex] | succ x => simp [listBlockIndex, ih x (by omega)]

private lemma listBlockIndex_append_left : ∀ (L₁ L₂ : List ℕ) (x : ℕ), x < L₁.sum →
    listBlockIndex (L₁ ++ L₂) x = listBlockIndex L₁ x
  | [], _, _, hx => by simp at hx
  | s :: rest, L₂, x, hx => by
    rw [List.cons_append]; dsimp [listBlockIndex]; split_ifs
    · rfl
    · exact congrArg (· + 1) (listBlockIndex_append_left rest L₂ (x - s)
        (by simp only [List.sum_cons] at hx; omega))

private lemma listBlockIndex_append_right : ∀ (L₁ L₂ : List ℕ) (x : ℕ), L₁.sum ≤ x →
    listBlockIndex (L₁ ++ L₂) x = L₁.length + listBlockIndex L₂ (x - L₁.sum)
  | [], _, _, _ => by simp
  | s :: rest, L₂, x, hx => by
    rw [List.cons_append]; dsimp [listBlockIndex]
    have hsx : ¬ x < s := by simp only [List.sum_cons] at hx; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsx), listBlockIndex_append_right rest L₂
      (x - s) (by simp only [List.sum_cons] at hx; omega)]
    change rest.length + listBlockIndex L₂ (x - s - rest.sum) + 1 =
      rest.length + 1 + listBlockIndex L₂ (x - (s + rest.sum))
    rw [Nat.sub_sub]; omega

/-- Assigns each index `i : Fin n` to the unique block `b < spec.sizes.length` containing `i`. -/
def blockIndex {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) : ℕ :=
  listBlockIndex spec.sizes i.val

/-- The block index of any `i : Fin n` is strictly less than `spec.sizes.length`. -/
theorem blockIndex_lt_length {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) :
    spec.blockIndex i < spec.sizes.length :=
  (listBlockIndex_spec spec.sizes i.val).1 (spec.sizes_sum.symm ▸ i.isLt)

/-- Lower boundary inequality `spec.prefixSum (spec.blockIndex i) ≤ i.1`. -/
theorem prefixSum_blockIndex_le {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) :
    spec.prefixSum (spec.blockIndex i) ≤ i.val := (listBlockIndex_spec spec.sizes i.val).2.1

/-- Upper boundary inequality `i.1 < spec.prefixSum (spec.blockIndex i + 1)`. -/
theorem lt_prefixSum_blockIndex_succ {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) :
    i.val < spec.prefixSum (spec.blockIndex i + 1) :=
  (listBlockIndex_spec spec.sizes i.val).2.2 (spec.sizes_sum.symm ▸ i.isLt)

/-- `spec.blockIndex i = b` iff `i.1` lies in `[spec.prefixSum b, spec.prefixSum (b + 1))`. -/
theorem blockIndex_eq_iff {n : ℕ} (spec : SchurBlockPartition n) {i : Fin n} {b : ℕ}
    (_hb : b < spec.sizes.length) :
    spec.blockIndex i = b ↔ spec.prefixSum b ≤ i.val ∧ i.val < spec.prefixSum (b + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨spec.prefixSum_blockIndex_le i, spec.lt_prefixSum_blockIndex_succ i⟩,
    fun ⟨hlo, hhi⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (lt_of_lt_of_le (spec.lt_prefixSum_blockIndex_succ i)
      (spec.prefixSum_mono hlt)) (not_lt_of_ge hlo)
  · exact absurd (lt_of_lt_of_le hhi (spec.prefixSum_mono hgt))
      (not_lt_of_ge (spec.prefixSum_blockIndex_le i))

/-- `SchurBlockPartition.blockIndex` is monotone in `i : Fin n`. -/
theorem blockIndex_mono {n : ℕ} (spec : SchurBlockPartition n) : Monotone spec.blockIndex :=
  fun _ _ hij ↦ listBlockIndex_mono spec.sizes hij

/-- `spec.blockIndex i < k` iff `i.1 < spec.prefixSum k`. -/
theorem blockIndex_lt_iff_prefixSum {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) (k : ℕ) :
    spec.blockIndex i < k ↔ i.val < spec.prefixSum k := by
  refine ⟨fun hik ↦ lt_of_lt_of_le (spec.lt_prefixSum_blockIndex_succ i) (spec.prefixSum_mono hik),
    fun hik ↦ ?_⟩
  by_contra hge
  exact absurd (le_trans (spec.prefixSum_mono (Nat.le_of_not_lt hge))
    (spec.prefixSum_blockIndex_le i)) (not_le_of_gt hik)

/-- `k ≤ spec.blockIndex i` iff `spec.prefixSum k ≤ i.1`. -/
theorem le_blockIndex_iff_prefixSum {n : ℕ} (spec : SchurBlockPartition n) (i : Fin n) (k : ℕ) :
    k ≤ spec.blockIndex i ↔ spec.prefixSum k ≤ i.val := by
  rw [← not_lt, spec.blockIndex_lt_iff_prefixSum, not_lt]

@[simp, grind =] theorem blockIndex_replicateOne {n : ℕ} (i : Fin n) :
    (replicateOne n).blockIndex i = i.val := listBlockIndex_replicate_one n i.val i.isLt

@[simp, grind =] theorem blockIndex_singleTwo (i : Fin 2) : singleTwo.blockIndex i = 0 := by
  fin_cases i <;> rfl

@[simp, grind =] theorem blockIndex_cast {m n : ℕ} (h : m = n) (spec : SchurBlockPartition m)
    (i : Fin n) : (spec.cast h).blockIndex i = spec.blockIndex (i.cast h.symm) := by rfl

@[simp, grind =] theorem blockIndex_take {n : ℕ} (spec : SchurBlockPartition n) (k : ℕ)
    (i : Fin (spec.prefixSum k)) :
    (spec.take k).blockIndex i = spec.blockIndex (Fin.castLE (spec.prefixSum_le k) i) := by
  by_cases hk : k ≤ spec.sizes.length
  · change listBlockIndex (spec.sizes.take k) i.val = listBlockIndex spec.sizes i.val
    conv_rhs => rw [← List.take_append_drop k spec.sizes]
    exact (listBlockIndex_append_left (spec.sizes.take k) (spec.sizes.drop k) i.val i.isLt).symm
  · change listBlockIndex (spec.sizes.take k) i.val = listBlockIndex spec.sizes i.val
    rw [List.take_of_length_le (by omega)]

/-- Block index of a left-summand index in `spec₁.append spec₂ h`. -/
theorem blockIndex_append_left {k r n : ℕ} (spec₁ : SchurBlockPartition k)
    (spec₂ : SchurBlockPartition r)
    (h : k + r = n) (i : Fin k) :
    (spec₁.append spec₂ h).blockIndex ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ =
        spec₁.blockIndex i :=
  listBlockIndex_append_left spec₁.sizes spec₂.sizes i.val (spec₁.sizes_sum.symm ▸ i.isLt)

/-- Block index of a right-summand index in `spec₁.append spec₂ h`. -/
theorem blockIndex_append_right {k r n : ℕ} (spec₁ : SchurBlockPartition k)
    (spec₂ : SchurBlockPartition r)
    (h : k + r = n) (j : Fin r) :
    (spec₁.append spec₂ h).blockIndex ⟨k + j.val, by omega⟩ =
      spec₁.sizes.length + spec₂.blockIndex j := by
  change listBlockIndex (spec₁.sizes ++ spec₂.sizes) (k + j.val) =
    spec₁.sizes.length + listBlockIndex spec₂.sizes j.val
  rw [listBlockIndex_append_right spec₁.sizes spec₂.sizes (k + j.val)
    (spec₁.sizes_sum.symm ▸ Nat.le_add_right k j.val), spec₁.sizes_sum, Nat.add_sub_cancel_left]

/-- Principal diagonal block submatrix of `T` corresponding to block `b`. -/
def blockSubmatrix {n : ℕ} (spec : SchurBlockPartition n) (T : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin spec.sizes.length) : Matrix (Fin spec.sizes[b.val]) (Fin spec.sizes[b.val]) ℝ :=
  T.submatrix
    (fun j : Fin spec.sizes[b.val] ↦ ⟨spec.prefixSum b.val + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (spec.prefixSum_add_getElem_le b.isLt)⟩)
    (fun j : Fin spec.sizes[b.val] ↦ ⟨spec.prefixSum b.val + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (spec.prefixSum_add_getElem_le b.isLt)⟩)

@[simp, grind =] theorem blockSubmatrix_apply {n : ℕ} (spec : SchurBlockPartition n)
    (T : Matrix (Fin n) (Fin n) ℝ) (b : Fin spec.sizes.length) (i j : Fin spec.sizes[b.val]) :
    spec.blockSubmatrix T b i j =
      T ⟨spec.prefixSum b.val + i.val,
          lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (spec.prefixSum_add_getElem_le b.isLt)⟩
        ⟨spec.prefixSum b.val + j.val,
          lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
              (spec.prefixSum_add_getElem_le b.isLt)⟩ := by
  rfl

end SchurBlockPartition

end SchurBlockPartition

/-! ### 2. Real Quasi-Upper-Triangular Predicate and Closure API -/

section IsQuasiUpperTriangular

/-- A real `n × n` matrix `T` is *quasi-upper-triangular* for `spec : SchurBlockPartition n`
when `T`
is block upper triangular for `spec.blockIndex` and every `2 × 2` diagonal block has strictly
negative discriminant `(T p₀ p₀ - T p₁ p₁) ^ 2 + 4 * T p₀ p₁ * T p₁ p₀ < 0`. -/
def IsQuasiUpperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (spec : SchurBlockPartition n) : Prop :=
  T.BlockTriangular spec.blockIndex ∧
    ∀ (b : ℕ) (hb : b < spec.sizes.length) (hs : spec.sizes[b] = 2),
      have hp : spec.prefixSum b + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le hb
      let p₀ : Fin n := ⟨spec.prefixSum b, by omega⟩
      let p₁ : Fin n := ⟨spec.prefixSum b + 1, by omega⟩
      (T p₀ p₀ - T p₁ p₁) ^ 2 + 4 * T p₀ p₁ * T p₁ p₀ < 0

/-- Definitional expansion of `Matrix.IsQuasiUpperTriangular`. -/
theorem isQuasiUpperTriangular_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (spec : SchurBlockPartition n) :
    T.IsQuasiUpperTriangular spec = (T.BlockTriangular spec.blockIndex ∧
      ∀ (b : ℕ) (hb : b < spec.sizes.length) (hs : spec.sizes[b] = 2),
        have hp : spec.prefixSum b + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le hb
        let p₀ : Fin n := ⟨spec.prefixSum b, by omega⟩
        let p₁ : Fin n := ⟨spec.prefixSum b + 1, by omega⟩
        (T p₀ p₀ - T p₁ p₁) ^ 2 + 4 * T p₀ p₁ * T p₁ p₀ < 0) := by rfl

/-- Characterization of `Matrix.IsQuasiUpperTriangular`. -/
theorem isQuasiUpperTriangular_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} :
    T.IsQuasiUpperTriangular spec ↔ T.BlockTriangular spec.blockIndex ∧
      ∀ (b : ℕ) (hb : b < spec.sizes.length) (hs : spec.sizes[b] = 2),
        have hp : spec.prefixSum b + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le hb
        let p₀ : Fin n := ⟨spec.prefixSum b, by omega⟩
        let p₁ : Fin n := ⟨spec.prefixSum b + 1, by omega⟩
        (T p₀ p₀ - T p₁ p₁) ^ 2 + 4 * T p₀ p₁ * T p₁ p₀ < 0 := Iff.rfl

/-- A quasi-upper-triangular matrix is block upper triangular for `spec.blockIndex`. -/
theorem IsQuasiUpperTriangular.blockTriangular {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} (hT : T.IsQuasiUpperTriangular spec) :
    T.BlockTriangular spec.blockIndex := hT.1

/-- Every `2 × 2` diagonal block of a quasi-upper-triangular matrix has negative discriminant. -/
theorem IsQuasiUpperTriangular.block_discr_neg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} (hT : T.IsQuasiUpperTriangular spec) {b : ℕ}
    (hb : b < spec.sizes.length) (hs : spec.sizes[b] = 2) {p₀ p₁ : Fin n}
    (hp₀ : p₀.val = spec.prefixSum b) (hp₁ : p₁.val = spec.prefixSum b + 1) :
    (T p₀ p₀ - T p₁ p₁) ^ 2 + 4 * T p₀ p₁ * T p₁ p₀ < 0 := by
  have hp : spec.prefixSum b + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le hb
  rw [show p₀ = ⟨spec.prefixSum b, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num)) hp⟩
      from Fin.ext hp₀,
    show p₁ = ⟨spec.prefixSum b + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num) _) hp⟩
      from Fin.ext hp₁]
  exact hT.2 b hb hs

/-- Every entry strictly below a block boundary `p = spec.prefixSum k` vanishes. -/
theorem IsQuasiUpperTriangular.eq_zero_of_lt_prefixSum {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} (hT : T.IsQuasiUpperTriangular spec) {k : ℕ} {i j : Fin n}
    (hj : j.val < spec.prefixSum k) (hi : spec.prefixSum k ≤ i.val) : T i j = 0 :=
  hT.blockTriangular (lt_of_lt_of_le ((spec.blockIndex_lt_iff_prefixSum j k).mpr hj)
    ((spec.le_blockIndex_iff_prefixSum i k).mpr hi))

/-- `T` is quasi-upper-triangular for `replicateOne n` iff `T` is upper triangular. -/
@[simp, grind =]
theorem isQuasiUpperTriangular_replicateOne_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T.IsQuasiUpperTriangular (SchurBlockPartition.replicateOne n) ↔ T.IsUpperTriangular := by
  rw [isQuasiUpperTriangular_iff]
  refine ⟨fun ⟨hbt, _⟩ i j hij ↦ hbt ?_, fun htri ↦ ⟨fun i j hij ↦ htri ?_, fun b hb hs ↦ ?_⟩⟩
  · rw [SchurBlockPartition.blockIndex_replicateOne, SchurBlockPartition.blockIndex_replicateOne]
    exact hij
  · rw [SchurBlockPartition.blockIndex_replicateOne,
      SchurBlockPartition.blockIndex_replicateOne] at hij
    exact hij
  · simp only [SchurBlockPartition.replicateOne_sizes, List.getElem_replicate] at hs; omega

/-- The zero matrix is quasi-upper-triangular for `SchurBlockPartition.replicateOne n`. -/
theorem isQuasiUpperTriangular_zero (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ).IsQuasiUpperTriangular (SchurBlockPartition.replicateOne n) := by
  rw [isQuasiUpperTriangular_replicateOne_iff]; exact BlockTriangular.zero

/-- The identity matrix is quasi-upper-triangular for `SchurBlockPartition.replicateOne n`. -/
theorem isQuasiUpperTriangular_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).IsQuasiUpperTriangular (SchurBlockPartition.replicateOne n) := by
  rw [isQuasiUpperTriangular_replicateOne_iff]; exact blockTriangular_one

/-- A `2 × 2` real matrix is quasi-upper-triangular for `singleTwo` iff its discriminant `< 0`. -/
@[simp, grind =]
theorem isQuasiUpperTriangular_singleTwo_iff (B : Matrix (Fin 2) (Fin 2) ℝ) :
    B.IsQuasiUpperTriangular SchurBlockPartition.singleTwo ↔
      (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 < 0 := by
  rw [isQuasiUpperTriangular_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ h2 0 (by simp) (by simp), fun hdiscr ↦ ⟨fun i j hij ↦ ?_, ?_⟩⟩
  · simp at hij
  · intro b hb _; have hb0 : b = 0 := by simp at hb; omega
    subst hb0; exact hdiscr

/-- For any nonzero `t ≠ 0`, `Matrix.rotGen2 t` is quasi-upper-triangular for `singleTwo`. -/
theorem isQuasiUpperTriangular_rotGen2 {t : ℝ} (ht : t ≠ 0) :
    (rotGen2 t).IsQuasiUpperTriangular SchurBlockPartition.singleTwo := by
  rw [isQuasiUpperTriangular_singleTwo_iff]
  simp only [rotGen2_zero_zero, rotGen2_one_one, rotGen2_zero_one, rotGen2_one_zero, sub_zero]
  nlinarith [sq_pos_of_ne_zero ht]

/-- Reindexing along `finCongr h` preserves `IsQuasiUpperTriangular`. -/
theorem IsQuasiUpperTriangular.cast {m n : ℕ} (h : m = n) {T : Matrix (Fin m) (Fin m) ℝ}
    {spec : SchurBlockPartition m} (hT : T.IsQuasiUpperTriangular spec) :
    (reindex (finCongr h) (finCongr h) T).IsQuasiUpperTriangular (spec.cast h) := by
  refine ⟨fun i j hij ↦ hT.blockTriangular (by simpa using hij), fun b hb hs ↦ ?_⟩
  simp only [SchurBlockPartition.cast_sizes] at hb hs
  have hp : spec.prefixSum b + 2 ≤ m := hs ▸ spec.prefixSum_add_getElem_le hb
  simpa [reindex_apply, submatrix_apply] using hT.block_discr_neg hb hs
    (p₀ := ⟨spec.prefixSum b, by omega⟩) (p₁ := ⟨spec.prefixSum b + 1, by omega⟩) rfl rfl

/-- Leading `spec.prefixSum k × spec.prefixSum k` principal submatrix is quasi-upper-triangular. -/
theorem IsQuasiUpperTriangular.take {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} (hT : T.IsQuasiUpperTriangular spec) (k : ℕ) :
    (T.submatrix (Fin.castLE (spec.prefixSum_le k))
      (Fin.castLE (spec.prefixSum_le k))).IsQuasiUpperTriangular (spec.take k) := by
  refine ⟨fun i j hij ↦ hT.blockTriangular (by simpa using hij), fun b hb hs ↦ ?_⟩
  have hb' : b < spec.sizes.length ∧ b < k := by
    simp only [SchurBlockPartition.take_sizes, List.length_take] at hb; omega
  have hs' : spec.sizes[b] = 2 := by
    simpa only [SchurBlockPartition.take_sizes, List.getElem_take] using hs
  have hp : (spec.take k).prefixSum b + 2 ≤ spec.prefixSum k :=
    hs ▸ (spec.take k).prefixSum_add_getElem_le hb
  have hpref : (spec.take k).prefixSum b = spec.prefixSum b := spec.take_prefixSum hb'.2.le
  simpa only [submatrix_apply] using hT.block_discr_neg hb'.1 hs'
    (p₀ := Fin.castLE (spec.prefixSum_le k) ⟨(spec.take k).prefixSum b, by omega⟩)
    (p₁ := Fin.castLE (spec.prefixSum_le k) ⟨(spec.take k).prefixSum b + 1, by omega⟩)
    hpref (by simp [hpref])

/-- Block upper-triangular assembly for `spec₁.append spec₂ h`. -/
theorem IsQuasiUpperTriangular.append {k r n : ℕ} (h : k + r = n)
    {A : Matrix (Fin n) (Fin n) ℝ} {spec₁ : SchurBlockPartition k} {spec₂ : SchurBlockPartition r}
    (h21 : ∀ (i : Fin r) (j : Fin k), A ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0)
    (h11 : (A.submatrix (fun i : Fin k ↦ ⟨i.val, by omega⟩)
      (fun j : Fin k ↦ ⟨j.val, by omega⟩)).IsQuasiUpperTriangular spec₁)
    (h22 : (A.submatrix (fun i : Fin r ↦ ⟨k + i.val, by omega⟩)
      (fun j : Fin r ↦ ⟨k + j.val, by omega⟩)).IsQuasiUpperTriangular spec₂) :
    A.IsQuasiUpperTriangular (spec₁.append spec₂ h) := by
  have h_right (x : Fin n) (hx : k ≤ x.val) : (spec₁.append spec₂ h).blockIndex x =
      spec₁.sizes.length + spec₂.blockIndex ⟨x.val - k, by omega⟩ := by
    convert spec₁.blockIndex_append_right spec₂ h ⟨x.val - k, by omega⟩ using 2; ext; simp; omega
  refine ⟨fun i j hij ↦ ?_, fun b hb hs ↦ ?_⟩
  · by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [spec₁.blockIndex_append_left spec₂ h ⟨i.val, hi⟩,
        spec₁.blockIndex_append_left spec₂ h ⟨j.val, hj⟩] at hij; exact h11.blockTriangular hij
    · rw [spec₁.blockIndex_append_left spec₂ h ⟨i.val, hi⟩, h_right j (Nat.le_of_not_lt hj)] at hij
      have := spec₁.blockIndex_lt_length ⟨i.val, hi⟩; omega
    · convert h21 ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ using 2; ext; simp; omega
    · rw [h_right i (Nat.le_of_not_lt hi), h_right j (Nat.le_of_not_lt hj)] at hij
      simpa [submatrix_apply, Nat.add_sub_of_le (Nat.le_of_not_lt hi),
        Nat.add_sub_of_le (Nat.le_of_not_lt hj)] using
        h22.blockTriangular (Nat.add_lt_add_iff_left.mp hij)
  · by_cases hb1 : b < spec₁.sizes.length
    · have hpref := spec₁.prefixSum_append_left spec₂ h hb1.le
      have hs1 : spec₁.sizes[b] = 2 := by
        simpa [SchurBlockPartition.append_sizes, List.getElem_append_left hb1] using hs
      have hp : spec₁.prefixSum b + 2 ≤ k := hs1 ▸ spec₁.prefixSum_add_getElem_le hb1
      simpa [hpref] using h11.block_discr_neg hb1 hs1 (p₀ := ⟨spec₁.prefixSum b, by omega⟩)
        (p₁ := ⟨spec₁.prefixSum b + 1, by omega⟩) rfl rfl
    · obtain ⟨b₂, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hb1)
      have hb2 : b₂ < spec₂.sizes.length := by
        simp only [SchurBlockPartition.append_sizes, List.length_append] at hb; omega
      have hpref := spec₁.prefixSum_append_right spec₂ h b₂
      have hs2 : spec₂.sizes[b₂] = 2 := by
        simpa [SchurBlockPartition.append_sizes, List.getElem_append_right (Nat.le_of_not_gt hb1)]
          using hs
      have hp : spec₂.prefixSum b₂ + 2 ≤ r := hs2 ▸ spec₂.prefixSum_add_getElem_le hb2
      simpa [hpref, add_assoc] using h22.block_discr_neg hb2 hs2
        (p₀ := ⟨spec₂.prefixSum b₂, by omega⟩) (p₁ := ⟨spec₂.prefixSum b₂ + 1, by omega⟩) rfl rfl

/-- Prepending a `1 × 1` block preserves quasi-upper-triangularity. -/
theorem IsQuasiUpperTriangular.consOne {d : ℕ} {A : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ}
    {spec : SchurBlockPartition d} (h21 : ∀ i : Fin d, A ⟨1 + i.val, by omega⟩ 0 = 0)
    (h22 : (A.submatrix (fun i : Fin d ↦ ⟨1 + i.val, by omega⟩)
      (fun j : Fin d ↦ ⟨1 + j.val, by omega⟩)).IsQuasiUpperTriangular spec) :
    A.IsQuasiUpperTriangular spec.consOne := by
  rw [show spec.consOne = (SchurBlockPartition.replicateOne 1).append spec rfl from by
    ext : 1; simp]
  refine IsQuasiUpperTriangular.append rfl (fun i j ↦ Fin.eq_zero j ▸ h21 i) ?_ h22
  rw [isQuasiUpperTriangular_replicateOne_iff]; exact fun _ _ hij ↦ absurd hij (by omega)

/-- Prepending a `2 × 2` negative-discriminant block preserves quasi-upper-triangularity. -/
theorem IsQuasiUpperTriangular.consTwo {d : ℕ} {A : Matrix (Fin (2 + d)) (Fin (2 + d)) ℝ}
    {spec : SchurBlockPartition d}
    (h21 : ∀ (i : Fin d) (j : Fin 2), A ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0)
    (hdiscr : (A ⟨0, by omega⟩ ⟨0, by omega⟩ - A ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 +
      4 * A ⟨0, by omega⟩ ⟨1, by omega⟩ * A ⟨1, by omega⟩ ⟨0, by omega⟩ < 0)
    (h22 : (A.submatrix (fun i : Fin d ↦ ⟨2 + i.val, by omega⟩)
      (fun j : Fin d ↦ ⟨2 + j.val, by omega⟩)).IsQuasiUpperTriangular spec) :
    A.IsQuasiUpperTriangular spec.consTwo := by
  rw [show spec.consTwo = SchurBlockPartition.singleTwo.append spec rfl from by ext : 1; simp]
  exact IsQuasiUpperTriangular.append rfl h21
    ((isQuasiUpperTriangular_singleTwo_iff _).mpr hdiscr) h22

end IsQuasiUpperTriangular

/-! ### 3. Block-Boundary Invariant Flags and Characteristic Polynomial Factorization -/

section FlagsAndCharpoly

/-- Leading `p`-column slice of an orthogonal matrix has orthonormal columns (`Q_pᵀ * Q_p = 1`). -/
theorem transpose_submatrix_castLE_mul_self_of_mem_orthogonalGroup {n p : ℕ} (hpn : p ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) :
    (Q.submatrix id (Fin.castLE hpn))ᵀ * Q.submatrix id (Fin.castLE hpn) = 1 := by
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  ext i j; simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  change (Qᵀ * Q) (Fin.castLE hpn i) (Fin.castLE hpn j) = (1 : Matrix (Fin p) (Fin p) ℝ) i j
  rw [hQtQ, Matrix.one_apply, Matrix.one_apply]; simp [(Fin.castLE_injective hpn).eq_iff]

/-- Block-boundary invariant subspace intertwining: `M * Q_p = Q_p * T_p`. -/
theorem mul_submatrix_castLE_eq_of_isQuasiUpperTriangular {n : ℕ}
    {M Q T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (hM : M = Q * T * Qᵀ)
    (hT : T.IsQuasiUpperTriangular spec) (k : ℕ) :
    let p := spec.prefixSum k; let hpn : p ≤ n := spec.prefixSum_le k
    M * Q.submatrix id (Fin.castLE hpn) =
      Q.submatrix id (Fin.castLE hpn) * T.submatrix (Fin.castLE hpn) (Fin.castLE hpn) := by
  intro p hpn
  have hMQ : M * Q = Q * T := by
    calc M * Q = Q * T * (Qᵀ * Q) := by rw [hM]; simp only [Matrix.mul_assoc]
      _ = Q * T := by rw [(mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.mul_one]
  ext i j
  have hcol : (M * Q.submatrix id (Fin.castLE hpn)) i j = (Q * T) i (Fin.castLE hpn j) := by
    rw [← hMQ]; simp [Matrix.mul_apply]
  rw [hcol, Matrix.mul_apply, Matrix.mul_apply]
  have hvanish : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      l ∉ Finset.univ.image (Fin.castLE hpn) → Q i l * T l (Fin.castLE hpn j) = 0 := by
    intro l _ hl
    have hlp : p ≤ l.val := by
      by_contra hlt
      exact hl (Finset.mem_image.mpr ⟨⟨l.val, not_le.mp hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    rw [hT.eq_zero_of_lt_prefixSum j.isLt hlp, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) hvanish,
    Finset.sum_image fun _ _ _ _ heq ↦ Fin.castLE_injective hpn heq]; simp

/-- Orthogonal compression of `M = Q * T * Qᵀ` onto `Q_p` recovers `T_p`: `Q_pᵀ * M * Q_p = T_p`.
-/
theorem transpose_mul_mul_submatrix_castLE_eq {n : ℕ}
    {M Q T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (hM : M = Q * T * Qᵀ)
    (hT : T.IsQuasiUpperTriangular spec) (k : ℕ) :
    let p := spec.prefixSum k; let hpn : p ≤ n := spec.prefixSum_le k
    let Qp := Q.submatrix id (Fin.castLE hpn)
    Qpᵀ * M * Qp = T.submatrix (Fin.castLE hpn) (Fin.castLE hpn) := by
  intro p hpn Qp
  rw [Matrix.mul_assoc, mul_submatrix_castLE_eq_of_isQuasiUpperTriangular hQ hM hT k,
    ← Matrix.mul_assoc, transpose_submatrix_castLE_mul_self_of_mem_orthogonalGroup hpn hQ,
    Matrix.one_mul]

/-- Characteristic polynomial of the leading `p × p` block-boundary submatrix divides `T.charpoly`.
-/
theorem IsQuasiUpperTriangular.charpoly_submatrix_take_dvd {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {spec : SchurBlockPartition n} (hT : T.IsQuasiUpperTriangular spec) (k : ℕ) :
    (T.submatrix (Fin.castLE (spec.prefixSum_le k)) (Fin.castLE (spec.prefixSum_le k))).charpoly ∣
      T.charpoly := by
  set p := spec.prefixSum k; have hpn : p ≤ n := spec.prefixSum_le k
  let e : Fin p ⊕ Fin (n - p) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hpn))
  have he_inl (i : Fin p) : e (Sum.inl i) = Fin.castLE hpn i := by
    ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr (j : Fin (n - p)) : e (Sum.inr j) = ⟨p + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ := by
    ext; simp [e, finSumFinEquiv_apply_right]
  let B := reindex e.symm e.symm T
  have h21 : B.toBlocks₂₁ = 0 := by
    ext i j; simp only [B, toBlocks₂₁, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply,
      Matrix.zero_apply, he_inl, he_inr]
    exact hT.eq_zero_of_lt_prefixSum j.isLt (Nat.le_add_right p i.val)
  have h11 : B.toBlocks₁₁ = T.submatrix (Fin.castLE hpn) (Fin.castLE hpn) := by
    ext i j; simp [B, toBlocks₁₁, he_inl]
  have hB_char : B.charpoly = B.toBlocks₁₁.charpoly * B.toBlocks₂₂.charpoly := by
    conv_lhs => rw [← fromBlocks_toBlocks B, h21]; exact charpoly_fromBlocks_zero₂₁ _ _ _
  rw [← charpoly_reindex e.symm T, hB_char, h11]; exact dvd_mul_right _ _

/-- Characteristic polynomial of each leading block-boundary submatrix `T_p` divides `M.charpoly`.
-/
theorem charpoly_submatrix_castLE_dvd_of_eq_mul_transpose {n : ℕ}
    {M Q T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (hM : M = Q * T * Qᵀ)
    (hT : T.IsQuasiUpperTriangular spec) (k : ℕ) :
    (T.submatrix (Fin.castLE (spec.prefixSum_le k)) (Fin.castLE (spec.prefixSum_le k))).charpoly ∣
      M.charpoly := by
  rw [show M.charpoly = T.charpoly by
    rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hQ,
      Matrix.one_mul]]
  exact hT.charpoly_submatrix_take_dvd k

/-- A `2 × 2` real matrix with strictly negative discriminant has no real characteristic roots. -/
theorem not_isRoot_charpoly_fin_two_of_discr_neg (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hdiscr : (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 < 0) (x : ℝ) :
    ¬ B.charpoly.IsRoot x := fun hroot ↦ by
  rw [Polynomial.IsRoot.def, charpoly_fin_two, trace_fin_two, det_fin_two] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hroot
  nlinarith [sq_nonneg (2 * x - (B 0 0 + B 1 1))]

/-- A `2 × 2` real matrix with strictly negative discriminant has an irreducible `charpoly`. -/
theorem irreducible_charpoly_fin_two_of_discr_neg (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hdiscr : (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 < 0) : Irreducible B.charpoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_
    (not_isRoot_charpoly_fin_two_of_discr_neg B hdiscr)
  rw [Finset.mem_Icc, charpoly_natDegree_eq_dim, Fintype.card_fin]; omega

/-- Explicit formula for the characteristic polynomial of a size-`1` diagonal block. -/
theorem IsQuasiUpperTriangular.charpoly_blockSubmatrix_of_eq_one {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (b : Fin spec.sizes.length) (hs : spec.sizes[b.val] = 1) :
    (spec.blockSubmatrix T b).charpoly =
      X - C (T ⟨spec.prefixSum b.val,
        lt_of_lt_of_le (by omega) (spec.prefixSum_add_getElem_le b.isLt)⟩
        ⟨spec.prefixSum b.val,
          lt_of_lt_of_le (by omega) (spec.prefixSum_add_getElem_le b.isLt)⟩) := by
  let e : Fin spec.sizes[b.val] ≃ Fin 1 := finCongr hs
  have hB : (reindex e e (spec.blockSubmatrix T b)).IsUpperTriangular := fun i j hij ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
    exact absurd hij (lt_irrefl _)
  rw [← charpoly_reindex e (spec.blockSubmatrix T b), charpoly_of_isUpperTriangular _ hB,
    Fin.prod_univ_one]; congr 2

/-- Explicit formula for the characteristic polynomial of a size-`2` diagonal block. -/
theorem IsQuasiUpperTriangular.charpoly_blockSubmatrix_of_eq_two {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (b : Fin spec.sizes.length) (hs : spec.sizes[b.val] = 2) :
    have hp : spec.prefixSum b.val + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le b.isLt
    let p₀ : Fin n := ⟨spec.prefixSum b.val, by omega⟩
    let p₁ : Fin n := ⟨spec.prefixSum b.val + 1, by omega⟩
    (spec.blockSubmatrix T b).charpoly =
      X ^ 2 - C (T p₀ p₀ + T p₁ p₁) * X + C (T p₀ p₀ * T p₁ p₁ - T p₀ p₁ * T p₁ p₀) := by
  let e : Fin spec.sizes[b.val] ≃ Fin 2 := finCongr hs
  rw [← charpoly_reindex e (spec.blockSubmatrix T b), charpoly_fin_two, trace_fin_two, det_fin_two]
  simp [e, reindex_apply]

/-- Every diagonal block of a quasi-upper-triangular matrix has an irreducible `charpoly`. -/
theorem IsQuasiUpperTriangular.irreducible_charpoly_blockSubmatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hT : T.IsQuasiUpperTriangular spec) (b : Fin spec.sizes.length) :
    Irreducible (spec.blockSubmatrix T b).charpoly := by
  rcases spec.sizes_valid spec.sizes[b.val] (List.getElem_mem b.isLt) with hs | hs
  · rw [IsQuasiUpperTriangular.charpoly_blockSubmatrix_of_eq_one b hs]
    exact Polynomial.irreducible_X_sub_C _
  · let e : Fin spec.sizes[b.val] ≃ Fin 2 := finCongr hs
    rw [← charpoly_reindex e (spec.blockSubmatrix T b)]
    refine irreducible_charpoly_fin_two_of_discr_neg _ ?_
    have hp : spec.prefixSum b.val + 2 ≤ n := hs ▸ spec.prefixSum_add_getElem_le b.isLt
    simpa [e, reindex_apply] using hT.block_discr_neg b.isLt hs
      (p₀ := ⟨spec.prefixSum b.val, by omega⟩) (p₁ := ⟨spec.prefixSum b.val + 1, by omega⟩) rfl rfl

private lemma charpoly_eq_prod_blockSubmatrix_aux :
    ∀ (m n : ℕ) (spec : SchurBlockPartition n) (T : Matrix (Fin n) (Fin n) ℝ),
      spec.sizes.length = m → T.BlockTriangular spec.blockIndex →
      T.charpoly = ∏ b : Fin spec.sizes.length, (spec.blockSubmatrix T b).charpoly
  | 0, n, spec, T, hm, _ => by
    have hn : n = 0 := by simpa [List.length_eq_zero_iff.mp hm] using spec.sizes_sum.symm
    subst hn; have hlen : spec.sizes.length = 0 := hm; simp [charpoly_isEmpty, hlen]
  | m + 1, n, spec, T, hm, hbt => by
    obtain ⟨s, rest_list, hcons⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < spec.sizes.length))
    have hs_mem : s ∈ spec.sizes := hcons ▸ List.mem_cons_self
    let spec_s : SchurBlockPartition s :=
      ⟨[s], fun _ hx ↦ (List.mem_singleton.mp hx).symm ▸ spec.sizes_valid s hs_mem, by simp⟩
    let spec_r : SchurBlockPartition rest_list.sum :=
      ⟨rest_list, fun x hx ↦ spec.sizes_valid x (hcons ▸ List.mem_cons_of_mem _ hx), rfl⟩
    have hsr : s + rest_list.sum = n := by rw [← spec.sizes_sum, hcons, List.sum_cons]
    have hspec_eq : spec = spec_s.append spec_r hsr := by ext : 1; simp [spec_s, spec_r, hcons]
    let e : Fin s ⊕ Fin rest_list.sum ≃ Fin n := finSumFinEquiv.trans (finCongr hsr)
    have he_inl (i : Fin s) : e (Sum.inl i) = ⟨i.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv_apply_left]
    have he_inr (j : Fin rest_list.sum) : e (Sum.inr j) = ⟨s + j.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv_apply_right]
    let B := reindex e.symm e.symm T
    have h21 : B.toBlocks₂₁ = 0 := by
      ext i j; simp only [B, toBlocks₂₁, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply,
        Matrix.zero_apply, he_inl, he_inr]
      apply hbt; rw [hspec_eq, spec_s.blockIndex_append_left spec_r hsr j,
        spec_s.blockIndex_append_right spec_r hsr i]
      have := spec_s.blockIndex_lt_length j; omega
    have hB_char : B.charpoly = B.toBlocks₁₁.charpoly * B.toBlocks₂₂.charpoly := by
      conv_lhs => rw [← fromBlocks_toBlocks B, h21]; exact charpoly_fromBlocks_zero₂₁ _ _ _
    have hm_r : spec_r.sizes.length = m := by
      dsimp [spec_r]; rw [hcons, List.length_cons] at hm; omega
    have h22_bt : B.toBlocks₂₂.BlockTriangular spec_r.blockIndex := fun i j hij ↦ by
      simp only [B, toBlocks₂₂, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply, he_inr]
      apply hbt; rw [hspec_eq, spec_s.blockIndex_append_right spec_r hsr j,
        spec_s.blockIndex_append_right spec_r hsr i]
      exact Nat.add_lt_add_left hij _
    have ih := charpoly_eq_prod_blockSubmatrix_aux m rest_list.sum spec_r B.toBlocks₂₂ hm_r h22_bt
    rw [← charpoly_reindex e.symm T, hB_char, ih]
    let eFin : Fin (spec_r.sizes.length + 1) ≃ Fin spec.sizes.length := finCongr (by rw [hm_r, hm])
    rw [← eFin.prod_comp, Fin.prod_univ_succ]; congr 1
    · have h0 : (eFin 0).val = 0 := rfl
      have hs0 : s = spec.sizes[(eFin 0).val] := by
        have hopt : (spec.sizes)[(eFin 0).val]? = some s := by rw [h0, hcons]; rfl
        rw [List.getElem?_eq_getElem (eFin 0).isLt] at hopt; exact (Option.some.inj hopt).symm
      rw [← charpoly_reindex (finCongr hs0) B.toBlocks₁₁]; congr 1; ext i j
      simp only [B, toBlocks₁₁, reindex_apply, Equiv.symm_symm, submatrix_apply, of_apply, he_inl,
        SchurBlockPartition.blockSubmatrix_apply, h0, SchurBlockPartition.prefixSum_zero, zero_add]
      exact congrArg₂ T (Fin.ext rfl) (Fin.ext rfl)
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hb_eq : (eFin b.succ).val = b.val + 1 := by simp [eFin]
      have hpref : spec.prefixSum (eFin b.succ).val = s + spec_r.prefixSum b.val := by
        rw [hb_eq, Nat.add_comm b.val 1, hspec_eq, show (1 : ℕ) = spec_s.sizes.length from rfl,
          spec_s.prefixSum_append_right spec_r hsr b.val]
      have hs_eq : spec.sizes[(eFin b.succ).val] = spec_r.sizes[b.val] := by
        have hopt : (spec.sizes)[(eFin b.succ).val]? = (spec_r.sizes)[b.val]? := by
          rw [hb_eq, hcons]; rfl
        rw [List.getElem?_eq_getElem (eFin b.succ).isLt, List.getElem?_eq_getElem b.isLt] at hopt
        exact Option.some.inj hopt
      rw [← charpoly_reindex (finCongr hs_eq.symm) (spec_r.blockSubmatrix B.toBlocks₂₂ b)]
      congr 1; ext i j
      simp only [reindex_apply, Equiv.symm_symm, submatrix_apply, B, toBlocks₂₂, of_apply, he_inr,
        SchurBlockPartition.blockSubmatrix_apply, hpref]
      exact congrArg₂ T (Fin.ext (by simp [Nat.add_assoc])) (Fin.ext (by simp [Nat.add_assoc]))

/-- Characteristic polynomial of a quasi-upper-triangular matrix factors over its diagonal blocks.
-/
theorem IsQuasiUpperTriangular.charpoly_eq_prod_blockSubmatrix {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hT : T.IsQuasiUpperTriangular spec) :
    T.charpoly = ∏ b : Fin spec.sizes.length, (spec.blockSubmatrix T b).charpoly :=
  charpoly_eq_prod_blockSubmatrix_aux spec.sizes.length n spec T rfl hT.blockTriangular

/-- If `M = Q * T * Qᵀ` with `Q` orthogonal and `T` quasi-upper-triangular, `M.charpoly` factors
over the diagonal blocks of `T`. -/
theorem charpoly_eq_prod_blockSubmatrix_of_mem_orthogonalGroup {n : ℕ}
    {M Q T : Matrix (Fin n) (Fin n) ℝ} {spec : SchurBlockPartition n}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (hM : M = Q * T * Qᵀ)
    (hT : T.IsQuasiUpperTriangular spec) :
    M.charpoly = ∏ b : Fin spec.sizes.length, (spec.blockSubmatrix T b).charpoly := by
  rw [show M.charpoly = T.charpoly by
    rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hQ,
      Matrix.one_mul], hT.charpoly_eq_prod_blockSubmatrix]

end FlagsAndCharpoly

/-! ### 4. Full Real Quasi-Upper-Triangular Schur Decomposition Theorem -/

section RealQuasiSchur

private lemma exists_eigenvector_complex {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    ∃ (lam : ℂ) (w : Fin (d + 1) → ℂ), w ≠ 0 ∧ (M.map Complex.ofReal) *ᵥ w = lam • w := by
  let Mc : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := M.map Complex.ofReal
  have hdeg : 0 < Mc.charpoly.degree := by
    rw [degree_eq_natDegree (charpoly_monic Mc).ne_zero, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.succ_pos d)
  obtain ⟨lam, hlam⟩ := Complex.exists_root hdeg
  rw [Polynomial.IsRoot.def, eval_charpoly] at hlam
  have hneg : scalar (Fin (d + 1)) lam - Mc = -(Mc - lam • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hlam
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_mulVec_eq_zero_iff.mpr
    (hlam.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨lam, w, hw_ne,
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw_ker)⟩

private lemma linearIndependent_re_im_of_im_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℂ} (hβ : lam.im ≠ 0) {w : Fin n → ℂ} (hw_ne : w ≠ 0)
    (hw_eig : (M.map Complex.ofReal) *ᵥ w = lam • w) :
    LinearIndependent ℝ
      ![WithLp.toLp 2 (fun i ↦ (w i).re), WithLp.toLp 2 (fun i ↦ (w i).im)] := by
  let u : Fin n → ℝ := fun i ↦ (w i).re; let v : Fin n → ℝ := fun i ↦ (w i).im
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hne fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2]
  have hcomb : ∀ i : Fin n, c 0 * u i + c 1 * v i = 0 := fun i ↦ by
    simpa [Fin.sum_univ_two, u, v] using
      congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hc
  let z : ℂ := ⟨c 1, c 0⟩
  have hz : z ≠ 0 := fun hz0 ↦
    hc01.elim (fun h0 ↦ h0 (congrArg Complex.im hz0)) (fun h1 ↦ h1 (congrArg Complex.re hz0))
  let y : Fin n → ℝ := fun i ↦ (z * w i).re
  have hzw : z • w = fun i ↦ (y i : ℂ) := funext fun i ↦ Complex.ext rfl <| by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_im, z]
    have hc_i := hcomb i; dsimp only [u, v] at hc_i; linarith
  have hMz : (M.map Complex.ofReal) *ᵥ (z • w) = lam • (z • w) := by
    rw [mulVec_smul, hw_eig, smul_comm]
  have hy0 : ∀ i : Fin n, y i = 0 := fun i ↦ by
    have him := congrArg Complex.im (congrFun hMz i); rw [hzw] at him
    have hlhs : (((M.map Complex.ofReal) *ᵥ fun j ↦ (y j : ℂ)) i).im = 0 := by
      simp [mulVec, dotProduct]
    have hrhs : ((lam • fun j ↦ (y j : ℂ)) i).im = lam.im * y i := by simp
    rw [hlhs, hrhs] at him; exact (mul_eq_zero.mp him.symm).resolve_left hβ
  have hzw0 : z • w = 0 := by rw [hzw]; ext i; simp [hy0 i]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hw_ne (funext h0)
  exact mul_ne_zero hz hi₀ (congrFun hzw0 i₀)

private lemma discr_neg_of_complex_eigenpair_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ)
    {α β : ℝ} (hβ : β ≠ 0) {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (heig : (B.map Complex.ofReal) *ᵥ w = (⟨α, β⟩ : ℂ) • w) :
    (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 < 0 := by
  let lam : ℂ := ⟨α, β⟩
  have hlam : scalar (Fin 2) lam *ᵥ w = lam • w := by
    ext i; simp only [scalar_apply, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp
  have hdet : (scalar (Fin 2) lam - B.map Complex.ofReal).det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨w, hw, by rw [sub_mulVec, hlam, heig, sub_self]⟩
  have h00 : (scalar (Fin 2) lam - B.map Complex.ofReal) 0 0 = lam - B 0 0 := by simp
  have h01 : (scalar (Fin 2) lam - B.map Complex.ofReal) 0 1 = -(B 0 1 : ℂ) := by simp
  have h10 : (scalar (Fin 2) lam - B.map Complex.ofReal) 1 0 = -(B 1 0 : ℂ) := by simp
  have h11 : (scalar (Fin 2) lam - B.map Complex.ofReal) 1 1 = lam - B 1 1 := by simp
  rw [det_fin_two, h00, h01, h10, h11] at hdet
  have him := congrArg Complex.im hdet; have hre := congrArg Complex.re hdet
  simp only [Complex.sub_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.zero_im, Complex.zero_re, lam, sub_zero,
    Complex.neg_re, Complex.neg_im, mul_zero, neg_zero] at him hre
  have htr : B 0 0 + B 1 1 = 2 * α := by
    have hmul : β * (2 * α - (B 0 0 + B 1 1)) = 0 := by linear_combination him
    linarith [(mul_eq_zero.mp hmul).resolve_left hβ]
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = α ^ 2 + β ^ 2 := by
    rw [show (α - B 0 0) * (α - B 1 1) = α ^ 2 - α * (B 0 0 + B 1 1) + B 0 0 * B 1 1 by ring,
      htr] at hre; linarith
  rw [show (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 =
    (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) by ring, htr, hdetB]
  nlinarith [sq_pos_of_ne_zero hβ]

private def orthBasisMatrix {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis

private lemma orthBasisMatrix_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    orthBasisMatrix b ∈ orthogonalGroup (Fin n) ℝ ∧
      ∀ i j : Fin n,
        ((orthBasisMatrix b)ᵀ * M * orthBasisMatrix b) i j = ⟪b i, M.toEuclideanLin (b j)⟫_ℝ := by
  have hQ : orthBasisMatrix b ∈ orthogonalGroup (Fin n) ℝ := by
    have hU := (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b
    rw [mem_orthogonalGroup_iff]
    simpa [orthBasisMatrix, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU
  have hQ_apply (i j : Fin n) : orthBasisMatrix b i j = (b j).ofLp i := by
    simp [orthBasisMatrix, Module.Basis.toMatrix_apply]
  refine ⟨hQ, fun i j ↦ ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [transpose_apply, hQ_apply, Matrix.mul_apply, RCLike.inner_apply]
  have hMl : ∑ m : Fin n, M l m * orthBasisMatrix b m j = (M.toEuclideanLin (b j)).ofLp l := by
    simp [toLpLin_apply, mulVec, dotProduct, hQ_apply]
  rw [hMl]; simp [mul_comm]

private lemma exists_orthogonal_peel_one {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {α : ℝ} {x₀ : Fin (d + 1) → ℝ} (hx₀ : x₀ ≠ 0) (hMx₀ : M *ᵥ x₀ = α • x₀) :
    ∃ Q₁ ∈ orthogonalGroup (Fin (d + 1)) ℝ, ∀ i : Fin d, (Q₁ᵀ * M * Q₁) i.succ 0 = 0 := by
  let u₀_raw : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 x₀
  let u₀ : EuclideanSpace ℝ (Fin (d + 1)) := (‖u₀_raw‖⁻¹ : ℝ) • u₀_raw
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr fun h ↦ hx₀ (congrArg WithLp.ofLp h))]
  have horth : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  obtain ⟨hQ₁, hB_inner⟩ := orthBasisMatrix_spec M b
  have hMu₀ : M.toEuclideanLin (b 0) = α • b 0 := WithLp.ofLp_injective 2 <| by
    rw [hb 0 (Set.mem_singleton 0)]
    change M *ᵥ ((‖u₀_raw‖⁻¹ : ℝ) • x₀) = α • ((‖u₀_raw‖⁻¹ : ℝ) • x₀)
    rw [mulVec_smul, hMx₀, smul_comm]
  refine ⟨orthBasisMatrix b, hQ₁, fun i ↦ ?_⟩
  rw [hB_inner i.succ 0, hMu₀, real_inner_smul_right, b.orthonormal.2 (Fin.succ_ne_zero i),
    mul_zero]

private lemma exists_orthogonal_peel_two {r : ℕ} (M : Matrix (Fin (2 + r)) (Fin (2 + r)) ℝ)
    {α β : ℝ} (hβ : β ≠ 0) {u v : Fin (2 + r) → ℝ}
    (hli : LinearIndependent ℝ ![WithLp.toLp 2 u, WithLp.toLp 2 v])
    (hMu : M *ᵥ u = α • u - β • v) (hMv : M *ᵥ v = β • u + α • v) :
    ∃ Q₁ ∈ orthogonalGroup (Fin (2 + r)) ℝ,
      let B := Q₁ᵀ * M * Q₁
      (∀ (i : Fin r) (j : Fin 2), B ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) ∧
      (B ⟨0, by omega⟩ ⟨0, by omega⟩ - B ⟨1, by omega⟩ ⟨1, by omega⟩) ^ 2 +
        4 * B ⟨0, by omega⟩ ⟨1, by omega⟩ * B ⟨1, by omega⟩ ⟨0, by omega⟩ < 0 := by
  let eu : EuclideanSpace ℝ (Fin (2 + r)) := WithLp.toLp 2 u
  let ev : EuclideanSpace ℝ (Fin (2 + r)) := WithLp.toLp 2 v
  have heu_ne : eu ≠ 0 := hli.ne_zero 0
  let q₀ : EuclideanSpace ℝ (Fin (2 + r)) := (‖eu‖⁻¹ : ℝ) • eu
  have hq₀_norm : ‖q₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr heu_ne)]
  let c₀ : ℝ := ⟪q₀, ev⟫_ℝ; let vperp : EuclideanSpace ℝ (Fin (2 + r)) := ev - c₀ • q₀
  have hvperp_ne : vperp ≠ 0 := fun hv0 ↦ by
    have hev_eq : WithLp.toLp 2 v = (c₀ * ‖eu‖⁻¹) • WithLp.toLp 2 u := by
      simpa [eu, ev, q₀, smul_smul] using sub_eq_zero.mp hv0
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![c₀ * ‖eu‖⁻¹, -1]
      (by simp [Fin.sum_univ_two, hev_eq])
    have hneg1 : (-1 : ℝ) = 0 := hcoeff 1; norm_num at hneg1
  let q₁ : EuclideanSpace ℝ (Fin (2 + r)) := (‖vperp‖⁻¹ : ℝ) • vperp
  have hq₁_norm : ‖q₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvperp_ne)]
  have hq₀₁ : ⟪q₀, q₁⟫_ℝ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hq₀_norm, one_pow, mul_one, sub_self, mul_zero]
  let idx0 : Fin (2 + r) := ⟨0, by omega⟩; let idx1 : Fin (2 + r) := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := by simp [idx0, idx1]
  let vf : Fin (2 + r) → EuclideanSpace ℝ (Fin (2 + r)) :=
    fun k ↦ if k = idx0 then q₀ else if k = idx1 then q₁ else 0
  have horth : Orthonormal ℝ (({idx0, idx1} : Set (Fin (2 + r))).domRestrict vf) := by
    rw [orthonormal_iff_ite]; rintro ⟨j, hj⟩ ⟨k, hk⟩; simp only [Set.domRestrict_apply]
    rcases Set.mem_insert_iff.mp hj with rfl | hj1 <;>
      rcases Set.mem_insert_iff.mp hk with rfl | hk1
    · simp [vf, inner_self_eq_norm_sq_to_K, hq₀_norm]
    · obtain rfl := Set.mem_singleton_iff.mp hk1; simp [vf, h01, h01.symm, hq₀₁]
    · obtain rfl := Set.mem_singleton_iff.mp hj1; simp [vf, h01.symm, real_inner_comm, hq₀₁]
    · obtain rfl := Set.mem_singleton_iff.mp hj1; obtain rfl := Set.mem_singleton_iff.mp hk1
      simp [vf, h01.symm, inner_self_eq_norm_sq_to_K, hq₁_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : b idx0 = q₀ := by simpa [vf] using hb idx0 (Set.mem_insert idx0 {idx1})
  have hb1 : b idx1 = q₁ := by
    simpa [vf, h01.symm] using hb idx1 (Set.mem_insert_of_mem idx0 (Set.mem_singleton idx1))
  obtain ⟨hQ₁, hB_inner⟩ := orthBasisMatrix_spec M b
  have heu_span : eu = ‖eu‖ • b idx0 := by
    rw [hb0]; dsimp only [q₀]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr heu_ne), one_smul]
  have hev_span : ev = c₀ • b idx0 + ‖vperp‖ • b idx1 := by
    have hv1 : vperp = ‖vperp‖ • q₁ := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvperp_ne), one_smul]
    rw [hb0, hb1, ← hv1]; simp [vperp]
  have hMeu_q : M.toEuclideanLin eu =
      (α * ‖eu‖ - β * c₀) • b idx0 + (-(β * ‖vperp‖)) • b idx1 := by
    have h : M.toEuclideanLin eu = α • eu - β • ev :=
      WithLp.ofLp_injective 2 (by simpa [toLpLin_apply, eu, ev] using hMu)
    conv_lhs => rw [h, heu_span, hev_span]
    module
  have hMev_q : M.toEuclideanLin ev =
      (β * ‖eu‖ + α * c₀) • b idx0 + (α * ‖vperp‖) • b idx1 := by
    have h : M.toEuclideanLin ev = β • eu + α • ev :=
      WithLp.ofLp_injective 2 (by simpa [toLpLin_apply, eu, ev] using hMv)
    conv_lhs => rw [h, heu_span, hev_span]
    module
  refine ⟨orthBasisMatrix b, hQ₁, fun i j ↦ ?_, ?_⟩
  · let rowIdx : Fin (2 + r) := ⟨2 + i.val, by omega⟩
    have hx0 : ⟪b rowIdx, b idx0⟫_ℝ = 0 := b.orthonormal.2 (by simp [rowIdx, idx0, Fin.ext_iff])
    have hx1 : ⟪b rowIdx, b idx1⟫_ℝ = 0 :=
      b.orthonormal.2 (by simp [rowIdx, idx1, Fin.ext_iff]; omega)
    have hxu : ⟪b rowIdx, M.toEuclideanLin eu⟫_ℝ = 0 := by
      rw [hMeu_q, inner_add_right, real_inner_smul_right, real_inner_smul_right, hx0, hx1]; ring
    have hxv : ⟪b rowIdx, M.toEuclideanLin ev⟫_ℝ = 0 := by
      rw [hMev_q, inner_add_right, real_inner_smul_right, real_inner_smul_right, hx0, hx1]; ring
    have hxq0 : ⟪b rowIdx, M.toEuclideanLin (b idx0)⟫_ℝ = 0 := by
      rw [hb0]; change ⟪b rowIdx, M.toEuclideanLin ((‖eu‖⁻¹ : ℝ) • eu)⟫_ℝ = 0
      rw [map_smul, real_inner_smul_right, hxu, mul_zero]
    fin_cases j
    · change ((orthBasisMatrix b)ᵀ * M * orthBasisMatrix b) rowIdx idx0 = 0
      rw [hB_inner]; exact hxq0
    · change ((orthBasisMatrix b)ᵀ * M * orthBasisMatrix b) rowIdx idx1 = 0
      rw [hB_inner, hb1]
      change ⟪b rowIdx, M.toEuclideanLin ((‖vperp‖⁻¹ : ℝ) • (ev - c₀ • q₀))⟫_ℝ = 0
      rw [← hb0, map_smul, map_sub, map_smul, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, hxv, hxq0]; ring
  · let B₁₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      ((orthBasisMatrix b)ᵀ * M * orthBasisMatrix b).submatrix
        (fun j : Fin 2 ↦ ⟨j.val, by omega⟩) (fun j : Fin 2 ↦ ⟨j.val, by omega⟩)
    have h00 : ⟪b idx0, b idx0⟫_ℝ = 1 := by simp
    have h11 : ⟪b idx1, b idx1⟫_ℝ = 1 := by simp
    have hcoord (y : EuclideanSpace ℝ (Fin (2 + r))) (x : Fin 2 → ℝ)
        (hy : y = x 0 • b idx0 + x 1 • b idx1) (a c : ℝ)
        (hMy : M.toEuclideanLin y = a • b idx0 + c • b idx1) :
        (B₁₁ *ᵥ x) 0 = a ∧ (B₁₁ *ᵥ x) 1 = c := by
      have hm (k' : Fin (2 + r)) (k : Fin 2) (hk : k' = ⟨k.val, by omega⟩) :
          (B₁₁ *ᵥ x) k = ⟪b k', M.toEuclideanLin y⟫_ℝ := by
        have h0 : B₁₁ k 0 = ⟪b k', M.toEuclideanLin (b idx0)⟫_ℝ := by
          simpa [B₁₁, hk, idx0] using hB_inner k' idx0
        have h1 : B₁₁ k 1 = ⟪b k', M.toEuclideanLin (b idx1)⟫_ℝ := by
          simpa [B₁₁, hk, idx1] using hB_inner k' idx1
        simp only [mulVec, dotProduct, Fin.sum_univ_two, h0, h1, hy, map_add, map_smul,
          inner_add_right, real_inner_smul_right]; ring
      refine ⟨?_, ?_⟩
      · rw [hm idx0 0 rfl, hMy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          h00, b.orthonormal.2 h01]; ring
      · rw [hm idx1 1 rfl, hMy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          b.orthonormal.2 h01.symm, h11]; ring
    let u₂ : Fin 2 → ℝ := ![‖eu‖, 0]; let v₂ : Fin 2 → ℝ := ![c₀, ‖vperp‖]
    let w₂ : Fin 2 → ℂ := fun j ↦ ⟨u₂ j, v₂ j⟩
    have hu_c := hcoord eu u₂ (by rw [heu_span]; simp [u₂]) (α * ‖eu‖ - β * c₀)
      (-(β * ‖vperp‖)) hMeu_q
    have hv_c := hcoord ev v₂ (by rw [hev_span]; simp [v₂]) (β * ‖eu‖ + α * c₀)
      (α * ‖vperp‖) hMev_q
    have heig₂ : (B₁₁.map Complex.ofReal) *ᵥ w₂ = (⟨α, β⟩ : ℂ) • w₂ := by
      refine _root_.funext fun k ↦ ?_
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · apply Complex.ext
        · simpa [w₂, u₂, v₂, mulVec, dotProduct, Fin.sum_univ_two] using hu_c.1
        · simpa [w₂, u₂, v₂, mulVec, dotProduct, Fin.sum_univ_two, add_comm] using hv_c.1
      · apply Complex.ext
        · simpa [w₂, u₂, v₂, mulVec, dotProduct, Fin.sum_univ_two] using hu_c.2
        · simpa [w₂, u₂, v₂, mulVec, dotProduct, Fin.sum_univ_two] using hv_c.2
    exact discr_neg_of_complex_eigenpair_fin_two B₁₁ hβ (fun hw0 ↦
      norm_ne_zero_iff.mpr heu_ne (by simpa [w₂, u₂] using congrArg Complex.re (congrFun hw0 0)))
      heig₂

private def blockDiagLift (k : ℕ) {r : ℕ} (Q₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (k + r)) (Fin (k + r)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂)

private lemma reindex_mem_orthogonalGroup {m n : ℕ} (e : Fin m ≃ Fin n)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ orthogonalGroup (Fin m) ℝ) :
    reindex e e Q ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hQt : (reindex e e Q)ᵀ = reindex e e Qᵀ := by ext i j; rfl
  rw [hQt]; calc reindex e e Q * reindex e e Qᵀ = reindex e e (Q * Qᵀ) :=
        ((Matrix.reindexRingEquiv ℝ e).map_mul Q Qᵀ).symm
    _ = reindex e e 1 := by rw [(mem_orthogonalGroup_iff _ _).mp hQ]
    _ = 1 := by ext i j; simp [reindex_apply, Matrix.one_apply]

private lemma peel_step {k r n : ℕ} (hkr : k + r = n) {M : Matrix (Fin n) (Fin n) ℝ}
    {Q₁' : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hQ₁' : Q₁' ∈ orthogonalGroup (Fin (k + r)) ℝ)
    {spec₁ : SchurBlockPartition k} {spec₂ : SchurBlockPartition r}
    {Q₂ : Matrix (Fin r) (Fin r) ℝ} (hQ₂ : Q₂ ∈ orthogonalGroup (Fin r) ℝ)
    (h21 : ∀ (i : Fin r) (j : Fin k),
      (Q₁'ᵀ * reindex (finCongr hkr).symm (finCongr hkr).symm M * Q₁')
        ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0)
    (h11 : ((Q₁'ᵀ * reindex (finCongr hkr).symm (finCongr hkr).symm M * Q₁').submatrix
      (fun i : Fin k ↦ ⟨i.val, by omega⟩)
          (fun j : Fin k ↦ ⟨j.val, by omega⟩)).IsQuasiUpperTriangular
      spec₁)
    (h22 : (Q₂ᵀ * (Q₁'ᵀ * reindex (finCongr hkr).symm (finCongr hkr).symm M * Q₁').submatrix
      (fun i : Fin r ↦ ⟨k + i.val, by omega⟩) (fun j : Fin r ↦ ⟨k + j.val, by omega⟩) *
      Q₂).IsQuasiUpperTriangular spec₂) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (spec : SchurBlockPartition n),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧ (Qᵀ * M * Q).IsQuasiUpperTriangular spec ∧
      M = Q * (Qᵀ * M * Q) * Qᵀ := by
  let e : Fin (k + r) ≃ Fin n := finCongr hkr
  let M' := reindex e.symm e.symm M; let B' := Q₁'ᵀ * M' * Q₁'
  let f : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  have hf_inl (i : Fin k) : f (Sum.inl i) = ⟨i.val, by omega⟩ := by
    ext; simp [f, finSumFinEquiv_apply_left]
  have hf_inr (j : Fin r) : f (Sum.inr j) = ⟨k + j.val, by omega⟩ := by
    ext; simp [f, finSumFinEquiv_apply_right]
  have hQt : (blockDiagLift k Q₂)ᵀ =
      reindex f f (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Q₂ᵀ) := by
    ext i j; rcases hi : f.symm i with a | a <;> rcases hj : f.symm j with b | b <;>
      simp [blockDiagLift, f, hi, hj, Matrix.one_apply, eq_comm]
  have hQ_ext' : blockDiagLift k Q₂ ∈ orthogonalGroup (Fin (k + r)) ℝ := by
    rw [mem_orthogonalGroup_iff, hQt]
    change (Matrix.reindexRingEquiv ℝ f) (fromBlocks 1 0 0 Q₂) *
      (Matrix.reindexRingEquiv ℝ f) (fromBlocks 1 0 0 Q₂ᵀ) = 1
    rw [← map_mul, fromBlocks_multiply]; simp [(mem_orthogonalGroup_iff _ _).mp hQ₂, fromBlocks_one]
  let Q' := Q₁' * blockDiagLift k Q₂; let Q := reindex e e Q'
  have hQ : Q ∈ orthogonalGroup (Fin n) ℝ :=
    reindex_mem_orthogonalGroup e (Submonoid.mul_mem _ hQ₁' hQ_ext')
  have hsub_mul (X Y : Matrix (Fin (k + r)) (Fin (k + r)) ℝ) :
      (X * Y).submatrix f f = X.submatrix f f * Y.submatrix f f := by
    ext i j; simp [Matrix.mul_apply, ← f.sum_comp]
  have hB_sub : B'.submatrix f f =
      fromBlocks (B'.submatrix (f ∘ Sum.inl) (f ∘ Sum.inl))
        (B'.submatrix (f ∘ Sum.inl) (f ∘ Sum.inr)) 0
        (B'.submatrix (f ∘ Sum.inr) (f ∘ Sum.inr)) := by
    ext (i | i) (j | j) <;>
      simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Function.comp_apply]
    have h21' := h21 i j; dsimp only [B', M', e]; rw [hf_inl, hf_inr]; exact h21'
  have hA_sub : (Q'ᵀ * M' * Q').submatrix f f =
      fromBlocks (B'.submatrix (f ∘ Sum.inl) (f ∘ Sum.inl))
        (B'.submatrix (f ∘ Sum.inl) (f ∘ Sum.inr) * Q₂) 0
        (Q₂ᵀ * B'.submatrix (f ∘ Sum.inr) (f ∘ Sum.inr) * Q₂) := by
    have hQ_s : (blockDiagLift k Q₂).submatrix f f = fromBlocks 1 0 0 Q₂ := by
      ext i j; simp [blockDiagLift, f]
    have hQt_s : (blockDiagLift k Q₂)ᵀ.submatrix f f = fromBlocks 1 0 0 Q₂ᵀ := by
      rw [hQt]; ext i j; simp
    rw [show Q'ᵀ * M' * Q' = (blockDiagLift k Q₂)ᵀ * B' * blockDiagLift k Q₂ by
        simp only [Q', B', transpose_mul, Matrix.mul_assoc],
      hsub_mul, hsub_mul, hQt_s, hQ_s, hB_sub, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hf_inl_fn : f ∘ Sum.inl = fun i : Fin k ↦ ⟨i.val, by omega⟩ := _root_.funext hf_inl
  have hf_inr_fn : f ∘ Sum.inr = fun j : Fin r ↦ ⟨k + j.val, by omega⟩ := _root_.funext hf_inr
  have htri' : (Q'ᵀ * M' * Q').IsQuasiUpperTriangular (spec₁.append spec₂ rfl) := by
    refine IsQuasiUpperTriangular.append rfl (fun i j ↦ ?_) ?_ ?_
    · simpa [hf_inl, hf_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inl j)
    · have h11_eq : (Q'ᵀ * M' * Q').submatrix (fun i : Fin k ↦ ⟨i.val, by omega⟩)
          (fun j : Fin k ↦ ⟨j.val, by omega⟩) =
          B'.submatrix (fun i : Fin k ↦ ⟨i.val, by omega⟩) (fun j : Fin k ↦ ⟨j.val, by omega⟩) := by
        rw [← hf_inl_fn]; ext i j
        simpa [hf_inl] using congrFun (congrFun hA_sub (Sum.inl i)) (Sum.inl j)
      rw [h11_eq]; exact h11
    · have h22_eq : (Q'ᵀ * M' * Q').submatrix (fun i : Fin r ↦ ⟨k + i.val, by omega⟩)
          (fun j : Fin r ↦ ⟨k + j.val, by omega⟩) =
          Q₂ᵀ * B'.submatrix (fun i : Fin r ↦ ⟨k + i.val, by omega⟩)
            (fun j : Fin r ↦ ⟨k + j.val, by omega⟩) * Q₂ := by
        rw [← hf_inr_fn]; ext i j
        simpa [hf_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inr j)
      rw [h22_eq]; exact h22
  have hconj : reindex e e (Q'ᵀ * M' * Q') = Qᵀ * M * Q := by
    conv_rhs => rw [show M = reindex e e M' by ext i j; simp [M', reindex_apply]]
    change (Matrix.reindexRingEquiv ℝ e) (Q'ᵀ * M' * Q') = _
    rw [map_mul, map_mul]; simp [Q, e]
  have htri := htri'.cast hkr; rw [show finCongr hkr = e from rfl, hconj] at htri
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  refine ⟨Q, (spec₁.append spec₂ rfl).cast hkr, hQ, htri, ?_⟩
  calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]

/-- **Real quasi-upper-triangular Schur decomposition**: for every real `n × n` matrix `M`, there
exist an orthogonal matrix `Q ∈ orthogonalGroup (Fin n) ℝ` and a block specification
`spec : SchurBlockPartition n` such that `Qᵀ * M * Q` is quasi-upper-triangular for `spec`
and `M = Q * (Qᵀ * M * Q) * Qᵀ`. -/
theorem exists_mem_orthogonalGroup_isQuasiUpperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (spec : SchurBlockPartition n),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧ (Qᵀ * M * Q).IsQuasiUpperTriangular spec ∧
      M = Q * (Qᵀ * M * Q) * Qᵀ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | d
    · exact ⟨1, SchurBlockPartition.nil, Submonoid.one_mem _,
        ⟨fun i _ _ ↦ Fin.elim0 i, fun _ hb _ ↦ by simp at hb⟩, by simp⟩
    · obtain ⟨lam, w, hw_ne, hw_eig⟩ := exists_eigenvector_complex M
      let α : ℝ := lam.re; let β : ℝ := lam.im
      let u : Fin (d + 1) → ℝ := fun i ↦ (w i).re; let v : Fin (d + 1) → ℝ := fun i ↦ (w i).im
      have hMu : M *ᵥ u = α • u - β • v := by
        ext i; simpa [u, v, α, β, mulVec, dotProduct] using congrArg Complex.re (congrFun hw_eig i)
      have hMv : M *ᵥ v = β • u + α • v := by
        ext i; have him := congrArg Complex.im (congrFun hw_eig i)
        simp only [mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
          Pi.add_apply] at him ⊢; dsimp only [u, v, α, β]; linarith
      by_cases hβ : β = 0
      · obtain ⟨x₀, hx₀, hMx₀⟩ : ∃ x₀ : Fin (d + 1) → ℝ, x₀ ≠ 0 ∧ M *ᵥ x₀ = α • x₀ := by
          by_cases hu : u = 0
          · refine ⟨v, fun hv ↦ hw_ne (funext fun i ↦ Complex.ext (congrFun hu i)
              (congrFun hv i)), by simpa [hβ] using hMv⟩
          · exact ⟨u, hu, by simpa [hβ] using hMu⟩
        obtain ⟨Q₁, hQ₁, hB_col0⟩ := exists_orthogonal_peel_one M hx₀ hMx₀
        let e1 : Fin (1 + d) ≃ Fin (d + 1) := finCongr (Nat.add_comm 1 d)
        let Q₁' := reindex e1.symm e1.symm Q₁
        have hB' : Q₁'ᵀ * reindex e1.symm e1.symm M * Q₁' =
            reindex e1.symm e1.symm (Q₁ᵀ * M * Q₁) := by
          rw [show Q₁'ᵀ = reindex e1.symm e1.symm Q₁ᵀ from by ext i j; rfl]
          change (Matrix.reindexRingEquiv ℝ e1.symm) Q₁ᵀ * (Matrix.reindexRingEquiv ℝ e1.symm) M *
            (Matrix.reindexRingEquiv ℝ e1.symm) Q₁ = _
          rw [← map_mul, ← map_mul]; rfl
        have h21' : ∀ (i : Fin d) (j : Fin 1),
            (Q₁'ᵀ * reindex e1.symm e1.symm M * Q₁') ⟨1 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 :=
          fun i j ↦ Fin.eq_zero j ▸ by
            have h1 : e1 ⟨1 + i.val, by omega⟩ = i.succ := by ext; simp [e1]; omega
            have h0 : e1 0 = 0 := by ext; simp [e1]
            rw [hB']; simpa [reindex_apply, h1, h0] using hB_col0 i
        have h11' : ((Q₁'ᵀ * reindex e1.symm e1.symm M * Q₁').submatrix
            (fun i : Fin 1 ↦ ⟨i.val, by omega⟩)
            (fun j : Fin 1 ↦ ⟨j.val, by omega⟩)).IsQuasiUpperTriangular
            (SchurBlockPartition.replicateOne 1) := by
          rw [isQuasiUpperTriangular_replicateOne_iff]; exact fun _ _ hij ↦ absurd hij (by omega)
        obtain ⟨Q₂, spec₂, hQ₂, hT₂, _⟩ := ih d (Nat.lt_succ_self d)
          ((Q₁'ᵀ * reindex e1.symm e1.symm M * Q₁').submatrix
            (fun i : Fin d ↦ ⟨1 + i.val, by omega⟩) (fun j : Fin d ↦ ⟨1 + j.val, by omega⟩))
        exact peel_step (Nat.add_comm 1 d) (reindex_mem_orthogonalGroup e1.symm hQ₁)
          hQ₂ h21' h11' hT₂
      · have hli := linearIndependent_re_im_of_im_ne_zero hβ hw_ne hw_eig
        have h2_le : 2 ≤ d + 1 := by
          have hcard := hli.fintype_card_le_finrank
          rwa [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard
        let r : ℕ := d - 1; have hr_eq : 2 + r = d + 1 := by omega
        let e2 : Fin (2 + r) ≃ Fin (d + 1) := finCongr hr_eq
        let M' := reindex e2.symm e2.symm M
        let u' : Fin (2 + r) → ℝ := u ∘ e2; let v' : Fin (2 + r) → ℝ := v ∘ e2
        have hMu' : M' *ᵥ u' = α • u' - β • v' := by
          ext i; have hsum := e2.sum_comp fun l ↦ M (e2 i) l * u l
          simpa [M', u', v', mulVec, dotProduct, hsum] using congrFun hMu (e2 i)
        have hMv' : M' *ᵥ v' = β • u' + α • v' := by
          ext i; have hsum := e2.sum_comp fun l ↦ M (e2 i) l * v l
          simpa [M', u', v', mulVec, dotProduct, hsum] using congrFun hMv (e2 i)
        have hli' : LinearIndependent ℝ ![WithLp.toLp 2 u', WithLp.toLp 2 v'] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          exact Fintype.linearIndependent_iff.mp hli c (WithLp.ofLp_injective 2 <| funext fun l ↦ by
            simpa [Fin.sum_univ_two, u', v'] using
              congrArg (fun x : EuclideanSpace ℝ (Fin (2 + r)) ↦ x.ofLp (e2.symm l)) hc)
        obtain ⟨Q₁', hQ₁', h21', hdiscr'⟩ := exists_orthogonal_peel_two M' hβ hli' hMu' hMv'
        have h11' : ((Q₁'ᵀ * M' * Q₁').submatrix (fun i : Fin 2 ↦ ⟨i.val, by omega⟩)
            (fun j : Fin 2 ↦ ⟨j.val, by omega⟩)).IsQuasiUpperTriangular
              SchurBlockPartition.singleTwo := by
          rw [isQuasiUpperTriangular_singleTwo_iff]; simpa [submatrix_apply] using hdiscr'
        obtain ⟨Q₂, spec₂, hQ₂, hT₂, _⟩ := ih r (by omega)
          ((Q₁'ᵀ * M' * Q₁').submatrix (fun i : Fin r ↦ ⟨2 + i.val, by omega⟩)
            (fun j : Fin r ↦ ⟨2 + j.val, by omega⟩))
        exact peel_step hr_eq hQ₁' hQ₂ h21' h11' hT₂

end RealQuasiSchur

/-! ### 5. Partial Real Schur Intertwining and Concrete Witnesses -/

section PartialSchurAndWitnesses

/-- **Partial real Schur intertwining**: if `U_N * V = V * U_hat` with `Vᵀ * V = 1`, and
`Q ∈ orthogonalGroup (Fin r) ℝ` transforms `U_hat` to `T = Qᵀ * U_hat * Q`, then `Z := V * Q`
satisfies `Zᵀ * Z = 1`, `U_N * Z = Z * T`, `Zᵀ * U_N * Z = T`, and `U_N ^ k * Z = Z * T ^ k`. -/
theorem partial_real_schur_intertwining {N : Type*} [Fintype N] [DecidableEq N] {r : ℕ}
    {U_N : Matrix N N ℝ} {V : Matrix N (Fin r) ℝ} {U_hat Q : Matrix (Fin r) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (hinter : U_N * V = V * U_hat) (hQ : Q ∈ orthogonalGroup (Fin r) ℝ) :
    let T := Qᵀ * U_hat * Q; let Z := V * Q
    Zᵀ * Z = 1 ∧ U_N * Z = Z * T ∧ Zᵀ * U_N * Z = T ∧ ∀ k : ℕ, U_N ^ k * Z = Z * T ^ k := by
  intro T Z
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hZtZ : Zᵀ * Z = 1 := by
    calc Zᵀ * Z = Qᵀ * (Vᵀ * V) * Q := by simp only [Z, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hQtQ]
  have hUZ : U_N * Z = Z * T := by
    calc U_N * Z = (U_N * V) * Q := by simp only [Z, Matrix.mul_assoc]
      _ = V * (Q * Qᵀ) * U_hat * Q := by rw [hinter, hQQt, Matrix.mul_one]
      _ = Z * T := by simp only [Z, T, Matrix.mul_assoc]
  refine ⟨hZtZ, hUZ, by rw [Matrix.mul_assoc, hUZ, ← Matrix.mul_assoc, hZtZ, Matrix.one_mul],
    fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, hUZ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **Existence of partial real Schur decomposition**: given `U_N * V = V * U_hat` with
`Vᵀ * V = 1`, there exist `Z : Matrix N (Fin r) ℝ` and a quasi-upper-triangular `T` with
`Zᵀ * Z = 1`, `U_N * Z = Z * T`, `Zᵀ * U_N * Z = T`, and `U_N ^ k * Z = Z * T ^ k`. -/
theorem exists_partial_real_schur {N : Type*} [Fintype N] [DecidableEq N] {r : ℕ}
    (U_N : Matrix N N ℝ) (V : Matrix N (Fin r) ℝ) (U_hat : Matrix (Fin r) (Fin r) ℝ)
    (hV : Vᵀ * V = 1) (hinter : U_N * V = V * U_hat) :
    ∃ (Z : Matrix N (Fin r) ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (spec : SchurBlockPartition r),
      T.IsQuasiUpperTriangular spec ∧ Zᵀ * Z = 1 ∧ U_N * Z = Z * T ∧ Zᵀ * U_N * Z = T ∧
        ∀ k : ℕ, U_N ^ k * Z = Z * T ^ k := by
  obtain ⟨Q, spec, hQ, hT, _⟩ := exists_mem_orthogonalGroup_isQuasiUpperTriangular U_hat
  obtain ⟨hZtZ, hUZ, hZtUZ, hpow⟩ := partial_real_schur_intertwining hV hinter hQ
  exact ⟨V * Q, Qᵀ * U_hat * Q, spec, hT, hZtZ, hUZ, hZtUZ, hpow⟩

/-- Concrete `Fin 2` positive witness: `rotGen2 1` is quasi-upper-triangular with `sizes = [2]`. -/
theorem exists_quasiUpperTriangular_rotGen2_one :
    Nontrivial (Fin 2) ∧ ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (spec : SchurBlockPartition 2),
      spec.sizes = [2] ∧ Q ∈ orthogonalGroup (Fin 2) ℝ ∧
        (Qᵀ * rotGen2 1 * Q).IsQuasiUpperTriangular spec :=
  ⟨inferInstance, 1, SchurBlockPartition.singleTwo, rfl, Submonoid.one_mem _, by
    simp [isQuasiUpperTriangular_rotGen2 one_ne_zero]⟩

/-- Sharpness witness on `Fin 2`: `rotGen2 1` is not orthogonally similar to any real
upper-triangular matrix, showing that `2 × 2` blocks cannot be avoided over `ℝ`. -/
theorem not_exists_mem_orthogonalGroup_isUpperTriangular_rotGen2_one :
    ¬ ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, (Qᵀ * rotGen2 1 * Q).IsUpperTriangular := by
  rintro ⟨Q, hQ, htri⟩; set T := Qᵀ * rotGen2 1 * Q
  have hchar_T : T.charpoly = (X - C (T 0 0)) * (X - C (T 1 1)) := by
    rw [charpoly_of_isUpperTriangular T htri, Fin.prod_univ_two]
  have hchar_rot : (rotGen2 1).charpoly = X ^ 2 + 1 := by
    rw [charpoly_fin_two, trace_fin_two, det_fin_two]; simp [sub_eq_add_neg]
  have hchar_eq : T.charpoly = (rotGen2 1).charpoly := by
    rw [show T = Qᵀ * rotGen2 1 * Q from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]
  have heval := congrArg (Polynomial.eval (T 0 0)) (hchar_T.symm.trans (hchar_eq.trans hchar_rot))
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_add, eval_pow,
    eval_one] at heval
  nlinarith [sq_nonneg (T 0 0)]

/-- Negative witness on `Fin 2`: `0` is not quasi-upper-triangular for `singleTwo`. -/
theorem not_isQuasiUpperTriangular_zero_singleTwo :
    Nontrivial (Fin 2) ∧
      ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsQuasiUpperTriangular SchurBlockPartition.singleTwo := by
  refine ⟨inferInstance, fun h ↦ ?_⟩; rw [isQuasiUpperTriangular_singleTwo_iff] at h; simp at h

/-- Negative witness on `Fin 2`: `single 1 0 1` fails `IsQuasiUpperTriangular (replicateOne 2)`. -/
theorem not_isQuasiUpperTriangular_single_replicateOne :
    Nontrivial (Fin 2) ∧
      ¬ (Matrix.single (1 : Fin 2) 0 (1 : ℝ)).IsQuasiUpperTriangular
        (SchurBlockPartition.replicateOne 2) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  rw [isQuasiUpperTriangular_replicateOne_iff] at h
  have h10 := h (show (0 : Fin 2) < 1 by decide); simp at h10

/-- Concrete `Fin 3` mixed-block witness: `diag(2) ⊕ rotGen2 1` is quasi-upper-triangular for
`[1, 2]`, has characteristic polynomial `(X - C 2) * (X ^ 2 + 1)`, and cannot be orthogonally
upper-triangularized over `ℝ`. -/
theorem exists_quasiUpperTriangular_fin_three_witness :
    Nontrivial (Fin 3) ∧ ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (spec : SchurBlockPartition 3),
      spec.sizes = [1, 2] ∧ M.IsQuasiUpperTriangular spec ∧
        M.charpoly = (X - C 2) * (X ^ 2 + 1) ∧
        ¬ ∃ Q ∈ orthogonalGroup (Fin 3) ℝ, (Qᵀ * M * Q).IsUpperTriangular := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 2 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0
  have hchar_M : M.charpoly = (X - C 2) * (X ^ 2 + 1) := by
    have hM_reind : M = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) 0 0 (rotGen2 1)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, reindex_apply, finSumFinEquiv, Fin.addCases]
    rw [hM_reind, charpoly_reindex, charpoly_fromBlocks_zero₂₁]
    have h1 : (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)).charpoly = X - C 2 := by
      rw [charpoly_of_isUpperTriangular _ (fun i j hij ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        exact absurd hij (lt_irrefl _)), Fin.prod_univ_one]; simp
    have h2 : (rotGen2 1).charpoly = X ^ 2 + 1 := by
      rw [charpoly_fin_two, trace_fin_two, det_fin_two]; simp [sub_eq_add_neg]
    rw [h1, h2]
  refine ⟨inferInstance, M, SchurBlockPartition.singleTwo.consOne, rfl, ?_, hchar_M, ?_⟩
  · refine IsQuasiUpperTriangular.consOne (d := 2) (fun i ↦ by fin_cases i <;> rfl) ?_
    rw [isQuasiUpperTriangular_singleTwo_iff]
    change (M ⟨1, by omega⟩ ⟨1, by omega⟩ - M ⟨2, by omega⟩ ⟨2, by omega⟩) ^ 2 +
      4 * M ⟨1, by omega⟩ ⟨2, by omega⟩ * M ⟨2, by omega⟩ ⟨1, by omega⟩ < 0
    simp only [M, Matrix.of_apply]; norm_num
  · rintro ⟨Q, hQ, htri⟩; set T := Qᵀ * M * Q
    have hchar_T : T.charpoly = (X - C (T 0 0)) * (X - C (T 1 1)) * (X - C (T 2 2)) := by
      rw [charpoly_of_isUpperTriangular T htri, Fin.prod_univ_three, mul_assoc]
    have hchar_eq : T.charpoly = M.charpoly := by
      rw [show T = Qᵀ * M * Q from rfl, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        (mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]
    have heval := congrArg (Polynomial.eval Complex.I)
      (congrArg (Polynomial.map (algebraMap ℝ ℂ)) (hchar_T.symm.trans (hchar_eq.trans hchar_M)))
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, map_ofNat, eval_mul, eval_sub,
      eval_X, eval_C, eval_add, eval_pow, eval_one, Complex.I_sq] at heval
    have hzero : (Complex.I - (algebraMap ℝ ℂ) (T 0 0)) *
        (Complex.I - (algebraMap ℝ ℂ) (T 1 1)) * (Complex.I - (algebraMap ℝ ℂ) (T 2 2)) = 0 := by
      simpa using heval
    have hne : ∀ t : ℝ, Complex.I - (algebraMap ℝ ℂ t) ≠ 0 := fun t h0 ↦ by
      have him := congrArg Complex.im h0; simp at him
    exact mul_ne_zero (mul_ne_zero (hne (T 0 0)) (hne (T 1 1))) (hne (T 2 2)) hzero

end PartialSchurAndWitnesses

end Matrix
