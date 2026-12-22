/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Euclidean `k`-Means and `2`-Means Decision Problems and `NP` Membership

This module defines the multi-stack Turing-machine decision formulations (`Computability.InNP`) of
**Euclidean `k`-Means (`EuclideanKMeans`)** and **Euclidean `2`-Means (`TwoMeans`)** over rational
point sets in `ℚ^d`, establishes the exact second-moment, pairwise-distance, and
centroid-optimality identities for within-cluster sum-of-squares cost, and proves membership of both
problems in `NP` under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.Complexity.EuclideanKMeansInstance`,
  `PaperLib.Computability.Complexity.encEuclideanKMeans`: encoded Euclidean `k`-means instance.
- `PaperLib.Computability.Complexity.pointCoord`,
  `PaperLib.Computability.Complexity.centroidCoord`,
  `PaperLib.Computability.Complexity.kmeansClusterCost`,
  `PaperLib.Computability.Complexity.kmeansCost`: rational point coordinates, cluster centroids, and
  within-cluster sum-of-squares objective.
- `PaperLib.Computability.Complexity.EuclideanKMeans`,
  `PaperLib.Computability.Complexity.TwoMeans`: Euclidean `k`-means and `2`-means decision problems.

## Main results

- `PaperLib.Computability.Complexity.kmeansClusterCost_eq_sum_sq_sub`,
  `PaperLib.Computability.Complexity.kmeansClusterCost_eq_half_pairwise`,
  `PaperLib.Computability.Complexity.kmeansClusterCost_le_sum_sq_sub_center`.
- `PaperLib.Computability.Complexity.EuclideanKMeans.exists_finpartition_sum_of_assign`,
  `PaperLib.Computability.Complexity.EuclideanKMeans.mem_NP`,
  `PaperLib.Computability.Complexity.TwoMeans.mem_NP`.

## References

- D. Aloise, A. Deshpande, P. Hansen, and P. Popat, *NP-hardness of Euclidean sum-of-squares
  clustering*, Mach. Learn. **75** (2009), no. 2, 245–248, doi:10.1007/s10994-009-5103-0.

## Tags

computational complexity, NP, k-means clustering, 2-means, within-cluster sum of squares
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### 1. Euclidean `k`-Means Definitions, Canonical Encoding, and Variance Identities -/

/-- An instance `(n, d, points, k, bound)` of **Euclidean `k`-Means**: `n` points (unary) in
ambient dimension `d` (unary), explicit `n × d` rational coordinate matrix `points`, target number
of clusters `k` (binary), and rational WCSS threshold `bound`. -/
@[ext]
structure EuclideanKMeansInstance where
  /-- Number of data points, encoded in unary. -/
  n : ℕ
  /-- Ambient Euclidean dimension, encoded in unary. -/
  d : ℕ
  /-- Explicit `n × d` list of rational point coordinates. -/
  points : List (List ℚ)
  /-- Target number of clusters `k`, encoded in binary. -/
  k : ℕ
  /-- Upper bound on the within-cluster sum-of-squares cost. -/
  bound : ℚ
  deriving DecidableEq, Repr

/-- Coordinate `r` of point `i` in `points`, defaulting to `0` out of bounds. -/
@[expose]
def pointCoord (points : List (List ℚ)) (i r : ℕ) : ℚ :=
  (points.getD i []).getD r 0

@[simp]
theorem pointCoord_nil (i r : ℕ) : pointCoord [] i r = 0 := by
  simp [pointCoord]

@[simp]
theorem pointCoord_cons_zero (row : List ℚ) (rows : List (List ℚ)) (r : ℕ) :
    pointCoord (row :: rows) 0 r = row.getD r 0 := rfl

@[simp]
theorem pointCoord_cons_succ (row : List ℚ) (rows : List (List ℚ)) (i r : ℕ) :
    pointCoord (row :: rows) (i + 1) r = pointCoord rows i r := rfl

/-- Evaluating `pointCoord` on a matrix built via `List.range` maps inside bounds. -/
theorem pointCoord_map_range {m d : ℕ} (f : ℕ → ℕ → ℚ) {i r : ℕ} (hi : i < m) (hr : r < d) :
    pointCoord ((List.range m).map fun p ↦ (List.range d).map fun q ↦ f p q) i r = f i r := by
  simp [pointCoord, List.getD_eq_getElem?_getD, hi, hr]

/-- Evaluating `pointCoord` on a matrix built via `List.ofFn`. -/
theorem pointCoord_ofFn {m d : ℕ} (f : Fin m → Fin d → ℚ) (i : Fin m) (r : Fin d) :
    pointCoord (List.ofFn fun p : Fin m ↦ List.ofFn fun q : Fin d ↦ f p q) i.val r.val = f i r :=
  by simp [pointCoord, List.getD_eq_getElem?_getD]

/-- Explicit `List.getD` expression for `pointCoord`. -/
theorem pointCoord_eq_getD (points : List (List ℚ)) (i r : ℕ) :
    pointCoord points i r = (points.getD i []).getD r 0 := rfl

@[expose] def kmEncodeRatList (xs : List ℚ) : List ℕ :=
  xs.flatMap fun q ↦ [intToNatCode q.num, q.den]
@[expose] def kmEncodeRectRat (m n : ℕ) (mat : List (List ℚ)) : List ℕ :=
  (List.range (m * n)).flatMap fun idx ↦
    let q := pointCoord mat (idx / n) (idx % n); [intToNatCode q.num, q.den]
@[expose] def kmEncodeRatMat (mat : List (List ℚ)) : List ℕ :=
  mat.flatMap fun row ↦ row.length :: kmEncodeRatList row
private lemma km_intToNatCode_inj : Function.Injective intToNatCode := fun _ _ h ↦ by
  simpa using congrArg natCodeToInt h
private lemma km_encodeRatList_inj : Function.Injective kmEncodeRatList := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [kmEncodeRatList] at h
  | cons q qs ih =>
    cases ys with
    | nil => simp [kmEncodeRatList] at h
    | cons r rs =>
      simp only [kmEncodeRatList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact congrArg₂ List.cons (Rat.ext (km_intToNatCode_inj h.1) h.2.1) (ih h.2.2)
lemma length_kmEncodeRatList (row : List ℚ) :
    (kmEncodeRatList row).length = 2 * row.length := by
  induction row with
  | nil => simp [kmEncodeRatList]
  | cons _ _ ih =>
    simp only [kmEncodeRatList, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega
private lemma km_encodeRatMat_inj : Function.Injective kmEncodeRatMat := by
  intro m₁ m₂ h; induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons _ _ => simp [kmEncodeRatMat] at h
  | cons r₁ rs₁ ih =>
    cases m₂ with
    | nil => simp [kmEncodeRatMat] at h
    | cons r₂ rs₂ =>
      simp only [kmEncodeRatMat, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      have h1 : (kmEncodeRatList r₁).length = 2 * r₁.length := length_kmEncodeRatList r₁
      have h2 : (kmEncodeRatList r₂).length = 2 * r₁.length := by
        rw [length_kmEncodeRatList, h.1]
      have htake := congrArg (List.take (2 * r₁.length)) h.2
      have hdrop := congrArg (List.drop (2 * r₁.length)) h.2
      rw [List.take_left' h1, List.take_left' h2] at htake
      rw [List.drop_left' h1, List.drop_left' h2] at hdrop
      exact congrArg₂ List.cons (km_encodeRatList_inj htake) (ih hdrop)
abbrev kmBinNatEmb : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
abbrev kmBinNatListEmb : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
abbrev KMRaw : Type := ℕ × ℕ × List ℕ × List ℕ × ℕ × List ℕ
abbrev encKMRaw : KMRaw ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair kmBinNatListEmb
    (encPair kmBinNatListEmb (encPair kmBinNatEmb kmBinNatListEmb))))
abbrev encKMProd : KMRaw → List (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit (encodeProdList encodeBinaryNatList
    (encodeProdList encodeBinaryNatList (encodeProdList encodeBinaryNat encodeBinaryNatList))))
@[expose] def toKMRaw (x : EuclideanKMeansInstance) : KMRaw :=
  (x.n, x.d, kmEncodeRectRat x.n x.d x.points, kmEncodeRatMat x.points, x.k,
    [intToNatCode x.bound.num, x.bound.den])

/-- Canonical injective binary encoding of `EuclideanKMeansInstance`. -/
@[expose] def encEuclideanKMeans : EuclideanKMeansInstance ↪ List Bool where
  toFun x := encKMRaw (toKMRaw x)
  inj' x y h := by
    have hr := encKMRaw.injective h
    simp only [toKMRaw, Prod.mk.injEq, List.cons.injEq, and_true] at hr
    exact EuclideanKMeansInstance.ext hr.1 hr.2.1
      (km_encodeRatMat_inj hr.2.2.2.1) hr.2.2.2.2.1
      (Rat.ext (km_intToNatCode_inj hr.2.2.2.2.2.1) hr.2.2.2.2.2.2)

/-- Coordinate `r` of the empirical centroid of cluster `C ⊆ Fin n`. -/
@[expose]
def centroidCoord {n : ℕ} (points : List (List ℚ)) (C : Finset (Fin n)) (r : ℕ) : ℚ :=
  (∑ i ∈ C, pointCoord points i.val r) / (C.card : ℚ)

/-- Explicit sum-over-cardinality expression for `centroidCoord`. -/
theorem centroidCoord_eq_sum_div {n : ℕ} (points : List (List ℚ)) (C : Finset (Fin n)) (r : ℕ) :
    centroidCoord points C r = (∑ i ∈ C, pointCoord points i.val r) / (C.card : ℚ) := rfl

@[simp]
theorem centroidCoord_singleton {n : ℕ} (points : List (List ℚ)) (i : Fin n) (r : ℕ) :
    centroidCoord points {i} r = pointCoord points i.val r := by
  simp [centroidCoord]

/-- Within-cluster sum-of-squares cost of a cluster `C ⊆ Fin n` in dimension `d`. -/
@[expose]
def kmeansClusterCost {n : ℕ} (d : ℕ) (points : List (List ℚ)) (C : Finset (Fin n)) : ℚ :=
  ∑ i ∈ C, ∑ r ∈ Finset.range d, (pointCoord points i.val r - centroidCoord points C r) ^ 2

/-- Explicit sum-of-squared-deviations expression for `kmeansClusterCost`. -/
theorem kmeansClusterCost_eq_sum_sq_centroid {n : ℕ} (d : ℕ) (points : List (List ℚ))
    (C : Finset (Fin n)) :
    kmeansClusterCost d points C =
      ∑ i ∈ C, ∑ r ∈ Finset.range d, (pointCoord points i.val r - centroidCoord points C r) ^ 2 :=
  rfl

/-- Coordinate-outer sum-of-squared-deviations expression for `kmeansClusterCost`. -/
theorem kmeansClusterCost_eq_sum_range {n : ℕ} (d : ℕ) (points : List (List ℚ))
    (C : Finset (Fin n)) :
    kmeansClusterCost d points C =
      ∑ r ∈ Finset.range d,
        ∑ i ∈ C, (pointCoord points i.val r -
          (∑ j ∈ C, pointCoord points j.val r) / (C.card : ℚ)) ^ 2 :=
  sum_comm

@[simp]
theorem kmeansClusterCost_empty {n : ℕ} (d : ℕ) (points : List (List ℚ)) :
    kmeansClusterCost d points (∅ : Finset (Fin n)) = 0 := by
  simp [kmeansClusterCost]

@[simp]
theorem kmeansClusterCost_singleton {n : ℕ} (d : ℕ) (points : List (List ℚ)) (i : Fin n) :
    kmeansClusterCost d points {i} = 0 := by
  simp [kmeansClusterCost]

/-- Total within-cluster sum-of-squares cost of a partition `P` of `Fin n`. -/
@[expose]
def kmeansCost (n d : ℕ) (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) : ℚ :=
  ∑ C ∈ P.parts, kmeansClusterCost d points C

/-- Explicit block-sum expression for `kmeansCost`. -/
theorem kmeansCost_eq_sum_parts (n d : ℕ) (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) :
    kmeansCost n d points P = ∑ C ∈ P.parts, kmeansClusterCost d points C := rfl

theorem kmeansClusterCost_nonneg {n : ℕ} (d : ℕ) (points : List (List ℚ))
    (C : Finset (Fin n)) : 0 ≤ kmeansClusterCost d points C :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem kmeansCost_nonneg (n d : ℕ) (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) : 0 ≤ kmeansCost n d points P :=
  sum_nonneg fun C _ ↦ kmeansClusterCost_nonneg d points C

/-- Coordinatewise second-moment identity on a nonempty finite set `C`. -/
theorem coord_variance_eq {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (a : ι → ℚ) :
    ∑ i ∈ C, (a i - (∑ j ∈ C, a j) / (C.card : ℚ)) ^ 2 =
      (∑ i ∈ C, (a i) ^ 2) - (∑ i ∈ C, a i) ^ 2 / (C.card : ℚ) := by
  have hm : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  set S := ∑ j ∈ C, a j
  have h1 : ∀ i ∈ C, (a i - S / (C.card : ℚ)) ^ 2 =
      (a i) ^ 2 - (2 * S / (C.card : ℚ)) * a i + (S / (C.card : ℚ)) ^ 2 := fun _ _ ↦ by ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp [hm]; ring

/-- Second-moment decomposition of `kmeansClusterCost` for a nonempty cluster `C`. -/
theorem kmeansClusterCost_eq_sum_sq_sub {n : ℕ} (d : ℕ) (points : List (List ℚ))
    {C : Finset (Fin n)} (hC : C.Nonempty) :
    kmeansClusterCost d points C =
      (∑ i ∈ C, ∑ r ∈ Finset.range d, (pointCoord points i.val r) ^ 2) -
        (∑ r ∈ Finset.range d, (∑ i ∈ C, pointCoord points i.val r) ^ 2) / (C.card : ℚ) := by
  unfold kmeansClusterCost centroidCoord
  rw [sum_comm]
  have hr : ∀ r ∈ Finset.range d,
      ∑ i ∈ C,
        (pointCoord points i.val r - (∑ j ∈ C, pointCoord points j.val r) / (C.card : ℚ)) ^ 2 =
        (∑ i ∈ C, (pointCoord points i.val r) ^ 2) -
          (∑ i ∈ C, pointCoord points i.val r) ^ 2 / (C.card : ℚ) :=
    fun r _ ↦ coord_variance_eq C hC (fun i ↦ pointCoord points i.val r)
  rw [sum_congr rfl hr, sum_sub_distrib, sum_comm (s := Finset.range d), sum_div]

/-- Pairwise squared-distance identity for `kmeansClusterCost` on a nonempty cluster `C`. -/
theorem kmeansClusterCost_eq_half_pairwise {n : ℕ} (d : ℕ) (points : List (List ℚ))
    {C : Finset (Fin n)} (hC : C.Nonempty) :
    kmeansClusterCost d points C =
      (∑ i ∈ C, ∑ j ∈ C, ∑ r ∈ Finset.range d,
        (pointCoord points i.val r - pointCoord points j.val r) ^ 2) / (2 * (C.card : ℚ)) := by
  have hm : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [kmeansClusterCost_eq_sum_sq_sub d points hC]
  have hcoord : ∀ r ∈ Finset.range d,
      ∑ i ∈ C, ∑ j ∈ C, (pointCoord points i.val r - pointCoord points j.val r) ^ 2 =
        2 * (C.card : ℚ) * (∑ i ∈ C, (pointCoord points i.val r) ^ 2) -
          2 * (∑ i ∈ C, pointCoord points i.val r) ^ 2 := by
    intro r _
    have h1 : ∀ i ∈ C, ∑ j ∈ C, (pointCoord points i.val r - pointCoord points j.val r) ^ 2 =
        (C.card : ℚ) * (pointCoord points i.val r) ^ 2 -
          2 * pointCoord points i.val r * (∑ j ∈ C, pointCoord points j.val r) +
          ∑ j ∈ C, (pointCoord points j.val r) ^ 2 := by
      intro i _
      have h2 : ∀ j ∈ C, (pointCoord points i.val r - pointCoord points j.val r) ^ 2 =
          (pointCoord points i.val r) ^ 2 -
            2 * pointCoord points i.val r * pointCoord points j.val r +
            (pointCoord points j.val r) ^ 2 := fun _ _ ↦ by ring
      rw [sum_congr rfl h2, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmul : ∑ x ∈ C, 2 * pointCoord points x.val r * ∑ j ∈ C, pointCoord points j.val r =
        2 * (∑ i ∈ C, pointCoord points i.val r) ^ 2 := by
      rw [← sum_mul]
      have h2 : ∑ x ∈ C, 2 * pointCoord points x.val r = 2 * ∑ x ∈ C, pointCoord points x.val r :=
        by rw [← mul_sum]
      rw [h2]; ring
    rw [hmul]; ring
  have hswap :
      ∑ i ∈ C, ∑ j ∈ C, ∑ r ∈ Finset.range d,
        (pointCoord points i.val r - pointCoord points j.val r) ^ 2 =
      ∑ r ∈ Finset.range d, ∑ i ∈ C, ∑ j ∈ C,
        (pointCoord points i.val r - pointCoord points j.val r) ^ 2 := by
    have h1 : ∑ i ∈ C, ∑ j ∈ C, ∑ r ∈ Finset.range d,
        (pointCoord points i.val r - pointCoord points j.val r) ^ 2 =
      ∑ i ∈ C, ∑ r ∈ Finset.range d, ∑ j ∈ C,
        (pointCoord points i.val r - pointCoord points j.val r) ^ 2 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [h1, sum_comm]
  rw [hswap, sum_congr rfl hcoord, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_comm (s := Finset.range d)]
  field_simp [hm]

/-- Sample centroid optimality: for any candidate center `μ : ℕ → ℚ`, the empirical centroid
minimizes the sum of squared Euclidean distances over a nonempty cluster `C`. -/
theorem kmeansClusterCost_le_sum_sq_sub_center {n : ℕ} (d : ℕ) (points : List (List ℚ))
    {C : Finset (Fin n)} (hC : C.Nonempty) (μ : ℕ → ℚ) :
    kmeansClusterCost d points C ≤
      ∑ i ∈ C, ∑ r ∈ Finset.range d, (pointCoord points i.val r - μ r) ^ 2 := by
  unfold kmeansClusterCost
  rw [sum_comm (s := C), sum_comm (s := C)]
  refine sum_le_sum fun r _ ↦ ?_
  have hm : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  set c := centroidCoord points C r
  have hsum_sub : ∑ i ∈ C, (pointCoord points i.val r - c) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [c, centroidCoord]
    rw [mul_div_cancel₀ _ hm, sub_self]
  have hdecomp : ∀ i ∈ C, (pointCoord points i.val r - μ r) ^ 2 =
      (pointCoord points i.val r - c) ^ 2 +
        2 * (c - μ r) * (pointCoord points i.val r - c) + (c - μ r) ^ 2 := fun _ _ ↦ by ring
  rw [sum_congr rfl hdecomp, sum_add_distrib, sum_add_distrib, ← mul_sum, hsum_sub, mul_zero,
    add_zero, sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (C.card : ℚ) * (c - μ r) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- **Euclidean `k`-Means**: instances admitting a `k`-partition of `Fin n` with WCSS at most
`bound`. -/
@[expose]
def EuclideanKMeans : Set EuclideanKMeansInstance :=
  {x | ∃ P : Finpartition (univ : Finset (Fin x.n)),
    P.parts.card = x.k ∧ kmeansCost x.n x.d x.points P ≤ x.bound}

/-- **Euclidean `2`-Means**: Euclidean `k`-means restricted to `k = 2`. -/
@[expose]
def TwoMeans : Set EuclideanKMeansInstance :=
  {x | x.k = 2 ∧ x ∈ EuclideanKMeans}

/-- Membership characterization for `EuclideanKMeans`. -/
theorem mem_euclideanKMeans_iff {x : EuclideanKMeansInstance} :
    x ∈ EuclideanKMeans ↔
      ∃ P : Finpartition (univ : Finset (Fin x.n)),
        P.parts.card = x.k ∧ kmeansCost x.n x.d x.points P ≤ x.bound := Iff.rfl

/-- Membership characterization for `TwoMeans`. -/
theorem mem_twoMeans_iff {x : EuclideanKMeansInstance} :
    x ∈ TwoMeans ↔ x.k = 2 ∧ x ∈ EuclideanKMeans := Iff.rfl

/-! ### 2. Membership of `EuclideanKMeans` and `TwoMeans` in `Computability.InNP` -/

namespace EuclideanKMeans

/-- Construct an opaque `k`-partition from a surjective label assignment `α : V → ℕ` witnessed by
right-inverse representatives `cOf : ℕ → V`, rewriting `∑ C ∈ P.parts, f C` as a range sum. -/
theorem exists_finpartition_sum_of_assign {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (α : V → ℕ) (cOf : ℕ → V) (hlt : ∀ v : V, α v < k)
    (hc : ∀ a < k, α (cOf a) = a) (f : Finset V → ℚ) :
    ∃ P : Finpartition (univ : Finset V), P.parts.card = k ∧
      ∑ C ∈ P.parts, f C = ∑ a ∈ Finset.range k, f (univ.filter fun v ↦ α v = a) := by
  let clusterOf (a : ℕ) : Finset V := univ.filter fun v ↦ α v = a
  let parts : Finset (Finset V) := (Finset.range k).image clusterOf
  have hinj : Set.InjOn clusterOf (Finset.range k : Set ℕ) := by
    intro a₁ ha₁ a₂ _ hEq
    have ha₁' : a₁ < k := Finset.mem_range.mp ha₁
    have hmem1 : cOf a₁ ∈ clusterOf a₁ := mem_filter.mpr ⟨mem_univ _, hc a₁ ha₁'⟩
    have hmem2 : cOf a₁ ∈ clusterOf a₂ := hEq ▸ hmem1
    exact (hc a₁ ha₁').symm.trans (mem_filter.mp hmem2).2
  have hpw : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [parts, coe_image, Set.mem_image, mem_coe] at hA hB
    rcases hA with ⟨a₁, _, rfl⟩
    rcases hB with ⟨a₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hAB ?_
    simp only [id_eq, clusterOf, mem_filter, mem_univ, true_and] at hv1 hv2
    rw [← hv1, hv2]
  have hsup : parts.sup id = (univ : Finset V) := by
    ext v
    simp only [parts, sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion,
      Finset.mem_range, clusterOf, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨α v, hlt v, rfl⟩
  have hbot : (⊥ : Finset V) ∉ parts := by
    simp only [parts, bot_eq_empty, mem_image, Finset.mem_range]
    rintro ⟨a, ha, hEmpty⟩
    have hmem : cOf a ∈ clusterOf a := mem_filter.mpr ⟨mem_univ _, hc a ha⟩
    rw [hEmpty] at hmem
    exact notMem_empty _ hmem
  let P : Finpartition (univ : Finset V) := ⟨parts, hpw.supIndep, hsup, hbot⟩
  refine ⟨P, ?_, ?_⟩
  · dsimp [P, parts]; rw [card_image_of_injOn hinj, card_range]
  · dsimp [P, parts]; exact sum_image fun a₁ ha₁ a₂ ha₂ hEq ↦ hinj ha₁ ha₂ hEq

lemma hasCslib_kmRaw : HasCslibEncoding encKMProd encKMRaw := by
  let _ : HasCslibEncoding encodeBinaryNat kmBinNatEmb := HasCslibEncoding.of_eq fun _ ↦ rfl
  let _ : HasCslibEncoding encodeBinaryNatList kmBinNatListEmb :=
    HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance

private lemma computableInPolyTime_toKMRaw :
    ComputableInPolyTime encEuclideanKMeans encKMProd toKMRaw :=
  computableInPolyTime_reencode_along hasCslib_kmRaw.of_cslib toKMRaw
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma getD_kmEncodeRectRat {m n t : ℕ} (mat : List (List ℚ)) (ht : t < m * n) :
    (kmEncodeRectRat m n mat).getD (2 * t) 0 =
      intToNatCode (pointCoord mat (t / n) (t % n)).num ∧
    (kmEncodeRectRat m n mat).getD (2 * t + 1) 1 =
      (pointCoord mat (t / n) (t % n)).den := by
  have h0 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := pointCoord mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 0 (k := t) (j := 0) (by simp [ht]) (by omega)
  have h1 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := pointCoord mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 1 (k := t) (j := 1) (by simp [ht]) (by omega)
  simp only [List.getElem_range, mul_comm t 2, add_zero] at h0 h1
  exact ⟨by simpa [kmEncodeRectRat] using h0, by simpa [kmEncodeRectRat] using h1⟩

private lemma prod_max_one_le_two_pow_len (ds : List ℕ) :
    (ds.map fun d ↦ max 1 d).prod ≤ 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : max 1 d ≤ 2 ^ (encodeBinaryNat d).length := by
      rcases eq_or_ne d 0 with rfl | hne
      · simp
      · rw [Nat.max_eq_right (Nat.pos_of_ne_zero hne)]
        exact (lt_two_pow_length_encodeBinaryNat d).le
    have hlen : (encodeBinaryNatList (d :: ds)).length =
        2 * (encodeBinaryNat d).length + 2 + (encodeBinaryNatList ds).length := by
      have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
        intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp
    rw [List.map_cons, List.prod_cons, hlen, pow_add]
    exact Nat.mul_le_mul (hd.trans (Nat.pow_le_pow_right (by omega) (by omega))) ih

private lemma list_prod_le_of_inj {ι : Type*} (s : Finset ι) (L : List ℕ) (f : ι → ℕ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (hlt : ∀ a ∈ s, f a < L.length) :
    (∏ a ∈ s, max 1 (L.getD (f a) 0)) ≤ (L.map fun d ↦ max 1 d).prod := by
  have h1 : (∏ a ∈ s, max 1 (L.getD (f a) 0)) = ∏ k ∈ s.image f, max 1 (L.getD k 0) :=
    (Finset.prod_image (f := fun k ↦ max 1 (L.getD k 0)) (g := f)
      (fun a ha b hb h ↦ hinj a ha b hb h)).symm
  have hsub : s.image f ⊆ Finset.range L.length := fun k hk ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (hlt a ha)
  have h2 : (∏ k ∈ s.image f, max 1 (L.getD k 0)) ≤
      ∏ k ∈ Finset.range L.length, max 1 (L.getD k 0) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun _ _ _ ↦ le_max_left _ _
  have h3 : ∀ l : List ℕ, (∏ k ∈ Finset.range l.length, max 1 (l.getD k 0)) =
      (l.map fun d ↦ max 1 d).prod := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
      simpa using congrArg (max 1 d * ·) ih
  rw [h1, ← h3 L]; exact h2

private lemma length_encBinNatList_le_of_singleton (v B : ℕ) (hv : v < 2 ^ B) :
    (encodeBinaryNatList [v]).length ≤ 2 * B + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have h1 := length_encodeBinaryNat_le_of_lt_two_pow v B hv
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
  simp; omega

private lemma length_encKM_ge_components (x : EuclideanKMeansInstance) :
    x.n ≤ (encEuclideanKMeans x).length ∧
    x.d ≤ (encEuclideanKMeans x).length ∧
    (encodeBinaryNatList (kmEncodeRectRat x.n x.d x.points)).length ≤
      (encEuclideanKMeans x).length := by
  have hframe : ∀ w : List Bool, (frameBits w).length = 2 * w.length + 1 := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih =>
      rw [frameBits_cons, List.length_cons, List.length_cons, ih, List.length_cons]; omega
  have hlen : (encEuclideanKMeans x).length =
      (frameBits (encUnary x.n)).length +
        ((frameBits (encUnary x.d)).length +
          ((frameBits (encodeBinaryNatList (kmEncodeRectRat x.n x.d x.points))).length +
            ((frameBits (encodeBinaryNatList (kmEncodeRatMat x.points))).length +
              ((frameBits (encodeBinaryNat x.k)).length +
                (encodeBinaryNatList [intToNatCode x.bound.num, x.bound.den]).length)))) := by
    change (encKMRaw (toKMRaw x)).length = _
    simp only [encKMRaw, toKMRaw, encPair_apply, List.length_append]; rfl
  rw [hlen, hframe, hframe, hframe, hframe, hframe]
  simp only [encUnary_apply, List.length_replicate]; omega

private def kmDenStep (p : (EuclideanKMeansInstance × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 * (kmEncodeRectRat p.1.1.n p.1.1.d p.1.1.points).getD (2 * p.1.2 + 1) 1]

private def kmDenProd (x : EuclideanKMeansInstance) : ℕ :=
  (iterNatList kmDenStep (fun _ ↦ [1]) x (x.n * x.d)).headD 1

private lemma iterNatList_kmDenStep (x : EuclideanKMeansInstance) (k : ℕ) (hk : k ≤ x.n * x.d) :
    iterNatList kmDenStep (fun _ ↦ [1]) x k =
      [∏ t ∈ Finset.range k, (pointCoord x.points (t / x.d) (t % x.d)).den] := by
  induction k with
  | zero => simp [iterNatList_zero]
  | succ k ih =>
    have hlt : k < x.n * x.d := by omega
    rw [iterNatList_succ, ih (by omega)]
    simp only [kmDenStep, List.headD_cons, Finset.prod_range_succ,
      (getD_kmEncodeRectRat x.points hlt).2]

private lemma kmDenProd_eq (x : EuclideanKMeansInstance) :
    kmDenProd x = ∏ t ∈ Finset.range (x.n * x.d), (pointCoord x.points (t / x.d) (t % x.d)).den :=
  by rw [kmDenProd, iterNatList_kmDenStep x _ le_rfl]; rfl

private lemma kmDenProd_pos (x : EuclideanKMeansInstance) : 0 < kmDenProd x := by
  rw [kmDenProd_eq]; exact Finset.prod_pos fun _ _ ↦ Rat.pos _

private lemma dvd_kmDenProd (x : EuclideanKMeansInstance) {i r : ℕ} (hi : i < x.n) (hr : r < x.d) :
    (pointCoord x.points i r).den ∣ kmDenProd x := by
  rw [kmDenProd_eq]
  have ht : i * x.d + r < x.n * x.d := (Nat.add_lt_add_left hr _).trans_le (by
    rw [show i * x.d + x.d = (i + 1) * x.d by ring]; exact Nat.mul_le_mul_right _ hi)
  have hdiv : (i * x.d + r) / x.d = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (i * x.d + r) % x.d = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hdvd := Finset.dvd_prod_of_mem
    (fun t ↦ (pointCoord x.points (t / x.d) (t % x.d)).den) (Finset.mem_range.mpr ht)
  rwa [hdiv, hmod] at hdvd

private lemma km_rectDen_prod_le (x : EuclideanKMeansInstance) (k : ℕ) (hk : k ≤ x.n * x.d) :
    (∏ t ∈ Finset.range k, (pointCoord x.points (t / x.d) (t % x.d)).den) ≤
      2 ^ (encodeBinaryNatList (kmEncodeRectRat x.n x.d x.points)).length := by
  set L := kmEncodeRectRat x.n x.d x.points
  have hLlen : L.length = 2 * (x.n * x.d) := by
    simp [L, kmEncodeRectRat, length_flatMap_const
      (f := fun idx : ℕ ↦
        let q := pointCoord x.points (idx / x.d) (idx % x.d); [intToNatCode q.num, q.den])
      (m := 2) (fun _ ↦ rfl), mul_comm]
  have hlt : ∀ t ∈ Finset.range k, 2 * t + 1 < L.length := fun t ht ↦ by
    have := (Finset.mem_range.mp ht).trans_le hk; omega
  have hle : (∏ t ∈ Finset.range k, (pointCoord x.points (t / x.d) (t % x.d)).den) ≤
      ∏ t ∈ Finset.range k, max 1 (L.getD (2 * t + 1) 0) :=
    Finset.prod_le_prod fun t ht ↦ by
      have hlt' : t < x.n * x.d := (Finset.mem_range.mp ht).trans_le hk
      have hltL := hlt t ht
      rw [← (getD_kmEncodeRectRat x.points hlt').2,
        List.getD_eq_getElem _ _ hltL, List.getD_eq_getElem _ _ hltL]
      exact le_max_right _ _
  exact hle.trans ((list_prod_le_of_inj (Finset.range k) L (fun t ↦ 2 * t + 1)
    (fun _ _ _ _ h ↦ by omega) hlt).trans (prod_max_one_le_two_pow_len L))

private def kmClusterSize (n : ℕ) (w : List Bool) (a : ℕ) : ℕ :=
  ((List.range n).filter fun i ↦ w.getD (a * n + i) false).length

private def kmCardProdStep (p : ((EuclideanKMeansInstance × List Bool) × ℕ) × List ℕ) : List ℕ :=
  let c := kmClusterSize p.1.1.1.n p.1.1.2 p.1.2
  [p.2.headD 1 * (if c = 0 then 1 else c)]

private def kmCardProd (p : EuclideanKMeansInstance × List Bool) : ℕ :=
  (iterNatList kmCardProdStep (fun _ ↦ [1]) p (clampBinToUnary p.1.n p.1.k)).headD 1

private lemma iterNatList_kmCardProdStep (p : EuclideanKMeansInstance × List Bool) (m : ℕ) :
    iterNatList kmCardProdStep (fun _ ↦ [1]) p m =
      [∏ a ∈ Finset.range m, max 1 (kmClusterSize p.1.n p.2 a)] := by
  induction m with
  | zero => simp [iterNatList_zero]
  | succ m ih =>
    rw [iterNatList_succ, ih]
    simp only [kmCardProdStep, List.headD_cons, Finset.prod_range_succ]
    congr 1; congr 1
    rcases Nat.eq_zero_or_pos (kmClusterSize p.1.n p.2 m) with h0 | hp
    · simp [h0]
    · simp [hp.ne', Nat.max_eq_right hp]

private lemma kmCardProd_eq (p : EuclideanKMeansInstance × List Bool) :
    kmCardProd p =
      ∏ a ∈ Finset.range (min p.1.k p.1.n), max 1 (kmClusterSize p.1.n p.2 a) := by
  rw [kmCardProd, clampBinToUnary_eq_min, iterNatList_kmCardProdStep]; rfl

private lemma kmCardProd_pos (p : EuclideanKMeansInstance × List Bool) : 0 < kmCardProd p := by
  rw [kmCardProd_eq]
  exact Finset.prod_pos fun _ _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private lemma computableInPolyTime_getD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} {fi : α → ℕ}
    (hL : ComputableInPolyTime ea encodeBinaryNatList fL)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).getD (fi x) 1) :=
  (ComputableInPolyTime.ite (plt hi (hL.comp computableInPolyTime_length_binNatList))
    ((hL.prodMk hi).comp computableInPolyTime_getD_binNatList) (pconst 1)).of_eq fun x ↦ by
      by_cases h : fi x < (fL x).length <;> simp [h, List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_headD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} (hL : ComputableInPolyTime ea encodeBinaryNatList fL) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).headD 1) :=
  (computableInPolyTime_getD_default1 hL (pconst 0)).of_eq fun x ↦ by cases fL x <;> rfl

private lemma computableInPolyTime_kmDenProd :
    ComputableInPolyTime encEuclideanKMeans encodeBinaryNat kmDenProd := by
  let Est := encodeProdList (encodeProdList encEuclideanKMeans unaryUnit) encodeBinaryNatList
  have hraw := computableInPolyTime_toKMRaw
  have hn : ComputableInPolyTime encEuclideanKMeans unaryUnit (fun x ↦ x.n) := hraw.comp pfst
  have hd : ComputableInPolyTime encEuclideanKMeans unaryUnit (fun x ↦ x.d) :=
    hraw.comp (psnd.comp pfst)
  have hraw_st : ComputableInPolyTime Est encKMProd (fun q ↦ toKMRaw q.1.1) :=
    (pfst.comp pfst).comp hraw
  have hLrect_st : ComputableInPolyTime Est encodeBinaryNatList
      (fun q ↦ kmEncodeRectRat q.1.1.n q.1.1.d q.1.1.points) :=
    hraw_st.comp (psnd.comp (psnd.comp pfst))
  have hden_st := computableInPolyTime_getD_default1 hLrect_st
    (padd (pmul (pconst 2) (pfst.comp psnd)) (pconst 1))
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList kmDenStep :=
    ((hacc.prodMk hden_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList (pmul hn hd) (pconst [1]) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun x k hk ↦ by
      rw [iterNatList_kmDenStep x k hk]
      have h1 := km_rectDen_prod_le x k hk
      have h2 := length_encKM_ge_components x
      have hpow : (∏ t ∈ Finset.range k, (pointCoord x.points (t / x.d) (t % x.d)).den) <
          2 ^ ((encEuclideanKMeans x).length + 1) :=
        (h1.trans (Nat.pow_le_pow_right (by omega) h2.2.2)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_le_of_singleton _ ((encEuclideanKMeans x).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_headD_default1 hiter

private lemma computableInPolyTime_kmCardProd :
    ComputableInPolyTime (encodeProdList encEuclideanKMeans (id : List Bool → List Bool))
      encodeBinaryNat kmCardProd := by
  let E := encodeProdList encEuclideanKMeans (id : List Bool → List Bool)
  let Est := encodeProdList (encodeProdList E unaryUnit) encodeBinaryNatList
  let EstI := encodeProdList Est unaryUnit
  have hraw : ComputableInPolyTime E encKMProd (fun p ↦ toKMRaw p.1) :=
    pfst.comp computableInPolyTime_toKMRaw
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.n) := hraw.comp pfst
  have hk : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.k) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hkU := computableInPolyTime_clampBinToUnary hn hk
  have hn_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.1.1.n) :=
    (pfst.comp pfst).comp hn
  have hw_st : ComputableInPolyTime Est id (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have ha_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hc_st : ComputableInPolyTime Est unaryUnit (fun q ↦ kmClusterSize q.1.1.1.n q.1.1.2 q.1.2) :=
    hn_st.count_lt (pget_d (pfst.comp hw_st)
      (padd (pmul (pfst.comp ha_st) (pfst.comp hn_st)) (psnd (ea := Est) (eb := unaryUnit))))
  have hfac_st : ComputableInPolyTime Est encodeBinaryNat
      (fun q ↦ if kmClusterSize q.1.1.1.n q.1.1.2 q.1.2 = 0 then 1
        else kmClusterSize q.1.1.1.n q.1.1.2 q.1.2) :=
    (ComputableInPolyTime.ite (peq hc_st (pconst 0)) (pconst 1)
      (hc_st.comp computableInPolyTime_unary_to_binary)).of_eq fun q ↦ by
      by_cases h : kmClusterSize q.1.1.1.n q.1.1.2 q.1.2 = 0 <;> simp [h]
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList kmCardProdStep :=
    ((hacc.prodMk hfac_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList hkU (pconst [1]) hstep
    (Polynomial.C 2 * (Polynomial.X * Polynomial.X) + Polynomial.C 4) fun p m hm ↦ by
      rw [iterNatList_kmCardProdStep]
      have hmn : m ≤ p.1.n := by
        rw [clampBinToUnary_eq_min] at hm; exact hm.trans (min_le_right _ _)
      have hnL : p.1.n ≤ (E p).length := by
        have h1 := (length_encKM_ge_components p.1).1
        have h2 : (encEuclideanKMeans p.1).length ≤ (E p).length := by simp [E]
        omega
      have hterm : ∀ a ∈ Finset.range m, max 1 (kmClusterSize p.1.n p.2 a) ≤ 2 ^ p.1.n := by
        intro a _
        have hcl : kmClusterSize p.1.n p.2 a ≤ p.1.n := by
          unfold kmClusterSize
          exact (List.length_filter_le _ _).trans (by simp)
        have h1 : 1 ≤ 2 ^ p.1.n := Nat.one_le_two_pow
        have h2 : p.1.n ≤ 2 ^ p.1.n := Nat.lt_two_pow_self.le
        exact max_le h1 (hcl.trans h2)
      have hprod : (∏ a ∈ Finset.range m, max 1 (kmClusterSize p.1.n p.2 a)) ≤
          2 ^ ((E p).length * (E p).length) := by
        calc
          (∏ a ∈ Finset.range m, max 1 (kmClusterSize p.1.n p.2 a))
            ≤ ∏ _a ∈ Finset.range m, 2 ^ p.1.n := Finset.prod_le_prod hterm
          _ = (2 ^ p.1.n) ^ m := by simp
          _ = 2 ^ (p.1.n * m) := (pow_mul 2 p.1.n m).symm
          _ ≤ 2 ^ ((E p).length * (E p).length) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hnL (hmn.trans hnL))
      have hpow : (∏ a ∈ Finset.range m, max 1 (kmClusterSize p.1.n p.2 a)) <
          2 ^ ((E p).length * (E p).length + 1) :=
        hprod.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_le_of_singleton _ ((E p).length * (E p).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_headD_default1 hiter

private def kmScaledCoord (x : EuclideanKMeansInstance) (t : ℕ) : ℤ :=
  let Lrect := kmEncodeRectRat x.n x.d x.points
  natCodeToInt (Lrect.getD (2 * t) 0) * ((kmDenProd x / Lrect.getD (2 * t + 1) 1 : ℕ) : ℤ)

private lemma kmScaledCoord_cast (x : EuclideanKMeansInstance) {i r : ℕ}
    (hi : i < x.n) (hr : r < x.d) :
    ((kmScaledCoord x (i * x.d + r) : ℤ) : ℚ) = (kmDenProd x : ℚ) * pointCoord x.points i r := by
  have ht : i * x.d + r < x.n * x.d := (Nat.add_lt_add_left hr _).trans_le (by
    rw [show i * x.d + x.d = (i + 1) * x.d by ring]; exact Nat.mul_le_mul_right _ hi)
  have hdiv : (i * x.d + r) / x.d = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (i * x.d + r) % x.d = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  set q := pointCoord x.points i r
  have hget := getD_kmEncodeRectRat x.points ht
  rw [hdiv, hmod] at hget
  unfold kmScaledCoord
  dsimp only
  rw [hget.1, hget.2, natCodeToInt_intToNatCode, Int.cast_mul, Int.cast_natCast]
  have hmul : (q.den : ℚ) * ((kmDenProd x / q.den : ℕ) : ℚ) = (kmDenProd x : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_kmDenProd x hi hr)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  calc
    (q.num : ℚ) * ((kmDenProd x / q.den : ℕ) : ℚ)
      = ((q.den : ℚ) * ((kmDenProd x / q.den : ℕ) : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        field_simp [hden_ne]
    _ = (kmDenProd x : ℚ) * q := by rw [hmul, q.num_div_den]

private def kmCentSq (x : EuclideanKMeansInstance) (w : List Bool) (a : ℕ) : ℕ :=
  ∑ r ∈ Finset.range x.d,
    let posS := ∑ i ∈ Finset.range x.n,
      if w.getD (a * x.n + i) false then (kmScaledCoord x (i * x.d + r)).toNat else 0
    let negS := ∑ i ∈ Finset.range x.n,
      if w.getD (a * x.n + i) false then (-kmScaledCoord x (i * x.d + r)).toNat else 0
    let diff := (posS - negS) + (negS - posS)
    diff * diff

private def kmVerifier (p : EuclideanKMeansInstance × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  if decide (x.n = 0) then decide (x.k = 0) && decide (0 ≤ natCodeToInt (intToNatCode x.bound.num))
  else
    let kU := clampBinToUnary x.n x.k
    let D := kmDenProd x
    let Cprod := kmCardProd p
    let sqAll := ∑ t ∈ Finset.range (x.n * x.d),
      (kmScaledCoord x t).natAbs * (kmScaledCoord x t).natAbs
    let centWeighted := ∑ a ∈ Finset.range kU,
      (Cprod / kmClusterSize x.n w a) * kmCentSq x w a
    decide (1 ≤ x.k) && decide (x.k ≤ x.n) &&
    decide (0 ≤ natCodeToInt (intToNatCode x.bound.num)) &&
    ((List.range kU).all fun a ↦ (List.range x.n).any fun i ↦ w.getD (a * x.n + i) false) &&
    ((List.range x.n).all fun i ↦
      decide (((List.range kU).filter fun a ↦ w.getD (a * x.n + i) false).length = 1)) &&
    decide (x.bound.den * (Cprod * sqAll) ≤
      (natCodeToInt (intToNatCode x.bound.num)).toNat * (Cprod * (D * D)) +
        x.bound.den * centWeighted)

private lemma computableInPolyTime_kmScaledCoord :
    ComputableInPolyTime (encodeProdList encEuclideanKMeans unaryUnit) encodeSignedBinaryInt
      (fun q : EuclideanKMeansInstance × ℕ ↦ kmScaledCoord q.1 q.2) := by
  let E := encodeProdList encEuclideanKMeans unaryUnit
  have hraw : ComputableInPolyTime E encKMProd (fun q ↦ toKMRaw q.1) :=
    pfst.comp computableInPolyTime_toKMRaw
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun q ↦ kmEncodeRectRat q.1.n q.1.d q.1.points) := hraw.comp (psnd.comp (psnd.comp pfst))
  have ht : ComputableInPolyTime E unaryUnit Prod.snd := psnd
  have hnum := ((hLrect.prodMk (pmul (pconst 2) ht)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have hden := computableInPolyTime_getD_default1 hLrect (padd (pmul (pconst 2) ht) (pconst 1))
  have hD : ComputableInPolyTime E encodeBinaryNat (fun q ↦ kmDenProd q.1) :=
    pfst.comp computableInPolyTime_kmDenProd
  have hscale := ((hD.prodMk hden).comp computableInPolyTime_div_nat_binary).comp
    computableInPolyTime_natCast_int
  exact (hnum.prodMk hscale).comp computableInPolyTime_mul_int

private lemma computableInPolyTime_kmVerifier :
    ComputableInPolyTime (encodeProdList encEuclideanKMeans (id : List Bool → List Bool))
      encodeBool kmVerifier := by
  let E := encodeProdList encEuclideanKMeans (id : List Bool → List Bool)
  let E1 := encodeProdList E unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  let E3 := encodeProdList E2 unaryUnit
  have hx : ComputableInPolyTime E encEuclideanKMeans Prod.fst := pfst
  have hw : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
  have hraw := hx.comp computableInPolyTime_toKMRaw
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.n) := hraw.comp pfst
  have hd : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.d) := hraw.comp (psnd.comp pfst)
  have hk : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.k) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hBlist : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ [intToNatCode p.1.bound.num, p.1.bound.den]) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp psnd))))
  have hBnumZ := ((hBlist.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCodeToInt
  have hBden := computableInPolyTime_getD_default1 hBlist (pconst 1)
  have hBnn := ((pconst (0 : ℤ)).prodMk hBnumZ).comp computableInPolyTime_le_int
  have hkU := computableInPolyTime_clampBinToUnary hn hk
  have hD : ComputableInPolyTime E encodeBinaryNat (fun p ↦ kmDenProd p.1) :=
    hx.comp computableInPolyTime_kmDenProd
  have hCprod : ComputableInPolyTime E encodeBinaryNat kmCardProd :=
    computableInPolyTime_kmCardProd
  have h01 : ComputableInPolyTime E1 E Prod.fst := pfst
  have h11 : ComputableInPolyTime E1 unaryUnit Prod.snd := psnd
  have h02 : ComputableInPolyTime E2 E1 Prod.fst := pfst
  have h22 : ComputableInPolyTime E2 unaryUnit Prod.snd := psnd
  have h03 : ComputableInPolyTime E3 E2 Prod.fst := pfst
  have h33 : ComputableInPolyTime E3 unaryUnit Prod.snd := psnd
  have hsqTerm : ComputableInPolyTime E1 encodeBinaryNat
      (fun q ↦ (kmScaledCoord q.1.1 q.2).natAbs * (kmScaledCoord q.1.1 q.2).natAbs) := by
    have hna := (((h01.comp hx).prodMk h11).comp computableInPolyTime_kmScaledCoord).comp
      computableInPolyTime_natAbs_int
    exact (hna.prodMk hna).comp computableInPolyTime_mul_nat_binary
  have hsqAll := computableInPolyTime_sum_range_binNat (pmul hn hd) hsqTerm
  have hcoord3 : ComputableInPolyTime E3 encodeSignedBinaryInt
      (fun q ↦ kmScaledCoord q.1.1.1.1 (q.2 * q.1.1.1.1.d + q.1.2)) :=
    (((h03.comp (h02.comp (h01.comp hx))).prodMk
      (padd (pmul h33 (h03.comp (h02.comp (h01.comp hd)))) (h03.comp h22))).comp
      computableInPolyTime_kmScaledCoord)
  have hbit3 : ComputableInPolyTime E3 encodeBool
      (fun q ↦ q.1.1.1.2.getD (q.1.1.2 * q.1.1.1.1.n + q.2) false) :=
    pget_d (h03.comp (h02.comp (h01.comp hw)))
      (padd (pmul (h03.comp (h02.comp h11)) (h03.comp (h02.comp (h01.comp hn)))) h33)
  have hposS := computableInPolyTime_sum_range_binNat (h02.comp (h01.comp hn))
    (ComputableInPolyTime.ite hbit3 (hcoord3.comp computableInPolyTime_toNat_int) (pconst 0))
  have hnegS := computableInPolyTime_sum_range_binNat (h02.comp (h01.comp hn))
    (ComputableInPolyTime.ite hbit3
      ((hcoord3.comp computableInPolyTime_neg_int).comp computableInPolyTime_toNat_int) (pconst 0))
  have hdiff := (((hposS.prodMk hnegS).comp computableInPolyTime_sub_nat_binary).prodMk
    ((hnegS.prodMk hposS).comp computableInPolyTime_sub_nat_binary)).comp
    computableInPolyTime_add_nat_binary
  have hcentSq : ComputableInPolyTime E1 encodeBinaryNat
      (fun q ↦ kmCentSq q.1.1 q.1.2 q.2) :=
    computableInPolyTime_sum_range_binNat (h01.comp hd)
      ((hdiff.prodMk hdiff).comp computableInPolyTime_mul_nat_binary)
  have hcSize1 : ComputableInPolyTime E1 unaryUnit
      (fun q ↦ kmClusterSize q.1.1.n q.1.2 q.2) :=
    (h01.comp hn).count_lt
      (pget_d (h02.comp (h01.comp hw))
        (padd (pmul (h02.comp h11) (h02.comp (h01.comp hn))) h22))
  have hcentTerm : ComputableInPolyTime E1 encodeBinaryNat
      (fun q ↦ (kmCardProd q.1 / kmClusterSize q.1.1.n q.1.2 q.2) * kmCentSq q.1.1 q.1.2 q.2) :=
    ((((h01.comp hCprod).prodMk (hcSize1.comp computableInPolyTime_unary_to_binary)).comp
      computableInPolyTime_div_nat_binary).prodMk hcentSq).comp computableInPolyTime_mul_nat_binary
  have hcentWeighted := computableInPolyTime_sum_range_binNat hkU hcentTerm
  have hneClusters := hkU.forall_lt
    ((h01.comp hn).exists_lt
      (pget_d (h02.comp (h01.comp hw))
        (padd (pmul (h02.comp h11) (h02.comp (h01.comp hn))) h22)))
  have huniqAssign := hn.forall_lt
    (peq ((h01.comp hkU).count_lt
      (pget_d (h02.comp (h01.comp hw))
        (padd (pmul h22 (h02.comp (h01.comp hn))) (h02.comp h11)))) (pconst 1))
  have hlhs := (hBden.prodMk ((hCprod.prodMk hsqAll).comp computableInPolyTime_mul_nat_binary)).comp
    computableInPolyTime_mul_nat_binary
  have hDsq := (hD.prodMk hD).comp computableInPolyTime_mul_nat_binary
  have hrhs1 := ((hBnumZ.comp computableInPolyTime_toNat_int).prodMk
    ((hCprod.prodMk hDsq).comp computableInPolyTime_mul_nat_binary)).comp
    computableInPolyTime_mul_nat_binary
  have hrhs2 := (hBden.prodMk hcentWeighted).comp computableInPolyTime_mul_nat_binary
  have hcost := (hlhs.prodMk ((hrhs1.prodMk hrhs2).comp computableInPolyTime_add_nat_binary)).comp
    computableInPolyTime_le_nat_binary
  have hthen := (((((((pconst 1).prodMk hk).comp computableInPolyTime_le_nat_binary).and
    ((hk.prodMk (hn.comp computableInPolyTime_unary_to_binary)).comp
      computableInPolyTime_le_nat_binary)).and hBnn).and hneClusters).and huniqAssign).and hcost
  have hzero := (((hk.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary).and hBnn)
  exact (ComputableInPolyTime.ite (peq hn (pconst 0)) hzero hthen).of_eq fun _ ↦ rfl

private lemma kmCentSq_cast (x : EuclideanKMeansInstance) (w : List Bool) (a : ℕ) :
    ((kmCentSq x w a : ℕ) : ℚ) =
      (kmDenProd x : ℚ) ^ 2 *
        ∑ r ∈ Finset.range x.d,
          (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
            pointCoord x.points i.val r) ^ 2 := by
  unfold kmCentSq
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r < x.d := Finset.mem_range.mp hr
  dsimp only
  set posS := ∑ i ∈ Finset.range x.n,
    if w.getD (a * x.n + i) false then (kmScaledCoord x (i * x.d + r)).toNat else 0
  set negS := ∑ i ∈ Finset.range x.n,
    if w.getD (a * x.n + i) false then (-kmScaledCoord x (i * x.d + r)).toNat else 0
  have hdiffSq : ((((posS - negS) + (negS - posS)) * ((posS - negS) + (negS - posS)) : ℕ) : ℚ) =
      ((posS : ℚ) - (negS : ℚ)) ^ 2 := by
    rcases le_total posS negS with hle | hle
    · have h1 : posS - negS = 0 := Nat.sub_eq_zero_of_le hle
      rw [h1, zero_add, Nat.cast_mul, Nat.cast_sub hle]; ring
    · have h1 : negS - posS = 0 := Nat.sub_eq_zero_of_le hle
      rw [h1, add_zero, Nat.cast_mul, Nat.cast_sub hle]; ring
  rw [hdiffSq]
  have hsub : (posS : ℚ) - (negS : ℚ) =
      (kmDenProd x : ℚ) *
        ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
          pointCoord x.points i.val r := by
    simp only [posS, negS, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range,
      Finset.mul_sum]
    have h1 : ∀ i : Fin x.n,
        ((if w.getD (a * x.n + i.val) false = true then
            (kmScaledCoord x (i.val * x.d + r)).toNat else 0 : ℕ) : ℚ) -
          ((if w.getD (a * x.n + i.val) false = true then
            (-kmScaledCoord x (i.val * x.d + r)).toNat else 0 : ℕ) : ℚ) =
          if w.getD (a * x.n + i.val) false = true then
            (kmDenProd x : ℚ) * pointCoord x.points i.val r else 0 := by
      intro i
      cases hbit : w.getD (a * x.n + i.val) false
      · simp
      · simp only [↓reduceIte, ← kmScaledCoord_cast x i.isLt hr']
        set z := kmScaledCoord x (i.val * x.d + r)
        have hz : ((z.toNat : ℕ) : ℤ) - (((-z).toNat : ℕ) : ℤ) = z := by omega
        exact_mod_cast hz
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_filter]
  rw [hsub, mul_pow]

private lemma kmSqAll_cast (x : EuclideanKMeansInstance) :
    ((∑ t ∈ Finset.range (x.n * x.d),
        (kmScaledCoord x t).natAbs * (kmScaledCoord x t).natAbs : ℕ) : ℚ) =
      (kmDenProd x : ℚ) ^ 2 *
        ∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 := by
  have hsplit : ∀ n d (g : ℕ → ℕ),
      ∑ t ∈ Finset.range (n * d), g t =
        ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range d, g (i * d + r) := by
    intro n d g; induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hsplit, Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r < x.d := Finset.mem_range.mp hr
  rw [Nat.cast_mul]
  have hsq : (((kmScaledCoord x (i.val * x.d + r)).natAbs *
      (kmScaledCoord x (i.val * x.d + r)).natAbs : ℕ) : ℤ) =
      (kmScaledCoord x (i.val * x.d + r)) ^ 2 := by
    rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
  have hsqQ : (((kmScaledCoord x (i.val * x.d + r)).natAbs : ℕ) : ℚ) *
      (((kmScaledCoord x (i.val * x.d + r)).natAbs : ℕ) : ℚ) =
      ((kmScaledCoord x (i.val * x.d + r) : ℤ) : ℚ) ^ 2 := by
    rw [← Nat.cast_mul, ← Int.cast_pow, ← hsq, Int.cast_natCast]
  rw [hsqQ, kmScaledCoord_cast x i.isLt hr', mul_pow]

private lemma kmClusterSize_eq_card (n : ℕ) (w : List Bool) (a : ℕ) :
    kmClusterSize n w a =
      (univ.filter fun v : Fin n ↦ w.getD (a * n + v.val) false = true).card := by
  unfold kmClusterSize
  have hlen : ((List.finRange n).filter fun v ↦ w.getD (a * n + v.val) false).length =
      (univ.filter fun v : Fin n ↦ w.getD (a * n + v.val) false = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext v; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hlen, hmap, List.filter_map, List.length_map]; rfl

private lemma km_cost_ineq_iff (x : EuclideanKMeansInstance) (w : List Bool)
    (hkpos : 1 ≤ x.k) (hkle : x.k ≤ x.n) (hBnn : 0 ≤ x.bound)
    (hne : ∀ a < x.k, 0 < kmClusterSize x.n w a)
    (hpart : ∑ a ∈ Finset.range x.k,
        ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
          ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
      ∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2) :
    (x.bound.den * (kmCardProd (x, w) *
        ∑ t ∈ Finset.range (x.n * x.d),
          (kmScaledCoord x t).natAbs * (kmScaledCoord x t).natAbs) ≤
      (natCodeToInt (intToNatCode x.bound.num)).toNat *
          (kmCardProd (x, w) * (kmDenProd x * kmDenProd x)) +
        x.bound.den *
          ∑ a ∈ Finset.range (clampBinToUnary x.n x.k),
            (kmCardProd (x, w) / kmClusterSize x.n w a) * kmCentSq x w a) ↔
    (∑ a ∈ Finset.range x.k,
        kmeansClusterCost x.d x.points
          (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true)) ≤ x.bound := by
  have _ := hkpos
  have hclamp : clampBinToUnary x.n x.k = x.k := by rw [clampBinToUnary_eq_min, min_eq_left hkle]
  set D := kmDenProd x
  set Cprod := kmCardProd (x, w)
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (kmDenProd_pos x)
  have hCpos : (0 : ℚ) < (Cprod : ℚ) := Nat.cast_pos.mpr (kmCardProd_pos (x, w))
  have hBdenPos : (0 : ℚ) < (x.bound.den : ℚ) := Nat.cast_pos.mpr x.bound.pos
  have hFactorPos : (0 : ℚ) < (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 := by positivity
  have hBnum : (((natCodeToInt (intToNatCode x.bound.num)).toNat : ℕ) : ℚ) = (x.bound.num : ℚ) :=
    by
    rw [natCodeToInt_intToNatCode]
    have hZ : ((x.bound.num.toNat : ℕ) : ℤ) = x.bound.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hBnn)
    exact_mod_cast hZ
  have hcentEq : (((∑ a ∈ Finset.range (clampBinToUnary x.n x.k),
        (Cprod / kmClusterSize x.n w a) * kmCentSq x w a : ℕ) : ℚ)) =
      (Cprod : ℚ) * (D : ℚ) ^ 2 *
        ∑ a ∈ Finset.range x.k,
          (∑ r ∈ Finset.range x.d,
            (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
              pointCoord x.points i.val r) ^ 2) /
          ((univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true).card : ℚ) := by
    rw [hclamp, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a < x.k := Finset.mem_range.mp ha
    have hcpos : 0 < kmClusterSize x.n w a := hne a ha'
    have hdvd : kmClusterSize x.n w a ∣ Cprod := by
      rw [show Cprod = kmCardProd (x, w) from rfl, kmCardProd_eq, min_eq_left hkle]
      have h1 := Finset.dvd_prod_of_mem (fun b ↦ max 1 (kmClusterSize x.n w b)) ha
      rwa [Nat.max_eq_right hcpos] at h1
    have hdivQ : ((Cprod / kmClusterSize x.n w a : ℕ) : ℚ) =
        (Cprod : ℚ) / (kmClusterSize x.n w a : ℚ) := by
      have hne0 : (kmClusterSize x.n w a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
      have hm : ((Cprod / kmClusterSize x.n w a : ℕ) : ℚ) * (kmClusterSize x.n w a : ℚ) =
          (Cprod : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      exact eq_div_of_mul_eq hne0 hm
    rw [Nat.cast_mul, hdivQ, kmCentSq_cast, kmClusterSize_eq_card]
    ring
  have hcostEq : (∑ a ∈ Finset.range x.k,
        kmeansClusterCost x.d x.points
          (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true)) =
      (∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2) -
        ∑ a ∈ Finset.range x.k,
          (∑ r ∈ Finset.range x.d,
            (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
              pointCoord x.points i.val r) ^ 2) /
          ((univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true).card : ℚ) := by
    have h1 : ∀ a ∈ Finset.range x.k,
        kmeansClusterCost x.d x.points
          (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true) =
        (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
          ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2) -
        (∑ r ∈ Finset.range x.d,
          (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
            pointCoord x.points i.val r) ^ 2) /
        ((univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true).card : ℚ) := by
      intro a ha
      have hnonemp : (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true).Nonempty
          := Finset.card_pos.mp (by
            rw [← kmClusterSize_eq_card]; exact hne a (Finset.mem_range.mp ha))
      exact kmeansClusterCost_eq_sum_sq_sub x.d x.points hnonemp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hpart]
  rw [← @Nat.cast_le ℚ, Nat.cast_mul, Nat.cast_mul, kmSqAll_cast, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, hBnum, Nat.cast_mul, hcentEq, hcostEq]
  have hBmul : (x.bound.den : ℚ) * x.bound = (x.bound.num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  constructor
  · intro h
    have hmul : (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 *
        ((∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2) -
          ∑ a ∈ Finset.range x.k,
            (∑ r ∈ Finset.range x.d,
              (∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
                pointCoord x.points i.val r) ^ 2) /
            ((univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true).card : ℚ)) ≤
        (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 * x.bound := by
      have hR : (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 * x.bound =
          (x.bound.num : ℚ) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by
        calc
          (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 * x.bound
            = ((x.bound.den : ℚ) * x.bound) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by ring
          _ = (x.bound.num : ℚ) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by rw [hBmul]
      rw [hR]; linarith
    exact le_of_mul_le_mul_left hmul hFactorPos
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hFactorPos.le
    have hR : (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 * x.bound =
        (x.bound.num : ℚ) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by
      calc
        (x.bound.den : ℚ) * (Cprod : ℚ) * (D : ℚ) ^ 2 * x.bound
          = ((x.bound.den : ℚ) * x.bound) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by ring
        _ = (x.bound.num : ℚ) * ((Cprod : ℚ) * ((D : ℚ) * (D : ℚ))) := by rw [hBmul]
    rw [hR] at hmul; linarith

/-- `EuclideanKMeans` belongs to `Computability.InNP encEuclideanKMeans`. -/
theorem mem_NP : InNP encEuclideanKMeans EuclideanKMeans := by
  refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, kmVerifier,
    computableInPolyTime_kmVerifier, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨P, hPcard, hcost⟩
    by_cases hn0 : x.n = 0
    · have hPemp : P.parts = ∅ := by
        by_contra hne
        obtain ⟨C, hC⟩ := Finset.ne_empty_iff_nonempty.mp hne
        obtain ⟨v, _⟩ := P.nonempty_of_mem_parts hC
        exact Fin.elim0 (hn0 ▸ v)
      have hk0 : x.k = 0 := by rw [← hPcard, hPemp, card_empty]
      have hB0 : 0 ≤ x.bound := by simpa [kmeansCost, hPemp] using hcost
      refine ⟨[], by simp, ?_⟩
      unfold kmVerifier
      simp [hn0, hk0, natCodeToInt_intToNatCode, Rat.num_nonneg.mpr hB0]
    · have hkle : x.k ≤ x.n := by
        have hs : (P.parts.sup id).card = x.n := by rw [P.sup_parts, card_univ, Fintype.card_fin]
        calc
          x.k = P.parts.card := hPcard.symm
          _ = ∑ _C ∈ P.parts, 1 := by simp
          _ ≤ ∑ C ∈ P.parts, C.card :=
            sum_le_sum fun C hC ↦ (P.nonempty_of_mem_parts hC).card_pos
          _ = (P.parts.sup id).card := by
            rw [sup_eq_biUnion, card_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]; rfl
          _ = x.n := hs
      have hkpos : 1 ≤ x.k := by
        by_contra hk0
        have hk0' : x.k = 0 := by omega
        have hPemp : P.parts = ∅ := card_eq_zero.mp (hPcard.trans hk0')
        have hs := P.sup_parts
        rw [hPemp, sup_empty, bot_eq_empty] at hs
        have hcard0 : (univ : Finset (Fin x.n)).card = 0 := by rw [← hs, card_empty]
        rw [card_univ, Fintype.card_fin] at hcard0
        exact hn0 hcard0
      have hBnn : 0 ≤ x.bound := (kmeansCost_nonneg x.n x.d x.points P).trans hcost
      let e : P.parts ≃ Fin x.k := P.parts.equivFin.trans (finCongr hPcard)
      have hcov : ∀ i : Fin x.n, ∃ C : P.parts, i ∈ C.val := fun i ↦ by
        have hi : i ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ i
        rw [sup_eq_biUnion, mem_biUnion] at hi
        obtain ⟨C, hC, hiC⟩ := hi
        exact ⟨⟨C, hC⟩, hiC⟩
      let partOf (i : Fin x.n) : P.parts := Classical.choose (hcov i)
      have hpartOf_mem : ∀ i : Fin x.n, i ∈ (partOf i).val :=
        fun i ↦ Classical.choose_spec (hcov i)
      have hpartOf_eq : ∀ (C : P.parts) {i : Fin x.n}, i ∈ C.val → partOf i = C := by
        intro C i hi; by_contra hne
        exact Finset.disjoint_left.mp
          (P.disjoint (partOf i).property C.property (Subtype.coe_ne_coe.mpr hne))
          (hpartOf_mem i) hi
      let w : List Bool := (List.range (x.k * x.n)).map fun idx ↦
        if h : idx % x.n < x.n then decide ((e (partOf ⟨idx % x.n, h⟩)).val = idx / x.n)
        else false
      have hnL := (length_encKM_ge_components x).1
      have hw_len :
          w.length ≤ (Polynomial.X * Polynomial.X).eval (encEuclideanKMeans x).length := by
        simp only [w, List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_X]
        nlinarith
      have hw_get : ∀ a < x.k, ∀ i (hi : i < x.n),
          w.getD (a * x.n + i) false = decide ((e (partOf ⟨i, hi⟩)).val = a) := by
        intro a ha i hi
        have hidx : a * x.n + i < x.k * x.n := (Nat.add_lt_add_left hi _).trans_le (by
          rw [show a * x.n + x.n = (a + 1) * x.n by ring]; exact Nat.mul_le_mul_right _ ha)
        have hdiv : (a * x.n + i) / x.n = a := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
        have hmod : (a * x.n + i) % x.n = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        simp [w, List.getD_eq_getElem?_getD, hidx, hdiv, hmod, hi]
      have hfilter_eq : ∀ a : Fin x.k,
          (univ.filter fun v : Fin x.n ↦ w.getD (a.val * x.n + v.val) false = true) =
            (e.symm a).val := by
        intro a; ext v
        simp only [mem_filter, mem_univ, true_and, hw_get a.val a.isLt v.val v.isLt,
          decide_eq_true_eq]
        constructor
        · intro hEq; have he : e (partOf v) = a := Fin.ext hEq
          rw [← he, e.symm_apply_apply]; exact hpartOf_mem v
        · intro hv; rw [hpartOf_eq (e.symm a) hv, e.apply_symm_apply]
      have hne_sz : ∀ a < x.k, 0 < kmClusterSize x.n w a := fun a ha ↦ by
        rw [kmClusterSize_eq_card, hfilter_eq ⟨a, ha⟩]
        exact (P.nonempty_of_mem_parts (e.symm ⟨a, ha⟩).property).card_pos
      have hpart_sum : ∑ a ∈ Finset.range x.k,
          ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
            ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
          ∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range]
        have h1 : ∑ a : Fin x.k,
            ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a.val * x.n + v.val) false = true),
              ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
            ∑ C ∈ P.parts, ∑ i ∈ C, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 := by
          rw [Finset.sum_congr rfl fun a _ ↦ by rw [hfilter_eq a],
            ← Finset.sum_attach P.parts
              (fun C ↦ ∑ i ∈ C, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2)]
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [h1]
        have hbi : ∑ C ∈ P.parts,
            ∑ i ∈ id C, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
            ∑ i ∈ P.parts.biUnion id,
              ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 :=
          (Finset.sum_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)).symm
        simpa [← Finset.sup_eq_biUnion, P.sup_parts] using hbi
      have hcost_sum : (∑ a ∈ Finset.range x.k,
          kmeansClusterCost x.d x.points
            (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true)) =
          kmeansCost x.n x.d x.points P := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun a _ ↦ by rw [hfilter_eq a],
          kmeansCost, ← Finset.sum_attach P.parts (kmeansClusterCost x.d x.points)]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      refine ⟨w, hw_len, ?_⟩
      unfold kmVerifier
      simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
        clampBinToUnary_eq_min, min_eq_left hkle, natCodeToInt_intToNatCode]
      refine ⟨⟨⟨⟨⟨hkpos, hkle⟩, Rat.num_nonneg.mpr hBnn⟩, ?_⟩, ?_⟩, ?_⟩
      · intro a ha
        obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts (e.symm ⟨a, ha⟩).property
        refine ⟨v.val, v.isLt, ?_⟩
        rw [hw_get a ha v.val v.isLt, decide_eq_true_eq, hpartOf_eq (e.symm ⟨a, ha⟩) hv,
          e.apply_symm_apply]
      · intro i hi
        have hflt : ((List.range x.k).filter fun a ↦ w.getD (a * x.n + i) false) =
            [(e (partOf ⟨i, hi⟩)).val] := by
          have hcongr : ((List.range x.k).filter fun a ↦ w.getD (a * x.n + i) false) =
              (List.range x.k).filter (fun a ↦ decide ((e (partOf ⟨i, hi⟩)).val = a)) :=
            List.filter_congr fun a ha ↦ hw_get a (List.mem_range.mp ha) i hi
          rw [hcongr]
          have hnd := (List.nodup_range (n := x.k)).filter
            (fun a ↦ decide ((e (partOf ⟨i, hi⟩)).val = a))
          have hmem : ∀ a, a ∈ (List.range x.k).filter
              (fun a ↦ decide ((e (partOf ⟨i, hi⟩)).val = a)) ↔
              a = (e (partOf ⟨i, hi⟩)).val := fun a ↦ by
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ (e (partOf ⟨i, hi⟩)).isLt, h.symm⟩⟩
          cases hl : (List.range x.k).filter (fun a ↦ decide ((e (partOf ⟨i, hi⟩)).val = a)) with
          | nil => exact ((hmem _).mpr rfl |> (hl ▸ ·) |> List.not_mem_nil).elim
          | cons a rest =>
            have ha : a = (e (partOf ⟨i, hi⟩)).val := (hmem a).mp (hl ▸ List.mem_cons_self)
            subst ha
            cases rest with
            | nil => rfl
            | cons b bs =>
              have hb : b = (e (partOf ⟨i, hi⟩)).val :=
                (hmem b).mp (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hl] at hnd
              exact ((List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self)).elim
        rw [hflt]; rfl
      · have hiff := (km_cost_ineq_iff x w hkpos hkle hBnn hne_sz hpart_sum).mpr
          (hcost_sum.le.trans hcost)
        simpa [clampBinToUnary_eq_min, min_eq_left hkle, natCodeToInt_intToNatCode] using hiff
  · rintro ⟨w, _, hV⟩
    unfold kmVerifier at hV
    by_cases hn0 : x.n = 0
    · simp only [hn0, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        natCodeToInt_intToNatCode] at hV
      rcases hV with ⟨hk0, hB0⟩
      have hemp : (univ : Finset (Fin x.n)) = ⊥ :=
        card_eq_zero.mp (by rw [card_univ, Fintype.card_fin, hn0])
      let P : Finpartition (univ : Finset (Fin x.n)) := (Finpartition.empty _).copy hemp.symm
      have hPparts : P.parts = ∅ := by simp [P]
      refine ⟨P, by rw [hPparts, card_empty, hk0], ?_⟩
      simpa [kmeansCost, hPparts] using Rat.num_nonneg.mp hB0
    · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
        natCodeToInt_intToNatCode] at hV
      rcases hV with ⟨⟨⟨⟨⟨hkpos, hkle⟩, hBnnZ⟩, hneC⟩, huniq⟩, hcost⟩
      have hclamp : clampBinToUnary x.n x.k = x.k := by
        rw [clampBinToUnary_eq_min, min_eq_left hkle]
      rw [hclamp] at hneC huniq
      have hBnn : 0 ≤ x.bound := Rat.num_nonneg.mp hBnnZ
      have hex_lab : ∀ i : Fin x.n, ∃! a : ℕ, a < x.k ∧ w.getD (a * x.n + i.val) false = true := by
        intro i
        obtain ⟨aVal, hfl⟩ := List.length_eq_one_iff.mp (huniq i.val i.isLt)
        have hmem : aVal ∈ (List.range x.k).filter fun a ↦ w.getD (a * x.n + i.val) false := by
          rw [hfl]; simp
        rw [List.mem_filter, List.mem_range] at hmem
        refine ⟨aVal, hmem, fun a' ha' ↦ ?_⟩
        have hm' : a' ∈ (List.range x.k).filter fun a ↦ w.getD (a * x.n + i.val) false :=
          List.mem_filter.mpr ⟨List.mem_range.mpr ha'.1, ha'.2⟩
        rw [hfl, List.mem_singleton] at hm'
        exact hm'
      let α : Fin x.n → ℕ := fun i ↦ Classical.choose (hex_lab i)
      have hα_spec : ∀ i : Fin x.n, α i < x.k ∧ w.getD (α i * x.n + i.val) false = true :=
        fun i ↦ (Classical.choose_spec (hex_lab i)).1
      have hα_iff : ∀ a < x.k, ∀ i : Fin x.n, α i = a ↔ w.getD (a * x.n + i.val) false = true := by
        intro a ha i
        exact ⟨fun h ↦ h ▸ (hα_spec i).2,
          fun h ↦ ((Classical.choose_spec (hex_lab i)).2 a ⟨ha, h⟩).symm⟩
      have hn_pos : 0 < x.n := Nat.pos_of_ne_zero hn0
      let cOf (a : ℕ) : Fin x.n :=
        if ha : a < x.k then
          ⟨Classical.choose (hneC a ha), (Classical.choose_spec (hneC a ha)).1⟩
        else ⟨0, hn_pos⟩
      have hc_eq : ∀ a < x.k, α (cOf a) = a := fun a ha ↦ by
        rw [hα_iff a ha]
        simp only [cOf, ha, ↓reduceDIte]
        exact (Classical.choose_spec (hneC a ha)).2
      have hfilter_eq : ∀ a < x.k,
          (univ.filter fun v : Fin x.n ↦ α v = a) =
            (univ.filter fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true) := by
        intro a ha; ext v; simp only [mem_filter, mem_univ, true_and, hα_iff a ha v]
      obtain ⟨P, hPcard, hPsum⟩ :=
        exists_finpartition_sum_of_assign α cOf (fun i ↦ (hα_spec i).1) hc_eq
          (kmeansClusterCost x.d x.points)
      have hne_sz : ∀ a < x.k, 0 < kmClusterSize x.n w a := fun a ha ↦ by
        rw [kmClusterSize_eq_card]
        obtain ⟨i, hi, hbit⟩ := hneC a ha
        exact Finset.card_pos.mpr ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, hbit⟩⟩
      have hpart_sum : ∑ a ∈ Finset.range x.k,
          ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
            ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
          ∑ i : Fin x.n, ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 := by
        have h1 : ∀ a ∈ Finset.range x.k,
            ∑ i ∈ univ.filter (fun v : Fin x.n ↦ w.getD (a * x.n + v.val) false = true),
              ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 =
            ∑ i ∈ univ.filter (fun v : Fin x.n ↦ α v = a),
              ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2 :=
          fun a ha ↦ by rw [hfilter_eq a (Finset.mem_range.mp ha)]
        rw [Finset.sum_congr rfl h1]
        have h2 := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin x.n)))
          (t := Finset.range x.k) (g := α)
          (f := fun i ↦ ∑ r ∈ Finset.range x.d, (pointCoord x.points i.val r) ^ 2)
          (fun i _ ↦ Finset.mem_range.mpr (hα_spec i).1)
        exact h2
      refine ⟨P, hPcard, ?_⟩
      rw [kmeansCost, hPsum,
        Finset.sum_congr rfl fun a ha ↦ by rw [hfilter_eq a (Finset.mem_range.mp ha)]]
      exact (km_cost_ineq_iff x w hkpos hkle hBnn hne_sz hpart_sum).mp (by
        simpa [natCodeToInt_intToNatCode] using hcost)

end EuclideanKMeans

/-- `TwoMeans` belongs to `Computability.InNP encEuclideanKMeans`. -/
theorem TwoMeans.mem_NP : InNP encEuclideanKMeans TwoMeans := by
  obtain ⟨q, V, hV, hspec⟩ := inNP_iff.mp EuclideanKMeans.mem_NP
  let E := encodeProdList encEuclideanKMeans (id : List Bool → List Bool)
  have hk : ComputableInPolyTime E encodeBinaryNat (fun p : EuclideanKMeansInstance × List Bool ↦
      p.1.k) :=
    (pfst.comp EuclideanKMeans.computableInPolyTime_toKMRaw).comp
      (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hk2 : ComputableInPolyTime E encodeBool (fun p : EuclideanKMeansInstance × List Bool ↦
      decide (p.1.k = 2)) := (hk.prodMk (pconst 2)).comp computableInPolyTime_eq_nat_binary
  refine inNP_iff.mpr ⟨q, fun p ↦ decide (p.1.k = 2) && V p, hk2.and hV, fun x ↦ ?_⟩
  simp only [mem_twoMeans_iff, hspec x, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h2, w, hw, hVw⟩ ↦ ⟨w, hw, h2, hVw⟩, fun ⟨w, hw, h2, hVw⟩ ↦ ⟨h2, w, hw, hVw⟩⟩

-- Non-vacuity witness: `n = 2, d = 1, [[0], [1]], k = 2, bound = 0` is in `TwoMeans` and
-- `EuclideanKMeans`, while `k = 0` with `n = 1` is not.
private example :
    (⟨2, 1, [[0], [1]], 2, 0⟩ : EuclideanKMeansInstance) ∈ TwoMeans ∧
      (⟨1, 1, [[0]], 0, 0⟩ : EuclideanKMeansInstance) ∉ EuclideanKMeans := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · obtain ⟨P, hcard, hsum⟩ := EuclideanKMeans.exists_finpartition_sum_of_assign
      (V := Fin 2) (k := 2) (fun i ↦ i.val) (fun a ↦ ⟨a % 2, Nat.mod_lt a (by decide)⟩)
      (fun i ↦ i.isLt) (fun a ha ↦ by simp [Nat.mod_eq_of_lt ha])
      (kmeansClusterCost 1 [[0], [1]])
    refine ⟨P, hcard, ?_⟩
    rw [kmeansCost, hsum, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (univ.filter fun v : Fin 2 ↦ v.val = 0) = {⟨0, by decide⟩} := by
      ext v; fin_cases v <;> simp
    have h1 : (univ.filter fun v : Fin 2 ↦ v.val = 1) = {⟨1, by decide⟩} := by
      ext v; fin_cases v <;> simp
    rw [h0, h1, kmeansClusterCost_singleton, kmeansClusterCost_singleton, add_zero]
  · rintro ⟨P, hcard, _⟩
    have hPemp : P.parts = ∅ := card_eq_zero.mp hcard
    have hs := P.sup_parts
    rw [hPemp, sup_empty, bot_eq_empty] at hs
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) ∈ (univ : Finset (Fin 1)) := mem_univ _
    rw [← hs] at h0
    exact notMem_empty _ h0

end PaperLib.Computability.Complexity
