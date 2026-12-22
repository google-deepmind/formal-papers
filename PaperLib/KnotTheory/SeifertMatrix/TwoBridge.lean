module

public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Even Continued Fractions, Plumbed Seifert Matrices, and Signatures of Two-Bridge Knots

A two-bridge (rational) knot admits a Seifert surface obtained by linearly plumbing an even number
`2g` of twisted bands encoded by a nonzero integer list `b = [b_0, …, b_{2g-1}]` with `b_0 > 0`.
This module develops the combinatorial, matrix-algebraic, and number-theoretic theory linking even
continued fractions, plumbed Seifert matrices, Sylvester signatures, knot determinants, crossing
numbers, and Schubert normal form parameters, entirely under standard Lean axioms.

## Main declarations

* `KnotTheory.TwoBridge.IsNonzeroEvenCF`, `KnotTheory.TwoBridge.IsPosHeadEvenCF`,
  `KnotTheory.TwoBridge.PosHeadEvenCF`, `KnotTheory.TwoBridge.evenCFSignature`,
  `KnotTheory.TwoBridge.evenCFSameSignAdj`, `KnotTheory.TwoBridge.evenCFCrossing`,
  `KnotTheory.TwoBridge.odd_evenCFCrossing_iff_getLast_pos`,
  `KnotTheory.TwoBridge.even_evenCFCrossing_iff_getLast_neg`.
* `KnotTheory.TwoBridge.evenCFRev`, `KnotTheory.TwoBridge.isPosHeadEvenCF_evenCFRev`,
  `KnotTheory.TwoBridge.evenCFRev_evenCFRev`, `KnotTheory.TwoBridge.evenCFCrossing_evenCFRev`,
  `KnotTheory.TwoBridge.evenCFSignature_evenCFRev_of_odd`,
  `KnotTheory.TwoBridge.evenCFSignature_evenCFRev_of_even`,
  `KnotTheory.TwoBridge.evenCFSignature_eq_zero_of_evenCFRev_eq_of_even`.
* `KnotTheory.TwoBridge.evenCFSeifertMatrix`, `KnotTheory.TwoBridge.symTridiag`,
  `KnotTheory.TwoBridge.evenCFSeifertMatrix_sub_transpose`,
  `KnotTheory.TwoBridge.isKnotSeifertMatrix_evenCFSeifertMatrix`,
  `KnotTheory.TwoBridge.evenCFSeifertMatrix_add_transpose`,
  `KnotTheory.TwoBridge.signature_symTridiag`,
  `KnotTheory.TwoBridge.signature_evenCFSeifertMatrix`.
* `KnotTheory.TwoBridge.evenCFContinuant`,
  `KnotTheory.TwoBridge.det_symTridiag_eq_evenCFContinuant`,
  `KnotTheory.TwoBridge.knotDeterminant_evenCFSeifertMatrix`,
  `KnotTheory.TwoBridge.cfCrossingSum`, `KnotTheory.TwoBridge.SchubertParam`,
  `KnotTheory.TwoBridge.evenCFToSchubert`, `KnotTheory.TwoBridge.schubertToEvenCF`,
  `KnotTheory.TwoBridge.evenCFToSchubertEquiv`,
  `KnotTheory.TwoBridge.cfCrossingSum_evenCFToSchubert`.
* Benchmark verifications for `3₁`, `4₁`, `6₁`, `6₂` (and its mirror), and `6₃`.

## References

* Cody Baker, Moshe Cohen, Henry Dam, Rebecca Felber, Neal Madras, et al., *A central limit
  theorem for the signatures of 2-bridge knots*, arXiv:2604.21107 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace KnotTheory.TwoBridge

open Matrix

/-! ### 1. Even Continued Fractions, Crossing Number, and Signature -/

/-- A list of integers is a *nonzero even continued fraction* if it is nonempty, has even length,
and every entry is nonzero. -/
def IsNonzeroEvenCF (b : List ℤ) : Prop :=
  Even b.length ∧ b ≠ [] ∧ ∀ x ∈ b, x ≠ 0

/-- Definitional unfolding of `IsNonzeroEvenCF`. -/
theorem isNonzeroEvenCF_def (b : List ℤ) :
    IsNonzeroEvenCF b = (Even b.length ∧ b ≠ [] ∧ ∀ x ∈ b, x ≠ 0) := by rfl

/-- Characterization of `IsNonzeroEvenCF`. -/
@[simp]
theorem isNonzeroEvenCF_iff {b : List ℤ} :
    IsNonzeroEvenCF b ↔ Even b.length ∧ b ≠ [] ∧ ∀ x ∈ b, x ≠ 0 := by rfl

/-- A list of integers is a *positive-head even continued fraction* if it is a nonzero even
continued fraction whose first entry is strictly positive. -/
def IsPosHeadEvenCF (b : List ℤ) : Prop :=
  IsNonzeroEvenCF b ∧ ∃ h : b ≠ [], 0 < b.head h

/-- Definitional unfolding of `IsPosHeadEvenCF`. -/
theorem isPosHeadEvenCF_def (b : List ℤ) :
    IsPosHeadEvenCF b = (IsNonzeroEvenCF b ∧ ∃ h : b ≠ [], 0 < b.head h) := by rfl

/-- Equivalent cons-form characterization of `IsPosHeadEvenCF`. -/
@[simp]
theorem isPosHeadEvenCF_iff {b : List ℤ} :
    IsPosHeadEvenCF b ↔ Even b.length ∧ ∃ a t, b = a :: t ∧ 0 < a ∧ ∀ x ∈ t, x ≠ 0 := by
  constructor
  · rintro ⟨⟨heven, hne, hnz⟩, ⟨_, hhead⟩⟩
    cases b with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨heven, a, t, rfl, hhead, fun x hx ↦ hnz x (List.mem_cons_of_mem a hx)⟩
  · rintro ⟨heven, a, t, rfl, ha, ht⟩
    refine ⟨⟨heven, List.cons_ne_nil _ _, ?_⟩, ⟨List.cons_ne_nil _ _, ha⟩⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ht x hx'

/-- Subtype of positive-head even continued fractions. -/
abbrev PosHeadEvenCF : Type :=
  { b : List ℤ // IsPosHeadEvenCF b }

/-- A positive-head even continued fraction has even length. -/
theorem IsPosHeadEvenCF.even_length {b : List ℤ} (hb : IsPosHeadEvenCF b) : Even b.length := hb.1.1

/-- A positive-head even continued fraction is nonempty. -/
theorem IsPosHeadEvenCF.ne_nil {b : List ℤ} (hb : IsPosHeadEvenCF b) : b ≠ [] := hb.1.2.1

/-- Every entry of a positive-head even continued fraction is nonzero. -/
theorem IsPosHeadEvenCF.mem_ne_zero {b : List ℤ} (hb : IsPosHeadEvenCF b) {x : ℤ} (hx : x ∈ b) :
    x ≠ 0 := hb.1.2.2 x hx

/-- The head of a positive-head even continued fraction is positive. -/
theorem IsPosHeadEvenCF.head_pos {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    0 < b.head hb.ne_nil := by rcases hb.2 with ⟨_, h⟩; exact h

/-- The last entry of a positive-head even continued fraction is nonzero. -/
theorem IsPosHeadEvenCF.getLast_ne_zero {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    b.getLast hb.ne_nil ≠ 0 := hb.mem_ne_zero (List.getLast_mem hb.ne_nil)

/-- The combinatorial signature of an even continued fraction `b`: sum of signs of its entries. -/
def evenCFSignature (b : List ℤ) : ℤ :=
  (b.map Int.sign).sum

/-- Definitional unfolding of `evenCFSignature`. -/
theorem evenCFSignature_def (b : List ℤ) : evenCFSignature b = (b.map Int.sign).sum := by rfl

/-- Signature of `[]`. -/
@[simp] theorem evenCFSignature_nil : evenCFSignature [] = 0 := by rfl

/-- Signature of `a :: t`. -/
@[simp] theorem evenCFSignature_cons (a : ℤ) (t : List ℤ) :
    evenCFSignature (a :: t) = Int.sign a + evenCFSignature t := by rfl

/-- Additivity of `evenCFSignature` under list concatenation. -/
@[simp] theorem evenCFSignature_append (b₁ b₂ : List ℤ) :
    evenCFSignature (b₁ ++ b₂) = evenCFSignature b₁ + evenCFSignature b₂ := by
  simp [evenCFSignature_def]

/-- Signature step lemma for appending a single entry. -/
theorem evenCFSignature_append_singleton (b : List ℤ) (a : ℤ) :
    evenCFSignature (b ++ [a]) = evenCFSignature b + Int.sign a := by simp

/-- Negating all entries negates `evenCFSignature`. -/
@[simp] theorem evenCFSignature_map_neg (b : List ℤ) :
    evenCFSignature (b.map (- ·)) = -evenCFSignature b := by
  induction b with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, evenCFSignature_cons, Int.sign_neg, ih]; omega

/-- Reversing the list preserves `evenCFSignature`. -/
@[simp] theorem evenCFSignature_reverse (b : List ℤ) :
    evenCFSignature b.reverse = evenCFSignature b := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, evenCFSignature_append, evenCFSignature_cons,
      evenCFSignature_nil, add_zero, ih]; omega

/-- Number of adjacent pairs `(x, y)` in `b` with `Int.sign x = Int.sign y`. -/
def evenCFSameSignAdj : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if Int.sign x = Int.sign y then 1 else 0) + evenCFSameSignAdj (y :: t)

/-- Same-sign adjacency count for `[]`. -/
@[simp] theorem evenCFSameSignAdj_nil : evenCFSameSignAdj [] = 0 := by rfl

/-- Same-sign adjacency count for `[x]`. -/
@[simp] theorem evenCFSameSignAdj_singleton (x : ℤ) : evenCFSameSignAdj [x] = 0 := by rfl

/-- Same-sign adjacency count for `x :: y :: t`. -/
@[simp] theorem evenCFSameSignAdj_cons_cons (x y : ℤ) (t : List ℤ) :
    evenCFSameSignAdj (x :: y :: t) =
      (if Int.sign x = Int.sign y then 1 else 0) + evenCFSameSignAdj (y :: t) := by rfl

/-- Upper bound `evenCFSameSignAdj b ≤ b.length - 1`. -/
theorem evenCFSameSignAdj_le_length_pred (b : List ℤ) : evenCFSameSignAdj b ≤ b.length - 1 := by
  induction b with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      simp only [evenCFSameSignAdj_cons_cons, List.length_cons] at ih ⊢
      split_ifs <;> omega

private theorem two_mul_length_le_sum_two_natAbs (b : List ℤ) (hb : ∀ x ∈ b, x ≠ 0) :
    2 * b.length ≤ (b.map (fun x ↦ 2 * x.natAbs)).sum := by
  induction b with
  | nil => simp
  | cons x t ih =>
    have hx : 1 ≤ x.natAbs := Int.natAbs_pos.mpr (hb x List.mem_cons_self)
    have ht := ih fun y hy ↦ hb y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Strict upper bound showing that the subtraction in `evenCFCrossing` never truncates on
nonempty nonzero lists. -/
theorem evenCFSameSignAdj_lt_sum_two_natAbs {b : List ℤ} (hne : b ≠ []) (hb : ∀ x ∈ b, x ≠ 0) :
    evenCFSameSignAdj b < (b.map (fun x ↦ 2 * x.natAbs)).sum := by
  have h1 := two_mul_length_le_sum_two_natAbs b hb
  have h2 : 0 < b.length := List.length_pos_of_ne_nil hne
  have h3 := evenCFSameSignAdj_le_length_pred b
  omega

/-- Non-strict bound `evenCFSameSignAdj b ≤ (b.map (fun x ↦ 2 * x.natAbs)).sum` for nonzero
lists. -/
theorem evenCFSameSignAdj_le_sum_two_natAbs {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    evenCFSameSignAdj b ≤ (b.map (fun x ↦ 2 * x.natAbs)).sum := by
  cases b with
  | nil => simp
  | cons a t => exact Nat.le_of_lt (evenCFSameSignAdj_lt_sum_two_natAbs (List.cons_ne_nil _ _) hb)

/-- Appending a single entry increments `evenCFSameSignAdj` by `1` iff the new entry matches the
sign of the previous last entry. -/
theorem evenCFSameSignAdj_append_singleton (b : List ℤ) (hb : b ≠ []) (a : ℤ) :
    evenCFSameSignAdj (b ++ [a]) =
      evenCFSameSignAdj b + (if Int.sign (b.getLast hb) = Int.sign a then 1 else 0) := by
  induction b with
  | nil => exact absurd rfl hb
  | cons x t ih =>
    cases t with
    | nil => simp [List.getLast_singleton]; rfl
    | cons y t' =>
      have hne : y :: t' ≠ [] := List.cons_ne_nil _ _
      rw [show (x :: y :: t').getLast (List.cons_ne_nil _ _) = (y :: t').getLast hne from rfl,
        List.cons_append, List.cons_append, evenCFSameSignAdj_cons_cons,
        evenCFSameSignAdj_cons_cons, ← List.cons_append, ih hne]; omega

/-- Negating all entries preserves `evenCFSameSignAdj`. -/
@[simp] theorem evenCFSameSignAdj_map_neg (b : List ℤ) :
    evenCFSameSignAdj (b.map (- ·)) = evenCFSameSignAdj b := by
  induction b with
  | nil => simp
  | cons x t ih => cases t <;> simp_all

/-- Reversing a list preserves `evenCFSameSignAdj`. -/
@[simp] theorem evenCFSameSignAdj_reverse (b : List ℤ) :
    evenCFSameSignAdj b.reverse = evenCFSameSignAdj b := by
  induction b with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      have hne : (y :: t').reverse ≠ [] := by simp
      rw [List.reverse_cons, evenCFSameSignAdj_append_singleton _ hne,
        show (y :: t').reverse.getLast hne = y by simp, ih, evenCFSameSignAdj_cons_cons]
      by_cases h : Int.sign x = Int.sign y <;> simp [h, Nat.add_comm, eq_comm]

private def evenCFSignChanges : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if Int.sign x = Int.sign y then 0 else 1) + evenCFSignChanges (y :: t)

private theorem evenCFSameSignAdj_add_signChanges (b : List ℤ) (hb : b ≠ []) :
    evenCFSameSignAdj b + evenCFSignChanges b = b.length - 1 := by
  induction b with
  | nil => exact absurd rfl hb
  | cons x t ih =>
    cases t with
    | nil => simp [evenCFSignChanges]
    | cons y t' =>
      have h := ih (List.cons_ne_nil _ _)
      simp only [evenCFSameSignAdj_cons_cons, evenCFSignChanges, List.length_cons] at h ⊢
      split_ifs <;> omega

private theorem sign_eq_one_or_neg_one {x : ℤ} (hx : x ≠ 0) :
    Int.sign x = 1 ∨ Int.sign x = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

private theorem even_signChanges_iff (b : List ℤ) (hb : b ≠ []) (hnz : ∀ x ∈ b, x ≠ 0) :
    Even (evenCFSignChanges b) ↔ Int.sign (b.head hb) = Int.sign (b.getLast hb) := by
  induction b with
  | nil => exact absurd rfl hb
  | cons x t ih =>
    cases t with
    | nil => simp [evenCFSignChanges]
    | cons y t' =>
      have hne : y :: t' ≠ [] := List.cons_ne_nil _ _
      have hnz' : ∀ z ∈ y :: t', z ≠ 0 := fun z hz ↦ hnz z (List.mem_cons_of_mem x hz)
      have hsx := sign_eq_one_or_neg_one (hnz x List.mem_cons_self)
      have hsy := sign_eq_one_or_neg_one (hnz y (List.mem_cons_of_mem x List.mem_cons_self))
      have hsl := sign_eq_one_or_neg_one (hnz' _ (List.getLast_mem hne))
      have hih := ih hne hnz'
      simp only [evenCFSignChanges, List.head_cons, List.getLast_cons hne]
      by_cases hxy : Int.sign x = Int.sign y
      · simp only [hxy, ↓reduceIte, zero_add]; exact hih
      · simp only [hxy, ↓reduceIte]
        rw [Nat.add_comm 1, Nat.even_add_one, hih]
        rcases hsx with h1 | h1 <;> rcases hsy with h2 | h2 <;> rcases hsl with h3 | h3 <;>
          simp [h1, h2, h3] at hxy ⊢

/-- The crossing number of the two-bridge knot encoded by an even continued fraction `b`. -/
def evenCFCrossing (b : List ℤ) : ℕ :=
  (b.map (fun x ↦ 2 * x.natAbs)).sum - evenCFSameSignAdj b

/-- Definitional unfolding of `evenCFCrossing`. -/
theorem evenCFCrossing_def (b : List ℤ) :
    evenCFCrossing b = (b.map (fun x ↦ 2 * x.natAbs)).sum - evenCFSameSignAdj b := by rfl

/-- Crossing number of `[]`. -/
@[simp] theorem evenCFCrossing_nil : evenCFCrossing [] = 0 := by rfl

/-- Crossing number of `[a]`. -/
@[simp] theorem evenCFCrossing_singleton (a : ℤ) : evenCFCrossing [a] = 2 * a.natAbs := by
  simp [evenCFCrossing_def]

/-- Cons-cons recurrence for `evenCFCrossing` on nonzero lists. -/
theorem evenCFCrossing_cons_cons {x y : ℤ} {t : List ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : ∀ z ∈ t, z ≠ 0) :
    evenCFCrossing (x :: y :: t) =
      2 * x.natAbs + evenCFCrossing (y :: t) - (if Int.sign x = Int.sign y then 1 else 0) := by
  have hle : evenCFSameSignAdj (y :: t) ≤ ((y :: t).map (fun z ↦ 2 * z.natAbs)).sum :=
    evenCFSameSignAdj_le_sum_two_natAbs fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hy
      · exact ht z hz'
  have hxpos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
  rw [evenCFCrossing_def, evenCFCrossing_def, List.map_cons, List.sum_cons,
    evenCFSameSignAdj_cons_cons]
  split_ifs <;> omega

/-- Step lemma for appending a nonzero entry to a nonempty nonzero list. -/
theorem evenCFCrossing_append_singleton {b : List ℤ} (hb : b ≠ []) (hb0 : ∀ x ∈ b, x ≠ 0)
    {a : ℤ} (ha : a ≠ 0) :
    evenCFCrossing (b ++ [a]) =
      evenCFCrossing b + 2 * a.natAbs -
        (if Int.sign (b.getLast hb) = Int.sign a then 1 else 0) := by
  have hle := evenCFSameSignAdj_le_sum_two_natAbs hb0
  have hapos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  simp only [evenCFCrossing_def, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, evenCFSameSignAdj_append_singleton b hb a]
  split_ifs <;> omega

/-- Negating all entries preserves `evenCFCrossing`. -/
@[simp] theorem evenCFCrossing_map_neg (b : List ℤ) :
    evenCFCrossing (b.map (- ·)) = evenCFCrossing b := by
  simp only [evenCFCrossing_def, List.map_map, evenCFSameSignAdj_map_neg]
  congr 1; congr 1; ext x; simp

/-- Reversing the list preserves `evenCFCrossing`. -/
@[simp] theorem evenCFCrossing_reverse (b : List ℤ) :
    evenCFCrossing b.reverse = evenCFCrossing b := by
  simp only [evenCFCrossing_def, List.map_reverse, List.sum_reverse, evenCFSameSignAdj_reverse]

private theorem even_sum_two_natAbs (b : List ℤ) : Even (b.map (fun x ↦ 2 * x.natAbs)).sum := by
  induction b with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact (even_two_mul a.natAbs).add ih

/-- For a positive-head even continued fraction `b`, `evenCFCrossing b` is odd iff the last entry
of `b` is positive. -/
theorem odd_evenCFCrossing_iff_getLast_pos {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    Odd (evenCFCrossing b) ↔ 0 < b.getLast hb.ne_nil := by
  have hle := evenCFSameSignAdj_le_sum_two_natAbs hb.1.2.2
  have hpar_cross : Odd (evenCFCrossing b) ↔ Odd (evenCFSameSignAdj b) := by
    rw [evenCFCrossing_def]
    rcases even_sum_two_natAbs b with ⟨m, hm⟩
    rw [hm] at hle ⊢
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨m - k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨m - k - 1, by omega⟩⟩
  have hadd := evenCFSameSignAdj_add_signChanges b hb.ne_nil
  have hlen_pos : 0 < b.length := List.length_pos_of_ne_nil hb.ne_nil
  have hpar_adj : Odd (evenCFSameSignAdj b) ↔ Even (evenCFSignChanges b) := by
    rcases hb.even_length with ⟨g, hg⟩
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨g - k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨g - k - 1, by omega⟩⟩
  rw [hpar_cross, hpar_adj, even_signChanges_iff b hb.ne_nil hb.1.2.2,
    Int.sign_eq_one_of_pos hb.head_pos]
  constructor
  · intro h; by_contra hle0
    have hneg : b.getLast hb.ne_nil < 0 := lt_of_le_of_ne (not_lt.mp hle0) hb.getLast_ne_zero
    rw [Int.sign_eq_neg_one_of_neg hneg] at h; omega
  · intro hpos; exact (Int.sign_eq_one_of_pos hpos).symm

/-- For a positive-head even continued fraction `b`, `evenCFCrossing b` is even iff the last entry
of `b` is negative. -/
theorem even_evenCFCrossing_iff_getLast_neg {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    Even (evenCFCrossing b) ↔ b.getLast hb.ne_nil < 0 := by
  rw [← Nat.not_odd_iff_even, odd_evenCFCrossing_iff_getLast_pos hb, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h hb.getLast_ne_zero, le_of_lt⟩

/-! ### 2. Reversal Involution on Positive-Head Even Continued Fractions -/

/-- Canonical reversal involution on positive-head even continued fractions: reverse `b` if its
last entry is positive, and negate and reverse `b` otherwise. -/
def evenCFRev (b : List ℤ) : List ℤ :=
  if 0 < b.getLastD 0 then b.reverse else (b.map (- ·)).reverse

/-- Definitional unfolding of `evenCFRev`. -/
theorem evenCFRev_def (b : List ℤ) :
    evenCFRev b = if 0 < b.getLastD 0 then b.reverse else (b.map (- ·)).reverse := by rfl

private theorem getLastD_eq_getLast {b : List ℤ} (hb : b ≠ []) : b.getLastD 0 = b.getLast hb := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hb, Option.getD_some]

/-- `evenCFRev` preserves positive-head even continued fractions. -/
theorem isPosHeadEvenCF_evenCFRev {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    IsPosHeadEvenCF (evenCFRev b) := by
  rw [evenCFRev_def, getLastD_eq_getLast hb.ne_nil]
  split_ifs with hlast
  · have hne : b.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hb.ne_nil
    refine ⟨⟨by simpa using hb.even_length, hne, fun x hx ↦
      hb.mem_ne_zero (List.mem_reverse.mp hx)⟩, hne, by simpa [List.head_reverse] using hlast⟩
  · have hne : (b.map (- ·)).reverse ≠ [] := by simp [hb.ne_nil]
    have hneg : b.getLast hb.ne_nil < 0 := lt_of_le_of_ne (not_lt.mp hlast) hb.getLast_ne_zero
    refine ⟨⟨by simpa using hb.even_length, hne, ?_⟩, hne, ?_⟩
    · intro x hx
      rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, hy, rfl⟩
      exact neg_ne_zero.mpr (hb.mem_ne_zero hy)
    · rw [List.head_reverse, List.getLast_map]; omega

/-- `evenCFRev` is an involution on positive-head even continued fractions. -/
theorem evenCFRev_evenCFRev {b : List ℤ} (hb : IsPosHeadEvenCF b) :
    evenCFRev (evenCFRev b) = b := by
  by_cases hlast : 0 < b.getLast hb.ne_nil
  · have h1 : evenCFRev b = b.reverse := by
      rw [evenCFRev_def, getLastD_eq_getLast hb.ne_nil,
        ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
    have hne : b.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hb.ne_nil
    have hlast_rev : 0 < b.reverse.getLast hne := by simpa [List.getLast_reverse] using hb.head_pos
    rw [h1, evenCFRev_def, getLastD_eq_getLast hne,
      ite_eq_left_iff.mpr fun h ↦ absurd hlast_rev h, List.reverse_reverse]
  · have h1 : evenCFRev b = (b.map (- ·)).reverse := by
      rw [evenCFRev_def, getLastD_eq_getLast hb.ne_nil,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
    have hne : (b.map (- ·)).reverse ≠ [] := by simp [hb.ne_nil]
    have hlast_mr : ¬ 0 < (b.map (- ·)).reverse.getLast hne := by
      rw [List.getLast_reverse, List.head_map]; have := hb.head_pos; omega
    rw [h1, evenCFRev_def, getLastD_eq_getLast hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlast_mr, ← List.map_reverse,
      List.reverse_reverse, List.map_map]
    have hnegneg : ((- ·) ∘ (- ·) : ℤ → ℤ) = id := by ext x; simp
    rw [hnegneg, List.map_id]

/-- `evenCFRev` preserves the crossing number. -/
theorem evenCFCrossing_evenCFRev (b : List ℤ) :
    evenCFCrossing (evenCFRev b) = evenCFCrossing b := by
  rw [evenCFRev_def]; split_ifs <;> simp

/-- For odd crossing number, `evenCFRev` preserves `evenCFSignature`. -/
theorem evenCFSignature_evenCFRev_of_odd {b : List ℤ} (hb : IsPosHeadEvenCF b)
    (hodd : Odd (evenCFCrossing b)) : evenCFSignature (evenCFRev b) = evenCFSignature b := by
  have hpos : 0 < b.getLast hb.ne_nil := (odd_evenCFCrossing_iff_getLast_pos hb).mp hodd
  rw [evenCFRev_def, getLastD_eq_getLast hb.ne_nil]; simp [hpos]

/-- For even crossing number, `evenCFRev` negates `evenCFSignature`. -/
theorem evenCFSignature_evenCFRev_of_even {b : List ℤ} (hb : IsPosHeadEvenCF b)
    (heven : Even (evenCFCrossing b)) : evenCFSignature (evenCFRev b) = -evenCFSignature b := by
  have hneg : b.getLast hb.ne_nil < 0 := (even_evenCFCrossing_iff_getLast_neg hb).mp heven
  have hnot : ¬ 0 < b.getLast hb.ne_nil := not_lt.mpr (le_of_lt hneg)
  rw [evenCFRev_def, getLastD_eq_getLast hb.ne_nil]; simp [hnot]

/-- Any fixed point (`evenCFRev b = b`) with even crossing number has vanishing signature. -/
theorem evenCFSignature_eq_zero_of_evenCFRev_eq_of_even {b : List ℤ} (hb : IsPosHeadEvenCF b)
    (heven : Even (evenCFCrossing b)) (hfix : evenCFRev b = b) : evenCFSignature b = 0 := by
  have h := evenCFSignature_evenCFRev_of_even hb heven; rw [hfix] at h; omega

/-! ### 3. Plumbed Seifert Matrix and Sylvester Congruence Signature Theorem -/

/-- The plumbed Seifert matrix associated with an even continued fraction `b : List ℤ`. -/
def evenCFSeifertMatrix (b : List ℤ) : Matrix (Fin b.length) (Fin b.length) ℤ :=
  Matrix.of fun i j ↦
    if i = j then b[i]
    else if i.val + 1 = j.val ∧ Even i.val then 1
    else if j.val + 1 = i.val ∧ Odd j.val then 1
    else 0

/-- Definitional unfolding of `evenCFSeifertMatrix`. -/
theorem evenCFSeifertMatrix_def (b : List ℤ) :
    evenCFSeifertMatrix b = Matrix.of fun i j ↦
      if i = j then b[i]
      else if i.val + 1 = j.val ∧ Even i.val then 1
      else if j.val + 1 = i.val ∧ Odd j.val then 1
      else 0 := by rfl

/-- Entrywise formula for `evenCFSeifertMatrix`. -/
@[simp] theorem evenCFSeifertMatrix_apply (b : List ℤ) (i j : Fin b.length) :
    evenCFSeifertMatrix b i j =
      if i = j then b[i]
      else if i.val + 1 = j.val ∧ Even i.val then 1
      else if j.val + 1 = i.val ∧ Odd j.val then 1
      else 0 := by rfl

/-- Symmetric tridiagonal matrix with diagonal `d` and superdiagonal and subdiagonal `1`. -/
def symTridiag {R : Type*} [Zero R] [One R] {n : ℕ} (d : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then d i else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Definitional unfolding of `symTridiag`. -/
theorem symTridiag_def {R : Type*} [Zero R] [One R] {n : ℕ} (d : Fin n → R) :
    symTridiag d = Matrix.of fun i j ↦
      if i = j then d i
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 := by rfl

/-- Entrywise formula for `symTridiag`. -/
@[simp]
theorem symTridiag_apply {R : Type*} [Zero R] [One R] {n : ℕ} (d : Fin n → R) (i j : Fin n) :
    symTridiag d i j =
      if i = j then d i
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 := by rfl

/-- Mapping a ring homomorphism across `symTridiag` maps the diagonal entries. -/
theorem map_symTridiag {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (d : Fin n → R) : (symTridiag d).map f = symTridiag (fun i ↦ f (d i)) := by
  ext i j; simp only [Matrix.map_apply, symTridiag_apply]; split_ifs <;> simp

/-- Entrywise formula for `evenCFSeifertMatrix b - (evenCFSeifertMatrix b)ᵀ`. -/
theorem evenCFSeifertMatrix_sub_transpose (b : List ℤ) (i j : Fin b.length) :
    (evenCFSeifertMatrix b - (evenCFSeifertMatrix b)ᵀ) i j =
      if i.val + 1 = j.val then (if Even i.val then 1 else -1)
      else if j.val + 1 = i.val then (if Even j.val then -1 else 1)
      else 0 := by
  simp only [Matrix.sub_apply, Matrix.transpose_apply, evenCFSeifertMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ j.val + 1 = i.val := by omega
      by_cases he : Even i.val
      · simp [hij, hji, h1, h2, he, Nat.not_odd_iff_even.mpr he]
      · simp [hij, hji, h1, h2, he, Nat.not_even_iff_odd.mp he]
    · by_cases h2 : j.val + 1 = i.val
      · by_cases he : Even j.val
        · simp [hij, hji, h1, h2, he, Nat.not_odd_iff_even.mpr he]
        · simp [hij, hji, h1, h2, he, Nat.not_even_iff_odd.mp he]
      · simp [hij, hji, h1, h2]

private def skewAltTridiag (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then (if Even i.val then 1 else -1)
    else if j.val + 1 = i.val then (if Even j.val then -1 else 1)
    else 0

private theorem det_skewAltTridiag_two_mul (g : ℕ) : (skewAltTridiag (2 * g)).det = 1 := by
  induction g with
  | zero => have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty; exact Matrix.det_isEmpty
  | succ g ih =>
    let e : Fin 2 ⊕ Fin (2 * g) ≃ Fin (2 * (g + 1)) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨j.val + 2, by omega⟩)
        invFun := fun k ↦ if h : k.val < 2 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val -
            2, by omega⟩
        left_inv := fun | Sum.inl i => by simp [i.isLt]
                        | Sum.inr j => by simp [show ¬ j.val + 2 < 2 by omega]
        right_inv := fun k ↦ by
          by_cases h : k.val < 2; · simp [h]
          ext; simp only [h, ↓reduceDIte, Sum.elim_inr]; omega }
    let J₁ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin (2 * g)) ℤ := .of fun i j ↦ if i = 1 ∧ j.val = 0 then -1 else 0
    let A' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := skewAltTridiag (2 * g)
    have hmod1 : 1 % (2 * (g + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
    have hsub : (skewAltTridiag (2 * (g + 1))).submatrix e e = .fromBlocks J₁ B (-Bᵀ) A' := by
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [e, J₁, skewAltTridiag, Nat.even_iff, hmod1]
      · fin_cases i; · simp [e, B, skewAltTridiag]
        by_cases hj : j.val = 0 <;> simp [e, B, skewAltTridiag, hj, Nat.even_iff, hmod1]
      · fin_cases j; · simp [e, B, skewAltTridiag, Function.swap]
        by_cases hi : i.val = 0 <;>
          simp [e, B, skewAltTridiag, hi, Nat.even_iff, hmod1, Function.swap]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, A', skewAltTridiag,
          Equiv.coe_fn_mk, Sum.elim_inr, Matrix.of_apply]
        have h1 : (i.val + 2 + 1 = j.val + 2) ↔ (i.val + 1 = j.val) := by omega
        have h2 : (j.val + 2 + 1 = i.val + 2) ↔ (j.val + 1 = i.val) := by omega
        simp only [h1, h2, show Even (i.val + 2) ↔ Even i.val by simp [Nat.even_add],
          show Even (j.val + 2) ↔ Even j.val by simp [Nat.even_add]]
    let X : Matrix (Fin (2 * g)) (Fin 2) ℤ := .of fun i j ↦ if i.val = 0 ∧ j = 0 then -1 else 0
    let P : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) ℤ := Matrix.fromBlocks 1 0 X 1
    have hXJ : X * J₁ = Bᵀ := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, X, J₁, B, Matrix.transpose_apply,
        Matrix.of_apply]; fin_cases j <;> by_cases hi : i.val = 0 <;> simp [hi]
    have hJX : J₁ * Xᵀ = -B := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, X, J₁, B, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      fin_cases i <;> by_cases hj : j.val = 0 <;> simp [hj]
    have hXB : X * B = 0 := by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, X, B]
    have hcongr : P * Matrix.fromBlocks J₁ B (-Bᵀ) A' * Pᵀ = Matrix.fromBlocks J₁ 0 0 A' := by
      have hPT : Pᵀ = Matrix.fromBlocks 1 Xᵀ 0 1 := by simp [P, Matrix.fromBlocks_transpose]
      rw [hPT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hXJ, hJX, hXB]
    have hdet_sub : (Matrix.fromBlocks J₁ B (-Bᵀ) A').det = 1 := by
      have h1 := congrArg Matrix.det hcongr
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, show P.det = 1 by simp [P],
        one_mul, mul_one, Matrix.det_fromBlocks_zero₂₁,
        show J₁.det = 1 by simp [J₁, Matrix.det_fin_two], ih, mul_one] at h1; exact h1
    have hdet_eq : ((skewAltTridiag (2 * (g + 1))).submatrix e e).det =
        (skewAltTridiag (2 * (g + 1))).det :=
      Matrix.det_reindex_self e.symm (skewAltTridiag (2 * (g + 1)))
    rw [← hdet_eq, hsub, hdet_sub]

/-- For every list `b` of even length, `evenCFSeifertMatrix b` is a knot Seifert matrix. -/
theorem isKnotSeifertMatrix_evenCFSeifertMatrix {b : List ℤ} (hb : Even b.length) :
    TauCeti.KnotTheory.IsKnotSeifertMatrix (evenCFSeifertMatrix b) := by
  rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff]
  have hmat : evenCFSeifertMatrix b - (evenCFSeifertMatrix b)ᵀ = skewAltTridiag b.length := by
    ext i j; exact evenCFSeifertMatrix_sub_transpose b i j
  rw [hmat]
  rcases hb with ⟨g, hg⟩
  let e : Fin b.length ≃ Fin (2 * g) := finCongr (by omega)
  have hsub : (skewAltTridiag (2 * g)).submatrix e e = skewAltTridiag b.length := by
    ext i j; simp [skewAltTridiag, e]
  have hdet_eq : ((skewAltTridiag (2 * g)).submatrix e e).det = (skewAltTridiag (2 * g)).det :=
    Matrix.det_reindex_self e.symm (skewAltTridiag (2 * g))
  rw [← hsub, hdet_eq, det_skewAltTridiag_two_mul]

/-- The symmetrization `V + Vᵀ` of `evenCFSeifertMatrix b` is the symmetric tridiagonal matrix
with diagonal `2 * b[i]` and unit off-diagonal entries. -/
theorem evenCFSeifertMatrix_add_transpose (b : List ℤ) :
    evenCFSeifertMatrix b + (evenCFSeifertMatrix b)ᵀ =
      symTridiag (fun i : Fin b.length ↦ 2 * b[i]) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, evenCFSeifertMatrix_apply, symTridiag_apply]
  by_cases hij : i = j
  · subst hij; simp [two_mul]
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ j.val + 1 = i.val := by omega
      by_cases he : Even i.val
      · simp [hij, hji, h1, h2, he, Nat.not_odd_iff_even.mpr he]
      · simp [hij, hji, h1, h2, he, Nat.not_even_iff_odd.mp he]
    · by_cases h2 : j.val + 1 = i.val
      · by_cases he : Even j.val
        · simp [hij, hji, h1, h2, he, Nat.not_odd_iff_even.mpr he]
        · simp [hij, hji, h1, h2, he, Nat.not_even_iff_odd.mp he]
      · simp [hij, hji, h1, h2]

/-- Sylvester congruence signature formula for diagonally dominant symmetric tridiagonal matrices
over any ordered field `𝕜`. -/
theorem signature_symTridiag {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (d : Fin n → 𝕜)
    (hd : ∀ i : Fin n, (i.val = 0 → 1 < |d i|) ∧ (i.val ≠ 0 → 2 ≤ |d i|)) :
    Matrix.signature (symTridiag d) = ∑ i : Fin n, if 0 < d i then (1 : ℤ) else -1 := by
  induction n with
  | zero => simp [Matrix.signature_of_isEmpty]
  | succ m ih =>
    cases m with
    | zero =>
      have hdiag : symTridiag d = Matrix.diagonal d := by ext i j; fin_cases i; fin_cases j; simp
      rw [hdiag, Matrix.signature_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgt : 1 < |d i| := (hd i).1 (Fin.eq_zero i ▸ rfl)
      have hne : d i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
      by_cases hpos : 0 < d i
      · simp [hpos]
      · simp [hpos, lt_of_le_of_ne (not_lt.mp hpos) hne]
    | succ k =>
      let e : Fin 1 ⊕ Fin (k + 1) ≃ Fin (k + 2) :=
        { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
          invFun := Fin.cases (Sum.inl 0) Sum.inr
          left_inv := fun | Sum.inl i => by fin_cases i; rfl
                          | Sum.inr _ => rfl
          right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      let A : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ d 0
      let B : Matrix (Fin 1) (Fin (k + 1)) 𝕜 := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      let C : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := symTridiag (fun j ↦ d j.succ)
      have hsub : (symTridiag d).submatrix e e = Matrix.fromBlocks A B Bᵀ C := by
        ext (i | i) (j | j)
        · fin_cases i; fin_cases j; simp [e, A]
        · fin_cases i
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, B, symTridiag_apply,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Fin.val_zero,
            Fin.val_succ, zero_add]
          by_cases hj : j = 0
          · subst hj; simp
          · simp [hj, (Fin.succ_ne_zero j).symm]
        · fin_cases j
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, B, symTridiag_apply,
            Matrix.transpose_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply,
            Fin.val_zero, Fin.val_succ, zero_add]
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi, Fin.succ_ne_zero i]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, C, symTridiag_apply,
            Equiv.coe_fn_mk, Sum.elim_inr, Fin.succ_inj, Fin.val_succ]
          have h1 : (i.val + 1 + 1 = j.val + 1) ↔ (i.val + 1 = j.val) := by omega
          have h2 : (j.val + 1 + 1 = i.val + 1) ↔ (j.val + 1 = i.val) := by omega
          simp only [h1, h2]
      have hd0_gt : 1 < |d 0| := (hd 0).1 rfl
      have hd0_ne : d 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hd0_gt; linarith
      let c : 𝕜 := (d 0)⁻¹
      let X : Matrix (Fin (k + 1)) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then -c else 0
      let P : Matrix (Fin 1 ⊕ Fin (k + 1)) (Fin 1 ⊕ Fin (k + 1)) 𝕜 := Matrix.fromBlocks 1 0 X 1
      let d' : Fin (k + 1) → 𝕜 := fun j ↦ if j = 0 then d 1 - c else d j.succ
      have hXA : X * A + Bᵀ = 0 := by
        ext i j; fin_cases j
        simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
          Matrix.zero_apply, X, A, B, Matrix.of_apply]
        by_cases hi : i = 0 <;> simp [hi, c, inv_mul_cancel₀ hd0_ne]
      have hAX : A * Xᵀ + B = 0 := by
        ext i j; fin_cases i
        simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
          Matrix.zero_apply, X, A, B, Matrix.of_apply]
        by_cases hj : j = 0 <;> simp [hj, c, mul_inv_cancel₀ hd0_ne]
      have hXB : X * B + C = symTridiag d' := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, X, B, C,
          symTridiag_apply, Matrix.of_apply, d']
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = 0
          · subst hi; simp [show (0 : Fin (k + 1)).succ = 1 from rfl, sub_eq_neg_add]
          · simp [hi]
        · by_cases hi : i = 0
          · subst hi; simp [hij, Ne.symm hij]
          · simp [hi, hij]
      have hcongr : P * Matrix.fromBlocks A B Bᵀ C * Pᵀ =
          Matrix.fromBlocks A 0 0 (symTridiag d') := by
        have hPT : Pᵀ = Matrix.fromBlocks 1 Xᵀ 0 1 := by simp [P, Matrix.fromBlocks_transpose]
        rw [hPT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hXA, hAX, hXB]
      have hdetP : IsUnit P.det := by simp [P]
      have hc_lt : |c| < 1 := by simpa [c, abs_inv] using inv_lt_one_of_one_lt₀ hd0_gt
      have hd1_ge : 2 ≤ |d 1| := (hd 1).2 (by simp)
      have hd0'_props : 1 < |d' 0| ∧ (0 < d' 0 ↔ 0 < d 1) := by
        have hcb : -1 < c ∧ c < 1 := abs_lt.mp hc_lt
        simp only [d', ↓reduceIte]
        by_cases h1 : 0 < d 1
        · have h1ge : 2 ≤ d 1 := by rwa [abs_of_pos h1] at hd1_ge
          have hpos' : 1 < d 1 - c := by linarith
          refine ⟨by rwa [abs_of_pos (by linarith)], by simp [h1, (by linarith : 0 < d 1 - c)]⟩
        · have h1le : d 1 ≤ -2 := by
            have habs : |d 1| = -d 1 := abs_of_nonpos (not_lt.mp h1); linarith
          have habs' : 1 < |d 1 - c| := by rw [abs_of_neg (by linarith)]; linarith
          refine ⟨habs', by simp [h1, (by linarith : ¬ 0 < d 1 - c)]⟩
      have hd' : ∀ j : Fin (k + 1), (j.val = 0 → 1 < |d' j|) ∧ (j.val ≠ 0 → 2 ≤ |d' j|) := by
        intro j
        refine ⟨fun hj0 ↦ by have hj : j = 0 := Fin.ext hj0; subst hj; exact hd0'_props.1,
          fun hjne ↦ ?_⟩
        have hj : j ≠ 0 := fun h ↦ hjne (congrArg Fin.val h)
        simp only [d', hj, ↓reduceIte]; exact (hd j.succ).2 (by simp)
      have hsig_eq : Matrix.signature (symTridiag d) =
          Matrix.signature A + Matrix.signature (symTridiag d') := by
        rw [← Matrix.signature_submatrix_equiv_self e.symm (symTridiag d)]
        simp only [Equiv.symm_symm]
        rw [hsub, ← Matrix.signature_congr hdetP, hcongr, Matrix.signature_fromBlocks_zero]
      have hsigA : Matrix.signature A = if 0 < d 0 then (1 : ℤ) else -1 := by
        have hAdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ d 0) := by
          ext i j; fin_cases i; fin_cases j; simp [A]
        rw [hAdiag, Matrix.signature_diagonal, Fin.sum_univ_one]
        by_cases h0 : 0 < d 0
        · simp [h0]
        · simp [h0, lt_of_le_of_ne (not_lt.mp h0) hd0_ne]
      rw [hsig_eq, hsigA, ih d' hd',
        Fin.sum_univ_succ (f := fun i ↦ if 0 < d i then (1 : ℤ) else -1)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = 0
      · subst hj; rw [show (0 : Fin (k + 1)).succ = 1 from rfl]; simp [hd0'_props.2]
      · simp [d', hj]

/-- The signature of the plumbed Seifert matrix of any nonzero list `b : List ℤ` over any ordered
field `𝕜` equals `evenCFSignature b`. -/
theorem signature_evenCFSeifertMatrix {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    Matrix.signature ((evenCFSeifertMatrix b).map (Int.cast : ℤ → 𝕜)) = evenCFSignature b := by
  rw [← Matrix.signature_add_transpose]
  have hmap : (evenCFSeifertMatrix b).map (Int.cast : ℤ → 𝕜) +
      ((evenCFSeifertMatrix b).map (Int.cast : ℤ → 𝕜))ᵀ =
      symTridiag (fun i : Fin b.length ↦ (2 * b[i] : 𝕜)) := by
    have h := map_symTridiag (Int.castRingHom 𝕜) (fun i : Fin b.length ↦ 2 * b[i])
    rw [← evenCFSeifertMatrix_add_transpose b] at h
    simpa [Matrix.map_add, Matrix.transpose_map] using h
  rw [hmap, signature_symTridiag]
  · have hsum : (∑ i : Fin b.length, if 0 < (2 * b[i] : 𝕜) then (1 : ℤ) else -1) =
        ∑ i : Fin b.length, Int.sign b[i] := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : b[i] ≠ 0 := hb b[i] (List.getElem_mem i.isLt)
      rcases lt_or_gt_of_ne hbi with hneg | hpos
      · have hkneg : (b[i] : 𝕜) < 0 := by exact_mod_cast hneg
        have hnot : ¬ (0 : 𝕜) < (2 * b[i] : 𝕜) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Int.sign_eq_neg_one_of_neg hneg]
      · have hkpos : (0 : 𝕜) < (b[i] : 𝕜) := by exact_mod_cast hpos
        have hpos' : (0 : 𝕜) < (2 * b[i] : 𝕜) := by linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos' h, Int.sign_eq_one_of_pos hpos]
    rw [hsum, evenCFSignature_def, ← List.sum_ofFn (f := fun i : Fin b.length ↦ Int.sign b[i])]
    congr 1; apply List.ext_getElem <;> simp
  · intro i
    have hbi : b[i] ≠ 0 := hb b[i] (List.getElem_mem i.isLt)
    have habs : (2 : 𝕜) ≤ |(2 * b[i] : 𝕜)| := by
      have h1 : (1 : ℤ) ≤ |b[i]| := Int.one_le_abs hbi
      have h2 : (2 : ℤ) ≤ |2 * b[i]| := by
        rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]; omega
      have h2' : ((2 : ℤ) : 𝕜) ≤ ((|2 * b[i]| : ℤ) : 𝕜) := by exact_mod_cast h2
      simpa [Int.cast_abs] using h2'
    exact ⟨fun _ ↦ by linarith, fun _ ↦ habs⟩

/-! ### 4. Continuants, Knot Determinant, Schubert Parameters, and Crossing Sum -/

/-- Recursive continuant `(p, q)` evaluating `2*b_0 - 1/(2*b_1 - …)` with base `(1, 0)`. -/
def evenCFContinuant : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | a :: t => let pq := evenCFContinuant t; (2 * a * pq.1 - pq.2, pq.1)

/-- Continuant of `[]`. -/
@[simp] theorem evenCFContinuant_nil : evenCFContinuant [] = (1, 0) := by rfl

/-- Continuant of `a :: t`. -/
@[simp] theorem evenCFContinuant_cons (a : ℤ) (t : List ℤ) :
    evenCFContinuant (a :: t) =
      (2 * a * (evenCFContinuant t).1 - (evenCFContinuant t).2, (evenCFContinuant t).1) := by rfl

/-- Three-term determinant recurrence for `symTridiag` over any commutative ring. -/
theorem det_symTridiag_succ_succ {R : Type*} [CommRing R] {n : ℕ} (d : Fin (n + 2) → R) :
    (symTridiag d).det =
      d 0 * (symTridiag (fun i ↦ d i.succ)).det - (symTridiag (fun i ↦ d i.succ.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ j : Fin n, (-1 : R) ^ (j.succ.succ : ℕ) * symTridiag d 0 j.succ.succ *
      ((symTridiag d).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : symTridiag d 0 j.succ.succ = 0 := by
      have hne : (0 : Fin (n + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
      rw [symTridiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp
    rw [h0, mul_zero, zero_mul]
  rw [htail, add_zero]
  have hsub0 : (symTridiag d).submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      symTridiag (fun i ↦ d i.succ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, symTridiag_apply, Fin.succ_inj,
      Fin.val_succ]
    have h1 : (i.val + 1 + 1 = j.val + 1) ↔ (i.val + 1 = j.val) := by omega
    have h2 : (j.val + 1 + 1 = i.val + 1) ↔ (j.val + 1 = i.val) := by omega
    simp only [h1, h2]
  have hdet1 : ((symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      (symTridiag (fun i ↦ d i.succ.succ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail1 : ∑ i : Fin n, (-1 : R) ^ (i.succ : ℕ) *
        (symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove i.succ 0 *
        (((symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix
          i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : (symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove i.succ 0 = 0 := by
        have hs0 : (1 : Fin (n + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
        rw [Matrix.submatrix_apply, hs0, symTridiag_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero _)]
        simp
      rw [h0, mul_zero, zero_mul]
    rw [htail1, add_zero]
    have hentry : (symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove 0 0 = 1 := by
      have hs0 : (1 : Fin (n + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
      rw [Matrix.submatrix_apply, hs0, symTridiag_apply]; simp
    have hsub1 : ((symTridiag d).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix
        (0 : Fin (n + 1)).succAbove Fin.succ = symTridiag (fun i ↦ d i.succ.succ) := by
      ext i j
      have hs : (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := by
        simp [Fin.succAbove, Fin.lt_def]
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hs, symTridiag_apply, Fin.succ_inj,
        Fin.val_succ]
      have h1 : (i.val + 1 + 1 + 1 = j.val + 1 + 1) ↔ (i.val + 1 = j.val) := by omega
      have h2 : (j.val + 1 + 1 + 1 = i.val + 1 + 1) ↔ (j.val + 1 = i.val) := by omega
      simp only [h1, h2]
    rw [hentry, hsub1]; simp
  have hentry0 : symTridiag d 0 0 = d 0 := by simp
  have hentry1 : symTridiag d 0 (0 : Fin (n + 1)).succ = 1 := by simp
  rw [hentry0, hentry1, hsub0, show (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) from rfl, hdet1]
  simp [sub_eq_add_neg]

/-- The determinant of `V + Vᵀ` for `evenCFSeifertMatrix b` equals `(evenCFContinuant b).1`. -/
theorem det_symTridiag_eq_evenCFContinuant (b : List ℤ) :
    (evenCFSeifertMatrix b + (evenCFSeifertMatrix b)ᵀ).det = (evenCFContinuant b).1 := by
  rw [evenCFSeifertMatrix_add_transpose]
  match b with
  | [] => have : IsEmpty (Fin (([] : List ℤ).length)) := Fin.isEmpty; exact Matrix.det_isEmpty
  | [a] => simp
  | a :: c :: t =>
    have h1 := det_symTridiag_eq_evenCFContinuant (c :: t)
    have h2 := det_symTridiag_eq_evenCFContinuant t
    rw [evenCFSeifertMatrix_add_transpose] at h1 h2
    have hrec := det_symTridiag_succ_succ (fun i : Fin (t.length + 2) ↦ 2 * (a :: c :: t)[i])
    change (symTridiag (fun i : Fin (t.length + 2) ↦ 2 * (a :: c :: t)[i])).det = _
    rw [hrec]
    change 2 * a * (symTridiag (fun i : Fin (c :: t).length ↦ 2 * (c :: t)[i])).det -
      (symTridiag (fun i : Fin t.length ↦ 2 * t[i])).det = _
    rw [h1, h2]; simp

/-- The knot determinant of `evenCFSeifertMatrix b` equals `|(evenCFContinuant b).1|`. -/
theorem knotDeterminant_evenCFSeifertMatrix (b : List ℤ) :
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix b) = (evenCFContinuant b).1.natAbs := by
  rw [TauCeti.KnotTheory.knotDeterminant_eq_natAbs_det_add_transpose,
    det_symTridiag_eq_evenCFContinuant]

/-- Strict dominance `|q| < |p|` for `(p, q) = evenCFContinuant b` on any nonzero list `b`. -/
theorem evenCFContinuant_snd_natAbs_lt_fst {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    (evenCFContinuant b).2.natAbs < (evenCFContinuant b).1.natAbs := by
  induction b with
  | nil => simp
  | cons a t ih =>
    have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (hb a List.mem_cons_self)
    have hlt := ih fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    simp only [evenCFContinuant_cons]
    have hmul : 2 * (evenCFContinuant t).1.natAbs ≤ (2 * a * (evenCFContinuant t).1).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ ha1)
    have htri := Int.natAbs_add_le (2 * a * (evenCFContinuant t).1 - (evenCFContinuant t).2)
      (evenCFContinuant t).2
    simp only [sub_add_cancel] at htri; omega

/-- The continuant entries `(p, q)` are coprime for every list `b : List ℤ`. -/
theorem evenCFContinuant_coprime (b : List ℤ) :
    Nat.Coprime (evenCFContinuant b).1.natAbs (evenCFContinuant b).2.natAbs := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [evenCFContinuant_cons]
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def,
      show 2 * a * (evenCFContinuant t).1 - (evenCFContinuant t).2 =
        -(evenCFContinuant t).2 + (2 * a) * (evenCFContinuant t).1 by ring,
      Int.gcd_add_mul_right_left, Int.neg_gcd, Int.gcd_comm, Int.gcd_def,
      ← Nat.coprime_iff_gcd_eq_one]
    exact ih

/-- Parity of `(p, q) = evenCFContinuant b`. -/
theorem evenCFContinuant_parity (b : List ℤ) :
    (Even b.length → Odd (evenCFContinuant b).1 ∧ Even (evenCFContinuant b).2) ∧
    (Odd b.length → Even (evenCFContinuant b).1 ∧ Odd (evenCFContinuant b).2) := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, evenCFContinuant_cons]
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · rcases ih.2 (by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev) with ⟨hp, ⟨k, hk⟩⟩
      exact ⟨⟨a * (evenCFContinuant t).1 - k - 1, by linarith⟩, hp⟩
    · rcases ih.1 (by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd) with ⟨hp, ⟨k, hk⟩⟩
      exact ⟨⟨a * (evenCFContinuant t).1 - k, by linarith⟩, hp⟩

/-- For any cons list `a :: t` of nonzero integers, `p * q` has the exact same sign as `a`. -/
theorem evenCFContinuant_mul_sign {a : ℤ} {t : List ℤ} (ha : a ≠ 0) (ht : ∀ x ∈ t, x ≠ 0) :
    Int.sign ((evenCFContinuant (a :: t)).1 * (evenCFContinuant (a :: t)).2) = Int.sign a := by
  have hlt := evenCFContinuant_snd_natAbs_lt_fst ht
  set p' := (evenCFContinuant t).1; set q' := (evenCFContinuant t).2
  have hp'_pos : 0 < p'.natAbs := by omega
  have hsq_pos : 0 < p' * p' := mul_self_pos.mpr (Int.natAbs_pos.mp hp'_pos)
  have hp'_sq : |q' * p'| < p' * p' := by
    have h1 : (q' * p').natAbs < (p' * p').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_lt_mul_of_pos_right hlt hp'_pos
    have h2 : ((q' * p').natAbs : ℤ) < ((p' * p').natAbs : ℤ) := Int.ofNat_lt.mpr h1
    rw [Int.natAbs_of_nonneg (le_of_lt hsq_pos)] at h2
    exact Int.natCast_natAbs (q' * p') ▸ h2
  have hqp_lo : -(p' * p') < q' * p' := by have := neg_abs_le (q' * p'); linarith
  have hqp_hi : q' * p' < p' * p' := by have := le_abs_self (q' * p'); linarith
  rw [show (evenCFContinuant (a :: t)).1 * (evenCFContinuant (a :: t)).2 =
    2 * a * (p' * p') - q' * p' by simp only [evenCFContinuant_cons, p', q']; ring]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have h2a : 2 * a * (p' * p') ≤ -(2 * (p' * p')) := by nlinarith
    rw [Int.sign_eq_neg_one_of_neg (by linarith), Int.sign_eq_neg_one_of_neg hneg]
  · have h2a : 2 * (p' * p') ≤ 2 * a * (p' * p') := by nlinarith
    rw [Int.sign_eq_one_of_pos (by linarith), Int.sign_eq_one_of_pos hpos]

/-- Euclidean continued-fraction crossing sum: sum of partial quotients of `(a, b)`. -/
def cfCrossingSum (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else a / b + cfCrossingSum b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

/-- Base case `cfCrossingSum a 0 = 0`. -/
@[simp] theorem cfCrossingSum_zero (a : ℕ) : cfCrossingSum a 0 = 0 := by rw [cfCrossingSum]; simp

/-- Recursive step of `cfCrossingSum` for `b ≠ 0`. -/
theorem cfCrossingSum_of_ne_zero {a b : ℕ} (hb : b ≠ 0) :
    cfCrossingSum a b = a / b + cfCrossingSum b (a % b) := by rw [cfCrossingSum]; simp [hb]

/-- `cfCrossingSum a 1 = a`. -/
@[simp] theorem cfCrossingSum_one (a : ℕ) : cfCrossingSum a 1 = a := by
  rw [cfCrossingSum_of_ne_zero one_ne_zero, Nat.mod_one, cfCrossingSum_zero]; simp

/-- Reflection symmetry `cfCrossingSum p (p - q) = cfCrossingSum p q` for `0 < q < p`. -/
theorem cfCrossingSum_sub {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    cfCrossingSum p (p - q) = cfCrossingSum p q := by
  have haux : ∀ m : ℕ, 0 < m → m < p → m < p - m →
      cfCrossingSum p (p - m) = cfCrossingSum p m := by
    intro m hm hmp hlt
    set d := p - m
    have hdiv1 : p / d = 1 := by
      rw [show p = d * 1 + m by omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt]
    have hmod1 : p % d = m := by have := Nat.div_add_mod p d; rw [hdiv1] at this; omega
    rw [cfCrossingSum_of_ne_zero (by omega), hdiv1, hmod1,
      cfCrossingSum_of_ne_zero (Nat.ne_of_gt hm), cfCrossingSum_of_ne_zero (Nat.ne_of_gt hm)]
    conv_rhs => rw [show p = d + m by omega]
    rw [Nat.add_div_right _ hm, Nat.add_mod_right]; omega
  rcases lt_trichotomy q (p - q) with hlt | heq | hgt
  · exact haux q hq hqp hlt
  · rw [← heq]
  · have h := haux (p - q) (Nat.sub_pos_of_lt hqp) (by omega) (by omega)
    rw [show p - (p - q) = q by omega] at h; exact h.symm

/-- For every nonzero list `b`, `cfCrossingSum |p| |q| = evenCFCrossing b`. -/
theorem cfCrossingSum_evenCFContinuant {b : List ℤ} (hb : ∀ x ∈ b, x ≠ 0) :
    cfCrossingSum (evenCFContinuant b).1.natAbs (evenCFContinuant b).2.natAbs =
      evenCFCrossing b := by
  induction b with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [evenCFContinuant_cons, evenCFContinuant_nil, mul_one, sub_zero, Int.natAbs_one,
        cfCrossingSum_one, evenCFCrossing_singleton]
      rw [Int.natAbs_mul]; rfl
    | cons c t' =>
      have ha : a ≠ 0 := hb a List.mem_cons_self
      have hc : c ≠ 0 := hb c (List.mem_cons_of_mem a List.mem_cons_self)
      have ht' : ∀ z ∈ t', z ≠ 0 := fun z hz ↦
        hb z (List.mem_cons_of_mem a (List.mem_cons_of_mem c hz))
      have hct : ∀ z ∈ c :: t', z ≠ 0 := fun z hz ↦ hb z (List.mem_cons_of_mem a hz)
      have hih := ih hct
      set p' := (evenCFContinuant (c :: t')).1; set q' := (evenCFContinuant (c :: t')).2
      have hlt : q'.natAbs < p'.natAbs := evenCFContinuant_snd_natAbs_lt_fst hct
      have hp'_pos : 0 < p'.natAbs := by omega
      have hsign_pq : Int.sign (p' * q') = Int.sign c := evenCFContinuant_mul_sign hc ht'
      have hq'_pos : 0 < q'.natAbs := by
        have hne : p' * q' ≠ 0 := fun h0 ↦ by
          rw [h0, Int.sign_zero] at hsign_pq; rcases sign_eq_one_or_neg_one hc with h | h <;> omega
        exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hne)
      have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
      have hsa_abs : (Int.sign a).natAbs = 1 := by
        rcases sign_eq_one_or_neg_one ha with h | h <;> rw [h] <;> rfl
      have hsp_abs : (Int.sign p').natAbs = 1 := by
        rcases sign_eq_one_or_neg_one (Int.natAbs_pos.mp hp'_pos) with h | h <;> rw [h] <;> rfl
      have hsp_sq : Int.sign p' * Int.sign p' = 1 := by
        rcases sign_eq_one_or_neg_one (Int.natAbs_pos.mp hp'_pos) with h | h <;> rw [h] <;> rfl
      have hsq_eq : Int.sign q' = Int.sign p' * Int.sign c := by
        have h1 : Int.sign p' * Int.sign q' = Int.sign c := by rw [← Int.sign_mul, hsign_pq]
        calc Int.sign q' = (Int.sign p' * Int.sign p') * Int.sign q' := by rw [hsp_sq, one_mul]
          _ = Int.sign p' * (Int.sign p' * Int.sign q') := by ring
          _ = Int.sign p' * Int.sign c := by rw [h1]
      have hfactor : 2 * a * p' - q' =
          Int.sign p' * (Int.sign a * (2 * a.natAbs * p'.natAbs : ℤ) -
            Int.sign c * (q'.natAbs : ℤ)) := by
        conv_lhs => rw [(Int.sign_mul_natAbs a).symm, (Int.sign_mul_natAbs p').symm,
          (Int.sign_mul_natAbs q').symm, hsq_eq]
        ring
      have hp_abs_eq :
          (2 * a * p' - q').natAbs =
            if Int.sign a = Int.sign c then 2 * a.natAbs * p'.natAbs - q'.natAbs
            else 2 * a.natAbs * p'.natAbs + q'.natAbs := by
        rw [hfactor, Int.natAbs_mul, hsp_abs, one_mul]
        by_cases hsame : Int.sign a = Int.sign c
        · simp only [hsame, ↓reduceIte]
          have hle : q'.natAbs ≤ 2 * a.natAbs * p'.natAbs := by nlinarith
          rw [show Int.sign c * (2 * a.natAbs * p'.natAbs : ℤ) - Int.sign c * (q'.natAbs : ℤ) =
            Int.sign c * ((2 * a.natAbs * p'.natAbs - q'.natAbs : ℕ) : ℤ) by
              rw [Nat.cast_sub hle]; push_cast; ring,
            Int.natAbs_mul, ← hsame, hsa_abs, one_mul, Int.natAbs_natCast]
        · simp only [hsame, ↓reduceIte]
          have hneg_sign : Int.sign c = -Int.sign a := by
            have := sign_eq_one_or_neg_one ha; have := sign_eq_one_or_neg_one hc; omega
          rw [show Int.sign a * (2 * a.natAbs * p'.natAbs : ℤ) - Int.sign c * (q'.natAbs : ℤ) =
            Int.sign a * ((2 * a.natAbs * p'.natAbs + q'.natAbs : ℕ) : ℤ) by
              rw [hneg_sign]; push_cast; ring,
            Int.natAbs_mul, hsa_abs, one_mul, Int.natAbs_natCast]
      rw [evenCFContinuant_cons]
      change cfCrossingSum (2 * a * p' - q').natAbs p'.natAbs = evenCFCrossing (a :: c :: t')
      rw [hp_abs_eq, evenCFCrossing_cons_cons ha hc ht', ← hih]
      by_cases hsame : Int.sign a = Int.sign c
      · simp only [hsame, ↓reduceIte]
        rw [cfCrossingSum_of_ne_zero (Nat.ne_of_gt hp'_pos)]
        have hrewrite : 2 * a.natAbs * p'.natAbs - q'.natAbs =
            p'.natAbs * (2 * a.natAbs - 1) + (p'.natAbs - q'.natAbs) := by
          have : 1 ≤ 2 * a.natAbs := by omega
          zify [this, (by nlinarith : q'.natAbs ≤ 2 * a.natAbs * p'.natAbs), le_of_lt hlt]; ring
        have hrem_lt : p'.natAbs - q'.natAbs < p'.natAbs := by omega
        rw [hrewrite, Nat.mul_add_div hp'_pos, Nat.div_eq_of_lt hrem_lt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt, cfCrossingSum_sub hq'_pos hlt]; omega
      · simp only [hsame, ↓reduceIte, Nat.sub_zero]
        have hrew : 2 * a.natAbs * p'.natAbs + q'.natAbs =
            p'.natAbs * (2 * a.natAbs) + q'.natAbs := by ring
        rw [cfCrossingSum_of_ne_zero (Nat.ne_of_gt hp'_pos), hrew,
          Nat.mul_add_div hp'_pos, Nat.div_eq_of_lt hlt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem coprime_sub_right {p q : ℕ} (hqp : q ≤ p) (hc : Nat.Coprime p q) :
    Nat.Coprime p (p - q) := by
  have hsub : p - q + q = p := Nat.sub_add_cancel hqp
  rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
  calc Nat.gcd p (p - q) = Nat.gcd (p - q + q) (p - q) := by rw [hsub]
    _ = Nat.gcd q (p - q) := by rw [Nat.add_comm, Nat.gcd_add_self_left]
    _ = Nat.gcd (p - q) q := Nat.gcd_comm _ _
    _ = Nat.gcd (p - q + q) q := by rw [Nat.gcd_add_self_left]
    _ = Nat.gcd p q := by rw [hsub]
    _ = 1 := hc

/-- Canonical Schubert normal form parameters `(p, r)` of a two-bridge knot, satisfying
`3 ≤ p`, `0 < r < p`, `p` and `r` both odd, and `Nat.Coprime p r`. -/
@[ext]
structure SchubertParam where
  /-- First Schubert parameter `p` (the knot determinant). -/
  p : ℕ
  /-- Second Schubert parameter `r` (normalized to be odd with `0 < r < p`). -/
  r : ℕ
  /-- Lower bound `3 ≤ p`. -/
  hp_ge : 3 ≤ p
  /-- Oddness of `p`. -/
  hp_odd : Odd p
  /-- Positivity `0 < r`. -/
  hr_pos : 0 < r
  /-- Upper bound `r < p`. -/
  hr_lt : r < p
  /-- Oddness of `r`. -/
  hr_odd : Odd r
  /-- Coprimality `Nat.Coprime p r`. -/
  hcop : Nat.Coprime p r

/-- Map a positive-head even continued fraction `b` to its canonical Schubert parameter
`(p₀, p₀ - q₀)` where `(p, q) = evenCFContinuant b`. -/
def evenCFToSchubert (b : PosHeadEvenCF) : SchubertParam :=
  let pq := evenCFContinuant b.val
  let p₀ := pq.1.natAbs
  let q₀ := pq.2.natAbs
  have hlt : q₀ < p₀ := evenCFContinuant_snd_natAbs_lt_fst b.property.1.2.2
  have hpar := (evenCFContinuant_parity b.val).1 b.property.even_length
  have hp_odd : Odd p₀ := by
    rcases hpar.1 with ⟨k, hk⟩; have : pq.1 = 2 * k + 1 := hk; exact ⟨p₀ / 2, by omega⟩
  have hq_even : Even q₀ := by
    rcases hpar.2 with ⟨k, hk⟩; have : pq.2 = k + k := hk; exact ⟨q₀ / 2, by omega⟩
  have hq_pos : 0 < q₀ := by
    rcases isPosHeadEvenCF_iff.mp b.property with ⟨_, a, t, heq, ha, ht⟩
    have hmul := evenCFContinuant_mul_sign (by omega : a ≠ 0) ht
    rw [← heq] at hmul
    have hne : pq.1 * pq.2 ≠ 0 := fun h0 ↦ by
      rw [h0, Int.sign_zero, Int.sign_eq_one_of_pos ha] at hmul; omega
    exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hne)
  have hp_ge : 3 ≤ p₀ := by rcases hq_even with ⟨k, hk⟩; omega
  have hr_odd : Odd (p₀ - q₀) := by
    rcases hp_odd with ⟨m, hm⟩; rcases hq_even with ⟨k, hk⟩; exact ⟨m - k, by omega⟩
  { p := p₀, r := p₀ - q₀, hp_ge := hp_ge, hp_odd := hp_odd, hr_pos := by omega,
    hr_lt := by omega, hr_odd := hr_odd,
    hcop := coprime_sub_right (le_of_lt hlt) (evenCFContinuant_coprime b.val) }

/-- First coordinate of `evenCFToSchubert b`. -/
@[simp] theorem evenCFToSchubert_p (b : PosHeadEvenCF) :
    (evenCFToSchubert b).p = (evenCFContinuant b.val).1.natAbs := by rfl

/-- Second coordinate of `evenCFToSchubert b`. -/
@[simp] theorem evenCFToSchubert_r (b : PosHeadEvenCF) :
    (evenCFToSchubert b).r =
      (evenCFContinuant b.val).1.natAbs - (evenCFContinuant b.val).2.natAbs := by rfl

/-- Euclidean step quotient `a` minimizing `|2 * a * v - u|` for `v ≠ 0`, invariant under
simultaneous sign negation `(u, v) ↦ (-u, -v)`. -/
def evenCFStepQuot (u v : ℤ) : ℤ :=
  if 0 < v then (u + v) / (2 * v)
  else if v < 0 then (-u + -v) / (2 * -v)
  else 0

private theorem evenCFStepQuot_neg_neg (u v : ℤ) :
    evenCFStepQuot (-u) (-v) = evenCFStepQuot u v := by
  simp only [evenCFStepQuot]; split_ifs <;> first | omega | simp

private theorem evenCFStepQuot_rem_lt {u v : ℤ} (hv : v ≠ 0) (hodd : Odd (u + v)) :
    (2 * evenCFStepQuot u v * v - u).natAbs < v.natAbs := by
  have hpos_case : ∀ x y : ℤ, 0 < y → Odd (x + y) →
      (2 * ((x + y) / (2 * y)) * y - x).natAbs < y.natAbs := by
    intro x y hy hxy
    have h2y : 0 < 2 * y := by omega
    have hdiv := Int.mul_ediv_add_emod (x + y) (2 * y)
    have hmod_nonneg : 0 ≤ (x + y) % (2 * y) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (x + y) % (2 * y) < 2 * y := Int.emod_lt_of_pos _ h2y
    have hmod_ne : (x + y) % (2 * y) ≠ 0 := by
      intro h0; rw [h0, add_zero] at hdiv; rcases hxy with ⟨k, hk⟩
      have : 2 * (y * ((x + y) / (2 * y))) = x + y := by linarith
      omega
    have hrem : 2 * ((x + y) / (2 * y)) * y - x = y - (x + y) % (2 * y) := by linarith
    rw [hrem]; omega
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have hodd' : Odd (-u + -v) := by rcases hodd with ⟨k, hk⟩; exact ⟨-k - 1, by omega⟩
    have h := hpos_case (-u) (-v) (by omega) hodd'
    have hnotpos : ¬ (0 < v) := by omega
    have heq : evenCFStepQuot u v = (-u + -v) / (2 * -v) := by
      rw [evenCFStepQuot, ite_eq_right_iff.mpr fun h ↦ absurd h hnotpos,
        ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
    rw [heq, show 2 * ((-u + -v) / (2 * -v)) * v - u =
      -(2 * ((-u + -v) / (2 * -v)) * -v - -u) by ring, Int.natAbs_neg]
    simpa [Int.natAbs_neg] using h
  · have heq : evenCFStepQuot u v = (u + v) / (2 * v) := by
      rw [evenCFStepQuot, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    rw [heq]; exact hpos_case u v hpos hodd

private theorem evenCFStepQuot_unique {u v a : ℤ} (hv : v ≠ 0) (hodd : Odd (u + v))
    (ha : (2 * a * v - u).natAbs < v.natAbs) : evenCFStepQuot u v = a := by
  have hb := evenCFStepQuot_rem_lt hv hodd
  set a₀ := evenCFStepQuot u v
  have hdiff : (2 * (a₀ - a) * v).natAbs < 2 * v.natAbs := by
    rw [show 2 * (a₀ - a) * v = (2 * a₀ * v - u) - (2 * a * v - u) by ring]
    have := Int.natAbs_sub_le (2 * a₀ * v - u) (2 * a * v - u); omega
  have hmul : (2 * (a₀ - a) * v).natAbs = 2 * (a₀ - a).natAbs * v.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
  rw [hmul] at hdiff
  have hvpos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hzero : (a₀ - a).natAbs = 0 := by
    by_contra hne
    have : 1 ≤ (a₀ - a).natAbs := Nat.pos_of_ne_zero hne
    have : 2 * v.natAbs ≤ 2 * (a₀ - a).natAbs * v.natAbs := by nlinarith
    omega
  have := Int.natAbs_eq_zero.mp hzero; omega

/-- Explicit Euclidean even continued-fraction expansion algorithm. -/
def evenCFExpand (u v : ℤ) : List ℤ :=
  if v = 0 then []
  else
    let a := evenCFStepQuot u v
    let w := 2 * a * v - u
    if w.natAbs < v.natAbs then
      if w = 0 then [a] else a :: evenCFExpand v w
    else [a]
termination_by v.natAbs

private theorem evenCFExpand_neg_neg (u v : ℤ) : evenCFExpand (-u) (-v) = evenCFExpand u v := by
  induction hn : v.natAbs using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    rw [evenCFExpand, evenCFExpand]
    by_cases hv : v = 0
    · simp [hv]
    · have hw : 2 * evenCFStepQuot u v * -v - -u = -(2 * evenCFStepQuot u v * v - u) := by ring
      simp only [hv, neg_ne_zero.mpr hv, ↓reduceIte, evenCFStepQuot_neg_neg, hw, Int.natAbs_neg,
        neg_eq_zero]
      split_ifs with hlt hw0 <;> [rfl; (congr 1; exact ih _ (by omega) v _ rfl); rfl]

private theorem evenCFExpand_ne_nil {u v : ℤ} (hv : v ≠ 0) : evenCFExpand u v ≠ [] := by
  rw [evenCFExpand]; simp only [hv, ↓reduceIte]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem evenCFExpand_spec (u v : ℤ) (hv : v ≠ 0) (hlt : v.natAbs < u.natAbs)
    (hodd : Odd (u + v)) (hcop : Nat.Coprime u.natAbs v.natAbs) :
    let b := evenCFExpand u v
    b ≠ [] ∧ (∀ x ∈ b, x ≠ 0) ∧ (Even u → Odd b.length) ∧ (Odd u → Even b.length) ∧
    (0 < v → 0 < u → 0 < b.head (evenCFExpand_ne_nil hv)) ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ evenCFContinuant b = (ε * u, ε * v) := by
  induction hn : v.natAbs using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    set a := evenCFStepQuot u v; set w := 2 * a * v - u
    have hw_lt : w.natAbs < v.natAbs := evenCFStepQuot_rem_lt hv hodd
    have ha_ne : a ≠ 0 := fun ha0 ↦ by
      have hw0 : w = -u := by simp [w, ha0]
      rw [hw0, Int.natAbs_neg] at hw_lt; omega
    have ha_pos : 0 < v → 0 < u → 0 < a := fun hvpos hupos ↦ by
      by_contra hle
      have h2av : 2 * a * v ≤ 0 := by nlinarith
      have hwu : w ≤ -u := by change 2 * a * v - u ≤ -u; linarith
      have : u.natAbs ≤ w.natAbs := by omega
      omega
    have hexp : evenCFExpand u v = if w = 0 then [a] else a :: evenCFExpand v w := by
      rw [evenCFExpand]; simp only [hv, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hw_lt h
    by_cases hw0 : w = 0
    · have hexp' : evenCFExpand u v = [a] := by simp [hexp, hw0]
      have hu_eq : u = 2 * a * v := by omega
      have hv_abs : v.natAbs = 1 := by
        have hdvd : v.natAbs ∣ u.natAbs := by rw [hu_eq, Int.natAbs_mul]; exact dvd_mul_left _ _
        have hgcd := Nat.gcd_eq_right hdvd
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hgcd; exact hgcd.symm
      have hv_sign : v = 1 ∨ v = -1 := by omega
      have hu_even : Even u := ⟨a * v, by linarith⟩
      refine ⟨evenCFExpand_ne_nil hv, ?_, fun _ ↦ by simp [hexp'],
        fun ho ↦ absurd ho (Int.not_odd_iff_even.mpr hu_even),
        fun hvpos hupos ↦ by simp only [hexp', List.head_cons]; exact ha_pos hvpos hupos,
        v, hv_sign, ?_⟩
      · intro x hx; rw [hexp'] at hx; simp only [List.mem_singleton] at hx; exact hx ▸ ha_ne
      · rw [hexp']; rcases hv_sign with rfl | rfl <;> simp [hu_eq]
    · have hexp' : evenCFExpand u v = a :: evenCFExpand v w := by simp [hexp, hw0]
      have hodd' : Odd (v + w) := by
        rcases hodd with ⟨k, hk⟩
        have hvw : v + w = 2 * (a * v + v - k - 1) + 1 := by
          change v + (2 * a * v - u) = 2 * (a * v + v - k - 1) + 1; linarith
        exact ⟨a * v + v - k - 1, hvw⟩
      have hcop' : Nat.Coprime v.natAbs w.natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def] at hcop ⊢
        have h1 : w = -u + (2 * a) * v := by simp only [w]; ring
        rw [h1, Int.gcd_comm v, Int.gcd_add_mul_right_left, Int.neg_gcd]; exact hcop
      rcases ih w.natAbs (by omega) v w hw0 hw_lt hodd' hcop' rfl with
        ⟨_, hnz', hev', hodd_len', _, ε, hε, hcont'⟩
      refine ⟨evenCFExpand_ne_nil hv, ?_, ?_, ?_,
        fun hvpos hupos ↦ by simp only [hexp', List.head_cons]; exact ha_pos hvpos hupos,
        ε, hε, ?_⟩
      · intro x hx; rw [hexp'] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha_ne
        · exact hnz' x hx'
      · intro huev
        have hvodd : Odd v := by
          rcases huev with ⟨m, hm⟩; rcases hodd with ⟨k, hk⟩; exact ⟨k - m, by omega⟩
        simp [hexp', hodd_len' hvodd]
      · intro huodd
        have hvev : Even v := by
          rcases huodd with ⟨m, hm⟩; rcases hodd with ⟨k, hk⟩; exact ⟨k - m, by omega⟩
        simp [hexp', hev' hvev]
      · rw [hexp']
        simp only [evenCFContinuant_cons, hcont']
        have hu_eq : 2 * a * v - w = u := by omega
        ext <;> dsimp
        linarith

private theorem schubertParam_expand_hyps (s : SchubertParam) :
    let u : ℤ := (s.p : ℤ); let v : ℤ := ((s.p - s.r : ℕ) : ℤ)
    v ≠ 0 ∧ v.natAbs < u.natAbs ∧ Odd (u + v) ∧ Nat.Coprime u.natAbs v.natAbs := by
  refine ⟨by have := s.hr_lt; omega,
    by have := s.hr_pos; have := s.hr_lt; simp only [Int.natAbs_natCast]; omega,
    by rcases s.hp_odd with ⟨m, hm⟩; rcases s.hr_odd with ⟨k, hk⟩; have := s.hr_lt
       exact ⟨2 * m - k, by omega⟩,
    by simpa only [Int.natAbs_natCast] using coprime_sub_right (le_of_lt s.hr_lt) s.hcop⟩

/-- Inverse map constructing a positive-head even continued fraction from a Schubert parameter. -/
def schubertToEvenCF (s : SchubertParam) : PosHeadEvenCF :=
  let u : ℤ := (s.p : ℤ); let v : ℤ := ((s.p - s.r : ℕ) : ℤ)
  have hhyps := schubertParam_expand_hyps s
  have hspec := evenCFExpand_spec u v hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2
  have hu_odd : Odd u := by rcases s.hp_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  ⟨evenCFExpand u v,
    ⟨⟨hspec.2.2.2.1 hu_odd, hspec.1, hspec.2.1⟩,
      ⟨hspec.1, hspec.2.2.2.2.1 (by have := s.hr_lt; omega) (by have := s.hp_ge; omega)⟩⟩⟩

/-- Unfolding of `schubertToEvenCF`. -/
theorem schubertToEvenCF_val (s : SchubertParam) :
    (schubertToEvenCF s).val = evenCFExpand (s.p : ℤ) ((s.p - s.r : ℕ) : ℤ) := by rfl

private theorem evenCFExpand_evenCFContinuant {b : List ℤ} (hne : b ≠ []) (hb : ∀ x ∈ b, x ≠ 0) :
    evenCFExpand (evenCFContinuant b).1 (evenCFContinuant b).2 = b := by
  induction b with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha : a ≠ 0 := hb a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hb x (List.mem_cons_of_mem a hx)
    cases t with
    | nil =>
      simp only [evenCFContinuant_cons, evenCFContinuant_nil, mul_one, sub_zero]
      have hq : evenCFStepQuot (2 * a) 1 = a :=
        evenCFStepQuot_unique one_ne_zero ⟨a, by ring⟩ (by simp)
      rw [evenCFExpand]; simp [hq]
    | cons c t' =>
      set p' := (evenCFContinuant (c :: t')).1; set q' := (evenCFContinuant (c :: t')).2
      have hlt : q'.natAbs < p'.natAbs := evenCFContinuant_snd_natAbs_lt_fst ht
      have hp'_ne : p' ≠ 0 := Int.natAbs_pos.mp (by omega)
      have hc : c ≠ 0 := ht c List.mem_cons_self
      have ht' : ∀ z ∈ t', z ≠ 0 := fun z hz ↦ ht z (List.mem_cons_of_mem c hz)
      have hq'_ne : q' ≠ 0 := fun h0 ↦ by
        have hmul : Int.sign (p' * q') = Int.sign c := evenCFContinuant_mul_sign hc ht'
        rw [h0, mul_zero, Int.sign_zero] at hmul
        rcases sign_eq_one_or_neg_one hc with h | h <;> omega
      have hodd : Odd ((2 * a * p' - q') + p') := by
        have hpar := evenCFContinuant_parity (c :: t')
        rcases Nat.even_or_odd (c :: t').length with hev | hodd_len
        · rcases hpar.1 hev with ⟨⟨k, hk⟩, ⟨m, hm⟩⟩; exact ⟨a * p' + k - m, by linarith⟩
        · rcases hpar.2 hodd_len with ⟨⟨k, hk⟩, ⟨m, hm⟩⟩; exact ⟨a * p' + k - m - 1, by linarith⟩
      have hstep : evenCFStepQuot (2 * a * p' - q') p' = a :=
        evenCFStepQuot_unique hp'_ne hodd
          (by rw [show 2 * a * p' - (2 * a * p' - q') = q' by ring]; exact hlt)
      rw [evenCFContinuant_cons]
      change evenCFExpand (2 * a * p' - q') p' = a :: c :: t'
      rw [evenCFExpand]
      have hw : 2 * a * p' - (2 * a * p' - q') = q' := by ring
      simp only [hp'_ne, ↓reduceIte, hstep, hw, hlt, hq'_ne]
      rw [ih (List.cons_ne_nil _ _) ht]

/-- `schubertToEvenCF` is a left inverse to `evenCFToSchubert`. -/
theorem schubertToEvenCF_evenCFToSchubert (b : PosHeadEvenCF) :
    schubertToEvenCF (evenCFToSchubert b) = b := by
  apply Subtype.ext
  rw [schubertToEvenCF_val, evenCFToSchubert_p, evenCFToSchubert_r]
  set p := (evenCFContinuant b.val).1; set q := (evenCFContinuant b.val).2
  have hlt : q.natAbs < p.natAbs := evenCFContinuant_snd_natAbs_lt_fst b.property.1.2.2
  rw [show p.natAbs - (p.natAbs - q.natAbs) = q.natAbs by omega]
  rcases isPosHeadEvenCF_iff.mp b.property with ⟨_, a, t, heq, ha, ht⟩
  have hmul : Int.sign (p * q) = 1 := by
    have h := evenCFContinuant_mul_sign (by omega : a ≠ 0) ht
    rw [← heq, Int.sign_eq_one_of_pos ha] at h; exact h
  have hpq_pos : 0 < p * q := by
    by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt0 | heq0
    · rw [Int.sign_eq_neg_one_of_neg hlt0] at hmul; omega
    · rw [heq0, Int.sign_zero] at hmul; omega
  have hcases : ((p.natAbs : ℤ) = p ∧ (q.natAbs : ℤ) = q) ∨
      ((p.natAbs : ℤ) = -p ∧ (q.natAbs : ℤ) = -q) := by
    rcases lt_trichotomy p 0 with hp | hp | hp
    · have : q < 0 := by nlinarith
      exact Or.inr ⟨by omega, by omega⟩
    · rw [hp, zero_mul] at hpq_pos; exact absurd hpq_pos (lt_irrefl 0)
    · have : 0 < q := by nlinarith
      exact Or.inl ⟨by omega, by omega⟩
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hp, hq]; exact evenCFExpand_evenCFContinuant b.property.ne_nil b.property.1.2.2
  · rw [hp, hq, evenCFExpand_neg_neg]
    exact evenCFExpand_evenCFContinuant b.property.ne_nil b.property.1.2.2

/-- `evenCFToSchubert` is a left inverse to `schubertToEvenCF`. -/
theorem evenCFToSchubert_schubertToEvenCF (s : SchubertParam) :
    evenCFToSchubert (schubertToEvenCF s) = s := by
  have hhyps := schubertParam_expand_hyps s
  rcases (evenCFExpand_spec (s.p : ℤ) ((s.p - s.r : ℕ) : ℤ)
      hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2).2.2.2.2.2 with ⟨ε, hε, hcont⟩
  ext
  · rw [evenCFToSchubert_p, schubertToEvenCF_val, hcont]; rcases hε with rfl | rfl <;> simp
  · rw [evenCFToSchubert_r, schubertToEvenCF_val, hcont]
    have := le_of_lt s.hr_lt; rcases hε with rfl | rfl <;> simp <;> omega

/-- Equivalence between positive-head even continued fractions and canonical Schubert parameters. -/
def evenCFToSchubertEquiv : PosHeadEvenCF ≃ SchubertParam where
  toFun := evenCFToSchubert
  invFun := schubertToEvenCF
  left_inv := schubertToEvenCF_evenCFToSchubert
  right_inv := evenCFToSchubert_schubertToEvenCF

/-- The Euclidean crossing sum of the Schubert parameters equals `evenCFCrossing`. -/
theorem cfCrossingSum_evenCFToSchubert (b : PosHeadEvenCF) :
    cfCrossingSum (evenCFToSchubert b).p (evenCFToSchubert b).r = evenCFCrossing b.val := by
  rw [evenCFToSchubert_p, evenCFToSchubert_r]
  have hlt : (evenCFContinuant b.val).2.natAbs < (evenCFContinuant b.val).1.natAbs :=
    evenCFContinuant_snd_natAbs_lt_fst b.property.1.2.2
  have hq_pos : 0 < (evenCFContinuant b.val).2.natAbs := by
    rcases isPosHeadEvenCF_iff.mp b.property with ⟨_, a, t, heq, ha, ht⟩
    have hmul := evenCFContinuant_mul_sign (by omega : a ≠ 0) ht
    rw [← heq, Int.sign_eq_one_of_pos ha] at hmul
    have hne : (evenCFContinuant b.val).1 * (evenCFContinuant b.val).2 ≠ 0 := fun h0 ↦ by
      rw [h0, Int.sign_zero] at hmul; omega
    exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hne)
  rw [cfCrossingSum_sub hq_pos hlt]
  exact cfCrossingSum_evenCFContinuant b.property.1.2.2

/-! ### 5. Benchmark Knots -/

/-- Trefoil `3₁` (`[1, 1]`): determinant `3`, crossing number `3`, signature `2`. -/
theorem trefoil_evenCF_benchmark {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    IsPosHeadEvenCF [1, 1] ∧
    TauCeti.KnotTheory.IsKnotSeifertMatrix (evenCFSeifertMatrix [1, 1]) ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [1, 1]) = 3 ∧
    evenCFCrossing [1, 1] = 3 ∧
    Matrix.signature ((evenCFSeifertMatrix [1, 1]).map (Int.cast : ℤ → 𝕜)) = 2 := by
  have h : IsPosHeadEvenCF [1, 1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨1, rfl⟩, 1, [1], rfl, by decide, by simp⟩
  exact ⟨h, isKnotSeifertMatrix_evenCFSeifertMatrix h.even_length,
    by rw [knotDeterminant_evenCFSeifertMatrix]; decide, by decide,
    by rw [signature_evenCFSeifertMatrix h.1.2.2]; decide⟩

/-- Figure-eight `4₁` (`[1, -1]`): determinant `5`, crossing number `4`, signature `0`, fixed by
`evenCFRev`. -/
theorem figureEight_evenCF_benchmark {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    IsPosHeadEvenCF [1, -1] ∧
    TauCeti.KnotTheory.IsKnotSeifertMatrix (evenCFSeifertMatrix [1, -1]) ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [1, -1]) = 5 ∧
    evenCFCrossing [1, -1] = 4 ∧
    Matrix.signature ((evenCFSeifertMatrix [1, -1]).map (Int.cast : ℤ → 𝕜)) = 0 ∧
    evenCFRev [1, -1] = [1, -1] := by
  have h : IsPosHeadEvenCF [1, -1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨1, rfl⟩, 1, [-1], rfl, by decide, by simp⟩
  exact ⟨h, isKnotSeifertMatrix_evenCFSeifertMatrix h.even_length,
    by rw [knotDeterminant_evenCFSeifertMatrix]; decide, by decide,
    by rw [signature_evenCFSeifertMatrix h.1.2.2]; decide, by decide⟩

/-- Stevedore `6₁` (`[2, -1]`): determinant `9`, crossing number `6`, signature `0`. -/
theorem stevedore_evenCF_benchmark {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    IsPosHeadEvenCF [2, -1] ∧
    TauCeti.KnotTheory.IsKnotSeifertMatrix (evenCFSeifertMatrix [2, -1]) ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [2, -1]) = 9 ∧
    evenCFCrossing [2, -1] = 6 ∧
    Matrix.signature ((evenCFSeifertMatrix [2, -1]).map (Int.cast : ℤ → 𝕜)) = 0 := by
  have h : IsPosHeadEvenCF [2, -1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨1, rfl⟩, 2, [-1], rfl, by decide, by simp⟩
  exact ⟨h, isKnotSeifertMatrix_evenCFSeifertMatrix h.even_length,
    by rw [knotDeterminant_evenCFSeifertMatrix]; decide, by decide,
    by rw [signature_evenCFSeifertMatrix h.1.2.2]; decide⟩

/-- Knot `6₂` (`[1, 1, 1, -1]`) and its mirror (`[1, -1, -1, -1]`): determinant `11`, crossing
number `6`, signatures `2` and `-2`, swapped by `evenCFRev`. -/
theorem knotSixTwo_evenCF_benchmark {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    IsPosHeadEvenCF [1, 1, 1, -1] ∧ IsPosHeadEvenCF [1, -1, -1, -1] ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [1, 1, 1, -1]) = 11 ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [1, -1, -1, -1]) = 11 ∧
    evenCFCrossing [1, 1, 1, -1] = 6 ∧ evenCFCrossing [1, -1, -1, -1] = 6 ∧
    Matrix.signature ((evenCFSeifertMatrix [1, 1, 1, -1]).map (Int.cast : ℤ → 𝕜)) = 2 ∧
    Matrix.signature ((evenCFSeifertMatrix [1, -1, -1, -1]).map (Int.cast : ℤ → 𝕜)) = -2 ∧
    evenCFRev [1, 1, 1, -1] = [1, -1, -1, -1] ∧
    evenCFRev [1, -1, -1, -1] = [1, 1, 1, -1] := by
  have h1 : IsPosHeadEvenCF [1, 1, 1, -1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨2, rfl⟩, 1, [1, 1, -1], rfl, by decide, by simp⟩
  have h2 : IsPosHeadEvenCF [1, -1, -1, -1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨2, rfl⟩, 1, [-1, -1, -1], rfl, by decide, by simp⟩
  exact ⟨h1, h2, by rw [knotDeterminant_evenCFSeifertMatrix]; decide,
    by rw [knotDeterminant_evenCFSeifertMatrix]; decide, by decide, by decide,
    by rw [signature_evenCFSeifertMatrix h1.1.2.2]; decide,
    by rw [signature_evenCFSeifertMatrix h2.1.2.2]; decide, by decide, by decide⟩

/-- Knot `6₃` (`[1, 1, -1, -1]`): determinant `13`, crossing number `6`, signature `0`, fixed by
`evenCFRev`. -/
theorem knotSixThree_evenCF_benchmark {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    IsPosHeadEvenCF [1, 1, -1, -1] ∧
    TauCeti.KnotTheory.IsKnotSeifertMatrix (evenCFSeifertMatrix [1, 1, -1, -1]) ∧
    TauCeti.KnotTheory.knotDeterminant (evenCFSeifertMatrix [1, 1, -1, -1]) = 13 ∧
    evenCFCrossing [1, 1, -1, -1] = 6 ∧
    Matrix.signature ((evenCFSeifertMatrix [1, 1, -1, -1]).map (Int.cast : ℤ → 𝕜)) = 0 ∧
    evenCFRev [1, 1, -1, -1] = [1, 1, -1, -1] := by
  have h : IsPosHeadEvenCF [1, 1, -1, -1] :=
    isPosHeadEvenCF_iff.mpr ⟨⟨2, rfl⟩, 1, [1, -1, -1], rfl, by decide, by simp⟩
  exact ⟨h, isKnotSeifertMatrix_evenCFSeifertMatrix h.even_length,
    by rw [knotDeterminant_evenCFSeifertMatrix]; decide, by decide,
    by rw [signature_evenCFSeifertMatrix h.1.2.2]; decide, by decide⟩

end KnotTheory.TwoBridge
