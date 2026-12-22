/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import PaperLib.Combinatorics.LatticePath.Bizley
public import PaperLib.Combinatorics.LatticePath.Kreweras
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational-Slope Dyck Paths, Raney's Cycle Lemma, and Bizley's Formula

Develops East–North lattice paths on `ℤ × ℤ` staying weakly below a rational line `y = (r / m) x`,
bridging `StaysBelowSlope`, `RationalSlopePath`, `RationalDyckPath`, and `bizleySum` onto the
canonical `IsSubdiagonal`, `SubdiagonalPath`, and `bizleyH` infrastructure in
`PaperLib.Combinatorics.LatticePath.RationalSlope` and `PaperLib.Combinatorics.LatticePath.Bizley`,
along with the Kreweras determinant formula and Raney's cycle lemma for integral slopes `m = 1`.

## Main declarations

- `PaperLib.CylindricPartition.LatticePath.StaysBelowSlope`,
  `PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal`,
  `PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_rat`,
  `PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_eastHeight`: slope-bounded
  lattice path predicate and equivalences with `Combinatorics.IsSubdiagonal` and East-step heights.
- `Combinatorics.RationalSlopePath`, `Combinatorics.RationalDyckPath`,
  `Combinatorics.rationalSlopePathEquivSubdiagonal`,
  `Combinatorics.rationalDyckPathEquivSubdiagonalPath`,
  `Combinatorics.rationalDyckPathEquivMonotone`, `Combinatorics.card_rationalDyckPath_zero`,
  `Combinatorics.card_rationalDyckPath_eq_det_krewerasMatrix`: rational-slope Dyck path
  carriers, canonical bridges to `SubdiagonalPath`, monotone-tuple bijection, and Kreweras
  determinant formula.
- `Combinatorics.mul_card_rationalDyckPath_one_eq_choose`,
  `Combinatorics.card_rationalDyckPath_one_eq_fussCatalan`,
  `Combinatorics.card_rationalDyckPath_one_one_eq_catalan`: Raney's cycle lemma and
  Fuss–Catalan / Catalan enumeration for integral slopes `m = 1`.
- `Combinatorics.bizleySum`, `Combinatorics.bizleySum_eq_weightedFinsuppAntidiag`,
  `Combinatorics.mul_card_rationalDyckPath_eq_sum`,
  `Combinatorics.card_rationalDyckPath_eq_bizleySum`: Bizley's partition sum (bridged to
  `Combinatorics.bizleyH`), cyclic-maxima recurrence, and Bizley's (1954) enumeration formula.
- `Combinatorics.card_rationalDyckPath_two_three_two`,
  `Combinatorics.exists_not_coprime_bizleySum_ne_card`: coprime evaluation and coprimality
  sharpness witnesses.

## References

* Jishe Feng, *The Hessenberg matrices and Catalan and its generalized numbers*,
  arXiv:1810.09170 (2018) (source licensed under CC BY 4.0).
-/

public section

/-! ### Slope-Bounded East–North Lattice Paths -/

namespace PaperLib.CylindricPartition.LatticePath

/-- An East–North lattice path `P` stays weakly below the line of slope `r / m` through the
origin if every vertex `(x, y)` of `P` satisfies `m * y ≤ r * x`. -/
@[expose] def StaysBelowSlope (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1

/-- Unfolding equation for `PaperLib.CylindricPartition.LatticePath.StaysBelowSlope`. -/
theorem staysBelowSlope_def (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r = ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1 := rfl

@[simp, grind =]
theorem staysBelowSlope_iff (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r ↔ ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1 := Iff.rfl

/-- On lattice paths starting at `(0, 0)`, `StaysBelowSlope m r` is equivalent to
`Combinatorics.IsSubdiagonal m r`. -/
theorem staysBelowSlope_iff_isSubdiagonal (m r : ℕ) {E : ℤ × ℤ} (P : LatticePath (0, 0) E) :
    P.StaysBelowSlope m r ↔ Combinatorics.IsSubdiagonal m r P := by
  rw [staysBelowSlope_iff, Combinatorics.isSubdiagonal_iff_forall_mem_vertices]

/-- Rational-slope formulation of `StaysBelowSlope`: for `m > 0`, `P.StaysBelowSlope m r` holds
if and only if every vertex `(x, y)` of `P` satisfies `y ≤ (r / m) * x` in `ℚ`. -/
theorem staysBelowSlope_iff_rat {m : ℕ} (hm : 0 < m) (r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r ↔
      ∀ p ∈ P.vertices, (p.2 : ℚ) ≤ ((r : ℚ) / (m : ℚ)) * (p.1 : ℚ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [staysBelowSlope_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hmQ, mul_comm (p.2 : ℚ) (m : ℚ)]
  exact_mod_cast Iff.rfl

/-- `StaysBelowSlope m r` is decidable on finite East–North lattice paths. -/
instance instDecidablePredStaysBelowSlope (m r : ℕ) {A E : ℤ × ℤ} :
    DecidablePred (StaysBelowSlope m r (A := A) (E := E)) := fun P ↦
  decidable_of_iff (∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1)
    (staysBelowSlope_iff m r P).symm

/-- East-step height characterization of `StaysBelowSlope`: for `m > 0` and endpoint `(X, Y)`
satisfying `m * Y ≤ r * X`, a path `P` from `(0, 0)` to `(X, Y)` stays weakly below slope `r / m`
if and only if its `t`-th East-step height lies in `[0, ⌊r * t / m⌋]` for every `t : Fin X`. -/
theorem staysBelowSlope_iff_eastHeight {m r X Y : ℕ} (hm : 0 < m) (hXY : m * Y ≤ r * X)
    (P : LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    P.StaysBelowSlope m r ↔
      ∀ t : Fin X, 0 ≤ P.eastHeight ⟨t.val, by omega⟩ ∧
        P.eastHeight ⟨t.val, by omega⟩ ≤ ((r * t.val / m : ℕ) : ℤ) :=
  (staysBelowSlope_iff_isSubdiagonal m r P).trans
    (Combinatorics.isSubdiagonal_iff_eastHeight hm hXY P)

end PaperLib.CylindricPartition.LatticePath

/-! ### Rational-Slope Paths, Rational Dyck Paths, and Kreweras Determinant -/

namespace Combinatorics

section RationalDyckCarriers

/-- East–North lattice paths from `(0, 0)` to `(X, Y)` staying weakly below `m * y = r * x`. -/
@[expose] def RationalSlopePath (m r X Y : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ)) //
    P.StaysBelowSlope m r}

/-- `Fintype` instance on `RationalSlopePath m r X Y`. -/
noncomputable instance instFintypeRationalSlopePath (m r X Y : ℕ) :
    Fintype (RationalSlopePath m r X Y) :=
  Subtype.fintype (PaperLib.CylindricPartition.LatticePath.StaysBelowSlope m r)

/-- Rational-slope Dyck paths of slope `r / m` and size `n`: East–North paths from `(0, 0)` to
`(m * n, r * n)` staying weakly below `m * y = r * x`. -/
abbrev RationalDyckPath (m r n : ℕ) : Type := RationalSlopePath m r (m * n) (r * n)

/-- Canonical equivalence between `RationalSlopePath m r X Y` and subdiagonal paths. -/
@[expose] def rationalSlopePathEquivSubdiagonal (m r X Y : ℕ) :
    RationalSlopePath m r X Y ≃
      {P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ)) //
        IsSubdiagonal m r P} where
  toFun P :=
    ⟨P.val, (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal
      m r P.val).mp P.property⟩
  invFun P :=
    ⟨P.val, (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal
      m r P.val).mpr P.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence between `RationalDyckPath m r n` and `SubdiagonalPath m r n`. -/
@[expose] def rationalDyckPathEquivSubdiagonalPath (m r n : ℕ) :
    RationalDyckPath m r n ≃ SubdiagonalPath m r n where
  toFun P :=
    ⟨⟨P.val.steps, by simpa [Nat.cast_mul, mul_comm] using P.val.endPoint_eq⟩, fun i ↦ by
      have hi := (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal
        m r P.val).mp P.property i
      simpa only [PaperLib.CylindricPartition.LatticePath.vertex_def] using hi⟩
  invFun P :=
    ⟨⟨P.val.steps, by simpa [Nat.cast_mul, mul_comm] using P.val.endPoint_eq⟩,
      (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal m r _).mpr
        fun i ↦ by simpa only [PaperLib.CylindricPartition.LatticePath.vertex_def] using
            P.property i⟩
  left_inv _ := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)
  right_inv _ := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)

/-- Canonical bijection between `RationalDyckPath m r n` (`m > 0`) and bounded weakly increasing
integer tuples `y : Fin (m * n) → ℤ` with `0 ≤ y t ≤ ⌊r * t / m⌋`. -/
@[expose] def rationalDyckPathEquivMonotone {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    RationalDyckPath m r n ≃
      BoundedMonotoneTuple (fun t : Fin (m * n) ↦ ((r * t.val / m : ℕ) : ℤ)) 0 :=
  (rationalSlopePathEquivSubdiagonal m r (m * n) (r * n)).trans (subdiagonalEquivMonotone hm r n)

@[simp, grind =]
theorem rationalDyckPathEquivMonotone_apply {m : ℕ} (hm : 0 < m) (r n : ℕ)
    (P : RationalDyckPath m r n) (t : Fin (m * n)) :
    (rationalDyckPathEquivMonotone hm r n P).val t = P.val.eastHeight ⟨t.val, by omega⟩ := rfl

/-- There is a unique size-`0` rational-slope Dyck path (the empty path at the origin). -/
theorem card_rationalDyckPath_zero (m r : ℕ) : Fintype.card (RationalDyckPath m r 0) = 1 := by
  rw [Fintype.card_congr (rationalSlopePathEquivSubdiagonal m r (m * 0) (r * 0))]
  convert card_subdiagonal_zero m r using 2

/-- **Kreweras determinant formula for rational-slope Dyck paths**: for `m > 0`, the cardinality
of `RationalDyckPath m r n` equals the determinant of the `(m * n) × (m * n)` Kreweras matrix
with upper boundary `t ↦ ⌊r * t / m⌋` and lower boundary `0`. -/
theorem card_rationalDyckPath_eq_det_krewerasMatrix {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    (Fintype.card (RationalDyckPath m r n) : ℤ) =
      (krewerasMatrix (fun t : Fin (m * n) ↦ ((r * t.val / m : ℕ) : ℤ)) 0).det := by
  rw [Fintype.card_congr (rationalDyckPathEquivMonotone hm r n)]
  exact card_boundedMonotoneTuple_eq_det_krewerasMatrix
    (fun _ _ ht ↦ Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left r (Fin.le_def.mp ht))))
    (fun _ _ _ ↦ le_rfl) fun _ ↦ Nat.cast_nonneg _

end RationalDyckCarriers

/-! ### Raney's Cycle Lemma and Fuss–Catalan Path Enumeration -/

section RaneyFussCatalan

private lemma subdiagonal_end_north (k n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)))
    (hQ : IsSubdiagonal (n : ℤ) ((k * n + 1 : ℕ) : ℤ) Q) :
    Q.steps.take ((k + 1) * n) ++ [true] = Q.steps := by
  have hcf : Q.steps.count false = n := by have := Q.count_false; omega
  have hct : Q.steps.count true = k * n + 1 := by have := Q.count_true; omega
  have hlen : Q.steps.length = (k + 1) * n + 1 := by
    rw [← PaperLib.CylindricPartition.count_false_add_count_true, hcf, hct]; ring
  have hsplit := List.take_succ_eq_append_getElem (l := Q.steps) (i := (k + 1) * n) (by omega)
  rw [show (k + 1) * n + 1 = Q.steps.length by omega, List.take_length] at hsplit
  cases hb : Q.steps[(k + 1) * n]'(by omega)
  · exfalso
    rw [hb] at hsplit
    have hcf' : (Q.steps.take ((k + 1) * n)).count false + 1 = n := by
      have h := congrArg (List.count false) hsplit
      simp only [List.count_append, List.count_cons, List.count_nil, hcf] at h
      simpa using h.symm
    have hct' : (Q.steps.take ((k + 1) * n)).count true = k * n + 1 := by
      have h := congrArg (List.count true) hsplit
      simp only [List.count_append, List.count_cons, List.count_nil, hct] at h
      simpa using h.symm
    have hle := hQ ((k + 1) * n)
    rw [pointElevation_def, PaperLib.CylindricPartition.LatticePath.vertex_def,
      PaperLib.CylindricPartition.endPoint_def] at hle
    dsimp only at hle
    have hx : ((Q.steps.take ((k + 1) * n)).count false : ℤ) = (n : ℤ) - 1 := by omega
    have hy : ((Q.steps.take ((k + 1) * n)).count true : ℤ) = (k * n + 1 : ℕ) := by omega
    rw [zero_add, zero_add, hx, hy] at hle
    have hid : ((k * n + 1 : ℕ) : ℤ) * (n : ℤ) - ((n : ℤ) - 1) * ((k * n + 1 : ℕ) : ℤ) =
        ((k * n + 1 : ℕ) : ℤ) := by ring
    omega
  · rw [hb] at hsplit; exact hsplit.symm

/-- Bijection appending a terminal North step to identify `RationalDyckPath 1 k n` with coprime
subdiagonal paths from `(0, 0)` to `(n, k * n + 1)`. -/
private def rationalDyckOneEquivSubdiagonal (k n : ℕ) :
    RationalDyckPath 1 k n ≃
      {Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)) //
        IsSubdiagonal (n : ℤ) ((k * n + 1 : ℕ) : ℤ) Q} where
  toFun P :=
    let Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)) :=
      ⟨P.val.steps ++ [true], by
        have hcf := P.val.count_false; have hct := P.val.count_true
        ext <;> simp only [PaperLib.CylindricPartition.endPoint_def, List.count_append] <;>
          simp <;> omega⟩
    have hQ : IsSubdiagonal (n : ℤ) ((k * n + 1 : ℕ) : ℤ) Q := by
      have hE : pointElevation (n : ℤ) ((k * n + 1 : ℕ) : ℤ)
          ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)) ≤ 0 := by
        rw [pointElevation_def]; ring_nf; exact le_rfl
      rw [isSubdiagonal_iff_forall_lt hE]
      intro i hi
      have hlen : i ≤ P.val.steps.length := by
        change i < (P.val.steps ++ [true]).length at hi; simp at hi; omega
      have hv : Q.vertex i = P.val.vertex i := by
        simp only [Q, PaperLib.CylindricPartition.LatticePath.vertex_def,
          List.take_append_of_le_length hlen]
      rw [hv, pointElevation_def]
      have hP := (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal
        1 k P.val).mp P.property i
      rw [pointElevation_def] at hP
      have hx0 : 0 ≤ (P.val.vertex i).1 := by
        simp [PaperLib.CylindricPartition.LatticePath.vertex_def,
          PaperLib.CylindricPartition.endPoint_def]
      have hid : (P.val.vertex i).2 * (n : ℤ) - (P.val.vertex i).1 * ((k * n + 1 : ℕ) : ℤ) =
          ((P.val.vertex i).2 * (1 : ℕ) - (P.val.vertex i).1 * (k : ℕ)) * (n : ℤ) -
            (P.val.vertex i).1 := by push_cast; ring
      rw [hid]
      have hmul : ((P.val.vertex i).2 * (1 : ℕ) - (P.val.vertex i).1 * (k : ℕ)) * (n : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hP (Nat.cast_nonneg n)
      linarith
    ⟨Q, hQ⟩
  invFun Q :=
    have hsplit := subdiagonal_end_north k n Q.val Q.property
    have hcf : (Q.val.steps.take ((k + 1) * n)).count false = 1 * n := by
      have hcfQ : Q.val.steps.count false = n := by have := Q.val.count_false; omega
      have h := congrArg (List.count false) hsplit
      simp only [List.count_append, List.count_cons, List.count_nil, hcfQ] at h
      change (Q.val.steps.take ((k + 1) * n)).count false + 0 = n at h; omega
    have hct : (Q.val.steps.take ((k + 1) * n)).count true = k * n := by
      have hctQ : Q.val.steps.count true = k * n + 1 := by have := Q.val.count_true; omega
      have h := congrArg (List.count true) hsplit
      simp only [List.count_append, List.count_cons, List.count_nil, hctQ] at h
      change (Q.val.steps.take ((k + 1) * n)).count true + 1 = k * n + 1 at h; omega
    let P : PaperLib.CylindricPartition.LatticePath (0, 0)
        (((1 * n : ℕ) : ℤ), ((k * n : ℕ) : ℤ)) :=
      ⟨Q.val.steps.take ((k + 1) * n), by
        ext <;> simp only [PaperLib.CylindricPartition.endPoint_def, hcf, hct] <;> simp⟩
    have hP : P.StaysBelowSlope 1 k := by
      rw [PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_isSubdiagonal]
      have hE : pointElevation (1 : ℕ) (k : ℕ) (((1 * n : ℕ) : ℤ), ((k * n : ℕ) : ℤ)) ≤ 0 := by
        rw [pointElevation_def]; push_cast; ring_nf; exact le_rfl
      rw [isSubdiagonal_iff_forall_lt hE]
      intro i hi
      have hlen : i ≤ (k + 1) * n := hi.le.trans (List.length_take_le ((k + 1) * n) Q.val.steps)
      have hv : P.vertex i = Q.val.vertex i := by
        simp only [P, PaperLib.CylindricPartition.LatticePath.vertex_def,
          List.take_take, Nat.min_eq_left hlen]
      have hxle : (P.vertex i).1 ≤ (n : ℤ) := by
        simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
          PaperLib.CylindricPartition.endPoint_def, zero_add]
        have hsub : (P.steps.take i).count false ≤ P.steps.count false :=
          (List.take_sublist i P.steps).count_le false
        have : P.steps.count false = n := by simpa [P] using hcf
        omega
      have hyle : (P.vertex i).2 ≤ ((k * n : ℕ) : ℤ) := by
        simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
          PaperLib.CylindricPartition.endPoint_def, zero_add]
        have hsub : (P.steps.take i).count true ≤ P.steps.count true :=
          (List.take_sublist i P.steps).count_le true
        have : P.steps.count true = k * n := by simpa [P] using hct
        omega
      rw [pointElevation_def]
      rcases eq_or_lt_of_le hxle with hxeq | hxlt
      · rw [hxeq]; push_cast at hyle ⊢; linarith
      · have hQi := Q.property i
        rw [← hv, pointElevation_def] at hQi
        have hid : (P.vertex i).2 * (n : ℤ) - (P.vertex i).1 * ((k * n + 1 : ℕ) : ℤ) =
            ((P.vertex i).2 * (1 : ℕ) - (P.vertex i).1 * (k : ℕ)) * (n : ℤ) -
              (P.vertex i).1 := by push_cast; ring
        rw [hid] at hQi
        by_contra hpos
        have h1 : 1 ≤ (P.vertex i).2 * (1 : ℕ) - (P.vertex i).1 * (k : ℕ) := by omega
        have hn : (n : ℤ) ≤ ((P.vertex i).2 * (1 : ℕ) - (P.vertex i).1 * (k : ℕ)) * (n : ℤ) := by
          simpa using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
        omega
    ⟨P, hP⟩
  left_inv P := by
    apply Subtype.ext; apply PaperLib.CylindricPartition.LatticePath.ext
    have hcf : P.val.steps.count false = n := by have := P.val.count_false; omega
    have hct : P.val.steps.count true = k * n := by have := P.val.count_true; omega
    have hPlen : P.val.steps.length = (k + 1) * n := by
      rw [← PaperLib.CylindricPartition.count_false_add_count_true, hcf, hct]; ring
    change (P.val.steps ++ [true]).take ((k + 1) * n) = P.val.steps
    rw [← hPlen, List.take_left]
  right_inv Q := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext
    (subdiagonal_end_north k n Q.val Q.property))

/-- **Raney's cycle-lemma identity for integral-slope Dyck paths**: for all `k, n : ℕ`,
`(k * n + 1) * Fintype.card (RationalDyckPath 1 k n) = ((k + 1) * n).choose n`. -/
theorem mul_card_rationalDyckPath_one_eq_choose (k n : ℕ) :
    (k * n + 1) * Fintype.card (RationalDyckPath 1 k n) = ((k + 1) * n).choose n := by
  have hcop : Nat.Coprime n (k * n + 1) := by
    rw [Nat.coprime_comm]; simp
  have hab : 0 < n + (k * n + 1) := by omega
  have hcard : Fintype.card (RationalDyckPath 1 k n) =
      (n + (k * n + 1)).choose n / (n + (k * n + 1)) := by
    rw [Fintype.card_congr (rationalDyckOneEquivSubdiagonal k n)]
    exact card_subdiagonal_coprime hcop hab
  have hmul : ((k + 1) * n + 1) * Fintype.card (RationalDyckPath 1 k n) =
      ((k + 1) * n + 1).choose n := by
    have hsum : n + (k * n + 1) = (k + 1) * n + 1 := by ring
    rw [hcard, ← hsum]
    exact Nat.mul_div_cancel' (dvd_choose_of_coprime hcop hab)
  have hbinom := Nat.choose_mul_succ_eq ((k + 1) * n) n
  rw [show (k + 1) * n + 1 - n = k * n + 1 by rw [Nat.succ_mul]; omega, ← hmul] at hbinom
  exact Nat.mul_left_cancel (Nat.succ_pos ((k + 1) * n)) (by linarith)

/-- Integral-slope Dyck paths of slope `k` and size `n` are enumerated by the Fuss–Catalan number
`PaperLib.Nat.fussCatalan k n`. -/
theorem card_rationalDyckPath_one_eq_fussCatalan (k n : ℕ) :
    Fintype.card (RationalDyckPath 1 k n) = PaperLib.Nat.fussCatalan k n := by
  apply Nat.mul_left_cancel (Nat.succ_pos (k * n))
  rw [mul_card_rationalDyckPath_one_eq_choose, PaperLib.Nat.mul_fussCatalan_eq_choose]

/-- Slope-`1` Dyck paths of size `n` are enumerated by the Catalan number `catalan n`. -/
theorem card_rationalDyckPath_one_one_eq_catalan (n : ℕ) :
    Fintype.card (RationalDyckPath 1 1 n) = catalan n := by
  rw [card_rationalDyckPath_one_eq_fussCatalan, PaperLib.Nat.fussCatalan_one_left]

end RaneyFussCatalan

/-! ### Bizley's Partition-Sum Formula for Coprime Rational-Slope Dyck Paths -/

section BizleyFormula

/-- Definitional formula for `Combinatorics.bizleyTerm`. -/
theorem bizleyTerm_def' (m r i : ℕ) :
    bizleyTerm m r i = (((i * (m + r)).choose (i * m) : ℚ) / ((i * (m + r) : ℕ) : ℚ)) := rfl

/-- Bizley's partition sum over integer partitions of `n`:
`∑_{p ⊢ n} ∏_{i=1}^n (bizleyTerm m r i) ^ (c_i(p)) / c_i(p)!`, where `c_i(p) = p.parts.count i`. -/
@[expose] def bizleySum (m r n : ℕ) : ℚ := bizleyH m r n

/-- Unfolding equation for `Combinatorics.bizleySum`. -/
theorem bizleySum_def (m r n : ℕ) :
    bizleySum m r n = ∑ p : Nat.Partition n, ∏ i ∈ Finset.Icc 1 n,
      (bizleyTerm m r i) ^ (p.parts.count i) / ((p.parts.count i).factorial : ℚ) := rfl

@[simp, grind =]
theorem bizleySum_zero (m r : ℕ) : bizleySum m r 0 = 1 := bizleyH_zero m r

@[simp, grind =]
theorem bizleySum_one (m r : ℕ) : bizleySum m r 1 = bizleyTerm m r 1 := bizleyH_one m r

/-- Multiplicity-vector (`Finset.weightedFinsuppAntidiag`) reformulation of `bizleySum m r n`. -/
theorem bizleySum_eq_weightedFinsuppAntidiag (m r n : ℕ) :
    bizleySum m r n =
      ∑ a ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag (fun i ↦ ⟨max 1 i, by omega⟩) n,
        ∏ i ∈ Finset.Icc 1 n, (bizleyTerm m r i) ^ (a i) / ((a i).factorial : ℚ) :=
  bizleyH_eq_weightedFinsuppAntidiag m r n

/-- **Bizley's cyclic-maxima recurrence** for coprime rational-slope Dyck paths: for `m > 0`,
`r > 0`, `Nat.Coprime m r`, and `1 ≤ n`, `n * (m + r) * |RationalDyckPath m r n|` equals
`∑_{i=1}^n ((i * (m + r)).choose (i * m)) * |RationalDyckPath m r (n - i)|`. -/
theorem mul_card_rationalDyckPath_eq_sum {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) {n : ℕ} (hn : 1 ≤ n) :
    n * (m + r) * Fintype.card (RationalDyckPath m r n) =
      ∑ i ∈ Finset.Icc 1 n,
        (i * (m + r)).choose (i * m) * Fintype.card (RationalDyckPath m r (n - i)) := by
  rcases n with _ | k
  · exact absurd hn (by decide)
  · rw [Fintype.card_congr (rationalDyckPathEquivSubdiagonalPath m r (k + 1)),
      mul_card_subdiagonal_eq_sum m r (k + 1) hcop (Nat.add_lt_add hm hr)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_congr (rationalDyckPathEquivSubdiagonalPath m r (k + 1 - i))]

/-- **Bizley's (1954) Formula** for coprime rational-slope Dyck paths: for `m > 0`, `r > 0`,
`Nat.Coprime m r`, and every `n : ℕ`, the number of rational-slope Dyck paths from `(0, 0)` to
`(m * n, r * n)` equals `bizleySum m r n`. -/
theorem card_rationalDyckPath_eq_bizleySum {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) (n : ℕ) :
    (Fintype.card (RationalDyckPath m r n) : ℚ) = bizleySum m r n := by
  rw [Fintype.card_congr (rationalDyckPathEquivSubdiagonalPath m r n)]
  exact card_subdiagonal_eq_bizleyH m r n hcop (Nat.add_lt_add hm hr)

end BizleyFormula

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete coprime rational-slope witness: there are exactly `23` rational-slope Dyck paths of
slope `3 / 2` and size `2` (from `(0, 0)` to `(4, 6)`). -/
theorem card_rationalDyckPath_two_three_two :
    Fintype.card (RationalDyckPath 2 3 2) = 23 := by
  have h0 : Fintype.card (RationalDyckPath 2 3 0) = 1 := card_rationalDyckPath_zero 2 3
  have h1_rec := mul_card_rationalDyckPath_eq_sum (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide : Nat.Coprime 2 3) (n := 1) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, h0, mul_one] at h1_rec
  have h1 : Fintype.card (RationalDyckPath 2 3 1) = 2 := by norm_num [Nat.choose] at h1_rec; omega
  have h2_rec := mul_card_rationalDyckPath_eq_sum (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide : Nat.Coprime 2 3) (n := 2) (by decide)
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h2_rec
  simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, h1, h0,
    show (1 * (2 + 3)).choose (1 * 2) = 10 by decide,
    show (2 * (2 + 3)).choose (2 * 2) = 210 by decide] at h2_rec
  omega

/-- Sharpness of the coprimality hypothesis in Bizley's formula: for `m = 2`, `r = 2`, `n = 1`,
`bizleySum 2 2 1 = 3 / 2 ≠ 2 = Fintype.card (RationalDyckPath 2 2 1)`. -/
theorem exists_not_coprime_bizleySum_ne_card :
    ∃ m r n : ℕ, 0 < m ∧ 0 < r ∧ 1 ≤ n ∧ ¬ Nat.Coprime m r ∧
      bizleySum m r n ≠ (Fintype.card (RationalDyckPath m r n) : ℚ) := by
  refine ⟨2, 2, 1, by decide, by decide, le_rfl, by decide, ?_⟩
  have hdet := card_rationalDyckPath_eq_det_krewerasMatrix (by decide : 0 < 2) 2 1
  have hval : (krewerasMatrix (fun t : Fin (2 * 1) ↦ ((2 * t.val / 2 : ℕ) : ℤ)) 0).det = 2 := by
    rw [Matrix.det_fin_two]; simp [krewerasMatrix_apply, Int.posChoose_def]
  rw [show Fintype.card (RationalDyckPath 2 2 1) = 2 by omega, bizleySum_one, bizleyTerm_def',
    show Nat.choose (1 * (2 + 2)) (1 * 2) = 6 by decide]
  norm_num

end Witnesses

end Combinatorics
