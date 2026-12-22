/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.ModularCRT
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
public import PaperLib.Computability.Complexity.SharpP

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.ParsimoniousPolyTime
import PaperLib.Computability.Complexity.GapP
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.ThreeSAT
import PaperLib.Computability.Complexity.Valiant.Reduction
import PaperLib.LinearAlgebra.Permanent.BlockDiagonal

/-!
# LFKN Permanent Interactive Verification and Fixed-Width `PP` Threshold Reductions

Building on `PaperLib.Computability.Complexity.ModularCRT`, this module formalizes the algebraic
core of the Lund–Fortnow–Karloff–Nisan (LFKN) permanent interactive proof protocol and fixed-width
`PP` permanent-threshold reductions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PP`, `ZeroOnePermanent`, `NatPermanent`, `minorRow0Nat`, `curveMatrixNat`, `lfknRoundCheck`,
  `lfknRoundNext`, `padBoolTable`, `padNatTable`, `encFixedPermQuery`, `decFixedPermQuery`,
  `fixedPermGELang`.

## Main results

* `permanent_laplace_row0`, `exists_curvePermPoly`, `lfknRound_honest`, `card_lfkn_round_bad_le`:
  row-0 Laplace expansion, curve polynomial, and LFKN completeness/soundness (`≤ k ^ 2` bad
  challenges in `Fin p`).
* `exists_pp_zeroOnePermanent_reduction`, `fixedPermGELang_mem_PP`: uniform-dimension Valiant `PP`
  reduction to a 0/1 permanent and `PP`-membership of fixed-width permanent-threshold queries.

## References

* C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic Methods for Interactive Proof Systems*
  (1992), Journal of the ACM 39(4), 859–868, doi:10.1145/146585.146605.
* L. G. Valiant, *The complexity of computing the permanent* (1979), Theoretical Computer Science
  8(2), 189–201, doi:10.1016/0304-3975(79)90044-6.

## Tags

permanent, interactive proofs, LFKN protocol, Laplace expansion, Valiant theorem, PP
-/

public section

namespace PaperLib.Computability.Complexity

open Finset Matrix Polynomial _root_.Computability PaperLib.Computability
  PaperLib.Computability.PolyCombinators

/-! ### 0. Self-Contained `PP`, Table Permanent, and Encoding Primitives -/

/-- Strict-majority probabilistic polynomial time `PP` relative to a finite-alphabet encoding
`ea : α → List αΓ`: `L ∈ PP ea` iff there exist a `#P` counting function `f` (`InSharpP ea f`) and
a polynomial `q` such that `x ∈ L ↔ 2 ^ q.eval (ea x).length < 2 * f x` for all `x`. -/
@[expose] def PP {α αΓ : Type} (ea : α → List αΓ) : Set (Set α) :=
  {L | ∃ (f : α → ℕ) (q : Polynomial ℕ),
    InSharpP ea f ∧ ∀ x, x ∈ L ↔ 2 ^ q.eval (ea x).length < 2 * f x}

/-- Interpret a `List (List Bool)` table as a square `(0, 1)`-matrix over `ℕ`. -/
@[expose] def boolTableMatrix (A : List (List Bool)) : Matrix (Fin A.length) (Fin A.length) ℕ :=
  Matrix.of fun i j ↦ ((A.getD i.val []).getD j.val false).toNat

@[simp] theorem boolTableMatrix_apply (A : List (List Bool)) (i j : Fin A.length) :
    boolTableMatrix A i j = ((A.getD i.val []).getD j.val false).toNat := rfl

/-- Permanent of a `List (List Bool)` table interpreted as a `(0, 1)`-matrix over `ℕ`. -/
@[expose] def ZeroOnePermanent (A : List (List Bool)) : ℕ := (boolTableMatrix A).permanent

/-- Interpret a `List (List ℕ)` table as a square `ℕ`-matrix. -/
@[expose] def tableMatrix (A : List (List ℕ)) : Matrix (Fin A.length) (Fin A.length) ℕ :=
  Matrix.of fun i j ↦ (A.getD i.val []).getD j.val 0

@[simp] theorem tableMatrix_apply (A : List (List ℕ)) (i j : Fin A.length) :
    tableMatrix A i j = (A.getD i.val []).getD j.val 0 := rfl

/-- Permanent of a `List (List ℕ)` table over `ℕ`. -/
@[expose] def NatPermanent (A : List (List ℕ)) : ℕ := (tableMatrix A).permanent

/-- Encoding of a Boolean table `A : List (List Bool)` by row lengths and flattened bits. -/
@[expose] def encodeBoolTable (A : List (List Bool)) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList id (A.map List.length, A.flatten)

/-- Encoding of a natural-number table `A : List (List ℕ)` by row lengths and binary entries. -/
@[expose] def encodeNatTable (A : List (List ℕ)) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList encodeBinaryNatList (A.map List.length, A.flatten)

/-- Fixed-width LSB-first `b`-bit representation of a natural number `n`. -/
@[expose] def lowBits (b n : ℕ) : List Bool :=
  (List.range b).map fun i ↦ (encodeBinaryNat n).getD i false

@[simp] theorem length_lowBits (b n : ℕ) : (lowBits b n).length = b := by simp [lowBits]

private lemma ofBinaryBits_append_replicate_false (xs : List Bool) (k : ℕ) :
    ofBinaryBits (xs ++ List.replicate k false) = ofBinaryBits xs := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  | cons _ _ ih => simp [ih]

private lemma lowBits_eq_encode_append {b n : ℕ} (hn : n < 2 ^ b) :
    lowBits b n = encodeBinaryNat n ++ List.replicate (b - (encodeBinaryNat n).length) false := by
  have hlen := length_encodeBinaryNat_le_of_lt_two_pow n b hn
  apply List.ext_getElem (by simp; omega)
  intro i _ _; simp only [lowBits, List.getElem_map, List.getElem_range]
  by_cases hi : i < (encodeBinaryNat n).length
  · rw [List.getElem_append_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

theorem ofBinaryBits_lowBits {b n : ℕ} (hn : n < 2 ^ b) : ofBinaryBits (lowBits b n) = n := by
  rw [lowBits_eq_encode_append hn, ofBinaryBits_append_replicate_false,
    ofBinaryBits_encodeBinaryNat]

private lemma ofBinaryBits_lt_two_pow (L : List Bool) : ofBinaryBits L < 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons b _ ih =>
    simp only [ofBinaryBits_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

/-- Length of the first framed component in `frameBits u ++ v`. -/
@[expose] def unframeLen (w : List Bool) : ℕ :=
  ((List.range w.length).filter fun i ↦
    (List.range (i + 1)).all fun j ↦ w.getD (2 * j) false).length

/-- First component extracted from `frameBits u ++ v`. -/
@[expose] def unframeFst (w : List Bool) : List Bool :=
  (List.range (unframeLen w)).map fun j ↦ w.getD (2 * j + 1) false

/-- Second component extracted from `frameBits u ++ v`. -/
@[expose] def unframeSnd (w : List Bool) : List Bool := w.drop (2 * unframeLen w + 1)

private lemma unframeLen_le (w : List Bool) : unframeLen w ≤ w.length :=
  (List.length_filter_le _ _).trans_eq List.length_range

private lemma length_unframeFst_le (w : List Bool) : (unframeFst w).length ≤ w.length := by
  simpa [unframeFst] using unframeLen_le w

private lemma length_unframeSnd_le (w : List Bool) : (unframeSnd w).length ≤ w.length := by
  simp [unframeSnd]

private lemma frameBits_getD_even (u v : List Bool) :
    ∀ j < u.length, (frameBits u ++ v).getD (2 * j) false = true := by
  induction u with
  | nil => intro _ hj; cases hj
  | cons _ bs ih =>
    intro j hj; cases j with
    | zero => simp [frameBits]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      simpa [frameBits] using ih j (by simpa using hj)

private lemma frameBits_getD_odd (u v : List Bool) :
    ∀ j < u.length, (frameBits u ++ v).getD (2 * j + 1) false = u.getD j false := by
  induction u with
  | nil => intro _ hj; cases hj
  | cons _ bs ih =>
    intro j hj; cases j with
    | zero => simp [frameBits]
    | succ j =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega]
      simpa [frameBits] using ih j (by simpa using hj)

private lemma frameBits_getD_end (u v : List Bool) :
    (frameBits u ++ v).getD (2 * u.length) false = false := by
  induction u with
  | nil => simp [frameBits]
  | cons _ bs ih =>
    rw [List.length_cons, show 2 * (bs.length + 1) = (2 * bs.length + 1) + 1 by omega]
    simpa [frameBits] using ih

private lemma length_frameBits (u : List Bool) : (frameBits u).length = 2 * u.length + 1 := by
  induction u with
  | nil => simp [frameBits]
  | cons _ _ ih => simp only [frameBits_cons, List.length_cons, ih]; omega

private lemma unframeLen_frameBits_append (u v : List Bool) :
    unframeLen (frameBits u ++ v) = u.length := by
  have hlen : u.length ≤ (frameBits u ++ v).length := by
    rw [List.length_append, length_frameBits]; omega
  have hpred (i : ℕ) : ((List.range (i + 1)).all fun j ↦ (frameBits u ++ v).getD (2 * j) false) =
      decide (i < u.length) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun hall ↦ by_contra fun hge ↦ ?_,
      fun hi j hj ↦ frameBits_getD_even u v j (by have := List.mem_range.mp hj; omega)⟩
    have := hall u.length (List.mem_range.mpr (by omega))
    rw [frameBits_getD_end] at this; cases this
  unfold unframeLen
  rw [show (List.range (frameBits u ++ v).length).filter
        (fun i ↦ (List.range (i + 1)).all fun j ↦ (frameBits u ++ v).getD (2 * j) false) =
      (List.range (frameBits u ++ v).length).filter (fun i ↦ decide (i < u.length)) by
    congr 1; funext i; exact hpred i, length_filter_range_lt _ _ hlen]

private lemma unframeFst_frameBits_append (u v : List Bool) :
    unframeFst (frameBits u ++ v) = u := by
  unfold unframeFst; rw [unframeLen_frameBits_append]
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [List.getElem_map, List.getElem_range]
  rw [frameBits_getD_odd u v j hj2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
    Option.getD_some]

private lemma unframeSnd_frameBits_append (u v : List Bool) :
    unframeSnd (frameBits u ++ v) = v := by
  unfold unframeSnd; rw [unframeLen_frameBits_append, ← length_frameBits u, List.drop_left]

/-! #### Private polynomial-time helpers for tables, framing, and bit slices -/

private lemma getD_flatten_eq {α : Type*} (d : α) :
    ∀ (A : List (List α)) (i j : ℕ),
      (A.getD i []).getD j d =
        if j < (A.getD i []).length then
          A.flatten.getD (((A.map List.length).take i).sum + j) d
        else d
  | [], _, _ => by simp
  | r :: rs, 0, j => by
    simp only [List.getD_cons_zero, List.map_cons, List.take_zero, List.sum_nil, zero_add,
      List.flatten_cons]
    by_cases hj : j < r.length
    · rw [ite_eq_left hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hj]
    · rw [ite_eq_right hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        Option.getD_none]
  | r :: rs, i + 1, j => by
    simp only [List.getD_cons_succ, List.map_cons, List.take_succ_cons, List.sum_cons,
      List.flatten_cons, Nat.add_assoc]
    rw [getD_flatten_eq d rs i j]
    by_cases hj : j < (rs.getD i []).length
    · rw [ite_eq_left hj, ite_eq_left hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [ite_eq_right hj, ite_eq_right hj]

private lemma sum_take_le_sum (L : List ℕ) (i : ℕ) : (L.take i).sum ≤ L.sum := by
  conv_rhs => rw [← List.take_append_drop i L]
  rw [List.sum_append]; omega

private lemma row_length_le_flatten {α : Type*} (A : List (List α)) (i : ℕ) :
    (A.getD i []).length ≤ A.flatten.length := by
  rw [List.length_flatten]; by_cases hi : i < A.length
  · simpa [List.getD_eq_getElem?_getD, hi] using
      List.le_sum_of_mem (List.mem_map.mpr ⟨A[i]'hi, List.getElem_mem hi, rfl⟩)
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hi]

private lemma sum_range_getD_eq_sum_take :
    ∀ (L : List ℕ) (i : ℕ), ∑ r ∈ Finset.range i, L.getD r 0 = (L.take i).sum
  | [], _ => by simp | _ :: _, 0 => by simp
  | _ :: xs, i + 1 => by
    rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons, List.getD_cons_zero, add_comm]
    congr 1; simpa only [List.getD_cons_succ] using sum_range_getD_eq_sum_take xs i

private lemma poly_binToUnary_of_le {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {B n : γ → ℕ} (hB : ComputableInPolyTime ea unaryUnit B)
    (hn : ComputableInPolyTime ea encodeBinaryNat n) (hle : ∀ x, n x ≤ B x) :
    ComputableInPolyTime ea unaryUnit n :=
  (ComputableInPolyTime.count_lt hB
    (((psnd.comp computableInPolyTime_unary_to_binary).prodMk (pfst.comp hn)).comp
      computableInPolyTime_lt_nat_binary)).of_eq fun x ↦ length_filter_range_lt (B x) (n x) (hle x)

private lemma poly_table_rowLen_off {γ γΓ α : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List α)} {r : γ → ℕ}
    (hLens : ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ (A x).map List.length))
    (hBound : ComputableInPolyTime ea unaryUnit (fun x ↦ (A x).flatten.length))
    (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ((A x).getD (r x) []).length) ∧
    ComputableInPolyTime ea unaryUnit (fun x ↦ (((A x).map List.length).take (r x)).sum) :=
  ⟨poly_binToUnary_of_le hBound
      (((hLens.prodMk hr).comp computableInPolyTime_getD_binNatList).of_eq fun x ↦ by
        change ((A x).map List.length).getD (r x) 0 = ((A x).getD (r x) []).length
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        cases (A x)[r x]? <;> rfl)
      fun x ↦ row_length_le_flatten (A x) (r x),
    poly_binToUnary_of_le hBound
      ((computableInPolyTime_sum_range_binNat hr
        (((pfst.comp hLens).prodMk psnd).comp computableInPolyTime_getD_binNatList)).of_eq
        fun x ↦ sum_range_getD_eq_sum_take ((A x).map List.length) (r x))
      fun x ↦ (sum_take_le_sum _ _).trans_eq List.length_flatten.symm⟩

private lemma poly_natTable_parts {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List ℕ)} (hA : ComputableInPolyTime ea encodeNatTable A) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ (A x).map List.length) ∧
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ (A x).flatten) :=
  let hp : ComputableInPolyTime ea (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (fun x ↦ ((A x).map List.length, (A x).flatten)) :=
    computableInPolyTime_of_encode_eq hA fun _ ↦ rfl
  ⟨hp.comp pfst, hp.comp psnd⟩

private lemma poly_natTable_length {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List ℕ)} (hA : ComputableInPolyTime ea encodeNatTable A) :
    ComputableInPolyTime ea unaryUnit (fun c ↦ (A c).length) :=
  ((poly_natTable_parts hA).1.comp computableInPolyTime_length_binNatList).of_eq fun _ ↦ by simp

private lemma poly_natTable_getD {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List ℕ)} {r c : γ → ℕ} (hA : ComputableInPolyTime ea encodeNatTable A)
    (hr : ComputableInPolyTime ea unaryUnit r) (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ ((A x).getD (r x) []).getD (c x) 0) := by
  obtain ⟨hLens, hFlat⟩ := poly_natTable_parts hA
  obtain ⟨hRowLen, hOff⟩ := poly_table_rowLen_off hLens
    (hFlat.comp computableInPolyTime_length_binNatList) hr
  exact ((plt hc hRowLen).ite
    ((hFlat.prodMk (padd hOff hc)).comp computableInPolyTime_getD_binNatList) (pconst 0)).of_eq
    fun x ↦ by rw [getD_flatten_eq 0 (A x) (r x) (c x)]; simp

private lemma poly_build_natTable {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {N : γ → ℕ} {f : (γ × ℕ) × ℕ → ℕ} (hN : ComputableInPolyTime ea unaryUnit N)
    (hf : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBinaryNat f) :
    ComputableInPolyTime ea encodeNatTable
      (fun c ↦ (List.range (N c)).map fun i ↦ (List.range (N c)).map fun j ↦ f ((c, i), j)) :=
  computableInPolyTime_of_encode_eq
    ((computableInPolyTime_build_binNatList hN
      ((pfst.comp hN).comp computableInPolyTime_unary_to_binary)).prodMk
      (computableInPolyTime_build_flatMap_binNatList hN
        (computableInPolyTime_build_binNatList (pfst.comp hN) hf)))
    fun c ↦ by
      simp only [encodeNatTable, List.map_map, ← List.flatMap_def]
      congr 1; refine Prod.ext ?_ rfl
      apply List.ext_getElem (by simp); intro i _ _; simp

private lemma poly_boolTable_parts {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List Bool)} (hA : ComputableInPolyTime ea encodeBoolTable A) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ (A x).map List.length) ∧
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (A x).flatten) :=
  let hp : ComputableInPolyTime ea
      (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      (fun x ↦ ((A x).map List.length, (A x).flatten)) :=
    computableInPolyTime_of_encode_eq hA fun _ ↦ rfl
  ⟨hp.comp pfst, hp.comp psnd⟩

private lemma poly_boolTable_length {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List Bool)} (hA : ComputableInPolyTime ea encodeBoolTable A) :
    ComputableInPolyTime ea unaryUnit (fun c ↦ (A c).length) :=
  ((poly_boolTable_parts hA).1.comp computableInPolyTime_length_binNatList).of_eq fun _ ↦ by simp

private lemma poly_boolTable_getD {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {A : γ → List (List Bool)} {r c : γ → ℕ} (hA : ComputableInPolyTime ea encodeBoolTable A)
    (hr : ComputableInPolyTime ea unaryUnit r) (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea encodeBool (fun x ↦ ((A x).getD (r x) []).getD (c x) false) := by
  obtain ⟨hLens, hFlat⟩ := poly_boolTable_parts hA
  obtain ⟨hRowLen, hOff⟩ := poly_table_rowLen_off hLens (plen hFlat) hr
  exact ((plt hc hRowLen).ite (pget_d hFlat (padd hOff hc)) (pconst false)).of_eq fun x ↦ by
    rw [getD_flatten_eq false (A x) (r x) (c x)]; simp

private lemma poly_build_boolTable {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {N : γ → ℕ} {f : (γ × ℕ) × ℕ → Bool} (hN : ComputableInPolyTime ea unaryUnit N)
    (hf : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool f) :
    ComputableInPolyTime ea encodeBoolTable
      (fun c ↦ (List.range (N c)).map fun i ↦ (List.range (N c)).map fun j ↦ f ((c, i), j)) :=
  computableInPolyTime_of_encode_eq
    ((computableInPolyTime_build_binNatList hN
      ((pfst.comp hN).comp computableInPolyTime_unary_to_binary)).prodMk
      (ComputableInPolyTime.build_flatMap_bool hN
        (ComputableInPolyTime.build_bool_list (pfst.comp hN) hf)))
    fun c ↦ by
      simp only [encodeBoolTable, List.map_map, ← List.flatMap_def]
      congr 1; refine Prod.ext ?_ rfl
      apply List.ext_getElem (by simp); intro i _ _; simp

private lemma poly_list_take :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.take p.2) := by
  have hmin : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ min p.1.length p.2) :=
    ((ple (plen pfst) psnd).ite (plen pfst) psnd).of_eq fun p ↦ by
      by_cases h : p.1.length ≤ p.2 <;> simp [h, Nat.le_of_not_le]
  exact (ComputableInPolyTime.build_bool_list hmin (pget_d (pfst.comp pfst) psnd)).of_eq fun p ↦ by
    apply List.ext_getElem (by simp [min_comm]); intro i _ hi2
    simp [List.getD_eq_getElem?_getD, show i < p.1.length by simp at hi2; omega]

private lemma poly_lowBits {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {b n : γ → ℕ}
    (hb : ComputableInPolyTime ea unaryUnit b) (hn : ComputableInPolyTime ea encodeBinaryNat n) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun c ↦ lowBits (b c) (n c)) :=
  ComputableInPolyTime.build_bool_list hb
    (pget_d (pfst.comp (hn.comp computableInPolyTime_encodeBinaryNat_raw)) psnd)

private lemma poly_frameBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) frameBits := by
  have hbody : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun w : List Bool ↦ (List.range w.length).flatMap fun i ↦ [true, w.getD i false]) :=
    ComputableInPolyTime.build_flatMap_bool (plen (computableInPolyTime_id _))
      (polyTime_list_cons (pconst true)
        ((pget_d pfst psnd).comp computableInPolyTime_list_encodeBool_to_list))
  exact (papp hbody (pconst [false])).of_eq fun w ↦ by
    simp only [frameBits]; congr 1
    induction w with
    | nil => simp
    | cons _ _ ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simpa [Function.comp_def] using ih

private lemma poly_unframeLen :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit unframeLen :=
  ComputableInPolyTime.count_lt (plen (computableInPolyTime_id _))
    (ComputableInPolyTime.forall_lt (padd psnd (pconst 1))
      (pget_d (pfst.comp pfst) (pmul (pconst 2) psnd)))

private lemma poly_unframeFst :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) unframeFst :=
  ComputableInPolyTime.build_bool_list poly_unframeLen
    (pget_d pfst (padd (pmul (pconst 2) psnd) (pconst 1)))

private lemma poly_unframeSnd :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) unframeSnd :=
  polyTime_list_drop (computableInPolyTime_id _)
    (padd (pmul (pconst 2) poly_unframeLen) (pconst 1))

private lemma permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  rw [Matrix.permanent, Matrix.permanent, ← Equiv.sum_comp (Equiv.permCongr e).symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simpa [Matrix.submatrix_apply, Equiv.permCongr_symm_apply] using
    Equiv.prod_comp e fun j ↦ M (σ j) j

/-! ### 1. Row-0 Laplace expansion and LFKN permanent interactive verification -/

/-- **Row-0 Laplace expansion of the matrix permanent** on `Fin (k + 1)`. -/
theorem permanent_laplace_row0 {R : Type*} [CommSemiring R] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.permanent = ∑ j : Fin (k + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  cases k with
  | zero => simp [Matrix.permanent]
  | succ n =>
    rw [← Matrix.permanent_transpose, Matrix.permanent,
      ← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.permanent_transpose, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Fin.prod_univ_succ]

/-- Row-0, column-`j` minor of a `k × k` table (size `(k - 1) × (k - 1)`). -/
def minorRow0Nat (k : ℕ) (A : List (List ℕ)) (j : ℕ) : List (List ℕ) :=
  (List.range (k - 1)).map fun r ↦
    (List.range (k - 1)).map fun c ↦
      (A.getD (r + 1) []).getD (if c < j then c else c + 1) 0

theorem tableMatrixMod_minorRow0Nat {p k : ℕ} (A : List (List ℕ)) (j : Fin (k + 1)) :
    tableMatrixMod p k (minorRow0Nat (k + 1) A j.val) =
      (tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove := by
  ext r c
  simp only [tableMatrixMod_apply, minorRow0Nat, Matrix.submatrix_apply,
    Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt,
    List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Fin.val_succ, Fin.succAbove]
  by_cases hcj : c.val < j.val
  · have hcast : c.castSucc < j := hcj; simp [hcj, hcast]
  · have hcast : ¬ c.castSucc < j := hcj; simp [hcj, hcast]

/-- Degree-`(k - 1)` Lagrange matrix curve interpolating the `k` row-0 minors of `A` at nodes
`1, ..., k` modulo `p`, evaluated at `t`. -/
def curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  let nodes := (List.range k).map (· + 1)
  (List.range (k - 1)).map fun r ↦
    (List.range (k - 1)).map fun c ↦
      let vals := (List.range k).map fun j ↦
        (A.getD (r + 1) []).getD (if c < j then c else c + 1) 0
      lagrangeEvalNat p nodes vals t

private lemma range_succ_nodes_inj {p m : ℕ} (hmp : m < p) :
    Function.Injective (fun j : Fin m ↦ ((j.val + 1 : ℕ) : ZMod p)) := by
  intro a b hab
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

private lemma cast_lagrangeEvalNat_range_succ {p m : ℕ} (hp : p.Prime) (hmp : m < p)
    {P : (ZMod p)[X]} (hdeg : P.natDegree < m) {ys : List ℕ}
    (hy : ∀ j : Fin m, (ys.getD j.val 0 : ZMod p) = P.eval ((j.val + 1 : ℕ) : ZMod p)) (t : ℕ) :
    (lagrangeEvalNat p ((List.range m).map (· + 1)) ys t : ZMod p) = P.eval (t : ZMod p) := by
  let xs := (List.range m).map (· + 1)
  have hxs_len : xs.length = m := by simp [xs]
  have hinj : ∀ a b : Fin xs.length, (xs[a.val] : ZMod p) = (xs[b.val] : ZMod p) → a = b := by
    intro a b hab
    have h1 : xs[a.val] = a.val + 1 := by simp [xs]
    have h2 : xs[b.val] = b.val + 1 := by simp [xs]
    rw [h1, h2] at hab
    have hfin : (⟨a.val, hxs_len ▸ a.isLt⟩ : Fin m) = ⟨b.val, hxs_len ▸ b.isLt⟩ :=
      range_succ_nodes_inj hmp hab
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
  have hy' : ∀ j : Fin xs.length, (ys.getD j.val 0 : ZMod p) = P.eval (xs[j.val] : ZMod p) := by
    intro j; rw [show xs[j.val] = j.val + 1 by simp [xs]]; exact hy ⟨j.val, hxs_len ▸ j.isLt⟩
  exact cast_lagrangeEvalNat_eq_eval hp hinj (hxs_len ▸ hdeg) hy' t

private lemma natDegree_interpolate_le {p m : ℕ} [Fact p.Prime] {v : Fin (m + 1) → ZMod p}
    (hv : Function.Injective v) (f : Fin (m + 1) → ZMod p) :
    (Lagrange.interpolate univ v f).natDegree ≤ m := by
  have hlt : (Lagrange.interpolate univ v f).degree < (m + 1 : ℕ) := by
    simpa only [card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := univ) (v := v) f hv.injOn
  by_cases h0 : Lagrange.interpolate univ v f = 0
  · simp [h0]
  · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt)

/-- **Algebraic permanent curve polynomial**: for `p.Prime`, `k + 1 < p`, and any
`(k + 1) × (k + 1)` table `A`, `t ↦ perm(curveMatrixNat (k + 1) p A t)` is the evaluation of a
univariate polynomial `Q : (ZMod p)[X]` of degree at most `k ^ 2` whose values at `j + 1`
(`j : Fin (k + 1)`) equal the row-0 minor permanents of `A`. -/
theorem exists_curvePermPoly {p k : ℕ} (hp : p.Prime) (hkp : k + 1 < p) (A : List (List ℕ)) :
    ∃ Q : (ZMod p)[X], Q.natDegree ≤ k ^ 2 ∧
      (∀ t : ℕ, Q.eval (t : ZMod p) =
        (tableMatrixMod p k (curveMatrixNat (k + 1) p A t)).permanent) ∧
      (∀ j : Fin (k + 1), Q.eval ((j.val + 1 : ℕ) : ZMod p) =
        ((tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove).permanent) := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin (k + 1) → ZMod p := fun j ↦ ((j.val + 1 : ℕ) : ZMod p)
  have hvinj : Function.Injective v := range_succ_nodes_inj hkp
  let entryPoly (r c : Fin k) : (ZMod p)[X] :=
    Lagrange.interpolate univ v fun j : Fin (k + 1) ↦
      (((A.getD (r.val + 1) []).getD (if c.val < j.val then c.val else c.val + 1) 0 : ℕ) : ZMod p)
  have hentry_deg (r c : Fin k) : (entryPoly r c).natDegree ≤ k := natDegree_interpolate_le hvinj _
  have hentry_eval_node (r c : Fin k) (j : Fin (k + 1)) :
      (entryPoly r c).eval (v j) =
        ((tableMatrixMod p (k + 1) A).submatrix Fin.succ j.succAbove) r c := by
    rw [Lagrange.eval_interpolate_at_node _ hvinj.injOn (mem_univ j)]
    simp only [tableMatrixMod_apply, Matrix.submatrix_apply, Fin.val_succ, Fin.succAbove]
    by_cases hcj : c.val < j.val
    · have hcast : c.castSucc < j := hcj; simp [hcj, hcast]
    · have hcast : ¬ c.castSucc < j := hcj; simp [hcj, hcast]
  have hentry_eval_nat (r c : Fin k) (t : ℕ) :
      (entryPoly r c).eval (t : ZMod p) =
        tableMatrixMod p k (curveMatrixNat (k + 1) p A t) r c := by
    let ys := (List.range (k + 1)).map fun j ↦
      (A.getD (r.val + 1) []).getD (if c.val < j then c.val else c.val + 1) 0
    rw [← cast_lagrangeEvalNat_range_succ hp hkp (Nat.lt_succ_of_le (hentry_deg r c))
      (ys := ys) (fun j ↦ by
        rw [show ((j.val + 1 : ℕ) : ZMod p) = v j from rfl,
          Lagrange.eval_interpolate_at_node _ hvinj.injOn (mem_univ j)]
        simp [ys, List.getD_eq_getElem?_getD, j.isLt]) t]
    simp only [tableMatrixMod_apply, curveMatrixNat, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt,
      List.getElem?_range c.isLt, Option.map_some, Option.getD_some, ys]
  let Q : (ZMod p)[X] := (Matrix.of entryPoly).permanent
  refine ⟨Q, ?_, fun t ↦ ?_, fun j ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦
      (Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i : Fin k, (entryPoly (σ i) i).natDegree
        ≤ ∑ _i : Fin k, k := Finset.sum_le_sum fun i _ ↦ hentry_deg (σ i) i
      _ = k ^ 2 := by simp [sq]
  · simp only [Q, Matrix.permanent, eval_finsetSum, eval_prod, Matrix.of_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ hentry_eval_nat (σ i) i t
  · simp only [Q, Matrix.permanent, eval_finsetSum, eval_prod, Matrix.of_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ hentry_eval_node (σ i) i j

/-- LFKN single-round sum check: verify `v ≡ ∑_{j < k} A[0, j] * msg[j] (mod p)`. -/
def lfknRoundCheck (k p v : ℕ) (A : List (List ℕ)) (msg : List ℕ) : Bool :=
  let s := ((List.range k).foldl (fun acc j ↦
    (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0) % p
  decide (v % p = s)

/-- LFKN single-round state update on challenge `r`: `(curveMatrixNat k p A r, g(r))` where `g` is
interpolated from `msg` at nodes `1, ..., (k - 1) ^ 2 + 1`. -/
def lfknRoundNext (k p : ℕ) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) : List (List ℕ) × ℕ :=
  let degNodes := (List.range ((k - 1) ^ 2 + 1)).map (· + 1)
  (curveMatrixNat k p A r, lagrangeEvalNat p degNodes msg r)

private lemma lfknRoundCheck_eq_true_iff {k p v : ℕ} (hp : p.Prime)
    (A : List (List ℕ)) (msg : List ℕ) :
    lfknRoundCheck (k + 1) p v A msg = true ↔
      (v : ZMod p) =
        ∑ j : Fin (k + 1),
          tableMatrixMod p (k + 1) A 0 j * (msg.getD j.val 0 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold lfknRoundCheck; rw [decide_eq_true_eq]
  have hfold : ∀ m,
      (((List.range m).foldl (fun acc j ↦
          (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0 : ℕ) : ZMod p) =
        ∑ j : Fin m,
          (((A.getD 0 []).getD j.val 0 : ℕ) : ZMod p) * (msg.getD j.val 0 : ZMod p) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ZMod.natCast_mod,
        Nat.cast_add, ih, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod,
        Fin.sum_univ_castSucc]; rfl
  constructor
  · intro h
    have hcast := congrArg (Nat.cast (R := ZMod p)) h
    rw [ZMod.natCast_mod, ZMod.natCast_mod, hfold (k + 1)] at hcast
    simpa only [tableMatrixMod_apply, Fin.val_zero] using hcast
  · intro h
    have hcast : ((v % p : ℕ) : ZMod p) =
        ((((List.range (k + 1)).foldl (fun acc j ↦
          (acc + (((A.getD 0 []).getD j 0) % p) * (msg.getD j 0 % p)) % p) 0) % p : ℕ) :
            ZMod p) := by
      rw [ZMod.natCast_mod, ZMod.natCast_mod, hfold (k + 1)]
      simpa only [tableMatrixMod_apply, Fin.val_zero] using h
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval

/-- **LFKN single-round completeness**: when `v` equals `perm(A) mod p` and `msg[a]` equals
`perm(curveMatrixNat (k + 1) p A (a + 1)) mod p` for all `a < k ^ 2 + 1` (`1 ≤ k`), the round check
passes and for every challenge `r`, the updated claim equals `perm(A_next) mod p`. -/
theorem lfknRound_honest {p k v : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ^ 2 + 1 < p)
    (A : List (List ℕ)) (msg : List ℕ)
    (hv : (v : ZMod p) = (tableMatrixMod p (k + 1) A).permanent)
    (hmsg : ∀ a : Fin (k ^ 2 + 1),
      (msg.getD a.val 0 : ZMod p) =
        (tableMatrixMod p k (curveMatrixNat (k + 1) p A (a.val + 1))).permanent) (r : ℕ) :
    lfknRoundCheck (k + 1) p v A msg = true ∧
      ((lfknRoundNext (k + 1) p A msg r).2 : ZMod p) =
        (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r).1).permanent := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_le_sq : k + 1 ≤ k ^ 2 + 1 := by nlinarith
  obtain ⟨Q, hQdeg, hQeval, hQnode⟩ := exists_curvePermPoly hp (lt_of_le_of_lt hk_le_sq hkp) A
  refine ⟨?_, ?_⟩
  · rw [lfknRoundCheck_eq_true_iff hp, hv, permanent_laplace_row0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [hmsg ⟨j.val, lt_of_lt_of_le j.isLt hk_le_sq⟩, ← hQeval (j.val + 1), hQnode j]
  · dsimp only [lfknRoundNext]
    rw [Nat.add_sub_cancel,
      cast_lagrangeEvalNat_range_succ hp hkp (Nat.lt_succ_of_le hQdeg)
        (fun a ↦ (hmsg a).trans (hQeval (a.val + 1)).symm) r, hQeval r]

/-- **LFKN single-round algebraic soundness**: if `(v : ZMod p) ≠ perm(A)` yet `lfknRoundCheck`
passes on `msg`, then at most `k ^ 2` challenges `r : Fin p` satisfy
`v_next(r) = perm(A_next(r))`. -/
theorem card_lfkn_round_bad_le {p k v : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k ^ 2 + 1 < p)
    (A : List (List ℕ)) (msg : List ℕ)
    (hfalse : (v : ZMod p) ≠ (tableMatrixMod p (k + 1) A).permanent)
    (hchk : lfknRoundCheck (k + 1) p v A msg = true) :
    ((univ : Finset (Fin p)).filter fun r : Fin p ↦
        ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) =
          (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r.val).1).permanent).card ≤
      k ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hk_le_sq : k + 1 ≤ k ^ 2 + 1 := by nlinarith
  obtain ⟨Q, hQdeg, hQeval, hQnode⟩ := exists_curvePermPoly hp (lt_of_le_of_lt hk_le_sq hkp) A
  let nodes : Fin (k ^ 2 + 1) → ZMod p := fun a ↦ ((a.val + 1 : ℕ) : ZMod p)
  have hnodes_inj : Function.Injective nodes := range_succ_nodes_inj hkp
  let G : (ZMod p)[X] := Lagrange.interpolate univ nodes fun a ↦ (msg.getD a.val 0 : ZMod p)
  have hGdeg : G.natDegree ≤ k ^ 2 := natDegree_interpolate_le hnodes_inj _
  have hG_eval (r : Fin p) :
      ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) = G.eval (r.val : ZMod p) := by
    dsimp only [lfknRoundNext]; rw [Nat.add_sub_cancel]
    exact cast_lagrangeEvalNat_range_succ hp hkp (Nat.lt_succ_of_le hGdeg)
      (fun a ↦ (Lagrange.eval_interpolate_at_node (s := univ) (v := nodes)
        (fun i ↦ (msg.getD i.val 0 : ZMod p)) hnodes_inj.injOn (mem_univ a)).symm) r.val
  have hGneQ : G - Q ≠ 0 := by
    intro h0; have hGQ : G = Q := sub_eq_zero.mp h0; apply hfalse
    rw [(lfknRoundCheck_eq_true_iff hp A msg).mp hchk, permanent_laplace_row0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have hj_lt : j.val < k ^ 2 + 1 := lt_of_lt_of_le j.isLt hk_le_sq
    have hnode := Lagrange.eval_interpolate_at_node (s := univ) (v := nodes)
      (fun i ↦ (msg.getD i.val 0 : ZMod p)) hnodes_inj.injOn (mem_univ (⟨j.val, hj_lt⟩ : Fin _))
    rw [show (msg.getD j.val 0 : ZMod p) = G.eval (nodes ⟨j.val, hj_lt⟩) from hnode.symm, hGQ]
    exact hQnode j
  have hcast_inj : Function.Injective (fun r : Fin p ↦ (r.val : ZMod p)) := fun a b hab ↦ by
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] at hval; exact Fin.ext hval
  let S := (univ : Finset (Fin p)).filter fun r : Fin p ↦
    ((lfknRoundNext (k + 1) p A msg r.val).2 : ZMod p) =
      (tableMatrixMod p k (lfknRoundNext (k + 1) p A msg r.val).1).permanent
  have himg_sub : S.image (fun r : Fin p ↦ (r.val : ZMod p)) ⊆ (G - Q).roots.toFinset := by
    intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx; rw [mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hGneQ, Polynomial.IsRoot, Polynomial.eval_sub,
      sub_eq_zero, ← hG_eval r]
    exact hr.2.trans (hQeval r.val).symm
  calc S.card = (S.image (fun r : Fin p ↦ (r.val : ZMod p))).card :=
        (Finset.card_image_of_injective S hcast_inj).symm
    _ ≤ (G - Q).roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ (G - Q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (G - Q).natDegree := Polynomial.card_roots' _
    _ ≤ max G.natDegree Q.natDegree := Polynomial.natDegree_sub_le G Q
    _ ≤ k ^ 2 := max_le hGdeg hQdeg

theorem computableInPolyTime_curveMatrixNat {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {k p : γ → ℕ} {A : γ → List (List ℕ)} {t : γ → ℕ} (hk : ComputableInPolyTime ea unaryUnit k)
    (hp : ComputableInPolyTime ea unaryUnit p) (hA : ComputableInPolyTime ea encodeNatTable A)
    (ht : ComputableInPolyTime ea encodeBinaryNat t) :
    ComputableInPolyTime ea encodeNatTable (fun c ↦ curveMatrixNat (k c) (p c) (A c) (t c)) := by
  have hc : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) ea
      (fun q : (γ × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hnodes := computableInPolyTime_build_binNatList (hc.comp hk)
    ((padd psnd (pconst 1)).comp computableInPolyTime_unary_to_binary)
  have hcol : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit) unaryUnit
      (fun s : ((γ × ℕ) × ℕ) × ℕ ↦ if s.1.2 < s.2 then s.1.2 else s.1.2 + 1) :=
    ((plt (pfst.comp psnd) psnd).ite (pfst.comp psnd) (padd (pfst.comp psnd) (pconst 1))).of_eq
      fun s ↦ by by_cases h : s.1.2 < s.2 <;> simp [h]
  have hvals := computableInPolyTime_build_binNatList (hc.comp hk)
    (poly_natTable_getD ((pfst.comp hc).comp hA)
      (padd (pfst.comp (pfst.comp psnd)) (pconst 1)) hcol)
  exact poly_build_natTable (psub hk (pconst 1))
    (computableInPolyTime_lagrangeEvalNat (hc.comp hp) hnodes hvals (hc.comp ht))

theorem computableInPolyTime_lfknRoundCheck {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {k p v : γ → ℕ} {A : γ → List (List ℕ)} {msg : γ → List ℕ}
    (hk : ComputableInPolyTime ea unaryUnit k) (hp : ComputableInPolyTime ea unaryUnit p)
    (hv : ComputableInPolyTime ea encodeBinaryNat v)
    (hA : ComputableInPolyTime ea encodeNatTable A)
    (hmsg : ComputableInPolyTime ea encodeBinaryNatList msg) :
    ComputableInPolyTime ea encodeBool
      (fun c ↦ lfknRoundCheck (k c) (p c) (v c) (A c) (msg c)) := by
  have hp_b := hp.comp computableInPolyTime_unary_to_binary
  have hterm : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
      (fun q : γ × ℕ ↦
        (((A q.1).getD 0 []).getD q.2 0 % p q.1) * ((msg q.1).getD q.2 0 % p q.1)) :=
    ((((poly_natTable_getD (pfst.comp hA) (pconst 0) psnd).prodMk (pfst.comp hp_b)).comp
      computableInPolyTime_mod_nat_binary).prodMk
      (((((pfst.comp hmsg).prodMk psnd).comp computableInPolyTime_getD_binNatList).prodMk
        (pfst.comp hp_b)).comp computableInPolyTime_mod_nat_binary)).comp
      computableInPolyTime_mul_nat_binary
  have hs := ((computableInPolyTime_sum_range_binNat hk hterm).prodMk hp_b).comp
    computableInPolyTime_mod_nat_binary
  exact (((hv.prodMk hp_b).comp computableInPolyTime_mod_nat_binary |>.prodMk hs).comp
    computableInPolyTime_eq_nat_binary).of_eq fun c ↦ by
    unfold lfknRoundCheck
    have hfold_mod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        (l.foldl (fun acc j ↦ (acc + f j) % p c) init) % p c = (init + (l.map f).sum) % p c := by
      intro l f; induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum_eq : (∑ j ∈ Finset.range (k c),
        (((A c).getD 0 []).getD j 0 % p c) * ((msg c).getD j 0 % p c)) =
        ((List.range (k c)).map fun j ↦
          (((A c).getD 0 []).getD j 0 % p c) * ((msg c).getD j 0 % p c)).sum := by
      rw [← List.sum_toFinset _ List.nodup_range]; simp [List.toFinset_range]
    rw [hfold_mod, Nat.zero_add, ← hsum_eq]; rfl

theorem computableInPolyTime_lfknRoundNext {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {k p r : γ → ℕ} {A : γ → List (List ℕ)} {msg : γ → List ℕ}
    (hk : ComputableInPolyTime ea unaryUnit k) (hp : ComputableInPolyTime ea unaryUnit p)
    (hA : ComputableInPolyTime ea encodeNatTable A)
    (hmsg : ComputableInPolyTime ea encodeBinaryNatList msg)
    (hr : ComputableInPolyTime ea encodeBinaryNat r) :
    ComputableInPolyTime ea (encodeProdList encodeNatTable encodeBinaryNat)
      (fun c ↦ lfknRoundNext (k c) (p c) (A c) (msg c) (r c)) := by
  have hdeg : ComputableInPolyTime ea unaryUnit (fun c ↦ (k c - 1) ^ 2 + 1) :=
    (padd (pmul (psub hk (pconst 1)) (psub hk (pconst 1))) (pconst 1)).of_eq fun c ↦ by ring
  have hnodes := computableInPolyTime_build_binNatList hdeg
    ((padd psnd (pconst 1)).comp computableInPolyTime_unary_to_binary)
  exact (computableInPolyTime_curveMatrixNat hk hp hA hr).prodMk
    (computableInPolyTime_lagrangeEvalNat hp hnodes hmsg hr)

@[simp] theorem length_curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t : ℕ) :
    (curveMatrixNat k p A t).length = k - 1 := by simp [curveMatrixNat]

theorem row_length_curveMatrixNat (k p : ℕ) (A : List (List ℕ)) (t r : ℕ) (hr : r < k - 1) :
    ((curveMatrixNat k p A t).getD r []).length = k - 1 := by
  simp [curveMatrixNat, List.getD_eq_getElem?_getD, hr]

theorem entry_lt_curveMatrixNat {k p : ℕ} (hp : 0 < p) (A : List (List ℕ)) (t r c : ℕ)
    (hr : r < k - 1) (hc : c < k - 1) : ((curveMatrixNat k p A t).getD r []).getD c 0 < p := by
  simp only [curveMatrixNat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hr, List.getElem?_range hc, Option.map_some, Option.getD_some]
  exact lagrangeEvalNat_lt hp _ _ _

@[simp] theorem lfknRoundNext_fst (k p : ℕ) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) :
    (lfknRoundNext k p A msg r).1 = curveMatrixNat k p A r := by rfl

theorem lfknRoundNext_snd_lt {k p : ℕ} (hp : 0 < p) (A : List (List ℕ)) (msg : List ℕ) (r : ℕ) :
    (lfknRoundNext k p A msg r).2 < p := lagrangeEvalNat_lt hp _ _ _

/-! ### 2. Uniform-dimension Valiant `PP` reduction and fixed-width `PermGE ∈ PP` -/

private lemma permanent_padMatrix {m N : ℕ} (hN : m ≤ N) (M : Matrix (Fin m) (Fin m) ℕ)
    (P : Matrix (Fin N) (Fin N) ℕ)
    (hP : ∀ r c : Fin N, P r c = if hr : r.val < m then
      if hc : c.val < m then M ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else if r.val = c.val then 1 else 0) : P.permanent = M.permanent := by
  let e : Fin N ≃ Fin m ⊕ Fin (N - m) :=
    (finCongr (show N = m + (N - m) by omega)).trans finSumFinEquiv.symm
  have heL (i : Fin m) : (e.symm (Sum.inl i)).val = i.val := by simp [e]
  have heR (i : Fin (N - m)) : (e.symm (Sum.inr i)).val = m + i.val := by simp [e]
  have hsub : P.submatrix e.symm e.symm =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (N - m)) _ ℕ) := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.submatrix_apply, hP, Matrix.fromBlocks_apply₁₁]; simp [heL, i.isLt, j.isLt]
    · rw [Matrix.submatrix_apply, hP, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp [heL, heR, i.isLt, show ¬ m + j.val < m by omega]
    · rw [Matrix.submatrix_apply, hP, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp [heL, heR, show ¬ m + i.val < m by omega, show ¬ m + i.val = j.val by omega]
    · rw [Matrix.submatrix_apply, hP, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      simp only [heR, show ¬ m + i.val < m by omega, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hij, hne]
  rw [← permanent_submatrix_equiv e.symm P, hsub, Matrix.permanent_fromBlocks_zero,
    Matrix.permanent_one, mul_one]

/-- Pad a Boolean table `A` of size `m ≤ N` to an `N × N` Boolean table by adjoining an
`(N - m) × (N - m)` identity block, preserving `ZeroOnePermanent`. -/
def padBoolTable (N : ℕ) (A : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if i < A.length then if j < A.length then (A.getD i []).getD j false else false
    else decide (i = j)

@[simp] theorem length_padBoolTable (N : ℕ) (A : List (List Bool)) :
    (padBoolTable N A).length = N := by simp [padBoolTable]

theorem zeroOnePermanent_padBoolTable {N : ℕ} {A : List (List Bool)} (hN : A.length ≤ N) :
    ZeroOnePermanent (padBoolTable N A) = ZeroOnePermanent A := by
  rw [ZeroOnePermanent, ZeroOnePermanent,
    ← permanent_submatrix_equiv (finCongr (length_padBoolTable N A)).symm]
  refine permanent_padMatrix hN (boolTableMatrix A) _ fun r c ↦ ?_
  rw [Matrix.submatrix_apply, boolTableMatrix_apply]
  change ((padBoolTable N A).getD r.val [] |>.getD c.val false).toNat = _
  simp only [padBoolTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range r.isLt, List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
  split_ifs with hr hc heq <;> simp_all

private def zeroOneMatToTable (M : ZeroOneMat) : List (List Bool) :=
  (List.finRange M.1).map fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j

private lemma zeroOnePermanent_zeroOneMatToTable (M : ZeroOneMat) :
    ZeroOnePermanent (zeroOneMatToTable M) = zeroOnePermCount M := by
  let e : Fin (zeroOneMatToTable M).length ≃ Fin M.1 := finCongr (by simp [zeroOneMatToTable])
  have hsub :
      (boolTableMatrix (zeroOneMatToTable M)).submatrix e.symm e.symm =
        M.2.map fun b ↦ if b then (1 : ℕ) else 0 := by
    ext i j
    rw [Matrix.submatrix_apply, boolTableMatrix_apply, Matrix.map_apply]
    change ((zeroOneMatToTable M).getD i.val [] |>.getD j.val false).toNat = _
    simp only [zeroOneMatToTable, getD_map_finRange _ _ i.isLt, getD_map_finRange _ _ j.isLt]
    cases M.2 i j <;> rfl
  rw [ZeroOnePermanent, ← permanent_submatrix_equiv e.symm, hsub, zeroOnePermCount_def]

private lemma poly_zeroOneMatToTable :
    ComputableInPolyTime encodeZeroOneMatrix encodeBoolTable zeroOneMatToTable := by
  have hswap : ComputableInPolyTime encodeZeroOneMatrix
      (encodeProdList unaryUnit (id : List Bool → List Bool))
      (fun M : ZeroOneMat ↦
        (M.1, (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j)) :=
    (computableInPolyTime_map Sum.swap).reencode fun M ↦ by
      simp [encodeZeroOneMatrix_def, List.map_map, Function.comp_def]
  have hdim := hswap.comp (computableInPolyTime_fst unaryUnit (id : List Bool → List Bool))
  have hbits := hswap.comp (computableInPolyTime_snd unaryUnit (id : List Bool → List Bool))
  exact computableInPolyTime_of_encode_eq
    ((computableInPolyTime_build_binNatList hdim
      ((pfst.comp hdim).comp computableInPolyTime_unary_to_binary)).prodMk hbits)
    fun M ↦ by
      simp only [encodeBoolTable, zeroOneMatToTable, List.map_map, ← List.flatMap_def]
      congr 1; refine Prod.ext ?_ rfl
      apply List.ext_getElem (by simp); intro i _ _; simp

/-- **Uniform-dimension Valiant `PP` reduction**: every `L ∈ PP id` reduces in polynomial time
to a single `N(|x|) × N(|x|)` 0/1 matrix `mat x` (`1 ≤ N n`) plus a polynomial-time post-decision
predicate `decidePost (x, ZeroOnePermanent (mat x))`. -/
theorem exists_pp_zeroOnePermanent_reduction {L : Set (List Bool)}
    (hL : L ∈ PP (id : List Bool → List Bool)) :
    ∃ (N : ℕ → ℕ) (mat : List Bool → List (List Bool)) (decidePost : List Bool × ℕ → Bool),
      ComputableInPolyTime unaryUnit unaryUnit N ∧
      ComputableInPolyTime (id : List Bool → List Bool) encodeBoolTable mat ∧
      ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) encodeBinaryNat)
        encodeBool decidePost ∧
      (∀ n, 1 ≤ N n) ∧
      (∀ x, (mat x).length = N x.length) ∧
      (∀ x, x ∈ L ↔ decidePost (x, ZeroOnePermanent (mat x)) = true) := by
  obtain ⟨f, q, hf, hLq⟩ := hL
  obtain ⟨red, hred_poly, hred_card⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hf
  let r (x : List Bool) : List (List Bool) := zeroOneMatToTable (valiantMat (red x))
  have hr : ComputableInPolyTime (id : List Bool → List Bool) encodeBoolTable r :=
    (hred_poly.comp computableInPolyTime_valiantMat).comp poly_zeroOneMatToTable
  obtain ⟨pN, hpN⟩ := (poly_boolTable_length hr).exists_output_length_poly
  let N (n : ℕ) : ℕ := pN.eval n + 1
  have hN_poly : ComputableInPolyTime unaryUnit unaryUnit N :=
    (padd (computableInPolyTime_evalPoly_unary unaryUnit pN) (pconst 1)).of_eq fun n ↦ by simp [N]
  let mat (x : List Bool) : List (List Bool) := padBoolTable (N x.length) (r x)
  have hmat_poly : ComputableInPolyTime (id : List Bool → List Bool) encodeBoolTable mat := by
    let encS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
    have hNx := (plen (computableInPolyTime_id _)).comp hN_poly
    have hr' : ComputableInPolyTime encS encodeBoolTable (fun s : (List Bool × ℕ) × ℕ ↦ r s.1.1) :=
      (pfst.comp pfst).comp hr
    have hrlen' := poly_boolTable_length hr'
    have hi : ComputableInPolyTime encS unaryUnit (fun s : (List Bool × ℕ) × ℕ ↦ s.1.2) :=
      pfst.comp psnd
    have hj : ComputableInPolyTime encS unaryUnit (fun s : (List Bool × ℕ) × ℕ ↦ s.2) := psnd
    have hcell := (plt hi hrlen').ite
      ((plt hj hrlen').ite (poly_boolTable_getD hr' hi hj) (pconst false)) (peq hi hj)
    exact (poly_build_boolTable hNx hcell).of_eq fun x ↦ by
      simp only [mat, padBoolTable]; congr 1; funext i; congr 1; funext j
      by_cases h1 : i < (r x).length <;> by_cases h2 : j < (r x).length <;> simp [h1, h2]
  let post (p : List Bool × ℕ) : ℕ :=
    (p.2 % 2 ^ valiantK (red p.1)) / 2 ^ (3 * (red p.1).clauses.length)
  let encP := encodeProdList (id : List Bool → List Bool) encodeBinaryNat
  have hpost : ComputableInPolyTime encP encodeBinaryNat post := by
    have hred1 : ComputableInPolyTime encP encodeThreeSAT (fun p : List Bool × ℕ ↦ red p.1) :=
      pfst.comp hred_poly
    have hmodPow := (hred1.comp computableInPolyTime_valiantK).comp
      computableInPolyTime_two_pow_unary_to_binary
    have hdivPow := (pmul (computableInPolyTime_const encP unaryUnit 3)
      (hred1.comp computableInPolyTime_numClauses_threeSAT)).comp
        computableInPolyTime_two_pow_unary_to_binary
    exact (((psnd.prodMk hmodPow).comp computableInPolyTime_mod_nat_binary).prodMk hdivPow).comp
      computableInPolyTime_div_nat_binary
  let decidePost (p : List Bool × ℕ) : Bool := decide (2 ^ q.eval p.1.length < 2 * post p)
  have hdec_poly : ComputableInPolyTime encP encodeBool decidePost := by
    have hpow :=
      ((computableInPolyTime_fst (id : List Bool → List Bool) encodeBinaryNat).comp
        (computableInPolyTime_evalPoly_unary (id : List Bool → List Bool) q)).comp
        computableInPolyTime_two_pow_unary_to_binary
    have h2p := ((computableInPolyTime_const encP encodeBinaryNat 2).prodMk hpost).comp
      computableInPolyTime_mul_nat_binary
    exact (hpow.prodMk h2p).comp computableInPolyTime_lt_nat_binary
  refine ⟨N, mat, decidePost, hN_poly, hmat_poly, hdec_poly, fun _ ↦ Nat.succ_pos _,
    fun x ↦ length_padBoolTable _ _, fun x ↦ ?_⟩
  have hr_le : (r x).length ≤ N x.length := by
    have := hpN x; simp only [length_unaryUnit, id_eq] at this; dsimp [N]; omega
  have hpost_eq : post (x, ZeroOnePermanent (mat x)) = f x := by
    dsimp only [post, mat]
    rw [zeroOnePermanent_padBoolTable hr_le, zeroOnePermanent_zeroOneMatToTable,
      ← natCard_threeSAT_eq_valiantMat_perm (red x), ← hred_card x]
  rw [hLq x, ← hpost_eq]; simp [decidePost]

/-- Pad a natural-number table `A` of size `m ≤ N` to an `N × N` table by adjoining an
`(N - m) × (N - m)` identity block, preserving `NatPermanent`. -/
def padNatTable (N : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if i < A.length then if j < A.length then (A.getD i []).getD j 0 else 0
    else if i = j then 1 else 0

@[simp] theorem length_padNatTable (N : ℕ) (A : List (List ℕ)) :
    (padNatTable N A).length = N := by simp [padNatTable]

theorem row_length_padNatTable (N : ℕ) (A : List (List ℕ)) (i : ℕ) (hi : i < N) :
    ((padNatTable N A).getD i []).length = N := by
  simp [padNatTable, List.getD_eq_getElem?_getD, hi]

theorem entry_lt_padNatTable {N B : ℕ} {A : List (List ℕ)} (hB : 2 ≤ B)
    (hA : ∀ i < A.length, ∀ j < A.length, (A.getD i []).getD j 0 < B)
    (i j : ℕ) (hi : i < N) (hj : j < N) : ((padNatTable N A).getD i []).getD j 0 < B := by
  simp only [padNatTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  split_ifs with h1 h2 h3
  · exact hA i h1 j h2
  · omega
  · omega
  · omega

theorem computableInPolyTime_padNatTable {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {N : γ → ℕ} {A : γ → List (List ℕ)}
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hA : ComputableInPolyTime ea encodeNatTable A) :
    ComputableInPolyTime ea encodeNatTable (fun c ↦ padNatTable (N c) (A c)) := by
  let encS := encodeProdList (encodeProdList ea unaryUnit) unaryUnit
  have hA' : ComputableInPolyTime encS encodeNatTable (fun s : (γ × ℕ) × ℕ ↦ A s.1.1) :=
    (pfst.comp pfst).comp hA
  have hlen := poly_natTable_length hA'
  have hi : ComputableInPolyTime encS unaryUnit (fun s : (γ × ℕ) × ℕ ↦ s.1.2) := pfst.comp psnd
  have hj : ComputableInPolyTime encS unaryUnit (fun s : (γ × ℕ) × ℕ ↦ s.2) := psnd
  have hcell := (plt hi hlen).ite
    ((plt hj hlen).ite (poly_natTable_getD hA' hi hj) (pconst 0))
    ((peq hi hj).ite (pconst 1) (pconst 0))
  exact (poly_build_natTable hN hcell).of_eq fun c ↦ by
    simp only [padNatTable]; congr 1; funext i; congr 1; funext j
    by_cases h1 : i < (A c).length <;> by_cases h2 : j < (A c).length <;>
      by_cases h3 : i = j <;> simp [h1, h2, h3]

theorem natPermanent_padNatTable {N : ℕ} {A : List (List ℕ)} (hN : A.length ≤ N) :
    NatPermanent (padNatTable N A) = NatPermanent A := by
  rw [NatPermanent, NatPermanent,
    ← permanent_submatrix_equiv (finCongr (length_padNatTable N A)).symm]
  refine permanent_padMatrix hN (tableMatrix A) _ fun r c ↦ ?_
  rw [Matrix.submatrix_apply, tableMatrix_apply]
  change ((padNatTable N A).getD r.val []).getD c.val 0 = _
  simp only [padNatTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range r.isLt, List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
  split_ifs with hr hc heq <;> simp_all

/-- Fixed-width bitstring encoding of a `(N × N, bP-bit entries, bT-bit threshold)` permanent
threshold query `(A, T)`, whose length depends exclusively on `(N, bP, bT)`. -/
def encFixedPermQuery (N bP bT : ℕ) (A : List (List ℕ)) (T : ℕ) : List Bool :=
  let hdr := encPair encUnary (encPair encUnary encUnary) (N, (bP, bT))
  let matBits := (List.range N).flatMap fun i ↦
    (List.range N).flatMap fun j ↦ lowBits bP ((A.getD i []).getD j 0)
  encPair encBits encBits (hdr, matBits ++ lowBits bT T)

theorem length_encFixedPermQuery (N bP bT : ℕ) (A : List (List ℕ)) (T : ℕ) :
    (encFixedPermQuery N bP bT A T).length =
      2 * (encPair encUnary (encPair encUnary encUnary) (N, (bP, bT))).length + 1 +
        (N * (N * bP) + bT) := by
  have hrow (i : ℕ) : ((List.range N).flatMap fun j ↦ lowBits bP ((A.getD i []).getD j 0)).length =
      N * bP := by rw [length_flatMap_const (fun _ ↦ length_lowBits bP _), List.length_range]
  have hmat : ((List.range N).flatMap fun i ↦
      (List.range N).flatMap fun j ↦ lowBits bP ((A.getD i []).getD j 0)).length =
      N * (N * bP) := by rw [length_flatMap_const hrow, List.length_range]
  simp only [encFixedPermQuery, encPair_apply, encBits, Function.Embedding.refl_apply,
    List.length_append, length_frameBits, hmat, length_lowBits]

theorem computableInPolyTime_encFixedPermQuery {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {N bP bT T : γ → ℕ} {A : γ → List (List ℕ)} (hN : ComputableInPolyTime ea unaryUnit N)
    (hbP : ComputableInPolyTime ea unaryUnit bP) (hbT : ComputableInPolyTime ea unaryUnit bT)
    (hA : ComputableInPolyTime ea encodeNatTable A)
    (hT : ComputableInPolyTime ea encodeBinaryNat T) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun c ↦ encFixedPermQuery (N c) (bP c) (bT c) (A c) (T c)) := by
  have hhdr : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun c ↦ encPair encUnary (encPair encUnary encUnary) (N c, (bP c, bT c))) :=
    (papp ((polyTime_list_replicate hN (pconst true)).comp poly_frameBits)
      (papp ((polyTime_list_replicate hbP (pconst true)).comp poly_frameBits)
        (polyTime_list_replicate hbT (pconst true)))).of_eq fun c ↦ by
      simp [encPair_apply, encUnary_apply]
  have hrow := ComputableInPolyTime.build_flatMap_bool (pfst.comp hN)
    (poly_lowBits ((pfst.comp pfst).comp hbP)
      (poly_natTable_getD ((pfst.comp pfst).comp hA) (pfst.comp psnd) psnd))
  have hbody := papp (ComputableInPolyTime.build_flatMap_bool hN hrow) (poly_lowBits hbT hT)
  exact (papp (hhdr.comp poly_frameBits) hbody).of_eq fun c ↦ by
    simp [encFixedPermQuery, encPair_apply, encBits]

/-- Decode a fixed-width permanent-threshold query bitstring back into `(A, T)`. -/
def decFixedPermQuery (w : List Bool) : List (List ℕ) × ℕ :=
  let hdr := unframeFst w; let body := unframeSnd w; let N := (unframeFst hdr).length
  let rest := unframeSnd hdr; let bP := (unframeFst rest).length; let bT := (unframeSnd rest).length
  ((List.range N).map fun i ↦ (List.range N).map fun j ↦
      ofBinaryBits ((body.drop ((i * N + j) * bP)).take bP),
    ofBinaryBits ((body.drop (N * N * bP)).take bT))

theorem decFixedPermQuery_encFixedPermQuery {N bP bT : ℕ} {A : List (List ℕ)} {T : ℕ}
    (hA_len : A.length = N)
    (hA_rows : ∀ i < N, (A.getD i []).length = N)
    (hA_lt : ∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP)
    (hT_lt : T < 2 ^ bT) :
    decFixedPermQuery (encFixedPermQuery N bP bT A T) = (A, T) := by
  let rowBits (i : ℕ) := (List.range N).flatMap fun j ↦ lowBits bP ((A.getD i []).getD j 0)
  let matBits := (List.range N).flatMap rowBits
  have hdec :
      decFixedPermQuery (encFixedPermQuery N bP bT A T) =
        ((List.range N).map (fun i ↦
            (List.range N).map fun j ↦
              ofBinaryBits (((matBits ++ lowBits bT T).drop ((i * N + j) * bP)).take bP)),
          ofBinaryBits (((matBits ++ lowBits bT T).drop (N * N * bP)).take bT)) := by
    simp only [decFixedPermQuery, encFixedPermQuery, encPair_apply, encBits,
      Function.Embedding.refl_apply, unframeFst_frameBits_append, unframeSnd_frameBits_append,
      encUnary_apply, List.length_replicate, matBits, rowBits]
  rw [hdec]
  have hrow_len (i : ℕ) : (rowBits i).length = N * bP := by
    rw [length_flatMap_const (fun _ ↦ length_lowBits bP _), List.length_range]
  have hmat_len : matBits.length = N * N * bP := by
    rw [length_flatMap_const hrow_len, List.length_range, mul_assoc]
  have hslice_cell (i j : ℕ) (hi : i < N) (hj : j < N) :
      ((matBits ++ lowBits bT T).drop ((i * N + j) * bP)).take bP =
        lowBits bP ((A.getD i []).getD j 0) := by
    have hidx_le : (i * N + j) * bP + bP ≤ matBits.length := by
      rw [hmat_len]
      calc (i * N + j) * bP + bP = (i * N + j + 1) * bP := by ring
        _ ≤ N * N * bP := Nat.mul_le_mul_right bP (by nlinarith)
    apply List.ext_getElem (by simp; omega); intro r _ hr2
    have hr : r < bP := by simpa using hr2
    rw [List.getElem_take, List.getElem_drop,
      List.getElem_append_left (by omega : (i * N + j) * bP + r < matBits.length)]
    have h1 := getD_flatMap_const hrow_len (List.range N) false (k := i) (j := j * bP + r)
      (by simpa) (by nlinarith)
    have h2 := getD_flatMap_const (f := fun j ↦ lowBits bP ((A.getD i []).getD j 0))
      (fun _ ↦ length_lowBits bP _) (List.range N) false (k := j) (j := r) (by simpa) hr
    rw [show i * (N * bP) + (j * bP + r) = (i * N + j) * bP + r by ring] at h1
    simp only [List.getElem_range] at h1 h2
    have hcomb := h1.trans h2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : (i * N + j) * bP + r < matBits.length),
      List.getElem?_eq_getElem (by simp [hr])] at hcomb
    simpa [matBits] using hcomb
  refine Prod.ext ?_ (by rw [List.drop_left' hmat_len,
    List.take_of_length_le (by simp [length_lowBits]), ofBinaryBits_lowBits hT_lt])
  apply List.ext_getElem (by simp [hA_len]); intro i hi1 _
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < N := by simpa using hi1
  have hri_len : A[i].length = N := by
    simpa [List.getD_eq_getElem?_getD, hA_len, hi] using hA_rows i hi
  apply List.ext_getElem (by simp [hri_len]); intro j hj1 _
  simp only [List.getElem_map, List.getElem_range]
  have hj : j < N := by simpa using hj1
  rw [hslice_cell i j hi hj, ofBinaryBits_lowBits (hA_lt i hi j hj)]
  simp [List.getD_eq_getElem?_getD, hA_len, hi, hri_len, hj]

theorem computableInPolyTime_decFixedPermQuery :
    ComputableInPolyTime (id : List Bool → List Bool)
      (encodeProdList encodeNatTable encodeBinaryNat) decFixedPermQuery := by
  have hN := plen (poly_unframeFst.comp poly_unframeFst)
  have hrest := poly_unframeFst.comp poly_unframeSnd
  have hbP := plen (hrest.comp poly_unframeFst)
  have hbT := plen (hrest.comp poly_unframeSnd)
  let encS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hw : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun s : (List Bool × ℕ) × ℕ ↦ s.1.1) := pfst.comp pfst
  have hcell :=
    ((polyTime_list_drop (hw.comp poly_unframeSnd)
      (pmul (padd (pmul (pfst.comp psnd) (hw.comp hN)) psnd) (hw.comp hbP))).prodMk
        (hw.comp hbP)).comp (poly_list_take.comp computableInPolyTime_ofBinaryBits)
  have hT :=
    ((polyTime_list_drop poly_unframeSnd (pmul (pmul hN hN) hbP)).prodMk hbT).comp
      (poly_list_take.comp computableInPolyTime_ofBinaryBits)
  exact ((poly_build_natTable hN hcell).prodMk hT).of_eq fun w ↦ by
    dsimp only [decFixedPermQuery, Function.comp_apply, id_eq]

/-- **Fixed-width permanent-threshold language** in `PP`: contains `w` iff
`(decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1`. -/
def fixedPermGELang : Set (List Bool) :=
  {w | (decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1}

theorem mem_fixedPermGELang_iff (w : List Bool) :
    w ∈ fixedPermGELang ↔ (decFixedPermQuery w).2 ≤ NatPermanent (decFixedPermQuery w).1 :=
  Iff.rfl

private lemma countP_allBoolListsLe_filter_le (B₁ B : ℕ) (hB : B₁ ≤ B) (P : List Bool → Bool) :
    (allBoolListsLe B).countP (fun u ↦ decide (u.length ≤ B₁) && P u) =
      (allBoolListsLe B₁).countP P := by
  rw [countP_allBoolListsLe_eq_natCard, countP_allBoolListsLe_eq_natCard]
  exact Nat.card_congr ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simpa using hu.2⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, le_trans hu.1 hB, by simp [hu.1, hu.2]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma inPP_of_inGapP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {g : α → ℤ}
    (hg : InGapP ea g) : {x | 0 < g x} ∈ PP ea := by
  obtain ⟨f₁, f₂, ⟨q₁, V₁, hV₁, hf₁⟩, ⟨q₂, V₂, hV₂, hf₂⟩, hgf⟩ := hg
  let q : Polynomial ℕ := q₁ + q₂
  let V (p : α × List Bool) : Bool :=
    if p.2.length = 0 then true
    else if p.2.getD 0 false then
      !(decide ((p.2.drop 1).length ≤ q₂.eval (ea p.1).length) && V₂ (p.1, p.2.drop 1))
    else decide ((p.2.drop 1).length ≤ q₁.eval (ea p.1).length) && V₁ (p.1, p.2.drop 1)
  have hV : ComputableInPolyTime (encodeProdList ea id) encodeBool V := by
    let e0 := encodeProdList ea (id : List Bool → List Bool)
    have htail := polyTime_list_drop (ea := e0) psnd (computableInPolyTime_const e0 unaryUnit 1)
    have hq₁ : ComputableInPolyTime e0 unaryUnit
        (fun p : α × List Bool ↦ q₁.eval (ea p.1).length) :=
      pfst.comp (computableInPolyTime_evalPoly_unary ea q₁)
    have hq₂ : ComputableInPolyTime e0 unaryUnit
        (fun p : α × List Bool ↦ q₂.eval (ea p.1).length) :=
      pfst.comp (computableInPolyTime_evalPoly_unary ea q₂)
    exact ((peq (plen psnd) (computableInPolyTime_const e0 unaryUnit 0)).ite
      (computableInPolyTime_const e0 encodeBool true)
      ((pget_d psnd (computableInPolyTime_const e0 unaryUnit 0)).ite
        (((ple (plen htail) hq₂).and ((pfst.prodMk htail).comp hV₂)).not)
        ((ple (plen htail) hq₁).and ((pfst.prodMk htail).comp hV₁)))).of_eq fun p ↦ by
        simp only [V]; by_cases h0 : p.2.length = 0 <;> simp [h0]
  refine ⟨fun x ↦ (allBoolListsLe ((q + 1).eval (ea x).length)).countP (fun w ↦ V (x, w)),
    q + 2, ⟨q + 1, V, hV, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
  set B := q.eval (ea x).length; dsimp only
  have hB1 : q₁.eval (ea x).length ≤ B := by simp [B, q]
  have hB2 : q₂.eval (ea x).length ≤ B := by simp [B, q]
  rw [show (q + 1).eval (ea x).length = B + 1 by simp [B],
    show (q + 2).eval (ea x).length = B + 2 by simp [B],
    allBoolListsLe_succ, List.countP_cons, List.countP_append, List.countP_map, List.countP_map]
  have hcf : (allBoolListsLe B).countP (fun u ↦ V (x, false :: u)) = f₁ x := by
    rw [show (fun u : List Bool ↦ V (x, false :: u)) =
        fun u ↦ decide (u.length ≤ q₁.eval (ea x).length) && V₁ (x, u) by funext u; simp [V],
      countP_allBoolListsLe_filter_le _ _ hB1, ← hf₁ x]
  have hct_sum : (allBoolListsLe B).countP (fun u ↦ V (x, true :: u)) + f₂ x = 2 ^ (B + 1) - 1 := by
    rw [show (fun u : List Bool ↦ V (x, true :: u)) =
        fun u ↦ !(decide (u.length ≤ q₂.eval (ea x).length) && V₂ (x, u)) by funext u; simp [V],
      hf₂ x, ← countP_allBoolListsLe_filter_le _ _ hB2]
    have hsplit := List.length_eq_countP_add_countP (l := allBoolListsLe B)
      (fun u ↦ decide (u.length ≤ q₂.eval (ea x).length) && V₂ (x, u))
    have hnot : (allBoolListsLe B).countP
        (fun a ↦ decide (¬(decide (a.length ≤ q₂.eval (ea x).length) && V₂ (x, a)) = true)) =
        (allBoolListsLe B).countP
          (fun u ↦ !(decide (u.length ≤ q₂.eval (ea x).length) && V₂ (x, u))) := by congr 1
    rw [length_allBoolListsLe, hnot] at hsplit; omega
  have hpow_pos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow2 : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by rw [pow_succ, mul_comm]
  simp only [Set.mem_ofPred_eq, hgf x, show V (x, []) = true by simp [V], ↓reduceIte,
    Function.comp_def, hcf]; omega

private def fixedPermCheckCore (N bP : ℕ) (body u : List Bool) : Bool :=
  decide (u.length = N * N + N * bP) &&
  ((List.range N).all fun i ↦
    decide (((List.range N).filter fun j ↦ u.getD (i * N + j) false).length = 1)) &&
  ((List.range N).all fun j ↦
    decide (((List.range N).filter fun i ↦ u.getD (i * N + j) false).length = 1)) &&
  ((List.range N).all fun j ↦
    (List.range N).all fun i ↦
      !(u.getD (i * N + j) false) ||
        decide (ofBinaryBits ((u.drop (N * N + j * bP)).take bP) <
          ofBinaryBits ((body.drop ((i * N + j) * bP)).take bP)))

private def fixedPermQueryVerifier (p : List Bool × List Bool) : Bool :=
  let hdr := unframeFst p.1
  fixedPermCheckCore (unframeFst hdr).length (unframeFst (unframeSnd hdr)).length
    (unframeSnd p.1) p.2

private lemma poly_fixedPermQueryVerifier :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) encodeBool
      fixedPermQueryVerifier := by
  let enc0 := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc0 (id : List Bool → List Bool) Prod.fst := pfst
  have hu : ComputableInPolyTime enc0 (id : List Bool → List Bool) Prod.snd := psnd
  have hbody := hw.comp poly_unframeSnd; have hhdr := hw.comp poly_unframeFst
  have hN := plen (hhdr.comp poly_unframeFst)
  have hbP := plen ((hhdr.comp poly_unframeSnd).comp poly_unframeFst)
  have hlen := peq (plen hu) (padd (pmul hN hN) (pmul hN hbP))
  have hrows := ComputableInPolyTime.forall_lt hN
    (peq (ComputableInPolyTime.count_lt (pfst.comp hN)
      (pget_d (pfst.comp (pfst.comp hu)) (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hN)))
        psnd))) (computableInPolyTime_const (encodeProdList enc0 unaryUnit) unaryUnit 1))
  have hcols := ComputableInPolyTime.forall_lt hN
    (peq (ComputableInPolyTime.count_lt (pfst.comp hN)
      (pget_d (pfst.comp (pfst.comp hu)) (padd (pmul psnd (pfst.comp (pfst.comp hN)))
        (pfst.comp psnd))))
      (computableInPolyTime_const (encodeProdList enc0 unaryUnit) unaryUnit 1))
  have hvals := ComputableInPolyTime.forall_lt hN
    (ComputableInPolyTime.forall_lt (pfst.comp hN) (by
      let encV := encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit
      have hp0 : ComputableInPolyTime encV enc0
          (fun s : ((List Bool × List Bool) × ℕ) × ℕ ↦ s.1.1) := pfst.comp pfst
      have hj : ComputableInPolyTime encV unaryUnit
          (fun s : ((List Bool × List Bool) × ℕ) × ℕ ↦ s.1.2) := pfst.comp psnd
      have hi : ComputableInPolyTime encV unaryUnit
          (fun s : ((List Bool × List Bool) × ℕ) × ℕ ↦ s.2) := psnd
      have hN' := hp0.comp hN; have hbP' := hp0.comp hbP
      have hLHS := ((polyTime_list_drop (hp0.comp hu) (padd (pmul hN' hN') (pmul hj hbP'))).prodMk
        hbP').comp (poly_list_take.comp computableInPolyTime_ofBinaryBits)
      have hRHS := ((polyTime_list_drop (hp0.comp hbody)
        (pmul (padd (pmul hi hN') hj) hbP')).prodMk hbP').comp
        (poly_list_take.comp computableInPolyTime_ofBinaryBits)
      exact (pget_d (hp0.comp hu) (padd (pmul hi hN') hj)).not.or
        ((hLHS.prodMk hRHS).comp computableInPolyTime_lt_nat_binary)))
  exact (((hlen.and hrows).and hcols).and hvals).of_eq fun p ↦ by
    dsimp only [fixedPermQueryVerifier, fixedPermCheckCore, Function.comp_apply]

private lemma filter_range_eq_singleton {N k : ℕ} (hk : k < N) :
    ((List.range N).filter fun x ↦ decide (x = k)).length = 1 := by
  have hnd := (List.nodup_range (n := N)).filter (fun x ↦ decide (x = k))
  have hmem : ∀ x, x ∈ (List.range N).filter (fun x ↦ decide (x = k)) ↔ x = k := fun x ↦ by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
  cases hL : (List.range N).filter (fun x ↦ decide (x = k)) with
  | nil => have := (hmem k).mpr rfl; rw [hL] at this; cases this
  | cons a as =>
    have ha : a = k := (hmem a).mp (by rw [hL]; simp)
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [hL] at hnd
      have hb : b = k := (hmem b).mp (by rw [hL]; simp)
      exact absurd (ha.trans hb.symm) (by
        have := (List.nodup_cons.mp hnd).1; exact fun h ↦ this (by simp [h]))

private lemma exists_unique_of_filter_range_len_one {N : ℕ} {P : ℕ → Bool}
    (h : ((List.range N).filter P).length = 1) :
    (∃ i : Fin N, P i.val = true) ∧
      ∀ i₁ i₂ : Fin N, P i₁.val = true → P i₂.val = true → i₁ = i₂ := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have hmem : a ∈ (List.range N).filter P := ha.symm ▸ List.mem_singleton_self a
  rw [List.mem_filter, List.mem_range] at hmem
  refine ⟨⟨⟨a, hmem.1⟩, hmem.2⟩, fun i₁ i₂ h1 h2 ↦ ?_⟩
  have hm1 : i₁.val ∈ [a] := ha ▸ List.mem_filter.mpr ⟨List.mem_range.mpr i₁.isLt, h1⟩
  have hm2 : i₂.val ∈ [a] := ha ▸ List.mem_filter.mpr ⟨List.mem_range.mpr i₂.isLt, h2⟩
  exact Fin.ext ((List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm2).symm)

private lemma eq_of_length_eq_ofBinaryBits_eq :
    ∀ {a b : List Bool}, a.length = b.length → ofBinaryBits a = ofBinaryBits b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    simp only [ofBinaryBits_cons] at hval
    have hxy : x = y := by cases x <;> cases y <;> simp_all <;> omega
    subst hxy
    exact congrArg (x :: ·) (eq_of_length_eq_ofBinaryBits_eq (by simpa using hlen)
      (by cases x <;> simp at hval <;> omega))

private lemma card_fixedPermCheckCore (N bP B : ℕ) (body : List Bool) (hB : N * N + N * bP ≤ B) :
    Nat.card {u : List Bool // u.length ≤ B ∧ fixedPermCheckCore N bP body u = true} =
      (Matrix.of fun i j : Fin N ↦
        ofBinaryBits ((body.drop ((i.val * N + j.val) * bP)).take bP)).permanent := by
  have hentry_lt (i j : Fin N) :
      ofBinaryBits ((body.drop ((i.val * N + j.val) * bP)).take bP) < 2 ^ bP :=
    lt_of_lt_of_le (ofBinaryBits_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  let W := {u : List Bool // u.length ≤ B ∧ fixedPermCheckCore N bP body u = true}
  let D := Σ σ : Equiv.Perm (Fin N),
    ∀ j : Fin N, Fin (ofBinaryBits ((body.drop (((σ j).val * N + j.val) * bP)).take bP))
  have hcardD : Nat.card D =
      (Matrix.of fun i j : Fin N ↦
        ofBinaryBits ((body.drop ((i.val * N + j.val) * bP)).take bP)).permanent := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Matrix.permanent]
    simp only [Fintype.card_pi, Fintype.card_fin, Matrix.of_apply]
  rw [← hcardD]; symm; refine Nat.card_congr ?_
  let toBits (d : D) : List Bool :=
    ((List.range N).flatMap fun i ↦ (List.finRange N).map fun j ↦ decide ((d.1 j).val = i)) ++
    ((List.finRange N).flatMap fun j ↦ lowBits bP (d.2 j).val)
  have hP_len (σ : Equiv.Perm (Fin N)) :
      ((List.range N).flatMap fun i ↦ (List.finRange N).map fun j ↦ decide ((σ j).val = i)).length =
        N * N := by rw [length_flatMap_const (m := N) (fun _ ↦ by simp), List.length_range]
  have hC_len (d : D) :
      ((List.finRange N).flatMap fun j ↦ lowBits bP (d.2 j).val).length = N * bP := by
    rw [length_flatMap_const (m := bP) (fun _ ↦ length_lowBits bP _), List.length_finRange]
  have htoBits_len (d : D) : (toBits d).length = N * N + N * bP := by simp [toBits, hP_len, hC_len]
  have htoBits_P (d : D) (i j : ℕ) (hi : i < N) (hj : j < N) :
      (toBits d).getD (i * N + j) false = decide ((d.1 ⟨j, hj⟩).val = i) := by
    have hidx : i * N + j < N * N := by nlinarith
    simp only [toBits, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hP_len d.1]; exact hidx)]
    rw [← List.getD_eq_getElem?_getD,
      getD_flatMap_const (m := N) (fun _ ↦ by simp) (List.range N) false (by simpa) hj,
      List.getElem_range]
    exact getD_map_finRange (fun j ↦ decide ((d.1 j).val = i)) false hj
  have htoBits_C (d : D) (j : ℕ) (hj : j < N) :
      ((toBits d).drop (N * N + j * bP)).take bP = lowBits bP (d.2 ⟨j, hj⟩).val := by
    let C := (List.finRange N).flatMap fun k ↦ lowBits bP (d.2 k).val
    have hdrop : (toBits d).drop (N * N + j * bP) = C.drop (j * bP) := by
      dsimp only [toBits, C]; rw [← List.drop_drop, List.drop_left' (hP_len d.1)]
    rw [hdrop]
    have hlenC : j * bP + bP ≤ C.length := by rw [hC_len]; nlinarith
    apply List.ext_getElem (by simp; omega)
    intro r _ hr2; have hr : r < bP := by simpa using hr2
    rw [List.getElem_take, List.getElem_drop]
    have hget : C.getD (j * bP + r) false = (lowBits bP (d.2 ⟨j, hj⟩).val).getD r false := by
      rw [getD_flatMap_const (m := bP) (fun _ ↦ length_lowBits bP _) (List.finRange N) false
        (by simpa) hr, List.getElem_finRange]; rfl
    simpa [List.getD_eq_getElem?_getD, hr, show j * bP + r < C.length by omega] using hget
  have htoBits_valid (d : D) :
      (toBits d).length ≤ B ∧ fixedPermCheckCore N bP body (toBits d) = true := by
    refine ⟨by rw [htoBits_len]; exact hB, ?_⟩
    simp only [fixedPermCheckCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨htoBits_len d, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      have hfil : (List.range N).filter (fun j ↦ (toBits d).getD (i * N + j) false) =
          (List.range N).filter (fun j ↦ decide (j = (d.1.symm ⟨i, hi⟩).val)) :=
        List.filter_congr fun j hj ↦ by
          have hj' := List.mem_range.mp hj
          rw [htoBits_P d i j hi hj', Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun h ↦ by
            have h1 : d.1 ⟨j, hj'⟩ = ⟨i, hi⟩ := Fin.ext h
            simpa using congrArg Fin.val (congrArg d.1.symm h1),
            fun h ↦ by
              rw [show (⟨j, hj'⟩ : Fin N) = d.1.symm ⟨i, hi⟩ from Fin.ext h,
                Equiv.apply_symm_apply]⟩
      rw [hfil]; exact filter_range_eq_singleton (d.1.symm ⟨i, hi⟩).isLt
    · intro j hj
      have hfil : (List.range N).filter (fun i ↦ (toBits d).getD (i * N + j) false) =
          (List.range N).filter (fun i ↦ decide (i = (d.1 ⟨j, hj⟩).val)) :=
        List.filter_congr fun i hi ↦ by
          rw [htoBits_P d i j (List.mem_range.mp hi) hj, Bool.eq_iff_iff, decide_eq_true_eq,
            decide_eq_true_eq]; exact eq_comm
      rw [hfil]; exact filter_range_eq_singleton (d.1 ⟨j, hj⟩).isLt
    · intro j hj i hi
      by_cases hij : (d.1 ⟨j, hj⟩).val = i
      · right
        rw [htoBits_C d j hj,
          ofBinaryBits_lowBits (lt_trans (d.2 ⟨j, hj⟩).isLt (hentry_lt (d.1 ⟨j, hj⟩) ⟨j, hj⟩))]
        simpa [hij] using (d.2 ⟨j, hj⟩).isLt
      · left; rw [htoBits_P d i j hi hj]; simp [hij]
  have hfromW (u : W) : ∃ d : D, toBits d = u.val := by
    have hv := u.property.2
    simp only [fixedPermCheckCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨huLen, hrows⟩, hcols⟩, hvals⟩ := hv
    have hcolU (j : Fin N) := exists_unique_of_filter_range_len_one (hcols j.val j.isLt)
    have hrowU (i : Fin N) := exists_unique_of_filter_range_len_one (hrows i.val i.isLt)
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun j ↦ (hcolU j).1.choose, invFun := fun i ↦ (hrowU i).1.choose
        left_inv := fun j ↦ (hrowU (hcolU j).1.choose).2 _ _
          (hrowU (hcolU j).1.choose).1.choose_spec (hcolU j).1.choose_spec
        right_inv := fun i ↦ (hcolU (hrowU i).1.choose).2 _ _
          (hcolU (hrowU i).1.choose).1.choose_spec (hrowU i).1.choose_spec }
    have hσ_spec (j : Fin N) : u.val.getD ((σ j).val * N + j.val) false = true :=
      (hcolU j).1.choose_spec
    let c : ∀ j : Fin N, Fin (ofBinaryBits ((body.drop (((σ j).val * N + j.val) * bP)).take bP)) :=
      fun j ↦ ⟨ofBinaryBits ((u.val.drop (N * N + j.val * bP)).take bP), by
        rcases hvals j.val j.isLt (σ j).val (σ j).isLt with hno | hlt
        · rw [hσ_spec j] at hno; cases hno
        · exact hlt⟩
    refine ⟨⟨σ, c⟩, ?_⟩
    apply List.ext_getElem (by rw [htoBits_len, huLen])
    intro pos hpos1 hpos2
    have hpos : pos < N * N + N * bP := huLen ▸ hpos2
    by_cases hp1 : pos < N * N
    · have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp1
      let i := pos / N; let j := pos % N
      have hi : i < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : j < N := Nat.mod_lt _ hNpos
      have hij : i * N + j = pos := by dsimp [i, j]; rw [mul_comm]; exact Nat.div_add_mod pos N
      have hL : (toBits ⟨σ, c⟩)[pos]'hpos1 = decide ((σ ⟨j, hj⟩).val = i) := by
        have := htoBits_P ⟨σ, c⟩ i j hi hj; rw [hij] at this
        simpa [List.getD_eq_getElem?_getD, hpos1] using this
      rw [hL, Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun h ↦ by
        have := hσ_spec ⟨j, hj⟩
        rwa [h, hij, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos2,
          Option.getD_some] at this,
        fun h ↦ congrArg Fin.val ((hcolU ⟨j, hj⟩).2 (σ ⟨j, hj⟩) ⟨i, hi⟩ (hσ_spec ⟨j, hj⟩) (by
          rw [hij, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos2,
            Option.getD_some, h]))⟩
    · have hrem : pos - N * N < N * bP := by omega
      have hbPpos : 0 < bP := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hrem
      let j := (pos - N * N) / bP; let r := (pos - N * N) % bP
      have hj : j < N := Nat.div_lt_of_lt_mul (mul_comm N bP ▸ hrem)
      have hr : r < bP := Nat.mod_lt _ hbPpos
      have hjr : N * N + j * bP + r = pos := by
        have : j * bP + r = pos - N * N := by
          dsimp [j, r]; rw [mul_comm]; exact Nat.div_add_mod (pos - N * N) bP
        omega
      let sl := (u.val.drop (N * N + j * bP)).take bP
      have hsl_len : sl.length = bP := by
        have hjb : j * bP + bP ≤ N * bP := by
          calc j * bP + bP = (j + 1) * bP := by ring
            _ ≤ N * bP := Nat.mul_le_mul_right bP hj
        simp [sl, huLen]; omega
      have hslice_eq : lowBits bP (ofBinaryBits sl) = sl :=
        eq_of_length_eq_ofBinaryBits_eq (by rw [length_lowBits, hsl_len])
          (ofBinaryBits_lowBits (hsl_len ▸ ofBinaryBits_lt_two_pow sl))
      have hL : (toBits ⟨σ, c⟩)[pos]'hpos1 = (lowBits bP (ofBinaryBits sl))[r]'(by simp [hr]) := by
        have := congrArg (fun L ↦ L[r]?) (htoBits_C ⟨σ, c⟩ j hj)
        simp only [List.getElem?_take, List.getElem?_drop, hr, ↓reduceIte, hjr] at this
        have h2 : (lowBits bP (c ⟨j, hj⟩).val)[r]? =
            some ((lowBits bP (ofBinaryBits sl))[r]'(by simp [hr])) := by
          rw [List.getElem?_eq_getElem (by simp [hr])]
        rw [List.getElem?_eq_getElem hpos1, h2] at this; exact Option.some.inj this
      have hEqR : (lowBits bP (ofBinaryBits sl))[r]'(by simp [hr]) = sl[r]'(by omega) := by
        have := congrArg (fun L ↦ L[r]?) hslice_eq
        rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [hL, hEqR]; simp [sl, hjr]
  have htoBits_inj : Function.Injective toBits := fun d₁ d₂ h ↦ by
    have hσ : d₁.1 = d₂.1 := by
      ext j
      have h1 := htoBits_P d₁ (d₁.1 j).val j.val (d₁.1 j).isLt j.isLt
      have h2 := htoBits_P d₂ (d₁.1 j).val j.val (d₁.1 j).isLt j.isLt
      rw [h] at h1
      have h3 : (d₂.1 j).val = (d₁.1 j).val := by simpa using h1.symm.trans h2
      exact h3.symm
    rcases d₁ with ⟨σ₁, c₁⟩; rcases d₂ with ⟨σ₂, c₂⟩; dsimp only at hσ; subst hσ
    congr 1; funext j
    have hc := congrArg (fun L ↦ ofBinaryBits ((L.drop (N * N + j.val * bP)).take bP)) h
    rw [htoBits_C ⟨σ₁, c₁⟩ j.val j.isLt, htoBits_C ⟨σ₁, c₂⟩ j.val j.isLt,
      ofBinaryBits_lowBits (lt_trans (c₁ j).isLt (hentry_lt (σ₁ j) j)),
      ofBinaryBits_lowBits (lt_trans (c₂ j).isLt (hentry_lt (σ₁ j) j))] at hc
    exact Fin.ext hc
  exact Equiv.ofBijective (fun d ↦ ⟨toBits d, htoBits_valid d⟩)
    ⟨fun _ _ h ↦ htoBits_inj (congrArg Subtype.val h),
     fun u ↦ let ⟨d, hd⟩ := hfromW u; ⟨d, Subtype.ext hd⟩⟩

private lemma fixedPermQueryVerifier_eq (w u : List Bool) :
    fixedPermQueryVerifier (w, u) =
      fixedPermCheckCore (unframeFst (unframeFst w)).length
        (unframeFst (unframeSnd (unframeFst w))).length (unframeSnd w) u := rfl

private lemma natPermanent_decFixedPermQuery_inSharpP :
    InSharpP (id : List Bool → List Bool) (fun w ↦ NatPermanent (decFixedPermQuery w).1) := by
  refine inSharpP_iff_natCard.mpr ⟨Polynomial.C 2 * Polynomial.X ^ 2, fixedPermQueryVerifier,
    poly_fixedPermQueryVerifier, fun w ↦ ?_⟩
  have hNle : (unframeFst (unframeFst w)).length ≤ w.length :=
    (length_unframeFst_le _).trans (length_unframeFst_le w)
  have hbPle : (unframeFst (unframeSnd (unframeFst w))).length ≤ w.length :=
    ((length_unframeFst_le _).trans (length_unframeSnd_le _)).trans (length_unframeFst_le w)
  have hBound : (unframeFst (unframeFst w)).length * (unframeFst (unframeFst w)).length +
      (unframeFst (unframeFst w)).length * (unframeFst (unframeSnd (unframeFst w))).length ≤
      (Polynomial.C 2 * Polynomial.X ^ 2).eval w.length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith
  simp_rw [id_eq, fixedPermQueryVerifier_eq]
  rw [card_fixedPermCheckCore _ _ _ _ hBound]
  have hAlen : (decFixedPermQuery w).1.length = (unframeFst (unframeFst w)).length := by
    simp [decFixedPermQuery]
  rw [NatPermanent, ← permanent_submatrix_equiv (finCongr hAlen).symm]
  refine congrArg Matrix.permanent ?_
  ext i j
  rw [Matrix.submatrix_apply, tableMatrix_apply, Matrix.of_apply]
  change ((decFixedPermQuery w).1.getD i.val []).getD j.val 0 = _
  simp only [decFixedPermQuery, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]

/-- **`fixedPermGELang ∈ PP id`**: deciding `T ≤ NatPermanent A` on fixed-width encoded
queries lies in `PP`. -/
theorem fixedPermGELang_mem_PP : fixedPermGELang ∈ PP (id : List Bool → List Bool) := by
  have hT_sharp : InSharpP (id : List Bool → List Bool) (fun w ↦ (decFixedPermQuery w).2) :=
    ComputableInPolyTime.inSharpP (computableInPolyTime_decFixedPermQuery.comp
      (computableInPolyTime_snd encodeNatTable encodeBinaryNat))
  have hPP := inPP_of_inGapP
    (((InSharpP.inGapP natPermanent_decFixedPermQuery_inSharpP).sub (InSharpP.inGapP hT_sharp)).add
      (inGapP_const _ 1))
  have hEq : {w | 0 < (NatPermanent (decFixedPermQuery w).1 : ℤ) -
      ((decFixedPermQuery w).2 : ℤ) + 1} = fixedPermGELang := by
    ext w; simp only [Set.mem_ofPred_eq, fixedPermGELang]; omega
  rwa [hEq] at hPP

-- Non-vacuity check: `fixedPermGELang ∈ PP` and `padNatTable` preserves `NatPermanent`.
private example :
    fixedPermGELang ∈ PP (id : List Bool → List Bool) ∧ NatPermanent (padNatTable 2 [[3]]) = 3 :=
  ⟨fixedPermGELang_mem_PP, by rw [natPermanent_padNatTable (by simp)]; decide⟩

end PaperLib.Computability.Complexity
