/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BareissElimination
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.IntLinearSystem
public import PaperLib.Computability.Complexity.SubsetSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Bounded-Mask Closure of `NP` and NP-Completeness of Sparse Linear Systems

Establishes bounded-mask existential closure of `NP` (`mem_NP_of_boundedBits_NP`),
denominator-clearing conversion of rational linear equality systems to integer linear inequalities
(`ratEqSystemToLP`), exact rational feasibility equivalence via fraction-free Bareiss elimination
and integer linear feasibility (`ratLinearSystemFeasible_eq_true_iff`), and unconditional
NP-completeness (under standard Lean axioms) on multi-stack Turing machines (`Computability.InNP`,
`Computability.IsNPHard`, `Computability.IsNPComplete`) for **Sparse Linear System
(`SparseLinearSystem`)**: deciding whether `A z = b` admits `z ∈ ℚ^n` with `‖z‖₀ ≤ t`.

## Main definitions

- `PaperLib.Computability.Complexity.bitsCountTrue`, `LinearInequality`, `LPFeasibility`,
  `ratEqSystemToLP`, `matEntry`, `vecEntry`, `SparseLinearSystemInstance`, `encSparseLinearSystem`,
  `SparseLinearSystem`.

## Main results

- `PaperLib.Computability.Complexity.mem_NP_of_boundedBits_NP`,
  `ratEqSystemToLP_mem_LPFeasibility_iff`, `ratLinearSystemFeasible_eq_true_iff`,
  `SparseLinearSystem.mem_NP`, `SparseLinearSystem_npHard`, `SparseLinearSystem_npComplete`.

## References

- B. K. Natarajan, *Sparse approximate solutions to linear systems*, SIAM J. Comput. **24** (1995),
  no. 2, 227–234, doi:10.1137/S0097539792240406.
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open scoped _root_.Matrix

/-! ### 1. Bounded-Mask Existential Closure of `NP` and Rational Equality Systems -/

/-- Count `true` bits of a raw bitstring in unary polynomial time. -/
@[expose] def bitsCountTrue (w : List Bool) : ℕ :=
  (List.range w.length).countP fun i ↦ w.getD i false

theorem bitsCountTrue_eq (w : List Bool) : bitsCountTrue w = w.countP (· = true) := by
  unfold bitsCountTrue; induction w with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [ih]; cases b <;> simp [Nat.add_comm]

/-- For a bitstring `m` of length `K`, `bitsCountTrue m` equals the number of indices `idx : Fin K`
with `m.getD idx.val false = true`. -/
theorem bitsCountTrue_eq_card_filter_fin {K : ℕ} {m : List Bool} (hm : m.length = K) :
    bitsCountTrue m = (univ.filter fun idx : Fin K ↦ m.getD idx.val false = true).card := by
  unfold bitsCountTrue; rw [hm]
  have hrec : ∀ (k : ℕ) (p : ℕ → Bool),
      (List.range k).countP p = (Finset.range k |>.filter fun i ↦ p i = true).card := fun k p ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
      cases hk : p k <;> simp [hk, Nat.add_comm]
  rw [hrec]; exact Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (mem_filter.mp hi).1⟩)
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun idx hidx ↦ ⟨idx.val, mem_filter.mpr ⟨Finset.mem_range.mpr idx.isLt,
      (mem_filter.mp hidx).2⟩, Fin.eta idx idx.isLt⟩)

theorem computableInPolyTime_bitsCountTrue :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit bitsCountTrue := by
  refine (computableInPolyTime_filterMap (fun b : Bool ↦ if b then some () else none)).reencode
    fun w ↦ ?_
  rw [unaryUnit_def, bitsCountTrue_eq]
  change List.replicate (w.countP (· = true)) () =
    w.filterMap (fun b : Bool ↦ if b then some () else none)
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa [List.countP_cons, List.filterMap_cons] using ih
    · simpa [List.countP_cons, List.filterMap_cons, List.replicate_succ] using congrArg (() :: ·) ih
private lemma computableInPolyTime_list_take {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {fk : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (fL x).take (fk x)) := by
  have hlen : ComputableInPolyTime ea unaryUnit (fun x ↦ (fL x).length) := plen hL
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (fk x) (fL x).length) :=
    (ComputableInPolyTime.ite (ple hk hlen) hk hlen).of_eq fun x ↦ by
      by_cases h : fk x ≤ (fL x).length
      · simp [h]
      · simp [h]; omega
  refine (hmin.build_bool_list (pget_d (pfst.comp hL) psnd)).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem (fL x) false (by simp at hi₁; omega)

/-- Existential quantification over a bitstring of unary-computable length preserves `InNP`. -/
theorem mem_NP_of_boundedBits_NP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {maskLen : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit maskLen)
    {S : Set (α × List Bool)} (hS : InNP (encodeProdList ea id) S) :
    InNP ea {x : α | ∃ m : List Bool, m.length = maskLen x ∧ (x, m) ∈ S} := by
  rcases inNP_iff.mp hS with ⟨qS, W, hW, hWS⟩
  rcases hm.exists_output_length_poly with ⟨qm, hqm⟩
  have hm_le : ∀ x : α, maskLen x ≤ qm.eval (ea x).length := fun x ↦ by
    simpa [unaryUnit_def] using hqm x
  let V (p : α × List Bool) : Bool :=
    let k1 := maskLen p.1
    decide (k1 ≤ p.2.length) && decide ((p.2.drop k1).length ≤ qS.eval ((ea p.1).length + k1)) &&
      W ((p.1, p.2.take k1), p.2.drop k1)
  have hV : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V := by
    let E := encodeProdList ea (id : List Bool → List Bool)
    have hx : ComputableInPolyTime E ea Prod.fst := pfst
    have hw : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
    have hk1 := hx.comp hm
    have hqEval : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ qS.eval n) :=
      (computableInPolyTime_evalPoly_unary unaryUnit qS).of_eq fun n ↦ by simp [unaryUnit_def]
    have hqS := (padd (hx.comp (computableInPolyTime_length ea)) hk1).comp hqEval
    exact ((ple hk1 (plen hw)).and (ple (plen (polyTime_list_drop hw hk1)) hqS)).and
      (((hx.prodMk (computableInPolyTime_list_take hw hk1)).prodMk
        (polyTime_list_drop hw hk1)).comp hW)
  refine inNP_iff.mpr ⟨qm + qS.comp (Polynomial.X + qm), V, hV, fun x ↦ ?_⟩
  constructor
  · rintro ⟨m, hmlen, hmS⟩
    rcases (hWS (x, m)).mp hmS with ⟨u, hulen, hW_acc⟩
    have hlen_xm : (encodeProdList ea (id : List Bool → List Bool) (x, m)).length =
        (ea x).length + maskLen x := by simp [encodeProdList_apply, hmlen]
    rw [hlen_xm] at hulen
    refine ⟨m ++ u, ?_, ?_⟩
    · simp only [List.length_append, hmlen, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_X]
      exact Nat.add_le_add (hm_le x) (hulen.trans (qS.monotone_eval_nat (by
        have := hm_le x; omega)))
    · simp only [V, Bool.and_eq_true, decide_eq_true_eq]
      rw [show (m ++ u).take (maskLen x) = m by rw [← hmlen, List.take_left],
        show (m ++ u).drop (maskLen x) = u by rw [← hmlen, List.drop_left],
        List.length_append, hmlen]
      exact ⟨⟨Nat.le_add_right _ _, hulen⟩, hW_acc⟩
  · rintro ⟨w, -, hVw⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hVw
    rcases hVw with ⟨⟨hk1, hu_le⟩, hW_acc⟩
    have hmlen : (w.take (maskLen x)).length = maskLen x := List.length_take_of_le hk1
    refine ⟨w.take (maskLen x), hmlen, (hWS (x, w.take (maskLen x))).mpr ⟨w.drop (maskLen x), ?_,
      hW_acc⟩⟩
    have hlen_xm : (encodeProdList ea (id : List Bool → List Bool) (x, w.take (maskLen x))).length =
        (ea x).length + maskLen x := by simp [encodeProdList_apply, hk1]
    rw [hlen_xm]; exact hu_le

/-- An integer linear inequality `∑ j, coeffs[j] * z j ≤ bound`. -/
@[ext]
structure LinearInequality where
  /-- Integer left-hand side coefficients. -/
  coeffs : List ℤ
  /-- Integer right-hand side upper bound. -/
  bound : ℤ
  deriving DecidableEq, Repr

/-- Rational linear programming feasibility: systems of integer linear inequalities admitting a
common rational point `z : ℕ → ℚ`. -/
@[expose] def LPFeasibility : Set (List LinearInequality) := {sys | ∃ z : ℕ → ℚ, ∀ c ∈ sys,
    ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * z j ≤ (c.bound : ℚ)}
private def eqRowDenom (row : List ℚ) (rhs : ℚ) : ℕ := ((rhs :: row).map Rat.den).prod
private lemma eqRowDenom_pos (row : List ℚ) (rhs : ℚ) : 0 < eqRowDenom row rhs :=
  List.prod_pos fun _ hd ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd; exact q.pos
@[expose] def scaleRatEntry (D : ℕ) (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ) : ℤ)
lemma cast_scaleRatEntry {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((scaleRatEntry D q : ℤ) : ℚ) = (D : ℚ) * q := by
  unfold scaleRatEntry; push_cast
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
  have hdiv : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) = (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) * q := by
        rw [← hmul]; ring
    _ = (D : ℚ) * q := by rw [hdiv]
private def eqPairToLP (p : List ℚ × ℚ) : List LinearInequality :=
  let D := eqRowDenom p.1 p.2; let c := p.1.map (scaleRatEntry D); let b := scaleRatEntry D p.2
  [⟨c, b⟩, ⟨c.map (-·), -b⟩]

/-- Convert a list of rational linear equations `(row, rhs)` into an equivalent integer linear
inequality system for `LPFeasibility`. -/
def ratEqSystemToLP (eqs : List (List ℚ × ℚ)) : List LinearInequality :=
  (eqs.map eqPairToLP).flatten

/-- `ratEqSystemToLP eqs` belongs to `LPFeasibility` iff all rational linear equations in `eqs`
share a common rational solution `z : ℕ → ℚ`. -/
theorem ratEqSystemToLP_mem_LPFeasibility_iff (eqs : List (List ℚ × ℚ)) :
    ratEqSystemToLP eqs ∈ LPFeasibility ↔
      ∃ z : ℕ → ℚ, ∀ p ∈ eqs, ∑ j ∈ Finset.range p.1.length, p.1.getD j 0 * z j = p.2 := by
  have hsum_pos : ∀ (p : List ℚ × ℚ) (z : ℕ → ℚ),
      ∑ j ∈ Finset.range (p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).length,
        ((p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).getD j 0 : ℚ) * z j =
      (eqRowDenom p.1 p.2 : ℚ) * ∑ j ∈ Finset.range p.1.length, p.1.getD j 0 * z j := fun p z ↦ by
    rw [List.length_map, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j < p.1.length := Finset.mem_range.mp hj
    have hdvd : (p.1.getD j 0).den ∣ eqRowDenom p.1 p.2 := by
      rw [List.getD_eq_getElem p.1 0 hj']; exact List.dvd_prod
        (List.mem_map.mpr ⟨p.1[j], List.mem_cons_of_mem _ (List.getElem_mem hj'), rfl⟩)
    have hget : (p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).getD j 0 =
        scaleRatEntry (eqRowDenom p.1 p.2) (p.1.getD j 0) := by
      simp [List.getD_eq_getElem?_getD, hj']
    rw [hget, cast_scaleRatEntry hdvd, mul_assoc]
  have hsum_neg : ∀ (p : List ℚ × ℚ) (z : ℕ → ℚ),
      ∑ j ∈ Finset.range ((p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).map (-·)).length,
        (((p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).map (-·)).getD j 0 : ℚ) * z j =
      -((eqRowDenom p.1 p.2 : ℚ) * ∑ j ∈ Finset.range p.1.length, p.1.getD j 0 * z j) := fun p z ↦
    by
    rw [← hsum_pos p z, List.length_map, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j < p.1.length := by simpa using hj
    have hget : ((p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).map (-·)).getD j 0 =
        -((p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).getD j 0) := by
      simp [List.getD_eq_getElem?_getD, hj']
    rw [hget, Int.cast_neg, neg_mul]
  simp only [LPFeasibility, ratEqSystemToLP, Set.mem_ofPred_eq, List.mem_flatten, List.mem_map]
  refine exists_congr fun z ↦ ⟨fun h p hp ↦ ?_, fun h c hmem_c ↦ ?_⟩
  · have hD_pos : (0 : ℚ) < (eqRowDenom p.1 p.2 : ℚ) := Nat.cast_pos.mpr (eqRowDenom_pos p.1 p.2)
    have hdvd : p.2.den ∣ eqRowDenom p.1 p.2 :=
      List.dvd_prod (List.mem_map.mpr ⟨p.2, List.mem_cons_self, rfl⟩)
    have hPos := h ⟨p.1.map (scaleRatEntry (eqRowDenom p.1 p.2)),
      scaleRatEntry (eqRowDenom p.1 p.2) p.2⟩ ⟨eqPairToLP p, ⟨p, hp, rfl⟩, by simp [eqPairToLP]⟩
    have hNeg := h ⟨(p.1.map (scaleRatEntry (eqRowDenom p.1 p.2))).map (-·),
      -scaleRatEntry (eqRowDenom p.1 p.2) p.2⟩ ⟨eqPairToLP p, ⟨p, hp, rfl⟩, by simp [eqPairToLP]⟩
    dsimp only at hPos hNeg; rw [hsum_pos, cast_scaleRatEntry hdvd] at hPos
    rw [hsum_neg, Int.cast_neg, cast_scaleRatEntry hdvd] at hNeg
    exact mul_left_cancel₀ hD_pos.ne' (by linarith)
  · obtain ⟨l, ⟨p, hp, rfl⟩, hc⟩ := hmem_c
    have hdvd : p.2.den ∣ eqRowDenom p.1 p.2 :=
      List.dvd_prod (List.mem_map.mpr ⟨p.2, List.mem_cons_self, rfl⟩)
    simp only [eqPairToLP, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · dsimp only; rw [hsum_pos, h p hp, cast_scaleRatEntry hdvd]
    · dsimp only; rw [hsum_neg, h p hp, Int.cast_neg, cast_scaleRatEntry hdvd]

/-! ### 2. Exact Rational Solvability via Fraction-Free Bareiss and Integer Feasibility -/
private lemma augMatrix_smul_rhs_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : ℤ) (i : Fin m) {j : Fin (n + 1)} (hj : j.val < n) :
    PaperLib.Matrix.augMatrix A (c • b) i j = PaperLib.Matrix.augMatrix A b i j := by
  have hj' : j = (⟨j.val, hj⟩ : Fin n).castSucc := Fin.ext rfl
  rw [hj', PaperLib.Matrix.augMatrix_castSucc, PaperLib.Matrix.augMatrix_castSucc]
private lemma borderedMinor_augMatrix_smul_rhs {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : ℤ)
    (hr : r ≤ m) (hrn : r ≤ n) (i : Fin m) :
    PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A (c • b)) r hr hrn i (Fin.last n) =
      c * PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A b) r hr hrn i (Fin.last n) :=
  by
  let M := PaperLib.Matrix.borderedSubmatrix (PaperLib.Matrix.augMatrix A b) r hr hrn i (Fin.last n)
  let M' :=
    PaperLib.Matrix.borderedSubmatrix (PaperLib.Matrix.augMatrix A (c • b)) r hr hrn i (Fin.last n)
  have hM' : M' = M.updateCol (Fin.last r) (c • fun a ↦ M a (Fin.last r)) := by
    ext a k
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [Matrix.updateCol_self]
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
        simp [M, M', PaperLib.Matrix.borderedSubmatrix_apply_last_last,
          PaperLib.Matrix.borderedSubmatrix_apply_castSucc_last, PaperLib.Matrix.augMatrix_last]
    · rw [Matrix.updateCol_ne (Fin.castSucc_ne_last k')]
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · simp only [M, M', PaperLib.Matrix.borderedSubmatrix_apply_last_castSucc]
        exact augMatrix_smul_rhs_of_lt A b c i (lt_of_lt_of_le k'.isLt hrn)
      · simp only [M, M', PaperLib.Matrix.borderedSubmatrix_apply_castSucc_castSucc]
        exact augMatrix_smul_rhs_of_lt A b c _ (lt_of_lt_of_le k'.isLt hrn)
  rw [PaperLib.Matrix.borderedMinor_eq_det, PaperLib.Matrix.borderedMinor_eq_det]
  change M'.det = c * M.det
  rw [hM', Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
private lemma leadingMinor_augMatrix_smul_rhs {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : ℤ) (hr : r ≤ m) (hrn : r ≤ n) :
    PaperLib.Matrix.leadingMinor (PaperLib.Matrix.augMatrix A (c • b)) r hr hrn =
      PaperLib.Matrix.leadingMinor (PaperLib.Matrix.augMatrix A b) r hr hrn := by
  rw [PaperLib.Matrix.leadingMinor_eq_det, PaperLib.Matrix.leadingMinor_eq_det,
    PaperLib.Matrix.leadingSubmatrix_augMatrix, PaperLib.Matrix.leadingSubmatrix_augMatrix]
private lemma borderedMinor_augMatrix_castSucc_smul_rhs {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : ℤ)
    (hr : r ≤ m) (hrn : r ≤ n) (i : Fin m) (j : Fin n) :
    PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A (c • b)) r hr hrn i j.castSucc =
      PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A b) r hr hrn i j.castSucc := by
  rw [PaperLib.Matrix.borderedMinor_eq_det, PaperLib.Matrix.borderedMinor_eq_det]
  congr 1; ext a k
  refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · simp [PaperLib.Matrix.borderedSubmatrix_apply_last_last, PaperLib.Matrix.augMatrix_castSucc]
  · simp [PaperLib.Matrix.borderedSubmatrix_apply_castSucc_last, PaperLib.Matrix.augMatrix_castSucc]
  · simp only [PaperLib.Matrix.borderedSubmatrix_apply_last_castSucc]
    exact augMatrix_smul_rhs_of_lt A b c i (lt_of_lt_of_le k'.isLt hrn)
  · simp only [PaperLib.Matrix.borderedSubmatrix_apply_castSucc_castSucc]
    exact augMatrix_smul_rhs_of_lt A b c _ (lt_of_lt_of_le k'.isLt hrn)

/-- Multiply the right-hand side column of a flattened `m × (n + 1)` augmented matrix by `D`. -/
def scaleAugRhs (m n : ℕ) (aug : List ℕ) (D : ℕ) : List ℕ :=
  (List.range (m * (n + 1))).map fun k ↦
    if k % (n + 1) = n then intToNatCode (natCodeToInt (aug.getD k 0) * (D : ℤ))
    else aug.getD k 0
private lemma scaleAugRhs_encodeAugMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (D : ℕ) :
    scaleAugRhs m n (encodeAugMatrix A b) D = encodeAugMatrix A ((D : ℤ) • b) := by
  refine List.ext_getElem (by simp [scaleAugRhs, length_encodeAugMatrix]) fun k hk₁ hk₂ ↦ ?_
  simp only [scaleAugRhs, List.length_map, List.length_range] at hk₁
  have hdiv : k / (n + 1) < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod : k % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hidx : k = (k / (n + 1)) * (n + 1) + k % (n + 1) := by
    have := Nat.div_add_mod k (n + 1); linarith
  have h1 := encodeAugMatrix_getD A b ⟨k / (n + 1), hdiv⟩ ⟨k % (n + 1), hmod⟩
  have h2 := encodeAugMatrix_getD A ((D : ℤ) • b) ⟨k / (n + 1), hdiv⟩ ⟨k % (n + 1), hmod⟩
  have hrhs : (encodeAugMatrix A ((D : ℤ) • b))[k]'hk₂ =
      (encodeAugMatrix A ((D : ℤ) • b)).getD ((k / (n + 1)) * (n + 1) + k % (n + 1)) 0 := by
    rw [← hidx, List.getD_eq_getElem _ _ hk₂]
  rw [← hidx] at h1; simp only [scaleAugRhs, List.getElem_map, List.getElem_range]
  rw [hrhs, h2, h1]
  by_cases hc : k % (n + 1) = n
  · have hlast : (⟨k % (n + 1), hmod⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hc
    rw [hlast, PaperLib.Matrix.augMatrix_last, PaperLib.Matrix.augMatrix_last]
    simp only [hc, ↓reduceIte, natCodeToInt_intToNatCode, Pi.smul_apply, smul_eq_mul, mul_comm]
  · have hlt : k % (n + 1) < n := by omega
    have hcs : (⟨k % (n + 1), hmod⟩ : Fin (n + 1)) = (⟨k % (n + 1), hlt⟩ : Fin n).castSucc := rfl
    rw [hcs, PaperLib.Matrix.augMatrix_castSucc, PaperLib.Matrix.augMatrix_castSucc]
    simp only [hc, ↓reduceIte]

/-- Deterministic polynomial-time decider for rational linear system feasibility `A z = b`:
computes the nonzero leading pivot determinant `D = |bareissDet (bareissRun m n aug)|` and tests
integer feasibility of `A x = D • b` via `intLinearSystemFeasible`. -/
def ratLinearSystemFeasible (m n : ℕ) (aug : List ℕ) : Bool :=
  let D := (bareissDet (bareissRun m n aug)).natAbs
  intLinearSystemFeasible m n (scaleAugRhs m n aug D)

/-- Exact rational solvability criterion: `ratLinearSystemFeasible m n (encodeAugMatrix A b) = true`
holds if and only if `A z = b` admits a rational solution `z : Fin n → ℚ`. -/
theorem ratLinearSystemFeasible_eq_true_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ratLinearSystemFeasible m n (encodeAugMatrix A b) = true ↔
      ∃ z : Fin n → ℚ, ∀ i : Fin m, ∑ j : Fin n, (A i j : ℚ) * z j = (b i : ℚ) := by
  let aug := encodeAugMatrix A b
  let H := max 1 aug.sum
  have hH : 1 ≤ H := le_max_left 1 aug.sum
  have hX : ∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (aug.getD (i.val * (n + 1) + j.val) 0)).natAbs ≤ H := fun i j ↦
    le_trans (natAbs_natCodeToInt_le _) (le_trans
      (by
        by_cases hlt : i.val * (n + 1) + j.val < aug.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact List.le_sum_of_mem (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _)
      (le_max_right 1 aug.sum))
  have hinv := bareissRun_invariant m n aug H hH hX (min m n) le_rfl
  rw [← bareissRun_eq m n aug] at hinv
  rcases hinv with
    ⟨_, _, σ, τ₀, τ, hr_t, hτ_cast, hτ_last, hd_eq, hd_ne, _, hM, _, _, _, hzero⟩
  set s := bareissRun m n aug; set r := bareissRank s
  set d : ℤ := bareissDet s; set D : ℕ := d.natAbs
  have hD_ne : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd_ne)
  unfold ratLinearSystemFeasible
  change intLinearSystemFeasible m n (scaleAugRhs m n (encodeAugMatrix A b) D) = true ↔ _
  rw [scaleAugRhs_encodeAugMatrix, intLinearSystemFeasible_eq_true_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    refine ⟨fun j ↦ (x j : ℚ) / (D : ℚ), fun i ↦ ?_⟩
    have hi : ∑ j : Fin n, (A i j : ℚ) * (x j : ℚ) = (D : ℚ) * (b i : ℚ) := by
      have := congr_fun hx i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
    have hdiv : ∑ j : Fin n, (A i j : ℚ) * ((x j : ℚ) / (D : ℚ)) =
        (∑ j : Fin n, (A i j : ℚ) * (x j : ℚ)) / (D : ℚ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiv, hi, mul_div_cancel_left₀ _ hDq]
  · rintro ⟨z, hz⟩
    have hr_m : r ≤ m := le_trans hr_t (min_le_left m n)
    have hr_n : r ≤ n := le_trans hr_t (min_le_right m n)
    let A' := A.submatrix σ τ₀
    let b' := b ∘ σ
    let X : Matrix (Fin m) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.val * (n + 1) + j.val) 0)
    have hX_eq : X = PaperLib.Matrix.augMatrix A b := by
      ext i j; exact natCodeToInt_encodeAugMatrix_getD A b i j
    have hX_sub : X.submatrix σ τ = PaperLib.Matrix.augMatrix A' b' := by
      ext i j; rw [Matrix.submatrix_apply, hX_eq]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [hτ_last, PaperLib.Matrix.augMatrix_last, PaperLib.Matrix.augMatrix_last]; rfl
      · rw [hτ_cast j', PaperLib.Matrix.augMatrix_castSucc, PaperLib.Matrix.augMatrix_castSucc]
        rfl
    have hd_eq' : d = PaperLib.Matrix.leadingMinor (PaperLib.Matrix.augMatrix A' b') r hr_m hr_n :=
      by rw [← hX_sub]; exact hd_eq
    have hzero_bm : ∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, r ≤ j.val →
        PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A' b') r hr_m hr_n i j.castSucc =
          0 := by
      intro i hi j hj; rw [← hX_sub, ← hM i j.castSucc hi hj]
      exact hzero (lt_min (lt_of_le_of_lt hi i.isLt) (lt_of_le_of_lt hj j.isLt)) i j hi hj
    have hrhs : ∀ i : Fin m, r ≤ i.val →
        PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A' b') r hr_m hr_n i
          (Fin.last n) = 0 := by
      intro i hi; by_contra hbm_ne
      let M : ℕ := ∏ j : Fin n, (z j).den
      have hM_ne : (M : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (z j).pos).ne'
      let xM : Fin n → ℤ := fun j ↦ scaleRatEntry M (z (τ₀ j))
      have hxM : A' *ᵥ xM = (M : ℤ) • b' := by
        ext row; apply Int.cast_injective (α := ℚ)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
          Int.cast_mul, Int.cast_natCast, A', Matrix.submatrix_apply, b', Function.comp_apply]
        have hterm : ∀ j : Fin n, (A (σ row) (τ₀ j) : ℚ) * (xM j : ℚ) =
            (M : ℚ) * ((A (σ row) (τ₀ j) : ℚ) * z (τ₀ j)) := fun j ↦ by
          have hdvd : (z (τ₀ j)).den ∣ M :=
            Finset.dvd_prod_of_mem (fun k ↦ (z k).den) (Finset.mem_univ (τ₀ j))
          dsimp only [xM]; rw [cast_scaleRatEntry hdvd]; ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
          Equiv.sum_comp τ₀ (fun j ↦ (A (σ row) j : ℚ) * z j), hz (σ row)]
      exact PaperLib.Matrix.not_exists_int_mulVec_of_borderedMinor_rhs_ne_zero A' ((M : ℤ) • b')
        hr_m hr_n (by rw [leadingMinor_augMatrix_smul_rhs]; exact hd_eq' ▸ hd_ne)
        (fun r' hr' j hj ↦ by
          rw [borderedMinor_augMatrix_castSucc_smul_rhs]; exact hzero_bm r' hr' j hj)
        ⟨i, hi, by rw [borderedMinor_augMatrix_smul_rhs]; exact mul_ne_zero hM_ne hbm_ne⟩
        ⟨xM, hxM⟩
    let B : Matrix (Fin r) (Fin r) ℤ :=
      A'.submatrix (fun k : Fin r ↦ ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩)
        (fun k : Fin r ↦ ⟨k.val, lt_of_lt_of_le k.isLt hr_n⟩)
    let topB : Fin r → ℤ := fun k ↦ b' ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩
    have hBdet : B.det = d := by
      rw [hd_eq', PaperLib.Matrix.leadingMinor_eq_det, PaperLib.Matrix.leadingSubmatrix_augMatrix]
    let y : Fin r → ℤ := B.adjugate *ᵥ topB
    let x : Fin n → ℤ := fun j ↦ if hj : j.val < r then y ⟨j.val, hj⟩ else 0
    have htop : A'.submatrix (fun k : Fin r ↦ ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩) id *ᵥ x =
        fun k : Fin r ↦ (d • b') ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩ := by
      ext k
      have hsum : (A'.submatrix (fun a : Fin r ↦ ⟨a.val, lt_of_lt_of_le a.isLt hr_m⟩) id *ᵥ x) k =
          (B *ᵥ y) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, B]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image
            (fun j : Fin r ↦ (⟨j.val, lt_of_lt_of_le j.isLt hr_n⟩ : Fin n)))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (g := fun j : Fin r ↦ (⟨j.val, lt_of_lt_of_le j.isLt hr_n⟩ : Fin n))
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [x, j.isLt]
        · intro j _ hj
          have hge : ¬ j.val < r := fun hlt ↦
            hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [x, hge]
      rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, hBdet]; rfl
    have hx_all : A' *ᵥ x = d • b' :=
      (PaperLib.Matrix.int_mulVec_eq_iff_topRows A' (d • b') hr_m hr_n
        (by rw [leadingMinor_augMatrix_smul_rhs]; exact hd_eq' ▸ hd_ne)
        (fun i hi j hj ↦ by
          rw [borderedMinor_augMatrix_castSucc_smul_rhs]; exact hzero_bm i hi j hj)
        (fun i hi ↦ by rw [borderedMinor_augMatrix_smul_rhs, hrhs i hi, mul_zero]) x).mpr htop
    have hD_cases : (D : ℤ) = d ∨ (D : ℤ) = -d := by
      rcases le_or_gt 0 d with h | h
      · exact Or.inl (Int.natAbs_of_nonneg h)
      · exact Or.inr (by omega)
    rcases hD_cases with hDd | hDd
    · refine ⟨x ∘ τ₀.symm, ?_⟩
      ext i; have h := congr_fun hx_all (σ.symm i)
      simp only [Matrix.mulVec, dotProduct, A', Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul,
        b', Function.comp_apply, Equiv.apply_symm_apply, ← hDd] at h ⊢
      rw [← Equiv.sum_comp τ₀ (fun j ↦ A i j * x (τ₀.symm j))]; simpa using h
    · refine ⟨(-x) ∘ τ₀.symm, ?_⟩
      ext i; have h := congr_fun hx_all (σ.symm i)
      simp only [Matrix.mulVec, dotProduct, A', Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul,
        b', Function.comp_apply, Equiv.apply_symm_apply, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib] at h ⊢
      rw [← Equiv.sum_comp τ₀ (fun j ↦ A i j * x (τ₀.symm j)), hDd]
      simpa [neg_mul] using congrArg Neg.neg h

/-! ### 3. Matrix/Vector Accessors, Canonical Encoding, and `SparseLinearSystem` -/

/-- Entry `(i, j)` of a rational matrix `mat`, defaulting to `0` out of bounds. -/
@[expose]
def matEntry (mat : List (List ℚ)) (i j : ℕ) : ℚ := (mat.getD i []).getD j 0

@[simp] theorem matEntry_nil (i j : ℕ) : matEntry [] i j = 0 := by simp [matEntry]

@[simp] theorem matEntry_cons_zero (row : List ℚ) (rows : List (List ℚ)) (j : ℕ) :
    matEntry (row :: rows) 0 j = row.getD j 0 := rfl

@[simp] theorem matEntry_cons_succ (row : List ℚ) (rows : List (List ℚ)) (i j : ℕ) :
    matEntry (row :: rows) (i + 1) j = matEntry rows i j := rfl

/-- Evaluating `matEntry` on a matrix built via `List.range` maps inside bounds. -/
theorem matEntry_map_range {m n : ℕ} (f : ℕ → ℕ → ℚ) {i j : ℕ} (hi : i < m) (hj : j < n) :
    matEntry ((List.range m).map fun r ↦ (List.range n).map fun c ↦ f r c) i j = f i j := by
  simp [matEntry, List.getD_eq_getElem?_getD, hi, hj]

/-- Explicit `List.getD` expression for `matEntry`. -/
theorem matEntry_eq_getD (mat : List (List ℚ)) (i j : ℕ) :
    matEntry mat i j = (mat.getD i []).getD j 0 := rfl

/-- Entry `i` of a rational vector `v`, defaulting to `0` out of bounds. -/
@[expose]
def vecEntry (v : List ℚ) (i : ℕ) : ℚ := v.getD i 0

/-- An instance `(m, n, mat, rhs, budget)` of **Sparse Linear System**: an `m × n` rational matrix
`mat` (`m, n` in unary), length-`m` right-hand side `rhs`, and binary `ℓ₀` budget `budget`. -/
@[ext]
structure SparseLinearSystemInstance where
  /-- Number of equations (rows), encoded in unary. -/
  m : ℕ
  /-- Number of variables (columns), encoded in unary. -/
  n : ℕ
  /-- Explicit `m × n` rational coefficient matrix `A`. -/
  mat : List (List ℚ)
  /-- Rational right-hand side vector `b`. -/
  rhs : List ℚ
  /-- Sparsity budget `t` (`‖z‖₀ ≤ t`), encoded in binary. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Flat natural-number serialization of a rational list as pairs `[intToNatCode q.num, q.den]`. -/
@[expose] def encodeRatList (xs : List ℚ) : List ℕ :=
  xs.flatMap fun q ↦ [intToNatCode q.num, q.den]

/-- Row-major `m × n` flat serialization of `matEntry mat i j` as `[intToNatCode q.num, q.den]`. -/
@[expose] def encodeRectRat (m n : ℕ) (mat : List (List ℚ)) : List ℕ :=
  (List.range (m * n)).flatMap fun idx ↦
    let q := matEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den]

/-- Flat natural-number serialization of a ragged rational matrix as length-prefixed rows. -/
@[expose] def encodeRatMat (mat : List (List ℚ)) : List ℕ :=
  mat.flatMap fun row ↦ row.length :: encodeRatList row
private lemma intToNatCode_injective : Function.Injective intToNatCode := fun _ _ h ↦ by
  simpa using congrArg natCodeToInt h
lemma encodeRatList_injective : Function.Injective encodeRatList := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [encodeRatList] at h
  | cons q qs ih =>
    cases ys with
    | nil => simp [encodeRatList] at h
    | cons r rs =>
      simp only [encodeRatList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact congrArg₂ List.cons (Rat.ext (intToNatCode_injective h.1) h.2.1) (ih h.2.2)
lemma length_encodeRatList (row : List ℚ) :
    (encodeRatList row).length = 2 * row.length := by
  induction row with
  | nil => simp [encodeRatList]
  | cons _ _ ih => simp only [encodeRatList, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega
lemma encodeRatMat_injective : Function.Injective encodeRatMat := by
  intro m₁ m₂ h; induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons _ _ => simp [encodeRatMat] at h
  | cons r₁ rs₁ ih =>
    cases m₂ with
    | nil => simp [encodeRatMat] at h
    | cons r₂ rs₂ =>
      simp only [encodeRatMat, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      have h1 : (encodeRatList r₁).length = 2 * r₁.length := length_encodeRatList r₁
      have h2 : (encodeRatList r₂).length = 2 * r₁.length := by rw [length_encodeRatList, h.1]
      have htake := congrArg (List.take (2 * r₁.length)) h.2
      have hdrop := congrArg (List.drop (2 * r₁.length)) h.2
      rw [List.take_left' h1, List.take_left' h2] at htake
      rw [List.drop_left' h1, List.drop_left' h2] at hdrop
      exact congrArg₂ List.cons (encodeRatList_injective htake) (ih hdrop)
abbrev encBinNatEmb : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
abbrev encBinNatListEmb : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
abbrev SparseRaw : Type := ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ
abbrev encSparseRaw : SparseRaw ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBinNatListEmb
    (encPair encBinNatListEmb (encPair encBinNatListEmb encBinNatEmb))))
abbrev encSparseProd : SparseRaw → List (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit (encodeProdList encodeBinaryNatList
    (encodeProdList encodeBinaryNatList (encodeProdList encodeBinaryNatList encodeBinaryNat))))
@[expose] def toSparseRaw (x : SparseLinearSystemInstance) : SparseRaw :=
  (x.m, x.n, encodeRectRat x.m x.n x.mat, encodeRatMat x.mat, encodeRatList x.rhs, x.budget)

/-- Canonical binary encoding of `SparseLinearSystemInstance`: unary `(m, n)` paired with binary
natural-number lists encoding the `m × n` rational table, ragged `mat`, `rhs`, and `budget`. -/
@[expose] def encSparseLinearSystem : SparseLinearSystemInstance ↪ List Bool where
  toFun x := encSparseRaw (toSparseRaw x)
  inj' x y h := by
    have hr := encSparseRaw.injective h
    simp only [toSparseRaw, Prod.mk.injEq] at hr; exact SparseLinearSystemInstance.ext hr.1 hr.2.1
      (encodeRatMat_injective hr.2.2.2.1) (encodeRatList_injective hr.2.2.2.2.1) hr.2.2.2.2.2

/-- **Sparse Linear System**: instances admitting `z : Fin n → ℚ` with `A z = b` and `‖z‖₀ ≤ t`. -/
@[expose]
def SparseLinearSystem : Set SparseLinearSystemInstance := {x | ∃ z : Fin x.n → ℚ,
    (∀ i : Fin x.m, ∑ j : Fin x.n, matEntry x.mat i.val j.val * z j = vecEntry x.rhs i.val) ∧
    (univ.filter fun j : Fin x.n ↦ z j ≠ 0).card ≤ x.budget}

namespace SparseLinearSystem

/-! ### 4. Polynomial-Time Verification and `NP` Membership via Bareiss Elimination -/
private lemma hasCslib_sparseRaw : HasCslibEncoding encSparseProd encSparseRaw := by
  let _ : HasCslibEncoding encodeBinaryNat encBinNatEmb := HasCslibEncoding.of_eq fun _ ↦ rfl
  let _ : HasCslibEncoding encodeBinaryNatList encBinNatListEmb :=
    HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance
lemma computableInPolyTime_toSparseRaw :
    ComputableInPolyTime encSparseLinearSystem encSparseProd toSparseRaw :=
  computableInPolyTime_reencode_along hasCslib_sparseRaw.of_cslib toSparseRaw
    (fun _ ↦ rfl) (fun _ ↦ rfl)
lemma getD_encodeRectRat {m n i j : ℕ} (mat : List (List ℚ)) (hi : i < m) (hj : j < n) :
    (encodeRectRat m n mat).getD (2 * (i * n + j)) 0 = intToNatCode (matEntry mat i j).num ∧
    (encodeRectRat m n mat).getD (2 * (i * n + j) + 1) 1 = (matEntry mat i j).den := by
  have hk : i * n + j < m * n := (Nat.add_lt_add_left hj (i * n)).trans_le (by
      rw [show i * n + n = (i + 1) * n by ring]; exact Nat.mul_le_mul_right n hi)
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  have hmod : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h0 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := matEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 0 (k := i * n + j) (j := 0)
    (by simp [hk]) (by omega)
  have h1 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := matEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 1 (k := i * n + j) (j := 1)
    (by simp [hk]) (by omega)
  simp only [List.getElem_range, hdiv, hmod, mul_comm (i * n + j) 2, add_zero] at h0 h1
  exact ⟨by simpa [encodeRectRat] using h0, by simpa [encodeRectRat] using h1⟩
lemma vecEntry_from_encodeRatList (v : List ℚ) (i : ℕ) :
    (if decide (2 * i + 1 < (encodeRatList v).length) then
        (encodeRatList v).getD (2 * i) 0 else 0) = intToNatCode (vecEntry v i).num ∧
    (if decide (2 * i + 1 < (encodeRatList v).length) then
        (encodeRatList v).getD (2 * i + 1) 1 else 1) = (vecEntry v i).den := by
  rw [length_encodeRatList]
  by_cases hi : i < v.length
  · have h2 : 2 * i + 1 < 2 * v.length := by omega
    simp only [h2, decide_true, ↓reduceIte]
    have h0 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
      (fun _ ↦ rfl) v 0 (k := i) (j := 0) hi (by omega)
    have h1 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
      (fun _ ↦ rfl) v 1 (k := i) (j := 1) hi (by omega)
    simp only [mul_comm i 2, add_zero] at h0 h1
    have hve : vecEntry v i = v[i] := by simp [vecEntry, List.getD_eq_getElem?_getD, hi]
    rw [hve]; exact ⟨by simpa [encodeRatList] using h0, by simpa [encodeRatList] using h1⟩
  · have h2 : ¬ 2 * i + 1 < 2 * v.length := by omega
    have hve : vecEntry v i = 0 := by
      simp [vecEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    simp [h2, hve]
@[expose] def rawVecNumCode (Lrhs : List ℕ) (i : ℕ) : ℕ :=
  if decide (2 * i + 1 < Lrhs.length) then Lrhs.getD (2 * i) 0 else 0
@[expose] def rawVecDen (Lrhs : List ℕ) (i : ℕ) : ℕ :=
  if decide (2 * i + 1 < Lrhs.length) then Lrhs.getD (2 * i + 1) 1 else 1
lemma prod_max_one_le_two_pow_len (ds : List ℕ) :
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
lemma list_prod_le_of_inj {ι : Type*} (s : Finset ι) (L : List ℕ) (f : ι → ℕ)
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
private lemma rawRectDenProd_le (x : SparseLinearSystemInstance) (i k : ℕ) (hk : k ≤ x.n) :
    (∏ j ∈ Finset.range k,
        (encodeRectRat x.m x.n x.mat).getD (2 * (i * x.n + j) + 1) 1) ≤
      2 ^ (encodeBinaryNatList (encodeRectRat x.m x.n x.mat)).length := by
  set L := encodeRectRat x.m x.n x.mat
  have hLlen : L.length = 2 * (x.m * x.n) := by
    simp [L, encodeRectRat, length_flatMap_const
      (f := fun idx : ℕ ↦
        let q := matEntry x.mat (idx / x.n) (idx % x.n); [intToNatCode q.num, q.den])
      (m := 2) (fun _ ↦ rfl), mul_comm]
  by_cases hi : i < x.m
  · have hlt : ∀ j ∈ Finset.range k, 2 * (i * x.n + j) + 1 < L.length := fun j hj ↦ by
      have hj' : j < x.n := (Finset.mem_range.mp hj).trans_le hk
      have h1 : i * x.n + j < x.m * x.n := (Nat.add_lt_add_left hj' _).trans_le (by
          rw [show i * x.n + x.n = (i + 1) * x.n by ring]; exact Nat.mul_le_mul_right x.n hi)
      omega
    have hle : (∏ j ∈ Finset.range k, L.getD (2 * (i * x.n + j) + 1) 1) ≤
        ∏ j ∈ Finset.range k, max 1 (L.getD (2 * (i * x.n + j) + 1) 0) :=
      Finset.prod_le_prod fun j hj ↦ by
        have hltj := hlt j hj
        rw [List.getD_eq_getElem _ _ hltj, List.getD_eq_getElem _ _ hltj]; exact le_max_right _ _
    exact hle.trans ((list_prod_le_of_inj (Finset.range k) L (fun j ↦ 2 * (i * x.n + j) + 1)
      (fun _ _ _ _ h ↦ by omega) hlt).trans (prod_max_one_le_two_pow_len L))
  · have hprod1 : (∏ j ∈ Finset.range k, L.getD (2 * (i * x.n + j) + 1) 1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ List.getD_eq_default _ _ (by
        have := Nat.mul_le_mul_right x.n (Nat.le_of_not_lt hi); omega)
    rw [hprod1]; exact Nat.one_le_two_pow
private lemma rawVecDen_le (v : List ℚ) (i : ℕ) :
    rawVecDen (encodeRatList v) i ≤ 2 ^ (encodeBinaryNatList (encodeRatList v)).length := by
  unfold rawVecDen; split_ifs with h
  · have hlt : 2 * i + 1 < (encodeRatList v).length := of_decide_eq_true h
    have h1 : (encodeRatList v).getD (2 * i + 1) 1 ≤
        max 1 ((encodeRatList v).getD (2 * i + 1) 0) := by
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]; exact le_max_right _ _
    have h2 := list_prod_le_of_inj ({()} : Finset Unit) (encodeRatList v) (fun _ ↦ 2 * i + 1)
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ hlt)
    simp only [Finset.prod_singleton] at h2
    exact (h1.trans h2).trans (prod_max_one_le_two_pow_len _)
  · exact Nat.one_le_two_pow
private def slsRowDenomStep (p : ((SparseLinearSystemInstance × ℕ) × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 *
    (encodeRectRat p.1.1.1.m p.1.1.1.n p.1.1.1.mat).getD (2 * (p.1.1.2 * p.1.1.1.n + p.1.2) + 1) 1]
private def slsRowDenom (x : SparseLinearSystemInstance) (i : ℕ) : ℕ :=
  (iterNatList slsRowDenomStep
    (fun q ↦ [rawVecDen (encodeRatList q.1.rhs) q.2]) (x, i) x.n).headD 1
private lemma iterNatList_slsRowDenomStep (x : SparseLinearSystemInstance) (i k : ℕ) :
    iterNatList slsRowDenomStep
      (fun q ↦ [rawVecDen (encodeRatList q.1.rhs) q.2]) (x, i) k =
    [rawVecDen (encodeRatList x.rhs) i *
      ∏ j ∈ Finset.range k, (encodeRectRat x.m x.n x.mat).getD (2 * (i * x.n + j) + 1) 1] := by
  induction k with
  | zero => rw [iterNatList_zero]; simp
  | succ k ih =>
    rw [iterNatList_succ, ih, Finset.prod_range_succ]
    simp only [slsRowDenomStep, List.headD_cons, mul_assoc]
private lemma slsRowDenom_eq_of_lt (x : SparseLinearSystemInstance) {i : ℕ} (hi : i < x.m) :
    slsRowDenom x i =
      (vecEntry x.rhs i).den * ∏ j ∈ Finset.range x.n, (matEntry x.mat i j).den := by
  unfold slsRowDenom; rw [iterNatList_slsRowDenomStep, List.headD_cons]
  have hvec : rawVecDen (encodeRatList x.rhs) i = (vecEntry x.rhs i).den :=
    (vecEntry_from_encodeRatList x.rhs i).2
  rw [hvec]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ (getD_encodeRectRat x.mat hi (Finset.mem_range.mp hj)).2
private lemma slsRowDenom_pos (x : SparseLinearSystemInstance) {i : ℕ} (hi : i < x.m) :
    0 < slsRowDenom x i := by
  rw [slsRowDenom_eq_of_lt x hi]
  exact Nat.mul_pos (vecEntry x.rhs i).pos (Finset.prod_pos fun j _ ↦ (matEntry x.mat i j).pos)
private lemma dvd_slsRowDenom_rhs (x : SparseLinearSystemInstance) {i : ℕ} (hi : i < x.m) :
    (vecEntry x.rhs i).den ∣ slsRowDenom x i := by
  rw [slsRowDenom_eq_of_lt x hi]; exact dvd_mul_right _ _
private lemma dvd_slsRowDenom_mat (x : SparseLinearSystemInstance) {i j : ℕ}
    (hi : i < x.m) (hj : j < x.n) : (matEntry x.mat i j).den ∣ slsRowDenom x i := by
  rw [slsRowDenom_eq_of_lt x hi]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)) _
private def slsMaskedMat (x : SparseLinearSystemInstance) (mask : List Bool) :
    Matrix (Fin (x.m + x.n)) (Fin x.n) ℤ := Matrix.of fun r c ↦
    if r.val < x.m then scaleRatEntry (slsRowDenom x r.val) (matEntry x.mat r.val c.val)
    else if !mask.getD (r.val - x.m) false && decide (c.val = r.val - x.m) then 1 else 0
private def slsMaskedRhs (x : SparseLinearSystemInstance) : Fin (x.m + x.n) → ℤ :=
  fun r ↦ if r.val < x.m then scaleRatEntry (slsRowDenom x r.val) (vecEntry x.rhs r.val) else 0
private def slsMaskVerifier (p : SparseLinearSystemInstance × List Bool) : Bool :=
  let aug := encodeAugMatrix (slsMaskedMat p.1 p.2) (slsMaskedRhs p.1)
  decide (p.2.length = p.1.n) && decide (bitsCountTrue p.2 ≤ p.1.budget) &&
    ratLinearSystemFeasible (p.1.m + p.1.n) p.1.n aug
lemma length_encBinNatList_le_of_singleton (v B : ℕ) (hv : v < 2 ^ B) :
    (encodeBinaryNatList [v]).length ≤ 2 * B + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have h1 := length_encodeBinaryNat_le_of_lt_two_pow v B hv
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
  simp; omega
private lemma length_encSparse_ge_components (x : SparseLinearSystemInstance) :
    x.m ≤ (encSparseLinearSystem x).length ∧
    x.n ≤ (encSparseLinearSystem x).length ∧
    (encodeBinaryNatList (encodeRectRat x.m x.n x.mat)).length ≤ (encSparseLinearSystem x).length ∧
    (encodeBinaryNatList (encodeRatList x.rhs)).length ≤ (encSparseLinearSystem x).length := by
  have hframe : ∀ w : List Bool, (frameBits w).length = 2 * w.length + 1 := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih => rw [frameBits_cons, List.length_cons, List.length_cons, ih,
        List.length_cons]; omega
  have hlen : (encSparseLinearSystem x).length =
      (frameBits (encUnary x.m)).length + ((frameBits (encUnary x.n)).length +
        ((frameBits (encodeBinaryNatList (encodeRectRat x.m x.n x.mat))).length +
          ((frameBits (encodeBinaryNatList (encodeRatMat x.mat))).length +
            ((frameBits (encodeBinaryNatList (encodeRatList x.rhs))).length +
              (encodeBinaryNat x.budget).length)))) := by
    change (encSparseRaw (toSparseRaw x)).length = _
    simp only [encSparseRaw, toSparseRaw, encPair_apply, List.length_append]; rfl
  rw [hlen, hframe, hframe, hframe, hframe, hframe]
  simp only [encUnary_apply, List.length_replicate]; omega
lemma computableInPolyTime_getD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} {fi : α → ℕ}
    (hL : ComputableInPolyTime ea encodeBinaryNatList fL)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).getD (fi x) 1) :=
  (ComputableInPolyTime.ite (plt hi (hL.comp computableInPolyTime_length_binNatList))
    ((hL.prodMk hi).comp computableInPolyTime_getD_binNatList) (pconst 1)).of_eq fun x ↦ by
      by_cases h : fi x < (fL x).length <;> simp [h, List.getD_eq_getElem?_getD]
lemma computableInPolyTime_headD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} (hL : ComputableInPolyTime ea encodeBinaryNatList fL) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).headD 1) :=
  (computableInPolyTime_getD_default1 hL (pconst 0)).of_eq fun x ↦ by cases fL x <;> rfl
lemma computableInPolyTime_rawVecNum :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ rawVecNumCode q.1 q.2) := by
  let E := encodeProdList encodeBinaryNatList unaryUnit
  have hL : ComputableInPolyTime E encodeBinaryNatList Prod.fst := pfst
  have h2i := pmul (pconst 2) (psnd (ea := encodeBinaryNatList) (eb := unaryUnit))
  exact ComputableInPolyTime.ite
    (plt (padd h2i (pconst 1)) (hL.comp computableInPolyTime_length_binNatList))
    ((hL.prodMk h2i).comp computableInPolyTime_getD_binNatList) (pconst 0)
lemma computableInPolyTime_rawVecDen :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ rawVecDen q.1 q.2) := by
  let E := encodeProdList encodeBinaryNatList unaryUnit
  have hL : ComputableInPolyTime E encodeBinaryNatList Prod.fst := pfst
  have h2i1 := padd (pmul (pconst 2) (psnd (ea := encodeBinaryNatList) (eb := unaryUnit)))
    (pconst 1)
  exact ComputableInPolyTime.ite (plt h2i1 (hL.comp computableInPolyTime_length_binNatList))
    (computableInPolyTime_getD_default1 hL h2i1) (pconst 1)
private lemma computableInPolyTime_scaleAugRhs :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
        encodeBinaryNat)
      encodeBinaryNatList
      (fun p : ((ℕ × ℕ) × List ℕ) × ℕ ↦ scaleAugRhs p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let E := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
    encodeBinaryNat
  let EK := encodeProdList E unaryUnit
  have hm : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have haug : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ p.1.2) := pfst.comp psnd
  have hD : ComputableInPolyTime E encodeBinaryNat Prod.snd := psnd
  have hbound := pmul hm (padd hn (pconst 1))
  have hpK : ComputableInPolyTime EK E Prod.fst := pfst
  have hiK : ComputableInPolyTime EK unaryUnit Prod.snd := psnd
  have hnK := hpK.comp hn
  have haugK := hpK.comp haug
  have hDK := hpK.comp hD
  have hget := (haugK.prodMk hiK).comp computableInPolyTime_getD_binNatList
  have hscaled := (((hget.comp computableInPolyTime_natCodeToInt).prodMk
    (hDK.comp computableInPolyTime_natCast_int)).comp computableInPolyTime_mul_int).comp
    computableInPolyTime_intToNatCode
  have hentry : ComputableInPolyTime EK encodeBinaryNat
      (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ ↦
        if q.2 % (q.1.1.1.2 + 1) = q.1.1.1.2 then
          intToNatCode (natCodeToInt (q.1.1.2.getD q.2 0) * (q.1.2 : ℤ))
        else q.1.1.2.getD q.2 0) :=
    (ComputableInPolyTime.ite (peq (pmod hiK (padd hnK (pconst 1))) hnK) hscaled hget).of_eq
      fun q ↦ by by_cases h : q.2 % (q.1.1.1.2 + 1) = q.1.1.1.2 <;> simp [h]
  exact computableInPolyTime_build_binNatList hbound hentry
lemma computableInPolyTime_ratLinearSystemFeasible :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      encodeBool (fun p : (ℕ × ℕ) × List ℕ ↦ ratLinearSystemFeasible p.1.1 p.1.2 p.2) := by
  let E := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList
  have hD := computableInPolyTime_bareissRun.comp computableInPolyTime_bareissDetAbs
  have hsc := ((computableInPolyTime_id E).prodMk hD).comp computableInPolyTime_scaleAugRhs
  exact ((pfst.prodMk hsc).comp computableInPolyTime_intLinearSystemFeasible).of_eq fun _ ↦ rfl
private lemma computableInPolyTime_slsRowDenom :
    ComputableInPolyTime (encodeProdList encSparseLinearSystem unaryUnit) encodeBinaryNat
      (fun q : SparseLinearSystemInstance × ℕ ↦ slsRowDenom q.1 q.2) := by
  let E := encodeProdList encSparseLinearSystem unaryUnit
  let Est := encodeProdList (encodeProdList E unaryUnit) encodeBinaryNatList
  have hraw : ComputableInPolyTime E encSparseProd (fun q ↦ toSparseRaw q.1) :=
    pfst.comp computableInPolyTime_toSparseRaw
  have hn : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.n) := hraw.comp (psnd.comp pfst)
  have hLrhs : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ encodeRatList q.1.rhs) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hinit : ComputableInPolyTime E encodeBinaryNatList
      (fun q : SparseLinearSystemInstance × ℕ ↦ [rawVecDen (encodeRatList q.1.rhs) q.2]) :=
    ((hLrhs.prodMk (psnd (ea := encSparseLinearSystem) (eb := unaryUnit))).comp
      computableInPolyTime_rawVecDen).comp computableInPolyTime_singleton_binNatList
  have hraw_st : ComputableInPolyTime Est encSparseProd (fun q ↦ toSparseRaw q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp computableInPolyTime_toSparseRaw
  have hn_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.1.1.n) :=
    hraw_st.comp (psnd.comp pfst)
  have hLrect_st : ComputableInPolyTime Est encodeBinaryNatList
      (fun q ↦ encodeRectRat q.1.1.1.m q.1.1.1.n q.1.1.1.mat) :=
    hraw_st.comp (psnd.comp (psnd.comp pfst))
  have hi_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hj_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hidx_st := padd (pmul (pconst 2) (padd (pmul hi_st hn_st) hj_st)) (pconst 1)
  have hden_st := computableInPolyTime_getD_default1 hLrect_st hidx_st
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList slsRowDenomStep :=
    ((hacc.prodMk hden_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList hn hinit hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) fun q k hk ↦ by
      rw [iterNatList_slsRowDenomStep]
      have h1 := rawVecDen_le q.1.rhs q.2
      have h2 := rawRectDenProd_le q.1 q.2 k hk
      have h3 := length_encSparse_ge_components q.1
      have h4 : (encSparseLinearSystem q.1).length ≤ (E q).length := by simp [E]
      have hpow : rawVecDen (encodeRatList q.1.rhs) q.2 *
          ∏ j ∈ Finset.range k,
            (encodeRectRat q.1.m q.1.n q.1.mat).getD (2 * (q.2 * q.1.n + j) + 1) 1 <
          2 ^ (2 * (E q).length + 1) := by
        have hle : rawVecDen (encodeRatList q.1.rhs) q.2 *
            ∏ j ∈ Finset.range k,
              (encodeRectRat q.1.m q.1.n q.1.mat).getD (2 * (q.2 * q.1.n + j) + 1) 1 ≤
            2 ^ ((encodeBinaryNatList (encodeRatList q.1.rhs)).length +
              (encodeBinaryNatList (encodeRectRat q.1.m q.1.n q.1.mat)).length) := by
          rw [pow_add]; exact Nat.mul_le_mul h1 h2
        have hle2 : (encodeBinaryNatList (encodeRatList q.1.rhs)).length +
            (encodeBinaryNatList (encodeRectRat q.1.m q.1.n q.1.mat)).length ≤ 2 * (E q).length :=
          by omega
        exact (hle.trans (Nat.pow_le_pow_right (by omega) hle2)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_le_of_singleton _ (2 * (E q).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_headD_default1 hiter
private lemma computableInPolyTime_slsMaskVerifier :
    ComputableInPolyTime (encodeProdList encSparseLinearSystem (id : List Bool → List Bool))
      encodeBool slsMaskVerifier := by
  let E := encodeProdList encSparseLinearSystem (id : List Bool → List Bool)
  let EK := encodeProdList E unaryUnit
  have hx : ComputableInPolyTime E encSparseLinearSystem Prod.fst := pfst
  have hmask : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
  have hraw := hx.comp computableInPolyTime_toSparseRaw
  have hm : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.m) := hraw.comp pfst
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.n) := hraw.comp (psnd.comp pfst)
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ encodeRectRat p.1.m p.1.n p.1.mat) := hraw.comp (psnd.comp (psnd.comp pfst))
  have hLrhs : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ encodeRatList p.1.rhs) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hbud : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.budget) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp psnd))))
  have hmn := padd hm hn
  have htot := pmul hmn (padd hn (pconst 1))
  have hpK : ComputableInPolyTime EK E Prod.fst := pfst
  have hiK : ComputableInPolyTime EK unaryUnit Prod.snd := psnd
  have hxK := hpK.comp hx
  have hmaskK := hpK.comp hmask
  have hmK := hpK.comp hm
  have hnK := hpK.comp hn
  have hLrectK := hpK.comp hLrect
  have hLrhsK := hpK.comp hLrhs
  have hn1K := padd hnK (pconst 1)
  have hrK := pdiv hiK hn1K
  have hcK := pmod hiK hn1K
  have hD := (hxK.prodMk hrK).comp computableInPolyTime_slsRowDenom
  have hidx0 := pmul (pconst 2) (padd (pmul hrK hnK) hcK)
  have hnumCode := ComputableInPolyTime.ite (plt hcK hnK)
    ((hLrectK.prodMk hidx0).comp computableInPolyTime_getD_binNatList)
    ((hLrhsK.prodMk hrK).comp computableInPolyTime_rawVecNum)
  have hdenVal := ComputableInPolyTime.ite (plt hcK hnK)
    (computableInPolyTime_getD_default1 hLrectK (padd hidx0 (pconst 1)))
    ((hLrhsK.prodMk hrK).comp computableInPolyTime_rawVecDen)
  have htopEntry := (((hnumCode.comp computableInPolyTime_natCodeToInt).prodMk
      (((hD.prodMk hdenVal).comp computableInPolyTime_div_nat_binary).comp
        computableInPolyTime_natCast_int)).comp
      computableInPolyTime_mul_int).comp computableInPolyTime_intToNatCode
  have hsubR := psub hrK hmK
  have hbotEntry : ComputableInPolyTime EK encodeBinaryNat _ := ComputableInPolyTime.ite
    (((plt hcK hnK).and (pget_d hmaskK hsubR).not).and (peq hcK hsubR))
    (pconst (intToNatCode 1)) (pconst (intToNatCode 0))
  have hentry := ComputableInPolyTime.ite (plt hrK hmK) htopEntry hbotEntry
  have haug : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ encodeAugMatrix (slsMaskedMat p.1 p.2) (slsMaskedRhs p.1)) := by
    refine (computableInPolyTime_build_binNatList htot hentry).of_eq fun p ↦ ?_
    refine List.ext_getElem (by rw [length_encodeAugMatrix, List.length_map, List.length_range])
      fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hk₁
    have hdiv : k / (p.1.n + 1) < p.1.m + p.1.n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmod : k % (p.1.n + 1) < p.1.n + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hidx : k = (k / (p.1.n + 1)) * (p.1.n + 1) + k % (p.1.n + 1) := by
      have := Nat.div_add_mod k (p.1.n + 1); linarith
    have hget : (encodeAugMatrix (slsMaskedMat p.1 p.2) (slsMaskedRhs p.1))[k]'hk₂ =
        (encodeAugMatrix (slsMaskedMat p.1 p.2) (slsMaskedRhs p.1)).getD
          ((k / (p.1.n + 1)) * (p.1.n + 1) + k % (p.1.n + 1)) 0 := by
      rw [← hidx, List.getD_eq_getElem _ _ hk₂]
    rw [hget, List.getElem_map, List.getElem_range,
      encodeAugMatrix_getD (slsMaskedMat p.1 p.2) (slsMaskedRhs p.1)
        ⟨k / (p.1.n + 1), hdiv⟩ ⟨k % (p.1.n + 1), hmod⟩]
    simp only [Function.comp_apply]
    by_cases hr_lt : k / (p.1.n + 1) < p.1.m
    · simp only [hr_lt, decide_true, ↓reduceIte]
      by_cases hc_lt : k % (p.1.n + 1) < p.1.n
      · have hne : (⟨k % (p.1.n + 1), hmod⟩ : Fin (p.1.n + 1)) =
            (⟨k % (p.1.n + 1), hc_lt⟩ : Fin p.1.n).castSucc := rfl
        rw [hne, PaperLib.Matrix.augMatrix_castSucc]
        obtain ⟨hnum, hden⟩ := getD_encodeRectRat p.1.mat hr_lt hc_lt
        simp only [hc_lt, decide_true, ↓reduceIte, slsMaskedMat, Matrix.of_apply, hr_lt,
          scaleRatEntry, hnum, hden, natCodeToInt_intToNatCode]
      · have heq : (⟨k % (p.1.n + 1), hmod⟩ : Fin (p.1.n + 1)) = Fin.last p.1.n := by
          ext; simp; omega
        rw [heq, PaperLib.Matrix.augMatrix_last]
        simp only [hc_lt, decide_false, Bool.false_eq_true, ↓reduceIte, slsMaskedRhs, hr_lt,
          scaleRatEntry, rawVecNumCode, rawVecDen,
          (vecEntry_from_encodeRatList p.1.rhs (k / (p.1.n + 1))).1,
          (vecEntry_from_encodeRatList p.1.rhs (k / (p.1.n + 1))).2, natCodeToInt_intToNatCode]
    · simp only [hr_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hc_lt : k % (p.1.n + 1) < p.1.n
      · have hne : (⟨k % (p.1.n + 1), hmod⟩ : Fin (p.1.n + 1)) =
            (⟨k % (p.1.n + 1), hc_lt⟩ : Fin p.1.n).castSucc := rfl
        rw [hne, PaperLib.Matrix.augMatrix_castSucc]
        simp only [hc_lt, decide_true, Bool.true_and, slsMaskedMat, Matrix.of_apply, hr_lt,
          ↓reduceIte]
        split_ifs <;> simp
      · have heq : (⟨k % (p.1.n + 1), hmod⟩ : Fin (p.1.n + 1)) = Fin.last p.1.n := by
          ext; simp; omega
        rw [heq, PaperLib.Matrix.augMatrix_last]; simp [hc_lt, slsMaskedRhs, hr_lt]
  have hfeas := ((hmn.prodMk hn).prodMk haug).comp computableInPolyTime_ratLinearSystemFeasible
  have hcntLe := (((hmask.comp computableInPolyTime_bitsCountTrue).comp
    computableInPolyTime_unary_to_binary).prodMk hbud).comp computableInPolyTime_le_nat_binary
  exact ((peq (plen hmask) hn).and hcntLe).and hfeas

/-- `SparseLinearSystem` belongs to `Computability.InNP encSparseLinearSystem`. -/
theorem mem_NP : InNP encSparseLinearSystem SparseLinearSystem := by
  refine inNP_iff.mpr ⟨Polynomial.X, slsMaskVerifier, computableInPolyTime_slsMaskVerifier,
    fun x ↦ ?_⟩
  simp only [SparseLinearSystem, Set.mem_ofPred_eq, slsMaskVerifier, Bool.and_eq_true,
    decide_eq_true_eq, ratLinearSystemFeasible_eq_true_iff, Polynomial.eval_X]
  constructor
  · rintro ⟨z, hAz, hcard⟩
    let mask : List Bool := List.ofFn fun j : Fin x.n ↦ decide (z j ≠ 0)
    have hmlen : mask.length = x.n := List.length_ofFn
    refine ⟨mask, hmlen.le.trans (length_encSparse_ge_components x).2.1, ⟨hmlen, ?_⟩, z, ?_⟩
    · rw [bitsCountTrue_eq_card_filter_fin hmlen]
      have hfilt : (univ.filter fun j : Fin x.n ↦ mask.getD j.val false = true) =
          (univ.filter fun j : Fin x.n ↦ z j ≠ 0) := by
        ext j; simp [mask, List.getD_eq_getElem?_getD]
      rw [hfilt]; exact hcard
    · intro r
      by_cases hr : r.val < x.m
      · simp only [slsMaskedMat, slsMaskedRhs, Matrix.of_apply, hr, ↓reduceIte]
        have hsum : ∑ j : Fin x.n,
            ((scaleRatEntry (slsRowDenom x r.val) (matEntry x.mat r.val j.val) : ℤ) : ℚ) * z j =
            (slsRowDenom x r.val : ℚ) * ∑ j : Fin x.n, matEntry x.mat r.val j.val * z j := by
          rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
          rw [cast_scaleRatEntry (dvd_slsRowDenom_mat x hr j.isLt), mul_assoc]
        rw [hsum, hAz ⟨r.val, hr⟩, cast_scaleRatEntry (dvd_slsRowDenom_rhs x hr)]
      · simp only [slsMaskedMat, slsMaskedRhs, Matrix.of_apply, hr, ↓reduceIte, Int.cast_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjeq : j.val = r.val - x.m
        · have hmget : mask.getD (r.val - x.m) false = decide (z j ≠ 0) := by
            rw [← hjeq]; simp [mask, List.getD_eq_getElem?_getD]
          rw [hmget]; by_cases hzj : z j = 0 <;> simp [hzj, hjeq]
        · simp [hjeq]
  · rintro ⟨mask, -, ⟨hmlen, hbud⟩, z, hz⟩
    refine ⟨z, fun i ↦ ?_, ?_⟩
    · have hi := hz ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      simp only [slsMaskedMat, slsMaskedRhs, Matrix.of_apply, i.isLt, ↓reduceIte] at hi
      have hD_pos : (0 : ℚ) < (slsRowDenom x i.val : ℚ) :=
        Nat.cast_pos.mpr (slsRowDenom_pos x i.isLt)
      have hsum : ∑ j : Fin x.n,
          ((scaleRatEntry (slsRowDenom x i.val) (matEntry x.mat i.val j.val) : ℤ) : ℚ) * z j =
          (slsRowDenom x i.val : ℚ) * ∑ j : Fin x.n, matEntry x.mat i.val j.val * z j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [cast_scaleRatEntry (dvd_slsRowDenom_mat x i.isLt j.isLt), mul_assoc]
      rw [hsum, cast_scaleRatEntry (dvd_slsRowDenom_rhs x i.isLt)] at hi
      exact mul_left_cancel₀ hD_pos.ne' hi
    · have hzero : ∀ j : Fin x.n, mask.getD j.val false = false → z j = 0 := by
        intro j hmf
        have hj := hz ⟨x.m + j.val, Nat.add_lt_add_left j.isLt x.m⟩
        have hnot : ¬ x.m + j.val < x.m := by omega
        have hsub : x.m + j.val - x.m = j.val := Nat.add_sub_cancel_left x.m j.val
        simp only [slsMaskedMat, slsMaskedRhs, Matrix.of_apply, hnot, ↓reduceIte, hsub, hmf,
          Bool.not_false, Bool.true_and, Int.cast_zero] at hj
        have hterm : ∀ l : Fin x.n,
            ((if decide (l.val = j.val) then (1 : ℤ) else 0 : ℤ) : ℚ) * z l =
              if l = j then z j else 0 := fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp
          · have hne : l.val ≠ j.val := fun h ↦ hlj (Fin.ext h); simp [hne, hlj]
        rw [sum_congr rfl fun l _ ↦ hterm l] at hj
        simpa only [sum_ite_eq', mem_univ, ↓reduceIte] using hj
      have hsub : (univ.filter fun j : Fin x.n ↦ z j ≠ 0) ⊆
          (univ.filter fun j : Fin x.n ↦ mask.getD j.val false = true) := fun j hj ↦ by
        rw [mem_filter] at hj ⊢; refine ⟨mem_univ _, ?_⟩
        cases hmb : mask.getD j.val false
        · exact (hj.2 (hzero j hmb)).elim
        · rfl
      exact (card_le_card hsub).trans ((bitsCountTrue_eq_card_filter_fin hmlen).symm ▸ hbud)

/-! ### 5. Reduction from `subsetSumLanguage` and Unconditional `NP`-Completeness -/

/-- Fixed accepted `SparseLinearSystem` instance (`0 × 0`). -/
def yesInstance : SparseLinearSystemInstance := ⟨0, 0, [], [], 0⟩

/-- Fixed rejected `SparseLinearSystem` instance (`0 * z = 1`). -/
def noInstance : SparseLinearSystemInstance := ⟨1, 0, [[]], [1], 0⟩
private theorem yesInstance_mem : yesInstance ∈ SparseLinearSystem :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, le_trans (card_le_univ _) (by decide)⟩
private theorem noInstance_notMem : noInstance ∉ SparseLinearSystem := by
  rintro ⟨z, hz, _⟩
  have h0 := hz ⟨0, by decide⟩
  have hsum : (∑ j : Fin noInstance.n, matEntry noInstance.mat 0 j.val * z j) = 0 :=
    sum_eq_zero fun j _ ↦ Fin.elim0 j
  rw [hsum] at h0; simp [noInstance, vecEntry] at h0
private def ssMatNat (as : List ℕ) (r c : ℕ) : ℕ :=
  if r < as.length then if c = r ∨ c = as.length + r then 1 else 0
  else if c < as.length then as.getD c 0 else 0

/-- Polynomial-time reduction from `Computability.subsetSumLanguage` to `SparseLinearSystem`:
for `W :: as` with `k = as.length`, builds the `(k + 1) × (2 k)` system `x_i + y_i = 1`
(`0 ≤ i < k`) and `∑_i a_i x_i = W` with sparsity budget `k`. -/
def fromSubsetSum : List ℕ → SparseLinearSystemInstance
  | [] => noInstance
  | W :: as =>
    let mat := (List.range (as.length + 1)).map fun r ↦
      (List.range (2 * as.length)).map fun c ↦ (ssMatNat as r c : ℚ)
    let rhs := (List.range (as.length + 1)).map fun r ↦ (if r < as.length then (1 : ℕ) else W : ℚ)
    ⟨as.length + 1, 2 * as.length, mat, rhs, as.length⟩

theorem fromSubsetSum_mem_iff (xs : List ℕ) :
    fromSubsetSum xs ∈ SparseLinearSystem ↔ xs ∈ subsetSumLanguage := by
  cases xs with
  | nil =>
    rw [fromSubsetSum, mem_subsetSumLanguage_iff]
    exact ⟨fun h ↦ (noInstance_notMem h).elim, fun ⟨_, _, h, _⟩ ↦ by cases h⟩
  | cons W as =>
    rw [cons_mem_subsetSumLanguage_iff]
    simp only [fromSubsetSum, SparseLinearSystem, Set.mem_ofPred_eq]
    let mat := (List.range (as.length + 1)).map fun r' ↦
      (List.range (2 * as.length)).map fun c' ↦ (ssMatNat as r' c' : ℚ)
    have hmat : ∀ (r : Fin (as.length + 1)) (c : Fin (2 * as.length)),
        matEntry mat r.val c.val = (ssMatNat as r.val c.val : ℚ) := fun r c ↦
      matEntry_map_range _ r.isLt c.isLt
    have hrhs : ∀ (r : Fin (as.length + 1)),
        vecEntry ((List.range (as.length + 1)).map fun r' ↦
          (if r' < as.length then (1 : ℕ) else W : ℚ)) r.val =
        if r.val < as.length then (1 : ℚ) else (W : ℚ) := fun r ↦ by
      simp [vecEntry, List.getD_eq_getElem?_getD, r.isLt]
    have hrow_pair : ∀ (z : Fin (2 * as.length) → ℚ) (i : Fin as.length),
        ∑ c : Fin (2 * as.length), matEntry mat i.val c.val * z c =
        z ⟨i.val, by omega⟩ + z ⟨as.length + i.val, by omega⟩ := fun z i ↦ by
      have has_ne : as ≠ [] := by intro h; subst h; exact Nat.not_lt_zero _ i.isLt
      have hterm : ∀ c : Fin (2 * as.length), matEntry mat i.val c.val * z c =
          (if c = ⟨i.val, by omega⟩ then z c else 0) +
          (if c = ⟨as.length + i.val, by omega⟩ then z c else 0) := fun c ↦ by
        rw [hmat ⟨i.val, by omega⟩ c]; simp only [ssMatNat, i.isLt, ↓reduceIte]
        by_cases hc1 : c = ⟨i.val, by omega⟩
        · simp [hc1, has_ne]
        · by_cases hc2 : c = ⟨as.length + i.val, by omega⟩
          · simp [hc2, has_ne]
          · have hne1 : c.val ≠ i.val := fun h ↦ hc1 (Fin.ext h)
            have hne2 : c.val ≠ as.length + i.val := fun h ↦ hc2 (Fin.ext h)
            simp [hc1, hc2, hne1, hne2]
      rw [sum_congr rfl fun c _ ↦ hterm c, sum_add_distrib]; simp
    have hrow_last : ∀ (z : Fin (2 * as.length) → ℚ),
        ∑ c : Fin (2 * as.length), matEntry mat as.length c.val * z c =
        ∑ i : Fin as.length, (as[i.val]'i.isLt : ℚ) * z ⟨i.val, by omega⟩ := fun z ↦ by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image
          (fun i : Fin as.length ↦ (⟨i.val, by omega⟩ : Fin (2 * as.length))))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (g := fun i : Fin as.length ↦
              (⟨i.val, by omega⟩ : Fin (2 * as.length)))
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [hmat ⟨as.length, Nat.lt_succ_self _⟩ ⟨i.val, by omega⟩]; simp [ssMatNat, i.isLt]
      · intro c _ hc
        have hge : ¬ c.val < as.length := fun hlt ↦
          hc (mem_image.mpr ⟨⟨c.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        rw [hmat ⟨as.length, Nat.lt_succ_self _⟩ c]; simp [ssMatNat, hge]
    constructor
    · rintro ⟨z, hAz, hcard⟩
      let x (i : Fin as.length) : ℚ := z ⟨i.val, by omega⟩
      let y (i : Fin as.length) : ℚ := z ⟨as.length + i.val, by omega⟩
      have hpair : ∀ i : Fin as.length, x i + y i = 1 := fun i ↦ by
        have hi := hAz ⟨i.val, by omega⟩
        rw [hrhs, hrow_pair] at hi; simpa [i.isLt, x, y] using hi
      have hnz : ∀ i : Fin as.length, x i ≠ 0 ∨ y i ≠ 0 := fun i ↦ by
        by_contra h; push Not at h; have := hpair i; rw [h.1, h.2] at this; norm_num at this
      have hcard_split : (univ.filter fun c : Fin (2 * as.length) ↦ z c ≠ 0).card =
          (univ.filter fun i : Fin as.length ↦ x i ≠ 0).card +
          (univ.filter fun i : Fin as.length ↦ y i ≠ 0).card := by
        let S₁ := (univ.filter fun i : Fin as.length ↦ x i ≠ 0).image
          fun i ↦ (⟨i.val, by omega⟩ : Fin (2 * as.length))
        let S₂ := (univ.filter fun i : Fin as.length ↦ y i ≠ 0).image
          fun i ↦ (⟨as.length + i.val, by omega⟩ : Fin (2 * as.length))
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
          have := congrArg Fin.val hj; simp at this; omega
        have hunion : (univ.filter fun c : Fin (2 * as.length) ↦ z c ≠ 0) = S₁ ∪ S₂ := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_union, S₁, S₂, mem_image]
          refine ⟨fun hzc ↦ ?_, fun h ↦ by rcases h with ⟨_, hi, rfl⟩ | ⟨_, hi, rfl⟩ <;> exact hi⟩
          by_cases hc : c.val < as.length
          · exact Or.inl ⟨⟨c.val, hc⟩, hzc, Fin.ext rfl⟩
          · refine Or.inr ⟨⟨c.val - as.length, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
            simpa [y, show as.length + (c.val - as.length) = c.val by omega] using hzc
        rw [hunion, card_union_of_disjoint hdisj]
        dsimp only [S₁, S₂]
        rw [card_image_of_injective _ (f := fun i : Fin as.length ↦ (⟨i.val, by omega⟩ :
              Fin (2 * as.length))) (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
          card_image_of_injective _ (f := fun i : Fin as.length ↦
              (⟨as.length + i.val, by omega⟩ : Fin (2 * as.length)))
            (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]
      have hcov : (univ : Finset (Fin as.length)) =
          (univ.filter fun i ↦ x i ≠ 0) ∪ (univ.filter fun i ↦ y i ≠ 0) := by
        ext i; simp [hnz i]
      have hdisj_xy : Disjoint (univ.filter fun i : Fin as.length ↦ x i ≠ 0)
          (univ.filter fun i : Fin as.length ↦ y i ≠ 0) := by
        have hcu := card_union_le (univ.filter fun i : Fin as.length ↦ x i ≠ 0)
          (univ.filter fun i : Fin as.length ↦ y i ≠ 0)
        rw [← hcov, card_univ, Fintype.card_fin] at hcu
        rw [← card_union_eq_card_add_card, ← hcov, card_univ, Fintype.card_fin]; omega
      let A' : Finset (Fin as.length) := univ.filter fun i ↦ x i ≠ 0
      have hx_bin : ∀ i : Fin as.length, x i = if i ∈ A' then 1 else 0 := fun i ↦ by
        by_cases hi : i ∈ A'
        · have hy0 : y i = 0 := by
            by_contra hyne
            exact Finset.disjoint_left.mp hdisj_xy hi (mem_filter.mpr ⟨mem_univ _, hyne⟩)
          have := hpair i; rw [hy0, add_zero] at this; simp [hi, this]
        · simp only [A', mem_filter, mem_univ, true_and, not_not] at hi; simp [A', hi]
      refine ⟨A', ?_⟩
      have hlast := hAz ⟨as.length, Nat.lt_succ_self _⟩
      rw [hrhs, hrow_last] at hlast; simp only [lt_irrefl, ↓reduceIte] at hlast
      have hsum : ∑ i : Fin as.length, (as[i.val]'i.isLt : ℚ) * z ⟨i.val, by omega⟩ =
          ∑ i ∈ A', (as[i.val]'i.isLt : ℚ) := by
        change ∑ i : Fin as.length, (as[i.val]'i.isLt : ℚ) * x i = _
        simp_rw [hx_bin, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rw [hsum] at hlast; exact_mod_cast hlast
    · rintro ⟨A', hA'⟩
      let z : Fin (2 * as.length) → ℚ := fun c ↦
        if hc : c.val < as.length then if (⟨c.val, hc⟩ : Fin as.length) ∈ A' then 1 else 0
        else if (⟨c.val - as.length, by omega⟩ : Fin as.length) ∈ A' then 0 else 1
      refine ⟨z, fun r ↦ ?_, ?_⟩
      · rw [hrhs]
        by_cases hr : r.val < as.length
        · rw [hrow_pair z ⟨r.val, hr⟩]
          simp only [hr, ↓reduceIte, z, show ¬ as.length + r.val < as.length by omega,
            Nat.add_sub_cancel_left]
          by_cases hm : (⟨r.val, hr⟩ : Fin as.length) ∈ A' <;> simp [hm]
        · have hreq : r.val = as.length := by omega
          rw [hreq, hrow_last]; simp only [lt_irrefl, ↓reduceIte]
          have hterm : ∀ i : Fin as.length,
              (as[i.val]'i.isLt : ℚ) * z ⟨i.val, by omega⟩ =
                if i ∈ A' then (as[i.val]'i.isLt : ℚ) else 0 := fun i ↦ by
            simp only [z, i.isLt, ↓reduceDIte]; by_cases hi : i ∈ A' <;> simp [hi]
          rw [sum_congr rfl fun i _ ↦ hterm i, sum_ite_mem, univ_inter]; exact_mod_cast hA'
      · have hbij : (univ.filter fun c : Fin (2 * as.length) ↦ z c ≠ 0) =
            univ.image (fun i : Fin as.length ↦
              if i ∈ A' then (⟨i.val, by omega⟩ : Fin (2 * as.length))
              else ⟨as.length + i.val, by omega⟩) := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hzc
            by_cases hc : c.val < as.length
            · have hi : (⟨c.val, hc⟩ : Fin as.length) ∈ A' := by
                by_contra hn; simp [z, hc, hn] at hzc
              exact ⟨⟨c.val, hc⟩, by simp [hi]⟩
            · have hi : (⟨c.val - as.length, by omega⟩ : Fin as.length) ∉ A' := fun hm ↦ by
                simp [z, hc, hm] at hzc
              exact ⟨⟨c.val - as.length, by omega⟩, by simp [hi, Fin.ext_iff]; omega⟩
          · rintro ⟨i, rfl⟩
            by_cases hi : i ∈ A'
            · simp [z, hi, i.isLt]
            · simp [z, hi, show ¬ as.length + i.val < as.length by omega]
        rw [hbij]; exact card_image_le.trans_eq (by simp)
private lemma encodeRatList_map_nat (f : ℕ → ℕ) (m : ℕ) :
    encodeRatList ((List.range m).map fun c ↦ (f c : ℚ)) =
      (List.range (2 * m)).map fun idx ↦
        if idx % 2 = 1 then 1 else intToNatCode (f (idx / 2) : ℤ) := by
  have hlen : (encodeRatList ((List.range m).map fun c ↦ (f c : ℚ))).length = 2 * m := by
    rw [length_encodeRatList, List.length_map, List.length_range]
  refine List.ext_getElem (by rw [hlen, List.length_map, List.length_range]) fun idx h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range]
  have hlt : idx / 2 < m := by rw [List.length_map, List.length_range] at h2; omega
  have hget : (encodeRatList ((List.range m).map fun c ↦ (f c : ℚ)))[idx]? =
      [intToNatCode (f (idx / 2) : ℤ), 1][idx % 2]? := by
    have hidx : idx = (idx / 2) * 2 + idx % 2 := by have := Nat.div_add_mod idx 2; linarith
    have hfm := getElem?_flatMap_const (f := fun c : ℕ ↦ [intToNatCode (f c : ℤ), 1]) (m := 2)
      (fun _ ↦ rfl) (List.range m) (idx / 2) (idx % 2) (Nat.mod_lt idx (by omega))
    have heq : encodeRatList ((List.range m).map fun c ↦ (f c : ℚ)) =
        (List.range m).flatMap fun c ↦ [intToNatCode (f c : ℤ), 1] := by
      simp [encodeRatList, List.flatMap_map]
    conv_lhs => rw [heq, hidx]
    rw [hfm, List.getElem?_range hlt]; rfl
  rw [List.getElem?_eq_getElem h1] at hget
  rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1m
  · simp only [h0, show ¬(0 = 1) by omega, ↓reduceIte, List.getElem?_cons_zero,
      Option.some.injEq] at hget ⊢; exact hget
  · simp only [h1m, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hget ⊢; exact hget
private lemma encodeRectRat_fromSubsetSum (W : ℕ) (as : List ℕ) :
    encodeRectRat (as.length + 1) (2 * as.length) (fromSubsetSum (W :: as)).mat =
      (List.range (2 * ((as.length + 1) * (2 * as.length)))).map fun idx ↦
        if idx % 2 = 1 then 1
        else intToNatCode (ssMatNat as ((idx / 2) / (2 * as.length))
          ((idx / 2) % (2 * as.length)) : ℤ) := by
  have heq : encodeRectRat (as.length + 1) (2 * as.length) (fromSubsetSum (W :: as)).mat =
      encodeRatList ((List.range ((as.length + 1) * (2 * as.length))).map fun p ↦
        (ssMatNat as (p / (2 * as.length)) (p % (2 * as.length)) : ℚ)) := by
    rw [encodeRectRat, encodeRatList, List.flatMap_map]
    refine List.flatMap_congr fun p hp ↦ ?_
    have hp' := List.mem_range.mp hp
    have h2k : 0 < 2 * as.length := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp')
    have hr : p / (2 * as.length) < as.length + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hc : p % (2 * as.length) < 2 * as.length := Nat.mod_lt _ h2k
    simp [fromSubsetSum, matEntry_map_range _ hr hc]
  rw [heq, encodeRatList_map_nat]
private lemma encodeRatMat_fromSubsetSum (W : ℕ) (as : List ℕ) :
    let rowW := 1 + 4 * as.length
    encodeRatMat (fromSubsetSum (W :: as)).mat =
      (List.range ((as.length + 1) * rowW)).map fun idx ↦
        if idx % rowW = 0 then 2 * as.length
        else if (idx % rowW - 1) % 2 = 1 then 1
        else intToNatCode (ssMatNat as (idx / rowW) ((idx % rowW - 1) / 2) : ℤ) := by
  dsimp only; set rowW := 1 + 4 * as.length
  have hflat : encodeRatMat (fromSubsetSum (W :: as)).mat =
      (List.range (as.length + 1)).flatMap fun r ↦
        (2 * as.length) :: (List.range (2 * (2 * as.length))).map fun p ↦
          if p % 2 = 1 then 1 else intToNatCode (ssMatNat as r (p / 2) : ℤ) := by
    simp only [fromSubsetSum, encodeRatMat, List.flatMap_map, List.length_map, List.length_range]
    refine List.flatMap_congr fun r _ ↦ by rw [encodeRatList_map_nat]
  have hrow_len : ∀ r : ℕ, ((2 * as.length) :: (List.range (2 * (2 * as.length))).map fun p ↦
      if p % 2 = 1 then 1 else intToNatCode (ssMatNat as r (p / 2) : ℤ)).length = rowW := by
    intro _; simp [rowW]; omega
  refine List.ext_getElem (by rw [hflat, length_flatMap_const hrow_len, List.length_range,
      List.length_map, List.length_range]) fun idx h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range]
  have hr : idx / rowW < as.length + 1 := Nat.div_lt_of_lt_mul (by
    rw [List.length_map, List.length_range] at h2; rwa [mul_comm])
  have hp : idx % rowW < rowW := Nat.mod_lt idx (by omega)
  have hget : (encodeRatMat (fromSubsetSum (W :: as)).mat)[idx]? =
      ((2 * as.length) :: (List.range (2 * (2 * as.length))).map fun p ↦
        if p % 2 = 1 then 1 else intToNatCode (ssMatNat as (idx / rowW) (p / 2) : ℤ))[idx % rowW]?
      := by
    have hidx : idx = (idx / rowW) * rowW + idx % rowW := by
      have := Nat.div_add_mod idx rowW; linarith
    conv_lhs => rw [hflat, hidx]
    rw [getElem?_flatMap_const hrow_len _ _ _ hp, List.getElem?_range hr]; rfl
  rw [List.getElem?_eq_getElem h1] at hget
  cases hpos : idx % rowW with
  | zero => simp only [hpos, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget ⊢
            exact hget
  | succ p =>
    have hp_lt : p < 2 * (2 * as.length) := by omega
    simp only [hpos, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range hp_lt, Option.map_some, Option.some.injEq] at hget ⊢
    exact hget
private lemma encodeRatList_fromSubsetSum_rhs (W : ℕ) (as : List ℕ) :
    encodeRatList (fromSubsetSum (W :: as)).rhs =
      (List.range (2 * (as.length + 1))).map fun idx ↦
        if idx % 2 = 1 then 1
        else intToNatCode ((if idx / 2 < as.length then 1 else W : ℕ) : ℤ) := by
  simpa [fromSubsetSum] using
    encodeRatList_map_nat (fun r ↦ if r < as.length then 1 else W) (as.length + 1)
private lemma computableInPolyTime_ssMatNatCode :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit)
      encodeBinaryNat (fun q : (List ℕ × ℕ) × ℕ ↦ intToNatCode (ssMatNat q.1.1 q.1.2 q.2 : ℤ)) :=
  by
  let E := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
  have has : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hc : ComputableInPolyTime E unaryUnit (fun q ↦ q.2) := psnd
  have hk := has.comp computableInPolyTime_length_binNatList
  have hval := (((has.prodMk hc).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCast_int).comp computableInPolyTime_intToNatCode
  exact (ComputableInPolyTime.ite (plt hr hk)
    (ComputableInPolyTime.ite ((peq hc hr).or (peq hc (padd hk hr)))
      (pconst (intToNatCode 1)) (pconst 0))
    (ComputableInPolyTime.ite (plt hc hk) hval (pconst 0))).of_eq fun q ↦ by
      unfold ssMatNat
      by_cases h1 : q.1.2 < q.1.1.length
      · by_cases h2 : q.2 = q.1.2 ∨ q.2 = q.1.1.length + q.1.2
        · rcases h2 with h2 | h2 <;> simp [h1, h2]
        · push Not at h2; simp [h1, h2.1, h2.2]
      · by_cases h2 : q.2 < q.1.1.length <;> simp [h1, h2]
private theorem computableInPolyTime_fromSubsetSum :
    ComputableInPolyTime encodeBinaryNatList encSparseLinearSystem fromSubsetSum := by
  let E := encodeBinaryNatList
  let EI := encodeProdList E unaryUnit
  have hnonempty : ComputableInPolyTime E encodeBool (fun xs : List ℕ ↦ decide (0 < xs.length)) :=
    plt (pconst 0) computableInPolyTime_length_binNatList
  have hW : ComputableInPolyTime E encodeBinaryNat (fun xs : List ℕ ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have has : ComputableInPolyTime E encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hk : ComputableInPolyTime E unaryUnit (fun xs : List ℕ ↦ xs.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  have hm := padd hk (pconst 1)
  have hn := pmul (pconst 2) hk
  have hasI : ComputableInPolyTime EI encodeBinaryNatList (fun q ↦ q.1.tail) := pfst.comp has
  have hkI : ComputableInPolyTime EI unaryUnit (fun q ↦ q.1.tail.length) := pfst.comp hk
  have hnI : ComputableInPolyTime EI unaryUnit (fun q ↦ 2 * q.1.tail.length) := pfst.comp hn
  have hidxI : ComputableInPolyTime EI unaryUnit Prod.snd := psnd
  have hrectEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q : List ℕ × ℕ ↦
        if q.2 % 2 = 1 then 1
        else intToNatCode (ssMatNat q.1.tail ((q.2 / 2) / (2 * q.1.tail.length))
          ((q.2 / 2) % (2 * q.1.tail.length)) : ℤ)) :=
    (ComputableInPolyTime.ite (peq (pmod hidxI (pconst 2)) (pconst 1)) (pconst 1)
      (((hasI.prodMk (pdiv (pdiv hidxI (pconst 2)) hnI)).prodMk
        (pmod (pdiv hidxI (pconst 2)) hnI)).comp computableInPolyTime_ssMatNatCode)).of_eq
      fun q ↦ by by_cases h : q.2 % 2 = 1 <;> simp [h]
  have hrectBuild := computableInPolyTime_build_binNatList (pmul (pconst 2) (pmul hm hn)) hrectEntry
  have hrowW := padd (pconst 1) (pmul (pconst 4) hk)
  have hrowWI : ComputableInPolyTime EI unaryUnit (fun q ↦ 1 + 4 * q.1.tail.length) :=
    pfst.comp hrowW
  have hposI := pmod hidxI hrowWI
  have hp1I := psub hposI (pconst 1)
  have hmatEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q : List ℕ × ℕ ↦
        if q.2 % (1 + 4 * q.1.tail.length) = 0 then 2 * q.1.tail.length
        else if (q.2 % (1 + 4 * q.1.tail.length) - 1) % 2 = 1 then 1
        else intToNatCode (ssMatNat q.1.tail (q.2 / (1 + 4 * q.1.tail.length))
          ((q.2 % (1 + 4 * q.1.tail.length) - 1) / 2) : ℤ)) :=
    (ComputableInPolyTime.ite (peq hposI (pconst 0))
      (hnI.comp computableInPolyTime_unary_to_binary)
      (ComputableInPolyTime.ite (peq (pmod hp1I (pconst 2)) (pconst 1)) (pconst 1)
        (((hasI.prodMk (pdiv hidxI hrowWI)).prodMk (pdiv hp1I (pconst 2))).comp
          computableInPolyTime_ssMatNatCode))).of_eq fun q ↦ by
      by_cases h1 : q.2 % (1 + 4 * q.1.tail.length) = 0
      · simp only [h1, decide_true, ↓reduceIte, Function.comp_apply, id_eq]
      · by_cases h2 : (q.2 % (1 + 4 * q.1.tail.length) - 1) % 2 = 1 <;>
          simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            Function.comp_apply]
  have hmatBuild := computableInPolyTime_build_binNatList (pmul hm hrowW) hmatEntry
  have hWI : ComputableInPolyTime EI encodeBinaryNat (fun q ↦ q.1.headD 0) := pfst.comp hW
  have hWcodeI := (hWI.comp computableInPolyTime_natCast_int).comp
    computableInPolyTime_intToNatCode
  have hrhsEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q : List ℕ × ℕ ↦
        if q.2 % 2 = 1 then 1
        else intToNatCode ((if q.2 / 2 < q.1.tail.length then 1 else q.1.headD 0 : ℕ) : ℤ)) :=
    (ComputableInPolyTime.ite (peq (pmod hidxI (pconst 2)) (pconst 1)) (pconst 1)
      (ComputableInPolyTime.ite (plt (pdiv hidxI (pconst 2)) hkI)
        (pconst (intToNatCode 1)) hWcodeI)).of_eq fun q ↦ by
      by_cases h1 : q.2 % 2 = 1
      · simp only [h1, decide_true, ↓reduceIte]
      · by_cases h2 : q.2 / 2 < q.1.tail.length <;>
          simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            Function.comp_apply, Nat.cast_one]
  have hrhsBuild := computableInPolyTime_build_binNatList (pmul (pconst 2) hm) hrhsEntry
  have hconsRaw := hm.prodMk (hn.prodMk (hrectBuild.prodMk
    (hmatBuild.prodMk (hrhsBuild.prodMk (hk.comp computableInPolyTime_unary_to_binary)))))
  have hrawAll : ComputableInPolyTime E encSparseProd (fun xs ↦ toSparseRaw (fromSubsetSum xs)) :=
    (ComputableInPolyTime.ite hnonempty hconsRaw (pconst (toSparseRaw noInstance))).of_eq fun xs ↦
      by
      cases xs with
      | nil => simp [fromSubsetSum]
      | cons W as =>
        simp only [List.length_cons, Nat.zero_lt_succ, decide_true, ↓reduceIte, toSparseRaw,
          List.tail_cons, List.headD_cons]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (encodeRectRat_fromSubsetSum W as).symm
          (Prod.ext (encodeRatMat_fromSubsetSum W as).symm
            (Prod.ext (encodeRatList_fromSubsetSum_rhs W as).symm rfl))))
  exact computableInPolyTime_of_encode_eq (hrawAll.comp hasCslib_sparseRaw.to_cslib) fun _ ↦ rfl

end SparseLinearSystem

/-- `Computability.subsetSumLanguage` reduces to `SparseLinearSystem` in polynomial time. -/
theorem polyTimeManyOneReducible_subsetSum_SparseLinearSystem :
    PolyTimeManyOneReducible encodeBinaryNatList encSparseLinearSystem
      subsetSumLanguage SparseLinearSystem := polyTimeManyOneReducible_iff.mpr
    ⟨SparseLinearSystem.fromSubsetSum,
      SparseLinearSystem.computableInPolyTime_fromSubsetSum,
      fun xs ↦ (_root_.PaperLib.Computability.Complexity.SparseLinearSystem.fromSubsetSum_mem_iff
        xs).symm⟩

/-- **Sparse Linear System is `NP`-hard.** -/
theorem SparseLinearSystem_npHard : IsNPHard encSparseLinearSystem SparseLinearSystem :=
  IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_posSubsetSum).trans
        polyTimeManyOneReducible_posSubsetSum_subsetSum).trans
      polyTimeManyOneReducible_subsetSum_SparseLinearSystem)

/-- **Sparse Linear System is `NP`-complete.** -/
theorem SparseLinearSystem_npComplete : IsNPComplete encSparseLinearSystem SparseLinearSystem :=
  isNPComplete_iff.mpr ⟨SparseLinearSystem.mem_NP, SparseLinearSystem_npHard⟩

-- Non-vacuity witness: `0 × 0` is accepted and `0 * z = 1` is rejected.
private example :
    SparseLinearSystem.yesInstance ∈ SparseLinearSystem ∧
      SparseLinearSystem.noInstance ∉ SparseLinearSystem :=
  ⟨SparseLinearSystem.yesInstance_mem, SparseLinearSystem.noInstance_notMem⟩

end PaperLib.Computability.Complexity
