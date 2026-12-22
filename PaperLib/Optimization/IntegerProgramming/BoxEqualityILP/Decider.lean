module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.DelimitedList
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.DeterminantEval
import PaperLib.Optimization.IntegerProgramming.KernelProximity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Unconditional FPT Decider for Bounded-Coefficient Box-Constrained Equality ILPs

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that feasibility of box-constrained equality integer linear programs
`Optimization.BoxEqualityILP` (`A x = b`, `lb ≤ x ≤ ub`, `x ∈ ℤ^d`) is fixed-parameter tractable
parameterized by `boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`:

1. **Stage 1 (`stage1`, `computableInFPTTime_stage1`)**: extracts `(k, d)` in unary from
   `P.toIntList`, computes `M = P.maxAbsEntry` via a polynomial-time binary maximum scan, converts
   `M` to unary, and expands the FPT search bounds `(k + 1) ^ k`, `(d + 1) ^ k`, `2 ^ d`,
   `B = d * (k + 1) ^ k * (M + 1) ^ k`, and `(2 * B + 1) ^ d`.
2. **Stage 2 (`stage2Decider`, `computableInPolyTime_stage2Decider`)**: enumerates all rank-`r`
   row/column basic selections (`r ≤ min k d`) and boundary assignments `ε ∈ {0, 1}^d`, evaluates
   `boxVertexDenom` and `boxVertexVec` in polynomial time via
   `Optimization.computableInPolyTime_matrixDet`, and searches the proximity box `[-B, B]^d` around
   `Int.tdiv v D.natAbs` for an exact integer solution.
3. **Soundness, completeness, and complexity corollaries**: invokes
   `Optimization.exists_boxEquality_rational_vertex` and
   `Optimization.exists_boxEquality_int_near_rational` to prove
   `boxEqualityILPFeasibleLanguage_inFPT`, `inFPT_of_fptReducible_boxEqualityILP`,
   `inFPT_of_polyTimeMap_boxEqualityILP`, `boxEqualityILPFixed_inP`, and the non-vacuity witness
   `exists_boxEqualityILP_decider_witness`.

## Main declarations

- `Optimization.boxEqualityILPFeasibleLanguage_inFPT`
- `Optimization.inFPT_of_fptReducible_boxEqualityILP`
- `Optimization.inFPT_of_polyTimeMap_boxEqualityILP`
- `Optimization.boxEqualityILPFixed_inP`
- `Optimization.exists_boxEqualityILP_decider_witness`

## Formalization notes

None.
-/

public section

namespace Optimization

open Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open scoped Matrix

section PolyHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma pminU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ min (f a) (g a)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun a ↦ by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h]; omega

private lemma pneU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun a ↦ decide (f a ≠ g a)) :=
  (peq hf hg).not.of_eq fun a ↦ by by_cases h : f a = g a <;> simp [h]

private lemma ptupleDigit {fb fc fp : α → ℕ}
    (hb : ComputableInPolyTime ea unaryUnit fb) (hc : ComputableInPolyTime ea unaryUnit fc)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ tupleDigit (fb a) (fc a) (fp a)) :=
  ((hb.prodMk hc).prodMk hp).comp computableInPolyTime_tupleDigit

private lemma pintEq {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun a ↦ decide (f a = g a)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_eq

private lemma pintLe {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun a ↦ decide (f a ≤ g a)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_le

private lemma pintAdd {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ f a + g a) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_add

private lemma pintSub {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ f a - g a) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_sub

private lemma pintMul {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ f a * g a) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_mul

private lemma pintOfUnary {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ (f a : ℤ)) :=
  (hf.comp computableInPolyTime_unary_to_bin).comp computableInPolyTime_int_ofNat

private lemma tdiv_nat_eq (z : ℤ) (d : ℕ) :
    (if decide (z < 0) then -(Int.ofNat (z.natAbs / d)) else Int.ofNat (z.natAbs / d)) =
      Int.tdiv z (d : ℤ) := by
  cases z with
  | ofNat n => simp [Int.tdiv]
  | negSucc n =>
    simp [Int.tdiv, Int.negSucc_lt_zero, Int.natAbs_negSucc]

private lemma pintTdivNat {fz : α → ℤ} {fd : α → ℕ}
    (hz : ComputableInPolyTime ea encodeBinaryInt fz)
    (hd : ComputableInPolyTime ea encodeBinaryNat fd) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ Int.tdiv (fz a) (fd a : ℤ)) := by
  have hq : ComputableInPolyTime ea encodeBinaryInt (fun a ↦ Int.ofNat ((fz a).natAbs / fd a)) :=
    (((hz.comp computableInPolyTime_int_natAbs).prodMk hd).comp
      computableInPolyTime_div_nat_binary).comp computableInPolyTime_int_ofNat
  exact (ComputableInPolyTime.ite (hz.comp computableInPolyTime_int_isNeg)
    (hq.comp computableInPolyTime_binaryInt_neg) hq).of_eq fun a ↦ tdiv_nat_eq (fz a) (fd a)

private lemma pintSumRange {f : α × ℕ → ℤ} {r : α → ℕ}
    (hr : ComputableInPolyTime ea unaryUnit r)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryInt f) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ ∑ i ∈ Finset.range (r a), f (a, i)) := by
  have hlist : ComputableInPolyTime ea encodeBinaryIntList
      (fun a ↦ (List.range (r a)).map (fun i ↦ f (a, i))) := by
    have hraw := computableInPolyTime_framedBoolLists_build hr
      (hf.comp (computableInPolyTime_encode_raw encodeBinaryInt))
    exact computableInPolyTime_of_encode_eq hraw fun a ↦ by
      simp [encodeBinaryIntList_def, List.map_map, Function.comp_def]
  refine (hlist.comp computableInPolyTime_binaryIntList_sum).of_eq fun a ↦ ?_
  dsimp only [Function.comp_apply]
  induction r a with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma find?_range_getD_eq_count (r : ℕ) (P : ℕ → Bool) :
    ((List.range r).find? P).getD 0 =
      if (List.range r).any P then
        ((List.range r).filter fun q ↦ !((List.range (q + 1)).any P)).length
      else 0 := by
  cases hf : (List.range r).find? P with
  | none =>
    have hnone : (List.range r).any P = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨q, hqm, hPq⟩ := List.any_eq_true.mp h
      exact absurd hPq (by simp [List.find?_eq_none.mp hf q hqm])
    simp [hnone]
  | some q₀ =>
    have hq₀_lt : q₀ < r := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hPq₀ : P q₀ = true := List.find?_some hf
    have hany : (List.range r).any P = true :=
      List.any_eq_true.mpr ⟨q₀, List.mem_range.mpr hq₀_lt, hPq₀⟩
    have hmin : ∀ j < q₀, P j = false := by
      obtain ⟨_, k, hk, hget, hbef⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [List.getElem_range] at hget
      subst hget
      intro j hj
      have hnb := hbef j hj
      simp only [List.getElem_range] at hnb
      cases hPj : P j <;> simp_all
    rw [hany, ite_eq_left rfl, Option.getD_some]
    have hflt : ((List.range r).filter fun q ↦ !((List.range (q + 1)).any P)) =
        (List.range r).filter fun q ↦ decide (q < q₀) := by
      refine List.filter_congr fun q _ ↦ ?_
      by_cases hq : q < q₀
      · have ha : (List.range (q + 1)).any P = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨t, ht, hPt⟩ := List.any_eq_true.mp h
          have := hmin t (by have := List.mem_range.mp ht; omega)
          exact Bool.noConfusion (this.symm.trans hPt)
        simp [ha, hq]
      · have ha : (List.range (q + 1)).any P = true :=
          List.any_eq_true.mpr ⟨q₀, List.mem_range.mpr (by omega), hPq₀⟩
        simp [ha, hq]
    rw [hflt, length_filter_range_lt r q₀ (by omega)]

private lemma pfindRange [Finite αΓ] {r : α → ℕ} {P : α × ℕ → Bool}
    (hr : ComputableInPolyTime ea unaryUnit r)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun a ↦ ((List.range (r a)).find? (fun q ↦ P (a, q))).getD 0) := by
  have hpref : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ !((List.range (p.snd + 1)).any fun t ↦ P (p.fst, t))) :=
    ((padd psnd (pconst 1)).exists_lt (((pfst.comp pfst).prodMk psnd).comp hP)).not
  exact (ComputableInPolyTime.ite (hr.exists_lt hP) (hr.count_lt hpref) (pconst 0)).of_eq fun a ↦
    (find?_range_getD_eq_count (r a) (fun q ↦ P (a, q))).symm

end PolyHelpers

/-! ### Section 1: Stage-1 FPT Parameter Extraction and Bound Expansion -/

private abbrev Stage1a := List ℤ × (ℕ × ℕ)

private abbrev BoundsTuple := (ℕ × ℕ) × (ℕ × ℕ × ℕ)

private abbrev BoxMid := Stage1a × BoundsTuple

private def encStage1a : Stage1a → List (Bool ⊕ (Unit ⊕ Unit)) :=
  encodeProdList encodeBinaryIntList (encodeProdList unaryUnit unaryUnit)

private def encBounds : BoundsTuple → List ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))

private def encBoxMid :
    BoxMid → List ((Bool ⊕ (Unit ⊕ Unit)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit)))) :=
  encodeProdList encStage1a encBounds

private def stage1a (P : BoxEqualityILP) : Stage1a :=
  (P.toIntList, (P.numEqs, P.numVars))

private def elemAbsAt (q : Stage1a × ℕ) : ℕ :=
  (q.fst.fst.getD (2 + (q.snd / q.fst.snd.snd) * (1 + q.fst.snd.snd) + 1 +
    (q.snd % q.fst.snd.snd)) 0).natAbs

private def maxEntryPrefix (w : Stage1a) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range m) fun idx ↦ elemAbsAt (w, idx)

private lemma maxEntryPrefix_stage1a (P : BoxEqualityILP) :
    maxEntryPrefix (stage1a P) (P.numEqs * P.numVars) = P.maxAbsEntry := by
  refine le_antisymm ?_ ?_
  · rw [maxEntryPrefix, Finset.sup_le_iff]
    intro idx hidx
    rw [Finset.mem_range] at hidx
    have hd_pos : 0 < P.numVars := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
    have hi : idx / P.numVars < P.numEqs := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % P.numVars < P.numVars := Nat.mod_lt _ hd_pos
    dsimp only [elemAbsAt, stage1a]
    rw [P.getD_toIntList_A ⟨idx / P.numVars, hi⟩ ⟨idx % P.numVars, hj⟩]
    exact P.natAbs_le_maxAbsEntry _ _
  · rw [P.maxAbsEntry_le_iff]
    intro i j
    have hidx : i.val * P.numVars + j.val < P.numEqs * P.numVars := by
      have hi1 : i.val + 1 ≤ P.numEqs := i.isLt
      nlinarith [j.isLt]
    have hdiv : (i.val * P.numVars + j.val) / P.numVars = i.val := by
      rw [Nat.mul_comm i.val P.numVars, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * P.numVars + j.val) % P.numVars = j.val := by
      rw [Nat.mul_comm i.val P.numVars, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have helem : elemAbsAt (stage1a P, i.val * P.numVars + j.val) = (P.A i j).natAbs := by
      dsimp only [elemAbsAt, stage1a]; rw [hdiv, hmod, P.getD_toIntList_A i j]
    rw [← helem]
    exact Finset.le_sup (f := fun idx ↦ elemAbsAt (stage1a P, idx)) (Finset.mem_range.mpr hidx)

private lemma computableInPolyTime_maxEntryPrefix :
    ComputableInPolyTime encStage1a encodeBinaryNat
      (fun w ↦ maxEntryPrefix w (w.snd.fst * w.snd.snd)) := by
  let e1 := encodeProdList encStage1a unaryUnit
  have hzs : ComputableInPolyTime e1 encodeBinaryIntList (fun q : Stage1a × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hd : ComputableInPolyTime e1 unaryUnit (fun q : Stage1a × ℕ ↦ q.1.2.2) :=
    pfst.comp (psnd.comp psnd)
  have hidx : ComputableInPolyTime e1 unaryUnit
      (fun q : Stage1a × ℕ ↦ 2 + (q.2 / q.1.2.2) * (1 + q.1.2.2) + 1 + q.2 % q.1.2.2) :=
    padd (padd (padd (pconst 2) (pmul (pdiv psnd hd) (padd (pconst 1) hd))) (pconst 1))
      (pmod psnd hd)
  have helem : ComputableInPolyTime e1 encodeBinaryNat elemAbsAt :=
    ((hzs.prodMk hidx).comp computableInPolyTime_binaryIntList_getD).comp
      computableInPolyTime_int_natAbs
  exact computableInPolyTime_max_range_bin
    (pmul (psnd.comp pfst) (psnd.comp psnd)) helem

private def stage1 (P : BoxEqualityILP) : BoxMid :=
  let k := P.numEqs
  let d := P.numVars
  let M := P.maxAbsEntry
  let powK := (k + 1) ^ k
  let B := d * powK * (M + 1) ^ k
  (stage1a P, ((powK, (d + 1) ^ k), (2 ^ d, B, (2 * B + 1) ^ d)))

private lemma computableInFPTTime_stage1 :
    ComputableInFPTTime encodeBoxEqualityILP encBoxMid boxEqualityILPParam stage1 := by
  let u1 : ℕ → ℕ := fun z ↦ (Nat.unpair z).fst
  let u2 : ℕ → ℕ := fun z ↦ (Nat.unpair (Nat.unpair z).snd).fst
  let u3 : ℕ → ℕ := fun z ↦ (Nat.unpair (Nat.unpair z).snd).snd
  have hu1 : Computable u1 := Computable.fst.comp Primrec.unpair.to_comp
  have hu2 : Computable u2 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp))
  have hu3 : Computable u3 :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp))
  have cPair : ∀ {f g : ℕ → ℕ}, Computable f → Computable g →
      Computable (fun z ↦ Nat.pair (f z) (g z)) := fun hf hg ↦
    (Primrec.encode : Primrec (fun p : ℕ × ℕ ↦ Nat.pair p.fst p.snd)).to_comp.comp
      (Computable.pair hf hg)
  have hzs : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryIntList
      BoxEqualityILP.toIntList :=
    computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryIntList)
      BoxEqualityILP.toIntList encodeBoxEqualityILP_def (fun _ ↦ rfl)
  have hkBin : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryNat BoxEqualityILP.numEqs :=
    (((hzs.prodMk (pconst 0)).comp computableInPolyTime_binaryIntList_getD).comp
      computableInPolyTime_int_natAbs).of_eq fun P ↦ by
        dsimp only [Function.comp_apply]
        rw [BoxEqualityILP.getD_toIntList_zero, Int.natAbs_natCast]
  have hdBin : ComputableInPolyTime encodeBoxEqualityILP encodeBinaryNat BoxEqualityILP.numVars :=
    (((hzs.prodMk (pconst 1)).comp computableInPolyTime_binaryIntList_getD).comp
      computableInPolyTime_int_natAbs).of_eq fun P ↦ by
        dsimp only [Function.comp_apply]; rw [BoxEqualityILP.getD_toIntList_one, Int.natAbs_natCast]
  have hkUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.numEqs :=
    hkBin.computableInFPTTime.comp computableInFPTTime_unary_of_binaryNat
      ⟨u1, hu1, fun P ↦ by simp [u1, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have hdUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.numVars :=
    hdBin.computableInFPTTime.comp computableInFPTTime_unary_of_binaryNat
      ⟨u2, hu2, fun P ↦ by simp [u2, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have hStage1a : ComputableInFPTTime encodeBoxEqualityILP encStage1a boxEqualityILPParam stage1a :=
    hzs.computableInFPTTime.prodMk (hkUn.prodMk hdUn)
  have hMUn : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      BoxEqualityILP.maxAbsEntry :=
    ((hStage1a.comp_polyTime computableInPolyTime_maxEntryPrefix).of_eq
      maxEntryPrefix_stage1a).comp computableInFPTTime_unary_of_binaryNat
      ⟨u3, hu3, fun P ↦ by simp [u3, boxEqualityILPParam_apply, Nat.unpair_pair]⟩
  have fptPow : ∀ {fe fb : BoxEqualityILP → ℕ} (φe φb : ℕ → ℕ),
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam fe →
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam fb →
      Computable φe → Computable φb →
      (∀ P, fe P = φe (boxEqualityILPParam P)) → (∀ P, fb P = φb (boxEqualityILPParam P)) →
      ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
        (fun P ↦ (fb P + 1) ^ fe P) := fun φe φb hfe hfb hφe hφb hbe hbb ↦
    (hfe.prodMk hfb).comp computableInFPTTime_pow_unary
      ⟨fun z ↦ Nat.pair (φe z) (φb z), cPair hφe hφb, fun P ↦ by rw [hbe P, hbb P]⟩
  have hku : ∀ P, P.numEqs = u1 (boxEqualityILPParam P) := fun P ↦ by
    simp [u1, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hdu : ∀ P, P.numVars = u2 (boxEqualityILPParam P) := fun P ↦ by
    simp [u2, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hMu : ∀ P, P.maxAbsEntry = u3 (boxEqualityILPParam P) := fun P ↦ by
    simp [u3, boxEqualityILPParam_apply, Nat.unpair_pair]
  have hpowK := fptPow u1 u1 hkUn hkUn hu1 hu1 hku hku
  have hpowD := fptPow u1 u2 hkUn hdUn hu1 hu2 hku hdu
  have hpowMK := fptPow u1 u3 hkUn hMUn hu1 hu3 hku hMu
  have hpow2D : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      (fun P ↦ 2 ^ P.numVars) :=
    fptPow u2 (fun _ ↦ 1) hdUn (computableInPolyTime_const _ unaryUnit 1).computableInFPTTime hu2
      (Computable.const 1) hdu (fun _ ↦ rfl)
  have hB : ComputableInFPTTime encodeBoxEqualityILP unaryUnit boxEqualityILPParam
      (fun P ↦ P.numVars * (P.numEqs + 1) ^ P.numEqs * (P.maxAbsEntry + 1) ^ P.numEqs) :=
    ((hdUn.prodMk hpowK).comp_polyTime computableInPolyTime_mul_unary |>.prodMk
      hpowMK).comp_polyTime computableInPolyTime_mul_unary
  have h2B := ((computableInPolyTime_const _ _ 2).computableInFPTTime.prodMk hB).comp_polyTime
    computableInPolyTime_mul_unary
  have hpow1 : Computable (fun z ↦ (u1 z + 1) ^ u1 z) :=
    computable_natPow.comp (Computable.pair (Primrec.nat_add.to_comp.comp hu1 (.const 1)) hu1)
  have hpow2 : Computable (fun z ↦ (u3 z + 1) ^ u1 z) :=
    computable_natPow.comp (Computable.pair (Primrec.nat_add.to_comp.comp hu3 (.const 1)) hu1)
  have hφ2B : Computable (fun z ↦ 2 * (u2 z * (u1 z + 1) ^ u1 z * (u3 z + 1) ^ u1 z)) :=
    Primrec.nat_mul.to_comp.comp (.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hu2 hpow1) hpow2)
  have hnumBox := fptPow u2 _ hdUn h2B hu2 hφ2B hdu fun P ↦ by
    simp [u1, u2, u3, boxEqualityILPParam_apply, Nat.unpair_pair]
  exact hStage1a.prodMk ((hpowK.prodMk hpowD).prodMk (hpow2D.prodMk (hB.prodMk hnumBox)))

/-! ### Section 2: Stage-2 Clamped Power Validation and Polynomial-Time Decider -/

private def isValidPowK (k powK : ℕ) : Bool :=
  decide (((fun n ↦ min (n * (k + 1)) (powK + 1))^[k] 1) = powK)

private lemma iter_clampedPowK_eq (k powK m : ℕ) :
    ((fun n ↦ min (n * (k + 1)) (powK + 1))^[m] 1) = min ((k + 1) ^ m) (powK + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rcases le_total ((k + 1) ^ m) (powK + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)),
        min_eq_right (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))]

private lemma isValidPowK_iff (k powK : ℕ) : isValidPowK k powK = true ↔ (k + 1) ^ k = powK := by
  rw [isValidPowK, iter_clampedPowK_eq, decide_eq_true_eq]
  omega

private lemma poly_isValidPowK :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ isValidPowK p.fst p.snd) := by
  let e0 := encodeProdList unaryUnit unaryUnit
  let eS := encodeProdList (encodeProdList e0 unaryUnit) (id : List Bool → List Bool)
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate (min (q.2.length * (q.1.1.1 + 1)) (q.1.1.2 + 1)) true
  have hstep : ComputableInPolyTime eS (id : List Bool → List Bool) step :=
    ((pminU (pmul (plen psnd) (padd ((pfst.comp pfst).comp pfst) (pconst 1)))
      (padd ((pfst.comp pfst).comp psnd) (pconst 1))).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hinv : ∀ (p : ℕ × ℕ) (m : ℕ),
      (iterUnary step (fun _ ↦ [true]) p m).length =
        (fun n ↦ min (n * (p.1 + 1)) (p.2 + 1))^[m] 1 := fun p m ↦ by
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih =>
      rw [iterUnary_succ, Function.iterate_succ_apply']
      simp [step, ih]
  have hiter : ComputableInPolyTime e0 (id : List Bool → List Bool)
      (fun p ↦ iterUnary step (fun _ ↦ [true]) p p.1) :=
    pfst.iterate_unary (pconst [true]) hstep (Polynomial.X + Polynomial.C 1) fun p j _ ↦ by
      rw [hinv p j, iter_clampedPowK_eq]
      have h1 : min ((p.1 + 1) ^ j) (p.2 + 1) ≤ p.2 + 1 := min_le_right _ _
      simp only [length_encodeProdList, length_unaryUnit, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact (peq (plen hiter) psnd).of_eq fun p ↦ by
    dsimp only [isValidPowK]
    rw [hinv p p.1]

private def effK (w : BoxMid) : ℕ :=
  if isValidPowK w.fst.snd.fst w.snd.fst.fst then w.fst.snd.fst else 0

private def effPowK (w : BoxMid) : ℕ :=
  if isValidPowK w.fst.snd.fst w.snd.fst.fst then w.snd.fst.fst else 1

private lemma effPowK_eq (w : BoxMid) : effPowK w = (effK w + 1) ^ effK w := by
  by_cases h : isValidPowK w.fst.snd.fst w.snd.fst.fst = true
  · simp [effK, effPowK, h, (isValidPowK_iff _ _).mp h]
  · simp [effK, effPowK, Bool.eq_false_iff.mpr h]

private lemma effK_stage1 (P : BoxEqualityILP) : effK (stage1 P) = P.numEqs := by
  dsimp only [effK, stage1, stage1a]; rw [(isValidPowK_iff _ _).mpr rfl]; rfl

private lemma effPowK_stage1 (P : BoxEqualityILP) :
    effPowK (stage1 P) = (P.numEqs + 1) ^ P.numEqs := by
  rw [effPowK_eq, effK_stage1]

private abbrev Cand := ((BoxMid × ℕ) × (ℕ × ℕ)) × ℕ

private def encCand :=
  encodeProdList (encodeProdList (encodeProdList encBoxMid unaryUnit)
    (encodeProdList unaryUnit unaryUnit)) unaryUnit

private def candW (c : Cand) : BoxMid := c.fst.fst.fst

private def candK (c : Cand) : ℕ := effK (candW c)

private def candD (c : Cand) : ℕ := (candW c).fst.snd.snd

private def candR (c : Cand) : ℕ := min c.fst.fst.snd (min (candK c) (candD c))

private def candB (c : Cand) : ℕ := (candW c).snd.snd.snd.fst

private def candZs (c : Cand) : List ℤ := (candW c).fst.fst

private def candRow (c : Cand) (p : ℕ) : ℕ := tupleDigit (candK c + 1) c.fst.snd.fst p

private def candCol (c : Cand) (q : ℕ) : ℕ := tupleDigit (candD c + 1) c.fst.snd.snd q

private def candEps (c : Cand) (j : ℕ) : Bool := decide (tupleDigit 2 c.snd j = 1)

private def candA (c : Cand) (i j : ℕ) : ℤ := (candZs c).getD (2 + i * (1 + candD c) + 1 + j) 0

private def candBVec (c : Cand) (i : ℕ) : ℤ := (candZs c).getD (2 + i * (1 + candD c)) 0

private def candLb (c : Cand) (j : ℕ) : ℤ := (candZs c).getD (2 + candK c * (1 + candD c) + j) 0

private def candUb (c : Cand) (j : ℕ) : ℤ :=
  (candZs c).getD (2 + candK c * (1 + candD c) + candD c + j) 0

private def candBdry (c : Cand) (j : ℕ) : ℤ := if candEps c j then candUb c j else candLb c j

private def candIsHitCol (c : Cand) (j : ℕ) : Bool :=
  (List.range (candR c)).any fun q ↦ decide (candCol c q = j)

private def candHitIdx (c : Cand) (j : ℕ) : ℕ :=
  ((List.range (candR c)).find? fun q ↦ decide (candCol c q = j)).getD 0

private def candSubMat (c : Cand) : Matrix (Fin (candR c)) (Fin (candR c)) ℤ :=
  Matrix.of fun p q ↦ candA c (candRow c p.val) (candCol c q.val)

private def candRhs (c : Cand) (p : ℕ) : ℤ :=
  candBVec c (candRow c p) -
    ∑ j ∈ Finset.range (candD c),
      if candIsHitCol c j then 0 else candA c (candRow c p) j * candBdry c j

private def candSubMatUpd (c : Cand) (q0 : ℕ) : Matrix (Fin (candR c)) (Fin (candR c)) ℤ :=
  Matrix.of fun p q ↦
    if q.val = q0 then candRhs c p.val else candA c (candRow c p.val) (candCol c q.val)

private def candDenom (c : Cand) : ℤ := (candSubMat c).det

private def candUpdDet (c : Cand) (q0 : ℕ) : ℤ := (candSubMatUpd c q0).det

private def candVCoord (c : Cand) (j : ℕ) : ℤ :=
  let D := candDenom c
  let vRaw := if candIsHitCol c j then candUpdDet c (candHitIdx c j) else D * candBdry c j
  if D < 0 then -vRaw else vRaw

private def candZCoord (c : Cand) (boxIdx j : ℕ) : ℤ :=
  Int.tdiv (candVCoord c j) (candDenom c).natAbs +
    ((tupleDigit (2 * candB c + 1) boxIdx j : ℤ) - (candB c : ℤ))

private def candCheckValidBasis (c : Cand) : Bool :=
  (List.range (candR c)).all (fun p ↦ decide (candRow c p < candK c)) &&
    (List.range (candR c)).all (fun q ↦ decide (candCol c q < candD c)) &&
    (List.range (candR c)).all (fun q₁ ↦ (List.range (candR c)).all (fun q₂ ↦
      decide (q₁ = q₂) || decide (candCol c q₁ ≠ candCol c q₂))) &&
    !decide (candDenom c = 0)

private def candCheckIntSol (c : Cand) (boxIdx : ℕ) : Bool :=
  (List.range (candK c)).all (fun i ↦
    decide (∑ j ∈ Finset.range (candD c), candA c i j * candZCoord c boxIdx j = candBVec c i)) &&
    (List.range (candD c)).all (fun j ↦
      decide (candLb c j ≤ candZCoord c boxIdx j) &&
        decide (candZCoord c boxIdx j ≤ candUb c j))

private def mkCand (w : BoxMid) (r rows cols eps : ℕ) : Cand := (((w, r), (rows, cols)), eps)

private def stage2Decider (w : BoxMid) : Bool :=
  (List.range (min (effK w) w.fst.snd.snd + 1)).any fun r ↦
    (List.range (effPowK w)).any fun rowsCode ↦
      (List.range w.snd.fst.snd).any fun colsCode ↦
        (List.range w.snd.snd.fst).any fun epsCode ↦
          let c : Cand := mkCand w r rowsCode colsCode epsCode
          candCheckValidBasis c &&
            (List.range w.snd.snd.snd.snd).any fun boxIdx ↦ candCheckIntSol c boxIdx

section Stage2Poly

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma poly_effK_base : ComputableInPolyTime encBoxMid unaryUnit effK :=
  ComputableInPolyTime.ite
    (((pfst.comp (psnd.comp pfst)).prodMk (psnd.comp (pfst.comp pfst))).comp poly_isValidPowK)
    (pfst.comp (psnd.comp pfst)) (pconst 0)

private lemma poly_effPowK_base : ComputableInPolyTime encBoxMid unaryUnit effPowK :=
  ComputableInPolyTime.ite
    (((pfst.comp (psnd.comp pfst)).prodMk (psnd.comp (pfst.comp pfst))).comp poly_isValidPowK)
    (psnd.comp (pfst.comp pfst)) (pconst 1)

private lemma poly_effK {f : α → BoxMid} (hf : ComputableInPolyTime ea encBoxMid f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ effK (f a)) := hf.comp poly_effK_base

private lemma poly_effPowK {f : α → BoxMid} (hf : ComputableInPolyTime ea encBoxMid f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ effPowK (f a)) := hf.comp poly_effPowK_base

private lemma poly_mkCand {fw : α → BoxMid} {fr frows fcols feps : α → ℕ}
    (hw : ComputableInPolyTime ea encBoxMid fw) (hr : ComputableInPolyTime ea unaryUnit fr)
    (hrows : ComputableInPolyTime ea unaryUnit frows)
    (hcols : ComputableInPolyTime ea unaryUnit fcols)
    (heps : ComputableInPolyTime ea unaryUnit feps) :
    ComputableInPolyTime ea encCand (fun a ↦ mkCand (fw a) (fr a) (frows a) (fcols a) (feps a)) :=
  ((hw.prodMk hr).prodMk (hrows.prodMk hcols)).prodMk heps

private lemma poly_candW {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea encBoxMid (fun a ↦ candW (f a)) :=
  hf.comp ((pfst.comp pfst).comp pfst)

private lemma poly_candK {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candK (f a)) := poly_effK (poly_candW hf)

private lemma poly_candD {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candD (f a)) :=
  (poly_candW hf).comp (pfst.comp (psnd.comp psnd))

private lemma poly_candR {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candR (f a)) :=
  pminU (hf.comp ((pfst.comp pfst).comp psnd)) (pminU (poly_candK hf) (poly_candD hf))

private lemma poly_candB {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candB (f a)) :=
  (poly_candW hf).comp (psnd.comp (psnd.comp (psnd.comp pfst)))

private lemma poly_candZs {f : α → Cand} (hf : ComputableInPolyTime ea encCand f) :
    ComputableInPolyTime ea encodeBinaryIntList (fun a ↦ candZs (f a)) :=
  (poly_candW hf).comp (pfst.comp pfst)

private lemma poly_candRow [Finite αΓ] {fc : α → Cand} {fp : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candRow (fc a) (fp a)) :=
  ptupleDigit (padd (poly_candK hc) (pconst 1)) (hc.comp ((pfst.comp psnd).comp pfst)) hp

private lemma poly_candCol [Finite αΓ] {fc : α → Cand} {fq : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hq : ComputableInPolyTime ea unaryUnit fq) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candCol (fc a) (fq a)) :=
  ptupleDigit (padd (poly_candD hc) (pconst 1)) (hc.comp ((pfst.comp psnd).comp psnd)) hq

private lemma poly_candEps [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun a ↦ candEps (fc a) (fj a)) :=
  peq (ptupleDigit (pconst 2) (hc.comp psnd) hj) (pconst 1)

private lemma poly_candA [Finite αΓ] {fc : α → Cand} {fi fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candA (fc a) (fi a) (fj a)) :=
  ((poly_candZs hc).prodMk
    (padd (padd (padd (pconst 2) (pmul hi (padd (pconst 1) (poly_candD hc)))) (pconst 1)) hj)).comp
    computableInPolyTime_binaryIntList_getD

private lemma poly_candBVec [Finite αΓ] {fc : α → Cand} {fi : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candBVec (fc a) (fi a)) :=
  ((poly_candZs hc).prodMk
    (padd (pconst 2) (pmul hi (padd (pconst 1) (poly_candD hc))))).comp
    computableInPolyTime_binaryIntList_getD

private lemma poly_candLb [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candLb (fc a) (fj a)) :=
  ((poly_candZs hc).prodMk
    (padd (padd (pconst 2) (pmul (poly_candK hc) (padd (pconst 1) (poly_candD hc)))) hj)).comp
    computableInPolyTime_binaryIntList_getD

private lemma poly_candUb [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candUb (fc a) (fj a)) :=
  ((poly_candZs hc).prodMk
    (padd (padd (padd (pconst 2) (pmul (poly_candK hc) (padd (pconst 1) (poly_candD hc))))
      (poly_candD hc)) hj)).comp computableInPolyTime_binaryIntList_getD

private lemma poly_candBdry [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candBdry (fc a) (fj a)) :=
  ComputableInPolyTime.ite (poly_candEps hc hj) (poly_candUb hc hj) (poly_candLb hc hj)

private lemma poly_candIsHitCol [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun a ↦ candIsHitCol (fc a) (fj a)) :=
  (poly_candR hc).exists_lt (peq (poly_candCol (pfst.comp hc) psnd) (pfst.comp hj))

private lemma poly_candHitIdx [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ candHitIdx (fc a) (fj a)) :=
  pfindRange (poly_candR hc) (peq (poly_candCol (pfst.comp hc) psnd) (pfst.comp hj))

private lemma poly_candRhs [Finite αΓ] {fc : α → Cand} {fp : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candRhs (fc a) (fp a)) :=
  pintSub (poly_candBVec hc (poly_candRow hc hp))
    (pintSumRange (poly_candD hc)
      (ComputableInPolyTime.ite (poly_candIsHitCol (pfst.comp hc) psnd) (pconst 0)
        (pintMul (poly_candA (pfst.comp hc) (poly_candRow (pfst.comp hc) (pfst.comp hp)) psnd)
          (poly_candBdry (pfst.comp hc) psnd))))

private lemma poly_candDenom_base : ComputableInPolyTime encCand encodeBinaryInt candDenom := by
  let e2 := encodeProdList (encodeProdList encCand unaryUnit) unaryUnit
  have hc : ComputableInPolyTime e2 encCand (fun q : (Cand × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hp : ComputableInPolyTime e2 unaryUnit (fun q : (Cand × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hq : ComputableInPolyTime e2 unaryUnit (fun q : (Cand × ℕ) × ℕ ↦ q.2) := psnd
  have hM : ComputableInPolyTime e2 encodeBinaryInt
      (fun q : (Cand × ℕ) × ℕ ↦
        if hp : q.1.2 < candR q.1.1 then
          if hq : q.2 < candR q.1.1 then candSubMat q.1.1 ⟨q.1.2, hp⟩ ⟨q.2, hq⟩ else 0
        else 0) :=
    (ComputableInPolyTime.ite (plt hp (poly_candR hc))
      (ComputableInPolyTime.ite (plt hq (poly_candR hc))
        (poly_candA hc (poly_candRow hc hp) (poly_candCol hc hq)) (pconst 0))
      (pconst 0)).of_eq fun ⟨⟨c, p⟩, q⟩ ↦ by
      by_cases h1 : p < candR c <;> by_cases h2 : q < candR c <;> simp [h1, h2, candSubMat]
  exact computableInPolyTime_matrixDet (k := candK) (r := candR) (M := candSubMat)
    (poly_candK (computableInPolyTime_id encCand))
    (poly_candR (computableInPolyTime_id encCand))
    (fun _ ↦ min_le_of_right_le (min_le_left _ _))
    ((poly_effPowK (poly_candW (computableInPolyTime_id encCand))).of_eq fun c ↦
      effPowK_eq (candW c))
    hM

private lemma poly_candDenom {fc : α → Cand} (hc : ComputableInPolyTime ea encCand fc) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candDenom (fc a)) :=
  hc.comp poly_candDenom_base

private lemma poly_candUpdDet_base :
    ComputableInPolyTime (encodeProdList encCand unaryUnit) encodeBinaryInt
      (fun cq : Cand × ℕ ↦ candUpdDet cq.fst cq.snd) := by
  let e1 := encodeProdList encCand unaryUnit
  let e3 := encodeProdList (encodeProdList e1 unaryUnit) unaryUnit
  have hc : ComputableInPolyTime e3 encCand (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hq0 : ComputableInPolyTime e3 unaryUnit (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hp : ComputableInPolyTime e3 unaryUnit (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.1.2) :=
    pfst.comp psnd
  have hq : ComputableInPolyTime e3 unaryUnit (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦ u.2) := psnd
  have hentry := ComputableInPolyTime.ite (peq hq hq0) (poly_candRhs hc hp)
    (poly_candA hc (poly_candRow hc hp) (poly_candCol hc hq))
  have hM : ComputableInPolyTime e3 encodeBinaryInt
      (fun u : ((Cand × ℕ) × ℕ) × ℕ ↦
        if hp : u.1.2 < candR u.1.1.1 then
          if hq : u.2 < candR u.1.1.1 then candSubMatUpd u.1.1.1 u.1.1.2 ⟨u.1.2, hp⟩ ⟨u.2, hq⟩
          else 0
        else 0) :=
    (ComputableInPolyTime.ite (plt hp (poly_candR hc))
      (ComputableInPolyTime.ite (plt hq (poly_candR hc)) hentry (pconst 0))
      (pconst 0)).of_eq fun ⟨⟨⟨c, q0⟩, p⟩, q⟩ ↦ by
      by_cases h1 : p < candR c <;> by_cases h2 : q < candR c <;>
        simp [h1, h2, candSubMatUpd]
  exact computableInPolyTime_matrixDet (ea := e1)
    (k := fun cq ↦ candK cq.fst) (r := fun cq ↦ candR cq.fst)
    (M := fun cq ↦ candSubMatUpd cq.fst cq.snd)
    (poly_candK pfst) (poly_candR pfst)
    (fun _ ↦ min_le_of_right_le (min_le_left _ _))
    ((poly_effPowK (poly_candW pfst)).of_eq fun cq ↦ effPowK_eq (candW cq.fst))
    hM

private lemma poly_candUpdDet {fc : α → Cand} {fq0 : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hq0 : ComputableInPolyTime ea unaryUnit fq0) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candUpdDet (fc a) (fq0 a)) :=
  (hc.prodMk hq0).comp poly_candUpdDet_base

private lemma poly_candVCoord [Finite αΓ] {fc : α → Cand} {fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candVCoord (fc a) (fj a)) := by
  have hraw : ComputableInPolyTime ea encodeBinaryInt
      (fun a ↦ if candIsHitCol (fc a) (fj a) then
        candUpdDet (fc a) (candHitIdx (fc a) (fj a))
      else candDenom (fc a) * candBdry (fc a) (fj a)) :=
    ComputableInPolyTime.ite (poly_candIsHitCol hc hj)
      (poly_candUpdDet hc (poly_candHitIdx hc hj))
      (pintMul (poly_candDenom hc) (poly_candBdry hc hj))
  exact (ComputableInPolyTime.ite ((poly_candDenom hc).comp computableInPolyTime_int_isNeg)
    (hraw.comp computableInPolyTime_binaryInt_neg) hraw).of_eq fun _ ↦ by
    simp [candVCoord]

private lemma poly_candZCoord [Finite αΓ] {fc : α → Cand} {fb fj : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hb : ComputableInPolyTime ea unaryUnit fb)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryInt (fun a ↦ candZCoord (fc a) (fb a) (fj a)) :=
  pintAdd
    (pintTdivNat (poly_candVCoord hc hj) ((poly_candDenom hc).comp computableInPolyTime_int_natAbs))
    (pintSub (pintOfUnary (ptupleDigit (padd (pmul (pconst 2) (poly_candB hc)) (pconst 1)) hb hj))
      (pintOfUnary (poly_candB hc)))

private lemma poly_candCheckValidBasis [Finite αΓ] {fc : α → Cand}
    (hc : ComputableInPolyTime ea encCand fc) :
    ComputableInPolyTime ea encodeBool (fun a ↦ candCheckValidBasis (fc a)) := by
  have h1 := (poly_candR hc).forall_lt
    (plt (poly_candRow (pfst.comp hc) psnd) (poly_candK (pfst.comp hc)))
  have h2 := (poly_candR hc).forall_lt
    (plt (poly_candCol (pfst.comp hc) psnd) (poly_candD (pfst.comp hc)))
  have h3 := (poly_candR hc).forall_lt ((poly_candR (pfst.comp hc)).forall_lt
    ((peq (pfst.comp psnd) psnd).or
      (pneU (poly_candCol ((pfst.comp pfst).comp hc) (pfst.comp psnd))
        (poly_candCol ((pfst.comp pfst).comp hc) psnd))))
  exact ((h1.and h2).and h3).and (pintEq (poly_candDenom hc) (pconst 0)).not

private lemma poly_candCheckIntSol [Finite αΓ] {fc : α → Cand} {fb : α → ℕ}
    (hc : ComputableInPolyTime ea encCand fc) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun a ↦ candCheckIntSol (fc a) (fb a)) := by
  have heq := (poly_candK hc).forall_lt
    (pintEq
      (pintSumRange (poly_candD (pfst.comp hc))
        (pintMul (poly_candA ((pfst.comp pfst).comp hc) (pfst.comp psnd) psnd)
          (poly_candZCoord ((pfst.comp pfst).comp hc) ((pfst.comp pfst).comp hb) psnd)))
      (poly_candBVec (pfst.comp hc) psnd))
  have hbox := (poly_candD hc).forall_lt
    ((pintLe (poly_candLb (pfst.comp hc) psnd)
        (poly_candZCoord (pfst.comp hc) (pfst.comp hb) psnd)).and
      (pintLe (poly_candZCoord (pfst.comp hc) (pfst.comp hb) psnd)
        (poly_candUb (pfst.comp hc) psnd)))
  exact heq.and hbox

private lemma computableInPolyTime_stage2Decider :
    ComputableInPolyTime encBoxMid encodeBool stage2Decider := by
  have hd : ComputableInPolyTime encBoxMid unaryUnit (fun w : BoxMid ↦ w.fst.snd.snd) :=
    pfst.comp (psnd.comp psnd)
  have hpowD : ComputableInPolyTime encBoxMid unaryUnit (fun w : BoxMid ↦ w.snd.fst.snd) :=
    psnd.comp (pfst.comp psnd)
  have hpow2D : ComputableInPolyTime encBoxMid unaryUnit (fun w : BoxMid ↦ w.snd.snd.fst) :=
    psnd.comp (psnd.comp pfst)
  have hnumBox : ComputableInPolyTime encBoxMid unaryUnit (fun w : BoxMid ↦ w.snd.snd.snd.snd) :=
    psnd.comp (psnd.comp (psnd.comp psnd))
  have h0 : ComputableInPolyTime encBoxMid unaryUnit
      (fun w : BoxMid ↦ min (effK w) w.fst.snd.snd + 1) :=
    padd (pminU poly_effK_base hd) (pconst 1)
  let e4 := encodeProdList (encodeProdList (encodeProdList (encodeProdList encBoxMid unaryUnit)
    unaryUnit) unaryUnit) unaryUnit
  have hw4 : ComputableInPolyTime e4 encBoxMid (fun z : (((BoxMid × ℕ) × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hc : ComputableInPolyTime e4 encCand
      (fun z : (((BoxMid × ℕ) × ℕ) × ℕ) × ℕ ↦
        mkCand z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) :=
    poly_mkCand hw4 (((pfst.comp pfst).comp pfst).comp psnd)
      ((pfst.comp pfst).comp psnd) (pfst.comp psnd) psnd
  have hinner := (poly_candCheckValidBasis hc).and
    ((hw4.comp hnumBox).exists_lt (poly_candCheckIntSol (pfst.comp hc) psnd))
  exact (h0.exists_lt ((poly_effPowK pfst).exists_lt
    (((pfst.comp pfst).comp hpowD).exists_lt
      ((((pfst.comp pfst).comp pfst).comp hpow2D).exists_lt hinner)))).of_eq fun _ ↦ rfl

end Stage2Poly

/-! ### Section 3: Soundness, Completeness, and Unconditional FPT Decidability -/

private lemma isFeasible_of_stage2Decider_stage1 {P : BoxEqualityILP}
    (h : stage2Decider (stage1 P) = true) : P.IsFeasible := by
  dsimp only [stage2Decider] at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  rcases h with ⟨r, _, rowsCode, _, colsCode, _, epsCode, _, _, boxIdx, _, hsol⟩
  let c : Cand := mkCand (stage1 P) r rowsCode colsCode epsCode
  have hcK : candK c = P.numEqs := effK_stage1 P
  have hcD : candD c = P.numVars := rfl
  have hcZs : candZs c = P.toIntList := rfl
  simp only [candCheckIntSol, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hsol
  refine (BoxEqualityILP.isFeasible_iff).mpr ⟨fun j ↦ candZCoord c boxIdx j.val, funext fun i ↦ ?_,
    fun j ↦ ?_⟩
  · have hi := hsol.left i.val (by rw [hcK]; exact i.isLt)
    rw [hcD, ← Fin.sum_univ_eq_sum_range _ P.numVars] at hi
    change ∑ j : Fin P.numVars, P.A i j * candZCoord c boxIdx j.val = P.b i
    calc (∑ j : Fin P.numVars, P.A i j * candZCoord c boxIdx j.val)
        = ∑ j : Fin P.numVars, candA c i.val j.val * candZCoord c boxIdx j.val :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [candA]; rw [hcD, hcZs, P.getD_toIntList_A]
      _ = candBVec c i.val := hi
      _ = P.b i := by dsimp only [candBVec]; rw [hcD, hcZs, P.getD_toIntList_b]
  · have hj := hsol.right j.val (by rw [hcD]; exact j.isLt)
    dsimp only [candLb, candUb] at hj
    rwa [hcK, hcD, hcZs, P.getD_toIntList_lb j, P.getD_toIntList_ub j] at hj

private lemma stage2Decider_stage1_eq_true_of_isFeasible {P : BoxEqualityILP}
    (hfeas : P.IsFeasible) : stage2Decider (stage1 P) = true := by
  rcases (BoxEqualityILP.isFeasible_iff).mp hfeas with ⟨z, hzA, hzBox⟩
  let k := P.numEqs; let d := P.numVars; let M := P.maxAbsEntry; let w := stage1 P
  have hfeasQ : ∃ y : Fin d → ℚ, (P.A.map (Int.cast : ℤ → ℚ)) *ᵥ y = (fun i ↦ (P.b i : ℚ)) ∧
      ∀ j : Fin d, (P.lb j : ℚ) ≤ y j ∧ y j ≤ (P.ub j : ℚ) :=
    ⟨fun j ↦ (z j : ℚ), funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hzA i),
      fun j ↦ ⟨Int.cast_le.mpr (hzBox j).left, Int.cast_le.mpr (hzBox j).right⟩⟩
  obtain ⟨r, hr_min, rows, cols, ε, hDne, hvA, hvBox⟩ :=
    exists_boxEquality_rational_vertex P.A P.b P.lb P.ub hfeasQ
  let D : ℤ := boxVertexDenom P.A rows cols
  let v : Fin d → ℤ := boxVertexVec P.A P.b P.lb P.ub rows cols ε
  have hcols_inj : Function.Injective cols := fun q₁ q₂ hq ↦ by
    by_contra hne
    exact hDne <| (boxVertexDenom_def P.A rows cols).symm ▸
      Matrix.det_zero_of_column_eq hne fun p ↦ by simp [Matrix.submatrix_apply, hq]
  obtain ⟨z', hz'A, hz'Box, hz'Prox⟩ :=
    exists_boxEquality_int_near_rational P.A P.b P.lb P.ub M P.natAbs_le_maxAbsEntry
      hzA hzBox (Int.natAbs_pos.mpr hDne) hvA hvBox
  have hrk : r ≤ k := hr_min.trans (min_le_left k d)
  let rowsCode := tupleCode (k + 1) (fun p : Fin r ↦ (rows p).val)
  let colsCode := tupleCode (d + 1) (fun q : Fin r ↦ (cols q).val)
  let epsCode := tupleCode 2 (fun j : Fin d ↦ if ε j then 1 else 0)
  let B := d * (k + 1) ^ k * (M + 1) ^ k
  let dNat : Fin d → ℕ := fun j ↦ (z' j - Int.tdiv (v j) (D.natAbs : ℤ) + (B : ℤ)).toNat
  let boxIdx := tupleCode (2 * B + 1) dNat
  have hrows_lt : rowsCode < effPowK w := by
    rw [effPowK_stage1]
    exact (tupleCode_lt_pow (Nat.succ_pos k) _ fun p ↦ (rows p).isLt.trans (Nat.lt_succ_self k)
      ).trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) hrk)
  have hcols_lt : colsCode < w.snd.fst.snd :=
    (tupleCode_lt_pow (Nat.succ_pos d) _ fun q ↦ (cols q).isLt.trans (Nat.lt_succ_self d)
      ).trans_le (Nat.pow_le_pow_right (Nat.succ_pos d) hrk)
  have heps_lt : epsCode < w.snd.snd.fst :=
    tupleCode_lt_pow (by decide : 0 < 2) _ fun j ↦ by cases ε j <;> decide
  have hdNat_eq : ∀ j : Fin d, (dNat j : ℤ) = z' j - Int.tdiv (v j) (D.natAbs : ℤ) + (B : ℤ) :=
    fun j ↦ Int.toNat_of_nonneg (by
      have hnat : (z' j - Int.tdiv (v j) (D.natAbs : ℤ)).natAbs ≤ B := hz'Prox j; omega)
  have hdNat_lt : ∀ j : Fin d, dNat j < 2 * B + 1 := fun j ↦ by
    have hnat : (z' j - Int.tdiv (v j) (D.natAbs : ℤ)).natAbs ≤ B := hz'Prox j
    have := hdNat_eq j; omega
  have hbox_lt : boxIdx < w.snd.snd.snd.snd := tupleCode_lt_pow (Nat.succ_pos (2 * B)) dNat hdNat_lt
  let c : Cand := mkCand w r rowsCode colsCode epsCode
  have hcK : candK c = k := effK_stage1 P
  have hcD : candD c = d := rfl
  have hcR : candR c = r := by dsimp only [candR]; rw [hcK, hcD]; exact min_eq_left hr_min
  have hcB : candB c = B := rfl
  have hcZs : candZs c = P.toIntList := rfl
  have hcRow : ∀ p : Fin r, candRow c p.val = (rows p).val := fun p ↦ by
    dsimp only [candRow]; rw [hcK]
    exact tupleDigit_tupleCode (fun p ↦ (rows p).isLt.trans (Nat.lt_succ_self k)) p
  have hcCol : ∀ q : Fin r, candCol c q.val = (cols q).val := fun q ↦
    tupleDigit_tupleCode (fun q ↦ (cols q).isLt.trans (Nat.lt_succ_self d)) q
  have hcEps : ∀ j : Fin d, candEps c j.val = ε j := fun j ↦ by
    dsimp only [candEps, c, mkCand]
    rw [tupleDigit_tupleCode (fun j ↦ by cases ε j <;> decide) j]; cases ε j <;> rfl
  have hcHit : ∀ j : Fin d,
      candIsHitCol c j.val = (List.finRange r).any (fun q ↦ decide (cols q = j)) := fun j ↦ by
    rw [Bool.eq_iff_iff]
    simp only [candIsHitCol, List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
      decide_eq_true_eq, hcR]
    exact ⟨fun ⟨q, hqr, hq⟩ ↦ ⟨⟨q, hqr⟩, Fin.ext (by simpa [hcCol ⟨q, hqr⟩] using hq)⟩,
      fun ⟨q, hq⟩ ↦ ⟨q.val, q.isLt, hq ▸ hcCol q⟩⟩
  have hcHitIdx : ∀ q : Fin r, candHitIdx c (cols q).val = q.val := fun q ↦ by
    dsimp only [candHitIdx]; rw [hcR]
    cases hf : (List.range r).find? (fun q' ↦ decide (candCol c q' = (cols q).val)) with
    | none =>
      exfalso; have h := List.find?_eq_none.mp hf q.val (List.mem_range.mpr q.isLt)
      simp [hcCol q] at h
    | some q' =>
      have hsat := List.find?_some hf
      rw [decide_eq_true_eq, hcCol ⟨q', List.mem_range.mp (List.mem_of_find?_eq_some hf)⟩] at hsat
      simpa using congrArg Fin.val (hcols_inj (Fin.ext hsat))
  let e : Fin (candR c) ≃ Fin r := finCongr hcR
  have hSubMat : candSubMat c = (P.A.submatrix rows cols).reindex e.symm e.symm := by
    ext p q
    simp only [candSubMat, candA, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, hcD, hcZs]
    have hp : candRow c p.val = (rows (e p)).val := hcRow (e p)
    have hq : candCol c q.val = (cols (e q)).val := hcCol (e q)
    rw [hp, hq, P.getD_toIntList_A]
  have hcDenom : candDenom c = D := by
    rw [candDenom, hSubMat, Matrix.det_reindex_self, ← boxVertexDenom_def]
  let rhs : Fin r → ℤ := fun p ↦ P.b (rows p) - ∑ j : Fin d,
    if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
    else P.A (rows p) j * (if ε j then P.ub j else P.lb j)
  have hcRhs : ∀ p : Fin r, candRhs c p.val = rhs p := fun p ↦ by
    dsimp only [candRhs, rhs, candBVec]
    rw [hcD, hcZs, hcRow p, P.getD_toIntList_b, ← Fin.sum_univ_eq_sum_range _ d]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcHit j]
    by_cases hj : ((List.finRange r).any fun q ↦ decide (cols q = j)) = true
    · simp [hj]
    · simp only [hj, Bool.false_eq_true, ↓reduceIte]
      dsimp only [candA, candBdry, candLb, candUb]
      rw [hcK, hcD, hcZs, hcEps j, P.getD_toIntList_A, P.getD_toIntList_lb, P.getD_toIntList_ub]
  have hcUpdDet : ∀ q₀ : Fin r,
      candUpdDet c q₀.val = ((P.A.submatrix rows cols).updateCol q₀ rhs).det := fun q₀ ↦ by
    have hMat : candSubMatUpd c q₀.val =
        ((P.A.submatrix rows cols).updateCol q₀ rhs).reindex e.symm e.symm := by
      ext p q
      simp only [candSubMatUpd, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Matrix.updateCol_apply]
      by_cases h1 : q.val = q₀.val
      · have h2 : e q = q₀ := Fin.ext h1
        simp only [h1, h2, ↓reduceIte]; exact hcRhs (e p)
      · have h2 : e q ≠ q₀ := fun he ↦ h1 (congrArg Fin.val he)
        simp only [h1, h2, ↓reduceIte, candA, hcD, hcZs]
        have hp : candRow c p.val = (rows (e p)).val := hcRow (e p)
        have hq : candCol c q.val = (cols (e q)).val := hcCol (e q)
        rw [hp, hq, P.getD_toIntList_A]
    rw [candUpdDet, hMat, Matrix.det_reindex_self]
  have hcVCoord : ∀ j : Fin d, candVCoord c j.val = v j := fun j ↦ by
    dsimp only [v]; rw [boxVertexVec_apply]; dsimp only [candVCoord]; rw [hcDenom, hcHit j]
    by_cases hj : (List.finRange r).any (fun q ↦ decide (cols q = j)) = true
    · obtain ⟨q, _, hq_eq⟩ := List.any_eq_true.mp hj
      rw [decide_eq_true_eq] at hq_eq; subst hq_eq
      have hfind : (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) = some q := by
        cases hf : (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) with
        | none => exfalso; simpa using List.find?_eq_none.mp hf q (List.mem_finRange q)
        | some q' =>
          have hs := List.find?_some hf; rw [decide_eq_true_eq] at hs; rw [hcols_inj hs]
      simp only [hj, ↓reduceIte, hfind, hcHitIdx q, hcUpdDet q, D, boxVertexDenom_def]; rfl
    · have hfind : (List.finRange r).find? (fun q ↦ decide (cols q = j)) = none :=
        List.find?_eq_none.mpr fun q hqm ht ↦ hj (List.any_eq_true.mpr ⟨q, hqm, ht⟩)
      have hbdry : candBdry c j.val = if ε j then P.ub j else P.lb j := by
        dsimp only [candBdry, candLb, candUb]
        rw [hcEps j, hcK, hcD, hcZs, P.getD_toIntList_lb, P.getD_toIntList_ub]
      simp only [hj, Bool.false_eq_true, ↓reduceIte, hfind, hbdry, D, boxVertexDenom_def]
  have hcZCoord : ∀ j : Fin d, candZCoord c boxIdx j.val = z' j := fun j ↦ by
    dsimp only [candZCoord]
    rw [hcVCoord j, hcDenom, hcB, tupleDigit_tupleCode hdNat_lt j, hdNat_eq j]; ring
  have hvalid : candCheckValidBasis c = true := by
    simp only [candCheckValidBasis, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_range, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, hcR, hcK, hcD,
      hcDenom]
    refine ⟨⟨⟨fun p hp ↦ (hcRow ⟨p, hp⟩).symm ▸ (rows ⟨p, hp⟩).isLt,
      fun q hq ↦ (hcCol ⟨q, hq⟩).symm ▸ (cols ⟨q, hq⟩).isLt⟩, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩, hDne⟩
    rw [hcCol ⟨q₁, hq₁⟩, hcCol ⟨q₂, hq₂⟩]
    exact (em (q₁ = q₂)).imp_right fun h12 heq ↦ h12 (congrArg Fin.val (hcols_inj (Fin.ext heq)))
  have hint : candCheckIntSol c boxIdx = true := by
    simp only [candCheckIntSol, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, hcK, hcD]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [← Fin.sum_univ_eq_sum_range _ d]
      calc (∑ j : Fin d, candA c i j.val * candZCoord c boxIdx j.val)
          = ∑ j : Fin d, P.A ⟨i, hi⟩ j * z' j := Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [candA]; rw [hcD, hcZs, P.getD_toIntList_A ⟨i, hi⟩ j, hcZCoord j]
        _ = P.b ⟨i, hi⟩ := congrFun hz'A ⟨i, hi⟩
        _ = candBVec c i := by dsimp only [candBVec]; rw [hcD, hcZs, P.getD_toIntList_b ⟨i, hi⟩]
    · dsimp only [candLb, candUb]
      rw [hcK, hcD, hcZs, P.getD_toIntList_lb ⟨j, hj⟩, P.getD_toIntList_ub ⟨j, hj⟩,
        hcZCoord ⟨j, hj⟩]
      exact hz'Box ⟨j, hj⟩
  dsimp only [stage2Decider]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨r, Nat.lt_succ_of_le (by rw [effK_stage1]; exact hr_min),
    rowsCode, hrows_lt, colsCode, hcols_lt, epsCode, heps_lt, hvalid, boxIdx, hbox_lt, hint⟩

private lemma stage2Decider_stage1_iff (P : BoxEqualityILP) :
    stage2Decider (stage1 P) = true ↔ P.IsFeasible :=
  ⟨isFeasible_of_stage2Decider_stage1, stage2Decider_stage1_eq_true_of_isFeasible⟩

/-- Unconditional fixed-parameter tractability of `boxEqualityILPFeasibleLanguage`
parameterized by `boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`
under standard Lean axioms. -/
theorem boxEqualityILPFeasibleLanguage_inFPT :
    Computability.InFPT encodeBoxEqualityILP boxEqualityILPParam
      boxEqualityILPFeasibleLanguage :=
  Computability.inFPT_iff.mpr
    ⟨stage2Decider ∘ stage1,
      fun P ↦ (mem_boxEqualityILPFeasibleLanguage_iff).trans (stage2Decider_stage1_iff P).symm,
      computableInFPTTime_stage1.comp_polyTime computableInPolyTime_stage2Decider⟩

/-- Transfer of `Computability.InFPT` across any parameter-bounded FPT many-one reduction into
`boxEqualityILPFeasibleLanguage` parameterized by `boxEqualityILPParam`. -/
theorem inFPT_of_fptReducible_boxEqualityILP
    {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hred : Computability.FPTReducible ea encodeBoxEqualityILP
      κ boxEqualityILPParam L boxEqualityILPFeasibleLanguage) :
    Computability.InFPT ea κ L :=
  boxEqualityILPFeasibleLanguage_inFPT.of_fptReducible hred

/-- Transfer of `Computability.InFPT` across any polynomial-time reduction into
`boxEqualityILPFeasibleLanguage` whose parameter `boxEqualityILPParam (r x)` is bounded by a
computable function `φ (κ x)`. -/
theorem inFPT_of_polyTimeMap_boxEqualityILP
    {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (φ : ℕ → ℕ) (hφ : Computable φ) {r : α → BoxEqualityILP}
    (hr : ComputableInPolyTime ea encodeBoxEqualityILP r)
    (hL : ∀ x, x ∈ L ↔ r x ∈ boxEqualityILPFeasibleLanguage)
    (hparam : ∀ x, boxEqualityILPParam (r x) ≤ φ (κ x)) :
    Computability.InFPT ea κ L :=
  boxEqualityILPFeasibleLanguage_inFPT.of_polyTimeMap φ hφ hr hL hparam

/-- Every fixed-parameter slice
`{P : BoxEqualityILP // boxEqualityILPParam P = Nat.pair k (Nat.pair d M)}` of box-constrained
equality integer programming is decidable in deterministic polynomial time `Computability.InP`. -/
theorem boxEqualityILPFixed_inP (k d M : ℕ) :
    Computability.InP (encodeBoxEqualityILP ∘ Subtype.val)
      {P : {P : BoxEqualityILP // boxEqualityILPParam P = Nat.pair k (Nat.pair d M)} |
        P.val.IsFeasible} := by
  classical
  rcases Computability.inFPT_iff.mp boxEqualityILPFeasibleLanguage_inFPT with
    ⟨dec, hdec, hcomp⟩
  rcases Computability.computableInFPTTime_iff_exists_poly.mp hcomp with ⟨F, p, _, ⟨TM⟩⟩
  refine Computability.inP_iff.mpr
    ⟨dec ∘ Subtype.val,
      fun P ↦ (mem_boxEqualityILPFeasibleLanguage_iff).symm.trans (hdec P.val), ?_⟩
  refine Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := TM.tm
       inputAlphabet := TM.inputAlphabet
       outputAlphabet := TM.outputAlphabet
       time := Polynomial.C (F (Nat.pair k (Nat.pair d M))) * p
       outputsFun := fun P ↦ ?_ }⟩
  have hout := TM.outputsFun P.val
  rw [P.property] at hout
  simpa only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C] using hout

/-- Intended-domain non-vacuity witness bundling `boxEqualityILPFeasibleLanguage_inFPT` jointly with
a concrete feasible `(2, 3)` system (`boxEqualityILPParam P₁ = Nat.pair 2 (Nat.pair 3 2)`) and a
concrete real-feasible yet integer-infeasible `(1, 1)` system
(`boxEqualityILPParam P₂ = Nat.pair 1 (Nat.pair 1 2)`). -/
theorem exists_boxEqualityILP_decider_witness :
    Computability.InFPT encodeBoxEqualityILP boxEqualityILPParam
      boxEqualityILPFeasibleLanguage ∧
      ∃ P₁ P₂ : BoxEqualityILP,
        boxEqualityILPParam P₁ = Nat.pair 2 (Nat.pair 3 2) ∧ P₁ ∈ boxEqualityILPFeasibleLanguage ∧
        boxEqualityILPParam P₂ = Nat.pair 1 (Nat.pair 1 2) ∧ P₂.realPolyhedron.Nonempty ∧
          P₂ ∉ boxEqualityILPFeasibleLanguage := by
  let P₁ : BoxEqualityILP :=
    { numEqs := 2
      numVars := 3
      A := Matrix.of ![![2, 1, 1], ![1, 2, 0]]
      b := ![3, 2]
      lb := ![0, 0, 0]
      ub := ![2, 2, 2] }
  let P₂ : BoxEqualityILP :=
    { numEqs := 1
      numVars := 1
      A := Matrix.of ![![2]]
      b := ![1]
      lb := ![0]
      ub := ![1] }
  have hM₁ : P₁.maxAbsEntry = 2 :=
    le_antisymm
      ((P₁.maxAbsEntry_le_iff 2).mpr (by decide : ∀ (i : Fin 2) (j : Fin 3), (P₁.A i j).natAbs ≤ 2))
      (le_trans (by decide : 2 ≤ (P₁.A 0 0).natAbs) (P₁.natAbs_le_maxAbsEntry 0 0))
  have hM₂ : P₂.maxAbsEntry = 2 :=
    le_antisymm
      ((P₂.maxAbsEntry_le_iff 2).mpr (by decide : ∀ (i : Fin 1) (j : Fin 1), (P₂.A i j).natAbs ≤ 2))
      (le_trans (by decide : 2 ≤ (P₂.A 0 0).natAbs) (P₂.natAbs_le_maxAbsEntry 0 0))
  have hP₁_feas : P₁ ∈ boxEqualityILPFeasibleLanguage := by
    rw [mem_boxEqualityILPFeasibleLanguage_iff, BoxEqualityILP.isFeasible_iff]
    refine ⟨![0, 1, 2], ?_, ?_⟩
    · ext i; revert i; decide
    · intro j; revert j; decide
  have hP₂_real : P₂.realPolyhedron.Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), BoxEqualityILP.mem_realPolyhedron_iff.mpr ⟨?_, ?_⟩⟩
    · ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [P₂, Matrix.mulVec, dotProduct]
    · intro j
      simp [P₂]
      norm_num
  have hP₂_infeas : P₂ ∉ boxEqualityILPFeasibleLanguage := by
    rw [mem_boxEqualityILPFeasibleLanguage_iff, BoxEqualityILP.isFeasible_iff]
    rintro ⟨x, hxA, _⟩
    have h0 := congrFun hxA 0
    simp [P₂, Matrix.mulVec, dotProduct] at h0
    omega
  exact ⟨boxEqualityILPFeasibleLanguage_inFPT, P₁, P₂,
    by rw [boxEqualityILPParam_apply, hM₁], hP₁_feas,
    by rw [boxEqualityILPParam_apply, hM₂], hP₂_real, hP₂_infeas⟩

end Optimization
