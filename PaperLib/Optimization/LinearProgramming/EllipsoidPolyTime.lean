module

public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Polynomial-Time Certificates for the Finite-Precision Rational Ellipsoid Method

This module proves unconditional `MultiTapePolyTime` certificates (under standard Lean axioms) for
every operation of the finite-precision rational ellipsoid runner in
`PaperLib.Optimization.LinearProgramming.RationalEllipsoid` and
`PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun`:

* List-level rational arithmetic (`qSum`, `qDot`, `qMulVec`, `qRound`, `qCeilSqrt`,
  `qNormalizeCut`, `qSymRoundAddDiag`, `rationalCutUpdate`).
* Parameter and initial-state builders (`mkParams`, `initState`, `withinBound`).
* Main bounded-iteration theorem `computableInPolyTime_run` via bounded unary iteration.

## Main results

* `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qSum`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qDot`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qMulVec`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qRound`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qCeilSqrt`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qNormalizeCut`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qSymRoundAddDiag`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_rationalCutUpdate`:
  polynomial-time certificates for the finite-precision central-cut step.
* `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_mkParams`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_initState`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_withinBound`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_run`: polynomial-time certificates
  for the bounded rational ellipsoid runner.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
-/

public section

namespace PaperLib
namespace Optimization
namespace RationalEllipsoid

open _root_.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Computability (MultiTapePolyTime encBool computableInPolyTime_of_encode_eq
  computableInPolyTime_reencode_along instHasCslibEncodingUnary
  polyTime_list_append polyTime_list_cons polyTime_list_drop
  extGcdG extGcdG_eq_gcd computableInPolyTime_extGcdG computableInPolyTime_eq_int
  computableInPolyTime_natSqrt)

private abbrev PT := @_root_.Computability.ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev RawB : List Bool → List Bool := id
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev reenc := @computableInPolyTime_reencode_along
private abbrev pite := @ComputableInPolyTime.ite

/-! ### 0. Self-contained polynomial-time bridges for `RationalEllipsoidRun` encodings -/

section PolyToolkit

variable {α β γ αΓ : Type} {ea : α → List αΓ} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}

private lemma ptFrameBits : PT RawB RawB frameBits := by
  have hfm : ∀ w : List Bool,
      (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
        w.flatMap fun b ↦ [true, b] := fun w ↦ by
    induction w with
    | nil => rfl
    | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa [Function.comp_def] using ih
  exact (polyTime_list_append
    (((plen (computableInPolyTime_id RawB)).build_flatMap_bool
      (polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst [])))).of_eq
      (g := fun w ↦ w.flatMap fun b ↦ [true, b]) fun w ↦ by simpa [RawB] using hfm w)
    (pconst [false, false])).of_eq fun w ↦ (frameBits_eq_flatMap w).symm

private lemma rawExtractBits_frameBits_zero (u v : List Bool) :
    rawExtractBits (frameBits u ++ v) 0 = u := by
  have hg : ∀ p < u.length, (frameBits u ++ v).getD (2 * p) false = true ∧
      (frameBits u ++ v).getD (2 * p + 1) false = u.getD p false := by
    have hfm : ∀ (w : List Bool) (p : ℕ), p < w.length →
        (w.flatMap fun b ↦ [true, b]).getD (2 * p) false = true ∧
        (w.flatMap fun b ↦ [true, b]).getD (2 * p + 1) false = w.getD p false := fun w ↦ by
      induction w with
      | nil => intro _ hp; simp at hp
      | cons _ _ ih =>
          intro p hp; cases p with
          | zero => simp
          | succ k => simpa [Nat.mul_succ, Nat.add_assoc] using ih k (by simpa using hp)
    intro p hp; rw [frameBits_eq_flatMap, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    exact hfm u p hp
  have hg0 : (frameBits u ++ v).getD (2 * u.length) false = false := by
    rw [frameBits_eq_flatMap, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp; omega),
      show (u.flatMap fun b ↦ [true, b]).length = 2 * u.length by simp [Nat.mul_comm],
      Nat.sub_self]; rfl
  have hd0 : ∀ p ≤ u.length, rawDelimCount (frameBits u ++ v) p = 0 := fun p hp ↦ by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi; rw [(hg i (by have := List.mem_range.mp hi; omega)).1]; decide
  rw [rawExtractBits_def, show (frameBits u ++ v).length / 2 = u.length + (1 + v.length / 2) by
    rw [List.length_append, length_frameBits]; omega, List.range_add, List.flatMap_append,
    show ((List.range u.length).flatMap fun p ↦ if ((frameBits u ++ v).getD (2 * p) false &&
      decide (rawDelimCount (frameBits u ++ v) p = 0)) then [(frameBits u ++ v).getD (2 * p + 1)
        false] else []) = u by
      rw [List.flatMap_congr (g := fun p ↦ [u.getD p false]) fun p hp ↦ by
        have hp' := List.mem_range.mp hp; rw [(hg p hp').1, (hg p hp').2, hd0 p hp'.le]; rfl,
        show ((List.range u.length).flatMap fun p ↦ [u.getD p false]) =
          (List.range u.length).map fun p ↦ u.getD p false by
          rw [← List.flatMap_singleton' ((List.range u.length).map _), List.flatMap_map]]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < u.length)],
    List.flatMap_eq_nil_iff.mpr fun p hp ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      cases j with
      | zero => rw [Nat.add_zero, hg0]; rfl
      | succ q =>
          have hpos : 1 ≤ rawDelimCount (frameBits u ++ v) (u.length + (q + 1)) := by
            rw [rawDelimCount_def]; exact List.length_pos_of_mem (a := u.length)
              (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [hg0]; rfl⟩)
          simp [show rawDelimCount (frameBits u ++ v) (u.length + (q + 1)) ≠ 0 by omega],
    List.append_nil]

private lemma ptToRaw {f : α → β} (hf : PT ea eB f) : PT ea RawB (fun x ↦ eB (f x)) :=
  ofEnc hf fun _ ↦ rfl
private lemma ptPairMk {f : α → β} {g : α → γ} (hf : PT ea eB f) (hg : PT ea eC g) :
    PT ea (encPair eB eC) (fun x ↦ (f x, g x)) :=
  ofEnc (polyTime_list_append ((ptToRaw hf).comp ptFrameBits) (ptToRaw hg)) fun _ ↦ rfl
private lemma ptPairFst (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (encPair e₁ e₂) e₁ Prod.fst :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := encPair e₁ e₂) (fun _ ↦ rfl)).prodMk
    (pconst 0) |>.comp computableInPolyTime_rawExtractBits) fun p ↦ by
    simpa [encPair_apply] using (rawExtractBits_frameBits_zero (e₁ p.1) (e₂ p.2)).symm
private lemma ptPairSnd (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (encPair e₁ e₂) e₂ Prod.snd := by
  have hid : PT (encPair e₁ e₂) RawB (fun p ↦ encPair e₁ e₂ p) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hlen : PT (encPair e₁ e₂) U1 (fun p ↦ 2 * (e₁ p.1).length + 2) :=
    padd (pmul (pconst 2) (plen (ptToRaw (ptPairFst e₁ e₂)))) (pconst 2)
  exact ofEnc (polyTime_list_drop hid hlen) fun p ↦ by
    simp [encPair_apply, ← length_frameBits]
private lemma ptRawPairFst : PT RawB RawB (fun w ↦ rawExtractBits w 0) :=
  ((computableInPolyTime_id RawB).prodMk (pconst 0)).comp computableInPolyTime_rawExtractBits
private lemma ptRawPairSnd :
    PT RawB RawB (fun w ↦ w.drop (2 * (rawExtractBits w 0).length + 2)) :=
  polyTime_list_drop (computableInPolyTime_id RawB)
    (padd (pmul (pconst 2) (plen ptRawPairFst)) (pconst 2))
private lemma ptBoolOfEnc {f : α → Bool} (hf : PT ea encBool f) : PT ea encodeBool f :=
  ofEnc hf fun _ ↦ rfl
private lemma ptEncOfBool {f : α → Bool} (hf : PT ea encodeBool f) : PT ea encBool f :=
  ofEnc hf fun _ ↦ rfl
private lemma ptIte {p : α → Bool} {f g : α → β}
    (hp : PT ea encBool p) (hf : PT ea eB f) (hg : PT ea eB g) :
    PT ea eB (fun x ↦ if p x then f x else g x) := pite (ptBoolOfEnc hp) hf hg
private lemma ptBoolAnd {f g : α → Bool} (hf : PT ea encBool f) (hg : PT ea encBool g) :
    PT ea encBool (fun x ↦ f x && g x) := ptEncOfBool ((ptBoolOfEnc hf).and (ptBoolOfEnc hg))
private lemma ptUnaryToU1 : PT encUnary U1 id :=
  reenc instHasCslibEncodingUnary.of_cslib id (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptU1ToUnary : PT U1 encUnary id :=
  ofEnc instHasCslibEncodingUnary.to_cslib fun _ ↦ rfl
private lemma ptToU1 {f : α → ℕ} (hf : PT ea encUnary f) : PT ea U1 f :=
  (hf.comp ptUnaryToU1).of_eq fun _ ↦ rfl
private lemma ptNatToBin : PT encNat encodeBinaryNat id :=
  ofEnc (computableInPolyTime_id encNat) fun n ↦ encodeBinaryNat_def n
private lemma ptBinToNat : PT encodeBinaryNat encNat id :=
  ofEnc (computableInPolyTime_id encodeBinaryNat) fun n ↦ (encodeBinaryNat_def n).symm
private lemma ptUnaryAdd {f g : α → ℕ} (hf : PT ea encUnary f) (hg : PT ea encUnary g) :
    PT ea encUnary (fun x ↦ f x + g x) := (padd (ptToU1 hf) (ptToU1 hg)).comp ptU1ToUnary
private lemma ptUnaryMul {f g : α → ℕ} (hf : PT ea encUnary f) (hg : PT ea encUnary g) :
    PT ea encUnary (fun x ↦ f x * g x) := (pmul (ptToU1 hf) (ptToU1 hg)).comp ptU1ToUnary
private lemma ptUnaryEq {f g : α → ℕ} (hf : PT ea encUnary f) (hg : PT ea encUnary g) :
    PT ea encBool (fun x ↦ decide (f x = g x)) := ptEncOfBool (peq (ptToU1 hf) (ptToU1 hg))
private lemma ptUnaryToBin : PT encUnary encNat id :=
  (ptUnaryToU1.comp computableInPolyTime_unary_to_binary).comp ptBinToNat
private lemma ptTwoPow : PT encUnary encNat (fun n ↦ 2 ^ n) :=
  (ptUnaryToU1.comp computableInPolyTime_two_pow_unary_to_binary).comp ptBinToNat
private lemma ptBinSize : PT encNat encUnary Nat.size :=
  ((computableInPolyTime_length encNat).of_eq (g := Nat.size) length_encNat).comp ptU1ToUnary
private lemma ptBinAdd {f g : α → ℕ} (hf : PT ea encNat f) (hg : PT ea encNat g) :
    PT ea encNat (fun x ↦ f x + g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_add_nat_binary).comp ptBinToNat
private lemma ptBinSub {f g : α → ℕ} (hf : PT ea encNat f) (hg : PT ea encNat g) :
    PT ea encNat (fun x ↦ f x - g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_sub_nat_binary).comp ptBinToNat
private lemma ptBinMul {f g : α → ℕ} (hf : PT ea encNat f) (hg : PT ea encNat g) :
    PT ea encNat (fun x ↦ f x * g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_mul_nat_binary).comp ptBinToNat
private lemma ptBinLt {f g : α → ℕ} (hf : PT ea encNat f) (hg : PT ea encNat g) :
    PT ea encBool (fun x ↦ decide (f x < g x)) :=
  ptEncOfBool (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_lt_nat_binary)
private lemma ptBinEq {f g : α → ℕ} (hf : PT ea encNat f) (hg : PT ea encNat g) :
    PT ea encBool (fun x ↦ decide (f x = g x)) :=
  ptEncOfBool (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_eq_nat_binary)
private lemma ptBinCeilSqrt [Finite αΓ] {f : α → ℕ} (hf : PT ea encNat f) :
    PT ea encNat (fun x ↦ if f x = 0 then 0 else (f x - 1).sqrt + 1) :=
  (ptIte (ptBinEq hf (pconst 0)) (pconst 0)
    (ptBinAdd (((ptBinSub hf (pconst 1)).comp ptNatToBin).comp computableInPolyTime_natSqrt |>.comp
      ptBinToNat) (pconst 1))).of_eq fun _ ↦ by simp

private def decIntBin (w : List Bool) : ℤ :=
  if w.headD false then Int.negSucc (ofBinaryBits w.tail) else Int.ofNat (ofBinaryBits w.tail)
private lemma ofBinaryBits_bits (n : ℕ) : ofBinaryBits n.bits = n := by
  simpa [encodeBinaryNat_def] using ofBinaryBits_encodeBinaryNat n
private lemma decIntBin_encIntBin (z : ℤ) : decIntBin (encIntBin z) = z := by
  cases z with
  | ofNat n =>
      change decIntBin (encIntBin (n : ℤ)) = (n : ℤ)
      simp [decIntBin, encIntBin_ofNat, ofBinaryBits_bits]
  | negSucc n => simp [decIntBin, encIntBin_negSucc, ofBinaryBits_bits]
private lemma ptIntToSigned : PT encIntBin encodeSignedBinaryInt id := by
  have hid : PT encIntBin RawB (fun z ↦ encIntBin z) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hval := (hid.comp computableInPolyTime_list_tail).comp computableInPolyTime_ofBinaryBits
  exact (pite (hid.comp computableInPolyTime_list_headD)
    (((hval.comp computableInPolyTime_succ_nat_binary).comp computableInPolyTime_natCast_int).comp
      computableInPolyTime_neg_int)
    (hval.comp computableInPolyTime_natCast_int)).of_eq fun z ↦ by
      cases z with
      | ofNat n =>
          change (if (encIntBin (n : ℤ)).headD false then _ else _) = (n : ℤ)
          simp [encIntBin_ofNat, ofBinaryBits_bits]
      | negSucc n =>
          simp only [Function.comp_apply, id_eq, encIntBin_negSucc, List.headD_cons,
            List.tail_cons, ↓reduceIte, ofBinaryBits_bits]
          rw [Int.negSucc_eq]; omega
private lemma ptSignedToInt : PT encodeSignedBinaryInt encIntBin id := by
  have hneg := ((computableInPolyTime_id encodeSignedBinaryInt).prodMk
    (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have habs := computableInPolyTime_natAbs_int
  have hsub := (habs.prodMk (pconst (eb := encodeBinaryNat) (1 : ℕ))).comp
    computableInPolyTime_sub_nat_binary
  exact ofEnc (pite hneg
    (polyTime_list_cons (pconst true) (ofEnc hsub fun _ ↦ rfl))
    (polyTime_list_cons (pconst false) (ofEnc habs fun _ ↦ rfl))) fun z ↦ by
      cases z with
      | ofNat n =>
          change encIntBin (n : ℤ) = if decide ((n : ℤ) < 0) then _ else _
          have hn : ¬((n : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg n)
          simp [hn, encIntBin_ofNat, encodeBinaryNat_def]
      | negSucc n =>
          have hn : (Int.negSucc n : ℤ) < 0 := Int.negSucc_lt_zero n
          simp [hn, encIntBin_negSucc, encodeBinaryNat_def]
private lemma ptDecIntSigned : PT RawB encodeSignedBinaryInt decIntBin := by
  have hval := computableInPolyTime_list_tail.comp computableInPolyTime_ofBinaryBits
  exact (pite computableInPolyTime_list_headD
    (((hval.comp computableInPolyTime_succ_nat_binary).comp computableInPolyTime_natCast_int).comp
      computableInPolyTime_neg_int)
    (hval.comp computableInPolyTime_natCast_int)).of_eq fun w ↦ by
      dsimp [decIntBin]; cases w.headD false <;> simp [Int.negSucc_eq]

private lemma ptRatNumS : PT encRat encodeSignedBinaryInt Rat.num :=
  (reenc (ptPairFst encIntBin encNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl)
    (fun _ ↦ rfl)).comp ptIntToSigned
private lemma ptRatDenB : PT encRat encodeBinaryNat Rat.den :=
  (reenc (ptPairSnd encIntBin encNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl)
    (fun _ ↦ rfl)).comp ptNatToBin
private lemma ptRatDenZ : PT encRat encodeSignedBinaryInt (fun q : ℚ ↦ (q.den : ℤ)) :=
  ptRatDenB.comp computableInPolyTime_natCast_int
private lemma ptZMul {f g : α → ℤ} (hf : PT ea encodeSignedBinaryInt f)
    (hg : PT ea encodeSignedBinaryInt g) : PT ea encodeSignedBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_int

private lemma rat_divInt_num_den_pos (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    (Rat.divInt a (b : ℤ)).num = a.ediv (Nat.gcd a.natAbs b : ℤ) ∧
    (Rat.divInt a (b : ℤ)).den = b / Nat.gcd a.natAbs b := by
  set g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
  have hdb : g ∣ b := Nat.gcd_dvd_right ..
  have hed : a.ediv (g : ℤ) * (g : ℤ) = a :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..))
  have hcop : (a.ediv (g : ℤ)).natAbs.Coprime (b / g) := by
    have hmul : (a.ediv (g : ℤ)).natAbs * g = a.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hed
    rw [Nat.eq_div_of_mul_eq_left hg_pos.ne' hmul]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨a.ediv (g : ℤ), b / g,
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdb) hg_pos).ne', hcop⟩
  have hq : Rat.divInt a (b : ℤ) = q := by
    rw [Rat.divInt_eq_div, ← Rat.num_div_den q]
    have h1 : ((a.ediv (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (a : ℚ) := by exact_mod_cast hed
    have h2 : ((b / g : ℕ) : ℚ) * (g : ℚ) = (b : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdb
    change (a : ℚ) / (b : ℚ) = ((a.ediv (g : ℤ) : ℤ) : ℚ) / ((b / g : ℕ) : ℚ)
    rw [← h1, ← h2, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  simp [hq, q]

private lemma ptRatDivInt [Finite αΓ] {fn fd : α → ℤ}
    (hfn : PT ea encodeSignedBinaryInt fn) (hfd : PT ea encodeSignedBinaryInt fd) :
    PT ea encRat (fun x ↦ Rat.divInt (fn x) (fd x)) := by
  have hd0 := (hfd.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_eq_int
  have hdNeg := (hfd.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have hsn := pite hdNeg (hfn.comp computableInPolyTime_neg_int) hfn
  have hsd := (pite hdNeg (hfd.comp computableInPolyTime_neg_int) hfd).comp
    computableInPolyTime_toNat_int
  have hg := (((hsn.comp computableInPolyTime_natAbs_int).prodMk hsd).comp
    computableInPolyTime_extGcdG).of_eq fun _ ↦ extGcdG_eq_gcd ..
  have hnum := (pite hd0 (pconst (0 : ℤ))
    ((hsn.prodMk (hg.comp computableInPolyTime_natCast_int)).comp
      computableInPolyTime_ediv_int)).comp ptSignedToInt
  have hden := (pite hd0 (pconst (eb := encodeBinaryNat) (1 : ℕ))
    ((hsd.prodMk hg).comp computableInPolyTime_div_nat_binary)).comp ptBinToNat
  refine ofEnc (ptPairMk hnum hden) fun x ↦ ?_
  rw [encRat_apply]; congr 1; simp only [Function.comp_apply, id_eq]
  by_cases h0 : fd x = 0
  · simp [h0]
  · by_cases hlt : fd x < 0
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (-fn x) (b := (-fd x).toNat) (by omega)
      have hneg : Rat.divInt (fn x) (fd x) = Rat.divInt (-fn x) (((-fd x).toNat : ℕ) : ℤ) := by
        rw [show ((-fd x).toNat : ℤ) = -fd x by omega, Rat.divInt_eq_div, Rat.divInt_eq_div]
        push_cast; rw [neg_div_neg_eq]
      simp only [h0, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hneg, h1, h2]
      rfl
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (fn x) (b := (fd x).toNat) (by omega)
      rw [show Rat.divInt (fn x) (fd x) = Rat.divInt (fn x) (((fd x).toNat : ℕ) : ℤ) by
        rw [show ((fd x).toNat : ℤ) = fd x by omega]]
      simp only [h0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2]
      rfl

private lemma ptRatAdd [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x + g x) :=
  (ptRatDivInt
    (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
      (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_add_int)
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [add_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]
private lemma ptRatSub [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x - g x) :=
  (ptRatDivInt
    (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
      (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_sub_int)
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [sub_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]
private lemma ptRatMul [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x * g x) :=
  (ptRatDivInt (ptZMul (hf.comp ptRatNumS) (hg.comp ptRatNumS))
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun _ ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
private lemma ptRatDiv [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x / g x) :=
  (ptRatDivInt (ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ))
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatNumS))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      by_cases hgn : (g x).num = 0
      · rw [hgn, show g x = 0 by rw [← Rat.num_div_den (g x), hgn]; simp]; simp
      · conv_rhs => rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x)]
        rw [div_div_div_eq, mul_comm ((f x).den : ℚ) ((g x).num : ℚ)]
private lemma ptRatInv [Finite αΓ] {f : α → ℚ} (hf : PT ea encRat f) :
    PT ea encRat (fun x ↦ (f x)⁻¹) := (ptRatDiv (pconst (1 : ℚ)) hf).of_eq fun _ ↦ by simp
private lemma ptRatNeg [Finite αΓ] {f : α → ℚ} (hf : PT ea encRat f) :
    PT ea encRat (fun x ↦ -f x) := (ptRatSub (pconst (0 : ℚ)) hf).of_eq fun _ ↦ by simp
private lemma ptRatNatCast : PT encNat encRat (fun n : ℕ ↦ (n : ℚ)) :=
  (ptRatDivInt (ptNatToBin.comp computableInPolyTime_natCast_int) (pconst (1 : ℤ))).of_eq
    fun _ ↦ by simp
private lemma ptRatIntCastS : PT encodeSignedBinaryInt encRat (fun z : ℤ ↦ (z : ℚ)) :=
  (ptRatDivInt (computableInPolyTime_id encodeSignedBinaryInt) (pconst (1 : ℤ))).of_eq
    fun _ ↦ by simp
private lemma ptRatFloorS : PT encRat encodeSignedBinaryInt Rat.floor :=
  ((ptRatNumS.prodMk ptRatDenZ).comp computableInPolyTime_ediv_int).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    have hden : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    refine ((Int.floor_eq_iff (R := ℚ)).mpr ⟨?_, ?_⟩).symm
    · conv_rhs => rw [← Rat.num_div_den q]
      rw [le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      exact_mod_cast Int.ediv_mul_le q.num hden.ne'
    · conv_lhs => rw [← Rat.num_div_den q]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      have h1 : (q.den : ℤ) * q.num.ediv (q.den : ℤ) + q.num.emod (q.den : ℤ) = q.num :=
        Int.mul_ediv_add_emod q.num (q.den : ℤ)
      have h2 : q.num.emod (q.den : ℤ) < (q.den : ℤ) := Int.emod_lt_of_pos q.num hden
      exact_mod_cast (by nlinarith : q.num < (q.num.ediv (q.den : ℤ) + 1) * (q.den : ℤ))
private lemma ptRatLe {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encBool (fun x ↦ decide (f x ≤ g x)) :=
  ptEncOfBool ((((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
    (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_le_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, decide_eq_decide]
      have hiff := div_le_div_iff₀ (a := ((f x).num : ℚ)) (c := ((g x).num : ℚ))
        (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)
      rw [Rat.num_div_den, Rat.num_div_den] at hiff; rw [hiff]; exact_mod_cast Iff.rfl)
private lemma ptRatLt {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encBool (fun x ↦ decide (f x < g x)) :=
  ptEncOfBool ((((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
    (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_lt_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, decide_eq_decide]
      have hiff := div_lt_div_iff₀ (a := ((f x).num : ℚ)) (c := ((g x).num : ℚ))
        (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)
      rw [Rat.num_div_den, Rat.num_div_den] at hiff; rw [hiff]; exact_mod_cast Iff.rfl)
private lemma ptRatEq {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encBool (fun x ↦ decide (f x = g x)) :=
  ptEncOfBool (((((hf.comp ptRatNumS).prodMk (hg.comp ptRatNumS)).comp
      computableInPolyTime_eq_int).and
    (((hf.comp ptRatDenB).prodMk (hg.comp ptRatDenB)).comp
      computableInPolyTime_eq_nat_binary)).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]
    by_cases h : f x = g x
    · simp [h]
    · have hne : ¬((f x).num = (g x).num ∧ (f x).den = (g x).den) :=
        fun ⟨h1, h2⟩ ↦ h (Rat.ext h1 h2)
      simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto)

private def decRat (w : List Bool) : ℚ :=
  Rat.divInt (decIntBin (rawExtractBits w 0))
    ((ofBinaryBits (w.drop (2 * (rawExtractBits w 0).length + 2)) : ℕ) : ℤ)

private lemma decRat_encRat (q : ℚ) : decRat (encRat q) = q := by
  have h1 : rawExtractBits (encRat q) 0 = encIntBin q.num := by
    simpa [encRat_apply, encPair_apply] using
      rawExtractBits_frameBits_zero (encIntBin q.num) (encNat q.den)
  have h2 : (encRat q).drop (2 * (encIntBin q.num).length + 2) = encNat q.den := by
    simp [encRat_apply, encPair_apply, ← length_frameBits]
  simp only [decRat, h1, h2, decIntBin_encIntBin, encNat_apply, ofBinaryBits_bits,
    Rat.divInt_eq_div]
  exact_mod_cast Rat.num_div_den q

private lemma ptDecRat : PT RawB encRat decRat :=
  ptRatDivInt (ptRawPairFst.comp ptDecIntSigned)
    ((ptRawPairSnd.comp computableInPolyTime_ofBinaryBits).comp computableInPolyTime_natCast_int)

/-! ### 0b. List and Option bridges (`encList` ↔ `encodeFramedBoolLists`) -/

private def unframeListStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD p.1.2 false
  let s0 := p.2.getD 0 false
  let s1 := p.2.getD 1 false
  let s2 := p.2.getD 2 false
  let acc := p.2.drop 3
  if s0 then p.2
  else if !s1 && !s2 then
    if b then false :: false :: true :: acc else true :: false :: false :: acc
  else if !s1 && s2 then
    if b then false :: true :: false :: true :: acc else false :: true :: true :: false :: acc
  else if s1 && !s2 then false :: false :: true :: b :: acc
  else false :: false :: false :: b :: acc

private lemma length_iterUnary_unframeListStep (w : List Bool) (k : ℕ) :
    (iterUnary unframeListStep (fun _ ↦ [false, false, false]) w k).length ≤ k + 3 := by
  induction k with
  | zero => rw [iterUnary_zero]; decide
  | succ k ih =>
      rw [iterUnary_succ]
      set s := iterUnary unframeListStep (fun _ ↦ [false, false, false]) w k
      dsimp only [unframeListStep]
      have hdrop : (s.drop 3).length = s.length - 3 := List.length_drop
      split_ifs <;> (try simp only [List.length_cons, hdrop]) <;> omega

private lemma iterUnary_unframeListStep_shift (u v init : List Bool) (k : ℕ) :
    iterUnary unframeListStep (fun _ ↦ init) (u ++ v) (u.length + k) =
      iterUnary unframeListStep
        (fun _ ↦ iterUnary unframeListStep (fun _ ↦ init) u u.length) v k := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, iterUnary_zero]
      have hpre : ∀ j ≤ u.length,
          iterUnary unframeListStep (fun _ ↦ init) (u ++ v) j =
            iterUnary unframeListStep (fun _ ↦ init) u j := by
        intro j hj
        induction j with
        | zero => rw [iterUnary_zero, iterUnary_zero]
        | succ j ihj =>
            rw [iterUnary_succ, iterUnary_succ, ihj (by omega)]
            have hg : (u ++ v).getD j false = u.getD j false :=
              List.getD_append u v false j (by omega)
            simp only [unframeListStep, hg]
      exact hpre u.length le_rfl
  | succ k ih =>
      rw [← Nat.add_assoc, iterUnary_succ, iterUnary_succ, ih]
      have hg : (u ++ v).getD (u.length + k) false = v.getD k false := by
        rw [List.getD_append_right u v false (u.length + k) (Nat.le_add_right u.length k),
          Nat.add_sub_cancel_left]
      simp only [unframeListStep, hg]

private lemma iterUnary_unframeListStep_frame (bs acc : List Bool) :
    iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) (frameBits bs)
        (frameBits bs).length =
      false :: false :: false :: ((frameBits bs).reverse ++ acc) := by
  induction bs generalizing acc with
  | nil =>
      change iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) [false, false] 2 = _
      simp [iterUnary_succ, iterUnary_zero, unframeListStep, frameBits]
  | cons b bs ih =>
      have hsplit : frameBits (b :: bs) = [true, b] ++ frameBits bs := rfl
      rw [hsplit, List.length_append, iterUnary_unframeListStep_shift]
      have h2 : iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) [true, b] 2 =
          false :: false :: true :: b :: true :: acc := by
        simp [iterUnary_succ, iterUnary_zero, unframeListStep]
      rw [show ([true, b] : List Bool).length = 2 from rfl, h2, ih]
      simp

private lemma iterUnary_unframeListStep_encList (e : α ↪ List Bool) (xs : List α)
    (acc : List Bool) :
    iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) (encList e xs)
        (encList e xs).length =
      true :: false :: false :: ((encodeFramedBoolLists (xs.map e)).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rw [encList_nil]; simp [iterUnary_succ, iterUnary_zero, unframeListStep]
  | cons a as ih =>
      rw [encList_cons]
      have hsplit : true :: frameBits (e a) ++ encList e as =
          ([true] ++ frameBits (e a)) ++ encList e as := by simp
      rw [hsplit, List.length_append, iterUnary_unframeListStep_shift,
        List.length_append, iterUnary_unframeListStep_shift]
      have h1 : iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) [true] 1 =
          false :: false :: true :: acc := by
        simp [iterUnary_succ, iterUnary_zero, unframeListStep]
      rw [show ([true] : List Bool).length = 1 from rfl, h1, iterUnary_unframeListStep_frame, ih]
      simp [encodeFramedBoolLists_cons, frameBits_eq_flatMap, List.reverse_append,
        List.append_assoc]

private def unframeListRaw (w : List Bool) : List Bool :=
  ((iterUnary unframeListStep (fun _ ↦ [false, false, false]) w w.length).drop 3).reverse
private lemma unframeListRaw_encList (e : α ↪ List Bool) (xs : List α) :
    unframeListRaw (encList e xs) = encodeFramedBoolLists (xs.map e) := by
  dsimp [unframeListRaw]; rw [iterUnary_unframeListStep_encList]; simp
private lemma encList_eq_flatMap (e : α ↪ List Bool) (xs : List α) :
    encList e xs = (xs.flatMap fun a ↦ true :: frameBits (e a)) ++ [false] := by
  induction xs with
  | nil => simp [encList_nil]
  | cons a as ih => simp [encList_cons, ih, List.append_assoc]
private lemma ptUnframeListRaw : PT RawB RawB unframeListRaw := by
  have hstep : PT (PL (PL RawB U1) RawB) RawB unframeListStep := by
    let pc := @polyTime_list_cons _ _ (PL (PL RawB U1) RawB)
    have h1 : PT (PL (PL RawB U1) RawB) (PL RawB U1) Prod.fst := pfst
    have hS : PT (PL (PL RawB U1) RawB) RawB Prod.snd := psnd
    have hb := pget_d (h1.comp pfst) (h1.comp psnd)
    have hs0 := pget_d hS (pconst 0); have hs1 := pget_d hS (pconst 1)
    have hs2 := pget_d hS (pconst 2); have hacc := polyTime_list_drop hS (pconst 3)
    have hb1 := pite hb (pc (pconst false) (pc (pconst false) (pc (pconst true) hacc)))
      (pc (pconst true) (pc (pconst false) (pc (pconst false) hacc)))
    have hb2 := pite hb
      (pc (pconst false) (pc (pconst true) (pc (pconst false) (pc (pconst true) hacc))))
      (pc (pconst false) (pc (pconst true) (pc (pconst true) (pc (pconst false) hacc))))
    have hb3 := pc (pconst false) (pc (pconst false) (pc (pconst true) (pc hb hacc)))
    have hb4 := pc (pconst false) (pc (pconst false) (pc (pconst false) (pc hb hacc)))
    exact (pite hs0 hS (pite (hs1.not.and hs2.not) hb1
      (pite (hs1.not.and hs2) hb2 (pite (hs1.and hs2.not) hb3 hb4)))).of_eq fun _ ↦ rfl
  have hiter := ComputableInPolyTime.iterate_unary (ea := RawB)
    (plen (computableInPolyTime_id RawB)) (pconst [false, false, false]) hstep
    (Polynomial.X + Polynomial.C 3) fun w j hj ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, RawB, id_eq] at hj ⊢
      exact (length_iterUnary_unframeListStep w j).trans (by omega)
  exact (polyTime_list_drop hiter (pconst 3)).comp computableInPolyTime_list_reverse

private lemma ptListToFramed (e : α ↪ List Bool) :
    PT (encList e) (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) id :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := encList e) (fun _ ↦ rfl)).comp
    ptUnframeListRaw) fun xs ↦ (unframeListRaw_encList e xs).symm

private lemma ptFramedToList (e : α ↪ List Bool) :
    PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) (encList e) id := by
  have hlen : PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1 List.length :=
    (reenc computableInPolyTime_framedBoolLists_length (List.map e)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun xs ↦ by simp
  have hget : PT (PL (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1) RawB
      (fun p ↦ (p.1.map e).getD p.2 []) :=
    reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
      (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl)
  have hfm := hlen.build_flatMap_bool (polyTime_list_cons (pconst true) (hget.comp ptFrameBits))
  refine ofEnc (polyTime_list_append hfm (pconst [false])) fun xs ↦ ?_
  rw [encList_eq_flatMap]; congr 1
  have hrange : (List.range xs.length).flatMap (fun i ↦ true :: frameBits ((xs.map e).getD i [])) =
      xs.flatMap fun a ↦ true :: frameBits (e a) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa [Function.comp_def] using ih
  exact hrange.symm

private lemma ptListLength (e : α ↪ List Bool) : PT (encList e) U1 List.length :=
  (ptListToFramed e).comp ((reenc computableInPolyTime_framedBoolLists_length (List.map e)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun _ ↦ by simp)

private lemma ptListGetD (e : α ↪ List Bool) (d : α) :
    PT (PL (encList e) U1) e (fun p ↦ p.1.getD p.2 d) := by
  have hraw : PT (PL (encList e) U1) RawB (fun p ↦ (p.1.map e).getD p.2 []) :=
    ((pfst.comp (ptListToFramed e)).prodMk psnd).comp
      (reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
        (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl))
  refine ofEnc (pite (plt psnd (pfst.comp (ptListLength e))) hraw (pconst (e d))) fun p ↦ ?_
  by_cases hi : p.2 < p.1.length
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

private lemma ptListBuildRange {n : α → ℕ} {f : α × ℕ → β}
    (hn : PT ea U1 n) (hf : PT (PL ea U1) eB f) :
    PT ea (encList eB) (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i)) :=
  (ofEnc (ec := fun xs : List β ↦ encodeFramedBoolLists (xs.map eB))
    (computableInPolyTime_framedBoolLists_build hn (ptToRaw hf)) fun _ ↦ by
      simp [List.map_map, Function.comp_def]).comp (ptFramedToList eB)

private lemma ptListMap [Finite αΓ] {l : α → List β} {f : α × β → γ} (d : β)
    (hl : PT ea (encList eB) l) (hf : PT (PL ea eB) eC f) :
    PT ea (encList eC) (fun x ↦ (l x).map fun b ↦ f (x, b)) :=
  (ptListBuildRange (hl.comp (ptListLength eB))
    ((pfst.prodMk (((pfst.comp hl).prodMk psnd).comp (ptListGetD eB d))).comp hf)).of_eq fun x ↦ by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < (l x).length := by simpa using hi
      simp [hi', List.getD_eq_getElem?_getD]

private lemma ptListReplicate [Finite αΓ] {n : α → ℕ} {v : α → β}
    (hn : PT ea U1 n) (hv : PT ea eB v) :
    PT ea (encList eB) (fun x ↦ List.replicate (n x) (v x)) :=
  (ptListBuildRange hn (pfst.comp hv)).of_eq fun x ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma ptListAll [Finite αΓ] {l : α → List β} {p : α × β → Bool} (d : β)
    (hl : PT ea (encList eB) l) (hp : PT (PL ea eB) encBool p) :
    PT ea encBool (fun x ↦ (l x).all fun b ↦ p (x, b)) := by
  have hpred : PT (PL ea U1) encodeBool (fun q ↦ p (q.1, (l q.1).getD q.2 d)) :=
    ptBoolOfEnc ((pfst.prodMk (((pfst.comp hl).prodMk psnd).comp (ptListGetD eB d))).comp hp)
  exact ptEncOfBool (((hl.comp (ptListLength eB)).forall_lt hpred).of_eq fun x ↦ by
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h b hb ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h i hi,
      fun h i hi ↦ by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
        h _ (List.getElem_mem hi)⟩)

private def decList (dec : List Bool → β) (w : List Bool) : List β :=
  let fr := unframeListRaw w
  (List.range (rawDelimCount fr (fr.length / 2))).map fun i ↦ dec (rawExtractBits fr i)

private lemma decList_encList (e : β ↪ List Bool) (dec : List Bool → β)
    (hdec : ∀ b, dec (e b) = b) (xs : List β) : decList dec (encList e xs) = xs := by
  dsimp only [decList]; rw [unframeListRaw_encList]
  have hlen : rawDelimCount (encodeFramedBoolLists (xs.map e))
      ((encodeFramedBoolLists (xs.map e)).length / 2) = xs.length := by
    simpa [rawDelimCount_def, framedDelimCount_def] using
      framedDelimCount_encodeFramedBoolLists_half_len (xs.map e)
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < xs.length := by simpa using hi
  have hget : rawExtractBits (encodeFramedBoolLists (xs.map e)) i = e xs[i] := by
    simpa [rawExtractBits_def, rawDelimCount_def, framedDelimCount_def,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      framedGetD_encodeFramedBoolLists (xs.map e) i
  simp [hget, hdec]

private lemma ptDecList (e : β ↪ List Bool) (dec : List Bool → β) (hpt : PT RawB e dec) :
    PT RawB (encList e) (decList dec) :=
  ptListBuildRange
    ((ptUnframeListRaw.prodMk (pdiv (plen ptUnframeListRaw) (pconst 2))).comp
      computableInPolyTime_rawDelimCount)
    ((((pfst.comp ptUnframeListRaw).prodMk psnd).comp computableInPolyTime_rawExtractBits).comp hpt)

private lemma ptOptionSome (e : β ↪ List Bool) : PT e (encOption e) some :=
  ofEnc (polyTime_list_cons (pconst true) (ptToRaw (computableInPolyTime_id e))) fun _ ↦ rfl

private lemma ptOptionElim [Finite αΓ] {f : α → Option β} {gNone : α → γ} {gSome : α × β → γ}
    (d : β) (hf : PT ea (encOption eB) f) (hNone : PT ea eC gNone)
    (hSome : PT (PL ea eB) eC gSome) :
    PT ea eC (fun x ↦ match f x with | none => gNone x | some b => gSome (x, b)) := by
  have hraw := ptToRaw hf
  have hisSome := hraw.comp computableInPolyTime_list_headD
  have hval : PT ea eB (fun x ↦ (f x).getD d) :=
    ofEnc (pite hisSome (hraw.comp computableInPolyTime_list_tail) (pconst (eB d))) fun x ↦ by
      cases h : f x <;> simp [h, encOption_none, encOption_some]
  exact (pite hisSome (((computableInPolyTime_id ea).prodMk hval).comp hSome) hNone).of_eq
    fun x ↦ by cases h : f x <;> simp [h, encOption_none, encOption_some]

private def decOption (dec : List Bool → β) (w : List Bool) : Option β :=
  if w.headD false then some (dec w.tail) else none
private lemma decOption_encOption (e : β ↪ List Bool) (dec : List Bool → β)
    (hdec : ∀ b, dec (e b) = b) (o : Option β) : decOption dec (encOption e o) = o := by
  cases o <;> simp [decOption, encOption_none, encOption_some, hdec]
private lemma ptDecOption (e : β ↪ List Bool) (dec : List Bool → β) (hpt : PT RawB e dec) :
    PT RawB (encOption e) (decOption dec) :=
  pite computableInPolyTime_list_headD
    ((computableInPolyTime_list_tail.comp hpt).comp (ptOptionSome e)) (pconst none)

/-! ### 0c. `Params` and `State` extractors, constructors, and total state decoder -/

private abbrev paramsTuple (p : Params) := (p.dim, p.precP, p.precS, p.numSteps, p.entryBound)
private abbrev stateTuple (s : State) := (s.shape, s.center, s.found)
private lemma ptParamsDim : PT encParams encUnary Params.dim :=
  reenc (ptPairFst encUnary _) paramsTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptParamsPrecP : PT encParams encUnary Params.precP :=
  reenc ((ptPairSnd encUnary _).comp (ptPairFst encUnary _)) paramsTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptParamsPrecS : PT encParams encUnary Params.precS :=
  reenc (((ptPairSnd encUnary _).comp (ptPairSnd encUnary _)).comp (ptPairFst encUnary _))
    paramsTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptParamsNumSteps : PT encParams encUnary Params.numSteps :=
  reenc ((((ptPairSnd encUnary _).comp (ptPairSnd encUnary _)).comp (ptPairSnd encUnary _)).comp
    (ptPairFst encUnary encNat)) paramsTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptParamsEntryBound : PT encParams encNat Params.entryBound :=
  reenc ((((ptPairSnd encUnary _).comp (ptPairSnd encUnary _)).comp (ptPairSnd encUnary _)).comp
    (ptPairSnd encUnary encNat)) paramsTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptParamsMk {d p s N M : α → ℕ}
    (hd : PT ea encUnary d) (hp : PT ea encUnary p) (hs : PT ea encUnary s)
    (hN : PT ea encUnary N) (hM : PT ea encNat M) :
    PT ea encParams (fun x ↦ ⟨d x, p x, s x, N x, M x⟩) :=
  ofEnc (ptPairMk hd (ptPairMk hp (ptPairMk hs (ptPairMk hN hM)))) fun _ ↦ rfl
private lemma ptStateShape : PT encState (encList (encList encRat)) State.shape :=
  reenc (ptPairFst (encList (encList encRat)) _) stateTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptStateCenter : PT encState (encList encRat) State.center :=
  reenc ((ptPairSnd (encList (encList encRat)) _).comp (ptPairFst (encList encRat) _))
    stateTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptStateFound : PT encState (encOption (encList encRat)) State.found :=
  reenc ((ptPairSnd (encList (encList encRat)) _).comp (ptPairSnd (encList encRat) _))
    stateTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma ptStateMk {sh : α → List (List ℚ)} {ct : α → List ℚ} {fd : α → Option (List ℚ)}
    (hsh : PT ea (encList (encList encRat)) sh) (hct : PT ea (encList encRat) ct)
    (hfd : PT ea (encOption (encList encRat)) fd) :
    PT ea encState (fun x ↦ ⟨sh x, ct x, fd x⟩) :=
  ofEnc (ptPairMk hsh (ptPairMk hct hfd)) fun _ ↦ rfl

private def decState (w : List Bool) : State :=
  let wShape := rawExtractBits w 0
  let wRest := w.drop (2 * wShape.length + 2)
  let wCenter := rawExtractBits wRest 0
  let wFound := wRest.drop (2 * wCenter.length + 2)
  ⟨decList (decList decRat) wShape, decList decRat wCenter, decOption (decList decRat) wFound⟩

private lemma decState_encState (st : State) : decState (encState st) = st := by
  have hsh : rawExtractBits (encState st) 0 = encList (encList encRat) st.shape := by
    simpa [encState_apply, encPair_apply] using
      rawExtractBits_frameBits_zero (encList (encList encRat) st.shape)
        (encPair (encList encRat) (encOption (encList encRat)) (st.center, st.found))
  have hrest : (encState st).drop (2 * (encList (encList encRat) st.shape).length + 2) =
      encPair (encList encRat) (encOption (encList encRat)) (st.center, st.found) := by
    simp [encState_apply, encPair_apply, ← length_frameBits]
  have hct : rawExtractBits (encPair (encList encRat) (encOption (encList encRat))
      (st.center, st.found)) 0 = encList encRat st.center := by
    simpa [encPair_apply] using
      rawExtractBits_frameBits_zero (encList encRat st.center) (encOption (encList encRat) st.found)
  have hfd : (encPair (encList encRat) (encOption (encList encRat)) (st.center, st.found)).drop
      (2 * (encList encRat st.center).length + 2) = encOption (encList encRat) st.found := by
    simp [encPair_apply, ← length_frameBits]
  have hdRatList : ∀ l : List ℚ, decList decRat (encList encRat l) = l :=
    decList_encList encRat decRat decRat_encRat
  dsimp only [decState]
  rw [hsh, hrest, hct, hfd, decList_encList (encList encRat) (decList decRat) hdRatList,
    hdRatList, decOption_encOption (encList encRat) (decList decRat) hdRatList]

private lemma ptDecState : PT RawB encState decState := by
  have hRL := ptDecList encRat decRat ptDecRat
  exact ptStateMk (ptRawPairFst.comp (ptDecList (encList encRat) (decList decRat) hRL))
    ((ptRawPairSnd.comp ptRawPairFst).comp hRL)
    ((ptRawPairSnd.comp ptRawPairSnd).comp (ptDecOption (encList encRat) (decList decRat) hRL))

end PolyToolkit

/-! ### 1. List-level rational arithmetic certificates -/

/-- Summation of a list of rationals is computable in polynomial time. -/
theorem computableInPolyTime_qSum : MultiTapePolyTime qSum (encList encRat) encRat := by
  let step : (List ℚ × ℕ) × List Bool → List Bool :=
    fun p ↦ encRat (decRat p.2 + p.1.1.getD p.1.2 0)
  have hstep : PT (PL (PL (encList encRat) U1) RawB) RawB step :=
    ptToRaw (ptRatAdd (psnd.comp ptDecRat) (pfst.comp (ptListGetD encRat 0)))
  have hiter_eq : ∀ (l : List ℚ) (k : ℕ), k ≤ l.length →
      iterUnary step (fun _ ↦ encRat 0) l k = encRat ((l.take k).foldl (· + ·) 0) := by
    intro l k hk
    induction k with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih =>
        rw [iterUnary_succ, ih (by omega)]
        dsimp only [step]
        rw [decRat_encRat, List.take_add_one, List.getElem?_eq_getElem (by omega),
          Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hiter := ComputableInPolyTime.iterate_unary (ea := encList encRat)
    (ptListLength encRat) (pconst (encRat 0)) hstep
    (Polynomial.C 7 * Polynomial.X + Polynomial.C 8) fun l j hj ↦ by
      rw [hiter_eq l j hj]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 := length_encRat_foldl_add_le (l.take j)
      have h2 := length_encList_sublist encRat (List.take_sublist j l)
      omega
  exact ofEnc hiter fun l ↦ by rw [hiter_eq l l.length le_rfl, List.take_length]; rfl

theorem computableInPolyTime_qSum' {α : Type} {encIn : α ↪ List Bool} {f : α → List ℚ}
    (hf : MultiTapePolyTime f encIn (encList encRat)) :
    MultiTapePolyTime (fun x => qSum (f x)) encIn encRat :=
  hf.comp computableInPolyTime_qSum

/-- Dot product of list-encoded rational vectors of unary length `d` is polynomial-time. -/
theorem computableInPolyTime_qDot {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {u v : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hu : MultiTapePolyTime u encIn (encList encRat))
    (hv : MultiTapePolyTime v encIn (encList encRat)) :
    MultiTapePolyTime (fun x => qDot (d x) (u x) (v x)) encIn encRat :=
  computableInPolyTime_qSum' <| ptListBuildRange (ptToU1 hd)
    (ptRatMul (((pfst.comp hu).prodMk psnd).comp (ptListGetD encRat 0))
      (((pfst.comp hv).prodMk psnd).comp (ptListGetD encRat 0)))

private lemma ptQDot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {d : α → ℕ} {u v : α → List ℚ}
    (hd : PT ea encUnary d) (hu : PT ea (encList encRat) u) (hv : PT ea (encList encRat) v) :
    PT ea encRat (fun x ↦ qDot (d x) (u x) (v x)) :=
  (ptListBuildRange (ptToU1 hd)
    (ptRatMul (((pfst.comp hu).prodMk psnd).comp (ptListGetD encRat 0))
      (((pfst.comp hv).prodMk psnd).comp (ptListGetD encRat 0)))).comp computableInPolyTime_qSum

/-- Matrix-vector product `qMulVec` is polynomial-time. -/
theorem computableInPolyTime_qMulVec {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {A : α → List (List ℚ)} {v : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hA : MultiTapePolyTime A encIn (encList (encList encRat)))
    (hv : MultiTapePolyTime v encIn (encList encRat)) :
    MultiTapePolyTime (fun x => qMulVec (d x) (A x) (v x)) encIn (encList encRat) :=
  ptListBuildRange (ptToU1 hd)
    (ptQDot (pfst.comp hd)
      (((pfst.comp hA).prodMk psnd).comp (ptListGetD (encList encRat) []))
      (pfst.comp hv))

private lemma ptQRound {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {p : α → ℕ} {q : α → ℚ} (hp : PT ea encUnary p) (hq : PT ea encRat q) :
    PT ea encRat (fun x ↦ qRound (p x) (q x)) := by
  have h2pq : PT ea encRat (fun x => ((2 ^ (p x) : ℕ) : ℚ)) :=
    (hp.comp ptTwoPow).comp ptRatNatCast
  exact (ptRatDiv (((ptRatMul hq h2pq).comp ptRatFloorS).comp ptRatIntCastS) h2pq).of_eq fun x ↦ by
    rw [qRound_eq_div]; rfl

/-- Dyadic rounding `qRound` (unary precision `p`) is polynomial-time. -/
theorem computableInPolyTime_qRound {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {q : α → ℚ}
    (hp : MultiTapePolyTime p encIn encUnary)
    (hq : MultiTapePolyTime q encIn encRat) :
    MultiTapePolyTime (fun x => qRound (p x) (q x)) encIn encRat :=
  ptQRound hp hq

/-- Rational ceiling square root `qCeilSqrt` (unary precision `s`) is polynomial-time. -/
theorem computableInPolyTime_qCeilSqrt {α : Type} {encIn : α ↪ List Bool}
    {s : α → ℕ} {τ : α → ℚ}
    (hs : MultiTapePolyTime s encIn encUnary)
    (hτ : MultiTapePolyTime τ encIn encRat) :
    MultiTapePolyTime (fun x => qCeilSqrt (s x) (τ x)) encIn encRat := by
  have hPq : PT encIn encRat (fun x => ((2 ^ (2 * s x) : ℕ) : ℚ)) :=
    ((ptUnaryMul (pconst 2) hs).comp ptTwoPow).comp ptRatNatCast
  have hm : PT encIn encNat
      (fun x => Int.toNat (Rat.floor (τ x * ((2 ^ (2 * s x) : ℕ) : ℚ))) + 1) :=
    ptBinAdd ((((ptRatMul hτ hPq).comp ptRatFloorS).comp computableInPolyTime_toNat_int).comp
      ptBinToNat) (pconst 1)
  exact ptRatDiv ((ptBinCeilSqrt hm).comp ptRatNatCast) ((hs.comp ptTwoPow).comp ptRatNatCast)

/-- Cut normalization `qNormalizeCut` is polynomial-time. -/
theorem computableInPolyTime_qNormalizeCut {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {a : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (ha : MultiTapePolyTime a encIn (encList encRat)) :
    MultiTapePolyTime (fun x => qNormalizeCut (d x) (a x)) encIn (encList encRat) := by
  let stepMax : List ℚ → ℚ → ℕ → ℚ := fun al acc i =>
    let v := al.getD i 0
    let av := if v < 0 then -v else v
    if acc < av then av else acc
  have hm_poly : PT encIn encRat (fun x => (List.range (d x)).foldl (stepMax (a x)) 0) := by
    let rawStep : (α × ℕ) × List Bool → List Bool :=
      fun p ↦ encRat (stepMax (a p.1.1) (decRat p.2) p.1.2)
    have hstep : PT (PL (PL encIn U1) RawB) RawB rawStep := by
      have hget : PT (PL (PL encIn U1) RawB) encRat (fun p ↦ (a p.1.1).getD p.1.2 0) :=
        (((pfst.comp pfst).comp ha).prodMk (pfst.comp psnd)).comp (ptListGetD encRat 0)
      have hav : PT (PL (PL encIn U1) RawB) encRat
          (fun p ↦ let v := (a p.1.1).getD p.1.2 0; if v < 0 then -v else v) :=
        (ptIte (ptRatLt hget (pconst 0)) (ptRatNeg hget) hget).of_eq fun _ ↦ by simp
      have hacc : PT (PL (PL encIn U1) RawB) encRat (fun p ↦ decRat p.2) := psnd.comp ptDecRat
      exact ptToRaw ((ptIte (ptRatLt hacc hav) hav hacc).of_eq fun _ ↦ by simp [stepMax])
    have hiter_eq : ∀ x k, iterUnary rawStep (fun _ ↦ encRat 0) x k =
        encRat ((List.range k).foldl (stepMax (a x)) 0) := fun x k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; simp
      | succ k ih =>
          rw [iterUnary_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons,
            List.foldl_nil]; dsimp only [rawStep]; rw [decRat_encRat]
    obtain ⟨Ba, hBa⟩ := ha.exists_output_length_poly
    have hiter := ComputableInPolyTime.iterate_unary (ea := encIn)
      (ptToU1 hd) (pconst (encRat 0)) hstep (Ba + Polynomial.C 8) fun x i _ ↦ by
        rw [hiter_eq]
        have hinv : ∀ (l : List ℕ),
            let r := l.foldl (stepMax (a x)) 0
            r = 0 ∨ ∃ q ∈ a x, r = q ∨ r = -q := by
          intro l
          induction l using List.reverseRecOn with
          | nil => left; rfl
          | append_singleton l j ih =>
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              set prev := l.foldl (stepMax (a x)) 0
              set v := (a x).getD j 0
              have hsm : stepMax (a x) prev j =
                  if prev < (if v < 0 then -v else v) then (if v < 0 then -v else v) else prev :=
                rfl
              rw [hsm]
              by_cases hcmp : prev < (if v < 0 then -v else v)
              · simp only [hcmp, ↓reduceIte]
                by_cases hj : j < (a x).length
                · have hmem : v ∈ a x := by
                    dsimp only [v]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact List.getElem_mem hj
                  by_cases hv : v < 0
                  · exact Or.inr ⟨v, hmem, Or.inr (by simp [hv])⟩
                  · exact Or.inr ⟨v, hmem, Or.inl (by simp [hv])⟩
                · have hv0 : v = 0 := by
                    dsimp only [v]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                      Option.getD_none]
                  left; simp [hv0]
              · simp only [hcmp, ↓reduceIte]; exact ih
        have hBa_x := hBa x
        simp only [Polynomial.eval_add, Polynomial.eval_C]
        rcases hinv (List.range i) with h0 | ⟨q, hq, hq_eq | hq_eq⟩
        · rw [h0]; have : (encRat 0).length ≤ 8 := by decide
          omega
        · rw [hq_eq]; exact (length_encList_elem_le encRat (a x) hq).trans (by omega)
        · rw [hq_eq]
          have := length_encRat_neg_le q
          have := length_encList_elem_le encRat (a x) hq
          omega
    exact ofEnc hiter fun x ↦ (hiter_eq x (d x)).symm
  exact (ptIte (ptRatEq hm_poly (pconst 0))
    (ptListReplicate (ptToU1 hd) (pconst 0))
    (ptListBuildRange (ptToU1 hd)
      (ptRatDiv (((pfst.comp ha).prodMk psnd).comp (ptListGetD encRat 0))
        (pfst.comp hm_poly)))).of_eq fun _ ↦ by
      simp only [stepMax, decide_eq_true_eq]; rfl

private lemma ptMatEntry {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {d : α → ℕ} {f : α → ℕ → ℕ → ℚ}
    (hd : PT ea encUnary d)
    (hf : PT (PL (PL ea U1) U1) encRat (fun q ↦ f q.1.1 q.1.2 q.2)) :
    PT ea (encList (encList encRat))
      (fun x => (List.range (d x)).map fun i => (List.range (d x)).map fun j => f x i j) :=
  ptListBuildRange (ptToU1 hd) (ptListBuildRange (ptToU1 (pfst.comp hd)) hf)

/-- Symmetric dyadic rounding + diagonal shift `qSymRoundAddDiag` is polynomial-time. -/
theorem computableInPolyTime_qSymRoundAddDiag {α : Type} {encIn : α ↪ List Bool}
    {d p : α → ℕ} {M : α → List (List ℚ)}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hp : MultiTapePolyTime p encIn encUnary)
    (hM : MultiTapePolyTime M encIn (encList (encList encRat))) :
    MultiTapePolyTime (fun x => qSymRoundAddDiag (d x) (p x) (M x))
      encIn (encList (encList encRat)) := by
  have hpad : PT encIn encRat (fun x => ((d x : ℚ) / ((2 ^ (p x) : ℕ) : ℚ))) :=
    ptRatDiv ((hd.comp ptUnaryToBin).comp ptRatNatCast) ((hp.comp ptTwoPow).comp ptRatNatCast)
  refine ptMatEntry hd ?_
  have hX : PT (PL (PL encIn U1) U1) encIn (fun q ↦ q.1.1) := pfst.comp pfst
  have hI : PT (PL (PL encIn U1) U1) U1 (fun q ↦ q.1.2) := pfst.comp psnd
  have hJ : PT (PL (PL encIn U1) U1) U1 (fun q ↦ q.2) := psnd
  have hraw1 := ((((hX.comp hM).prodMk hI).comp (ptListGetD (encList encRat) [])).prodMk hJ).comp
    (ptListGetD encRat 0)
  have hraw2 := ((((hX.comp hM).prodMk hJ).comp (ptListGetD (encList encRat) [])).prodMk hI).comp
    (ptListGetD encRat 0)
  have hraw : PT (PL (PL encIn U1) U1) encRat
      (fun q ↦ if q.1.2 ≤ q.2 then ((M q.1.1).getD q.1.2 []).getD q.2 0
        else ((M q.1.1).getD q.2 []).getD q.1.2 0) :=
    (ptIte (ptEncOfBool (ple hI hJ)) hraw1 hraw2).of_eq fun _ ↦ by simp
  have hrnd := ptQRound (hX.comp hp) hraw
  exact (ptIte (ptEncOfBool (peq hI hJ)) (ptRatAdd hrnd (hX.comp hpad)) hrnd).of_eq fun _ ↦ by simp

/-- `rationalCutUpdate` is polynomial-time. -/
theorem computableInPolyTime_rationalCutUpdate {α : Type} {encIn : α ↪ List Bool}
    {d p s : α → ℕ} {A : α → List (List ℚ)} {c a : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hp : MultiTapePolyTime p encIn encUnary)
    (hs : MultiTapePolyTime s encIn encUnary)
    (hA : MultiTapePolyTime A encIn (encList (encList encRat)))
    (hc : MultiTapePolyTime c encIn (encList encRat))
    (ha : MultiTapePolyTime a encIn (encList encRat)) :
    MultiTapePolyTime (fun x => rationalCutUpdate (d x) (p x) (s x) (A x) (c x) (a x))
      encIn (encPair (encList (encList encRat)) (encList encRat)) := by
  let a' : α → List ℚ := fun x ↦ qNormalizeCut (d x) (a x)
  let Aa : α → List ℚ := fun x ↦ qMulVec (d x) (A x) (a' x)
  let uq : α → ℚ := fun x ↦ qCeilSqrt (s x) (qDot (d x) (a' x) (Aa x))
  let bq : α → List ℚ := fun x ↦ (List.range (d x)).map fun i ↦ (Aa x).getD i 0 / uq x
  have ha' : PT encIn (encList encRat) a' := computableInPolyTime_qNormalizeCut hd ha
  have hAa : PT encIn (encList encRat) Aa := computableInPolyTime_qMulVec hd hA ha'
  have huq : PT encIn encRat uq :=
    computableInPolyTime_qCeilSqrt hs (computableInPolyTime_qDot hd ha' hAa)
  have hbq : PT encIn (encList encRat) bq :=
    ptListBuildRange (ptToU1 hd)
      (ptRatDiv (((pfst.comp hAa).prodMk psnd).comp (ptListGetD encRat 0)) (pfst.comp huq))
  have hcHat : PT encIn (encList encRat)
      (fun x ↦ (List.range (d x)).map fun i ↦
        (c x).getD i 0 - (bq x).getD i 0 / ((d x + 1 : ℕ) : ℚ)) := by
    have hci := ((pfst.comp hc).prodMk psnd).comp (ptListGetD encRat 0)
    have hbqi := ((pfst.comp hbq).prodMk psnd).comp (ptListGetD encRat 0)
    have hd1q : PT (PL encIn U1) encRat (fun q ↦ ((d q.1 + 1 : ℕ) : ℚ)) :=
      ((ptUnaryAdd (pfst.comp hd) (pconst 1)).comp ptUnaryToBin).comp ptRatNatCast
    exact ptListBuildRange (ptToU1 hd) (ptRatSub hci (ptRatDiv hbqi hd1q))
  have hcq := ptListMap (0 : ℚ) hcHat (ptQRound (pfst.comp hp) psnd)
  have hd_bin : PT encIn encNat d := hd.comp ptUnaryToBin
  have hσ : PT encIn encRat (fun x ↦ (1 : ℚ) + 1 / ((8 * d x * (d x + 1) : ℕ) : ℚ)) :=
    ptRatAdd (pconst 1) (ptRatDiv (pconst 1)
      ((ptBinMul (ptBinMul (pconst 8) hd_bin) (ptBinAdd hd_bin (pconst 1))).comp ptRatNatCast))
  let Ahat : α → List (List ℚ) := fun x ↦
    if d x = 1 then
      (List.range (d x)).map fun i ↦ (List.range (d x)).map fun j ↦ ((A x).getD i []).getD j 0 / 4
    else
      let c1 : ℚ := ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)
      let c2 : ℚ := (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)
      (List.range (d x)).map fun i ↦ (List.range (d x)).map fun j ↦
        c1 * (((A x).getD i []).getD j 0 - c2 * ((bq x).getD i 0 * (bq x).getD j 0))
  have hAhat : PT encIn (encList (encList encRat)) Ahat := by
    have hbr1 : PT encIn (encList (encList encRat))
        (fun x ↦ (List.range (d x)).map fun i ↦
          (List.range (d x)).map fun j ↦ ((A x).getD i []).getD j 0 / 4) := by
      refine ptMatEntry hd ?_
      have hAij := (((((pfst.comp pfst).comp hA).prodMk (pfst.comp psnd)).comp
        (ptListGetD (encList encRat) [])).prodMk psnd).comp (ptListGetD encRat 0)
      exact ptRatDiv hAij (pconst 4)
    have hbr2 : PT encIn (encList (encList encRat))
        (fun x ↦
          let c1 : ℚ := ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)
          let c2 : ℚ := (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)
          (List.range (d x)).map fun i ↦ (List.range (d x)).map fun j ↦
            c1 * (((A x).getD i []).getD j 0 - c2 * ((bq x).getD i 0 * (bq x).getD j 0))) := by
      have hc1 := ptRatDiv ((ptBinMul hd_bin hd_bin).comp ptRatNatCast)
        ((ptBinSub (ptBinMul hd_bin hd_bin) (pconst 1)).comp ptRatNatCast)
      have hc2 := ptRatDiv (pconst 2) ((ptBinAdd hd_bin (pconst 1)).comp ptRatNatCast)
      refine ptMatEntry hd ?_
      have hX : PT (PL (PL encIn U1) U1) encIn (fun q ↦ q.1.1) := pfst.comp pfst
      have hI : PT (PL (PL encIn U1) U1) U1 (fun q ↦ q.1.2) := pfst.comp psnd
      have hAij := ((((hX.comp hA).prodMk hI).comp
        (ptListGetD (encList encRat) [])).prodMk psnd).comp (ptListGetD encRat 0)
      have hbi := ((hX.comp hbq).prodMk hI).comp (ptListGetD encRat 0)
      have hbj := ((hX.comp hbq).prodMk psnd).comp (ptListGetD encRat 0)
      exact ptRatMul (hX.comp hc1) (ptRatSub hAij (ptRatMul (hX.comp hc2) (ptRatMul hbi hbj)))
    exact (ptIte (ptUnaryEq hd (pconst 1)) hbr1 hbr2).of_eq fun _ ↦ by simp [Ahat]
  have hAsig : PT encIn (encList (encList encRat))
      (fun x ↦ (List.range (d x)).map fun i ↦ (List.range (d x)).map fun j ↦
        ((1 : ℚ) + 1 / ((8 * d x * (d x + 1) : ℕ) : ℚ)) * ((Ahat x).getD i []).getD j 0) := by
    refine ptMatEntry hd ?_
    have hX : PT (PL (PL encIn U1) U1) encIn (fun q ↦ q.1.1) := pfst.comp pfst
    have hEntry := ((((hX.comp hAhat).prodMk (pfst.comp psnd)).comp
      (ptListGetD (encList encRat) [])).prodMk psnd).comp (ptListGetD encRat 0)
    exact ptRatMul (hX.comp hσ) hEntry
  exact ptPairMk (computableInPolyTime_qSymRoundAddDiag hd hp hAsig) hcq

private lemma ptWithinBound {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {d M : α → ℕ} {A : α → List (List ℚ)} {c : α → List ℚ}
    (hd : PT ea encUnary d) (hM : PT ea encNat M)
    (hA : PT ea (encList (encList encRat)) A) (hc : PT ea (encList encRat) c) :
    PT ea encBool (fun x ↦ withinBound (d x) (M x) (A x) (c x)) := by
  have hMq : PT ea encRat (fun x ↦ (M x : ℚ)) := hM.comp ptRatNatCast
  have hnMq : PT ea encRat (fun x ↦ -(M x : ℚ)) := ptRatNeg hMq
  have hlenA := ptEncOfBool (peq (hA.comp (ptListLength (encList encRat))) (ptToU1 hd))
  have hlenc := ptEncOfBool (peq (hc.comp (ptListLength encRat)) (ptToU1 hd))
  have hallA : PT ea encBool
      (fun x ↦ (A x).all fun row ↦ decide (row.length = d x) &&
        row.all fun q ↦ decide (-(M x : ℚ) ≤ q) && decide (q ≤ (M x : ℚ))) := by
    have hrow : PT (PL ea (encList encRat)) encBool
        (fun p ↦ decide (p.2.length = d p.1) &&
          p.2.all fun q ↦ decide (-(M p.1 : ℚ) ≤ q) && decide (q ≤ (M p.1 : ℚ))) := by
      have hlenR := ptEncOfBool (peq (psnd.comp (ptListLength encRat)) (ptToU1 (pfst.comp hd)))
      have hallR : PT (PL ea (encList encRat)) encBool
          (fun p ↦ p.2.all fun q ↦ decide (-(M p.1 : ℚ) ≤ q) && decide (q ≤ (M p.1 : ℚ))) :=
        ptListAll (0 : ℚ) psnd
          (ptBoolAnd (ptRatLe ((pfst.comp pfst).comp hnMq) psnd)
            (ptRatLe psnd ((pfst.comp pfst).comp hMq)))
      exact ptBoolAnd hlenR hallR
    exact ptListAll ([] : List ℚ) hA hrow
  have hallc : PT ea encBool
      (fun x ↦ (c x).all fun q ↦ decide (-(M x : ℚ) ≤ q) && decide (q ≤ (M x : ℚ))) :=
    ptListAll (0 : ℚ) hc
      (ptBoolAnd (ptRatLe (pfst.comp hnMq) psnd) (ptRatLe psnd (pfst.comp hMq)))
  exact (ptBoolAnd (ptBoolAnd (ptBoolAnd hlenA hlenc) hallA) hallc).of_eq fun _ ↦ by
    rw [withinBound_eq_formula]; rfl

/-- `withinBound` is polynomial-time. -/
theorem computableInPolyTime_withinBound {α : Type} {encIn : α ↪ List Bool}
    {d M : α → ℕ} {A : α → List (List ℚ)} {c : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hM : MultiTapePolyTime M encIn encNat)
    (hA : MultiTapePolyTime A encIn (encList (encList encRat)))
    (hc : MultiTapePolyTime c encIn (encList encRat)) :
    MultiTapePolyTime (fun x => withinBound (d x) (M x) (A x) (c x)) encIn encBool :=
  ptWithinBound hd hM hA hc

private lemma exists_const_deg_poly (P : Polynomial ℕ) :
    ∃ c d, ∀ n, P.eval n ≤ c * (n + 1) ^ d := by
  refine ⟨P.eval 1 + 1, P.natDegree, fun n ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * n ^ i
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (n + 1) ^ P.natDegree :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = P.eval 1 * (n + 1) ^ P.natDegree := by
        rw [← Finset.sum_mul, Polynomial.eval_eq_sum_range]; simp
    _ ≤ (P.eval 1 + 1) * (n + 1) ^ P.natDegree := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- **Main polynomial-time certificate**: for any polynomial-time parameterized separation oracle
`sep`, running `run` with computed parameters `par` and initial state `init` is computable in
polynomial time. -/
theorem computableInPolyTime_run {γ π : Type} {encIn : γ ↪ List Bool} {encPar : π ↪ List Bool}
    {par : γ → Params} {extPar : γ → π} {init : γ → State}
    {sep : π → List ℚ → Option (List ℚ)}
    (hpar : MultiTapePolyTime par encIn encParams)
    (hext : MultiTapePolyTime extPar encIn encPar)
    (hinit : MultiTapePolyTime init encIn encState)
    (hsep : MultiTapePolyTime (fun p : π × List ℚ => sep p.1 p.2)
      (encPair encPar (encList encRat)) (encOption (encList encRat))) :
    MultiTapePolyTime (fun x => run (par x) (sep (extPar x)) (init x))
      encIn (encOption (encList encRat)) := by
  have hstep : PT (PL encIn encState) encState
      (fun p ↦ boundedStep (par p.1) (sep (extPar p.1)) p.2) := by
    have hP : PT (PL encIn encState) encParams (fun p ↦ par p.1) := pfst.comp hpar
    have hE : PT (PL encIn encState) encPar (fun p ↦ extPar p.1) := pfst.comp hext
    have hS : PT (PL encIn encState) encState Prod.snd := psnd
    have hfound := hS.comp ptStateFound; have hshape := hS.comp ptStateShape
    have hcenter := hS.comp ptStateCenter; have hdim := hP.comp ptParamsDim
    have hM := hP.comp ptParamsEntryBound
    have hsep_eval : PT (PL encIn encState) (encOption (encList encRat))
        (fun p ↦ sep (extPar p.1) p.2.center) := (ptPairMk hE hcenter).comp hsep
    let encQA : ((γ × State) × List ℚ) ↪ List Bool :=
      encPair (encPair encIn encState) (encList encRat)
    have hQA_to : PT (PL (PL encIn encState) (encList encRat)) encQA id :=
      ptPairMk (ptPairMk (pfst.comp pfst) (pfst.comp psnd)) psnd
    have hnext_qa : PT encQA (encPair (encList (encList encRat)) (encList encRat))
        (fun r ↦ rationalCutUpdate (par r.1.1).dim (par r.1.1).precP (par r.1.1).precS
          r.1.2.shape r.1.2.center r.2) := by
      have hQA1 : PT encQA (encPair encIn encState) Prod.fst :=
        ptPairFst (encPair encIn encState) (encList encRat)
      have hP' : PT encQA encParams (fun r ↦ par r.1.1) :=
        (hQA1.comp (ptPairFst encIn encState)).comp hpar
      have hS' : PT encQA encState (fun r ↦ r.1.2) := hQA1.comp (ptPairSnd encIn encState)
      have hA' : PT encQA (encList encRat) Prod.snd :=
        ptPairSnd (encPair encIn encState) (encList encRat)
      exact computableInPolyTime_rationalCutUpdate (hP'.comp ptParamsDim)
        (hP'.comp ptParamsPrecP) (hP'.comp ptParamsPrecS)
        (hS'.comp ptStateShape) (hS'.comp ptStateCenter) hA'
    have hnext := hQA_to.comp hnext_qa
    have hnext1 := hnext.comp (ptPairFst _ _)
    have hnext2 := hnext.comp (ptPairSnd _ _)
    have hwb := ptWithinBound (pfst.comp hdim) (pfst.comp hM) hnext1 hnext2
    have hinnerBody : PT (PL (PL encIn encState) (encList encRat)) encState
        (fun r ↦
          let next := rationalCutUpdate (par r.1.1).dim (par r.1.1).precP (par r.1.1).precS
            r.1.2.shape r.1.2.center r.2
          if withinBound (par r.1.1).dim (par r.1.1).entryBound next.1 next.2 then
            ⟨next.1, next.2, none⟩
          else r.1.2) :=
      ptIte hwb (ptStateMk hnext1 hnext2 (pconst none)) (pfst.comp hS)
    have hinner := ptOptionElim ([] : List ℚ) hsep_eval
      (ptStateMk hshape hcenter (hcenter.comp (ptOptionSome (encList encRat)))) hinnerBody
    exact (ptOptionElim ([] : List ℚ) hfound hinner (pfst.comp hS)).of_eq fun p ↦ by
      dsimp only [Function.comp_apply]
      cases hf : p.2.found with
      | some z => rw [boundedStep_of_found_some hf]
      | none =>
          rw [boundedStep_of_found_none hf]
          cases hs : sep (extPar p.1) p.2.center <;> rfl
  let goodState : γ → State → Prop := fun x st =>
    ((st.shape = (init x).shape ∧ st.center = (init x).center) ∨
     (st.shape.length = (par x).dim ∧
      st.center.length = (par x).dim ∧
      (∀ row ∈ st.shape, row.length = (par x).dim ∧
        ∀ q ∈ row, q.den ∣ 2 ^ (par x).precP ∧ -((par x).entryBound : ℚ) ≤ q ∧
          q ≤ ((par x).entryBound : ℚ)) ∧
      (∀ q ∈ st.center, q.den ∣ 2 ^ (par x).precP ∧ -((par x).entryBound : ℚ) ≤ q ∧
        q ≤ ((par x).entryBound : ℚ)))) ∧
    (st.found = none ∨ st.found = some st.center ∨ st.found = (init x).found)
  have hgood_pres : ∀ x st, goodState x st →
      goodState x (boundedStep (par x) (sep (extPar x)) st) := by
    intro x st ⟨hgeom, hfd⟩
    cases hf : st.found with
    | some z => rw [boundedStep_of_found_some hf]; exact ⟨hgeom, hfd⟩
    | none =>
        rw [boundedStep_of_found_none hf]
        cases hs : sep (extPar x) st.center with
        | none => exact ⟨hgeom, Or.inr (Or.inl rfl)⟩
        | some a =>
            dsimp only
            split_ifs with hwb
            · refine ⟨Or.inr ?_, Or.inl rfl⟩
              rw [withinBound_eq_true_iff] at hwb
              obtain ⟨h1, h2, h3, h4⟩ := hwb
              refine ⟨h1, h2, fun row hrow => ⟨(h3 row hrow).1, fun q hq => ?_⟩, fun q hq => ?_⟩
              · refine ⟨?_, (h3 row hrow).2 q hq⟩
                obtain ⟨_, _, hden, _⟩ := rationalCutUpdate_fst_row_spec (par x).dim (par x).precP
                  (par x).precS st.shape st.center a hrow
                exact hden q hq
              · exact ⟨rationalCutUpdate_snd_den_dvd (par x).dim (par x).precP (par x).precS
                  st.shape st.center a hq, h4 q hq⟩
            · exact ⟨hgeom, hfd⟩
  have hgood_iter : ∀ x i,
      goodState x ((boundedStep (par x) (sep (extPar x)))^[i] (init x)) := fun x i ↦ by
    induction i with
    | zero => exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr rfl)⟩
    | succ i ih => rw [Function.iterate_succ_apply']; exact hgood_pres x _ ih
  let stateBound (x : γ) : ℕ :=
    let b := 3 * (par x).precP + 2 * (par x).entryBound.size + 10
    let cB := (par x).dim * (2 * b + 3) + 1
    let aB := (par x).dim * (2 * cB + 3) + 1
    5 * (encState (init x)).length + 4 * aB + 8 * cB + 32
  have hstateBound_poly : ∃ S : Polynomial ℕ, ∀ x, stateBound x ≤ S.eval (encIn x).length := by
    obtain ⟨P1, hP1⟩ := hinit.exists_output_length_poly
    obtain ⟨P2, hP2⟩ := (hpar.comp ptParamsDim).exists_output_length_poly
    obtain ⟨P3, hP3⟩ := (hpar.comp ptParamsPrecP).exists_output_length_poly
    obtain ⟨P4, hP4⟩ := (hpar.comp ptParamsEntryBound).exists_output_length_poly
    obtain ⟨c1, d1, h1⟩ := exists_const_deg_poly P1; obtain ⟨c2, d2, h2⟩ := exists_const_deg_poly P2
    obtain ⟨c3, d3, h3⟩ := exists_const_deg_poly P3; obtain ⟨c4, d4, h4⟩ := exists_const_deg_poly P4
    set D : ℕ := d1 + d2 + d2 + d3 + d4 + 1; set B0 : ℕ := 3 * c3 + 2 * c4 + 10
    set CB0 : ℕ := c2 * (2 * B0 + 3) + 1; set AB0 : ℕ := c2 * (2 * CB0 + 3) + 1
    set C : ℕ := 5 * c1 + 4 * AB0 + 8 * CB0 + 32
    refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ D, fun x ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    set N : ℕ := (encIn x).length + 1; have hN1 : 1 ≤ N := Nat.succ_pos _
    have hpow : ∀ k ≤ D, N ^ k ≤ N ^ D := fun k hk ↦ Nat.pow_le_pow_right hN1 hk
    have hinit_le : (encState (init x)).length ≤ c1 * N ^ D :=
      ((hP1 x).trans (h1 _)).trans (Nat.mul_le_mul_left _ (hpow d1 (by omega)))
    have hd : (par x).dim ≤ c2 * N ^ d2 := by simpa [encUnary_apply] using (hP2 x).trans (h2 _)
    have hp : (par x).precP ≤ c3 * N ^ d3 := by simpa [encUnary_apply] using (hP3 x).trans (h3 _)
    have hmsz : (par x).entryBound.size ≤ c4 * N ^ d4 := by
      simpa [length_encNat] using (hP4 x).trans (h4 _)
    have hmax34 : 3 * (par x).precP + 2 * (par x).entryBound.size + 10 ≤ B0 * N ^ (d3 + d4) := by
      have hp' := hp.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hN1 (Nat.le_add_right d3 d4)))
      have hm' := hmsz.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hN1 (Nat.le_add_left d4 d3)))
      have h10 : 10 ≤ 10 * N ^ (d3 + d4) := Nat.le_mul_of_pos_right 10 (Nat.pow_pos hN1)
      dsimp only [B0]; nlinarith only [hp', hm', h10]
    have hcB_le : (par x).dim * (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 3) +
        1 ≤ CB0 * N ^ (d2 + d3 + d4) := by
      have h1' : 2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 3 ≤
          (2 * B0 + 3) * N ^ (d3 + d4) := by
        have := Nat.one_le_pow (d3 + d4) N hN1; nlinarith only [hmax34, this]
      have hmul : (par x).dim * (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 3) ≤
          (c2 * (2 * B0 + 3)) * N ^ (d2 + d3 + d4) := by
        calc _ ≤ (c2 * N ^ d2) * ((2 * B0 + 3) * N ^ (d3 + d4)) := Nat.mul_le_mul hd h1'
          _ = (c2 * (2 * B0 + 3)) * N ^ (d2 + d3 + d4) := by rw [pow_add, pow_add]; ring
      have := Nat.one_le_pow (d2 + d3 + d4) N hN1; dsimp only [CB0]; nlinarith only [hmul, this]
    have haB_le : (par x).dim * (2 * ((par x).dim * (2 * (3 * (par x).precP +
        2 * (par x).entryBound.size + 10) + 3) + 1) + 3) + 1 ≤ AB0 * N ^ (d2 + d2 + d3 + d4) := by
      have h1' : 2 * ((par x).dim * (2 * (3 * (par x).precP +
          2 * (par x).entryBound.size + 10) + 3) + 1) + 3 ≤ (2 * CB0 + 3) * N ^ (d2 + d3 + d4) := by
        have := Nat.one_le_pow (d2 + d3 + d4) N hN1; nlinarith only [hcB_le, this]
      have hmul : (par x).dim * (2 * ((par x).dim * (2 * (3 * (par x).precP +
          2 * (par x).entryBound.size + 10) + 3) + 1) + 3) ≤
          (c2 * (2 * CB0 + 3)) * N ^ (d2 + d2 + d3 + d4) := by
        calc _ ≤ (c2 * N ^ d2) * ((2 * CB0 + 3) * N ^ (d2 + d3 + d4)) := Nat.mul_le_mul hd h1'
          _ = (c2 * (2 * CB0 + 3)) * N ^ (d2 + d2 + d3 + d4) := by
              rw [pow_add, pow_add, pow_add, pow_add]; ring
      have := Nat.one_le_pow (d2 + d2 + d3 + d4) N hN1
      dsimp only [AB0]; nlinarith only [hmul, this]
    have hcB_D := hcB_le.trans (Nat.mul_le_mul_left _ (hpow (d2 + d3 + d4) (by omega)))
    have haB_D := haB_le.trans (Nat.mul_le_mul_left _ (hpow (d2 + d2 + d3 + d4) (by omega)))
    have h32 : 32 ≤ 32 * N ^ D := Nat.le_mul_of_pos_right 32 (Nat.pow_pos hN1)
    dsimp only [stateBound, C]; nlinarith only [hinit_le, hcB_D, haB_D, h32]
  obtain ⟨S, hS⟩ := hstateBound_poly
  let rawStep : (γ × ℕ) × List Bool → List Bool :=
    fun p ↦ encState (boundedStep (par p.1.1) (sep (extPar p.1.1)) (decState p.2))
  have hrawStep : PT (PL (PL encIn U1) RawB) RawB rawStep :=
    ptToRaw (((pfst.comp pfst).prodMk (psnd.comp ptDecState)).comp hstep)
  have hiter_eq : ∀ x k,
      iterUnary rawStep (fun y ↦ encState (init y)) x k =
        encState ((boundedStep (par x) (sep (extPar x)))^[k] (init x)) := fun x k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih =>
        rw [iterUnary_succ, ih, Function.iterate_succ_apply']
        dsimp only [rawStep]; rw [decState_encState]
  have hiter : PT encIn encState
      (fun x ↦ (boundedStep (par x) (sep (extPar x)))^[(par x).numSteps] (init x)) := by
    refine ofEnc (ComputableInPolyTime.iterate_unary (ea := encIn)
      (ptToU1 (hpar.comp ptParamsNumSteps)) (ptToRaw hinit) hrawStep S fun x i _ ↦ ?_)
      fun x ↦ (hiter_eq x (par x).numSteps).symm
    rw [hiter_eq]
    refine le_trans ?_ (hS x)
    obtain ⟨hgeom, hfd⟩ := hgood_iter x i
    set st := (boundedStep (par x) (sep (extPar x)))^[i] (init x)
    set b := 3 * (par x).precP + 2 * (par x).entryBound.size + 10
    set cB := (par x).dim * (2 * b + 3) + 1
    set aB := (par x).dim * (2 * cB + 3) + 1
    have hfld := encState_field_length_le (init x)
    have hshape_le : (encList (encList encRat) st.shape).length ≤
        (encState (init x)).length + aB := by
      rcases hgeom with ⟨hs_eq, _⟩ | ⟨h1, _, h3, _⟩
      · rw [hs_eq]; exact hfld.1.trans (Nat.le_add_right _ _)
      · refine (length_encList_le (encList encRat) st.shape (b := cB) fun row hrow => ?_).trans ?_
        · refine (length_encList_le encRat row (b := b) fun q hq =>
            length_encRat_of_round_le (h3 row hrow |>.2 q hq).1
              (h3 row hrow |>.2 q hq).2).trans ?_
          rw [(h3 row hrow).1]
        · rw [h1]; exact Nat.le_add_left _ _
    have hcenter_le : (encList encRat st.center).length ≤ (encState (init x)).length + cB := by
      rcases hgeom with ⟨_, hc_eq⟩ | ⟨_, h2, _, h4⟩
      · rw [hc_eq]; exact hfld.2.1.trans (Nat.le_add_right _ _)
      · refine (length_encList_le encRat st.center (b := b) fun q hq =>
          length_encRat_of_round_le (h4 q hq).1 (h4 q hq).2).trans ?_
        rw [h2]; exact Nat.le_add_left _ _
    have hfound_le : (encOption (encList encRat) st.found).length ≤
        (encState (init x)).length + cB + 2 := by
      rcases hfd with h | h | h
      · rw [h, encOption_none]; simp
      · rw [h, encOption_some]; simp only [List.length_cons]; omega
      · rw [h]; exact hfld.2.2.trans (by omega)
    have hst_len : (encState st).length =
        2 * (encList (encList encRat) st.shape).length + 2 +
        (2 * (encList encRat st.center).length + 2 +
          (encOption (encList encRat) st.found).length) := by
      simp only [encState_apply, length_encPair]
    rw [hst_len]; dsimp only [aB, cB, b] at hshape_le hcenter_le hfound_le; dsimp only [stateBound]
    omega
  exact hiter.comp ptStateFound

/-- `mkParams` is computable in polynomial time. -/
theorem computableInPolyTime_mkParams {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {r R : α → ℚ} {c₀ : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hr : MultiTapePolyTime r encIn encRat)
    (hR : MultiTapePolyTime R encIn encRat)
    (hc₀ : MultiTapePolyTime c₀ encIn (encList encRat)) :
    MultiTapePolyTime (fun x => mkParams (d x) (r x) (R x) (c₀ x)) encIn encParams := by
  have hd_bin : PT encIn encNat d := hd.comp ptUnaryToBin
  have hrInv : PT encIn encNat (fun x => Int.toNat (Rat.floor (r x)⁻¹) + 1) :=
    ptBinAdd ((((ptRatInv hr).comp ptRatFloorS).comp computableInPolyTime_toNat_int).comp
      ptBinToNat) (pconst 1)
  have hRceil : PT encIn encNat (fun x => Int.toNat (Rat.floor (R x)) + 1) :=
    ptBinAdd (((hR.comp ptRatFloorS).comp computableInPolyTime_toNat_int).comp ptBinToNat)
      (pconst 1)
  have hL : PT encIn encUnary (fun x => (Int.toNat (Rat.floor (R x / r x)) + 1).size + 1) :=
    ptUnaryAdd ((ptBinAdd ((((ptRatDiv hR hr).comp ptRatFloorS).comp
      computableInPolyTime_toNat_int).comp ptBinToNat) (pconst 1)).comp ptBinSize) (pconst 1)
  have hc0Max : PT encIn encNat
      (fun x => (List.range (d x)).foldl
        (fun acc i =>
          let q := (c₀ x).getD i 0
          let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
          if acc < b then b else acc) 0) := by
    let stepC : List ℚ → ℕ → ℕ → ℕ := fun cl acc i =>
      let q := cl.getD i 0
      let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
      if acc < b then b else acc
    let rawStep : (α × ℕ) × List Bool → List Bool :=
      fun p ↦ encNat (stepC (c₀ p.1.1) (ofBinaryBits p.2) p.1.2)
    have hstep : PT (PL (PL encIn U1) RawB) RawB rawStep := by
      have hget : PT (PL (PL encIn U1) RawB) encRat (fun p ↦ (c₀ p.1.1).getD p.1.2 0) :=
        (((pfst.comp pfst).comp hc₀).prodMk (pfst.comp psnd)).comp (ptListGetD encRat 0)
      have habs : PT (PL (PL encIn U1) RawB) encRat
          (fun p ↦ if (c₀ p.1.1).getD p.1.2 0 < 0 then -((c₀ p.1.1).getD p.1.2 0)
            else (c₀ p.1.1).getD p.1.2 0) :=
        (ptIte (ptRatLt hget (pconst 0)) (ptRatNeg hget) hget).of_eq fun _ ↦ by simp
      have hb := ptBinAdd (((habs.comp ptRatFloorS).comp computableInPolyTime_toNat_int).comp
        ptBinToNat) (pconst 1)
      have hacc : PT (PL (PL encIn U1) RawB) encNat (fun p ↦ ofBinaryBits p.2) :=
        (psnd.comp computableInPolyTime_ofBinaryBits).comp ptBinToNat
      exact ptToRaw ((ptIte (ptBinLt hacc hb) hb hacc).of_eq fun _ ↦ by simp [stepC])
    have hiter_eq : ∀ x k, iterUnary rawStep (fun _ ↦ encNat 0) x k =
        encNat ((List.range k).foldl (stepC (c₀ x)) 0) := fun x k ↦ by
      induction k with
      | zero => rw [iterUnary_zero]; simp
      | succ k ih =>
          rw [iterUnary_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          dsimp only [rawStep]
          have hdec : ofBinaryBits (encNat ((List.range k).foldl (stepC (c₀ x)) 0)) =
              (List.range k).foldl (stepC (c₀ x)) 0 := by rw [encNat_apply, ofBinaryBits_bits]
          rw [hdec]
    obtain ⟨Bc, hBc⟩ := hc₀.exists_output_length_poly
    have hiter := ComputableInPolyTime.iterate_unary (ea := encIn)
      (ptToU1 hd) (pconst (encNat 0)) hstep (Bc + Polynomial.C 4) fun x i _ ↦ by
        rw [hiter_eq]
        have hinv : ∀ (l : List ℕ),
            let r := l.foldl (stepC (c₀ x)) 0
            r = 0 ∨ r = 1 ∨ ∃ q ∈ c₀ x, r ≤ q.num.natAbs + 1 := by
          intro l
          induction l using List.reverseRecOn with
          | nil => left; rfl
          | append_singleton l j ih =>
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              set prev := l.foldl (stepC (c₀ x)) 0
              set q := (c₀ x).getD j 0
              set bm := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
              have hsc : stepC (c₀ x) prev j = if prev < bm then bm else prev := rfl
              rw [hsc]
              by_cases hlt : prev < bm
              · simp only [hlt, ↓reduceIte]
                by_cases hj : j < (c₀ x).length
                · right; right
                  refine ⟨q, by
                    dsimp only [q]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact List.getElem_mem hj, ?_⟩
                  have habs_q : (if q < 0 then -q else q) = |q| := by
                    split_ifs with hq
                    · exact (abs_of_neg hq).symm
                    · exact (abs_of_nonneg (not_lt.mp hq)).symm
                  have hfl : (Rat.floor (if q < 0 then -q else q) : ℚ) ≤ |q| := by
                    rw [habs_q]; exact Int.floor_le |q|
                  have hqle : |q| ≤ (q.num.natAbs : ℚ) := by
                    nth_rw 1 [← Rat.num_div_den q]
                    rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)
                  have hle : Rat.floor (if q < 0 then -q else q) ≤ (q.num.natAbs : ℤ) := by
                    exact_mod_cast (by simpa using hfl.trans hqle :
                      (Rat.floor (if q < 0 then -q else q) : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ))
                  dsimp only [bm]; omega
                · right; left
                  have hq0 : q = 0 := by
                    dsimp only [q]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                      Option.getD_none]
                  have hfl0 : Rat.floor (0 : ℚ) = 0 := rfl
                  dsimp only [bm]; simp [hq0, hfl0]
              · simp only [hlt, ↓reduceIte]; exact ih
        have hBc_x := hBc x
        simp only [Polynomial.eval_add, Polynomial.eval_C]
        rcases hinv (List.range i) with h0 | h1 | ⟨q, hq, hle⟩
        · rw [h0, length_encNat]; simp
        · rw [h1, length_encNat]; norm_num
        · have hqsz : q.num.natAbs < 2 ^ (encRat q).length := natAbs_num_lt_two_pow_length_encRat q
          have hqlen : (encRat q).length ≤ (encList encRat (c₀ x)).length :=
            length_encList_elem_le encRat (c₀ x) hq
          have hsz : (q.num.natAbs + 1).size ≤ (encList encRat (c₀ x)).length + 1 :=
            Nat.size_le.mpr (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hqsz)
              (Nat.pow_lt_pow_right (by omega) (by omega)))
          have hsz' := (Nat.size_le_size hle).trans hsz
          rw [length_encNat]; omega
    exact ofEnc hiter fun x ↦ (hiter_eq x (d x)).symm
  have hd1 := ptBinAdd hd_bin (pconst 1)
  have hs := ptUnaryAdd ((ptBinMul (ptBinMul (ptBinMul (pconst 64) hd_bin) hd1) hrInv).comp
    ptBinSize) (pconst 1)
  have hbase := ptBinMul (ptBinMul (ptBinMul (ptBinMul (ptBinMul (pconst 4096) hd_bin)
    hd_bin) hd_bin) hd1) hd1
  have hp := ptUnaryAdd ((ptBinAdd (ptBinMul (ptBinMul hbase hrInv) hrInv) hbase).comp ptBinSize)
    (pconst 2)
  have hN := ptUnaryAdd (ptUnaryMul (ptUnaryMul (ptUnaryMul (pconst 4) hd)
    (ptUnaryAdd hd (pconst 1))) hL) (pconst 1)
  have hpow2 := (ptUnaryAdd (ptUnaryMul (pconst 24) hL) (pconst 4)).comp ptTwoPow
  have hM := ptBinAdd (ptBinAdd hc0Max (ptBinMul (ptBinMul hRceil hRceil) hpow2)) (pconst 1)
  exact ptParamsMk hd hp hs hN hM

/-- `initState` is computable in polynomial time. -/
theorem computableInPolyTime_initState {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {R : α → ℚ} {c₀ : α → List ℚ}
    (hd : MultiTapePolyTime d encIn encUnary)
    (hR : MultiTapePolyTime R encIn encRat)
    (hc₀ : MultiTapePolyTime c₀ encIn (encList encRat)) :
    MultiTapePolyTime (fun x => initState (d x) (R x) (c₀ x)) encIn encState := by
  have hdiag := ptRatMul hR hR
  have hA0 : PT encIn (encList (encList encRat))
      (fun x => (List.range (d x)).map fun i => (List.range (d x)).map fun j =>
        if i = j then R x * R x else 0) := by
    refine ptMatEntry hd ?_
    exact (ptIte (ptEncOfBool (peq (pfst.comp psnd) psnd)) ((pfst.comp pfst).comp hdiag)
      (pconst 0)).of_eq fun _ ↦ by simp
  have hc0' : PT encIn (encList encRat)
      (fun x => (List.range (d x)).map fun i => (c₀ x).getD i 0) :=
    ptListBuildRange (ptToU1 hd)
      (((pfst.comp hc₀).prodMk psnd).comp (ptListGetD encRat 0))
  exact ptStateMk hA0 hc0' (pconst none)

end RationalEllipsoid
end Optimization
end PaperLib
