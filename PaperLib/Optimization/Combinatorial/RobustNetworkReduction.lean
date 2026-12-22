module

public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Optimization.Combinatorial.RobustNetworkEllipsoid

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
import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

/-!
# Polynomial-Time Lagrange-Dual Ellipsoid Reduction for Robust Network Design

This module proves unconditional `MultiTapePolyTime` certificates for
`PaperLib.RobustNetwork.ellipsoidCongestionSearch` and specializes the Lagrange-dual ellipsoid
reduction to both dynamic multicommodity routing (`EncodedCongestionInstance`) and
two-path-restricted routing (`EncodedTwoPathCongestionInstance`).

## Main definitions

* `PaperLib.RobustNetwork.congestionFromLinearCostOracle`,
  `PaperLib.RobustNetwork.twoPathCongestionFromLinearCostOracle`: specializations to dynamic and
  two-path-restricted encoded congestion instances.

## Main results

* `PaperLib.RobustNetwork.computableInPolyTime_ellipsoidCongestionSearch`: unconditional
  polynomial-time certificate for the generic Lagrange-dual ellipsoid routine.
* `PaperLib.RobustNetwork.polytime_congestion_of_linearCost_oracle`,
  `PaperLib.RobustNetwork.polytime_twoPath_congestion_of_linearCost_oracle`: polynomial-time
  `(1 + ε) α`-approximation theorems for dynamic and two-path-restricted congestion.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open _root_.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Complexity.Edmonds (encPair encList encNat encIntBin encBool)
open PaperLib.Optimization.RationalEllipsoid (qSum qDot frameBits)
open PaperLib.Computability (MultiTapePolyTime computableInPolyTime_of_encode_eq
  computableInPolyTime_reencode_along instHasCslibEncodingUnary
  polyTime_list_append polyTime_list_cons polyTime_list_drop
  extGcdG extGcdG_eq_gcd computableInPolyTime_extGcdG computableInPolyTime_eq_int)

private abbrev PT := @_root_.Computability.ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev RawB : List Bool → List Bool := id
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev reenc := @computableInPolyTime_reencode_along
private abbrev pite := @ComputableInPolyTime.ite
private abbrev reUnary := Optimization.RationalEllipsoid.encUnary
private abbrev reNat := Optimization.RationalEllipsoid.encNat
private abbrev reIntBin := Optimization.RationalEllipsoid.encIntBin
private abbrev rePair := @Optimization.RationalEllipsoid.encPair
private abbrev reRat := Optimization.RationalEllipsoid.encRat
private abbrev reOption := @Optimization.RationalEllipsoid.encOption
private abbrev reList := @Optimization.RationalEllipsoid.encList
private abbrev reParams := Optimization.RationalEllipsoid.encParams
private abbrev reState := Optimization.RationalEllipsoid.encState

/-! ### 0. Self-contained polynomial-time bridges for framed binary encodings -/

section PolyToolkit

variable {α β γ αΓ : Type} {ea : α → List αΓ} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}

private lemma encIntBin_eq_re : encIntBin = reIntBin := by ext z; cases z <;> rfl
private lemma encNat_eq_re : encNat = reNat := rfl
private lemma encPair_eq_re {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    encPair e₁ e₂ = rePair e₁ e₂ :=
  Function.Embedding.ext fun p => by
    simp [encPair, rePair, Optimization.RationalEllipsoid.encPair_apply,
      Optimization.RationalEllipsoid.frameBits_eq_flatMap]

private lemma encList_eq_re {α : Type} (e : α ↪ List Bool) : encList e = reList e :=
  Function.Embedding.ext fun l => by
    induction l with
    | nil => rfl
    | cons a as ih =>
        change ((true :: ((e a).flatMap (fun b => [true, b]) ++ [false, false])) ++
          as.flatMap (fun x => true :: ((e x).flatMap (fun b => [true, b]) ++ [false, false]))) ++
          [false] = reList e (a :: as)
        rw [List.append_assoc, Optimization.RationalEllipsoid.encList_cons,
          Optimization.RationalEllipsoid.frameBits_eq_flatMap]
        exact congrArg _ ih

private lemma encRat_eq_re : encRat = reRat :=
  Function.Embedding.ext fun q => by
    rw [encRat_apply, encPair_eq_re, encIntBin_eq_re, encNat_eq_re]; rfl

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
    (pconst [false, false])).of_eq fun w ↦
      (Optimization.RationalEllipsoid.frameBits_eq_flatMap w).symm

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
    intro p hp; rw [Optimization.RationalEllipsoid.frameBits_eq_flatMap, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    exact hfm u p hp
  have hg0 : (frameBits u ++ v).getD (2 * u.length) false = false := by
    rw [Optimization.RationalEllipsoid.frameBits_eq_flatMap, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp; omega),
      show (u.flatMap fun b ↦ [true, b]).length = 2 * u.length by simp [Nat.mul_comm],
      Nat.sub_self]; rfl
  have hd0 : ∀ p ≤ u.length, rawDelimCount (frameBits u ++ v) p = 0 := fun p hp ↦ by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi; rw [(hg i (by have := List.mem_range.mp hi; omega)).1]; decide
  rw [rawExtractBits_def, show (frameBits u ++ v).length / 2 = u.length + (1 + v.length / 2) by
    rw [List.length_append, Optimization.RationalEllipsoid.length_frameBits]; omega,
    List.range_add, List.flatMap_append,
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
    PT ea (rePair eB eC) (fun x ↦ (f x, g x)) :=
  ofEnc (polyTime_list_append ((ptToRaw hf).comp ptFrameBits) (ptToRaw hg)) fun _ ↦ rfl
private lemma ptPairFst (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (rePair e₁ e₂) e₁ Prod.fst :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := rePair e₁ e₂) (fun _ ↦ rfl)).prodMk
    (pconst 0) |>.comp computableInPolyTime_rawExtractBits) fun p ↦ by
    simpa [Optimization.RationalEllipsoid.encPair_apply] using
      (rawExtractBits_frameBits_zero (e₁ p.1) (e₂ p.2)).symm
private lemma ptPairSnd (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (rePair e₁ e₂) e₂ Prod.snd := by
  have hid : PT (rePair e₁ e₂) RawB (fun p ↦ rePair e₁ e₂ p) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hlen : PT (rePair e₁ e₂) U1 (fun p ↦ 2 * (e₁ p.1).length + 2) :=
    padd (pmul (pconst 2) (plen (ptToRaw (ptPairFst e₁ e₂)))) (pconst 2)
  exact ofEnc (polyTime_list_drop hid hlen) fun p ↦ by
    simp [Optimization.RationalEllipsoid.encPair_apply,
      ← Optimization.RationalEllipsoid.length_frameBits]
private lemma ptRawPairFst : PT RawB RawB (fun w ↦ rawExtractBits w 0) :=
  ((computableInPolyTime_id RawB).prodMk (pconst 0)).comp computableInPolyTime_rawExtractBits
private lemma ptRawPairSnd :
    PT RawB RawB (fun w ↦ w.drop (2 * (rawExtractBits w 0).length + 2)) :=
  polyTime_list_drop (computableInPolyTime_id RawB)
    (padd (pmul (pconst 2) (plen ptRawPairFst)) (pconst 2))
private lemma ptU1ToUnary : PT U1 reUnary id :=
  ofEnc instHasCslibEncodingUnary.to_cslib fun _ ↦ rfl
private lemma ptNatToBin : PT reNat encodeBinaryNat id :=
  ofEnc (computableInPolyTime_id reNat) fun n ↦ encodeBinaryNat_def n
private lemma ptBinToNat : PT encodeBinaryNat reNat id :=
  ofEnc (computableInPolyTime_id encodeBinaryNat) fun n ↦ (encodeBinaryNat_def n).symm
private lemma ptBinSize : PT reNat U1 Nat.size :=
  (computableInPolyTime_length reNat).of_eq (g := Nat.size)
    Optimization.RationalEllipsoid.length_encNat
private lemma ptBinAdd {f g : α → ℕ} (hf : PT ea reNat f) (hg : PT ea reNat g) :
    PT ea reNat (fun x ↦ f x + g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_add_nat_binary).comp ptBinToNat
private lemma ptBinDiv {f g : α → ℕ} (hf : PT ea reNat f) (hg : PT ea reNat g) :
    PT ea reNat (fun x ↦ f x / g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_div_nat_binary).comp ptBinToNat
private lemma ofBinaryBits_bits (n : ℕ) : ofBinaryBits n.bits = n := by
  simpa [encodeBinaryNat_def] using ofBinaryBits_encodeBinaryNat n

private lemma ptIntToSigned : PT reIntBin encodeSignedBinaryInt id := by
  have hid : PT reIntBin RawB (fun z ↦ reIntBin z) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hval := (hid.comp computableInPolyTime_list_tail).comp computableInPolyTime_ofBinaryBits
  exact (pite (hid.comp computableInPolyTime_list_headD)
    (((hval.comp computableInPolyTime_succ_nat_binary).comp computableInPolyTime_natCast_int).comp
      computableInPolyTime_neg_int)
    (hval.comp computableInPolyTime_natCast_int)).of_eq fun z ↦ by
      cases z with
      | ofNat n =>
          change (if (reIntBin (n : ℤ)).headD false then _ else _) = (n : ℤ)
          simp [Optimization.RationalEllipsoid.encIntBin_ofNat, ofBinaryBits_bits]
      | negSucc n =>
          simp only [Function.comp_apply, id_eq, Optimization.RationalEllipsoid.encIntBin_negSucc,
            List.headD_cons, List.tail_cons, ↓reduceIte, ofBinaryBits_bits]
          rw [Int.negSucc_eq]; omega

private lemma ptSignedToInt : PT encodeSignedBinaryInt reIntBin id := by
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
          change reIntBin (n : ℤ) = if decide ((n : ℤ) < 0) then _ else _
          have hn : ¬((n : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg n)
          simp [hn, Optimization.RationalEllipsoid.encIntBin_ofNat, encodeBinaryNat_def]
      | negSucc n =>
          have hn : (Int.negSucc n : ℤ) < 0 := Int.negSucc_lt_zero n
          simp [hn, Optimization.RationalEllipsoid.encIntBin_negSucc, encodeBinaryNat_def]

private lemma ptRatNumS : PT reRat encodeSignedBinaryInt Rat.num :=
  (reenc (ptPairFst reIntBin reNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl)
    (fun _ ↦ rfl)).comp ptIntToSigned

private lemma ptRatDenB : PT reRat encodeBinaryNat Rat.den :=
  (reenc (ptPairSnd reIntBin reNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl)
    (fun _ ↦ rfl)).comp ptNatToBin

private lemma ptRatDenZ : PT reRat encodeSignedBinaryInt (fun q : ℚ ↦ (q.den : ℤ)) :=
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
    PT ea reRat (fun x ↦ Rat.divInt (fn x) (fd x)) := by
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
  rw [Optimization.RationalEllipsoid.encRat_apply]; congr 1
  simp only [Function.comp_apply, id_eq]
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

private lemma ptRatAdd [Finite αΓ] {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea reRat (fun x ↦ f x + g x) :=
  (ptRatDivInt
    (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
      (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_add_int)
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [add_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]

private lemma ptRatSub [Finite αΓ] {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea reRat (fun x ↦ f x - g x) :=
  (ptRatDivInt
    (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
      (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_sub_int)
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [sub_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]

private lemma ptRatMul [Finite αΓ] {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea reRat (fun x ↦ f x * g x) :=
  (ptRatDivInt (ptZMul (hf.comp ptRatNumS) (hg.comp ptRatNumS))
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun _ ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]

private lemma ptRatDiv [Finite αΓ] {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea reRat (fun x ↦ f x / g x) :=
  (ptRatDivInt (ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ))
    (ptZMul (hf.comp ptRatDenZ) (hg.comp ptRatNumS))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      by_cases hgn : (g x).num = 0
      · rw [hgn, show g x = 0 by rw [← Rat.num_div_den (g x), hgn]; simp]; simp
      · conv_rhs => rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x)]
        rw [div_div_div_eq, mul_comm ((f x).den : ℚ) ((g x).num : ℚ)]

private lemma ptRatNatCast : PT reNat reRat (fun n : ℕ ↦ (n : ℚ)) :=
  (ptRatDivInt (ptNatToBin.comp computableInPolyTime_natCast_int) (pconst (1 : ℤ))).of_eq
    fun _ ↦ by simp

private lemma ptRatFloorS : PT reRat encodeSignedBinaryInt Rat.floor :=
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

private lemma ptRatLe {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
    (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_le_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, decide_eq_decide]
      have hiff := div_le_div_iff₀ (a := ((f x).num : ℚ)) (c := ((g x).num : ℚ))
        (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)
      rw [Rat.num_div_den, Rat.num_div_den] at hiff; rw [hiff]; exact_mod_cast Iff.rfl

private lemma ptRatLt {f g : α → ℚ} (hf : PT ea reRat f) (hg : PT ea reRat g) :
    PT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (((ptZMul (hf.comp ptRatNumS) (hg.comp ptRatDenZ)).prodMk
    (ptZMul (hg.comp ptRatNumS) (hf.comp ptRatDenZ))).comp computableInPolyTime_lt_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, decide_eq_decide]
      have hiff := div_lt_div_iff₀ (a := ((f x).num : ℚ)) (c := ((g x).num : ℚ))
        (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)
      rw [Rat.num_div_den, Rat.num_div_den] at hiff; rw [hiff]; exact_mod_cast Iff.rfl

/-! ### 0b. List and Option bridges (`reList` ↔ `encodeFramedBoolLists`) -/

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
    iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) (reList e xs)
        (reList e xs).length =
      true :: false :: false :: ((encodeFramedBoolLists (xs.map e)).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil =>
      rw [Optimization.RationalEllipsoid.encList_nil]
      simp [iterUnary_succ, iterUnary_zero, unframeListStep]
  | cons a as ih =>
      rw [Optimization.RationalEllipsoid.encList_cons]
      have hsplit : true :: frameBits (e a) ++ reList e as =
          ([true] ++ frameBits (e a)) ++ reList e as := by simp
      rw [hsplit, List.length_append, iterUnary_unframeListStep_shift,
        List.length_append, iterUnary_unframeListStep_shift]
      have h1 : iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) [true] 1 =
          false :: false :: true :: acc := by
        simp [iterUnary_succ, iterUnary_zero, unframeListStep]
      rw [show ([true] : List Bool).length = 1 from rfl, h1, iterUnary_unframeListStep_frame, ih]
      simp [encodeFramedBoolLists_cons, Optimization.RationalEllipsoid.frameBits_eq_flatMap,
        List.reverse_append, List.append_assoc]

private def unframeListRaw (w : List Bool) : List Bool :=
  ((iterUnary unframeListStep (fun _ ↦ [false, false, false]) w w.length).drop 3).reverse
private lemma unframeListRaw_encList (e : α ↪ List Bool) (xs : List α) :
    unframeListRaw (reList e xs) = encodeFramedBoolLists (xs.map e) := by
  dsimp [unframeListRaw]; rw [iterUnary_unframeListStep_encList]; simp
private lemma reList_eq_flatMap (e : α ↪ List Bool) (xs : List α) :
    reList e xs = (xs.flatMap fun a ↦ true :: frameBits (e a)) ++ [false] := by
  induction xs with
  | nil => simp [Optimization.RationalEllipsoid.encList_nil]
  | cons a as ih => simp [Optimization.RationalEllipsoid.encList_cons, ih, List.append_assoc]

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
    PT (reList e) (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) id :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := reList e) (fun _ ↦ rfl)).comp
    ptUnframeListRaw) fun xs ↦ (unframeListRaw_encList e xs).symm

private lemma ptFramedToList (e : α ↪ List Bool) :
    PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) (reList e) id := by
  have hlen : PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1 List.length :=
    (reenc computableInPolyTime_framedBoolLists_length (List.map e)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun xs ↦ by simp
  have hget : PT (PL (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1) RawB
      (fun p ↦ (p.1.map e).getD p.2 []) :=
    reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
      (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl)
  have hfm := hlen.build_flatMap_bool (polyTime_list_cons (pconst true) (hget.comp ptFrameBits))
  refine ofEnc (polyTime_list_append hfm (pconst [false])) fun xs ↦ ?_
  rw [reList_eq_flatMap]; congr 1
  have hrange : (List.range xs.length).flatMap (fun i ↦ true :: frameBits ((xs.map e).getD i [])) =
      xs.flatMap fun a ↦ true :: frameBits (e a) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa [Function.comp_def] using ih
  exact hrange.symm

private lemma ptListLength (e : α ↪ List Bool) : PT (reList e) U1 List.length :=
  (ptListToFramed e).comp ((reenc computableInPolyTime_framedBoolLists_length (List.map e)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun _ ↦ by simp)

private lemma ptListGetD (e : α ↪ List Bool) (d : α) :
    PT (PL (reList e) U1) e (fun p ↦ p.1.getD p.2 d) := by
  have hraw : PT (PL (reList e) U1) RawB (fun p ↦ (p.1.map e).getD p.2 []) :=
    ((pfst.comp (ptListToFramed e)).prodMk psnd).comp
      (reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
        (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl))
  refine ofEnc (pite (plt psnd (pfst.comp (ptListLength e))) hraw (pconst (e d))) fun p ↦ ?_
  by_cases hi : p.2 < p.1.length
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

private lemma ptListBuildRange {n : α → ℕ} {f : α × ℕ → β}
    (hn : PT ea U1 n) (hf : PT (PL ea U1) eB f) :
    PT ea (reList eB) (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i)) :=
  (ofEnc (ec := fun xs : List β ↦ encodeFramedBoolLists (xs.map eB))
    (computableInPolyTime_framedBoolLists_build hn (ptToRaw hf)) fun _ ↦ by
      simp [List.map_map, Function.comp_def]).comp (ptFramedToList eB)

private lemma ptListReplicate [Finite αΓ] {n : α → ℕ} {v : α → β}
    (hn : PT ea U1 n) (hv : PT ea eB v) :
    PT ea (reList eB) (fun x ↦ List.replicate (n x) (v x)) :=
  (ptListBuildRange hn (pfst.comp hv)).of_eq fun x ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma ptOptionSome (e : β ↪ List Bool) : PT e (reOption e) some :=
  ofEnc (polyTime_list_cons (pconst true) (ptToRaw (computableInPolyTime_id e))) fun _ ↦ rfl

private lemma ptOptionElim [Finite αΓ] {f : α → Option β} {gNone : α → γ} {gSome : α × β → γ}
    (d : β) (hf : PT ea (reOption eB) f) (hNone : PT ea eC gNone)
    (hSome : PT (PL ea eB) eC gSome) :
    PT ea eC (fun x ↦ match f x with | none => gNone x | some b => gSome (x, b)) := by
  have hraw := ptToRaw hf
  have hisSome := hraw.comp computableInPolyTime_list_headD
  have hval : PT ea eB (fun x ↦ (f x).getD d) :=
    ofEnc (pite hisSome (hraw.comp computableInPolyTime_list_tail) (pconst (eB d))) fun x ↦ by
      cases h : f x <;> simp [h, Optimization.RationalEllipsoid.encOption_none,
        Optimization.RationalEllipsoid.encOption_some]
  exact (pite hisSome (((computableInPolyTime_id ea).prodMk hval).comp hSome) hNone).of_eq
    fun x ↦ by cases h : f x <;> simp [h, Optimization.RationalEllipsoid.encOption_none,
      Optimization.RationalEllipsoid.encOption_some]

private def decNatPair (w : List Bool) : ℕ × ℕ :=
  let w1 := rawExtractBits w 0
  (ofBinaryBits w1, ofBinaryBits (w.drop (2 * w1.length + 2)))

private lemma decNatPair_encPair (ab : ℕ × ℕ) : decNatPair (rePair reNat reNat ab) = ab := by
  have h1 : rawExtractBits (rePair reNat reNat ab) 0 = reNat ab.1 := by
    simpa [Optimization.RationalEllipsoid.encPair_apply] using
      rawExtractBits_frameBits_zero (reNat ab.1) (reNat ab.2)
  have h2 : (rePair reNat reNat ab).drop (2 * (reNat ab.1).length + 2) = reNat ab.2 := by
    simp [Optimization.RationalEllipsoid.encPair_apply,
      ← Optimization.RationalEllipsoid.length_frameBits]
  dsimp only [decNatPair]; rw [h1, h2]
  simp only [Optimization.RationalEllipsoid.encNat_apply, ofBinaryBits_bits]

private lemma ptDecNatPair : PT RawB (rePair reNat reNat) decNatPair :=
  ptPairMk
    ((ptRawPairFst.comp computableInPolyTime_ofBinaryBits).comp ptBinToNat)
    ((ptRawPairSnd.comp computableInPolyTime_ofBinaryBits).comp ptBinToNat)

private lemma ptFoldIdx {γ : Type} {encIn : γ ↪ List Bool} {caps : γ → List ℚ}
    (hcaps : PT encIn (reList reRat) caps) (hm : PT encIn U1 (fun x => (caps x).length))
    (cmp : ℚ → ℚ → Bool)
    (hcmp : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℚ},
      PT ea reRat f → PT ea reRat g → PT ea encodeBool (fun x => cmp (f x) (g x))) :
    PT encIn U1 (fun x => (List.range (caps x).length).foldl
      (fun acc j => if cmp ((caps x).getD acc 0) ((caps x).getD j 0) then j else acc) 0) := by
  obtain ⟨Bc, hBc⟩ := hcaps.exists_output_length_poly
  let idxStep : List ℚ → ℕ → ℕ → ℕ := fun p acc j =>
    if cmp (p.getD acc 0) (p.getD j 0) then j else acc
  let rawStep : (γ × ℕ) × List Bool → List Bool := fun q =>
    if cmp ((caps q.1.1).getD q.2.length 0) ((caps q.1.1).getD q.1.2 0) then
      List.replicate q.1.2 true
    else q.2
  have hstep : PT (PL (PL encIn U1) RawB) RawB rawStep := by
    have hX : PT (PL (PL encIn U1) RawB) encIn (fun q => q.1.1) := pfst.comp pfst
    have hJ : PT (PL (PL encIn U1) RawB) U1 (fun q => q.1.2) := pfst.comp psnd
    have hAcc : PT (PL (PL encIn U1) RawB) U1 (fun q => q.2.length) := plen psnd
    have h1 := ((hX.comp hcaps).prodMk hAcc).comp (ptListGetD reRat 0)
    have h2 := ((hX.comp hcaps).prodMk hJ).comp (ptListGetD reRat 0)
    exact (pite (hcmp h1 h2) (ptToRaw (hJ.comp ptU1ToUnary)) psnd).of_eq fun _ => rfl
  have hiter_eq : ∀ x k,
      iterUnary rawStep (fun _ => []) x k =
        List.replicate ((List.range k).foldl (idxStep (caps x)) 0) true := fun x k => by
    induction k with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih =>
        rw [iterUnary_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [rawStep, idxStep]; simp only [List.length_replicate]; split_ifs <;> rfl
  have hidx_le : ∀ (x : γ) (l : List ℕ) (n : ℕ), (∀ j ∈ l, j < n) →
      ∀ k ≤ n, l.foldl (idxStep (caps x)) k ≤ n := by
    intro x l
    induction l with
    | nil => intro _ _ _ hk; exact hk
    | cons j js ih =>
        intro n hl k hk; rw [List.foldl_cons]
        refine ih n (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ ?_
        dsimp only [idxStep]; split_ifs
        · exact (hl j List.mem_cons_self).le
        · exact hk
  have hiter := ComputableInPolyTime.iterate_unary (ea := encIn)
    hm (pconst []) hstep Bc fun x i hi => by
      rw [hiter_eq, List.length_replicate]
      have hle := hidx_le x (List.range i) (caps x).length
        (fun j hj => by have := List.mem_range.mp hj; omega) 0 (Nat.zero_le _)
      exact (hle.trans (Optimization.RationalEllipsoid.length_le_encList reRat (caps x))).trans
        (hBc x)
  exact (plen hiter).of_eq fun x => by
    simp only [hiter_eq, List.length_replicate, idxStep]

end PolyToolkit

/-! ### 4. Polynomial-time certificate for `ellipsoidCongestionSearch` -/

/-- Unconditional polynomial-time certificate for `ellipsoidCongestionSearch`. -/
theorem computableInPolyTime_ellipsoidCongestionSearch {γ : Type} {encIn : γ ↪ List Bool}
    {caps : γ → List ℚ} {eps : γ → ℚ} {uAp : γ → List ℚ → List ℚ}
    (hcaps : MultiTapePolyTime caps encIn (encList encRat))
    (heps : MultiTapePolyTime eps encIn encRat)
    (huAp : MultiTapePolyTime (fun p : γ × List ℚ => uAp p.1 p.2)
      (encPair encIn (encList encRat)) (encList encRat)) :
    MultiTapePolyTime (fun x => ellipsoidCongestionSearch (caps x) (eps x) (uAp x))
      encIn encRat := by
  rw [encList_eq_re, encRat_eq_re] at hcaps
  rw [encRat_eq_re] at heps ⊢
  rw [encPair_eq_re, encList_eq_re, encRat_eq_re] at huAp
  have hm : PT encIn U1 (fun x => (caps x).length) := hcaps.comp (ptListLength reRat)
  have hmU : PT encIn reUnary (fun x => (caps x).length) := hm.comp ptU1ToUnary
  have hm_eq0 : PT encIn encodeBool (fun x => decide ((caps x).length = 0)) := peq hm (pconst 0)
  have hm_eq1 : PT encIn encodeBool (fun x => decide ((caps x).length = 1)) := peq hm (pconst 1)
  -- Branch `m = 1`:
  have hbr1 : PT encIn reRat
      (fun x =>
        let c0 := (caps x).getD 0 1
        let lam0 : List ℚ := [1 / c0]
        let u0 := uAp x lam0
        (1 / c0) * u0.getD 0 0) := by
    have hc0 : PT encIn reRat (fun x => (caps x).getD 0 1) :=
      (hcaps.prodMk (pconst 0)).comp (ptListGetD reRat 1)
    have h1c0 : PT encIn reRat (fun x => (1 : ℚ) / (caps x).getD 0 1) := ptRatDiv (pconst 1) hc0
    have hlam0 : PT encIn (reList reRat) (fun x => [(1 : ℚ) / (caps x).getD 0 1]) :=
      ofEnc (polyTime_list_cons (pconst true)
        (polyTime_list_append ((ptToRaw h1c0).comp ptFrameBits) (pconst [false]))) fun x => by
        simp [Optimization.RationalEllipsoid.encList_cons,
          Optimization.RationalEllipsoid.encList_nil]
    have hu0 : PT encIn (reList reRat) (fun x => uAp x [(1 : ℚ) / (caps x).getD 0 1]) :=
      (ptPairMk (computableInPolyTime_id encIn) hlam0).comp huAp
    exact ptRatMul h1c0 ((hu0.prodMk (pconst 0)).comp (ptListGetD reRat 0))
  -- General branch `m ≥ 2`:
  have hcSum : PT encIn reRat (fun x => qSum (caps x)) :=
    Optimization.RationalEllipsoid.computableInPolyTime_qSum' hcaps
  have hcMin : PT encIn reRat (fun x => minCapVal (caps x)) := by
    have hminIdx := ptFoldIdx hcaps hm (fun a b => decide (b < a)) (fun hf hg => ptRatLt hg hf)
    have hval_eq : ∀ (x : γ) (k : ℕ),
        (caps x).getD ((List.range k).foldl
          (fun acc j => if decide ((caps x).getD j 0 < (caps x).getD acc 0) then j else acc) 0) 0 =
          (List.range k).foldl
            (fun acc i => let q := (caps x).getD i 0; if q < acc then q else acc)
            ((caps x).getD 0 0) := fun x k => by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
          simp only [decide_eq_true_eq]; split_ifs <;> rfl
    exact ((hcaps.prodMk hminIdx).comp (ptListGetD reRat 0)).of_eq fun x => by
      simp only [Function.comp_apply, hval_eq, minCapVal]
  have heMax : PT encIn U1 (fun x => maxCapIdx (caps x)) :=
    (ptFoldIdx hcaps hm (fun a b => decide (a < b)) (fun hf hg => ptRatLt hf hg)).of_eq fun x => by
      simp only [decide_eq_true_eq, maxCapIdx]
  have hlamUnif : PT encIn (reList reRat)
      (fun x => List.replicate (caps x).length (1 / qSum (caps x))) :=
    ptListReplicate hm (ptRatDiv (pconst 1) hcSum)
  have hv0 : PT encIn reRat
      (fun x => qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
        (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))) :=
    Optimization.RationalEllipsoid.computableInPolyTime_qDot hmU hlamUnif
      ((ptPairMk (computableInPolyTime_id encIn) hlamUnif).comp huAp)
  have hv0_le0 : PT encIn encodeBool
      (fun x => decide (qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
        (uAp x (List.replicate (caps x).length (1 / qSum (caps x)))) ≤ 0)) :=
    ptRatLe hv0 (pconst 0)
  have hdelta : PT encIn reRat (fun x => eps x / 4) := ptRatDiv heps (pconst 4)
  have hM : PT encIn reRat (fun x => qSum (caps x) / minCapVal (caps x)) := ptRatDiv hcSum hcMin
  have hhi0 : PT encIn reRat
      (fun x => (qSum (caps x) / minCapVal (caps x)) *
        qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
          (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))) :=
    ptRatMul hM hv0
  have hd : PT encIn U1 (fun x => (caps x).length - 1) := psub hm (pconst 1)
  have hdU : PT encIn reUnary (fun x => (caps x).length - 1) := hd.comp ptU1ToUnary
  have hr : PT encIn reRat
      (fun x => ((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x))) :=
    ptRatDiv (ptRatMul hdelta hdelta)
      (ptRatMul (ptRatMul (pconst 4)
        (((hm.comp computableInPolyTime_unary_to_binary).comp ptBinToNat).comp ptRatNatCast)) hcSum)
  have hR : PT encIn reRat (fun x => (1 : ℚ) / minCapVal (caps x)) := ptRatDiv (pconst 1) hcMin
  have hpar : PT encIn reParams
      (fun x => Optimization.RationalEllipsoid.mkParams ((caps x).length - 1)
        (((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
        ((1 : ℚ) / minCapVal (caps x)) []) :=
    Optimization.RationalEllipsoid.computableInPolyTime_mkParams hdU hr hR (pconst [])
  have hinit : PT encIn reState
      (fun x => Optimization.RationalEllipsoid.initState ((caps x).length - 1)
        ((1 : ℚ) / minCapVal (caps x)) []) :=
    Optimization.RationalEllipsoid.computableInPolyTime_initState hdU hR (pconst [])
  have hT : PT encIn U1
      (fun x => (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) +
        1).size) :=
    (ptBinAdd ((((ptRatDiv hM hdelta).comp ptRatFloorS).comp
      computableInPolyTime_toNat_int).comp ptBinToNat) (pconst 1)).comp ptBinSize
  have hscale : PT encIn reNat
      (fun x => 2 ^ (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) +
        1).size) :=
    (hT.comp computableInPolyTime_two_pow_unary_to_binary).comp ptBinToNat
  -- Prove `simplexSepOracle` is polynomial-time in `((x, tau), y)`.
  have hsep_poly : PT (rePair (rePair encIn reRat) (reList reRat)) (reOption (reList reRat))
      (fun p : (γ × ℚ) × List ℚ =>
        simplexSepOracle (caps p.1.1) (maxCapIdx (caps p.1.1)) p.1.2 (uAp p.1.1) p.2) := by
    let encP := rePair (rePair encIn reRat) (reList reRat)
    have hX : PT encP encIn (fun p : (γ × ℚ) × List ℚ => p.1.1) :=
      (ptPairFst _ _).comp (ptPairFst _ _)
    have hTau : PT encP reRat (fun p : (γ × ℚ) × List ℚ => p.1.2) :=
      (ptPairFst _ _).comp (ptPairSnd _ _)
    have hY : PT encP (reList reRat) (fun p : (γ × ℚ) × List ℚ => p.2) := ptPairSnd _ _
    have hCapsP : PT encP (reList reRat) (fun p => caps p.1.1) := hX.comp hcaps
    have hmP : PT encP U1 (fun p => (caps p.1.1).length) := hX.comp hm
    have hmPU : PT encP reUnary (fun p => (caps p.1.1).length) := hX.comp hmU
    have hdP : PT encP U1 (fun p => (caps p.1.1).length - 1) := hX.comp hd
    have heMaxP : PT encP U1 (fun p => maxCapIdx (caps p.1.1)) := hX.comp heMax
    have hskip : ∀ {β βΓ : Type} [Finite βΓ] {ea : β → List βΓ} {e f : β → ℕ},
        PT ea U1 e → PT ea U1 f → PT ea U1 (fun z => skipIdx (e z) (f z)) := by
      intro β βΓ _ ea e f he hf
      exact (pite (plt hf he) hf (padd hf (pconst 1))).of_eq fun _ => by simp [skipIdx_eq_ite]
    have hunskip : ∀ {β βΓ : Type} [Finite βΓ] {ea : β → List βΓ} {e f : β → ℕ},
        PT ea U1 e → PT ea U1 f → PT ea U1 (fun z => unskipIdx (e z) (f z)) := by
      intro β βΓ _ ea e f he hf
      exact (pite (plt hf he) hf (psub hf (pconst 1))).of_eq fun _ => by simp [unskipIdx_eq_ite]
    have hsP : PT encP reRat
        (fun p : (γ × ℚ) × List ℚ =>
          qSum ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 * p.2.getD j 0)) := by
      have h1 := ((pfst.comp hCapsP).prodMk (hskip (pfst.comp heMaxP) psnd)).comp
        (ptListGetD reRat 0)
      have h2 := ((pfst.comp hY).prodMk psnd).comp (ptListGetD reRat 0)
      exact Optimization.RationalEllipsoid.computableInPolyTime_qSum'
        (ptListBuildRange hdP (ptRatMul h1 h2))
    have hliftP : PT encP (reList reRat)
        (fun p : (γ × ℚ) × List ℚ => liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2) := by
      have hF : PT (PL encP U1) encP Prod.fst := pfst
      have heq := peq psnd (hF.comp heMaxP)
      have hcMaxQ := ((hF.comp hCapsP).prodMk (hF.comp heMaxP)).comp (ptListGetD reRat 0)
      have hbr1 := ptRatDiv (ptRatSub (pconst 1) (hF.comp hsP)) hcMaxQ
      have hbr2 := ((hF.comp hY).prodMk (hunskip (hF.comp heMaxP) psnd)).comp
        (ptListGetD reRat 0)
      exact (ptListBuildRange hmP (pite heq hbr1 hbr2)).of_eq fun _ => by simp [liftSimplex]
    -- Find first negative coordinate index `< d`, or `d` if none exists:
    have hnegIdx : PT encP U1
        (fun p : (γ × ℚ) × List ℚ =>
          ((List.range ((caps p.1.1).length - 1)).find? fun j =>
            decide (p.2.getD j 0 < 0)).getD ((caps p.1.1).length - 1)) := by
      let rawStep : (((γ × ℚ) × List ℚ) × ℕ) × List Bool → List Bool := fun q =>
        let d := (caps q.1.1.1.1).length - 1
        if q.2.length < d then q.2
        else if q.1.1.2.getD q.1.2 0 < 0 then List.replicate q.1.2 true
        else q.2
      have hstep : PT (PL (PL encP U1) RawB) RawB rawStep := by
        have hP1 : PT (PL (PL encP U1) RawB) encP (fun q => q.1.1) := pfst.comp pfst
        have hJ : PT (PL (PL encP U1) RawB) U1 (fun q => q.1.2) := pfst.comp psnd
        have hAcc : PT (PL (PL encP U1) RawB) U1 (fun q => q.2.length) := plen psnd
        have hlt := ptRatLt (((hP1.comp hY).prodMk hJ).comp (ptListGetD reRat 0)) (pconst 0)
        have hrep : PT (PL (PL encP U1) RawB) RawB (fun q => List.replicate q.1.2 true) :=
          ptToRaw (hJ.comp ptU1ToUnary)
        exact (pite (plt hAcc (hP1.comp hdP)) psnd (pite hlt hrep psnd)).of_eq fun _ => by
          simp [rawStep]
      have hiter_eq : ∀ (p : (γ × ℚ) × List ℚ) (k : ℕ), k ≤ (caps p.1.1).length - 1 →
          iterUnary rawStep (fun q => List.replicate ((caps q.1.1).length - 1) true) p k =
            List.replicate (((List.range k).find? fun j =>
              decide (p.2.getD j 0 < 0)).getD ((caps p.1.1).length - 1)) true := by
        intro p k hk
        induction k with
        | zero => rw [iterUnary_zero]; simp
        | succ k ih =>
            rw [iterUnary_succ, ih (by omega), List.range_succ, List.find?_append]
            dsimp only [rawStep]
            simp only [List.length_replicate]
            cases hf : (List.range k).find? fun j => decide (p.2.getD j 0 < 0) with
            | some t =>
                have ht : t < (caps p.1.1).length - 1 := by
                  have := List.mem_range.mp (List.mem_of_find?_eq_some hf); omega
                simp [ht]
            | none =>
                simp only [Option.getD_none, lt_self_iff_false, ↓reduceIte, Option.none_or,
                  List.find?_cons, List.find?_nil]
                by_cases hlt : p.2.getD k 0 < 0
                · simp only [hlt, ↓reduceIte, decide_true, Option.getD_some]
                · simp only [hlt, ↓reduceIte, decide_false, Option.getD_none]
      obtain ⟨Bp, hBp⟩ := hCapsP.exists_output_length_poly
      have hiter := ComputableInPolyTime.iterate_unary (ea := encP)
        hdP (ptToRaw (hdP.comp ptU1ToUnary)) hstep Bp fun p i hi => by
          change (iterUnary rawStep (fun q => List.replicate ((caps q.1.1).length - 1) true) p
            i).length ≤ _
          rw [hiter_eq p i hi, List.length_replicate]
          have hle : (((List.range i).find? fun j =>
              decide (p.2.getD j 0 < 0)).getD ((caps p.1.1).length - 1)) ≤
              (caps p.1.1).length := by
            cases hf : (List.range i).find? fun j => decide (p.2.getD j 0 < 0) with
            | none => simp only [Option.getD_none]; omega
            | some t =>
                have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
                simp only [Option.getD_some]; omega
          have hlen := Optimization.RationalEllipsoid.length_le_encList reRat (caps p.1.1)
          exact (hle.trans hlen).trans (hBp p)
      exact (plen hiter).of_eq fun p => by
        change (iterUnary rawStep (fun q => List.replicate ((caps q.1.1).length - 1) true) p
          ((caps p.1.1).length - 1)).length = _
        rw [hiter_eq p _ le_rfl, List.length_replicate]
    have hbr_some : PT encP (reOption (reList reRat))
        (fun p : (γ × ℚ) × List ℚ =>
          let j := ((List.range ((caps p.1.1).length - 1)).find? fun j =>
            decide (p.2.getD j 0 < 0)).getD ((caps p.1.1).length - 1)
          some ((List.range ((caps p.1.1).length - 1)).map fun k =>
            if k = j then (-1 : ℚ) else 0)) :=
      ((ptListBuildRange hdP
        (pite (peq psnd (pfst.comp hnegIdx)) (pconst (-1)) (pconst 0))).comp
        (ptOptionSome (reList reRat))).of_eq fun _ => by simp
    have hbr_s1 : PT encP (reOption (reList reRat))
        (fun p : (γ × ℚ) × List ℚ =>
          some ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0)) :=
      (ptListBuildRange hdP
        (((pfst.comp hCapsP).prodMk (hskip (pfst.comp heMaxP) psnd)).comp
          (ptListGetD reRat 0))).comp (ptOptionSome (reList reRat))
    have huP : PT encP (reList reRat)
        (fun p : (γ × ℚ) × List ℚ =>
          uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)) :=
      (ptPairMk hX hliftP).comp huAp
    have hvalP : PT encP reRat
        (fun p : (γ × ℚ) × List ℚ =>
          qDot (caps p.1.1).length (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)
            (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2))) :=
      Optimization.RationalEllipsoid.computableInPolyTime_qDot hmPU hliftP huP
    have hbr_cut : PT encP (reOption (reList reRat))
        (fun p : (γ × ℚ) × List ℚ =>
          some ((List.range ((caps p.1.1).length - 1)).map fun j =>
            ((caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 /
              (caps p.1.1).getD (maxCapIdx (caps p.1.1)) 0) *
              (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)).getD
                (maxCapIdx (caps p.1.1)) 0 -
              (uAp p.1.1 (liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2)).getD
                (skipIdx (maxCapIdx (caps p.1.1)) j) 0)) := by
      have hF : PT (PL encP U1) encP Prod.fst := pfst
      have hcj := ((hF.comp hCapsP).prodMk (hskip (hF.comp heMaxP) psnd)).comp
        (ptListGetD reRat 0)
      have hcmax := ((hF.comp hCapsP).prodMk (hF.comp heMaxP)).comp (ptListGetD reRat 0)
      have humax := ((hF.comp huP).prodMk (hF.comp heMaxP)).comp (ptListGetD reRat 0)
      have huj := ((hF.comp huP).prodMk (hskip (hF.comp heMaxP) psnd)).comp
        (ptListGetD reRat 0)
      exact (ptListBuildRange hdP (ptRatSub (ptRatMul (ptRatDiv hcj hcmax) humax) huj)).comp
        (ptOptionSome (reList reRat))
    have hbr_none : PT encP (reOption (reList reRat))
        (fun p : (γ × ℚ) × List ℚ =>
          let s := qSum ((List.range ((caps p.1.1).length - 1)).map fun j =>
            (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 * p.2.getD j 0)
          if 1 < s then
            some ((List.range ((caps p.1.1).length - 1)).map fun j =>
              (caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0)
          else
            let lam := liftSimplex (caps p.1.1) (maxCapIdx (caps p.1.1)) p.2
            let u := uAp p.1.1 lam
            if qDot (caps p.1.1).length lam u < p.1.2 then
              some ((List.range ((caps p.1.1).length - 1)).map fun j =>
                ((caps p.1.1).getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0 /
                  (caps p.1.1).getD (maxCapIdx (caps p.1.1)) 0) *
                  u.getD (maxCapIdx (caps p.1.1)) 0 -
                  u.getD (skipIdx (maxCapIdx (caps p.1.1)) j) 0)
            else none) :=
      (pite (ptRatLt (pconst 1) hsP) hbr_s1
        (pite (ptRatLt hvalP hTau) hbr_cut (pconst none))).of_eq fun _ => by simp
    exact (pite (plt hnegIdx hdP) hbr_some hbr_none).of_eq fun p => by
      rw [simplexSepOracle_eq]
      dsimp only [Function.comp_apply]
      cases hf : (List.range ((caps p.1.1).length - 1)).find?
          (fun j => decide (p.2.getD j 0 < 0)) with
      | none => simp
      | some j =>
          have hj : j < (caps p.1.1).length - 1 :=
            List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp [hj]
  -- Binary search step `binStepFn x ab` is polynomial-time:
  let binStepFn : γ → ℕ × ℕ → ℕ × ℕ := fun x ab =>
    let mid := (ab.1 + ab.2) / 2
    let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
      ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
    let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
      (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
    let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
    let tau := lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)
    let par := Optimization.RationalEllipsoid.mkParams ((caps x).length - 1)
      (((eps x / 4) * (eps x / 4)) / ((4 * ((caps x).length : ℚ)) * qSum (caps x)))
      ((1 : ℚ) / minCapVal (caps x)) []
    let init := Optimization.RationalEllipsoid.initState ((caps x).length - 1)
      ((1 : ℚ) / minCapVal (caps x)) []
    match Optimization.RationalEllipsoid.run par
        (simplexSepOracle (caps x) (maxCapIdx (caps x)) tau (uAp x)) init with
    | some _ => (mid, ab.2)
    | none => (ab.1, mid)
  have hbinStep : PT (rePair encIn (rePair reNat reNat)) (rePair reNat reNat)
      (fun q => binStepFn q.1 q.2) := by
    let encQ := rePair encIn (rePair reNat reNat)
    have hX : PT encQ encIn (fun q : γ × (ℕ × ℕ) => q.1) := ptPairFst _ _
    have hA : PT encQ reNat (fun q : γ × (ℕ × ℕ) => q.2.1) :=
      (ptPairSnd _ _).comp (ptPairFst _ _)
    have hB : PT encQ reNat (fun q : γ × (ℕ × ℕ) => q.2.2) :=
      (ptPairSnd _ _).comp (ptPairSnd _ _)
    have hmid : PT encQ reNat (fun q : γ × (ℕ × ℕ) => (q.2.1 + q.2.2) / 2) :=
      ptBinDiv (ptBinAdd hA hB) (pconst 2)
    have htau : PT encQ reRat
        (fun q : γ × (ℕ × ℕ) =>
          let x := q.1
          let mid := (q.2.1 + q.2.2) / 2
          let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
            ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
          let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
            (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
          let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
          lo0 + ((mid : ℚ) / (scale : ℚ)) * (hi0 - lo0)) :=
      ptRatAdd (hX.comp hv0)
        (ptRatMul (ptRatDiv (hmid.comp ptRatNatCast) ((hX.comp hscale).comp ptRatNatCast))
          (ptRatSub (hX.comp hhi0) (hX.comp hv0)))
    have hrun := Optimization.RationalEllipsoid.computableInPolyTime_run
      (sep := fun (p : γ × ℚ) (y : List ℚ) =>
        simplexSepOracle (caps p.1) (maxCapIdx (caps p.1)) p.2 (uAp p.1) y)
      (hX.comp hpar) (ptPairMk hX htau) (hX.comp hinit) hsep_poly
    exact (ptOptionElim ([] : List ℚ) hrun (ptPairMk hA hmid)
      (ptPairMk (pfst.comp hmid) (pfst.comp hB))).of_eq fun q => by
        dsimp only [Function.comp_apply, binStepFn]
        cases Optimization.RationalEllipsoid.run _ _ _ <;> rfl
  -- Iterate `hbinStep` for `T` steps starting from `(0, scale)`:
  have hbinIter : PT encIn (rePair reNat reNat)
      (fun x =>
        let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        (binStepFn x)^[(Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size] (0, scale)) := by
    let rawStep : (γ × ℕ) × List Bool → List Bool :=
      fun p => rePair reNat reNat (binStepFn p.1.1 (decNatPair p.2))
    have hrawStep : PT (PL (PL encIn U1) RawB) RawB rawStep :=
      ptToRaw ((ptPairMk (pfst.comp pfst) (psnd.comp ptDecNatPair)).comp hbinStep)
    have hiter_eq : ∀ x k,
        iterUnary rawStep (fun y => rePair reNat reNat (0,
            2 ^ (Int.toNat (Rat.floor ((qSum (caps y) / minCapVal (caps y)) / (eps y / 4))) +
              1).size)) x k =
          rePair reNat reNat ((binStepFn x)^[k] (0,
            2 ^ (Int.toNat (Rat.floor ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) +
              1).size)) := fun x k => by
      induction k with
      | zero => rw [iterUnary_zero]; rfl
      | succ k ih =>
          rw [iterUnary_succ, ih, Function.iterate_succ_apply']
          dsimp only [rawStep]; rw [decNatPair_encPair]
    obtain ⟨BT, hBT⟩ := hT.exists_output_length_poly
    have hiter := ComputableInPolyTime.iterate_unary (ea := encIn)
      hT (ptToRaw (ptPairMk (pconst 0) hscale)) hrawStep
      (Polynomial.C 3 * BT + Polynomial.C 5) fun x i _ => by
        rw [hiter_eq]
        set T := (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        have hle_scale : ∀ k,
            ((binStepFn x)^[k] (0, 2 ^ T)).1 ≤ 2 ^ T ∧
            ((binStepFn x)^[k] (0, 2 ^ T)).2 ≤ 2 ^ T := by
          intro k
          induction k with
          | zero => exact ⟨Nat.zero_le _, le_rfl⟩
          | succ k ih =>
              rw [Function.iterate_succ_apply']
              obtain ⟨h1, h2⟩ := ih
              set ab := (binStepFn x)^[k] (0, 2 ^ T)
              dsimp only [binStepFn]
              cases Optimization.RationalEllipsoid.run _ _ _ <;> dsimp only <;> omega
        obtain ⟨h1, h2⟩ := hle_scale i
        have hs1 : ((binStepFn x)^[i] (0, 2 ^ T)).1.size ≤ T + 1 :=
          (Nat.size_le_size h1).trans (by rw [Nat.size_pow])
        have hs2 : ((binStepFn x)^[i] (0, 2 ^ T)).2.size ≤ T + 1 :=
          (Nat.size_le_size h2).trans (by rw [Nat.size_pow])
        have hBTx : T ≤ BT.eval (encIn x).length := by
          simpa [U1, unaryUnit_def] using hBT x
        simp only [Optimization.RationalEllipsoid.length_encPair,
          Optimization.RationalEllipsoid.length_encNat, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C]
        omega
    exact ofEnc hiter fun x => (hiter_eq x _).symm
  have hbr_main : PT encIn reRat
      (fun x =>
        let scale : ℕ := 2 ^ (Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size
        let lo0 := qDot (caps x).length (List.replicate (caps x).length (1 / qSum (caps x)))
          (uAp x (List.replicate (caps x).length (1 / qSum (caps x))))
        let hi0 := (qSum (caps x) / minCapVal (caps x)) * lo0
        let final := (binStepFn x)^[(Int.toNat (Rat.floor
          ((qSum (caps x) / minCapVal (caps x)) / (eps x / 4))) + 1).size] (0, scale)
        let hi := lo0 + ((final.2 : ℚ) / (scale : ℚ)) * (hi0 - lo0)
        hi / (1 - eps x / 4)) :=
    ptRatDiv
      (ptRatAdd hv0
        (ptRatMul (ptRatDiv ((hbinIter.comp (ptPairSnd _ _)).comp ptRatNatCast)
          (hscale.comp ptRatNatCast)) (ptRatSub hhi0 hv0)))
      (ptRatSub (pconst 1) hdelta)
  exact (pite hm_eq0 (pconst 0)
    (pite hm_eq1 hbr1 (pite hv0_le0 (pconst 0) hbr_main))).of_eq fun x => by
      simp only [binStepFn, decide_eq_true_eq]; rfl

/-! ### 5. Specializations to dynamic and two-path encoded congestion instances -/

/-- Dynamic minimum-congestion algorithm built from a linear-cost approximation oracle `alg` and
accuracy parameter `ε`. -/
def congestionFromLinearCostOracle (alg : EncodedLinearCostInstance → List ℚ) (eps : ℚ)
    (inst : EncodedCongestionInstance) : ℚ :=
  ellipsoidCongestionSearch inst.capacities eps fun costs => alg (inst.withCosts costs)

/-- Two-path-restricted minimum-congestion algorithm built from a two-path linear-cost
approximation oracle `alg` and accuracy parameter `ε`. -/
def twoPathCongestionFromLinearCostOracle (alg : EncodedTwoPathLinearCostInstance → List ℚ)
    (eps : ℚ) (inst : EncodedTwoPathCongestionInstance) : ℚ :=
  ellipsoidCongestionSearch inst.capacities eps fun costs => alg (inst.withCosts costs)

/-- **Polynomial-time Lagrange-dual reduction (dynamic routing)**: any polynomial-time
`α`-approximation algorithm for dynamic linear-cost robust network design yields, for every
rational `0 < ε ≤ 1`, a polynomial-time `(1 + ε) α`-approximation algorithm for dynamic minimum
congestion. -/
theorem polytime_congestion_of_linearCost_oracle
    {alg : EncodedLinearCostInstance → List ℚ}
    {αLin : EncodedLinearCostInstance → ℝ} {αCong : EncodedCongestionInstance → ℝ}
    (halg_poly : MultiTapePolyTime alg encEncodedLinearCostInstance (encList encRat))
    (halg_approx : IsLinearCostVectorApprox alg αLin)
    (hα_le : ∀ inst costs, inst.WellFormed → (inst.withCosts costs).WellFormed →
      αLin (inst.withCosts costs) ≤ αCong inst)
    (hα_one : ∀ inst, inst.WellFormed → 1 ≤ αCong inst)
    {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    MultiTapePolyTime (congestionFromLinearCostOracle alg eps)
      encEncodedCongestionInstance encRat ∧
    IsCongestionApprox (congestionFromLinearCostOracle alg eps)
      (fun inst => (1 + (eps : ℝ)) * αCong inst) := by
  constructor
  · unfold congestionFromLinearCostOracle
    have hEnc : ∀ inst : EncodedCongestionInstance, encEncodedCongestionInstance inst =
        rePair encEncodedNetwork (rePair (reList reRat) encEncodedPolytope)
          (inst.network, inst.capacities, inst.polytope) := fun inst => by
      rw [encEncodedCongestionInstance_apply, encPair_eq_re, encPair_eq_re,
        encList_eq_re, encRat_eq_re]
    have hcaps : MultiTapePolyTime EncodedCongestionInstance.capacities
        encEncodedCongestionInstance (encList encRat) := by
      rw [encList_eq_re, encRat_eq_re]
      exact reenc ((ptPairSnd encEncodedNetwork _).comp (ptPairFst (reList reRat) _))
        (fun inst => (inst.network, inst.capacities, inst.polytope)) hEnc (fun _ => rfl)
    refine computableInPolyTime_ellipsoidCongestionSearch hcaps (pconst eps) ?_
    have hwc : MultiTapePolyTime
        (fun p : EncodedCongestionInstance × List ℚ => p.1.withCosts p.2)
        (encPair encEncodedCongestionInstance (encList encRat)) encEncodedLinearCostInstance := by
      rw [encPair_eq_re, encList_eq_re, encRat_eq_re]
      have h1 := ptPairFst encEncodedCongestionInstance (reList reRat)
      have hnet : PT (rePair encEncodedCongestionInstance (reList reRat)) encEncodedNetwork
          (fun p => p.1.network) :=
        h1.comp (reenc (ptPairFst encEncodedNetwork _)
          (fun inst => (inst.network, inst.capacities, inst.polytope)) hEnc (fun _ => rfl))
      have hpoly : PT (rePair encEncodedCongestionInstance (reList reRat)) encEncodedPolytope
          (fun p => p.1.polytope) :=
        h1.comp (reenc ((ptPairSnd encEncodedNetwork _).comp (ptPairSnd (reList reRat) _))
          (fun inst => (inst.network, inst.capacities, inst.polytope)) hEnc (fun _ => rfl))
      exact ofEnc (ptPairMk hnet
        (ptPairMk (ptPairSnd encEncodedCongestionInstance (reList reRat)) hpoly)) fun p => by
          rw [encEncodedLinearCostInstance_apply, encPair_eq_re, encPair_eq_re,
            encList_eq_re, encRat_eq_re]; rfl
    exact hwc.comp halg_poly
  · rw [isCongestionApprox_iff]
    intro inst hwf
    have hwf_d := (EncodedCongestionInstance.wellFormed_iff inst).mp hwf
    have hcaps_len : inst.capacities.length = inst.network.edges.length := hwf_d.2.2.1
    have hspec := ellipsoidCongestionSearch_spec (caps := inst.capacities)
      (hm := hcaps_len ▸ hwf_d.2.1) (hc_pos := hwf_d.2.2.2.1)
      (heps_pos := heps_pos) (heps_le := heps_le)
      (U := {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet})
      (hU_poly := by
        obtain ⟨m, A, b, hEq⟩ := isMatrixPolyhedron_iff.mp (inst.isMatrixPolyhedron_capSet hwf)
        refine isMatrixPolyhedron_iff.mpr
          ⟨m, Matrix.of fun i j => A i (Fin.cast hcaps_len j), b, ?_⟩
        ext u
        simp only [Set.mem_ofPred_eq, hEq]
        constructor <;> intro h i
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply]
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len.symm) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply])
      (hU_ne := by
        obtain ⟨u, hu⟩ := hwf_d.2.2.2.2.2.2.2
        refine ⟨u ∘ Fin.cast hcaps_len, ?_⟩
        change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
        have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
        rw [hcomp]; exact hu)
      (hU_nn := fun u hu e =>
        (mem_dynCapSet_iff.mp (EncodedCongestionInstance.capSet_eq _ ▸ hu)).1
          (Fin.cast hcaps_len e))
      (hα := hα_one inst hwf)
      (uAp := fun costs => alg (inst.withCosts costs))
      (huAp := fun costs hlen hnn => by
        have hwf' := inst.wellFormed_withCosts hwf (hlen.trans hcaps_len) hnn
        have hlen' : inst.capacities.length = (inst.withCosts costs).network.edges.length :=
          hcaps_len
        obtain ⟨h1, h2, h3⟩ := (isLinearCostVectorApprox_iff.mp halg_approx)
          (inst.withCosts costs) hwf'
        refine ⟨h1.trans hcaps_len.symm, ?_, ?_⟩
        · change ((fun e : Fin inst.capacities.length =>
            ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) ∈
              inst.capSet
          have hfn :
              ((fun e : Fin inst.capacities.length =>
                ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) =
              fun e : Fin inst.network.edges.length =>
                ((alg (inst.withCosts costs)).getD e.val 0 : ℝ) := by
            ext e; simp
          rw [hfn, ← EncodedCongestionInstance.withCosts_capSet inst costs]
          exact h2
        · have hle_α := hα_le inst costs hwf hwf'
          have hsum_eq :
              (∑ e : Fin inst.capacities.length,
                (costs.getD e.val 0 : ℝ) * ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) =
              ∑ e : Fin (inst.withCosts costs).network.edges.length,
                (inst.withCosts costs).costVec e * ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)
                  := by
            refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
            rw [EncodedLinearCostInstance.costVec_eq_getD,
              EncodedCongestionInstance.withCosts_costs]
            simp [finCongr_apply]
          have hmin_eq :
              minLinearCost (fun e : Fin inst.capacities.length => (costs.getD e.val 0 : ℝ))
                {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
              (inst.withCosts costs).optCost := by
            rw [EncodedLinearCostInstance.optCost_eq, minLinearCost_eq_sInf, minLinearCost_eq_sInf]
            congr 1; ext v; constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen'.symm,
                (EncodedCongestionInstance.withCosts_capSet inst costs).symm ▸ hu, ?_⟩
              refine (Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_).symm
              rw [EncodedLinearCostInstance.costVec_eq_getD,
                EncodedCongestionInstance.withCosts_costs]
              simp [Function.comp_apply, finCongr_apply]
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen', ?_, ?_⟩
              · change (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm ∈ inst.capSet
                rw [EncodedCongestionInstance.withCosts_capSet inst costs] at hu
                have hcomp : (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm = u := by ext e; simp
                rw [hcomp]; exact hu
              · refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
                rw [EncodedLinearCostInstance.costVec_eq_getD,
                  EncodedCongestionInstance.withCosts_costs]
                simp [Function.comp_apply, finCongr_apply]
          have hopt_nn : 0 ≤ (inst.withCosts costs).optCost := by
            rw [EncodedLinearCostInstance.optCost_eq]
            exact minLinearCost_nonneg (EncodedLinearCostInstance.costVec_nonneg hwf')
              fun _ hu => (mem_dynCapSet_iff.mp (EncodedLinearCostInstance.capSet_eq _ ▸ hu)).1
          rw [hsum_eq, hmin_eq]
          exact h3.trans (mul_le_mul_of_nonneg_right hle_α hopt_nn))
    -- Transport `minCongestion` back along `hcaps_len`.
    have hmc_eq :
        minCongestion (fun e : Fin inst.capacities.length => (inst.capacities.getD e.val 0 : ℝ))
          {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
        inst.optCongestion := by
      rw [EncodedCongestionInstance.optCongestion_eq, minCongestion_eq_sInf, minCongestion_eq_sInf]
      congr 1; ext β; constructor
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len.symm, hu, fun e => ?_⟩
        simpa [EncodedCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
          hle (Fin.cast hcaps_len.symm e)
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len, ?_, fun e => ?_⟩
        · change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
          have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
          rw [hcomp]; exact hu
        · simpa [EncodedCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
            hle (Fin.cast hcaps_len e)
    dsimp only at hspec
    rw [hmc_eq] at hspec
    exact hspec

/-- **Polynomial-time Lagrange-dual reduction (two-path routing)**: any polynomial-time
`α`-approximation algorithm for two-path-restricted linear-cost robust network design yields, for
every rational `0 < ε ≤ 1`, a polynomial-time `(1 + ε) α`-approximation algorithm for
two-path-restricted minimum congestion. -/
theorem polytime_twoPath_congestion_of_linearCost_oracle
    {alg : EncodedTwoPathLinearCostInstance → List ℚ}
    {αLin : EncodedTwoPathLinearCostInstance → ℝ}
    {αCong : EncodedTwoPathCongestionInstance → ℝ}
    (halg_poly : MultiTapePolyTime alg encEncodedTwoPathLinearCostInstance (encList encRat))
    (halg_approx : IsTwoPathLinearCostVectorApprox alg αLin)
    (hα_le : ∀ inst costs, inst.WellFormed → (inst.withCosts costs).WellFormed →
      αLin (inst.withCosts costs) ≤ αCong inst)
    (hα_one : ∀ inst, inst.WellFormed → 1 ≤ αCong inst)
    {eps : ℚ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    MultiTapePolyTime (twoPathCongestionFromLinearCostOracle alg eps)
      encEncodedTwoPathCongestionInstance encRat ∧
    IsTwoPathCongestionApprox (twoPathCongestionFromLinearCostOracle alg eps)
      (fun inst => (1 + (eps : ℝ)) * αCong inst) := by
  constructor
  · unfold twoPathCongestionFromLinearCostOracle
    let ePaths := encList (encList (encList (encPair encNat encBool)))
    have hEnc : ∀ inst : EncodedTwoPathCongestionInstance,
        encEncodedTwoPathCongestionInstance inst =
          rePair encEncodedNetwork
            (rePair (reList reRat) (rePair ePaths encEncodedPolytope))
            (inst.network, inst.capacities, inst.paths, inst.polytope) := fun inst => by
      rw [encEncodedTwoPathCongestionInstance_apply, encPair_eq_re, encPair_eq_re,
        encPair_eq_re, encList_eq_re, encRat_eq_re]
    have hcaps : MultiTapePolyTime EncodedTwoPathCongestionInstance.capacities
        encEncodedTwoPathCongestionInstance (encList encRat) := by
      rw [encList_eq_re, encRat_eq_re]
      exact reenc ((ptPairSnd encEncodedNetwork _).comp (ptPairFst (reList reRat) _))
        (fun inst => (inst.network, inst.capacities, inst.paths, inst.polytope)) hEnc (fun _ => rfl)
    refine computableInPolyTime_ellipsoidCongestionSearch hcaps (pconst eps) ?_
    have hwc : MultiTapePolyTime
        (fun p : EncodedTwoPathCongestionInstance × List ℚ => p.1.withCosts p.2)
        (encPair encEncodedTwoPathCongestionInstance (encList encRat))
        encEncodedTwoPathLinearCostInstance := by
      rw [encPair_eq_re, encList_eq_re, encRat_eq_re]
      have h1 := ptPairFst encEncodedTwoPathCongestionInstance (reList reRat)
      have hnet : PT (rePair encEncodedTwoPathCongestionInstance (reList reRat)) encEncodedNetwork
          (fun p => p.1.network) :=
        h1.comp (reenc (ptPairFst encEncodedNetwork _)
          (fun inst => (inst.network, inst.capacities, inst.paths, inst.polytope)) hEnc
          (fun _ => rfl))
      have hpaths : PT (rePair encEncodedTwoPathCongestionInstance (reList reRat)) ePaths
          (fun p => p.1.paths) :=
        h1.comp (reenc (((ptPairSnd encEncodedNetwork _).comp (ptPairSnd (reList reRat) _)).comp
            (ptPairFst ePaths encEncodedPolytope))
          (fun inst => (inst.network, inst.capacities, inst.paths, inst.polytope)) hEnc
          (fun _ => rfl))
      have hpoly : PT (rePair encEncodedTwoPathCongestionInstance (reList reRat)) encEncodedPolytope
          (fun p => p.1.polytope) :=
        h1.comp (reenc (((ptPairSnd encEncodedNetwork _).comp (ptPairSnd (reList reRat) _)).comp
            (ptPairSnd ePaths encEncodedPolytope))
          (fun inst => (inst.network, inst.capacities, inst.paths, inst.polytope)) hEnc
          (fun _ => rfl))
      exact ofEnc (ptPairMk hnet
        (ptPairMk (ptPairSnd encEncodedTwoPathCongestionInstance (reList reRat))
          (ptPairMk hpaths hpoly))) fun p => by
          rw [encEncodedTwoPathLinearCostInstance_apply, encPair_eq_re, encPair_eq_re,
            encPair_eq_re, encList_eq_re, encRat_eq_re]; rfl
    exact hwc.comp halg_poly
  · rw [isTwoPathCongestionApprox_iff]
    intro inst hwf
    have hwf_d := (EncodedTwoPathCongestionInstance.wellFormed_iff inst).mp hwf
    have hcaps_len : inst.capacities.length = inst.network.edges.length := hwf_d.2.2.1
    have hspec := ellipsoidCongestionSearch_spec (caps := inst.capacities)
      (hm := hcaps_len ▸ hwf_d.2.1) (hc_pos := hwf_d.2.2.2.1)
      (heps_pos := heps_pos) (heps_le := heps_le)
      (U := {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet})
      (hU_poly := by
        obtain ⟨m, A, b, hEq⟩ := isMatrixPolyhedron_iff.mp (inst.isMatrixPolyhedron_capSet hwf)
        refine isMatrixPolyhedron_iff.mpr
          ⟨m, Matrix.of fun i j => A i (Fin.cast hcaps_len j), b, ?_⟩
        ext u
        simp only [Set.mem_ofPred_eq, hEq]
        constructor <;> intro h i
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply]
        · have hi := h i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
          refine le_trans (le_of_eq ?_) hi
          refine Fintype.sum_equiv (finCongr hcaps_len.symm) _ _ fun e => ?_
          simp [Function.comp_apply, finCongr_apply])
      (hU_ne := by
        obtain ⟨u, hu⟩ := hwf_d.2.2.2.2.2.2.2.2
        refine ⟨u ∘ Fin.cast hcaps_len, ?_⟩
        change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
        have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
        rw [hcomp]; exact hu)
      (hU_nn := fun u hu e =>
        (mem_pathCapSet_iff.mp (EncodedTwoPathCongestionInstance.capSet_eq _ ▸ hu)).1
          (Fin.cast hcaps_len e))
      (hα := hα_one inst hwf)
      (uAp := fun costs => alg (inst.withCosts costs))
      (huAp := fun costs hlen hnn => by
        have hwf' := inst.wellFormed_withCosts hwf (hlen.trans hcaps_len) hnn
        have hlen' : inst.capacities.length = (inst.withCosts costs).network.edges.length :=
          hcaps_len
        obtain ⟨h1, h2, h3⟩ := (isTwoPathLinearCostVectorApprox_iff.mp halg_approx)
          (inst.withCosts costs) hwf'
        refine ⟨h1.trans hcaps_len.symm, ?_, ?_⟩
        · change ((fun e : Fin inst.capacities.length =>
            ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) ∈
              inst.capSet
          have hfn :
              ((fun e : Fin inst.capacities.length =>
                ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) ∘ Fin.cast hcaps_len.symm) =
              fun e : Fin inst.network.edges.length =>
                ((alg (inst.withCosts costs)).getD e.val 0 : ℝ) := by
            ext e; simp
          rw [hfn, ← EncodedTwoPathCongestionInstance.withCosts_capSet inst costs]
          exact h2
        · have hle_α := hα_le inst costs hwf hwf'
          have hsum_eq :
              (∑ e : Fin inst.capacities.length,
                (costs.getD e.val 0 : ℝ) * ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)) =
              ∑ e : Fin (inst.withCosts costs).network.edges.length,
                (inst.withCosts costs).costVec e * ((alg (inst.withCosts costs)).getD e.val 0 : ℝ)
                  := by
            refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
            rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
              EncodedTwoPathCongestionInstance.withCosts_costs]
            simp [finCongr_apply]
          have hmin_eq :
              minLinearCost (fun e : Fin inst.capacities.length => (costs.getD e.val 0 : ℝ))
                {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
              (inst.withCosts costs).optCost := by
            rw [EncodedTwoPathLinearCostInstance.optCost_eq, minLinearCost_eq_sInf,
              minLinearCost_eq_sInf]
            congr 1; ext v; constructor
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen'.symm,
                (EncodedTwoPathCongestionInstance.withCosts_capSet inst costs).symm ▸ hu, ?_⟩
              refine (Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_).symm
              rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
                EncodedTwoPathCongestionInstance.withCosts_costs]
              simp [Function.comp_apply, finCongr_apply]
            · rintro ⟨u, hu, rfl⟩
              refine ⟨u ∘ Fin.cast hlen', ?_, ?_⟩
              · change (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm ∈ inst.capSet
                rw [EncodedTwoPathCongestionInstance.withCosts_capSet inst costs] at hu
                have hcomp : (u ∘ Fin.cast hlen') ∘ Fin.cast hlen'.symm = u := by ext e; simp
                rw [hcomp]; exact hu
              · refine Fintype.sum_equiv (finCongr hlen') _ _ fun e => ?_
                rw [EncodedTwoPathLinearCostInstance.costVec_eq_getD,
                  EncodedTwoPathCongestionInstance.withCosts_costs]
                simp [Function.comp_apply, finCongr_apply]
          have hopt_nn : 0 ≤ (inst.withCosts costs).optCost := by
            rw [EncodedTwoPathLinearCostInstance.optCost_eq]
            exact minLinearCost_nonneg (EncodedTwoPathLinearCostInstance.costVec_nonneg hwf')
              fun _ hu => (mem_pathCapSet_iff.mp
                (EncodedTwoPathLinearCostInstance.capSet_eq _ ▸ hu)).1
          rw [hsum_eq, hmin_eq]
          exact h3.trans (mul_le_mul_of_nonneg_right hle_α hopt_nn))
    have hmc_eq :
        minCongestion (fun e : Fin inst.capacities.length => (inst.capacities.getD e.val 0 : ℝ))
          {u | (u ∘ Fin.cast hcaps_len.symm) ∈ inst.capSet} =
        inst.optCongestion := by
      rw [EncodedTwoPathCongestionInstance.optCongestion_eq, minCongestion_eq_sInf,
        minCongestion_eq_sInf]
      congr 1; ext β; constructor
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len.symm, hu, fun e => ?_⟩
        simpa [EncodedTwoPathCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
          hle (Fin.cast hcaps_len.symm e)
      · rintro ⟨hβ, u, hu, hle⟩
        refine ⟨hβ, u ∘ Fin.cast hcaps_len, ?_, fun e => ?_⟩
        · change (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm ∈ inst.capSet
          have hcomp : (u ∘ Fin.cast hcaps_len) ∘ Fin.cast hcaps_len.symm = u := by ext e; simp
          rw [hcomp]; exact hu
        · simpa [EncodedTwoPathCongestionInstance.capacityVec_eq_getD, Function.comp_apply] using
            hle (Fin.cast hcaps_len e)
    dsimp only at hspec
    rw [hmc_eq] at hspec
    exact hspec

end RobustNetwork

end PaperLib
