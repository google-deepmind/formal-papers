/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Floor
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
public import PaperLib.Computability.Complexity.PvsNP
public import PaperLib.Computability.Complexity.SharpModP
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.OracleSimulation
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
/-!
# Rational Counting Turing Reductions, Batch Composition, and Lagrange Interpolation
Polynomial-time rational counting Turing reductions, batch reductions, and exact Lagrange
interpolation over `ℚ`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
public section
namespace PaperLib
namespace Computability
open _root_.Computability PaperLib.Computability.PolyCombinators PaperLib.Complexity
open PaperLib.Computability.Complexity Polynomial Turing
/-- Prefix-free signed binary encoding of integers (`encodeSignedBinaryInt`). -/
@[expose] def encIntBin : ℤ ↪ List Bool := ⟨encodeSignedBinaryInt, encodeSignedBinaryInt_injective⟩
/-- Prefix-free binary encoding of rationals `q ↦ (q.num, q.den)` via `encPair`. -/
@[expose] def encRat : ℚ ↪ List Bool :=
  (⟨fun q : ℚ ↦ (q.num, q.den), fun _ _ h ↦ Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩ :
    ℚ ↪ ℤ × ℕ).trans (encPair encIntBin sharpModEncNat)
private abbrev PT := @ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev pite := @ComputableInPolyTime.ite
private abbrev reenc := @computableInPolyTime_reencode_along
private abbrev RawB : List Bool → List Bool := id
private abbrev brP {β γ : Type} (eb : β ↪ List Bool) (ec : γ ↪ List Bool) :=
  @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    (instHasCslibEncodingEmb eb) (instHasCslibEncodingEmb ec)
section Helpers
variable {α β γ αΓ : Type} {ea : α → List αΓ}
private lemma len_fb (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  induction w with | nil => rfl | cons _ _ ih => simp [frameBits] at ih ⊢; omega
private lemma len_f2 (w : List Bool) : (frame2 w).length = 2 * w.length + 2 := by
  simp [frame2]; omega
private lemma encList_app (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    encList enc (l₁ ++ l₂) = encList enc l₁ ++ encList enc l₂ := by
  induction l₁ with | nil => simp [encList_nil] | cons _ _ ih => simp [encList_cons, ih]
private lemma len_le_encL (enc : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList enc xs).length := by
  induction xs with | nil => simp | cons _ _ ih =>
    rw [encList_cons, List.length_append, len_fb]; simp; omega
private lemma sum_len_encL (enc : α ↪ List Bool) (xs : List α) :
    (xs.map fun x ↦ (enc x).length).sum ≤ (encList enc xs).length := by
  induction xs with | nil => simp | cons _ _ ih =>
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append, len_fb]; omega
private lemma LBr (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α ↦ encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs ↦ by simp [encodeFramedBoolLists_def, List.flatMap_map]
private lemma LLen (enc : α ↪ List Bool) : PT (encList enc) U1 List.length :=
  (LBr enc).of_cslib.comp (reenc computableInPolyTime_framedBoolLists_length (List.map enc)
    (fun _ ↦ rfl) (fun xs ↦ by simp))
private lemma LGet (enc : α ↪ List Bool) (d : α) :
    PT (PL (encList enc) U1) enc (fun p ↦ p.1.getD p.2 d) :=
  ofEnc (pite (plt psnd (pfst.comp (LLen enc))) (((pfst.comp (LBr enc).of_cslib).prodMk psnd).comp
    (reenc computableInPolyTime_framedBoolLists_getD (fun p : List α × ℕ ↦ (p.1.map enc, p.2))
      (fun ⟨_, _⟩ ↦ by simp [encodeProdList_apply]) (fun _ ↦ rfl))) (pconst (enc d))) fun p ↦ by
    dsimp only [Function.comp_apply, RawB, id_eq]; by_cases h : p.2 < p.1.length <;> simp [h]
private lemma LBuild (eb : β ↪ List Bool) {n : α → ℕ} {f : α × ℕ → β} (hn : PT ea U1 n)
    (hf : PT (PL ea U1) eb f) : PT ea (encList eb) (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i))
    := (ofEnc (eb := RawB) (ec := fun xs : List β ↦ encodeFramedBoolLists (xs.map eb))
    (computableInPolyTime_framedBoolLists_build hn (ofEnc hf fun _ ↦ rfl))
    fun _ ↦ by simp [List.map_map, Function.comp_def]).comp (LBr eb).to_cslib
private lemma LMap [Finite αΓ] (eb : β ↪ List Bool) (ec : γ ↪ List Bool) {xs : α → List β}
    {f : α × β → γ} (hxs : PT ea (encList eb) xs) (hf : PT (PL ea eb) ec f) (d : β) :
    PT ea (encList ec) (fun x ↦ (xs x).map fun b ↦ f (x, b)) :=
  (LBuild ec (hxs.comp (LLen eb)) (((pfst (ea := ea) (eb := U1)).prodMk
    (((pfst.comp hxs).prodMk psnd).comp (LGet eb d))).comp hf)).of_eq fun x ↦
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < (xs x).length)]
private lemma LApp (eb : β ↪ List Bool) {f g : α → List β}
    (hf : PT ea (encList eb) f) (hg : PT ea (encList eb) g) :
    PT ea (encList eb) (fun x ↦ f x ++ g x) :=
  ofEnc (polyTime_list_append (ofEnc (ec := RawB) hf fun _ ↦ rfl)
    (ofEnc (ec := RawB) hg fun _ ↦ rfl)) fun _ ↦ encList_app eb _ _
private lemma LCons [Finite αΓ] (eb : β ↪ List Bool) {x : α → β} {xs : α → List β}
    (hx : PT ea eb x) (hxs : PT ea (encList eb) xs) : PT ea (encList eb) (fun a ↦ x a :: xs a) :=
  (LApp eb ((LBuild eb (pconst 1) ((pfst (ea := ea) (eb := U1)).comp hx)).of_eq
    (g := fun a ↦ [x a]) fun _ ↦ by simp) hxs).of_eq fun _ ↦ rfl
private lemma LFlatten (eb : β ↪ List Bool) : PT (encList (encList eb)) (encList eb) List.flatten :=
  ofEnc ((LLen (encList eb)).build_flatMap_bool
    (ofEnc (ec := RawB) (LGet (encList eb) []) fun _ ↦ rfl)) fun xss ↦ by
      suffices ∀ ys : List (List β), ((List.range ys.length).flatMap fun i ↦ encList eb
        (ys.getD i [])) = encList eb ys.flatten from (this xss).symm
      intro ys; induction ys with | nil => simp | cons y _ ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatten_cons, encList_app]
        simpa [Function.comp_def] using congrArg (encList eb y ++ ·) ih
private lemma LHeadD (eb : β ↪ List Bool) (d : β) : PT (encList eb) eb (fun xs ↦ xs.headD d) :=
  (((computableInPolyTime_id (encList eb)).prodMk (pconst 0)).comp (LGet eb d)).of_eq fun xs ↦ by
    cases xs <;> rfl
private lemma LTake [Finite αΓ] (eb : β ↪ List Bool) (d : β) {xs : α → List β} {k : α → ℕ}
    (hxs : PT ea (encList eb) xs) (hk : PT ea U1 k) :
    PT ea (encList eb) (fun a ↦ (xs a).take (k a)) :=
  (LBuild eb ((pite (ple hk (hxs.comp (LLen eb))) hk (hxs.comp (LLen eb))).of_eq
    (g := fun a ↦ min (k a) (xs a).length) fun _ ↦ by simp [min_def])
    (((pfst.comp hxs).prodMk psnd).comp (LGet eb d))).of_eq fun a ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getElem?_eq_getElem ((by simpa using hi : i < min (k a) (xs a).length).trans_le
        (min_le_right _ _))]
private lemma LDrop [Finite αΓ] (eb : β ↪ List Bool) (d : β) {xs : α → List β} {k : α → ℕ}
    (hxs : PT ea (encList eb) xs) (hk : PT ea U1 k) :
    PT ea (encList eb) (fun a ↦ (xs a).drop (k a)) := (LBuild eb (psub (hxs.comp (LLen eb)) hk)
    (((pfst.comp hxs).prodMk (padd (pfst.comp hk) psnd)).comp (LGet eb d))).of_eq fun a ↦
      List.ext_getElem (by simp) fun i hi _ ↦ by
        have hi0 : i < (xs a).length - k a := by simpa using hi
        simp [List.getElem?_eq_getElem (by omega : k a + i < (xs a).length)]
private lemma pPairMk (eb : β ↪ List Bool) (ec : γ ↪ List Bool) {f : α → β} {g : α → γ}
    (hf : PT ea eb f) (hg : PT ea ec g) : PT ea (encPair eb ec) (fun x ↦ (f x, g x)) :=
  (hf.prodMk hg).comp (brP eb ec).to_cslib
private lemma pPairFst (eb : β ↪ List Bool) (ec : γ ↪ List Bool) : PT (encPair eb ec) eb Prod.fst :=
  (brP eb ec).of_cslib.comp pfst
private lemma pPairSnd (eb : β ↪ List Bool) (ec : γ ↪ List Bool) : PT (encPair eb ec) ec Prod.snd :=
  (brP eb ec).of_cslib.comp psnd
private lemma pFrame2 : PT RawB RawB frame2 := by
  have hfm : ∀ w : List Bool, ((List.range w.length).flatMap fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := fun w ↦ by
    induction w with | nil => simp | cons b _ ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]; simpa [Function.comp_def] using congrArg ([true, b] ++ ·) ih
  exact polyTime_list_append (((plen (computableInPolyTime_id RawB)).build_flatMap_bool
    (polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst [])))).of_eq
      (g := fun w ↦ w.flatMap fun b ↦ [true, b]) fun w ↦ by simpa [RawB] using hfm w)
    (pconst [false, false])
private lemma pPair2Mk (eb : β ↪ List Bool) (ec : γ ↪ List Bool) {f : α → β} {g : α → γ}
    (hf : PT ea eb f) (hg : PT ea ec g) : PT ea (encPair2 eb ec) (fun x ↦ (f x, g x)) :=
  ofEnc (polyTime_list_append ((ofEnc (ec := RawB) hf fun _ ↦ rfl).comp pFrame2)
    (ofEnc (ec := RawB) hg fun _ ↦ rfl)) fun _ ↦ rfl
private lemma rawExtractBits_frame2_zero (u v : List Bool) :
    rawExtractBits (frame2 u ++ v) 0 = u := by
  have hg : ∀ p < u.length, (frame2 u ++ v).getD (2 * p) false = true ∧
      (frame2 u ++ v).getD (2 * p + 1) false = u.getD p false := by
    have hfm : ∀ (w : List Bool) (p : ℕ), p < w.length →
        (w.flatMap fun b ↦ [true, b]).getD (2 * p) false = true ∧
        (w.flatMap fun b ↦ [true, b]).getD (2 * p + 1) false = w.getD p false := fun w ↦ by
      induction w with | nil => intro _ hp; simp at hp | cons _ _ ih =>
        intro p hp; cases p with | zero => simp | succ k =>
          simpa [Nat.mul_succ, Nat.add_assoc] using ih k (by simpa using hp)
    intro p hp; simp only [frame2, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    exact hfm u p hp
  have hg0 : (frame2 u ++ v).getD (2 * u.length) false = false := by
    simp only [frame2, List.append_assoc]; rw [List.getD_append_right _ _ _ _ (by simp; omega),
      show (u.flatMap fun b ↦ [true, b]).length = 2 * u.length by simp [Nat.mul_comm],
      Nat.sub_self]; rfl
  have hd0 : ∀ p ≤ u.length, rawDelimCount (frame2 u ++ v) p = 0 := fun p hp ↦ by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi; rw [(hg i (by have := List.mem_range.mp hi; omega)).1]; decide
  rw [rawExtractBits_def, show (frame2 u ++ v).length / 2 = u.length + (1 + v.length / 2) by
    rw [List.length_append, len_f2]; omega, List.range_add, List.flatMap_append,
    show ((List.range u.length).flatMap fun p ↦ if ((frame2 u ++ v).getD (2 * p) false &&
      decide (rawDelimCount (frame2 u ++ v) p = 0)) then [(frame2 u ++ v).getD (2 * p + 1) false]
      else []) = u by
      rw [List.flatMap_congr (g := fun p ↦ [u.getD p false]) fun p hp ↦ by
        have hp' := List.mem_range.mp hp; rw [(hg p hp').1, (hg p hp').2, hd0 p hp'.le]; rfl,
        show ((List.range u.length).flatMap fun p ↦ [u.getD p false]) =
          (List.range u.length).map fun p ↦ u.getD p false by
          rw [← List.flatMap_singleton' ((List.range u.length).map _), List.flatMap_map]]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < u.length)],
    List.flatMap_eq_nil_iff.mpr fun p hp ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      cases j with | zero => rw [Nat.add_zero, hg0]; rfl | succ q =>
        have hpos : 1 ≤ rawDelimCount (frame2 u ++ v) (u.length + (q + 1)) := by
          rw [rawDelimCount_def]; exact List.length_pos_of_mem (a := u.length)
            (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [hg0]; rfl⟩)
        simp [show rawDelimCount (frame2 u ++ v) (u.length + (q + 1)) ≠ 0 by omega],
    List.append_nil]
private lemma pPair2Fst (eb : β ↪ List Bool) (ec : γ ↪ List Bool) :
    PT (encPair2 eb ec) eb Prod.fst :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := encPair2 eb ec) (fun _ ↦ rfl)).prodMk
    (pconst 0) |>.comp computableInPolyTime_rawExtractBits) fun p ↦ by
      simpa [encPair2_apply] using (rawExtractBits_frame2_zero (eb p.1) (ec p.2)).symm
private lemma pPair2Snd (eb : β ↪ List Bool) (ec : γ ↪ List Bool) :
    PT (encPair2 eb ec) ec Prod.snd := by
  have hid : PT (encPair2 eb ec) RawB (fun p ↦ encPair2 eb ec p) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hlen : PT (encPair2 eb ec) U1 (fun p ↦ 2 * (eb p.1).length + 2) :=
    padd (pmul (pconst 2) (plen (ofEnc (ec := RawB) (pPair2Fst eb ec) fun _ ↦ rfl))) (pconst 2)
  exact ofEnc (polyTime_list_drop hid hlen) fun p ↦ by simp [encPair2_apply, ← len_f2]
private lemma pList2OfEncList (eb : β ↪ List Bool) : PT (encList eb) (encList2 eb) id :=
  ofEnc (LBr eb).of_cslib fun _ ↦ by
    simp [encList2, encodeFramedBoolLists_def, frame2, List.flatMap_map]
private lemma pListTake [Finite αΓ] {fL : α → List Bool} {fk : α → ℕ}
    (hfL : PT ea RawB fL) (hfk : PT ea U1 fk) : PT ea RawB (fun x ↦ (fL x).take (fk x)) :=
  (((pite (ple hfk (plen hfL)) hfk (plen hfL)).of_eq (g := fun x ↦ min (fk x) (fL x).length)
    fun _ ↦ by simp [min_def]).build_bool_list (pget_d (pfst.comp hfL) psnd)).of_eq fun x ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getElem?_eq_getElem ((by simpa using hi : i < min (fk x) (fL x).length).trans_le
        (min_le_right _ _))]
private lemma pListBeq [Finite αΓ] {f g : α → List Bool} (hf : PT ea RawB f) (hg : PT ea RawB g) :
    PT ea encodeBool (fun x ↦ decide (f x = g x)) := by
  have hb1 := pget_d (pfst.comp hf) psnd; have hb2 := pget_d (pfst.comp hg) psnd
  exact ((peq (plen hf) (plen hg)).and ((plen hf).forall_lt ((pite hb1 hb2 hb2.not).of_eq
    (g := fun p ↦ (f p.1).getD p.2 false == (g p.1).getD p.2 false) fun _ ↦
      (by decide : ∀ a b : Bool, (if a = true then b else !b) = (a == b)) _ _))).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; by_cases h : f x = g x; · rw [h]; simp
    · rw [decide_eq_false h]; refine Bool.eq_false_iff.mpr fun h1 ↦ h ?_
      obtain ⟨hlen, hall'⟩ := Bool.and_eq_true _ _ |>.mp h1
      rw [decide_eq_true_eq] at hlen; rw [List.all_eq_true] at hall'
      exact List.ext_getElem hlen fun i hi1 hi2 ↦ by
        have hi := beq_iff_eq.mp (hall' i (List.mem_range.mpr hi1))
        rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hi
private def decZ (w : List Bool) : ℤ :=
  if w.length = 0 then 0 else if w.headD false then -(ofBinaryBits w.tail : ℤ)
  else (ofBinaryBits w.tail : ℤ)
private lemma decZ_enc (z : ℤ) : decZ (encIntBin z) = z := by
  change decZ (encodeSignedBinaryInt z) = z
  by_cases hz : z = 0; · subst hz; simp [decZ]
  · simp only [decZ, encodeSignedBinaryInt_def, hz, ↓reduceIte, List.length_cons, Nat.succ_ne_zero,
      List.headD_cons, List.tail_cons, ofBinaryBits_encodeBinaryNat]
    by_cases hlt : z < 0 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte] <;> [have := Int.ofNat_natAbs_of_nonpos hlt.le;
      have := Int.natAbs_of_nonneg (by omega : 0 ≤ z)] <;> omega
private lemma decZ_poly : PT RawB encIntBin decZ := by
  have hmag := (computableInPolyTime_list_tail.comp computableInPolyTime_ofBinaryBits).comp
    computableInPolyTime_natCast_int
  exact (pite (peq (plen (computableInPolyTime_id RawB)) (pconst 0)) (pconst (0 : ℤ))
    (pite computableInPolyTime_list_headD (hmag.comp computableInPolyTime_neg_int) hmag)).of_eq
      fun _ ↦ by simp only [decZ, Function.comp_apply, id_eq, decide_eq_true_eq]
private lemma pZSub {f g : α → ℤ} (hf : PT ea encIntBin f) (hg : PT ea encIntBin g) :
    PT ea encIntBin (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_int
private lemma pZMul {f g : α → ℤ} (hf : PT ea encIntBin f) (hg : PT ea encIntBin g) :
    PT ea encIntBin (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_int
private lemma pZEdiv {f g : α → ℤ} (hf : PT ea encIntBin f) (hg : PT ea encIntBin g) :
    PT ea encIntBin (fun x ↦ (f x).ediv (g x)) := (hf.prodMk hg).comp computableInPolyTime_ediv_int
private lemma pNMul {f g : α → ℕ} (hf : PT ea sharpModEncNat f) (hg : PT ea sharpModEncNat g) :
    PT ea sharpModEncNat (fun x ↦ f x * g x) := (hf.prodMk hg).comp
      computableInPolyTime_mul_nat_binary
private lemma pNDiv {f g : α → ℕ} (hf : PT ea sharpModEncNat f) (hg : PT ea sharpModEncNat g) :
    PT ea sharpModEncNat (fun x ↦ f x / g x) := (hf.prodMk hg).comp
      computableInPolyTime_div_nat_binary
private lemma len_encNat_eq_size (n : ℕ) : (sharpModEncNat n).length = n.size := by
  change (encodeBinaryNat n).length = n.size; rw [encodeBinaryNat_def, Nat.size_eq_bits_len]
private lemma len_encIntBin_bd (z : ℤ) :
    z.natAbs.size ≤ (encIntBin z).length ∧ (encIntBin z).length ≤ z.natAbs.size + 1 := by
  change z.natAbs.size ≤ (encodeSignedBinaryInt z).length ∧
    (encodeSignedBinaryInt z).length ≤ z.natAbs.size + 1
  by_cases hz : z = 0; · subst hz; simp
  · rw [encodeSignedBinaryInt_def]; simp [hz, encodeBinaryNat_def, Nat.size_eq_bits_len]
private lemma size_mul_le_r (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  exact Nat.size_le.mpr (pow_add 2 .. ▸ Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b))
private lemma size_add_le_r (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right two_pos (le_max_left a.size b.size))
  have := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right two_pos (le_max_right a.size b.size))
  exact Nat.size_le.mpr (by rw [pow_succ]; omega)
private lemma size_prod_le_sum_r : ∀ l : List ℕ, l.prod.size ≤ (l.map Nat.size).sum + 1
  | [] | [_] => by simp
  | x :: y :: xs => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := size_mul_le_r x (y * xs.prod); have h2 := size_prod_le_sum_r (y :: xs)
    simp only [List.prod_cons, List.map_cons, List.sum_cons] at h2; omega
private lemma pNatListProd : PT (encList sharpModEncNat) sharpModEncNat List.prod := by
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    sharpModEncNat (ofBinaryBits q.2 * q.1.1.getD q.1.2 1)
  have hstep : PT (PL (PL (encList sharpModEncNat) U1) RawB) RawB step :=
    ofEnc (pNMul (psnd.comp computableInPolyTime_ofBinaryBits) (pfst.comp (LGet sharpModEncNat 1)))
      fun _ ↦ rfl
  have hinv : ∀ (l : List ℕ) (j : ℕ), j ≤ l.length →
      iterUnary step (fun _ ↦ sharpModEncNat 1) l j = sharpModEncNat (l.take j).prod := fun l j ↦ by
    induction j with | zero => intro _; simp [iterUnary_zero] | succ k ih =>
      intro hk; rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]; have hk' := Nat.lt_of_succ_le hk
      dsimp only [step]; rw [show ofBinaryBits (sharpModEncNat (l.take k).prod) = (l.take k).prod
        from
        ofBinaryBits_encodeBinaryNat _, List.getD_eq_getElem _ _ hk',
        List.take_succ_eq_append_getElem hk', List.prod_append, List.prod_singleton]
  exact ofEnc ((LLen sharpModEncNat).iterate_unary (pconst (sharpModEncNat 1)) hstep (Polynomial.X
    + Polynomial.C 1)
    fun l j hj ↦ by
      rw [hinv l j hj, len_encNat_eq_size]; have := size_prod_le_sum_r (l.take j)
      have : ((l.take j).map Nat.size).sum ≤ (encList sharpModEncNat (l.take j)).length := by
        simpa [len_encNat_eq_size] using sum_len_encL sharpModEncNat (l.take j)
      have hs := congrArg (fun xs ↦ (encList sharpModEncNat xs).length) (List.take_append_drop j l)
      rw [encList_app, List.length_append] at hs; simp; omega) fun l ↦ by
        rw [hinv l l.length le_rfl, List.take_length]; rfl
private lemma pIntListProd : PT (encList encIntBin) encIntBin List.prod := by
  let stepR : (List ℤ × ℕ) × List Bool → List Bool := fun q ↦
    encIntBin (decZ q.2 * q.1.1.getD q.1.2 1)
  have hstep : PT (PL (PL (encList encIntBin) U1) RawB) RawB stepR :=
    ofEnc (pZMul (psnd.comp decZ_poly) (pfst.comp (LGet encIntBin 1))) fun _ ↦ rfl
  have hinv : ∀ (l : List ℤ) (j : ℕ), j ≤ l.length →
      iterUnary stepR (fun _ ↦ encIntBin 1) l j = encIntBin (l.take j).prod := fun l j ↦ by
    induction j with | zero => intro _; simp [iterUnary_zero] | succ k ih =>
      intro hk; rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]; have hk' := Nat.lt_of_succ_le hk
      simp only [stepR, decZ_enc, List.getD_eq_getElem _ _ hk',
        List.take_succ_eq_append_getElem hk', List.prod_append, List.prod_singleton]
  exact ofEnc ((LLen encIntBin).iterate_unary (pconst (encIntBin 1)) hstep
    (Polynomial.X + Polynomial.C 2) fun l j hj ↦ by
      rw [hinv l j hj]
      have hna : ∀ xs : List ℤ,
          xs.prod.natAbs.size ≤ (xs.map fun z ↦ (encIntBin z).length).sum + 1 := fun xs ↦ by
        induction xs with | nil => simp | cons x xs ih =>
          simp only [List.prod_cons, Int.natAbs_mul, List.map_cons, List.sum_cons]
          have := size_mul_le_r x.natAbs xs.prod.natAbs; have := (len_encIntBin_bd x).1; omega
      have := hna (l.take j); have := sum_len_encL encIntBin (l.take j)
      have hs := congrArg (fun xs ↦ (encList encIntBin xs).length) (List.take_append_drop j l)
      rw [encList_app, List.length_append] at hs; have := (len_encIntBin_bd (l.take j).prod).2
      simp; omega) fun l ↦ by rw [hinv l l.length le_rfl, List.take_length]; rfl
private lemma pIntListSum : PT (encList encIntBin) encIntBin List.sum := by
  have hid := computableInPolyTime_id RawB
  have hs2b : PT encIntBin encodeBinaryInt id :=
    reenc (pite (peq (plen hid) (pconst 0)) (pconst [false]) hid) encodeSignedBinaryInt
      (fun _ ↦ rfl) fun z ↦ by
        by_cases hz : z = 0; · subst hz; simp
        · simp [encodeSignedBinaryInt_def, encodeBinaryInt_def, hz]
  have hb2s : PT encodeBinaryInt encIntBin id :=
    reenc (pite ((peq (plen hid) (pconst 1)).and (pget_d hid (pconst 0)).not) (pconst []) hid)
      encodeBinaryInt (fun _ ↦ rfl) fun z ↦ by
        by_cases hz : z = 0; · subst hz; simp [encIntBin]
        · have : 0 < (encodeBinaryNat z.natAbs).length := by
            by_contra hc
            exact hz (Int.natAbs_eq_zero.mp ((length_encodeBinaryNat_eq_zero_iff _).mp (by omega)))
          simp [encIntBin, encodeSignedBinaryInt_def, encodeBinaryInt_def, hz]
  exact ((ofEnc (ec := encodeBinaryIntList) (computableInPolyTime_framedBoolLists_build
    (LLen encIntBin) (ofEnc ((LGet encIntBin 0).comp hs2b) fun _ ↦ rfl)) fun l ↦ by
      rw [encodeBinaryIntList_def]; exact congrArg encodeFramedBoolLists (List.ext_getElem (by simp)
        fun i hi _ ↦ by simp only [List.getElem_map, List.getElem_range, Function.comp_apply, id_eq,
          List.getD_eq_getElem _ _ (by simpa using hi : i < l.length)])).comp
    computableInPolyTime_binaryIntList_sum).comp hb2s
private lemma pRatNum : PT encRat encIntBin Rat.num :=
  reenc (pPairFst encIntBin sharpModEncNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma pRatDen : PT encRat sharpModEncNat Rat.den :=
  reenc (pPairSnd encIntBin sharpModEncNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma rat_divInt_num_den_pos (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    (Rat.divInt a (b : ℤ)).num = a.ediv (Nat.gcd a.natAbs b : ℤ) ∧
    (Rat.divInt a (b : ℤ)).den = b / Nat.gcd a.natAbs b := by
  set g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
  have hdb : g ∣ b := Nat.gcd_dvd_right ..
  have hed : a.ediv (g : ℤ) * (g : ℤ) = a := Int.ediv_mul_cancel (Int.natCast_dvd.mpr
    (Nat.gcd_dvd_left ..))
  have hcop : (a.ediv (g : ℤ)).natAbs.Coprime (b / g) := by
    have hmul : (a.ediv (g : ℤ)).natAbs * g = a.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hed
    rw [Nat.eq_div_of_mul_eq_left hg_pos.ne' hmul]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨a.ediv (g : ℤ), b / g, (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdb)
    hg_pos).ne', hcop⟩
  have hq : Rat.divInt a (b : ℤ) = q := by
    rw [Rat.divInt_eq_div, ← Rat.num_div_den q]
    have h1 : ((a.ediv (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (a : ℚ) := by exact_mod_cast hed
    have h2 : ((b / g : ℕ) : ℚ) * (g : ℚ) = (b : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdb
    change (a : ℚ) / (b : ℚ) = ((a.ediv (g : ℤ) : ℤ) : ℚ) / ((b / g : ℕ) : ℚ)
    rw [← h1, ← h2, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  simp [hq, q]
private lemma pRatDivInt [Finite αΓ] {fn fd : α → ℤ} (hfn : PT ea encIntBin fn)
    (hfd : PT ea encIntBin fd) : PT ea encRat (fun x ↦ Rat.divInt (fn x) (fd x)) := by
  have hd0 := (hfd.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_eq_int
  have hdNeg := (hfd.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have hsn := pite hdNeg (hfn.comp computableInPolyTime_neg_int) hfn
  have hsd := (pite hdNeg (hfd.comp computableInPolyTime_neg_int) hfd).comp
    computableInPolyTime_toNat_int
  have hg := (((hsn.comp computableInPolyTime_natAbs_int).prodMk hsd).comp
    computableInPolyTime_extGcdG).of_eq fun _ ↦ extGcdG_eq_gcd ..
  refine ofEnc (pPairMk encIntBin sharpModEncNat
    (pite hd0 (pconst (0 : ℤ)) (pZEdiv hsn (hg.comp computableInPolyTime_natCast_int)))
    (pite hd0 (pconst (eb := sharpModEncNat) (1 : ℕ)) (pNDiv hsd hg))) fun x ↦ ?_
  change encPair encIntBin sharpModEncNat ((Rat.divInt (fn x) (fd x)).num, (Rat.divInt (fn x) (fd
    x)).den)
    = encPair encIntBin sharpModEncNat _; congr 1; dsimp only [Function.comp_apply]
  by_cases h0 : fd x = 0; · simp [h0]
  · by_cases hlt : fd x < 0
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (-fn x) (b := (-fd x).toNat) (by omega)
      have hneg : Rat.divInt (fn x) (fd x) = Rat.divInt (-fn x) (((-fd x).toNat : ℕ) : ℤ) := by
        rw [show ((-fd x).toNat : ℤ) = -fd x by omega, Rat.divInt_eq_div, Rat.divInt_eq_div]
        push_cast; rw [neg_div_neg_eq]
      simp only [h0, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hneg, h1, h2]
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (fn x) (b := (fd x).toNat) (by omega)
      rw [show Rat.divInt (fn x) (fd x) = Rat.divInt (fn x) (((fd x).toNat : ℕ) : ℤ) by
        rw [show ((fd x).toNat : ℤ) = fd x by omega]]
      simp only [h0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2]
private lemma pRatSub [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x - g x) :=
  (pRatDivInt (pZSub (pZMul (hf.comp pRatNum) ((hg.comp pRatDen).comp
      computableInPolyTime_natCast_int)) (pZMul (hg.comp pRatNum) ((hf.comp pRatDen).comp
      computableInPolyTime_natCast_int)))
    ((pNMul (hf.comp pRatDen) (hg.comp pRatDen)).comp computableInPolyTime_natCast_int)).of_eq
      fun x ↦ by
        simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
        rw [sub_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
          mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
          Rat.num_div_den, Rat.num_div_den]
private lemma pRatMul [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x * g x) := (pRatDivInt (pZMul (hf.comp pRatNum) (hg.comp pRatNum))
    ((pNMul (hf.comp pRatDen) (hg.comp pRatDen)).comp computableInPolyTime_natCast_int)).of_eq
      fun _ ↦ by
        simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
        rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
private lemma pRatDiv [Finite αΓ] {f g : α → ℚ} (hf : PT ea encRat f) (hg : PT ea encRat g) :
    PT ea encRat (fun x ↦ f x / g x) :=
  (pRatDivInt (pZMul (hf.comp pRatNum) ((hg.comp pRatDen).comp computableInPolyTime_natCast_int))
    (pZMul ((hf.comp pRatDen).comp computableInPolyTime_natCast_int) (hg.comp pRatNum))).of_eq
      fun x ↦ by
        simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
        by_cases hgn : (g x).num = 0
        · rw [hgn, show g x = 0 by rw [← Rat.num_div_den (g x), hgn]; simp]; simp
        · conv_rhs => rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x)]
          rw [div_div_div_eq, mul_comm ((f x).den : ℚ) ((g x).num : ℚ)]
private lemma pRatFloor : PT encRat encIntBin Rat.floor :=
  (pZEdiv pRatNum (pRatDen.comp computableInPolyTime_natCast_int)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    have hden : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    refine ((Int.floor_eq_iff (R := ℚ)).mpr ⟨?_, ?_⟩).symm
    · conv_rhs => rw [← Rat.num_div_den q]
      rw [le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      have h1 : q.num.ediv (q.den : ℤ) * (q.den : ℤ) ≤ q.num := Int.ediv_mul_le q.num hden.ne'
      exact_mod_cast h1
    · conv_lhs => rw [← Rat.num_div_den q]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      have h1 : (q.den : ℤ) * q.num.ediv (q.den : ℤ) + q.num.emod (q.den : ℤ) = q.num :=
        Int.mul_ediv_add_emod q.num (q.den : ℤ)
      have h2 : q.num.emod (q.den : ℤ) < (q.den : ℤ) := Int.emod_lt_of_pos q.num hden
      have h3 : q.num < (q.num.ediv (q.den : ℤ) + 1) * (q.den : ℤ) := by nlinarith
      exact_mod_cast h3
end Helpers
/-! ### Rational list product, list sum, and nearest-integer rounding -/
/-- Product of a list of rational numbers computed by multiplying numerators and denominators. -/
def ratListProd (l : List ℚ) : ℚ :=
  Rat.divInt (l.map Rat.num).prod (((l.map Rat.den).prod : ℕ) : ℤ)
/-- `ratListProd` agrees with `List.prod` on every list of rationals. -/
@[simp] theorem ratListProd_eq_prod (l : List ℚ) : ratListProd l = l.prod := by
  unfold ratListProd; rw [Rat.divInt_eq_div]
  induction l with | nil => simp | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_div_mul_comm, Rat.num_div_den, ← Int.cast_natCast, ih]
/-- Computing the product of a list of rationals is polynomial-time. -/
theorem computableInPolyTime_ratListProd : MultiTapePolyTime ratListProd (encList encRat) encRat :=
  pRatDivInt ((LMap encRat encIntBin (computableInPolyTime_id _) (psnd.comp pRatNum) 0).comp
    pIntListProd) (((LMap encRat sharpModEncNat (computableInPolyTime_id _) (psnd.comp pRatDen)
      0).comp
      pNatListProd).comp computableInPolyTime_natCast_int)
/-- Sum of a list of rational numbers computed via the product of all denominators. -/
def ratListSum (l : List ℚ) : ℚ := let D : ℕ := (l.map Rat.den).prod
  Rat.divInt ((l.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)).sum) (D : ℤ)
/-- `ratListSum` agrees with `List.sum` on every list of rationals. -/
@[simp] theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  have hgo : ∀ {D : ℕ}, 0 < D → ∀ {xs : List ℚ}, (∀ q ∈ xs, q.den ∣ D) →
      (((xs.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) / (D : ℚ) = xs.sum := by
    intro D hD xs; induction xs with | nil => intro _; simp | cons q _ ih =>
      intro hdvd; have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' (hdvd q List.mem_cons_self)
      have hterm : ((q.num : ℚ) * ((D / q.den : ℕ) : ℚ)) / (D : ℚ) = q := by
        rw [← hmul, mul_div_mul_right _ _ fun h0 ↦ hD_ne (by rw [← hmul, h0, mul_zero]),
          Rat.num_div_den]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        add_div, hterm, ih fun r hr ↦ hdvd r (List.mem_cons_of_mem q hr)]
  unfold ratListSum; dsimp only; rw [Rat.divInt_eq_div, Int.cast_natCast]
  exact hgo (List.prod_pos fun _ hx ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.den_pos)
    fun _ hq ↦ List.dvd_prod (List.mem_map_of_mem hq)
/-- Computing the sum of a list of rationals is polynomial-time. -/
theorem computableInPolyTime_ratListSum : MultiTapePolyTime ratListSum (encList encRat) encRat := by
  have hD : PT (encList encRat) sharpModEncNat (fun l ↦ (l.map Rat.den).prod) :=
    (LMap encRat sharpModEncNat (computableInPolyTime_id _) (psnd.comp pRatDen) 0).comp pNatListProd
  exact pRatDivInt ((LMap encRat encIntBin (computableInPolyTime_id _)
    (pZMul (psnd.comp pRatNum) ((pNDiv (pfst.comp hD) (psnd.comp pRatDen)).comp
      computableInPolyTime_natCast_int)) 0).comp pIntListSum)
    (hD.comp computableInPolyTime_natCast_int)
/-- Nearest natural number to a rational `q`, defined as `⌊q + 1/2⌋.toNat`. -/
def ratRoundNat (q : ℚ) : ℕ := (q + 1 / 2).floor.toNat
/-- Rounding a rational `q` within strict distance `1 / 2` of `z` recovers `z`. -/
theorem ratRoundNat_eq_of_abs_sub_lt_half {q : ℚ} {z : ℕ} (h : |q - (z : ℚ)| < 1 / 2) :
    ratRoundNat q = z := by
  rw [abs_lt] at h
  have hf : (q + 1 / 2).floor = (z : ℤ) :=
    (Int.floor_eq_iff (R := ℚ)).mpr (by rw [Int.cast_natCast]; constructor <;> linarith)
  simp only [ratRoundNat, hf, Int.toNat_natCast]
/-- Nearest-natural rounding `ratRoundNat` is computable in polynomial time. -/
theorem computableInPolyTime_ratRoundNat : MultiTapePolyTime ratRoundNat encRat sharpModEncNat :=
  (((pRatDivInt (((pZMul (pconst (2 : ℤ)) pRatNum).prodMk
    (pRatDen.comp computableInPolyTime_natCast_int)).comp computableInPolyTime_add_int)
    (pZMul (pconst (2 : ℤ)) (pRatDen.comp computableInPolyTime_natCast_int))).of_eq
      (g := fun q ↦ q + 1 / 2) fun q ↦ by
        simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
        have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        rw [add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0), Rat.num_div_den,
          div_mul_eq_div_div, div_right_comm, div_self hd]).comp pRatFloor).comp
    computableInPolyTime_toNat_int
/-! ### Polynomial-time exact univariate Lagrange interpolation over `ℚ` -/
/-- Multiply a coefficient list `p` (representing `∑ i, p[i] X^i ∈ ℤ[X]`) by `ab.2 * X - ab.1`. -/
def intPolyMulLinear (p : List ℤ) (ab : ℤ × ℤ) : List ℤ := (List.range (p.length + 1)).map fun i ↦
    (if i = 0 then 0 else ab.2 * p.getD (i - 1) 0) - ab.1 * p.getD i 0
/-- Expand `∏ (a, b) ∈ l, (b * X - a) ∈ ℤ[X]` into its coefficient list of length `l.length + 1`. -/
def intPolyOfLinearFactors (l : List (ℤ × ℤ)) : List ℤ := l.foldl intPolyMulLinear [1]
private lemma length_foldl_intPolyMulLinear (l : List (ℤ × ℤ)) (p : List ℤ) :
    (l.foldl intPolyMulLinear p).length = p.length + l.length := by
  induction l generalizing p with
  | nil => simp | cons _ _ ih => rw [List.foldl_cons, ih]; simp [intPolyMulLinear]; omega
/-- `intPolyOfLinearFactors l` has length `l.length + 1`. -/
theorem length_intPolyOfLinearFactors (l : List (ℤ × ℤ)) :
    (intPolyOfLinearFactors l).length = l.length + 1 := by
  simpa [intPolyOfLinearFactors, Nat.add_comm] using length_foldl_intPolyMulLinear l [1]
private noncomputable def listToIntPoly (p : List ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range p.length, C (p.getD i 0) * X ^ i
private lemma coeff_listToIntPoly (p : List ℤ) (c : ℕ) :
    (listToIntPoly p).coeff c = p.getD c 0 := by
  rw [listToIntPoly, ← Polynomial.lcoeff_apply, map_sum]; by_cases hc : c < p.length
  · rw [Finset.sum_eq_single c (fun i _ hi ↦ by simp [Polynomial.coeff_X_pow, Ne.symm hi])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hc) hnot)]; simp [Polynomial.coeff_X_pow]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have : c ≠ i := by have := Finset.mem_range.mp hi; omega
      simp [Polynomial.coeff_X_pow, this]]
    exact (List.getD_eq_default p 0 (Nat.le_of_not_lt hc)).symm
private lemma listToIntPoly_intPolyMulLinear (p : List ℤ) (ab : ℤ × ℤ) :
    listToIntPoly (intPolyMulLinear p ab) = listToIntPoly p * (C ab.2 * X - C ab.1) := by
  ext c; have hX : (listToIntPoly p * X).coeff c = if c = 0 then 0 else p.getD (c - 1) 0 := by
    cases c with | zero => exact Polynomial.coeff_mul_X_zero _ | succ k =>
      simp [Polynomial.coeff_mul_X, coeff_listToIntPoly]
  rw [coeff_listToIntPoly, mul_sub, Polynomial.coeff_sub, mul_comm (C ab.2) X, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, coeff_listToIntPoly, hX]
  by_cases hc : c < p.length + 1
  · rw [List.getD_eq_getElem _ 0 (by simp [intPolyMulLinear, hc])]
    simp only [intPolyMulLinear, List.getElem_map, List.getElem_range]; cases c <;> simp [mul_comm]
  · rw [List.getD_eq_default _ 0 (by simp [intPolyMulLinear]; omega)]
    cases c with | zero => omega | succ k =>
      simp [List.getElem?_eq_none (by omega : p.length ≤ k),
        List.getElem?_eq_none (by omega : p.length ≤ k + 1)]
/-- The `c`-th entry of `intPolyOfLinearFactors l` equals `(∏ (b*X - a)).coeff c`. -/
theorem getD_intPolyOfLinearFactors_eq_coeff (l : List (ℤ × ℤ)) (c : ℕ) :
    (intPolyOfLinearFactors l).getD c 0 =
      ((l.map fun ab ↦ (C ab.2 * X - C ab.1 : ℤ[X])).prod).coeff c := by
  have hgen : ∀ (l : List (ℤ × ℤ)) (p : List ℤ), listToIntPoly (l.foldl intPolyMulLinear p) =
      listToIntPoly p * (l.map fun ab ↦ C ab.2 * X - C ab.1).prod := fun l ↦ by
    induction l with | nil => intro _; simp | cons _ _ ih =>
      intro p; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih,
        listToIntPoly_intPolyMulLinear, mul_assoc]
  rw [← coeff_listToIntPoly, intPolyOfLinearFactors, hgen,
    show listToIntPoly [1] = 1 by simp [listToIntPoly], one_mul]
private lemma size_mem_intPolyMulLinear {p : List ℤ} {M : ℕ} (ab : ℤ × ℤ)
    (hp : ∀ z ∈ p, z.natAbs.size ≤ M) {z : ℤ} (hz : z ∈ intPolyMulLinear p ab) :
    z.natAbs.size ≤ M + (encPair encIntBin encIntBin ab).length + 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  have hget : ∀ k, (p.getD k 0).natAbs.size ≤ M := fun k ↦ by
    by_cases hk : k < p.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hp _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt hk)]; simp
  have hpair : ab.1.natAbs.size + ab.2.natAbs.size ≤ (encPair encIntBin encIntBin ab).length := by
    rw [encPair_apply, List.length_append, len_fb]
    have := (len_encIntBin_bd ab.1).1; have := (len_encIntBin_bd ab.2).1; omega
  have hr : (ab.1 * p.getD i 0).natAbs.size ≤ ab.1.natAbs.size + M := by
    rw [Int.natAbs_mul]; exact (size_mul_le_r _ _).trans (Nat.add_le_add_left (hget i) _)
  have hl : (if i = 0 then (0 : ℤ) else ab.2 * p.getD (i - 1) 0).natAbs.size ≤
      ab.2.natAbs.size + M := by
    by_cases hi0 : i = 0; · simp [hi0]
    · simp only [hi0, ↓reduceIte, Int.natAbs_mul]
      exact (size_mul_le_r _ _).trans (Nat.add_le_add_left (hget (i - 1)) _)
  have := (Nat.size_le_size (Int.natAbs_sub_le (if i = 0 then (0 : ℤ) else ab.2 * p.getD (i - 1) 0)
    (ab.1 * p.getD i 0))).trans (size_add_le_r _ _); omega
private lemma size_mem_foldl_intPolyMulLinear :
    ∀ (l : List (ℤ × ℤ)) (p : List ℤ) (M : ℕ), (∀ z ∈ p, z.natAbs.size ≤ M) →
      ∀ z ∈ l.foldl intPolyMulLinear p,
        z.natAbs.size ≤ M + (encList (encPair encIntBin encIntBin) l).length
  | [], _, _, hp, z, hz => by simpa using hp z hz
  | ab :: rest, p, M, hp, z, hz => by
    have := size_mem_foldl_intPolyMulLinear rest (intPolyMulLinear p ab) _
      (fun _ hw ↦ size_mem_intPolyMulLinear ab hp hw) z (by simpa using hz)
    rw [encList_cons, List.length_append, len_fb]; omega
private lemma rawExtractBits_framed_r (ls : List (List Bool)) (k : ℕ) :
    rawExtractBits (encodeFramedBoolLists ls) k = ls.getD k [] := by
  rw [rawExtractBits_def]; simp_rw [show ∀ p, rawDelimCount (encodeFramedBoolLists ls) p =
    framedDelimCount (encodeFramedBoolLists ls) p from fun p ↦ by rw [rawDelimCount_def,
      framedDelimCount_def]]; exact framedGetD_encodeFramedBoolLists ls k
/-- Expanding a list of linear integer factors is computable in polynomial time. -/
theorem computableInPolyTime_intPolyOfLinearFactors :
    MultiTapePolyTime intPolyOfLinearFactors
      (encList (encPair encIntBin encIntBin)) (encList encIntBin) := by
  let EZZ := encPair encIntBin encIntBin
  have hmulLin : PT (PL (encList encIntBin) EZZ) (encList encIntBin)
      (fun q ↦ intPolyMulLinear q.1 q.2) := by
    let EA := PL (encList encIntBin) EZZ
    have hp' : PT (PL EA U1) (encList encIntBin) (fun r ↦ r.1.1) := pfst.comp pfst
    have hab' : PT (PL EA U1) EZZ (fun r ↦ r.1.2) := pfst.comp psnd
    have hi : PT (PL EA U1) U1 Prod.snd := psnd
    exact (LBuild encIntBin (padd (pfst.comp (LLen encIntBin)) (pconst 1)) (pZSub
      (pite (peq hi (pconst 0)) (pconst (0 : ℤ)) (pZMul (hab'.comp (pPairSnd encIntBin encIntBin))
        ((hp'.prodMk (psub hi (pconst 1))).comp (LGet encIntBin 0))))
      (pZMul (hab'.comp (pPairFst encIntBin encIntBin))
        ((hp'.prodMk hi).comp (LGet encIntBin 0))))).of_eq fun _ ↦
      List.map_congr_left fun _ _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq]
  let decL (len : ℕ) (w : List Bool) : List ℤ := (List.range len).map fun k ↦
    decZ (rawExtractBits w k)
  have hdecL_enc : ∀ xs : List ℤ, decL xs.length (encodeFramedBoolLists (xs.map encIntBin)) = xs :=
    fun xs ↦ List.ext_getElem (by simp [decL]) fun i hi _ ↦ by
      simp [decL, rawExtractBits_framed_r, List.getElem?_eq_getElem (by simpa [decL] using hi :
        i < xs.length), decZ_enc]
  let stepR : (List (ℤ × ℤ) × ℕ) × List Bool → List Bool := fun q ↦
    encodeFramedBoolLists ((intPolyMulLinear (decL (q.1.2 + 1) q.2) (q.1.1.getD q.1.2 (0, 0))).map
      encIntBin)
  have hstep : PT (PL (PL (encList EZZ) U1) RawB) RawB stepR :=
    ofEnc ((((LBuild encIntBin (padd (pfst.comp psnd) (pconst 1))
      ((((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_rawExtractBits).comp
        decZ_poly)).prodMk (pfst.comp (LGet EZZ (0, 0)))).comp hmulLin).comp
      (LBr encIntBin).of_cslib) fun _ ↦ rfl
  have hinv : ∀ (l : List (ℤ × ℤ)) (j : ℕ), j ≤ l.length →
      iterUnary stepR (fun _ ↦ encodeFramedBoolLists ([1].map encIntBin)) l j =
        encodeFramedBoolLists (((l.take j).foldl intPolyMulLinear [1]).map encIntBin) :=
    fun l j ↦ by induction j with | zero => intro _; simp [iterUnary_zero] | succ k ih =>
      intro hk; rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]; have hk' := Nat.lt_of_succ_le hk
      have hlen : ((l.take k).foldl intPolyMulLinear [1]).length = k + 1 := by
        rw [length_foldl_intPolyMulLinear, List.length_singleton, List.length_take_of_le hk'.le]
        omega
      dsimp only [stepR]; conv_lhs => rw [← hlen]
      rw [hdecL_enc, List.getD_eq_getElem _ _ hk', List.take_succ_eq_append_getElem hk',
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact (ofEnc (ec := fun xs : List ℤ ↦ encodeFramedBoolLists (xs.map encIntBin))
    ((LLen EZZ).iterate_unary (pconst (encodeFramedBoolLists ([1].map encIntBin))) hstep
      ((Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 6))
      fun l j hj ↦ by
        rw [hinv l j hj, length_encodeFramedBoolLists]; set N := (encList EZZ l).length
        set acc := (l.take j).foldl intPolyMulLinear [1]
        have htake_e : (encList EZZ (l.take j)).length ≤ N := by
          have hs := congrArg (fun xs ↦ (encList EZZ xs).length) (List.take_append_drop j l)
          rw [encList_app, List.length_append] at hs; omega
        have hacc_len : acc.length ≤ N + 1 := by
          have hl : acc.length = 1 + (l.take j).length := length_foldl_intPolyMulLinear ..
          have := len_le_encL EZZ l; rw [List.length_take_of_le hj] at hl; omega
        have hsum : ((acc.map encIntBin).map List.length).sum ≤ acc.length * (N + 2) := by
          simpa [smul_eq_mul] using List.sum_le_length_nsmul ((acc.map encIntBin).map List.length)
            (N + 2) fun len hlen ↦ by
              obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hlen
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
              have := size_mem_foldl_intPolyMulLinear (l.take j) [1] 1
                (fun w hw ↦ by simp [List.mem_singleton.mp hw]) z hz
              have := (len_encIntBin_bd z).2; dsimp only [EZZ] at htake_e; omega
        rw [List.length_map]; simp only [Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, N]; nlinarith)
    fun l ↦ by rw [hinv l l.length le_rfl, List.take_length]; rfl).comp (LBr encIntBin).to_cslib
/-- Monomial coefficient list `[b_0, …, b_{n-1}]` of the `m`-th Lagrange basis polynomial. -/
def lagrangeBasisCoeffs (xs : List ℚ) (m : ℕ) : List ℚ :=
  let others : List ℚ := (xs.zipIdx.filter fun p ↦ decide (p.2 ≠ m)).map Prod.fst
  let xm : ℚ := xs.getD m 0
  let numCoeffs : List ℤ := intPolyOfLinearFactors (others.map fun x ↦ (x.num, (x.den : ℤ)))
  let denScale : ℕ := (others.map Rat.den).prod
  let lagDen : ℚ := ratListProd (others.map fun x ↦ xm - x)
  let denom : ℚ := (denScale : ℚ) * lagDen
  (List.range xs.length).map fun c ↦ ((numCoeffs.getD c 0 : ℤ) : ℚ) / denom
/-- Monomial coefficients of the unique degree `< xs.length` interpolant of `(xs, ys)`. -/
def lagrangeInterpCoeffs (xs ys : List ℚ) : List ℚ :=
  let bases : List (List ℚ) := (List.range xs.length).map (lagrangeBasisCoeffs xs)
  (List.range xs.length).map fun c ↦
    ratListSum ((List.range xs.length).map fun m ↦ ys.getD m 0 * (bases.getD m []).getD c 0)
private lemma zipIdx_eq_map_range (xs : List ℚ) :
    xs.zipIdx = (List.range xs.length).map fun i ↦ (xs.getD i 0, i) :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_zipIdx, zero_add, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simpa using hi : i < xs.length)]
/-- Computing `lagrangeBasisCoeffs` is polynomial-time. -/
theorem computableInPolyTime_lagrangeBasisCoeffs :
    MultiTapePolyTime (fun p : List ℚ × ℕ ↦ lagrangeBasisCoeffs p.1 p.2)
      (encPair (encList encRat) encUnary) (encList encRat) := by
  let EP := PL (encList encRat) U1
  have hxs : PT EP (encList encRat) Prod.fst := pfst; have hm : PT EP U1 Prod.snd := psnd
  have hlen : PT EP U1 (fun p ↦ p.1.length) := hxs.comp (LLen encRat)
  have hothers : PT EP (encList encRat)
      (fun p ↦ (p.1.zipIdx.filter fun q ↦ decide (q.2 ≠ p.2)).map Prod.fst) :=
    (LApp encRat (LTake encRat 0 hxs hm) (LDrop encRat 0 hxs (padd hm (pconst 1)))).of_eq fun p ↦ by
      have hmf : ∀ (l : List ℚ) (s : ℕ), (l.zipIdx s).map Prod.fst = l := fun l ↦ by
        induction l with | nil => simp | cons _ _ ih => intro s; simp [List.zipIdx_cons, ih]
      have hz : ∀ (l : List ℚ) (s m : ℕ),
          ((l.zipIdx s).filter fun q ↦ decide (q.2 ≠ s + m)).map Prod.fst =
          l.take m ++ l.drop (m + 1) := fun l ↦ by
        induction l with | nil => simp | cons _ as ih =>
          intro s m; cases m with
          | zero =>
            have hf : (as.zipIdx (s + 1)).filter (fun q ↦ !decide (q.2 = s)) = as.zipIdx (s + 1) :=
              List.filter_eq_self.mpr fun q hq ↦ by have := (List.mem_zipIdx hq).1; simp; omega
            simp only [List.zipIdx_cons, Nat.add_zero, List.filter_cons, ne_eq, decide_not,
              decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf, hmf, List.take_zero,
              List.nil_append, List.drop_succ_cons, List.drop_zero]
          | succ k =>
            have hne : decide (s ≠ s + (k + 1)) = true := by simp
            simp only [List.zipIdx_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons,
              List.take_succ_cons, List.drop_succ_cons, List.cons_append]
            exact congrArg _ (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (s + 1) k)
      simpa using (hz p.1 0 p.2).symm
  have hxm : PT EP encRat (fun p ↦ p.1.getD p.2 0) := (hxs.prodMk hm).comp (LGet encRat 0)
  have hnumCoeffs := (LMap encRat (encPair encIntBin encIntBin) hothers
    (pPairMk encIntBin encIntBin (psnd.comp pRatNum)
      ((psnd.comp pRatDen).comp computableInPolyTime_natCast_int)) 0).comp
    computableInPolyTime_intPolyOfLinearFactors
  have hdenCast : PT EP encRat (fun p ↦ (((((p.1.zipIdx.filter fun q ↦ decide (q.2 ≠ p.2)).map
      Prod.fst).map Rat.den).prod : ℕ) : ℚ)) :=
    ofEnc (pPairMk encIntBin sharpModEncNat (((LMap encRat sharpModEncNat hothers (psnd.comp
      pRatDen) 0).comp
      pNatListProd).comp computableInPolyTime_natCast_int) (pconst (eb := sharpModEncNat) (1 : ℕ)))
      fun _ ↦ rfl
  have hdenom := pRatMul hdenCast ((LMap encRat encRat hothers
    (pRatSub (pfst.comp hxm) psnd) 0).comp computableInPolyTime_ratListProd)
  have hnumCast : PT (PL EP U1) encRat (fun q ↦
      (((intPolyOfLinearFactors (((q.1.1.zipIdx.filter fun p ↦ decide (p.2 ≠ q.1.2)).map
        Prod.fst).map fun x ↦ (x.num, (x.den : ℤ)))).getD q.2 0 : ℤ) : ℚ)) :=
    ofEnc (pPairMk encIntBin sharpModEncNat
      (((pfst.comp hnumCoeffs).prodMk psnd).comp (LGet encIntBin 0))
      (pconst (eb := sharpModEncNat) (1 : ℕ))) fun _ ↦ rfl
  exact (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ (instHasCslibEncodingEmb (encList encRat))
    instHasCslibEncodingUnary).of_cslib.comp
      (LBuild encRat hlen (pRatDiv hnumCast (pfst.comp hdenom)))
/-- Computing `lagrangeInterpCoeffs` from `(xs, ys)` is polynomial-time. -/
theorem computableInPolyTime_lagrangeInterpCoeffs :
    MultiTapePolyTime (fun p : List ℚ × List ℚ ↦ lagrangeInterpCoeffs p.1 p.2)
      (encPair (encList encRat) (encList encRat)) (encList encRat) := by
  let EP := PL (encList encRat) (encList encRat); let EPC := PL EP U1; let EPCM := PL EPC U1
  have hxs : PT EP (encList encRat) Prod.fst := pfst
  have hys : PT EP (encList encRat) Prod.snd := psnd
  have hlen : PT EP U1 (fun p ↦ p.1.length) := hxs.comp (LLen encRat)
  have hbases : PT EP (encList (encList encRat))
      (fun p ↦ (List.range p.1.length).map (lagrangeBasisCoeffs p.1)) :=
    LBuild (encList encRat) hlen ((pPairMk (encList encRat) encUnary (pfst.comp hxs)
      (psnd.comp instHasCslibEncodingUnary.to_cslib)).comp computableInPolyTime_lagrangeBasisCoeffs)
  have hp : PT EPCM EP (fun r ↦ r.1.1) := pfst.comp pfst
  have hc : PT EPCM U1 (fun r ↦ r.1.2) := pfst.comp psnd; have hm : PT EPCM U1 Prod.snd := psnd
  have hinner := pRatMul (((hp.comp hys).prodMk hm).comp (LGet encRat 0))
    (((((hp.comp hbases).prodMk hm).comp (LGet (encList encRat) [])).prodMk hc).comp
      (LGet encRat 0))
  exact (brP (encList encRat) (encList encRat)).of_cslib.comp
    (LBuild encRat hlen ((LBuild encRat (pfst.comp hlen) hinner).comp
      computableInPolyTime_ratListSum))
private lemma list_prod_filter_range_erase {M : Type*} [CommMonoid M] (n m : ℕ) (f : ℕ → M) :
    (((List.range n).filter fun i ↦ decide (i ≠ m)).map f).prod =
      ∏ i ∈ (Finset.range n).erase m, f i := by
  rw [show (Finset.range n).erase m = ((List.range n).filter fun i ↦ decide (i ≠ m)).toFinset by
    ext i; simp [and_comm], List.prod_toFinset _ (List.nodup_range.filter _)]
private lemma getD_lagrangeBasisCoeffs_eq (xs : List ℚ) {m c : ℕ} (hc : c < xs.length) :
    (lagrangeBasisCoeffs xs m).getD c 0 =
      (Lagrange.basis (Finset.range xs.length) (fun i ↦ xs.getD i 0) m).coeff c := by
  rw [List.getD_eq_getElem _ _ (by simp [lagrangeBasisCoeffs, hc])]
  simp only [lagrangeBasisCoeffs, List.getElem_map, List.getElem_range, ratListProd_eq_prod]
  set others : List ℚ := (xs.zipIdx.filter fun p ↦ decide (p.2 ≠ m)).map Prod.fst
  have hothers : others =
      ((List.range xs.length).filter fun i ↦ decide (i ≠ m)).map fun i ↦ xs.getD i 0 := by
    change ((xs.zipIdx.filter fun p ↦ decide (p.2 ≠ m)).map Prod.fst) = _
    rw [zipIdx_eq_map_range xs, List.filter_map, List.map_map]; rfl
  rw [getD_intPolyOfLinearFactors_eq_coeff]
  have hcast : ((((others.map fun x ↦ (x.num, (x.den : ℤ))).map
        fun ab ↦ (C ab.2 * X - C ab.1 : ℤ[X])).prod).coeff c : ℚ) =
      (C (((others.map Rat.den).prod : ℕ) : ℚ) * (others.map fun x ↦ (X - C x : ℚ[X])).prod).coeff
        c := by
    rw [← eq_intCast (Int.castRingHom ℚ), ← Polynomial.coeff_map, Polynomial.map_list_prod,
      List.map_map, List.map_map]
    refine congrArg (fun p : ℚ[X] ↦ p.coeff c) ?_; clear hothers
    induction others with | nil => simp | cons x _ ih =>
      have hfac : (C (x.den : ℚ) * X - C (x.num : ℚ) : ℚ[X]) = C (x.den : ℚ) * (X - C x) := by
        rw [mul_sub, ← C_mul, show (x.den : ℚ) * x = (x.num : ℚ) by
          conv_lhs => arg 2; rw [← Rat.num_div_den x]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_pos.ne')]
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at *
      simp only [eq_intCast, Int.cast_natCast] at *; rw [ih, hfac, Nat.cast_mul, C_mul]; ring
  have hden_ne : (((others.map Rat.den).prod : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (List.prod_pos fun _ hd ↦ by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd; exact x.den_pos).ne'
  rw [hcast, Polynomial.coeff_C_mul, mul_div_mul_left _ _ hden_ne,
    show (others.map fun x ↦ (X - C x : ℚ[X])).prod =
      ∏ j ∈ (Finset.range xs.length).erase m, (X - C (xs.getD j 0)) by
      rw [hothers, List.map_map]; exact list_prod_filter_range_erase xs.length m _,
    show (others.map fun x ↦ xs.getD m 0 - x).prod =
      ∏ j ∈ (Finset.range xs.length).erase m, (xs.getD m 0 - xs.getD j 0) by
      rw [hothers, List.map_map]; exact list_prod_filter_range_erase xs.length m _, Lagrange.basis,
    show ∏ j ∈ (Finset.range xs.length).erase m, Lagrange.basisDivisor (xs.getD m 0) (xs.getD j 0) =
      C (∏ j ∈ (Finset.range xs.length).erase m, (xs.getD m 0 - xs.getD j 0))⁻¹ *
        ∏ j ∈ (Finset.range xs.length).erase m, (X - C (xs.getD j 0)) by
      rw [← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [Lagrange.basisDivisor],
    Polynomial.coeff_C_mul, div_eq_inv_mul]
/-- Exact soundness of `lagrangeInterpCoeffs` for `P.degree < xs.length` (`xs` duplicate-free). -/
theorem getD_lagrangeInterpCoeffs_eq_coeff (P : ℚ[X]) (xs : List ℚ)
    (hnodup : xs.Nodup) (hdeg : P.degree < xs.length) {c : ℕ} (hc : c < xs.length) :
    (lagrangeInterpCoeffs xs (xs.map P.eval)).getD c 0 = P.coeff c := by
  have hP := Lagrange.eq_interpolate (v := fun i ↦ xs.getD i 0) (s := Finset.range xs.length)
    (f := P) (fun i hi j hj hij ↦ by
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj; dsimp only at hij
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
      exact (List.Nodup.getElem_inj_iff hnodup).mp hij)
    (by simpa [Finset.card_range] using hdeg : P.degree < (Finset.range xs.length).card)
  rw [List.getD_eq_getElem _ _ (by simp [lagrangeInterpCoeffs, hc])]
  simp only [lagrangeInterpCoeffs, List.getElem_map, List.getElem_range, ratListSum_eq_sum]
  have hsr : ∀ (n : ℕ) (f : ℕ → ℚ), ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m :=
    fun n f ↦ by induction n with | zero => simp | succ _ ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hsr]; conv_rhs => rw [hP, Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm' := Finset.mem_range.mp hm
  have h1 : (xs.map P.eval).getD m 0 = P.eval (xs.getD m 0) := by
    rw [List.getD_eq_getElem _ _ (by simp [hm']), List.getElem_map, List.getD_eq_getElem _ _ hm']
  have h2 : ((List.range xs.length).map (lagrangeBasisCoeffs xs)).getD m [] =
      lagrangeBasisCoeffs xs m := by
    rw [List.getD_eq_getElem _ _ (by simp [hm']), List.getElem_map, List.getElem_range]
  rw [Polynomial.lcoeff_apply, h1, h2, getD_lagrangeBasisCoeffs_eq xs hc, Polynomial.coeff_C_mul]
/-- Wrapper around `getD_lagrangeInterpCoeffs_eq_coeff` for `P.natDegree < xs.length`. -/
theorem getD_lagrangeInterpCoeffs_eq_coeff_of_natDegree_lt (P : ℚ[X]) (xs : List ℚ)
    (hnodup : xs.Nodup) (hdeg : P.natDegree < xs.length) {c : ℕ} (hc : c < xs.length) :
    (lagrangeInterpCoeffs xs (xs.map P.eval)).getD c 0 = P.coeff c :=
  getD_lagrangeInterpCoeffs_eq_coeff P xs hnodup
    ((Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hdeg)) hc
/-- Geometric progression nodes `[r ^ 1, r ^ 2, …, r ^ (d + 1)]` of length `d + 1`. -/
@[expose] def geomRatNodes (r : ℚ) (d : ℕ) : List ℚ := (List.range (d + 1)).map fun k ↦ r ^ (k + 1)
/-- `geomRatNodes r d` has length `d + 1`. -/
@[simp] theorem length_geomRatNodes (r : ℚ) (d : ℕ) : (geomRatNodes r d).length = d + 1 := by
  simp [geomRatNodes]
/-- For `0 < r` and `r ≠ 1`, `geomRatNodes r d` is duplicate-free. -/
theorem nodup_geomRatNodes {r : ℚ} (hr0 : 0 < r) (hr1 : r ≠ 1) (d : ℕ) :
    (geomRatNodes r d).Nodup := by
  rw [geomRatNodes, List.nodup_map_iff_inj_on List.nodup_range]; intro i _ j _ hij
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · exact Nat.succ.inj (StrictAnti.injective (fun _ _ h ↦ pow_lt_pow_right_of_lt_one₀ hr0 hlt h)
      hij)
  · exact Nat.succ.inj ((pow_right_strictMono₀ hgt).injective hij)
/-- Generating `geomRatNodes r d` for a fixed rational `r` is computable in polynomial time. -/
theorem computableInPolyTime_geomRatNodes (r : ℚ) :
    MultiTapePolyTime (geomRatNodes r) encUnary (encList encRat) :=
  (instHasCslibEncodingUnary.of_cslib.comp (LBuild encRat (padd (computableInPolyTime_id U1)
    (pconst 1)) ((pRatDivInt
      (((LBuild encIntBin (padd (psnd (ea := U1) (eb := U1)) (pconst 1)) (pconst r.num)).comp
        pIntListProd).of_eq (g := fun p : ℕ × ℕ ↦ (r.num ^ (p.2 + 1) : ℤ)) fun _ ↦ by simp)
      ((((LBuild sharpModEncNat (padd (psnd (ea := U1) (eb := U1)) (pconst 1))
        (pconst (eb := sharpModEncNat) r.den)).comp pNatListProd).comp
        computableInPolyTime_natCast_int).of_eq
          (g := fun p : ℕ × ℕ ↦ ((r.den ^ (p.2 + 1) : ℕ) : ℤ)) fun _ ↦ by simp)).of_eq
            (g := fun p : ℕ × ℕ ↦ r ^ (p.2 + 1)) fun _ ↦ by
      rw [Rat.divInt_eq_div]; push_cast; rw [← div_pow, Rat.num_div_den]))).of_eq fun _ ↦ rfl
/-- Interpolating `P : ℚ[X]` of `natDegree ≤ d` on `geomRatNodes r d` recovers `P.coeff c`. -/
theorem getD_lagrangeInterpCoeffs_geomRatNodes {r : ℚ} (hr0 : 0 < r) (hr1 : r ≠ 1)
    (P : ℚ[X]) {d c : ℕ} (hdeg : P.natDegree ≤ d) (hc : c ≤ d) :
    (lagrangeInterpCoeffs (geomRatNodes r d) ((geomRatNodes r d).map P.eval)).getD c 0 =
      P.coeff c := getD_lagrangeInterpCoeffs_eq_coeff_of_natDegree_lt P (geomRatNodes r d)
    (nodup_geomRatNodes hr0 hr1 d) (by simp; omega) (by simp; omega)
/-! ### Bit-graph oracle representation and counting Turing hardness for rational functions -/
/-- Bit index `k` of a normalized rational `q : ℚ`. -/
def ratTestBit (q : ℚ) (k : ℕ) : Bool := if k = 0 then decide (q.num < 0)
  else if k.testBit 0 then q.num.natAbs.testBit (k / 2)
  else q.den.testBit (k / 2 - 1)
/-- Maximum binary bit-size of `|q.num|` and `q.den` for a normalized rational `q : ℚ`. -/
@[expose] def ratBitSize (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size
/-- Reconstruct a rational from `2 * K + 1` bit answers (`ratTestBit q 0` through `2 * K`). -/
def ratOfBits (K : ℕ) (bits : List Bool) : ℚ :=
  let numAbs := ofBinaryBits ((List.range K).map fun i ↦ bits.getD (2 * i + 1) false)
  let den := ofBinaryBits ((List.range K).map fun i ↦ bits.getD (2 * i + 2) false)
  Rat.divInt (if bits.headD false then -(numAbs : ℤ) else (numAbs : ℤ)) (den : ℤ)
private lemma ofBinaryBits_map_testBit : ∀ {K n : ℕ}, n.size ≤ K →
    ofBinaryBits ((List.range K).map n.testBit) = n
  | 0, n, h => by have := Nat.size_eq_zero.mp (Nat.le_zero.mp h); subst this; rfl
  | K + 1, n, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ofBinaryBits_cons]
    have hdiv : (n / 2).size ≤ K := Nat.size_le.mpr (by
      have h1 := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right two_pos h)
      rw [pow_succ'] at h1; omega)
    rw [show (n.testBit ∘ Nat.succ) = (n / 2).testBit from funext fun _ ↦ by
      simp [Function.comp_apply, Nat.testBit_succ], ofBinaryBits_map_testBit hdiv, Nat.testBit_zero]
    by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega
/-- `ratOfBits K` reconstructs `q` from `2 * K + 1` bit queries when `ratBitSize q ≤ K`. -/
theorem ratOfBits_map_ratTestBit {q : ℚ} {K : ℕ} (hK : ratBitSize q ≤ K) :
    ratOfBits K ((List.range (2 * K + 1)).map (ratTestBit q)) = q := by
  unfold ratOfBits; dsimp only
  have hgd (j : ℕ) (hj : j < 2 * K + 1) :
      ((List.range (2 * K + 1)).map (ratTestBit q)).getD j false = ratTestBit q j := by
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  rw [show ((List.range (2 * K + 1)).map (ratTestBit q)).headD false = decide (q.num < 0) by
        rw [List.range_succ_eq_map, List.map_cons, List.headD_cons]; simp [ratTestBit],
    List.map_congr_left (g := q.num.natAbs.testBit) fun i hi ↦ by
      have := List.mem_range.mp hi; rw [hgd _ (by omega)]
      simp [ratTestBit, Nat.testBit_zero, show (2 * i + 1) / 2 = i by omega],
    ofBinaryBits_map_testBit ((le_max_left _ _).trans hK),
    List.map_congr_left (g := q.den.testBit) fun i hi ↦ by
      have := List.mem_range.mp hi; rw [hgd _ (by omega)]
      have htb : (2 * i + 2).testBit 0 = false := by simp [Nat.testBit_zero]
      simp only [ratTestBit, show 2 * i + 2 ≠ 0 by omega, ↓reduceIte, htb, Bool.false_eq_true,
        show (2 * i + 2) / 2 - 1 = i by omega],
    ofBinaryBits_map_testBit ((le_max_right _ _).trans hK),
    show (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num by
      cases q.num with | ofNat _ => simp | negSucc _ => simp; omega,
    Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]
/-- Reconstructing a rational number via `ratOfBits` is computable in polynomial time. -/
theorem computableInPolyTime_ratOfBits :
    MultiTapePolyTime (fun p : ℕ × List Bool ↦ ratOfBits p.1 p.2)
      (encPair encUnary encBits) encRat := by
  let EP := PL U1 RawB
  have hK : PT EP U1 Prod.fst := pfst; have hbits : PT EP RawB Prod.snd := psnd
  have hnumMag := ((hK.build_bool_list (pget_d (pfst.comp hbits)
    (padd (pmul (pconst 2) psnd) (pconst 1)))).comp computableInPolyTime_ofBinaryBits).comp
    computableInPolyTime_natCast_int
  have hdenInt := ((hK.build_bool_list (pget_d (pfst.comp hbits)
    (padd (pmul (pconst 2) psnd) (pconst 2)))).comp computableInPolyTime_ofBinaryBits).comp
    computableInPolyTime_natCast_int
  exact (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
    instHasCslibEncodingBits).of_cslib.comp (pRatDivInt (pite (hbits.comp
      computableInPolyTime_list_headD) (hnumMag.comp computableInPolyTime_neg_int) hnumMag) hdenInt)
/-- An oracle language `A` answers sign, numerator, and denominator bits of `g : β → ℚ`. -/
def AnswersRatBits {β : Type} (encB : β ↪ List Bool) (g : β → ℚ) (A : Set (List Bool)) : Prop :=
  ∀ b k, encPair2 encB sharpModEncNat (b, k) ∈ A ↔ ratTestBit (g b) k = true
/-- The canonical rational bit-graph language of `g : β → ℚ` under `encB`. -/
def bitGraphRat {β : Type} (encB : β ↪ List Bool) (g : β → ℚ) : Set (List Bool) :=
  encPair2 encB sharpModEncNat '' {x | ratTestBit (g x.1) x.2 = true}
/-- `bitGraphRat encB g` satisfies `AnswersRatBits encB g`. -/
theorem answersRatBits_bitGraphRat {β : Type} (encB : β ↪ List Bool) (g : β → ℚ) :
    AnswersRatBits encB g (bitGraphRat encB g) :=
  fun _ _ ↦ (encPair2 encB sharpModEncNat).injective.mem_set_image
private lemma getD_encNat_eq_testBit_r (n i : ℕ) : (sharpModEncNat n).getD i false = n.testBit i :=
  by
  rw [sharpModEncNat, Function.Embedding.coeFn_mk, encodeBinaryNat_def, List.getD_eq_getElem?_getD]
  induction n using Nat.binaryRec' generalizing i with | zero => simp | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm]; cases i with | zero => simp | succ j =>
      rw [List.getElem?_cons_succ, ih j, Nat.testBit_bit_succ]
/-- If `g : β → ℚ` is polynomial-time and `encB` has a decoder, `bitGraphRat encB g ∈ InP`. -/
theorem bitGraphRat_mem_P {β : Type} {encB : β ↪ List Bool} {g : β → ℚ}
    (D : Decoder encB) (hg : MultiTapePolyTime g encB encRat) :
    InP encBits (bitGraphRat encB g) := by
  let D' := D.pair Decoder.nat
  have hdec : PT RawB (encPair2 encB sharpModEncNat) D'.decode := D'.computableInPolyTime
  have hq : PT RawB encRat (fun w ↦ g (D'.decode w).1) :=
    (hdec.comp (pPair2Fst encB sharpModEncNat)).comp hg
  have hk : PT RawB sharpModEncNat (fun w ↦ (D'.decode w).2) := hdec.comp (pPair2Snd encB
    sharpModEncNat)
  have hnumAbs := (hq.comp pRatNum).comp computableInPolyTime_natAbs_int
  have hden := hq.comp pRatDen; have hkHalf := pNDiv hk (pconst (eb := sharpModEncNat) 2)
  have hrtb : PT RawB encodeBool (fun w ↦ ratTestBit (g (D'.decode w).1) (D'.decode w).2) := by
    have hcap (n i : ℕ) : (encodeBinaryNat n).getD (min i n.size) false = n.testBit i := by
      change (sharpModEncNat n).getD (min i n.size) false = n.testBit i
      rw [getD_encNat_eq_testBit_r]; rcases le_total i n.size with h | h; · rw [min_eq_left h]
      · rw [min_eq_right h, Nat.testBit_lt_two_pow (Nat.lt_size_self n),
          Nat.testBit_lt_two_pow ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right two_pos h))]
    exact (pite ((hk.prodMk (pconst (eb := sharpModEncNat) 0)).comp
      computableInPolyTime_eq_nat_binary)
      (((hq.comp pRatNum).prodMk (pconst (0 : ℤ))).comp computableInPolyTime_lt_int)
      (pite (pget_d (ofEnc (ec := RawB) hk fun _ ↦ rfl) (pconst 0))
        (pget_d (ofEnc (ec := RawB) hnumAbs fun _ ↦ rfl) ((computableInPolyTime_clampBinToUnary
          ((plen (ofEnc (ec := RawB) hnumAbs fun _ ↦ rfl)).of_eq fun _ ↦ len_encNat_eq_size _)
          hkHalf).of_eq fun _ ↦ clampBinToUnary_eq_min ..))
        (pget_d (ofEnc (ec := RawB) hden fun _ ↦ rfl) ((computableInPolyTime_clampBinToUnary
          ((plen (ofEnc (ec := RawB) hden fun _ ↦ rfl)).of_eq fun _ ↦ len_encNat_eq_size _)
          ((hkHalf.prodMk (pconst (eb := sharpModEncNat) 1)).comp
            computableInPolyTime_sub_nat_binary)).of_eq fun _ ↦ clampBinToUnary_eq_min ..)))).of_eq
      fun w ↦ by
        dsimp only [Function.comp_apply, ratTestBit]
        rw [getD_encNat_eq_testBit_r, hcap, show (sharpModEncNat (g (D'.decode w).1).den).getD
          (min ((D'.decode w).2 / 2 - 1) (g (D'.decode w).1).den.size) false = _ from hcap _ _]
        simp [decide_eq_true_eq]
  have hP := InP.of_bool_computableInPolyTime _ ((pListBeq (ofEnc (ec := RawB) hdec fun _ ↦ rfl)
    (computableInPolyTime_id RawB)).and hrtb)
  have hEq : {w : List Bool | (decide (encPair2 encB sharpModEncNat (D'.decode w) = id w) &&
      ratTestBit (g (D'.decode w).1) (D'.decode w).2) = true} = bitGraphRat encB g :=
    Set.ext fun w ↦ by
      simp only [Set.mem_ofPred_eq, bitGraphRat, Set.mem_image, Bool.and_eq_true, decide_eq_true_eq,
        id_eq]
      exact ⟨fun ⟨hw, hbit⟩ ↦ ⟨D'.decode w, hbit, hw⟩,
        fun ⟨x, hx, he⟩ ↦ by subst he; rw [D'.decode_enc]; exact ⟨rfl, hx⟩⟩
  exact hEq ▸ hP
section OracleElim
private def liftStmtEmpty {K Λ σ : Type} {Γ : K → Type} :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Λ ⊕ (Λ × Bool)) (σ × Bool)
  | .push k f q => .push k (fun s ↦ f s.1) (liftStmtEmpty q)
  | .peek k f q => .peek k (fun s o ↦ (f s.1 o, s.2)) (liftStmtEmpty q)
  | .pop k f q => .pop k (fun s o ↦ (f s.1 o, s.2)) (liftStmtEmpty q)
  | .load f q => .load (fun s ↦ (f s.1, s.2)) (liftStmtEmpty q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.1) (liftStmtEmpty q₁) (liftStmtEmpty q₂)
  | .goto f => .goto fun s ↦ .inl (f s.1) | .halt => .halt
private lemma stepAux_liftStmtEmpty {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStmtEmpty q) (v, false) S =
      ⟨(TM2.stepAux q v S).l.map Sum.inl, ((TM2.stepAux q v S).var, false),
        (TM2.stepAux q v S).stk⟩ := by
  induction q generalizing v S with
  | push _ _ _ ih => exact ih .. | peek _ _ _ ih => exact ih .. | pop _ _ _ ih => exact ih ..
  | load _ _ ih => exact ih .. | goto _ => rfl | halt => rfl
  | branch f _ _ ih₁ ih₂ =>
    cases hf : f v <;> [ (dsimp only [liftStmtEmpty, TM2.stepAux]; rw [hf]; exact ih₂ v S);
      (dsimp only [liftStmtEmpty, TM2.stepAux]; rw [hf]; exact ih₁ v S) ]
private lemma oracle_elim_empty {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β}
    (h : ComputableInPolyTimeWithOracle ea eb (fun _ : List Unit ↦ ([] : List Unit)) f) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTimeWithOracle_iff.mp h with ⟨M⟩
  let _ := M.tm.kDecidableEq; let _ := M.tm.kFin; let _ := M.tm.ΛFin; let _ := M.tm.σFin
  let _ := M.tm.Γk₀Fin; let orc : List (M.tm.Γ M.tm.kQuery) → List (M.tm.Γ M.tm.kAns) := fun _ ↦ []
  let clr (k : M.tm.K) (lS lN : M.tm.Λ ⊕ (M.tm.Λ × Bool)) :
      TM2.Stmt M.tm.Γ (M.tm.Λ ⊕ (M.tm.Λ × Bool)) (M.tm.σ × Bool) :=
    .pop k (fun s o ↦ (s.1, o.isSome)) (.branch Prod.snd
      (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ lS))
      (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ lN)))
  let tm' : FinTM2 := {
    K := M.tm.K, kDecidableEq := M.tm.kDecidableEq, kFin := M.tm.kFin, k₀ := M.tm.k₀, k₁ := M.tm.k₁,
    Γ := M.tm.Γ, Γk₀Fin := M.tm.Γk₀Fin, Λ := M.tm.Λ ⊕ (M.tm.Λ × Bool), main := .inl M.tm.main,
    ΛFin := inferInstance, σ := M.tm.σ × Bool, initialState := (M.tm.initialState, false),
    σFin := inferInstance, m := fun
      | .inl l => match M.tm.m l with
        | .inl stmt => liftStmtEmpty stmt | .inr next => .goto fun _ ↦ .inr (next, false)
      | .inr (next, false) => clr M.tm.kQuery (.inr (next, false)) (.inr (next, true))
      | .inr (next, true) => clr M.tm.kAns (.inr (next, true)) (.inl next) }
  have hclear : ∀ (k : M.tm.K) (lS lN : tm'.Λ) (v : M.tm.σ) (S : ∀ j, List (M.tm.Γ j)),
      tm'.m lS = clr k lS lN → (flip bind tm'.step)^[(S k).length + 1] (some ⟨some lS, (v, false),
        S⟩) = some ⟨some lN, (v, false), Function.update S k []⟩ := fun k lS lN v S hmS ↦ by
    have hgo : ∀ (xs : List (M.tm.Γ k)) (S₀ : ∀ j, List (M.tm.Γ j)), S₀ k = xs →
        (flip bind tm'.step)^[xs.length + 1] (some ⟨some lS, (v, false), S₀⟩) =
          some ⟨some lN, (v, false), Function.update S₀ k []⟩ := fun xs ↦ by
      induction xs with
      | nil => intro S₀ hS₀; change some (TM2.stepAux (tm'.m lS) (v, false) S₀) = _
               rw [hmS]; dsimp only [clr, TM2.stepAux]; rw [hS₀]; exact congrArg some (by simp)
      | cons _ as ih => intro S₀ hS₀; rw [List.length_cons, Nat.add_right_comm,
          Function.iterate_succ_apply, show flip bind tm'.step (some ⟨some lS, (v, false), S₀⟩) =
            some ⟨some lS, (v, false), Function.update S₀ k as⟩ by
            change some (TM2.stepAux (tm'.m lS) (v, false) S₀) = _
            rw [hmS]; dsimp only [clr, TM2.stepAux]; rw [hS₀]; rfl,
          ih _ (Function.update_self _ _ _), Function.update_idem]
    exact hgo _ S rfl
  let liftCfg (c : M.tm.Cfg) : tm'.Cfg := ⟨c.l.map Sum.inl, (c.var, false), c.stk⟩
  let P := max M.tm.stepPushBound 1
  have hnone : ∀ t, (flip bind (M.tm.stepCfg orc))^[t] none = none := fun t ↦ by
    induction t with | zero => rfl | succ _ ih => exact ih
  have hsim : ∀ (s : ℕ) (c c' : M.tm.Cfg) (B : ℕ),
      (∀ k, (c.stk k).length + M.tm.runCost orc s c * P ≤ B) →
      (flip bind (M.tm.stepCfg orc))^[s] (some c) = some c' →
      ∃ d ≤ M.tm.runCost orc s c * (2 * B + 3),
        (flip bind tm'.step)^[d] (some (liftCfg c)) = some (liftCfg c') := by
    intro s; induction s with
    | zero => intro _ _ _ _ h0; obtain rfl := Option.some.inj h0; exact ⟨0, by simp, rfl⟩
    | succ s ih =>
      intro c c' B hB hs; rw [Function.iterate_succ_apply] at hs
      rcases h1 : M.tm.step orc c with _ | ⟨c₁, cost⟩
      · change (flip bind (M.tm.stepCfg orc))^[s] (M.tm.stepCfg orc c) = some c' at hs
        rw [show M.tm.stepCfg orc c = none by simp [OracleFinTM2.stepCfg_def, h1], hnone] at hs
        cases hs
      · change (flip bind (M.tm.stepCfg orc))^[s] (M.tm.stepCfg orc c) = some c' at hs
        rw [show M.tm.stepCfg orc c = some c₁ by simp [OracleFinTM2.stepCfg_def, h1]] at hs
        have hstep : 1 ≤ cost ∧ ∃ d₁ ≤ (c.stk M.tm.kQuery).length + (c.stk M.tm.kAns).length + 3,
            (flip bind tm'.step)^[d₁] (some (liftCfg c)) = some (liftCfg c₁) ∧
            ∀ k, (c₁.stk k).length ≤ (c.stk k).length + cost * P := by
          rcases c with ⟨_ | l, v, S⟩; · simp [OracleFinTM2.step_def] at h1
          simp only [OracleFinTM2.step_def] at h1
          rcases hm : M.tm.m l with stmt | next <;> rw [hm] at h1 <;>
            simp only [Option.some.injEq, Prod.mk.injEq] at h1 <;> rcases h1 with ⟨rfl, rfl⟩
          · refine ⟨le_rfl, 1, by omega, by
              change some (TM2.stepAux (tm'.m (.inl l)) (v, false) S) = _
              simp only [tm', hm, liftCfg, stepAux_liftStmtEmpty]; rfl, fun k ↦ ?_⟩
            have hp := TM2.Stmt.length_stepAux_stk_le stmt v S k
            have hb : stmt.pushBound ≤ M.tm.stepPushBound := by
              have hle := Finset.le_sup (f := fun l' ↦
                match M.tm.m l' with | .inl st => st.pushBound | .inr _ => 0) (Finset.mem_univ l)
              rw [hm] at hle; exact hle.trans (le_of_eq (by
                unfold OracleFinTM2.stepPushBound; congr 1; funext x; cases M.tm.m x <;> rfl))
            dsimp only [P]; omega
          · refine ⟨by omega, ((Function.update S M.tm.kQuery [] M.tm.kAns).length + 1) +
                ((S M.tm.kQuery).length + 1) + 1, by
              dsimp only; by_cases hka : M.tm.kAns = M.tm.kQuery <;>
                [ (rw [hka, Function.update_self]; simp; omega);
                  (rw [Function.update_of_ne hka]; omega) ], by
              rw [Function.iterate_add_apply, Function.iterate_add_apply, show (flip bind
                  tm'.step)^[1] (some (liftCfg ⟨some l, v, S⟩)) = some ⟨some (.inr (next, false)),
                    (v, false), S⟩ by
                    change some (TM2.stepAux (tm'.m (.inl l)) (v, false) S) = _
                    dsimp only [tm']; rw [hm]; rfl,
                hclear M.tm.kQuery (.inr (next, false)) (.inr (next, true)) v S rfl,
                hclear M.tm.kAns (.inr (next, true)) (.inl next) v _ rfl]; rfl, fun k ↦ by
              dsimp only; by_cases hka : k = M.tm.kAns; · subst hka; simp [orc]
              · rw [Function.update_of_ne hka]; by_cases hkq : k = M.tm.kQuery <;>
                  [ (subst hkq; simp); (rw [Function.update_of_ne hkq]; omega) ]⟩
        obtain ⟨hc1, d₁, hd₁, hrun₁, hlen₁⟩ := hstep; have hcost := M.tm.runCost_step_some orc s h1
        obtain ⟨d₂, hd₂, hrun₂⟩ := ih c₁ c' B (fun k ↦ by
          have hBk := hB k; have := hlen₁ k; rw [hcost, Nat.add_mul] at hBk; omega) hs
        refine ⟨d₁ + d₂, ?_, by rw [Nat.add_comm, Function.iterate_add_apply, hrun₁, hrun₂]⟩
        have := hB M.tm.kQuery; have := hB M.tm.kAns; rw [hcost, Nat.add_mul]
        exact Nat.add_le_add (hd₁.trans ((by omega : _ ≤ 2 * B + 3).trans
          (Nat.le_mul_of_pos_left _ hc1))) hd₂
  refine computableInPolyTime_iff.mpr ⟨⟨⟨tm', M.inputAlphabet, M.outputAlphabet⟩,
    M.time * (Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C P) + Polynomial.C 3),
    fun a ↦ ?_⟩⟩
  have hout := M.outputsFun a
  have hex := hsim hout.steps (M.tm.initList ((ea a).map M.inputAlphabet.symm))
    (M.tm.haltList ((eb (f a)).map M.outputAlphabet.symm))
    ((ea a).length + M.time.eval (ea a).length * P) (fun k ↦ Nat.add_le_add (by
      by_cases hk : k = M.tm.k₀ <;>
        [ (subst hk; simp [OracleFinTM2.initList]); simp [OracleFinTM2.initList, hk] ])
      (Nat.mul_le_mul_right P hout.cost_le_m)) hout.evals_in_steps
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).2⟩, by
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      using (Classical.choose_spec hex).1.trans (Nat.mul_le_mul_right _ hout.cost_le_m)⟩
private lemma computableInPolyTime_of_oracle_inP {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {A : Set (List Bool)} {f : α → β}
    (hf : ComputableInPolyTimeWithOracle ea eb (sharpModLanguageOracle A) f)
    (hA : InP (id : List Bool → List Bool) A) : ComputableInPolyTime ea eb f := by
  obtain ⟨dec, hdec_iff, hdec_pt⟩ := inP_iff.mp hA
  exact oracle_elim_empty (hf.comp_oracle (((polyTime_list_cons hdec_pt (pconst [])).of_eq
    (g := sharpModLanguageOracle A) fun w ↦ by
      classical change [dec w] = [decide (w ∈ A)]
      have hiff : dec w = true ↔ w ∈ A := (hdec_iff w).symm; cases hd : dec w <;> simp_all
    ).computableInPolyTimeWithOracle (oracle := fun _ : List Unit ↦ ([] : List Unit))))
private lemma computableInPolyTimeWithOracle_queryWords_r (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle (encList encBits) RawB (sharpModLanguageOracle A)
      (fun ws ↦ ws.map fun w ↦ @decide (w ∈ A) (Classical.propDecidable _)) := by
  classical
  let dA : List Bool → Bool := fun w ↦ decide (w ∈ A)
  have hcombine : PT (PL (encList2 encBits) (encList2 encBool)) encBits Prod.snd := by
    have hraw : PT (PL (encList2 encBits) (encList2 encBool)) RawB (fun p ↦ encList2 encBool p.2) :=
      ofEnc (ec := RawB) psnd fun _ ↦ rfl
    exact ((pdiv (plen hraw) (pconst 4)).of_eq (g := fun p ↦ p.2.length) fun p ↦ by
      have h4 : ∀ bs : List Bool, (encList2 encBool bs).length = 4 * bs.length := fun bs ↦ by
        induction bs with | nil => rfl | cons b _ ih =>
          change ([true, b, false, false] ++ encList2 encBool _).length = _; simp [ih]; omega
      change (encList2 encBool p.2).length / 4 = _; rw [h4]; omega).build_bool_list
      ((pget_d (pfst.comp hraw) (padd (pmul (pconst 4) psnd) (pconst 1))).of_eq
        (g := fun q ↦ q.1.2.getD q.2 false) fun q ↦ by
          have hgo : ∀ (bs : List Bool) (i : ℕ),
              (encList2 encBool bs).getD (4 * i + 1) false = bs.getD i false := fun bs ↦ by
            induction bs with | nil => intro _; simp | cons b _ ih =>
              intro i; cases i with | zero => rfl | succ k =>
                change ([true, b, false, false] ++ encList2 encBool _).getD (4 * (k + 1) + 1) false
                  = _; rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega,
                  List.getD_append_right _ _ _ _ (by simp)]; simpa using ih k
          exact hgo q.1.2 q.2) |>.of_eq fun p ↦ List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getElem?_eq_getElem (by simpa using hi : i < p.2.length)]
  obtain ⟨f', rfl, hf'⟩ := (PolyTimeFuncTuringReducible.of_batchQueries Decoder.bool
    (encA := encList2 encBits) (encγ := encBits) (encB := encBits) (encδ := encBool)
    (f := fun ws ↦ ws.map dA) (g := dA) id (fun _ ↦ 1) Prod.snd (computableInPolyTime_id _)
    (pconst 1) hcombine (fun _ _ _ ↦ by change [dA _].length ≤ 1; simp) (fun _ ↦ rfl))
    _ (answersEncodedBits_encodedBitGraph encBits encBool dA)
  let D3 := Decoder.bits.pair (Decoder.bool.pair Decoder.nat)
  let E3 := encPair2 encBits (encPair2 encBool sharpModEncNat)
  have hdec := D3.computableInPolyTime; have hbi := hdec.comp (pPair2Snd encBits _)
  have hsim : ComputableInPolyTimeWithOracle RawB RawB (sharpModLanguageOracle A)
      (sharpModLanguageOracle (encodedBitGraph encBits encBool dA)) :=
    (ComputableInPolyTimeWithOracle.ite
      (((pListBeq (ofEnc (ec := RawB) hdec fun _ ↦ rfl) (computableInPolyTime_id RawB)).and
        (((hbi.comp (pPair2Snd encBool sharpModEncNat)).prodMk (pconst (eb := sharpModEncNat)
          0)).comp
          computableInPolyTime_eq_nat_binary)).computableInPolyTimeWithOracle
        (oracle := sharpModLanguageOracle A))
      (ComputableInPolyTimeWithOracle.ite
        (((hbi.comp (pPair2Fst encBool sharpModEncNat)).comp
          instHasCslibEncodingBool.of_cslib).computableInPolyTimeWithOracle
          (oracle := sharpModLanguageOracle A))
        (ComputableInPolyTimeWithOracle.query_of_poly_bound (sharpModLanguageOracle A) _
          (hdec.comp (pPair2Fst encBits _)) ⟨Polynomial.C 1, fun _ ↦ by simp
            [sharpModLanguageOracle]⟩)
        ((pconst [true]).computableInPolyTimeWithOracle (oracle := sharpModLanguageOracle A)))
      ((pconst [false]).computableInPolyTimeWithOracle (oracle := sharpModLanguageOracle A))).of_eq
      fun u ↦ by
        have hP : u ∈ encodedBitGraph encBits encBool dA ↔ E3 (D3.decode u) = u ∧
            (D3.decode u).2.2 = 0 ∧ ((D3.decode u).2.1 = false ∨ (D3.decode u).1 ∈ A) := by
          simp only [encodedBitGraph, Set.mem_image, Set.mem_ofPred_eq]; constructor
          · rintro ⟨x, hx, hxu⟩; have hEq : x = D3.decode u := by rw [← hxu, D3.decode_enc]
            subst hEq; refine ⟨hxu, ?_⟩; cases hb : (D3.decode u).2.1
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hx
              have : (encBool (dA (D3.decode u).1)).length = 1 := rfl; exact ⟨by omega, Or.inl rfl⟩
            · simp only [hb, ↓reduceIte] at hx
              have hi0' : (D3.decode u).2.2 = 0 := by
                by_contra hne
                rw [List.getD_eq_default _ _ (by change 1 ≤ _; omega)] at hx; cases hx
              rw [hi0'] at hx; exact ⟨hi0', Or.inr (of_decide_eq_true hx)⟩
          · rintro ⟨hr, hi, hdisj⟩; refine ⟨D3.decode u, ?_, hr⟩
            cases hb : (D3.decode u).2.1
            · simp only [Bool.false_eq_true, ↓reduceIte, hi, decide_eq_true_eq]
              change 0 < [dA _].length; simp
            · rcases hdisj with hf | hm; · rw [hb] at hf; cases hf
              · simp only [↓reduceIte, hi]; exact decide_eq_true hm
        simp only [sharpModLanguageOracle, Function.comp_apply, id_eq, Bool.and_eq_true,
          decide_eq_true_eq]
        change (if E3 (D3.decode u) = u ∧ (D3.decode u).2.2 = 0 then
          if (D3.decode u).2.1 = true then [decide ((D3.decode u).1 ∈ A)] else [true]
          else [false]) = [decide (u ∈ encodedBitGraph encBits encBool dA)]
        by_cases hr : E3 (D3.decode u) = u
        · by_cases hi : (D3.decode u).2.2 = 0
          · by_cases hb : (D3.decode u).2.1 = true
            · simp only [hr, hi, hb, and_self, ↓reduceIte]
              exact congrArg (fun b ↦ [b])
                (decide_eq_decide.mpr (by rw [hP]; simp [hr, hi, hb])).symm
            · have hbf : (D3.decode u).2.1 = false := Bool.eq_false_iff.mpr hb
              simp only [hr, hi, hb, and_self, ↓reduceIte]
              exact congrArg (fun b ↦ [b]) (decide_eq_true (hP.mpr ⟨hr, hi, Or.inl hbf⟩)).symm
          · simp only [hi, and_false, ↓reduceIte]
            exact congrArg (fun b ↦ [b]) (decide_eq_false (by rw [hP]; simp [hi])).symm
        · simp only [hr, false_and, ↓reduceIte]
          exact congrArg (fun b ↦ [b]) (decide_eq_false (by rw [hP]; simp [hr])).symm
  exact (hf'.comp_oracle hsim).comp_poly_left (pList2OfEncList encBits)
end OracleElim
/-- Polynomial-time parsimonious reduction from `f : α → ℕ` to `h : β → ℕ`. -/
@[expose] def ParsimoniousReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (h : β → ℕ) : Prop :=
  ∃ r : α → β, MultiTapePolyTime r encA encB ∧ ∀ a, h (r a) = f a
/-- Polynomial-time counting Turing reduction from `f : α → ℕ` to `g : β → ℚ`. -/
def RatCountingTuringReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℚ) : Prop :=
  PolyTimeOracleProgram encA sharpModEncNat (AnswersRatBits encB g) (· = f)
/-- `#P`-hardness of `g : β → ℚ` under polynomial-time rational counting Turing reductions. -/
def RatCountingTuringHard {β : Type} (encB : β ↪ List Bool) (g : β → ℚ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpPClass encA → RatCountingTuringReducible encA encB f g
/-- Precomposing a rational counting Turing reduction with a parsimonious reduction. -/
theorem RatCountingTuringReducible.comp_parsimonious {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → ℕ} {h : β → ℕ} {g : γ → ℚ} (hfh : ParsimoniousReducible encA encB f h)
    (hhg : RatCountingTuringReducible encB encC h g) :
    RatCountingTuringReducible encA encC f g := fun A hA ↦ by
  obtain ⟨r, hr, hfr⟩ := hfh; obtain ⟨h', rfl, hh'⟩ := hhg A hA
  exact ⟨f, rfl, (hh'.comp_poly_left hr).of_eq fun a ↦ hfr a⟩
/-- Polynomial-time computability of `g` transfers across `RatCountingTuringReducible`. -/
theorem RatCountingTuringReducible.computableInPolyTime_of_decoder {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (D : Decoder encB) {f : α → ℕ} {g : β → ℚ}
    (hfg : RatCountingTuringReducible encA encB f g) (hg : MultiTapePolyTime g encB encRat) :
    MultiTapePolyTime f encA sharpModEncNat := by
  obtain ⟨f', rfl, hf'⟩ := hfg (bitGraphRat encB g) (answersRatBits_bitGraphRat encB g)
  exact computableInPolyTime_of_oracle_inP hf' (bitGraphRat_mem_P D hg)
/-- A polynomial-time `RatCountingTuringHard` function collapses `#P` to `FP`. -/
theorem RatCountingTuringHard.computableInPolyTime_of_decoder {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (D : Decoder encB) {g : β → ℚ}
    (hhard : RatCountingTuringHard encB g) (hg : MultiTapePolyTime g encB encRat) {f : α → ℕ}
    (hf : f ∈ SharpPClass encA) : MultiTapePolyTime f encA sharpModEncNat :=
  (hhard encA f hf).computableInPolyTime_of_decoder D hg
/-- A polynomial-time `RatCountingTuringHard` function implies `P = NP` under every encoding. -/
theorem RatCountingTuringHard.P_eq_NP_of_decoder {α β : Type}
    {encB : β ↪ List Bool} (D : Decoder encB) {g : β → ℚ} (hhard : RatCountingTuringHard encB g)
    (hg : MultiTapePolyTime g encB encRat) (encA : α ↪ List Bool) :
    {L : Set α | InP encA L} = {L : Set α | InNP encA L} := by
  have h3 := hhard.computableInPolyTime_of_decoder D hg (encA := encThreeSAT) threeSATCount_inSharpP
  have hP := InP.of_bool_computableInPolyTime _ (((pconst (eb := sharpModEncNat) 0).prodMk h3).comp
    computableInPolyTime_lt_nat_binary)
  have hEq : {Φ : ThreeSATInstance | decide (0 < threeSATCount Φ) = true} = threeSATLanguage :=
    Set.ext fun Φ ↦ by simp [mem_threeSATLanguage_iff, threeSATCount_pos_iff]
  have hPEqNP : PEqNP := pEqNP_iff_inP_threeSATLanguage.mpr (hEq ▸ hP)
  exact Set.ext fun L ↦ ⟨fun hP ↦ hP.inNP, fun hNP ↦ hPEqNP encA L hNP⟩
/-- Non-adaptive polynomial-time batch (truth-table) reduction from `f : α → Y` to `g : β → Z`. -/
@[expose] def PolyTimeBatchReducible {α β Y Z : Type}
    (encA : α ↪ List Bool) (encY : Y ↪ List Bool) (encB : β ↪ List Bool) (encZ : Z ↪ List Bool)
    (sizeZ : Z → ℕ) (f : α → Y) (g : β → Z) : Prop :=
  ∃ (queries : α → List β) (bound : α → ℕ) (combine : α × List Z → Y),
    MultiTapePolyTime queries encA (encList encB) ∧ MultiTapePolyTime bound encA encUnary ∧
    MultiTapePolyTime combine (encPair encA (encList encZ)) encY ∧
    (∀ a, ∀ b ∈ queries a, sizeZ (g b) ≤ bound a) ∧ (∀ a, combine (a, (queries a).map g) = f a)
/-- Guarded single-query constructor for `PolyTimeBatchReducible`. -/
theorem PolyTimeBatchReducible.of_guardedSingle {α β Y Z : Type}
    {encA : α ↪ List Bool} {encY : Y ↪ List Bool} {encB : β ↪ List Bool} {encZ : Z ↪ List Bool}
    {sizeZ : Z → ℕ} {f : α → Y} {g : β → Z} (defaultZ : Z) (guard : α → Bool) (trivialVal : α → Y)
    (query : α → β) (bound : α → ℕ) (recover : α × Z → Y)
    (hguard : MultiTapePolyTime guard encA encBool) (htriv : MultiTapePolyTime trivialVal encA encY)
    (hquery : MultiTapePolyTime query encA encB) (hbound : MultiTapePolyTime bound encA encUnary)
    (hrecover : MultiTapePolyTime recover (encPair encA encZ) encY)
    (hsize : ∀ a, guard a = true → sizeZ (g (query a)) ≤ bound a)
    (htrivSpec : ∀ a, guard a = false → trivialVal a = f a)
    (hspec : ∀ a, guard a = true → recover (a, g (query a)) = f a) :
    PolyTimeBatchReducible encA encY encB encZ sizeZ f g := by
  have hg' : PT encA encodeBool guard := hguard.comp instHasCslibEncodingBool.of_cslib
  exact ⟨fun a ↦ if guard a then [query a] else [], bound,
    fun p ↦ if guard p.1 then recover (p.1, p.2.headD defaultZ) else trivialVal p.1,
    pite hg' (LCons encB hquery (pconst [])) (pconst []), hbound,
    pite ((pPairFst encA (encList encZ)).comp hg')
      ((pPairMk encA encZ (pPairFst encA (encList encZ))
        ((pPairSnd encA (encList encZ)).comp (LHeadD encZ defaultZ))).comp hrecover)
      ((pPairFst encA (encList encZ)).comp htriv), fun a b hb ↦ by
      cases hga : guard a
      · simp only [hga, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hb
      · simp only [hga, ↓reduceIte, List.mem_singleton] at hb; subst hb; exact hsize a hga,
    fun a ↦ by cases hga : guard a <;> [simpa [hga] using htrivSpec a hga;
      simpa [hga] using hspec a hga]⟩
/-- Single-query constructor for `PolyTimeBatchReducible`. -/
theorem PolyTimeBatchReducible.of_single {α β Y Z : Type} {encA : α ↪ List Bool}
    {encY : Y ↪ List Bool} {encB : β ↪ List Bool} {encZ : Z ↪ List Bool} {sizeZ : Z → ℕ}
    {f : α → Y} {g : β → Z} (defaultZ : Z) (query : α → β) (bound : α → ℕ) (recover : α × Z → Y)
    (hquery : MultiTapePolyTime query encA encB) (hbound : MultiTapePolyTime bound encA encUnary)
    (hrecover : MultiTapePolyTime recover (encPair encA encZ) encY)
    (hsize : ∀ a, sizeZ (g (query a)) ≤ bound a) (hspec : ∀ a, recover (a, g (query a)) = f a) :
    PolyTimeBatchReducible encA encY encB encZ sizeZ f g :=
  PolyTimeBatchReducible.of_guardedSingle defaultZ (fun _ ↦ true) (fun a ↦ recover (a, defaultZ))
    query bound recover (pconst (eb := encBool) true) ((pPairMk encA encZ
      (computableInPolyTime_id encA) (pconst defaultZ)).comp hrecover)
    hquery hbound hrecover (fun a _ ↦ hsize a) (fun _ h ↦ by cases h) (fun a _ ↦ hspec a)
private def unflattenByLengths {Z : Type} (lens : List ℕ) (zs : List Z) : List (List Z) :=
  (List.range lens.length).map fun i ↦ (zs.drop (lens.take i).sum).take (lens.getD i 0)
private lemma unflattenByLengths_flatten {Z : Type} (xss : List (List Z)) :
    unflattenByLengths (xss.map List.length) xss.flatten = xss := by
  have hdrop : ∀ (ys : List (List Z)) (i : ℕ) (hi : i < ys.length),
      (ys.flatten.drop ((ys.map List.length).take i).sum).take ((ys.map List.length).getD i 0) =
        ys[i]'hi := fun ys ↦ by
    induction ys with | nil => intro _ hi; simp at hi | cons _ _ ih =>
      intro i hi; cases i with | zero => simp | succ i =>
        simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
          ← List.drop_drop, List.drop_left, List.getD_cons_succ, List.getElem_cons_succ]
        exact ih i (Nat.lt_of_succ_lt_succ (by simpa using hi))
  exact List.ext_getElem (by simp [unflattenByLengths]) fun i _ hi2 ↦ by
    simp only [unflattenByLengths, List.getElem_map, List.getElem_range]; exact hdrop xss i hi2
private lemma pUnaryListFold (op : ℕ → ℕ → ℕ)
    (hop : PT (PL U1 U1) U1 (fun p ↦ op p.1 p.2)) (hle : ∀ a b, op a b ≤ a + b) :
    PT (encList encUnary) U1 (fun l : List ℕ ↦ l.foldl op 0) := by
  let stepR : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encUnary (op q.2.length (q.1.1.getD q.1.2 0))
  have hstep : PT (PL (PL (encList encUnary) U1) RawB) RawB stepR :=
    ofEnc ((((plen (psnd (ea := PL (encList encUnary) U1) (eb := RawB))).prodMk
      ((pfst.comp (LGet encUnary 0)).comp instHasCslibEncodingUnary.of_cslib)).comp hop).comp
        instHasCslibEncodingUnary.to_cslib) fun _ ↦ rfl
  have hinv : ∀ (l : List ℕ) (j : ℕ), j ≤ l.length →
      iterUnary stepR (fun _ ↦ []) l j = encUnary ((l.take j).foldl op 0) := fun l j ↦ by
    induction j with | zero => intro _; simp [iterUnary_zero] | succ k ih =>
      intro hk; rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]; have hk' := Nat.lt_of_succ_le hk
      simp only [stepR, encUnary_apply, List.length_replicate, List.getD_eq_getElem _ _ hk',
        List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact (((LLen encUnary).iterate_unary (pconst []) hstep Polynomial.X fun l j hj ↦ by
    rw [hinv l j hj, encUnary_apply, List.length_replicate]
    have hbd : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl op acc ≤ acc + xs.sum := fun xs ↦ by
      induction xs with | nil => intro _; simp | cons x _ ih' =>
        intro acc; exact (ih' (op acc x)).trans (by have := hle acc x; simp; omega)
    have hsum : ∀ xs : List ℕ, xs.sum ≤ (encList encUnary xs).length := fun xs ↦ by
      induction xs with | nil => simp | cons _ _ ih' =>
        rw [List.sum_cons, encList_cons, List.length_append, len_fb, encUnary_apply,
          List.length_replicate]; omega
    have hs := congrArg (fun xs ↦ (encList encUnary xs).length) (List.take_append_drop j l)
    rw [encList_app, List.length_append] at hs
    simpa using (hbd (l.take j) 0).trans (by have := hsum (l.take j); omega)).comp
      (plen (computableInPolyTime_id RawB))).of_eq fun l ↦ by
    dsimp only [Function.comp_apply, RawB, id_eq]; rw [hinv l l.length le_rfl, List.take_length]
    simp
/-- **Transitivity of `PolyTimeBatchReducible`**. -/
theorem PolyTimeBatchReducible.trans {α β γ X Y Z : Type}
    {encA : α ↪ List Bool} {encX : X ↪ List Bool} {encB : β ↪ List Bool} {encY : Y ↪ List Bool}
    {encC : γ ↪ List Bool} {encZ : Z ↪ List Bool} {sizeY : Y → ℕ} {sizeZ : Z → ℕ}
    {f : α → X} {g : β → Y} {h : γ → Z}
    (hfg : PolyTimeBatchReducible encA encX encB encY sizeY f g)
    (hgh : PolyTimeBatchReducible encB encY encC encZ sizeZ g h) :
    PolyTimeBatchReducible encA encX encC encZ sizeZ f h := by
  obtain ⟨q₁, _, c₁, hq₁, _, hc₁, _, hspec₁⟩ := hfg
  obtain ⟨q₂, b₂, c₂, hq₂, hb₂, hc₂, hsize₂, hspec₂⟩ := hgh
  have hmaxP : PT (encList encUnary) U1 (fun l : List ℕ ↦ l.foldl max 0) :=
    pUnaryListFold max ((pite (ple (pfst (ea := U1) (eb := U1)) psnd) psnd pfst).of_eq fun _ ↦ by
      simp [max_def]) (fun a b ↦ max_le (Nat.le_add_right a b) (Nat.le_add_left b a))
  have hsumP : PT (encList encUnary) U1 List.sum :=
    (pUnaryListFold (· + ·) (padd pfst psnd) fun _ _ ↦ le_rfl).of_eq fun _ ↦ List.sum_eq_foldl.symm
  by_cases hB : Nonempty β
  · obtain ⟨dB⟩ := hB; by_cases hZ : Nonempty Z
    · obtain ⟨dZ⟩ := hZ
      have hunflat : PT (PL (encList encUnary) (encList encZ)) (encList (encList encZ))
          (fun r ↦ unflattenByLengths r.1 r.2) :=
        LBuild (encList encZ) (pfst.comp (LLen encUnary)) (LTake encZ dZ (LDrop encZ dZ
          (pfst.comp psnd) ((LTake encUnary 0 (pfst.comp (pfst (ea := encList encUnary)
            (eb := encList encZ))) psnd).comp hsumP))
          ((((pfst.comp (pfst (ea := encList encUnary) (eb := encList encZ))).prodMk psnd).comp
            (LGet encUnary 0)).comp instHasCslibEncodingUnary.of_cslib))
      have hcombine : PT (encPair encA (encList encZ)) encX (fun p ↦
          let bs := q₁ p.1; let chunks := unflattenByLengths (bs.map fun b ↦ (q₂ b).length) p.2
          c₁ (p.1, (List.range bs.length).map fun i ↦ c₂ (bs.getD i dB, chunks.getD i []))) := by
        let EP := PL encA (encList encZ); have ha : PT EP encA Prod.fst := pfst
        have hbs := ha.comp hq₁
        have hchunks := ((LMap encB encUnary hbs ((psnd.comp (hq₂.comp (LLen encC))).comp
          instHasCslibEncodingUnary.to_cslib) dB).prodMk psnd).comp hunflat
        exact (brP encA (encList encZ)).of_cslib.comp ((pPairMk encA (encList encY) ha
          (LBuild encY (hbs.comp (LLen encB)) ((pPairMk encB (encList encZ) (((pfst.comp hbs).prodMk
            psnd).comp (LGet encB dB)) (((pfst.comp hchunks).prodMk psnd).comp
            (LGet (encList encZ) []))).comp hc₂))).comp hc₁)
      refine ⟨fun a ↦ (q₁ a).flatMap q₂, fun a ↦ ((q₁ a).map b₂).foldl max 0, _,
        ((LMap encB (encList encC) hq₁ (psnd.comp hq₂) dB).comp (LFlatten encC)).of_eq
          fun _ ↦ List.flatMap_def .., ((LMap encB encUnary hq₁ (psnd.comp hb₂) dB).comp hmaxP).comp
          instHasCslibEncodingUnary.to_cslib, hcombine, fun a c hc ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.mp hc
        have hm' : ∀ (zs : List ℕ) (a : ℕ), a ≤ zs.foldl max a := fun zs ↦ by
          induction zs with | nil => intro _; exact le_rfl | cons z _ ihz =>
            intro a; exact (le_max_left a z).trans (ihz (max a z))
        have hmax : ∀ (l : List ℕ) (acc x : ℕ), x ∈ l → x ≤ l.foldl max acc := fun l ↦ by
          induction l with | nil => intro _ _ h; simp at h | cons y ys ih =>
            intro acc x hx; rcases List.mem_cons.mp hx with rfl | hm
            · exact (le_max_right acc x).trans (hm' ys (max acc x))
            · exact ih (max acc y) x hm
        exact (hsize₂ b c hcb).trans (hmax _ 0 _ (List.mem_map_of_mem hb))
      · dsimp only
        rw [show ((q₁ a).flatMap q₂).map h = ((q₁ a).map fun b ↦ (q₂ b).map h).flatten by
              rw [List.map_flatMap, List.flatMap_def], show ((q₁ a).map fun b ↦ (q₂ b).length) =
              ((q₁ a).map fun b ↦ (q₂ b).map h).map List.length by
              rw [List.map_map]; exact List.map_congr_left fun _ _ ↦ (List.length_map _).symm,
          unflattenByLengths_flatten, show ((List.range (q₁ a).length).map fun i ↦
              c₂ ((q₁ a).getD i dB, ((q₁ a).map fun b ↦ (q₂ b).map h).getD i [])) = (q₁ a).map g
            from List.ext_getElem (by simp) fun i hi _ ↦ by
              have hi' : i < (q₁ a).length := by simpa using hi
              simp [List.getElem?_eq_getElem hi', hspec₂], hspec₁]
    · have hq₂_nil : ∀ b, q₂ b = [] := fun b ↦ by
        cases hq : q₂ b with | nil => rfl | cons c _ => exact (hZ ⟨h c⟩).elim
      exact ⟨fun _ ↦ [], fun _ ↦ 0, fun p ↦ c₁ (p.1, (q₁ p.1).map fun b ↦ c₂ (b, [])),
        pconst (eb := encList encC) [], pconst (eb := encUnary) 0,
        (pPairMk encA (encList encY) (pPairFst encA (encList encZ)) (LMap encB encY
          ((pPairFst encA (encList encZ)).comp hq₁) ((pPairMk encB (encList encZ) psnd
            (pconst (eb := encList encZ) [])).comp hc₂) dB)).comp hc₁,
        (fun _ _ hc ↦ by cases hc), fun a ↦ by
          dsimp only; rw [List.map_congr_left (g := g) fun b _ ↦ by
            simpa [hq₂_nil b] using hspec₂ b, hspec₁]⟩
  · have hq₁_nil : ∀ a, q₁ a = [] := fun a ↦ by
      cases hq : q₁ a with | nil => rfl | cons b _ => exact (hB ⟨b⟩).elim
    exact ⟨fun _ ↦ [], fun _ ↦ 0, fun p ↦ c₁ (p.1, []), pconst (eb := encList encC) [],
      pconst (eb := encUnary) 0, (pPairMk encA (encList encY) (pPairFst encA (encList encZ))
        (pconst (eb := encList encY) [])).comp hc₁,
      (fun _ _ hc ↦ by cases hc), fun a ↦ by simpa [hq₁_nil a] using hspec₁ a⟩
private lemma batch_oracle_reduce {α β Z : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encZ : Z ↪ List Bool} {sizeZ : Z → ℕ} {f : α → ℕ} {g : β → Z} {Admissible : Set (List Bool) →
      Prop} (h : PolyTimeBatchReducible encA sharpModEncNat encB encZ sizeZ f g) (W : ℕ → ℕ)
    (hW : PT U1 U1 W) (bitFn : Z → ℕ → Bool) (decFn : ℕ → List Bool → Z)
    (hdecFn : PT (PL U1 RawB) encZ (fun p ↦ decFn p.1 p.2))
    (hrec : ∀ {z K}, sizeZ z ≤ K → decFn K ((List.range (W K)).map (bitFn z)) = z)
    (hAd : ∀ A, Admissible A → ∀ b k, encPair2 encB sharpModEncNat (b, k) ∈ A ↔ bitFn (g b) k =
      true) :
    PolyTimeOracleProgram encA sharpModEncNat Admissible (· = f) := fun A hA ↦ by
  classical
  obtain ⟨queries, bound, combine, hq, hb, hc, hsize, hspec⟩ := h
  have hb' : PT encA U1 bound := hb.comp instHasCslibEncodingUnary.of_cslib
  by_cases hB : Nonempty β
  · obtain ⟨dB⟩ := hB
    let qWords (a : α) : List (List Bool) :=
      (queries a).flatMap fun b ↦ (List.range (W (bound a))).map fun k ↦ encPair2 encB
        sharpModEncNat (b, k)
    let decBatch (p : α × List Bool) : List Z := (List.range (queries p.1).length).map fun j ↦
      decFn (bound p.1) ((p.2.drop (j * W (bound p.1))).take (W (bound p.1)))
    have hK : PT (PL (PL encA RawB) U1) U1 (fun q ↦ bound q.1.1) := (pfst.comp pfst).comp hb'
    have hdec : PT (PL encA RawB) (encList encZ) decBatch := LBuild encZ
      (pfst.comp (hq.comp (LLen encB))) ((hK.prodMk (pListTake (polyTime_list_drop (pfst.comp psnd)
        (pmul psnd (hK.comp hW))) (hK.comp hW))).comp hdecFn)
    have h1 := ((computableInPolyTime_id encA).computableInPolyTimeWithOracle
      (oracle := sharpModLanguageOracle A)).prodMk
      ((computableInPolyTimeWithOracle_queryWords_r A).comp_poly_left
        (((LMap encB (encList encBits) hq (LBuild encBits ((pfst.comp hb').comp hW)
          (ofEnc (ec := RawB) (pPair2Mk encB sharpModEncNat (pfst.comp psnd)
            (psnd.comp computableInPolyTime_unary_to_binary)) fun _ ↦ rfl)) dB).comp
          (LFlatten encBits)).of_eq (g := qWords) fun _ ↦ List.flatMap_def ..))
    refine ⟨f, rfl, (h1.comp_poly_right ((pPairMk encA (encList encZ) pfst hdec).comp hc)).of_eq
      fun a ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq]
    have hdt : ∀ (l : List β) (F : β → List Bool) (w j : ℕ), (∀ x ∈ l, (F x).length = w) →
        (hj : j < l.length) → ((l.flatMap F).drop (j * w)).take w = F (l[j]'hj) := fun l F w ↦ by
      induction l with | nil => intro _ _ hj; simp at hj | cons x _ ih =>
        intro j hlen hj; cases j with
        | zero => simpa using List.take_left' (hlen x List.mem_cons_self)
        | succ j =>
          rw [List.flatMap_cons, show (j + 1) * w = w + j * w by ring, ← List.drop_drop,
            List.drop_left' (hlen x List.mem_cons_self), List.getElem_cons_succ]
          exact ih j (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) (Nat.lt_of_succ_lt_succ hj)
    have hmap : (qWords a).map (fun w ↦ decide (w ∈ A)) =
        (queries a).flatMap fun b ↦ (List.range (W (bound a))).map (bitFn (g b)) := by
      rw [List.map_flatMap]; refine congrArg List.flatten (List.map_congr_left fun b _ ↦ ?_)
      rw [List.map_map]; refine List.map_congr_left fun k _ ↦ ?_
      simp only [Function.comp_apply, hAd A hA b k]; cases bitFn (g b) k <;> rfl
    rw [show decBatch (a, (qWords a).map fun w ↦ decide (w ∈ A)) = (queries a).map g by
      rw [hmap]; refine List.ext_getElem (by simp [decBatch]) fun j _ hj2 ↦ ?_
      have hj : j < (queries a).length := by simpa using hj2
      simp only [decBatch, List.getElem_map, List.getElem_range,
        hdt (queries a) (fun b ↦ (List.range (W (bound a))).map (bitFn (g b))) (W (bound a)) j
          (fun _ _ ↦ by simp) hj, hrec (hsize a (queries a)[j] (List.getElem_mem hj))], hspec a]
  · have hq_nil : ∀ a, queries a = [] := fun a ↦ by
      cases hqa : queries a with | nil => rfl | cons b _ => exact (hB ⟨b⟩).elim
    exact ⟨f, rfl, (((pPairMk encA (encList encZ) (computableInPolyTime_id encA)
      (pconst (eb := encList encZ) [])).comp hc).of_eq fun a ↦ by
        simpa [hq_nil a] using hspec a).computableInPolyTimeWithOracle (oracle :=
          sharpModLanguageOracle A)⟩
/-- Every `ℕ → ℕ` batch reduction yields a `CountingTuringReducible` reduction. -/
theorem PolyTimeBatchReducible.toCountingTuringReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (h : PolyTimeBatchReducible encA sharpModEncNat encB sharpModEncNat Nat.size f g) :
    CountingTuringReducible encA encB f g :=
  batch_oracle_reduce h id (computableInPolyTime_id U1) Nat.testBit (fun _ bs ↦ ofBinaryBits bs)
    (psnd.comp computableInPolyTime_ofBinaryBits) (fun hK ↦ ofBinaryBits_map_testBit hK)
    (fun _ hA ↦ hA)
/-- Every `ℕ ← ℚ` batch reduction yields a `RatCountingTuringReducible` reduction. -/
theorem PolyTimeBatchReducible.toRatCountingTuringReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℚ}
    (h : PolyTimeBatchReducible encA sharpModEncNat encB encRat ratBitSize f g) :
    RatCountingTuringReducible encA encB f g := batch_oracle_reduce h (fun K ↦ 2 * K + 1)
    (padd (pmul (pconst 2) (computableInPolyTime_id U1)) (pconst 1)) ratTestBit ratOfBits
    ((@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
      instHasCslibEncodingBits).to_cslib.comp computableInPolyTime_ratOfBits)
    (fun hK ↦ ratOfBits_map_ratTestBit hK) (fun _ hA ↦ hA)
example : ratListSum [1 / 2, 1 / 3] = 5 / 6 ∧ ratRoundNat (5 / 6) = 1 ∧
    (lagrangeInterpCoeffs (geomRatNodes 2 1)
      ((geomRatNodes 2 1).map (Polynomial.C (3 : ℚ) + Polynomial.C 5 * Polynomial.X).eval)).getD
        1 0 = 5 :=
  ⟨by rw [ratListSum_eq_sum]; norm_num, ratRoundNat_eq_of_abs_sub_lt_half (by norm_num), by
    have hdeg : (Polynomial.C (3 : ℚ) + Polynomial.C 5 * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] using
      getD_lagrangeInterpCoeffs_geomRatNodes (r := (2 : ℚ)) (by norm_num) (by norm_num)
        (Polynomial.C (3 : ℚ) + Polynomial.C 5 * Polynomial.X) hdeg (by omega : 1 ≤ 1)⟩
end Computability
end PaperLib
