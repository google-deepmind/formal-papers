module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Optimization.LinearProgramming.EllipsoidLP

import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.BareissElimination
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Polynomial-Time Certificates for Exact Rational Linear Programming

Proves unconditional polynomial-time computability (`MultiTapePolyTime`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for `lpFeasible`, `lpSolveFeasible`, and `lpMinimize`
in `PaperLib.Optimization.LinearProgramming.EllipsoidLP`, yielding
`InP LPFeasibility.encSystem LPFeasibility` and exact rational LP solving/minimization via
fraction-free Bareiss elimination and Cramer's rule.

## Main results

* `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpFeasible`,
  `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpFeasible'`,
  `PaperLib.Optimization.EllipsoidLP.lpFeasibility_mem_P`,
  `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpSolveFeasible`,
  `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpMinimize`.

## References

* L. G. Khachiyan (1979), Dokl. Akad. Nauk SSSR 244; M. Grötschel, L. Lovász, A. Schrijver (1988),
  Springer, Ch. 3 & §6.5; A. Schrijver (1986), Wiley, §§10.1 & 13.4.
-/

public section
namespace PaperLib.Optimization.EllipsoidLP

open _root_.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Computability.PCSP
open PaperLib.Computability.Complexity (encSignedInt)
open PaperLib.Computability (MultiTapePolyTime encBool encUnary encPair encList frameBits
  HasCslibEncoding instHasCslibEncodingProd instHasCslibEncodingUnary instHasCslibEncodingBool
  instHasCslibEncodingEmb computableInPolyTime_of_encode_eq computableInPolyTime_reencode_along
  encodeAugMatrix bareissRun bareissRank bareissDet bareissRun_spec bareissRun_invariant
  bareissRun_eq bareissStep bareissInit iterNatList length_encodeAugMatrix encodeAugMatrix_getD
  natCodeToInt_encodeAugMatrix_getD computableInPolyTime_bareissRun
  computableInPolyTime_bareissRank_unary computableInPolyTime_bareissDetAbs intToNatCode
  natCodeToInt computableInPolyTime_intToNatCode extGcdG extGcdG_eq_gcd computableInPolyTime_extGcdG
  polyTime_list_append polyTime_list_cons polyTime_list_drop)
open scoped _root_.Matrix

private abbrev PT := @_root_.Computability.ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev RawB : List Bool → List Bool := id
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev reenc := @computableInPolyTime_reencode_along
private abbrev pite := @ComputableInPolyTime.ite
private abbrev rOption := @RationalEllipsoid.encOption
private abbrev rList := @RationalEllipsoid.encList
private abbrev rRat := RationalEllipsoid.encRat
private abbrev rFrame := RationalEllipsoid.frameBits
private abbrev eSys := LPFeasibility.encSystem
private abbrev eIneq := encLinearInequality
private abbrev eZ := encSignedInt
private abbrev Ineq := LinearInequality
private abbrev encLPIn := encPair encUnary eSys

/-! ### 1. Polynomial-time bridges and shared list helpers -/

section EncBridges
variable {α β γ αΓ : Type} {ea : α → List αΓ} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}

private lemma div_mod_stride {w i k : ℕ} (hk : k < w) :
    (i * w + k) / w = i ∧ (i * w + k) % w = k := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  exact ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk,
      Nat.zero_add],
    by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]⟩
private lemma flatMap_pair_eq_map_two_mul {ι : Type*} (f g : ℕ → ι) (n : ℕ) :
    (List.range n).flatMap (fun j ↦ [f j, g j]) =
      (List.range (2 * n)).map fun idx ↦ if idx % 2 = 0 then f (idx / 2) else g (idx / 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc]
      congr 1; simp [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
        show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
private lemma exists_total_raw {f : α → β} {eA : α ↪ List Bool} (hf : MultiTapePolyTime f eA eB) :
    ∃ F : List Bool → List Bool, PT RawB RawB F ∧ ∀ a : α, F (eA a) = eB (f a) := by
  let Q : List Bool → Prop := fun w ↦ ∃ a : α, eA a = w
  obtain ⟨F, hF, hFeq⟩ := (reenc hf (fun w : {w // Q w} ↦ Classical.choose w.property)
    (fun w ↦ (Classical.choose_spec w.property).symm) (fun _ ↦ rfl) :
    PT (RawB ∘ Subtype.val) RawB fun w ↦ eB (f (Classical.choose w.property)))
    |>.exists_total_bool_list_of_subtype
  refine ⟨F, hF, fun a ↦ ?_⟩; have hqa : Q (eA a) := ⟨a, rfl⟩
  rw [hFeq (eA a) hqa]; dsimp only; rw [eA.injective (Classical.choose_spec hqa)]
private lemma ptPairFM : PT RawB RawB (fun w : List Bool ↦ w.flatMap fun b ↦ [true, b]) := by
  have hfm : ∀ w : List Bool, (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := fun w ↦ by
    induction w with
    | nil => rfl
    | cons _ _ ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]; simpa [Function.comp_def] using ih
  exact ((plen (computableInPolyTime_id RawB)).build_flatMap_bool
    (polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst [])))).of_eq
    fun w ↦ by simpa [RawB] using hfm w
private lemma ptFrameBits : PT RawB RawB frameBits :=
  (polyTime_list_append ptPairFM (pconst [false])).of_eq fun _ ↦ rfl
private lemma ptRFrameBits : PT RawB RawB rFrame :=
  (polyTime_list_append ptPairFM (pconst [false, false])).of_eq fun w ↦
    (RationalEllipsoid.frameBits_eq_flatMap w).symm
private lemma len_frameBits (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  simp [frameBits]; omega
private lemma ptToRaw {f : α → β} (hf : PT ea eB f) : PT ea RawB (fun x ↦ eB (f x)) :=
  ofEnc hf fun _ ↦ rfl
private lemma ptPairMk {f : α → β} {g : α → γ}
    (hf : PT ea eB f) (hg : PT ea eC g) : PT ea (encPair eB eC) (fun x ↦ (f x, g x)) :=
  (hf.prodMk hg).comp (instHasCslibEncodingProd (ea := eB) (eb := eC) (encA := eB)
    (encB := eC)).to_cslib
private lemma ptPairFst (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (encPair e₁ e₂) e₁ Prod.fst :=
  (instHasCslibEncodingProd (ea := e₁) (eb := e₂) (encA := e₁) (encB := e₂)).of_cslib.comp pfst
private lemma ptPairSnd (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PT (encPair e₁ e₂) e₂ Prod.snd :=
  (instHasCslibEncodingProd (ea := e₁) (eb := e₂) (encA := e₁) (encB := e₂)).of_cslib.comp psnd
private lemma ptUnaryToU1 : PT encUnary U1 id := instHasCslibEncodingUnary.of_cslib
private lemma ptU1ToUnary : PT U1 encUnary id := instHasCslibEncodingUnary.to_cslib
private lemma rList_eq_flatMap (e : α ↪ List Bool) (xs : List α) :
    rList e xs = (xs.flatMap fun a ↦ true :: rFrame (e a)) ++ [false] := by
  induction xs with | nil => simp [RationalEllipsoid.encList_nil] | cons _ _ ih =>
    simp [RationalEllipsoid.encList_cons, ih, List.append_assoc]
private lemma ptRListBuildRange [Finite αΓ] {n : α → ℕ} {f : α × ℕ → β}
    (hn : PT ea U1 n) (hf : PT (PL ea U1) eB f) :
    PT ea (rList eB) (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i)) :=
  ofEnc (polyTime_list_append (hn.build_flatMap_bool
    (polyTime_list_cons (pconst true) ((ptToRaw hf).comp ptRFrameBits))) (pconst [false]))
    fun _ ↦ by rw [rList_eq_flatMap, List.flatMap_map]; rfl
private lemma ptROptionIte [Finite αΓ] {p : α → Bool} {f : α → β}
    (hp : PT ea encodeBool p) (hf : PT ea eB f) :
    PT ea (rOption eB) (fun x ↦ if p x then some (f x) else none) :=
  ofEnc (pite hp (polyTime_list_cons (pconst true) (ptToRaw hf)) (pconst [false])) fun x ↦ by
    cases p x <;> simp [RationalEllipsoid.encOption_none, RationalEllipsoid.encOption_some]
private lemma ptSignedRatOfNatDiv [Finite αΓ] {fPos : α → Bool} {fN fD : α → ℕ}
    (hPos : PT ea encodeBool fPos) (hN : PT ea encodeBinaryNat fN)
    (hD : PT ea encodeBinaryNat fD) :
    PT ea rRat (fun x ↦ if fD x = 0 then 0 else if fPos x then Rat.divInt (fN x : ℤ) (fD x : ℤ)
      else Rat.divInt (-(fN x : ℤ)) (fD x : ℤ)) := by
  have hg : PT ea encodeBinaryNat (fun x ↦ Nat.gcd (fN x) (fD x)) :=
    ((hN.prodMk hD).comp computableInPolyTime_extGcdG).of_eq fun x ↦ extGcdG_eq_gcd _ _
  have hnum := (hN.prodMk hg).comp computableInPolyTime_div_nat_binary
  have hden := (hD.prodMk hg).comp computableInPolyTime_div_nat_binary
  have hD0 := (hD.prodMk (pconst (eb := encodeBinaryNat) 0)).comp computableInPolyTime_eq_nat_binary
  have his0 :=
    (hnum.prodMk (pconst (eb := encodeBinaryNat) 0)).comp computableInPolyTime_eq_nat_binary
  have hsub1 :=
    (hnum.prodMk (pconst (eb := encodeBinaryNat) 1)).comp computableInPolyTime_sub_nat_binary
  have hnumRaw : PT ea RawB (fun x ↦ RationalEllipsoid.encIntBin
      (if fPos x then ((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℤ)
       else -((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℤ))) :=
    (pite (hPos.or his0) (polyTime_list_cons (pconst false) (ofEnc hnum fun _ ↦ rfl))
      (polyTime_list_cons (pconst true) (ofEnc hsub1 fun _ ↦ rfl))).of_eq fun x ↦ by
      dsimp only [Function.comp_apply, id_eq]; cases hp : fPos x
      · by_cases hz : fN x / Nat.gcd (fN x) (fD x) = 0
        · simp only [hz, Bool.false_or, decide_true, ↓reduceIte, Nat.cast_zero, neg_zero,
            encodeBinaryNat_def]; exact (RationalEllipsoid.encIntBin_ofNat 0).symm
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
          have hneg : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := by rw [Int.negSucc_eq]; omega
          simp only [hk, Bool.false_or, Nat.succ_eq_add_one, Nat.add_one_ne_zero, decide_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hneg, encodeBinaryNat_def]
          exact (RationalEllipsoid.encIntBin_negSucc k).symm
      · simp only [Bool.true_or, ↓reduceIte, encodeBinaryNat_def]
        exact (RationalEllipsoid.encIntBin_ofNat _).symm
  have hpair : PT ea RawB (fun x ↦ rFrame (RationalEllipsoid.encIntBin
      (if fPos x then ((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℤ)
       else -((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℤ))) ++
      RationalEllipsoid.encNat (fD x / Nat.gcd (fN x) (fD x))) :=
    papp (hnumRaw.comp ptRFrameBits) (ofEnc hden fun _ ↦ (encodeBinaryNat_def _).symm)
  refine ofEnc (pite hD0 (pconst (rRat 0)) hpair) fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; by_cases h0 : fD x = 0; · simp [h0]
  · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hDpos : 0 < fD x := Nat.pos_of_ne_zero h0
    have hgpos : 0 < Nat.gcd (fN x) (fD x) := Nat.gcd_pos_of_pos_right _ hDpos
    have hcop : ((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℤ).natAbs.Coprime
        (fD x / Nat.gcd (fN x) (fD x)) := by
      rw [Int.natAbs_natCast]; exact Nat.coprime_div_gcd_div_gcd hgpos
    let q : ℚ := ⟨(fN x / Nat.gcd (fN x) (fD x) : ℕ), fD x / Nat.gcd (fN x) (fD x),
      (Nat.div_pos (Nat.gcd_le_right _ hDpos) hgpos).ne', hcop⟩
    have hq : Rat.divInt (fN x : ℤ) (fD x : ℤ) = q := by
      rw [Rat.divInt_eq_div, ← Rat.num_div_den q]
      have h1 : ((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℚ) * (Nat.gcd (fN x) (fD x) : ℚ) =
          (fN x : ℚ) := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (fN x) (fD x))
      have h2 : ((fD x / Nat.gcd (fN x) (fD x) : ℕ) : ℚ) * (Nat.gcd (fN x) (fD x) : ℚ) =
          (fD x : ℚ) := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (fN x) (fD x))
      change (fN x : ℚ) / (fD x : ℚ) =
        ((fN x / Nat.gcd (fN x) (fD x) : ℕ) : ℚ) / ((fD x / Nat.gcd (fN x) (fD x) : ℕ) : ℚ)
      rw [← h1, ← h2, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hgpos.ne')]
    cases hp : fPos x
    · have hneg : Rat.divInt (-(fN x : ℤ)) (fD x : ℤ) = -Rat.divInt (fN x : ℤ) (fD x : ℤ) := by
        simp [Rat.divInt_eq_div, neg_div]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), hneg, RationalEllipsoid.encRat_apply,
        RationalEllipsoid.encPair_apply, Rat.neg_num, Rat.neg_den, hq]
    · rw [ite_eq_left rfl, ite_eq_left rfl, RationalEllipsoid.encRat_apply,
        RationalEllipsoid.encPair_apply, hq]
private theorem csList_bridge (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α ↦ encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs ↦ by simp [encodeFramedBoolLists_def, List.flatMap_map]
private theorem csList_length (enc : α ↪ List Bool) : PT (encList enc) U1 List.length :=
  (csList_bridge enc).of_cslib.comp (reenc computableInPolyTime_framedBoolLists_length
    (List.map enc) (fun _ ↦ rfl) (fun _ ↦ by simp))
private theorem csList_getD (enc : α ↪ List Bool) (d : α) :
    PT (PL (encList enc) U1) enc (fun p : List α × ℕ ↦ p.1.getD p.2 d) := by
  have hraw : PT (PL (encList enc) U1) RawB (fun p : List α × ℕ ↦ (p.1.map enc).getD p.2 []) :=
    ((pfst.comp (csList_bridge enc).of_cslib).prodMk psnd).comp
      (reenc computableInPolyTime_framedBoolLists_getD (fun p : List α × ℕ ↦ (p.1.map enc, p.2))
        (fun ⟨_, _⟩ ↦ by simp [encodeProdList_apply]) (fun _ ↦ rfl))
  exact ofEnc (pite (plt psnd (pfst.comp (csList_length enc))) hraw (pconst (enc d))) fun p ↦ by
    dsimp only [Function.comp_apply, id_eq]; by_cases h : p.2 < p.1.length <;> simp [h]
private theorem csList_build (enc : β ↪ List Bool) {bound : α → ℕ} {f : α × ℕ → β}
    (hb : PT ea U1 bound) (hf : PT (PL ea U1) enc f) :
    PT ea (encList enc) (fun x ↦ (List.range (bound x)).map fun i ↦ f (x, i)) :=
  (ofEnc (eb := RawB) (ec := fun xs : List β ↦ encodeFramedBoolLists (xs.map enc))
    (computableInPolyTime_framedBoolLists_build hb (ofEnc hf fun _ ↦ rfl))
    fun x ↦ by simp [List.map_map, Function.comp_def]).comp (csList_bridge enc).to_cslib
private theorem csList_append_eq (enc : α ↪ List Bool) (xs ys : List α) :
    encList enc (xs ++ ys) = encList enc xs ++ encList enc ys := by
  induction xs with | nil => simp | cons _ _ ih =>
    simp [PaperLib.Computability.encList_cons, ih, List.append_assoc]
private theorem csList_append (enc : β ↪ List Bool) {f g : α → List β}
    (hf : PT ea (encList enc) f) (hg : PT ea (encList enc) g) :
    PT ea (encList enc) (fun x ↦ f x ++ g x) :=
  ofEnc (papp (ptToRaw hf) (ptToRaw hg)) fun x ↦ csList_append_eq enc (f x) (g x)
private lemma len_eSys_app1 (l : List Ineq) (c : Ineq) :
    (eSys (l ++ [c])).length = (eSys l).length + (frameBits (eIneq c)).length := by
  change (encList eIneq (l ++ [c])).length = _
  rw [csList_append_eq, List.length_append]; simp [PaperLib.Computability.encList_cons]
private lemma len_eSys_take_le (l : List Ineq) (j : ℕ) :
    (eSys (l.take j)).length ≤ (eSys l).length := by
  calc (eSys (l.take j)).length
      ≤ (eSys (l.take j)).length + (eSys (l.drop j)).length := Nat.le_add_right _ _
    _ = (eSys (l.take j ++ l.drop j)).length := by
        change _ = (encList eIneq _).length; rw [csList_append_eq, List.length_append]
    _ = (eSys l).length := by rw [List.take_append_drop]
private theorem pIneqCoeffs : PT eIneq (encList eZ) LinearInequality.coeffs :=
  reenc (ptPairFst (encList eZ) eZ) (fun c : Ineq ↦ (c.coeffs, c.bound)) (fun _ ↦ rfl) (fun _ ↦ rfl)
private theorem pIneqBound : PT eIneq eZ LinearInequality.bound :=
  reenc (ptPairSnd (encList eZ) eZ) (fun c : Ineq ↦ (c.coeffs, c.bound)) (fun _ ↦ rfl) (fun _ ↦ rfl)
private theorem pIneqMk {cs : α → List ℤ} {b : α → ℤ}
    (hcs : PT ea (encList eZ) cs) (hb : PT ea eZ b) :
    PT ea eIneq (fun x ↦ LinearInequality.mk (cs x) (b x)) := ofEnc (ptPairMk hcs hb) fun _ ↦ rfl
private theorem pNegZ : PT eZ eZ (-·) :=
  ofEnc (reenc computableInPolyTime_neg_int id (fun _ ↦ rfl) (fun _ ↦ rfl)) fun _ ↦ rfl
private theorem pAddZ : PT (PL eZ eZ) eZ (fun p : ℤ × ℤ ↦ p.1 + p.2) :=
  ofEnc (reenc computableInPolyTime_add_int id (fun _ ↦ rfl) (fun _ ↦ rfl)) fun _ ↦ rfl
private theorem pZToCode : PT eZ encodeBinaryNat intToNatCode :=
  reenc computableInPolyTime_intToNatCode id (fun _ ↦ rfl) (fun _ ↦ rfl)
private theorem pNegIneq : PT eIneq eIneq negIneq := by
  have hcs : PT eIneq (encList eZ) (fun c ↦ c.coeffs.map (-·)) :=
    (csList_build eZ (pIneqCoeffs.comp (csList_length eZ))
      ((((pfst.comp pIneqCoeffs).prodMk psnd).comp (csList_getD eZ 0)).comp pNegZ)).of_eq
      fun c ↦ List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < c.coeffs.length)]
  exact (pIneqMk hcs (pIneqBound.comp pNegZ)).of_eq fun _ ↦ rfl
private lemma len_eZ_neg (z : ℤ) : (eZ (-z)).length = (eZ z).length := by
  by_cases hz : z = 0; · subst hz; simp
  · simp [eZ, encSignedInt, encodeSignedBinaryInt_def, hz, neg_ne_zero.mpr hz]
private lemma len_eIneq_neg (c : Ineq) : (eIneq (negIneq c)).length = (eIneq c).length := by
  have hlist : ∀ l : List ℤ, (encList eZ (l.map (-·))).length = (encList eZ l).length := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih =>
      simp only [List.map_cons, PaperLib.Computability.encList_cons, List.length_append,
        len_frameBits, len_eZ_neg, ih]
  simp only [eIneq, encLinearInequality_apply, PaperLib.Computability.encPair_apply, negIneq_coeffs,
    negIneq_bound, List.length_append, len_frameBits, hlist, len_eZ_neg]
private lemma ptLPFst : PT encLPIn U1 (fun p : ℕ × List Ineq ↦ p.1) :=
  (ptPairFst encUnary eSys).comp ptUnaryToU1
private lemma ptLPSnd : PT encLPIn eSys (fun p : ℕ × List Ineq ↦ p.2) := ptPairSnd encUnary eSys
private lemma ptLPLen : PT encLPIn U1 (fun p : ℕ × List Ineq ↦ p.2.length) :=
  ptLPSnd.comp (csList_length eIneq)
end EncBridges

/-! ### 2. Polynomial-time decision certificate for `lpFeasible` and `LPFeasibility ∈ P` -/

private theorem lpFeasible_eq_decideLP_trunc (n : ℕ) (C : List Ineq) :
    lpFeasible n C = decideLP (C.map fun c ↦ ⟨(List.range n).map fun j ↦ c.coeffs.getD j 0,
      c.bound⟩) := by
  let C' : List Ineq := C.map fun c ↦ ⟨(List.range n).map fun j ↦ c.coeffs.getD j 0, c.bound⟩
  have hrow : ∀ c ∈ C', c.coeffs.length ≤ n := fun _ hc ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  have hlen : C'.length = C.length := by simp [C']
  have hmat : ∀ (x : Fin n → ℚ) (i : Fin C.length),
      ((LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℚ) *ᵥ x) (Fin.cast hlen.symm i) =
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x) i := fun x i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
      C', List.getElem_map, Fin.val_cast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  have hrhs : ∀ i : Fin C.length,
      LPFeasibility.rhs C' (Fin.cast hlen.symm i) = LPFeasibility.rhs C i := fun _ ↦ by
    simp [C', LPFeasibility.rhs]
  refine Bool.eq_iff_iff.mpr ?_
  rw [lpFeasible_eq_true_iff_rat, decideLP_eq_true_iff, LPFeasibility.mem_iff_exists_mulVec_le hrow]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ by
      have h1 := hmat x (Fin.cast hlen i); have h2 := hrhs (Fin.cast hlen i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h1 h2
      dsimp only; rw [h1, h2]; exact hx (Fin.cast hlen i)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ by
      have hi := hx (Fin.cast hlen.symm i); dsimp only at hi; rwa [hmat x i, hrhs i] at hi⟩⟩

/-- **Khachiyan's ellipsoid feasibility decider `lpFeasible` is computable in polynomial time**. -/
theorem computableInPolyTime_lpFeasible :
    MultiTapePolyTime (fun p : ℕ × List LinearInequality ↦ lpFeasible p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) encBool := by
  have hrow : PT (PL encLPIn U1) eIneq
      (fun q ↦ let c := q.1.2.getD q.2 default
        ⟨(List.range q.1.1).map fun j ↦ c.coeffs.getD j 0, c.bound⟩) := by
    have hc := ((pfst.comp ptLPSnd).prodMk psnd).comp (csList_getD eIneq default)
    have hcs := csList_build eZ (pfst.comp ptLPFst)
      (((pfst.comp (hc.comp pIneqCoeffs)).prodMk psnd).comp (csList_getD eZ 0))
    exact pIneqMk hcs (hc.comp pIneqBound)
  have htrunc : PT encLPIn eSys
      (fun p ↦ p.2.map fun c ↦ ⟨(List.range p.1).map fun j ↦ c.coeffs.getD j 0, c.bound⟩) :=
    (csList_build eIneq ptLPLen hrow).of_eq fun p ↦ by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [List.getElem?_eq_getElem (by simpa using hi : i < p.2.length)]
  exact (htrunc.comp computableInPolyTime_decideLP).of_eq fun p ↦
    (lpFeasible_eq_decideLP_trunc p.1 p.2).symm

theorem computableInPolyTime_lpFeasible' {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {C : α → List LinearInequality}
    (hn : MultiTapePolyTime n encIn encUnary)
    (hC : MultiTapePolyTime C encIn LPFeasibility.encSystem) :
    MultiTapePolyTime (fun a ↦ lpFeasible (n a) (C a)) encIn encBool :=
  (ptPairMk hn hC).comp computableInPolyTime_lpFeasible

/-- **Rational linear programming feasibility is in `P`** (Khachiyan 1979). -/
theorem lpFeasibility_mem_P : InP LPFeasibility.encSystem LPFeasibility :=
  PaperLib.Computability.PCSP.lpFeasibility_mem_P

/-! ### 3. Uniqueness of the tightened equality system in `lpSolveFeasible` -/

private def evalIneqQ (n : ℕ) (c : Ineq) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℚ) * x j
private lemma evalIneqQ_negIneq (n : ℕ) (c : Ineq) (x : Fin n → ℚ) :
    evalIneqQ n (negIneq c) x = -evalIneqQ n c x := by
  simp only [evalIneqQ, negIneq, List.getD_eq_getElem?_getD, List.getElem?_map,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; cases c.coeffs[j.val]? <;> simp
private lemma satSysQ_iff_matrix (n : ℕ) (C : List Ineq) (x : Fin n → ℚ) :
    (∀ c ∈ C, evalIneqQ n c x ≤ (c.bound : ℚ)) ↔
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i ↦ (LPFeasibility.rhs C i : ℚ) :=
  ⟨fun h i ↦ by simpa [evalIneqQ, Matrix.mulVec, dotProduct, LPFeasibility.matrix,
      LPFeasibility.rhs] using h C[i.val] (List.getElem_mem i.isLt),
   fun h c hc ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc; simpa [evalIneqQ, Matrix.mulVec,
      dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using h ⟨i, hi⟩⟩
private def tStep (n : ℕ) (st : List Ineq × List Ineq) (c : Ineq) : List Ineq × List Ineq :=
  if lpFeasible n (negIneq c :: st.1) then (negIneq c :: st.1, c :: st.2) else st
private lemma tStep_mono (n : ℕ) (l : List Ineq) (s : List Ineq × List Ineq) (c : Ineq)
    (hc : c ∈ s.2) : c ∈ (l.foldl (tStep n) s).2 := by
  induction l generalizing s with | nil => exact hc | cons d _ ih =>
    rw [List.foldl_cons]; dsimp only [tStep]; split_ifs
    · exact ih _ (List.mem_cons_of_mem d hc)
    · exact ih _ hc
private lemma tightenLoop_inv_local (n : ℕ) (boxC pref : List Ineq) (init : List Ineq × List Ineq)
    (hf : ∃ x : Fin n → ℚ, ∀ c ∈ init.1, evalIneqQ n c x ≤ (c.bound : ℚ))
    (hbox_init : ∀ c ∈ boxC, c ∈ init.1)
    (hsub : ∀ c ∈ init.1, c ∈ boxC ∨ ∃ c' ∈ init.2, c = negIneq c')
    (heq : ∀ c ∈ init.2, c ∈ boxC ∧ negIneq c ∈ init.1) (hpref : ∀ c ∈ pref, c ∈ boxC) :
    let res := pref.foldl (tStep n) init
    (∃ x : Fin n → ℚ, ∀ c ∈ res.1, evalIneqQ n c x ≤ (c.bound : ℚ)) ∧
    (∀ c ∈ init.1, c ∈ res.1) ∧ (∀ c ∈ res.1, c ∈ boxC ∨ ∃ c' ∈ res.2, c = negIneq c') ∧
    (∀ c ∈ res.2, c ∈ boxC ∧ negIneq c ∈ res.1) ∧
    (∀ c ∈ pref, c ∉ res.2 → ∀ x : Fin n → ℚ,
      (∀ d ∈ res.1, evalIneqQ n d x ≤ (d.bound : ℚ)) → evalIneqQ n c x < (c.bound : ℚ)) := by
  induction pref generalizing init with
  | nil => exact ⟨hf, fun _ h ↦ h, hsub, heq, fun _ h ↦ by cases h⟩
  | cons c cs ih =>
      rw [List.foldl_cons]; have hc_box := hpref c List.mem_cons_self
      have hcs_box : ∀ d ∈ cs, d ∈ boxC := fun d hd ↦ hpref d (List.mem_cons_of_mem c hd)
      let trial := negIneq c :: init.1
      by_cases htr : lpFeasible n trial = true
      · rw [show tStep n init c = (trial, c :: init.2) by simp [tStep, trial, htr]]
        have hf' : ∃ x : Fin n → ℚ, ∀ d ∈ trial, evalIneqQ n d x ≤ (d.bound : ℚ) := by
          obtain ⟨x, hx⟩ := (lpFeasible_eq_true_iff_rat n trial).mp htr
          exact ⟨x, (satSysQ_iff_matrix n trial x).mpr hx⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (trial, c :: init.2) hf'
          (fun d hd ↦ List.mem_cons_of_mem _ (hbox_init d hd))
          (fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ Or.inr ⟨c, List.mem_cons_self, h⟩)
            fun hd' ↦ (hsub d hd').imp id fun ⟨c', hc', he⟩ ↦ ⟨c', List.mem_cons_of_mem c hc', he⟩)
          (fun d hd ↦ (List.mem_cons.mp hd).elim
            (fun h ↦ by subst h; exact ⟨hc_box, List.mem_cons_self⟩)
            fun hd' ↦ ⟨(heq d hd').1, List.mem_cons_of_mem _ (heq d hd').2⟩) hcs_box
        refine ⟨h1, fun d hd ↦ h2 d (List.mem_cons_of_mem _ hd), h3, h4, fun d hd hnot x hx ↦ ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact (hnot (tStep_mono n cs (trial, d :: init.2) d List.mem_cons_self)).elim
        · exact h5 d hd' hnot x hx
      · rw [show tStep n init c = init by simp [tStep, trial, htr]]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih init hf hbox_init hsub heq hcs_box
        refine ⟨h1, h2, h3, h4, fun d hd hnot x hx ↦ ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · refine lt_of_le_of_ne (hx d (h2 d (hbox_init d hc_box))) fun heq_c ↦
            htr ((lpFeasible_eq_true_iff_rat n trial).mpr
              ⟨x, (satSysQ_iff_matrix n trial x).mp fun e he ↦ ?_⟩)
          rcases List.mem_cons.mp he with rfl | he'
          · rw [evalIneqQ_negIneq, negIneq_bound, Int.cast_neg]; linarith
          · exact hx e (h2 e he')
        · exact h5 d hd' hnot x hx
private theorem tightenLoop_eqs_unique {n : ℕ} {C : List Ineq} (hfeas : lpFeasible n C = true) :
    let K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
    let eqs := (tightenLoop n (C ++ boxConstraints n K0)).2
    ∃! x : Fin n → ℚ,
      (LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ x =
        fun i ↦ (LPFeasibility.rhs eqs i : ℚ) := by
  set K0 := 2 ^ solExp n C.length (maxCoeffBits n C); set boxC := C ++ boxConstraints n K0
  have heval_unit : ∀ (j : Fin n) (v b : ℤ) (x : Fin n → ℚ),
      evalIneqQ n ⟨unitRow n j.val v, b⟩ x = (v : ℚ) * x j := fun j v b x ↦ by
    simp only [evalIneqQ]; rw [Finset.sum_eq_single j]
    · rw [unitRow_getD_of_lt n j.val v j.isLt]; simp
    · intro k _ hkj; rw [unitRow_getD_of_lt n j.val v k.isLt, ite_eq_right (Fin.val_ne_of_ne hkj)]
      simp
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hbox_feas : ∃ x : Fin n → ℚ, ∀ c ∈ boxC, evalIneqQ n c x ≤ (c.bound : ℚ) := by
    obtain ⟨x, hx, hbd⟩ := exists_bounded_rat_solution n C ((lpFeasible_eq_true_iff n C).mp hfeas)
    refine ⟨x, fun c hc ↦ ?_⟩; rcases List.mem_append.mp hc with hcC | hcB
    · exact (satSysQ_iff_matrix n C x).mpr hx c hcC
    · simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hcB
      obtain ⟨j, hj, rfl | rfl⟩ := hcB
      · rw [heval_unit ⟨j, hj⟩ 1]; simpa [K0] using (abs_le.mp (hbd ⟨j, hj⟩)).2
      · rw [heval_unit ⟨j, hj⟩ (-1)]; have := (abs_le.mp (hbd ⟨j, hj⟩)).1
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_natCast]
        dsimp [K0] at *; linarith
  obtain ⟨⟨zStar, hzStar⟩, hbox_cur, hcur_in, heqs_spec, hstrict⟩ :=
    tightenLoop_inv_local n boxC boxC (boxC, []) hbox_feas (fun _ h ↦ h) (fun _ h ↦ Or.inl h)
      (fun _ h ↦ by cases h) (fun _ h ↦ h)
  change ∃! x : Fin n → ℚ,
    (LPFeasibility.matrix (boxC.foldl (tStep n) (boxC, [])).2 n).map (Int.cast : ℤ → ℚ) *ᵥ x = _
  set res := boxC.foldl (tStep n) (boxC, [])
  have heq_iff : ∀ x : Fin n → ℚ,
      ((LPFeasibility.matrix res.2 n).map (Int.cast : ℤ → ℚ) *ᵥ x =
        fun i ↦ (LPFeasibility.rhs res.2 i : ℚ)) ↔
      ∀ c ∈ res.2, evalIneqQ n c x = (c.bound : ℚ) := fun x ↦
    ⟨fun h c hc ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc; simpa [evalIneqQ, Matrix.mulVec,
        dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using congr_fun h ⟨i, hi⟩,
     fun h ↦ funext fun i ↦ by simpa [evalIneqQ, Matrix.mulVec, dotProduct, LPFeasibility.matrix,
        LPFeasibility.rhs] using h res.2[i.val] (List.getElem_mem i.isLt)⟩
  have hzStar_eq : ∀ c ∈ res.2, evalIneqQ n c zStar = (c.bound : ℚ) := fun c hc ↦ by
    have h1 := hzStar c (hbox_cur c (heqs_spec c hc).1)
    have h2 := hzStar (negIneq c) (heqs_spec c hc).2
    rw [evalIneqQ_negIneq, negIneq_bound, Int.cast_neg] at h2; linarith
  refine ⟨zStar, (heq_iff zStar).mpr hzStar_eq, fun x hx ↦ ?_⟩
  have hx_eq := (heq_iff x).mp hx; by_contra hne
  let w : Fin n → ℚ := x - zStar; obtain ⟨j0, hj0⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  let v : Fin n → ℚ := if 0 < w j0 then w else -w
  have hv_pos : 0 < v j0 := by
    dsimp only [v]; split_ifs with hp
    · exact hp
    · have : w j0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hj0; simp only [Pi.neg_apply]; linarith
  have heval_lin : ∀ c (t : ℚ) u₁ u₂, evalIneqQ n c (u₁ + t • u₂) =
      evalIneqQ n c u₁ + t * evalIneqQ n c u₂ := fun _ _ _ _ ↦ by
    simp only [evalIneqQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hv_eqs : ∀ c ∈ res.2, evalIneqQ n c v = 0 := fun c hc ↦ by
    have hw0 : evalIneqQ n c w = 0 := by
      have hw : w = x + (-1 : ℚ) • zStar := by ext j; simp [w]; ring
      rw [hw, heval_lin, hx_eq c hc, hzStar_eq c hc]; ring
    dsimp only [v]; split_ifs
    · exact hw0
    · have hnw : -w = 0 + (-1 : ℚ) • w := by ext j; simp
      rw [hnw, heval_lin, show evalIneqQ n c 0 = 0 by simp [evalIneqQ], hw0]; ring
  let c0 : Ineq := ⟨unitRow n j0.val 1, (K0 : ℤ)⟩
  have hc0_box : c0 ∈ boxC := List.mem_append_right C (by
    simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]; exact ⟨j0.val, j0.isLt, Or.inl rfl⟩)
  have hc0_val : evalIneqQ n c0 v = v j0 := by rw [heval_unit j0 1]; simp
  let S : Finset Ineq := boxC.toFinset.filter fun c ↦ c ∉ res.2 ∧ 0 < evalIneqQ n c v
  have hSne : S.Nonempty := ⟨c0, by
    simp only [S, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hc0_box, fun hm ↦ by have := hv_eqs c0 hm; linarith, by linarith⟩⟩
  obtain ⟨cStar, hcStarS, hcStarMin⟩ := Finset.exists_min_image S
    (fun c ↦ ((c.bound : ℚ) - evalIneqQ n c zStar) / evalIneqQ n c v) hSne
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hcStarS
  obtain ⟨hcStar_box, hcStar_not, hcStar_pos⟩ := hcStarS
  set t : ℚ := ((cStar.bound : ℚ) - evalIneqQ n cStar zStar) / evalIneqQ n cStar v
  have ht_pos : 0 < t :=
    div_pos (sub_pos.mpr (hstrict cStar hcStar_box hcStar_not zStar hzStar)) hcStar_pos
  have hz'_sat : ∀ d ∈ res.1, evalIneqQ n d (zStar + t • v) ≤ (d.bound : ℚ) := fun d hd ↦ by
    rcases hcur_in d hd with hd_box | ⟨c', hc', rfl⟩
    · rw [heval_lin]; by_cases hdeq : d ∈ res.2
      · rw [hv_eqs d hdeq, mul_zero, add_zero]; exact hzStar d hd
      · by_cases hdv : 0 < evalIneqQ n d v
        · linarith [(le_div_iff₀ hdv).mp (hcStarMin d (by
            simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hd_box, hdeq, hdv⟩))]
        · linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hdv), hzStar d hd]
    · rw [evalIneqQ_negIneq, heval_lin, hv_eqs c' hc', mul_zero, add_zero]
      have h1 := hzStar _ (heqs_spec c' hc').2; rw [evalIneqQ_negIneq] at h1; exact h1
  exact (ne_of_lt (hstrict cStar hcStar_box hcStar_not (zStar + t • v) hz'_sat))
    (by rw [heval_lin, div_mul_cancel₀ _ hcStar_pos.ne']; ring)

/-! ### 4. Exact Cramer-via-Bareiss rational solver for unique-solution integer systems -/

private lemma list_eq_encodeAugMatrix_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (L : List ℕ)
    (hlen : L.length = m * (n + 1))
    (hget : ∀ (i : Fin m) (k : Fin (n + 1)),
      L[i.val * (n + 1) + k.val]'(by
        have := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at this; omega) =
        if hk : k.val < n then intToNatCode (M i ⟨k.val, hk⟩) else intToNatCode 0) :
    L = encodeAugMatrix M 0 := by
  refine List.ext_getElem (by rw [length_encodeAugMatrix, hlen]) fun idx h1 h2 ↦ ?_
  have hlt : idx < m * (n + 1) := hlen ▸ h1
  have hdiv : idx / (n + 1) < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : idx % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  have hidx : idx / (n + 1) * (n + 1) + idx % (n + 1) = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (n + 1)
  have g := encodeAugMatrix_getD M 0 ⟨idx / (n + 1), hdiv⟩ ⟨idx % (n + 1), hmod⟩
  rw [hidx, List.getD_eq_getElem _ _ h2] at g
  have hL := hget ⟨idx / (n + 1), hdiv⟩ ⟨idx % (n + 1), hmod⟩; simp only [hidx] at hL; rw [hL, g]
  by_cases hkn : idx % (n + 1) < n
  · simp only [hkn, ↓reduceDIte]
    rw [show PaperLib.Matrix.augMatrix M 0 ⟨idx / (n + 1), hdiv⟩ ⟨idx % (n + 1), hmod⟩ =
      M ⟨idx / (n + 1), hdiv⟩ ⟨idx % (n + 1), hkn⟩ by
        rw [show (⟨idx % (n + 1), hmod⟩ : Fin (n + 1)) = (⟨idx % (n + 1), hkn⟩ : Fin n).castSucc
          from Fin.ext rfl, PaperLib.Matrix.augMatrix_castSucc]]
  · simp only [hkn, ↓reduceDIte]
    rw [show PaperLib.Matrix.augMatrix M 0 ⟨idx / (n + 1), hdiv⟩ ⟨idx % (n + 1), hmod⟩ = 0 by
      rw [show (⟨idx % (n + 1), hmod⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp only [Fin.val_last]; omega), PaperLib.Matrix.augMatrix_last]; rfl]
private def encEqsAugZero (n : ℕ) (L : List Ineq) : List ℕ :=
  (List.range (L.length * (n + 1))).map fun idx ↦
    if idx % (n + 1) < n then
      intToNatCode ((L.getD (idx / (n + 1)) default).coeffs.getD (idx % (n + 1)) 0)
    else intToNatCode 0
private lemma encEqsAugZero_eq (n : ℕ) (L : List Ineq) :
    encEqsAugZero n L = encodeAugMatrix (LPFeasibility.matrix L n) 0 :=
  list_eq_encodeAugMatrix_zero _ _ (by simp [encEqsAugZero]) fun i k ↦ by
    obtain ⟨hd, hm⟩ := div_mod_stride k.isLt
    simp only [encEqsAugZero, List.getElem_map, List.getElem_range]
    rw [hd, hm, List.getD_eq_getElem L default i.isLt]; split_ifs <;> rfl
private def rowsRank (n : ℕ) (L : List Ineq) : ℕ :=
  min (bareissRank (bareissRun L.length n (encEqsAugZero n L))) L.length
private lemma bareissRank_eq_sub_finrank_ker {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    let s := bareissRun m n (encodeAugMatrix M 0); let r := bareissRank s
    r ≤ m ∧ r ≤ n ∧
      r = n - Module.finrank ℚ (LinearMap.ker (M.map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  set s := bareissRun m n (encodeAugMatrix M 0); set r := bareissRank s
  set MQ : Matrix (Fin m) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  set d := Module.finrank ℚ (LinearMap.ker MQ.mulVecLin)
  obtain ⟨σ, τ, hr_m, hr_n, hdet, hdet_ne, _, _, _, _⟩ := bareissRun_spec M 0
  have hker_perm : ∀ (σ' : Equiv.Perm (Fin m)) (τ' : Equiv.Perm (Fin n)),
      Module.finrank ℚ (LinearMap.ker (MQ.submatrix σ' τ').mulVecLin) = d := fun σ' τ' ↦
    LinearEquiv.finrank_eq
      { toFun := fun ⟨x, hx⟩ ↦ ⟨fun j ↦ x (τ'.symm j), by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢; ext i
          have hi := congr_fun hx (σ'.symm i)
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply,
            Equiv.apply_symm_apply] at hi ⊢
          rw [← Equiv.sum_comp τ' (fun j ↦ MQ i j * x (τ'.symm j))]; simpa using hi⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨fun j ↦ y (τ' j), by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy ⊢; ext i
          have hi := congr_fun hy (σ' i)
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
          rw [Equiv.sum_comp τ' (fun j ↦ MQ (σ' i) j * y j)]; exact hi⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp }
  have hle : r + d ≤ n := by
    let M'Q := MQ.submatrix σ τ
    let topQ : Matrix (Fin r) (Fin n) ℚ := M'Q.submatrix (Fin.castLE hr_m) id
    let BQ : Matrix (Fin r) (Fin r) ℚ := topQ.submatrix id (Fin.castLE hr_n)
    have hBQ_det : BQ.det ≠ 0 := by
      have hcast : BQ = (Int.castRingHom ℚ).mapMatrix
          ((M.submatrix σ τ).submatrix (Fin.castLE hr_m) (Fin.castLE hr_n)) := by ext i j; rfl
      rw [hcast, ← RingHom.map_det (Int.castRingHom ℚ)]
      exact Int.cast_ne_zero.mpr (hdet.symm.trans_ne hdet_ne)
    let _ : Invertible BQ := Matrix.invertibleOfIsUnitDet BQ (isUnit_iff_ne_zero.mpr hBQ_det)
    have hsurj : Function.Surjective topQ.mulVecLin := fun y ↦ by
      let u : Fin r → ℚ := ⅟BQ *ᵥ y
      refine ⟨fun j ↦ if h : j.val < r then u ⟨j.val, h⟩ else 0, ?_⟩
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin n, topQ i j * (if h : j.val < r then u ⟨j.val, h⟩ else 0) =
          if h : j.val < r then topQ i j * u ⟨j.val, h⟩ else 0 := fun j ↦ by split_ifs <;> simp
      have hsplit : (∑ j : Fin n, topQ i j * if h : j.val < r then u ⟨j.val, h⟩ else 0) =
          ∑ k : Fin r, BQ i k * u k := by
        simp_rw [hterm, Finset.sum_dite]; rw [Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (by simpa using h)))
          (fun k _ ↦ ⟨⟨Fin.castLE hr_n k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩,
            by simp, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsplit]; have hinv : BQ *ᵥ (⅟BQ *ᵥ y) = y := by rw [Matrix.mulVec_mulVec]; simp
      simpa [Matrix.mulVec, dotProduct, u] using congr_fun hinv i
    have hrn := LinearMap.finrank_range_add_finrank_ker topQ.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    have hsub : LinearMap.ker M'Q.mulVecLin ≤ LinearMap.ker topQ.mulVecLin := fun x hx ↦ by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      ext i; exact congr_fun hx (Fin.castLE hr_m i)
    have hdk : d ≤ Module.finrank ℚ (LinearMap.ker topQ.mulVecLin) := by
      rw [← hker_perm σ τ]; exact Submodule.finrank_mono hsub
    omega
  have hge : n ≤ r + d := by
    by_cases hrn_eq : r = n; · omega
    · by_cases hrm_eq : r = m
      · have htop : Module.finrank ℚ (LinearMap.range MQ.mulVecLin) ≤ m :=
          (Submodule.finrank_le _).trans (by simp)
        have hrn' := LinearMap.finrank_range_add_finrank_ker MQ.mulVecLin
        rw [Module.finrank_fin_fun] at hrn'; omega
      · have hlt_min : r < min m n :=
          lt_min (lt_of_le_of_ne hr_m hrm_eq) (lt_of_le_of_ne hr_n hrn_eq)
        let H : ℕ := 1 + ∑ i : Fin m, ∑ j : Fin n, (M i j).natAbs
        have hX : ∀ (i : Fin m) (j : Fin (n + 1)),
            (natCodeToInt ((encodeAugMatrix M 0).getD (i.val * (n + 1) + j.val) 0)).natAbs ≤ H := by
          intro i j; rw [natCodeToInt_encodeAugMatrix_getD]; by_cases hjn : j.val < n
          · rw [show j = (⟨j.val, hjn⟩ : Fin n).castSucc from Fin.ext rfl,
              PaperLib.Matrix.augMatrix_castSucc]
            have h1 := Finset.single_le_sum (f := fun k : Fin n ↦ (M i k).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨j.val, hjn⟩)
            have h2 := Finset.single_le_sum (f := fun a : Fin m ↦ ∑ k : Fin n, (M a k).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
          · rw [show j = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega),
              PaperLib.Matrix.augMatrix_last]; simp [H]
        obtain ⟨_, _, σ', τ₀', τ', _, hτ_cast, hτ_last, hdet', hdet'_ne, _, hbm, _, _, _, hzero⟩ :=
          bareissRun_invariant m n (encodeAugMatrix M 0) H (by omega) hX (min m n) le_rfl
        have hs_eq : iterNatList (fun q ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2)
            (fun x ↦ bareissInit x.1.1 x.1.2 x.2) ((m, n), encodeAugMatrix M 0) (min m n) = s :=
          (bareissRun_eq m n (encodeAugMatrix M 0)).symm
        let M'' := M.submatrix σ' τ₀'
        have haug : (Matrix.of fun i j ↦ natCodeToInt
            ((encodeAugMatrix M 0).getD (i.val * (n + 1) + j.val) 0)).submatrix σ' τ' =
            PaperLib.Matrix.augMatrix M'' 0 := by
          ext i j; simp only [Matrix.submatrix_apply, Matrix.of_apply,
            natCodeToInt_encodeAugMatrix_getD, M'']
          by_cases hjn : j.val < n
          · rw [show j = (⟨j.val, hjn⟩ : Fin n).castSucc from Fin.ext rfl, hτ_cast,
              PaperLib.Matrix.augMatrix_castSucc, PaperLib.Matrix.augMatrix_castSucc]; rfl
          · rw [show j = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega), hτ_last,
              PaperLib.Matrix.augMatrix_last, PaperLib.Matrix.augMatrix_last]; rfl
        have hzeroA : ∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, r ≤ j.val →
            PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix M'' 0) r hr_m hr_n i
              j.castSucc = 0 := fun i hi j hj ↦ by
          have h1 : natCodeToInt (s.getD (2 + i.val * (n + 1) + j.val) 0) =
              PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix M'' 0) r hr_m hr_n i
                j.castSucc := by
            simpa only [hs_eq, haug, Fin.val_castSucc] using
              hbm i j.castSucc (hs_eq.symm ▸ hi) (hs_eq.symm ▸ hj)
          have h2 : natCodeToInt (s.getD (2 + i.val * (n + 1) + j.val) 0) = 0 := by
            simpa only [hs_eq] using
              hzero (hs_eq.symm ▸ hlt_min) i j (hs_eq.symm ▸ hi) (hs_eq.symm ▸ hj)
          rw [← h1, h2]
        have hzeroB : ∀ i : Fin m, r ≤ i.val →
            PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix M'' 0) r hr_m hr_n i
              (Fin.last n) = 0 := fun i _ ↦ by
          rw [PaperLib.Matrix.borderedMinor_eq_det]
          refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun a ↦ ?_
          by_cases ha : a.val < r
          · rw [show a = (⟨a.val, ha⟩ : Fin r).castSucc from Fin.ext rfl,
              PaperLib.Matrix.borderedSubmatrix_apply_castSucc_last,
              PaperLib.Matrix.augMatrix_last]; rfl
          · rw [show a = Fin.last r from Fin.ext (by simp only [Fin.val_last]; omega),
              PaperLib.Matrix.borderedSubmatrix_apply_last_last,
              PaperLib.Matrix.augMatrix_last]; rfl
        have hdet'' : PaperLib.Matrix.leadingMinor (PaperLib.Matrix.augMatrix M'' 0) r hr_m hr_n ≠
            0 := (show bareissDet s = _ by simpa only [hs_eq, haug] using hdet').symm.trans_ne
              (by simpa only [hs_eq] using hdet'_ne)
        let M''Q : Matrix (Fin m) (Fin n) ℚ := MQ.submatrix σ' τ₀'
        let top''Q : Matrix (Fin r) (Fin n) ℚ := M''Q.submatrix (Fin.castLE hr_m) id
        have hker_eq : LinearMap.ker M''Q.mulVecLin = LinearMap.ker top''Q.mulVecLin := by
          ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          refine ⟨fun hx ↦ funext fun i ↦ congr_fun hx (Fin.castLE hr_m i), fun htop ↦ ?_⟩
          let D : ℕ := ∏ j : Fin n, (x j).den
          have hDpos : 0 < D := Finset.prod_pos fun j _ ↦ (x j).pos
          let w : Fin n → ℤ := fun j ↦ (x j).num * ((∏ k ∈ Finset.univ.erase j, (x k).den : ℕ) : ℤ)
          have hw : ∀ j : Fin n, (w j : ℚ) = (D : ℚ) * x j := fun j ↦ by
            have hp : D = (x j).den * ∏ k ∈ Finset.univ.erase j, (x k).den :=
              (Finset.mul_prod_erase Finset.univ (fun k ↦ (x k).den) (Finset.mem_univ j)).symm
            have hxj : ((x j).den : ℚ) * x j = ((x j).num : ℚ) := by
              rw [mul_comm, Rat.mul_den_eq_num]
            simp only [w, Int.cast_mul, Int.cast_natCast, hp, Nat.cast_mul]; rw [← hxj]; ring
          have hscale : ∀ {p : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) (i : Fin p),
              ((A *ᵥ w) i : ℚ) = (D : ℚ) * (A.map (Int.cast : ℤ → ℚ) *ᵥ x) i := fun A i ↦ by
            simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hw, Finset.mul_sum,
              Matrix.map_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have htop_w : M''.submatrix (Fin.castLE hr_m) id *ᵥ w = 0 := by
            ext i; have hq : ((M''.submatrix (Fin.castLE hr_m) id *ᵥ w) i : ℚ) = 0 := by
              rw [hscale]; change (D : ℚ) * (top''Q *ᵥ x) i = 0
              rw [congr_fun htop i, Pi.zero_apply, mul_zero]
            exact_mod_cast hq
          have hfull_w := (PaperLib.Matrix.int_mulVec_eq_iff_topRows M'' 0 hr_m hr_n hdet'' hzeroA
            hzeroB w).mpr htop_w
          ext i; have hq : (D : ℚ) * (M''Q *ᵥ x) i = 0 := by
            have := hscale M'' i; change ((M'' *ᵥ w) i : ℚ) = (D : ℚ) * (M''Q *ᵥ x) i at this
            rw [← this, hfull_w]; simp
          exact (mul_eq_zero.mp hq).resolve_left (by exact_mod_cast hDpos.ne')
        have hrn' := LinearMap.finrank_range_add_finrank_ker top''Q.mulVecLin
        rw [Module.finrank_fin_fun, ← hker_eq, hker_perm σ' τ₀'] at hrn'
        have : Module.finrank ℚ (LinearMap.range top''Q.mulVecLin) ≤ r :=
          (Submodule.finrank_le _).trans (by simp)
        omega
  exact ⟨hr_m, hr_n, by omega⟩
private lemma rowsRank_eq_sub_finrank_ker (n : ℕ) (L : List Ineq) :
    rowsRank n L ≤ L.length ∧ rowsRank n L ≤ n ∧
      rowsRank n L = n - Module.finrank ℚ
        (LinearMap.ker ((LPFeasibility.matrix L n).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  have h := bareissRank_eq_sub_finrank_ker (LPFeasibility.matrix L n)
  rw [rowsRank, encEqsAugZero_eq, Nat.min_eq_left h.1]; exact h
private def selStep (n : ℕ) (acc : List Ineq) (c : Ineq) : List Ineq :=
  if acc.length < rowsRank n (acc ++ [c]) then acc ++ [c] else acc
private def selectIndepRows (n : ℕ) (eqs : List Ineq) : List Ineq := eqs.foldl (selStep n) []
private lemma selectIndepRows_spec {n : ℕ} {eqs : List Ineq} {xStar : Fin n → ℚ}
    (huniq : ∀ x : Fin n → ℚ,
      ((LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ x =
        fun i ↦ (LPFeasibility.rhs eqs i : ℚ)) → x = xStar)
    (hsol : (LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ xStar =
      fun i ↦ (LPFeasibility.rhs eqs i : ℚ)) :
    let R := selectIndepRows n eqs
    ∃ hlen : R.length = n,
      ((LPFeasibility.matrix R n).submatrix (Fin.cast hlen.symm) id).det ≠ 0 ∧
      ((LPFeasibility.matrix R n).submatrix (Fin.cast hlen.symm) id).map (Int.cast : ℤ → ℚ) *ᵥ
        xStar = fun i ↦ (LPFeasibility.rhs R (Fin.cast hlen.symm i) : ℚ) := by
  have hmul_eq : ∀ (L : List Ineq) (x : Fin n → ℚ) (i : Fin L.length),
      ((LPFeasibility.matrix L n).map (Int.cast : ℤ → ℚ) *ᵥ x) i = evalIneqQ n L[i.val] x :=
    fun _ _ _ ↦ rfl
  have hinv : ∀ (l acc : List Ineq),
      (∀ c ∈ acc, c ∈ eqs) → rowsRank n acc = acc.length → (∀ c ∈ l, c ∈ eqs) →
      let res := l.foldl (selStep n) acc
      (∀ c ∈ res, c ∈ eqs) ∧ rowsRank n res = res.length ∧
      (∀ c ∈ acc, ∀ x : Fin n → ℚ,
        (LPFeasibility.matrix res n).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 → evalIneqQ n c x = 0) ∧
      (∀ c ∈ l, ∀ x : Fin n → ℚ,
        (LPFeasibility.matrix res n).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 → evalIneqQ n c x = 0) := by
    intro l; induction l with
    | nil => intro acc hacc hrank _; refine ⟨hacc, hrank, fun c hc x hx ↦ ?_, fun _ h ↦ by cases h⟩
             simp only [List.foldl_nil] at hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
             rw [← hmul_eq acc x ⟨i, hi⟩, congr_fun hx ⟨i, hi⟩]; rfl
    | cons c cs ih =>
        intro acc hacc hrank hl; rw [List.foldl_cons]; have hc_eqs := hl c List.mem_cons_self
        have hcs_eqs : ∀ d ∈ cs, d ∈ eqs := fun d hd ↦ hl d (List.mem_cons_of_mem c hd)
        have hker_cand_le :
            LinearMap.ker ((LPFeasibility.matrix (acc ++ [c]) n).map (Int.cast : ℤ → ℚ)).mulVecLin ≤
            LinearMap.ker ((LPFeasibility.matrix acc n).map (Int.cast : ℤ → ℚ)).mulVecLin := by
          intro x hx; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢; ext i
          rw [hmul_eq acc x i, Pi.zero_apply]
          have hi := congr_fun hx ⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩
          rw [hmul_eq (acc ++ [c]) x ⟨i.val, _⟩, List.getElem_append_left i.isLt] at hi; exact hi
        by_cases hlt : acc.length < rowsRank n (acc ++ [c])
        · rw [show selStep n acc c = acc ++ [c] by simp [selStep, hlt]]
          have hrc : rowsRank n (acc ++ [c]) = (acc ++ [c]).length := by
            have := (rowsRank_eq_sub_finrank_ker n (acc ++ [c])).1; simp at this ⊢; omega
          obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [c]) (fun d hd ↦ (List.mem_append.mp hd).elim
            (hacc d) fun hd' ↦ (List.mem_singleton.mp hd') ▸ hc_eqs) hrc hcs_eqs
          refine ⟨h1, h2, fun d hd ↦ h3 d (List.mem_append_left _ hd), fun d hd ↦
            (List.mem_cons.mp hd).elim
              (fun h ↦ h3 d (List.mem_append_right _ (h ▸ List.mem_cons_self))) (h4 d)⟩
        · rw [show selStep n acc c = acc by simp [selStep, hlt]]
          obtain ⟨h1, h2, h3, h4⟩ := ih acc hacc hrank hcs_eqs
          refine ⟨h1, h2, h3, fun d hd x hx ↦ ?_⟩; rcases List.mem_cons.mp hd with rfl | hd'
          · have hacc_ker : x ∈ LinearMap.ker
                ((LPFeasibility.matrix acc n).map (Int.cast : ℤ → ℚ)).mulVecLin := by
              simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
              rw [hmul_eq acc x i, Pi.zero_apply]
              exact h3 acc[i.val] (List.getElem_mem i.isLt) x hx
            have hfk : Module.finrank ℚ
                (LinearMap.ker ((LPFeasibility.matrix acc n).map (Int.cast : ℤ → ℚ)).mulVecLin) ≤
              Module.finrank ℚ (LinearMap.ker
                ((LPFeasibility.matrix (acc ++ [d]) n).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
              have hka := rowsRank_eq_sub_finrank_ker n acc
              have hkc := rowsRank_eq_sub_finrank_ker n (acc ++ [d])
              have hleN : Module.finrank ℚ (LinearMap.ker
                  ((LPFeasibility.matrix acc n).map (Int.cast : ℤ → ℚ)).mulVecLin) ≤ n :=
                (Submodule.finrank_le _).trans (by simp)
              omega
            have hcand_ker : x ∈ LinearMap.ker
                ((LPFeasibility.matrix (acc ++ [d]) n).map (Int.cast : ℤ → ℚ)).mulVecLin :=
              (Submodule.eq_of_le_of_finrank_le hker_cand_le hfk).symm ▸ hacc_ker
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hcand_ker
            have hi := congr_fun hcand_ker ⟨acc.length, by simp⟩
            rw [hmul_eq (acc ++ [d]) x ⟨acc.length, by simp⟩] at hi; simpa using hi
          · exact h4 d hd' x hx
  have hnil : rowsRank n [] = 0 := by
    have := (rowsRank_eq_sub_finrank_ker n []).1; simp at this; omega
  obtain ⟨hmem, hrank, _, hall⟩ := hinv eqs [] (fun _ h ↦ by cases h) hnil (fun _ h ↦ h)
  set R := selectIndepRows n eqs
  have hker_bot :
      LinearMap.ker ((LPFeasibility.matrix R n).map (Int.cast : ℤ → ℚ)).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have heqs_v : (LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ (xStar + v) =
        fun i ↦ (LPFeasibility.rhs eqs i : ℚ) := by
      rw [Matrix.mulVec_add, hsol]; ext i; simp only [Pi.add_apply]
      rw [hmul_eq eqs v i, hall eqs[i.val] (List.getElem_mem i.isLt) v hv, add_zero]
    have hxv := huniq (xStar + v) heqs_v
    ext j; have := congr_fun hxv j; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
  have hRlen : R.length = n := by
    change rowsRank n R = R.length at hrank
    have h1 := (rowsRank_eq_sub_finrank_ker n R).2.2; rw [hker_bot, finrank_bot] at h1; omega
  refine ⟨hRlen, ?_, ?_⟩
  · set Asq : Matrix (Fin n) (Fin n) ℤ :=
      (LPFeasibility.matrix R n).submatrix (Fin.cast hRlen.symm) id
    intro hdet0
    have hdetQ : (Asq.map (Int.cast : ℤ → ℚ)).det = 0 := by
      have hc : Asq.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Asq := rfl
      rw [hc, ← RingHom.map_det (Int.castRingHom ℚ), hdet0, map_zero]
    have hinj : Function.Injective (Asq.map (Int.cast : ℤ → ℚ)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      have hv' : v ∈ LinearMap.ker
          ((LPFeasibility.matrix R n).map (Int.cast : ℤ → ℚ)).mulVecLin := by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢; ext i
        simpa [Asq, Matrix.mulVec, dotProduct] using congr_fun hv (Fin.cast hRlen i)
      rw [hker_bot] at hv'; exact hv'
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdetQ
  · ext i
    obtain ⟨k, hk, hget⟩ :=
      List.getElem_of_mem (hmem R[i.val] (List.getElem_mem (hRlen.symm ▸ i.isLt)))
    have hi := congr_fun hsol ⟨k, hk⟩
    rw [hmul_eq eqs xStar ⟨k, hk⟩, hget] at hi
    change evalIneqQ n R[i.val] xStar = (R[i.val].bound : ℚ)
    simpa [LPFeasibility.rhs, hget] using hi
private def encSquareCol (n : ℕ) (R : List Ineq) (j : ℕ) (addCol : Bool) : List ℕ :=
  (List.range (n * (n + 1))).map fun idx ↦
    let i := idx / (n + 1); let k := idx % (n + 1); let c := R.getD i default
    if k < n then
      if k = j then intToNatCode (if addCol then c.bound + c.coeffs.getD j 0 else c.bound)
      else intToNatCode (c.coeffs.getD k 0)
    else intToNatCode 0
private def absDetSquare (n : ℕ) (aug : List ℕ) : ℕ :=
  let s := bareissRun n n aug; if min (bareissRank s) n = n then (bareissDet s).natAbs else 0
private lemma absDetSquare_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    absDetSquare n (encodeAugMatrix T 0) = T.det.natAbs := by
  dsimp only [absDetSquare]; have hrk := bareissRank_eq_sub_finrank_ker T
  rw [Nat.min_eq_left hrk.1]
  by_cases hfull : bareissRank (bareissRun n n (encodeAugMatrix T 0)) = n
  · rw [ite_eq_left hfull]
    obtain ⟨σ, τ, _, _, hdet, _, _, _, _, _⟩ := bareissRun_spec T 0
    have hdet' : bareissDet (bareissRun n n (encodeAugMatrix T 0)) = (T.submatrix σ τ).det := by
      rw [hdet, ← Matrix.det_reindex_self (finCongr hfull).symm (T.submatrix σ τ)]; congr 1
    rw [hdet', show T.submatrix σ τ = (T.submatrix id τ).submatrix σ id from rfl,
      Matrix.det_permute, Matrix.det_permute', Int.natAbs_mul, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;> simp [h1, h2]
  · rw [ite_eq_right hfull]
    have hker_ne : LinearMap.ker (T.map (Int.cast : ℤ → ℚ)).mulVecLin ≠ ⊥ := fun hb ↦ by
      rw [hb, finrank_bot] at hrk; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hdet0 : (T.map (Int.cast : ℤ → ℚ)).det = 0 := by
      by_contra hne
      let _ := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hne)
      have h0 : ⅟(T.map (Int.cast : ℤ → ℚ)) *ᵥ ((T.map (Int.cast : ℤ → ℚ)) *ᵥ v) = 0 := by
        have hmul : (T.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := hv; rw [hmul]; simp
      rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec] at h0; exact hv0 h0
    have hc : T.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix T := rfl
    rw [hc, ← RingHom.map_det (Int.castRingHom ℚ)] at hdet0
    have hT0 : T.det = 0 := Int.cast_eq_zero.mp hdet0; simp [hT0]
private def bareissSolveUniquePrefix (k n : ℕ) (eqs : List Ineq) : List ℚ :=
  let R := selectIndepRows n eqs; let D := absDetSquare n (encEqsAugZero n R)
  (List.range k).map fun j ↦
    let N := absDetSquare n (encSquareCol n R j false)
    let M := absDetSquare n (encSquareCol n R j true)
    if D = 0 then 0 else if M = N + D then Rat.divInt (N : ℤ) (D : ℤ)
    else Rat.divInt (-(N : ℤ)) (D : ℤ)
private lemma bareissSolveUniquePrefix_eq {k n : ℕ} (hkn : k ≤ n) {eqs : List Ineq}
    {xStar : Fin n → ℚ}
    (huniq : ∀ x : Fin n → ℚ,
      ((LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ x =
        fun i ↦ (LPFeasibility.rhs eqs i : ℚ)) → x = xStar)
    (hsol : (LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) *ᵥ xStar =
      fun i ↦ (LPFeasibility.rhs eqs i : ℚ)) :
    bareissSolveUniquePrefix k n eqs = ((List.finRange n).map xStar).take k := by
  obtain ⟨hRlen, hAsq_det, hAsq_sol⟩ := selectIndepRows_spec huniq hsol
  set R := selectIndepRows n eqs
  set Asq : Matrix (Fin n) (Fin n) ℤ :=
    (LPFeasibility.matrix R n).submatrix (Fin.cast hRlen.symm) id
  set bsq : Fin n → ℤ := fun i ↦ LPFeasibility.rhs R (Fin.cast hRlen.symm i)
  have hD_aug : encEqsAugZero n R = encodeAugMatrix Asq 0 :=
    list_eq_encodeAugMatrix_zero Asq _ (by simp [encEqsAugZero, hRlen]) fun i k' ↦ by
      obtain ⟨hd, hm⟩ := div_mod_stride k'.isLt
      simp only [encEqsAugZero, List.getElem_map, List.getElem_range]
      rw [hd, hm, List.getD_eq_getElem R default (hRlen.symm ▸ i.isLt)]; split_ifs <;> rfl
  have hD_eq : absDetSquare n (encEqsAugZero n R) = Asq.det.natAbs := by
    rw [hD_aug, absDetSquare_eq]
  have hD_pos : 0 < Asq.det.natAbs := Int.natAbs_pos.mpr hAsq_det
  have hcol_aug : ∀ (j : Fin n) (addCol : Bool),
      encSquareCol n R j.val addCol =
        encodeAugMatrix (Asq.updateCol j (fun i ↦ if addCol then bsq i + Asq i j else bsq i)) 0 :=
    fun j addCol ↦ list_eq_encodeAugMatrix_zero _ _ (by simp [encSquareCol]) fun i k' ↦ by
      obtain ⟨hd, hm⟩ := div_mod_stride k'.isLt
      simp only [encSquareCol, List.getElem_map, List.getElem_range]
      rw [hd, hm, List.getD_eq_getElem R default (hRlen.symm ▸ i.isLt)]; by_cases hkn' : k'.val < n
      · simp only [hkn', ↓reduceDIte, ↓reduceIte]; by_cases hkj : k'.val = j.val
        · rw [ite_eq_left hkj, show (⟨k'.val, hkn'⟩ : Fin n) = j from Fin.ext hkj,
            Matrix.updateCol_self]; cases addCol <;> rfl
        · rw [ite_eq_right hkj, Matrix.updateCol_ne (fun h ↦ hkj (congrArg Fin.val h))]; rfl
      · simp only [hkn', ↓reduceDIte, ↓reduceIte]
  let AQ : Matrix (Fin n) (Fin n) ℚ := Asq.map (Int.cast : ℤ → ℚ)
  have hAQ_det : AQ.det = (Asq.det : ℚ) := by
    have hc : AQ = (Int.castRingHom ℚ).mapMatrix Asq := rfl
    rw [hc, ← RingHom.map_det (Int.castRingHom ℚ)]; rfl
  let _ : Invertible AQ := Matrix.invertibleOfIsUnitDet AQ
    (isUnit_iff_ne_zero.mpr (by rw [hAQ_det]; exact Int.cast_ne_zero.mpr hAsq_det))
  have hcramer_eq : ∀ (v : Fin n → ℤ) (y : Fin n → ℚ),
      AQ *ᵥ y = (fun i ↦ (v i : ℚ)) → ∀ j : Fin n,
        ((Asq.updateCol j v).det : ℚ) = (Asq.det : ℚ) * y j := fun v y hy j ↦ by
    have hmc : AQ *ᵥ AQ.cramer (fun i ↦ (v i : ℚ)) = AQ *ᵥ (AQ.det • y) := by
      rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hy]
    have hcr : AQ.cramer (fun i ↦ (v i : ℚ)) = AQ.det • y := by
      have h1 := congrArg (⅟AQ *ᵥ ·) hmc; simp only [Matrix.mulVec_mulVec] at h1; simpa using h1
    have hupd : (Asq.updateCol j v).map (Int.cast : ℤ → ℚ) =
        AQ.updateCol j (fun i ↦ (v i : ℚ)) := by ext i m'; by_cases hm' : m' = j <;> simp [hm', AQ]
    have hdet_u : ((Asq.updateCol j v).det : ℚ) = (AQ.updateCol j (fun i ↦ (v i : ℚ))).det := by
      rw [← hupd, show (Asq.updateCol j v).map (Int.cast : ℤ → ℚ) =
        (Int.castRingHom ℚ).mapMatrix (Asq.updateCol j v) from rfl,
        ← RingHom.map_det (Int.castRingHom ℚ)]; rfl
    rw [hdet_u, ← Matrix.cramer_apply, hcr, Pi.smul_apply, smul_eq_mul, hAQ_det]
  refine List.ext_getElem (by simp [bareissSolveUniquePrefix, Nat.min_eq_left hkn]) fun j hj _ ↦ ?_
  have hj' : j < k := by simpa [bareissSolveUniquePrefix] using hj
  set jf : Fin n := ⟨j, lt_of_lt_of_le hj' hkn⟩
  simp only [bareissSolveUniquePrefix, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_finRange]
  rw [show absDetSquare n (encEqsAugZero n (selectIndepRows n eqs)) = Asq.det.natAbs from hD_eq,
    ite_eq_right hD_pos.ne',
    show encSquareCol n (selectIndepRows n eqs) j false = encodeAugMatrix (Asq.updateCol jf bsq) 0
      by simpa [jf, R] using hcol_aug jf false, absDetSquare_eq,
    show encSquareCol n (selectIndepRows n eqs) j true =
      encodeAugMatrix (Asq.updateCol jf (fun i ↦ bsq i + Asq i jf)) 0 by
      simpa [jf, R] using hcol_aug jf true, absDetSquare_eq]
  set D := Asq.det.natAbs; set N := (Asq.updateCol jf bsq).det.natAbs
  set M := (Asq.updateCol jf (fun i ↦ bsq i + Asq i jf)).det.natAbs
  have h1 := hcramer_eq bsq xStar hAsq_sol jf
  have h2 : ((Asq.updateCol jf (fun i ↦ bsq i + Asq i jf)).det : ℚ) =
      (Asq.det : ℚ) * (xStar jf + 1) := by
    have hsol1 : AQ *ᵥ (xStar + Pi.single jf (1 : ℚ)) = fun i ↦ ((bsq i + Asq i jf : ℤ) : ℚ) := by
      rw [Matrix.mulVec_add, hAsq_sol]; ext i; simp only [Pi.add_apply, Int.cast_add]; congr 1
      simp only [Matrix.mulVec, dotProduct, AQ, Matrix.map_apply]; rw [Finset.sum_eq_single jf]
      · simp
      · intro k' _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ jf)).elim
    simpa using hcramer_eq (fun i ↦ bsq i + Asq i jf) (xStar + Pi.single jf 1) hsol1 jf
  have habs_c : ∀ z : ℤ, |(z : ℚ)| = (z.natAbs : ℚ) := fun z ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hN : (N : ℚ) = (D : ℚ) * |xStar jf| := by
    have := congrArg abs h1; rwa [abs_mul, habs_c, habs_c] at this
  have hM : (M : ℚ) = (D : ℚ) * |xStar jf + 1| := by
    have := congrArg abs h2; rwa [abs_mul, habs_c, habs_c] at this
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  by_cases hx0 : 0 ≤ xStar jf
  · have hMeq : M = N + D := by
      exact_mod_cast show (M : ℚ) = (N : ℚ) + (D : ℚ) by
        rw [hM, hN, abs_of_nonneg hx0, abs_of_nonneg (by linarith)]; ring
    rw [ite_eq_left hMeq, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, hN,
      abs_of_nonneg hx0, show (Fin.cast _ ⟨j, _⟩ : Fin n) = jf from Fin.ext rfl]
    field_simp [hDq.ne']
  · have hxlt : xStar jf < 0 := lt_of_not_ge hx0
    have hMne : M ≠ N + D := fun heq ↦ by
      have hMq : (M : ℚ) = (N : ℚ) + (D : ℚ) := by exact_mod_cast heq
      have hstep : |xStar jf + 1| < -xStar jf + 1 := by
        by_cases h1' : 0 ≤ xStar jf + 1
        · rw [abs_of_nonneg h1']; linarith
        · rw [abs_of_neg (lt_of_not_ge h1')]; linarith
      rw [hM, hN, abs_of_neg hxlt] at hMq; nlinarith
    rw [ite_eq_right hMne, Rat.divInt_eq_div, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      hN, abs_of_neg hxlt, show (Fin.cast _ ⟨j, _⟩ : Fin n) = jf from Fin.ext rfl]
    field_simp [hDq.ne']

/-! ### 5. Polynomial-time certificates for `lpSolveFeasible` and `lpMinimize` -/

private def coeffEntrySize (n : ℕ) (C : List Ineq) (k : ℕ) : ℕ :=
  let c := C.getD (k / (n + 1)) default; let j := k % (n + 1)
  if j < n then (c.coeffs.getD j 0).natAbs.size else c.bound.natAbs.size
private lemma foldl_max_init_le {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x ↦ max acc (f x)) a := by
  induction l generalizing a with | nil => exact le_rfl | cons _ _ ih =>
    rw [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)
private lemma foldl_max_mem_le {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l) (a : ℕ) :
    f x ≤ l.foldl (fun acc y ↦ max acc (f y)) a := by
  induction l generalizing a with | nil => cases hx | cons _ _ ih =>
    rw [List.foldl_cons]; rcases List.mem_cons.mp hx with rfl | hy
    · exact (le_max_right _ _).trans (foldl_max_init_le f _ _)
    · exact ih hy _
private lemma foldl_max_le_of {α : Type*} (f : α → ℕ) (l : List α) {a B : ℕ}
    (ha : a ≤ B) (hf : ∀ x ∈ l, f x ≤ B) : l.foldl (fun acc x ↦ max acc (f x)) a ≤ B := by
  induction l generalizing a with | nil => exact ha | cons x _ ih =>
    rw [List.foldl_cons]
    exact ih (max_le ha (hf x List.mem_cons_self)) fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)
private lemma maxCoeffBits_eq_foldl_entries (n : ℕ) (C : List Ineq) :
    maxCoeffBits n C =
      (List.range (C.length * (n + 1))).foldl (fun a k ↦ max a (coeffEntrySize n C k)) 1 := by
  set rhs := (List.range (C.length * (n + 1))).foldl (fun a k ↦ max a (coeffEntrySize n C k)) 1
  let stepC : ℕ → Ineq → ℕ := fun acc c ↦
    (List.range n).foldl (fun a j ↦ max a (c.coeffs.getD j 0).natAbs.size)
      (max acc c.bound.natAbs.size)
  have hstep_ge : ∀ (l : List Ineq) (a : ℕ), a ≤ l.foldl stepC a := fun l ↦ by
    induction l with | nil => intro _; exact le_rfl | cons _ _ ih =>
      intro _; rw [List.foldl_cons]
      exact ((le_max_left _ _).trans (foldl_max_init_le _ _ _)).trans (ih _)
  apply le_antisymm
  · have houter : ∀ (l : List Ineq) (a : ℕ), a ≤ rhs → (∀ c ∈ l, c ∈ C) →
        l.foldl stepC a ≤ rhs := fun l ↦ by
      induction l with | nil => intro _ ha _; exact ha | cons c _ ih =>
        intro _ ha hmem; rw [List.foldl_cons]
        obtain ⟨i, hiC, rfl⟩ := List.getElem_of_mem (hmem c List.mem_cons_self)
        refine ih _ (foldl_max_le_of _ _ (max_le ha ?_) fun j hj ↦ ?_)
          fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)
        · have hle := foldl_max_mem_le (coeffEntrySize n C)
            (List.mem_range.mpr (by nlinarith : i * (n + 1) + n < C.length * (n + 1))) 1
          obtain ⟨hd, hm⟩ := div_mod_stride (Nat.lt_succ_self n) (i := i)
          have hev : coeffEntrySize n C (i * (n + 1) + n) = C[i].bound.natAbs.size := by
            simp only [coeffEntrySize, hd, hm, Nat.lt_irrefl, ↓reduceIte,
              List.getD_eq_getElem _ _ hiC]
          rwa [hev] at hle
        · have hjn : j < n := List.mem_range.mp hj
          have hle := foldl_max_mem_le (coeffEntrySize n C)
            (List.mem_range.mpr (by nlinarith : i * (n + 1) + j < C.length * (n + 1))) 1
          obtain ⟨hd, hm⟩ := div_mod_stride (Nat.lt_succ_of_lt hjn) (i := i)
          have hev : coeffEntrySize n C (i * (n + 1) + j) = (C[i].coeffs.getD j 0).natAbs.size := by
            simp only [coeffEntrySize, hd, hm, hjn, ↓reduceIte, List.getD_eq_getElem _ _ hiC]
          rwa [hev] at hle
    exact houter C 1 (foldl_max_init_le _ _ 1) fun _ h ↦ h
  · have hge_c : ∀ (l : List Ineq) (a : ℕ) {c : Ineq}, c ∈ l →
        c.bound.natAbs.size ≤ l.foldl stepC a ∧
        ∀ j < n, (c.coeffs.getD j 0).natAbs.size ≤ l.foldl stepC a := fun l ↦ by
      induction l with | nil => intro _ _ hc; cases hc | cons _ ds ih =>
        intro _ c hc; rw [List.foldl_cons]; rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨((le_max_right _ _).trans (foldl_max_init_le _ _ _)).trans (hstep_ge ds _),
            fun j hj ↦ (foldl_max_mem_le (fun j ↦ (c.coeffs.getD j 0).natAbs.size)
              (List.mem_range.mpr hj) _).trans (hstep_ge ds _)⟩
        · exact ih _ hc'
    refine foldl_max_le_of (coeffEntrySize n C) _ (hstep_ge C 1) fun k hk ↦ ?_
    have hdiv : k / (n + 1) < C.length :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hk)
    dsimp only [coeffEntrySize]; rw [List.getD_eq_getElem _ _ hdiv]; split_ifs with hjn
    · exact (hge_c C 1 (List.getElem_mem hdiv)).2 _ hjn
    · exact (hge_c C 1 (List.getElem_mem hdiv)).1
private lemma nat_bits_length_eq_size (m : ℕ) : (encodeBinaryNat m).length = m.size := by
  rw [encodeBinaryNat_def]; exact RationalEllipsoid.length_encNat m
private lemma natAbs_size_le_eSys {C : List Ineq} {c : Ineq} (hc : c ∈ C) :
    c.bound.natAbs.size ≤ (eSys C).length ∧
    ∀ j, (c.coeffs.getD j 0).natAbs.size ≤ (eSys C).length := by
  have hsz : ∀ z : ℤ, z.natAbs.size ≤ (eZ z).length := fun z ↦ by
    by_cases hz : z = 0; · subst hz; simp
    · simp only [eZ, encSignedInt, Function.Embedding.coeFn_mk, encodeSignedBinaryInt_def, hz,
        ↓reduceIte, List.length_cons, nat_bits_length_eq_size]; omega
  have hmem_l : ∀ {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}, a ∈ l →
      (e a).length ≤ (encList e l).length := fun e l ↦ by
    induction l with | nil => intro _ h; cases h | cons _ _ ih =>
      intro _ ha; simp only [PaperLib.Computability.encList_cons, List.length_append, len_frameBits]
      rcases List.mem_cons.mp ha with rfl | ha'
      · omega
      · exact (ih ha').trans (Nat.le_add_left _ _)
  have hc_le : (eIneq c).length ≤ (eSys C).length := hmem_l eIneq hc
  have hpair_len : (eIneq c).length =
      2 * (encList eZ c.coeffs).length + 1 + (eZ c.bound).length := by
    simp [eIneq, encLinearInequality_apply, PaperLib.Computability.encPair_apply, len_frameBits]
  refine ⟨(hsz c.bound).trans (by omega), fun j ↦ ?_⟩
  by_cases hj : j < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ hj]
    have := hmem_l eZ (List.getElem_mem hj); have := hsz c.coeffs[j]; omega
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
private lemma ptNatSizeSigned : PT eZ U1 (fun z : ℤ ↦ z.natAbs.size) :=
  ((reenc computableInPolyTime_natAbs_int id (fun _ ↦ rfl) (fun _ ↦ rfl) :
    PT eZ encodeBinaryNat Int.natAbs).comp (computableInPolyTime_length encodeBinaryNat)).of_eq
    fun z ↦ nat_bits_length_eq_size z.natAbs
private lemma ptMaxCoeffBits : PT encLPIn U1 (fun p ↦ maxCoeffBits p.1 p.2) := by
  have hN : PT encLPIn U1 (fun p ↦ p.2.length * (p.1 + 1)) := pmul ptLPLen (padd ptLPFst (pconst 1))
  have hent : PT (PL encLPIn U1) U1 (fun q ↦ coeffEntrySize q.1.1 q.1.2 q.2) := by
    have hq1 : PT (PL encLPIn U1) encLPIn Prod.fst := pfst
    have hn1 := padd (hq1.comp ptLPFst) (pconst 1)
    have hc := ((hq1.comp ptLPSnd).prodMk (pdiv psnd hn1)).comp (csList_getD eIneq default)
    have hcv := ((hc.comp pIneqCoeffs).prodMk (pmod psnd hn1)).comp (csList_getD eZ 0)
    exact (pite (plt (pmod psnd hn1) (hq1.comp ptLPFst)) (hcv.comp ptNatSizeSigned)
      ((hc.comp pIneqBound).comp ptNatSizeSigned)).of_eq fun _ ↦ by
        dsimp only [Function.comp_apply, coeffEntrySize]; simp only [decide_eq_true_eq]
  let step (q : ((ℕ × List Ineq) × ℕ) × List Bool) : List Bool :=
    List.replicate (max q.2.length (coeffEntrySize q.1.1.1 q.1.1.2 q.1.2)) true
  have hstep : PT (PL (PL encLPIn U1) RawB) RawB step := by
    have ha : PT (PL (PL encLPIn U1) RawB) U1 (fun q ↦ q.2.length) := plen psnd
    have hb : PT (PL (PL encLPIn U1) RawB) U1 (fun q ↦ coeffEntrySize q.1.1.1 q.1.1.2 q.1.2) :=
      pfst.comp hent
    have hmax : PT (PL (PL encLPIn U1) RawB) U1
        (fun q ↦ max q.2.length (coeffEntrySize q.1.1.1 q.1.1.2 q.1.2)) :=
      (pite (ple ha hb) hb ha).of_eq fun q ↦ by
        simp only [decide_eq_true_eq]; split_ifs with h
        · exact (max_eq_right h).symm
        · exact (max_eq_left (le_of_not_ge h)).symm
    exact (hmax.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hinv : ∀ p j, (iterUnary step (fun _ ↦ [true]) p j).length =
      (List.range j).foldl (fun a k ↦ max a (coeffEntrySize p.1 p.2 k)) 1 := fun p j ↦ by
    induction j with | zero => rw [iterUnary_zero]; rfl | succ j ih =>
      rw [iterUnary_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [step, ih]
  have hiter := hN.iterate_unary (pconst [true]) hstep (Polynomial.X + Polynomial.C 1)
    fun p j hj ↦ by
      rw [hinv]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hleC : (eSys p.2).length ≤ (encLPIn p).length := by
        simp [encLPIn, PaperLib.Computability.encPair_apply]
      refine foldl_max_le_of (coeffEntrySize p.1 p.2) (List.range j) (by omega) fun k hk ↦ ?_
      have hdiv : k / (p.1 + 1) < p.2.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le (List.mem_range.mp hk) hj)
      have hsz := natAbs_size_le_eSys (List.getElem_mem hdiv)
      dsimp only [coeffEntrySize]; rw [List.getD_eq_getElem _ _ hdiv]
      split_ifs <;> [exact (hsz.2 _).trans (by omega); exact hsz.1.trans (by omega)]
  exact (plen hiter).of_eq fun p ↦ by rw [hinv, maxCoeffBits_eq_foldl_entries]
private lemma ptSolExp : PT encLPIn U1 (fun p ↦ solExp p.1 p.2.length (maxCoeffBits p.1 p.2)) := by
  have h2nm := padd (pmul (pconst 2) ptLPFst) ptLPLen
  have psize : ∀ {g : ℕ × List Ineq → ℕ}, PT encLPIn U1 g →
      PT encLPIn U1 (fun p ↦ (g p).size) := fun hg ↦
    ((hg.comp computableInPolyTime_unary_to_binary).comp
      (computableInPolyTime_length encodeBinaryNat)).of_eq fun _ ↦ nat_bits_length_eq_size _
  exact padd (pmul h2nm (padd (padd (padd (psize h2nm) (psize ptLPLen))
    (pmul (pconst 2) ptMaxCoeffBits)) (pconst 3))) (pconst 1)
private lemma ptBoxConstraints {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fExp : α → ℕ} (hn : PT ea U1 fn) (hExp : PT ea U1 fExp) :
    PT ea eSys (fun x ↦ boxConstraints (fn x) (2 ^ fExp x)) := by
  have hK0 : PT ea eZ (fun x ↦ ((2 ^ fExp x : ℕ) : ℤ)) :=
    ofEnc ((hExp.comp computableInPolyTime_two_pow_unary_to_binary).comp
      computableInPolyTime_natCast_int) fun _ ↦ rfl
  have hrow : PT (PL ea U1) eIneq
      (fun q ↦ ⟨unitRow (fn q.1) (q.2 / 2) (if q.2 % 2 = 0 then 1 else -1),
        ((2 ^ fExp q.1 : ℕ) : ℤ)⟩) := by
    have hcell : PT (PL (PL ea U1) U1) eZ
        (fun r ↦ if r.2 = r.1.2 / 2 then (if r.1.2 % 2 = 0 then (1 : ℤ) else -1) else 0) :=
      (pite (peq psnd (pdiv (pfst.comp psnd) (pconst 2)))
        (pite (peq (pmod (pfst.comp psnd) (pconst 2)) (pconst 0))
          (pconst (1 : ℤ)) (pconst (-1 : ℤ)))
        (pconst (0 : ℤ))).of_eq fun _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq]
    have hcs : PT (PL ea U1) (encList eZ)
        (fun q ↦ unitRow (fn q.1) (q.2 / 2) (if q.2 % 2 = 0 then 1 else -1)) :=
      (csList_build eZ (pfst.comp hn) hcell).of_eq fun _ ↦ rfl
    exact pIneqMk hcs (pfst.comp hK0)
  exact (csList_build eIneq (pmul (pconst 2) hn) hrow).of_eq fun x ↦ by
    have := flatMap_pair_eq_map_two_mul
      (fun j ↦ LinearInequality.mk (unitRow (fn x) j 1) ((2 ^ fExp x : ℕ) : ℤ))
      (fun j ↦ LinearInequality.mk (unitRow (fn x) j (-1)) ((2 ^ fExp x : ℕ) : ℤ)) (fn x)
    refine Eq.trans ?_ this.symm; refine List.map_congr_left fun idx _ ↦ ?_; split_ifs <;> rfl
private lemma ptTightenLoopEqs : PT encLPIn eSys (fun p ↦ (tightenLoop p.1 p.2).2) := by
  let encSt := encPair eSys eSys
  obtain ⟨lpFeasR, hlpFeasR, hlpFeasR_eq⟩ := exists_total_raw computableInPolyTime_lpFeasible
  obtain ⟨fstR, hfstR, hfstR_eq⟩ := exists_total_raw (ptPairFst eSys eSys)
  obtain ⟨sndR, hsndR, hsndR_eq⟩ := exists_total_raw (ptPairSnd eSys eSys)
  let step (q : ((ℕ × List Ineq) × ℕ) × List Bool) : List Bool :=
    let w1 := fstR q.2; let w2 := sndR q.2; let c := q.1.1.2.getD q.1.2 default
    let trialW := frameBits (eIneq (negIneq c)) ++ w1
    if (lpFeasR (frameBits (encUnary q.1.1.1) ++ trialW)).headD false then
      frameBits trialW ++ (frameBits (eIneq c) ++ w2)
    else q.2
  have hstep : PT (PL (PL encLPIn U1) RawB) RawB step := by
    have hw1 : PT (PL (PL encLPIn U1) RawB) RawB (fun q ↦ fstR q.2) := psnd.comp hfstR
    have hw2 : PT (PL (PL encLPIn U1) RawB) RawB (fun q ↦ sndR q.2) := psnd.comp hsndR
    have hq1 : PT (PL (PL encLPIn U1) RawB) encLPIn (fun q ↦ q.1.1) := pfst.comp pfst
    have hc : PT (PL (PL encLPIn U1) RawB) eIneq (fun q ↦ q.1.1.2.getD q.1.2 default) :=
      ((hq1.comp ptLPSnd).prodMk (pfst.comp psnd)).comp (csList_getD eIneq default)
    have htr := papp ((ptToRaw (hc.comp pNegIneq)).comp ptFrameBits) hw1
    have harg := papp ((ptToRaw (hq1.comp (ptPairFst encUnary eSys))).comp ptFrameBits) htr
    have hok := (harg.comp hlpFeasR).comp computableInPolyTime_list_headD
    exact (pite hok (papp (htr.comp ptFrameBits) (papp ((ptToRaw hc).comp ptFrameBits) hw2))
      psnd).of_eq fun _ ↦ rfl
  let init (p : ℕ × List Ineq) : List Bool := encSt (p.2, [])
  have hinit : PT encLPIn RawB init := ptToRaw (ptPairMk ptLPSnd (pconst (eb := eSys) []))
  have hinv : ∀ p j, j ≤ p.2.length →
      iterUnary step init p j = encSt ((p.2.take j).foldl (tStep p.1) (p.2, [])) := fun p j hj ↦ by
    induction j with | zero => rw [iterUnary_zero]; rfl | succ j ih =>
      rw [iterUnary_succ, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (p.2.take j).foldl (tStep p.1) (p.2, []); dsimp only [step, tStep]
      have hget : p.2.getD j default = p.2[j] := List.getD_eq_getElem _ _ (by omega)
      have htr : frameBits (eIneq (negIneq p.2[j])) ++ eSys st.1 =
          eSys (negIneq p.2[j] :: st.1) := by
        simp [eSys, LPFeasibility.encSystem, PaperLib.Computability.encList_cons]
      have heq2 : frameBits (eIneq p.2[j]) ++ eSys st.2 = eSys (p.2[j] :: st.2) := by
        simp [eSys, LPFeasibility.encSystem, PaperLib.Computability.encList_cons]
      have hok : (lpFeasR (frameBits (encUnary p.1) ++ eSys (negIneq p.2[j] :: st.1))).headD
          false = lpFeasible p.1 (negIneq p.2[j] :: st.1) := by
        have h1 := hlpFeasR_eq (p.1, negIneq p.2[j] :: st.1)
        simp only [PaperLib.Computability.encPair_apply] at h1; rw [h1]; rfl
      rw [hfstR_eq st, hsndR_eq st, hget, htr, hok, heq2]
      cases lpFeasible p.1 (negIneq p.2[j] :: st.1) <;>
        simp [encSt, PaperLib.Computability.encPair_apply]
  have hlen_inv : ∀ (p : ℕ × List Ineq) (l : List Ineq),
      let r := l.foldl (tStep p.1) (p.2, [])
      (eSys r.1).length ≤ (eSys p.2).length + (eSys l).length ∧
      (eSys r.2).length ≤ (eSys l).length := fun p l ↦ by
    induction l using List.reverseRecOn with | nil => simp | append_singleton l c ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; have happ := len_eSys_app1 l c
      have hcons : ∀ d xs, (eSys (d :: xs)).length =
          (frameBits (eIneq d)).length + (eSys xs).length := fun d xs ↦ by
        change (encList eIneq (d :: xs)).length = _; simp [PaperLib.Computability.encList_cons]
      dsimp only [tStep]; split_ifs
      · rw [hcons, hcons, len_frameBits, len_frameBits, len_eIneq_neg]
        rw [len_frameBits] at happ; constructor <;> omega
      · constructor <;> omega
  have hiter := ptLPLen.iterate_unary hinit hstep (Polynomial.C 5 * Polynomial.X + Polynomial.C 2)
    fun p j hj ↦ by
      rw [hinv p j hj]
      simp only [encSt, PaperLib.Computability.encPair_apply, List.length_append, len_frameBits,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h12 := hlen_inv p (p.2.take j); have htk := len_eSys_take_le p.2 j
      have hleP : (eSys p.2).length ≤ (encLPIn p).length := by
        simp [encLPIn, PaperLib.Computability.encPair_apply]
      omega
  exact ofEnc (hiter.comp hsndR) fun p ↦ by
    have hfull := hinv p p.2.length le_rfl; rw [List.take_length] at hfull
    dsimp only [Function.comp_apply, id_eq]; rw [hfull, hsndR_eq]; rfl
private lemma ptEncEqsAugZero : PT encLPIn encodeBinaryNatList (fun p ↦ encEqsAugZero p.1 p.2) := by
  have hent : PT (PL encLPIn U1) encodeBinaryNat
      (fun q ↦ if q.2 % (q.1.1 + 1) < q.1.1 then
        intToNatCode ((q.1.2.getD (q.2 / (q.1.1 + 1)) default).coeffs.getD (q.2 % (q.1.1 + 1)) 0)
        else intToNatCode 0) := by
    have hq1 : PT (PL encLPIn U1) encLPIn Prod.fst := pfst
    have hn1 := padd (hq1.comp ptLPFst) (pconst 1)
    have hc := ((hq1.comp ptLPSnd).prodMk (pdiv psnd hn1)).comp (csList_getD eIneq default)
    have hv := ((hc.comp pIneqCoeffs).prodMk (pmod psnd hn1)).comp (csList_getD eZ 0)
    exact (pite (plt (pmod psnd hn1) (hq1.comp ptLPFst)) (hv.comp pZToCode)
      (pconst (eb := encodeBinaryNat) (intToNatCode 0))).of_eq fun _ ↦ by
        simp only [Function.comp_apply, decide_eq_true_eq]
  exact computableInPolyTime_build_binNatList (pmul ptLPLen (padd ptLPFst (pconst 1))) hent
private lemma ptRowsRank : PT encLPIn encUnary (fun p ↦ rowsRank p.1 p.2) := by
  have hrun :=
    ((ptLPLen.prodMk ptLPFst).prodMk ptEncEqsAugZero).comp computableInPolyTime_bareissRun
  exact (((ptLPLen.prodMk ptLPFst).prodMk hrun).comp
    computableInPolyTime_bareissRank_unary).comp ptU1ToUnary
private lemma ptSelectIndepRows : PT encLPIn eSys (fun p ↦ selectIndepRows p.1 p.2) := by
  obtain ⟨rankR, hrankR, hrankR_eq⟩ := exists_total_raw ptRowsRank
  obtain ⟨lenR, hlenR, hlenR_eq⟩ := exists_total_raw ((csList_length eIneq).comp ptU1ToUnary)
  let step (q : ((ℕ × List Ineq) × ℕ) × List Bool) : List Bool :=
    let candW := q.2 ++ frameBits (eIneq (q.1.1.2.getD q.1.2 default))
    if (lenR q.2).length < (rankR (frameBits (encUnary q.1.1.1) ++ candW)).length then candW
    else q.2
  have hstep : PT (PL (PL encLPIn U1) RawB) RawB step := by
    have hq1 : PT (PL (PL encLPIn U1) RawB) encLPIn (fun q ↦ q.1.1) := pfst.comp pfst
    have hc := ((hq1.comp ptLPSnd).prodMk (pfst.comp psnd)).comp (csList_getD eIneq default)
    have hcand := papp psnd ((ptToRaw hc).comp ptFrameBits)
    have harg := papp ((ptToRaw (hq1.comp (ptPairFst encUnary eSys))).comp ptFrameBits) hcand
    exact (pite (plt (plen (psnd.comp hlenR)) (plen (harg.comp hrankR))) hcand psnd).of_eq
      fun _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq, step]
  have hinv : ∀ p j, j ≤ p.2.length →
      iterUnary step (fun _ ↦ eSys []) p j = eSys ((p.2.take j).foldl (selStep p.1) []) := by
    intro p j hj; induction j with | zero => rw [iterUnary_zero]; simp | succ j ih =>
      rw [iterUnary_succ, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (p.2.take j).foldl (selStep p.1) []; dsimp only [step, selStep]
      have hget : p.2.getD j default = p.2[j] := List.getD_eq_getElem _ _ (by omega)
      have hcand : eSys acc ++ frameBits (eIneq p.2[j]) = eSys (acc ++ [p.2[j]]) := by
        rw [eSys, LPFeasibility.encSystem, csList_append_eq]
        simp [PaperLib.Computability.encList_cons]
      have hlen_eq : (lenR (eSys acc)).length = acc.length := by
        rw [hlenR_eq acc]; simp [PaperLib.Computability.encUnary_apply]
      have hrk_eq : (rankR (frameBits (encUnary p.1) ++ eSys (acc ++ [p.2[j]]))).length =
          rowsRank p.1 (acc ++ [p.2[j]]) := by
        have h1 := hrankR_eq (p.1, acc ++ [p.2[j]])
        simp only [PaperLib.Computability.encPair_apply] at h1
        rw [h1]; simp [PaperLib.Computability.encUnary_apply]
      rw [hget, hcand, hlen_eq, hrk_eq]; split_ifs <;> rfl
  have hlen_sub : ∀ (p : ℕ × List Ineq) (l : List Ineq),
      (eSys (l.foldl (selStep p.1) [])).length ≤ (eSys l).length := fun p l ↦ by
    induction l using List.reverseRecOn with | nil => simp | append_singleton l c ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have happ := len_eSys_app1 l c; dsimp only [selStep]; split_ifs
      · rw [len_eSys_app1]; omega
      · omega
  have hiter := ptLPLen.iterate_unary (pconst (eSys [])) hstep Polynomial.X fun p j hj ↦ by
    rw [hinv p j hj, Polynomial.eval_X]
    have hleP : (eSys p.2).length ≤ (encLPIn p).length := by
      simp [encLPIn, PaperLib.Computability.encPair_apply]
    exact (hlen_sub p (p.2.take j)).trans ((len_eSys_take_le p.2 j).trans hleP)
  exact ofEnc hiter fun p ↦ by
    have hfull := hinv p p.2.length le_rfl; rw [List.take_length] at hfull; exact hfull.symm
private lemma ptAbsDetSquare {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} {fAug : α → List ℕ} (hn : PT ea U1 fn) (hAug : PT ea encodeBinaryNatList fAug) :
    PT ea encodeBinaryNat (fun x ↦ absDetSquare (fn x) (fAug x)) := by
  have hs := ((hn.prodMk hn).prodMk hAug).comp computableInPolyTime_bareissRun
  have hrk := ((hn.prodMk hn).prodMk hs).comp computableInPolyTime_bareissRank_unary
  exact (pite (peq hrk hn) (hs.comp computableInPolyTime_bareissDetAbs)
    (pconst (eb := encodeBinaryNat) 0)).of_eq fun _ ↦ by simp [absDetSquare]
private lemma ptBareissSolveUniquePrefix {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fk fn : α → ℕ} {feqs : α → List Ineq}
    (hk : PT ea U1 fk) (hn : PT ea U1 fn) (heqs : PT ea eSys feqs) :
    PT ea (rList rRat) (fun x ↦ bareissSolveUniquePrefix (fk x) (fn x) (feqs x)) := by
  have hnE : PT ea encUnary fn := hn.comp ptU1ToUnary
  have hR : PT ea eSys (fun x ↦ selectIndepRows (fn x) (feqs x)) :=
    (ptPairMk hnE heqs).comp ptSelectIndepRows
  have hD_aug : PT ea encodeBinaryNatList
      (fun x ↦ encEqsAugZero (fn x) (selectIndepRows (fn x) (feqs x))) :=
    (ptPairMk hnE hR).comp ptEncEqsAugZero
  have hD : PT ea encodeBinaryNat
      (fun x ↦ absDetSquare (fn x) (encEqsAugZero (fn x) (selectIndepRows (fn x) (feqs x)))) :=
    ptAbsDetSquare hn hD_aug
  have hcol : ∀ addCol : Bool, PT (PL ea U1) encodeBinaryNatList
      (fun q ↦ encSquareCol (fn q.1) (selectIndepRows (fn q.1) (feqs q.1)) q.2 addCol) :=
    fun addCol ↦ by
      have hn' : PT (PL ea U1) U1 (fun q ↦ fn q.1) := pfst.comp hn
      have hent : PT (PL (PL ea U1) U1) encodeBinaryNat
          (fun r ↦ let n := fn r.1.1; let R := selectIndepRows n (feqs r.1.1)
            let i := r.2 / (n + 1); let k := r.2 % (n + 1); let c := R.getD i default
            if k < n then
              if k = r.1.2 then
                intToNatCode (if addCol then c.bound + c.coeffs.getD r.1.2 0 else c.bound)
              else intToNatCode (c.coeffs.getD k 0)
            else intToNatCode 0) := by
        have hn'' : PT (PL (PL ea U1) U1) U1 (fun r ↦ fn r.1.1) := pfst.comp hn'
        have hn1 := padd hn'' (pconst 1)
        have hR'' : PT (PL (PL ea U1) U1) eSys
            (fun r ↦ selectIndepRows (fn r.1.1) (feqs r.1.1)) := pfst.comp (pfst.comp hR)
        have hc := (hR''.prodMk (pdiv psnd hn1)).comp (csList_getD eIneq default)
        have hcj := ((hc.comp pIneqCoeffs).prodMk (pfst.comp psnd)).comp (csList_getD eZ 0)
        have hck := ((hc.comp pIneqCoeffs).prodMk (pmod psnd hn1)).comp (csList_getD eZ 0)
        have hvalJ : PT (PL (PL ea U1) U1) encodeBinaryNat
            (fun r ↦ intToNatCode (if addCol then
              ((selectIndepRows (fn r.1.1) (feqs r.1.1)).getD (r.2 / (fn r.1.1 + 1)) default).bound
                + ((selectIndepRows (fn r.1.1) (feqs r.1.1)).getD
                  (r.2 / (fn r.1.1 + 1)) default).coeffs.getD r.1.2 0
              else ((selectIndepRows (fn r.1.1) (feqs r.1.1)).getD
                (r.2 / (fn r.1.1 + 1)) default).bound)) := by
          cases addCol
          · exact (hc.comp pIneqBound).comp pZToCode
          · exact (((hc.comp pIneqBound).prodMk hcj).comp pAddZ).comp pZToCode
        exact (pite (plt (pmod psnd hn1) hn'') (pite (peq (pmod psnd hn1) (pfst.comp psnd))
          hvalJ (hck.comp pZToCode)) (pconst (eb := encodeBinaryNat) (intToNatCode 0))).of_eq
          fun _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq]
      exact computableInPolyTime_build_binNatList (pmul hn' (padd hn' (pconst 1))) hent
  have hN := ptAbsDetSquare (pfst.comp hn) (hcol false)
  have hM := ptAbsDetSquare (pfst.comp hn) (hcol true)
  have hD' : PT (PL ea U1) encodeBinaryNat (fun q ↦ absDetSquare (fn q.1)
      (encEqsAugZero (fn q.1) (selectIndepRows (fn q.1) (feqs q.1)))) := pfst.comp hD
  have hPos := (hM.prodMk ((hN.prodMk hD').comp computableInPolyTime_add_nat_binary)).comp
    computableInPolyTime_eq_nat_binary
  exact (ptRListBuildRange hk (ptSignedRatOfNatDiv hPos hN hD')).of_eq fun _ ↦ by
    simp only [bareissSolveUniquePrefix, Function.comp_apply, decide_eq_true_eq]
private lemma lpSolveFeasible_take_eq {k n : ℕ} (hkn : k ≤ n) (C : List Ineq) :
    (lpSolveFeasible n C).map (List.take k) =
      if n = 0 then if lpFeasible 0 C then some [] else none
      else if lpFeasible n C then
        some (bareissSolveUniquePrefix k n
          (tightenLoop n (C ++ boxConstraints n (2 ^ solExp n C.length (maxCoeffBits n C)))).2)
      else none := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [lpSolveFeasible_zero, ↓reduceIte]; cases lpFeasible 0 C <;> simp
  · simp only [hn0, ↓reduceIte, lpSolveFeasible_of_ne_zero hn0]; cases hf : lpFeasible n C; · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set eqs := (tightenLoop n (C ++ boxConstraints n
        (2 ^ solExp n C.length (maxCoeffBits n C)))).2
      obtain ⟨xStar, hxStar, huniq⟩ := tightenLoop_eqs_unique hf
      obtain ⟨hsol_sound, hsol_none⟩ := ratSolve_spec (eqsToLinearSystem n eqs)
      have hmat_eq : (eqsToLinearSystem n eqs).matrix.toMatrix =
          (LPFeasibility.matrix eqs n).map (Int.cast : ℤ → ℚ) := by
        ext i j; have hi : i.val < eqs.length := i.isLt; have hj : j.val < n := j.isLt
        change ((eqs.map fun c ↦ (List.range n).map fun j ↦ (c.coeffs.getD j 0 : ℚ)).getD i.val
            []).getD j.val 0 = (eqs[i.val].coeffs.getD j.val 0 : ℚ)
        rw [List.getD_eq_getElem (eqs.map _) [] (by simp [hi]), List.getElem_map,
          List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_map, List.getElem_range]
      have hrhs_eq : (fun i : Fin (eqsToLinearSystem n eqs).matrix.rows ↦
          (eqsToLinearSystem n eqs).rhs.getD i.val 0) =
          fun i : Fin eqs.length ↦ (LPFeasibility.rhs eqs i : ℚ) := by
        ext i; simp only [eqsToLinearSystem, LPFeasibility.rhs]
        rw [List.getD_eq_getElem _ _ (by simpa [eqsToLinearSystem] using i.isLt),
          List.getElem_map]
      cases hrs : (ratSolve (eqsToLinearSystem n eqs)).solution with
      | none => exact (hsol_none hrs ⟨xStar, by rwa [hmat_eq, hrhs_eq]⟩).elim
      | some xSol =>
          obtain ⟨hxLen, hxEq⟩ := hsol_sound xSol hrs; rw [hmat_eq, hrhs_eq] at hxEq
          have hxVec : (fun j : Fin n ↦ xSol.getD j.val 0) = xStar := huniq _ hxEq
          have hxLen' : xSol.length = n := hxLen
          have hxEqL : xSol = (List.finRange n).map xStar := List.ext_getElem (by simp [hxLen'])
            fun j hj _ ↦ by
              have h1 := congr_fun hxVec ⟨j, hxLen' ▸ hj⟩
              rw [List.getD_eq_getElem _ _ hj] at h1; simpa using h1
          rw [Option.map_some, hxEqL, bareissSolveUniquePrefix_eq hkn huniq hxStar]

/-- **Exact rational LP feasible-point solver `lpSolveFeasible` is computable in polynomial time**.
-/
theorem computableInPolyTime_lpSolveFeasible :
    MultiTapePolyTime (fun p : ℕ × List LinearInequality ↦ lpSolveFeasible p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem)
      (RationalEllipsoid.encOption (RationalEllipsoid.encList RationalEllipsoid.encRat)) := by
  have hfeas : PT encLPIn encodeBool (fun p ↦ lpFeasible p.1 p.2) :=
    computableInPolyTime_lpFeasible.comp instHasCslibEncodingBool.of_cslib
  have hboxC := csList_append eIneq ptLPSnd (ptBoxConstraints ptLPFst ptSolExp)
  have heqs := (ptPairMk (ptPairFst encUnary eSys) hboxC).comp ptTightenLoopEqs
  have hsol := ptBareissSolveUniquePrefix ptLPFst ptLPFst heqs
  refine (pite (peq ptLPFst (pconst 0))
    (ptROptionIte hfeas (pconst (eb := rList rRat) ([] : List ℚ)))
    (ptROptionIte hfeas hsol)).of_eq fun p ↦ ?_
  have hmap := lpSolveFeasible_take_eq (le_refl p.1) p.2
  have htake_id : (lpSolveFeasible p.1 p.2).map (List.take p.1) = lpSolveFeasible p.1 p.2 := by
    cases h : lpSolveFeasible p.1 p.2 with | none => rfl | some x =>
      simp [((lpSolveFeasible_spec p.1 p.2).1 x h).1]
  rw [htake_id] at hmap; rw [hmap]; by_cases hn0 : p.1 = 0 <;> simp [hn0]

private lemma ptPrimalDualSystem :
    PT (encPair encLPIn (encList eZ)) eSys (fun p ↦ primalDualSystem p.1.1 p.1.2 p.2) := by
  let encP := encPair encLPIn (encList eZ); have h1 := ptPairFst encLPIn (encList eZ)
  have hn : PT encP U1 (fun p ↦ p.1.1) := h1.comp ptLPFst
  have hC : PT encP eSys (fun p ↦ p.1.2) := h1.comp ptLPSnd
  have hobj : PT encP (encList eZ) (fun p ↦ p.2) := ptPairSnd encLPIn (encList eZ)
  have hm : PT encP U1 (fun p ↦ p.1.2.length) := hC.comp (csList_length eIneq)
  have hprim : PT encP eSys (fun p ↦ p.1.2.map fun c ↦
      ⟨(List.range p.1.1).map fun j ↦ c.coeffs.getD j 0, c.bound⟩) := by
    have hc := ((pfst.comp hC).prodMk psnd).comp (csList_getD eIneq default)
    have hcs := csList_build eZ (pfst.comp hn)
      (((pfst.comp (hc.comp pIneqCoeffs)).prodMk psnd).comp (csList_getD eZ 0))
    exact (csList_build eIneq hm (pIneqMk hcs (hc.comp pIneqBound))).of_eq fun p ↦
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < p.1.2.length)]
  have hnonneg : PT encP eSys (fun p ↦ (List.range p.1.2.length).map fun i ↦
      ⟨unitRow (p.1.1 + p.1.2.length) (p.1.1 + i) (-1), 0⟩) := by
    have hcell : PT (PL (PL encP U1) U1) eZ
        (fun r ↦ if r.2 = r.1.1.1.1 + r.1.2 then (-1 : ℤ) else 0) :=
      (pite (peq psnd (padd (pfst.comp (pfst.comp hn)) (pfst.comp psnd)))
        (pconst (-1 : ℤ)) (pconst (0 : ℤ))).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]
    exact csList_build eIneq hm (pIneqMk ((csList_build eZ (padd (pfst.comp hn) (pfst.comp hm))
      hcell).of_eq fun _ ↦ rfl) (pconst (0 : ℤ)))
  have hdualEq : PT encP eSys (fun p ↦ (List.range p.1.1).flatMap fun j ↦
      [⟨List.replicate p.1.1 0 ++ p.1.2.map fun c ↦ c.coeffs.getD j 0, -(p.2.getD j 0)⟩,
       ⟨List.replicate p.1.1 0 ++ p.1.2.map fun c ↦ -(c.coeffs.getD j 0), p.2.getD j 0⟩]) := by
    have hzeros : PT (PL encP U1) (encList eZ) (fun q ↦ List.replicate q.1.1.1 (0 : ℤ)) :=
      (csList_build eZ (pfst.comp hn) (pconst (0 : ℤ))).of_eq fun _ ↦ by simp
    have hcol : PT (PL encP U1) (encList eZ) (fun q ↦ q.1.1.2.map fun c ↦
        if q.2 % 2 = 0 then c.coeffs.getD (q.2 / 2) 0 else -(c.coeffs.getD (q.2 / 2) 0)) := by
      have hq1 : PT (PL (PL encP U1) U1) encP (fun r ↦ r.1.1) := pfst.comp pfst
      have hc := ((hq1.comp hC).prodMk psnd).comp (csList_getD eIneq default)
      have hv := ((hc.comp pIneqCoeffs).prodMk (pdiv (pfst.comp psnd) (pconst 2))).comp
        (csList_getD eZ 0)
      exact (csList_build eZ (pfst.comp hm)
        (pite (peq (pmod (pfst.comp psnd) (pconst 2)) (pconst 0)) hv (hv.comp pNegZ))).of_eq
        fun q ↦ List.ext_getElem (by simp) fun i hi _ ↦ by
          simp [List.getElem?_eq_getElem (by simpa using hi : i < q.1.1.2.length)]
    have hobjJ := ((pfst.comp hobj).prodMk (pdiv psnd (pconst 2))).comp (csList_getD eZ 0)
    have hbd : PT (PL encP U1) eZ
        (fun q ↦ if q.2 % 2 = 0 then -(q.1.2.getD (q.2 / 2) 0) else q.1.2.getD (q.2 / 2) 0) :=
      (pite (peq (pmod psnd (pconst 2)) (pconst 0)) (hobjJ.comp pNegZ) hobjJ).of_eq
        fun _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq]
    exact (csList_build eIneq (pmul (pconst 2) hn)
      (pIneqMk (csList_append eZ hzeros hcol) hbd)).of_eq fun p ↦ by
      have := flatMap_pair_eq_map_two_mul
        (fun j ↦ LinearInequality.mk (List.replicate p.1.1 0 ++ p.1.2.map fun c ↦ c.coeffs.getD j 0)
          (-(p.2.getD j 0)))
        (fun j ↦ LinearInequality.mk
          (List.replicate p.1.1 0 ++ p.1.2.map fun c ↦ -(c.coeffs.getD j 0)) (p.2.getD j 0)) p.1.1
      refine Eq.trans ?_ this.symm; refine List.map_congr_left fun idx _ ↦ ?_
      dsimp only; split_ifs <;> rfl
  have hgap : PT encP eSys (fun p ↦
      [⟨((List.range p.1.1).map fun j ↦ p.2.getD j 0) ++ p.1.2.map fun c ↦ c.bound, 0⟩]) := by
    have hobjR := csList_build eZ hn (((pfst.comp hobj).prodMk psnd).comp (csList_getD eZ 0))
    have hbds : PT encP (encList eZ) (fun p ↦ p.1.2.map fun c ↦ c.bound) :=
      (csList_build eZ hm ((((pfst.comp hC).prodMk psnd).comp
        (csList_getD eIneq default)).comp pIneqBound)).of_eq fun p ↦
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp [List.getElem?_eq_getElem (by simpa using hi : i < p.1.2.length)]
    exact (csList_build eIneq (pconst 1)
      (pfst.comp (pIneqMk (csList_append eZ hobjR hbds) (pconst (0 : ℤ))))).of_eq fun _ ↦ by simp
  exact (csList_append eIneq
    (csList_append eIneq (csList_append eIneq hprim hnonneg) hdualEq) hgap).of_eq fun _ ↦ rfl

/-- **Exact rational LP minimizer `lpMinimize` is computable in polynomial time**. -/
theorem computableInPolyTime_lpMinimize :
    MultiTapePolyTime
      (fun p : (ℕ × List LinearInequality) × List ℤ ↦ lpMinimize p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary LPFeasibility.encSystem) (encList encSignedInt))
      (RationalEllipsoid.encOption (RationalEllipsoid.encList RationalEllipsoid.encRat)) := by
  let encP := encPair encLPIn (encList eZ); have h1 := ptPairFst encLPIn (encList eZ)
  have hn : PT encP U1 (fun p ↦ p.1.1) := h1.comp ptLPFst
  have hm : PT encP U1 (fun p ↦ p.1.2.length) := (h1.comp ptLPSnd).comp (csList_length eIneq)
  have hnm := padd hn hm; have hnmE := hnm.comp ptU1ToUnary
  have hpd := ptPrimalDualSystem; have hpdIn := ptPairMk hnmE hpd
  have hfeas := (hpdIn.comp computableInPolyTime_lpFeasible).comp instHasCslibEncodingBool.of_cslib
  have hboxC := csList_append eIneq hpd (ptBoxConstraints hnm (hpdIn.comp ptSolExp))
  have heqs := (ptPairMk hnmE hboxC).comp ptTightenLoopEqs
  have hsol := ptBareissSolveUniquePrefix hn hnm heqs
  refine (pite (peq hnm (pconst 0)) (ptROptionIte hfeas (pconst (eb := rList rRat) ([] : List ℚ)))
    (ptROptionIte hfeas hsol)).of_eq fun p ↦ ?_
  rw [lpMinimize_eq_map, lpSolveFeasible_take_eq (Nat.le_add_right p.1.1 p.1.2.length)]
  dsimp only [Function.comp_apply, id_eq]; by_cases h0 : p.1.1 + p.1.2.length = 0
  · have h1' : p.1.1 = 0 := by omega
    have h2' : p.1.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h1', h2']
  · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact h0), ite_eq_right h0]

end PaperLib.Optimization.EllipsoidLP
