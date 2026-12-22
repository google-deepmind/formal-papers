module

public import PaperLib.Computability.CountingComplexity.Basic
public import PaperLib.Computability.CountingComplexity.CircuitCompile
public import PaperLib.Computability.CountingComplexity.Parsimonious3DM

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum

/-!
# Parsimonious Cook--Levin Theorem (`#P → #CircuitSAT → Covering #3DM`)

Proves polynomial-time computability of the straight-line micro-machine circuit compiler
(`computableInPolyTime_microSimCircuit`) and combines it with the parsimonious reduction chain
`#CircuitSAT → #1-in-3SAT → Covering #3DM` to establish the parsimonious Cook--Levin completeness
theorems for `#CircuitSAT`, `#3DM`, and covering `#3DM`.

## Main declarations

- **Polynomial-time circuit compilation**: `computableInPolyTime_microSimCircuit`.
- **Parsimonious Cook--Levin theorems**: `inSharpP_parsimoniousReducible_circuitSAT`,
  `inSharpP_parsimoniousReducible_threeDM`, `inSharpP_parsimoniousReducible_covering_threeDM`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

namespace Computability

open Turing

/-! ### Section 1: Polynomial-Time Compilation of `microSimCircuit` -/

section PolyTimeCompile

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma petok {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryToken (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryToken

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pboolToNat [Finite αΓ] {f : α → Bool} (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ cond (f x) 1 0) :=
  (ComputableInPolyTime.ite hf (pconst (eb := unaryUnit) 1) (pconst (eb := unaryUnit) 0)).of_eq
    fun x ↦ by cases f x <;> rfl

private lemma pof_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma pevalPoly_unary (q : Polynomial ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ q.eval n) :=
  (computableInPolyTime_evalPoly_unary unaryUnit q).of_eq fun _ ↦ by simp

private lemma pflatMap_const_list [Finite αΓ] {γ : Type*} (L : List γ) (f : γ → α → List Bool)
    (hf : ∀ c ∈ L, ComputableInPolyTime ea (id : List Bool → List Bool) (f c)) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ L.flatMap fun c ↦ f c x) := by
  induction L with
  | nil => exact (pconst (eb := (id : List Bool → List Bool)) []).of_eq fun _ ↦ rfl
  | cons a as ih =>
    exact (papp (hf a (List.mem_cons_self ..))
      (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))).of_eq fun _ ↦ rfl

private lemma psubstWireTok [Finite αΓ] {inArity g : ℕ}
    {base : α → ℕ} {inTag inIdx : Fin inArity → α → ℕ}
    (hbase : ComputableInPolyTime ea unaryUnit base)
    (hinTag : ∀ i, ComputableInPolyTime ea unaryUnit (inTag i))
    (hinIdx : ∀ i, ComputableInPolyTime ea unaryUnit (inIdx i))
    (w : BooleanCircuit.Wire (Fin inArity) g) :
    ComputableInPolyTime ea unaryUnit
        (fun x ↦ (CircuitTemplate.substWireTok (base x) (fun i ↦ (inTag i x, inIdx i x)) w).1) ∧
    ComputableInPolyTime ea unaryUnit
        (fun x ↦ (CircuitTemplate.substWireTok (base x) (fun i ↦ (inTag i x, inIdx i x)) w).2) := by
  cases w with
  | const b => exact ⟨pconst 0, pconst (cond b 1 0)⟩
  | input i => exact ⟨hinTag i, hinIdx i⟩
  | gate j => exact ⟨pconst 2, padd hbase (pconst j.val)⟩

private lemma pencodeTemplateBits [Finite αΓ] {inArity outArity : ℕ}
    (T : CircuitTemplate inArity outArity) {base : α → ℕ} {inTag inIdx : Fin inArity → α → ℕ}
    (hbase : ComputableInPolyTime ea unaryUnit base)
    (hinTag : ∀ i, ComputableInPolyTime ea unaryUnit (inTag i))
    (hinIdx : ∀ i, ComputableInPolyTime ea unaryUnit (inIdx i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ T.encodeBits (base x) (fun i ↦ (inTag i x, inIdx i x))) := by
  refine pflatMap_const_list (List.finRange (T.coreSize + outArity)) _ fun g _ ↦ ?_
  cases hgt : T.gates g with
  | compl w =>
    obtain ⟨ht, hi⟩ := psubstWireTok hbase hinTag hinIdx w
    exact (papp (papp (papp (papp (pconst (encodeUnaryToken 0)) (petok ht)) (petok hi))
      (pconst (encodeUnaryToken 0))) (pconst (encodeUnaryToken 0))).of_eq fun _ ↦ rfl
  | inf w₁ w₂ =>
    obtain ⟨ht1, hi1⟩ := psubstWireTok hbase hinTag hinIdx w₁
    obtain ⟨ht2, hi2⟩ := psubstWireTok hbase hinTag hinIdx w₂
    exact (papp (papp (papp (papp (pconst (encodeUnaryToken 1)) (petok ht1)) (petok hi1))
      (petok ht2)) (petok hi2)).of_eq fun _ ↦ rfl
  | sup w₁ w₂ =>
    obtain ⟨ht1, hi1⟩ := psubstWireTok hbase hinTag hinIdx w₁
    obtain ⟨ht2, hi2⟩ := psubstWireTok hbase hinTag hinIdx w₂
    exact (papp (papp (papp (papp (pconst (encodeUnaryToken 2)) (petok ht1)) (petok hi1))
      (petok ht2)) (petok hi2)).of_eq fun _ ↦ rfl

private lemma list_range_flatMap_add {γ : Type*} (a b : ℕ) (f : ℕ → List γ) :
    (List.range (a + b)).flatMap f =
      (List.range a).flatMap f ++ (List.range b).flatMap (fun i ↦ f (a + i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.flatMap_append, ih,
      List.range_succ, List.flatMap_append, List.append_assoc]
    simp

private lemma list_range_flatMap_mul {γ : Type*} (a b : ℕ) (f : ℕ → List γ) :
    (List.range (a * b)).flatMap f =
      (List.range a).flatMap fun i ↦ (List.range b).flatMap fun j ↦ f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_one_mul, list_range_flatMap_add, ih, List.range_succ, List.flatMap_append]
    simp

private lemma list_finRange_flatMap_eq_range {γ : Type*} (n : ℕ) (f : Fin n → List γ)
    (g : ℕ → List γ) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

/-- Polynomial-time computability of the straight-line micro-machine circuit compiler
`microSimCircuit` when witness length `qPoly` and time bound `tPoly` are polynomials in the
input length. -/
public theorem computableInPolyTime_microSimCircuit [Finite αΓ]
    {tm : FinTM2} (M : MicroCompiled tm) (toSym : αΓ → Fin M.C)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool)
    (qPoly tPoly : Polynomial ℕ) :
    ComputableInPolyTime ea encodeCircuitSAT fun x ↦
      let n := (ea x).length; let q := qPoly.eval n; let T := M.maxDepth * tPoly.eval (n + q)
      microSimCircuit M inZero inOne isAcceptSym ((ea x).map toSym) q T := by
  let nFn (x : α) : ℕ := (ea x).length
  let qFn (x : α) : ℕ := qPoly.eval (nFn x)
  let TFn (x : α) : ℕ := M.maxDepth * tPoly.eval (nFn x + qFn x)
  let SFn (x : α) : ℕ := nFn x + qFn x + TFn x + 1
  have hn : ComputableInPolyTime ea unaryUnit nFn := computableInPolyTime_length ea
  have hq : ComputableInPolyTime ea unaryUnit qFn := hn.comp (pevalPoly_unary qPoly)
  have hT : ComputableInPolyTime ea unaryUnit TFn :=
    pmul (pconst M.maxDepth) ((padd hn hq).comp (pevalPoly_unary tPoly))
  have hS : ComputableInPolyTime ea unaryUnit SFn := padd (padd (padd hn hq) hT) (pconst 1)
  have hstepSz : ComputableInPolyTime ea unaryUnit (fun x ↦ M.stepSz (SFn x)) :=
    padd (pconst M.ctrlSz) (pmul (pconst M.nK) (pmul hS (pconst M.cellSz)))
  have haccBase : ComputableInPolyTime ea unaryUnit (fun x ↦ M.stepBase (qFn x) (SFn x) (TFn x)) :=
    padd hq (pmul hT hstepSz)
  have htotSz : ComputableInPolyTime ea unaryUnit (fun x ↦ M.totalSz (qFn x) (TFn x) (SFn x)) :=
    padd haccBase (pconst M.acceptSz)
  have hsymBits (b : Fin M.bSym) :
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map fun c ↦ M.encodeSym (some (toSym c)) b) :=
    (computableInPolyTime_map (fun c : αΓ ↦ M.encodeSym (some (toSym c)) b)).reencode
      fun _ ↦ rfl
  have hctrlTok : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      {fx : γ → α} {ft : γ → ℕ} (hfx : ComputableInPolyTime eg ea fx)
      (hft : ComputableInPolyTime eg unaryUnit ft) (b : Fin M.bCtrl),
      ComputableInPolyTime eg unaryUnit
          (fun y ↦ (wireTokPair (M.ctrlWire (qFn (fx y)) (SFn (fx y)) (ft y) b)).1) ∧
      ComputableInPolyTime eg unaryUnit
          (fun y ↦ (wireTokPair (M.ctrlWire (qFn (fx y)) (SFn (fx y)) (ft y) b)).2) := by
    intro γ γΓ _ eg fx ft hfx hft b
    have hq' := hfx.comp hq; have hss' := hfx.comp hstepSz
    have hbase := padd hq' (pmul (psub hft (pconst 1)) hss')
    refine ⟨(ComputableInPolyTime.ite (peq hft (pconst 0)) (pconst 0) (pconst 2)).of_eq fun y ↦ ?_,
      (ComputableInPolyTime.ite (peq hft (pconst 0))
        (pconst (cond (M.encodeCtrl (some M.pcMain, M.vInit) b) 1 0))
        (padd (padd hbase (pconst M.ctrlCoreSz)) (pconst b.val))).of_eq fun y ↦ ?_⟩
    · cases ft y <;> rfl
    · cases ft y <;> simp [MicroCompiled.stepBase_def]
  have hcellTok : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      {fx : γ → α} {ft fj : γ → ℕ} (hfx : ComputableInPolyTime eg ea fx)
      (hft : ComputableInPolyTime eg unaryUnit ft) (hfj : ComputableInPolyTime eg unaryUnit fj)
      (k : Fin M.nK) (b : Fin M.bSym),
      ComputableInPolyTime eg unaryUnit
          (fun y ↦ (wireTokPair (M.cellWire inZero inOne ((ea (fx y)).map toSym)
            (qFn (fx y)) (SFn (fx y)) (ft y) k (fj y) b)).1) ∧
      ComputableInPolyTime eg unaryUnit
          (fun y ↦ (wireTokPair (M.cellWire inZero inOne ((ea (fx y)).map toSym)
            (qFn (fx y)) (SFn (fx y)) (ft y) k (fj y) b)).2) := by
    intro γ γΓ _ eg fx ft fj hfx hft hfj k b
    have hn' := hfx.comp hn; have hq' := hfx.comp hq; have hS' := hfx.comp hS
    have hss' := hfx.comp hstepSz
    have hbase := padd hq' (pmul (psub hft (pconst 1)) hss')
    have hcBase := padd (padd hbase (pconst M.ctrlSz))
      (pmul (padd (pmul (pconst k.val) hS') hfj) (pconst M.cellSz))
    have hbit := pboolToNat (pgetD (hfx.comp (hsymBits b)) hfj)
    let hnone : ℕ := cond (M.encodeSym none b) 1 0
    have hwTag : ComputableInPolyTime eg unaryUnit (fun _ ↦
        match M.encodeSym (some inZero) b, M.encodeSym (some inOne) b with
        | false, false | true, true => 0 | false, true => 1 | true, false => 2) := pconst _
    have hwIdx : ComputableInPolyTime eg unaryUnit (fun y ↦
        match M.encodeSym (some inZero) b, M.encodeSym (some inOne) b with
        | false, false => 0 | true, true => 1
        | false, true | true, false => fj y - nFn (fx y)) := by
      cases M.encodeSym (some inZero) b <;> cases M.encodeSym (some inOne) b
      · exact pconst 0
      · exact psub hfj hn'
      · exact psub hfj hn'
      · exact pconst 1
    have ht0Tag : ComputableInPolyTime eg unaryUnit (fun y ↦
        (wireTokPair (M.cellWire inZero inOne ((ea (fx y)).map toSym)
          (qFn (fx y)) (SFn (fx y)) 0 k (fj y) b)).1) := by
      by_cases hk : k = M.eK tm.k₀
      · refine (ComputableInPolyTime.ite (plt hfj hn') (pconst 0)
          (ComputableInPolyTime.ite (plt hfj (padd hn' hq')) hwTag (pconst 0))).of_eq fun y ↦ ?_
        dsimp only [Function.comp_apply]
        rw [MicroCompiled.cellWire_zero, ite_eq_left hk]
        by_cases hj1 : fj y < nFn (fx y)
        · have hj1' : fj y < ((ea (fx y)).map toSym).length := by simpa [nFn] using hj1
          rw [dite_eq_left hj1']; simp [hj1]
        · have hj1' : ¬ (fj y < ((ea (fx y)).map toSym).length) := by simpa [nFn] using hj1
          rw [dite_eq_right hj1']
          by_cases hj2 : fj y < nFn (fx y) + qFn (fx y)
          · have hj2' : fj y < ((ea (fx y)).map toSym).length + qFn (fx y) := by
              simpa [nFn] using hj2
            rw [dite_eq_left hj2']
            simp only [hj1, hj2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
              wireTokPair_castLE, MicroCompiled.witBitWire_def]
            cases M.encodeSym (some inZero) b <;> cases M.encodeSym (some inOne) b <;> simp
          · have hj2' : ¬ (fj y < ((ea (fx y)).map toSym).length + qFn (fx y)) := by
              simpa [nFn] using hj2
            rw [dite_eq_right hj2']; simp [hj1, hj2]
      · exact (pconst 0).of_eq fun y ↦ by simp [MicroCompiled.cellWire_zero, hk]
    have ht0Idx : ComputableInPolyTime eg unaryUnit (fun y ↦
        (wireTokPair (M.cellWire inZero inOne ((ea (fx y)).map toSym)
          (qFn (fx y)) (SFn (fx y)) 0 k (fj y) b)).2) := by
      by_cases hk : k = M.eK tm.k₀
      · refine (ComputableInPolyTime.ite (plt hfj hn') hbit
          (ComputableInPolyTime.ite (plt hfj (padd hn' hq')) hwIdx (pconst hnone))).of_eq fun y ↦ ?_
        dsimp only [Function.comp_apply]
        rw [MicroCompiled.cellWire_zero, ite_eq_left hk]
        by_cases hj1 : fj y < nFn (fx y)
        · have hj1' : fj y < ((ea (fx y)).map toSym).length := by simpa [nFn] using hj1
          rw [dite_eq_left hj1']
          simp only [hj1, decide_true, ↓reduceIte, wireTokPair_const]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa [nFn] using hj1)]
          simp
        · have hj1' : ¬ (fj y < ((ea (fx y)).map toSym).length) := by simpa [nFn] using hj1
          rw [dite_eq_right hj1']
          by_cases hj2 : fj y < nFn (fx y) + qFn (fx y)
          · have hj2' : fj y < ((ea (fx y)).map toSym).length + qFn (fx y) := by
              simpa [nFn] using hj2
            rw [dite_eq_left hj2']
            simp only [hj1, hj2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
              wireTokPair_castLE, MicroCompiled.witBitWire_def]
            cases M.encodeSym (some inZero) b <;> cases M.encodeSym (some inOne) b <;>
              simp [nFn]
          · have hj2' : ¬ (fj y < ((ea (fx y)).map toSym).length + qFn (fx y)) := by
              simpa [nFn] using hj2
            rw [dite_eq_right hj2']; simp [hj1, hj2, hnone]
      · exact (pconst hnone).of_eq fun y ↦ by simp [MicroCompiled.cellWire_zero, hk, hnone]
    refine ⟨(ComputableInPolyTime.ite (peq hft (pconst 0)) ht0Tag
        (ComputableInPolyTime.ite (plt hfj hS') (pconst 2) (pconst 0))).of_eq fun y ↦ ?_,
      (ComputableInPolyTime.ite (peq hft (pconst 0)) ht0Idx
        (ComputableInPolyTime.ite (plt hfj hS')
          (padd (padd hcBase (pconst M.cellCoreSz)) (pconst b.val))
          (pconst hnone))).of_eq fun y ↦ ?_⟩
    · cases ft y with
      | zero => rfl
      | succ t' =>
        dsimp only [Function.comp_apply]
        by_cases hj : fj y < SFn (fx y) <;> simp [MicroCompiled.cellWire_succ, hj]
    · cases ft y with
      | zero => rfl
      | succ t' =>
        dsimp only [Function.comp_apply]
        by_cases hj : fj y < SFn (fx y) <;>
          simp [MicroCompiled.cellWire_succ, hj, MicroCompiled.cellBase_def,
            MicroCompiled.stepBase_def, hnone]
  have hHeader : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryToken (qFn x) ++ encodeUnaryToken (M.totalSz (qFn x) (TFn x) (SFn x)) ++
        encodeUnaryToken 2 ++
        encodeUnaryToken (M.stepBase (qFn x) (SFn x) (TFn x) + M.acceptCoreSz)) :=
    papp (papp (papp (petok hq) (petok htotSz)) (pconst (encodeUnaryToken 2)))
      (petok (padd haccBase (pconst M.acceptCoreSz)))
  have hInit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (qFn x)).flatMap fun i ↦
        encodeUnaryToken 0 ++ encodeUnaryToken 1 ++ encodeUnaryToken i ++
          encodeUnaryToken 0 ++ encodeUnaryToken 0) :=
    hq.build_flatMap_bool
      (papp (papp (papp (papp (pconst (encodeUnaryToken 0)) (pconst (encodeUnaryToken 1)))
        (petok psnd)) (pconst (encodeUnaryToken 0))) (pconst (encodeUnaryToken 0)))
  let encT := encodeProdList ea unaryUnit
  have hCtrlBlock : ComputableInPolyTime encT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ M.ctrlTemplate.encodeBits (M.stepBase (qFn p.1) (SFn p.1) p.2)
        (fun i ↦ wireTokPair (M.ctrlInWires inZero inOne ((ea p.1).map toSym)
          (qFn p.1) (SFn p.1) p.2 i))) := by
    refine pencodeTemplateBits M.ctrlTemplate
      (padd (pfst.comp hq) (pmul psnd (pfst.comp hstepSz)))
      (fun i ↦ ?_) (fun i ↦ ?_)
    · by_cases hi : i.val < M.bCtrl
      · exact (hctrlTok pfst psnd ⟨i.val, hi⟩).1.of_eq fun p ↦ by
          exact congrArg Prod.fst (congrArg wireTokPair
            (by rw [MicroCompiled.ctrlInWires_def, dite_eq_left hi])).symm
      · exact (hcellTok pfst psnd (pconst 0) _ _).1.of_eq fun p ↦ by
          exact congrArg Prod.fst (congrArg wireTokPair
            (by rw [MicroCompiled.ctrlInWires_def, dite_eq_right hi])).symm
    · by_cases hi : i.val < M.bCtrl
      · exact (hctrlTok pfst psnd ⟨i.val, hi⟩).2.of_eq fun p ↦ by
          exact congrArg Prod.snd (congrArg wireTokPair
            (by rw [MicroCompiled.ctrlInWires_def, dite_eq_left hi])).symm
      · exact (hcellTok pfst psnd (pconst 0) _ _).2.of_eq fun p ↦ by
          exact congrArg Prod.snd (congrArg wireTokPair
            (by rw [MicroCompiled.ctrlInWires_def, dite_eq_right hi])).symm
  let encTJ := encodeProdList encT unaryUnit
  have hCellBlock (k : Fin M.nK) : ComputableInPolyTime encTJ (id : List Bool → List Bool)
      (fun p : (α × ℕ) × ℕ ↦
        (M.cellTemplate k).encodeBits
          (M.cellBase (qFn p.1.1) (SFn p.1.1) p.1.2 k.val p.2)
          (fun i ↦ wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
            (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i))) := by
    have hx' : ComputableInPolyTime encTJ ea (fun p : (α × ℕ) × ℕ ↦ p.1.1) := pfst.comp pfst
    have ht' : ComputableInPolyTime encTJ unaryUnit (fun p : (α × ℕ) × ℕ ↦ p.1.2) := pfst.comp psnd
    have hj' : ComputableInPolyTime encTJ unaryUnit (fun p : (α × ℕ) × ℕ ↦ p.2) := psnd
    have hbase := padd (padd (padd (hx'.comp hq) (pmul ht' (hx'.comp hstepSz))) (pconst M.ctrlSz))
      (pmul (padd (pmul (pconst k.val) (hx'.comp hS)) hj') (pconst M.cellSz))
    refine pencodeTemplateBits (M.cellTemplate k) hbase (fun i ↦ ?_) (fun i ↦ ?_)
    · by_cases h0 : i.val = 0
      · exact (pconst 0).of_eq fun p ↦ by
          have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
              (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) = (0, cond (decide (p.2 = 0)) 1 0) := by
            rw [MicroCompiled.cellInWires_def]; dsimp only
            rw [dite_eq_left h0, wireTokPair_const]
          exact (congrArg Prod.fst hw).symm
      · by_cases h1 : i.val < 1 + M.bCtrl
        · exact (hctrlTok hx' ht' ⟨i.val - 1, by omega⟩).1.of_eq fun p ↦ by
            have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                wireTokPair (M.ctrlWire (qFn p.1.1) (SFn p.1.1) p.1.2 ⟨i.val - 1, by omega⟩) := by
              rw [MicroCompiled.cellInWires_def]; dsimp only
              rw [dite_eq_right h0, dite_eq_left h1, wireTokPair_castLE]
            exact (congrArg Prod.fst hw).symm
        · by_cases h2 : i.val < 1 + M.bCtrl + M.bSym
          · let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl), by omega⟩
            refine (ComputableInPolyTime.ite (peq hj' (pconst 0)) (pconst 0)
              (hcellTok hx' ht' (psub hj' (pconst 1)) k b).1).of_eq fun p ↦ ?_
            by_cases hj0 : p.2 = 0
            · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                  (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) = (0, cond (M.encodeSym none b) 1 0) := by
                rw [MicroCompiled.cellInWires_def]; dsimp only
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, ite_eq_left hj0,
                  wireTokPair_const]
              rw [ite_eq_left (decide_eq_true hj0)]; exact (congrArg Prod.fst hw).symm
            · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                  (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                  wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k (p.2 - 1) b) := by
                rw [MicroCompiled.cellInWires_def]; dsimp only
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, ite_eq_right hj0,
                  wireTokPair_castLE]
              rw [ite_eq_right (by simp [hj0])]; exact (congrArg Prod.fst hw).symm
          · by_cases h3 : i.val < 1 + M.bCtrl + 2 * M.bSym
            · let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + M.bSym), by omega⟩
              exact (hcellTok hx' ht' hj' k b).1.of_eq fun p ↦ by
                have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                      (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 b) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
                    wireTokPair_castLE]
                exact (congrArg Prod.fst hw).symm
            · have hb_lt : i.val - (1 + M.bCtrl + 2 * M.bSym) < M.bSym := by
                have hilt : i.val < M.cellInArity := i.isLt
                have hdef := M.cellInArity_def; omega
              let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + 2 * M.bSym), hb_lt⟩
              refine (ComputableInPolyTime.ite (plt (padd hj' (pconst 1)) (hx'.comp hS))
                (hcellTok hx' ht' (padd hj' (pconst 1)) k b).1 (pconst 0)).of_eq fun p ↦ ?_
              dsimp only [Function.comp_apply]
              by_cases hj1 : p.2 + 1 < SFn p.1.1
              · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                      (qFn p.1.1) (SFn p.1.1) p.1.2 k (p.2 + 1) b) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                    ite_eq_left hj1, wireTokPair_castLE]
                rw [ite_eq_left (decide_eq_true hj1)]; exact (congrArg Prod.fst hw).symm
              · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    (0, cond (M.encodeSym none b) 1 0) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                    ite_eq_right hj1, wireTokPair_const]
                rw [ite_eq_right (by simp [hj1])]; exact (congrArg Prod.fst hw).symm
    · by_cases h0 : i.val = 0
      · exact (pboolToNat (peq hj' (pconst 0))).of_eq fun p ↦ by
          have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
              (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) = (0, cond (decide (p.2 = 0)) 1 0) := by
            rw [MicroCompiled.cellInWires_def]; dsimp only
            rw [dite_eq_left h0, wireTokPair_const]
          exact (congrArg Prod.snd hw).symm
      · by_cases h1 : i.val < 1 + M.bCtrl
        · exact (hctrlTok hx' ht' ⟨i.val - 1, by omega⟩).2.of_eq fun p ↦ by
            have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                wireTokPair (M.ctrlWire (qFn p.1.1) (SFn p.1.1) p.1.2 ⟨i.val - 1, by omega⟩) := by
              rw [MicroCompiled.cellInWires_def]; dsimp only
              rw [dite_eq_right h0, dite_eq_left h1, wireTokPair_castLE]
            exact (congrArg Prod.snd hw).symm
        · by_cases h2 : i.val < 1 + M.bCtrl + M.bSym
          · let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl), by omega⟩
            refine (ComputableInPolyTime.ite (peq hj' (pconst 0))
              (pconst (cond (M.encodeSym none b) 1 0))
              (hcellTok hx' ht' (psub hj' (pconst 1)) k b).2).of_eq fun p ↦ ?_
            by_cases hj0 : p.2 = 0
            · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                  (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) = (0, cond (M.encodeSym none b) 1 0) := by
                rw [MicroCompiled.cellInWires_def]; dsimp only
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, ite_eq_left hj0,
                  wireTokPair_const]
              rw [ite_eq_left (decide_eq_true hj0)]; exact (congrArg Prod.snd hw).symm
            · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                  (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                  wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k (p.2 - 1) b) := by
                rw [MicroCompiled.cellInWires_def]; dsimp only
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, ite_eq_right hj0,
                  wireTokPair_castLE]
              rw [ite_eq_right (by simp [hj0])]; exact (congrArg Prod.snd hw).symm
          · by_cases h3 : i.val < 1 + M.bCtrl + 2 * M.bSym
            · let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + M.bSym), by omega⟩
              exact (hcellTok hx' ht' hj' k b).2.of_eq fun p ↦ by
                have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                      (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 b) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
                    wireTokPair_castLE]
                exact (congrArg Prod.snd hw).symm
            · have hb_lt : i.val - (1 + M.bCtrl + 2 * M.bSym) < M.bSym := by
                have hilt : i.val < M.cellInArity := i.isLt
                have hdef := M.cellInArity_def; omega
              let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + 2 * M.bSym), hb_lt⟩
              refine (ComputableInPolyTime.ite (plt (padd hj' (pconst 1)) (hx'.comp hS))
                (hcellTok hx' ht' (padd hj' (pconst 1)) k b).2
                (pconst (cond (M.encodeSym none b) 1 0))).of_eq fun p ↦ ?_
              dsimp only [Function.comp_apply]
              by_cases hj1 : p.2 + 1 < SFn p.1.1
              · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    wireTokPair (M.cellWire inZero inOne ((ea p.1.1).map toSym)
                      (qFn p.1.1) (SFn p.1.1) p.1.2 k (p.2 + 1) b) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                    ite_eq_left hj1, wireTokPair_castLE]
                rw [ite_eq_left (decide_eq_true hj1)]; exact (congrArg Prod.snd hw).symm
              · have hw : wireTokPair (M.cellInWires inZero inOne ((ea p.1.1).map toSym)
                    (qFn p.1.1) (SFn p.1.1) p.1.2 k p.2 i) =
                    (0, cond (M.encodeSym none b) 1 0) := by
                  rw [MicroCompiled.cellInWires_def]; dsimp only
                  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
                    ite_eq_right hj1, wireTokPair_const]
                rw [ite_eq_right (by simp [hj1])]; exact (congrArg Prod.snd hw).symm
  have hSteps : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (TFn x)).flatMap fun t ↦
        M.ctrlTemplate.encodeBits (M.stepBase (qFn x) (SFn x) t)
          (fun i ↦ wireTokPair (M.ctrlInWires inZero inOne ((ea x).map toSym)
            (qFn x) (SFn x) t i)) ++
        (List.finRange M.nK).flatMap fun k ↦
          (List.range (SFn x)).flatMap fun j ↦
            (M.cellTemplate k).encodeBits (M.cellBase (qFn x) (SFn x) t k.val j)
              (fun i ↦ wireTokPair (M.cellInWires inZero inOne ((ea x).map toSym)
                (qFn x) (SFn x) t k j i))) :=
    hT.build_flatMap_bool (papp hCtrlBlock (pflatMap_const_list (List.finRange M.nK) _
      fun k _ ↦ (pfst.comp hS).build_flatMap_bool (hCellBlock k)))
  have hAccept : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (M.acceptTemplate isAcceptSym).encodeBits
        (M.stepBase (qFn x) (SFn x) (TFn x))
        (fun i ↦ wireTokPair (M.acceptInWires inZero inOne ((ea x).map toSym)
          (qFn x) (SFn x) (TFn x) i))) := by
    refine pencodeTemplateBits (M.acceptTemplate isAcceptSym) haccBase (fun i ↦ ?_) (fun i ↦ ?_)
    · by_cases hi : i.val < M.bCtrl
      · exact (hctrlTok (computableInPolyTime_id ea) hT ⟨i.val, hi⟩).1.of_eq fun x ↦ by
          have hw : M.acceptInWires inZero inOne ((ea x).map toSym)
              (qFn x) (SFn x) (TFn x) i = M.ctrlWire (qFn x) (SFn x) (TFn x) ⟨i.val, hi⟩ := by
            rw [MicroCompiled.acceptInWires_def, dite_eq_left hi]
          exact congrArg Prod.fst (congrArg wireTokPair hw).symm
      · exact (hcellTok (computableInPolyTime_id ea) hT (pconst 0) (M.eK tm.k₁) _).1.of_eq
          fun x ↦ congrArg Prod.fst (congrArg wireTokPair
            (by rw [MicroCompiled.acceptInWires_def, dite_eq_right hi]; rfl)).symm
    · by_cases hi : i.val < M.bCtrl
      · exact (hctrlTok (computableInPolyTime_id ea) hT ⟨i.val, hi⟩).2.of_eq fun x ↦ by
          have hw : M.acceptInWires inZero inOne ((ea x).map toSym)
              (qFn x) (SFn x) (TFn x) i = M.ctrlWire (qFn x) (SFn x) (TFn x) ⟨i.val, hi⟩ := by
            rw [MicroCompiled.acceptInWires_def, dite_eq_left hi]
          exact congrArg Prod.snd (congrArg wireTokPair hw).symm
      · exact (hcellTok (computableInPolyTime_id ea) hT (pconst 0) (M.eK tm.k₁) _).2.of_eq
          fun x ↦ congrArg Prod.snd (congrArg wireTokPair
            (by rw [MicroCompiled.acceptInWires_def, dite_eq_right hi]; rfl)).symm
  refine pof_encode_eq (papp (papp (papp hHeader hInit) hSteps) hAccept) fun x ↦ ?_
  dsimp only
  set pref := (ea x).map toSym
  set q := qFn x; set T := TFn x; set S := SFn x
  have hS_eq : pref.length + q + T + 1 = S := by simp [pref, S, SFn, nFn, q, T]
  let C := microSimCircuit M inZero inOne isAcceptSym pref q T
  change encodeCircuitSAT C = _
  let gEnc (g : ℕ) : List Bool :=
    if hg : g < C.circuit.size then (gateTokens (C.circuit.gates ⟨g, hg⟩)).flatMap encodeUnaryToken
    else []
  have hgEnc_congr : ∀ {a b : ℕ} (hab : a = b) (hb : b < C.circuit.size),
      gEnc a = (gateTokens (C.circuit.gates ⟨b, hb⟩)).flatMap encodeUnaryToken := by
    rintro a _ rfl hb; simp [gEnc, hb]
  rw [encodeCircuitSAT_def, circuitSATTokens_def, List.flatMap_append, List.flatMap_assoc]
  have hhdr_eq : (([C.numInputs, C.circuit.size] ++ wireTokens C.circuit.output).flatMap
      encodeUnaryToken) =
      encodeUnaryToken q ++ encodeUnaryToken (M.totalSz q T S) ++ encodeUnaryToken 2 ++
        encodeUnaryToken (M.stepBase q S T + M.acceptCoreSz) := by
    rw [microSimCircuit_output]; simp [C, hS_eq, List.append_assoc]
  rw [hhdr_eq]
  have hbody_eq : ((List.finRange C.circuit.size).flatMap fun g ↦
        (gateTokens (C.circuit.gates g)).flatMap encodeUnaryToken) =
      (List.range (M.totalSz q T S)).flatMap gEnc := by
    have hsz : C.circuit.size = M.totalSz q T S := by simp [C, hS_eq]
    rw [list_finRange_flatMap_eq_range C.circuit.size _ gEnc
      (fun g ↦ by simp [gEnc, g.isLt]), hsz]
  rw [hbody_eq, MicroCompiled.totalSz_def, list_range_flatMap_add, list_range_flatMap_add,
    list_range_flatMap_mul]
  have hss := M.stepSz_pos S; have hcs := M.cellSz_pos
  have hScs : 0 < S * M.cellSz := Nat.mul_pos (by omega) hcs
  have hpart1 : (List.range q).flatMap gEnc = (List.range q).flatMap fun i ↦
      encodeUnaryToken 0 ++ encodeUnaryToken 1 ++ encodeUnaryToken i ++
        encodeUnaryToken 0 ++ encodeUnaryToken 0 := by
    refine List.flatMap_congr fun i hi ↦ ?_
    have hiq : i < q := List.mem_range.mp hi
    have hlt : i < C.circuit.size := by simp [C, hS_eq, MicroCompiled.totalSz_def]; omega
    have hg : C.circuit.gates ⟨i, hlt⟩ = .compl (.input ⟨i, hiq⟩) :=
      microSimCircuit_gates_init M inZero inOne isAcceptSym pref q T ⟨i, hiq⟩
    simp [gEnc, hlt, hg, List.append_assoc]
  have hpart2 : (List.range T).flatMap (fun t ↦ (List.range (M.stepSz S)).flatMap
      fun rem ↦ gEnc (q + (t * M.stepSz S + rem))) =
      (List.range T).flatMap fun t ↦
        M.ctrlTemplate.encodeBits (M.stepBase q S t)
          (fun i ↦ wireTokPair (M.ctrlInWires inZero inOne pref q S t i)) ++
        (List.finRange M.nK).flatMap fun k ↦ (List.range S).flatMap fun j ↦
          (M.cellTemplate k).encodeBits (M.cellBase q S t k.val j)
            (fun i ↦ wireTokPair (M.cellInWires inZero inOne pref q S t k j i)) := by
    refine List.flatMap_congr fun t ht ↦ ?_
    have htT : t < T := List.mem_range.mp ht
    rw [MicroCompiled.stepSz_def, list_range_flatMap_add, list_range_flatMap_mul]
    congr 1
    · rw [CircuitTemplate.encodeBits_def]
      have hrange_ctrl : List.range M.ctrlSz = List.range (M.ctrlTemplate.coreSize + M.bCtrl) :=
        congrArg List.range M.ctrlTemplate_size.symm
      rw [list_finRange_flatMap_eq_range _ _
        (fun r ↦ if hr : r < M.ctrlTemplate.coreSize + M.bCtrl then
          CircuitTemplate.substGateBits (M.stepBase q S t)
            (fun i ↦ wireTokPair (M.ctrlInWires inZero inOne pref q S t i))
            (M.ctrlTemplate.gates ⟨r, hr⟩) else [])
        (fun r ↦ by rw [dite_eq_left r.isLt]), hrange_ctrl]
      refine List.flatMap_congr fun r hr ↦ ?_
      have hrc' : r < M.ctrlTemplate.coreSize + M.bCtrl := List.mem_range.mp hr
      have hg_eq : q + (t * (M.ctrlSz + M.nK * (S * M.cellSz)) + r) =
          M.stepBase q (pref.length + q + T + 1) t + r := by
        rw [hS_eq, MicroCompiled.stepBase_def, MicroCompiled.stepSz_def, Nat.add_assoc]
      have hlt : M.stepBase q (pref.length + q + T + 1) t + r < C.circuit.size := by
        have hm := Nat.mul_le_mul_right (M.stepSz S) (show t + 1 ≤ T by omega)
        rw [Nat.add_one_mul] at hm
        have hss_def := M.stepSz_def S; have hcsz := M.ctrlTemplate_size
        simp only [C, microSimCircuit_size, hS_eq, MicroCompiled.stepBase_def,
          MicroCompiled.totalSz_def] at hm ⊢
        omega
      rw [hgEnc_congr hg_eq hlt, dite_eq_left hrc']
      have hg := microSimCircuit_gates_ctrl M inZero inOne isAcceptSym pref q T t htT ⟨r, hrc'⟩
      rw [hg]
      exact (CircuitTemplate.gateTokens_subst_castLE
        (M.ctrlInWires inZero inOne pref q (pref.length + q + T + 1) t) le_rfl
        (M.ctrlTemplate.gates ⟨r, hrc'⟩)).trans (by dsimp only; rw [hS_eq])
    · rw [← list_finRange_flatMap_eq_range M.nK _ _ (fun _ ↦ rfl)]
      refine List.flatMap_congr fun k _ ↦ ?_
      rw [list_range_flatMap_mul]
      refine List.flatMap_congr fun j hj ↦ ?_
      have hjS : j < S := List.mem_range.mp hj
      rw [CircuitTemplate.encodeBits_def]
      rw [list_finRange_flatMap_eq_range _ _
        (fun r ↦ if hr : r < (M.cellTemplate k).coreSize + M.bSym then
          CircuitTemplate.substGateBits (M.cellBase q S t k.val j)
            (fun i ↦ wireTokPair (M.cellInWires inZero inOne pref q S t k j i))
            ((M.cellTemplate k).gates ⟨r, hr⟩) else [])
        (fun r ↦ by rw [dite_eq_left r.isLt])]
      have hrange_cell : List.range M.cellSz = List.range ((M.cellTemplate k).coreSize + M.bSym) :=
        congrArg List.range (M.cellTemplate_size k).symm
      rw [hrange_cell]
      refine List.flatMap_congr fun r hr ↦ ?_
      have hrc' : r < (M.cellTemplate k).coreSize + M.bSym := List.mem_range.mp hr
      have hg_eq : q + (t * (M.ctrlSz + M.nK * (S * M.cellSz)) +
            (M.ctrlSz + (k.val * (S * M.cellSz) + (j * M.cellSz + r)))) =
          M.cellBase q (pref.length + q + T + 1) t k.val j + r := by
        rw [hS_eq, MicroCompiled.cellBase_def, MicroCompiled.stepBase_def,
          MicroCompiled.stepSz_def]
        have hmul : (k.val * S + j) * M.cellSz = k.val * (S * M.cellSz) + j * M.cellSz := by
          rw [Nat.add_mul, Nat.mul_assoc]
        omega
      have hlt : M.cellBase q (pref.length + q + T + 1) t k.val j + r < C.circuit.size := by
        have hle := M.cellBase_add_le_stepBase q S t k.val j k.isLt hjS
        have hm := Nat.mul_le_mul_right (M.stepSz S) (show t + 1 ≤ T by omega)
        have hcsz := M.cellTemplate_size k
        simp only [C, microSimCircuit_size, hS_eq, MicroCompiled.stepBase_def,
          MicroCompiled.totalSz_def] at hle hm ⊢
        omega
      rw [hgEnc_congr hg_eq hlt, dite_eq_left hrc']
      have hg := microSimCircuit_gates_cell M inZero inOne isAcceptSym pref q T t htT k
        j (by omega) ⟨r, hrc'⟩
      rw [hg]
      exact (CircuitTemplate.gateTokens_subst_castLE
        (M.cellInWires inZero inOne pref q (pref.length + q + T + 1) t k j) le_rfl
        ((M.cellTemplate k).gates ⟨r, hrc'⟩)).trans (by dsimp only; rw [hS_eq])
  have hpart3 : (List.range M.acceptSz).flatMap (fun r ↦ gEnc (q + T * M.stepSz S + r)) =
      (M.acceptTemplate isAcceptSym).encodeBits (M.stepBase q S T)
        (fun i ↦ wireTokPair (M.acceptInWires inZero inOne pref q S T i)) := by
    rw [CircuitTemplate.encodeBits_def]
    rw [list_finRange_flatMap_eq_range _ _
      (fun r ↦ if hr : r < (M.acceptTemplate isAcceptSym).coreSize + 1 then
        CircuitTemplate.substGateBits (M.stepBase q S T)
          (fun i ↦ wireTokPair (M.acceptInWires inZero inOne pref q S T i))
          ((M.acceptTemplate isAcceptSym).gates ⟨r, hr⟩) else [])
      (fun r ↦ by rw [dite_eq_left r.isLt])]
    have hrange_acc : List.range M.acceptSz =
        List.range ((M.acceptTemplate isAcceptSym).coreSize + 1) :=
      congrArg List.range (M.acceptTemplate_size isAcceptSym).symm
    rw [hrange_acc]
    refine List.flatMap_congr fun r hr ↦ ?_
    have hra' : r < (M.acceptTemplate isAcceptSym).coreSize + 1 := List.mem_range.mp hr
    have hg_eq : q + T * M.stepSz S + r = M.stepBase q (pref.length + q + T + 1) T + r := by
      rw [hS_eq, MicroCompiled.stepBase_def]
    have hlt : M.stepBase q (pref.length + q + T + 1) T + r < C.circuit.size := by
      have hasz := M.acceptTemplate_size isAcceptSym
      simp [C, hS_eq, MicroCompiled.stepBase_def, MicroCompiled.totalSz_def]; omega
    rw [hgEnc_congr hg_eq hlt, dite_eq_left hra']
    have hg := microSimCircuit_gates_accept M inZero inOne isAcceptSym pref q T ⟨r, hra'⟩
    rw [hg]
    exact (CircuitTemplate.gateTokens_subst_castLE
      (M.acceptInWires inZero inOne pref q (pref.length + q + T + 1) T) le_rfl
      ((M.acceptTemplate isAcceptSym).gates ⟨r, hra'⟩)).trans (by dsimp only; rw [hS_eq])
  rw [hpart1, hpart2, hpart3]
  simp only [List.append_assoc]

end PolyTimeCompile

/-! ### Section 2: Parsimonious Cook--Levin Completeness Theorems -/

private lemma finset_card_eval_congr {n : ℕ} (C : CircuitSATInstance) (hn : C.numInputs = n)
    (P : (Fin n → Bool) → Bool)
    (h : ∀ w : Fin n → Bool, C.eval (fun i ↦ w ⟨i.val, hn ▸ i.isLt⟩) = P w) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ P w = true).card = countCircuitSAT C := by
  cases C with
  | mk m circ =>
    dsimp only at hn; subst hn
    rw [countCircuitSAT_def]
    refine Finset.card_bij (fun w _ ↦ w)
      (fun w hw ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rwa [h])
      (fun _ _ _ _ heq ↦ heq)
      (fun w hw ↦ ⟨w, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rwa [← h], rfl⟩)

/-- Parsimonious Cook--Levin theorem for `#CircuitSAT`: every counting function `f ∈ #P`
parsimoniously reduces in polynomial time to `countCircuitSAT`. -/
public theorem inSharpP_parsimoniousReducible_circuitSAT {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : InExactSharpP ea f) :
    ParsimoniousReducible ea encodeCircuitSAT f countCircuitSAT := by
  rcases inSharpP_iff_fin.mp hf with ⟨qPoly, V, hVP, hVf⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨hV⟩
  have hFinΓ : Finite αΓ := by
    let _ := hV.tm.Γk₀Fin
    have hBool : Finite (αΓ ⊕ Bool) := Finite.of_equiv _ hV.inputAlphabet
    exact @Finite.of_injective _ _ hBool Sum.inl Sum.inl_injective
  let M : MicroCompiled hV.tm := compileFinTM2 hV.tm
  let toSym : αΓ → Fin M.C := fun c ↦ M.inSym (hV.inputAlphabet.symm (Sum.inl c))
  let inZero : Fin M.C := M.inSym (hV.inputAlphabet.symm (Sum.inr false))
  let inOne : Fin M.C := M.inSym (hV.inputAlphabet.symm (Sum.inr true))
  let isAcceptSym : Option (Fin M.C) → Bool := fun o ↦
    (o.bind (M.ev hV.tm.k₁)).map hV.outputAlphabet == some true
  let r : α → CircuitSATInstance := fun x ↦
    let n := (ea x).length; let q := qPoly.eval n
    microSimCircuit M inZero inOne isAcceptSym ((ea x).map toSym) q
      (M.maxDepth * hV.time.eval (n + q))
  refine parsimoniousReducible_iff.mpr
    ⟨r, @computableInPolyTime_microSimCircuit _ _ ea hFinΓ _ M toSym inZero inOne
      isAcceptSym qPoly hV.time, fun x ↦ ?_⟩
  rw [hVf x]
  refine finset_card_eval_congr (r x) (microSimCircuit_numInputs ..)
    (fun w ↦ V (x, List.ofFn w)) fun w ↦ ?_
  dsimp only [r]
  refine (congrArg (microSimCircuit M inZero inOne isAcceptSym ((ea x).map toSym)
      (qPoly.eval (ea x).length)
      (M.maxDepth * hV.time.eval ((ea x).length + qPoly.eval (ea x).length))).eval
    (show (fun i ↦ w ⟨i.val, _⟩) = w from funext fun _ ↦ rfl)).trans
    ((microSimCircuit_eval M inZero inOne isAcceptSym ((ea x).map toSym)
      (qPoly.eval (ea x).length)
      (M.maxDepth * hV.time.eval ((ea x).length + qPoly.eval (ea x).length)) w).trans ?_)
  have hout := hV.outputsFun (x, List.ofFn w)
  have hlen : (encodeProdList ea id (x, List.ofFn w)).length =
      (ea x).length + qPoly.eval (ea x).length := by simp
  rw [hlen] at hout
  have hsim := M.simulate_outputsInTime hout
  have hmap_eq : (((encodeProdList ea id (x, List.ofFn w)).map hV.inputAlphabet.invFun).map
      M.inSym) =
      (ea x).map toSym ++ (List.ofFn w).map (fun b ↦ if b then inOne else inZero) := by
    simp only [encodeProdList_apply, id_eq, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    cases b <;> rfl
  have hcfg_eq : (microStep M.prog)^[M.maxDepth * hV.time.eval ((ea x).length +
      qPoly.eval (ea x).length)]
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK hV.tm.k₀ then
        (ea x).map toSym ++ (List.ofFn w).map (fun b ↦ if b then inOne else inZero) else []) =
      (microStep M.prog)^[M.maxDepth * hV.time.eval ((ea x).length + qPoly.eval (ea x).length)]
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK hV.tm.k₀ then
        ((encodeProdList ea id (x, List.ofFn w)).map hV.inputAlphabet.invFun).map M.inSym
        else []) :=
    by rw [hmap_eq]
  dsimp only
  rw [hcfg_eq, hsim.1, Option.isNone_none, Bool.true_and]
  dsimp only [isAcceptSym]
  rw [hsim.2]
  have hhead : ((encodeBool (V (x, List.ofFn w))).map hV.outputAlphabet.invFun).head? =
      some (hV.outputAlphabet.symm (V (x, List.ofFn w))) := rfl
  rw [hhead, Option.map_some, Equiv.apply_symm_apply]
  cases V (x, List.ofFn w) <;> simp

/-- Parsimonious Cook--Levin theorem for `#3DM`: every counting function `f ∈ #P` parsimoniously
reduces in polynomial time to `countThreeDM`. -/
public theorem inSharpP_parsimoniousReducible_threeDM {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : InExactSharpP ea f) :
    ParsimoniousReducible ea encodeThreeDMHypergraph f countThreeDM := by
  have h3dm :
      ParsimoniousReducible encodeCircuitSAT encodeThreeDMHypergraph countCircuitSAT countThreeDM :=
    parsimoniousReducible_iff.mpr ⟨circuitSATToThreeDM, computableInPolyTime_circuitSATToThreeDM,
      fun C ↦ (countThreeDM_circuitSATToThreeDM C).symm⟩
  exact (inSharpP_parsimoniousReducible_circuitSAT hf).trans h3dm

/-- Parsimonious Cook--Levin theorem for covering `#3DM`: every counting function `f ∈ #P` admits
a polynomial-time parsimonious reduction `r : α → ThreeDMHypergraph` whose outputs always satisfy
`1 ≤ (r x).k`, `(r x).Covers`, and `f x = countThreeDM (r x)`. -/
public theorem inSharpP_parsimoniousReducible_covering_threeDM {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : InExactSharpP ea f) :
    ∃ r : α → ThreeDMHypergraph,
      ComputableInPolyTime ea encodeThreeDMHypergraph r ∧
      (∀ x, 1 ≤ (r x).k) ∧
      (∀ x, (r x).Covers) ∧
      (∀ x, f x = countThreeDM (r x)) := by
  rcases parsimoniousReducible_iff.mp (inSharpP_parsimoniousReducible_circuitSAT hf) with
    ⟨rc, hrc, hfc⟩
  exact ⟨circuitSATToThreeDM ∘ rc, hrc.comp computableInPolyTime_circuitSATToThreeDM,
    fun x ↦ circuitSATToThreeDM_k_pos (rc x), fun x ↦ circuitSATToThreeDM_covers (rc x),
    fun x ↦ (hfc x).trans (countThreeDM_circuitSATToThreeDM (rc x)).symm⟩

end Computability
