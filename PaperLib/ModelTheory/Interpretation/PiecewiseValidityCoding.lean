module

public import PaperLib.ModelTheory.Interpretation.PiecewiseRaw
public import PaperLib.ModelTheory.Interpretation.SyntaxCodeMaps

/-!
# Primitive-Recursive Compilation of Piecewise Validity Theories

This module defines the primitive-recursive Gödel-code compilation `rawValidityCodes` of the
semantic validity axiom set `PiecewiseInterpretation.validityTheory` for finitary piecewise
interpretations `RawPiecewiseInterp`, proves primitive recursiveness (`primrec_rawValidityCodes`),
and establishes exact code-set equivalence with `validityTheory` (`rawValidityCodes_toInterp`,
`PiecewiseInterpretation.rawValidityCodes_toRaw`).

## Main declarations

- `FirstOrder.Language.RawPiecewiseInterp.rawValidityCodes`: primitive-recursive enumeration of
  Gödel codes for all validity axioms of a raw piecewise interpretation.
- `FirstOrder.Language.RawPiecewiseInterp.primrec_rawValidityCodes`: primitive recursiveness of
  `rawValidityCodes L'`.
- `FirstOrder.Language.RawPiecewiseInterp.rawValidityCodes_toInterp`,
  `FirstOrder.Language.PiecewiseInterpretation.rawValidityCodes_toRaw`: exact membership
  characterization in terms of `PiecewiseInterpretation.validityTheory`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula

/-! ### 1. Validity Axiom Code Combinators -/

section ValidityCodes

private def existsParamCode (r : RawPiecewiseInterp) : ℕ :=
  existsTupleCode r.paramDim (relabelFreeCode (fun w ↦ 2 * w + 1) r.paramCode)

private def domNonemptyCode (r : RawPiecewiseInterp) : ℕ :=
  r.forallParamCode (listSupCode ((List.range r.numPieces).map fun p ↦
    existsTupleCode (r.dimList.getD p 0) (r.domCodes.getD p 0)))

private def reflSentenceCode (r : RawPiecewiseInterp) (p : ℕ) : ℕ :=
  r.forallParamCode (forallTupleCode (r.dimList.getD p 0)
    (impCode (r.domCodes.getD p 0) (r.eqAtCode p p (fun w ↦ 2 * w) (fun j ↦ 2 * j + 1)
      (fun j ↦ 2 * j + 1))))

private def symmSentenceCode (r : RawPiecewiseInterp) (p q : ℕ) : ℕ :=
  r.forallParamCode (forallTupleCode (r.dimList.getD p 0) (forallTupleCode (r.dimList.getD q 0)
    (impCode
      (andCode
        (andCode
          (r.domAtCode p (fun w ↦ 4 * w) (fun j ↦ 4 * j + 2))
          (r.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1)))
        (r.eqAtCode p q (fun w ↦ 4 * w) (fun j ↦ 4 * j + 2) (fun j ↦ 2 * j + 1)))
      (r.eqAtCode q p (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1) (fun j ↦ 4 * j + 2)))))

private def transSentenceCode (r : RawPiecewiseInterp) (p q s : ℕ) : ℕ :=
  let pw := fun w ↦ 8 * w
  let px := fun j ↦ 8 * j + 4
  let py := fun j ↦ 4 * j + 2
  let pz := fun j ↦ 2 * j + 1
  r.forallParamCode (forallTupleCode (r.dimList.getD p 0)
    (forallTupleCode (r.dimList.getD q 0) (forallTupleCode (r.dimList.getD s 0)
      (impCode
        (andCode (andCode (andCode (andCode (r.domAtCode p pw px) (r.domAtCode q pw py))
          (r.domAtCode s pw pz)) (r.eqAtCode p q pw px py)) (r.eqAtCode q s pw py pz))
        (r.eqAtCode p s pw px pz)))))

private def funTotSentenceCode (r : RawPiecewiseInterp) (m fCode : ℕ) (ps : List ℕ) : ℕ :=
  let dps := ps.map fun p ↦ r.dimList.getD p 0
  r.forallParamCode (forallSigmaCode dps
    (impCode
      (listInfCode ((List.range m).map fun i ↦
        r.domAtCode (ps.getD i 0) (fun w ↦ 2 * w) (fun j ↦ 2 * Nat.pair i j + 1)))
      (listSupCode ((List.range r.numPieces).map fun q ↦
        existsTupleCode (r.dimList.getD q 0)
          (andCode
            (r.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1))
            (r.funAtCode m fCode ps q (fun w ↦ 4 * w)
              (fun i j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * j + 1)))))))

private def funFunSentenceCode (r : RawPiecewiseInterp) (m fCode : ℕ)
    (ps : List ℕ) (q₁ q₂ : ℕ) : ℕ :=
  let dps := ps.map fun p ↦ r.dimList.getD p 0
  let pw := fun w ↦ 8 * w
  let pzs := fun i j ↦ 8 * Nat.pair i j + 4
  let py₁ := fun j ↦ 4 * j + 2
  let py₂ := fun j ↦ 2 * j + 1
  r.forallParamCode (forallSigmaCode dps (forallTupleCode (r.dimList.getD q₁ 0)
    (forallTupleCode (r.dimList.getD q₂ 0)
      (impCode
        (andCode (andCode (andCode (andCode
          (listInfCode ((List.range m).map fun i ↦ r.domAtCode (ps.getD i 0) pw (pzs i)))
          (r.domAtCode q₁ pw py₁)) (r.domAtCode q₂ pw py₂))
          (r.funAtCode m fCode ps q₁ pw pzs py₁))
          (r.funAtCode m fCode ps q₂ pw pzs py₂))
        (r.eqAtCode q₁ q₂ pw py₁ py₂)))))

private def funCongSentenceCode (r : RawPiecewiseInterp) (m fCode : ℕ)
    (ps₁ ps₂ : List ℕ) (q₁ q₂ : ℕ) : ℕ :=
  let dps₁ := ps₁.map fun p ↦ r.dimList.getD p 0
  let dps₂ := ps₂.map fun p ↦ r.dimList.getD p 0
  let pw := fun w ↦ 16 * w
  let pzs₁ := fun i j ↦ 16 * Nat.pair i j + 8
  let pzs₂ := fun i j ↦ 8 * Nat.pair i j + 4
  let py₁ := fun j ↦ 4 * j + 2
  let py₂ := fun j ↦ 2 * j + 1
  r.forallParamCode (forallSigmaCode dps₁ (forallSigmaCode dps₂
    (forallTupleCode (r.dimList.getD q₁ 0) (forallTupleCode (r.dimList.getD q₂ 0)
      (impCode
        (andCode (andCode (andCode (andCode (andCode (andCode
          (listInfCode ((List.range m).map fun i ↦ r.domAtCode (ps₁.getD i 0) pw (pzs₁ i)))
          (listInfCode ((List.range m).map fun i ↦ r.domAtCode (ps₂.getD i 0) pw (pzs₂ i))))
          (r.domAtCode q₁ pw py₁)) (r.domAtCode q₂ pw py₂))
          (listInfCode ((List.range m).map fun i ↦
            r.eqAtCode (ps₁.getD i 0) (ps₂.getD i 0) pw (pzs₁ i) (pzs₂ i))))
          (r.eqAtCode q₁ q₂ pw py₁ py₂))
          (r.funAtCode m fCode ps₁ q₁ pw pzs₁ py₁))
        (r.funAtCode m fCode ps₂ q₂ pw pzs₂ py₂))))))

private def relCongSentenceCode (r : RawPiecewiseInterp) (m rCode : ℕ)
    (ps₁ ps₂ : List ℕ) : ℕ :=
  let dps₁ := ps₁.map fun p ↦ r.dimList.getD p 0
  let dps₂ := ps₂.map fun p ↦ r.dimList.getD p 0
  let pw := fun w ↦ 4 * w
  let pzs₁ := fun i j ↦ 4 * Nat.pair i j + 2
  let pzs₂ := fun i j ↦ 2 * Nat.pair i j + 1
  r.forallParamCode (forallSigmaCode dps₁ (forallSigmaCode dps₂
    (impCode
      (andCode (andCode (andCode
        (listInfCode ((List.range m).map fun i ↦ r.domAtCode (ps₁.getD i 0) pw (pzs₁ i)))
        (listInfCode ((List.range m).map fun i ↦ r.domAtCode (ps₂.getD i 0) pw (pzs₂ i))))
        (listInfCode ((List.range m).map fun i ↦
          r.eqAtCode (ps₁.getD i 0) (ps₂.getD i 0) pw (pzs₁ i) (pzs₂ i))))
        (r.relAtCode m rCode ps₁ pw pzs₁))
      (r.relAtCode m rCode ps₂ pw pzs₂))))

/-- Primitive-recursive list of Gödel codes of all sentences in `(r.toInterp hr).validityTheory`
for a computable language `L'` with finite signature. -/
noncomputable def RawPiecewiseInterp.rawValidityCodes (L' : Language.{0, 0})
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) : List ℕ :=
  [existsParamCode r, domNonemptyCode r] ++
  ((List.range r.numPieces).map fun p ↦ reflSentenceCode r p) ++
  ((List.range r.numPieces).flatMap fun p ↦ (List.range r.numPieces).map fun q ↦
    symmSentenceCode r p q) ++
  ((List.range r.numPieces).flatMap fun p ↦ (List.range r.numPieces).flatMap fun q ↦
    (List.range r.numPieces).map fun s ↦ transSentenceCode r p q s) ++
  ((sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).map fun ps ↦
    funTotSentenceCode r mf.1 mf.2 ps) ++
  ((sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).flatMap fun ps ↦
    (List.range r.numPieces).flatMap fun q₁ ↦ (List.range r.numPieces).map fun q₂ ↦
      funFunSentenceCode r mf.1 mf.2 ps q₁ q₂) ++
  ((sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).flatMap fun ps₁ ↦
    (allTupleLists r.numPieces mf.1).flatMap fun ps₂ ↦
      (List.range r.numPieces).flatMap fun q₁ ↦ (List.range r.numPieces).map fun q₂ ↦
        funCongSentenceCode r mf.1 mf.2 ps₁ ps₂ q₁ q₂) ++
  ((sigRelList L').flatMap fun mr ↦ (allTupleLists r.numPieces mr.1).flatMap fun ps₁ ↦
    (allTupleLists r.numPieces mr.1).map fun ps₂ ↦ relCongSentenceCode r mr.1 mr.2 ps₁ ps₂)

end ValidityCodes

/-! ### 2. Primitive Recursiveness of `rawValidityCodes` -/

section PrimrecValidity

private lemma primrec_reflSentenceCode : Primrec₂ reflSentenceCode := by
  have hd : Primrec fun a : RawPiecewiseInterp × ℕ ↦ a.1.dimList.getD a.2 0 :=
    RawPiecewiseInterp.primrec₂_dimAt.comp Primrec.fst Primrec.snd
  have hc : Primrec fun a : RawPiecewiseInterp × ℕ ↦ a.1.domCodes.getD a.2 0 :=
    (Primrec.list_getD 0).comp (RawPiecewiseInterp.primrec_domCodes.comp Primrec.fst) Primrec.snd
  have heq := RawPiecewiseInterp.primrec_eqAtCode
    (Primrec.fst (α := RawPiecewiseInterp) (β := ℕ)) Primrec.snd Primrec.snd
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  exact (RawPiecewiseInterp.primrec₂_forallParamCode.comp Primrec.fst
    (primrec₂_forallTupleCode.comp hd (primrec₂_impCode.comp hc heq))).to₂

private lemma primrec_symmSentenceCode :
    Primrec fun a : RawPiecewiseInterp × ℕ × ℕ ↦ symmSentenceCode a.1 a.2.1 a.2.2 := by
  have hr : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ ↦ a.1 := Primrec.fst
  have hp : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have h4w : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ) (w : ℕ) ↦ 4 * w :=
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
  have h4j2 : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ) (j : ℕ) ↦ 4 * j + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.const 2)).to₂
  have h2j1 : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ) (j : ℕ) ↦ 2 * j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  dsimp only [symmSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hp) ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq) ?_
  refine primrec₂_impCode.comp ?_ (RawPiecewiseInterp.primrec_eqAtCode hr hq hp h4w h2j1 h4j2)
  exact primrec₂_andCode.comp
    (primrec₂_andCode.comp (RawPiecewiseInterp.primrec_domAtCode hr hp h4w h4j2)
      (RawPiecewiseInterp.primrec_domAtCode hr hq h4w h2j1))
    (RawPiecewiseInterp.primrec_eqAtCode hr hp hq h4w h4j2 h2j1)

private lemma primrec_transSentenceCode :
    Primrec fun a : RawPiecewiseInterp × ℕ × ℕ × ℕ ↦
      transSentenceCode a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hr : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ × ℕ ↦ a.1 := Primrec.fst
  have hp : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ × ℕ ↦ a.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ × ℕ ↦ a.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun a : RawPiecewiseInterp × ℕ × ℕ × ℕ ↦ a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h8w : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ × ℕ) (w : ℕ) ↦ 8 * w :=
    (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd).to₂
  have h8j4 : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ × ℕ) (j : ℕ) ↦ 8 * j + 4 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd)
      (Primrec.const 4)).to₂
  have h4j2 : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ × ℕ) (j : ℕ) ↦ 4 * j + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.const 2)).to₂
  have h2j1 : Primrec₂ fun (_ : RawPiecewiseInterp × ℕ × ℕ × ℕ) (j : ℕ) ↦ 2 * j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  dsimp only [transSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hp) ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq) ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hs) ?_
  refine primrec₂_impCode.comp ?_ (RawPiecewiseInterp.primrec_eqAtCode hr hp hs h8w h8j4 h2j1)
  exact primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp
    (RawPiecewiseInterp.primrec_domAtCode hr hp h8w h8j4)
    (RawPiecewiseInterp.primrec_domAtCode hr hq h8w h4j2))
    (RawPiecewiseInterp.primrec_domAtCode hr hs h8w h2j1))
    (RawPiecewiseInterp.primrec_eqAtCode hr hp hq h8w h8j4 h4j2))
    (RawPiecewiseInterp.primrec_eqAtCode hr hq hs h8w h4j2 h2j1)

private lemma primrec_funTotSentenceCode :
    Primrec fun a : RawPiecewiseInterp × (ℕ × ℕ) × List ℕ ↦
      funTotSentenceCode a.1 a.2.1.1 a.2.1.2 a.2.2 := by
  let A := RawPiecewiseInterp × (ℕ × ℕ) × List ℕ
  have hr : Primrec fun a : A ↦ a.1 := Primrec.fst
  have hm : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hf : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hps : Primrec fun a : A ↦ a.2.2 := Primrec.snd.comp Primrec.snd
  have hdps : Primrec fun a : A ↦ a.2.2.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have h2w : Primrec₂ fun (_ : A × ℕ) (w : ℕ) ↦ 2 * w :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  have hpij : Primrec₂ fun (q : A × ℕ) (j : ℕ) ↦ 2 * Nat.pair q.2 j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  have hanteInner : Primrec₂ fun (a : A) (i : ℕ) ↦
      a.1.domAtCode (a.2.2.getD i 0) (fun w ↦ 2 * w) (fun j ↦ 2 * Nat.pair i j + 1) :=
    (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
      ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd) h2w hpij).to₂
  have hante : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.getD i 0) (fun w ↦ 2 * w) (fun j ↦ 2 * Nat.pair i j + 1)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm) hanteInner)
  have h4w : Primrec₂ fun (_ : A × ℕ) (w : ℕ) ↦ 4 * w :=
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
  have h2j1 : Primrec₂ fun (_ : A × ℕ) (j : ℕ) ↦ 2 * j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  have hpij4 : Primrec fun p : ((A × ℕ) × ℕ) × ℕ ↦ 4 * Nat.pair p.1.2 p.2 + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 2)
  have hconsDom : Primrec fun p : A × ℕ ↦ p.1.1.domAtCode p.2 (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1) :=
    RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst) Primrec.snd h4w h2j1
  have hconsFun : Primrec fun p : A × ℕ ↦
      p.1.1.funAtCode p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2 (fun w ↦ 4 * w)
        (fun i j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * j + 1) :=
    RawPiecewiseInterp.primrec_funAtCode (hr.comp Primrec.fst) (hm.comp Primrec.fst)
      (hf.comp Primrec.fst) (hps.comp Primrec.fst) Primrec.snd h4w hpij4 h2j1
  have hconsBody : Primrec₂ fun (a : A) (q : ℕ) ↦
      andCode (a.1.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1))
        (a.1.funAtCode a.2.1.1 a.2.1.2 a.2.2 q (fun w ↦ 4 * w)
          (fun i j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * j + 1)) :=
    (primrec₂_andCode.comp hconsDom hconsFun).to₂
  have hcons : Primrec fun a : A ↦ listSupCode ((List.range a.1.numPieces).map fun q ↦
      existsTupleCode (a.1.dimList.getD q 0)
        (andCode (a.1.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1))
          (a.1.funAtCode a.2.1.1 a.2.1.2 a.2.2 q (fun w ↦ 4 * w)
            (fun i j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * j + 1)))) :=
    primrec_listSupCode.comp (Primrec.list_map
      (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp hr))
      (primrec₂_existsTupleCode.comp
        (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd) hconsBody).to₂)
  dsimp only [funTotSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallSigmaCode.comp hdps ?_
  exact primrec₂_impCode.comp hante hcons

private lemma primrec_funFunSentenceCode :
    Primrec fun a : RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × ℕ × ℕ ↦
      funFunSentenceCode a.1 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  let A := RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × ℕ × ℕ
  have hr : Primrec fun a : A ↦ a.1 := Primrec.fst
  have hm : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hf : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hps : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq₁ : Primrec fun a : A ↦ a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hq₂ : Primrec fun a : A ↦ a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdps : Primrec fun a : A ↦ a.2.2.1.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have h8w : Primrec₂ fun (_ : A) (w : ℕ) ↦ 8 * w :=
    (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd).to₂
  have hpzs : Primrec fun p : (A × ℕ) × ℕ ↦ 8 * Nat.pair p.1.2 p.2 + 4 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 4)
  have h4j2 : Primrec₂ fun (_ : A) (j : ℕ) ↦ 4 * j + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.const 2)).to₂
  have h2j1 : Primrec₂ fun (_ : A) (j : ℕ) ↦ 2 * j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  have h8w2 : Primrec₂ fun (_ : A × ℕ) (w : ℕ) ↦ 8 * w :=
    (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd).to₂
  have hdoms : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.1.getD i 0) (fun w ↦ 8 * w) (fun j ↦ 8 * Nat.pair i j + 4)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd)
        h8w2 hpzs.to₂).to₂)
  dsimp only [funFunSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallSigmaCode.comp hdps ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq₁) ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq₂) ?_
  refine primrec₂_impCode.comp ?_ (RawPiecewiseInterp.primrec_eqAtCode hr hq₁ hq₂ h8w h4j2 h2j1)
  exact primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp
    (primrec₂_andCode.comp hdoms (RawPiecewiseInterp.primrec_domAtCode hr hq₁ h8w h4j2))
    (RawPiecewiseInterp.primrec_domAtCode hr hq₂ h8w h2j1))
    (RawPiecewiseInterp.primrec_funAtCode hr hm hf hps hq₁ h8w hpzs h4j2))
    (RawPiecewiseInterp.primrec_funAtCode hr hm hf hps hq₂ h8w hpzs h2j1)

private lemma primrec_funCongSentenceCode :
    Primrec fun a : RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × List ℕ × ℕ × ℕ ↦
      funCongSentenceCode a.1 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  let A := RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × List ℕ × ℕ × ℕ
  have hr : Primrec fun a : A ↦ a.1 := Primrec.fst
  have hm : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hf : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hps₁ : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hps₂ : Primrec fun a : A ↦ a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hq₁ : Primrec fun a : A ↦ a.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hq₂ : Primrec fun a : A ↦ a.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hdps₁ : Primrec fun a : A ↦ a.2.2.1.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps₁
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have hdps₂ : Primrec fun a : A ↦ a.2.2.2.1.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps₂
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have h16w : Primrec₂ fun (_ : A) (w : ℕ) ↦ 16 * w :=
    (Primrec.nat_mul.comp (Primrec.const 16) Primrec.snd).to₂
  have h16w2 : Primrec₂ fun (_ : A × ℕ) (w : ℕ) ↦ 16 * w :=
    (Primrec.nat_mul.comp (Primrec.const 16) Primrec.snd).to₂
  have hpzs₁ : Primrec fun p : (A × ℕ) × ℕ ↦ 16 * Nat.pair p.1.2 p.2 + 8 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 8)
  have hpzs₂ : Primrec fun p : (A × ℕ) × ℕ ↦ 8 * Nat.pair p.1.2 p.2 + 4 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 4)
  have h4j2 : Primrec₂ fun (_ : A) (j : ℕ) ↦ 4 * j + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.const 2)).to₂
  have h2j1 : Primrec₂ fun (_ : A) (j : ℕ) ↦ 2 * j + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  have hd₁ : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.1.getD i 0) (fun w ↦ 16 * w) (fun j ↦ 16 * Nat.pair i j + 8)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₁.comp Primrec.fst) Primrec.snd)
        h16w2 hpzs₁.to₂).to₂)
  have hd₂ : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.2.1.getD i 0) (fun w ↦ 16 * w) (fun j ↦ 8 * Nat.pair i j + 4)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₂.comp Primrec.fst) Primrec.snd)
        h16w2 hpzs₂.to₂).to₂)
  have heqs : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.eqAtCode (a.2.2.1.getD i 0) (a.2.2.2.1.getD i 0)
        (fun w ↦ 16 * w) (fun j ↦ 16 * Nat.pair i j + 8) (fun j ↦ 8 * Nat.pair i j + 4)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_eqAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₁.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (hps₂.comp Primrec.fst) Primrec.snd)
        h16w2 hpzs₁.to₂ hpzs₂.to₂).to₂)
  dsimp only [funCongSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallSigmaCode.comp hdps₁ ?_
  refine primrec₂_forallSigmaCode.comp hdps₂ ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq₁) ?_
  refine primrec₂_forallTupleCode.comp (RawPiecewiseInterp.primrec₂_dimAt.comp hr hq₂) ?_
  refine primrec₂_impCode.comp ?_
    (RawPiecewiseInterp.primrec_funAtCode hr hm hf hps₂ hq₂ h16w hpzs₂ h2j1)
  exact primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp
    (primrec₂_andCode.comp (primrec₂_andCode.comp hd₁ hd₂)
      (RawPiecewiseInterp.primrec_domAtCode hr hq₁ h16w h4j2))
    (RawPiecewiseInterp.primrec_domAtCode hr hq₂ h16w h2j1)) heqs)
    (RawPiecewiseInterp.primrec_eqAtCode hr hq₁ hq₂ h16w h4j2 h2j1))
    (RawPiecewiseInterp.primrec_funAtCode hr hm hf hps₁ hq₁ h16w hpzs₁ h4j2)

private lemma primrec_relCongSentenceCode :
    Primrec fun a : RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × List ℕ ↦
      relCongSentenceCode a.1 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 := by
  let A := RawPiecewiseInterp × (ℕ × ℕ) × List ℕ × List ℕ
  have hr : Primrec fun a : A ↦ a.1 := Primrec.fst
  have hm : Primrec fun a : A ↦ a.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hrc : Primrec fun a : A ↦ a.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hps₁ : Primrec fun a : A ↦ a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hps₂ : Primrec fun a : A ↦ a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hdps₁ : Primrec fun a : A ↦ a.2.2.1.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps₁
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have hdps₂ : Primrec fun a : A ↦ a.2.2.2.map fun p ↦ a.1.dimList.getD p 0 :=
    Primrec.list_map hps₂
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂
  have h4w : Primrec₂ fun (_ : A) (w : ℕ) ↦ 4 * w :=
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
  have h4w2 : Primrec₂ fun (_ : A × ℕ) (w : ℕ) ↦ 4 * w :=
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
  have hpzs₁ : Primrec fun p : (A × ℕ) × ℕ ↦ 4 * Nat.pair p.1.2 p.2 + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const 2)
  have hpzs₂ : Primrec fun p : (A × ℕ) × ℕ ↦ 2 * Nat.pair p.1.2 p.2 + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hd₁ : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.1.getD i 0) (fun w ↦ 4 * w) (fun j ↦ 4 * Nat.pair i j + 2)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₁.comp Primrec.fst) Primrec.snd)
        h4w2 hpzs₁.to₂).to₂)
  have hd₂ : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.domAtCode (a.2.2.2.getD i 0) (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₂.comp Primrec.fst) Primrec.snd)
        h4w2 hpzs₂.to₂).to₂)
  have heqs : Primrec fun a : A ↦ listInfCode ((List.range a.2.1.1).map fun i ↦
      a.1.eqAtCode (a.2.2.1.getD i 0) (a.2.2.2.getD i 0)
        (fun w ↦ 4 * w) (fun j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * Nat.pair i j + 1)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
      (RawPiecewiseInterp.primrec_eqAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp (hps₁.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (hps₂.comp Primrec.fst) Primrec.snd)
        h4w2 hpzs₁.to₂ hpzs₂.to₂).to₂)
  dsimp only [relCongSentenceCode]
  refine RawPiecewiseInterp.primrec₂_forallParamCode.comp hr ?_
  refine primrec₂_forallSigmaCode.comp hdps₁ ?_
  refine primrec₂_forallSigmaCode.comp hdps₂ ?_
  refine primrec₂_impCode.comp ?_ (RawPiecewiseInterp.primrec_relAtCode hr hm hrc hps₂ h4w hpzs₂)
  exact primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp hd₁ hd₂) heqs)
    (RawPiecewiseInterp.primrec_relAtCode hr hm hrc hps₁ h4w hpzs₁)

/-- `RawPiecewiseInterp.rawValidityCodes L'` is primitive recursive. -/
theorem RawPiecewiseInterp.primrec_rawValidityCodes (L' : Language.{0, 0})
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)] :
    Primrec (RawPiecewiseInterp.rawValidityCodes L') := by
  have hexP : Primrec existsParamCode :=
    primrec₂_existsTupleCode.comp RawPiecewiseInterp.primrec_paramDim
      ((primrec₂_relabelFreeCode (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂).comp
        Primrec.id RawPiecewiseInterp.primrec_paramCode)
  have hdomNE : Primrec domNonemptyCode :=
    RawPiecewiseInterp.primrec₂_forallParamCode.comp Primrec.id
      (primrec_listSupCode.comp
        (Primrec.list_map (Primrec.list_range.comp RawPiecewiseInterp.primrec_numPieces)
          (primrec₂_existsTupleCode.comp RawPiecewiseInterp.primrec₂_dimAt
            ((Primrec.list_getD 0).comp (RawPiecewiseInterp.primrec_domCodes.comp Primrec.fst)
              Primrec.snd)).to₂))
  have hrefl : Primrec fun r : RawPiecewiseInterp ↦
      (List.range r.numPieces).map fun p ↦ reflSentenceCode r p :=
    Primrec.list_map (Primrec.list_range.comp RawPiecewiseInterp.primrec_numPieces)
      primrec_reflSentenceCode
  have hsymm : Primrec fun r : RawPiecewiseInterp ↦
      (List.range r.numPieces).flatMap fun p ↦ (List.range r.numPieces).map fun q ↦
        symmSentenceCode r p q :=
    Primrec.list_flatMap (Primrec.list_range.comp RawPiecewiseInterp.primrec_numPieces)
      (Primrec.list_map
        (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst))
        (primrec_symmSentenceCode.comp ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂
  have htrans : Primrec fun r : RawPiecewiseInterp ↦
      (List.range r.numPieces).flatMap fun p ↦ (List.range r.numPieces).flatMap fun q ↦
        (List.range r.numPieces).map fun s ↦ transSentenceCode r p q s :=
    Primrec.list_flatMap (Primrec.list_range.comp RawPiecewiseInterp.primrec_numPieces)
      (Primrec.list_flatMap
        (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst))
        (Primrec.list_map
          (Primrec.list_range.comp
            (RawPiecewiseInterp.primrec_numPieces.comp (Primrec.fst.comp Primrec.fst)))
          (primrec_transSentenceCode.comp
            ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
              ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
                ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂).to₂).to₂
  have htot : Primrec fun r : RawPiecewiseInterp ↦
      (sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).map fun ps ↦
        funTotSentenceCode r mf.1 mf.2 ps :=
    Primrec.list_flatMap (Primrec.const (sigFuncList L'))
      (Primrec.list_map
        (primrec₂_allTupleLists.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))
        (primrec_funTotSentenceCode.comp
          ((Primrec.fst.comp Primrec.fst).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂
  have hfun : Primrec fun r : RawPiecewiseInterp ↦
      (sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).flatMap fun ps ↦
        (List.range r.numPieces).flatMap fun q₁ ↦ (List.range r.numPieces).map fun q₂ ↦
          funFunSentenceCode r mf.1 mf.2 ps q₁ q₂ :=
    Primrec.list_flatMap (Primrec.const (sigFuncList L'))
      (Primrec.list_flatMap
        (primrec₂_allTupleLists.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.list_flatMap
          (Primrec.list_range.comp
            (RawPiecewiseInterp.primrec_numPieces.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_map
            (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (primrec_funFunSentenceCode.comp
              ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                  ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
                    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))).to₂).to₂).to₂).to₂
  have hcong : Primrec fun r : RawPiecewiseInterp ↦
      (sigFuncList L').flatMap fun mf ↦ (allTupleLists r.numPieces mf.1).flatMap fun ps₁ ↦
        (allTupleLists r.numPieces mf.1).flatMap fun ps₂ ↦
          (List.range r.numPieces).flatMap fun q₁ ↦ (List.range r.numPieces).map fun q₂ ↦
            funCongSentenceCode r mf.1 mf.2 ps₁ ps₂ q₁ q₂ :=
    Primrec.list_flatMap (Primrec.const (sigFuncList L'))
      (Primrec.list_flatMap
        (primrec₂_allTupleLists.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.list_flatMap
          (primrec₂_allTupleLists.comp
            (RawPiecewiseInterp.primrec_numPieces.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.list_flatMap
            (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.list_map
              (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp
                (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
              (primrec_funCongSentenceCode.comp
                ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
                  (Primrec.fst.comp Primrec.fst)))).pair
                  ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
                    (Primrec.fst.comp Primrec.fst)))).pair
                    ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
                        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))))).to₂).to₂).to₂).to₂
      ).to₂
  have hrel : Primrec fun r : RawPiecewiseInterp ↦
      (sigRelList L').flatMap fun mr ↦ (allTupleLists r.numPieces mr.1).flatMap fun ps₁ ↦
        (allTupleLists r.numPieces mr.1).map fun ps₂ ↦ relCongSentenceCode r mr.1 mr.2 ps₁ ps₂ :=
    Primrec.list_flatMap (Primrec.const (sigRelList L'))
      (Primrec.list_flatMap
        (primrec₂_allTupleLists.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.list_map
          (primrec₂_allTupleLists.comp
            (RawPiecewiseInterp.primrec_numPieces.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (primrec_relCongSentenceCode.comp
            ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
              ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
                ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂).to₂).to₂
  have hpair : Primrec fun r : RawPiecewiseInterp ↦ [existsParamCode r, domNonemptyCode r] :=
    Primrec.list_cons.comp hexP (Primrec.list_cons.comp hdomNE (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp hpair hrefl) hsymm) htrans) htot) hfun) hcong) hrel

end PrimrecValidity

/-! ### 3. Exact Correspondence with `PiecewiseInterpretation.validityTheory` -/

section ValidityCorrectness

private lemma encode_sum_inl {α β : Type*} [Encodable α] [Encodable β] (a : α) :
    Encodable.encode (Sum.inl a : α ⊕ β) = 2 * Encodable.encode a := rfl

private lemma encode_sum_inr {α β : Type*} [Encodable α] [Encodable β] (b : β) :
    Encodable.encode (Sum.inr b : α ⊕ β) = 2 * Encodable.encode b + 1 := rfl

private lemma encode_sigma_fin {m : ℕ} {d : Fin m → ℕ} (i : Fin m) (j : Fin (d i)) :
    Encodable.encode (⟨i, j⟩ : Σ k : Fin m, Fin (d k)) = Nat.pair i.val j.val := rfl

private lemma encode_fin {n : ℕ} (x : Fin n) : Encodable.encode x = x.val := rfl

private lemma existsParamCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') :
    existsParamCode r = encodeSentence (r.toInterp hr).existsParam := by
  rw [existsParamCode, PiecewiseInterpretation.existsParam_def, encodeSentence_def,
    encodeFormula_def, ← RawPiecewiseInterp.encode_toInterp_param r hr,
    ← RawPiecewiseInterp.toInterp_paramDim r hr,
    relabelFreeCode_encode (g := (Sum.inr : _ → Empty ⊕ _)) (fun _ ↦ rfl), existsTupleCode_encode]

private lemma domNonemptyCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') :
    domNonemptyCode r = encodeSentence (r.toInterp hr).domNonemptySentence := by
  rw [domNonemptyCode, PiecewiseInterpretation.domNonemptySentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr, ← RawPiecewiseInterp.toInterp_numPieces r hr]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  rw [← listSupCode_encode]
  have hfr : List.range (r.toInterp hr).numPieces =
      (List.finRange (r.toInterp hr).numPieces).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hfr, List.map_map, List.map_ofFn]; refine congrArg listSupCode ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < (r.toInterp hr).numPieces := by simpa using hi
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
    Fin.val_cast]
  rw [← RawPiecewiseInterp.toInterp_dim r hr ⟨i, hi'⟩,
    ← RawPiecewiseInterp.encode_toInterp_dom r hr ⟨i, hi'⟩]
  exact existsTupleCode_encode _

private lemma reflSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p : Fin (r.toInterp hr).numPieces) :
    reflSentenceCode r p.val = encodeSentence ((r.toInterp hr).reflSentence p) := by
  rw [reflSentenceCode, PiecewiseInterpretation.reflSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr, ← RawPiecewiseInterp.toInterp_dim r hr p]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← RawPiecewiseInterp.encode_toInterp_dom r hr p]
  refine congrArg₂ impCode rfl ?_
  exact RawPiecewiseInterp.eqAtCode_encode r hr Sum.inl p p Sum.inr Sum.inr
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma symmSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p q : Fin (r.toInterp hr).numPieces) :
    symmSentenceCode r p.val q.val = encodeSentence ((r.toInterp hr).symmSentence p q) := by
  rw [symmSentenceCode, PiecewiseInterpretation.symmSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr,
    ← RawPiecewiseInterp.toInterp_dim r hr p, ← RawPiecewiseInterp.toInterp_dim r hr q]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  let γ := (Fin (r.toInterp hr).paramDim ⊕ Fin ((r.toInterp hr).dim p)) ⊕
    Fin ((r.toInterp hr).dim q)
  let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl
  let px : Fin ((r.toInterp hr).dim p) → γ := Sum.inl ∘ Sum.inr
  let qy : Fin ((r.toInterp hr).dim q) → γ := Sum.inr
  have henc : (∀ w, 4 * w.val = Encodable.encode (pw w)) ∧
      (∀ j, 4 * j.val + 2 = Encodable.encode (px j)) ∧
      (∀ j, 2 * j.val + 1 = Encodable.encode (qy j)) :=
    ⟨fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega,
      fun j ↦ by change 4 * j.val + 2 = 2 * (2 * j.val + 1); omega,
      fun _ ↦ rfl⟩
  refine congrArg₂ impCode (congrArg₂ andCode (congrArg₂ andCode ?_ ?_) ?_) ?_
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw p px henc.1 henc.2.1
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw q qy henc.1 henc.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw p q px qy henc.1 henc.2.1 henc.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw q p qy px henc.1 henc.2.2 henc.2.1

private lemma transSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (p q s : Fin (r.toInterp hr).numPieces) :
    transSentenceCode r p.val q.val s.val =
      encodeSentence ((r.toInterp hr).transSentence p q s) := by
  rw [transSentenceCode, PiecewiseInterpretation.transSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr,
    ← RawPiecewiseInterp.toInterp_dim r hr p, ← RawPiecewiseInterp.toInterp_dim r hr q,
    ← RawPiecewiseInterp.toInterp_dim r hr s]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  let γ := ((Fin (r.toInterp hr).paramDim ⊕ Fin ((r.toInterp hr).dim p)) ⊕
    Fin ((r.toInterp hr).dim q)) ⊕ Fin ((r.toInterp hr).dim s)
  let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let px : Fin ((r.toInterp hr).dim p) → γ := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let py : Fin ((r.toInterp hr).dim q) → γ := Sum.inl ∘ Sum.inr
  let pz : Fin ((r.toInterp hr).dim s) → γ := Sum.inr
  have henc : (∀ w, 8 * w.val = Encodable.encode (pw w)) ∧
      (∀ j, 8 * j.val + 4 = Encodable.encode (px j)) ∧
      (∀ j, 4 * j.val + 2 = Encodable.encode (py j)) ∧
      (∀ j, 2 * j.val + 1 = Encodable.encode (pz j)) :=
    ⟨fun w ↦ by change 8 * w.val = 2 * (2 * (2 * w.val)); omega,
      fun j ↦ by change 8 * j.val + 4 = 2 * (2 * (2 * j.val + 1)); omega,
      fun j ↦ by change 4 * j.val + 2 = 2 * (2 * j.val + 1); omega,
      fun _ ↦ rfl⟩
  refine congrArg₂ impCode (congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode
    (congrArg₂ andCode ?_ ?_) ?_) ?_) ?_) ?_
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw p px henc.1 henc.2.1
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw q py henc.1 henc.2.2.1
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw s pz henc.1 henc.2.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw p q px py henc.1 henc.2.1 henc.2.2.1
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw q s py pz henc.1 henc.2.2.1 henc.2.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw p s px pz henc.1 henc.2.1 henc.2.2.2

private lemma funTotSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces) :
    funTotSentenceCode r m (ComputableLanguage.encodeFunc f) (List.ofFn fun i ↦ (ps i).val) =
      encodeSentence ((r.toInterp hr).funTotSentence f ps) := by
  rw [funTotSentenceCode, PiecewiseInterpretation.funTotSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  have hds : ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps i) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hds, ← forallSigmaCode_encode]; refine congrArg (forallSigmaCode _) ?_
  refine congrArg₂ impCode ?_ ?_
  · rw [← listInfCode_encode]
    have hfr : List.range m = (List.finRange m).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hget : (List.ofFn fun k : Fin m ↦ (ps k).val).getD i 0 = (ps ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    let γ := Fin (r.toInterp hr).paramDim ⊕ (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps k)))
    rw [hget]
    exact RawPiecewiseInterp.domAtCode_encode r hr (Sum.inl : _ → γ) (ps ⟨i, hi'⟩)
      (fun j ↦ Sum.inr ⟨⟨i, hi'⟩, j⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [← listSupCode_encode, ← RawPiecewiseInterp.toInterp_numPieces r hr]
    have hfr : List.range (r.toInterp hr).numPieces =
        (List.finRange (r.toInterp hr).numPieces).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hfr, List.map_map, List.map_ofFn]; refine congrArg listSupCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < (r.toInterp hr).numPieces := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    rw [← RawPiecewiseInterp.toInterp_dim r hr ⟨i, hi'⟩, ← existsTupleCode_encode]
    refine congrArg (existsTupleCode _) ?_
    let γ := (Fin (r.toInterp hr).paramDim ⊕ (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps k)))) ⊕
      Fin ((r.toInterp hr).dim ⟨i, hi'⟩)
    let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl
    let pzs : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps k)) → γ :=
      fun k j ↦ Sum.inl (Sum.inr ⟨k, j⟩)
    have hpw : ∀ w, 4 * w.val = Encodable.encode (pw w) := fun w ↦ by
      change 4 * w.val = 2 * (2 * w.val); omega
    have hpzs : ∀ k j, 4 * Nat.pair k.val j.val + 2 = Encodable.encode (pzs k j) := fun k j ↦ by
      change 4 * Nat.pair k.val j.val + 2 = 2 * (2 * Nat.pair k.val j.val + 1); omega
    refine congrArg₂ andCode ?_ ?_
    · exact RawPiecewiseInterp.domAtCode_encode r hr pw ⟨i, hi'⟩ Sum.inr hpw (fun _ ↦ rfl)
    · exact RawPiecewiseInterp.funAtCode_encode r hr pw f ps ⟨i, hi'⟩ pzs Sum.inr
        hpw hpzs (fun _ ↦ rfl)

private lemma funFunSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (f : L'.Functions m)
    (ps : Fin m → Fin (r.toInterp hr).numPieces) (q₁ q₂ : Fin (r.toInterp hr).numPieces) :
    funFunSentenceCode r m (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ (ps i).val) q₁.val q₂.val =
      encodeSentence ((r.toInterp hr).funFunSentence f ps q₁ q₂) := by
  rw [funFunSentenceCode, PiecewiseInterpretation.funFunSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  have hds : ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps i) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hds, ← forallSigmaCode_encode, ← RawPiecewiseInterp.toInterp_dim r hr q₁,
    ← RawPiecewiseInterp.toInterp_dim r hr q₂]
  refine congrArg (forallSigmaCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  let γ := ((Fin (r.toInterp hr).paramDim ⊕ (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps k)))) ⊕
    Fin ((r.toInterp hr).dim q₁)) ⊕ Fin ((r.toInterp hr).dim q₂)
  let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let pzs : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps k)) → γ :=
    fun k j ↦ Sum.inl (Sum.inl (Sum.inr ⟨k, j⟩))
  let py₁ : Fin ((r.toInterp hr).dim q₁) → γ := Sum.inl ∘ Sum.inr
  let py₂ : Fin ((r.toInterp hr).dim q₂) → γ := Sum.inr
  have henc : (∀ w, 8 * w.val = Encodable.encode (pw w)) ∧
      (∀ k j, 8 * Nat.pair k.val j.val + 4 = Encodable.encode (pzs k j)) ∧
      (∀ j, 4 * j.val + 2 = Encodable.encode (py₁ j)) ∧
      (∀ j, 2 * j.val + 1 = Encodable.encode (py₂ j)) :=
    ⟨fun w ↦ by change 8 * w.val = 2 * (2 * (2 * w.val)); omega,
      fun k j ↦ by
        change 8 * Nat.pair k.val j.val + 4 = 2 * (2 * (2 * Nat.pair k.val j.val + 1))
        omega,
      fun j ↦ by change 4 * j.val + 2 = 2 * (2 * j.val + 1); omega,
      fun _ ↦ rfl⟩
  refine congrArg₂ impCode ?_ ?_
  · have hinf : listInfCode ((List.range m).map fun i ↦
        r.domAtCode ((List.ofFn fun k ↦ (ps k).val).getD i 0)
          (fun w ↦ 8 * w) (fun j ↦ 8 * Nat.pair i j + 4)) =
        encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
          (r.toInterp hr).domAt pw (ps i) (pzs i))) := by
      rw [← listInfCode_encode]
      have hfr : List.range m = (List.finRange m).map Fin.val :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < m := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
        Fin.val_cast]
      have hget : (List.ofFn fun k : Fin m ↦ (ps k).val).getD i 0 = (ps ⟨i, hi'⟩).val := by
        simp [List.getD_eq_getElem?_getD, hi']
      rw [hget]
      exact RawPiecewiseInterp.domAtCode_encode r hr pw (ps ⟨i, hi'⟩) (pzs ⟨i, hi'⟩)
        henc.1 (henc.2.1 ⟨i, hi'⟩)
    refine congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode hinf ?_) ?_)
      ?_) ?_
    · exact RawPiecewiseInterp.domAtCode_encode r hr pw q₁ py₁ henc.1 henc.2.2.1
    · exact RawPiecewiseInterp.domAtCode_encode r hr pw q₂ py₂ henc.1 henc.2.2.2
    · exact RawPiecewiseInterp.funAtCode_encode r hr pw f ps q₁ pzs py₁
        henc.1 henc.2.1 henc.2.2.1
    · exact RawPiecewiseInterp.funAtCode_encode r hr pw f ps q₂ pzs py₂
        henc.1 henc.2.1 henc.2.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw q₁ q₂ py₁ py₂ henc.1 henc.2.2.1 henc.2.2.2

private lemma funCongSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (f : L'.Functions m)
    (ps₁ ps₂ : Fin m → Fin (r.toInterp hr).numPieces) (q₁ q₂ : Fin (r.toInterp hr).numPieces) :
    funCongSentenceCode r m (ComputableLanguage.encodeFunc f)
        (List.ofFn fun i ↦ (ps₁ i).val) (List.ofFn fun i ↦ (ps₂ i).val) q₁.val q₂.val =
      encodeSentence ((r.toInterp hr).funCongSentence f ps₁ ps₂ q₁ q₂) := by
  rw [funCongSentenceCode, PiecewiseInterpretation.funCongSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  have hds₁ : ((List.ofFn fun i ↦ (ps₁ i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps₁ i) := by
    simp [List.map_ofFn, Function.comp_def]
  have hds₂ : ((List.ofFn fun i ↦ (ps₂ i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps₂ i) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hds₁, hds₂, ← forallSigmaCode_encode, ← RawPiecewiseInterp.toInterp_dim r hr q₁,
    ← RawPiecewiseInterp.toInterp_dim r hr q₂]
  refine congrArg (forallSigmaCode _) ?_
  rw [← forallSigmaCode_encode]; refine congrArg (forallSigmaCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  rw [← forallTupleCode_encode]; refine congrArg (forallTupleCode _) ?_
  let γ := (((Fin (r.toInterp hr).paramDim ⊕ (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps₁ k)))) ⊕
    (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps₂ k)))) ⊕ Fin ((r.toInterp hr).dim q₁)) ⊕
    Fin ((r.toInterp hr).dim q₂)
  let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let pzs₁ : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps₁ k)) → γ :=
    fun k j ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨k, j⟩)))
  let pzs₂ : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps₂ k)) → γ :=
    fun k j ↦ Sum.inl (Sum.inl (Sum.inr ⟨k, j⟩))
  let py₁ : Fin ((r.toInterp hr).dim q₁) → γ := Sum.inl ∘ Sum.inr
  let py₂ : Fin ((r.toInterp hr).dim q₂) → γ := Sum.inr
  have henc : (∀ w, 16 * w.val = Encodable.encode (pw w)) ∧
      (∀ k j, 16 * Nat.pair k.val j.val + 8 = Encodable.encode (pzs₁ k j)) ∧
      (∀ k j, 8 * Nat.pair k.val j.val + 4 = Encodable.encode (pzs₂ k j)) ∧
      (∀ j, 4 * j.val + 2 = Encodable.encode (py₁ j)) ∧
      (∀ j, 2 * j.val + 1 = Encodable.encode (py₂ j)) :=
    ⟨fun w ↦ by change 16 * w.val = 2 * (2 * (2 * (2 * w.val))); omega,
      fun k j ↦ by
        change 16 * Nat.pair k.val j.val + 8 = 2 * (2 * (2 * (2 * Nat.pair k.val j.val + 1)))
        omega,
      fun k j ↦ by
        change 8 * Nat.pair k.val j.val + 4 = 2 * (2 * (2 * Nat.pair k.val j.val + 1)); omega,
      fun j ↦ by change 4 * j.val + 2 = 2 * (2 * j.val + 1); omega,
      fun _ ↦ rfl⟩
  have hfr : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hd₁ : listInfCode ((List.range m).map fun i ↦
      r.domAtCode ((List.ofFn fun k ↦ (ps₁ k).val).getD i 0)
        (fun w ↦ 16 * w) (fun j ↦ 16 * Nat.pair i j + 8)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).domAt pw (ps₁ i) (pzs₁ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hget : (List.ofFn fun k : Fin m ↦ (ps₁ k).val).getD i 0 = (ps₁ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hget]
    exact RawPiecewiseInterp.domAtCode_encode r hr pw (ps₁ ⟨i, hi'⟩) (pzs₁ ⟨i, hi'⟩)
      henc.1 (henc.2.1 ⟨i, hi'⟩)
  have hd₂ : listInfCode ((List.range m).map fun i ↦
      r.domAtCode ((List.ofFn fun k ↦ (ps₂ k).val).getD i 0)
        (fun w ↦ 16 * w) (fun j ↦ 8 * Nat.pair i j + 4)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).domAt pw (ps₂ i) (pzs₂ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hget : (List.ofFn fun k : Fin m ↦ (ps₂ k).val).getD i 0 = (ps₂ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hget]
    exact RawPiecewiseInterp.domAtCode_encode r hr pw (ps₂ ⟨i, hi'⟩) (pzs₂ ⟨i, hi'⟩)
      henc.1 (henc.2.2.1 ⟨i, hi'⟩)
  have heqs : listInfCode ((List.range m).map fun i ↦
      r.eqAtCode ((List.ofFn fun k ↦ (ps₁ k).val).getD i 0)
        ((List.ofFn fun k ↦ (ps₂ k).val).getD i 0)
        (fun w ↦ 16 * w) (fun j ↦ 16 * Nat.pair i j + 8) (fun j ↦ 8 * Nat.pair i j + 4)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hg₁ : (List.ofFn fun k : Fin m ↦ (ps₁ k).val).getD i 0 = (ps₁ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    have hg₂ : (List.ofFn fun k : Fin m ↦ (ps₂ k).val).getD i 0 = (ps₂ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hg₁, hg₂]
    exact RawPiecewiseInterp.eqAtCode_encode r hr pw (ps₁ ⟨i, hi'⟩) (ps₂ ⟨i, hi'⟩)
      (pzs₁ ⟨i, hi'⟩) (pzs₂ ⟨i, hi'⟩) henc.1 (henc.2.1 ⟨i, hi'⟩) (henc.2.2.1 ⟨i, hi'⟩)
  refine congrArg₂ impCode
    (congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode
      (congrArg₂ andCode (congrArg₂ andCode hd₁ hd₂) ?_) ?_) heqs) ?_) ?_) ?_
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw q₁ py₁ henc.1 henc.2.2.2.1
  · exact RawPiecewiseInterp.domAtCode_encode r hr pw q₂ py₂ henc.1 henc.2.2.2.2
  · exact RawPiecewiseInterp.eqAtCode_encode r hr pw q₁ q₂ py₁ py₂
      henc.1 henc.2.2.2.1 henc.2.2.2.2
  · exact RawPiecewiseInterp.funAtCode_encode r hr pw f ps₁ q₁ pzs₁ py₁
      henc.1 henc.2.1 henc.2.2.2.1
  · exact RawPiecewiseInterp.funAtCode_encode r hr pw f ps₂ q₂ pzs₂ py₂
      henc.1 henc.2.2.1 henc.2.2.2.2

private lemma relCongSentenceCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {m : ℕ} (R : L'.Relations m)
    (ps₁ ps₂ : Fin m → Fin (r.toInterp hr).numPieces) :
    relCongSentenceCode r m (ComputableLanguage.encodeRel R)
        (List.ofFn fun i ↦ (ps₁ i).val) (List.ofFn fun i ↦ (ps₂ i).val) =
      encodeSentence ((r.toInterp hr).relCongSentence R ps₁ ps₂) := by
  rw [relCongSentenceCode, PiecewiseInterpretation.relCongSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  have hds₁ : ((List.ofFn fun i ↦ (ps₁ i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps₁ i) := by
    simp [List.map_ofFn, Function.comp_def]
  have hds₂ : ((List.ofFn fun i ↦ (ps₂ i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps₂ i) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hds₁, hds₂, ← forallSigmaCode_encode]; refine congrArg (forallSigmaCode _) ?_
  rw [← forallSigmaCode_encode]; refine congrArg (forallSigmaCode _) ?_
  let γ := (Fin (r.toInterp hr).paramDim ⊕ (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps₁ k)))) ⊕
    (Σ k : Fin m, Fin ((r.toInterp hr).dim (ps₂ k)))
  let pw : Fin (r.toInterp hr).paramDim → γ := Sum.inl ∘ Sum.inl
  let pzs₁ : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps₁ k)) → γ :=
    fun k j ↦ Sum.inl (Sum.inr ⟨k, j⟩)
  let pzs₂ : ∀ k : Fin m, Fin ((r.toInterp hr).dim (ps₂ k)) → γ := fun k j ↦ Sum.inr ⟨k, j⟩
  have henc : (∀ w, 4 * w.val = Encodable.encode (pw w)) ∧
      (∀ k j, 4 * Nat.pair k.val j.val + 2 = Encodable.encode (pzs₁ k j)) ∧
      (∀ k j, 2 * Nat.pair k.val j.val + 1 = Encodable.encode (pzs₂ k j)) :=
    ⟨fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega,
      fun k j ↦ by change 4 * Nat.pair k.val j.val + 2 = 2 * (2 * Nat.pair k.val j.val + 1); omega,
      fun _ _ ↦ rfl⟩
  have hfr : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hd₁ : listInfCode ((List.range m).map fun i ↦
      r.domAtCode ((List.ofFn fun k ↦ (ps₁ k).val).getD i 0)
        (fun w ↦ 4 * w) (fun j ↦ 4 * Nat.pair i j + 2)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).domAt pw (ps₁ i) (pzs₁ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hget : (List.ofFn fun k : Fin m ↦ (ps₁ k).val).getD i 0 = (ps₁ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hget]
    exact RawPiecewiseInterp.domAtCode_encode r hr pw (ps₁ ⟨i, hi'⟩) (pzs₁ ⟨i, hi'⟩)
      henc.1 (henc.2.1 ⟨i, hi'⟩)
  have hd₂ : listInfCode ((List.range m).map fun i ↦
      r.domAtCode ((List.ofFn fun k ↦ (ps₂ k).val).getD i 0)
        (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).domAt pw (ps₂ i) (pzs₂ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hget : (List.ofFn fun k : Fin m ↦ (ps₂ k).val).getD i 0 = (ps₂ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hget]
    exact RawPiecewiseInterp.domAtCode_encode r hr pw (ps₂ ⟨i, hi'⟩) (pzs₂ ⟨i, hi'⟩)
      henc.1 (henc.2.2 ⟨i, hi'⟩)
  have heqs : listInfCode ((List.range m).map fun i ↦
      r.eqAtCode ((List.ofFn fun k ↦ (ps₁ k).val).getD i 0)
        ((List.ofFn fun k ↦ (ps₂ k).val).getD i 0)
        (fun w ↦ 4 * w) (fun j ↦ 4 * Nat.pair i j + 2) (fun j ↦ 2 * Nat.pair i j + 1)) =
      encodeBoundedFormula (listInf (List.ofFn fun i : Fin m ↦
        (r.toInterp hr).eqAt pw (ps₁ i) (ps₂ i) (pzs₁ i) (pzs₂ i))) := by
    rw [← listInfCode_encode, hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hg₁ : (List.ofFn fun k : Fin m ↦ (ps₁ k).val).getD i 0 = (ps₁ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    have hg₂ : (List.ofFn fun k : Fin m ↦ (ps₂ k).val).getD i 0 = (ps₂ ⟨i, hi'⟩).val := by
      simp [List.getD_eq_getElem?_getD, hi']
    rw [hg₁, hg₂]
    exact RawPiecewiseInterp.eqAtCode_encode r hr pw (ps₁ ⟨i, hi'⟩) (ps₂ ⟨i, hi'⟩)
      (pzs₁ ⟨i, hi'⟩) (pzs₂ ⟨i, hi'⟩) henc.1 (henc.2.1 ⟨i, hi'⟩) (henc.2.2 ⟨i, hi'⟩)
  refine congrArg₂ impCode (congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode hd₁ hd₂) heqs)
    ?_) ?_
  · exact RawPiecewiseInterp.relAtCode_encode r hr pw R ps₁ pzs₁ henc.1 henc.2.1
  · exact RawPiecewiseInterp.relAtCode_encode r hr pw R ps₂ pzs₂ henc.1 henc.2.2

/-- Exact correspondence between `RawPiecewiseInterp.rawValidityCodes L' r` and the Gödel codes
of `(r.toInterp hr).validityTheory`. -/
theorem RawPiecewiseInterp.rawValidityCodes_toInterp {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (c : ℕ) :
    c ∈ r.rawValidityCodes L' ↔
      ∃ σ ∈ (r.toInterp hr).validityTheory, encodeSentence σ = c := by
  rw [rawValidityCodes, PiecewiseInterpretation.validityTheory_def,
    ← RawPiecewiseInterp.toInterp_numPieces r hr]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap, List.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Sigma.exists]
  constructor
  · rintro ((((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, q, hq, rfl⟩) |
        ⟨p, hp, q, hq, s, hs, rfl⟩) | ⟨mf, hmf, ps, hps, rfl⟩) |
        ⟨mf, hmf, ps, hps, q₁, hq₁, q₂, hq₂, rfl⟩) |
        ⟨mf, hmf, ps₁, hps₁, ps₂, hps₂, q₁, hq₁, q₂, hq₂, rfl⟩) |
        ⟨mr, hmr, ps₁, hps₁, ps₂, hps₂, rfl⟩)
    · exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl rfl))))))),
        (existsParamCode_encode r hr).symm⟩
    · exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))),
        (domNonemptyCode_encode r hr).symm⟩
    · exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨⟨p, hp⟩, rfl⟩)))))),
        (reflSentenceCode_encode r hr ⟨p, hp⟩).symm⟩
    · exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inr ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩))))),
        (symmSentenceCode_encode r hr ⟨p, hp⟩ ⟨q, hq⟩).symm⟩
    · exact ⟨_, .inl (.inl (.inl (.inl (.inr ⟨(⟨p, hp⟩, ⟨q, hq⟩, ⟨s, hs⟩), rfl⟩)))),
        (transSentenceCode_encode r hr ⟨p, hp⟩ ⟨q, hq⟩ ⟨s, hs⟩).symm⟩
    · obtain ⟨f, hf⟩ := exists_of_mem_sigFuncList hmf
      rw [allTupleLists_eq, List.mem_map] at hps; obtain ⟨ps', _, rfl⟩ := hps
      exact ⟨_, .inl (.inl (.inl (.inr ⟨_, f, ps', rfl⟩))),
        by rw [← hf]; exact (funTotSentenceCode_encode r hr f ps').symm⟩
    · obtain ⟨f, hf⟩ := exists_of_mem_sigFuncList hmf
      rw [allTupleLists_eq, List.mem_map] at hps; obtain ⟨ps', _, rfl⟩ := hps
      exact ⟨_, .inl (.inl (.inr ⟨_, f, (ps', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩), rfl⟩)),
        by rw [← hf]; exact (funFunSentenceCode_encode r hr f ps' ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩).symm⟩
    · obtain ⟨f, hf⟩ := exists_of_mem_sigFuncList hmf
      rw [allTupleLists_eq, List.mem_map] at hps₁ hps₂
      obtain ⟨ps₁', _, rfl⟩ := hps₁; obtain ⟨ps₂', _, rfl⟩ := hps₂
      exact ⟨_, .inl (.inr ⟨_, f, (ps₁', ps₂', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩), rfl⟩),
        by rw [← hf]; exact (funCongSentenceCode_encode r hr f ps₁' ps₂' ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩).symm⟩
    · obtain ⟨R, hR⟩ := exists_of_mem_sigRelList hmr
      rw [allTupleLists_eq, List.mem_map] at hps₁ hps₂
      obtain ⟨ps₁', _, rfl⟩ := hps₁; obtain ⟨ps₂', _, rfl⟩ := hps₂
      exact ⟨_, .inr ⟨_, R, (ps₁', ps₂'), rfl⟩,
        by rw [← hR]; exact (relCongSentenceCode_encode r hr R ps₁' ps₂').symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    rcases hσ with ((((((((rfl | rfl) | ⟨p, rfl⟩) | ⟨⟨p, q⟩, rfl⟩) |
        ⟨⟨p, q, s⟩, rfl⟩) | ⟨m, f, ps, rfl⟩) | ⟨m, f, ⟨ps, q₁, q₂⟩, rfl⟩) |
        ⟨m, f, ⟨ps₁, ps₂, q₁, q₂⟩, rfl⟩) | ⟨m, R, ⟨ps₁, ps₂⟩, rfl⟩)
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (existsParamCode_encode r hr).symm)))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (domNonemptyCode_encode r hr).symm)))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨p.val, p.isLt,
        reflSentenceCode_encode r hr p⟩))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨p.val, p.isLt, q.val, q.isLt,
        symmSentenceCode_encode r hr p q⟩)))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨p.val, p.isLt, q.val, q.isLt, s.val, s.isLt,
        transSentenceCode_encode r hr p q s⟩))))
    · exact .inl (.inl (.inl (.inr ⟨(m, ComputableLanguage.encodeFunc f), mem_sigFuncList f,
        List.ofFn fun i ↦ (ps i).val, mem_allTupleLists_iff _ ps,
        funTotSentenceCode_encode r hr f ps⟩)))
    · exact .inl (.inl (.inr ⟨(m, ComputableLanguage.encodeFunc f), mem_sigFuncList f,
        List.ofFn fun i ↦ (ps i).val, mem_allTupleLists_iff _ ps,
        q₁.val, q₁.isLt, q₂.val, q₂.isLt, funFunSentenceCode_encode r hr f ps q₁ q₂⟩))
    · exact .inl (.inr ⟨(m, ComputableLanguage.encodeFunc f), mem_sigFuncList f,
        List.ofFn fun i ↦ (ps₁ i).val, mem_allTupleLists_iff _ ps₁,
        List.ofFn fun i ↦ (ps₂ i).val, mem_allTupleLists_iff _ ps₂,
        q₁.val, q₁.isLt, q₂.val, q₂.isLt,
        funCongSentenceCode_encode r hr f ps₁ ps₂ q₁ q₂⟩)
    · exact .inr ⟨(m, ComputableLanguage.encodeRel R), mem_sigRelList R,
        List.ofFn fun i ↦ (ps₁ i).val, mem_allTupleLists_iff _ ps₁,
        List.ofFn fun i ↦ (ps₂ i).val, mem_allTupleLists_iff _ ps₂,
        relCongSentenceCode_encode r hr R ps₁ ps₂⟩

/-- Exact correspondence between `I.toRaw.rawValidityCodes L'` and the Gödel codes of
`I.validityTheory`. -/
@[simp]
theorem PiecewiseInterpretation.rawValidityCodes_toRaw {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') (c : ℕ) :
    c ∈ I.toRaw.rawValidityCodes L' ↔ ∃ σ ∈ I.validityTheory, encodeSentence σ = c := by
  have h := RawPiecewiseInterp.rawValidityCodes_toInterp I.toRaw I.wellFormed_toRaw c
  rwa [PiecewiseInterpretation.toInterp_toRaw I] at h

end ValidityCorrectness

end FirstOrder.Language
