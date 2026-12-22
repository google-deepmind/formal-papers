module

public import PaperLib.ModelTheory.Interpretation.PiecewiseRaw

import PaperLib.ModelTheory.Decidability.EffectiveSyntax
import PaperLib.ModelTheory.Interpretation.PiecewiseInterpretation
import PaperLib.ModelTheory.Interpretation.SyntaxCodeMaps
import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Translation Coding for Piecewise Interpretations

This module defines the primitive-recursive Gödel-code compilation `translateSentenceCode` of
`PiecewiseInterpretation.translateSentence` on `RawPiecewiseInterp` over finite computable target
signatures, proves primitive recursiveness (`primrec₂_translateSentenceCode`), establishes exact
agreement with `translateSentence` (`translateSentenceCode_toInterp`,
`translateSentenceCode_toRaw`), and deduces computability of `encodeSentence ∘ I.translateSentence`
`PiecewiseInterpretation` (`computable_encodeSentence_translateSentence`).

## Main declarations

- `FirstOrder.Language.RawPiecewiseInterp.translateSentenceCode`: primitive-recursive Gödel-code
  compilation of `translateSentence`.
- `FirstOrder.Language.RawPiecewiseInterp.primrec₂_translateSentenceCode`: binary primitive
  recursiveness of `translateSentenceCode`.
- `FirstOrder.Language.RawPiecewiseInterp.translateSentenceCode_toInterp`,
  `FirstOrder.Language.PiecewiseInterpretation.translateSentenceCode_toRaw`: exact correctness
  of `translateSentenceCode` with respect to `PiecewiseInterpretation.translateSentence`.
- `FirstOrder.Language.computable_encodeSentence_translateSentence`: computability of sentence
  translation on Gödel codes for any fixed `PiecewiseInterpretation` over finite signatures.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula

/-! ### 1. Term-Graph and Tuple-Evaluation Code Combinators -/

section CompileTerms

private def argVarCode (scale i v : ℕ) : ℕ :=
  if v % 2 = 0 then 4 * (v / 2)
  else if (v / 2) % 2 = 0 then scale * (v / 4) + 2 else 2 * Nat.pair i (v / 4) + 1

private lemma primrec₂_argVarCode (scale : ℕ) : Primrec₂ (argVarCode scale) := by
  have hv2 : Primrec fun p : ℕ × ℕ ↦ p.2 / 2 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hv4 : Primrec fun p : ℕ × ℕ ↦ p.2 / 4 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 4)
  exact (Primrec.ite (Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 4) hv2)
    (Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp hv2 (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const scale) hv4) (Primrec.const 2))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp Primrec.fst hv4))))).to₂

private def termFormulaExList (r : RawPiecewiseInterp) (pk : List ℕ) (tc : ℕ) : List ℕ :=
  let body := tc.unpair.2
  match tc.unpair.1 with
  | 0 =>
    let p := pk.getD (body / 2) 0
    (List.range r.numPieces).map fun q ↦
      r.eqAtCode p q (fun w ↦ 2 * w)
        (fun j ↦ 2 * (2 * Nat.pair body j) + 1)
        (fun j ↦ 2 * (2 * j + 1) + 1)
  | 1 =>
    let m := body.unpair.1
    let fCode := body.unpair.2.unpair.1
    let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let subTables := args.map fun x ↦ if _ : x < tc then termFormulaExList r pk x else []
    (List.range r.numPieces).map fun q ↦
      listSupCode ((allTupleLists r.numPieces m).map fun ps ↦
        let dps := ps.map fun p ↦ r.dimList.getD p 0
        existsSigmaCode dps
          (andCode
            (listInfCode ((List.range m).map fun i ↦
              let pi := ps.getD i 0
              let sub := (subTables.getD i []).getD pi 0
              andCode
                (r.domAtCode pi (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1))
                (relabelFreeCode (argVarCode 8 i) sub)))
            (r.funAtCode m fCode ps q (fun w ↦ 4 * w) (fun i j ↦ 2 * Nat.pair i j + 1)
              (fun j ↦ 8 * j + 6))))
  | _ => []
termination_by tc

private def termExB0 (r : RawPiecewiseInterp) (pk : List ℕ) (body : ℕ) : List ℕ :=
  let p := pk.getD (body / 2) 0
  (List.range r.numPieces).map fun q ↦
    r.eqAtCode p q (fun w ↦ 2 * w)
      (fun j ↦ 2 * (2 * Nat.pair body j) + 1)
      (fun j ↦ 2 * (2 * j + 1) + 1)

private lemma primrec_termExB0 {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fpk : α → List ℕ} {fbody : α → ℕ}
    (hr : Primrec fr) (hpk : Primrec fpk) (hbody : Primrec fbody) :
    Primrec fun a ↦ termExB0 (fr a) (fpk a) (fbody a) :=
  Primrec.list_map (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp hr))
    (RawPiecewiseInterp.primrec_eqAtCode (hr.comp Primrec.fst)
      ((Primrec.list_getD 0).comp (hpk.comp Primrec.fst)
        (Primrec.nat_div.comp (hbody.comp Primrec.fst) (Primrec.const 2)))
      Primrec.snd
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (hbody.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))).to₂
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))).to₂).to₂

private def termExConjs (r : RawPiecewiseInterp) (m : ℕ) (subTables : List (List ℕ))
    (ps : List ℕ) : ℕ :=
  listInfCode ((List.range m).map fun i ↦
    let pi := ps.getD i 0
    let sub := (subTables.getD i []).getD pi 0
    andCode
      (r.domAtCode pi (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1))
      (relabelFreeCode (argVarCode 8 i) sub))

private lemma primrec_termExConjs {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm : α → ℕ} {fsub : α → List (List ℕ)} {fps : α → List ℕ}
    (hr : Primrec fr) (hm : Primrec fm) (hsub : Primrec fsub) (hps : Primrec fps) :
    Primrec fun a ↦ termExConjs (fr a) (fm a) (fsub a) (fps a) := by
  have hdomConjs := RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst (α := α × ℕ) (β := ℕ)))
        Primrec.snd))).to₂
  have hsubIdx := (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List ℕ)).comp (hsub.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd)
  have htv : Primrec₂ fun (p : α × ℕ) (v : ℕ) ↦ argVarCode 8 p.2 v :=
    ((primrec₂_argVarCode 8).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp hm)
    (primrec₂_andCode.comp hdomConjs
      ((primrec₂_relabelFreeCode htv).comp Primrec.id hsubIdx)).to₂)

private def termExEntry (r : RawPiecewiseInterp) (m fCode : ℕ) (subTables : List (List ℕ))
    (q : ℕ) (ps : List ℕ) : ℕ :=
  existsSigmaCode (ps.map fun p ↦ r.dimList.getD p 0)
    (andCode (termExConjs r m subTables ps)
      (r.funAtCode m fCode ps q (fun w ↦ 4 * w) (fun i j ↦ 2 * Nat.pair i j + 1)
        (fun j ↦ 8 * j + 6)))

private lemma primrec_termExEntry {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm ff fq : α → ℕ} {fsub : α → List (List ℕ)}
    {fps : α → List ℕ} (hr : Primrec fr) (hm : Primrec fm) (hf : Primrec ff)
    (hsub : Primrec fsub) (hq : Primrec fq) (hps : Primrec fps) :
    Primrec fun a ↦ termExEntry (fr a) (fm a) (ff a) (fsub a) (fq a) (fps a) :=
  primrec₂_existsSigmaCode.comp
    (Primrec.list_map hps
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd).to₂)
    (primrec₂_andCode.comp
      (primrec_termExConjs hr hm hsub hps)
      (RawPiecewiseInterp.primrec_funAtCode hr hm hf hps hq
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd)
          (Primrec.const 6)).to₂))

private def termExB1 (r : RawPiecewiseInterp) (m fCode : ℕ) (subTables : List (List ℕ)) :
    List ℕ :=
  (List.range r.numPieces).map fun q ↦
    listSupCode ((allTupleLists r.numPieces m).map (termExEntry r m fCode subTables q))

private lemma primrec_termExB1 {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fm ff : α → ℕ} {fsub : α → List (List ℕ)}
    (hr : Primrec fr) (hm : Primrec fm) (hf : Primrec ff) (hsub : Primrec fsub) :
    Primrec fun a ↦ termExB1 (fr a) (fm a) (ff a) (fsub a) :=
  Primrec.list_map (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp hr))
    (primrec_listSupCode.comp (Primrec.list_map
      (primrec₂_allTupleLists.comp
        (RawPiecewiseInterp.primrec_numPieces.comp (hr.comp Primrec.fst)) (hm.comp Primrec.fst))
      (primrec_termExEntry (hr.comp (Primrec.fst.comp Primrec.fst))
        (hm.comp (Primrec.fst.comp Primrec.fst)) (hf.comp (Primrec.fst.comp Primrec.fst))
        (hsub.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂)).to₂

private lemma primrec₂_termFormulaExList :
    Primrec₂ fun (a : RawPiecewiseInterp × List ℕ) (tc : ℕ) ↦
      termFormulaExList a.1 a.2 tc := by
  let A := RawPiecewiseInterp × List ℕ
  let F := fun (a : A) (tc : ℕ) ↦ Encodable.encode (termFormulaExList a.1 a.2 tc)
  have hlen : Primrec fun p : A × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hr : Primrec fun p : A × List ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hpk : Primrec fun p : A × List ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hb0 := primrec_termExB0 hr hpk hbody
  have hm := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hfCode := Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp hbody)))
  have hargs := (Primrec.ofNat (List ℕ)).comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hbody))))
  have hsubTables := Primrec.list_map hargs ((Primrec.ofNat (List ℕ)).comp
    ((Primrec.list_getD 0).comp
      (Primrec.snd.comp (Primrec.fst (α := A × List ℕ) (β := ℕ))) Primrec.snd)).to₂
  have hb1 := primrec_termExB1 hr hm hfCode hsubTables
  have hstep := (Primrec.option_some.comp (Primrec.encode.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hb0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1 (Primrec.const []))))).to₂
  have hF : Primrec₂ F := Primrec.nat_strong_rec F hstep fun a tc ↦ by
    dsimp only [F]; conv_rhs => rw [termFormulaExList]
    simp only [List.length_map, List.length_range, Option.some.injEq, Encodable.encode_inj]
    rcases h : tc.unpair.1 with _ | _ | _
    · simp [termExB0]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, termExB1]
      have hsub : ((Denumerable.ofNat (List ℕ) tc.unpair.2.unpair.2.unpair.2).map fun x ↦
          Denumerable.ofNat (List ℕ)
            (((List.range tc).map fun n ↦
              Encodable.encode (termFormulaExList a.1 a.2 n)).getD x 0)) =
          (Denumerable.ofNat (List ℕ) tc.unpair.2.unpair.2.unpair.2).map fun x ↦
            if _ : x < tc then termFormulaExList a.1 a.2 x else [] := by
        apply List.map_congr_left; intro x _
        by_cases hlt : x < tc
        · simp [hlt, List.getD_eq_getElem?_getD]
        · simp [hlt, List.getD_eq_getElem?_getD]
      rw [hsub]
      refine List.map_congr_left fun q _ ↦ congrArg listSupCode
        (List.map_congr_left fun ps _ ↦ ?_)
      rfl
    · simp
  exact ((Primrec.ofNat (List ℕ)).comp₂ hF).of_eq fun a tc ↦ by simp [F]

private lemma termFormulaExList_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {k : ℕ}
    (pk : Fin k → Fin (r.toInterp hr).numPieces) (t : L'.Term (Empty ⊕ Fin k)) :
    termFormulaExList r (List.ofFn fun i ↦ (pk i).val) (encodeTerm t) =
      (List.finRange (r.toInterp hr).numPieces).map fun q ↦
        encodeBoundedFormula ((r.toInterp hr).termFormulaEx (Sum.elim Empty.elim pk) t q) := by
  let pkL := List.ofFn fun i ↦ (pk i).val
  have hfr : List.range r.numPieces = (List.finRange (r.toInterp hr).numPieces).map Fin.val := by
    rw [← RawPiecewiseInterp.toInterp_numPieces r hr]
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [termFormulaExList, encodeTerm_var, varCode_def, Nat.unpair_pair]
    dsimp only
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    have hpk : pkL.getD ((Encodable.encode (Sum.inr i : Empty ⊕ Fin k)) / 2) 0 = (pk i).val := by
      change pkL.getD ((2 * i.val + 1) / 2) 0 = (pk i).val
      rw [hdiv]; simp [pkL, List.getD_eq_getElem?_getD]
    change ((List.range r.numPieces).map fun q ↦ r.eqAtCode _ q _ _ _) = _
    rw [hpk, hfr, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, PiecewiseInterpretation.termFormulaEx_var, Sum.elim_inr]
    exact RawPiecewiseInterp.eqAtCode_encode r hr
      (γ := Fin (r.toInterp hr).paramDim ⊕
        ((Σ x : Empty ⊕ Fin k, Fin ((r.toInterp hr).dim (Sum.elim Empty.elim pk x))) ⊕
          Fin ((r.toInterp hr).dim q)))
      (fun w ↦ Sum.inl w) (pk i) q
      (fun j ↦ Sum.inr (Sum.inl ⟨Sum.inr i, j⟩)) (fun j ↦ Sum.inr (Sum.inr j))
      (fpw := fun w ↦ 2 * w)
      (fpx := fun j ↦ 2 * (2 * Nat.pair (Encodable.encode (Sum.inr i : Empty ⊕ Fin k)) j) + 1)
      (fqy := fun j ↦ 2 * (2 * j + 1) + 1)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | @func m f ts ih =>
    rw [termFormulaExList, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    have hsubs : ((List.ofFn fun i ↦ encodeTerm (ts i)).map fun x ↦
        if _ : x < Nat.pair 1 (Nat.pair m (Nat.pair (ComputableLanguage.encodeFunc f)
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))))) then
          termFormulaExList r pkL x else []) =
        List.ofFn fun i ↦ (List.finRange (r.toInterp hr).numPieces).map fun q ↦
          encodeBoundedFormula ((r.toInterp hr).termFormulaEx (Sum.elim Empty.elim pk)
            (ts i) q) := by
      rw [List.map_ofFn]; refine congrArg List.ofFn (funext fun i ↦ ?_)
      simp only [Function.comp_apply]
      have hlt : encodeTerm (ts i) < Nat.pair 1 (Nat.pair m (Nat.pair
          (ComputableLanguage.encodeFunc f)
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))))) := by
        rw [← funcCode_def]; exact lt_funcCode_of_mem (n := m) (List.mem_ofFn.2 ⟨i, rfl⟩)
      rw [dite_eq_left hlt]; exact ih i
    rw [hsubs, hfr, List.map_map, ← RawPiecewiseInterp.toInterp_numPieces r hr, allTupleLists_eq]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, PiecewiseInterpretation.termFormulaEx_func]
    rw [← listSupCode_encode, List.map_map, List.map_map]
    refine congrArg listSupCode ?_
    refine List.map_congr_left fun ps _ ↦ ?_
    simp only [Function.comp_apply]
    have hds : ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) =
        List.ofFn fun i ↦ (r.toInterp hr).dim (ps i) := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hds, ← existsSigmaCode_encode]
    refine congrArg (existsSigmaCode _) (congrArg₂ andCode ?_ ?_)
    · rw [← listInfCode_encode]
      have hm_fr : List.range m = (List.finRange m).map Fin.val :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hm_fr, List.map_map]
      conv_rhs => rw [List.ofFn_eq_map, List.map_map]
      refine congrArg listInfCode (List.map_congr_left fun i _ ↦ ?_)
      simp only [Function.comp_apply]
      have hget_ps : (List.ofFn fun k : Fin m ↦ (ps k).val).getD i.val 0 = (ps i).val := by
        simp [List.getD_eq_getElem?_getD]
      have hget_sub : ((List.ofFn fun k ↦ (List.finRange (r.toInterp hr).numPieces).map fun q ↦
          encodeBoundedFormula ((r.toInterp hr).termFormulaEx (Sum.elim Empty.elim pk)
            (ts k) q)).getD i.val []).getD (ps i).val 0 =
          encodeBoundedFormula ((r.toInterp hr).termFormulaEx (Sum.elim Empty.elim pk)
            (ts i) (ps i)) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_left i.isLt, Option.getD_some, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using (ps i).isLt), List.getElem_finRange]
        simp
      rw [hget_ps, hget_sub]
      refine congrArg₂ andCode
        (RawPiecewiseInterp.domAtCode_encode r hr
          (γ := (Fin (r.toInterp hr).paramDim ⊕
            ((Σ x : Empty ⊕ Fin k, Fin ((r.toInterp hr).dim (Sum.elim Empty.elim pk x))) ⊕
              Fin ((r.toInterp hr).dim q))) ⊕
            (Σ i' : Fin m, Fin ((r.toInterp hr).dim (ps i'))))
          (Sum.inl ∘ Sum.inl) (ps i) (fun j ↦ Sum.inr ⟨i, j⟩)
          (fpw := fun w ↦ 4 * w) (fpx := fun j ↦ 2 * Nat.pair i.val j + 1)
          (fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega) (fun _ ↦ rfl)) ?_
      refine relabelFreeCode_encode ?_ _
      rintro (w | (⟨a, j⟩ | j))
      · change argVarCode 8 i (2 * w.val) = 2 * (2 * w.val); simp [argVarCode]; omega
      · change argVarCode 8 i (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) =
          2 * (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1)
        have h1 : (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) % 2 ≠ 0 := by omega
        have h2 : ((2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) / 2) % 2 = 0 := by omega
        have h3 : (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) / 4 =
            Nat.pair (Encodable.encode a) j.val := by omega
        rw [argVarCode, ite_eq_right h1, ite_eq_left h2, h3]; omega
      · change argVarCode 8 i (2 * (2 * j.val + 1) + 1) = 2 * Nat.pair i j.val + 1
        have h1 : (2 * (2 * j.val + 1) + 1) % 2 ≠ 0 := by omega
        have h2 : ((2 * (2 * j.val + 1) + 1) / 2) % 2 ≠ 0 := by omega
        have h3 : (2 * (2 * j.val + 1) + 1) / 4 = j.val := by omega
        rw [argVarCode, ite_eq_right h1, ite_eq_right h2, h3]
    · exact RawPiecewiseInterp.funAtCode_encode r hr
        (γ := (Fin (r.toInterp hr).paramDim ⊕
          ((Σ x : Empty ⊕ Fin k, Fin ((r.toInterp hr).dim (Sum.elim Empty.elim pk x))) ⊕
            Fin ((r.toInterp hr).dim q))) ⊕
          (Σ i' : Fin m, Fin ((r.toInterp hr).dim (ps i'))))
        (Sum.inl ∘ Sum.inl) f ps q
        (fun i j ↦ Sum.inr ⟨i, j⟩) (Sum.inl ∘ Sum.inr ∘ Sum.inr)
        (fpw := fun w ↦ 4 * w) (fpx := fun i j ↦ 2 * Nat.pair i j + 1)
        (fqy := fun j ↦ 8 * j + 6)
        (fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega)
        (fun _ _ ↦ rfl)
        (fun j ↦ by change 8 * j.val + 6 = 2 * (2 * (2 * j.val + 1) + 1); omega)

private def tupleFormulaExCode (r : RawPiecewiseInterp) (pk : List ℕ) (tCodes : List ℕ)
    (θ : List ℕ → ℕ) : ℕ :=
  let m := tCodes.length
  let subTables := tCodes.map (termFormulaExList r pk)
  listSupCode ((allTupleLists r.numPieces m).map fun ps ↦
    let dps := ps.map fun p ↦ r.dimList.getD p 0
    existsSigmaCode dps
      (andCode
        (listInfCode ((List.range m).map fun i ↦
          let pi := ps.getD i 0
          let sub := (subTables.getD i []).getD pi 0
          andCode
            (r.domAtCode pi (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1))
            (relabelFreeCode (argVarCode 4 i) sub)))
        (relabelFreeCode (fun v ↦ if v % 2 = 0 then 2 * v else v) (θ ps))))

private lemma primrec_tupleFormulaExCode {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fpk : α → List ℕ} {ftc : α → List ℕ}
    {fθ : α → List ℕ → ℕ} (hr : Primrec fr) (hpk : Primrec fpk) (htc : Primrec ftc)
    (hθ : Primrec₂ fθ) :
    Primrec fun a ↦ tupleFormulaExCode (fr a) (fpk a) (ftc a) (fθ a) := by
  let Q := α × List ℕ
  have ha : Primrec fun q : Q ↦ q.1 := Primrec.fst
  have hps : Primrec fun q : Q ↦ q.2 := Primrec.snd
  have hdps : Primrec fun q : Q ↦ q.2.map fun p ↦ (fr q.1).dimList.getD p 0 :=
    Primrec.list_map hps
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp (ha.comp Primrec.fst)) Primrec.snd).to₂
  have hsubs : Primrec fun a : α ↦ (ftc a).map (termFormulaExList (fr a) (fpk a)) :=
    Primrec.list_map htc (primrec₂_termFormulaExList.comp
      ((hr.comp Primrec.fst).pair (hpk.comp Primrec.fst)) Primrec.snd).to₂
  have hm : Primrec fun a : α ↦ (ftc a).length := Primrec.list_length.comp htc
  have hdomConjs : Primrec fun p : Q × ℕ ↦
      (fr p.1.1).domAtCode (p.1.2.getD p.2 0) (fun w ↦ 4 * w)
        (fun j ↦ 2 * Nat.pair p.2 j + 1) :=
    RawPiecewiseInterp.primrec_domAtCode (hr.comp (ha.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst (α := Q × ℕ) (β := ℕ)))
          Primrec.snd))).to₂
  have hsubIdx : Primrec fun p : Q × ℕ ↦
      (((ftc p.1.1).map (termFormulaExList (fr p.1.1) (fpk p.1.1))).getD p.2 []).getD
        (p.1.2.getD p.2 0) 0 :=
    (Primrec.list_getD 0).comp
      ((Primrec.list_getD ([] : List ℕ)).comp (hsubs.comp (ha.comp Primrec.fst)) Primrec.snd)
      ((Primrec.list_getD 0).comp (hps.comp Primrec.fst) Primrec.snd)
  have htv : Primrec₂ fun (p : Q × ℕ) (v : ℕ) ↦ argVarCode 4 p.2 v :=
    ((primrec₂_argVarCode 4).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hconjs : Primrec fun q : Q ↦
      listInfCode ((List.range (ftc q.1).length).map fun i ↦
        let pi := q.2.getD i 0
        let sub := (((ftc q.1).map (termFormulaExList (fr q.1) (fpk q.1))).getD i []).getD pi 0
        andCode ((fr q.1).domAtCode pi (fun w ↦ 4 * w) (fun j ↦ 2 * Nat.pair i j + 1))
          (relabelFreeCode (argVarCode 4 i) sub)) :=
    primrec_listInfCode.comp (Primrec.list_map (Primrec.list_range.comp (hm.comp ha))
      (primrec₂_andCode.comp hdomConjs
        ((primrec₂_relabelFreeCode htv).comp Primrec.id hsubIdx)).to₂)
  have hθRelVar : Primrec₂ fun (_ : Q) (v : ℕ) ↦ if v % 2 = 0 then 2 * v else v :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) Primrec.snd).to₂
  have hθRel : Primrec fun q : Q ↦
      relabelFreeCode (fun v ↦ if v % 2 = 0 then 2 * v else v) (fθ q.1 q.2) :=
    (primrec₂_relabelFreeCode hθRelVar).comp Primrec.id (hθ.comp ha hps)
  exact primrec_listSupCode.comp (Primrec.list_map
    (primrec₂_allTupleLists.comp (RawPiecewiseInterp.primrec_numPieces.comp hr) hm)
    (primrec₂_existsSigmaCode.comp hdps (primrec₂_andCode.comp hconjs hθRel)).to₂)

private lemma tupleFormulaExCode_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') {k : ℕ}
    (pk : Fin k → Fin (r.toInterp hr).numPieces)
    {m : ℕ} (ts : Fin m → L'.Term (Empty ⊕ Fin k))
    (θ : ∀ ps : Fin m → Fin (r.toInterp hr).numPieces,
      L.BoundedFormula (Fin (r.toInterp hr).paramDim ⊕
        (Σ i : Fin m, Fin ((r.toInterp hr).dim (ps i)))) 0)
    (θc : List ℕ → ℕ)
    (hθ : ∀ ps : Fin m → Fin (r.toInterp hr).numPieces,
      θc (List.ofFn fun i ↦ (ps i).val) = encodeBoundedFormula (θ ps)) :
    tupleFormulaExCode r (List.ofFn fun i ↦ (pk i).val) (List.ofFn fun i ↦ encodeTerm (ts i))
        θc =
      encodeBoundedFormula ((r.toInterp hr).tupleFormulaEx (Sum.elim Empty.elim pk) ts θ) := by
  rw [tupleFormulaExCode, List.length_ofFn, PiecewiseInterpretation.tupleFormulaEx_def,
    ← listSupCode_encode, ← RawPiecewiseInterp.toInterp_numPieces r hr]
  dsimp only
  rw [allTupleLists_eq, List.map_map, List.map_map]
  refine congrArg listSupCode ?_
  refine List.map_congr_left fun ps _ ↦ ?_
  simp only [Function.comp_apply]
  have hds : ((List.ofFn fun i ↦ (ps i).val).map fun p ↦ r.dimList.getD p 0) =
      List.ofFn fun i ↦ (r.toInterp hr).dim (ps i) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hds, ← existsSigmaCode_encode]
  refine congrArg (existsSigmaCode _) (congrArg₂ andCode ?_ ?_)
  · rw [← listInfCode_encode]
    have hm_fr : List.range m = (List.finRange m).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hm_fr, List.map_map]
    conv_rhs => rw [List.ofFn_eq_map, List.map_map]
    rw [List.map_ofFn]
    refine congrArg listInfCode (List.map_congr_left fun i _ ↦ ?_)
    simp only [Function.comp_apply]
    have hget_ps : (List.ofFn fun j : Fin m ↦ (ps j).val).getD i.val 0 = (ps i).val := by
      simp [List.getD_eq_getElem?_getD]
    have hget_sub : ((List.ofFn (termFormulaExList r (List.ofFn fun j ↦ (pk j).val) ∘
          fun j ↦ encodeTerm (ts j))).getD i.val []).getD (ps i).val 0 =
        encodeBoundedFormula ((r.toInterp hr).termFormulaEx (Sum.elim Empty.elim pk)
          (ts i) (ps i)) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left i.isLt, Option.getD_some]
      dsimp only [Function.comp_apply]
      rw [termFormulaExList_encode r hr pk (ts i), List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using (ps i).isLt), List.getElem_finRange]
      simp
    rw [hget_ps, hget_sub]
    refine congrArg₂ andCode
      (RawPiecewiseInterp.domAtCode_encode r hr
        (γ := (Fin (r.toInterp hr).paramDim ⊕
          (Σ x : Empty ⊕ Fin k, Fin ((r.toInterp hr).dim (Sum.elim Empty.elim pk x)))) ⊕
          (Σ i' : Fin m, Fin ((r.toInterp hr).dim (ps i'))))
        (Sum.inl ∘ Sum.inl) (ps i) (fun j ↦ Sum.inr ⟨i, j⟩)
        (fpw := fun w ↦ 4 * w) (fpx := fun j ↦ 2 * Nat.pair i.val j + 1)
        (fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega) (fun _ ↦ rfl)) ?_
    refine relabelFreeCode_encode ?_ _
    rintro (w | (⟨a, j⟩ | j))
    · change argVarCode 4 i (2 * w.val) = 2 * (2 * w.val); simp [argVarCode]; omega
    · change argVarCode 4 i (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) =
        2 * (2 * Nat.pair (Encodable.encode a) j.val + 1)
      have h1 : (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) % 2 ≠ 0 := by omega
      have h2 : ((2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) / 2) % 2 = 0 := by omega
      have h3 : (2 * (2 * Nat.pair (Encodable.encode a) j.val) + 1) / 4 =
          Nat.pair (Encodable.encode a) j.val := by omega
      rw [argVarCode, ite_eq_right h1, ite_eq_left h2, h3]; omega
    · change argVarCode 4 i (2 * (2 * j.val + 1) + 1) = 2 * Nat.pair i j.val + 1
      have h1 : (2 * (2 * j.val + 1) + 1) % 2 ≠ 0 := by omega
      have h2 : ((2 * (2 * j.val + 1) + 1) / 2) % 2 ≠ 0 := by omega
      have h3 : (2 * (2 * j.val + 1) + 1) / 4 = j.val := by omega
      rw [argVarCode, ite_eq_right h1, ite_eq_right h2, h3]
  · rw [hθ ps]
    refine relabelFreeCode_encode (fun x ↦ ?_) (θ ps)
    rcases x with w | a
    · change (if (2 * w.val) % 2 = 0 then 2 * (2 * w.val) else 2 * w.val) = 2 * (2 * w.val)
      have h0 : (2 * w.val) % 2 = 0 := by omega
      rw [ite_eq_left h0]
    · change (if (2 * Encodable.encode a + 1) % 2 = 0 then _ else 2 * Encodable.encode a + 1) =
        2 * Encodable.encode a + 1
      have h0 : (2 * Encodable.encode a + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right h0]

end CompileTerms

/-! ### 2. Primitive-Recursive Sentence Translation Compilation -/

section CompileTranslate

private def splitPieceSumVar (v : ℕ) : ℕ :=
  if v % 2 = 0 then v else 2 * (2 * Nat.pair ((v / 2).unpair.1 / 2) (v / 2).unpair.2 + 1) + 1

private lemma primrec_splitPieceSumVar : Primrec splitPieceSumVar := by
  have h2 : Primrec fun v ↦ (v / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0))
    Primrec.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp (Primrec.nat_div.comp (Primrec.fst.comp h2) (Primrec.const 2))
          (Primrec.snd.comp h2))))))

private def snocPieceVarCode (k v : ℕ) : ℕ :=
  if v % 2 = 0 then 2 * v
  else
    let p := (v / 4).unpair
    if p.1 < k then 2 * (2 * (2 * Nat.pair p.1 p.2 + 1) + 1) else 2 * p.2 + 1

private lemma primrec₂_snocPieceVarCode : Primrec₂ snocPieceVarCode := by
  have hp4 : Primrec fun r : ℕ × ℕ ↦ (r.2 / 4).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))
  exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp hp4) Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp
        (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (Primrec.fst.comp hp4) (Primrec.snd.comp hp4)))))))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp hp4))))).to₂

private def decodeTuple (B k pkNum : ℕ) : List ℕ :=
  (List.range k).map fun i ↦ (pkNum / B ^ i) % B

private def translateRec (r : RawPiecewiseInterp) (c₀ x : ℕ) : ℕ :=
  let B := r.numPieces + 1
  let Bpow := B ^ (c₀ + 1)
  let M := (c₀ + 1) * Bpow + 1
  let c := x / M
  let rem := x % M
  let k := rem / Bpow
  let pkNum := rem % Bpow
  let pk := decodeTuple B k pkNum
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => falsumCode
  | 1 => relabelFreeCode splitPieceSumVar (tupleFormulaExCode r pk [body.unpair.1, body.unpair.2]
      fun ps ↦ r.eqAtCode (ps.getD 0 0) (ps.getD 1 0) (fun w ↦ 2 * w)
        (fun j ↦ 2 * Nat.pair 0 j + 1) (fun j ↦ 2 * Nat.pair 1 j + 1))
  | 2 => relabelFreeCode splitPieceSumVar
      (tupleFormulaExCode r pk (Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2) fun ps ↦
        r.lookupRelCode body.unpair.1 body.unpair.2.unpair.1 ps)
  | 3 =>
    let x₁ := body.unpair.1 * M + k * Bpow + pkNum
    let x₂ := body.unpair.2 * M + k * Bpow + pkNum
    impCode (if _ : x₁ < x then translateRec r c₀ x₁ else 0)
      (if _ : x₂ < x then translateRec r c₀ x₂ else 0)
  | 4 =>
    listInfCode ((List.range r.numPieces).map fun q ↦
      let x' := body * M + (k + 1) * Bpow + (pkNum + q * B ^ k)
      let sub := if _ : x' < x then translateRec r c₀ x' else 0
      forallTupleCode (r.dimList.getD q 0)
        (impCode (r.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1))
          (relabelFreeCode (snocPieceVarCode k) sub)))
  | _ => 0
termination_by x

/-- Primitive-recursive Gödel-code compilation of `I.translateSentence` on a raw interpretation
`r : RawPiecewiseInterp` and sentence code `c₀`. -/
def RawPiecewiseInterp.translateSentenceCode (r : RawPiecewiseInterp) (c₀ : ℕ) : ℕ :=
  let Bpow := (r.numPieces + 1) ^ (c₀ + 1)
  let M := (c₀ + 1) * Bpow + 1
  r.forallParamCode (relabelFreeCode (fun v ↦ v / 2) (translateRec r c₀ (c₀ * M)))

private def transBranch1 (r : RawPiecewiseInterp) (pk : List ℕ) (body : ℕ) : ℕ :=
  relabelFreeCode splitPieceSumVar (tupleFormulaExCode r pk [body.unpair.1, body.unpair.2]
    fun ps ↦ r.eqAtCode (ps.getD 0 0) (ps.getD 1 0) (fun w ↦ 2 * w)
      (fun j ↦ 2 * Nat.pair 0 j + 1) (fun j ↦ 2 * Nat.pair 1 j + 1))

private lemma primrec_transBranch1 {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fpk : α → List ℕ} {fbody : α → ℕ}
    (hr : Primrec fr) (hpk : Primrec fpk) (hbody : Primrec fbody) :
    Primrec fun a ↦ transBranch1 (fr a) (fpk a) (fbody a) :=
  (primrec₂_relabelFreeCode (primrec_splitPieceSumVar.comp Primrec.snd).to₂).comp Primrec.id
    (primrec_tupleFormulaExCode hr hpk
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp hbody))
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.unpair.comp hbody)) (Primrec.const [])))
      (RawPiecewiseInterp.primrec_eqAtCode (hr.comp Primrec.fst)
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0))
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1))
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd))).to₂
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd))).to₂).to₂)

private def transBranch2 (r : RawPiecewiseInterp) (pk : List ℕ) (body : ℕ) : ℕ :=
  relabelFreeCode splitPieceSumVar
    (tupleFormulaExCode r pk (Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2) fun ps ↦
      r.lookupRelCode body.unpair.1 body.unpair.2.unpair.1 ps)

private lemma primrec_transBranch2 {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fpk : α → List ℕ} {fbody : α → ℕ}
    (hr : Primrec fr) (hpk : Primrec fpk) (hbody : Primrec fbody) :
    Primrec fun a ↦ transBranch2 (fr a) (fpk a) (fbody a) :=
  (primrec₂_relabelFreeCode (primrec_splitPieceSumVar.comp Primrec.snd).to₂).comp Primrec.id
    (primrec_tupleFormulaExCode hr hpk
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp hbody)))))
      (RawPiecewiseInterp.primrec_lookupRelCode (hr.comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.unpair.comp hbody)).comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.snd.comp (Primrec.unpair.comp hbody)))).comp Primrec.fst)
        Primrec.snd).to₂)

private def transBranch4 (r : RawPiecewiseInterp) (c₀ k pkNum body : ℕ) (hist : List ℕ) : ℕ :=
  let B := r.numPieces + 1
  let Bpow := B ^ (c₀ + 1)
  let M := (c₀ + 1) * Bpow + 1
  listInfCode ((List.range r.numPieces).map fun q ↦
    let x' := body * M + (k + 1) * Bpow + (pkNum + q * B ^ k)
    forallTupleCode (r.dimList.getD q 0)
      (impCode (r.domAtCode q (fun w ↦ 4 * w) (fun j ↦ 2 * j + 1))
        (relabelFreeCode (snocPieceVarCode k) (hist.getD x' 0))))

private lemma primrec_transBranch4 {α : Type*} [Primcodable α]
    {fr : α → RawPiecewiseInterp} {fc₀ fk fpkNum fbody : α → ℕ} {fhist : α → List ℕ}
    (hr : Primrec fr) (hc₀ : Primrec fc₀) (hk : Primrec fk) (hpkNum : Primrec fpkNum)
    (hbody : Primrec fbody) (hhist : Primrec fhist) :
    Primrec fun a ↦ transBranch4 (fr a) (fc₀ a) (fk a) (fpkNum a) (fbody a) (fhist a) := by
  have hB : Primrec fun a : α ↦ (fr a).numPieces + 1 :=
    Primrec.succ.comp (RawPiecewiseInterp.primrec_numPieces.comp hr)
  have hBpow : Primrec fun a : α ↦ ((fr a).numPieces + 1) ^ (fc₀ a + 1) :=
    Primrec.nat_pow.comp hB (Primrec.succ.comp hc₀)
  have hM : Primrec fun a : α ↦ (fc₀ a + 1) * ((fr a).numPieces + 1) ^ (fc₀ a + 1) + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp hc₀) hBpow)
  have hsnoc : Primrec₂ fun (p : α × ℕ) (v : ℕ) ↦ snocPieceVarCode (fk p.1) v :=
    (primrec₂_snocPieceVarCode.comp (hk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  have hx' : Primrec fun p : α × ℕ ↦
      fbody p.1 * (hM |> fun _ ↦ (fc₀ p.1 + 1) * ((fr p.1).numPieces + 1) ^ (fc₀ p.1 + 1) + 1) +
        (fk p.1 + 1) * ((fr p.1).numPieces + 1) ^ (fc₀ p.1 + 1) +
        (fpkNum p.1 + p.2 * ((fr p.1).numPieces + 1) ^ fk p.1) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (hbody.comp Primrec.fst) (hM.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.succ.comp (hk.comp Primrec.fst)) (hBpow.comp Primrec.fst)))
      (Primrec.nat_add.comp (hpkNum.comp Primrec.fst)
        (Primrec.nat_mul.comp Primrec.snd
          (Primrec.nat_pow.comp (hB.comp Primrec.fst) (hk.comp Primrec.fst))))
  exact primrec_listInfCode.comp (Primrec.list_map
    (Primrec.list_range.comp (RawPiecewiseInterp.primrec_numPieces.comp hr))
    (primrec₂_forallTupleCode.comp
      (RawPiecewiseInterp.primrec₂_dimAt.comp (hr.comp Primrec.fst) Primrec.snd)
      (primrec₂_impCode.comp
        (RawPiecewiseInterp.primrec_domAtCode (hr.comp Primrec.fst) Primrec.snd
          (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd).to₂
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂)
        ((primrec₂_relabelFreeCode hsnoc).comp Primrec.id
          ((Primrec.list_getD 0).comp (hhist.comp Primrec.fst) hx')))).to₂)

private lemma primrec₂_translateRec :
    Primrec₂ fun (a : RawPiecewiseInterp × ℕ) (x : ℕ) ↦ translateRec a.1 a.2 x := by
  let A := RawPiecewiseInterp × ℕ
  have hB : Primrec fun a : A ↦ a.1.numPieces + 1 :=
    Primrec.succ.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst)
  have hBpow : Primrec fun a : A ↦ (a.1.numPieces + 1) ^ (a.2 + 1) :=
    Primrec.nat_pow.comp hB (Primrec.succ.comp Primrec.snd)
  have hM : Primrec fun a : A ↦ (a.2 + 1) * (a.1.numPieces + 1) ^ (a.2 + 1) + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) hBpow)
  have hx : Primrec fun p : A × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have hc := Primrec.nat_div.comp hx (hM.comp Primrec.fst)
  have hrem := Primrec.nat_mod.comp hx (hM.comp Primrec.fst)
  have hk := Primrec.nat_div.comp hrem (hBpow.comp Primrec.fst)
  have hpkNum := Primrec.nat_mod.comp hrem (hBpow.comp Primrec.fst)
  have hpk := Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hpkNum.comp Primrec.fst)
        (Primrec.nat_pow.comp (hB.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (hB.comp (Primrec.fst.comp Primrec.fst))).to₂
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hr : Primrec fun p : A × List ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hc₀ : Primrec fun p : A × List ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hb1 := primrec_transBranch1 hr hpk hbody
  have hb2 := primrec_transBranch2 hr hpk hbody
  have hx1 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.unpair.comp hbody)) (hM.comp Primrec.fst))
      (Primrec.nat_mul.comp hk (hBpow.comp Primrec.fst)))
    hpkNum
  have hx2 := Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.unpair.comp hbody)) (hM.comp Primrec.fst))
      (Primrec.nat_mul.comp hk (hBpow.comp Primrec.fst)))
    hpkNum
  have hb3 := primrec₂_impCode.comp ((Primrec.list_getD 0).comp Primrec.snd hx1)
    ((Primrec.list_getD 0).comp Primrec.snd hx2)
  have hb4 := primrec_transBranch4 hr hc₀ hk hpkNum hbody Primrec.snd
  have hstep := (Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const falsumCode)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hb2
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hb4 (Primrec.const 0))))))).to₂
  refine Primrec.nat_strong_rec (fun (a : A) (x : ℕ) ↦ translateRec a.1 a.2 x) hstep fun a x ↦ ?_
  conv_rhs => rw [translateRec]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  let B := a.1.numPieces + 1
  let Bpow := B ^ (a.2 + 1)
  let M := (a.2 + 1) * Bpow + 1
  rcases h : (x / M).unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp [transBranch1, decodeTuple]
  · simp [transBranch2, decodeTuple]
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine congrArg₂ impCode ?_ ?_
    · by_cases hlt :
          (x / M).unpair.2.unpair.1 * M + ((x % M) / Bpow) * Bpow + ((x % M) % Bpow) < x <;>
        simp [B, Bpow, M, hlt, List.getD_eq_getElem?_getD]
    · by_cases hlt :
          (x / M).unpair.2.unpair.2 * M + ((x % M) / Bpow) * Bpow + ((x % M) % Bpow) < x <;>
        simp [B, Bpow, M, hlt, List.getD_eq_getElem?_getD]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, transBranch4]
    refine congrArg listInfCode ?_; apply List.map_congr_left; intro q _
    refine congrArg (forallTupleCode _) (congrArg (impCode _) (congrArg (relabelFreeCode _) ?_))
    by_cases hlt :
        (x / M).unpair.2 * M + ((x % M) / Bpow + 1) * Bpow +
          ((x % M) % Bpow + q * B ^ ((x % M) / Bpow)) < x <;>
      simp [B, Bpow, M, hlt, List.getD_eq_getElem?_getD]
  · simp

/-- `RawPiecewiseInterp.translateSentenceCode` is primitive recursive in `(r, c₀)`. -/
theorem RawPiecewiseInterp.primrec₂_translateSentenceCode :
    Primrec₂ RawPiecewiseInterp.translateSentenceCode := by
  have hBpow : Primrec fun p : RawPiecewiseInterp × ℕ ↦ (p.1.numPieces + 1) ^ (p.2 + 1) :=
    Primrec.nat_pow.comp (Primrec.succ.comp (RawPiecewiseInterp.primrec_numPieces.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd)
  have hM : Primrec fun p : RawPiecewiseInterp × ℕ ↦
      (p.2 + 1) * (p.1.numPieces + 1) ^ (p.2 + 1) + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) hBpow)
  exact (RawPiecewiseInterp.primrec₂_forallParamCode.comp Primrec.fst
    ((primrec₂_relabelFreeCode (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)).to₂).comp
      Primrec.id (primrec₂_translateRec.comp Primrec.id
        (Primrec.nat_mul.comp Primrec.snd hM)))).to₂

private lemma decodeTuple_snoc (B k pkNum q : ℕ) (hB : 0 < B) (hpk : pkNum < B ^ k) (hq : q < B) :
    decodeTuple B (k + 1) (pkNum + q * B ^ k) = decodeTuple B k pkNum ++ [q] := by
  rw [decodeTuple, decodeTuple, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left; intro i hi
    have hik : i < k := List.mem_range.1 hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hik
    have hpow : B ^ k = B ^ i * B ^ (d + 1) := by rw [hd, add_assoc, pow_add]
    have hdiv : (pkNum + q * B ^ k) / B ^ i = pkNum / B ^ i + q * B ^ (d + 1) := by
      rw [hpow, show q * (B ^ i * B ^ (d + 1)) = (q * B ^ (d + 1)) * B ^ i by ring,
        Nat.add_mul_div_right _ _ (pow_pos hB i)]
    rw [hdiv, pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]
  · rw [Nat.add_mul_div_right _ _ (pow_pos hB k), Nat.div_eq_of_lt hpk, zero_add,
      Nat.mod_eq_of_lt hq]

private lemma translateRec_encode {L L' : Language.{0, 0}} [ComputableLanguage L]
    [ComputableLanguage L'] [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (c₀ : ℕ) :
    ∀ {k : ℕ} (φ : L'.BoundedFormula Empty k) (pk : Fin k → Fin (r.toInterp hr).numPieces)
      (pkNum : ℕ),
      encodeBoundedFormula φ + k ≤ c₀ →
      pkNum < (r.numPieces + 1) ^ k →
      decodeTuple (r.numPieces + 1) k pkNum = (List.ofFn fun i ↦ (pk i).val) →
      translateRec r c₀ (encodeBoundedFormula φ * ((c₀ + 1) * (r.numPieces + 1) ^ (c₀ + 1) + 1) +
          k * (r.numPieces + 1) ^ (c₀ + 1) + pkNum) =
        encodeBoundedFormula ((r.toInterp hr).translateFormulaWith Empty.elim pk φ)
  | k, .falsum, pk, pkNum, hle, hpk, hdec => by
    let B := r.numPieces + 1; let Bpow := B ^ (c₀ + 1); let M := (c₀ + 1) * Bpow + 1
    have hB : 0 < B := Nat.succ_pos _
    have hpkpow : pkNum < Bpow := lt_of_lt_of_le hpk (Nat.pow_le_pow_right hB (by omega))
    have hrem : k * Bpow + pkNum < M := by
      have : k * Bpow + pkNum < (k + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hdiv : (encodeBoundedFormula (BoundedFormula.falsum : L'.BoundedFormula Empty k) * M +
        k * Bpow + pkNum) / M = falsumCode := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hrem,
        add_zero]; rfl
    rw [translateRec]; dsimp only; rw [hdiv, falsumCode_def, Nat.unpair_pair]; rfl
  | k, .equal t₁ t₂, pk, pkNum, hle, hpk, hdec => by
    let B := r.numPieces + 1; let Bpow := B ^ (c₀ + 1); let M := (c₀ + 1) * Bpow + 1
    have hB : 0 < B := Nat.succ_pos _
    have hpkpow : pkNum < Bpow := lt_of_lt_of_le hpk (Nat.pow_le_pow_right hB (by omega))
    have hrem : k * Bpow + pkNum < M := by
      have : k * Bpow + pkNum < (k + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hdiv : (encodeBoundedFormula (BoundedFormula.equal t₁ t₂) * M + k * Bpow + pkNum) / M =
        equalCode (encodeTerm t₁) (encodeTerm t₂) := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hrem,
        add_zero]; rfl
    have hrem_eq : (encodeBoundedFormula (BoundedFormula.equal t₁ t₂) * M + k * Bpow + pkNum) % M =
        k * Bpow + pkNum := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hpk_eq : decodeTuple B ((k * Bpow + pkNum) / Bpow) ((k * Bpow + pkNum) % Bpow) =
        List.ofFn fun i ↦ (pk i).val := by
      rw [mul_comm k Bpow, Nat.mul_add_div (pow_pos hB _), Nat.div_eq_of_lt hpkpow, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hpkpow]
      exact hdec
    rw [translateRec]; dsimp only
    rw [hdiv, hrem_eq, hpk_eq, equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, PiecewiseInterpretation.translateFormulaWith_equal]
    have hlist : [encodeTerm t₁, encodeTerm t₂] =
        List.ofFn fun i : Fin 2 ↦ encodeTerm (Fin.cases t₁ (fun _ ↦ t₂) i) := by
      simp [List.ofFn_succ]
    rw [hlist, tupleFormulaExCode_encode r hr pk (Fin.cases t₁ fun _ ↦ t₂) _ _ fun ps ↦ ?_]
    · refine relabelFreeCode_encode (fun x ↦ ?_) _
      rcases x with w | ⟨a | i, j⟩
      · change splitPieceSumVar (2 * w.val) = 2 * w.val; simp [splitPieceSumVar]
      · exact a.elim
      · change splitPieceSumVar (2 * Nat.pair (2 * i.val + 1) j.val + 1) =
          2 * (2 * Nat.pair i.val j.val + 1) + 1
        have h1 : (2 * Nat.pair (2 * i.val + 1) j.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * Nat.pair (2 * i.val + 1) j.val + 1) / 2 =
            Nat.pair (2 * i.val + 1) j.val := by omega
        have h3 : (2 * i.val + 1) / 2 = i.val := by omega
        rw [splitPieceSumVar, ite_eq_right h1, h2, Nat.unpair_pair, h3]
    · have h0 : (List.ofFn fun i : Fin 2 ↦ (ps i).val).getD 0 0 = (ps 0).val := by
        simp [List.getD_eq_getElem?_getD]
      have h1 : (List.ofFn fun i : Fin 2 ↦ (ps i).val).getD 1 0 = (ps 1).val := by
        simp [List.getD_eq_getElem?_getD]
      rw [h0, h1]
      exact RawPiecewiseInterp.eqAtCode_encode r hr
        (γ := Fin (r.toInterp hr).paramDim ⊕ (Σ i : Fin 2, Fin ((r.toInterp hr).dim (ps i))))
        (fun w ↦ Sum.inl w) (ps 0) (ps 1)
        (fun j ↦ Sum.inr ⟨0, j⟩) (fun j ↦ Sum.inr ⟨1, j⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | k, .rel (l := m) R ts, pk, pkNum, hle, hpk, hdec => by
    let B := r.numPieces + 1; let Bpow := B ^ (c₀ + 1); let M := (c₀ + 1) * Bpow + 1
    have hB : 0 < B := Nat.succ_pos _
    have hpkpow : pkNum < Bpow := lt_of_lt_of_le hpk (Nat.pow_le_pow_right hB (by omega))
    have hrem : k * Bpow + pkNum < M := by
      have : k * Bpow + pkNum < (k + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hdiv : (encodeBoundedFormula (BoundedFormula.rel R ts) * M + k * Bpow + pkNum) / M =
        relCode m (ComputableLanguage.encodeRel R)
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hrem,
        add_zero]; rfl
    have hrem_eq : (encodeBoundedFormula (BoundedFormula.rel R ts) * M + k * Bpow + pkNum) % M =
        k * Bpow + pkNum := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hpk_eq : decodeTuple B ((k * Bpow + pkNum) / Bpow) ((k * Bpow + pkNum) % Bpow) =
        List.ofFn fun i ↦ (pk i).val := by
      rw [mul_comm k Bpow, Nat.mul_add_div (pow_pos hB _), Nat.div_eq_of_lt hpkpow, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hpkpow]
      exact hdec
    rw [translateRec]; dsimp only
    rw [hdiv, hrem_eq, hpk_eq, relCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    rw [PiecewiseInterpretation.translateFormulaWith_rel]
    rw [tupleFormulaExCode_encode r hr pk ts _ _ fun ps ↦
      (RawPiecewiseInterp.encode_toInterp_rel r hr R ps).symm]
    refine relabelFreeCode_encode (fun x ↦ ?_) _
    rcases x with w | ⟨a | i, j⟩
    · change splitPieceSumVar (2 * w.val) = 2 * w.val; simp [splitPieceSumVar]
    · exact a.elim
    · change splitPieceSumVar (2 * Nat.pair (2 * i.val + 1) j.val + 1) =
        2 * (2 * Nat.pair i.val j.val + 1) + 1
      have h1 : (2 * Nat.pair (2 * i.val + 1) j.val + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * Nat.pair (2 * i.val + 1) j.val + 1) / 2 =
          Nat.pair (2 * i.val + 1) j.val := by omega
      have h3 : (2 * i.val + 1) / 2 = i.val := by omega
      rw [splitPieceSumVar, ite_eq_right h1, h2, Nat.unpair_pair, h3]
  | k, .imp φ₁ φ₂, pk, pkNum, hle, hpk, hdec => by
    let B := r.numPieces + 1; let Bpow := B ^ (c₀ + 1); let M := (c₀ + 1) * Bpow + 1
    have hB : 0 < B := Nat.succ_pos _
    have hpkpow : pkNum < Bpow := lt_of_lt_of_le hpk (Nat.pow_le_pow_right hB (by omega))
    have hrem : k * Bpow + pkNum < M := by
      have : k * Bpow + pkNum < (k + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hdiv : (encodeBoundedFormula (φ₁.imp φ₂) * M + k * Bpow + pkNum) / M =
        impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hrem,
        add_zero]; rfl
    have hrem_eq : (encodeBoundedFormula (φ₁.imp φ₂) * M + k * Bpow + pkNum) % M =
        k * Bpow + pkNum := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hlt₁ : encodeBoundedFormula φ₁ < encodeBoundedFormula (φ₁.imp φ₂) := lt_impCode_left _ _
    have hlt₂ : encodeBoundedFormula φ₂ < encodeBoundedFormula (φ₁.imp φ₂) := lt_impCode_right _ _
    have hx1 : encodeBoundedFormula φ₁ * M + k * Bpow + pkNum <
        encodeBoundedFormula (φ₁.imp φ₂) * M + k * Bpow + pkNum := by nlinarith
    have hx2 : encodeBoundedFormula φ₂ * M + k * Bpow + pkNum <
        encodeBoundedFormula (φ₁.imp φ₂) * M + k * Bpow + pkNum := by nlinarith
    rw [translateRec]; dsimp only
    rw [hdiv, hrem_eq, impCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, mul_comm k Bpow, Nat.mul_add_div (pow_pos hB _), Nat.div_eq_of_lt hpkpow,
      add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hpkpow, mul_comm Bpow k, dite_eq_left hx1,
      dite_eq_left hx2,
      translateRec_encode r hr c₀ φ₁ pk pkNum (by omega) hpk hdec,
      translateRec_encode r hr c₀ φ₂ pk pkNum (by omega) hpk hdec]
    rfl
  | k, .all φ, pk, pkNum, hle, hpk, hdec => by
    let B := r.numPieces + 1; let Bpow := B ^ (c₀ + 1); let M := (c₀ + 1) * Bpow + 1
    have hB : 0 < B := Nat.succ_pos _
    have hpkpow : pkNum < Bpow := lt_of_lt_of_le hpk (Nat.pow_le_pow_right hB (by omega))
    have hrem : k * Bpow + pkNum < M := by
      have : k * Bpow + pkNum < (k + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hlt : encodeBoundedFormula φ < encodeBoundedFormula φ.all := lt_allCode _
    have hdiv : (encodeBoundedFormula φ.all * M + k * Bpow + pkNum) / M =
        allCode (encodeBoundedFormula φ) := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hrem,
        add_zero]; rfl
    have hrem_eq : (encodeBoundedFormula φ.all * M + k * Bpow + pkNum) % M =
        k * Bpow + pkNum := by
      rw [add_assoc, mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    rw [translateRec]; dsimp only
    rw [hdiv, hrem_eq, allCode_def, Nat.unpair_pair]
    dsimp only
    rw [mul_comm k Bpow, Nat.mul_add_div (pow_pos hB _), Nat.div_eq_of_lt hpkpow, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hpkpow, mul_comm Bpow k,
      PiecewiseInterpretation.translateFormulaWith_all, ← listInfCode_encode]
    have hfr : List.range r.numPieces = (List.finRange (r.toInterp hr).numPieces).map Fin.val := by
      rw [← RawPiecewiseInterp.toInterp_numPieces r hr]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hfr, List.map_map, List.map_ofFn]; refine congrArg listInfCode ?_
    refine List.ext_getElem (by simp) fun q hq _ ↦ ?_
    have hq' : q < (r.toInterp hr).numPieces := by simpa using hq
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply,
      Fin.val_cast]
    have hpk_succ : pkNum + q * B ^ k < B ^ (k + 1) := by
      rw [pow_succ']
      have h1 : pkNum + q * B ^ k < B ^ k + q * B ^ k := Nat.add_lt_add_right hpk _
      have h2 : B ^ k + q * B ^ k = (q + 1) * B ^ k := by ring
      have hqLt : q < r.numPieces := by
        simpa [RawPiecewiseInterp.toInterp_numPieces r hr] using hq'
      exact lt_of_lt_of_le (h2 ▸ h1)
        (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hqLt)))
    have hrem_succ : (k + 1) * Bpow + (pkNum + q * B ^ k) < M := by
      have hk1 : k + 1 ≤ c₀ := by omega
      have hpkpow' : pkNum + q * B ^ k < Bpow :=
        lt_of_lt_of_le hpk_succ (Nat.pow_le_pow_right hB (by omega))
      have : (k + 1) * Bpow + (pkNum + q * B ^ k) < ((k + 1) + 1) * Bpow := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_succ _))
    have hx' : encodeBoundedFormula φ * M + (k + 1) * Bpow + (pkNum + q * B ^ k) <
        encodeBoundedFormula φ.all * M + k * Bpow + pkNum := by
      have : encodeBoundedFormula φ * M + (k + 1) * Bpow + (pkNum + q * B ^ k) <
          (encodeBoundedFormula φ + 1) * M := by nlinarith
      exact lt_of_lt_of_le this (Nat.le_trans (Nat.mul_le_mul_right _ hlt) (by omega))
    rw [dite_eq_left hx']
    have hsnoc_list : decodeTuple B (k + 1) (pkNum + q * B ^ k) =
        List.ofFn fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (r.toInterp hr).numPieces)
          pk ⟨q, hq'⟩ i).val := by
      have hqB : q < B := by
        have hqLt : q < r.numPieces := by
          simpa [RawPiecewiseInterp.toInterp_numPieces r hr] using hq'
        omega
      rw [decodeTuple_snoc B k pkNum q hB hpk hqB, hdec, List.ofFn_succ',
        List.concat_eq_append, Fin.snoc_last]
      refine congrArg (· ++ [q]) ?_
      exact List.ext_getElem (by simp) fun i hi _ ↦ by simp [Fin.snoc]
    rw [translateRec_encode r hr c₀ φ
        (Fin.snoc (α := fun _ ↦ Fin (r.toInterp hr).numPieces) pk ⟨q, hq'⟩)
        (pkNum + q * B ^ k) (by omega) hpk_succ hsnoc_list,
      ← RawPiecewiseInterp.toInterp_dim r hr ⟨q, hq'⟩, ← forallTupleCode_encode]
    refine congrArg (forallTupleCode _) (congrArg₂ impCode ?_ ?_)
    · exact RawPiecewiseInterp.domAtCode_encode r hr (Sum.inl ∘ Sum.inl) ⟨q, hq'⟩ Sum.inr
        (fun w ↦ by change 4 * w.val = 2 * (2 * w.val); omega) (fun _ ↦ rfl)
    · refine relabelFreeCode_encode (fun x ↦ ?_) _
      rcases x with w | (a | ⟨i, j⟩)
      · change snocPieceVarCode k (2 * w.val) = 2 * (2 * w.val); simp [snocPieceVarCode]
      · exact a.1.elim
      · refine Fin.lastCases (fun j' ↦ ?_) (fun i₀ j' ↦ ?_) i j
        · rw [PiecewiseInterpretation.snocPieceVar_inr_inr, Fin.lastCases_last]
          change snocPieceVarCode k (2 * (2 * Nat.pair k j'.val + 1) + 1) = 2 * j'.val + 1
          have h1 : (2 * (2 * Nat.pair k j'.val + 1) + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * (2 * Nat.pair k j'.val + 1) + 1) / 4 = Nat.pair k j'.val := by omega
          rw [snocPieceVarCode, ite_eq_right h1, h2, Nat.unpair_pair,
            ite_eq_right (Nat.lt_irrefl k)]
        · rw [PiecewiseInterpretation.snocPieceVar_inr_inr, Fin.lastCases_castSucc]
          change snocPieceVarCode k (2 * (2 * Nat.pair i₀.val j'.val + 1) + 1) =
            2 * (2 * (2 * Nat.pair i₀.val j'.val + 1) + 1)
          have h1 : (2 * (2 * Nat.pair i₀.val j'.val + 1) + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * (2 * Nat.pair i₀.val j'.val + 1) + 1) / 4 =
              Nat.pair i₀.val j'.val := by omega
          rw [snocPieceVarCode, ite_eq_right h1, h2, Nat.unpair_pair, ite_eq_left i₀.isLt]

/-- Exact correctness of `RawPiecewiseInterp.translateSentenceCode` with respect to
`(r.toInterp hr).translateSentence`. -/
theorem RawPiecewiseInterp.translateSentenceCode_toInterp {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (r : RawPiecewiseInterp) (hr : r.WellFormed L L') (σ : L'.Sentence) :
    r.translateSentenceCode (encodeSentence σ) =
      encodeSentence ((r.toInterp hr).translateSentence σ) := by
  rw [translateSentenceCode, PiecewiseInterpretation.translateSentence_def,
    ← RawPiecewiseInterp.forallParamCode_encode r hr,
    PiecewiseInterpretation.translateSentenceBody_def]
  refine congrArg (RawPiecewiseInterp.forallParamCode r) ?_
  have hrec := translateRec_encode r hr (encodeSentence σ) σ Fin.elim0 0
    (by simp [encodeSentence_def, encodeFormula_def]) (by simp) rfl
  simp only [Nat.zero_mul, add_zero, ← encodeFormula_def, ← encodeSentence_def] at hrec
  change relabelFreeCode (fun v ↦ v / 2) (translateRec r (encodeSentence σ) _) = _
  rw [hrec]
  refine relabelFreeCode_encode (fun x ↦ ?_) _
  rcases x with w | (⟨a, _⟩ | ⟨i, _⟩)
  · change 2 * w.val / 2 = w.val; omega
  · exact a.elim
  · exact i.elim0

/-- Exact correctness of `I.toRaw.translateSentenceCode` with respect to `I.translateSentence`. -/
@[simp]
theorem PiecewiseInterpretation.translateSentenceCode_toRaw {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') (σ : L'.Sentence) :
    I.toRaw.translateSentenceCode (encodeSentence σ) = encodeSentence (I.translateSentence σ) := by
  have h := RawPiecewiseInterp.translateSentenceCode_toInterp I.toRaw I.wellFormed_toRaw σ
  rwa [PiecewiseInterpretation.toInterp_toRaw I] at h

/-- For every fixed `PiecewiseInterpretation` `I : L.PiecewiseInterpretation L'` between computable
languages with finite target signature `L'`, sentence translation `I.translateSentence` is
realized by a computable function on Gödel codes. -/
theorem computable_encodeSentence_translateSentence {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.PiecewiseInterpretation L') :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L'.Sentence,
      g (encodeSentence σ) = encodeSentence (I.translateSentence σ) :=
  ⟨RawPiecewiseInterp.translateSentenceCode I.toRaw,
    (RawPiecewiseInterp.primrec₂_translateSentenceCode.comp (Primrec.const I.toRaw)
      Primrec.id).to_comp,
    I.translateSentenceCode_toRaw⟩

end CompileTranslate

end FirstOrder.Language
