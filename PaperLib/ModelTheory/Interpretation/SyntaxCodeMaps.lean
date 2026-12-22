module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PiecewiseCore

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Primitive-Recursive Syntax-Code Combinators for Piecewise Interpretations

This module provides reusable primitive-recursive and computable Gödel-code combinators for
first-order languages over `FirstOrder.Language.ComputableLanguage` and
`FirstOrder.Language.PiecewiseCore`:
- `FirstOrder.Language.LHom.primrec_encodeSentence`: primitive-recursive sentence translation along
  language homomorphisms;
- `FirstOrder.Language.relabelFreeCode`, `listInfCode`, `listSupCode`, `existsTupleCode`,
  `forallTupleCode`, `existsSigmaCode`, `forallSigmaCode`, `allTupleLists`: primitive-recursive
  syntax constructors matching `BoundedFormula.relabelFree`, `listInf`, `listSup`,
  `existsTuple`, `forallTuple`, `existsSigma`, `forallSigma`, and `allPieceTuples`;
- `FirstOrder.Language.isOpenFormulaCode`: decidable/computable predicate characterizing Gödel
  codes of open formulas `L.BoundedFormula β 0` with free variables accepted by a `Primrec₂`
  predicate `pEven a`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula

/-! ### 1. Generic Syntax-Code Transformations -/

section GenericCodeTransforms

private lemma list_getD_range_map (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private def mapSyntaxTermCode {α : Type*} (fv : α → ℕ → ℕ) (ff : α → ℕ → ℕ → ℕ)
    (a : α) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => varCode (fv a body)
  | 1 => funcCode body.unpair.1 (ff a body.unpair.1 body.unpair.2.unpair.1)
      (Encodable.encode ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map fun x ↦
        if _ : x < c then mapSyntaxTermCode fv ff a x else 0))
  | _ => c
termination_by c

private lemma primrec₂_mapSyntaxTermCode {α : Type*} [Primcodable α] {fv : α → ℕ → ℕ}
    {ff : α → ℕ → ℕ → ℕ} (hfv : Primrec₂ fv)
    (hff : Primrec fun p : (α × ℕ) × ℕ ↦ ff p.1.1 p.1.2 p.2) :
    Primrec₂ (mapSyntaxTermCode fv ff) := by
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hvarBranch := primrec_varCode.comp (hfv.comp Primrec.fst hbody)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun p : α × List ℕ ↦
      (Denumerable.ofNat (List ℕ) p.2.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ p.2.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp
    ((hn.pair (hff.comp ((Primrec.fst.pair hn).pair hf))).pair (Primrec.encode.comp hmap))
  have hstep : Primrec₂ fun (a : α) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then varCode (fv a hist.length.unpair.2)
        else if hist.length.unpair.1 = 1 then
          funcCode hist.length.unpair.2.unpair.1
            (ff a hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1)
            (Encodable.encode ((Denumerable.ofNat (List ℕ)
              hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
        else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))).to₂
  refine Primrec.nat_strong_rec (mapSyntaxTermCode fv ff) hstep fun a c ↦ ?_
  conv_rhs => rw [mapSyntaxTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; apply List.map_congr_left; intro x _
    exact list_getD_range_map (mapSyntaxTermCode fv ff a) c x
  · simp

private def mapSyntaxFormulaCode {α : Type*} (fv : α → ℕ → ℕ) (ff : α → ℕ → ℕ → ℕ)
    (fr : α → ℕ → ℕ → ℕ) (a : α) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (mapSyntaxTermCode fv ff a body.unpair.1)
      (mapSyntaxTermCode fv ff a body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n (fr a n r) (Encodable.encode (l.map (mapSyntaxTermCode fv ff a)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then mapSyntaxFormulaCode fv ff fr a body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then mapSyntaxFormulaCode fv ff fr a body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then mapSyntaxFormulaCode fv ff fr a body else 0)
  | _ => c
termination_by c

private lemma primrec₂_mapSyntaxFormulaCode {α : Type*} [Primcodable α] {fv : α → ℕ → ℕ}
    {ff fr : α → ℕ → ℕ → ℕ} (hfv : Primrec₂ fv)
    (hff : Primrec fun p : (α × ℕ) × ℕ ↦ ff p.1.1 p.1.2 p.2)
    (hfr : Primrec fun p : (α × ℕ) × ℕ ↦ fr p.1.1 p.1.2 p.2) :
    Primrec₂ (mapSyntaxFormulaCode fv ff fr) := by
  have hft : Primrec₂ (mapSyntaxTermCode fv ff) := primrec₂_mapSyntaxTermCode hfv hff
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have ha : Primrec fun p : α × List ℕ ↦ p.1 := Primrec.fst
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := primrec₂_equalCode.comp (hft.comp ha hb1) (hft.comp ha hb2)
  have hr := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrelBranch := primrec_relCode.comp
    ((hb1.pair (hfr.comp ((ha.pair hb1).pair hr))).pair (Primrec.encode.comp
      (Primrec.list_map hl (hft.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
  have hget1 := (Primrec.list_getD 0).comp Primrec.snd hb1
  have hget2 := (Primrec.list_getD 0).comp Primrec.snd hb2
  have himpBranch := primrec₂_impCode.comp hget1 hget2
  have hallBranch := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep : Primrec₂ fun (a : α) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 1 then
        equalCode (mapSyntaxTermCode fv ff a hist.length.unpair.2.unpair.1)
          (mapSyntaxTermCode fv ff a hist.length.unpair.2.unpair.2)
      else if hist.length.unpair.1 = 2 then
        relCode hist.length.unpair.2.unpair.1
          (fr a hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1)
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map (mapSyntaxTermCode fv ff a)))
      else if hist.length.unpair.1 = 3 then
        impCode (hist.getD hist.length.unpair.2.unpair.1 0)
          (hist.getD hist.length.unpair.2.unpair.2 0)
      else if hist.length.unpair.1 = 4 then
        allCode (hist.getD hist.length.unpair.2 0)
      else hist.length) :=
    (Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch hlen))))).to₂
  refine Primrec.nat_strong_rec (mapSyntaxFormulaCode fv ff fr) hstep fun a c ↦ ?_
  conv_rhs => rw [mapSyntaxFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact congrArg₂ impCode (list_getD_range_map (mapSyntaxFormulaCode fv ff fr a) c _)
      (list_getD_range_map (mapSyntaxFormulaCode fv ff fr a) c _)
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact congrArg allCode (list_getD_range_map (mapSyntaxFormulaCode fv ff fr a) c _)
  · simp

private lemma mapSyntaxTermCode_relabel_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {g : α → β} {fv : ℕ → ℕ}
    (hg : ∀ x : α, fv (Encodable.encode x) = Encodable.encode (g x)) (t : L.Term α) :
    mapSyntaxTermCode (fun (_ : PUnit.{1}) ↦ fv) (fun (_ : PUnit.{1}) _ f ↦ f) PUnit.unit
        (encodeTerm t) =
      encodeTerm (t.relabel g) := by
  induction t with
  | var x =>
    rw [mapSyntaxTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    change varCode (fv (Encodable.encode x)) = encodeTerm (Term.var (g x))
    rw [encodeTerm_var, hg]
  | func f ts ih =>
    rw [mapSyntaxTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.map_ofFn]
    change funcCode _ _ _ = encodeTerm (Term.func f fun i ↦ (ts i).relabel g)
    rw [encodeTerm_func]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private lemma mapSyntaxTermCode_lhom_encode {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf : ℕ → ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    {γ : Type*} [Encodable γ] (t : L₁.Term γ) :
    mapSyntaxTermCode (fun (_ : PUnit.{1}) v ↦ v) (fun (_ : PUnit.{1}) ↦ gf) PUnit.unit
        (encodeTerm t) =
      encodeTerm (φ.onTerm t) := by
  induction t with
  | var _ => rw [mapSyntaxTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]; rfl
  | func f ts ih =>
    rw [mapSyntaxTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onTerm, encodeTerm_func,
      List.map_ofFn, hfunc]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private lemma mapSyntaxFormulaCode_lhom_encode {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf gr : ℕ → ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    (hrel : ∀ {n} (R : L₁.Relations n),
      gr n (ComputableLanguage.encodeRel R) = ComputableLanguage.encodeRel (φ.onRelation R))
    {γ : Type*} [Encodable γ] {k : ℕ} (ψ : L₁.BoundedFormula γ k) :
    mapSyntaxFormulaCode (fun (_ : PUnit.{1}) v ↦ v) (fun (_ : PUnit.{1}) ↦ gf)
        (fun (_ : PUnit.{1}) ↦ gr) PUnit.unit (encodeBoundedFormula ψ) =
      encodeBoundedFormula (φ.onBoundedFormula ψ) := by
  induction ψ with
  | falsum =>
    rw [mapSyntaxFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [mapSyntaxFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, mapSyntaxTermCode_lhom_encode φ hfunc,
      mapSyntaxTermCode_lhom_encode φ hfunc]; rfl
  | rel R ts =>
    rw [mapSyntaxFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onBoundedFormula, List.map_ofFn,
      hrel]
    congr 2
    exact congrArg List.ofFn (funext fun i ↦ mapSyntaxTermCode_lhom_encode φ hfunc (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [mapSyntaxFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all ψ ih =>
    rw [mapSyntaxFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt := lt_allCode (encodeBoundedFormula ψ)
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]; rfl

/-- Given primitive-recursive arity-indexed relabelings of function and relation codes realizing a
language homomorphism `φ : L₁ →ᴸ L₂`, sentence translation `φ.onSentence` is realized by a
primitive-recursive function on Gödel codes. -/
theorem LHom.primrec_encodeSentence {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf gr : ℕ → ℕ → ℕ}
    (hgf : Primrec₂ gf) (hgr : Primrec₂ gr)
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf n (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    (hrel : ∀ {n} (R : L₁.Relations n),
      gr n (ComputableLanguage.encodeRel R) = ComputableLanguage.encodeRel (φ.onRelation R)) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence (φ.onSentence σ) := by
  have hgf' : Primrec fun p : (PUnit.{1} × ℕ) × ℕ ↦ gf p.1.2 p.2 :=
    hgf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hgr' : Primrec fun p : (PUnit.{1} × ℕ) × ℕ ↦ gr p.1.2 p.2 :=
    hgr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine ⟨mapSyntaxFormulaCode (fun (_ : PUnit.{1}) v ↦ v) (fun (_ : PUnit.{1}) ↦ gf)
    (fun (_ : PUnit.{1}) ↦ gr) PUnit.unit, ?_, fun σ ↦ ?_⟩
  · exact (primrec₂_mapSyntaxFormulaCode (α := PUnit.{1}) Primrec.snd.to₂ hgf' hgr').comp
      (Primrec.const PUnit.unit) Primrec.id
  · exact mapSyntaxFormulaCode_lhom_encode φ hfunc hrel σ

end GenericCodeTransforms

/-! ### 2. Relabeling, Quantifiers, List Connectives, and Syntactic Open-Variable Validity -/

section RelabelAndCodeHelpers

private lemma pcComputablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma pcComputablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma encodeBoundedFormula_exs' {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs' φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_alls' {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    encodeBoundedFormula φ.alls = allCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.alls, encodeBoundedFormula_alls' φ.all, encodeBoundedFormula_all,
      Function.iterate_succ_apply]

private lemma mapSyntaxTermCode_congr {α β : Type*} {fv₁ : α → ℕ → ℕ} {fv₂ : β → ℕ → ℕ}
    {ff₁ : α → ℕ → ℕ → ℕ} {ff₂ : β → ℕ → ℕ → ℕ} {a : α} {b : β}
    (hfv : ∀ v, fv₁ a v = fv₂ b v) (hff : ∀ n f, ff₁ a n f = ff₂ b n f) (c : ℕ) :
    mapSyntaxTermCode fv₁ ff₁ a c = mapSyntaxTermCode fv₂ ff₂ b c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    conv_lhs => rw [mapSyntaxTermCode]
    conv_rhs => rw [mapSyntaxTermCode]
    rcases c.unpair.1 with _ | _ | _ <;> simp only
    · rw [hfv]
    · rw [hff]; congr 2; apply List.map_congr_left; intro x _
      by_cases hlt : x < c <;> simp [hlt, ih]

private lemma mapSyntaxFormulaCode_congr {α β : Type*} {fv₁ : α → ℕ → ℕ} {fv₂ : β → ℕ → ℕ}
    {ff₁ fr₁ : α → ℕ → ℕ → ℕ} {ff₂ fr₂ : β → ℕ → ℕ → ℕ} {a : α} {b : β}
    (hfv : ∀ v, fv₁ a v = fv₂ b v) (hff : ∀ n f, ff₁ a n f = ff₂ b n f)
    (hfr : ∀ n r, fr₁ a n r = fr₂ b n r) (c : ℕ) :
    mapSyntaxFormulaCode fv₁ ff₁ fr₁ a c = mapSyntaxFormulaCode fv₂ ff₂ fr₂ b c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    conv_lhs => rw [mapSyntaxFormulaCode]
    conv_rhs => rw [mapSyntaxFormulaCode]
    rcases c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp only
    · rw [mapSyntaxTermCode_congr hfv hff, mapSyntaxTermCode_congr hfv hff]
    · rw [hfr]; congr 2; apply List.map_congr_left; intro x _
      exact mapSyntaxTermCode_congr hfv hff x
    · refine congrArg₂ impCode ?_ ?_
      · by_cases hlt : c.unpair.2.unpair.1 < c <;> simp [hlt, ih]
      · by_cases hlt : c.unpair.2.unpair.2 < c <;> simp [hlt, ih]
    · by_cases hlt : c.unpair.2 < c <;> simp [hlt, ih]

private def relabelVarCode (n : ℕ) (gv : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v % 2 = 0 then gv (v / 2) else 2 * n + v

private lemma primrec₂_relabelVarCode {α : Type*} [Primcodable α] {fn : α → ℕ}
    {gv : α → ℕ → ℕ} (hfn : Primrec fn) (hgv : Primrec₂ gv) :
    Primrec₂ fun a v ↦ relabelVarCode (fn a) (gv a) v :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (hgv.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hfn.comp Primrec.fst))
      Primrec.snd)).to₂

private def relabelFormulaCode (n : ℕ) (gv : ℕ → ℕ) (c : ℕ) : ℕ :=
  mapSyntaxFormulaCode (fun (_ : PUnit.{1}) ↦ relabelVarCode n gv)
    (fun (_ : PUnit.{1}) _ f ↦ f) (fun (_ : PUnit.{1}) _ r ↦ r) PUnit.unit c

private lemma primrec₂_relabelFormulaCode {α : Type*} [Primcodable α] {fn : α → ℕ}
    {gv : α → ℕ → ℕ} (hfn : Primrec fn) (hgv : Primrec₂ gv) :
    Primrec₂ fun a c ↦ relabelFormulaCode (fn a) (gv a) c :=
  (primrec₂_mapSyntaxFormulaCode (primrec₂_relabelVarCode hfn hgv)
    Primrec.snd Primrec.snd).of_eq fun a c ↦
      mapSyntaxFormulaCode_congr (a := a) (b := PUnit.unit)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) c

private lemma encode_relabelAux {α β : Type*} [Encodable α] [Encodable β] {n m : ℕ}
    {g : α → β ⊕ Fin n} {gv : ℕ → ℕ}
    (hg : ∀ a : α, gv (Encodable.encode a) = Encodable.encode (g a)) (x : α ⊕ Fin m) :
    relabelVarCode n gv (Encodable.encode x) =
      Encodable.encode (BoundedFormula.relabelAux g m x) := by
  rcases x with a | j
  · have hmod : (2 * Encodable.encode a) % 2 = 0 := by omega
    have hdiv : (2 * Encodable.encode a) / 2 = Encodable.encode a := by omega
    change relabelVarCode n gv (2 * Encodable.encode a) = _
    rw [relabelVarCode, hmod, hdiv, ite_eq_left rfl, hg a]
    cases hg' : g a with
    | inl b => simp [BoundedFormula.relabelAux, hg']
    | inr i =>
      simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, hg',
        Equiv.sumAssoc_apply_inl_inr, Sum.map_inr, finSumFinEquiv_apply_left]
      rfl
  · change relabelVarCode n gv (2 * j.val + 1) = _
    have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    rw [relabelVarCode, (ite_eq_right hmod)]
    simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inr,
      Equiv.sumAssoc_apply_inr, finSumFinEquiv_apply_right]
    change 2 * n + (2 * j.val + 1) = 2 * (n + j.val) + 1; omega

private lemma relabelTermCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {n m : ℕ}
    {g : α → β ⊕ Fin n} {gv : ℕ → ℕ}
    (hg : ∀ a : α, gv (Encodable.encode a) = Encodable.encode (g a))
    (t : L.Term (α ⊕ Fin m)) :
    mapSyntaxTermCode (fun (_ : PUnit.{1}) ↦ relabelVarCode n gv)
        (fun (_ : PUnit.{1}) _ f ↦ f) PUnit.unit (encodeTerm t) =
      encodeTerm (t.relabel (BoundedFormula.relabelAux g m)) :=
  mapSyntaxTermCode_relabel_encode (encode_relabelAux hg) t

private lemma relabelFormulaCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {n : ℕ}
    {g : α → β ⊕ Fin n} {gv : ℕ → ℕ}
    (hg : ∀ a : α, gv (Encodable.encode a) = Encodable.encode (g a)) :
    ∀ {m : ℕ} (φ : L.BoundedFormula α m),
      relabelFormulaCode n gv (encodeBoundedFormula φ) =
        encodeBoundedFormula (φ.relabel g)
  | _, .falsum => by
    rw [relabelFormulaCode, mapSyntaxFormulaCode, encodeBoundedFormula_falsum, falsumCode_def,
      Nat.unpair_pair]; rfl
  | _, .equal t₁ t₂ => by
    rw [relabelFormulaCode, mapSyntaxFormulaCode, encodeBoundedFormula_equal, equalCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, relabelTermCode_encode hg, relabelTermCode_encode hg]; rfl
  | _, .rel R ts => by
    rw [relabelFormulaCode, mapSyntaxFormulaCode, encodeBoundedFormula_rel, relCode_def,
      Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.relabel,
      BoundedFormula.mapTermRel, id_eq, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ relabelTermCode_encode hg (ts i))
  | _, .imp φ₁ φ₂ => by
    rw [relabelFormulaCode, mapSyntaxFormulaCode, encodeBoundedFormula_imp, impCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte]
    exact congrArg₂ impCode (relabelFormulaCode_encode hg φ₁) (relabelFormulaCode_encode hg φ₂)
  | _, .all φ => by
    rw [relabelFormulaCode, mapSyntaxFormulaCode, encodeBoundedFormula_all, allCode_def,
      Nat.unpair_pair]
    dsimp only
    have hlt := lt_allCode (encodeBoundedFormula φ); simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte]
    have ih := relabelFormulaCode_encode hg φ
    rw [relabelFormulaCode] at ih
    rw [ih]
    change allCode (encodeBoundedFormula (φ.relabel g)) =
      encodeBoundedFormula (((φ.relabel g).castLE _).all)
    rw [encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private lemma relabelVarsCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {n : ℕ}
    {g : α → β ⊕ Fin n} {gv : ℕ → ℕ}
    (hg : ∀ a : α, gv (Encodable.encode a) = Encodable.encode (g a))
    (φ : L.BoundedFormula α 0) :
    relabelFormulaCode n gv (encodeBoundedFormula φ) =
      encodeBoundedFormula (BoundedFormula.relabelVars g φ) := by
  rw [BoundedFormula.relabelVars_def, encodeBoundedFormula_castLE, relabelFormulaCode_encode hg]

/-- Gödel-code transformation realizing free-variable relabeling `BoundedFormula.relabelFree`. -/
def relabelFreeCode (gv : ℕ → ℕ) (c : ℕ) : ℕ :=
  relabelFormulaCode 0 (fun a ↦ 2 * gv a) c

/-- Primitive recursiveness of `relabelFreeCode` for a `Primrec₂` variable relabeling map. -/
theorem primrec₂_relabelFreeCode {α : Type*} [Primcodable α] {gv : α → ℕ → ℕ}
    (hgv : Primrec₂ gv) : Primrec₂ fun a c ↦ relabelFreeCode (gv a) c :=
  primrec₂_relabelFormulaCode (Primrec.const 0)
    (Primrec.nat_mul.comp (Primrec.const 2) hgv).to₂

/-- Correctness of `relabelFreeCode` with respect to `BoundedFormula.relabelFree`. -/
theorem relabelFreeCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α β : Type*} [Encodable α] [Encodable β] {g : α → β} {gv : ℕ → ℕ}
    (hg : ∀ a : α, gv (Encodable.encode a) = Encodable.encode (g a))
    (φ : L.BoundedFormula α 0) :
    relabelFreeCode gv (encodeBoundedFormula φ) = encodeBoundedFormula (relabelFree g φ) :=
  relabelVarsCode_encode (n := 0) (fun a ↦ by simp [hg a]) φ

/-- Gödel code of the conjunction `BoundedFormula.listInf` of a list of formula codes. -/
def listInfCode (cs : List ℕ) : ℕ := cs.foldr andCode topCode

@[simp] theorem listInfCode_nil : listInfCode [] = topCode := by rfl

@[simp] theorem listInfCode_cons (c : ℕ) (cs : List ℕ) :
    listInfCode (c :: cs) = andCode c (listInfCode cs) := by rfl

/-- Gödel code of the disjunction `BoundedFormula.listSup` of a list of formula codes. -/
def listSupCode (cs : List ℕ) : ℕ := cs.foldr orCode falsumCode

@[simp] theorem listSupCode_nil : listSupCode [] = falsumCode := by rfl

@[simp] theorem listSupCode_cons (c : ℕ) (cs : List ℕ) :
    listSupCode (c :: cs) = orCode c (listSupCode cs) := by rfl

/-- `listInfCode` is primitive recursive. -/
theorem primrec_listInfCode : Primrec listInfCode :=
  Primrec.list_foldr Primrec.id (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- `listSupCode` is primitive recursive. -/
theorem primrec_listSupCode : Primrec listSupCode :=
  Primrec.list_foldr Primrec.id (Primrec.const falsumCode)
    (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Correctness of `listInfCode` with respect to `BoundedFormula.listInf`. -/
theorem listInfCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (fs : List (L.BoundedFormula α k)) :
    listInfCode (fs.map encodeBoundedFormula) = encodeBoundedFormula (listInf fs) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [listInfCode, List.map_cons, List.foldr_cons, listInf_cons, encodeBoundedFormula_inf]
    exact congrArg (andCode (encodeBoundedFormula φ)) ih

/-- Correctness of `listSupCode` with respect to `BoundedFormula.listSup`. -/
theorem listSupCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (fs : List (L.BoundedFormula α k)) :
    listSupCode (fs.map encodeBoundedFormula) = encodeBoundedFormula (listSup fs) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [listSupCode, List.map_cons, List.foldr_cons, listSup_cons, encodeBoundedFormula_sup]
    exact congrArg (orCode (encodeBoundedFormula φ)) ih

/-- Gödel-code combinator realizing `BoundedFormula.existsTuple`. -/
def existsTupleCode (d c : ℕ) : ℕ := exCode^[d] (relabelFormulaCode d (fun v ↦ v) c)

/-- Gödel-code combinator realizing `BoundedFormula.forallTuple`. -/
def forallTupleCode (d c : ℕ) : ℕ := allCode^[d] (relabelFormulaCode d (fun v ↦ v) c)

/-- `existsTupleCode` is primitive recursive. -/
theorem primrec₂_existsTupleCode : Primrec₂ existsTupleCode :=
  (Primrec.nat_iterate Primrec.fst
    ((primrec₂_relabelFormulaCode Primrec.fst Primrec.snd.to₂).comp Primrec.id Primrec.snd)
    (primrec_exCode.comp Primrec.snd).to₂).to₂

/-- `forallTupleCode` is primitive recursive. -/
theorem primrec₂_forallTupleCode : Primrec₂ forallTupleCode :=
  (Primrec.nat_iterate Primrec.fst
    ((primrec₂_relabelFormulaCode Primrec.fst Primrec.snd.to₂).comp Primrec.id Primrec.snd)
    (primrec_allCode.comp Primrec.snd).to₂).to₂

/-- Correctness of `existsTupleCode` with respect to `BoundedFormula.existsTuple`. -/
@[simp]
theorem existsTupleCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {d : ℕ} (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    existsTupleCode d (encodeBoundedFormula φ) = encodeBoundedFormula (existsTuple d φ) := by
  rw [existsTuple_def, encodeBoundedFormula_exs',
    ← relabelVarsCode_encode (g := _root_.id) (gv := fun v ↦ v) (fun _ ↦ rfl) φ]
  rfl

/-- Correctness of `forallTupleCode` with respect to `BoundedFormula.forallTuple`. -/
@[simp]
theorem forallTupleCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {d : ℕ} (φ : L.BoundedFormula (α ⊕ Fin d) 0) :
    forallTupleCode d (encodeBoundedFormula φ) = encodeBoundedFormula (forallTuple d φ) := by
  rw [forallTuple_def, encodeBoundedFormula_alls',
    ← relabelVarsCode_encode (g := _root_.id) (gv := fun v ↦ v) (fun _ ↦ rfl) φ]
  rfl

private lemma sumFin_eq_list_sum : ∀ {m : ℕ} (ds : Fin m → ℕ),
    sumFin ds = (List.ofFn ds).sum
  | 0, _ => rfl
  | _ + 1, ds => by rw [sumFin_succ, List.ofFn_succ, List.sum_cons, sumFin_eq_list_sum]; rfl

private lemma sigmaDimEquiv_val : ∀ {m : ℕ} (ds : Fin m → ℕ) (p : Σ i : Fin m, Fin (ds i)),
    (sigmaDimEquiv ds p).val = ((List.ofFn ds).take p.1.val).sum + p.2.val
  | 0, _, ⟨i, _⟩ => i.elim0
  | _ + 1, ds, ⟨i, j⟩ => by
    refine Fin.cases (fun j₀ ↦ ?_) (fun i' j' ↦ ?_) i j
    · simp only [Fin.val_zero, List.take_zero, List.sum_nil, zero_add]
      change (finSumFinEquiv (Sum.inl j₀)).val = j₀.val
      simp
    · simp only [sigmaDimEquiv, sigmaSuccEquiv, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
        List.sum_cons, add_assoc]
      exact congrArg (ds 0 + ·) (sigmaDimEquiv_val (Fin.tail ds) ⟨i', j'⟩)

private def sigmaRelabelVar (ds : List ℕ) (v : ℕ) : ℕ :=
  if v % 2 = 0 then v else 2 * ((ds.take (v / 2).unpair.1).sum + (v / 2).unpair.2) + 1

/-- Gödel-code combinator realizing `BoundedFormula.existsSigma`. -/
def existsSigmaCode (ds : List ℕ) (c : ℕ) : ℕ :=
  existsTupleCode ds.sum (relabelFreeCode (sigmaRelabelVar ds) c)

/-- Gödel-code combinator realizing `BoundedFormula.forallSigma`. -/
def forallSigmaCode (ds : List ℕ) (c : ℕ) : ℕ :=
  forallTupleCode ds.sum (relabelFreeCode (sigmaRelabelVar ds) c)

private lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [id_eq] at ih ⊢
      rw [List.foldr_cons, ih, List.sum_cons]

private lemma primrec₂_sigmaRelabelVar : Primrec₂ sigmaRelabelVar := by
  have htake : Primrec₂ fun (ds : List ℕ) (v : ℕ) ↦
      (ds.take (v / 2).unpair.1).sum :=
    (primrec_list_sum.comp (Primrec.list_take.comp
      (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))) Primrec.fst)).to₂
  have hsum := Primrec.nat_add.comp htake
    (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))
  exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    Primrec.snd (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hsum))).to₂

/-- `existsSigmaCode` is primitive recursive. -/
theorem primrec₂_existsSigmaCode : Primrec₂ existsSigmaCode :=
  primrec₂_existsTupleCode.comp (primrec_list_sum.comp Primrec.fst)
    ((primrec₂_relabelFreeCode primrec₂_sigmaRelabelVar).comp Primrec.fst Primrec.snd)

/-- `forallSigmaCode` is primitive recursive. -/
theorem primrec₂_forallSigmaCode : Primrec₂ forallSigmaCode :=
  primrec₂_forallTupleCode.comp (primrec_list_sum.comp Primrec.fst)
    ((primrec₂_relabelFreeCode primrec₂_sigmaRelabelVar).comp Primrec.fst Primrec.snd)

private lemma relabelFreeCode_sigmaRelabelVar {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) :
    relabelFreeCode (sigmaRelabelVar (List.ofFn ds)) (encodeBoundedFormula φ) =
      encodeBoundedFormula (relabelFree (Sum.map _root_.id ⇑(sigmaDimEquiv ds)) φ) := by
  refine relabelFreeCode_encode (fun x ↦ ?_) φ
  rcases x with a | ⟨i, j⟩
  · change sigmaRelabelVar (List.ofFn ds) (2 * Encodable.encode a) = 2 * Encodable.encode a
    simp [sigmaRelabelVar]
  · change sigmaRelabelVar (List.ofFn ds) (2 * Nat.pair i.val j.val + 1) =
      2 * (sigmaDimEquiv ds ⟨i, j⟩).val + 1
    have hmod : (2 * Nat.pair i.val j.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * Nat.pair i.val j.val + 1) / 2 = Nat.pair i.val j.val := by omega
    rw [sigmaRelabelVar, (ite_eq_right hmod), hdiv, Nat.unpair_pair,
      sigmaDimEquiv_val]

/-- Correctness of `existsSigmaCode` with respect to `BoundedFormula.existsSigma`. -/
theorem existsSigmaCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) :
    existsSigmaCode (List.ofFn ds) (encodeBoundedFormula φ) =
      encodeBoundedFormula (existsSigma ds φ) := by
  rw [existsSigma_def, existsSigmaCode, ← sumFin_eq_list_sum ds,
    relabelFreeCode_sigmaRelabelVar ds φ, existsTupleCode_encode]

/-- Correctness of `forallSigmaCode` with respect to `BoundedFormula.forallSigma`. -/
theorem forallSigmaCode_encode {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {m : ℕ} (ds : Fin m → ℕ)
    (φ : L.BoundedFormula (α ⊕ (Σ i : Fin m, Fin (ds i))) 0) :
    forallSigmaCode (List.ofFn ds) (encodeBoundedFormula φ) =
      encodeBoundedFormula (forallSigma ds φ) := by
  rw [forallSigma_def, forallSigmaCode, ← sumFin_eq_list_sum ds,
    relabelFreeCode_sigmaRelabelVar ds φ, forallTupleCode_encode]

/-- Enumeration of all length-`m` lists with entries in `List.range numPieces`. -/
def allTupleLists (numPieces : ℕ) : ℕ → List (List ℕ)
  | 0 => [ [] ]
  | m + 1 => (List.range numPieces).flatMap fun p ↦ (allTupleLists numPieces m).map (p :: ·)

@[simp] theorem allTupleLists_zero (numPieces : ℕ) : allTupleLists numPieces 0 = [ [] ] := by rfl

@[simp] theorem allTupleLists_succ (numPieces m : ℕ) :
    allTupleLists numPieces (m + 1) =
      (List.range numPieces).flatMap fun p ↦ (allTupleLists numPieces m).map (p :: ·) := by rfl

/-- `allTupleLists` is primitive recursive. -/
theorem primrec₂_allTupleLists : Primrec₂ allTupleLists := by
  have hstep : Primrec₂ fun (q : ℕ) (p : ℕ × List (List ℕ)) ↦
      (List.range q).flatMap fun r ↦ p.2.map (r :: ·) :=
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  refine (Primrec.nat_rec (Primrec.const ([ [] ] : List (List ℕ))) hstep).of_eq fun a m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [allTupleLists, ih]

/-- Exact correspondence between `allTupleLists` and `PiecewiseInterpretation.allPieceTuples`. -/
theorem allTupleLists_eq (numPieces : ℕ) : ∀ m : ℕ,
    allTupleLists numPieces m =
      (PiecewiseInterpretation.allPieceTuples numPieces m).map
        fun ps ↦ List.ofFn fun i ↦ (ps i).val
  | 0 => rfl
  | m + 1 => by
    rw [allTupleLists, allTupleLists_eq numPieces m, PiecewiseInterpretation.allPieceTuples,
      List.map_flatMap]
    have hfr : List.range numPieces = (List.finRange numPieces).map Fin.val := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hfr, List.flatMap_map]; congr 1; funext p
    rw [List.map_map, List.map_map]; congr 1; funext ps
    simp [List.ofFn_succ]

private def allEvenTermCode {α : Type*} (pEven : α → ℕ → Bool) (a : α) (c : ℕ) : Bool :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => if body % 2 = 0 then pEven a (body / 2) else true
  | 1 => (Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).all fun x ↦
      if _ : x < c then allEvenTermCode pEven a x else false
  | _ => true
termination_by c

private lemma primrec₂_allEvenTermCode {α : Type*} [Primcodable α] {pEven : α → ℕ → Bool}
    (hp : Primrec₂ pEven) : Primrec₂ (allEvenTermCode pEven) := by
  have hlen : Primrec fun p : α × List Bool ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hl := (Primrec.ofNat (List ℕ)).comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hbody))))
  have hvar := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 0))
    (hp.comp Primrec.fst (Primrec.nat_div.comp hbody (Primrec.const 2))) (Primrec.const true)
  have hget : Primrec₂ fun (hist : List Bool) (x : ℕ) ↦ hist.getD x false :=
    Primrec.list_getD false
  have hall := Primrec.list_foldr
    (Primrec.list_map hl (hget.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
    (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hall (Primrec.const true)))
  refine Primrec.nat_strong_rec (allEvenTermCode pEven) hstep.to₂ fun a c ↦ ?_
  conv_rhs => rw [allEvenTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hfold : ∀ l : List Bool, l.foldr (fun x y ↦ x && y) true = true ↔ ∀ b ∈ l, b = true := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]
    rw [Bool.eq_iff_iff, hfold, List.all_eq_true]
    simp only [List.mem_map]
    refine ⟨fun H x hx ↦ ?_, ?_⟩
    · have := H _ ⟨x, hx, rfl⟩
      by_cases hlt : x < c
      · simpa [hlt, List.getD_eq_getElem?_getD] using this
      · simp [hlt, List.getD_eq_getElem?_getD] at this
    · rintro H _ ⟨x, hx, rfl⟩
      have := H x hx
      by_cases hlt : x < c
      · simpa [hlt, List.getD_eq_getElem?_getD] using this
      · simp [hlt] at this
  · simp

private def allEvenFormulaCode {α : Type*} (pEven : α → ℕ → Bool) (a : α) (c : ℕ) : Bool :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => true
  | 1 => allEvenTermCode pEven a body.unpair.1 && allEvenTermCode pEven a body.unpair.2
  | 2 => (Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).all (allEvenTermCode pEven a)
  | 3 => (if _ : body.unpair.1 < c then allEvenFormulaCode pEven a body.unpair.1 else false) &&
      (if _ : body.unpair.2 < c then allEvenFormulaCode pEven a body.unpair.2 else false)
  | 4 => if _ : body < c then allEvenFormulaCode pEven a body else false
  | _ => true
termination_by c

private lemma primrec₂_allEvenFormulaCode {α : Type*} [Primcodable α] {pEven : α → ℕ → Bool}
    (hp : Primrec₂ pEven) : Primrec₂ (allEvenFormulaCode pEven) := by
  have ht := primrec₂_allEvenTermCode hp
  have hlen : Primrec fun p : α × List Bool ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have heq := Primrec.and.comp (ht.comp Primrec.fst hb1) (ht.comp Primrec.fst hb2)
  have hrel := Primrec.list_foldr
    (Primrec.list_map hl (ht.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
    (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have himp := Primrec.and.comp ((Primrec.list_getD false).comp Primrec.snd hb1)
    ((Primrec.list_getD false).comp Primrec.snd hb2)
  have hall := (Primrec.list_getD false).comp Primrec.snd hbody
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrel
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall (Primrec.const true)))))
  refine Primrec.nat_strong_rec (allEvenFormulaCode pEven) hstep.to₂ fun a c ↦ ?_
  conv_rhs => rw [allEvenFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hfold : ∀ l : List Bool, l.foldr (fun x y ↦ x && y) true = true ↔ ∀ b ∈ l, b = true := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]
    rw [Bool.eq_iff_iff, hfold, List.all_eq_true]; simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine congrArg₂ (· && ·) ?_ ?_
    · by_cases hlt : c.unpair.2.unpair.1 < c <;> simp [hlt, List.getD_eq_getElem?_getD]
    · by_cases hlt : c.unpair.2.unpair.2 < c <;> simp [hlt, List.getD_eq_getElem?_getD]
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    by_cases hlt : c.unpair.2 < c <;> simp [hlt, List.getD_eq_getElem?_getD]
  · simp

/-- Predicate asserting that `c` is the Gödel code of a valid open `L`-formula whose free-variable
codes satisfy the Boolean acceptance check `pEven a`. -/
def isOpenFormulaCode {α : Type*} (pEven : α → ℕ → Bool) (L : Language.{0, 0})
    [ComputableLanguage L] (a : α) (c : ℕ) : Prop :=
  allEvenFormulaCode pEven a c = true ∧
    isBoundedFormulaCode L 1 (relabelFormulaCode 1 (fun _ ↦ 1) c)

/-- Computability of `isOpenFormulaCode` for any `Primrec₂` free-variable filter `pEven`. -/
theorem computablePred_isOpenFormulaCode {α : Type*} [Primcodable α]
    {L : Language.{0, 0}} [ComputableLanguage L] {pEven : α → ℕ → Bool}
    (hp : Primrec₂ pEven) :
    ComputablePred fun p : α × ℕ ↦ isOpenFormulaCode pEven L p.1 p.2 := by
  have h1 : ComputablePred fun p : α × ℕ ↦ allEvenFormulaCode pEven p.1 p.2 = true :=
    Computable.computablePred ((primrec₂_allEvenFormulaCode hp).to_comp)
  have hrel : Primrec fun p : α × ℕ ↦ (1, relabelFormulaCode 1 (fun _ ↦ 1) p.2) :=
    (Primrec.const 1).pair
      ((primrec₂_relabelFormulaCode (Primrec.const 1) (Primrec.const 1).to₂).comp
        (Primrec.const (PUnit.unit : PUnit.{1})) Primrec.snd)
  have h2 : ComputablePred fun p : α × ℕ ↦
      isBoundedFormulaCode L 1 (relabelFormulaCode 1 (fun _ ↦ 1) p.2) :=
    pcComputablePred_comp (p := fun q : ℕ × ℕ ↦ isBoundedFormulaCode L q.1 q.2)
      (computablePred_isBoundedFormulaCode L) hrel.to_comp
  exact pcComputablePred_and h1 h2

private lemma isOpenTermCode_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e) :
    ∀ c m, allEvenTermCode pEven a c = true →
      isTermCode L (1 + m)
        (mapSyntaxTermCode (fun (_ : PUnit.{1}) ↦ relabelVarCode 1 (fun _ ↦ 1))
          (fun (_ : PUnit.{1}) _ f ↦ f) PUnit.unit c) →
      ∃ t : L.Term (γ ⊕ Fin m), encodeTerm t = c := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m hev htc
    rw [allEvenTermCode] at hev
    rw [mapSyntaxTermCode] at htc
    rcases htag : c.unpair.1 with _ | _ | _
    · simp only [htag] at hev htc
      obtain ⟨t', ht'⟩ := htc
      cases t' with
      | var x =>
        rcases x with e | i; · exact e.elim
        rw [encodeTerm_var, varCode_def] at ht'
        have hrel := (Nat.pair_eq_pair.1 ht').2
        by_cases hmod : c.unpair.2 % 2 = 0
        · simp only [hmod, ↓reduceIte] at hev
          obtain ⟨x, hx⟩ := (hp _).mp hev
          refine ⟨Term.var (.inl x), ?_⟩
          rw [encodeTerm_var, varCode_def]
          change Nat.pair 0 (2 * Encodable.encode x) = c
          rw [hx, show 2 * (c.unpair.2 / 2) = c.unpair.2 by omega, ← htag]
          exact Nat.pair_unpair c
        · simp only [relabelVarCode, hmod, ↓reduceIte] at hrel
          have hi_enc : Encodable.encode (Sum.inr i : Empty ⊕ Fin (1 + m)) = 2 * i.val + 1 := rfl
          rw [hi_enc] at hrel
          have hlt : c.unpair.2 / 2 < m := by
            have := i.isLt; omega
          refine ⟨Term.var (.inr ⟨c.unpair.2 / 2, hlt⟩), ?_⟩
          rw [encodeTerm_var, varCode_def]
          change Nat.pair 0 (2 * (c.unpair.2 / 2) + 1) = c
          rw [show 2 * (c.unpair.2 / 2) + 1 = c.unpair.2 by omega, ← htag]
          exact Nat.pair_unpair c
      | func _ _ =>
        rw [encodeTerm_func, funcCode_def] at ht'
        exact absurd (Nat.pair_eq_pair.1 ht').1 (by decide)
    · simp only [htag, List.all_eq_true] at hev htc
      obtain ⟨t', ht'⟩ := htc
      cases t' with
      | var _ =>
        rw [encodeTerm_var, varCode_def, funcCode_def] at ht'
        exact absurd (Nat.pair_eq_pair.1 ht').1 (by decide)
      | @func n f ts' =>
        rw [encodeTerm_func, funcCode_def] at ht'
        have h0 := (Nat.pair_eq_pair.1 ht').2
        have hn := (Nat.pair_eq_pair.1 h0).1
        have h2 := (Nat.pair_eq_pair.1 h0).2
        have hf := (Nat.pair_eq_pair.1 h2).1
        have hargs := (Nat.pair_eq_pair.1 h2).2
        let l := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
        have hce : c = funcCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
            (Encodable.encode l) := by
          simp only [funcCode_def, l, Denumerable.encode_ofNat, Nat.pair_unpair]
          exact (Nat.pair_unpair c).symm.trans (by rw [htag])
        have hmap := Encodable.encode_injective hargs
        have hlen : l.length = n := by
          have := congrArg List.length hmap; simp only [List.length_map, List.length_ofFn] at this
          exact this.symm
        subst hn
        have hmem_fn : ∀ i : Fin l.length,
            ∃ t : L.Term (γ ⊕ Fin m), encodeTerm t = l[i.val] := fun i ↦ by
          have hmem : l[i.val] ∈ l := List.getElem_mem _
          have hlt : l[i.val] < c := lt_of_lt_of_eq (lt_funcCode_of_mem hmem) hce.symm
          have hev_i : allEvenTermCode pEven a l[i.val] = true := by
            simpa [hlt] using hev _ hmem
          have hget := (List.ext_getElem_iff.1 hmap).2 i.val
            (by rw [List.length_ofFn]; exact hlen ▸ i.isLt)
            (by rw [List.length_map]; exact i.isLt)
          simp only [List.getElem_ofFn, List.getElem_map] at hget
          change encodeTerm (ts' ⟨i.val, hlen ▸ i.isLt⟩) =
            if _ : l[i.val] < c then
              mapSyntaxTermCode (fun (_ : PUnit.{1}) ↦ relabelVarCode 1 (fun _ ↦ 1))
                (fun (_ : PUnit.{1}) _ f ↦ f) PUnit.unit l[i.val]
            else 0 at hget
          rw [dite_eq_left hlt] at hget
          have htc_i : isTermCode L (1 + m) (mapSyntaxTermCode
              (fun (_ : PUnit.{1}) ↦ relabelVarCode 1 (fun _ ↦ 1))
              (fun (_ : PUnit.{1}) _ f ↦ f) PUnit.unit l[i.val]) :=
            ⟨ts' ⟨i.val, hlen ▸ i.isLt⟩, hget⟩
          exact ih _ hlt m hev_i htc_i
        choose ts hts using hmem_fn
        refine ⟨Term.func f (fun i ↦ ts ⟨i.val, hlen.symm ▸ i.isLt⟩), ?_⟩
        rw [encodeTerm_func, hf]
        refine (congrArg (funcCode _ _) (congrArg Encodable.encode ?_)).trans hce.symm
        refine List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_
        have hj' : j < l.length := by simpa [hlen] using hj
        simpa [List.getElem_ofFn] using hts ⟨j, hj'⟩
    · simp only [htag] at htc
      obtain ⟨t', ht'⟩ := htc
      have hfst := congrArg (fun k ↦ k.unpair.1) ht'
      cases t' with
      | var _ => rw [encodeTerm_var, varCode_def, Nat.unpair_pair] at hfst; omega
      | func _ _ => rw [encodeTerm_func, funcCode_def, Nat.unpair_pair] at hfst; omega

private lemma isOpenFormulaCode_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e) :
    ∀ c m, allEvenFormulaCode pEven a c = true →
      isBoundedFormulaCode L (1 + m) (relabelFormulaCode 1 (fun _ ↦ 1) c) →
      ∃ φ : L.BoundedFormula γ m, encodeBoundedFormula φ = c := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m hev hfc
    rw [allEvenFormulaCode] at hev
    rw [relabelFormulaCode, mapSyntaxFormulaCode] at hfc; dsimp only at hfc
    rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp only [htag] at hfc
      obtain ⟨ψ, hψ⟩ := hfc
      have hfst := congrArg (fun k ↦ k.unpair.1) hψ
      cases ψ with
      | falsum => rw [encodeBoundedFormula_falsum] at hψ; exact ⟨.falsum, hψ⟩
      | equal _ _ =>
        rw [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair] at hfst; omega
      | rel _ _ =>
        rw [encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair] at hfst; omega
      | imp _ _ =>
        rw [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at hfst; omega
      | all _ =>
        rw [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at hfst; omega
    · simp only [htag, Bool.and_eq_true] at hev hfc
      obtain ⟨ψ, hψ⟩ := hfc
      cases ψ with
      | equal t₁' t₂' =>
        rw [encodeBoundedFormula_equal, equalCode_def] at hψ
        have hp1 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hψ).2
        obtain ⟨t₁, ht₁⟩ := isOpenTermCode_sound hp _ m hev.1 ⟨t₁', hp1.1⟩
        obtain ⟨t₂, ht₂⟩ := isOpenTermCode_sound hp _ m hev.2 ⟨t₂', hp1.2⟩
        refine ⟨.equal t₁ t₂, ?_⟩
        rw [encodeBoundedFormula_equal, ht₁, ht₂, equalCode_def]
        have hc1 : c.unpair.1 = 1 := htag
        rw [← hc1, Nat.pair_unpair, Nat.pair_unpair]
      | falsum =>
        rw [encodeBoundedFormula_falsum, falsumCode_def, equalCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | rel _ _ =>
        rw [encodeBoundedFormula_rel, relCode_def, equalCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | imp _ _ =>
        rw [encodeBoundedFormula_imp, impCode_def, equalCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | all _ =>
        rw [encodeBoundedFormula_all, allCode_def, equalCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
    · simp only [htag, List.all_eq_true] at hev hfc
      obtain ⟨ψ, hψ⟩ := hfc
      cases ψ with
      | @rel _ n R ts' =>
        rw [encodeBoundedFormula_rel, relCode_def] at hψ
        have h0 := (Nat.pair_eq_pair.1 hψ).2
        have hn := (Nat.pair_eq_pair.1 h0).1
        have h2 := (Nat.pair_eq_pair.1 h0).2
        have hR := (Nat.pair_eq_pair.1 h2).1
        have hargs := (Nat.pair_eq_pair.1 h2).2
        let l := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
        have hce : c = relCode c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1
            (Encodable.encode l) := by
          simp only [relCode_def, l, Denumerable.encode_ofNat, Nat.pair_unpair]
          exact (Nat.pair_unpair c).symm.trans (by rw [htag])
        have hmap := Encodable.encode_injective hargs
        have hlen : l.length = n := by
          have := congrArg List.length hmap; simp only [List.length_map, List.length_ofFn] at this
          exact this.symm
        subst hn
        have hmem_fn : ∀ i : Fin l.length,
            ∃ t : L.Term (γ ⊕ Fin m), encodeTerm t = l[i.val] := fun i ↦ by
          have hmem : l[i.val] ∈ l := List.getElem_mem _
          have hget := (List.ext_getElem_iff.1 hmap).2 i.val
            (by rw [List.length_ofFn]; exact hlen ▸ i.isLt)
            (by rw [List.length_map]; exact i.isLt)
          simp only [List.getElem_ofFn, List.getElem_map] at hget
          exact isOpenTermCode_sound hp _ m (hev _ hmem)
            ⟨ts' ⟨i.val, hlen ▸ i.isLt⟩, by simpa [l] using hget⟩
        choose ts hts using hmem_fn
        refine ⟨BoundedFormula.rel R (fun i ↦ ts ⟨i.val, hlen.symm ▸ i.isLt⟩), ?_⟩
        rw [encodeBoundedFormula_rel, hR]
        refine (congrArg (relCode _ _) (congrArg Encodable.encode ?_)).trans hce.symm
        refine List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_
        have hj' : j < l.length := by simpa [hlen] using hj
        simpa [List.getElem_ofFn] using hts ⟨j, hj'⟩
      | falsum =>
        rw [encodeBoundedFormula_falsum, falsumCode_def, relCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | equal _ _ =>
        rw [encodeBoundedFormula_equal, equalCode_def, relCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | imp _ _ =>
        rw [encodeBoundedFormula_imp, impCode_def, relCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | all _ =>
        rw [encodeBoundedFormula_all, allCode_def, relCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
    · simp only [htag, Bool.and_eq_true] at hev hfc
      have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        simp only [impCode_def, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
      have hlt₂ := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
      simp only [hlt₁, hlt₂, ↓reduceDIte] at hev hfc
      obtain ⟨ψ, hψ⟩ := hfc
      cases ψ with
      | imp ψ₁ ψ₂ =>
        rw [encodeBoundedFormula_imp, impCode_def] at hψ
        have hp1 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 hψ).2
        obtain ⟨φ₁, hφ₁⟩ := ih _ hlt₁ m hev.1 ⟨ψ₁, hp1.1⟩
        obtain ⟨φ₂, hφ₂⟩ := ih _ hlt₂ m hev.2 ⟨ψ₂, hp1.2⟩
        exact ⟨φ₁.imp φ₂, by rw [encodeBoundedFormula_imp, hφ₁, hφ₂, ← hce]⟩
      | falsum =>
        rw [encodeBoundedFormula_falsum, falsumCode_def, impCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | equal _ _ =>
        rw [encodeBoundedFormula_equal, equalCode_def, impCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | rel _ _ =>
        rw [encodeBoundedFormula_rel, relCode_def, impCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | all _ =>
        rw [encodeBoundedFormula_all, allCode_def, impCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
    · simp only [htag] at hev hfc
      have hce : c = allCode c.unpair.2 := (Nat.pair_unpair c).symm.trans (by rw [htag]; rfl)
      have hlt := lt_of_lt_of_eq (lt_allCode _) hce.symm
      simp only [hlt, ↓reduceDIte] at hev hfc
      obtain ⟨ψ, hψ⟩ := hfc
      cases ψ with
      | all ψ₀ =>
        rw [encodeBoundedFormula_all, allCode_def] at hψ
        have hbody := (Nat.pair_eq_pair.1 hψ).2
        obtain ⟨φ₀, hφ₀⟩ := ih _ hlt (m + 1) hev ⟨ψ₀, hbody⟩
        exact ⟨φ₀.all, by rw [encodeBoundedFormula_all, hφ₀, ← hce]⟩
      | falsum =>
        rw [encodeBoundedFormula_falsum, falsumCode_def, allCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | equal _ _ =>
        rw [encodeBoundedFormula_equal, equalCode_def, allCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | rel _ _ =>
        rw [encodeBoundedFormula_rel, relCode_def, allCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
      | imp _ _ =>
        rw [encodeBoundedFormula_imp, impCode_def, allCode_def] at hψ
        exact absurd (Nat.pair_eq_pair.1 hψ).1 (by decide)
    · simp only [htag] at hfc
      obtain ⟨ψ, hψ⟩ := hfc
      have hfst := congrArg (fun k ↦ k.unpair.1) hψ
      cases ψ with
      | falsum => rw [encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair] at hfst; omega
      | equal _ _ => rw [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair] at hfst; omega
      | rel _ _ => rw [encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair] at hfst; omega
      | imp _ _ => rw [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at hfst; omega
      | all _ => rw [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at hfst; omega

private lemma isOpenTermCode_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e) {m : ℕ} :
    ∀ (t : L.Term (γ ⊕ Fin m)), allEvenTermCode pEven a (encodeTerm t) = true
  | .var (.inl x) => by
    rw [allEvenTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    simp [(hp (Encodable.encode x)).2 ⟨x, rfl⟩]
  | .var (.inr j) => by
    have hmod : (Encodable.encode (Sum.inr j : γ ⊕ Fin m)) % 2 ≠ 0 := by
      change (2 * j.val + 1) % 2 ≠ 0; omega
    rw [allEvenTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    exact ite_eq_right hmod
  | .func (l := l) f ts => by
    rw [allEvenTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.all_eq_true,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro i
    have hlt : encodeTerm (ts i) <
        funcCode l (ComputableLanguage.encodeFunc f)
          (Encodable.encode (List.ofFn fun j ↦ encodeTerm (ts j))) :=
      lt_funcCode_of_mem (n := l) (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [funcCode_def] at hlt
    simp [hlt, isOpenTermCode_complete hp (ts i)]

private lemma allEvenFormulaCode_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e) :
    ∀ {m : ℕ} (ψ : L.BoundedFormula γ m), allEvenFormulaCode pEven a (encodeBoundedFormula ψ) = true
  | _, .falsum => by
    rw [allEvenFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | _, .equal t₁ t₂ => by
    rw [allEvenFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    simp [isOpenTermCode_complete hp t₁, isOpenTermCode_complete hp t₂]
  | _, .rel R ts => by
    rw [allEvenFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    simp [isOpenTermCode_complete hp]
  | _, .imp ψ₁ ψ₂ => by
    rw [allEvenFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)
    simp only [impCode_def] at h₁ h₂
    simp [h₁, h₂, allEvenFormulaCode_complete hp ψ₁, allEvenFormulaCode_complete hp ψ₂]
  | _, .all ψ => by
    rw [allEvenFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    have hlt := lt_allCode (encodeBoundedFormula ψ); simp only [allCode_def] at hlt
    simp [hlt, allEvenFormulaCode_complete hp ψ]

private lemma isOpenFormulaCode_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e)
    (φ : L.BoundedFormula γ 0) :
    isOpenFormulaCode pEven L a (encodeBoundedFormula φ) := by
  refine ⟨allEvenFormulaCode_complete hp φ, ?_⟩
  refine ⟨BoundedFormula.relabelVars (fun _ ↦ Sum.inr 0) φ, ?_⟩
  exact (relabelVarsCode_encode (n := 1) (gv := fun _ ↦ 1) (fun _ ↦ rfl) φ).symm

/-- Exact syntactic characterization of `isOpenFormulaCode pEven L a c`: `c` is accepted iff it
is the Gödel code of an open `L`-formula `φ : L.BoundedFormula γ 0` over any `Encodable` type
`γ` whose encoded elements are precisely those accepted by `pEven a`. -/
theorem isOpenFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {α γ : Type*} [Encodable γ] {pEven : α → ℕ → Bool} {a : α}
    (hp : ∀ e, pEven a e = true ↔ ∃ x : γ, Encodable.encode x = e) (c : ℕ) :
    isOpenFormulaCode pEven L a c ↔
      ∃ φ : L.BoundedFormula γ 0, encodeBoundedFormula φ = c :=
  ⟨fun h ↦ isOpenFormulaCode_sound hp c 0 h.1 h.2,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ isOpenFormulaCode_complete hp φ⟩

end RelabelAndCodeHelpers

end FirstOrder.Language
