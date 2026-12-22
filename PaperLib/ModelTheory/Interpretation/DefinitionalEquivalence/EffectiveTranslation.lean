module

public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import PaperLib.Computability.Primrec.NormalForm

/-!
# Computable Translation of First-Order Sentences Along Syntactic Interpretations

This module constructs primitive recursive code translations for variable relabeling
(`relabelTermCode`, `relabelFormulaCode`), existential term-graph expansion (`interpTermCode`),
and polarity-indexed bounded-formula translation (`interpTable`), proving:

- `PaperLib.FirstOrder.Language.SyntacticInterpretation.computable_encode_translateSentence`:
  for any `I : L₂.SyntacticInterpretation L₁` between computable languages whose symbol-defining
  formulas are given by primitive recursive lookup tables `gf, gr : ℕ → ℕ → ℕ`, the sentence
  pullback `σ ↦ I.translateSentence σ` is computably realizable on Gödel codes.
- `PaperLib.FirstOrder.Language.SyntacticInterpretation`:
  `computable_encode_translateSentence_of_finite`: whenever `L₁` has finite function and relation
  signatures (`[Finite (Σ n, L₁.Functions n)]` and `[Finite (Σ n, L₁.Relations n)]`), such
  primitive recursive lookup tables always exist via finite association lists (`assocLookup`), so
  every syntactic interpretation out of `L₁` induces a computable translation of Gödel sentence
  codes.

## Main results

- `PaperLib.FirstOrder.Language.SyntacticInterpretation.computable_encode_translateSentence`:
  computable Gödel-code realization of `I.translateSentence` from primitive recursive symbol
  tables.
- `PaperLib.FirstOrder.Language.SyntacticInterpretation`:
  `computable_encode_translateSentence_of_finite`: unconditional computable Gödel-code
  sentence translation for finite signatures.

## References

- Alfred Tarski, Andrzej Mostowski, and Raphael M. Robinson (1953), *Undecidable Theories*,
  Studies in Logic and the Foundations of Mathematics, North-Holland, Amsterdam.
- K. L. de Bouvère (1965), *Logical Synonymity*, Indagationes Mathematicae 27, pp. 622--629,
  `doi:10.1016/s1385-7258(65)50063-9`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/cbo9780511551574`.
- Herbert B. Enderton (2001), *A Mathematical Introduction to Logic*, 2nd ed., Academic Press,
  `doi:10.1016/c2009-0-22107-6`.
* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.Language

section CodeTranslation

private lemma add_le_pair' (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h

private lemma lt_encode_list_of_mem' {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < Encodable.encode l := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    change x < (Nat.pair a (Encodable.encode t)).succ
    have h := add_le_pair' a (Encodable.encode t)
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have := ih hxt; omega

private lemma lt_funcCode_of_mem' {n f : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < funcCode n f (Encodable.encode l) := by
  have := lt_encode_list_of_mem' hx
  have := add_le_pair' f (Encodable.encode l)
  have := add_le_pair' n (Nat.pair f (Encodable.encode l))
  have := add_le_pair' 1 (Nat.pair n (Nat.pair f (Encodable.encode l)))
  rw [funcCode_def]; omega

private lemma list_map_range_getD' (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c
  · simp [hlt, List.getD_eq_getElem?_getD]
  · simp [hlt, List.getD_eq_getElem?_getD]

private lemma encode_sumInl {α β : Type*} [Encodable α] [Encodable β] (a : α) :
    Encodable.encode (Sum.inl a : α ⊕ β) = 2 * Encodable.encode a := rfl

private lemma encode_sumInr {α β : Type*} [Encodable α] [Encodable β] (b : β) :
    Encodable.encode (Sum.inr b : α ⊕ β) = 2 * Encodable.encode b + 1 := rfl

private lemma encode_fin {n : ℕ} (i : Fin n) : Encodable.encode i = i.val := rfl

private def relabelTermCode (fv : ℕ → ℕ → ℕ) (np : ℕ × ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 =>
    if body % 2 = 0 then varCode (fv np.2 (body / 2))
    else varCode (2 * (np.1 + body / 2) + 1)
  | 1 =>
    let ar := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode ar f
      (Encodable.encode (l.map fun x ↦ if _ : x < c then relabelTermCode fv np x else 0))
  | _ => c
termination_by c

private lemma primrec₂_relabelTermCode {fv : ℕ → ℕ → ℕ} (hfv : Primrec₂ fv) :
    Primrec₂ (relabelTermCode fv) := by
  have hlen : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hfst : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1 := Primrec.fst
  have hn : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1 := Primrec.fst.comp hfst
  have hp : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2 := Primrec.snd.comp hfst
  have hmod := Primrec.nat_mod.comp hbody (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarBranch := Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0))
    (primrec_varCode.comp (hfv.comp hp hdiv))
    (primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp hn hdiv))))
  have har := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun p : (ℕ × ℕ) × List ℕ ↦
      (Denumerable.ofNat (List ℕ) p.2.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ p.2.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfuncBranch := primrec_funcCode.comp ((har.pair hf).pair (Primrec.encode.comp hmap))
  have hstep : Primrec₂ fun (np : ℕ × ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then
        if hist.length.unpair.2 % 2 = 0 then
          varCode (fv np.2 (hist.length.unpair.2 / 2))
        else varCode (2 * (np.1 + hist.length.unpair.2 / 2) + 1)
      else if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))).to₂
  refine Primrec.nat_strong_rec (relabelTermCode fv) hstep fun np c ↦ ?_
  conv_rhs => rw [relabelTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases _h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; apply List.map_congr_left; intro x _
    exact list_map_range_getD' (relabelTermCode fv np) c x
  · simp

private lemma relabelTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {β γ : Type*} [Encodable β] [Encodable γ] {n d p : ℕ} {fv : ℕ → ℕ → ℕ}
    (g : β → γ ⊕ Fin n) (hg : ∀ b : β, fv p (Encodable.encode b) = Encodable.encode (g b))
    (t : L.Term (β ⊕ Fin d)) :
    relabelTermCode fv (n, p) (encodeTerm t) =
      encodeTerm (t.relabel (BoundedFormula.relabelAux g d)) := by
  induction t with
  | var x =>
    rw [relabelTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    rcases x with b | j
    · simp only [encode_sumInl, Nat.mul_mod_right, ↓reduceIte,
        show (2 * Encodable.encode b) / 2 = Encodable.encode b by omega, hg b,
        Term.relabel, encodeTerm_var]
      rcases hgb : g b with c | i <;> simp [BoundedFormula.relabelAux, hgb, varCode_def]
      rfl
    · simp only [encode_sumInr, Nat.mul_add_mod_self_left, Nat.mod_succ,
        one_ne_zero, ↓reduceIte,
        show (2 * Encodable.encode j + 1) / 2 = Encodable.encode j by omega,
        Term.relabel, encodeTerm_var]
      simp [BoundedFormula.relabelAux, varCode_def]; rfl
  | func f ts ih =>
    rw [relabelTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Term.relabel, encodeTerm_func,
      List.map_ofFn]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem' (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private def relabelFormulaCode (fv : ℕ → ℕ → ℕ) (np : ℕ × ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (relabelTermCode fv np body.unpair.1) (relabelTermCode fv np body.unpair.2)
  | 2 =>
    let ar := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode ar r (Encodable.encode (l.map (relabelTermCode fv np)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then relabelFormulaCode fv np body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then relabelFormulaCode fv np body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then relabelFormulaCode fv np body else 0)
  | _ => c
termination_by c

private lemma primrec₂_relabelFormulaCode {fv : ℕ → ℕ → ℕ} (hfv : Primrec₂ fv) :
    Primrec₂ (relabelFormulaCode fv) := by
  have hft : Primrec₂ (relabelTermCode fv) := primrec₂_relabelTermCode hfv
  have hlen : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have ha : Primrec fun p : (ℕ × ℕ) × List ℕ ↦ p.1 := Primrec.fst
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := primrec₂_equalCode.comp (hft.comp ha hb1) (hft.comp ha hb2)
  have hr := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hrelBranch := primrec_relCode.comp
    ((hb1.pair hr).pair (Primrec.encode.comp
      (Primrec.list_map hl (hft.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
  have hget1 := (Primrec.list_getD 0).comp Primrec.snd hb1
  have hget2 := (Primrec.list_getD 0).comp Primrec.snd hb2
  have himpBranch := primrec₂_impCode.comp hget1 hget2
  have hallBranch := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep : Primrec₂ fun (np : ℕ × ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 1 then
        equalCode (relabelTermCode fv np hist.length.unpair.2.unpair.1)
          (relabelTermCode fv np hist.length.unpair.2.unpair.2)
      else if hist.length.unpair.1 = 2 then
        relCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map (relabelTermCode fv np)))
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
  refine Primrec.nat_strong_rec (relabelFormulaCode fv) hstep fun np c ↦ ?_
  conv_rhs => rw [relabelFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases _h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [list_map_range_getD', list_map_range_getD']; rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [list_map_range_getD']; rfl
  · simp

private lemma relabelFormulaCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {β γ : Type*} [Encodable β] [Encodable γ] {n p : ℕ} {fv : ℕ → ℕ → ℕ}
    (g : β → γ ⊕ Fin n) (hg : ∀ b : β, fv p (Encodable.encode b) = Encodable.encode (g b)) :
    ∀ {d : ℕ} (φ : L.BoundedFormula β d),
      relabelFormulaCode fv (n, p) (encodeBoundedFormula φ) =
        encodeBoundedFormula (φ.relabel g)
  | _, .falsum => by rw [relabelFormulaCode]; rfl
  | _, .equal t₁ t₂ => by
    rw [relabelFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, relabelTermCode_encodeTerm g hg, relabelTermCode_encodeTerm g hg]; rfl
  | _, .rel R ts => by
    rw [relabelFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.relabel,
      BoundedFormula.mapTermRel, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ relabelTermCode_encodeTerm g hg (ts i))
  | _, .imp φ₁ φ₂ => by
    rw [relabelFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ : encodeBoundedFormula φ₁ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, relabelFormulaCode_encodeBoundedFormula g hg φ₁,
      relabelFormulaCode_encodeBoundedFormula g hg φ₂]
    rfl
  | _, .all φ => by
    rw [relabelFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, relabelFormulaCode_encodeBoundedFormula g hg φ]
    change allCode (encodeBoundedFormula (φ.relabel g)) =
      encodeBoundedFormula (((φ.relabel g).castLE _).all)
    rw [encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private lemma relabelFormulaCode_relabelVars {L : Language.{0, 0}} [ComputableLanguage L]
    {β γ : Type*} [Encodable β] [Encodable γ] {n p : ℕ} {fv : ℕ → ℕ → ℕ}
    (g : β → γ ⊕ Fin n) (hg : ∀ b : β, fv p (Encodable.encode b) = Encodable.encode (g b))
    (φ : L.BoundedFormula β 0) :
    relabelFormulaCode fv (n, p) (encodeBoundedFormula φ) =
      encodeBoundedFormula (relabelVars g φ) := by
  rw [relabelFormulaCode_encodeBoundedFormula g hg φ, relabelVars_def,
    encodeBoundedFormula_castLE]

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

private lemma encodeBoundedFormula_listInf {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {n : ℕ} (l : List (L.BoundedFormula α n)) :
    encodeBoundedFormula (BoundedFormula.listInf l) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rw [BoundedFormula.listInf_nil]; rfl
  | cons φ l ih => simp only [BoundedFormula.listInf_cons, encodeBoundedFormula_inf, List.map_cons,
      List.foldr_cons, ih]

private def fvEq (iv j : ℕ) : ℕ :=
  if j = 0 then 2 * (2 * (2 * iv + 1)) else 2

private def fvDom (i _j : ℕ) : ℕ := 2 * i + 1

private def fvSubTerm (i j : ℕ) : ℕ :=
  if j % 2 = 0 then 2 * j else 2 * i + 1

private def fvFun (_ j : ℕ) : ℕ :=
  if j % 2 = 0 then j + 1 else 2

private def fvTupleTerm (i j : ℕ) : ℕ :=
  if j % 2 = 0 then j else 2 * i + 1

private def fvInr (_ j : ℕ) : ℕ := 2 * j + 1

private def fvId (_ j : ℕ) : ℕ := j

private lemma primrec₂_fvEq : Primrec₂ fvEq :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))))
    (Primrec.const 2)).to₂

private lemma primrec₂_fvDom : Primrec₂ fvDom :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).to₂

private lemma primrec₂_fvSubTerm : Primrec₂ fvSubTerm :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))).to₂

private lemma primrec₂_fvFun : Primrec₂ fvFun :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    (Primrec.succ.comp Primrec.snd) (Primrec.const 2)).to₂

private lemma primrec₂_fvTupleTerm : Primrec₂ fvTupleTerm :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0))
    Primrec.snd (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))).to₂

private lemma primrec₂_fvInr : Primrec₂ fvInr :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂

private lemma primrec₂_fvId : Primrec₂ fvId := Primrec.snd

private def domAndTermListInfCode (domCode₀ : ℕ) (useSubTerm : Bool) (termCodes : List ℕ) : ℕ :=
  let r := termCodes.length
  ((List.range r).map fun i ↦
    andCode (relabelFormulaCode fvDom (r, i) domCode₀)
      (if useSubTerm then relabelFormulaCode fvSubTerm (r, i) (termCodes.getD i 0)
       else relabelFormulaCode fvTupleTerm (r, i) (termCodes.getD i 0))).foldr
    andCode topCode

private lemma primrec_domAndTermListInfCode (domCode₀ : ℕ) (useSubTerm : Bool) :
    Primrec (domAndTermListInfCode domCode₀ useSubTerm) := by
  have hr : Primrec (fun l : List ℕ ↦ l.length) := Primrec.list_length
  have hdom := (primrec₂_relabelFormulaCode primrec₂_fvDom).comp
    ((hr.comp Primrec.fst).pair Primrec.snd) (Primrec.const domCode₀)
  have hget : Primrec fun p : List ℕ × ℕ ↦ p.1.getD p.2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst Primrec.snd
  have hsub := (primrec₂_relabelFormulaCode primrec₂_fvSubTerm).comp
    ((hr.comp Primrec.fst).pair Primrec.snd) hget
  have htup := (primrec₂_relabelFormulaCode primrec₂_fvTupleTerm).comp
    ((hr.comp Primrec.fst).pair Primrec.snd) hget
  have hitem : Primrec₂ fun (l : List ℕ) (i : ℕ) ↦
      andCode (relabelFormulaCode fvDom (l.length, i) domCode₀)
        (if useSubTerm then relabelFormulaCode fvSubTerm (l.length, i) (l.getD i 0)
         else relabelFormulaCode fvTupleTerm (l.length, i) (l.getD i 0)) := by
    cases useSubTerm
    · exact (primrec₂_andCode.comp hdom htup).to₂
    · exact (primrec₂_andCode.comp hdom hsub).to₂
  have hlist := Primrec.list_map (Primrec.list_range.comp hr) hitem
  exact Primrec.list_foldr hlist (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private def interpTermCode (gf : ℕ → ℕ → ℕ) (eqCode₀ domCode₀ : ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => relabelFormulaCode fvEq (0, body / 2) eqCode₀
  | 1 =>
    let m := body.unpair.1
    let ef := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let termCodes := l.map fun x ↦ if _ : x < c then interpTermCode gf eqCode₀ domCode₀ x else 0
    let bodyCode := andCode (domAndTermListInfCode domCode₀ true termCodes)
      (relabelFormulaCode fvFun (m, 0) (gf m ef))
    exCode^[m] bodyCode
  | _ => 0
termination_by c

private lemma primrec_interpTermCode {gf : ℕ → ℕ → ℕ} (hgf : Primrec₂ gf)
    (eqCode₀ domCode₀ : ℕ) : Primrec (interpTermCode gf eqCode₀ domCode₀) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarBranch := (primrec₂_relabelFormulaCode primrec₂_fvEq).comp
    ((Primrec.const 0).pair hdiv) (Primrec.const eqCode₀)
  have hm := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hef := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap : Primrec fun hist : List ℕ ↦
      (Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ hist.getD x 0 :=
    Primrec.list_map hl ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
  have hinf := (primrec_domAndTermListInfCode domCode₀ true).comp hmap
  have hfun := (primrec₂_relabelFormulaCode primrec₂_fvFun).comp
    (hm.pair (Primrec.const 0)) (hgf.comp hm hef)
  have hfuncBranch := Primrec.nat_iterate hm (primrec₂_andCode.comp hinf hfun)
    (primrec_exCode.comp Primrec.snd).to₂
  have hstep : Primrec fun hist : List ℕ ↦
      some (if hist.length.unpair.1 = 0 then
        relabelFormulaCode fvEq (0, hist.length.unpair.2 / 2) eqCode₀
      else if hist.length.unpair.1 = 1 then
        let m := hist.length.unpair.2.unpair.1
        let ef := hist.length.unpair.2.unpair.2.unpair.1
        let l := Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2
        exCode^[m] (andCode (domAndTermListInfCode domCode₀ true (l.map fun x ↦ hist.getD x 0))
          (relabelFormulaCode fvFun (m, 0) (gf m ef)))
      else 0) :=
    Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch (Primrec.const 0)))
  have hc := Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦
      interpTermCode gf eqCode₀ domCode₀ c) (hstep.comp Primrec.snd).to₂ fun _ c ↦ by
    conv_rhs => rw [interpTermCode]
    simp only [List.length_map, List.length_range, Option.some.injEq]
    rcases _h : c.unpair.1 with _ | _ | _
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 3; apply List.map_congr_left; intro x _
      exact list_map_range_getD' (interpTermCode gf eqCode₀ domCode₀) c x
    · simp
  exact hc.comp (Primrec.const PUnit.unit) Primrec.id

private lemma domAndTermListInfCode_ofFn {L : Language.{0, 0}} [ComputableLanguage L]
    {k r : ℕ} {δ : Type*} [Encodable δ]
    (domFormula : L.BoundedFormula (Fin 1) 0)
    (hfs : Fin r → L.BoundedFormula ((Empty ⊕ Fin k) ⊕ Fin 1) 0)
    (useSubTerm : Bool) (fvItem : ℕ → ℕ → ℕ)
    (gItem : Fin r → ((Empty ⊕ Fin k) ⊕ Fin 1) → δ ⊕ Fin r)
    (hfvEq : ∀ i : Fin r,
      (if useSubTerm then
        relabelFormulaCode fvSubTerm (r, i.val) (encodeBoundedFormula (hfs i))
      else relabelFormulaCode fvTupleTerm (r, i.val) (encodeBoundedFormula (hfs i))) =
      relabelFormulaCode fvItem (r, i.val) (encodeBoundedFormula (hfs i)))
    (hdom : ∀ i : Fin r,
      relabelFormulaCode fvDom (r, i.val) (encodeBoundedFormula domFormula) =
        encodeBoundedFormula (relabelVars (fun _ : Fin 1 ↦ (Sum.inr i : δ ⊕ Fin r)) domFormula))
    (hitem : ∀ i : Fin r,
      relabelFormulaCode fvItem (r, i.val) (encodeBoundedFormula (hfs i)) =
        encodeBoundedFormula (relabelVars (gItem i) (hfs i))) :
    domAndTermListInfCode (encodeBoundedFormula domFormula) useSubTerm
        (List.ofFn fun i : Fin r ↦ encodeBoundedFormula (hfs i)) =
      encodeBoundedFormula (BoundedFormula.listInf (List.ofFn fun i : Fin r ↦
        relabelVars (fun _ : Fin 1 ↦ (Sum.inr i : δ ⊕ Fin r)) domFormula ⊓
          relabelVars (gItem i) (hfs i))) := by
  rw [encodeBoundedFormula_listInf, domAndTermListInfCode, List.length_ofFn, List.map_ofFn]
  dsimp only
  congr 1
  refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  have hlt : idx < r := by simpa [List.length_map, List.length_range] using h₁
  have hget : (List.ofFn fun i : Fin r ↦ encodeBoundedFormula (hfs i)).getD idx 0 =
      encodeBoundedFormula (hfs ⟨idx, hlt⟩) := by
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [hget, hfvEq ⟨idx, hlt⟩, hdom ⟨idx, hlt⟩, hitem ⟨idx, hlt⟩]; rfl

private lemma interpTermCode_encodeTerm {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] (I : L₂.SyntacticInterpretation L₁)
    {gf : ℕ → ℕ → ℕ}
    (hgf : ∀ {m : ℕ} (f : L₁.Functions m),
      gf m (ComputableLanguage.encodeFunc f) = encodeBoundedFormula (I.funFormula f))
    {k : ℕ} (t : L₁.Term (Empty ⊕ Fin k)) :
    interpTermCode gf (encodeBoundedFormula I.eqFormula)
        (encodeBoundedFormula I.domFormula) (encodeTerm t) =
      encodeBoundedFormula (I.termFormulaEx t) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [interpTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    simp only [encode_sumInr, SyntacticInterpretation.termFormulaEx_var]
    have hdiv : (2 * Encodable.encode i + 1) / 2 = i.val := by
      change (2 * i.val + 1) / 2 = i.val; omega
    rw [hdiv]
    refine relabelFormulaCode_relabelVars (fv := fvEq) (γ := (Empty ⊕ Fin k) ⊕ Fin 1) (n := 0)
      (Fin.cases (Sum.inl (Sum.inl (Sum.inr i))) (fun _ ↦ Sum.inl (Sum.inr 0)))
      (fun b ↦ ?_) I.eqFormula
    fin_cases b
    · change fvEq i.val 0 = 2 * (2 * (2 * i.val + 1)); rfl
    · change fvEq i.val 1 = 2 * (2 * 0 + 1); rfl
  | @func m f ts ih =>
    rw [interpTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode,
      SyntacticInterpretation.termFormulaEx_func, encodeBoundedFormula_exs',
      encodeBoundedFormula_inf]
    have hmap : ((List.ofFn fun i : Fin m ↦ encodeTerm (ts i)).map
        fun x ↦ if _ : x < Nat.pair 1 (Nat.pair m (Nat.pair (ComputableLanguage.encodeFunc f)
            (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)))))
          then interpTermCode gf (encodeBoundedFormula I.eqFormula)
            (encodeBoundedFormula I.domFormula) x
          else 0) =
        List.ofFn fun i : Fin m ↦ encodeBoundedFormula (I.termFormulaEx (ts i)) := by
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hlt : encodeTerm (ts i) < funcCode m (ComputableLanguage.encodeFunc f)
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) :=
        lt_funcCode_of_mem' (List.mem_ofFn.2 ⟨i, rfl⟩)
      rw [funcCode_def] at hlt
      simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]
    rw [hmap]
    congr 1; congr 1
    · refine domAndTermListInfCode_ofFn (k := k) (δ := (Empty ⊕ Fin k) ⊕ Fin 1) I.domFormula
        (fun i ↦ I.termFormulaEx (ts i)) true fvSubTerm
        (fun i ↦ Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i))
        (fun _ ↦ rfl)
        (fun i ↦ relabelFormulaCode_relabelVars
          (fun _ : Fin 1 ↦ (Sum.inr i : ((Empty ⊕ Fin k) ⊕ Fin 1) ⊕ Fin m))
          (fun _ ↦ by rw [encode_sumInr, encode_fin i]; simp [fvDom]) I.domFormula)
        (fun i ↦ ?_)
      refine relabelFormulaCode_relabelVars
        (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr i)) (fun b ↦ ?_)
        (I.termFormulaEx (ts i))
      rcases b with x | _
      · simp [fvSubTerm]
      · simp only [Sum.elim_inr]
        rw [encode_sumInr (b := i), encode_fin i]; simp [fvSubTerm]
    · rw [hgf f]
      refine relabelFormulaCode_relabelVars
        (Sum.elim (fun i : Fin m ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
        (fun b ↦ ?_) (I.funFormula f)
      rcases b with i | j
      · simp [fvFun]
      · simp only [encode_sumInr, fvFun, Nat.mul_add_mod_self_left, Nat.mod_succ,
          one_ne_zero, ↓reduceIte]
        rw [Fin.eq_zero j]; rfl

private def interpEqualCode (gf : ℕ → ℕ → ℕ) (eqCode₀ domCode₀ k bNat c₁ c₂ : ℕ) : ℕ :=
  let t₁ := interpTermCode gf eqCode₀ domCode₀ c₁
  let t₂ := interpTermCode gf eqCode₀ domCode₀ c₂
  let prem := domAndTermListInfCode domCode₀ false [t₁, t₂]
  let eqRel := relabelFormulaCode fvInr (2, 0) eqCode₀
  let inner :=
    if bNat = 0 then exCode^[2] (andCode prem eqRel) else allCode^[2] (impCode prem eqRel)
  relabelFormulaCode fvId (k, 0) inner

private def interpRelCode (gf gr : ℕ → ℕ → ℕ)
    (eqCode₀ domCode₀ k bNat ar er argsCode : ℕ) : ℕ :=
  let l := Denumerable.ofNat (List ℕ) argsCode
  let termCodes := l.map (interpTermCode gf eqCode₀ domCode₀)
  let prem := domAndTermListInfCode domCode₀ false termCodes
  let relR := relabelFormulaCode fvInr (ar, 0) (gr ar er)
  let inner := if bNat = 0 then exCode^[ar] (andCode prem relR)
    else allCode^[ar] (impCode prem relR)
  relabelFormulaCode fvId (k, 0) inner

private lemma primrec_interpEqualCode {gf : ℕ → ℕ → ℕ} (hgf : Primrec₂ gf)
    (eqCode₀ domCode₀ : ℕ) :
    Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
      interpEqualCode gf eqCode₀ domCode₀ p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have h1 : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1 := Primrec.fst
  have h11 : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp h1
  have hk : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1 := Primrec.fst.comp h11
  have hb : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.2 := Primrec.snd.comp h11
  have hc₁ : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp h1
  have hc₂ : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hit := primrec_interpTermCode hgf eqCode₀ domCode₀
  have hlist : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
      [interpTermCode gf eqCode₀ domCode₀ p.1.2, interpTermCode gf eqCode₀ domCode₀ p.2] :=
    Primrec.list_cons.comp (hit.comp hc₁)
      (Primrec.list_cons.comp (hit.comp hc₂) (Primrec.const []))
  have hprem := (primrec_domAndTermListInfCode domCode₀ false).comp hlist
  let eqRel : ℕ := relabelFormulaCode fvInr (2, 0) eqCode₀
  have hex := primrec_exCode.comp (primrec_exCode.comp (primrec₂_andCode.comp hprem
    (Primrec.const eqRel)))
  have hall := primrec_allCode.comp (primrec_allCode.comp (primrec₂_impCode.comp hprem
    (Primrec.const eqRel)))
  have hinner := Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) hex hall
  exact ((primrec₂_relabelFormulaCode primrec₂_fvId).comp (hk.pair (Primrec.const 0))
    hinner).of_eq fun _ ↦ by
    dsimp [interpEqualCode, eqRel]

private lemma primrec_interpRelCode {gf gr : ℕ → ℕ → ℕ} (hgf : Primrec₂ gf) (hgr : Primrec₂ gr)
    (eqCode₀ domCode₀ : ℕ) :
    Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      interpRelCode gf gr eqCode₀ domCode₀ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  have h1 : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1 := Primrec.fst
  have h11 : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1 := Primrec.fst.comp h1
  have h12 : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2 := Primrec.snd.comp h1
  have hk : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.1 := Primrec.fst.comp h11
  have hb : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.2 := Primrec.snd.comp h11
  have har : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.1 := Primrec.fst.comp h12
  have her : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.2 := Primrec.snd.comp h12
  have hargs : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.2 := Primrec.snd
  have hl := (Primrec.ofNat (List ℕ)).comp hargs
  have hit := primrec_interpTermCode hgf eqCode₀ domCode₀
  have hterms := Primrec.list_map hl (hit.comp Primrec.snd).to₂
  have hprem := (primrec_domAndTermListInfCode domCode₀ false).comp hterms
  have hrelR := (primrec₂_relabelFormulaCode primrec₂_fvInr).comp
    (har.pair (Primrec.const 0)) (hgr.comp har her)
  have hex := Primrec.nat_iterate har (primrec₂_andCode.comp hprem hrelR)
    (primrec_exCode.comp Primrec.snd).to₂
  have hall := Primrec.nat_iterate har (primrec₂_impCode.comp hprem hrelR)
    (primrec_allCode.comp Primrec.snd).to₂
  have hinner := Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) hex hall
  exact (primrec₂_relabelFormulaCode primrec₂_fvId).comp (hk.pair (Primrec.const 0)) hinner

private def interpTable (gf gr : ℕ → ℕ → ℕ) (eqCode₀ domCode₀ M c : ℕ) : List ℕ :=
  (List.range (2 * M)).map fun kb ↦
    let k := kb / 2
    let bNat := kb % 2
    let body := c.unpair.2
    match c.unpair.1 with
    | 0 => falsumCode
    | 1 => interpEqualCode gf eqCode₀ domCode₀ k bNat body.unpair.1 body.unpair.2
    | 2 => interpRelCode gf gr eqCode₀ domCode₀ k bNat body.unpair.1 body.unpair.2.unpair.1
        body.unpair.2.unpair.2
    | 3 =>
      let c₁ := body.unpair.1
      let c₂ := body.unpair.2
      let row₁ := if _ : c₁ < c then interpTable gf gr eqCode₀ domCode₀ M c₁ else []
      let row₂ := if _ : c₂ < c then interpTable gf gr eqCode₀ domCode₀ M c₂ else []
      impCode (row₁.getD (2 * k + (1 - bNat)) 0) (row₂.getD (2 * k + bNat) 0)
    | 4 =>
      let row := if _ : body < c then interpTable gf gr eqCode₀ domCode₀ M body else []
      allCode (impCode (relabelFormulaCode fvDom (k + 1, k) domCode₀)
        (row.getD (2 * (k + 1) + bNat) 0))
    | _ => 0
termination_by c

private lemma primrec₂_interpTable {gf gr : ℕ → ℕ → ℕ} (hgf : Primrec₂ gf) (hgr : Primrec₂ gr)
    (eqCode₀ domCode₀ : ℕ) : Primrec₂ (interpTable gf gr eqCode₀ domCode₀) := by
  have hfst : Primrec fun p : (ℕ × List (List ℕ)) × ℕ ↦ p.1 := Primrec.fst
  have hsnd : Primrec fun p : (ℕ × List (List ℕ)) × ℕ ↦ p.2 := Primrec.snd
  have hhist : Primrec fun p : (ℕ × List (List ℕ)) × ℕ ↦ p.1.2 := Primrec.snd.comp hfst
  have hc : Primrec fun p : (ℕ × List (List ℕ)) × ℕ ↦ p.1.2.length :=
    Primrec.list_length.comp hhist
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hk := Primrec.nat_div.comp hsnd (Primrec.const 2)
  have hb := Primrec.nat_mod.comp hsnd (Primrec.const 2)
  have hkb := hk.pair hb
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := (primrec_interpEqualCode hgf eqCode₀ domCode₀).comp
    ((hkb.pair hb1).pair hb2)
  have har := hb1
  have her := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hargs := Primrec.snd.comp (Primrec.unpair.comp hb2)
  have hrelBranch := (primrec_interpRelCode hgf hgr eqCode₀ domCode₀).comp
    ((hkb.pair (har.pair her)).pair hargs)
  have hrow₁ := (Primrec.list_getD ([] : List ℕ)).comp hhist hb1
  have hrow₂ := (Primrec.list_getD ([] : List ℕ)).comp hhist hb2
  have hidxFlip := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)
    (Primrec.nat_sub.comp (Primrec.const 1) hb)
  have hidxSame := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) hb
  have himpBranch := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp hrow₁ hidxFlip) ((Primrec.list_getD 0).comp hrow₂ hidxSame)
  have hrowB := (Primrec.list_getD ([] : List ℕ)).comp hhist hbody
  have hdomK := (primrec₂_relabelFormulaCode primrec₂_fvDom).comp
    ((Primrec.succ.comp hk).pair hk) (Primrec.const domCode₀)
  have hidxSucc := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hk)) hb
  have hallBranch := primrec_allCode.comp (primrec₂_impCode.comp hdomK
    ((Primrec.list_getD 0).comp hrowB hidxSucc))
  have hcell : Primrec₂ fun (q : ℕ × List (List ℕ)) (kb : ℕ) ↦
      if q.2.length.unpair.1 = 0 then falsumCode
      else if q.2.length.unpair.1 = 1 then
        interpEqualCode gf eqCode₀ domCode₀ (kb / 2) (kb % 2)
          q.2.length.unpair.2.unpair.1 q.2.length.unpair.2.unpair.2
      else if q.2.length.unpair.1 = 2 then
        interpRelCode gf gr eqCode₀ domCode₀ (kb / 2) (kb % 2)
          q.2.length.unpair.2.unpair.1 q.2.length.unpair.2.unpair.2.unpair.1
          q.2.length.unpair.2.unpair.2.unpair.2
      else if q.2.length.unpair.1 = 3 then
        impCode ((q.2.getD q.2.length.unpair.2.unpair.1 []).getD
            (2 * (kb / 2) + (1 - kb % 2)) 0)
          ((q.2.getD q.2.length.unpair.2.unpair.2 []).getD (2 * (kb / 2) + kb % 2) 0)
      else if q.2.length.unpair.1 = 4 then
        allCode (impCode (relabelFormulaCode fvDom (kb / 2 + 1, kb / 2) domCode₀)
          ((q.2.getD q.2.length.unpair.2 []).getD (2 * (kb / 2 + 1) + kb % 2) 0))
      else 0 :=
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const falsumCode)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch
        (Primrec.const 0)))))).to₂
  have hstep : Primrec₂ fun (M : ℕ) (hist : List (List ℕ)) ↦
      some ((List.range (2 * M)).map fun kb ↦
        if hist.length.unpair.1 = 0 then falsumCode
        else if hist.length.unpair.1 = 1 then
          interpEqualCode gf eqCode₀ domCode₀ (kb / 2) (kb % 2)
            hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2
        else if hist.length.unpair.1 = 2 then
          interpRelCode gf gr eqCode₀ domCode₀ (kb / 2) (kb % 2)
            hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
            hist.length.unpair.2.unpair.2.unpair.2
        else if hist.length.unpair.1 = 3 then
          impCode ((hist.getD hist.length.unpair.2.unpair.1 []).getD
              (2 * (kb / 2) + (1 - kb % 2)) 0)
            ((hist.getD hist.length.unpair.2.unpair.2 []).getD (2 * (kb / 2) + kb % 2) 0)
        else if hist.length.unpair.1 = 4 then
          allCode (impCode (relabelFormulaCode fvDom (kb / 2 + 1, kb / 2) domCode₀)
            ((hist.getD hist.length.unpair.2 []).getD (2 * (kb / 2 + 1) + kb % 2) 0))
        else 0) :=
    (Primrec.option_some.comp (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
      hcell)).to₂
  refine Primrec.nat_strong_rec (interpTable gf gr eqCode₀ domCode₀) hstep fun M c ↦ ?_
  conv_rhs => rw [interpTable]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  apply List.map_congr_left; intro kb _
  rcases _h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hget : ∀ x : ℕ, ((List.range c).map (interpTable gf gr eqCode₀ domCode₀ M)).getD x [] =
        if x < c then interpTable gf gr eqCode₀ domCode₀ M x else [] := by
      intro x; by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]
    rw [hget, hget]; simp only [dite_eq_ite]
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hget : ((List.range c).map (interpTable gf gr eqCode₀ domCode₀ M)).getD c.unpair.2 [] =
        if c.unpair.2 < c then interpTable gf gr eqCode₀ domCode₀ M c.unpair.2 else [] := by
      by_cases hlt : c.unpair.2 < c <;> simp [hlt, List.getD_eq_getElem?_getD]
    rw [hget]; simp only [dite_eq_ite]
  · simp

private lemma interpTable_getD_cell (gf gr : ℕ → ℕ → ℕ) (eqCode₀ domCode₀ M c k : ℕ)
    (b : Bool) (hk : k < M) :
    (interpTable gf gr eqCode₀ domCode₀ M c).getD (2 * k + b.toNat) 0 =
      let body := c.unpair.2
      match c.unpair.1 with
      | 0 => falsumCode
      | 1 => interpEqualCode gf eqCode₀ domCode₀ k b.toNat body.unpair.1 body.unpair.2
      | 2 => interpRelCode gf gr eqCode₀ domCode₀ k b.toNat body.unpair.1 body.unpair.2.unpair.1
          body.unpair.2.unpair.2
      | 3 =>
        let c₁ := body.unpair.1
        let c₂ := body.unpair.2
        let row₁ := if _ : c₁ < c then interpTable gf gr eqCode₀ domCode₀ M c₁ else []
        let row₂ := if _ : c₂ < c then interpTable gf gr eqCode₀ domCode₀ M c₂ else []
        impCode (row₁.getD (2 * k + (!b).toNat) 0) (row₂.getD (2 * k + b.toNat) 0)
      | 4 =>
        let row := if _ : body < c then interpTable gf gr eqCode₀ domCode₀ M body else []
        allCode (impCode (relabelFormulaCode fvDom (k + 1, k) domCode₀)
          (row.getD (2 * (k + 1) + b.toNat) 0))
      | _ => 0 := by
  have hlt : 2 * k + b.toNat < 2 * M := by cases b <;> simp <;> omega
  conv_lhs => rw [interpTable]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  have hd : (2 * k + b.toNat) / 2 = k := by cases b <;> simp; omega
  have hm : (2 * k + b.toNat) % 2 = b.toNat := by cases b <;> simp
  have hf : 1 - b.toNat = (!b).toNat := by cases b <;> rfl
  simp only [Option.map_some, Option.getD_some, hd, hm, hf]

private lemma domAndTermListInfCode_tuple {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] (I : L₂.SyntacticInterpretation L₁)
    {gf : ℕ → ℕ → ℕ}
    (hgf : ∀ {m : ℕ} (f : L₁.Functions m),
      gf m (ComputableLanguage.encodeFunc f) = encodeBoundedFormula (I.funFormula f))
    {k r : ℕ} (ts : Fin r → L₁.Term (Empty ⊕ Fin k)) :
    domAndTermListInfCode (encodeBoundedFormula I.domFormula) false
        (List.ofFn fun i : Fin r ↦ interpTermCode gf (encodeBoundedFormula I.eqFormula)
          (encodeBoundedFormula I.domFormula) (encodeTerm (ts i))) =
      encodeBoundedFormula (BoundedFormula.listInf (List.ofFn fun i : Fin r ↦
        relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
          relabelVars (Sum.elim Sum.inl (fun _ ↦ Sum.inr i)) (I.termFormulaEx (ts i)))) := by
  have hfn : (List.ofFn fun i : Fin r ↦ interpTermCode gf (encodeBoundedFormula I.eqFormula)
        (encodeBoundedFormula I.domFormula) (encodeTerm (ts i))) =
      List.ofFn fun i : Fin r ↦ encodeBoundedFormula (I.termFormulaEx (ts i)) :=
    congrArg List.ofFn (funext fun i ↦ interpTermCode_encodeTerm I hgf (ts i))
  rw [hfn]
  exact domAndTermListInfCode_ofFn (k := k) (δ := Empty ⊕ Fin k) I.domFormula
    (fun i ↦ I.termFormulaEx (ts i)) false fvTupleTerm
    (fun i ↦ Sum.elim Sum.inl (fun _ ↦ Sum.inr i))
    (fun _ ↦ rfl)
    (fun i ↦ relabelFormulaCode_relabelVars
      (fun _ : Fin 1 ↦ (Sum.inr i : (Empty ⊕ Fin k) ⊕ Fin r))
      (fun _ ↦ by rw [encode_sumInr, encode_fin i]; simp [fvDom]) I.domFormula)
    (fun i ↦ relabelFormulaCode_relabelVars
      (Sum.elim Sum.inl (fun _ ↦ Sum.inr i))
      (fun u ↦ by
        rcases u with x | _
        · simp [fvTupleTerm]
        · simp only [Sum.elim_inr]
          rw [encode_sumInr (b := i), encode_fin i]; simp [fvTupleTerm]) _)

private lemma interpTable_spec {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (I : L₂.SyntacticInterpretation L₁) {gf gr : ℕ → ℕ → ℕ}
    (hgf : ∀ {m : ℕ} (f : L₁.Functions m),
      gf m (ComputableLanguage.encodeFunc f) = encodeBoundedFormula (I.funFormula f))
    (hgr : ∀ {r : ℕ} (R : L₁.Relations r),
      gr r (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (M : ℕ) :
    ∀ {k : ℕ} (φ : L₁.BoundedFormula Empty k) (b : Bool),
      k + encodeBoundedFormula φ < M →
      (interpTable gf gr (encodeBoundedFormula I.eqFormula)
        (encodeBoundedFormula I.domFormula) M (encodeBoundedFormula φ)).getD
          (2 * k + b.toNat) 0 =
        encodeBoundedFormula (I.translateFormula b φ)
  | k, .falsum, b, hk => by
    rw [interpTable_getD_cell _ _ _ _ _ _ _ _ (by omega), encodeBoundedFormula_falsum,
      falsumCode_def, Nat.unpair_pair]
    cases b <;> rfl
  | k, .equal t₁ t₂, b, hk => by
    rw [interpTable_getD_cell _ _ _ _ _ _ _ _ (by omega), encodeBoundedFormula_equal,
      equalCode_def, Nat.unpair_pair]
    dsimp only
    rw [Nat.unpair_pair, interpEqualCode]
    have hlist : [interpTermCode gf (encodeBoundedFormula I.eqFormula)
          (encodeBoundedFormula I.domFormula) (encodeTerm t₁),
        interpTermCode gf (encodeBoundedFormula I.eqFormula)
          (encodeBoundedFormula I.domFormula) (encodeTerm t₂)] =
        List.ofFn fun i : Fin 2 ↦ interpTermCode gf (encodeBoundedFormula I.eqFormula)
          (encodeBoundedFormula I.domFormula) (encodeTerm (Fin.cases t₁ (fun _ ↦ t₂) i)) := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
    have hprem := domAndTermListInfCode_tuple I hgf (r := 2) (Fin.cases t₁ (fun _ ↦ t₂))
    rw [← hlist] at hprem
    have heqR : relabelFormulaCode fvInr (2, 0) (encodeBoundedFormula I.eqFormula) =
        encodeBoundedFormula (relabelVars (Sum.inr : Fin 2 → (Empty ⊕ Fin k) ⊕ Fin 2)
          I.eqFormula) :=
      relabelFormulaCode_relabelVars Sum.inr
        (fun i ↦ by rw [encode_sumInr, encode_fin i]; simp [fvInr]) I.eqFormula
    cases b
    · simp only [Bool.toNat_false, ↓reduceIte,
        SyntacticInterpretation.translateFormula_equal_false,
        SyntacticInterpretation.tupleFormulaEx_def]
      rw [hprem, heqR, ← encodeBoundedFormula_inf, ← encodeBoundedFormula_exs']
      exact relabelFormulaCode_relabelVars (fv := fvId) (n := k) (p := 0)
        (_root_.id : Empty ⊕ Fin k → Empty ⊕ Fin k)
        (fun u ↦ by rcases u with e | i <;> [exact e.elim; rfl]) _
    · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte,
        SyntacticInterpretation.translateFormula_equal_true,
        SyntacticInterpretation.tupleFormulaAll_def]
      rw [hprem, heqR, ← encodeBoundedFormula_imp, ← encodeBoundedFormula_alls']
      exact relabelFormulaCode_relabelVars (fv := fvId) (n := k) (p := 0)
        (_root_.id : Empty ⊕ Fin k → Empty ⊕ Fin k)
        (fun u ↦ by rcases u with e | i <;> [exact e.elim; rfl]) _
  | k, .rel (l := n) R ts, b, hk => by
    rw [interpTable_getD_cell _ _ _ _ _ _ _ _ (by omega), encodeBoundedFormula_rel,
      relCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair]
    rw [interpRelCode]
    simp only [Denumerable.ofNat_encode, List.map_ofFn]
    have hprem := domAndTermListInfCode_tuple I hgf ts
    have hrelR : relabelFormulaCode fvInr (n, 0) (gr n (ComputableLanguage.encodeRel R)) =
        encodeBoundedFormula (relabelVars
          (Sum.inr : Fin n → (Empty ⊕ Fin k) ⊕ Fin n) (I.relFormula R)) := by
      rw [hgr R]
      exact relabelFormulaCode_relabelVars Sum.inr
        (fun i ↦ by rw [encode_sumInr, encode_fin i]; simp [fvInr]) (I.relFormula R)
    cases b
    · simp only [Function.comp_def, Bool.toNat_false, ↓reduceIte,
        SyntacticInterpretation.translateFormula_rel_false,
        SyntacticInterpretation.tupleFormulaEx_def]
      rw [hprem, hrelR, ← encodeBoundedFormula_inf, ← encodeBoundedFormula_exs']
      exact relabelFormulaCode_relabelVars (fv := fvId) (n := k) (p := 0)
        (_root_.id : Empty ⊕ Fin k → Empty ⊕ Fin k)
        (fun u ↦ by rcases u with e | i <;> [exact e.elim; rfl]) _
    · simp only [Function.comp_def, Bool.toNat_true, one_ne_zero, ↓reduceIte,
        SyntacticInterpretation.translateFormula_rel_true,
        SyntacticInterpretation.tupleFormulaAll_def]
      rw [hprem, hrelR, ← encodeBoundedFormula_imp, ← encodeBoundedFormula_alls']
      exact relabelFormulaCode_relabelVars (fv := fvId) (n := k) (p := 0)
        (_root_.id : Empty ⊕ Fin k → Empty ⊕ Fin k)
        (fun u ↦ by rcases u with e | i <;> [exact e.elim; rfl]) _
  | k, .imp φ₁ φ₂, b, hk => by
    have hb₁ : encodeBoundedFormula φ₁ < encodeBoundedFormula (φ₁ ⟹ φ₂) := lt_impCode_left _ _
    have hb₂ : encodeBoundedFormula φ₂ < encodeBoundedFormula (φ₁ ⟹ φ₂) := lt_impCode_right _ _
    rw [interpTable_getD_cell _ _ _ _ _ _ _ _ (by omega), encodeBoundedFormula_imp,
      impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ : encodeBoundedFormula φ₁ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, SyntacticInterpretation.translateFormula_imp,
      encodeBoundedFormula_imp]
    rw [interpTable_spec I hgf hgr M φ₁ (!b) (by omega),
      interpTable_spec I hgf hgr M φ₂ b (by omega)]
  | k, .all φ, b, hk => by
    have hb₀ : encodeBoundedFormula φ < encodeBoundedFormula φ.all := lt_allCode _
    rw [interpTable_getD_cell _ _ _ _ _ _ _ _ (by omega), encodeBoundedFormula_all,
      allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, SyntacticInterpretation.translateFormula_all,
      encodeBoundedFormula_all, encodeBoundedFormula_imp]
    have hdom : relabelFormulaCode fvDom (k + 1, k) (encodeBoundedFormula I.domFormula) =
        encodeBoundedFormula (relabelVars
          (fun _ : Fin 1 ↦ (Sum.inr (Fin.last k) : Empty ⊕ Fin (k + 1))) I.domFormula) :=
      relabelFormulaCode_relabelVars (γ := Empty) (n := k + 1)
        (fun _ : Fin 1 ↦ Sum.inr (Fin.last k))
        (fun _ ↦ by
          rw [encode_sumInr]; change fvDom k _ = 2 * (Fin.last k).val + 1; simp [fvDom])
        I.domFormula
    rw [hdom, interpTable_spec I hgf hgr M φ b (by omega)]

/-- Given any syntactic interpretation `I : L₂.SyntacticInterpretation L₁` between computable
languages whose function and relation formula encodings are given by primitive recursive lookup
tables `gf, gr : ℕ → ℕ → ℕ`, the sentence pullback `σ ↦ I.translateSentence σ` is computably
realized on Gödel codes. -/
theorem SyntacticInterpretation.computable_encode_translateSentence
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    (I : L₂.SyntacticInterpretation L₁) (gf gr : ℕ → ℕ → ℕ)
    (hgf : Primrec₂ gf) (hgr : Primrec₂ gr)
    (hfunc : ∀ {m : ℕ} (f : L₁.Functions m),
      gf m (ComputableLanguage.encodeFunc f) = encodeBoundedFormula (I.funFormula f))
    (hrel : ∀ {r : ℕ} (R : L₁.Relations r),
      gr r (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R)) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ σ : L₁.Sentence, g (encodeSentence σ) = encodeSentence (I.translateSentence σ) := by
  let eqCode₀ := encodeBoundedFormula I.eqFormula
  let domCode₀ := encodeBoundedFormula I.domFormula
  refine ⟨fun c ↦ (interpTable gf gr eqCode₀ domCode₀ (c + 1) c).getD 0 0, ?_, fun σ ↦ ?_⟩
  · exact ((Primrec.list_getD 0).comp
      ((primrec₂_interpTable hgf hgr eqCode₀ domCode₀).comp Primrec.succ Primrec.id)
      (Primrec.const 0)).to_comp
  · have hspec := interpTable_spec I hfunc hrel (encodeSentence σ + 1) σ false (by
      rw [encodeSentence_def, encodeFormula_def]; omega)
    simpa [eqCode₀, domCode₀, encodeSentence_def, encodeFormula_def,
      SyntacticInterpretation.translateSentence_def] using hspec

private def assocLookup (l : List (ℕ × ℕ × ℕ)) (a b : ℕ) : ℕ :=
  l.foldr (fun x acc ↦ cond (decide (x.1 = a) && decide (x.2.1 = b)) x.2.2 acc) 0

private lemma primrec₂_assocLookup (l : List (ℕ × ℕ × ℕ)) : Primrec₂ (assocLookup l) := by
  have h1 : Primrec fun p : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.1 := Primrec.fst
  have h2 : Primrec fun p : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2 := Primrec.snd
  have hx : Primrec fun p : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) ↦ p.2.1 := Primrec.fst.comp h2
  have hb : Primrec fun p : (ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) ↦
      decide (p.2.1.1 = p.1.1) && decide (p.2.1.2.1 = p.1.2) :=
    Primrec.and.comp
      ((Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp hx) (Primrec.fst.comp h1))
      ((Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp (Primrec.snd.comp hx))
        (Primrec.snd.comp h1))
  have hstep : Primrec₂ fun (ab : ℕ × ℕ) (xacc : (ℕ × ℕ × ℕ) × ℕ) ↦
      cond (decide (xacc.1.1 = ab.1) && decide (xacc.1.2.1 = ab.2)) xacc.1.2.2 xacc.2 :=
    (Primrec.cond hb (Primrec.snd.comp (Primrec.snd.comp hx)) (Primrec.snd.comp h2)).to₂
  exact (Primrec.list_foldr (Primrec.const l) (Primrec.const 0) hstep).to₂

private lemma assocLookup_eq_of_mem {l : List (ℕ × ℕ × ℕ)} {a b v : ℕ}
    (hmem : (a, b, v) ∈ l) (huniq : ∀ x ∈ l, x.1 = a → x.2.1 = b → x.2.2 = v) :
    assocLookup l a b = v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [assocLookup, List.foldr_cons]
    by_cases hhit : x.1 = a ∧ x.2.1 = b
    · simp only [hhit, decide_true, Bool.and_self, Bool.cond_true]
      exact huniq x List.mem_cons_self hhit.1 hhit.2
    · have hcond : (decide (x.1 = a) && decide (x.2.1 = b)) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hhit h
      rw [hcond, Bool.cond_false]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · exact False.elim (hhit ⟨rfl, rfl⟩)
      · exact ih hxs fun y hy ha hb ↦ huniq y (List.mem_cons_of_mem x hy) ha hb

/-- Every syntactic interpretation `I : L₂.SyntacticInterpretation L₁` out of a finite-signature
computable language `L₁` induces a computable sentence-code translation. -/
theorem SyntacticInterpretation.computable_encode_translateSentence_of_finite
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    (I : L₂.SyntacticInterpretation L₁) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ σ : L₁.Sentence, g (encodeSentence σ) = encodeSentence (I.translateSentence σ) := by
  classical
  let _ := Fintype.ofFinite (Σ n, L₁.Functions n)
  let _ := Fintype.ofFinite (Σ n, L₁.Relations n)
  let lf : List (ℕ × ℕ × ℕ) :=
    (Finset.univ : Finset (Σ n, L₁.Functions n)).toList.map fun s ↦
      (s.1, ComputableLanguage.encodeFunc s.2, encodeBoundedFormula (I.funFormula s.2))
  let lr : List (ℕ × ℕ × ℕ) :=
    (Finset.univ : Finset (Σ n, L₁.Relations n)).toList.map fun s ↦
      (s.1, ComputableLanguage.encodeRel s.2, encodeBoundedFormula (I.relFormula s.2))
  refine SyntacticInterpretation.computable_encode_translateSentence I
    (assocLookup lf) (assocLookup lr)
    (primrec₂_assocLookup lf) (primrec₂_assocLookup lr) (fun {m} f ↦ ?_) (fun {r} R ↦ ?_)
  · refine assocLookup_eq_of_mem ?_ ?_
    · exact List.mem_map.2 ⟨⟨m, f⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · rintro x hx rfl heq
      rcases List.mem_map.1 hx with ⟨⟨m', f'⟩, _, rfl⟩
      dsimp only at heq
      obtain rfl : f' = f := ComputableLanguage.encodeFunc_injective heq
      rfl
  · refine assocLookup_eq_of_mem ?_ ?_
    · exact List.mem_map.2 ⟨⟨r, R⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · rintro x hx rfl heq
      rcases List.mem_map.1 hx with ⟨⟨r', R'⟩, _, rfl⟩
      dsimp only at heq
      obtain rfl : R' = R := ComputableLanguage.encodeRel_injective heq
      rfl

end CodeTranslation

end PaperLib.FirstOrder.Language
