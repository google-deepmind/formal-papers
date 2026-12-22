module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
import PaperLib.ModelTheory.SequentialTheory.TheoryR

/-!
# Interpretation Transfer of Decidability and Undecidability

This module proves that first-order sentence translation `SyntacticInterpretation.translateSentence`
along a syntactic interpretation `I : L.SyntacticInterpretation L'` is computable on Gödel codes
whenever the function-graph and relation-translation maps of `I` are computable on symbol codes
(and unconditionally whenever `L'` has finitely many function and relation symbols). Consequently,
interpretability (`SyntacticInterpretation.Interprets`) transfers decidability backward and
undecidability forward between complete theories of structures (and more generally between theories
related by faithful sentence translation).

Combining this transfer with Tarski–Rosser undecidability (`TheoryR`) yields the undecidability
of true arithmetic `(Language.arithmetic.completeTheory ℕ).IsUndecidable`, and interpreting order
in `(ℕ, 0, 1, +, *)` yields `(Language.semiring.completeTheory ℕ).IsUndecidable`, along with a
sharpness witness showing that undecidability fails to transfer when the target theory is decidable
and does not faithfully interpret an undecidable theory.

## Main declarations

- `FirstOrder.Language.SyntacticInterpretation.computable_encodeSentence_translateSentence`,
  `SyntacticInterpretation.computable_encodeSentence_translateSentence_of_finite`:
  computability of sentence translation `σ ↦ encodeSentence (I.translateSentence σ)`.
- `FirstOrder.Language.Theory.isDecidable_of_syntacticInterpretation`,
  `FirstOrder.Language.Theory.isUndecidable_of_syntacticInterpretation`,
  `FirstOrder.Language.Theory.isDecidable_completeTheory_of_interprets`,
  `FirstOrder.Language.Theory.isUndecidable_completeTheory_of_interprets`,
  `FirstOrder.Language.Theory.isDecidable_completeTheory_of_interprets_of_finite`,
  `FirstOrder.Language.Theory.isUndecidable_completeTheory_of_interprets_of_finite`:
  backward decidability transfer and forward undecidability transfer along syntactic
  interpretations.
- `FirstOrder.Language.Theory.isUndecidable_completeTheory_arithmetic_nat`,
  `FirstOrder.Language.Theory.isUndecidable_completeTheory_semiring_nat`,
  `FirstOrder.Language.Theory.not_interprets_arithmetic_nat_of_isDecidable`,
  `FirstOrder.Language.Theory.exists_nontrivial_not_interprets_of_decidable`:
  undecidability of `Language.arithmetic.completeTheory ℕ` and `Language.semiring.completeTheory ℕ`,
  universal non-interpretability of arithmetic in decidable structures, and a negative sharpness
  witness.

## References

* Mihai Prunescu, *On the first-order theory of the remainder*, arXiv:2506.03204 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe w₁ w₂

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Computable Fold, Map, and Finite-Lookup Helpers -/

section ComputableHelpers

private lemma computable_nat_strong_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α → ℕ → σ) {step : α × List σ → Option σ}
    (hstep : Computable step)
    (H : ∀ a c, step (a, (List.range c).map (f a)) = some (f a c)) :
    Computable fun p : α × ℕ ↦ f p.1 p.2 :=
  (Computable.nat_strong_rec f
    (hstep.of_eq (f := fun p : α × List σ ↦ step (p.1, p.2)) fun _ ↦ rfl).to₂ H).comp
    Computable.fst Computable.snd

private lemma getD_map_range {β : Type*} (g : ℕ → β) (c x : ℕ) (d : β) :
    ((List.range c).map g).getD x d = if x < c then g x else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hx : x < c
  · simp [hx]
  · simp [hx]

private lemma computable_ite_eq_const {α σ : Type*} [Primcodable α] [Primcodable σ]
    {lhs : α → ℕ} (rhs : ℕ) {f g : α → σ}
    (hlhs : Computable lhs) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if lhs a = rhs then f a else g a :=
  (Computable.cond (Primrec.eq.decide.to_comp.comp hlhs (Computable.const rhs)) hf hg).of_eq
    fun a ↦ by simp

private lemma computable_list_foldr {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    (f : α → List β) (g : α → γ) (op : α → β × γ → γ)
    (hf : Computable f) (hg : Computable g) (hop : Computable₂ op) :
    Computable fun a ↦ (f a).foldr (fun b acc ↦ op a (b, acc)) (g a) := by
  let step : α → ℕ × γ → γ := fun a p ↦
    Option.casesOn ((f a)[(f a).length - 1 - p.1]?) p.2 (fun b ↦ op a (b, p.2))
  have hidx : Computable fun q : α × ℕ × γ ↦ (f q.1).length - 1 - q.2.1 :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp (hf.comp Computable.fst))
        (Computable.const 1))
      (Computable.fst.comp Computable.snd)
  have hopt : Computable fun q : α × ℕ × γ ↦ (f q.1)[(f q.1).length - 1 - q.2.1]? :=
    Computable.list_getElem?.comp (hf.comp Computable.fst) hidx
  have hstep : Computable₂ step :=
    (Computable.option_casesOn hopt (Computable.snd.comp Computable.snd)
      (hop.comp (Computable.fst.comp Computable.fst)
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂).to₂
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ γ) (g a) (fun k acc ↦ step a (k, acc)) (f a).length :=
    Computable.nat_rec (Computable.list_length.comp hf) hg hstep
  refine hrec.of_eq fun a ↦ ?_
  have hdrop : ∀ k ≤ (f a).length,
      Nat.rec (motive := fun _ ↦ γ) (g a) (fun k acc ↦ step a (k, acc)) k =
        ((f a).drop ((f a).length - k)).foldr (fun b acc ↦ op a (b, acc)) (g a) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ (f a).length := Nat.le_of_succ_le hk
      dsimp only; rw [ih hk']
      have hlt : (f a).length - 1 - k < (f a).length := by omega
      dsimp only [step]
      rw [List.getElem?_eq_getElem hlt]
      have hsub : (f a).length - (k + 1) = (f a).length - 1 - k := by omega
      have hcons : (f a)[(f a).length - 1 - k] :: (f a).drop ((f a).length - 1 - k + 1) =
          (f a).drop ((f a).length - 1 - k) := List.cons_getElem_drop_succ
      rw [hsub, ← hcons, List.foldr_cons, show (f a).length - 1 - k + 1 = (f a).length - k by omega]
  simpa using hdrop (f a).length le_rfl

private lemma computable_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    (h : α → β → γ) (hh : Computable fun p : α × β ↦ h p.1 p.2) :
    Computable fun q : α × List β ↦ q.2.map (h q.1) := by
  refine (computable_list_foldr (α := α × List β) (β := β) (γ := List γ)
    Prod.snd (fun _ ↦ []) (fun q p ↦ h q.1 p.1 :: p.2)
    Computable.snd (Computable.const [])
    (Computable.list_cons.comp (hh.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun q ↦ ?_
  induction q.2 with | nil => rfl | cons b bs ih => simp [ih]

private lemma computable_foldRangeDown {α : Type*} [Primcodable α]
    (f : α → ℕ → ℕ) (op : ℕ → ℕ → ℕ) (init : ℕ) (count : α → ℕ)
    (hf : Computable fun q : α × ℕ ↦ f q.1 q.2)
    (hop : Computable₂ op) (hcount : Computable count) :
    Computable fun a ↦ ((List.range (count a)).map (f a)).foldr op init := by
  have hmap := (computable_list_map f hf).comp
    (Computable.pair Computable.id (Primrec.list_range.to_comp.comp hcount))
  exact computable_list_foldr (fun a ↦ (List.range (count a)).map (f a))
    (fun _ ↦ init) (fun _ p ↦ op p.1 p.2) hmap (Computable.const init)
    (hop.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

private lemma computable_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a ↦ List.replicate (n a) (x a) :=
  (Computable.nat_rec hn (Computable.const ([] : List β))
    (Computable.list_cons.comp (hx.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a ↦ by
    induction n a with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

private def assocLookup (entries : List ((ℕ × ℕ) × ℕ)) (m c : ℕ) : ℕ :=
  entries.foldr (fun e acc ↦ if (m, c) = e.1 then e.2 else acc) 0

private lemma computable_assocLookup (entries : List ((ℕ × ℕ) × ℕ)) :
    Computable fun p : ℕ × ℕ ↦ assocLookup entries p.1 p.2 := by
  let step : (ℕ × ℕ) → ((ℕ × ℕ) × ℕ) × ℕ → ℕ :=
    fun p eacc ↦ if p = eacc.1.1 then eacc.1.2 else eacc.2
  have hp : PrimrecPred fun s : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) × ℕ ↦ s.1 = s.2.1.1 :=
    Primrec.eq.comp Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hstep : Primrec₂ step :=
    (Primrec.ite hp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hfold : Primrec fun p : ℕ × ℕ ↦
      entries.foldr (fun e acc ↦ step p (e, acc)) 0 :=
    Primrec.list_foldr (Primrec.const entries) (Primrec.const 0) hstep
  exact hfold.to_comp.of_eq fun _ ↦ rfl

private lemma assocLookup_eq_of_mem {entries : List ((ℕ × ℕ) × ℕ)} {k : ℕ × ℕ} {v : ℕ}
    (hmem : (k, v) ∈ entries)
    (huniq : ∀ e ∈ entries, e.1 = k → e.2 = v) :
    assocLookup entries k.1 k.2 = v := by
  induction entries with
  | nil => cases hmem
  | cons a t ih =>
    dsimp only [assocLookup, List.foldr_cons]
    split_ifs with heq
    · exact huniq a (List.mem_cons_self ..) heq.symm
    · rcases List.mem_cons.mp hmem with rfl | hmt
      · exact (heq rfl).elim
      · exact ih hmt fun e he hk ↦ huniq e (List.mem_cons_of_mem a he) hk

end ComputableHelpers

/-! ### 2. Code-Level Variable Relabeling -/

section CodeRelabeling

private def relabelTermCode (f : ℕ → ℕ) (k c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => varCode (if body % 2 = 0 then f (body / 2) else 2 * (k + body / 2) + 1)
  | 1 =>
    let n := body.unpair.1
    let fn := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n fn
      (Encodable.encode (l.map fun x ↦ if _ : x < c then relabelTermCode f k x else 0))
  | _ => c
termination_by c

private lemma computable_relabelTermCode {α : Type*} [Primcodable α]
    (f : α → ℕ → ℕ) (k : α → ℕ)
    (hf : Computable fun p : α × ℕ ↦ f p.1 p.2) (hk : Computable k) :
    Computable fun p : α × ℕ ↦ relabelTermCode (f p.1) (k p.1) p.2 := by
  have ha : Computable fun q : α × List ℕ ↦ q.1 := Computable.fst
  have hc : Computable fun q : α × List ℕ ↦ q.2.length :=
    Computable.list_length.comp Computable.snd
  have htag : Computable fun q : α × List ℕ ↦ q.2.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hc)
  have hbody : Computable fun q : α × List ℕ ↦ q.2.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hc)
  have hmod := Primrec.nat_mod.to_comp.comp hbody (Computable.const 2)
  have hdiv := Primrec.nat_div.to_comp.comp hbody (Computable.const 2)
  have hvar := primrec_varCode.to_comp.comp (computable_ite_eq_const 0 hmod
    (hf.comp (Computable.pair ha hdiv))
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp (hk.comp ha) hdiv))))
  have hn := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hfn := Computable.fst.comp (Computable.unpair.comp hb2)
  have hmap : Computable fun q : α × List ℕ ↦
      (Denumerable.ofNat (List ℕ) q.2.length.unpair.2.unpair.2.unpair.2).map
        fun x ↦ q.2.getD x 0 :=
    (Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.list_length.comp Primrec.snd))))))))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to_comp
  have hfunc := primrec_funcCode.to_comp.comp
    (Computable.pair (Computable.pair hn hfn) (Primrec.encode.to_comp.comp hmap))
  have hstep := Computable.option_some.comp (computable_ite_eq_const 0 htag hvar
    (computable_ite_eq_const 1 htag hfunc hc))
  refine computable_nat_strong_rec (fun a c ↦ relabelTermCode (f a) (k a) c) hstep fun a c ↦ ?_
  conv_rhs => rw [relabelTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 3; funext x
    rw [getD_map_range]
    split_ifs <;> rfl
  · simp

private lemma relabelTermCode_encodeTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {δ α : Type*} [Encodable δ] [Encodable α] {k : ℕ} (g : δ → α ⊕ Fin k) (f : ℕ → ℕ)
    (hf : ∀ x : δ, f (Encodable.encode x) = Encodable.encode (g x))
    {d : ℕ} (t : L.Term (δ ⊕ Fin d)) :
    relabelTermCode f k (encodeTerm t) =
      encodeTerm (t.relabel (BoundedFormula.relabelAux g d)) := by
  induction t with
  | var v =>
    rw [relabelTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    dsimp only [Term.relabel, BoundedFormula.relabelAux]
    cases v with
    | inl x =>
      have heven : (2 * Encodable.encode x) % 2 = 0 := by omega
      have hdiv : (2 * Encodable.encode x) / 2 = Encodable.encode x := by omega
      simp only [Encodable.encode_inl, heven, hdiv, ↓reduceIte, hf x, encodeTerm_var]
      congr 1
      rcases hg : g x with b | j
      · simp [hg]
      · simp [hg, Encodable.encode_inr]; rfl
    | inr i =>
      have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      have henc : Encodable.encode (Sum.inr i : δ ⊕ Fin d) = 2 * i.val + 1 := rfl
      simp only [henc, hodd, hdiv, ↓reduceIte, encodeTerm_var]
      congr 1
  | func fn ts ih =>
    rw [relabelTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only [Term.relabel]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, encodeTerm_func, List.map_ofFn]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func fn ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

private def relabelFormulaCode (f : ℕ → ℕ) (k c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (relabelTermCode f k body.unpair.1) (relabelTermCode f k body.unpair.2)
  | 2 =>
    let n := body.unpair.1
    let r := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    relCode n r (Encodable.encode (l.map (relabelTermCode f k)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then relabelFormulaCode f k body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then relabelFormulaCode f k body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then relabelFormulaCode f k body else 0)
  | _ => c
termination_by c

private lemma computable_relabelFormulaCode {α : Type*} [Primcodable α]
    (f : α → ℕ → ℕ) (k : α → ℕ)
    (hf : Computable fun p : α × ℕ ↦ f p.1 p.2) (hk : Computable k) :
    Computable fun p : α × ℕ ↦ relabelFormulaCode (f p.1) (k p.1) p.2 := by
  have ht := computable_relabelTermCode f k hf hk
  have hlmap : Computable fun q : α × List ℕ ↦ q.2.map (relabelTermCode (f q.1) (k q.1)) :=
    computable_list_map (fun a c ↦ relabelTermCode (f a) (k a) c) ht
  have ha : Computable fun q : α × List ℕ ↦ q.1 := Computable.fst
  have hc : Computable fun q : α × List ℕ ↦ q.2.length :=
    Computable.list_length.comp Computable.snd
  have htag : Computable fun q : α × List ℕ ↦ q.2.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hc)
  have hbody : Computable fun q : α × List ℕ ↦ q.2.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hc)
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have heqB := primrec₂_equalCode.to_comp.comp
    (ht.comp (Computable.pair ha hb1)) (ht.comp (Computable.pair ha hb2))
  have hr := Computable.fst.comp (Computable.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp hb2))
  have hrelB := primrec_relCode.to_comp.comp (Computable.pair (Computable.pair hb1 hr)
    (Primrec.encode.to_comp.comp (hlmap.comp (Computable.pair ha hl))))
  have himpB := primrec₂_impCode.to_comp.comp
    ((Primrec.list_getD 0).to_comp.comp Computable.snd hb1)
    ((Primrec.list_getD 0).to_comp.comp Computable.snd hb2)
  have hallB := primrec_allCode.to_comp.comp
    ((Primrec.list_getD 0).to_comp.comp Computable.snd hbody)
  have hstep := Computable.option_some.comp
    (computable_ite_eq_const 1 htag heqB
    (computable_ite_eq_const 2 htag hrelB
    (computable_ite_eq_const 3 htag himpB
    (computable_ite_eq_const 4 htag hallB hc))))
  refine computable_nat_strong_rec (fun a c ↦ relabelFormulaCode (f a) (k a) c) hstep fun a c ↦ ?_
  conv_rhs => rw [relabelFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte]
  · rw [getD_map_range, getD_map_range]
    split_ifs <;> rfl
  · rw [getD_map_range]
    split_ifs <;> rfl

private lemma relabelFormulaCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {δ α : Type*} [Encodable δ] [Encodable α] {k : ℕ} (g : δ → α ⊕ Fin k) (f : ℕ → ℕ)
    (hf : ∀ x : δ, f (Encodable.encode x) = Encodable.encode (g x)) :
    ∀ {d : ℕ} (φ : L.BoundedFormula δ d),
      relabelFormulaCode f k (encodeBoundedFormula φ) = encodeBoundedFormula (φ.relabel g)
  | d, .falsum => by
    rw [relabelFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | d, .equal t₁ t₂ => by
    rw [relabelFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, relabelTermCode_encodeTerm g f hf t₁,
      relabelTermCode_encodeTerm g f hf t₂]; rfl
  | d, .rel R ts => by
    rw [relabelFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.relabel,
      BoundedFormula.mapTermRel, id_eq, encodeBoundedFormula_rel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ relabelTermCode_encodeTerm g f hf (ts i))
  | d, .imp φ₁ φ₂ => by
    rw [relabelFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ : encodeBoundedFormula φ₁ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ < impCode (encodeBoundedFormula φ₁)
        (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, relabelFormulaCode_encodeBoundedFormula g f hf φ₁,
      relabelFormulaCode_encodeBoundedFormula g f hf φ₂]; rfl
  | d, .all φ => by
    rw [relabelFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, relabelFormulaCode_encodeBoundedFormula g f hf φ]
    change allCode (encodeBoundedFormula (φ.relabel g)) =
      encodeBoundedFormula (((φ.relabel g).castLE _).all)
    rw [encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private lemma relabelFormulaCode_relabelVars {L : Language.{0, 0}} [ComputableLanguage L]
    {δ α : Type*} [Encodable δ] [Encodable α] {k : ℕ} (g : δ → α ⊕ Fin k) (f : ℕ → ℕ)
    (hf : ∀ x : δ, f (Encodable.encode x) = Encodable.encode (g x))
    (φ : L.BoundedFormula δ 0) :
    relabelFormulaCode f k (encodeBoundedFormula φ) =
      encodeBoundedFormula (BoundedFormula.relabelVars g φ) := by
  rw [BoundedFormula.relabelVars_def, encodeBoundedFormula_castLE,
    relabelFormulaCode_encodeBoundedFormula g f hf]

end CodeRelabeling

/-! ### 3. Code-Level Term-Graph, Tuple-Graph, and Formula Translation -/

section TranslateSentenceCode

private lemma encodeBoundedFormula_listInf {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] {k : ℕ} (l : List (L.BoundedFormula α k)) :
    encodeBoundedFormula (BoundedFormula.listInf l) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [BoundedFormula.listInf_cons, List.map_cons, List.foldr_cons,
      encodeBoundedFormula_inf, ih]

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

private def termFormulaExCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => relabelFormulaCode (fun u ↦ if u = 0 then 4 * body else 2) 0 eqC
  | 1 =>
    let m := body.unpair.1
    let fnC := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let conj := ((List.range m).map fun i ↦
      let tiC := l.getD i 0
      let sub := if _ : tiC < c then termFormulaExCode domC eqC gf tiC else 0
      andCode (relabelFormulaCode (fun _ ↦ 2 * i + 1) m domC)
        (relabelFormulaCode (fun u ↦ if u % 2 = 0 then 2 * u else 2 * i + 1) m sub)).foldr
      andCode topCode
    exCode^[m] (andCode conj
      (relabelFormulaCode (fun u ↦ if u % 2 = 0 then u + 1 else 2) m (gf m fnC)))
  | _ => 0
termination_by c

private lemma computable_termFormulaExCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2) :
    Computable (termFormulaExCode domC eqC gf) := by
  have hvarRel := computable_relabelFormulaCode (α := ℕ)
    (fun b u ↦ if u = 0 then 4 * b else 2) (fun _ ↦ 0)
    (computable_ite_eq_const 0 (Computable.snd (α := ℕ) (β := ℕ))
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.fst)
      (Computable.const 2))
    (Computable.const 0)
  have hdomRel := computable_relabelFormulaCode (α := ℕ × ℕ)
    (fun p _ ↦ 2 * p.2 + 1) Prod.fst
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Computable.snd.comp Computable.fst)))
    Computable.fst
  have hsubRel := computable_relabelFormulaCode (α := ℕ × ℕ)
    (fun p u ↦ if u % 2 = 0 then 2 * u else 2 * p.2 + 1) Prod.fst
    (computable_ite_eq_const 0
      (Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)) (Computable.const 2))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
      (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp Computable.fst))))
    Computable.fst
  have hfunRel := computable_relabelFormulaCode (α := ℕ)
    (fun _ u ↦ if u % 2 = 0 then u + 1 else 2) id
    (computable_ite_eq_const 0
      (Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ)) (Computable.const 2))
      (Primrec.succ.to_comp.comp Computable.snd) (Computable.const 2))
    Computable.id
  have hfold : Computable fun p : List ℕ × ℕ ↦
      let hist := p.1; let m := p.2
      let l := Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2
      ((List.range m).map fun i ↦
        andCode (relabelFormulaCode (fun _ ↦ 2 * i + 1) m domC)
          (relabelFormulaCode (fun u ↦ if u % 2 = 0 then 2 * u else 2 * i + 1) m
            (hist.getD (l.getD i 0) 0))).foldr
        andCode topCode := by
    refine computable_foldRangeDown
      (fun (p : List ℕ × ℕ) (i : ℕ) ↦
        let l := Denumerable.ofNat (List ℕ) p.1.length.unpair.2.unpair.2.unpair.2
        andCode (relabelFormulaCode (fun _ ↦ 2 * i + 1) p.2 domC)
          (relabelFormulaCode (fun u ↦ if u % 2 = 0 then 2 * u else 2 * i + 1) p.2
            (p.1.getD (l.getD i 0) 0)))
      andCode topCode Prod.snd ?_ primrec₂_andCode.to_comp Computable.snd
    have hm : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
    have hi : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2 := Computable.snd
    have hl : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        Denumerable.ofNat (List ℕ) q.1.1.length.unpair.2.unpair.2.unpair.2 :=
      (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp
          (Computable.list_length.comp (Computable.fst.comp Computable.fst))))))))
    have hti := (Primrec.list_getD 0).to_comp.comp
      (Computable.fst.comp Computable.fst) ((Primrec.list_getD 0).to_comp.comp hl hi)
    exact primrec₂_andCode.to_comp.comp
      (hdomRel.comp (Computable.pair (Computable.pair hm hi) (Computable.const domC)))
      (hsubRel.comp (Computable.pair (Computable.pair hm hi) hti))
  have hc : Computable fun hist : List ℕ ↦ hist.length := Computable.list_length
  have htag : Computable fun hist : List ℕ ↦ hist.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hc)
  have hbody : Computable fun hist : List ℕ ↦ hist.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hc)
  have hm := Computable.fst.comp (Computable.unpair.comp hbody)
  have hfnC := Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp hbody)))
  have hinner := primrec₂_andCode.to_comp.comp (hfold.comp (Computable.pair Computable.id hm))
    (hfunRel.comp (Computable.pair hm (hgf.comp (Computable.pair hm hfnC))))
  have hexIter : Computable fun p : ℕ × ℕ ↦ exCode^[p.1] p.2 :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd
      (primrec_exCode.comp Primrec.snd).to₂).to_comp
  have hstep := Computable.option_some.comp
    (computable_ite_eq_const 0 htag (hvarRel.comp (Computable.pair hbody (Computable.const eqC)))
      (computable_ite_eq_const 1 htag (hexIter.comp (Computable.pair hm hinner))
        (Computable.const 0)))
  refine (Computable.nat_strong_rec (α := PUnit.{1}) (fun _ c ↦ termFormulaExCode domC eqC gf c)
    (hstep.comp Computable.snd).to₂ fun _ c ↦ ?_).comp
    (Computable.const (PUnit.unit : PUnit.{1})) Computable.id
  conv_rhs => rw [termFormulaExCode]
  dsimp only [id_eq]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ <;>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte]
  congr 2; congr 1; refine List.map_congr_left fun i _ ↦ ?_
  congr 2; rw [getD_map_range]
  split_ifs <;> rfl

private lemma termFormulaExCode_encodeTerm {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] (I : L.SyntacticInterpretation L')
    (gf : ℕ → ℕ → ℕ)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    {γ : Type*} [Encodable γ] (t : L'.Term γ) :
    termFormulaExCode (encodeBoundedFormula I.domFormula)
        (encodeBoundedFormula I.eqFormula) gf (encodeTerm t) =
      encodeBoundedFormula (I.termFormulaEx t) := by
  induction t with
  | var x =>
    rw [termFormulaExCode, encodeTerm_var, varCode_def, Nat.unpair_pair,
      SyntacticInterpretation.termFormulaEx_var]
    dsimp only
    refine relabelFormulaCode_relabelVars
      (Fin.cases (Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inl (Sum.inr 0)))
      (fun u ↦ if u = 0 then 4 * Encodable.encode x else 2) (fun i ↦ ?_) I.eqFormula
    fin_cases i
    · change (if (0 : ℕ) = 0 then 4 * Encodable.encode x else 2) = 2 * (2 * Encodable.encode x)
      simp; omega
    · change (if (1 : ℕ) = 0 then 4 * Encodable.encode x else 2) = 2 * (2 * 0 + 1); simp
  | @func m fn ts ih =>
    rw [termFormulaExCode, encodeTerm_func, funcCode_def, Nat.unpair_pair,
      SyntacticInterpretation.termFormulaEx_func, encodeBoundedFormula_exs',
      encodeBoundedFormula_inf, encodeBoundedFormula_listInf]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.map_ofFn]
    congr 1; refine congrArg₂ andCode ?_ ?_
    · congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      let fi : Fin m := ⟨i, hi⟩
      have hget : (List.ofFn fun j : Fin m ↦ encodeTerm (ts j)).getD i 0 = encodeTerm (ts fi) := by
        simp [List.getD_eq_getElem?_getD, hi, fi]
      have hlt : encodeTerm (ts fi) <
          funcCode m (ComputableLanguage.encodeFunc fn)
            (Encodable.encode (List.ofFn fun j : Fin m ↦ encodeTerm (ts j))) :=
        lt_funcCode_of_mem (List.mem_ofFn.2 ⟨fi, rfl⟩)
      simp only [funcCode_def] at hlt
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
        hget, hlt, ↓reduceDIte, ih fi, encodeBoundedFormula_inf]
      refine congrArg₂ andCode ?_ ?_
      · exact relabelFormulaCode_relabelVars (fun _ ↦ Sum.inr fi)
          (fun _ ↦ 2 * i + 1) (fun _ ↦ rfl) I.domFormula
      · refine relabelFormulaCode_relabelVars
          (Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) (fun _ ↦ Sum.inr fi))
          (fun u ↦ if u % 2 = 0 then 2 * u else 2 * i + 1) (fun v ↦ ?_)
          (I.termFormulaEx (ts fi))
        rcases v with x | z
        · simp [Encodable.encode_inl, show (2 * Encodable.encode x) % 2 = 0 by omega]
        · fin_cases z; simp [Encodable.encode_inr]; rfl
    · rw [hf fn]
      refine relabelFormulaCode_relabelVars
        (Sum.elim (fun i ↦ Sum.inr i) (fun _ ↦ Sum.inl (Sum.inr 0)))
        (fun u ↦ if u % 2 = 0 then u + 1 else 2) (fun v ↦ ?_) (I.funFormula fn)
      rcases v with i | z
      · simp [Encodable.encode_inl, Encodable.encode_inr]
      · fin_cases z; simp [Encodable.encode_inr, Encodable.encode_inl]; rfl

private def tupleFormulaConjCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (r : ℕ) (tsL : List ℕ) : ℕ :=
  ((List.range r).map fun i ↦
    andCode (relabelFormulaCode (fun _ ↦ 2 * i + 1) r domC)
      (relabelFormulaCode (fun u ↦ if u % 2 = 0 then u else 2 * i + 1) r
        (termFormulaExCode domC eqC gf (tsL.getD i 0)))).foldr
    andCode topCode

private def tupleFormulaExCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (r : ℕ) (tsL : List ℕ) (θC : ℕ) : ℕ :=
  exCode^[r]
    (andCode (tupleFormulaConjCode domC eqC gf r tsL) (relabelFormulaCode (fun u ↦ 2 * u + 1) r θC))

private def tupleFormulaAllCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (r : ℕ) (tsL : List ℕ) (θC : ℕ) : ℕ :=
  allCode^[r]
    (impCode (tupleFormulaConjCode domC eqC gf r tsL) (relabelFormulaCode (fun u ↦ 2 * u + 1) r θC))

private lemma tupleFormulaConj_eq {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] (I : L.SyntacticInterpretation L')
    (gf : ℕ → ℕ → ℕ)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    {γ : Type*} [Encodable γ] {r : ℕ} (ts : Fin r → L'.Term γ) :
    tupleFormulaConjCode (encodeBoundedFormula I.domFormula)
        (encodeBoundedFormula I.eqFormula) gf r (List.ofFn fun j : Fin r ↦ encodeTerm (ts j)) =
      encodeBoundedFormula (BoundedFormula.listInf (List.ofFn fun i : Fin r ↦
        BoundedFormula.relabelVars (fun _ ↦ Sum.inr i) I.domFormula ⊓
          BoundedFormula.relabelVars (Sum.elim Sum.inl fun _ ↦ Sum.inr i)
            (I.termFormulaEx (ts i)))) := by
  rw [tupleFormulaConjCode, encodeBoundedFormula_listInf, List.map_ofFn]
  congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  let fi : Fin r := ⟨i, hi⟩
  have hget : (List.ofFn fun j : Fin r ↦ encodeTerm (ts j)).getD i 0 = encodeTerm (ts fi) := by
    simp [List.getD_eq_getElem?_getD, hi, fi]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
    encodeBoundedFormula_inf, hget, termFormulaExCode_encodeTerm I gf hf]
  refine congrArg₂ andCode ?_ ?_
  · exact relabelFormulaCode_relabelVars (fun _ ↦ Sum.inr fi)
      (fun _ ↦ 2 * i + 1) (fun _ ↦ rfl) I.domFormula
  · refine relabelFormulaCode_relabelVars (Sum.elim Sum.inl fun _ ↦ Sum.inr fi)
      (fun u ↦ if u % 2 = 0 then u else 2 * i + 1) (fun v ↦ ?_)
      (I.termFormulaEx (ts fi))
    rcases v with x | z
    · simp [Encodable.encode_inl]
    · fin_cases z; simp [Encodable.encode_inr]; rfl

private lemma tupleFormulaExCode_encode {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] (I : L.SyntacticInterpretation L')
    (gf : ℕ → ℕ → ℕ)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    {γ : Type*} [Encodable γ] {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) :
    tupleFormulaExCode (encodeBoundedFormula I.domFormula)
        (encodeBoundedFormula I.eqFormula) gf r
        (List.ofFn fun i ↦ encodeTerm (ts i)) (encodeBoundedFormula θ) =
      encodeBoundedFormula (I.tupleFormulaEx ts θ) := by
  rw [tupleFormulaExCode, SyntacticInterpretation.tupleFormulaEx_def, encodeBoundedFormula_exs',
    encodeBoundedFormula_inf, tupleFormulaConj_eq I gf hf ts]
  congr 2
  exact @relabelFormulaCode_relabelVars L _ (Fin r) γ _ _ r Sum.inr (fun u ↦ 2 * u + 1)
    (fun v ↦ by simp [Encodable.encode_inr]) θ

private lemma tupleFormulaAllCode_encode {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] (I : L.SyntacticInterpretation L')
    (gf : ℕ → ℕ → ℕ)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    {γ : Type*} [Encodable γ] {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : L.BoundedFormula (Fin r) 0) :
    tupleFormulaAllCode (encodeBoundedFormula I.domFormula)
        (encodeBoundedFormula I.eqFormula) gf r
        (List.ofFn fun i ↦ encodeTerm (ts i)) (encodeBoundedFormula θ) =
      encodeBoundedFormula (I.tupleFormulaAll ts θ) := by
  rw [tupleFormulaAllCode, SyntacticInterpretation.tupleFormulaAll_def, encodeBoundedFormula_alls',
    encodeBoundedFormula_imp, tupleFormulaConj_eq I gf hf ts]
  congr 2
  exact @relabelFormulaCode_relabelVars L _ (Fin r) γ _ _ r Sum.inr (fun u ↦ 2 * u + 1)
    (fun v ↦ by simp [Encodable.encode_inr]) θ

private lemma computable_tupleFormulaConjCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2) :
    Computable fun q : ℕ × List ℕ ↦ tupleFormulaConjCode domC eqC gf q.1 q.2 := by
  have ht := computable_termFormulaExCode domC eqC gf hgf
  have hdomRel := computable_relabelFormulaCode (α := ℕ × ℕ)
    (fun p _ ↦ 2 * p.2 + 1) Prod.fst
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Computable.snd.comp Computable.fst)))
    Computable.fst
  have hsubRel := computable_relabelFormulaCode (α := ℕ × ℕ)
    (fun p u ↦ if u % 2 = 0 then u else 2 * p.2 + 1) Prod.fst
    (computable_ite_eq_const 0
      (Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)) (Computable.const 2))
      Computable.snd
      (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp Computable.fst))))
    Computable.fst
  refine (computable_foldRangeDown
    (fun (q : ℕ × List ℕ) (i : ℕ) ↦
      andCode (relabelFormulaCode (fun _ ↦ 2 * i + 1) q.1 domC)
        (relabelFormulaCode (fun u ↦ if u % 2 = 0 then u else 2 * i + 1) q.1
          (termFormulaExCode domC eqC gf (q.2.getD i 0))))
    andCode topCode Prod.fst ?_ primrec₂_andCode.to_comp Computable.fst).of_eq fun _ ↦ rfl
  have hr : Computable fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hl : Computable fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
  have hi : Computable fun q : (ℕ × List ℕ) × ℕ ↦ q.2 := Computable.snd
  have hti : Computable fun q : (ℕ × List ℕ) × ℕ ↦
      termFormulaExCode domC eqC gf (q.1.2.getD q.2 0) :=
    ht.comp ((Primrec.list_getD (α := ℕ) 0).to_comp.comp hl hi)
  exact primrec₂_andCode.to_comp.comp
    (hdomRel.comp (Computable.pair (Computable.pair hr hi) (Computable.const domC)))
    (hsubRel.comp (Computable.pair (Computable.pair hr hi) hti))

private lemma computable_tupleFormulaCode (domC eqC : ℕ) (gf : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2) :
    Computable (fun p : (ℕ × List ℕ) × ℕ ↦ tupleFormulaExCode domC eqC gf p.1.1 p.1.2 p.2) ∧
    Computable (fun p : (ℕ × List ℕ) × ℕ ↦ tupleFormulaAllCode domC eqC gf p.1.1 p.1.2 p.2) := by
  have hconj := computable_tupleFormulaConjCode domC eqC gf hgf
  have hθRel := computable_relabelFormulaCode (α := ℕ)
    (fun _ u ↦ 2 * u + 1) id
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))
    Computable.id
  have hfst : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.1 := Computable.fst
  have hr : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.1.1 := Computable.fst.comp hfst
  have hsnd : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.2 := Computable.snd
  have hconjP : Computable fun p : (ℕ × List ℕ) × ℕ ↦
      tupleFormulaConjCode domC eqC gf p.1.1 p.1.2 := hconj.comp hfst
  have hθP : Computable fun p : (ℕ × List ℕ) × ℕ ↦
      relabelFormulaCode (fun u ↦ 2 * u + 1) p.1.1 p.2 :=
    (hθRel.comp (Computable.pair hr hsnd)).of_eq fun _ ↦ rfl
  have hexIter : Computable fun p : ℕ × ℕ ↦ exCode^[p.1] p.2 :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_exCode.comp Primrec.snd).to₂).to_comp
  have hallIter : Computable fun p : ℕ × ℕ ↦ allCode^[p.1] p.2 :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_allCode.comp Primrec.snd).to₂).to_comp
  have hex : Computable fun p : (ℕ × List ℕ) × ℕ ↦
      exCode^[p.1.1] (andCode (tupleFormulaConjCode domC eqC gf p.1.1 p.1.2)
        (relabelFormulaCode (fun u ↦ 2 * u + 1) p.1.1 p.2)) :=
    hexIter.comp (Computable.pair hr (primrec₂_andCode.to_comp.comp hconjP hθP))
  have hall : Computable fun p : (ℕ × List ℕ) × ℕ ↦
      allCode^[p.1.1] (impCode (tupleFormulaConjCode domC eqC gf p.1.1 p.1.2)
        (relabelFormulaCode (fun u ↦ 2 * u + 1) p.1.1 p.2)) :=
    hallIter.comp (Computable.pair hr (primrec₂_impCode.to_comp.comp hconjP hθP))
  exact ⟨hex.of_eq fun _ ↦ rfl, hall.of_eq fun _ ↦ rfl⟩

private def translateTable (domC eqC : ℕ) (gf gr : ℕ → ℕ → ℕ) (M c : ℕ) : List (ℕ × ℕ) :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => List.replicate (M + 1) (falsumCode, falsumCode)
  | 1 =>
    let tsL := [body.unpair.1, body.unpair.2]
    let cEx := tupleFormulaExCode domC eqC gf 2 tsL eqC
    let cAll := tupleFormulaAllCode domC eqC gf 2 tsL eqC
    (List.range (M + 1)).map fun k ↦
      (relabelFormulaCode _root_.id k cEx, relabelFormulaCode _root_.id k cAll)
  | 2 =>
    let r := body.unpair.1
    let relC := body.unpair.2.unpair.1
    let tsL := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let θC := gr r relC
    let cEx := tupleFormulaExCode domC eqC gf r tsL θC
    let cAll := tupleFormulaAllCode domC eqC gf r tsL θC
    (List.range (M + 1)).map fun k ↦
      (relabelFormulaCode _root_.id k cEx, relabelFormulaCode _root_.id k cAll)
  | 3 =>
    let t₁ := if _ : body.unpair.1 < c then translateTable domC eqC gf gr M body.unpair.1 else []
    let t₂ := if _ : body.unpair.2 < c then translateTable domC eqC gf gr M body.unpair.2 else []
    (List.range (M + 1)).map fun k ↦
      let p₁ := t₁.getD k (0, 0); let p₂ := t₂.getD k (0, 0)
      (impCode p₁.2 p₂.1, impCode p₁.1 p₂.2)
  | 4 =>
    let t := if _ : body < c then translateTable domC eqC gf gr M body else []
    (List.range (M + 1)).map fun k ↦
      let p := t.getD (k + 1) (0, 0)
      let dC := relabelFormulaCode (fun _ ↦ 2 * k + 1) (k + 1) domC
      (allCode (impCode dC p.1), allCode (impCode dC p.2))
  | _ => []
termination_by c

private lemma computable_translateTable (domC eqC : ℕ) (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2) :
    Computable fun p : ℕ × ℕ ↦ translateTable domC eqC gf gr p.1 p.2 := by
  obtain ⟨htupEx, htupAll⟩ := computable_tupleFormulaCode domC eqC gf hgf
  have hidRel := computable_relabelFormulaCode (α := ℕ) (fun _ u ↦ u) id
    Computable.snd Computable.id
  have hdomAllRel := computable_relabelFormulaCode (α := ℕ)
    (fun k _ ↦ 2 * k + 1) (fun k ↦ k + 1)
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst))
    (Primrec.succ.to_comp)
  have hmapPair := computable_list_map (α := ℕ × ℕ) (β := ℕ) (γ := ℕ × ℕ)
    (fun p k ↦ (relabelFormulaCode _root_.id k p.1, relabelFormulaCode _root_.id k p.2))
    (Computable.pair
      (hidRel.comp (Computable.pair Computable.snd (Computable.fst.comp Computable.fst)))
      (hidRel.comp (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))))
  have hmapImp := computable_list_map (α := List (ℕ × ℕ) × List (ℕ × ℕ)) (β := ℕ) (γ := ℕ × ℕ)
    (fun t k ↦ let p₁ := t.1.getD k (0, 0); let p₂ := t.2.getD k (0, 0)
      (impCode p₁.2 p₂.1, impCode p₁.1 p₂.2))
    (by
      have hp₁ : Computable fun s : (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
          s.1.1.getD s.2 (0, 0) :=
        (Primrec.list_getD (α := ℕ × ℕ) (0, 0)).to_comp.comp
          (Computable.fst.comp Computable.fst) Computable.snd
      have hp₂ : Computable fun s : (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
          s.1.2.getD s.2 (0, 0) :=
        (Primrec.list_getD (α := ℕ × ℕ) (0, 0)).to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd
      exact Computable.pair
        (primrec₂_impCode.to_comp.comp (Computable.snd.comp hp₁) (Computable.fst.comp hp₂))
        (primrec₂_impCode.to_comp.comp (Computable.fst.comp hp₁) (Computable.snd.comp hp₂)))
  have hmapAll := computable_list_map (α := List (ℕ × ℕ)) (β := ℕ) (γ := ℕ × ℕ)
    (fun t k ↦ let p := t.getD (k + 1) (0, 0)
      let dC := relabelFormulaCode (fun _ ↦ 2 * k + 1) (k + 1) domC
      (allCode (impCode dC p.1), allCode (impCode dC p.2)))
    (by
      have hp : Computable fun s : List (ℕ × ℕ) × ℕ ↦ s.1.getD (s.2 + 1) (0, 0) :=
        (Primrec.list_getD (α := ℕ × ℕ) (0, 0)).to_comp.comp Computable.fst
          (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))
      have hdC : Computable fun s : List (ℕ × ℕ) × ℕ ↦
          relabelFormulaCode (fun _ ↦ 2 * s.2 + 1) (s.2 + 1) domC :=
        hdomAllRel.comp (Computable.pair Computable.snd (Computable.const domC))
      exact Computable.pair
        (primrec_allCode.to_comp.comp (primrec₂_impCode.to_comp.comp hdC (Computable.fst.comp hp)))
        (primrec_allCode.to_comp.comp
          (primrec₂_impCode.to_comp.comp hdC (Computable.snd.comp hp))))
  have hM : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦ q.1 := Computable.fst
  have hhist : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦ q.2 := Computable.snd
  have hc : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦ q.2.length :=
    Computable.list_length.comp hhist
  have htag : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦ q.2.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hc)
  have hbody : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦ q.2.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hc)
  have hrange := Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hM)
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hts1 : Computable fun q : ℕ × List (List (ℕ × ℕ)) ↦
      [q.2.length.unpair.2.unpair.1, q.2.length.unpair.2.unpair.2] :=
    Primrec.list_cons.to_comp.comp hb1 (Primrec.list_cons.to_comp.comp hb2 (Computable.const []))
  have hB0 := computable_list_replicate (Primrec.succ.to_comp.comp hM)
    (Computable.const (falsumCode, falsumCode))
  have hB1 := hmapPair.comp (Computable.pair
    (Computable.pair (htupEx.comp (Computable.pair (Computable.pair (Computable.const 2) hts1)
        (Computable.const eqC)))
      (htupAll.comp (Computable.pair (Computable.pair (Computable.const 2) hts1)
        (Computable.const eqC))))
    hrange)
  have hrelC := Computable.fst.comp (Computable.unpair.comp hb2)
  have hts2 := (Primrec.ofNat (List ℕ)).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp hb2))
  have hθC := hgr.comp (Computable.pair hb1 hrelC)
  have hB2 := hmapPair.comp (Computable.pair
    (Computable.pair (htupEx.comp (Computable.pair (Computable.pair hb1 hts2) hθC))
      (htupAll.comp (Computable.pair (Computable.pair hb1 hts2) hθC)))
    hrange)
  have ht₁ := (Primrec.list_getD ([] : List (ℕ × ℕ))).to_comp.comp hhist hb1
  have ht₂ := (Primrec.list_getD ([] : List (ℕ × ℕ))).to_comp.comp hhist hb2
  have hB3 := hmapImp.comp (Computable.pair (Computable.pair ht₁ ht₂) hrange)
  have ht := (Primrec.list_getD ([] : List (ℕ × ℕ))).to_comp.comp hhist hbody
  have hB4 := hmapAll.comp (Computable.pair ht hrange)
  have hstep := Computable.option_some.comp
    (computable_ite_eq_const 0 htag hB0
    (computable_ite_eq_const 1 htag hB1
    (computable_ite_eq_const 2 htag hB2
    (computable_ite_eq_const 3 htag hB3
    (computable_ite_eq_const 4 htag hB4 (Computable.const []))))))
  refine computable_nat_strong_rec (translateTable domC eqC gf gr) hstep fun M c ↦ ?_
  conv_rhs => rw [translateTable]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte]
  · refine List.map_congr_left fun k _ ↦ ?_
    rw [getD_map_range, getD_map_range]
    split_ifs <;> rfl
  · refine List.map_congr_left fun k _ ↦ ?_
    rw [getD_map_range]
    split_ifs <;> rfl

private lemma translateTable_encodeBoundedFormula {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] (I : L.SyntacticInterpretation L')
    (gf gr : ℕ → ℕ → ℕ)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L'.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (M : ℕ) : ∀ {k : ℕ} (φ : L'.BoundedFormula Empty k),
    encodeBoundedFormula φ + k ≤ M →
      (translateTable (encodeBoundedFormula I.domFormula)
        (encodeBoundedFormula I.eqFormula) gf gr M (encodeBoundedFormula φ)).getD k (0, 0) =
      (encodeBoundedFormula (I.translateFormula false φ),
       encodeBoundedFormula (I.translateFormula true φ))
  | k, .falsum, hle => by
    have hk : k < M + 1 := by omega
    rw [translateTable, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]
    simp [List.getD_eq_getElem?_getD, hk]; rfl
  | k, .equal t₁ t₂, hle => by
    have hk : k < M + 1 := by omega
    rw [translateTable, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, Prod.mk.injEq]
    have hts : [encodeTerm t₁, encodeTerm t₂] =
        List.ofFn fun i : Fin 2 ↦ encodeTerm (Fin.cases t₁ (fun _ ↦ t₂) i) := rfl
    have hid : ∀ x : Empty ⊕ Fin k, _root_.id (Encodable.encode x) =
        Encodable.encode (_root_.id x) := fun _ ↦ rfl
    rw [hts, tupleFormulaExCode_encode I gf hf, tupleFormulaAllCode_encode I gf hf]
    constructor
    · rw [SyntacticInterpretation.translateFormula_equal_false]
      exact @relabelFormulaCode_relabelVars L _ (Empty ⊕ Fin k) Empty _ _
        k _root_.id _root_.id hid _
    · rw [SyntacticInterpretation.translateFormula_equal_true]
      exact @relabelFormulaCode_relabelVars L _ (Empty ⊕ Fin k) Empty _ _
        k _root_.id _root_.id hid _
  | k, .rel (l := r) R ts, hle => by
    have hk : k < M + 1 := by omega
    rw [translateTable, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, Prod.mk.injEq, hr R]
    have hid : ∀ x : Empty ⊕ Fin k, _root_.id (Encodable.encode x) =
        Encodable.encode (_root_.id x) := fun _ ↦ rfl
    rw [tupleFormulaExCode_encode I gf hf ts (I.relFormula R),
      tupleFormulaAllCode_encode I gf hf ts (I.relFormula R)]
    constructor
    · rw [SyntacticInterpretation.translateFormula_rel_false]
      exact @relabelFormulaCode_relabelVars L _ (Empty ⊕ Fin k) Empty _ _
        k _root_.id _root_.id hid _
    · rw [SyntacticInterpretation.translateFormula_rel_true]
      exact @relabelFormulaCode_relabelVars L _ (Empty ⊕ Fin k) Empty _ _
        k _root_.id _root_.id hid _
  | k, .imp φ₁ φ₂, hle => by
    have hk : k < M + 1 := by omega
    have h₁ : encodeBoundedFormula φ₁ <
        impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := lt_impCode_left _ _
    have h₂ : encodeBoundedFormula φ₂ <
        impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂) := lt_impCode_right _ _
    have ih₁ := translateTable_encodeBoundedFormula I gf gr hf hr M φ₁ (by
      rw [encodeBoundedFormula_imp] at hle; omega)
    have ih₂ := translateTable_encodeBoundedFormula I gf gr hf hr M φ₂ (by
      rw [encodeBoundedFormula_imp] at hle; omega)
    rw [translateTable, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    simp only [impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, ih₁, ih₂]
    rfl
  | k, .all φ, hle => by
    have hk : k < M + 1 := by omega
    have hlt : encodeBoundedFormula φ < allCode (encodeBoundedFormula φ) := lt_allCode _
    have hle' : encodeBoundedFormula φ + (k + 1) ≤ M := by
      rw [encodeBoundedFormula_all] at hle; omega
    have ih := translateTable_encodeBoundedFormula I gf gr hf hr M φ hle'
    rw [translateTable, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only
    simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ih]
    dsimp only
    have hdC : relabelFormulaCode (fun _ ↦ 2 * k + 1) (k + 1)
        (encodeBoundedFormula I.domFormula) =
        encodeBoundedFormula
          (BoundedFormula.relabelVars (fun _ : Fin 1 ↦ Sum.inr (Fin.last k)) I.domFormula) :=
      @relabelFormulaCode_relabelVars L _ (Fin 1) Empty _ _ (k + 1)
        (fun _ : Fin 1 ↦ Sum.inr (Fin.last k)) (fun _ ↦ 2 * k + 1)
        (fun _ ↦ by simp [Encodable.encode_inr]; rfl) I.domFormula
    simp only [SyntacticInterpretation.translateFormula_all, encodeBoundedFormula_all,
      encodeBoundedFormula_imp, hdC]

end TranslateSentenceCode

/-! ### 4. Computability of `SyntacticInterpretation.translateSentence` and Theory Transfer -/

section PublicTransfer

/-- Sentence translation `σ ↦ encodeSentence (I.translateSentence σ)` along a syntactic
interpretation `I : L.SyntacticInterpretation L'` is computable whenever the function-graph and
relation-translation formulas of `I` are represented by computable maps on Gödel codes. -/
theorem SyntacticInterpretation.computable_encodeSentence_translateSentence
    {L L' : Language.{0, 0}} [ComputableLanguage L] [ComputableLanguage L']
    (I : L.SyntacticInterpretation L') (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2)
    (hf : ∀ {m : ℕ} (fn : L'.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L'.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R)) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L'.Sentence,
      g (encodeSentence σ) = encodeSentence (I.translateSentence σ) := by
  let domC := encodeBoundedFormula I.domFormula
  let eqC := encodeBoundedFormula I.eqFormula
  let g : ℕ → ℕ := fun c ↦ ((translateTable domC eqC gf gr c c).getD 0 (0, 0)).1
  have hg : Computable g :=
    Computable.fst.comp ((Primrec.list_getD (0, 0)).to_comp.comp
      ((computable_translateTable domC eqC gf gr hgf hgr).comp
        (Computable.pair Computable.id Computable.id))
      (Computable.const 0))
  refine ⟨g, hg, fun σ ↦ ?_⟩
  have htab := translateTable_encodeBoundedFormula I gf gr hf hr (encodeBoundedFormula σ) σ le_rfl
  dsimp only [g, domC, eqC]
  change ((translateTable (encodeBoundedFormula I.domFormula) (encodeBoundedFormula I.eqFormula)
      gf gr (encodeBoundedFormula σ) (encodeBoundedFormula σ)).getD 0 (0, 0)).1 =
    encodeBoundedFormula (I.translateSentence σ)
  rw [htab]; rfl

/-- Sentence translation `σ ↦ encodeSentence (I.translateSentence σ)` along a syntactic
interpretation `I : L.SyntacticInterpretation L'` is unconditionally computable whenever the
interpreted target language `L'` has finitely many function and relation symbols. -/
theorem SyntacticInterpretation.computable_encodeSentence_translateSentence_of_finite
    {L L' : Language.{0, 0}} [ComputableLanguage L] [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    (I : L.SyntacticInterpretation L') :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L'.Sentence,
      g (encodeSentence σ) = encodeSentence (I.translateSentence σ) := by
  classical
  let _ := Fintype.ofFinite (Σ n, L'.Functions n)
  let _ := Fintype.ofFinite (Σ n, L'.Relations n)
  let fEntries : List ((ℕ × ℕ) × ℕ) :=
    (Finset.univ : Finset (Σ n, L'.Functions n)).toList.map fun s ↦
      ((s.1, ComputableLanguage.encodeFunc s.2), encodeBoundedFormula (I.funFormula s.2))
  let rEntries : List ((ℕ × ℕ) × ℕ) :=
    (Finset.univ : Finset (Σ n, L'.Relations n)).toList.map fun s ↦
      ((s.1, ComputableLanguage.encodeRel s.2), encodeBoundedFormula (I.relFormula s.2))
  refine I.computable_encodeSentence_translateSentence
    (assocLookup fEntries) (assocLookup rEntries)
    (computable_assocLookup fEntries) (computable_assocLookup rEntries) ?_ ?_
  · intro m fn
    refine assocLookup_eq_of_mem (k := (m, ComputableLanguage.encodeFunc fn)) ?_ ?_
    · exact List.mem_map.mpr ⟨⟨m, fn⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    · rintro e he hk
      obtain ⟨⟨m', fn'⟩, -, rfl⟩ := List.mem_map.mp he
      dsimp only at hk
      obtain ⟨rfl, hfn⟩ := Prod.mk.injEq .. |>.mp hk
      obtain rfl : fn' = fn := ComputableLanguage.encodeFunc_injective hfn
      rfl
  · intro m R
    refine assocLookup_eq_of_mem (k := (m, ComputableLanguage.encodeRel R)) ?_ ?_
    · exact List.mem_map.mpr ⟨⟨m, R⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    · rintro e he hk
      obtain ⟨⟨m', R'⟩, -, rfl⟩ := List.mem_map.mp he
      dsimp only at hk
      obtain ⟨rfl, hR⟩ := Prod.mk.injEq .. |>.mp hk
      obtain rfl : R' = R := ComputableLanguage.encodeRel_injective hR
      rfl

/-- Backward decidability transfer along a syntactic interpretation
`I : L₁.SyntacticInterpretation L₂` with computable symbol-formula translations. -/
theorem Theory.isDecidable_of_syntacticInterpretation
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    (I : L₁.SyntacticInterpretation L₂) {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2)
    (hf : ∀ {m : ℕ} (fn : L₂.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L₂.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (hred : ∀ σ : L₂.Sentence, T₂ ⊨ᵇ σ ↔ T₁ ⊨ᵇ I.translateSentence σ)
    (hT₁ : T₁.IsDecidable) : T₂.IsDecidable :=
  Theory.isDecidable_of_computable_reduction I.translateSentence
    (I.computable_encodeSentence_translateSentence gf gr hgf hgr hf hr) hred hT₁

/-- Forward undecidability transfer along a syntactic interpretation
`I : L₁.SyntacticInterpretation L₂` with computable symbol-formula translations. -/
theorem Theory.isUndecidable_of_syntacticInterpretation
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    (I : L₁.SyntacticInterpretation L₂) {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2)
    (hf : ∀ {m : ℕ} (fn : L₂.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L₂.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (hred : ∀ σ : L₂.Sentence, T₂ ⊨ᵇ σ ↔ T₁ ⊨ᵇ I.translateSentence σ)
    (hT₂ : T₂.IsUndecidable) : T₁.IsUndecidable :=
  fun hT₁ ↦ hT₂ (Theory.isDecidable_of_syntacticInterpretation I gf gr hgf hgr hf hr hred hT₁)

/-- Backward decidability transfer between complete theories along `I.Interprets M₁ M₂ π`. -/
theorem Theory.isDecidable_completeTheory_of_interprets
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    {M₁ : Type w₁} {M₂ : Type w₂} [Nonempty M₁] [Nonempty M₂]
    [L₁.Structure M₁] [L₂.Structure M₂]
    {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂} (hI : I.Interprets M₁ M₂ π)
    (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2)
    (hf : ∀ {m : ℕ} (fn : L₂.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L₂.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (hM₁ : (L₁.completeTheory M₁).IsDecidable) :
    (L₂.completeTheory M₂).IsDecidable := by
  refine Theory.isDecidable_of_syntacticInterpretation I gf gr hgf hgr hf hr (fun σ ↦ ?_) hM₁
  rw [(Theory.completeTheory_isDeductivelyClosed M₂).models_iff_mem,
    (Theory.completeTheory_isDeductivelyClosed M₁).models_iff_mem,
    Language.mem_completeTheory, Language.mem_completeTheory]
  exact (I.realize_translateSentence_iff hI σ).symm

/-- Forward undecidability transfer between complete theories along `I.Interprets M₁ M₂ π`. -/
theorem Theory.isUndecidable_completeTheory_of_interprets
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    {M₁ : Type w₁} {M₂ : Type w₂} [Nonempty M₁] [Nonempty M₂]
    [L₁.Structure M₁] [L₂.Structure M₂]
    {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂} (hI : I.Interprets M₁ M₂ π)
    (gf gr : ℕ → ℕ → ℕ)
    (hgf : Computable fun p : ℕ × ℕ ↦ gf p.1 p.2)
    (hgr : Computable fun p : ℕ × ℕ ↦ gr p.1 p.2)
    (hf : ∀ {m : ℕ} (fn : L₂.Functions m),
      gf m (ComputableLanguage.encodeFunc fn) = encodeBoundedFormula (I.funFormula fn))
    (hr : ∀ {m : ℕ} (R : L₂.Relations m),
      gr m (ComputableLanguage.encodeRel R) = encodeBoundedFormula (I.relFormula R))
    (hM₂ : (L₂.completeTheory M₂).IsUndecidable) :
    (L₁.completeTheory M₁).IsUndecidable :=
  fun hM₁ ↦ hM₂ (Theory.isDecidable_completeTheory_of_interprets hI gf gr hgf hgr hf hr hM₁)

/-- Backward decidability transfer between complete theories along `I.Interprets M₁ M₂ π`
for any finite target language `L₂`. -/
theorem Theory.isDecidable_completeTheory_of_interprets_of_finite
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {M₁ : Type w₁} {M₂ : Type w₂} [Nonempty M₁] [Nonempty M₂]
    [L₁.Structure M₁] [L₂.Structure M₂]
    {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂} (hI : I.Interprets M₁ M₂ π)
    (hM₁ : (L₁.completeTheory M₁).IsDecidable) :
    (L₂.completeTheory M₂).IsDecidable := by
  refine Theory.isDecidable_of_computable_reduction I.translateSentence
    I.computable_encodeSentence_translateSentence_of_finite (fun σ ↦ ?_) hM₁
  rw [(Theory.completeTheory_isDeductivelyClosed M₂).models_iff_mem,
    (Theory.completeTheory_isDeductivelyClosed M₁).models_iff_mem,
    Language.mem_completeTheory, Language.mem_completeTheory]
  exact (I.realize_translateSentence_iff hI σ).symm

/-- Forward undecidability transfer between complete theories along `I.Interprets M₁ M₂ π`
for any finite target language `L₂`. -/
theorem Theory.isUndecidable_completeTheory_of_interprets_of_finite
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {M₁ : Type w₁} {M₂ : Type w₂} [Nonempty M₁] [Nonempty M₂]
    [L₁.Structure M₁] [L₂.Structure M₂]
    {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂} (hI : I.Interprets M₁ M₂ π)
    (hM₂ : (L₂.completeTheory M₂).IsUndecidable) :
    (L₁.completeTheory M₁).IsUndecidable :=
  fun hM₁ ↦ hM₂ (Theory.isDecidable_completeTheory_of_interprets_of_finite hI hM₁)

end PublicTransfer

/-! ### 5. Undecidability of True Arithmetic and Semiring Arithmetic, and Sharpness -/

section ArithmeticWitnesses

/-- The complete ordered arithmetic theory `Language.arithmetic.completeTheory ℕ` of the standard
natural numbers `(ℕ, 0, 1, +, *, ≤)` is undecidable. -/
theorem Theory.isUndecidable_completeTheory_arithmetic_nat :
    (Language.arithmetic.completeTheory ℕ).IsUndecidable := by
  intro hdec
  have hRE : (Language.arithmetic.completeTheory ℕ).IsRE :=
    hdec.isRE_of_isDeductivelyClosed (Theory.completeTheory_isDeductivelyClosed ℕ)
  have hsub : FirstOrder.Arithmetic.robinsonQ ⊆ Language.arithmetic.completeTheory ℕ :=
    Theory.model_iff_subset_completeTheory.mp Nat.models_robinsonQ
  have hI : (Language.arithmetic.completeTheory ℕ).Interprets FirstOrder.Arithmetic.theoryR :=
    ⟨_, FirstOrder.Arithmetic.robinsonQ_interpretsVia_theoryR.mono_left hsub⟩
  exact Theory.not_isComplete_of_isRE_of_interprets_theoryR hRE hI
    (@completeTheory.isComplete Language.arithmetic ℕ _ inferInstance)

/-- The complete semiring theory `Language.semiring.completeTheory ℕ` of `(ℕ, 0, 1, +, *)` is
undecidable, obtained by interpreting `≤` as `∃ z, z + x = y` via
`Theory.isUndecidable_completeTheory_of_interprets_of_finite`. -/
theorem Theory.isUndecidable_completeTheory_semiring_nat :
    (Language.semiring.completeTheory ℕ).IsUndecidable := by
  have _ : Finite (Σ n, Language.arithmetic.Functions n) :=
    Finite.of_injective (Sum.inl : _ → Language.arithmetic.Symbols) Sum.inl_injective
  have _ : Finite (Σ n, Language.arithmetic.Relations n) :=
    Finite.of_injective (Sum.inr : _ → Language.arithmetic.Symbols) Sum.inr_injective
  let addTerm (a b : Language.semiring.Term (Fin 2 ⊕ Fin 1)) :
      Language.semiring.Term (Fin 2 ⊕ Fin 1) :=
    Term.func semiringFunc.add ![a, b]
  let leFormula : Language.semiring.BoundedFormula (Fin 2) 0 :=
    BoundedFormula.ex (BoundedFormula.equal
      (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (Term.var (Sum.inl 1)))
  let I : Language.semiring.SyntacticInterpretation Language.arithmetic :=
    { domFormula := ⊤
      eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
      funFormula := fun {m} f ↦ match f with
        | .inl fn => Term.func fn (fun i ↦ Term.var (Sum.inl (Sum.inl i))) ='
            Term.var (Sum.inl (Sum.inr 0))
        | .inr e => e.elim
      relFormula := fun {m} R ↦ match R with
        | .inl e => e.elim
        | .inr .le => leFormula }
  have hI : I.Interprets ℕ ℕ _root_.id := by
    rw [SyntacticInterpretation.interprets_iff]
    refine ⟨fun b ↦ ⟨b, by simp [I], rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
      fun {m} f zs y _ _ ↦ ?_, fun {m} R zs _ ↦ ?_⟩
    · have hfc : @Fin.cases 1 (fun _ ↦ ℕ) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
      simp [I, hfc]
    · rcases f with fn | e
      · cases fn <;> rfl
      · exact e.elim
    · rcases R with e | r
      · exact e.elim
      · cases r
        simp only [I, leFormula, BoundedFormula.realize_ex, addTerm]
        change (∃ z : ℕ, @Structure.funMap Language.semiring ℕ _ 2
            semiringFunc.add ![z, zs 0] = zs 1) ↔ zs 0 ≤ zs 1
        simp only [FirstOrder.Semiring.funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨z, hz⟩ ↦ by omega, fun h ↦ ⟨zs 1 - zs 0, by omega⟩⟩
  exact Theory.isUndecidable_completeTheory_of_interprets_of_finite hI
    Theory.isUndecidable_completeTheory_arithmetic_nat

/-- Universal non-interpretability of arithmetic: no nonempty `L₁`-structure `M₁` over a
computable language `L₁` whose complete theory is decidable can interpret
`(ℕ, 0, 1, +, *, ≤)` via any syntactic interpretation `I` and surjection `π : M₁ → ℕ`. -/
theorem Theory.not_interprets_arithmetic_nat_of_isDecidable
    {L₁ : Language.{0, 0}} [ComputableLanguage L₁]
    {M₁ : Type w₁} [Nonempty M₁] [L₁.Structure M₁]
    (hM₁ : (L₁.completeTheory M₁).IsDecidable)
    (I : L₁.SyntacticInterpretation Language.arithmetic) (π : M₁ → ℕ) :
    ¬ I.Interprets M₁ ℕ π := by
  have _ : Finite (Σ n, Language.arithmetic.Functions n) :=
    Finite.of_injective (Sum.inl : _ → Language.arithmetic.Symbols) Sum.inl_injective
  have _ : Finite (Σ n, Language.arithmetic.Relations n) :=
    Finite.of_injective (Sum.inr : _ → Language.arithmetic.Symbols) Sum.inr_injective
  exact fun hI ↦
    Theory.isUndecidable_completeTheory_of_interprets_of_finite hI
      Theory.isUndecidable_completeTheory_arithmetic_nat hM₁

/-- Negative sharpness witness: there exist a decidable structure (`PUnit` in `Language.empty`)
and an undecidable nontrivial structure (`ℕ` in `Language.arithmetic`) such that no syntactic
interpretation interprets the latter in the former. -/
theorem Theory.exists_nontrivial_not_interprets_of_decidable :
    ∃ (L₁ L₂ : Language.{0, 0}) (_ : ComputableLanguage L₁) (_ : ComputableLanguage L₂)
      (M₁ M₂ : Type) (_ : Nonempty M₁) (_ : Nonempty M₂) (_ : Nontrivial M₂)
      (_ : L₁.Structure M₁) (_ : L₂.Structure M₂),
      (L₁.completeTheory M₁).IsDecidable ∧
      (L₂.completeTheory M₂).IsUndecidable ∧
      ∀ (I : L₁.SyntacticInterpretation L₂) (π : M₁ → M₂), ¬ I.Interprets M₁ M₂ π := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  exact ⟨Language.empty, Language.arithmetic, inferInstance, inferInstance,
    PUnit.{1}, ℕ, inferInstance, inferInstance, inferInstance,
    Language.emptyStructure, inferInstance,
    Theory.isDecidable_completeTheory_punit,
    Theory.isUndecidable_completeTheory_arithmetic_nat,
    Theory.not_interprets_arithmetic_nat_of_isDecidable Theory.isDecidable_completeTheory_punit⟩

end ArithmeticWitnesses

end FirstOrder.Language
